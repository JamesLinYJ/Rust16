//! Windows 3.1 16-bit New Executable (`NE`) DLL linker, `.DEF` parser,
//! pure-Rust Win16 Resource Compiler (`res_manifest.json`), and `NE` parser/validator.
//!
//! Produces authentic Windows 3.1 protected-mode 16-bit `.DRV` / `.3GR` / `.DLL` binaries
//! from `rust16` OMF-86 objects (`host_omf::ParsedObject`) with zero external dependencies.

use crate::host_link::{LinkError, SYM_CALL_INDIRECT, SYM_THUNK_SEG};
use crate::host_omf::packing::{Fixup, Image, place_code};
use crate::host_omf::{self, IcfMode, ParsedObject, RelocKind, SectionKind};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::path::{Path, PathBuf};

/// Magic linker-resolved symbol whose `Seg16` relocation resolves to the DLL's
/// `DGROUP` (`ne_autodata`) segment via an NE `INTERNALREF(SEG16)` fixup.
pub const SYM_RUST16_DGROUP: &str = "__RUST16_DGROUP";

/// Standard Windows 3.1 NE header / segment / resource constants.
pub const NE_MAGIC: &[u8; 2] = b"NE";
pub const NE_HEADER_SIZE: usize = 64;
pub const NE_STUB_SIZE: usize = 0x80;
pub const NE_OS_WINDOWS: u8 = 0x02;
pub const NE_EXPVER_WIN31: u16 = 0x030A;

pub const NE_FLAG_NOAUTODATA: u16 = 0x0000;
pub const NE_FLAG_SINGLEDATA: u16 = 0x0001;
pub const NE_FLAG_MULTIPLEDATA: u16 = 0x0002;
pub const NE_FLAG_PROTMODE: u16 = 0x0008;
pub const NE_FLAG_LIBRARY: u16 = 0x8000;

pub const SEG_FLAG_DATA: u16 = 0x0001;
pub const SEG_FLAG_MOVEABLE: u16 = 0x0010;
pub const SEG_FLAG_PURE: u16 = 0x0020;
pub const SEG_FLAG_PRELOAD: u16 = 0x0040;
pub const SEG_FLAG_RELOCINFO: u16 = 0x0100;
pub const SEG_FLAG_DPL3: u16 = 0x0C00;
pub const SEG_FLAG_DISCARDABLE: u16 = 0x1000;

pub const NE_RELOC_SEG16: u8 = 0x02;
pub const NE_RELOC_PTR32: u8 = 0x03;
pub const NE_RELOC_OFF16: u8 = 0x05;

pub const NE_TARGET_INTERNALREF: u8 = 0x00;
pub const NE_TARGET_IMPORTORDINAL: u8 = 0x01;
pub const NE_TARGET_IMPORTNAME: u8 = 0x02;
pub const NE_RELOC_FLAG_ADDITIVE: u8 = 0x04;

pub const RT_CURSOR: u16 = 1;
pub const RT_BITMAP: u16 = 2;
pub const RT_ICON: u16 = 3;
pub const RT_STRING: u16 = 6;
pub const RT_GROUP_CURSOR: u16 = 12;
pub const RT_GROUP_ICON: u16 = 14;
pub const RT_VERSION: u16 = 16;

// ============================================================================
// 1. Module Definition (`.DEF`) Parser
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DefDataMode {
    None,
    Single,
    Multiple,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DefSegment {
    pub name: String,
    pub class_name: Option<String>,
    pub preload: bool,
    pub fixed: bool,
    pub moveable: bool,
    pub discardable: bool,
    pub shared: bool,
    pub pure_seg: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DefExport {
    pub export_name: String,
    pub internal_name: String,
    pub ordinal: u16,
    pub resident_name: bool,
    pub no_name: bool,
    pub no_data: bool,
    pub param_words: u8,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DefImportTarget {
    Ordinal(u16),
    Name(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DefImport {
    pub local_name: String,
    pub module_name: String,
    pub target: DefImportTarget,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DefFile {
    pub is_library: bool,
    pub module_name: String,
    pub description: String,
    pub exetype: String,
    pub protmode: bool,
    pub code_flags: u16,
    pub data_mode: DefDataMode,
    pub data_flags: u16,
    pub heapsize: u16,
    pub stacksize: u16,
    pub segments: Vec<DefSegment>,
    pub exports: Vec<DefExport>,
    pub imports: Vec<DefImport>,
}

impl Default for DefFile {
    fn default() -> Self {
        Self {
            is_library: true,
            module_name: "MODULE".into(),
            description: String::new(),
            exetype: "WINDOWS".into(),
            protmode: false,
            code_flags: SEG_FLAG_PRELOAD | SEG_FLAG_PURE | SEG_FLAG_DPL3,
            data_mode: DefDataMode::Single,
            data_flags: SEG_FLAG_DATA | SEG_FLAG_PRELOAD | SEG_FLAG_DPL3,
            heapsize: 0,
            stacksize: 0,
            segments: Vec::new(),
            exports: Vec::new(),
            imports: Vec::new(),
        }
    }
}

/// Parses a Microsoft Windows 3.1 / Win386 `.DEF` module definition file.
pub fn parse_def(src: &str) -> Result<DefFile, LinkError> {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Section {
        Top,
        Segments,
        Exports,
        Imports,
    }

    struct RawExport {
        export_name: String,
        internal_name: String,
        ordinal: Option<u16>,
        resident_name: bool,
        no_name: bool,
        no_data: bool,
        param_words: u8,
    }
    let mut def = DefFile::default();
    let mut section = Section::Top;
    let mut raw_exports: Vec<RawExport> = Vec::new();
    let mut explicit_ordinals = BTreeSet::new();
    let mut max_explicit_ordinal: u16 = 0;

    for (line_idx, raw_line) in src.lines().enumerate() {
        let line_no = line_idx + 1;
        let line = strip_def_comment(raw_line).trim();
        if line.is_empty() {
            continue;
        }
        let tokens = tokenize_def_line(line, line_no)?;
        if tokens.is_empty() {
            continue;
        }
        let head_upper = tokens[0].to_ascii_uppercase();

        // Top-level keywords can switch sections even without blank lines.
        match head_upper.as_str() {
            "LIBRARY" => {
                section = Section::Top;
                def.is_library = true;
                if let Some(name) = tokens.get(1) {
                    def.module_name = name
                        .trim_matches('\'')
                        .trim_matches('"')
                        .to_ascii_uppercase();
                }
                continue;
            }
            "NAME" => {
                section = Section::Top;
                def.is_library = false;
                if let Some(name) = tokens.get(1) {
                    def.module_name = name
                        .trim_matches('\'')
                        .trim_matches('"')
                        .to_ascii_uppercase();
                }
                continue;
            }
            "DESCRIPTION" => {
                section = Section::Top;
                if let Some(desc) = tokens.get(1) {
                    def.description = unquote_def_string(desc);
                }
                continue;
            }
            "EXETYPE" => {
                section = Section::Top;
                if let Some(et) = tokens.get(1) {
                    def.exetype = et.to_ascii_uppercase();
                }
                continue;
            }
            "PROTMODE" => {
                section = Section::Top;
                def.protmode = true;
                continue;
            }
            "REALMODE" | "STUB" => {
                section = Section::Top;
                continue;
            }
            "CODE" => {
                section = Section::Top;
                def.code_flags = parse_seg_flag_words(&tokens[1..], false);
                continue;
            }
            "DATA" => {
                section = Section::Top;
                let mut mode = DefDataMode::Single;
                for tok in &tokens[1..] {
                    match tok.to_ascii_uppercase().as_str() {
                        "NONE" => mode = DefDataMode::None,
                        "SINGLE" => mode = DefDataMode::Single,
                        "MULTIPLE" => mode = DefDataMode::Multiple,
                        _ => {}
                    }
                }
                def.data_mode = mode;
                def.data_flags = parse_seg_flag_words(&tokens[1..], true);
                continue;
            }
            "HEAPSIZE" => {
                section = Section::Top;
                if let Some(val) = tokens.get(1) {
                    def.heapsize = parse_def_u16(val, line_no)?;
                }
                continue;
            }
            "STACKSIZE" => {
                section = Section::Top;
                if let Some(val) = tokens.get(1) {
                    def.stacksize = parse_def_u16(val, line_no)?;
                }
                continue;
            }
            "SEGMENTS" => {
                section = Section::Segments;
                continue;
            }
            "EXPORTS" => {
                section = Section::Exports;
                continue;
            }
            "IMPORTS" => {
                section = Section::Imports;
                continue;
            }
            _ => {}
        }

        match section {
            Section::Top => {
                return Err(LinkError::new(
                    43,
                    format!(
                        ".DEF line {line_no}: unrecognized top-level directive '{}'",
                        tokens[0]
                    ),
                ));
            }
            Section::Segments => {
                let seg_name = tokens[0].clone();
                let mut class_name = None;
                let mut preload = false;
                let mut fixed = false;
                let mut moveable = false;
                let mut discardable = false;
                let mut shared = false;
                let mut pure_seg = false;
                let mut idx = 1;
                while idx < tokens.len() {
                    let kw = tokens[idx].to_ascii_uppercase();
                    match kw.as_str() {
                        "CLASS" => {
                            if let Some(cls) = tokens.get(idx + 1) {
                                class_name = Some(unquote_def_string(cls));
                                idx += 1;
                            }
                        }
                        "PRELOAD" => preload = true,
                        "LOADONCALL" => preload = false,
                        "FIXED" => {
                            fixed = true;
                            moveable = false;
                        }
                        "MOVEABLE" | "MOVABLE" => {
                            moveable = true;
                            fixed = false;
                        }
                        "DISCARDABLE" => discardable = true,
                        "NONDISCARDABLE" => discardable = false,
                        "SHARED" => shared = true,
                        "NONSHARED" => shared = false,
                        "PURE" => pure_seg = true,
                        "IMPURE" => pure_seg = false,
                        _ => {}
                    }
                    idx += 1;
                }
                def.segments.push(DefSegment {
                    name: seg_name,
                    class_name,
                    preload,
                    fixed,
                    moveable,
                    discardable,
                    shared,
                    pure_seg,
                });
            }
            Section::Exports => {
                // Grammar: ExportName [= InternalName] [@Ordinal] [RESIDENTNAME] [NONAME] [NODATA] [nparams]
                let export_name = tokens[0].clone();
                let mut internal_name = export_name.clone();
                let mut ordinal: Option<u16> = None;
                let mut resident_name = true;
                let mut no_name = false;
                let mut no_data = false;
                let mut param_words: u8 = 0;

                let mut idx = 1;
                while idx < tokens.len() {
                    let tok = &tokens[idx];
                    if tok == "=" {
                        let Some(rhs) = tokens.get(idx + 1) else {
                            return Err(LinkError::new(
                                43,
                                format!(".DEF line {line_no}: expected internal symbol after '='"),
                            ));
                        };
                        internal_name = rhs.clone();
                        idx += 2;
                        continue;
                    }
                    if let Some(rhs) = tok.strip_prefix('=')
                        && !rhs.is_empty()
                    {
                        internal_name = rhs.to_string();
                        idx += 1;
                        continue;
                    }
                    if let Some(ord_str) = tok.strip_prefix('@') {
                        let ord = parse_def_u16(ord_str, line_no)?;
                        if ord == 0 {
                            return Err(LinkError::new(
                                43,
                                format!(".DEF line {line_no}: export ordinal cannot be 0"),
                            ));
                        }
                        if !explicit_ordinals.insert(ord) {
                            return Err(LinkError::new(
                                56,
                                format!(".DEF line {line_no}: duplicate export ordinal @{ord}"),
                            ));
                        }
                        max_explicit_ordinal = max_explicit_ordinal.max(ord);
                        ordinal = Some(ord);
                        idx += 1;
                        continue;
                    }
                    match tok.to_ascii_uppercase().as_str() {
                        "RESIDENTNAME" => resident_name = true,
                        "NONAME" => {
                            no_name = true;
                            resident_name = false;
                        }
                        "NODATA" => no_data = true,
                        other => {
                            if let Ok(pw) = other.parse::<u8>() {
                                param_words = pw;
                            }
                        }
                    }
                    idx += 1;
                }
                raw_exports.push(RawExport {
                    export_name,
                    internal_name,
                    ordinal,
                    resident_name,
                    no_name,
                    no_data,
                    param_words,
                });
            }
            Section::Imports => {
                // Grammar: [LocalName =] MODULE.Ordinal | MODULE.ExportName
                let (local_name, rhs) = if tokens.len() >= 3 && tokens[1] == "=" {
                    (tokens[0].clone(), tokens[2].as_str())
                } else if let Some((lhs, rhs)) = tokens[0].split_once('=') {
                    (lhs.to_string(), rhs)
                } else {
                    // Bare MODULE.Name -> local name == Name
                    let rhs = tokens[0].as_str();
                    let Some((_, name)) = rhs.split_once('.') else {
                        return Err(LinkError::new(
                            43,
                            format!(".DEF line {line_no}: malformed IMPORTS entry '{line}'"),
                        ));
                    };
                    (name.to_string(), rhs)
                };
                let Some((mod_part, target_part)) = rhs.split_once('.') else {
                    return Err(LinkError::new(
                        43,
                        format!(
                            ".DEF line {line_no}: expected MODULE.ordinal or MODULE.name in '{rhs}'"
                        ),
                    ));
                };
                let module_name = mod_part.to_ascii_uppercase();
                let target = if let Ok(ord) = target_part.parse::<u16>() {
                    if ord == 0 {
                        return Err(LinkError::new(
                            43,
                            format!(".DEF line {line_no}: import ordinal cannot be 0"),
                        ));
                    }
                    DefImportTarget::Ordinal(ord)
                } else {
                    DefImportTarget::Name(target_part.to_string())
                };
                def.imports.push(DefImport {
                    local_name,
                    module_name,
                    target,
                });
            }
        }
    }

    // Assign auto-ordinals for any exports that omitted `@N` (e.g. `WEP` after `@23` -> `@24`).
    let mut next_auto = max_explicit_ordinal;
    for raw in raw_exports {
        let ordinal = match raw.ordinal {
            Some(ord) => ord,
            None => loop {
                next_auto = next_auto
                    .checked_add(1)
                    .ok_or_else(|| LinkError::new(53, ".DEF export ordinal overflow (> 65535)"))?;
                if explicit_ordinals.insert(next_auto) {
                    break next_auto;
                }
            },
        };
        def.exports.push(DefExport {
            export_name: raw.export_name,
            internal_name: raw.internal_name,
            ordinal,
            resident_name: raw.resident_name,
            no_name: raw.no_name,
            no_data: raw.no_data,
            param_words: raw.param_words,
        });
    }

    Ok(def)
}

fn strip_def_comment(line: &str) -> &str {
    let mut in_single = false;
    let mut in_double = false;
    for (idx, ch) in line.char_indices() {
        match ch {
            '\'' if !in_double => in_single = !in_single,
            '"' if !in_single => in_double = !in_double,
            ';' if !in_single && !in_double => return &line[..idx],
            _ => {}
        }
    }
    line
}

fn tokenize_def_line(line: &str, line_no: usize) -> Result<Vec<String>, LinkError> {
    let mut out = Vec::new();
    let mut chars = line.chars().peekable();
    while let Some(&ch) = chars.peek() {
        if ch.is_ascii_whitespace() {
            chars.next();
            continue;
        }
        if ch == '\'' || ch == '"' {
            let quote = ch;
            let mut s = String::new();
            s.push(chars.next().unwrap());
            let mut closed = false;
            for c in chars.by_ref() {
                s.push(c);
                if c == quote {
                    closed = true;
                    break;
                }
            }
            if !closed {
                return Err(LinkError::new(
                    43,
                    format!(".DEF line {line_no}: unterminated string literal"),
                ));
            }
            out.push(s);
            continue;
        }
        if ch == '=' {
            chars.next();
            out.push("=".into());
            continue;
        }
        let mut tok = String::new();
        while let Some(&c) = chars.peek() {
            if c.is_ascii_whitespace() || c == '=' {
                break;
            }
            tok.push(chars.next().unwrap());
        }
        out.push(tok);
    }
    Ok(out)
}

fn unquote_def_string(tok: &str) -> String {
    if (tok.starts_with('\'') && tok.ends_with('\'') && tok.len() >= 2)
        || (tok.starts_with('"') && tok.ends_with('"') && tok.len() >= 2)
    {
        tok[1..tok.len() - 1].to_string()
    } else {
        tok.to_string()
    }
}

fn parse_def_u16(s: &str, line_no: usize) -> Result<u16, LinkError> {
    let trimmed = s.trim();
    let parsed = if let Some(hex) = trimmed
        .strip_prefix("0x")
        .or_else(|| trimmed.strip_prefix("0X"))
    {
        u16::from_str_radix(hex, 16)
    } else {
        trimmed.parse::<u16>()
    };
    parsed.map_err(|_| {
        LinkError::new(
            43,
            format!(".DEF line {line_no}: invalid u16 integer '{trimmed}'"),
        )
    })
}

fn parse_seg_flag_words(words: &[String], is_data: bool) -> u16 {
    let mut flags = SEG_FLAG_DPL3;
    if is_data {
        flags |= SEG_FLAG_DATA;
    }
    for tok in words {
        match tok.to_ascii_uppercase().as_str() {
            "PRELOAD" => flags |= SEG_FLAG_PRELOAD,
            "LOADONCALL" => flags &= !SEG_FLAG_PRELOAD,
            "FIXED" => flags &= !SEG_FLAG_MOVEABLE,
            "MOVEABLE" | "MOVABLE" => flags |= SEG_FLAG_MOVEABLE,
            "DISCARDABLE" => flags |= SEG_FLAG_DISCARDABLE,
            "NONDISCARDABLE" => flags &= !SEG_FLAG_DISCARDABLE,
            "PURE" | "SHARED" => flags |= SEG_FLAG_PURE,
            "IMPURE" | "NONSHARED" => flags &= !SEG_FLAG_PURE,
            _ => {}
        }
    }
    flags
}

// ============================================================================
// 2. Zero-Dependency Minimal JSON Parser (for `res_manifest.json`)
// ============================================================================

#[derive(Debug, Clone, PartialEq)]
pub(crate) enum JsonValue {
    Null,
    Bool(bool),
    Int(i64),
    Str(String),
    Array(Vec<JsonValue>),
    Object(Vec<(String, JsonValue)>),
}

impl JsonValue {
    pub(crate) fn as_object(&self) -> Option<&[(String, JsonValue)]> {
        match self {
            Self::Object(pairs) => Some(pairs),
            _ => None,
        }
    }

    pub(crate) fn get(&self, key: &str) -> Option<&JsonValue> {
        self.as_object()?
            .iter()
            .find(|(k, _)| k == key)
            .map(|(_, v)| v)
    }

    pub(crate) fn as_str(&self) -> Option<&str> {
        match self {
            Self::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    pub(crate) fn as_array(&self) -> Option<&[JsonValue]> {
        match self {
            Self::Array(items) => Some(items),
            _ => None,
        }
    }

    pub(crate) fn as_u16(&self) -> Option<u16> {
        match self {
            Self::Int(n) => u16::try_from(*n).ok(),
            _ => None,
        }
    }

    pub(crate) fn as_u32(&self) -> Option<u32> {
        match self {
            Self::Int(n) => u32::try_from(*n).ok(),
            _ => None,
        }
    }
}

pub(crate) fn parse_json(src: &str) -> Result<JsonValue, LinkError> {
    struct Parser<'a> {
        bytes: &'a [u8],
        pos: usize,
    }

    impl<'a> Parser<'a> {
        fn skip_ws(&mut self) {
            while self.pos < self.bytes.len()
                && matches!(self.bytes[self.pos], b' ' | b'\t' | b'\r' | b'\n')
            {
                self.pos += 1;
            }
        }

        fn peek(&self) -> Option<u8> {
            self.bytes.get(self.pos).copied()
        }

        fn err(&self, msg: impl Into<String>) -> LinkError {
            LinkError::new(
                43,
                format!(
                    "res_manifest JSON error at byte {}: {}",
                    self.pos,
                    msg.into()
                ),
            )
        }

        fn parse_value(&mut self) -> Result<JsonValue, LinkError> {
            self.skip_ws();
            match self.peek() {
                Some(b'{') => self.parse_object(),
                Some(b'[') => self.parse_array(),
                Some(b'"') => self.parse_string().map(JsonValue::Str),
                Some(b'-' | b'0'..=b'9') => self.parse_int(),
                Some(b't') if self.bytes[self.pos..].starts_with(b"true") => {
                    self.pos += 4;
                    Ok(JsonValue::Bool(true))
                }
                Some(b'f') if self.bytes[self.pos..].starts_with(b"false") => {
                    self.pos += 5;
                    Ok(JsonValue::Bool(false))
                }
                Some(b'n') if self.bytes[self.pos..].starts_with(b"null") => {
                    self.pos += 4;
                    Ok(JsonValue::Null)
                }
                Some(b) => Err(self.err(format!("unexpected byte 0x{b:02x}"))),
                None => Err(self.err("unexpected end of JSON input")),
            }
        }

        fn parse_object(&mut self) -> Result<JsonValue, LinkError> {
            self.pos += 1; // '{'
            let mut pairs = Vec::new();
            self.skip_ws();
            if self.peek() == Some(b'}') {
                self.pos += 1;
                return Ok(JsonValue::Object(pairs));
            }
            loop {
                self.skip_ws();
                if self.peek() != Some(b'"') {
                    return Err(self.err("expected string key in JSON object"));
                }
                let key = self.parse_string()?;
                self.skip_ws();
                if self.peek() != Some(b':') {
                    return Err(self.err("expected ':' after JSON object key"));
                }
                self.pos += 1;
                let val = self.parse_value()?;
                pairs.push((key, val));
                self.skip_ws();
                match self.peek() {
                    Some(b',') => self.pos += 1,
                    Some(b'}') => {
                        self.pos += 1;
                        return Ok(JsonValue::Object(pairs));
                    }
                    _ => return Err(self.err("expected ',' or '}' in JSON object")),
                }
            }
        }

        fn parse_array(&mut self) -> Result<JsonValue, LinkError> {
            self.pos += 1; // '['
            let mut items = Vec::new();
            self.skip_ws();
            if self.peek() == Some(b']') {
                self.pos += 1;
                return Ok(JsonValue::Array(items));
            }
            loop {
                let val = self.parse_value()?;
                items.push(val);
                self.skip_ws();
                match self.peek() {
                    Some(b',') => self.pos += 1,
                    Some(b']') => {
                        self.pos += 1;
                        return Ok(JsonValue::Array(items));
                    }
                    _ => return Err(self.err("expected ',' or ']' in JSON array")),
                }
            }
        }

        fn parse_string(&mut self) -> Result<String, LinkError> {
            self.pos += 1; // '"'
            let mut out = String::new();
            while self.pos < self.bytes.len() {
                let b = self.bytes[self.pos];
                self.pos += 1;
                if b == b'"' {
                    return Ok(out);
                }
                if b == b'\\' {
                    if self.pos >= self.bytes.len() {
                        return Err(self.err("unterminated escape sequence"));
                    }
                    let esc = self.bytes[self.pos];
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{0008}'),
                        b'f' => out.push('\u{000C}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            if self.pos + 4 > self.bytes.len() {
                                return Err(self.err("truncated \\uXXXX escape"));
                            }
                            let hex = std::str::from_utf8(&self.bytes[self.pos..self.pos + 4])
                                .map_err(|_| self.err("invalid UTF-8 in \\uXXXX"))?;
                            let code = u32::from_str_radix(hex, 16)
                                .map_err(|_| self.err("invalid hex in \\uXXXX"))?;
                            self.pos += 4;
                            let ch = char::from_u32(code)
                                .ok_or_else(|| self.err("invalid Unicode scalar in \\uXXXX"))?;
                            out.push(ch);
                        }
                        other => {
                            return Err(self.err(format!("unsupported escape \\{}", other as char)));
                        }
                    }
                    continue;
                }
                if b < 0x80 {
                    out.push(b as char);
                } else {
                    // Decode UTF-8 multi-byte character starting at self.pos - 1.
                    let start = self.pos - 1;
                    let s = std::str::from_utf8(&self.bytes[start..])
                        .map_err(|_| self.err("invalid UTF-8 in JSON string"))?;
                    let ch = s.chars().next().ok_or_else(|| self.err("unexpected EOF"))?;
                    out.push(ch);
                    self.pos = start + ch.len_utf8();
                }
            }
            Err(self.err("unterminated JSON string"))
        }

        fn parse_int(&mut self) -> Result<JsonValue, LinkError> {
            let start = self.pos;
            if self.peek() == Some(b'-') {
                self.pos += 1;
            }
            while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                self.pos += 1;
            }
            let text = std::str::from_utf8(&self.bytes[start..self.pos])
                .map_err(|_| self.err("invalid integer"))?;
            let n = text
                .parse::<i64>()
                .map_err(|_| self.err(format!("invalid integer '{text}'")))?;
            Ok(JsonValue::Int(n))
        }
    }

    let mut p = Parser {
        bytes: src.as_bytes(),
        pos: 0,
    };
    let val = p.parse_value()?;
    p.skip_ws();
    if p.pos != p.bytes.len() {
        return Err(p.err("trailing characters after JSON root value"));
    }
    Ok(val)
}

// ============================================================================
// 3. Pure-Rust Win16 Resource Compiler (`res_manifest.json`)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum ResourceId {
    Int(u16),
    Name(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompiledResource {
    pub res_type: ResourceId,
    pub res_id: ResourceId,
    pub flags: u16,
    pub data: Vec<u8>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VersionSpec {
    pub file_version: [u16; 4],
    pub product_version: [u16; 4],
    pub file_flags_mask: u32,
    pub file_flags: u32,
    pub file_os: u32,
    pub file_type: u32,
    pub file_subtype: u32,
    pub lang: u16,
    pub codepage: u16,
    pub strings: Vec<(String, String)>,
}

/// Encodes a Unicode string into Windows-1252 / Latin-1 ANSI bytes for Win16 resources.
fn encode_ansi_bytes(s: &str) -> Vec<u8> {
    s.chars()
        .map(|c| match c as u32 {
            0x00..=0xFF => c as u8,
            0x2122 => b' ', // TM fallback if present as Unicode
            _ => b'?',
        })
        .collect()
}

fn pad4(buf: &mut Vec<u8>) {
    while !buf.len().is_multiple_of(4) {
        buf.push(0);
    }
}

fn write_ver_node(key: &str, value: &[u8], children: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&0u16.to_le_bytes()); // wLength placeholder
    out.extend_from_slice(&(value.len() as u16).to_le_bytes());
    out.extend_from_slice(&encode_ansi_bytes(key));
    out.push(0);
    pad4(&mut out);
    out.extend_from_slice(value);
    for (idx, child) in children.iter().enumerate() {
        pad4(&mut out);
        out.extend_from_slice(child);
        if idx + 1 < children.len() {
            pad4(&mut out);
        }
    }
    let len = out.len() as u16;
    out[0..2].copy_from_slice(&len.to_le_bytes());
    out
}

/// Builds an authentic Windows 3.1 ANSI `VS_VERSION_INFO` binary payload.
pub fn build_win16_version_info(spec: &VersionSpec) -> Vec<u8> {
    let mut fixed = Vec::with_capacity(52);
    let fv_ms = ((spec.file_version[0] as u32) << 16) | (spec.file_version[1] as u32);
    let fv_ls = ((spec.file_version[2] as u32) << 16) | (spec.file_version[3] as u32);
    let pv_ms = ((spec.product_version[0] as u32) << 16) | (spec.product_version[1] as u32);
    let pv_ls = ((spec.product_version[2] as u32) << 16) | (spec.product_version[3] as u32);
    for w in [
        0xFEEF_04BDu32, // VS_FFI_SIGNATURE
        0x0001_0000u32, // VS_FFI_STRUCVERSION
        fv_ms,
        fv_ls,
        pv_ms,
        pv_ls,
        spec.file_flags_mask,
        spec.file_flags,
        spec.file_os,
        spec.file_type,
        spec.file_subtype,
        0u32, // dwFileDateMS
        0u32, // dwFileDateLS
    ] {
        fixed.extend_from_slice(&w.to_le_bytes());
    }

    let mut children = Vec::new();
    if !spec.strings.is_empty() {
        let mut str_nodes = Vec::with_capacity(spec.strings.len());
        for (k, v) in &spec.strings {
            let mut val_bytes = encode_ansi_bytes(v);
            val_bytes.push(0);
            str_nodes.push(write_ver_node(k, &val_bytes, &[]));
        }
        let lang_cp_key = format!("{:04X}{:04X}", spec.lang, spec.codepage);
        let lang_node = write_ver_node(&lang_cp_key, &[], &str_nodes);
        let sfi_node = write_ver_node("StringFileInfo", &[], &[lang_node]);
        children.push(sfi_node);
    }

    let mut trans_val = Vec::with_capacity(4);
    trans_val.extend_from_slice(&spec.lang.to_le_bytes());
    trans_val.extend_from_slice(&spec.codepage.to_le_bytes());
    let trans_node = write_ver_node("Translation", &trans_val, &[]);
    let vfi_node = write_ver_node("VarFileInfo", &[], &[trans_node]);
    children.push(vfi_node);

    write_ver_node("VS_VERSION_INFO", &fixed, &children)
}

/// Wraps a `VS_VERSION_INFO` payload in a Win16 `.RES` binary record (used by `LE` VxD `winresoff`).
pub fn build_win16_version_res_record(spec: &VersionSpec) -> Vec<u8> {
    let payload = build_win16_version_info(spec);
    let mut rec = Vec::with_capacity(12 + payload.len());
    // Type: RT_VERSION (16) -> 0xFF, u16(16)
    rec.push(0xFF);
    rec.extend_from_slice(&RT_VERSION.to_le_bytes());
    // Name: ID 1 -> 0xFF, u16(1)
    rec.push(0xFF);
    rec.extend_from_slice(&1u16.to_le_bytes());
    // Flags: MOVEABLE | PURE
    rec.extend_from_slice(&(SEG_FLAG_MOVEABLE | SEG_FLAG_PURE).to_le_bytes());
    // Payload length (u32) + payload bytes
    rec.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    rec.extend_from_slice(&payload);
    rec
}

fn parse_res_flags(entry: &JsonValue) -> Result<u16, LinkError> {
    let Some(arr) = entry.get("flags") else {
        return Ok(SEG_FLAG_MOVEABLE | SEG_FLAG_PURE | SEG_FLAG_DISCARDABLE | SEG_FLAG_DPL3);
    };
    let items = arr
        .as_array()
        .ok_or_else(|| LinkError::new(43, "resource 'flags' must be an array of strings"))?;
    // Start with PURE + DPL3; default MOVEABLE unless FIXED is explicitly requested.
    let mut flags = SEG_FLAG_PURE | SEG_FLAG_DPL3;
    let mut saw_fixed = false;
    let mut saw_moveable = false;
    for item in items {
        let s = item
            .as_str()
            .ok_or_else(|| LinkError::new(43, "resource flag must be a string"))?;
        match s.to_ascii_uppercase().as_str() {
            "PRELOAD" => flags |= SEG_FLAG_PRELOAD,
            "LOADONCALL" => flags &= !SEG_FLAG_PRELOAD,
            "FIXED" => {
                saw_fixed = true;
                flags &= !SEG_FLAG_MOVEABLE;
            }
            "MOVEABLE" | "MOVABLE" => {
                saw_moveable = true;
                flags |= SEG_FLAG_MOVEABLE;
            }
            "DISCARDABLE" => flags |= SEG_FLAG_DISCARDABLE,
            "NONDISCARDABLE" => flags &= !SEG_FLAG_DISCARDABLE,
            "PURE" | "SHARED" => flags |= SEG_FLAG_PURE,
            "IMPURE" => flags &= !SEG_FLAG_PURE,
            other => {
                return Err(LinkError::new(
                    43,
                    format!("unknown Win16 resource flag '{other}'"),
                ));
            }
        }
    }
    if !saw_fixed && !saw_moveable {
        flags |= SEG_FLAG_MOVEABLE;
    }
    Ok(flags)
}

fn parse_entry_id(entry: &JsonValue, context: &str) -> Result<ResourceId, LinkError> {
    if let Some(v) = entry.get("id") {
        let id = v
            .as_u16()
            .ok_or_else(|| LinkError::new(43, format!("{context}: 'id' must be a u16 integer")))?;
        if id == 0 {
            return Err(LinkError::new(
                43,
                format!("{context}: resource 'id' cannot be 0"),
            ));
        }
        return Ok(ResourceId::Int(id));
    }
    if let Some(v) = entry.get("name") {
        let name = v
            .as_str()
            .ok_or_else(|| LinkError::new(43, format!("{context}: 'name' must be a string")))?;
        if name.is_empty() || name.len() > 255 {
            return Err(LinkError::new(
                43,
                format!("{context}: invalid resource name '{name}'"),
            ));
        }
        return Ok(ResourceId::Name(name.to_ascii_uppercase()));
    }
    Err(LinkError::new(
        43,
        format!("{context}: missing 'id' or 'name'"),
    ))
}

fn parse_version_spec(v: &JsonValue) -> Result<VersionSpec, LinkError> {
    let parse_ver4 = |key: &str| -> Result<[u16; 4], LinkError> {
        let arr = v.get(key).and_then(JsonValue::as_array).ok_or_else(|| {
            LinkError::new(43, format!("version.{key} must be a 4-element u16 array"))
        })?;
        if arr.len() != 4 {
            return Err(LinkError::new(
                43,
                format!("version.{key} must have exactly 4 elements"),
            ));
        }
        let mut out = [0u16; 4];
        for (i, elem) in arr.iter().enumerate() {
            out[i] = elem
                .as_u16()
                .ok_or_else(|| LinkError::new(43, format!("version.{key}[{i}] must be a u16")))?;
        }
        Ok(out)
    };

    let file_version = parse_ver4("file_version")?;
    let product_version = if v.get("product_version").is_some() {
        parse_ver4("product_version")?
    } else {
        file_version
    };
    let file_flags_mask = v
        .get("file_flags_mask")
        .and_then(JsonValue::as_u32)
        .unwrap_or(0x3F);
    let file_flags = v.get("file_flags").and_then(JsonValue::as_u32).unwrap_or(0);
    let file_os = v
        .get("file_os")
        .and_then(JsonValue::as_u32)
        .unwrap_or(0x0001_0001); // VOS_DOS_WINDOWS16
    let file_type = v.get("file_type").and_then(JsonValue::as_u32).unwrap_or(3); // VFT_DRV
    let file_subtype = v
        .get("file_subtype")
        .and_then(JsonValue::as_u32)
        .unwrap_or(0);
    let lang = v.get("lang").and_then(JsonValue::as_u16).unwrap_or(0x0409);
    let codepage = v
        .get("codepage")
        .and_then(JsonValue::as_u16)
        .unwrap_or(1252);

    let mut strings = Vec::new();
    if let Some(obj) = v.get("strings") {
        let pairs = obj
            .as_object()
            .ok_or_else(|| LinkError::new(43, "version.strings must be a JSON object"))?;
        for (k, val) in pairs {
            let s = val.as_str().ok_or_else(|| {
                LinkError::new(43, format!("version.strings['{k}'] must be a string"))
            })?;
            strings.push((k.clone(), s.to_string()));
        }
    }

    Ok(VersionSpec {
        file_version,
        product_version,
        file_flags_mask,
        file_flags,
        file_os,
        file_type,
        file_subtype,
        lang,
        codepage,
        strings,
    })
}

/// Parses just the optional `version` block of a `res_manifest.json` file (used by `win386_le`).
pub fn parse_manifest_version(manifest_path: &Path) -> Result<Option<VersionSpec>, LinkError> {
    let text = fs::read_to_string(manifest_path).map_err(|e| {
        LinkError::new(
            11,
            format!(
                "cannot read res_manifest '{}': {e}",
                manifest_path.display()
            ),
        )
    })?;
    let root = parse_json(&text)?;
    match root.get("version") {
        Some(v) => parse_version_spec(v).map(Some),
        None => Ok(None),
    }
}

/// Compiles a `res_manifest.json` file into Win16 NE `CompiledResource` entries.
pub fn compile_res_manifest(manifest_path: &Path) -> Result<Vec<CompiledResource>, LinkError> {
    let text = fs::read_to_string(manifest_path).map_err(|e| {
        LinkError::new(
            11,
            format!(
                "cannot read res_manifest '{}': {e}",
                manifest_path.display()
            ),
        )
    })?;
    let manifest_dir = manifest_path.parent().unwrap_or_else(|| Path::new("."));
    compile_res_manifest_str(&text, manifest_dir)
}

pub fn compile_res_manifest_str(
    json_src: &str,
    manifest_dir: &Path,
) -> Result<Vec<CompiledResource>, LinkError> {
    let root = parse_json(json_src)?;
    if root.as_object().is_none() {
        return Err(LinkError::new(
            43,
            "res_manifest root must be a JSON object",
        ));
    }
    let base_dir: PathBuf = match root.get("base_dir").and_then(JsonValue::as_str) {
        Some(rel) => manifest_dir.join(rel),
        None => manifest_dir.to_path_buf(),
    };

    let mut out = Vec::new();
    let mut next_cursor_id: u16 = 1;
    let mut next_icon_id: u16 = 1;

    // 1. Cursors (.cur -> RT_CURSOR + RT_GROUP_CURSOR)
    if let Some(cursors) = root.get("cursors") {
        let items = cursors
            .as_array()
            .ok_or_else(|| LinkError::new(43, "'cursors' must be a JSON array"))?;
        for entry in items {
            let group_id = parse_entry_id(entry, "cursor")?;
            let flags = parse_res_flags(entry)?;
            let rel_path = entry
                .get("path")
                .and_then(JsonValue::as_str)
                .ok_or_else(|| LinkError::new(43, "cursor entry missing 'path'"))?;
            let full = base_dir.join(rel_path);
            let raw = fs::read(&full).map_err(|e| {
                LinkError::new(11, format!("cannot read cursor '{}': {e}", full.display()))
            })?;
            compile_cur_or_ico(
                &raw,
                true,
                group_id,
                flags,
                &mut next_cursor_id,
                &mut out,
                &full,
            )?;
        }
    }

    // 2. Icons (.ico -> RT_ICON + RT_GROUP_ICON)
    if let Some(icons) = root.get("icons") {
        let items = icons
            .as_array()
            .ok_or_else(|| LinkError::new(43, "'icons' must be a JSON array"))?;
        for entry in items {
            let group_id = parse_entry_id(entry, "icon")?;
            let flags = parse_res_flags(entry)?;
            let rel_path = entry
                .get("path")
                .and_then(JsonValue::as_str)
                .ok_or_else(|| LinkError::new(43, "icon entry missing 'path'"))?;
            let full = base_dir.join(rel_path);
            let raw = fs::read(&full).map_err(|e| {
                LinkError::new(11, format!("cannot read icon '{}': {e}", full.display()))
            })?;
            compile_cur_or_ico(
                &raw,
                false,
                group_id,
                flags,
                &mut next_icon_id,
                &mut out,
                &full,
            )?;
        }
    }

    // 3. Bitmaps (.bmp stripping 14-byte BITMAPFILEHEADER -> RT_BITMAP)
    if let Some(bitmaps) = root.get("bitmaps") {
        let items = bitmaps
            .as_array()
            .ok_or_else(|| LinkError::new(43, "'bitmaps' must be a JSON array"))?;
        for entry in items {
            let res_id = parse_entry_id(entry, "bitmap")?;
            let flags = parse_res_flags(entry)?;
            let rel_path = entry
                .get("path")
                .and_then(JsonValue::as_str)
                .ok_or_else(|| LinkError::new(43, "bitmap entry missing 'path'"))?;
            let full = base_dir.join(rel_path);
            let raw = fs::read(&full).map_err(|e| {
                LinkError::new(11, format!("cannot read bitmap '{}': {e}", full.display()))
            })?;
            let dib = if raw.len() >= 14 && &raw[0..2] == b"BM" {
                raw[14..].to_vec()
            } else {
                raw
            };
            if dib.is_empty() {
                return Err(LinkError::new(
                    43,
                    format!("bitmap '{}' has empty DIB payload", full.display()),
                ));
            }
            out.push(CompiledResource {
                res_type: ResourceId::Int(RT_BITMAP),
                res_id,
                flags,
                data: dib,
            });
        }
    }

    // 4. OEMBIN shorthand (custom type "OEMBIN")
    if let Some(oembins) = root.get("oembin") {
        let items = oembins
            .as_array()
            .ok_or_else(|| LinkError::new(43, "'oembin' must be a JSON array"))?;
        for entry in items {
            let res_id = parse_entry_id(entry, "oembin")?;
            let flags = parse_res_flags(entry)?;
            let rel_path = entry
                .get("path")
                .and_then(JsonValue::as_str)
                .ok_or_else(|| LinkError::new(43, "oembin entry missing 'path'"))?;
            let full = base_dir.join(rel_path);
            let data = fs::read(&full).map_err(|e| {
                LinkError::new(11, format!("cannot read oembin '{}': {e}", full.display()))
            })?;
            out.push(CompiledResource {
                res_type: ResourceId::Name("OEMBIN".into()),
                res_id,
                flags,
                data,
            });
        }
    }

    // 5. Generic custom/raw resources (`type` = integer or string)
    if let Some(raws) = root.get("raw") {
        let items = raws
            .as_array()
            .ok_or_else(|| LinkError::new(43, "'raw' must be a JSON array"))?;
        for entry in items {
            let res_type = match entry.get("type") {
                Some(JsonValue::Int(n)) => {
                    let id = u16::try_from(*n).map_err(|_| {
                        LinkError::new(43, "raw resource numeric 'type' must fit in u16")
                    })?;
                    if id == 0 {
                        return Err(LinkError::new(43, "raw resource 'type' cannot be 0"));
                    }
                    ResourceId::Int(id)
                }
                Some(JsonValue::Str(s)) => {
                    if s.is_empty() || s.len() > 255 {
                        return Err(LinkError::new(43, "raw resource 'type' string invalid"));
                    }
                    ResourceId::Name(s.to_ascii_uppercase())
                }
                _ => {
                    return Err(LinkError::new(
                        43,
                        "raw resource entry requires 'type' (string or u16)",
                    ));
                }
            };
            let res_id = parse_entry_id(entry, "raw")?;
            let flags = parse_res_flags(entry)?;
            let rel_path = entry
                .get("path")
                .and_then(JsonValue::as_str)
                .ok_or_else(|| LinkError::new(43, "raw entry missing 'path'"))?;
            let full = base_dir.join(rel_path);
            let data = fs::read(&full).map_err(|e| {
                LinkError::new(
                    11,
                    format!("cannot read raw resource '{}': {e}", full.display()),
                )
            })?;
            out.push(CompiledResource {
                res_type,
                res_id,
                flags,
                data,
            });
        }
    }

    // 6. String Table (`strings` -> RT_STRING 16-entry Pascal-counted ANSI bundles)
    if let Some(strings) = root.get("strings") {
        let items = strings
            .as_array()
            .ok_or_else(|| LinkError::new(43, "'strings' must be a JSON array"))?;
        let mut bundles: BTreeMap<u16, [Option<Vec<u8>>; 16]> = BTreeMap::new();
        for entry in items {
            let id = entry
                .get("id")
                .and_then(JsonValue::as_u16)
                .ok_or_else(|| LinkError::new(43, "string entry missing u16 'id'"))?;
            let val = entry
                .get("value")
                .and_then(JsonValue::as_str)
                .ok_or_else(|| LinkError::new(43, "string entry missing 'value'"))?;
            let ansi = encode_ansi_bytes(val);
            if ansi.len() > 255 {
                return Err(LinkError::new(
                    43,
                    format!("Win16 RT_STRING id={id} exceeds 255 ANSI bytes"),
                ));
            }
            let bundle_id = (id / 16) + 1;
            let slot = (id % 16) as usize;
            let table = bundles
                .entry(bundle_id)
                .or_insert_with(|| std::array::from_fn(|_| None));
            table[slot] = Some(ansi);
        }
        for (bundle_id, slots) in bundles {
            let mut payload = Vec::new();
            for slot in slots {
                match slot {
                    Some(bytes) => {
                        payload.push(bytes.len() as u8);
                        payload.extend_from_slice(&bytes);
                    }
                    None => payload.push(0),
                }
            }
            out.push(CompiledResource {
                res_type: ResourceId::Int(RT_STRING),
                res_id: ResourceId::Int(bundle_id),
                flags: SEG_FLAG_MOVEABLE | SEG_FLAG_PURE | SEG_FLAG_DISCARDABLE | SEG_FLAG_DPL3,
                data: payload,
            });
        }
    }

    // 7. VS_VERSION_INFO (`version` -> RT_VERSION ID 1)
    if let Some(ver_val) = root.get("version") {
        let spec = parse_version_spec(ver_val)?;
        let payload = build_win16_version_info(&spec);
        out.push(CompiledResource {
            res_type: ResourceId::Int(RT_VERSION),
            res_id: ResourceId::Int(1),
            flags: SEG_FLAG_MOVEABLE | SEG_FLAG_PURE | SEG_FLAG_DPL3,
            data: payload,
        });
    }

    Ok(out)
}

fn compile_cur_or_ico(
    raw: &[u8],
    is_cursor: bool,
    group_id: ResourceId,
    flags: u16,
    next_item_id: &mut u16,
    out: &mut Vec<CompiledResource>,
    path: &Path,
) -> Result<(), LinkError> {
    if raw.len() < 6 {
        return Err(LinkError::new(
            43,
            format!("'{}': truncated ICO/CUR header", path.display()),
        ));
    }
    let reserved = u16::from_le_bytes([raw[0], raw[1]]);
    let img_type = u16::from_le_bytes([raw[2], raw[3]]);
    let count = u16::from_le_bytes([raw[4], raw[5]]) as usize;
    let expected_type = if is_cursor { 2 } else { 1 };
    if reserved != 0 || img_type != expected_type || count == 0 {
        return Err(LinkError::new(
            43,
            format!(
                "'{}': invalid {} header (reserved={reserved}, type={img_type}, count={count})",
                path.display(),
                if is_cursor { "CUR" } else { "ICO" }
            ),
        ));
    }
    if 6 + count * 16 > raw.len() {
        return Err(LinkError::new(
            43,
            format!("'{}': truncated ICO/CUR directory", path.display()),
        ));
    }

    // NEWHEADER (6 bytes) + count * RESDIR (14 bytes each)
    let mut group_bytes = Vec::with_capacity(6 + count * 14);
    group_bytes.extend_from_slice(&0u16.to_le_bytes());
    group_bytes.extend_from_slice(&expected_type.to_le_bytes());
    group_bytes.extend_from_slice(&(count as u16).to_le_bytes());

    for idx in 0..count {
        let off = 6 + idx * 16;
        let b_width = raw[off];
        let b_height = raw[off + 1];
        let b_color_count = raw[off + 2];
        let w_field4 = u16::from_le_bytes([raw[off + 4], raw[off + 5]]); // xHotspot or planes
        let w_field6 = u16::from_le_bytes([raw[off + 6], raw[off + 7]]); // yHotspot or bitcount
        let dw_bytes =
            u32::from_le_bytes([raw[off + 8], raw[off + 9], raw[off + 10], raw[off + 11]]) as usize;
        let dw_offset =
            u32::from_le_bytes([raw[off + 12], raw[off + 13], raw[off + 14], raw[off + 15]])
                as usize;
        if dw_offset
            .checked_add(dw_bytes)
            .is_none_or(|end| end > raw.len())
        {
            return Err(LinkError::new(
                43,
                format!("'{}': image entry #{idx} exceeds file size", path.display()),
            ));
        }
        let img = &raw[dw_offset..dw_offset + dw_bytes];
        // Inspect BITMAPINFOHEADER if present (40 bytes) to get authentic planes/bitcount/height.
        let (dib_planes, dib_bitcount, dib_width, dib_height) =
            if img.len() >= 16 && u32::from_le_bytes([img[0], img[1], img[2], img[3]]) >= 40 {
                let w = u32::from_le_bytes([img[4], img[5], img[6], img[7]]) as u16;
                let h = u32::from_le_bytes([img[8], img[9], img[10], img[11]]) as u16;
                let planes = u16::from_le_bytes([img[12], img[13]]);
                let bpp = u16::from_le_bytes([img[14], img[15]]);
                (planes.max(1), bpp.max(1), w, h)
            } else {
                (
                    if is_cursor { 1 } else { w_field4.max(1) },
                    if is_cursor { 1 } else { w_field6.max(1) },
                    u16::from(b_width),
                    u16::from(b_height) * 2,
                )
            };

        let item_id = *next_item_id;
        *next_item_id = next_item_id
            .checked_add(1)
            .ok_or_else(|| LinkError::new(53, "cursor/icon resource ID overflow"))?;

        if is_cursor {
            // RT_CURSOR payload = [wXHotspot: u16, wYHotspot: u16, DIB image...]
            let mut cur_payload = Vec::with_capacity(4 + img.len());
            cur_payload.extend_from_slice(&w_field4.to_le_bytes());
            cur_payload.extend_from_slice(&w_field6.to_le_bytes());
            cur_payload.extend_from_slice(img);
            let res_bytes = cur_payload.len() as u32;
            out.push(CompiledResource {
                res_type: ResourceId::Int(RT_CURSOR),
                res_id: ResourceId::Int(item_id),
                flags,
                data: cur_payload,
            });
            // RT_GROUP_CURSOR RESDIR (14 bytes): wWidth, wHeight(2x), wPlanes, wBitCount, dwBytesInRes, wId
            group_bytes.extend_from_slice(&dib_width.to_le_bytes());
            group_bytes.extend_from_slice(&dib_height.to_le_bytes());
            group_bytes.extend_from_slice(&dib_planes.to_le_bytes());
            group_bytes.extend_from_slice(&dib_bitcount.to_le_bytes());
            group_bytes.extend_from_slice(&res_bytes.to_le_bytes());
            group_bytes.extend_from_slice(&item_id.to_le_bytes());
        } else {
            let res_bytes = img.len() as u32;
            out.push(CompiledResource {
                res_type: ResourceId::Int(RT_ICON),
                res_id: ResourceId::Int(item_id),
                flags,
                data: img.to_vec(),
            });
            // RT_GROUP_ICON RESDIR (14 bytes): bWidth, bHeight, bColorCount, bReserved, wPlanes, wBitCount, dwBytesInRes, wId
            group_bytes.push(b_width);
            group_bytes.push(b_height);
            group_bytes.push(b_color_count);
            group_bytes.push(0);
            group_bytes.extend_from_slice(&dib_planes.to_le_bytes());
            group_bytes.extend_from_slice(&dib_bitcount.to_le_bytes());
            group_bytes.extend_from_slice(&res_bytes.to_le_bytes());
            group_bytes.extend_from_slice(&item_id.to_le_bytes());
        }
    }

    out.push(CompiledResource {
        res_type: ResourceId::Int(if is_cursor {
            RT_GROUP_CURSOR
        } else {
            RT_GROUP_ICON
        }),
        res_id: group_id,
        flags,
        data: group_bytes,
    });
    Ok(())
}

// ============================================================================
// 4. Win16 `NE` Linker Engine
// ============================================================================

#[derive(Debug, Clone, Default)]
pub struct NeLinkOptions {
    pub gc: bool,
    pub icf: IcfMode,
    pub show_stats: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NeLinkStats {
    pub module_name: String,
    pub code_segments: usize,
    pub total_code_bytes: usize,
    pub relaxed_calls: usize,
    pub gc_dropped_atoms: usize,
    pub icf_code_funcs: usize,
    pub icf_code_bytes: usize,
    pub icf_rodata_items: usize,
    pub icf_rodata_bytes: usize,
    pub thunk_bytes: usize,
    pub dgroup_init_bytes: usize,
    pub dgroup_total_bytes: usize,
    pub export_count: usize,
    pub import_module_count: usize,
    pub resource_count: usize,
    pub reloc_count: usize,
    pub output_bytes: usize,
}

impl std::fmt::Display for NeLinkStats {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "rust16-link NE '{}': {} code segs ({} B, relaxed_calls={}, icf_code={} fns/{} B, icf_rodata={} items/{} B, gc_dropped={}), THUNK={} B, DGROUP={} B init / {} B total, {} exports, {} import mods, {} resources, {} relocs, output={} B",
            self.module_name,
            self.code_segments,
            self.total_code_bytes,
            self.relaxed_calls,
            self.icf_code_funcs,
            self.icf_code_bytes,
            self.icf_rodata_items,
            self.icf_rodata_bytes,
            self.gc_dropped_atoms,
            self.thunk_bytes,
            self.dgroup_init_bytes,
            self.dgroup_total_bytes,
            self.export_count,
            self.import_module_count,
            self.resource_count,
            self.reloc_count,
            self.output_bytes
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum NeSymLoc {
    Code { seg_idx: u8, offset: u16 },
    Dgroup { offset: u16 },
}

#[derive(Debug, Clone)]
struct NeSymEntry {
    loc: NeSymLoc,
    source_name: String,
    is_weak: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NeRelocRecord {
    pub source_type: u8,
    pub flags: u8,
    pub source_offset: u16,
    pub target: NeRelocTarget,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NeRelocTarget {
    InternalRef { seg_num: u8, offset: u16 },
    ImportOrdinal { mod_idx: u16, ordinal: u16 },
    ImportName { mod_idx: u16, name_offset: u16 },
}

struct BuiltSegment {
    flags: u16,
    data: Vec<u8>,
    min_alloc: usize,
    relocs: Vec<NeRelocRecord>,
}

/// Links OMF-86 `.obj` files, a `.DEF` file, and an optional `res_manifest.json` into a Win16 `NE` DLL.
pub fn link_ne_files(
    input_paths: &[String],
    def_path: &str,
    res_manifest_path: Option<&str>,
    output_path: &str,
    opts: &NeLinkOptions,
) -> Result<NeLinkStats, LinkError> {
    if input_paths.is_empty() {
        return Err(LinkError::new(
            43,
            "--ne requires at least one OMF .obj input",
        ));
    }
    let def_text = fs::read_to_string(def_path)
        .map_err(|e| LinkError::new(11, format!("cannot read .DEF '{def_path}': {e}")))?;
    let def = parse_def(&def_text)?;
    let resources = match res_manifest_path {
        Some(path) => compile_res_manifest(Path::new(path))?,
        None => Vec::new(),
    };

    let mut objects = Vec::with_capacity(input_paths.len());
    for path in input_paths {
        let bytes =
            fs::read(path).map_err(|e| LinkError::new(11, format!("cannot read '{path}': {e}")))?;
        let parsed =
            host_omf::decode(&bytes, path).map_err(|e| LinkError::new(e.code, e.message))?;
        objects.push(parsed);
    }

    let (ne_bytes, stats) = link_ne_objects(&objects, &def, &resources, opts)?;
    fs::write(Path::new(output_path), &ne_bytes)
        .map_err(|e| LinkError::new(13, format!("cannot write NE output '{output_path}': {e}")))?;
    Ok(stats)
}

fn align_up(v: usize, align: usize) -> usize {
    let a = align.max(1);
    (v + a - 1) & !(a - 1)
}

fn insert_ne_public(
    symtab: &mut HashMap<String, NeSymEntry>,
    name: &str,
    loc: NeSymLoc,
    source_name: &str,
    is_weak: bool,
) -> Result<(), LinkError> {
    if let Some(prev) = symtab.get(name) {
        if !prev.is_weak && !is_weak {
            return Err(LinkError::new(
                56,
                format!(
                    "duplicate public symbol '{name}' defined in both '{}' and '{source_name}'",
                    prev.source_name
                ),
            ));
        }
        if !prev.is_weak && is_weak {
            return Ok(());
        }
    }
    symtab.insert(
        name.to_string(),
        NeSymEntry {
            loc,
            source_name: source_name.to_string(),
            is_weak,
        },
    );
    Ok(())
}

/// Core in-memory Win16 `NE` linker.
pub fn link_ne_objects(
    objects: &[ParsedObject],
    def: &DefFile,
    resources: &[CompiledResource],
    opts: &NeLinkOptions,
) -> Result<(Vec<u8>, NeLinkStats), LinkError> {
    // 0. Split extended objects into per-function (when COMENT 0xA4 is set) & per-RODATA/DATA/BSS
    //    atoms, run strong-preferring reachability GC, and run iterative fixed-point ICF + RODATA dedup!
    let split = host_omf::split_into_atoms(objects);
    let (after_gc, gc_dropped_atoms): (Vec<ParsedObject>, usize) = if opts.gc {
        let mut root_owned: Vec<String> = Vec::with_capacity(def.exports.len() * 2 + 4);
        for exp in &def.exports {
            root_owned.push(exp.internal_name.clone());
            root_owned.push(format!("_{}", exp.internal_name));
        }
        for entry in ["LibMain", "_LibMain", "DllEntry", "_start"] {
            root_owned.push(entry.into());
        }
        let root_refs: Vec<&str> = root_owned.iter().map(String::as_str).collect();
        host_omf::gc_link_inputs(split, &root_refs)
    } else {
        (split, 0)
    };

    let mut protected_code: BTreeSet<String> = ["LibMain", "_LibMain", "DllEntry", "_start"]
        .into_iter()
        .map(String::from)
        .collect();
    if opts.icf == IcfMode::Safe {
        // Under Safe ICF, keep exported entry points distinct so `GetProcAddress` addresses never collide.
        for exp in &def.exports {
            protected_code.insert(exp.internal_name.clone());
            protected_code.insert(format!("_{}", exp.internal_name));
        }
    }
    let (folded_atoms, icf_stats) =
        host_omf::fold_identical_atoms(after_gc, opts.icf, &protected_code);
    let active_refs: Vec<&ParsedObject> = folded_atoms.iter().collect();

    // Build import lookup table + Module Reference / Imported Names tables.
    let mut import_map: HashMap<String, (u16, DefImportTarget)> = HashMap::new();
    let mut mod_indices: BTreeMap<String, u16> = BTreeMap::new();
    let mut mod_order: Vec<String> = Vec::new();
    for imp in &def.imports {
        let mod_idx = if let Some(&existing) = mod_indices.get(&imp.module_name) {
            existing
        } else {
            let next = (mod_order.len() + 1) as u16;
            mod_indices.insert(imp.module_name.clone(), next);
            mod_order.push(imp.module_name.clone());
            next
        };
        import_map.insert(imp.local_name.clone(), (mod_idx, imp.target.clone()));
    }

    // Imported Names Table starts with 0x00 (empty string at offset 0).
    let mut imp_names_tab: Vec<u8> = vec![0];
    let mut mod_name_offsets: Vec<u16> = Vec::with_capacity(mod_order.len());
    for m in &mod_order {
        let ofs = imp_names_tab.len() as u16;
        mod_name_offsets.push(ofs);
        if m.len() > 255 {
            return Err(LinkError::new(
                43,
                format!("imported module name '{m}' exceeds 255 bytes"),
            ));
        }
        imp_names_tab.push(m.len() as u8);
        imp_names_tab.extend_from_slice(m.as_bytes());
    }
    let mut imported_proc_offsets: HashMap<String, u16> = HashMap::new();
    let mut intern_imp_name = |name: &str| -> Result<u16, LinkError> {
        let upper = name.to_ascii_uppercase();
        if let Some(&ofs) = imported_proc_offsets.get(&upper) {
            return Ok(ofs);
        }
        let ofs = u16::try_from(imp_names_tab.len())
            .map_err(|_| LinkError::new(53, "NE Imported Names Table exceeds 64 KiB"))?;
        if upper.len() > 255 {
            return Err(LinkError::new(
                43,
                format!("imported symbol '{upper}' exceeds 255 bytes"),
            ));
        }
        imp_names_tab.push(upper.len() as u8);
        imp_names_tab.extend_from_slice(upper.as_bytes());
        imported_proc_offsets.insert(upper, ofs);
        Ok(ofs)
    };

    // 1. Pack CODE segments into 1..=N NE code segments (each <= 64 KiB).
    struct RawCodeSeg<'a> {
        data: Vec<u8>,
        relocs: Vec<Fixup<'a>>,
    }
    let mut code_segs: Vec<RawCodeSeg> = Vec::new();
    let mut symtab: HashMap<String, NeSymEntry> = HashMap::new();

    for piece in place_code(&active_refs, Image::Ne, true) {
        let (obj, seg) = (piece.obj, piece.seg);
        if seg.length > host_omf::MAX_SEGMENT_BYTES {
            return Err(LinkError::new(
                53,
                format!(
                    "{}: CODE segment exceeds 64 KiB ({} B)",
                    obj.source_name, seg.length
                ),
            ));
        }
        if piece.bin >= 250 {
            return Err(LinkError::new(53, "NE image exceeds maximum 250 segments"));
        }
        if piece.bin == code_segs.len() {
            code_segs.push(RawCodeSeg {
                data: Vec::new(),
                relocs: Vec::new(),
            });
        }
        let target_seg = &mut code_segs[piece.bin];
        target_seg.data.resize(piece.offset, 0);
        target_seg.data.extend_from_slice(&seg.data);
        for (name, ofs) in &seg.publics {
            insert_ne_public(
                &mut symtab,
                name,
                NeSymLoc::Code {
                    seg_idx: (piece.bin + 1) as u8,
                    offset: (piece.offset + ofs) as u16,
                },
                &obj.source_name,
                obj.weak_publics.contains(name),
            )?;
        }
        target_seg.relocs.extend(piece.fixups());
    }

    if code_segs.is_empty() {
        // Ensure at least one minimal code segment if linking a resource-only or empty DLL.
        code_segs.push(RawCodeSeg {
            data: vec![0xCB], // RETF
            relocs: Vec::new(),
        });
    }

    // 2. Pack DGROUP (`RODATA` + `DATA` + `BSS`) starting at offset 0x0010 (leaving offset 0 null-safe!).
    let mut dgroup_bytes: Vec<u8> = Vec::new();
    let mut dgroup_relocs = Vec::new();
    let mut dgroup_cursor: usize = 0;

    let mut has_any_dgroup_section = false;
    for obj in &active_refs {
        for seg in &obj.segments {
            if matches!(
                seg.kind,
                SectionKind::Rodata | SectionKind::Data | SectionKind::Bss
            ) && (seg.length > 0 || !seg.publics.is_empty())
            {
                has_any_dgroup_section = true;
            }
        }
    }

    if has_any_dgroup_section {
        // Reserve 16-byte Win16 DGROUP null-pointer header (`0x0000..0x000F` zeroed).
        dgroup_cursor = 16;
        dgroup_bytes.resize(16, 0);
    }

    for target_kind in [SectionKind::Rodata, SectionKind::Data] {
        for obj in &active_refs {
            for seg in &obj.segments {
                if seg.kind != target_kind {
                    continue;
                }
                let req_align = if target_kind == SectionKind::Rodata {
                    seg.align.max(1)
                } else {
                    seg.align.max(2)
                };
                dgroup_cursor = align_up(dgroup_cursor, req_align);
                if dgroup_cursor + seg.length > host_omf::MAX_SEGMENT_BYTES {
                    return Err(LinkError::new(
                        53,
                        format!("{}: DGROUP exceeds 64 KiB", obj.source_name),
                    ));
                }
                dgroup_bytes.resize(dgroup_cursor, 0);
                dgroup_bytes.extend_from_slice(&seg.data);
                for (name, ofs) in &seg.publics {
                    let is_weak = obj.weak_publics.contains(name);
                    insert_ne_public(
                        &mut symtab,
                        name,
                        NeSymLoc::Dgroup {
                            offset: (dgroup_cursor + *ofs) as u16,
                        },
                        &obj.source_name,
                        is_weak,
                    )?;
                }
                for rel in &seg.relocs {
                    dgroup_relocs.push(Fixup::at(
                        &obj.source_name,
                        rel,
                        dgroup_cursor + rel.offset,
                    ));
                }
                dgroup_cursor += seg.length;
            }
        }
    }
    let dgroup_init_len = dgroup_bytes.len();
    for obj in &active_refs {
        for seg in &obj.segments {
            if seg.kind != SectionKind::Bss {
                continue;
            }
            dgroup_cursor = align_up(dgroup_cursor, seg.align.max(2));
            if dgroup_cursor + seg.length > host_omf::MAX_SEGMENT_BYTES {
                return Err(LinkError::new(
                    53,
                    format!("{}: DGROUP BSS exceeds 64 KiB", obj.source_name),
                ));
            }
            for (name, ofs) in &seg.publics {
                let is_weak = obj.weak_publics.contains(name);
                insert_ne_public(
                    &mut symtab,
                    name,
                    NeSymLoc::Dgroup {
                        offset: (dgroup_cursor + *ofs) as u16,
                    },
                    &obj.source_name,
                    is_weak,
                )?;
            }
            dgroup_cursor += seg.length;
        }
    }
    let dgroup_total_len = align_up(dgroup_cursor, 2);

    // 3. Collect Thunk16 / indirect-call requirements -> optional NE THUNK CODE segment.
    let mut thunk_syms: Vec<(String, String)> = Vec::new();
    let mut thunk_seen: BTreeSet<String> = BTreeSet::new();
    let mut uses_thunk_helper = false;
    let mut references_dgroup_sym = false;

    for &Fixup {
        source: src, rel, ..
    } in code_segs
        .iter()
        .flat_map(|cs| &cs.relocs)
        .chain(&dgroup_relocs)
    {
        if rel.kind == RelocKind::Thunk16 && thunk_seen.insert(rel.symbol.clone()) {
            thunk_syms.push((rel.symbol.clone(), src.into()));
        }
        if rel.symbol == SYM_CALL_INDIRECT || rel.symbol == SYM_THUNK_SEG {
            uses_thunk_helper = true;
        }
        if rel.symbol == SYM_RUST16_DGROUP {
            references_dgroup_sym = true;
        }
    }

    let mut built_segments: Vec<BuiltSegment> = Vec::new();
    let code_seg_flags = def.code_flags & !SEG_FLAG_DATA;
    let code_count = code_segs.len();

    // Reserve segment indices:
    //   1 ..= code_count                    : CODE segments
    //   code_count + 1 (if thunk needed)    : THUNK CODE segment
    //   last (if DGROUP present/requested)  : DGROUP DATA segment (`ne_autodata`)
    let has_thunk = !thunk_syms.is_empty() || uses_thunk_helper;
    let thunk_seg_idx = if has_thunk {
        Some((code_count + 1) as u8)
    } else {
        None
    };

    let has_dgroup = has_any_dgroup_section
        || references_dgroup_sym
        || def.data_mode != DefDataMode::None
        || def.heapsize > 0;
    let dgroup_seg_idx: Option<u8> = if has_dgroup {
        Some((code_count + usize::from(has_thunk) + 1) as u8)
    } else {
        None
    };

    // Build THUNK segment bytes + NE PTR32 relocations.
    let mut thunk_offsets: BTreeMap<String, u16> = BTreeMap::new();
    let mut thunk_seg_built: Option<BuiltSegment> = None;
    let mut missing: Vec<(String, String)> = Vec::new();

    if let Some(t_idx) = thunk_seg_idx {
        let mut t_bytes = vec![0xFF, 0xE0, 0x8C, 0xC8, 0xCB, 0x90];
        let mut t_relocs = Vec::new();
        if !symtab.contains_key(SYM_CALL_INDIRECT) {
            symtab.insert(
                SYM_CALL_INDIRECT.into(),
                NeSymEntry {
                    loc: NeSymLoc::Code {
                        seg_idx: t_idx,
                        offset: 0,
                    },
                    source_name: "<NE THUNK>".into(),
                    is_weak: false,
                },
            );
        }
        if !symtab.contains_key(SYM_THUNK_SEG) {
            symtab.insert(
                SYM_THUNK_SEG.into(),
                NeSymEntry {
                    loc: NeSymLoc::Code {
                        seg_idx: t_idx,
                        offset: 2,
                    },
                    source_name: "<NE THUNK>".into(),
                    is_weak: false,
                },
            );
        }
        for (sym, src) in &thunk_syms {
            match symtab.get(sym) {
                Some(NeSymEntry {
                    loc: NeSymLoc::Code { seg_idx, offset },
                    ..
                }) => {
                    let tramp_ofs = t_bytes.len();
                    if tramp_ofs + 5 > host_omf::MAX_SEGMENT_BYTES {
                        return Err(LinkError::new(53, "NE THUNK segment overflow"));
                    }
                    thunk_offsets.insert(sym.clone(), tramp_ofs as u16);
                    // JMP FAR seg:off -> non-additive NE PTR32 with 0xFFFF chain terminator.
                    t_bytes.push(0xEA);
                    t_bytes.extend_from_slice(&0xFFFFu16.to_le_bytes());
                    t_bytes.extend_from_slice(&0x0000u16.to_le_bytes());
                    t_relocs.push(NeRelocRecord {
                        source_type: NE_RELOC_PTR32,
                        flags: NE_TARGET_INTERNALREF,
                        source_offset: (tramp_ofs + 1) as u16,
                        target: NeRelocTarget::InternalRef {
                            seg_num: *seg_idx,
                            offset: *offset,
                        },
                    });
                }
                Some(NeSymEntry {
                    loc: NeSymLoc::Dgroup { .. },
                    source_name: def_src,
                    ..
                }) => {
                    return Err(LinkError::new(
                        55,
                        format!("{src}: Thunk16 references DGROUP symbol '{sym}' (in '{def_src}')"),
                    ));
                }
                None => missing.push((sym.clone(), src.clone())),
            }
        }
        let min_alloc = t_bytes.len();
        thunk_seg_built = Some(BuiltSegment {
            flags: (code_seg_flags & !SEG_FLAG_DISCARDABLE)
                | if t_relocs.is_empty() {
                    0
                } else {
                    SEG_FLAG_RELOCINFO
                },
            data: t_bytes,
            min_alloc,
            relocs: t_relocs,
        });
    }

    // 4. Resolve relocations across all CODE segments & DGROUP!
    let mut relaxed_calls = 0usize;
    let mut resolve_one = |seg_data: &mut [u8],
                           seg_relocs: &mut Vec<NeRelocRecord>,
                           cur_code_seg: Option<u8>,
                           fixup: Fixup<'_>|
     -> Result<(), LinkError> {
        let Fixup {
            source: src,
            rel,
            at,
            direct,
        } = fixup;
        // Special magic symbol `__RUST16_DGROUP`
        if rel.symbol == SYM_RUST16_DGROUP {
            let Some(dg_idx) = dgroup_seg_idx else {
                return Err(LinkError::new(
                    55,
                    format!("{src}: reference to '{SYM_RUST16_DGROUP}' with no DGROUP segment"),
                ));
            };
            if rel.kind != RelocKind::Seg16 {
                return Err(LinkError::new(
                    55,
                    format!(
                        "{src}: '{SYM_RUST16_DGROUP}' only supports Seg16 relocation (got {:?})",
                        rel.kind
                    ),
                ));
            }
            patch_u16(seg_data, at, 0xFFFF)?;
            seg_relocs.push(NeRelocRecord {
                source_type: NE_RELOC_SEG16,
                flags: NE_TARGET_INTERNALREF,
                source_offset: at as u16,
                target: NeRelocTarget::InternalRef {
                    seg_num: dg_idx,
                    offset: 0,
                },
            });
            return Ok(());
        }

        // Thunk16 relocation -> immediate 16-bit offset in THUNK segment (no NE loader reloc!)
        if rel.kind == RelocKind::Thunk16 {
            if let Some(&t_ofs) = thunk_offsets.get(&rel.symbol) {
                let val = t_ofs.wrapping_add(rel.addend as u16);
                patch_u16(seg_data, at, val)?;
            }
            return Ok(());
        }

        // Check `.DEF` IMPORTS first (or if not defined internally).
        if !symtab.contains_key(&rel.symbol) {
            if let Some((mod_idx, target)) = import_map.get(&rel.symbol) {
                let (ne_src_type, additive) = match rel.kind {
                    RelocKind::Far32 => (NE_RELOC_PTR32, rel.addend != 0),
                    RelocKind::Seg16 => (NE_RELOC_SEG16, false),
                    RelocKind::Near16 | RelocKind::CodeOff16 => (NE_RELOC_OFF16, rel.addend != 0),
                    RelocKind::Thunk16 => unreachable!(),
                };
                if ne_src_type == NE_RELOC_PTR32 {
                    patch_u16(
                        seg_data,
                        at,
                        if additive { rel.addend as u16 } else { 0xFFFF },
                    )?;
                    patch_u16(seg_data, at + 2, 0)?;
                } else {
                    patch_u16(
                        seg_data,
                        at,
                        if additive { rel.addend as u16 } else { 0xFFFF },
                    )?;
                }
                let (t_flags, ne_target) = match target {
                    DefImportTarget::Ordinal(ord) => (
                        NE_TARGET_IMPORTORDINAL | if additive { NE_RELOC_FLAG_ADDITIVE } else { 0 },
                        NeRelocTarget::ImportOrdinal {
                            mod_idx: *mod_idx,
                            ordinal: *ord,
                        },
                    ),
                    DefImportTarget::Name(proc_name) => {
                        let name_off = intern_imp_name(proc_name)?;
                        (
                            NE_TARGET_IMPORTNAME
                                | if additive { NE_RELOC_FLAG_ADDITIVE } else { 0 },
                            NeRelocTarget::ImportName {
                                mod_idx: *mod_idx,
                                name_offset: name_off,
                            },
                        )
                    }
                };
                seg_relocs.push(NeRelocRecord {
                    source_type: ne_src_type,
                    flags: t_flags,
                    source_offset: at as u16,
                    target: ne_target,
                });
                return Ok(());
            }
            missing.push((rel.symbol.clone(), src.to_string()));
            return Ok(());
        }

        let entry = symtab.get(&rel.symbol).unwrap();
        match (rel.kind, entry.loc) {
            (RelocKind::Near16, NeSymLoc::Dgroup { offset }) => {
                // Near offset inside DGROUP — static constant, zero loader reloc needed!
                let val = offset.wrapping_add(rel.addend as u16);
                patch_u16(seg_data, at, val)?;
            }
            (RelocKind::Near16, NeSymLoc::Code { offset, .. }) => {
                let val = offset.wrapping_add(rel.addend as u16);
                patch_u16(seg_data, at, val)?;
            }
            (RelocKind::CodeOff16, NeSymLoc::Code { offset, .. }) => {
                let val = offset.wrapping_add(rel.addend as u16);
                patch_u16(seg_data, at, val)?;
            }
            (RelocKind::CodeOff16, NeSymLoc::Dgroup { .. }) => {
                return Err(LinkError::new(
                    55,
                    format!(
                        "{src}: CodeOff16 reloc references DGROUP symbol '{}'",
                        rel.symbol
                    ),
                ));
            }
            (RelocKind::Far32, NeSymLoc::Code { seg_idx, offset }) => {
                // Intra-segment `CALL FAR` (`9A off seg`, 5 B) safely relaxes to reloc-free
                // `NOP; PUSH CS; CALL NEAR rel16` (`90 0E E8 rel16`, 5 B) in Win16 PM16:
                // eliminates 8 B NE relocation record + avoids LDT CS selector reload!
                let target_off = offset.wrapping_add(rel.addend as u16);
                if direct && cur_code_seg == Some(seg_idx) && seg_data[at - 1] == 0x9A {
                    let rel16 = target_off.wrapping_sub((at + 4) as u16);
                    seg_data[at - 1] = 0x90; // nop
                    seg_data[at] = 0x0E; // push cs
                    seg_data[at + 1] = 0xE8; // call near rel16
                    seg_data[at + 2..at + 4].copy_from_slice(&rel16.to_le_bytes());
                    relaxed_calls += 1;
                } else {
                    patch_u16(seg_data, at, 0xFFFF)?;
                    patch_u16(seg_data, at + 2, 0)?;
                    seg_relocs.push(NeRelocRecord {
                        source_type: NE_RELOC_PTR32,
                        flags: NE_TARGET_INTERNALREF,
                        source_offset: at as u16,
                        target: NeRelocTarget::InternalRef {
                            seg_num: seg_idx,
                            offset: target_off,
                        },
                    });
                }
            }
            (RelocKind::Far32, NeSymLoc::Dgroup { offset }) => {
                let dg_idx = dgroup_seg_idx.ok_or_else(|| {
                    LinkError::new(55, format!("{src}: Far32 to DGROUP with no DGROUP segment"))
                })?;
                let target_off = offset.wrapping_add(rel.addend as u16);
                patch_u16(seg_data, at, 0xFFFF)?;
                patch_u16(seg_data, at + 2, 0)?;
                seg_relocs.push(NeRelocRecord {
                    source_type: NE_RELOC_PTR32,
                    flags: NE_TARGET_INTERNALREF,
                    source_offset: at as u16,
                    target: NeRelocTarget::InternalRef {
                        seg_num: dg_idx,
                        offset: target_off,
                    },
                });
            }
            (RelocKind::Seg16, NeSymLoc::Code { seg_idx, .. }) => {
                patch_u16(seg_data, at, 0xFFFF)?;
                seg_relocs.push(NeRelocRecord {
                    source_type: NE_RELOC_SEG16,
                    flags: NE_TARGET_INTERNALREF,
                    source_offset: at as u16,
                    target: NeRelocTarget::InternalRef {
                        seg_num: seg_idx,
                        offset: 0,
                    },
                });
            }
            (RelocKind::Seg16, NeSymLoc::Dgroup { .. }) => {
                let dg_idx = dgroup_seg_idx.ok_or_else(|| {
                    LinkError::new(55, format!("{src}: Seg16 to DGROUP with no DGROUP segment"))
                })?;
                patch_u16(seg_data, at, 0xFFFF)?;
                seg_relocs.push(NeRelocRecord {
                    source_type: NE_RELOC_SEG16,
                    flags: NE_TARGET_INTERNALREF,
                    source_offset: at as u16,
                    target: NeRelocTarget::InternalRef {
                        seg_num: dg_idx,
                        offset: 0,
                    },
                });
            }
            (RelocKind::Thunk16, _) => unreachable!(),
        }
        Ok(())
    };

    let mut total_code_bytes = 0usize;
    for (idx, mut cs) in code_segs.into_iter().enumerate() {
        let seg_num = (idx + 1) as u8;
        let mut ne_relocs = Vec::new();
        for fixup in cs.relocs {
            resolve_one(&mut cs.data, &mut ne_relocs, Some(seg_num), fixup)?;
        }
        total_code_bytes += cs.data.len();
        let min_alloc = cs.data.len();
        built_segments.push(BuiltSegment {
            flags: code_seg_flags
                | if ne_relocs.is_empty() {
                    0
                } else {
                    SEG_FLAG_RELOCINFO
                },
            data: cs.data,
            min_alloc,
            relocs: ne_relocs,
        });
    }

    let thunk_bytes_len = thunk_seg_built.as_ref().map_or(0, |s| s.data.len());
    if let Some(ts) = thunk_seg_built {
        built_segments.push(ts);
    }

    if dgroup_seg_idx.is_some() {
        let mut dg_relocs = Vec::new();
        for fixup in dgroup_relocs {
            resolve_one(&mut dgroup_bytes, &mut dg_relocs, None, fixup)?;
        }
        let min_alloc = dgroup_total_len.max(dgroup_bytes.len()).max(16);
        // Ensure DGROUP has at least 16 bytes in file if non-empty.
        if dgroup_bytes.is_empty() && min_alloc > 0 {
            dgroup_bytes.resize(16, 0);
        }
        let dg_flags = (def.data_flags | SEG_FLAG_DATA)
            | if dg_relocs.is_empty() {
                0
            } else {
                SEG_FLAG_RELOCINFO
            };
        built_segments.push(BuiltSegment {
            flags: dg_flags,
            data: dgroup_bytes,
            min_alloc,
            relocs: dg_relocs,
        });
    }

    // 5. Resolve `.DEF` EXPORTS & optional `LibMain` entry point!
    let mut resolved_exports: Vec<(&DefExport, u8, u16)> = Vec::with_capacity(def.exports.len());
    for exp in &def.exports {
        let entry = symtab
            .get(&exp.internal_name)
            .or_else(|| symtab.get(&format!("_{}", exp.internal_name)));
        match entry {
            Some(NeSymEntry {
                loc: NeSymLoc::Code { seg_idx, offset },
                ..
            }) => resolved_exports.push((exp, *seg_idx, *offset)),
            Some(NeSymEntry {
                loc: NeSymLoc::Dgroup { offset },
                ..
            }) => {
                let dg_idx = dgroup_seg_idx.unwrap_or(1);
                resolved_exports.push((exp, dg_idx, *offset));
            }
            None => missing.push((exp.internal_name.clone(), ".DEF EXPORTS".into())),
        }
    }

    if !missing.is_empty() {
        missing.sort();
        missing.dedup();
        let list: Vec<String> = missing
            .iter()
            .take(12)
            .map(|(sym, src)| format!("'{sym}' (referenced by {src})"))
            .collect();
        let more = if missing.len() > 12 {
            format!(" (+{} more)", missing.len() - 12)
        } else {
            String::new()
        };
        return Err(LinkError::new(
            55,
            format!("undefined NE symbol(s): {}{more}", list.join(", ")),
        ));
    }

    let (init_cs, init_ip) = symtab
        .get("LibMain")
        .or_else(|| symtab.get("_LibMain"))
        .or_else(|| symtab.get("DllEntry"))
        .and_then(|e| match e.loc {
            NeSymLoc::Code { seg_idx, offset } => Some((u16::from(seg_idx), offset)),
            NeSymLoc::Dgroup { .. } => None,
        })
        .unwrap_or((0, 0));

    // 6. Build Resident Name Table, Non-Resident Name Table, and Entry Table.
    let mut restab = Vec::new();
    let mod_upper = def.module_name.to_ascii_uppercase();
    if mod_upper.is_empty() || mod_upper.len() > 255 {
        return Err(LinkError::new(43, "invalid .DEF module name"));
    }
    restab.push(mod_upper.len() as u8);
    restab.extend_from_slice(mod_upper.as_bytes());
    restab.extend_from_slice(&0u16.to_le_bytes());

    let mut nrestab = Vec::new();
    let desc_bytes = encode_ansi_bytes(&def.description);
    if !desc_bytes.is_empty() {
        let trunc = desc_bytes.len().min(255);
        nrestab.push(trunc as u8);
        nrestab.extend_from_slice(&desc_bytes[..trunc]);
        nrestab.extend_from_slice(&0u16.to_le_bytes());
    }

    for (exp, _, _) in &resolved_exports {
        if exp.no_name {
            continue;
        }
        let upper = exp.export_name.to_ascii_uppercase();
        if upper.len() > 255 {
            return Err(LinkError::new(
                43,
                format!("export name '{}' exceeds 255 bytes", exp.export_name),
            ));
        }
        let target_tab = if exp.resident_name {
            &mut restab
        } else {
            &mut nrestab
        };
        target_tab.push(upper.len() as u8);
        target_tab.extend_from_slice(upper.as_bytes());
        target_tab.extend_from_slice(&exp.ordinal.to_le_bytes());
    }
    restab.push(0);
    if !nrestab.is_empty() {
        nrestab.push(0);
    }

    // Build Entry Table (sparse bundles + fixed or moveable entries!).
    let has_single_data = dgroup_seg_idx.is_some();
    let (enttab, movable_entry_count) =
        build_ne_entry_table(&resolved_exports, &built_segments, has_single_data);

    // 7. Lay out Resource Table (compute sizes first, patch sector offsets once final align shift is chosen).
    let grouped_resources = group_resources_for_ne(resources)?;

    // Determine `ne_align` shift (start at 4 = 16-byte sectors; bump if total file would exceed 65535 * 2^shift).
    let mut align_shift: u16 = 4;
    let final_image = loop {
        let sector = 1usize << align_shift;
        let seg_table_len = built_segments.len() * 8;
        let (rsrc_table_template, rsrc_patch_slots) =
            build_ne_resource_table_skeleton(&grouped_resources, align_shift)?;
        let mod_table_len = mod_name_offsets.len() * 2;

        let ne_segtab = NE_HEADER_SIZE;
        let ne_rsrctab = ne_segtab + seg_table_len;
        let ne_restab = ne_rsrctab + rsrc_table_template.len();
        let ne_modtab = ne_restab + restab.len();
        let ne_imptab = ne_modtab + mod_table_len;
        let ne_enttab = ne_imptab + imp_names_tab.len();
        let ne_header_end = NE_STUB_SIZE + ne_enttab + enttab.len();

        let nrestab_abs = if nrestab.is_empty() {
            0usize
        } else {
            ne_header_end
        };
        let meta_end = ne_header_end + nrestab.len();

        let mut out = build_dos_mz_stub(NE_STUB_SIZE as u32);
        // Reserve space for NE header + tables + nrestab.
        out.resize(meta_end, 0);

        // Emit segments (sector-aligned) + per-segment relocation tables.
        let mut seg_table_bytes = Vec::with_capacity(seg_table_len);
        let mut total_relocs = 0usize;
        let mut overflow = false;

        for seg in &built_segments {
            let file_len = seg.data.len();
            let seg_sector_off = if file_len == 0 {
                0u16
            } else {
                let aligned = align_up(out.len(), sector);
                out.resize(aligned, 0);
                let sec_idx = aligned >> align_shift;
                if sec_idx > 0xFFFF {
                    overflow = true;
                    break;
                }
                out.extend_from_slice(&seg.data);
                if !seg.relocs.is_empty() {
                    let count = u16::try_from(seg.relocs.len())
                        .map_err(|_| LinkError::new(53, "NE segment exceeds 65535 relocations"))?;
                    out.extend_from_slice(&count.to_le_bytes());
                    for r in &seg.relocs {
                        out.push(r.source_type);
                        out.push(r.flags);
                        out.extend_from_slice(&r.source_offset.to_le_bytes());
                        match r.target {
                            NeRelocTarget::InternalRef { seg_num, offset } => {
                                out.push(seg_num);
                                out.push(0);
                                out.extend_from_slice(&offset.to_le_bytes());
                            }
                            NeRelocTarget::ImportOrdinal { mod_idx, ordinal } => {
                                out.extend_from_slice(&mod_idx.to_le_bytes());
                                out.extend_from_slice(&ordinal.to_le_bytes());
                            }
                            NeRelocTarget::ImportName {
                                mod_idx,
                                name_offset,
                            } => {
                                out.extend_from_slice(&mod_idx.to_le_bytes());
                                out.extend_from_slice(&name_offset.to_le_bytes());
                            }
                        }
                    }
                    total_relocs += seg.relocs.len();
                }
                sec_idx as u16
            };

            let ne_file_len: u16 = if file_len == 65_536 {
                0
            } else {
                file_len as u16
            };
            let ne_min_alloc: u16 = if seg.min_alloc == 65_536 {
                0
            } else {
                seg.min_alloc as u16
            };
            seg_table_bytes.extend_from_slice(&seg_sector_off.to_le_bytes());
            seg_table_bytes.extend_from_slice(&ne_file_len.to_le_bytes());
            seg_table_bytes.extend_from_slice(&seg.flags.to_le_bytes());
            seg_table_bytes.extend_from_slice(&ne_min_alloc.to_le_bytes());
        }

        // Emit resource payloads (sector-aligned) and patch rnOffset / rnLength in Resource Table!
        let mut rsrc_table_bytes = rsrc_table_template;
        if !overflow {
            for (slot_pos, data) in &rsrc_patch_slots {
                let aligned = align_up(out.len(), sector);
                out.resize(aligned, 0);
                let rn_off = aligned >> align_shift;
                let rn_len = data.len().div_ceil(sector);
                if rn_off > 0xFFFF || rn_len > 0xFFFF {
                    overflow = true;
                    break;
                }
                out.extend_from_slice(data);
                let padded_end = aligned + rn_len * sector;
                out.resize(padded_end, 0);
                rsrc_table_bytes[*slot_pos..*slot_pos + 2]
                    .copy_from_slice(&(rn_off as u16).to_le_bytes());
                rsrc_table_bytes[*slot_pos + 2..*slot_pos + 4]
                    .copy_from_slice(&(rn_len as u16).to_le_bytes());
            }
        }

        if overflow {
            align_shift += 1;
            if align_shift > 12 {
                return Err(LinkError::new(
                    53,
                    "NE file exceeds maximum addressable sector offset",
                ));
            }
            continue;
        }

        // Check 16-bit NE header table offsets fit cleanly in u16.
        if ne_enttab + enttab.len() > 0xFFFF {
            return Err(LinkError::new(
                53,
                "NE header tables exceed 64 KiB offset range",
            ));
        }

        // Assemble 64-byte NE header!
        let mut ne_flags: u16 = if def.is_library { NE_FLAG_LIBRARY } else { 0 };
        if def.protmode {
            ne_flags |= NE_FLAG_PROTMODE;
        }
        ne_flags |= match (dgroup_seg_idx, def.data_mode) {
            (None, _) => NE_FLAG_NOAUTODATA,
            (Some(_), DefDataMode::None | DefDataMode::Single) => NE_FLAG_SINGLEDATA,
            (Some(_), DefDataMode::Multiple) => NE_FLAG_MULTIPLEDATA,
        };

        let mut hdr = [0u8; NE_HEADER_SIZE];
        hdr[0..2].copy_from_slice(NE_MAGIC);
        hdr[2] = 5; // Linker version 5.10
        hdr[3] = 10;
        hdr[4..6].copy_from_slice(&(ne_enttab as u16).to_le_bytes());
        hdr[6..8].copy_from_slice(&(enttab.len() as u16).to_le_bytes());
        hdr[8..12].copy_from_slice(&0u32.to_le_bytes()); // CRC
        hdr[12..14].copy_from_slice(&ne_flags.to_le_bytes());
        hdr[14..16].copy_from_slice(&u16::from(dgroup_seg_idx.unwrap_or(0)).to_le_bytes());
        hdr[16..18].copy_from_slice(&def.heapsize.to_le_bytes());
        hdr[18..20].copy_from_slice(&def.stacksize.to_le_bytes());
        hdr[20..22].copy_from_slice(&init_ip.to_le_bytes());
        hdr[22..24].copy_from_slice(&init_cs.to_le_bytes());
        hdr[24..26].copy_from_slice(&0u16.to_le_bytes()); // SP
        hdr[26..28].copy_from_slice(&0u16.to_le_bytes()); // SS
        hdr[28..30].copy_from_slice(&(built_segments.len() as u16).to_le_bytes());
        hdr[30..32].copy_from_slice(&(mod_name_offsets.len() as u16).to_le_bytes());
        hdr[32..34].copy_from_slice(&(nrestab.len() as u16).to_le_bytes());
        hdr[34..36].copy_from_slice(&(ne_segtab as u16).to_le_bytes());
        hdr[36..38].copy_from_slice(&(ne_rsrctab as u16).to_le_bytes());
        hdr[38..40].copy_from_slice(&(ne_restab as u16).to_le_bytes());
        hdr[40..42].copy_from_slice(&(ne_modtab as u16).to_le_bytes());
        hdr[42..44].copy_from_slice(&(ne_imptab as u16).to_le_bytes());
        hdr[44..48].copy_from_slice(&(nrestab_abs as u32).to_le_bytes());
        hdr[48..50].copy_from_slice(&movable_entry_count.to_le_bytes());
        hdr[50..52].copy_from_slice(&align_shift.to_le_bytes());
        hdr[52..54].copy_from_slice(&0u16.to_le_bytes()); // ne_cres = 0 in Win3.1
        hdr[54] = NE_OS_WINDOWS;
        hdr[55] = 0; // ne_flagsothers
        hdr[56..62].fill(0);
        hdr[62..64].copy_from_slice(&NE_EXPVER_WIN31.to_le_bytes());

        // Write header + tables into reserved slice.
        let mut mod_table_bytes = Vec::with_capacity(mod_table_len);
        for &ofs in &mod_name_offsets {
            mod_table_bytes.extend_from_slice(&ofs.to_le_bytes());
        }
        out[NE_STUB_SIZE..NE_STUB_SIZE + NE_HEADER_SIZE].copy_from_slice(&hdr);
        out[NE_STUB_SIZE + ne_segtab..NE_STUB_SIZE + ne_segtab + seg_table_bytes.len()]
            .copy_from_slice(&seg_table_bytes);
        out[NE_STUB_SIZE + ne_rsrctab..NE_STUB_SIZE + ne_rsrctab + rsrc_table_bytes.len()]
            .copy_from_slice(&rsrc_table_bytes);
        out[NE_STUB_SIZE + ne_restab..NE_STUB_SIZE + ne_restab + restab.len()]
            .copy_from_slice(&restab);
        out[NE_STUB_SIZE + ne_modtab..NE_STUB_SIZE + ne_modtab + mod_table_bytes.len()]
            .copy_from_slice(&mod_table_bytes);
        out[NE_STUB_SIZE + ne_imptab..NE_STUB_SIZE + ne_imptab + imp_names_tab.len()]
            .copy_from_slice(&imp_names_tab);
        out[NE_STUB_SIZE + ne_enttab..NE_STUB_SIZE + ne_enttab + enttab.len()]
            .copy_from_slice(&enttab);
        if !nrestab.is_empty() {
            out[nrestab_abs..nrestab_abs + nrestab.len()].copy_from_slice(&nrestab);
        }

        break (out, total_relocs);
    };

    let (bytes, reloc_count) = final_image;
    let stats = NeLinkStats {
        module_name: mod_upper,
        code_segments: code_count,
        total_code_bytes,
        relaxed_calls,
        gc_dropped_atoms,
        icf_code_funcs: icf_stats.folded_code_funcs,
        icf_code_bytes: icf_stats.folded_code_bytes,
        icf_rodata_items: icf_stats.folded_rodata_items,
        icf_rodata_bytes: icf_stats.folded_rodata_bytes,
        thunk_bytes: thunk_bytes_len,
        dgroup_init_bytes: dgroup_init_len,
        dgroup_total_bytes: dgroup_total_len,
        export_count: resolved_exports.len(),
        import_module_count: mod_order.len(),
        resource_count: resources.len(),
        reloc_count,
        output_bytes: bytes.len(),
    };
    Ok((bytes, stats))
}

fn patch_u16(buf: &mut [u8], offset: usize, val: u16) -> Result<(), LinkError> {
    if offset + 2 > buf.len() {
        return Err(LinkError::new(
            53,
            format!(
                "relocation offset 0x{offset:x} exceeds segment length 0x{:x}",
                buf.len()
            ),
        ));
    }
    buf[offset..offset + 2].copy_from_slice(&val.to_le_bytes());
    Ok(())
}

/// Builds a standard 128-byte DOS MZ stub (`e_lfarlc = 0x0040`, `e_lfanew = lfanew`).
pub fn build_dos_mz_stub(lfanew: u32) -> Vec<u8> {
    let mut stub = vec![0u8; NE_STUB_SIZE];
    stub[0..2].copy_from_slice(b"MZ");
    stub[2..4].copy_from_slice(&(NE_STUB_SIZE as u16).to_le_bytes()); // e_cblp
    stub[4..6].copy_from_slice(&1u16.to_le_bytes()); // e_cp
    stub[8..10].copy_from_slice(&4u16.to_le_bytes()); // e_cparhdr = 64 bytes
    stub[12..14].copy_from_slice(&0xFFFFu16.to_le_bytes()); // e_maxalloc
    stub[16..18].copy_from_slice(&0x00B8u16.to_le_bytes()); // e_sp
    stub[24..26].copy_from_slice(&0x0040u16.to_le_bytes()); // e_lfarlc = 0x40
    stub[60..64].copy_from_slice(&lfanew.to_le_bytes()); // e_lfanew

    // Tiny pure-8086 DOS stub at file offset 0x40 (CS:IP = 0000:0000):
    //   push cs; pop ds; mov dx, 0x000E; mov ah, 9; int 21h; mov ax, 4C01h; int 21h
    //   db "This program requires Microsoft Windows.\r\n$"
    let code: &[u8] = &[
        0x0E, 0x1F, // push cs; pop ds
        0xBA, 0x0E, 0x00, // mov dx, 0x000E
        0xB4, 0x09, // mov ah, 9
        0xCD, 0x21, // int 21h
        0xB8, 0x01, 0x4C, // mov ax, 4C01h
        0xCD, 0x21, // int 21h
    ];
    let msg = b"This program requires Microsoft Windows.\r\n$";
    stub[0x40..0x40 + code.len()].copy_from_slice(code);
    stub[0x40 + code.len()..0x40 + code.len() + msg.len()].copy_from_slice(msg);
    stub
}

fn build_ne_entry_table(
    exports: &[(&DefExport, u8, u16)],
    segments: &[BuiltSegment],
    has_single_data: bool,
) -> (Vec<u8>, u16) {
    if exports.is_empty() {
        return (vec![0], 0);
    }
    let mut by_ord: BTreeMap<u16, (&DefExport, u8, u16)> = BTreeMap::new();
    for &(exp, seg_idx, off) in exports {
        by_ord.insert(exp.ordinal, (exp, seg_idx, off));
    }
    let max_ord = *by_ord.keys().next_back().unwrap();
    let mut ent = Vec::new();
    let mut movable_count: u16 = 0;

    let mut cur: u16 = 1;
    while cur <= max_ord {
        if !by_ord.contains_key(&cur) {
            // Emit sparse unused bundle(s) up to next present ordinal.
            let mut gap = 0usize;
            while cur <= max_ord && !by_ord.contains_key(&cur) && gap < 255 {
                gap += 1;
                cur += 1;
            }
            ent.push(gap as u8);
            ent.push(0x00);
            continue;
        }
        let &(first_exp, first_seg, _) = by_ord.get(&cur).unwrap();
        let is_movable = (segments[(first_seg - 1) as usize].flags & SEG_FLAG_MOVEABLE) != 0;
        let indicator = if is_movable { 0xFF } else { first_seg };

        // Group consecutive entries with the same bundle indicator (up to 255).
        let mut group = Vec::new();
        let _ = first_exp;
        while cur <= max_ord && group.len() < 255 {
            let Some(&(exp, seg_idx, off)) = by_ord.get(&cur) else {
                break;
            };
            let entry_movable = (segments[(seg_idx - 1) as usize].flags & SEG_FLAG_MOVEABLE) != 0;
            let entry_ind = if entry_movable { 0xFF } else { seg_idx };
            if entry_ind != indicator {
                break;
            }
            group.push((exp, seg_idx, off));
            cur += 1;
        }
        ent.push(group.len() as u8);
        ent.push(indicator);
        for (exp, seg_idx, off) in group {
            let mut flags = 0x01u8; // EXPORTED
            if has_single_data && !exp.no_data {
                flags |= 0x02; // SINGLE_DATA (uses module DGROUP)
            }
            flags |= (exp.param_words & 0x1F) << 3;
            if indicator == 0xFF {
                ent.push(flags);
                ent.extend_from_slice(&[0xCD, 0x3F]); // INT 3Fh
                ent.push(seg_idx);
                ent.extend_from_slice(&off.to_le_bytes());
                movable_count = movable_count.saturating_add(1);
            } else {
                ent.push(flags);
                ent.extend_from_slice(&off.to_le_bytes());
            }
        }
    }
    ent.push(0); // End of Entry Table
    (ent, movable_count)
}

type GroupedResources<'a> = Vec<(ResourceId, Vec<&'a CompiledResource>)>;

fn group_resources_for_ne(
    resources: &[CompiledResource],
) -> Result<GroupedResources<'_>, LinkError> {
    let mut map: BTreeMap<ResourceId, Vec<&CompiledResource>> = BTreeMap::new();
    for res in resources {
        map.entry(res.res_type.clone()).or_default().push(res);
    }
    // Check for duplicate encoded IDs within each resource type!
    for (rtype, entries) in &map {
        let mut seen_int = BTreeSet::new();
        let mut seen_name = BTreeSet::new();
        for e in entries {
            match &e.res_id {
                ResourceId::Int(id) => {
                    // Win16 NE `FindResource` ORs integer IDs with 0x8000 (handling 96/48 DPI >= 0x8000!).
                    let encoded = *id | 0x8000;
                    if !seen_int.insert(encoded) {
                        return Err(LinkError::new(
                            56,
                            format!(
                                "duplicate Win16 resource ID {id} (0x{encoded:04x}) in type {rtype:?}"
                            ),
                        ));
                    }
                }
                ResourceId::Name(name) => {
                    if !seen_name.insert(name.as_str()) {
                        return Err(LinkError::new(
                            56,
                            format!("duplicate Win16 resource name '{name}' in type {rtype:?}"),
                        ));
                    }
                }
            }
        }
    }
    Ok(map.into_iter().collect())
}

type ResourcePatchSlots<'a> = Vec<(usize, &'a [u8])>;

fn build_ne_resource_table_skeleton<'a>(
    grouped: &GroupedResources<'a>,
    align_shift: u16,
) -> Result<(Vec<u8>, ResourcePatchSlots<'a>), LinkError> {
    if grouped.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    // Calculate byte offset where string names start (right after 0x0000 end-of-TYPEINFO marker).
    let mut header_bytes = 2usize; // rscAlignShift
    for (_, entries) in grouped {
        header_bytes += 8 + entries.len() * 12;
    }
    header_bytes += 2; // 0x0000 terminator

    let mut string_pool: Vec<u8> = Vec::new();
    let mut string_offsets: BTreeMap<String, u16> = BTreeMap::new();
    let mut intern_str = |s: &str| -> Result<u16, LinkError> {
        if let Some(&ofs) = string_offsets.get(s) {
            return Ok(ofs);
        }
        let ofs = u16::try_from(header_bytes + string_pool.len())
            .map_err(|_| LinkError::new(53, "NE Resource Table string pool overflow"))?;
        if ofs >= 0x8000 {
            return Err(LinkError::new(
                53,
                "NE Resource Table string offset >= 0x8000 collides with integer IDs",
            ));
        }
        let ansi = encode_ansi_bytes(s);
        if ansi.len() > 255 {
            return Err(LinkError::new(
                43,
                format!("resource string '{s}' exceeds 255 B"),
            ));
        }
        string_pool.push(ansi.len() as u8);
        string_pool.extend_from_slice(&ansi);
        string_offsets.insert(s.to_string(), ofs);
        Ok(ofs)
    };

    let mut tab = Vec::with_capacity(header_bytes + 64);
    let mut patch_slots: Vec<(usize, &'a [u8])> = Vec::new();
    tab.extend_from_slice(&align_shift.to_le_bytes());

    for (rtype, entries) in grouped {
        let rt_type_id: u16 = match rtype {
            ResourceId::Int(id) => *id | 0x8000,
            ResourceId::Name(name) => intern_str(name)?,
        };
        tab.extend_from_slice(&rt_type_id.to_le_bytes());
        tab.extend_from_slice(&(entries.len() as u16).to_le_bytes());
        tab.extend_from_slice(&0u32.to_le_bytes()); // rtReserved

        for res in entries {
            let slot_pos = tab.len();
            patch_slots.push((slot_pos, res.data.as_slice()));
            let rn_id: u16 = match &res.res_id {
                ResourceId::Int(id) => *id | 0x8000,
                ResourceId::Name(name) => intern_str(name)?,
            };
            tab.extend_from_slice(&0u16.to_le_bytes()); // rnOffset placeholder
            tab.extend_from_slice(&0u16.to_le_bytes()); // rnLength placeholder
            tab.extend_from_slice(&res.flags.to_le_bytes());
            tab.extend_from_slice(&rn_id.to_le_bytes());
            tab.extend_from_slice(&0u16.to_le_bytes()); // rnHandle
            tab.extend_from_slice(&0u16.to_le_bytes()); // rnUsage
        }
    }
    tab.extend_from_slice(&0u16.to_le_bytes()); // End of TYPEINFO list
    tab.extend_from_slice(&string_pool);
    Ok((tab, patch_slots))
}

// ============================================================================
// 5. Win16 `NE` Parser & Structural Validator (`NeFile::parse`)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedNeSegment {
    pub seg_num: u8,
    pub sector_offset: u16,
    pub file_offset: usize,
    pub file_length: usize,
    pub flags: u16,
    pub min_alloc: usize,
    pub data: Vec<u8>,
    pub relocs: Vec<NeRelocRecord>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedNeEntry {
    pub ordinal: u16,
    pub movable: bool,
    pub flags: u8,
    pub seg_num: u8,
    pub offset: u16,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedNeResource {
    pub res_type: ResourceId,
    pub res_id: ResourceId,
    pub raw_id: u16,
    pub flags: u16,
    pub file_offset: usize,
    pub data: Vec<u8>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NeFile {
    pub lfanew: usize,
    pub flags: u16,
    pub autodata: u16,
    pub heapsize: u16,
    pub stacksize: u16,
    pub init_cs: u16,
    pub init_ip: u16,
    pub align_shift: u16,
    pub target_os: u8,
    pub expected_win_ver: u16,
    pub module_name: String,
    pub description: String,
    pub segments: Vec<ParsedNeSegment>,
    pub resident_names: Vec<(String, u16)>,
    pub nonresident_names: Vec<(String, u16)>,
    pub import_modules: Vec<String>,
    pub entries: Vec<ParsedNeEntry>,
    pub resources: Vec<ParsedNeResource>,
}

impl NeFile {
    /// Parses and validates a Windows 3.1 `NE` executable/DLL image.
    pub fn parse(bytes: &[u8]) -> Result<Self, LinkError> {
        if bytes.len() < 64 || &bytes[0..2] != b"MZ" {
            return Err(LinkError::new(51, "not an MZ/NE binary"));
        }
        let lfarlc = u16::from_le_bytes([bytes[24], bytes[25]]);
        if lfarlc < 0x40 {
            return Err(LinkError::new(51, "MZ stub e_lfarlc < 0x40 (no NE header)"));
        }
        let lfanew = u32::from_le_bytes([bytes[60], bytes[61], bytes[62], bytes[63]]) as usize;
        if lfanew + NE_HEADER_SIZE > bytes.len() || &bytes[lfanew..lfanew + 2] != NE_MAGIC {
            return Err(LinkError::new(51, "missing or truncated NE header"));
        }
        let h = &bytes[lfanew..lfanew + NE_HEADER_SIZE];
        let u16_at = |o: usize| u16::from_le_bytes([h[o], h[o + 1]]);
        let u32_at = |o: usize| u32::from_le_bytes([h[o], h[o + 1], h[o + 2], h[o + 3]]);

        let ne_enttab = u16_at(4) as usize;
        let ne_cbenttab = u16_at(6) as usize;
        let flags = u16_at(12);
        let autodata = u16_at(14);
        let heapsize = u16_at(16);
        let stacksize = u16_at(18);
        let init_ip = u16_at(20);
        let init_cs = u16_at(22);
        let cseg = u16_at(28) as usize;
        let cmod = u16_at(30) as usize;
        let cbnrestab = u16_at(32) as usize;
        let ne_segtab = u16_at(34) as usize;
        let ne_rsrctab = u16_at(36) as usize;
        let ne_restab = u16_at(38) as usize;
        let ne_modtab = u16_at(40) as usize;
        let ne_imptab = u16_at(42) as usize;
        let nrestab_abs = u32_at(44) as usize;
        let align_shift = u16_at(50);
        let target_os = h[54];
        let expected_win_ver = u16_at(62);

        if align_shift > 15 {
            return Err(LinkError::new(
                51,
                format!("invalid NE align_shift {align_shift}"),
            ));
        }

        // Parse Segment Table + segment payloads + per-segment relocs.
        let segtab_start = lfanew + ne_segtab;
        if segtab_start + cseg * 8 > bytes.len() {
            return Err(LinkError::new(51, "truncated NE Segment Table"));
        }
        let mut segments = Vec::with_capacity(cseg);
        for i in 0..cseg {
            let p = segtab_start + i * 8;
            let sector_offset = u16::from_le_bytes([bytes[p], bytes[p + 1]]);
            let raw_flen = u16::from_le_bytes([bytes[p + 2], bytes[p + 3]]);
            let seg_flags = u16::from_le_bytes([bytes[p + 4], bytes[p + 5]]);
            let raw_min = u16::from_le_bytes([bytes[p + 6], bytes[p + 7]]);
            let file_offset = (sector_offset as usize) << align_shift;
            let file_length = if sector_offset == 0 {
                0
            } else if raw_flen == 0 {
                65_536
            } else {
                raw_flen as usize
            };
            let min_alloc = if raw_min == 0 && (sector_offset != 0 || raw_flen != 0) {
                65_536
            } else {
                raw_min as usize
            };
            if file_offset + file_length > bytes.len() {
                return Err(LinkError::new(
                    51,
                    format!("NE segment #{} data out of bounds", i + 1),
                ));
            }
            let data = bytes[file_offset..file_offset + file_length].to_vec();
            let mut relocs = Vec::new();
            if (seg_flags & SEG_FLAG_RELOCINFO) != 0 && sector_offset != 0 {
                let r_pos = file_offset + file_length;
                if r_pos + 2 > bytes.len() {
                    return Err(LinkError::new(51, "truncated NE relocation count"));
                }
                let r_count = u16::from_le_bytes([bytes[r_pos], bytes[r_pos + 1]]) as usize;
                let mut cur = r_pos + 2;
                if cur + r_count * 8 > bytes.len() {
                    return Err(LinkError::new(51, "truncated NE relocation table"));
                }
                for _ in 0..r_count {
                    let source_type = bytes[cur];
                    let r_flags = bytes[cur + 1];
                    let source_offset = u16::from_le_bytes([bytes[cur + 2], bytes[cur + 3]]);
                    let target = match r_flags & 0x03 {
                        NE_TARGET_INTERNALREF => NeRelocTarget::InternalRef {
                            seg_num: bytes[cur + 4],
                            offset: u16::from_le_bytes([bytes[cur + 6], bytes[cur + 7]]),
                        },
                        NE_TARGET_IMPORTORDINAL => NeRelocTarget::ImportOrdinal {
                            mod_idx: u16::from_le_bytes([bytes[cur + 4], bytes[cur + 5]]),
                            ordinal: u16::from_le_bytes([bytes[cur + 6], bytes[cur + 7]]),
                        },
                        NE_TARGET_IMPORTNAME => NeRelocTarget::ImportName {
                            mod_idx: u16::from_le_bytes([bytes[cur + 4], bytes[cur + 5]]),
                            name_offset: u16::from_le_bytes([bytes[cur + 6], bytes[cur + 7]]),
                        },
                        other => {
                            return Err(LinkError::new(
                                51,
                                format!("unsupported NE relocation target type {other}"),
                            ));
                        }
                    };
                    relocs.push(NeRelocRecord {
                        source_type,
                        flags: r_flags,
                        source_offset,
                        target,
                    });
                    cur += 8;
                }
            }
            segments.push(ParsedNeSegment {
                seg_num: (i + 1) as u8,
                sector_offset,
                file_offset,
                file_length,
                flags: seg_flags,
                min_alloc,
                data,
                relocs,
            });
        }

        // Parse Resident Name Table.
        let resident_names = parse_ne_name_table(bytes, lfanew + ne_restab, None)?;
        let module_name = resident_names
            .iter()
            .find(|(_, ord)| *ord == 0)
            .map(|(n, _)| n.clone())
            .unwrap_or_default();

        // Parse Non-Resident Name Table.
        let nonresident_names = if nrestab_abs != 0 && cbnrestab > 0 {
            parse_ne_name_table(bytes, nrestab_abs, Some(cbnrestab))?
        } else {
            Vec::new()
        };
        let description = nonresident_names
            .iter()
            .find(|(_, ord)| *ord == 0)
            .map(|(n, _)| n.clone())
            .unwrap_or_default();

        // Parse Module Reference Table + Imported Names Table.
        let mut import_modules = Vec::with_capacity(cmod);
        let modtab_start = lfanew + ne_modtab;
        let imptab_start = lfanew + ne_imptab;
        if modtab_start + cmod * 2 > bytes.len() {
            return Err(LinkError::new(51, "truncated NE Module Reference Table"));
        }
        for i in 0..cmod {
            let ofs =
                u16::from_le_bytes([bytes[modtab_start + i * 2], bytes[modtab_start + i * 2 + 1]])
                    as usize;
            let name_pos = imptab_start + ofs;
            if name_pos >= bytes.len() {
                return Err(LinkError::new(51, "NE imported module name out of bounds"));
            }
            let len = bytes[name_pos] as usize;
            if name_pos + 1 + len > bytes.len() {
                return Err(LinkError::new(51, "truncated NE imported module name"));
            }
            let name =
                String::from_utf8_lossy(&bytes[name_pos + 1..name_pos + 1 + len]).into_owned();
            import_modules.push(name);
        }

        // Parse Entry Table.
        let ent_start = lfanew + ne_enttab;
        if ent_start + ne_cbenttab > bytes.len() {
            return Err(LinkError::new(51, "truncated NE Entry Table"));
        }
        let entries = parse_ne_entry_table(&bytes[ent_start..ent_start + ne_cbenttab])?;

        // Parse Resource Table (if non-empty).
        let resources = if ne_rsrctab < ne_restab {
            parse_ne_resource_table(bytes, lfanew + ne_rsrctab, lfanew + ne_restab)?
        } else {
            Vec::new()
        };

        Ok(Self {
            lfanew,
            flags,
            autodata,
            heapsize,
            stacksize,
            init_cs,
            init_ip,
            align_shift,
            target_os,
            expected_win_ver,
            module_name,
            description,
            segments,
            resident_names,
            nonresident_names,
            import_modules,
            entries,
            resources,
        })
    }

    /// Look up an exported ordinal in the Entry Table.
    pub fn find_export_ordinal(&self, ordinal: u16) -> Option<&ParsedNeEntry> {
        self.entries.iter().find(|e| e.ordinal == ordinal)
    }

    /// Look up an exported symbol by name (case-insensitive) in Resident/Non-Resident Name Tables.
    pub fn find_export_name(&self, name: &str) -> Option<&ParsedNeEntry> {
        let ord = self
            .resident_names
            .iter()
            .chain(self.nonresident_names.iter())
            .find(|(n, o)| *o != 0 && n.eq_ignore_ascii_case(name))
            .map(|(_, o)| *o)?;
        self.find_export_ordinal(ord)
    }

    /// Look up a resource matching Win16 `FindResource` semantics (`id | 0x8000` for integer IDs).
    pub fn find_resource(
        &self,
        res_type: &ResourceId,
        res_id: &ResourceId,
    ) -> Option<&ParsedNeResource> {
        let id_match = |a: &ResourceId, raw: u16, b: &ResourceId| match (a, b) {
            (ResourceId::Int(_), ResourceId::Int(want)) => raw == (*want | 0x8000),
            (ResourceId::Name(n1), ResourceId::Name(n2)) => n1.eq_ignore_ascii_case(n2),
            _ => false,
        };
        let type_match = |a: &ResourceId, b: &ResourceId| match (a, b) {
            (ResourceId::Int(x), ResourceId::Int(y)) => (*x | 0x8000) == (*y | 0x8000),
            (ResourceId::Name(n1), ResourceId::Name(n2)) => n1.eq_ignore_ascii_case(n2),
            _ => false,
        };
        self.resources
            .iter()
            .find(|r| type_match(&r.res_type, res_type) && id_match(&r.res_id, r.raw_id, res_id))
    }
}

fn parse_ne_name_table(
    bytes: &[u8],
    start: usize,
    max_len: Option<usize>,
) -> Result<Vec<(String, u16)>, LinkError> {
    let limit = max_len.map_or(bytes.len(), |n| (start + n).min(bytes.len()));
    let mut pos = start;
    let mut out = Vec::new();
    while pos < limit {
        let len = bytes[pos] as usize;
        pos += 1;
        if len == 0 {
            break;
        }
        if pos + len + 2 > limit {
            return Err(LinkError::new(51, "truncated NE name table entry"));
        }
        let name = String::from_utf8_lossy(&bytes[pos..pos + len]).into_owned();
        pos += len;
        let ord = u16::from_le_bytes([bytes[pos], bytes[pos + 1]]);
        pos += 2;
        out.push((name, ord));
    }
    Ok(out)
}

fn parse_ne_entry_table(tab: &[u8]) -> Result<Vec<ParsedNeEntry>, LinkError> {
    let mut pos = 0usize;
    let mut ordinal: u16 = 1;
    let mut out = Vec::new();
    while pos < tab.len() {
        let count = tab[pos] as usize;
        pos += 1;
        if count == 0 {
            break;
        }
        if pos >= tab.len() {
            return Err(LinkError::new(
                51,
                "truncated NE Entry Table bundle indicator",
            ));
        }
        let ind = tab[pos];
        pos += 1;
        if ind == 0x00 {
            ordinal = ordinal.saturating_add(count as u16);
        } else if ind == 0xFF {
            for _ in 0..count {
                if pos + 6 > tab.len() {
                    return Err(LinkError::new(51, "truncated NE moveable entry"));
                }
                let flags = tab[pos];
                let seg_num = tab[pos + 3];
                let offset = u16::from_le_bytes([tab[pos + 4], tab[pos + 5]]);
                out.push(ParsedNeEntry {
                    ordinal,
                    movable: true,
                    flags,
                    seg_num,
                    offset,
                });
                ordinal = ordinal.saturating_add(1);
                pos += 6;
            }
        } else {
            for _ in 0..count {
                if pos + 3 > tab.len() {
                    return Err(LinkError::new(51, "truncated NE fixed entry"));
                }
                let flags = tab[pos];
                let offset = u16::from_le_bytes([tab[pos + 1], tab[pos + 2]]);
                out.push(ParsedNeEntry {
                    ordinal,
                    movable: false,
                    flags,
                    seg_num: ind,
                    offset,
                });
                ordinal = ordinal.saturating_add(1);
                pos += 3;
            }
        }
    }
    Ok(out)
}

fn parse_ne_resource_table(
    bytes: &[u8],
    rsrc_start: usize,
    rsrc_end: usize,
) -> Result<Vec<ParsedNeResource>, LinkError> {
    if rsrc_start + 2 > rsrc_end || rsrc_end > bytes.len() {
        return Err(LinkError::new(51, "truncated NE Resource Table"));
    }
    let shift = u16::from_le_bytes([bytes[rsrc_start], bytes[rsrc_start + 1]]);
    if shift > 15 {
        return Err(LinkError::new(
            51,
            format!("invalid NE rscAlignShift {shift}"),
        ));
    }
    let decode_res_id = |raw: u16| -> Result<ResourceId, LinkError> {
        if (raw & 0x8000) != 0 {
            Ok(ResourceId::Int(raw & 0x7FFF))
        } else {
            let p = rsrc_start + raw as usize;
            if p >= rsrc_end {
                return Err(LinkError::new(
                    51,
                    "NE resource string offset out of bounds",
                ));
            }
            let len = bytes[p] as usize;
            if p + 1 + len > rsrc_end {
                return Err(LinkError::new(51, "truncated NE resource string"));
            }
            Ok(ResourceId::Name(
                String::from_utf8_lossy(&bytes[p + 1..p + 1 + len]).into_owned(),
            ))
        }
    };

    let mut pos = rsrc_start + 2;
    let mut out = Vec::new();
    while pos + 2 <= rsrc_end {
        let rt_type = u16::from_le_bytes([bytes[pos], bytes[pos + 1]]);
        if rt_type == 0 {
            break;
        }
        if pos + 8 > rsrc_end {
            return Err(LinkError::new(51, "truncated NE TYPEINFO header"));
        }
        let count = u16::from_le_bytes([bytes[pos + 2], bytes[pos + 3]]) as usize;
        pos += 8;
        let res_type = decode_res_id(rt_type)?;
        for _ in 0..count {
            if pos + 12 > rsrc_end {
                return Err(LinkError::new(51, "truncated NE NAMEINFO entry"));
            }
            let rn_off = u16::from_le_bytes([bytes[pos], bytes[pos + 1]]) as usize;
            let rn_len = u16::from_le_bytes([bytes[pos + 2], bytes[pos + 3]]) as usize;
            let rn_flags = u16::from_le_bytes([bytes[pos + 4], bytes[pos + 5]]);
            let rn_id = u16::from_le_bytes([bytes[pos + 6], bytes[pos + 7]]);
            pos += 12;

            let file_offset = rn_off << shift;
            let byte_len = rn_len << shift;
            if file_offset + byte_len > bytes.len() {
                return Err(LinkError::new(51, "NE resource payload out of bounds"));
            }
            out.push(ParsedNeResource {
                res_type: res_type.clone(),
                res_id: decode_res_id(rn_id)?,
                raw_id: rn_id,
                flags: rn_flags,
                file_offset,
                data: bytes[file_offset..file_offset + byte_len].to_vec(),
            });
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host_omf::Object;

    #[test]
    fn parse_def_handles_vbesvga_and_grabber_exports_imports_and_auto_ordinals() {
        let vbe_def = r#"
; Win3.1 Display Driver DEF
LIBRARY     DISPLAY
DESCRIPTION 'VBESVGA : Multi-resolution multi-depth VESA driver.'
EXETYPE     WINDOWS
DATA        PRELOAD FIXED SINGLE
SEGMENTS
    _TEXT PRELOAD FIXED SHARED
EXPORTS
    BitBlt              @1
    ColorInfo           @2
    Enable              @5
    DeviceMode          @13 NODATA
    Inquire             @101
    GetDriverResourceID @450
    UserRepaintDisable  @500
IMPORTS
    ScreenSwitchEnable  = KEYBOARD.100
    __A000              = KERNEL.174
    __WinFlags          = KERNEL.178
    AllocSelector       = KERNEL.175
"#;
        let def = parse_def(vbe_def).expect("parse vbesvga def");
        assert!(def.is_library);
        assert_eq!(def.module_name, "DISPLAY");
        assert_eq!(
            def.description,
            "VBESVGA : Multi-resolution multi-depth VESA driver."
        );
        assert_eq!(def.data_mode, DefDataMode::Single);
        assert_eq!(def.exports.len(), 7);
        assert_eq!(def.exports[3].export_name, "DeviceMode");
        assert_eq!(def.exports[3].ordinal, 13);
        assert!(def.exports[3].no_data);
        assert_eq!(def.exports[6].ordinal, 500);
        assert_eq!(def.imports.len(), 4);
        assert_eq!(def.imports[0].module_name, "KEYBOARD");
        assert_eq!(def.imports[0].target, DefImportTarget::Ordinal(100));

        // Grabber DEF: `WEP` omits `@24` -> must auto-assign `@24` after `@23`!
        let grb_def = "LIBRARY GRABBER\nEXETYPE WINDOWS\nPROTMODE\nDATA NONE\nEXPORTS\n\tPaintScreen @1\n\tTranslateWinToFScreen @23\n\tWEP\n";
        let g = parse_def(grb_def).expect("parse grabber def");
        assert!(g.protmode);
        assert_eq!(g.data_mode, DefDataMode::None);
        assert_eq!(g.exports[2].export_name, "WEP");
        assert_eq!(g.exports[2].ordinal, 24);
    }

    #[test]
    fn link_ne_dll_roundtrips_sparse_exports_imports_dgroup_thunks_and_all_resource_types() {
        let dir = std::env::temp_dir().join(format!("rust16-ne-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();

        // Synthetic minimal valid .CUR (1 32x32 1bpp image), .ICO (1 16x16 1bpp image), .BMP (BM header + 16B DIB), OEMBIN.
        let mut cur = vec![0u8; 6 + 16 + 40];
        cur[2] = 2; // CUR
        cur[4] = 1; // 1 image
        cur[6] = 32;
        cur[7] = 32;
        cur[10..12].copy_from_slice(&4u16.to_le_bytes()); // xHotspot = 4
        cur[12..14].copy_from_slice(&7u16.to_le_bytes()); // yHotspot = 7
        cur[14..18].copy_from_slice(&40u32.to_le_bytes());
        cur[18..22].copy_from_slice(&22u32.to_le_bytes());
        cur[22..26].copy_from_slice(&40u32.to_le_bytes()); // biSize
        cur[26..30].copy_from_slice(&32u32.to_le_bytes()); // biWidth
        cur[30..34].copy_from_slice(&64u32.to_le_bytes()); // biHeight (2*32)
        cur[34..36].copy_from_slice(&1u16.to_le_bytes()); // biPlanes
        cur[36..38].copy_from_slice(&1u16.to_le_bytes()); // biBitCount
        fs::write(dir.join("normal.cur"), &cur).unwrap();

        let mut ico = cur.clone();
        ico[2] = 1; // ICO
        ico[6] = 16;
        ico[7] = 16;
        fs::write(dir.join("sample.ico"), &ico).unwrap();

        let mut bmp = Vec::new();
        bmp.extend_from_slice(b"BM");
        bmp.extend_from_slice(&[0u8; 12]); // rest of 14B BITMAPFILEHEADER
        bmp.extend_from_slice(&[0x0C, 0, 0, 0, 16, 0, 16, 0, 1, 0, 1, 0, 0xAA, 0x55]);
        fs::write(dir.join("restore.bmp"), &bmp).unwrap();
        fs::write(dir.join("config.bin"), b"CFG96DPI").unwrap();
        fs::write(dir.join("fonts.bin"), b"FNTDATA").unwrap();

        let manifest = r#"{
            "cursors": [
                { "id": 32512, "path": "normal.cur", "flags": ["PRELOAD", "FIXED"] },
                { "id": 34512, "path": "normal.cur", "flags": ["PRELOAD"] }
            ],
            "icons": [{ "id": 32512, "path": "sample.ico" }],
            "bitmaps": [
                { "id": 32747, "path": "restore.bmp", "flags": ["PRELOAD"] },
                { "id": 34747, "path": "restore.bmp", "flags": ["PRELOAD"] },
                { "id": 36747, "path": "restore.bmp", "flags": ["PRELOAD"] }
            ],
            "oembin": [
                { "id": 1, "path": "config.bin", "flags": ["PRELOAD"] },
                { "id": 2001, "path": "config.bin", "flags": ["PRELOAD"] },
                { "id": 4001, "path": "config.bin", "flags": ["PRELOAD"] },
                { "name": "FONTS", "path": "fonts.bin" }
            ],
            "strings": [{ "id": 1, "value": "Rust16 Display" }, { "id": 17, "value": "Page2" }],
            "version": {
                "file_version": [0, 99, 0, 0],
                "product_version": [0, 99, 0, 0],
                "file_type": 3,
                "file_subtype": 4,
                "strings": {
                    "CompanyName": "Rust16",
                    "InternalName": "DISPLAY",
                    "FileDescription": "Pure Rust16 VBESVGA"
                }
            }
        }"#;
        let manifest_path = dir.join("res_manifest.json");
        fs::write(&manifest_path, manifest).unwrap();
        let compiled_res = compile_res_manifest(&manifest_path).expect("compile res manifest");

        // Build synthetic OMF object exercising DGROUP, __RUST16_DGROUP, IMPORTS (Far32/Seg16/Near16), Thunk16, sparse exports.
        let mut obj = Object::new("drv_mod");
        obj.rodata.define("BANNER", 2, b"VBESVGA\0");
        obj.data.define("STATE_VAR", 2, &0x1234u16.to_le_bytes());
        obj.bss.define("SCRATCH_BSS", 2, 64);

        obj.code.public("BitBlt");
        obj.code.emit(&[0xB8]); // mov ax, seg __RUST16_DGROUP
        obj.code.seg_reloc(SYM_RUST16_DGROUP);
        obj.code.emit(&[0x8E, 0xD8]); // mov ds, ax
        obj.code.emit(&[0xB8]); // mov ax, seg __A000 (IMPORTORDINAL SEG16)
        obj.code.seg_reloc("__A000");
        obj.code.mov_reg_near(3, "__WinFlags", 0); // mov bx, offset __WinFlags (IMPORTORDINAL OFF16)
        obj.code.mov_reg_near(1, "STATE_VAR", 0); // mov cx, offset STATE_VAR (DGROUP Near16)
        obj.code.mov_reg_thunk(2, "HelperFn"); // mov dx, thunk HelperFn
        obj.code.far_call("AllocSelector"); // IMPORTORDINAL PTR32
        obj.code.far_call("HelperFn"); // INTERNALREF PTR32
        obj.code.emit(&[0xCA, 0x04, 0x00]); // retf 4

        obj.code.public("HelperFn");
        obj.code.emit(&[0x31, 0xC0, 0xCB]); // xor ax, ax; retf

        obj.code.public("GetDriverResourceID");
        obj.code.emit(&[0xCB]);

        obj.code.public("UserRepaintDisable");
        obj.code.emit(&[0xCB]);

        let parsed_obj = host_omf::decode(&obj.finish_mir().unwrap(), "drv_mod.obj").unwrap();
        let def = parse_def(
            "LIBRARY DISPLAY\nDESCRIPTION 'Rust16 VBESVGA Test'\nEXETYPE WINDOWS\nDATA PRELOAD FIXED SINGLE\n\
             EXPORTS\n BitBlt @1\n GetDriverResourceID @450\n UserRepaintDisable @500 NODATA\n\
             IMPORTS\n __A000 = KERNEL.174\n __WinFlags = KERNEL.178\n AllocSelector = KERNEL.175\n",
        )
        .unwrap();

        let (ne_bytes, stats) = link_ne_objects(
            &[parsed_obj],
            &def,
            &compiled_res,
            &NeLinkOptions::default(),
        )
        .expect("link NE DLL");
        assert_eq!(stats.export_count, 3);
        assert_eq!(stats.import_module_count, 1);
        assert!(stats.thunk_bytes >= 11);

        let parsed = NeFile::parse(&ne_bytes).expect("parse NE DLL");
        assert_eq!(parsed.module_name, "DISPLAY");
        assert_eq!(parsed.description, "Rust16 VBESVGA Test");
        assert_eq!(parsed.target_os, NE_OS_WINDOWS);
        assert_eq!(parsed.expected_win_ver, NE_EXPVER_WIN31);
        assert_ne!(parsed.flags & NE_FLAG_LIBRARY, 0);
        assert_ne!(parsed.flags & NE_FLAG_SINGLEDATA, 0);
        assert_eq!(parsed.autodata, 3); // seg1=CODE, seg2=THUNK, seg3=DGROUP
        assert_eq!(parsed.segments.len(), 3);
        assert_eq!(parsed.import_modules, vec!["KERNEL"]);

        // Sparse ordinals @1, @450, @500!
        assert_eq!(parsed.find_export_ordinal(1).unwrap().seg_num, 1);
        assert_eq!(parsed.find_export_name("BitBlt").unwrap().ordinal, 1);
        assert_eq!(parsed.find_export_ordinal(450).unwrap().seg_num, 1);
        let e500 = parsed.find_export_ordinal(500).unwrap();
        assert_eq!(e500.flags & 0x02, 0); // NODATA cleared SINGLE_DATA bit!

        // Verify relocations in CODE segment (Seg16 __RUST16_DGROUP, Seg16 __A000, Off16 __WinFlags, Ptr32 AllocSelector);
        // same-segment `call far HelperFn` is relaxed to reloc-free `90 0E E8 rel16`!
        assert_eq!(stats.relaxed_calls, 1);
        let code_seg = &parsed.segments[0];
        assert_eq!(code_seg.relocs.len(), 4);
        assert!(code_seg.data.windows(3).any(|w| w == [0x90, 0x0E, 0xE8]));
        assert_eq!(
            code_seg.relocs[0].target,
            NeRelocTarget::InternalRef {
                seg_num: 3,
                offset: 0
            }
        );
        assert_eq!(code_seg.relocs[0].source_type, NE_RELOC_SEG16);
        assert_eq!(
            code_seg.relocs[1].target,
            NeRelocTarget::ImportOrdinal {
                mod_idx: 1,
                ordinal: 174
            }
        );
        assert_eq!(code_seg.relocs[2].source_type, NE_RELOC_OFF16);
        assert_eq!(
            code_seg.relocs[2].target,
            NeRelocTarget::ImportOrdinal {
                mod_idx: 1,
                ordinal: 178
            }
        );
        assert_eq!(code_seg.relocs[3].source_type, NE_RELOC_PTR32);
        assert_eq!(
            code_seg.relocs[3].target,
            NeRelocTarget::ImportOrdinal {
                mod_idx: 1,
                ordinal: 175
            }
        );
        // Every non-additive relocation site in CODE MUST hold 0xFFFF chain terminator!
        for r in &code_seg.relocs {
            let off = r.source_offset as usize;
            assert_eq!(
                u16::from_le_bytes([code_seg.data[off], code_seg.data[off + 1]]),
                0xFFFF
            );
        }

        // Verify 120/96/48 DPI bitmap lookup (incl. >= 0x8000 IDs!), cursors, OEMBIN int & string "FONTS", RT_STRING, RT_VERSION!
        for bmp_id in [32747u16, 34747, 36747] {
            let r = parsed
                .find_resource(&ResourceId::Int(RT_BITMAP), &ResourceId::Int(bmp_id))
                .expect("bitmap resource present");
            assert_eq!(&r.data[0..4], &[0x0C, 0, 0, 0]); // 14B BM header stripped!
        }
        assert!(
            parsed
                .find_resource(&ResourceId::Int(RT_GROUP_CURSOR), &ResourceId::Int(32512))
                .is_some()
        );
        assert!(
            parsed
                .find_resource(&ResourceId::Int(RT_GROUP_CURSOR), &ResourceId::Int(34512))
                .is_some()
        );
        let cur1 = parsed
            .find_resource(&ResourceId::Int(RT_CURSOR), &ResourceId::Int(1))
            .expect("RT_CURSOR #1");
        assert_eq!(u16::from_le_bytes([cur1.data[0], cur1.data[1]]), 4); // xHotspot
        assert_eq!(u16::from_le_bytes([cur1.data[2], cur1.data[3]]), 7); // yHotspot

        let cfg = parsed
            .find_resource(&ResourceId::Name("OEMBIN".into()), &ResourceId::Int(2001))
            .expect("OEMBIN 2001");
        assert!(cfg.data.starts_with(b"CFG96DPI"));
        let fnt = parsed
            .find_resource(
                &ResourceId::Name("OEMBIN".into()),
                &ResourceId::Name("FONTS".into()),
            )
            .expect("OEMBIN FONTS");
        assert!(fnt.data.starts_with(b"FNTDATA"));

        let str1 = parsed
            .find_resource(&ResourceId::Int(RT_STRING), &ResourceId::Int(1))
            .expect("RT_STRING bundle 1");
        assert_eq!(str1.data[0], 0); // slot 0 empty
        assert_eq!(str1.data[1], 14); // slot 1 len("Rust16 Display")
        assert_eq!(&str1.data[2..16], b"Rust16 Display");

        let ver = parsed
            .find_resource(&ResourceId::Int(RT_VERSION), &ResourceId::Int(1))
            .expect("RT_VERSION");
        assert_eq!(&ver.data[4..20], b"VS_VERSION_INFO\0");
        assert_eq!(
            u32::from_le_bytes([ver.data[20], ver.data[21], ver.data[22], ver.data[23]]),
            0xFEEF_04BD
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn link_ne_multi_segment_over_64k_weak_override_and_gc() {
        // CGU 1: 40 KiB code + weak rust16_abort + export EntryA calling EntryB (in CGU 2) + taking Thunk16/CodeOff16.
        let mut cgu1 = Object::new("cgu1");
        cgu1.code.public("EntryA");
        cgu1.code.far_call("EntryB");
        cgu1.code.far_call("rust16_abort");
        cgu1.code.mov_reg_thunk(0, "EntryB");
        cgu1.code.mov_reg_code_off(1, "EntryB", 0);
        cgu1.code.mov_reg_near(2, "CONST_STR", 0);
        cgu1.code.emit(&[0xCB]);
        cgu1.code.public("rust16_abort");
        cgu1.code.emit(&[0xCC, 0xEB, 0xFE]); // weak fallback
        cgu1.weak_publics.insert("rust16_abort".into());
        cgu1.code.emit(&vec![0x90; 40_000]);
        cgu1.rodata.define("CONST_STR", 2, b"MULTI_SEG_NE\0");

        // CGU 2: 36 KiB code (forces second NE CODE segment!) + strong rust16_abort + export EntryB.
        let mut cgu2 = Object::new("cgu2");
        cgu2.code.public("EntryB");
        cgu2.code.emit(&[0xB8, 0x01, 0x00, 0xCB]);
        cgu2.code.public("rust16_abort");
        cgu2.code.emit(&[0xFA, 0xF4]); // strong override (cli; hlt)
        cgu2.code.emit(&vec![0x90; 36_000]);

        // CGU 3: completely unreachable -> must be dropped by `--gc`!
        let mut cgu3 = Object::new("dead_cgu");
        cgu3.code.public("NeverCalled");
        cgu3.code.far_call("UndefinedShouldBePruned");
        cgu3.code.emit(&[0xCB]);

        let objs = vec![
            host_omf::decode(&cgu1.finish_mir().unwrap(), "cgu1.obj").unwrap(),
            host_omf::decode(&cgu2.finish_mir().unwrap(), "cgu2.obj").unwrap(),
            host_omf::decode(&cgu3.finish_mir().unwrap(), "dead_cgu.obj").unwrap(),
        ];
        let def = parse_def(
            "LIBRARY MULTISEG\nEXETYPE WINDOWS\nPROTMODE\nDATA NONE\n\
             EXPORTS\n EntryA @1\n EntryB @2\n",
        )
        .unwrap();

        let (ne_bytes, stats) = link_ne_objects(
            &objs,
            &def,
            &[],
            &NeLinkOptions {
                gc: true,
                icf: IcfMode::Safe,
                show_stats: false,
            },
        )
        .expect("multi-segment NE link with --gc");
        assert_eq!(stats.code_segments, 2);
        let parsed = NeFile::parse(&ne_bytes).expect("parse multi-segment NE");
        assert_eq!(parsed.segments.len(), 4); // CODE1, CODE2, THUNK, DGROUP (auto-created for RODATA!)
        assert_eq!(parsed.autodata, 4);
        assert_ne!(parsed.flags & NE_FLAG_PROTMODE, 0);
        assert_eq!(parsed.find_export_ordinal(1).unwrap().seg_num, 1);
        assert_eq!(parsed.find_export_ordinal(2).unwrap().seg_num, 2);

        // Verify `rust16_abort` call in CODE1 resolved to strong definition in CODE2 (seg_num=2, offset=4)!
        let abort_reloc = &parsed.segments[0].relocs[1];
        assert_eq!(
            abort_reloc.target,
            NeRelocTarget::InternalRef {
                seg_num: 2,
                offset: 4
            }
        );
    }

    #[test]
    fn parses_real_upstream_vbesvga_grabber_and_vdd_defs_when_available() {
        let base = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .map(|p| p.join("vbesvga.drv"));
        let Some(ref_dir) = base.filter(|p| p.is_dir()) else {
            return;
        };
        let vbe = parse_def(&fs::read_to_string(ref_dir.join("VBESVGA/mak/vbesvga.def")).unwrap())
            .expect("parse upstream vbesvga.def");
        assert_eq!(vbe.module_name, "DISPLAY");
        assert_eq!(vbe.exports.len(), 32);
        assert_eq!(vbe.imports.len(), 17);

        let grb = parse_def(&fs::read_to_string(ref_dir.join("VBEGRAB/GRABBER.DEF")).unwrap())
            .expect("parse upstream GRABBER.DEF");
        assert_eq!(grb.module_name, "GRABBER");
        assert_eq!(grb.exports.len(), 24);
        assert_eq!(grb.exports[23].export_name, "WEP");
        assert_eq!(grb.exports[23].ordinal, 24);

        let vdd = parse_def(&fs::read_to_string(ref_dir.join("VDDVBE/VDDVGA.DEF")).unwrap())
            .expect("parse upstream VDDVGA.DEF");
        assert_eq!(vdd.module_name, "VDDVGA");
        assert_eq!(vdd.exetype, "DEV386");
        assert_eq!(vdd.exports.len(), 1);
        assert_eq!(vdd.exports[0].export_name, "VDD_DDB");
        assert_eq!(vdd.exports[0].ordinal, 1);

        // Compile authentic Win3.1 .CUR/.ICO/.BMP assets from upstream res31!
        let manifest_json = format!(
            r#"{{
                "base_dir": "{}",
                "cursors": [{{ "id": 32512, "path": "normal.cur", "flags": ["PRELOAD", "FIXED"] }}],
                "icons":   [{{ "id": 32512, "path": "sample.ico" }}],
                "bitmaps": [{{ "id": 32747, "path": "restore.bmp", "flags": ["PRELOAD"] }}]
            }}"#,
            ref_dir
                .join("VBESVGA/res31")
                .to_string_lossy()
                .replace('\\', "\\\\")
        );
        let res = compile_res_manifest_str(&manifest_json, Path::new("."))
            .expect("compile real Win3.1 assets");
        assert_eq!(res.len(), 5); // RT_CURSOR + RT_GROUP_CURSOR + RT_ICON + RT_GROUP_ICON + RT_BITMAP
    }

    #[test]
    fn phase_k_ne_per_function_gc_safe_icf_rodata_dedup_64k_packing_and_near_call_relax() {
        let mut obj = Object::new("drv_k");
        obj.splittable_functions = true;

        obj.code.public("Enable");
        obj.code.far_call("helper_a");
        obj.code.far_call("helper_b");
        obj.code.mov_reg_near(0, "MSG_1", 0);
        obj.code.mov_reg_near(3, "MSG_2", 0);
        obj.code.emit(&[0xcb]);

        // Identical internal helpers -> fold in Safe & All ICF!
        obj.code.public("helper_a");
        obj.code.emit(&[0xb8, 5, 0, 0x90, 0x90, 0xcb]);
        obj.code.public("helper_b");
        obj.code.emit(&[0xb8, 5, 0, 0x90, 0x90, 0xcb]);

        // Identical exported stubs -> kept distinct in Safe ICF, folded in All ICF!
        obj.code.public("DeviceMode");
        obj.code.emit(&[0x31, 0xc0, 0xca, 0x04, 0x00]);
        obj.code.public("SetAttribute");
        obj.code.emit(&[0x31, 0xc0, 0xca, 0x04, 0x00]);

        // Unreachable 10 KiB dead function + 2 KiB dead RODATA in the SAME CGU!
        obj.code.public("dead_helper");
        obj.code.mov_reg_near(0, "DEAD_TBL", 0);
        obj.code.emit(&vec![0x90; 10_000]);
        obj.code.emit(&[0xcb]);

        obj.rodata.define("MSG_1", 2, b"SAME_RODATA_BLOB\0");
        obj.rodata.define("MSG_2", 2, b"SAME_RODATA_BLOB\0");
        obj.rodata.define("DEAD_TBL", 2, &vec![0xCC; 2048]);

        let parsed_obj = host_omf::decode(&obj.finish().unwrap(), "drv_k.obj").unwrap();
        let def = parse_def(
            "LIBRARY DISPLAY\nEXETYPE WINDOWS\nDATA PRELOAD FIXED SINGLE\n\
             EXPORTS\n Enable @5\n DeviceMode @13 NODATA\n SetAttribute @18 NODATA\n",
        )
        .unwrap();

        let (ne_safe, st_safe) = link_ne_objects(
            std::slice::from_ref(&parsed_obj),
            &def,
            &[],
            &NeLinkOptions {
                gc: true,
                icf: IcfMode::Safe,
                show_stats: false,
            },
        )
        .expect("NE Phase K Safe ICF");
        assert_eq!(st_safe.gc_dropped_atoms, 2); // dead_helper + DEAD_TBL
        assert!(st_safe.total_code_bytes < 100);
        assert_eq!(st_safe.icf_code_funcs, 1); // helper_b -> helper_a
        assert_eq!(st_safe.icf_rodata_items, 1); // MSG_2 -> MSG_1
        assert_eq!(st_safe.relaxed_calls, 2); // BOTH calls relaxed to 90 0E E8!
        assert_eq!(st_safe.reloc_count, 0); // ZERO NE relocs!
        let parsed_safe = NeFile::parse(&ne_safe).unwrap();
        assert_ne!(
            parsed_safe.find_export_ordinal(13).unwrap().offset,
            parsed_safe.find_export_ordinal(18).unwrap().offset,
        );

        let (ne_all, st_all) = link_ne_objects(
            std::slice::from_ref(&parsed_obj),
            &def,
            &[],
            &NeLinkOptions {
                gc: true,
                icf: IcfMode::All,
                show_stats: false,
            },
        )
        .expect("NE Phase K All ICF");
        assert_eq!(st_all.icf_code_funcs, 2); // helper_b + SetAttribute folded!
        let parsed_all = NeFile::parse(&ne_all).unwrap();
        assert_eq!(
            parsed_all.find_export_ordinal(13).unwrap().offset,
            parsed_all.find_export_ordinal(18).unwrap().offset,
        );
    }
}
