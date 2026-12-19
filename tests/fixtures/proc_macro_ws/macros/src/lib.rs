extern crate proc_macro;

use proc_macro::{TokenStream, TokenTree};

/// Function-like proc macro running on host while targeting 16-bit DOS.
#[proc_macro]
pub fn make_magic(_input: TokenStream) -> TokenStream {
    "0x2A2Au16".parse().unwrap()
}

/// Derive macro implementing `const fn tag_name(&self) -> &'static str`.
#[proc_macro_derive(TagName)]
pub fn derive_tag_name(input: TokenStream) -> TokenStream {
    let mut tokens = input.into_iter();
    let mut struct_name = None;
    while let Some(tt) = tokens.next() {
        if let TokenTree::Ident(id) = tt {
            if id.to_string() == "struct" {
                if let Some(TokenTree::Ident(name)) = tokens.next() {
                    struct_name = Some(name.to_string());
                    break;
                }
            }
        }
    }
    let name = struct_name.expect("TagName requires a struct");
    format!("impl {name} {{ pub const fn tag_name(&self) -> &'static str {{ \"{name}\" }} }}")
        .parse()
        .unwrap()
}
