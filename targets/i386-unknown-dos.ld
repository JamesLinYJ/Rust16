/* Linker script for 32-bit flat protected-mode DOS payloads (--hybrid).
 *
 * The hybrid launcher maps XMS memory at selector 0x08/0x10 base = xms_base:
 *   0x0000_0800 .. 0x0000_0FFF : Dos32BootInfo (112 B) + RM/PM trampolines
 *   0x0000_1000 .. _bss_end    : Single contiguous PT_LOAD (.text/.rodata/.data/.bss)
 *   heap_base   .. heap_end    : 32-bit FreeListHeap (4 KiB aligned)
 *   stack_bottom.. stack_top   : 64 KiB protected-mode stack
 */
ENTRY(_start32)

PHDRS {
    flat PT_LOAD FLAGS(7); /* PF_R | PF_W | PF_X */
}

SECTIONS {
    . = 0x00001000;
    _image_start = .;

    .text : ALIGN(16) {
        KEEP(*(.text.entry))
        KEEP(*(.text._start32))
        *(.text .text.*)
    } :flat

    .rodata : ALIGN(4) {
        *(.rodata .rodata.*)
    } :flat

    .data : ALIGN(4) {
        *(.data .data.*)
    } :flat

    . = ALIGN(4);
    _bss_start = .;
    .bss (NOLOAD) : ALIGN(4) {
        *(.bss .bss.*)
        *(COMMON)
    } :flat
    . = ALIGN(4);
    _bss_end = .;
    _image_end = .;

    /DISCARD/ : {
        *(.comment)
        *(.eh_frame*)
        *(.note*)
        *(.debug*)
        *(.ARM.*)
    }
}
