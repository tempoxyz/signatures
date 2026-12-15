/* BRIDGE ASSUMPTION (replaces sail-arm's AArch64_TranslateAddress):
   flat memory.  The physical address is the low 56 bits of the virtual
   address, the memory is Normal, Inner/Outer Write-Back, Inner Shareable,
   untagged, Non-secure, and translation never faults.  This stands for the
   environment's page tables (user text/data/stack mapped RW Normal WB) and
   is the one semantic replacement in the slice. */
function AArch64_TranslateAddress (va, accdesc, aligned, size) = {
    wb : MemAttrHints = undefined;
    wb.attrs = MemAttr_WB;
    wb.hints = MemHint_RWA;
    wb.transient = false;
    memattrs : MemoryAttributes = undefined;
    memattrs.memtype = MemType_Normal;
    memattrs.inner = wb;
    memattrs.outer = wb;
    memattrs.shareability = Shareability_ISH;
    memattrs.tags = MemTag_Untagged;
    memattrs.notagaccess = false;
    memattrs.xs = 0b0;
    pa : FullAddress = undefined;
    pa.paspace = PAS_NonSecure;
    pa.address = va[55 .. 0];
    return(CreateAddressDescriptor(va, pa, memattrs))
}
