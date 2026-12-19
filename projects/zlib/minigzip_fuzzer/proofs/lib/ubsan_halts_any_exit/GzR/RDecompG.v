(** * GzR.RDecompG — gz_decomp's machine segments for the G family, at zlib 1.4

    [14] At zlib 1.4 the gzip-read (G) family and the empty-file family walk the SAME code of gz_decomp
    (0x1ef2c - 0x1f090): the segments are [GzR.RDecomp14]'s ([gdc_entry], [gdc_head_avail], [gdc_head_inflate],
    [gdc_avail_m1], [gdc_eoi_again], [gdc_eoi_err], [gdc_avail_go], [gdc_infl_ret], [gdc_rc_corrupt], [gdc_rc_mem],
    [gdc_rc_data], [gdc_rc_trail], [gdc_rc_loop], [gdc_rc_done], [gdc_tail]; pcs [PC_GDC_*], literals [GDC_MSG_*]).
    This text re-exports them under its old module name, so that [GzR.PDecompGS] / [PDecompG] keep one import.

    The 1.3.1 walk that stood here (pcs [PC_GFD_*], segments [gfd_*]) described code that 1.4 no longer has: the
    frame is 96 bytes (80 before), the loop tests [strm->avail_in == 0] first, inflate's result is classified after
    the junk store, and every gz_error call returns to the tail. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Export RDecomp14.
