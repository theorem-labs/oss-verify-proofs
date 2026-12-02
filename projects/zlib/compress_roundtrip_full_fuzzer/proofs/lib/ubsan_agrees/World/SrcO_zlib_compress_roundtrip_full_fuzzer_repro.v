(** [SrcO_zlib_compress_roundtrip_full_fuzzer_repro]: a second name that some texts of this proof library (the crc32
    and fuzz-entry walks, ZL2C, and ZL2W.RtImage) use for the memory image of the Plain build.  In the campaign tree
    it was a definitional alias of [Src_zlib_compress_roundtrip_full_fuzzer_repro]; here it is an alias of the
    repository's image of that SAME build, [OSSVerify.zlib.compress_roundtrip_full_fuzzer.images.Plain] (not of the
    unpatched original).  This file defines nothing new. *)
From OSSVerify.zlib.compress_roundtrip_full_fuzzer.images Require Plain.
Module M := Plain.M.
