(** * GzU.UImage — gzio_fuzzer's UBSan image with harness patches 01-03 (U4)
(* u2_text_fix_mu: image module and pc module moved to minigzip-ubsan (MU) *)

    [usegs]: the loaded segments of the patched UBSan build (port-dict's Tgt_gzio_fuzzer_ubsan from the
    grader's rebuild, sha256 19f9a533...).  The U4 walks prove the plain gz statements ([GzContracts]) at
    [usegs] and [GzPcU]'s tables.  U1's tree also has [Lib.Image.usegs], the same term. *)

From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Tgt_minigzip_fuzzer_ubsan.

Definition usegs : list Segment := Tgt_minigzip_fuzzer_ubsan.M.loaded_segments.
