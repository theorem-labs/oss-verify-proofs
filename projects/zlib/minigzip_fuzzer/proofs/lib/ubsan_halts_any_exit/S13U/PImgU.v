(* u6: submission 13's image module, naming gzio_fuzzer's patched UBSan image *)
(* u2_text_fix_mu: image module and pc module moved to minigzip-ubsan (MU) *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Export Tgt_minigzip_fuzzer_ubsan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition usegs : list Segment := Tgt_minigzip_fuzzer_ubsan.M.loaded_segments.
