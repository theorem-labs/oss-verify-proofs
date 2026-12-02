(* mmap-port            (           the one "G switch" package;                      Dp6_closedG BUILT): DRAFT.  The
   package's two closures over             's D6 at G (ZL2D6/Dp6_closedG.deflate_in_gG : Dp6_stmtG.deflate_in_stmtG):
   - the producibility WITNESS closed: deflate() at every geometry from deflateInit2_'s own post (ZL2D6/Dp6_witG), with
     the D6 G top applied, and its two named points (windowBits 9 / memLevel 5, and 15 / 8);
   - the CALL arm closed: M0J/IDcRTG at deflate_in_gG.
   With M0J/GSwitchG (init and end arms at RtM0DRepG) these are the three arms at the G stream rep.  NEW (draft). *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Rnd.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zlib_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2D6.Dp6_closedG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2D6.Dp6_witG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IDcRTG.
Module D6C := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2D6.Dp6_closedG.
Module W6 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2D6.Dp6_witG.
Module IDcG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IDcRTG.
Open Scope Z_scope.

(** the witness, closed: deflate() at every geometry from the state deflateInit2_ produced *)
Definition deflate_in_after_init_closed := W6.deflate_in_after_initG D6C.deflate_in_gG.
Definition deflate_in_after_init_wb9_ml5_closed := W6.deflate_in_after_init_wb9_ml5 D6C.deflate_in_gG.
Definition deflate_in_after_init_wb15_ml8_closed := W6.deflate_in_after_init_wb15_ml8 D6C.deflate_in_gG.
(* r2 (after window JE): the witness at memLevel 1, windowBits 9 *)
Definition deflate_in_after_init_wb9_ml1_closed := W6.deflate_in_after_init_wb9_ml1 D6C.deflate_in_gG.

(** the call arm, closed *)
Section GSF.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Variable dcstk : Z.
Hypothesis DCSTK : dcstk = Z_DEFLATE_STACK.

Theorem rt_deflate_brGS : IDcG.rt_deflate_specUG cu u2win dcstk.
Proof using CE__ RN__ cu u2win dcstk DCSTK. exact (IDcG.rt_deflate_brG cu u2win dcstk DCSTK D6C.deflate_in_gG). Qed.
End GSF.
