(* mmap-port            (           the one "G switch" package): DRAFT.  The file-mode deflate arm (unit-d's
   M0J/IDcFileRTG,            86c6ce0f) closed by application of             's ZL2D6/Dp6_closedG.deflate_in_gG.
   NEW (draft). *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Rnd.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zlib_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2D6.Dp6_closedG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IDcFileRTG.
Module D6C := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2D6.Dp6_closedG.
Module IDcF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IDcFileRTG.
Open Scope Z_scope.

Section GSFF.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Variable dcstk : Z.
Hypothesis DCSTK : dcstk = Z_DEFLATE_STACK.

Theorem rt_deflate_file_brGS : IDcF.rt_deflate_spec_fileUG cu u2win dcstk.
Proof using CE__ RN__ cu u2win dcstk DCSTK. exact (IDcF.rt_deflate_file_brG cu u2win dcstk DCSTK D6C.deflate_in_gG). Qed.
End GSFF.
