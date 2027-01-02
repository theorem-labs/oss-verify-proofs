(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* mmap-port            (           the one "G switch" package): DRAFT.  The file-mode deflate arm (unit-d's
   M0J/IDcFileRTG,            86c6ce0f) closed by application of             's ZL2D6/Dp6_closedG.deflate_in_gG.
   NEW (draft). *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2D6.Dp6_closedG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.IDcFileRTG.
Open Scope Z_scope.

Section GSFF.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Variable dcstk : Z.
Hypothesis DCSTK : dcstk = Z_DEFLATE_STACK.

Theorem rt_deflate_file_brGS :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.IDcFileRTG.rt_deflate_spec_fileUG cu u2win dcstk.
Proof using CE__ RN__ cu u2win dcstk DCSTK. exact
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.IDcFileRTG.rt_deflate_file_brG cu u2win dcstk DCSTK
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2D6.Dp6_closedG.deflate_in_gG). Qed.
End GSFF.
