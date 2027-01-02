(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* zlib 1.4 (                  , DEV draft r0): RtCalleeClosedU at 1.4 names two model equalities (UW, CU; RtCuSpecEqU
   gives the pair) and CSTKU = ZC_U2W_STACK (W5U/U/Zc_iface 1.4,        's delta for                  ; RtStkInstU 1.4
   sets RCUncompress2 to that value). *)
(** * ZL2W.RtM3UInstC — BOUND / COMPRESS2 / UNCOMPRESS2 of m3u at the UBSan instance (       ,           ; split
                              takes every instance FIT).  NEW.
    The UBSan twin of the c2-family step of plain                  (asm_c2):        's                     
    (rt_bound_closed, rt_compress2_closed, rt_uncompress2_closed) at the instance's model (RtMSpec.rzc_spec cu_spec
    u2win_spec, RtCuSpec) and stacks (RtStkInstU.cstk_instU), with its named premises discharged:
    - C2EQ by live ZL2/C2Eq.c2_eq4_rt (              ; image-free);
    - UW / CU / UW0 / CU0 by RtCuSpecEqU.cu_u2win_spec_eqsU over live RtU2BytesF.u2_bytes;
    - CSTK / CSTKU: cstk_instU RCCompress2 / RCUncompress2 = ZC_WRAP_STACK, by computation (176 + Z_INFLATE_STACK).
    Built here over        's         RtCalleeClosedU and live RtM2UDefs; at route (E) it is re-built over the REPLACE
    pair (same statement names). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec Core.ZL2.C2Eq.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.ZL2W.RtM2UDefs Ubsan.ZL2W.RtEnvLXU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5U.U.Zc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtCuSpec Ubsan.ZL2W.RtCuSpecEqU
  Ubsan.ZL2W.RtU2BytesF UbsanAgrees.ZL2W.RtStkInstU UbsanAgrees.ZL2W.RtCalleeClosedU.
Open Scope Z_scope.


(** the two uncompress2 equalities at the instance (1.4: UW, CU; no destLen = 0 arm) *)
Definition asm_eqsU :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtCuSpecEqU.cu_u2win_spec_eqsU
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtU2BytesF.u2_bytes.

(** the instance's compress2 / uncompress2 stacks are the wrappers' budget (1.4: uncompress2's wrapper adds 48) *)
Lemma instU_CSTK : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtStkInstU.cstk_instU
  RCCompress2 = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Zc_iface.ZC_WRAP_STACK.
Proof. reflexivity. Qed.
Lemma instU_CSTKU : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtStkInstU.cstk_instU
  RCUncompress2 = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Zc_iface.ZC_U2W_STACK.
Proof. reflexivity. Qed.

Ltac asm_c2U := first [ exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.C2Eq.c2_eq4_rt | exact
  (proj1 asm_eqsU) | exact (proj2 asm_eqsU)
                      | exact instU_CSTK | exact instU_CSTKU ].

Section C.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Local Notation z := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.rzc_spec
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.cu_spec
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.u2win_spec).

Lemma bound_zU : rt_bound_spec z raddr rt_env rt_frame
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtStkInstU.cstk_instU.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtCalleeClosedU.rt_bound_closed;
  asm_c2U. Qed.

Lemma compress2_zU : rt_compress2_spec z raddr rt_env rt_frame rt_client
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtStkInstU.cstk_instU.
Proof. eapply
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtCalleeClosedU.rt_compress2_closed;
  asm_c2U. Qed.

Lemma uncompress2_zU : rt_uncompress2_spec z raddr rt_env rt_frame rt_client
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtStkInstU.cstk_instU.
Proof. eapply
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtCalleeClosedU.rt_uncompress2_closed;
  asm_c2U. Qed.
End C.
