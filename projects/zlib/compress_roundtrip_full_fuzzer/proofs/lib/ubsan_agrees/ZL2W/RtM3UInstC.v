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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2 Require Import RtMProg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.C2Eq.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require Import RtM2UDefs RtEnvLXU.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtCuSpec RtCuSpecEqU RtU2BytesF RtStkInstU RtCalleeClosedU.
Open Scope Z_scope.

(* kitfix4 alias stage: Module RMSc := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module CCc := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtCalleeClosedU expanded *)
(* kitfix4 alias stage: Module CSc := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtCuSpec expanded *)
(* kitfix4 alias stage: Module CSEc := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtCuSpecEqU expanded *)
(* kitfix4 alias stage: Module U2Fc := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtU2BytesF expanded *)
(* kitfix4 alias stage: Module SKIc := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtStkInstU expanded *)
(* kitfix4 alias stage: Module C2Ec := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.C2Eq expanded *)

(** the two uncompress2 equalities at the instance (1.4: UW, CU; no destLen = 0 arm) *)
Definition asm_eqsU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtCuSpecEqU.cu_u2win_spec_eqsU OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtU2BytesF.u2_bytes.

(** the instance's compress2 / uncompress2 stacks are the wrappers' budget (1.4: uncompress2's wrapper adds 48) *)
Lemma instU_CSTK : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtStkInstU.cstk_instU RCCompress2 = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zc_iface.ZC_WRAP_STACK.
Proof. reflexivity. Qed.
Lemma instU_CSTKU : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtStkInstU.cstk_instU RCUncompress2 = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zc_iface.ZC_U2W_STACK.
Proof. reflexivity. Qed.

Ltac asm_c2U := first [ exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.C2Eq.c2_eq4_rt | exact (proj1 asm_eqsU) | exact (proj2 asm_eqsU)
                      | exact instU_CSTK | exact instU_CSTKU ].

Section C.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Local Notation z := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.rzc_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtCuSpec.u2win_spec).

Lemma bound_zU : rt_bound_spec z raddr rt_env rt_frame OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtStkInstU.cstk_instU.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtCalleeClosedU.rt_bound_closed; asm_c2U. Qed.

Lemma compress2_zU : rt_compress2_spec z raddr rt_env rt_frame rt_client OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtStkInstU.cstk_instU.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtCalleeClosedU.rt_compress2_closed; asm_c2U. Qed.

Lemma uncompress2_zU : rt_uncompress2_spec z raddr rt_env rt_frame rt_client OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtStkInstU.cstk_instU.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtCalleeClosedU.rt_uncompress2_closed; asm_c2U. Qed.
End C.
