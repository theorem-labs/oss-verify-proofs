(* Modified by KAI-YUE, 2026-12: made from parts of projects/libtasn1/asn1_get_length_der_fuzzer/proofs/lib/H/GldHarness.v (the tactic setup) and projects/libtasn1/asn1_get_length_der_fuzzer/proofs/lib/H/GldUbsan.v (the plain image and harness_plain) at commit theorem-labs/oss-verify-proofs@2f21ce7a9, for this binary. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib Require Import Tac Bytes.
From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc Require RProgAt.
Import OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac. From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc Require Import RProgNotJ. From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc Require Import RProgNot. From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib Require Import NElim. From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc Require RegFold. From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc Require RProgAt. From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc Require JunkAbs.


From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.H Require Import LenPlain BerTag BerLoop BerHarness BerTop.
Import ListNotations.
Open Scope bv_scope.

Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.Step.step2_with rp rpm vh ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac.astep2_with rp rpm vh.
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.SysStep.step_ecall ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac.astep_ecall.
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.Step.solve_load ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac.asolve_load.
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.Step.solve_cond ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac.asolve_cond.
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.Step.step ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac.astep2.
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.Step.stepz ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac.astep2.
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.Step.stepz_fast ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac.astep2_fast.
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.SysStep.sys_nret ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac.asys_nret.
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.Tac.post_call segs m ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac.apost_call segs m.

(* [comment removed for export] *)
(* [comment removed for export] *)
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.Step.simp_regs ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RegFold.simp_regs_f.
(* [comment removed for export] *)
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac.find_t_eval k t ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.find_t_eval_at k t.
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.Step.split_for_access H segs m A cs kn n ::=
  OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.JunkAbs.split_for_access_abs H segs m A cs kn n.

From OSSVerify.libtasn1.asn1_get_length_ber_fuzzer.images Require Plain.

(* The published plain binary, at its link-time addresses. *)
Definition P_img : RImg := {| img_segs := Plain.M.loaded_segments; sym := fun k => k |}.

Lemma P_lencode : @CodeAtT (@img_segs P_img) (@sym P_img 0x12b08) gldp_prog.
Proof. apply code_checkb_t_ok. vm_compute. reflexivity. Qed.
Lemma P_code : @CodeAtT (@img_segs P_img) (@sym P_img 0x12ae0) ber_prog.
Proof. apply code_checkb_t_ok. vm_compute. reflexivity. Qed.
Lemma P_rel : RelCode (@sym P_img 0x12ae0) 872.
Proof. unfold RelCode, rel_code. cbn. lia. Qed.

Lemma P_len : @len_contract P_img.
Proof.
  unfold len_contract. intros until N. intros DER PR QR -> LEN LC DISJ.
  assert (EP : bv_unsigned (Z_to_bv 64 P) = P) by (apply unsigned_lit; lia).
  assert (EQ : bv_unsigned (Z_to_bv 64 Q) = Q) by (apply unsigned_lit; lia).
  eapply evt_cut.
  - eapply (@gldp_spec P_img P_lencode); rewrite ?EP, ?EQ; try eassumption; try reflexivity; lia.
  - intros ms' HP. unfold gld_post in HP. rewrite EP, EQ in HP. apply evt_done. exact HP.
Qed.

(* LLVMFuzzerTestOneInput of the published plain binary: given 160 bytes of stack and an
   input buffer of any length below them, it returns 0 with sp restored, having changed
   nothing outside those 160 bytes. *)
Theorem harness_plain : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (der : list byte) (lo : Z),
  stk Plain.M.loaded_segments m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 160)%Z ->
  bytes_at Plain.M.loaded_segments m (bv_unsigned a0) der -> bv_unsigned a0 <> 0%Z ->
  a1 = Z_to_bv 64 (Z.of_nat (length der)) ->
  (bv_unsigned a0 + Z.of_nat (length der) <= lo)%Z ->
  evt Plain.M.loaded_segments (@hrn_post P_img ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 der lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x12ae0) fc None m (seg_rom Plain.M.loaded_segments)).
Proof. exact (@hrn_spec P_img P_code P_rel P_len). Qed.

Print Assumptions harness_plain.
