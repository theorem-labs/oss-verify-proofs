(* Modified by KAI-YUE, 2026-12: made from parts of projects/libtasn1/asn1_get_length_der_fuzzer/proofs/lib/H/GldHarness.v at commit theorem-labs/oss-verify-proofs@2f21ce7a9: the tactic setup, hrn_post and the statement of hrn_spec, for 160 bytes of stack; the proof is new. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib Require Import Tac Bytes.
From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc Require RProgAt.
Import OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac. From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc Require Import RProgNotJ. From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc Require Import RProgNot. From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib Require Import NElim. From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc Require RegFold. From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc Require RProgAt. From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc Require JunkAbs.


From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.H Require Import LenPlain BerTag BerLoop BerHarness.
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

Section Img.
  Context {IMG : RImg}.
  Context {CODE_ber : CodeAtT img_segs (sym 0x12ae0) ber_prog}.
  Context {RB_ber : RelCode (sym 0x12ae0) 872}.
  Context {SPEC_len : len_contract}.

(* LLVMFuzzerTestOneInput returns 0 to its caller with every callee-saved register
   (sp included) restored, having changed only the 160 bytes below sp. *)
Definition hrn_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (p : word) (der : list byte) (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom img_segs)
    /\ munch [(bv_unsigned sp - 160, bv_unsigned sp)%Z] m m' /\ wmono img_segs m m'
    /\ stk img_segs m' lo (bv_unsigned sp) /\ bytes_at img_segs m' (bv_unsigned p) der.

Lemma hrn_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (der : list byte) (lo : Z),
  stk img_segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 160)%Z ->
  bytes_at img_segs m (bv_unsigned a0) der -> bv_unsigned a0 <> 0%Z ->
  a1 = Z_to_bv 64 (Z.of_nat (length der)) ->
  (bv_unsigned a0 + Z.of_nat (length der) <= lo)%Z ->
  evt img_segs (hrn_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 der lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (sym 0x12ae0)) fc None m (seg_rom img_segs)).
Proof.
  intros until lo. intros ST LO DER A0NZ -> SEP.
  pose proof (munch_refl [(bv_unsigned sp - 160, bv_unsigned sp)%Z] m) as MU. pose proof (wmono_refl img_segs m) as WM.
  pose proof (bytes_at_bound _ _ _ _ DER) as PB.
  assert (LO0 : (0 <= lo)%Z) by (destruct ST as [? _]; assumption).
  pose proof (bv_unsigned_in_range 64 sp) as SB. unfold bv_modulus in SB.
  pose proof (bv_unsigned_in_range 64 a0) as AB.
  assert (ESP : sp = Z_to_bv 64 (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (EA : a0 = Z_to_bv 64 (bv_unsigned a0)) by (symmetry; apply Z_to_bv_bv_unsigned).
  unfold hrn_post. remember (bv_unsigned sp) as V eqn:EV. remember (bv_unsigned a0) as P eqn:EP. clear EV EP.
  match goal with |- evt _ ?Q _ => set (QQ := Q) end. rewrite ESP, EA. subst QQ.
  zstep. zstep. brk K.
  { (* size > 512: return 0 at once *) zstep. zstep. rewrite <- ESP. finish. }
  destruct (stk_carve img_segs m lo V 16%nat ST ltac:(lia)) as (ST' & jk & FR). clear ST.
  change (Z.of_nat 16) with 16%Z in *.
  zstep. replace (V + -16)%Z with (V - 16)%Z by lia. zstep.
  apply (rw_cells_split_CB _ _ _ [] 8 _ _ [4; 4]%nat) in FR; [|reflexivity]. cbn [app mk_CB_cells] in FR.
  apply (rw_cells_app_split img_segs _ (V - 16) [_] [_; _]) in FR. destruct FR as [F1 F2].
  cbn [cells_size csize Nat.add] in F2. change (Z.of_nat 4) with 4%Z in F2. replace (V - 16 + 4)%Z with (V - 12)%Z in F2 by lia.
  apply (rw_cells_app_split img_segs _ (V - 12) [_] [_]) in F2. destruct F2 as [F2 F3].
  cbn [cells_size csize Nat.add] in F3. change (Z.of_nat 4) with 4%Z in F3. replace (V - 12 + 4)%Z with (V - 8)%Z in F3 by lia.
  zstep. replace (V - 16 + 4)%Z with (V - 12)%Z by lia. zstep.
  call (@ber_spec IMG CODE_ber RB_ber SPEC_len (V - 16) lo). all: try eassumption; try reflexivity; try lia.
  match goal with A : rw_cells _ ?mm (V - 12) [C4 ?w], B : rw_cells _ ?mm (V - 16) [CB 4 ?j] |- _ =>
    assert (FJ : rw_cells img_segs mm (V - 16) ([CB 4 j] ++ [C4 w] ++ [C8 ra]));
    [ apply rw_cells_app_join; [exact B|]; cbn [cells_size csize Nat.add]; change (Z.of_nat 4) with 4%Z;
      replace (V - 16 + 4)%Z with (V - 12)%Z by lia; apply rw_cells_app_join; [exact A|];
      cbn [cells_size csize Nat.add]; change (Z.of_nat 4) with 4%Z; replace (V - 12 + 4)%Z with (V - 8)%Z by lia; exact F3
    | clear A B F3; cbn [app] in FJ ] end.
  zstep. zstep. replace (V - 16 + 16)%Z with V by lia. rewrite <- ESP.
  match goal with C : stk _ ?mm lo (V - 16) |- _ =>
    pose proof (stk_release img_segs mm lo (V - 16) _ C FJ ltac:(lia)) as FK end.
  cbn [app cells_size csize Nat.add] in FK. change (Z.of_nat 16) with 16%Z in FK. replace (V - 16 + 16)%Z with V in FK by lia.
  zstep. zstep. finish; try eassumption.
Qed.
End Img.
