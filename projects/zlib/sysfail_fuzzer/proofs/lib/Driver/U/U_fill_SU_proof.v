(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_fill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import U_fill_SU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section ProofSU.
  Variables (x1 x2 x3 x4 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
            (F : bvmap 5 word) (fc : bv 32) (vA : Z) (v : vmc) (Q n : Z) (junk : list BvBase.byte) (m : word -> option BvBase.byte).
  Hypothesis WF : vmc_wf v.
  Hypothesis AL : vA mod 8 = 0.
  Hypothesis VP : 0 < vA.
  Hypothesis VB : vA + VSIZE <= 2^64.
  Hypothesis QC : rw_cells psegsUS m Q [CB (Z.to_nat n) junk].
  Hypothesis QP : 0 < Q.
  Hypothesis SEPQ : Q + n <= vA \/ vA + VSIZE <= Q.
  Hypothesis MI : mem_inv psegsUS m.

   
  Definition fill_gpostSU (done : list BvBase.byte) (k : nat) (r : Z) : machine_state -> Prop :=
    fun ms' => exists (x5 x11 x12 x13 x14 x15 x16 x17 : word) (m' : word -> option BvBase.byte),
      ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                   x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
               F (ret_pc x1) fc None m' (seg_rom psegsUS)
      /\ munch (H_fill.fillW vA Q n) m m' /\ wmono psegsUS m m' /\ mem_inv psegsUS m'
      /\ VAT psegsUS m' vA (VmCells.set_rng v (H_fill.fb_last k r))
      /\ rw_cells psegsUS m' Q [CB (Z.to_nat n) (done ++ map (Z_to_bv 8) (H_fill.fb_list k r))].

   
  Lemma fill_loopSU : forall (k : nat) (i r : Z) (done rest : list BvBase.byte) (x5 x17 : word) (mm : word -> option BvBase.byte),
    Z.to_nat (n - i) = k -> 0 <= i < n -> length done = Z.to_nat i -> Z.of_nat (length (done ++ rest)) = n -> 0 <= r < 2^64 ->
    VAT psegsUS mm vA (VmCells.set_rng v r) -> u8arr psegsUS mm Q (done ++ rest) -> mem_inv psegsUS mm ->
    munch (H_fill.fillW vA Q n) m mm -> wmono psegsUS m mm ->
    evt psegsUS (fill_gpostSU done k r)
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 Q) (Z_to_bv 64 (n - i)) (Z_to_bv 64 (Z.b2z (0 <? Q)))
               (Z_to_bv 64 1332534557) (Z_to_bv 64 (Q + i)) (Z_to_bv 64 (Q + i)) x17 x18 x19 x20
               x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrUS.f_dsl_fill + 0x20))) fc None mm (seg_rom psegsUS)).
  Proof.
    induction k as [|k IH]; intros i r done rest x5 x17 mm Hk Hi LD LDR Hr V QA MIm MU WM; [lia|].
    unfold VSIZE, H_fill.fillW in *.
    pose proof (rw_cells_bound _ _ _ _ QC) as QB. cbn [cells_size csize Nat.add] in QB.
    pose proof (wf_h_len v WF) as HL.
    pose proof (H_fill.xorshift_next_range r Hr) as Hr'.
    rewrite length_app in LDR.
    vat_open V.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. rewrite (H_fill.xs_eq r) by lia.
    zstep.
     
    zstep. br_f K0. clear K0.
     
    zstep. zstep. rewrite (ptr_guard_xor Q (Q + i)) by lia. zstep. br_f K0b. clear K0b.
    zstep. br_f K0c. clear K0c.
     
    zstep. zstep. zstep.
     
    pose proof (u8arr_store_ok psegsUS _ _ _ i (Z_to_bv 64 (Q + i)) QA ltac:(rewrite length_app; lia) ltac:(unfold wa; f_equal; lia)) as SOK.
    zstep. rewrite (H_fill.le1_fill (DslState.xorshift_next r)) by lia.
    pose proof (u8arr_write psegsUS _ _ _ i (Z_to_bv 8 (DslState.fill_byte (DslState.xorshift_next r))) QA ltac:(rewrite length_app; lia)) as QA2. clear QA. store_done. try clear SOK.
    destruct rest as [|x0 rest']; [cbn [length] in LDR; lia|].
    replace (Z.to_nat i) with (length done) in QA2 by lia. rewrite H_fill.upd_at_app in QA2.
     
    zstep. zstep. zstep.
    destruct (Z.eq_dec (n - i) 1) as [LAST|MORE].
    -  
      br_f K1. clear K1. zstep.
      apply evt_done. unfold fill_gpostSU. do 9 eexists.
      split; [reflexivity|].
      split; [match goal with H : munch _ m _ |- _ => exact H end|].
      split; [match goal with H : wmono _ m _ |- _ => exact H end|].
      split; [assumption|].
      replace k with 0%nat by lia. cbn [H_fill.fb_last H_fill.fb_list map].
      split. { vat_close. match goal with H : rw_cells _ _ vA _ |- _ => exact H end. }
      destruct rest' as [|? ?]; [| cbn [length] in LDR; lia].
      pose proof (rw_cells_of_u8arr _ _ _ _ QA2) as QC2. rewrite length_app in QC2. cbn [length] in QC2.
      replace (length done + 1)%nat with (Z.to_nat n) in QC2 by lia. exact QC2.
    - br_t K1. clear K1.
      replace (Q + i + 1) with (Q + (i + 1)) by lia. replace (n - i + -1) with (n - (i + 1)) by lia.
      eapply evt_mono.
      { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
          eapply (IH (i + 1) (DslState.xorshift_next r) (done ++ [Z_to_bv 8 (DslState.fill_byte (DslState.xorshift_next r))]) rest' _ _ mx) end.
        all: try lia.
        - rewrite length_app. cbn [length]. lia.
        - rewrite <- app_assoc. cbn [app]. rewrite length_app. cbn [length] in LDR |- *. lia.
        - vat_close. match goal with H : rw_cells _ _ vA _ |- _ => exact H end.
        - rewrite <- app_assoc. cbn [app]. exact QA2.
        - assumption.
        - match goal with H : munch _ m _ |- _ => exact H end.
        - match goal with H : wmono _ m _ |- _ => exact H end. }
      cbv beta. intros ms' P. unfold fill_gpostSU in P |- *.
      destruct P as (y5 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m' & -> & MU' & WM' & MI' & V' & Q').
      exists y5, y11, y12, y13, y14, y15, y16, y17, m'. split; [reflexivity|]. split; [exact MU'|]. split; [exact WM'|].
      split; [exact MI'|]. split; [exact V'|]. rewrite <- app_assoc in Q'. exact Q'.
  Qed.

  Lemma dsl_fill_spec_SU_ : forall (x5 x13 x14 x15 x16 x17 : word), 0 <= n ->
    VAT psegsUS m vA v ->
    evt psegsUS (dsl_fill_post_SU x1 x2 x3 x4 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc vA v Q n m)
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 Q) (Z_to_bv 64 n) x13 x14 x15 x16 x17 x18 x19 x20
               x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 SU_DSL_FILL) fc None m (seg_rom psegsUS)).
  Proof.
    intros x5 x13 x14 x15 x16 x17 Hn V. unfold SU_DSL_FILL, VSIZE in *.
    pose proof (rw_cells_bound _ _ _ _ QC) as QB. cbn [cells_size csize Nat.add] in QB.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_rng v WF) as Rr. unfold zu64 in Rr.
    pose proof (munch_refl (H_fill.fillW vA Q n) m) as MU. pose proof (wmono_refl psegsUS m) as WM. unfold H_fill.fillW in MU.
    assert (Hn' : 0 <= n < 2^64) by lia.
    assert (LJ : length junk = Z.to_nat n) by (destruct QC as [[W _] _]; cbn in W; destruct W as [W _]; exact W).
    vat_open V.
    zstep.
    destruct (Z.eq_dec n 0) as [N0|NP].
    -  
      br_t K0. clear K0. zstep.
      apply evt_done. unfold dsl_fill_post_SU. do 9 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
      rewrite N0 in QC, LJ |- *. change (Z.to_nat 0) with 0%nat in QC, LJ |- *. cbn [H_fill.fb_last H_fill.fb_list map].
      split; [vat_close; exact V|]. destruct junk; [exact QC | cbn in LJ; lia].
    - br_f K0. clear K0.
       
      zstep. zstep. rewrite (land7_mod8 vA) by lia. br_f K1. clear K1.
      zstep. zstep. zstep. zstep. zstep.
       
      eapply evt_mono.
      { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
          pose proof (fill_loopSU (Z.to_nat n) 0 (mv_rng v) [] junk x5 x17 mx) as L end.
        rewrite !Z.add_0_r, !Z.sub_0_r in L.
        eapply L; try lia.
        - reflexivity.
        - cbn [app]. lia.
        - vat_close. exact V.
        - cbn [app]. apply (u8arr_of_rw_cells _ _ _ _ _ QC).
        - exact MI.
        - unfold H_fill.fillW. exact MU.
        - exact WM. }
      cbv beta. intros ms' P. exact P.
  Qed.
End ProofSU.

Lemma U_dsl_fill_SU_proof : U_dsl_fill_SU_stmt.
Proof. unfold U_dsl_fill_SU_stmt. intros. eapply dsl_fill_spec_SU_; eassumption. Qed.
