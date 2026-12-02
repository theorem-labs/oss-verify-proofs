(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import HclearListS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import U_dsl_hclear_seg_SU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma U_dsl_hclear_seg_SU_proof : U_dsl_hclear_seg_SU_stmt.
Proof.
  unfold U_dsl_hclear_seg_SU_stmt.
  intros until x31. intros V WF AL VP VB MI SL NTH K0 K1 K3 K4 K5. unfold VSIZE, VH_OFF in *.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
  pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
  pose proof (munch_refl [(vA + 192 + 24 * slot, vA + 192 + 24 * slot + 24)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  apply (proj1 (VAT_hsplit psegsUS m vA v HL)) in V. destruct V as (VLO & VH & VHI).
  destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
  apply (proj1 (hcells_split3 psegsUS m (vA + 192) pre (k, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
  rewrite LPRE, Z2Nat.id in VE, VH2 by lia. unfold hcell in VE.
  remember (vA + 192 + 24 * slot) as hA eqn:EhA.
  unfold SU_DSL_HCLEAR.
   
  zstep. zstep. rewrite (land7_mod8 vA) by lia. br_f G0. clear G0.
   
  zstep. zstep. br_f G1. clear G1.
   
  zstep. zstep. zstep. zstep. rewrite (shl_mod64_small slot 5), (shl_mod64_small slot 3) by lia.
  replace (slot * 2^5 - slot * 2^3) with (24 * slot) by lia.
  zstep. rewrite (lxor_ones64 (vA + 192)) by lia.
  zstep. br_f G2. clear G2.
  zstep. rewrite <- EhA.
   
  zstep. rewrite (sx32_small k) by lia. zstep.
  destruct (Z.eq_dec k 0) as [Ek|Nk].
  {   br_t G3. clear G3. zstep. apply (K0 Ek). }
  br_f G3. clear G3.
   
  pose proof (conj VLO (conj VH1 (conj VH2 VHI))) as KEEP. clear VLO VH1 VH2 VHI.
  zstep. zstep. zstep. zstep. zstep.
  destruct KEEP as (VLO & VH1 & VH2 & VHI).
   
  assert (HC : hclear_list (mv_h v) (Z.to_nat slot) = pre ++ hzero :: post).
  { unfold hclear_list. rewrite EHS. rewrite firstn_app, LPRE, firstn_all2, Nat.sub_diag by lia. cbn [firstn]. rewrite app_nil_r.
    rewrite skipn_app, LPRE. replace (S (Z.to_nat slot) - Z.to_nat slot)%nat with 1%nat by lia.
    rewrite (skipn_all2 pre) by lia. reflexivity. }
  assert (HCL : length (hclear_list (mv_h v) (Z.to_nat slot)) = NHANDLES).
  { rewrite hclear_list_length; [exact HL|]. rewrite HL. unfold NHANDLES. lia. }
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    assert (V' : VAT psegsUS mx vA (set_h v (hclear_list (mv_h v) (Z.to_nat slot)))) end.
  { apply (proj2 (VAT_hsplit psegsUS _ vA (set_h v (hclear_list (mv_h v) (Z.to_nat slot))) HCL)).
    cbn [mv_h set_h]. rewrite HC.
    split; [| split].
    - eapply rw_cells_transport; [exact VLO| exact MU| exact WM| cbn; lia].
    - apply (proj2 (hcells_split3 psegsUS _ (vA + 192) pre hzero post)). rewrite LPRE, Z2Nat.id by lia. rewrite <- EhA.
      split; [| split].
      + eapply rw_cells_transport; [exact VH1| exact MU| exact WM| cbn; rewrite hcells_size, LPRE, Nat2Z.inj_mul, Z2Nat.id by lia; cbn; lia].
      + unfold hcell, hzero. exact VE.
      + eapply rw_cells_transport; [exact VH2| exact MU| exact WM| cbn; lia].
    - eapply rw_cells_transport; [exact VHI| exact MU| exact WM| cbn; lia]. }
  clear VLO VH1 VE VH2 VHI.
   
  zstep. destruct (Z.eq_dec k 5) as [E5|N5].
  { br_t G6. clear G6. zstep. eapply (K5 E5); [exact V'| exact MU| exact WM| exact MI]. }
  br_f G6. clear G6.
   
  zstep. zstep. destruct (Z.eq_dec k 4) as [E4|N4].
  { br_t G4. clear G4. zstep. eapply (K4 E4); [exact V'| exact MU| exact WM| exact MI]. }
  br_f G4. clear G4.
   
  zstep. zstep. destruct (Z.eq_dec k 3) as [E3|N3].
  { br_f G5. clear G5. zstep. eapply (K3 E3); [exact V'| exact MU| exact WM| exact MI]. }
  br_t G5. clear G5. zstep. eapply (K1 Nk N3 N4 N5); [exact V'| exact MU| exact WM| exact MI].
Qed.
