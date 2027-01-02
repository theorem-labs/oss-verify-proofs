(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import HgetModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_mut_lib.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require P_dsl_hclear_seg_S P_dsl_hclear_seg_S_proof.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Lemma wf_set_pc' : forall v x, vmc_wf v -> zu64 x -> vmc_wf (set_pc v x).
Proof. intros v x [] H; constructor; vmcbn; assumption. Qed.

Local Lemma wf_set_h' : forall v hs, vmc_wf v -> length hs = NHANDLES -> Forall h_wf hs -> vmc_wf (set_h v hs).
Proof. intros v hs [] L H; constructor; vmcbn; assumption. Qed.

Local Lemma Forall_set_nth' {A} : forall (P : A -> Prop) (l : list A) i x, Forall P l -> P x -> Forall P (set_nth i l x).
Proof.
  intros P l. induction l as [|a l IH]; intros i x H Hx; [destruct i; constructor|].
  inversion H as [|? ? Ha Hl]; subst. destruct i as [|i]; cbn; constructor; auto.
Qed.

Local Lemma set_nth_set_nth' {A} : forall (l : list A) i a b, set_nth i (set_nth i l a) b = set_nth i l b.
Proof. induction l as [|x l IH]; intros [|i] a b; cbn; [reflexivity| reflexivity| reflexivity| rewrite IH; reflexivity]. Qed.

Local Lemma set_nth_split'' {A} : forall (l : list A) i v, (i < length l)%nat -> firstn i l ++ v :: skipn (S i) l = set_nth i l v.
Proof.
  intros l. induction l as [|a l IH]; intros i v H; cbn in H; [lia|].
  destruct i as [|i]; cbn; [reflexivity|]. rewrite IH by lia. reflexivity.
Qed.

Local Lemma h_wf_zero : h_wf hzero.
Proof. unfold h_wf, hzero, zi31, zu64. lia. Qed.

Local Lemma P_HPUT_RET_ret : ret_pc (Z_to_bv 64 P_HPUT_RET) = Z_to_bv 64 P_HPUT_RET.
Proof. apply ret_pc_even; unfold P_HPUT_RET; vm_compute; [split; congruence| reflexivity]. Qed.

Lemma tr_hput_raw : forall (Q : machine_state -> Prop) (sp vA lo kind p n : Z) (v : vmc) (payload : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (k0 p0 n0 : Z),
  VAT psegsS m vA v -> vmc_wf v -> mem_inv psegsS m -> sp + 48 <= vA -> vA + 648 <= 2^64 -> sp mod 16 = 0 ->
  u8ro psegsS m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v -> mv_prog v + mv_prog_len v <= lo ->
  mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
  stk psegsS m lo sp -> AddrPS.img_hi <= lo -> lo + 48 <= sp ->
  0 <= kind < 2^31 -> 0 <= p < 2^64 -> 0 <= n < 2^64 ->
  nth_error (mv_h v) (Z.to_nat (chb v payload mod 16)) = Some (k0, p0, n0) ->
  let slot := chb v payload mod 16 in let v1 := set_pc v (chpc v) in
  let W := [(vA + 16, vA + 24); (sp - 48, sp); (vA + 192 + 24 * slot, vA + 192 + 24 * slot + 24)] in
   
  (k0 <> 3 -> k0 <> 4 -> k0 <> 5 -> forall (m' : word -> option byte) (y10 y11 y12 y13 : word),
     VAT psegsS m' vA (set_h v1 (set_nth (Z.to_nat slot) (mv_h v) (kind, p, n))) -> stk psegsS m' lo sp ->
     munch W m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegsS))) ->
   
  (forall D : Z, (k0 = 3 /\ D = P_dsl_hclear_seg_S.S_HCLR_DEFLATE_END) \/ (k0 = 4 /\ D = P_dsl_hclear_seg_S.S_HCLR_INFLATE_END)
                 \/ (k0 = 5 /\ D = P_dsl_hclear_seg_S.S_HCLR_GZCLOSE) ->
   forall (m' : word -> option byte) (y11 y12 y13 : word),
     VAT psegsS m' vA (set_h v1 (set_nth (Z.to_nat slot) (mv_h v) hzero)) ->
     rw_cells psegsS m' (sp - 48) (hput_frame x20 x19 x18 x9 x8 x1) -> stk psegsS m' lo (sp - 48) ->
     munch W m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 P_HPUT_RET) (Z_to_bv 64 (sp - 48)) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 p) (Z_to_bv 64 p0)
                          y11 y12 y13 x14 x15 x16 x17 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 slot) x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31) F (Z_to_bv 64 D) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 p) (Z_to_bv 64 n) x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_DSL_HPUT) fc None m (seg_rom psegsS)).
Proof.
  intros until n0. intros V WF MI SV VB SP16 PB PL PLO PCFE FEPL ST LO0 LO KI PR NR NTH. cbv zeta. intros KN KD.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HW. unfold NHANDLES in HL.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. unfold zu64 in R1, R2.
  pose proof (chb_range v payload) as CBR.
  assert (SR : 0 <= chb v payload mod 16 < 16) by (apply Z.mod_pos_bound; lia).
  assert (WF1 : vmc_wf (set_pc v (chpc v))) by (apply wf_set_pc'; [exact WF|]; unfold zu64, chpc; destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)); lia).
  assert (LOz : 0 <= lo) by (destruct ST as [? _]; assumption).
  refine (tr_hput1 Q sp vA lo kind p n v payload m F fc x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
            x28 x29 x30 x31 V WF MI SV VB SP16 PB PL PLO PCFE FEPL ST LO0 LO KI PR NR _).
  intros m1 y12 V1 FR1 ST1 MU1 WM1 MI1.
  change (Z_to_bv 64 S_DSL_HCLEAR) with (Z_to_bv 64 P_dsl_hclear_seg_S.S_DSL_HCLEAR).
   
  assert (SUB1 : sub_fp [(vA + 16, vA + 24); (sp - 48, sp)]
                   [(vA + 16, vA + 24); (sp - 48, sp); (vA + 192 + 24 * (chb v payload mod 16), vA + 192 + 24 * (chb v payload mod 16) + 24)])
    by (intros x; cbn; tauto).
  assert (SUB2 : sub_fp [(vA + 192 + 24 * (chb v payload mod 16), vA + 192 + 24 * (chb v payload mod 16) + 24)]
                   [(vA + 16, vA + 24); (sp - 48, sp); (vA + 192 + 24 * (chb v payload mod 16), vA + 192 + 24 * (chb v payload mod 16) + 24)])
    by (intros x; cbn; tauto).
  pose proof (munch_weaken _ _ m m1 SUB1 MU1) as MU1W.
  assert (HCL : forall hs, length hs = 16%nat -> length (set_nth (Z.to_nat (chb v payload mod 16)) hs hzero) = 16%nat)
    by (intros hs Hs; rewrite length_set_nth; exact Hs).
  eapply (P_dsl_hclear_seg_S_proof.P_dsl_hclear_seg_S Q vA (chb v payload mod 16) (set_pc v (chpc v)) k0 p0 n0 m1 F fc
            (Z_to_bv 64 P_HPUT_RET) (Z_to_bv 64 (sp - 48)) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 p) y12 (Z_to_bv 64 n)
            x14 x15 x16 x17 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 (chb v payload mod 16)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
            V1 WF1 ltac:(lia) ltac:(unfold VSIZE; lia) MI1 SR NTH).
  -  
    intros K0 y11 y12'. rewrite P_HPUT_RET_ret.
    eapply (tr_hput2 Q (sp - 48) vA lo kind p n (chb v payload mod 16) (set_pc v (chpc v)) m1 F fc x1 x8 x9 x18 x19 x20
              x3 x4 x5 x6 x7 (Z_to_bv 64 vA) y11 y12' (Z_to_bv 64 n) x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
              V1 WF1 MI1 ltac:(lia) VB FR1 ST1 LO0 ltac:(lia) KI PR NR SR).
    intros m2 y10 V2 ST2 MU2 WM2 MI2. replace (sp - 48 + 48) with sp in ST2 |- * by lia.
    apply (KN ltac:(lia) ltac:(lia) ltac:(lia) m2 y10 y11 y12' (Z_to_bv 64 n)).
    + exact V2.
    + exact ST2.
    + eapply munch_trans; [exact MU1W| apply (munch_weaken _ _ m1 m2 SUB2 MU2)].
    + eapply wmono_trans; [exact WM1| exact WM2].
    + exact MI2.
  -  
    intros K0 K3 K4 K5 m2 y11 y12' y13 V2 MU2 WM2 MI2. rewrite P_HPUT_RET_ret. unfold VH_OFF in MU2.
    rewrite (set_nth_split'' (mv_h (set_pc v (chpc v)))) in V2 by (vmcbn; lia). vmcbn_in V2.
    assert (FR2 : rw_cells psegsS m2 (sp - 48) (hput_frame x20 x19 x18 x9 x8 x1))
      by (eapply rw_cells_transport; [exact FR1| exact MU2| exact WM2| cbn; lia]).
    assert (ST2 : stk psegsS m2 lo (sp - 48)) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn; lia]).
    assert (WF2 : vmc_wf (set_h (set_pc v (chpc v)) (set_nth (Z.to_nat (chb v payload mod 16)) (mv_h v) hzero))).
    { apply wf_set_h'; [exact WF1| rewrite length_set_nth; exact HL| apply Forall_set_nth'; [exact HW| exact h_wf_zero]]. }
    eapply (tr_hput2 Q (sp - 48) vA lo kind p n (chb v payload mod 16) _ m2 F fc x1 x8 x9 x18 x19 x20
              x3 x4 x5 x6 x7 (Z_to_bv 64 p0) y11 y12' y13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
              V2 WF2 MI2 ltac:(lia) VB FR2 ST2 LO0 ltac:(lia) KI PR NR SR).
    intros m3 y10 V3 ST3 MU3 WM3 MI3. replace (sp - 48 + 48) with sp in ST3 |- * by lia.
    vmcbn_in V3. rewrite set_nth_set_nth' in V3.
    apply (KN K3 K4 K5 m3 y10 y11 y12' y13).
    + exact V3.
    + exact ST3.
    + eapply munch_trans; [eapply munch_trans; [exact MU1W| apply (munch_weaken _ _ m1 m2 SUB2 MU2)]|].
      apply (munch_weaken _ _ m2 m3 SUB2 MU3).
    + eapply wmono_trans; [eapply wmono_trans; [exact WM1| exact WM2]| exact WM3].
    + exact MI3.
  -  
    intros K3 m2 y11 y12' y13 V2 MU2 WM2 MI2. unfold VH_OFF in MU2.
    rewrite (set_nth_split'' (mv_h (set_pc v (chpc v)))) in V2 by (vmcbn; lia). vmcbn_in V2.
    apply (KD _ (or_introl (conj K3 eq_refl)) m2 y11 y12' y13).
    + exact V2.
    + eapply rw_cells_transport; [exact FR1| exact MU2| exact WM2| cbn; lia].
    + eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn; lia].
    + eapply munch_trans; [exact MU1W| apply (munch_weaken _ _ m1 m2 SUB2 MU2)].
    + eapply wmono_trans; [exact WM1| exact WM2].
    + exact MI2.
  -  
    intros K4 m2 y11 y12' y13 V2 MU2 WM2 MI2. unfold VH_OFF in MU2.
    rewrite (set_nth_split'' (mv_h (set_pc v (chpc v)))) in V2 by (vmcbn; lia). vmcbn_in V2.
    apply (KD _ (or_intror (or_introl (conj K4 eq_refl))) m2 y11 y12' y13).
    + exact V2.
    + eapply rw_cells_transport; [exact FR1| exact MU2| exact WM2| cbn; lia].
    + eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn; lia].
    + eapply munch_trans; [exact MU1W| apply (munch_weaken _ _ m1 m2 SUB2 MU2)].
    + eapply wmono_trans; [exact WM1| exact WM2].
    + exact MI2.
  -  
    intros K5 m2 y11 y12' y13 V2 MU2 WM2 MI2. unfold VH_OFF in MU2.
    rewrite (set_nth_split'' (mv_h (set_pc v (chpc v)))) in V2 by (vmcbn; lia). vmcbn_in V2.
    apply (KD _ (or_intror (or_intror (conj K5 eq_refl))) m2 y11 y12' y13).
    + exact V2.
    + eapply rw_cells_transport; [exact FR1| exact MU2| exact WM2| cbn; lia].
    + eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn; lia].
    + eapply munch_trans; [exact MU1W| apply (munch_weaken _ _ m1 m2 SUB2 MU2)].
    + eapply wmono_trans; [exact WM1| exact WM2].
    + exact MI2.
Qed.
