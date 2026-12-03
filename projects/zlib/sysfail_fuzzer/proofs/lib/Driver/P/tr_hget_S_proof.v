(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg DPSImgFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import HgetModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import tr_hget_S.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Local Lemma nth_error_nth'' {A} : forall (l : list A) i d, (i < length l)%nat -> nth_error l i = Some (nth i l d).
Proof. intros l i d H. rewrite (nth_error_nth' l d H). reflexivity. Qed.
Local Lemma land_ones64'' : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.
Local Lemma land15_mod' : forall x, 0 <= x -> Z.land x 15 = x mod 16.
Proof. intros x Hx. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. reflexivity. Qed.

Definition S_HGET_LOOP : Z := (addr! (AddrPS.f_dsl_hget + 0x30)).
Definition S_HGET_FOUND : Z := (addr! (AddrPS.f_dsl_hget + 0x60)).



Lemma tr_hgetS_loop : forall (k : nat) (Q : machine_state -> Prop) (hA b i kind : Z) (hs : list (Z * Z * Z))
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegsS m hA (hcells hs) -> length hs = 16%nat -> Forall h_wf hs -> 0 <= hA -> hA + 384 <= 2^64 ->
  mem_inv psegsS m -> 0 <= b < 256 -> 0 <= i -> i + Z.of_nat k = 16 -> (0 < k)%nat -> 0 <= kind < 2^31 ->
   
  (mscan k i b kind hs = None -> forall (y13 y14 y15 y16 : word),
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) (Z_to_bv 64 kind) x12 y13 y14 y15 y16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (ret_pc x1) fc None m (seg_rom psegsS))) ->
   
  (forall (slot : Z) (y13 y14 : word), mscan k i b kind hs = Some slot ->
     rw_cells psegsS m (hA + 24 * slot) (hcell (nth (Z.to_nat slot) hs hzero)) ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 hA) (Z_to_bv 64 kind) x12 y13 y14 (Z_to_bv 64 (hA + 24 * slot)) (Z_to_bv 64 kind)
                         x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 S_HGET_FOUND) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 hA) (Z_to_bv 64 kind) x12 (Z_to_bv 64 (b + i)) (Z_to_bv 64 (Z.of_nat k)) x15 x16
                       x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_HGET_LOOP) fc None m (seg_rom psegsS)).
Proof.
  induction k as [|k IH]; intros until x31; intros RW HL HWF H0 H8 MI BR I0 IK KP KI KN KF; [lia|].
  unfold S_HGET_LOOP, S_HGET_FOUND in *.
  set (slot := (b + i) mod 16).
  assert (SR : 0 <= slot < 16) by (subst slot; apply Z.mod_pos_bound; lia).
  destruct (nth_error_split hs (Z.to_nat slot) (nth (Z.to_nat slot) hs hzero) ltac:(apply nth_error_nth''; lia)) as (pre & post & EHS & LPRE).
  assert (KEEP : True /\ rw_cells psegsS m hA (hcells hs)) by (split; [exact I| exact RW]).
  rewrite EHS in RW. apply (proj1 (hcells_split3 psegsS m hA pre _ post)) in RW. destruct RW as (_ & VE & _).
  rewrite LPRE, Z2Nat.id in VE by lia.
  destruct (nth (Z.to_nat slot) hs hzero) as [[kd p] n] eqn:EE. unfold hcell in VE.
  assert (EWF : 0 <= kd < 2^31 /\ 0 <= p < 2^64 /\ 0 <= n < 2^64).
  { pose proof (proj1 (Forall_forall _ _) HWF (kd, p, n) ltac:(rewrite <- EE; apply nth_In; lia)) as W. cbn in W. unfold zi31, zu64 in W. exact W. }
   
  zstep. rewrite land15_mod' by lia. fold slot.
  zstep. zstep. zstep. zstep.
  match goal with |- context [Z_to_bv 64 (hA + ?e)] =>
    replace (hA + e) with (hA + 24 * slot) by (rewrite !Z.shiftl_mul_pow2 by lia; rewrite ?land_ones64''; rewrite ?(Z.mod_small (slot * 2 ^ 3)) by lia; lia) end.
  remember (hA + 24 * slot) as eA eqn:EeA.
  zstep. rewrite (sx32_small kd) by lia.
   
  zstep. destruct (Z.eq_dec kd kind) as [EQ|NE].
  - br_t Br. clear Br. subst kd. subst eA.
    eapply KF; [| rewrite EE; unfold hcell; exact VE].
    cbn [mscan]. fold slot. rewrite EE. unfold hkd. cbn [fst]. rewrite Z.eqb_refl. reflexivity.
  - br_f Br. clear Br. destruct KEEP as [_ RW]. clear VE.
     
     
    zstep. zstep. match goal with |- context [bv_swrap 32 ?x] => rewrite (swrap32_id x) by lia end. zstep.
    destruct k as [|k'].
    +  
      br_f Br. clear Br. zstep. zstep.
      eapply KN. cbn [mscan]. fold slot. rewrite EE. unfold hkd. cbn [fst]. rewrite (proj2 (Z.eqb_neq kd kind) NE). reflexivity.
    + br_t Br. clear Br.
      replace (Z.of_nat (S (S k')) + -1) with (Z.of_nat (S k')) by lia. replace (b + i + 1) with (b + (i + 1)) by lia.
      eapply (IH Q hA b (i + 1) kind hs m F fc); try first [exact RW| exact HL| exact HWF| exact MI| lia].
      * intros NF y13 y14 y15 y16. apply KN. cbn [mscan]. fold slot. rewrite EE. unfold hkd at 1. cbn [fst]. rewrite (proj2 (Z.eqb_neq kd kind) NE). exact NF.
      * intros slot' y13 y14 FD. apply KF. cbn [mscan]. fold slot. rewrite EE. unfold hkd at 1. cbn [fst]. rewrite (proj2 (Z.eqb_neq kd kind) NE). exact FD.
Qed.

 
Theorem tr_hget_S_proof : tr_hget_S_stmt.
Proof.
  unfold tr_hget_S_stmt. intros until x31. intros V WF MI VA VB PB PL PE PCFE FEPL SC DJ SA KI. cbv zeta. intros KN KF. unfold S_DSL_HGET.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R5. pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
  unfold zu64 in R1, R2, R5. unfold NHANDLES in HL.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  assert (SA0 : 0 < sA) by lia.    
  pose proof (munch_refl [(vA + 16, vA + 24); (sA, sA + 8)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  vat_open V.
   
  zstep. zstep. zstep.
   
  assert (JOIN : forall m1 (y14 y15 : word),
    VAT psegsS m1 vA (set_pc v (chpc v)) -> rw_cells psegsS m1 sA [C8 sold] -> munch [(vA + 16, vA + 24); (sA, sA + 8)] m m1 -> wmono psegsS m m1 -> mem_inv psegsS m1 ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 sA) (Z_to_bv 64 (chb v payload)) y14 y15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrPS.f_dsl_hget + 0x28))) fc None m1 (seg_rom psegsS))).
  { intros m1 y14 y15 V1 SC1 MU1 WM1 MI1. pose proof (chb_range v payload) as CBR.
    apply (proj1 (VAT_hsplit psegsS m1 vA (set_pc v (chpc v)) HL)) in V1. destruct V1 as (VLO & VH & VHI). cbn [mv_h set_pc] in VH.
     
    zstep. zstep.
    replace (Z_to_bv 64 (chb v payload)) with (Z_to_bv 64 (chb v payload + 0)) by (f_equal; lia).
    eapply (tr_hgetS_loop 16 Q (vA + 192) (chb v payload) 0 kind (mv_h v) m1 F fc);
      try first [exact VH| exact HL| exact HWF| exact MI1| lia].
    - intros NF y13 y14' y15' y16. eapply KN; [exact NF| | exact SC1| exact MU1| exact WM1| exact MI1].
      apply (proj2 (VAT_hsplit psegsS m1 vA (set_pc v (chpc v)) HL)). cbn [mv_h set_pc]. split; [exact VLO| split; [exact VH| exact VHI]].
    - intros slot y13 y14' FD VE. pose proof (mscan_range _ _ _ _ _ _ FD) as [SR _].
      destruct (nth (Z.to_nat slot) (mv_h v) hzero) as [[kd p] n] eqn:EE. unfold hcell in VE.
      assert (EWF : 0 <= kd < 2^31 /\ 0 <= p < 2^64 /\ 0 <= n < 2^64).
      { pose proof (proj1 (Forall_forall _ _) HWF (kd, p, n) ltac:(rewrite <- EE; apply nth_In; lia)) as W. cbn in W. unfold zi31, zu64 in W. exact W. }
       
      assert (KEEP : True /\ (rw_cells psegsS m1 (vA + 192) (hcells (mv_h v)) /\ munch [(vA + 16, vA + 24); (sA, sA + 8)] m m1 /\ wmono psegsS m m1))
        by (split; [exact I| split; [exact VH| split; [exact MU1| exact WM1]]]).
      clear VH MU1 WM1.
      pose proof (munch_refl [(sA, sA + 8)] m1) as MU2. pose proof (wmono_refl psegsS m1) as WM2.
      unfold S_HGET_FOUND.
      remember (vA + 192 + 24 * slot) as eA eqn:EeA.
       
      zstep. br_f Br. clear Br.
       
      zstep. zstep. zstep. zstep.
      subst eA. destruct KEEP as (_ & VH & MU1 & WM1).
      specialize (KF slot). cbv zeta in KF. rewrite EE in KF. unfold hpp, hnn in KF. cbn [fst snd] in KF.
      eapply KF; [exact FD| | eassumption| | | eassumption].
      + apply (proj2 (VAT_hsplit psegsS _ vA (set_pc v (chpc v)) HL)). cbn [mv_h set_pc].
        split; [| split]; first [eassumption
                                | (eapply rw_cells_transport; [eassumption| exact MU2| exact WM2| cbn; rewrite ?hcells_size, ?HL; cbn; lia])].
      + eapply munch_trans; [exact MU1|]. eapply munch_weaken; [| exact MU2]. unfold sub_fp. cbn. intros a Ha. tauto.
      + eapply wmono_trans; [exact WM1| exact WM2]. }
  unfold chb, chpc in *.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
  - br_f Br. clear Br.
     
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (bb & NB & ZB).
    pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v) bb (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RD.
    zstep. cbn beta. rewrite <- ZB. zstep.
    eapply JOIN; [unfold set_pc; vat_close; exact V| exact SC| exact MU| exact WM| exact MI].
  - br_t Br. clear Br.   zstep.
    eapply JOIN; [| exact SC| apply munch_refl| apply wmono_refl| exact MI].
    replace (set_pc v (mv_pc v)) with v by (destruct v; reflexivity). vat_close. exact V.
Qed.

 
Theorem tr_hget0_S_proof : tr_hget0_S_stmt.
Proof.
  unfold tr_hget0_S_stmt. intros until x31. intros V WF MI VA VB PB PL PCFE FEPL PV KI. cbv zeta. intros KN KF. unfold S_DSL_HGET.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R5. pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
  unfold zu64 in R1, R2, R5. unfold NHANDLES in HL.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  vat_open V.
  zstep. zstep. zstep.
  assert (JOIN : forall m1 (y14 y15 : word),
    VAT psegsS m1 vA (set_pc v (chpc v)) -> munch [(vA + 16, vA + 24)] m m1 -> wmono psegsS m m1 -> mem_inv psegsS m1 ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 0) (Z_to_bv 64 (chb v payload)) y14 y15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrPS.f_dsl_hget + 0x28))) fc None m1 (seg_rom psegsS))).
  { intros m1 y14 y15 V1 MU1 WM1 MI1. pose proof (chb_range v payload) as CBR.
    pose proof V1 as V1'.
    apply (proj1 (VAT_hsplit psegsS m1 vA (set_pc v (chpc v)) HL)) in V1. destruct V1 as (VLO & VH & VHI). cbn [mv_h set_pc] in VH.
    zstep. zstep.
    replace (Z_to_bv 64 (chb v payload)) with (Z_to_bv 64 (chb v payload + 0)) by (f_equal; lia).
    eapply (tr_hgetS_loop 16 Q (vA + 192) (chb v payload) 0 kind (mv_h v) m1 F fc);
      try first [exact VH| exact HL| exact HWF| exact MI1| lia].
    - intros NF y13 y14' y15' y16. eapply KN; [exact NF| exact V1'| exact MU1| exact WM1| exact MI1].
    - intros slot y13 y14' FD VE. pose proof (mscan_range _ _ _ _ _ _ FD) as [SR _].
      destruct (nth (Z.to_nat slot) (mv_h v) hzero) as [[kd p] n] eqn:EE. unfold hcell in VE.
      assert (EWF : 0 <= kd < 2^31 /\ 0 <= p < 2^64 /\ 0 <= n < 2^64).
      { pose proof (proj1 (Forall_forall _ _) HWF (kd, p, n) ltac:(rewrite <- EE; apply nth_In; lia)) as W. cbn in W. unfold zi31, zu64 in W. exact W. }
      assert (KEEP : True /\ rw_cells psegsS m1 (vA + 192) (hcells (mv_h v))) by (split; [exact I| exact VH]). clear VH.
      unfold S_HGET_FOUND.
      remember (vA + 192 + 24 * slot) as eA eqn:EeA.
       
      zstep. br_t Br. clear Br.
      zstep. zstep. subst eA.
      specialize (KF slot). cbv zeta in KF. rewrite EE in KF. unfold hpp in KF. cbn [fst snd] in KF.
      eapply KF; [exact FD| exact V1'| exact MU1| exact WM1| exact MI1]. }
  unfold chb, chpc in *.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
  - br_f Br. clear Br.
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (bb & NB & ZB).
    pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v) bb (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RD.
    zstep. cbn beta. rewrite <- ZB. zstep.
    eapply JOIN; [unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI].
  - br_t Br. clear Br. zstep.
    eapply JOIN; [| apply munch_refl| apply wmono_refl| exact MI].
    replace (set_pc v (mv_pc v)) with v by (destruct v; reflexivity). vat_close. exact V.
Qed.
