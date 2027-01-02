(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg DPSImgFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import HgetModelS.    
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require P_dsl_hclear_seg_S P_dsl_hclear_seg_S_proof.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Lemma nth_error_nthD : forall {A} (l : list A) i d, (i < length l)%nat -> nth_error l i = Some (nth i l d).
Proof. intros A l i d H. rewrite (nth_error_nth' l d H). reflexivity. Qed.
Local Lemma land_ones64D : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.
Local Lemma land15_modD : forall x, 0 <= x -> Z.land x 15 = x mod 16.
Proof. intros x Hx. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. reflexivity. Qed.

Definition S_DSL_HDROP_W : Z := AddrPS.f_dsl_hdrop.
Definition S_HDROP_LOOP : Z := (addr! (AddrPS.f_dsl_hdrop + 0x30)).
Definition S_HDROP_FOUND : Z := (addr! (AddrPS.f_dsl_hdrop + 0x60)).
Definition S_HDROP_RET : Z := (addr! (AddrPS.f_dsl_hdrop + 0x70)).



Lemma tr_hdrop_loop : forall (k : nat) (Q : machine_state -> Prop) (hA b i kind : Z) (hs : list (Z * Z * Z))
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegsS m hA (hcells hs) -> length hs = 16%nat -> Forall h_wf hs -> 0 <= hA -> hA + 384 <= 2^64 ->
  mem_inv psegsS m -> 0 <= b < 256 -> 0 <= i -> i + Z.of_nat k = 16 -> (0 < k)%nat -> 0 <= kind < 2^31 ->
   
  (mscan k i b kind hs = None -> forall (y12 y13 y15 y16 y17 : word),
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) (Z_to_bv 64 kind) y12 y13 (Z_to_bv 64 hA) y15 y16 y17
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (ret_pc x1) fc None m (seg_rom psegsS))) ->
   
  (forall (slot : Z) (y13 y15 y16 y17 : word), mscan k i b kind hs = Some slot -> hkd (nth (Z.to_nat slot) hs hzero) = kind ->
     rw_cells psegsS m (hA + 24 * slot) (hcell (nth (Z.to_nat slot) hs hzero)) ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 kind) (Z_to_bv 64 slot) y13 (Z_to_bv 64 hA) y15 y16 y17
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 S_HDROP_FOUND) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 kind) x12 (Z_to_bv 64 (b + i)) (Z_to_bv 64 hA) (Z_to_bv 64 (Z.of_nat k))
                       x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_HDROP_LOOP) fc None m (seg_rom psegsS)).
Proof.
  induction k as [|k IH]; intros until x31; intros RW HL HWF H0 H8 MI BR I0 IK KP KI KN KF; [lia|].
  unfold S_HDROP_LOOP, S_HDROP_FOUND in *.
  set (slot := (b + i) mod 16).
  assert (SR : 0 <= slot < 16) by (subst slot; apply Z.mod_pos_bound; lia).
  destruct (nth_error_split hs (Z.to_nat slot) (nth (Z.to_nat slot) hs hzero) ltac:(apply nth_error_nthD; lia)) as (pre & post & EHS & LPRE).
  assert (KEEP : True /\ rw_cells psegsS m hA (hcells hs)) by (split; [exact I| exact RW]).
  rewrite EHS in RW. apply (proj1 (hcells_split3 psegsS m hA pre _ post)) in RW. destruct RW as (_ & VE & _).
  rewrite LPRE, Z2Nat.id in VE by lia.
  destruct (nth (Z.to_nat slot) hs hzero) as [[kd p] n] eqn:EE. unfold hcell in VE.
  assert (EWF : 0 <= kd < 2^31 /\ 0 <= p < 2^64 /\ 0 <= n < 2^64).
  { pose proof (proj1 (Forall_forall _ _) HWF (kd, p, n) ltac:(rewrite <- EE; apply nth_In; lia)) as W. cbn in W. unfold zi31, zu64 in W. exact W. }
   
  zstep. rewrite land15_modD by lia. fold slot.
  zstep. zstep. zstep. zstep.
  match goal with |- context [Z_to_bv 64 (hA + ?e)] =>
    replace (hA + e) with (hA + 24 * slot) by (rewrite !Z.shiftl_mul_pow2 by lia; rewrite ?land_ones64D; rewrite ?(Z.mod_small (slot * 2 ^ 3)), ?(Z.mod_small (slot * 2 ^ 5)) by lia; lia) end.
  remember (hA + 24 * slot) as eA eqn:EeA.
  zstep. rewrite (sx32_small kd) by lia.
   
  zstep. destruct (Z.eq_dec kd kind) as [EQ|NE].
  - br_t Br. clear Br. subst kd. subst eA.
    eapply KF; [| rewrite EE; reflexivity| rewrite EE; unfold hcell; exact VE].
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
      * intros NF y12 y13 y15 y16 y17. apply KN. cbn [mscan]. fold slot. rewrite EE. unfold hkd at 1. cbn [fst]. rewrite (proj2 (Z.eqb_neq kd kind) NE). exact NF.
      * intros slot' y13 y15 y16 y17 FD. apply KF. cbn [mscan]. fold slot. rewrite EE. unfold hkd at 1. cbn [fst]. rewrite (proj2 (Z.eqb_neq kd kind) NE). exact FD.
Qed.

 
Definition hdrop_frame (jk : list byte) (ra : word) : list cell := [CB 8 jk; C8 ra].

Local Lemma set_nth_splitD {A} : forall (l : list A) i v, (i < length l)%nat -> firstn i l ++ v :: skipn (S i) l = set_nth i l v.
Proof.
  intros l. induction l as [|a l IH]; intros i v H; cbn in H; [lia|].
  destruct i as [|i]; cbn; [reflexivity|]. rewrite IH by lia. reflexivity.
Qed.



Lemma tr_hdrop_raw : forall (Q : machine_state -> Prop) (sp vA lo kind : Z) (v : vmc) (payload : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> vmc_wf v -> mem_inv psegsS m -> sp + 16 <= vA -> vA + 648 <= 2^64 ->
  u8ro psegsS m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v -> mv_prog v + mv_prog_len v <= lo ->
  mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
  stk psegsS m lo sp -> AddrPS.img_hi <= lo -> lo + 16 <= sp ->
  (kind = 3 \/ kind = 4) ->
  let b := chb v payload in let v' := set_pc v (chpc v) in
   
  (mscan 16 0 b kind (mv_h v) = None -> forall (m' : word -> option byte) (y12 y13 y14 y15 y16 y17 : word),
     VAT psegsS m' vA v' -> stk psegsS m' lo sp -> munch [(vA + 16, vA + 24); (sp - 16, sp)] m m' -> wmono psegsS m m' ->
     mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) (Z_to_bv 64 kind) y12 y13 y14 y15 y16 y17
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegsS))) ->
   
  (forall (slot D : Z) (jk : list byte) (m' : word -> option byte) (y11 y12 y13 y14 y15 y16 y17 : word),
     mscan 16 0 b kind (mv_h v) = Some slot ->
     (kind = 3 /\ D = P_dsl_hclear_seg_S.S_HCLR_DEFLATE_END) \/ (kind = 4 /\ D = P_dsl_hclear_seg_S.S_HCLR_INFLATE_END) ->
     VAT psegsS m' vA (set_h v' (set_nth (Z.to_nat slot) (mv_h v) hzero)) ->
     rw_cells psegsS m' (sp - 16) (hdrop_frame jk x1) -> stk psegsS m' lo (sp - 16) ->
     munch [(vA + 16, vA + 24); (sp - 16, sp); (vA + 192 + 24 * slot, vA + 192 + 24 * slot + 24)] m m' -> wmono psegsS m m' ->
     mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_HDROP_RET) (Z_to_bv 64 (sp - 16)) x3 x4 x5 x6 x7 x8 x9
                          (Z_to_bv 64 (hpp (nth (Z.to_nat slot) (mv_h v) hzero))) y11 y12 y13 y14 y15 y16 y17
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 D) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_DSL_HDROP_W) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros V WF MI SV VB PB PL PLO PCFE FEPL ST LO0 LO KK. cbv zeta. intros KN KF.
  unfold S_DSL_HDROP_W, S_HDROP_RET in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R5.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF. unfold zu64 in R1, R2, R5. unfold NHANDLES in HL.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  assert (LOz : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (KR : 0 <= kind < 2^31) by lia.
  pose proof (munch_refl [(vA + 16, vA + 24); (sp - 16, sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  vat_open V.
   
  zstep. zstep. zstep.
   
  assert (JOIN : forall m1 (y12 y14 : word),
    VAT psegsS m1 vA (set_pc v (chpc v)) -> stk psegsS m1 lo sp -> munch [(vA + 16, vA + 24); (sp - 16, sp)] m m1 ->
    wmono psegsS m m1 -> mem_inv psegsS m1 ->
    evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) y12 (Z_to_bv 64 (chb v payload)) y14
                         x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrPS.f_dsl_hdrop + 0x28))) fc None m1 (seg_rom psegsS))).
  { intros m1 y12 y14 V1 ST1 MU1 WM1 MI1. pose proof (chb_range v payload) as CBR.
    apply (proj1 (VAT_hsplit psegsS m1 vA (set_pc v (chpc v)) HL)) in V1. destruct V1 as (VLO & VH & VHI). cbn [mv_h set_pc] in VH.
     
    zstep. zstep.
    replace (Z_to_bv 64 (chb v payload)) with (Z_to_bv 64 (chb v payload + 0)) by (f_equal; lia).
    eapply (tr_hdrop_loop 16 Q (vA + 192) (chb v payload) 0 kind (mv_h v) m1 F fc);
      try first [exact VH| exact HL| exact HWF| exact MI1| lia].
    - intros NF y12' y13 y15 y16 y17. eapply KN; [exact NF| | exact ST1| exact MU1| exact WM1| exact MI1].
      apply (proj2 (VAT_hsplit psegsS m1 vA (set_pc v (chpc v)) HL)). cbn [mv_h set_pc]. split; [exact VLO| split; [exact VH| exact VHI]].
    - intros slot y13 y15 y16 y17 FD HK VE. pose proof (mscan_range _ _ _ _ _ _ FD) as [SR _].
      destruct (nth (Z.to_nat slot) (mv_h v) hzero) as [[kd p] n] eqn:EE. unfold hkd in HK. cbn [fst] in HK. subst kd. clear VE.
      specialize (KF slot). rewrite EE in KF. unfold hpp in KF. cbn [fst snd] in KF.
      assert (NTH : nth_error (mv_h (set_pc v (chpc v))) (Z.to_nat slot) = Some (kind, p, n))
        by (cbn [mv_h set_pc]; rewrite <- EE; apply nth_error_nthD; lia).
      assert (WF1 : vmc_wf (set_pc v (chpc v))).
      { destruct WF; constructor; vmcbn; try assumption. unfold zu64, chpc; destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)); lia. }
      unfold S_HDROP_FOUND.
       
      zstep. carve_frame 16%nat ST1. zstep. zstep. zstep.
      replace (sp + -16) with (sp - 16) in * by lia.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
        assert (V2 : VAT psegsS mx vA (set_pc v (chpc v))) end.
      { apply (proj2 (VAT_hsplit psegsS _ vA (set_pc v (chpc v)) HL)). cbn [mv_h set_pc].
        split; [| split]; assumption. }
      eapply (P_dsl_hclear_seg_S_proof.P_dsl_hclear_seg_S Q vA slot (set_pc v (chpc v)) kind p n);
        [exact V2| exact WF1| lia| unfold VSIZE; lia| assumption| lia| exact NTH| | | | | ].
      + intros K0. exfalso. lia.
      + intros K0 K3 K4 K5. exfalso. lia.
      + intros K3 m3 y11 y12' y13' V3 MU3 WM3 MI3. unfold VH_OFF in MU3.
        rewrite (set_nth_splitD (mv_h (set_pc v (chpc v)))) in V3 by (vmcbn; lia). vmcbn_in V3.
        eapply (KF P_dsl_hclear_seg_S.S_HCLR_DEFLATE_END); [exact FD| left; split; [exact K3| reflexivity]| exact V3| | | | | exact MI3].
        * eapply rw_cells_transport; [eassumption| exact MU3| exact WM3| cbn; lia].
        * eapply stk_transport_disjoint; [eassumption| exact MU3| exact WM3| cbn; lia].
        * eapply munch_trans; [eapply munch_weaken; [| eassumption]; intros a; cbn; tauto|].
          eapply munch_weaken; [| exact MU3]. intros a; cbn; tauto.
        * eapply wmono_trans; eassumption.
      + intros K4 m3 y11 y12' y13' V3 MU3 WM3 MI3. unfold VH_OFF in MU3.
        rewrite (set_nth_splitD (mv_h (set_pc v (chpc v)))) in V3 by (vmcbn; lia). vmcbn_in V3.
        eapply (KF P_dsl_hclear_seg_S.S_HCLR_INFLATE_END); [exact FD| right; split; [exact K4| reflexivity]| exact V3| | | | | exact MI3].
        * eapply rw_cells_transport; [eassumption| exact MU3| exact WM3| cbn; lia].
        * eapply stk_transport_disjoint; [eassumption| exact MU3| exact WM3| cbn; lia].
        * eapply munch_trans; [eapply munch_weaken; [| eassumption]; intros a; cbn; tauto|].
          eapply munch_weaken; [| exact MU3]. intros a; cbn; tauto.
        * eapply wmono_trans; eassumption.
      + intros K5. exfalso. lia. }
  unfold chb, chpc in *.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
  - br_f Br. clear Br.
     
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (bb & NB & ZB).
    pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v) bb (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RD.
    zstep. cbn beta. rewrite <- ZB. zstep.
    eapply JOIN; [unfold set_pc; vat_close; exact V| exact ST| exact MU| exact WM| exact MI].
  - br_t Br. clear Br.   zstep.
    eapply JOIN; [| exact ST| exact MU| exact WM| exact MI].
    replace (set_pc v (mv_pc v)) with v by (destruct v; reflexivity). vat_close. exact V.
Qed.

 
Lemma tr_hdrop_tail : forall (Q : machine_state -> Prop) (sq lo : Z) (jk : list byte) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32) (ra x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegsS m sq (hdrop_frame jk ra) -> stk psegsS m lo sq -> AddrPS.img_hi <= lo -> lo <= sq -> sq + 16 <= 2^64 ->
  mem_inv psegsS m ->
  (stk psegsS m lo (sq + 16) ->
     evt psegsS Q (MS (mkR ra (Z_to_bv 64 (sq + 16)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 1) x11 x12 x13 x14 x15 x16 x17
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc ra) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_HDROP_RET) (Z_to_bv 64 sq) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 S_HDROP_RET) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros FR ST LO0 LO SB MI K. unfold S_HDROP_RET, hdrop_frame in *.
  assert (LOz : 0 <= lo) by (destruct ST as [? _]; assumption).
  pose proof (stk_release psegsS m lo sq _ ST FR ltac:(cbn [cells_size csize Nat.add]; lia)) as STR.
  cbn [cells_size csize Nat.add] in STR.
   
  zstep. zstep. zstep. zstep.
  apply K. replace (sq + 16) with (sq + Z.of_nat 16) by reflexivity. exact STR.
Qed.
