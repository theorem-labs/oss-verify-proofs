(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                               1 border Require(s) re-pointed at the twin's D17b/ texts, 1 line(s) changed; nothing else differs *)
(*         both twin of                   (template md5         ); made by                        ; then edited by hand *)
(*              (ASan deflate, deflateEnd's kill, layer 2 part 1,           ): the kit of the kill top.
   - [kd_entryA]: what the walk (ZdEndA4.dend_walkA) reads, from the slot's representation ZdRepA.srep_defA: the five
     ids and their blocks (dsk_blocksA, on the twin; DEQs carries the ids and the status to the model state), the
     cells deflateEnd reads (zsrepA's state / hooks / opaque; DS6a's strm, status and four array pointers), the legal
     status, the z_stream's alignment;
   - the D-state after the kill: sd_blocks (hclr i d) (bremsA F (d_blocks d)) keeps vm_rel / vm_wf / dinv and is a
     kill_frame of hclr i d; the ids freed are slot i's (NoDup, from the library's id permutation);
   - V's handle words: slot i cleared in V, so restoring its word to 0 gives V's words back. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate RefDeflateEnd1.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdTwinU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRepA ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ZKillPendA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpKitTD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_ckitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_deStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA4.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*         this text's cut imports (the setdict walk texts) loaded D6U/Crc6u, whose `lia ::=` (Lib/LiaTuning's
   body, last) the texts that load this one were written under *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Crc6u.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).

(* ===================================================================== *)
(** ** The slot's representation, read for the walk                      *)
(* ===================================================================== *)
Lemma drk_status_of_checkA : forall ds, Deflate.deflateStateCheck ds = false -> drk_status_ok (ds_status ds).
Proof.
  intros ds C. apply (RefDeflateEnd1.deflateStateCheck_ok ds) in C. unfold RefDeflateEnd1.dstatus_ok in C.
  unfold drk_status_ok. cbn [In]. intuition congruence.
Qed.

Lemma kd_entryA : forall (m : mem) (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (HA : Z -> option Z) (pv : Z)
    (z : zstrm) (ds : deflate_state),
  ZdRepA.srep_defA m (bmapA bl LBL) HA pv z ds ->
  exists (kP kH kR kW kS : ablk3) (iP iH iR iW : N),
    ds_pending_buf_blk ds = Some iP /\ ds_head_blk ds = Some iH /\ ds_prev_blk ds = Some iR /\ ds_window_blk ds = Some iW
    /\ bmapA bl LBL (ds_self_blk ds) = Some kS /\ bmapA bl LBL iP = Some kP /\ bmapA bl LBL iH = Some kH
    /\ bmapA bl LBL iR = Some kR /\ bmapA bl LBL iW = Some kW
    /\ ab3_addr kS + 32 + 128 <= ab3_addr kS + ab3_size kS
    /\ ade_cellsA m pv (ab3_addr kS + 32) 0 (ds_status ds) (ab3_addr kP + 32) (ab3_addr kH + 32) (ab3_addr kR + 32)
                  (ab3_addr kW + 32)
    /\ Deflate.deflateStateCheck ds = false /\ drk_status_ok (ds_status ds) /\ pv mod 8 = 0.
Proof.
  intros m bl LBL HA pv z ds (ds' & DQ & (S & p & gh & SAt) & R4 & LEG & SYM).
  destruct SAt as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  destruct ZS as (CST & CZA & CZF & COP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
  destruct BL as ((kS & LS & ES & RS) & (iW & EWi & (kW & LW & EWa & RW)) & (iR & ERi & (kR & LR & ERa & RR))
                  & (iH & EHi & (kH & LH & EHa & RH)) & (iP & EPi & (kP & LP & EPa & RP)) & BOUT).
  unfold ZRepA.HKA_FA in *. cbn [ZRepA.hka_za ZRepA.hka_zf ZRepA.hka_hdr] in *. unfold HOOK_HDR_A in *.
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & S16 & SIH & S47 & SAM & _).
  destruct WR as (WRS & _).
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in RS, WRS, S47.
  assert (MS : MemRel.mapped m S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIH]).
  assert (EST : ds_status ds' = ds_status ds) by ZdTwinU.deq_eq DQ.
  assert (ESF : ds_self_blk ds' = ds_self_blk ds) by ZdTwinU.deq_eq DQ.
  assert (EW : ds_window_blk ds' = ds_window_blk ds) by ZdTwinU.deq_eq DQ.
  assert (EP : ds_prev_blk ds' = ds_prev_blk ds) by ZdTwinU.deq_eq DQ.
  assert (EH : ds_head_blk ds' = ds_head_blk ds) by ZdTwinU.deq_eq DQ.
  assert (EB : ds_pending_buf_blk ds' = ds_pending_buf_blk ds) by ZdTwinU.deq_eq DQ.
  rewrite ESF in LS. rewrite EW in EWi. rewrite EP in ERi. rewrite EH in EHi. rewrite EB in EPi.
  pose proof (DS6a.ds6a_strm _ _ _ _ SC) as C0. pose proof (DS6a.ds6a_status _ _ _ _ SC) as C8.
  pose proof (DS6a.ds6a_pending_buf _ _ _ _ SC) as C16. pose proof (DS6a.ds6a_window _ _ _ _ SC) as C96.
  pose proof (DS6a.ds6a_prev _ _ _ _ SC) as C112. pose proof (DS6a.ds6a_head _ _ _ _ SC) as C120.
  cbn [ds_status set_gzhead] in C8. rewrite EST in C8. rewrite PS in C0.
  rewrite EPa in C16. rewrite EWa in C96. rewrite ERa in C112. rewrite EHa in C120.
  assert (SB : 0 <= S /\ S + 5968 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia).
  exists kP, kH, kR, kW, kS, iP, iH, iR, iW.
  split; [exact EPi|]. split; [exact EHi|]. split; [exact ERi|]. split; [exact EWi|].
  split; [exact LS|]. split; [exact LP|]. split; [exact LH|]. split; [exact LR|]. split; [exact LW|].
  unfold ab3_addr, ab3_size. split; [lia|].
  split.
  { unfold ade_cellsA, ade_strm. rewrite <- ES.
    split.
    { apply A_ckitF.rw_cons; [exact CST|]. cbn [csize].
      apply A_ckitF.rw_cons; [eapply A_ckitF.rw_at_eq; [| exact CZA]; lia|]. cbn [csize].
      apply A_ckitF.rw_cons; [eapply A_ckitF.rw_at_eq; [| exact CZF]; lia|]. cbn [csize].
      eapply A_ckitF.rw_at_eq; [| exact COP]; lia. }
    split.
    { apply A_ckitF.rw_cons.
      - rewrite <- (Z.add_0_r S) at 1.
        apply A_ckitF.rw_of_cell8; [exact C0 | eapply A_ckitF.mapped_sub'; [exact MS | lia | lia] | lia | lia].
      - cbn [csize]. eapply A_ckitF.rw_at_eq; [| apply A_ckitF.rw_of_cell4;
          [exact C8 | eapply A_ckitF.mapped_sub'; [exact MS | lia | lia] | lia | lia]]; lia. }
    split; [apply A_ckitF.rw_of_cell8; [exact C16 | eapply A_ckitF.mapped_sub'; [exact MS | lia | lia] | lia | lia]|].
    split; [apply A_ckitF.rw_of_cell8; [exact C96 | eapply A_ckitF.mapped_sub'; [exact MS | lia | lia] | lia | lia]|].
    split; [apply A_ckitF.rw_of_cell8; [exact C112 | eapply A_ckitF.mapped_sub'; [exact MS | lia | lia] | lia | lia]|].
    apply A_ckitF.rw_of_cell8; [exact C120 | eapply A_ckitF.mapped_sub'; [exact MS | lia | lia] | lia | lia]. }
  destruct LEG as (CHK & _).
  split; [exact CHK|]. split; [exact (drk_status_of_checkA ds CHK)|]. exact PV8.
Qed.

(* ===================================================================== *)
(** ** The D-state after the kill                                         *)
(* ===================================================================== *)
Lemma d_blocks_hclrA : forall i (d : DS), d_blocks (hclr i d) = d_blocks d.
Proof. intros i []. reflexivity. Qed.
Lemma d_arena_hclrA : forall i (d : DS), d_arena (hclr i d) = d_arena d.
Proof. intros i []. reflexivity. Qed.

Lemma bremsA_incl : forall F (bl : list (N * (aptrA * Z))), incl (bremsA F bl) bl.
Proof.
  induction F as [|b F IH]; intros bl; cbn [bremsA]; [apply incl_refl|].
  eapply incl_tran; [apply IH|]. rewrite LibRepAP.bremA_remove. clear.
  induction bl as [|[b' pq] bl IH]; cbn; [apply incl_refl|].
  destruct (b' =? b)%N; [apply incl_tl, incl_refl|].
  intros x [<-|Hx]; [left; reflexivity| right; apply IH; exact Hx].
Qed.

Lemma ids_ok_bremsA : forall F (bl : list (N * (aptrA * Z))) n, ids_ok bl n -> ids_ok (bremsA F bl) n.
Proof.
  induction F as [|b F IH]; intros bl n [Fa Nd]; cbn [bremsA]; [split; assumption|].
  apply IH. split.
  - apply Forall_forall. intros x Hx. rewrite Forall_forall in Fa. apply Fa.
    rewrite LibRepAP.bremA_remove in Hx. apply (bremsA_incl [b] bl). cbn [bremsA]. rewrite LibRepAP.bremA_remove. exact Hx.
  - apply LibRepAP.NoDup_bremA. exact Nd.
Qed.

Lemma vm_rel_sd_blocksA : forall hp P C (d : DS) X c, vm_rel hp P C d c -> vm_rel hp P C (sd_blocks d X) c.
Proof. intros hp P C [] X c H. exact H. Qed.
Lemma vm_wf_sd_blocksA : forall (d : DS) X, vm_wf d -> vm_wf (sd_blocks d X).
Proof. intros [] X W. destruct W; constructor; assumption. Qed.

Lemma dinv_killA : forall (d : DS) i F, dinv d -> dinv (sd_blocks (hclr i d) (bremsA F (d_blocks (hclr i d)))).
Proof.
  intros d i F DI. pose proof (ASpKitTD.dinv_clear_slotA d i DI) as DI'.
  apply ZKillPendA.dinv_blocksA; [exact DI'|]. apply ids_ok_bremsA. exact (di_ids _ DI').
Qed.

Lemma kill_frameA : forall (d : DS) F, kill_frame d (sd_blocks d (bremsA F (d_blocks d))).
Proof.
  intros d F. constructor.
  - destruct d; reflexivity.
  - destruct d; cbn. apply bremsA_incl.
Qed.

(** slot i's ids are distinct: the library's ids permute the slots' ids, and the table's ids are distinct *)
Lemma nodup_flat_map_nthA : forall {A B} (f : A -> list B) (l : list A) i a0, (i < length l)%nat ->
  List.NoDup (flat_map f l) -> List.NoDup (f (nth i l a0)).
Proof.
  intros A B f. induction l as [|x l IH]; intros [|i] a0 Hi ND; cbn in *; try lia.
  - exact (NoDup_app_remove_r _ _ ND).
  - apply IH; [lia|]. exact (NoDup_app_remove_l _ _ ND).
Qed.

(** V's handle words: slot i's word is 0 in V (hclr), so restoring it gives V's words *)
Lemma pws_slot0A : forall hp P C (d : DS) c i pv,
  vm_rel hp P C (hclr i d) c -> (forall w, hp None w -> w = 0) -> (N.to_nat i < length (d_h d))%nat ->
  set_nth (N.to_nat i) (set_nthN i (pws c) pv) 0 = pws c.
Proof.
  intros hp P C d c i pv REL HN Hi.
  assert (HSR : hs_rel hp (d_h (hclr i d)) (mv_h c)).
  { pose proof REL as R'. unfold vm_rel in R'.
    repeat match type of R' with
           | hs_rel _ _ _ /\ _ => exact (proj1 R')
           | _ /\ _ => apply proj2 in R'
           end. }
  assert (DH : forall (d0 : DS) X, d_h (sd_h d0 X) = X) by (intros [] X; reflexivity).
  assert (LH : (N.to_nat i < length (d_h (hclr i d)))%nat).
  { unfold hclr. rewrite DH, length_set_nthN. exact Hi. }
  pose proof (hs_rel_nth hp _ _ (N.to_nat i) h_empty (0, 0, 0) HSR LH) as HR.
  assert (EH : nth (N.to_nat i) (d_h (hclr i d)) h_empty = h_empty).
  { unfold hclr. rewrite DH, set_nthN_set_nth. apply nth_set_nth_same. exact Hi. }
  rewrite EH in HR.
  assert (LC : (N.to_nat i < length (mv_h c))%nat) by (rewrite <- (hs_rel_length hp _ _ HSR); exact LH).
  assert (WZ : nth_error (pws c) (N.to_nat i) = Some 0).
  { unfold pws. rewrite nth_error_map.
    destruct (nth_error (mv_h c) (N.to_nat i)) as [[[k p] n]|] eqn:E.
    - cbn. f_equal. rewrite (nth_error_nth (mv_h c) (N.to_nat i) (0, 0, 0) E) in HR.
      cbn in HR. destruct HR as (_ & HP0 & _). exact (HN p HP0).
    - apply nth_error_None in E. lia. }
  rewrite set_nthN_set_nth, ASpKitTD.set_nth_set_nthA. apply ASpKitTD.set_nth_nth_errorA. exact WZ.
Qed.
