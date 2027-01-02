(*                             (for       ,                     ;     path D17b/DP/Tr2/Sp/A_shrinkP.v): the 11-15 w2 text
   D17b/DP/Sp/A_shrinkP.v (md5         ) retargeted to the r2 vocabulary. Changes: the imports only (Tr2/PSpFrame,
   Tr2/ArmStmtP, Tr2/LibRepP instead of Sp/PSpFrame, D17b/DslSpec/ArmStmtP, D17b/DslSpec/LibRepP; Sp/PA_supd dropped: unused).
   Same lemma names and statements. *)
(* mmap-port             the plain twins of        's A_shrink.lu_shrink (THE FEWER-BLOCKS LAW of the library
   representation, for an in-place call that FREES some of its stream's blocks: inflateReset2 freeing the window) and of
   A_close's list helpers (rpres_hook_old, lrem_lb_remove), over LibRepP.librepPx. Fitted to rev4 2a (LibRepP's distinct
   words conjunct): lu_shrinkP takes A_shrink.lu_shrink's new-word premise. A_close.minvc_close_hook has no P twin here: A_closeXP.minvc_close_hookX is the
   same statement over a larger preservation footprint (lupXH), so a caller weakens its lupX preservation to it. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From stdpp Require Import list.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState KEv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.   (* r2: the Tr2 frame (11-15: Sp/PSpFrame) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.     (* image-free presP / rpres kit, built on r2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (* LAST; r2: Tr2/ArmStmtP, Tr2/LibRepP 70232a51 *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** *** lb_remove (rl's heap-list removal; A_close's helpers) *)
Lemma bptr_eqb_trueS : forall p q : bptr, bptr_eqb p q = true -> p = q.
Proof.
  intros [c1 z1] [c2 z2] E. unfold bptr_eqb in E. cbn in E. apply andb_prop in E. destruct E as [E1 E2].
  apply KEv.aptr_eqb_eq in E1. apply Z.eqb_eq in E2. subst. reflexivity.
Qed.
Lemma bptr_eqb_reflS : forall p, bptr_eqb p p = true.
Proof. intros [[r o] z]. unfold bptr_eqb, Spec.Malloc.aptr_eqb. cbn. rewrite N.eqb_refl, !Z.eqb_refl. reflexivity. Qed.

Lemma lb_remove_hitS : forall b LB, lb_remove (blk_id b) (b :: LB) = lb_remove (blk_id b) LB.
Proof.
  intros b LB. unfold lb_remove. rewrite filter_cons. destruct (decide _) as [Y|N]; [| reflexivity].
  exfalso. rewrite bptr_eqb_reflS in Y. exact Y.
Qed.
Lemma lb_remove_missS : forall b p LB, blk_id b <> p -> lb_remove p (b :: LB) = b :: lb_remove p LB.
Proof.
  intros b p LB NE. unfold lb_remove. rewrite filter_cons. destruct (decide _) as [Y|N]; [reflexivity|].
  exfalso. apply N. destruct (bptr_eqb (blk_id b) p) eqn:E; [apply bptr_eqb_trueS in E; contradiction| exact I].
Qed.
Lemma lb_remove_notinS : forall p LB, ~ In p (map blk_id LB) -> lb_remove p LB = LB.
Proof.
  intros p LB. induction LB as [|b LB IH]; intros H; [reflexivity|].
  cbn [map In] in H. rewrite lb_remove_missS by (intros E; apply H; left; exact E). f_equal. apply IH. intros H'. apply H. right. exact H'.
Qed.
Lemma lb_remove_inS : forall p b LBL, In b LBL -> blk_id b <> p -> In b (lb_remove p LBL).
Proof.
  intros p b LBL. induction LBL as [|b0 LBL IH]; intros Hb E; [destruct Hb|].
  destruct (bptr_eqb (blk_id b0) p) eqn:E0.
  - apply bptr_eqb_trueS in E0. subst p. rewrite lb_remove_hitS. destruct Hb as [<-|Hb]; [exfalso; apply E; reflexivity| apply IH; assumption].
  - rewrite lb_remove_missS by (intros E'; rewrite E', bptr_eqb_reflS in E0; discriminate). destruct Hb as [<-|Hb]; [left; reflexivity| right; apply IH; assumption].
Qed.

(** zi_hook_post's freed-block list is LibRepP's lrem (A_close.lrem_lb_remove) *)
Lemma lrem_lb_removeP : forall b (bl : list (N * (bptr * Z))) LBL blk,
  lbl_rel bl LBL -> bmap bl LBL b = Some blk -> List.NoDup (map blk_id LBL) -> lrem b bl LBL = lb_remove (blk_id blk) LBL.
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk0 LBL] blk Hr Hm ND; cbn [lbl_rel bmap lrem] in Hr, Hm |- *; try contradiction; try discriminate Hm.
  cbn [map] in ND. inversion ND as [|x l NI ND']; subst.
  destruct (N.eqb_spec i b) as [->|NE].
  - injection Hm as <-. rewrite lb_remove_hitS. symmetry. apply lb_remove_notinS. exact NI.
  - rewrite lb_remove_missS; [f_equal; apply IH; [tauto| exact Hm| exact ND']|].
    intros E. apply NI. rewrite E. apply in_map. eapply bmap_In. exact Hm.
Qed.

(** a preservation over the new list (block p freed) is one over the old list with the freed block in the footprint
    (A_close.rpres_hook_old) *)
Lemma rpres_hook_oldP : forall LB LBL p sp X m m',
  rpres (LB ++ lb_remove p LBL) sp X m m' ->
  rpres (LB ++ LBL) sp (fun a => X a \/ exists b, In b LBL /\ blk_id b = p /\ blk_addr b <= a < blk_addr b + blk_size b) m m'.
Proof.
  intros LB LBL p sp X m m' PR a Ha HC NX. apply PR; [exact Ha| | intros Xa; apply NX; left; exact Xa].
  destruct HC as [HC|[HC|(b & Hb & Hr)]]; [left; exact HC| right; left; exact HC|]. right; right.
  apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [exists b; split; [apply in_or_app; left; exact Hb| exact Hr]|].
  destruct (bptr_eqb (blk_id b) p) eqn:E.
  - apply bptr_eqb_trueS in E. exfalso. apply NX. right. exists b. auto.
  - exists b. split; [| exact Hr]. apply in_or_app. right. apply lb_remove_inS; [exact Hb|].
    intros E'. rewrite E', bptr_eqb_reflS in E. discriminate.
Qed.

Section ShrinkP.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.

  (** THE FEWER-BLOCKS LAW (A_shrink.lu_shrink over LibRepP): slot i's payload replaced by one naming the old ids minus [F],
      the table and the library's block list lose the [F] entries, memory changed only inside slot i's footprint *)
  Theorem lu_shrinkP : forall m m' d ps LA LBL HA i e' pv' F,
      librepPx srep_def srep_inf trep tfp m d ps LA LBL HA -> (i < 16)%nat -> List.NoDup (map fst (d_blocks d)) ->
      Permutation (obj_blks (h_p (nth i (d_h d) h_empty))) (F ++ obj_blks (h_p e')) ->
      (forall a, (PDSL_STATICS <= a < PDSL_STATICS + 40) \/ tfp (d_t d) LA HA a
                 \/ (exists j, (j < 16)%nat /\ j <> i /\ slot_fp (bmap (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a) ->
                 m' (wa a) = m (wa a)) ->
      slot_rep srep_def srep_inf m' (bmap (brems F (d_blocks d)) (lrems F (d_blocks d) LBL)) HA LA pv' e' ->
      (lib_payload (h_p e') = true -> forall a, fp_strm pv' a -> tfp (d_t d) LA HA a -> False) ->
      (* rev4 (LUX_WORDS_P, as A_shrink.lu_shrink): the new word differs from every other occupied slot's ([lux_words_same] in place) *)
      (h_p e' <> None -> forall j, (j < 16)%nat -> j <> i -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> pv') ->
      zt_slot_ok (d_t d) e' ->   (* P revision 3 (          , GZNUL_P): ztinv, as for lu_same / lu_replace *)
      bytes_tfp_new (tfp (d_t d) LA HA) pv' e' ->   (* route X on P (          ): as for lu_same / lu_replace *)
      LibRepP.slot_blk e' ->   (*            Orig c2 (          ): as for lu_same / lu_replace, LAST *)
      librepPx srep_def srep_inf trep tfp m' (sd_blocks (sd_h d (set_nth i (d_h d) e')) (brems F (d_blocks d))) (set_nth i ps pv') LA
               (lrems F (d_blocks d) LBL) HA.
  Proof.
    intros m m' d ps LA LBL HA i e' pv' F LXq Hi ND HF AG SR' APn NW ZOK BTn SBn.
    pose proof (LibRepP.lux_bytes_tfp LXq) as BT. pose proof (LibRepP.lux_def_blk LXq) as DB.   (* Orig c2 *)
    pose proof (LibRepP.lux_statics LXq) as ST. pose proof (LibRepP.lux_trep LXq) as TR. pose proof (LibRepP.lux_slot_rep LXq) as SL. pose proof (LibRepP.lux_lbl_rel LXq) as LR. pose proof (LibRepP.lux_perm LXq) as PM. pose proof (LibRepP.lux_strm_tfp LXq) as AP. pose proof (LibRepP.lux_la4 LXq) as HL. pose proof (LibRepP.lux_h16 LXq) as H16. pose proof (LibRepP.lux_ps16 LXq) as P16. pose proof (LibRepP.lux_words_apart _ _ _ _ _ _ _ _ _ _ LXq) as DW. pose proof (LibRepP.lux_ztinv _ _ _ _ _ _ _ _ _ _ LXq) as ZI. clear LXq.
    pose proof (ztinv_set d i e' ZI ZOK) as ZI'.
    unfold librepPx. cbn [d_t d_blocks d_h sd_h sd_blocks]. rewrite !length_set_nth.
    assert (NDs : List.NoDup (slots_blks (d_h d))) by (eapply Permutation_NoDup; [exact PM| exact ND]).
    assert (OWN : forall j b, (j < 16)%nat -> j <> i -> In b (obj_blks (h_p (nth j (d_h d) h_empty))) -> ~ In b F).
    { intros j b Hj NE Hb HbF. apply (slots_disjoint (d_h d) j i b NDs NE ltac:(lia) ltac:(lia) Hb).
      eapply Permutation_in; [symmetry; exact HF| apply in_or_app; left; exact HbF]. }
    split; [| split; [split| split; [| split; [| split; [| split; [exact HL| split; [exact H16| split; [exact P16|
                                                       split; [apply words_apart_set; [exact DW| exact H16| exact P16| exact NW]| split; [exact ZI'| split]]]]]]]]]];
      [| | | | | intros j a Hj HLj Hs; destruct (Nat.eq_dec j i) as [->|NE];
                 [rewrite nth_set_nth_same in HLj by lia; rewrite nth_set_nth_same in Hs by lia; exact (APn HLj a Hs)
                 | rewrite nth_set_nth_other in HLj by exact NE; rewrite nth_set_nth_other in Hs by exact NE; exact (AP j a Hj HLj Hs)]| |].   (* Orig c2 r1: one more goal, DEF_BLK, last *)
    - destruct ST as [(cs & Hsz & RW) FA]. split; [exists cs; split; [exact Hsz|]|];
        (eapply rw_cells_agree; [eassumption|]; intros a Ha; apply AG; left; try rewrite Hsz in Ha; cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha; lia).
    - eapply trep_frame; [exact TR|]. intros a Ha. apply AG. right; left. exact Ha.
    - intros j Hj. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite !nth_set_nth_same by lia. exact SR'.
      + rewrite !nth_set_nth_other by exact NE. eapply (slot_rep_map srep_def srep_inf srep_def_map srep_inf_map).
        * eapply (slot_rep_frame srep_def srep_inf srep_def_frame srep_inf_frame); [apply SL; exact Hj|].
          intros a Ha. apply AG. right; right. exists j. auto.
        * intros b Hb. apply bmap_rems; [exact ND| exact (OWN j b Hj NE Hb)| exact LR].
    - apply lbl_rel_rems. exact LR.
    - rewrite brems_rapply. apply (rapply_frees_perm F []).
      pose proof (slots_blks_set_nth (d_h d) i e' ltac:(lia)) as P.
      etransitivity; [exact PM|].
      assert (Q : Permutation (slots_blks (d_h d) ++ obj_blks (h_p e')) ((F ++ slots_blks (set_nth i (d_h d) e')) ++ obj_blks (h_p e'))).
      { etransitivity; [symmetry; exact P|].
        etransitivity; [apply Permutation_app_head; exact HF|].
        rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm. }
      apply Permutation_app_inv_r in Q. exact Q.
    - (* route X on P (          ): the byte payloads apart from the footprint *)
      intros j a bs Hj HBj Hs. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HBj by lia. rewrite nth_set_nth_same in Hs by lia. unfold bytes_tfp_new in BTn.
        destruct HBj as [E|E]; rewrite E in BTn; exact (BTn a Hs).
      + rewrite nth_set_nth_other in HBj by exact NE; rewrite nth_set_nth_other in Hs by exact NE. exact (BT j a bs Hj HBj Hs).
    - (*            Orig c2: DEF_BLK, the new slot by SBn, every other slot as before *)
      unfold LibRepP.DEF_BLK; cbn [d_h sd_h sd_blocks]; intros e He.
      destruct (LibRepP.in_set_nth_or _ _ _ _ He) as [->|He']; [exact SBn| exact (DB e He')].
  Qed.
End ShrinkP.
