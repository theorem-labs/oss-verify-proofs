(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzCloseRunNoWf ZHooksS GzRunS GzCloseM.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLiftKit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvX. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import OIdef. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmChainP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmChainL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmPendP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZKillGzFacts ZKillGzFactsP ZKillGzFactsQ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftSFacts ZLiftSFactsP DinvKeepD DinvKeepGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsGen.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).
#[local] Abbreviation MPL := (ArmKitL.MPL libinvZ).
#[local] Abbreviation KILLP := (z_killS zkillD_defP zkillD_infP zkillD_gzP).

 
 
 
Definition MPXL (nb : list N) (k : Z) (d0 d : DS) : Prop := dinv d /\ libinvXZ nb d /\ mfL k d0 d.
Lemma MPXL_nil : forall k d0 d, MPXL [] k d0 d <-> MPL k d0 d.
Proof. intros k d0 d. unfold MPXL, ArmKitL.MPL. rewrite libinvXZ_nil. tauto. Qed.
Lemma MPXL_perm : forall nb nb' k d0 d, MPXL nb k d0 d -> Permutation nb nb' -> MPXL nb' k d0 d.
Proof. intros nb nb' k d0 d (D & L & F) HP. split; [exact D|]. split; [eapply LIX_perm; [exact L| exact HP]| exact F]. Qed.
Lemma MPXL_mono : forall nb k k' d0 d, MPXL nb k d0 d -> k <= k' -> MPXL nb k' d0 d.
Proof. intros nb k k' d0 d (D & L & F) Hk. split; [exact D|]. split; [exact L| eapply mfL_mono; [exact F| exact Hk]]. Qed.


 
 
 
Lemma note_factsXL : forall nb k (d0 d : DS) line, MPXL nb k d0 d -> 0 <= k -> d_out_bytes d + 239 < 2^63 ->
  MPXL nb (k + 1) d0 (vnote_upd Lz true line d).
Proof.
  intros nb k d0 d line (Hd & Hl & F) Hk Hob. pose proof (zlength_note_clip Lz line) as Hn. pose proof Lz_line_239 as H239.
  assert (Hn0 : 0 <= zlength (note_clip Lz line)) by (unfold zlength; lia).
  pose proof (fnv_fold_range (note_clip Lz line) (d_digest d) (vw_digest _ (di_wf _ Hd))) as HF.
  assert (HL : libinvXZ nb (vnote_upd Lz true line d)).
  { eapply LIX_vm; [exact Hl| ..]; unfold vnote_upd; destruct (d_terse d); [reflexivity| destruct (Z.of_N (DSL_OUT_MAX Lz) <? d_out_written d + zlength (note_clip Lz line)); reflexivity..]. }
  split; [| split; [exact HL|]].
  - unfold vnote_upd. destruct Hd as [W L A H00 HBY HID]. destruct W.
    destruct (d_terse d); [| destruct (Z.ltb_spec (Z.of_N (DSL_OUT_MAX Lz)) (d_out_written d + zlength (note_clip Lz line)))].
    all: (constructor; [constructor| | | | |]); cbn in *; try assumption; try lia. all: cbv [DSL_OUT_MAX Lz] in *; lia.
  - assert (F1 : mfL 1 d (vnote_upd Lz true line d)).
    { unfold vnote_upd. pose proof (mfL_pc _ _ _ F). pose proof (mfL_fe _ _ _ F). destruct d; cbn -[note_clip Z.ltb Z.add Z.of_N fnv_fold] in *.
      destruct d_terse; [| destruct (Z.ltb_spec (Z.of_N 262144) (d_out_written + zlength (note_clip Lz line)))];
        constructor; cbn -[note_clip Z.add Z.of_N fnv_fold]; try reflexivity; try lia; try (exists []; reflexivity). eexists [_]; reflexivity. }
    eapply mfL_trans; [exact F| exact F1| exact Hk| lia].
Qed.

Lemma note_XL : forall (X : list (bptr * Z)) nb k (d0 d : DS) line, MPXL nb k d0 d -> 0 <= k -> d_out_bytes d + 239 < 2^63 ->
  dspecL (atQ X d) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_note ps_so set_so_ps Lz line) (stQ X (MPXL nb (k + 1) d0)).
Proof.
  intros X nb k d0 d line M Hk Hob. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_note. eapply resQ_stQ; [apply dsl_vnote_v_L; apply Lz_line_ok|]. apply note_factsXL; assumption.
Qed.

Lemma tget_XL : forall (X : list (bptr * Z)) nb k (d0 d : DS), MPXL nb k d0 d ->
  dspecL (atQ X d) (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget PState bptr zt zobj) (stQv X (fun t d' => t = d_t d /\ MPXL nb k d0 d')).
Proof. intros X nb k d0 d M. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget. eapply resQ_stQv; [apply pure_Q; reflexivity|]. cbn [fst snd]. split; [reflexivity| exact M]. Qed.

Lemma tput_XL : forall (X : list (bptr * Z)) nb k (d0 d : DS) t, MPXL nb k d0 d -> dspecL (atQ X d) (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tput PState bptr zt zobj t) (stQ X (MPXL nb k d0)).
Proof.
  intros X nb k d0 d t (D & L & F). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tput. eapply resQ_stQ; [apply modify_Q; destruct d; reflexivity|].
  split; [| split].
  - destruct D as [W LV A H00 HBY HID]. destruct W. constructor; [constructor| | | | |]; cbn in *; assumption.
  - eapply LIX_vm; [exact L| destruct d; reflexivity| destruct d; reflexivity].
  - destruct F; destruct d; constructor; cbn in *; try assumption.
Qed.

 
 
 
 
 
 
 
Lemma filter_inb_le_lenX : forall (f : N * (bptr * Z) -> bool) (bs : list (N * (bptr * Z))) ids, List.NoDup (map fst bs) ->
  (forall x, f x = true -> inb (fst x) ids = true) -> (length (List.filter f bs) <= length ids)%nat.
Proof.
  intros f bs ids HN Hf. rewrite <- (length_map fst (List.filter f bs)). apply NoDup_incl_length.
  - induction bs as [|x bs IH]; cbn [List.filter map]; [constructor|]. inversion HN as [|y l Hx HN' Ey]; subst.
    destruct (f x); cbn [map]; [| exact (IH HN')]. constructor; [| exact (IH HN')].
    intros Hin. apply Hx. apply in_map_iff in Hin as (z & Ez & Hz). apply filter_In in Hz as [Hz _].
    rewrite <- Ez. apply in_map. exact Hz.
  - intros b Hb. apply in_map_iff in Hb as (y & <- & Hy). apply filter_In in Hy as [_ Hy]. apply inb_In. exact (Hf y Hy).
Qed.

 
Lemma big_le_slotsLX : forall bs h nb, (forall x, In x bs -> In (fst x) (nb ++ slots_blks h)) ->
  (length (List.filter bigE bs) <= length (List.filter (fun x => inb (fst x) nb) bs) + slots_bigL bs h)%nat.
Proof.
  induction bs as [|x bs IH]; intros h nb Hin; [cbn; lia|]. rewrite slots_bigL_cons.
  specialize (IH h nb (fun y Hy => Hin y (or_intror Hy))).
  cbn [List.filter]. destruct (bigE x) eqn:Hb; destruct (inb (fst x) nb) eqn:Hn; cbn [length]; try lia.
  pose proof (Hin x (or_introl eq_refl)) as Hx. apply in_app_or in Hx as [Hx|Hx].
  - apply inb_In in Hx. congruence.
  - pose proof (indS_pos x h Hb Hx). lia.
Qed.

 
Lemma libinvXZ_sizes : forall nb (d : DS), dinv d -> libinvXZ nb d -> (length nb <= 5)%nat ->
  Forall (fun b => 1 <= snd (snd b) <= LIBREQ_MAX) (d_blocks d) /\ Z.of_nat (length (d_blocks d)) <= 165
  /\ n63X (map snd (d_blocks d)) <= 85.
Proof.
  intros nb d Hd (P & O & S & B) Hnb. pose proof (vw_h_len _ (di_wf _ Hd)) as HL.
  pose proof (Permutation_length P) as Hlen. rewrite length_map, length_app in Hlen. pose proof (slots_blks_len (d_h d)) as Hsl.
  split; [exact S|]. split; [lia|].
  assert (Hin : forall x, In x (d_blocks d) -> In (fst x) (nb ++ slots_blks (d_h d)))
    by (intros x Hx; eapply Permutation_in; [exact P| apply in_map; exact Hx]).
  pose proof (big_le_slotsLX (d_blocks d) (d_h d) nb Hin) as H1.
  pose proof (slots_bigL_le (d_blocks d) (d_h d) B) as H2.
  pose proof (filter_inb_le_lenX (fun x => inb (fst x) nb) (d_blocks d) nb (proj2 (di_ids _ Hd)) (fun x H => H)) as H3.
  rewrite n63X_bigE. lia.
Qed.

 
Lemma libinvXZ_transient15 : forall nb (d : DS), dinv d -> libinvXZ nb d -> (length nb <= 5)%nat -> lib_transient 15 (d_blocks d).
Proof.
  intros nb d Hd Hl Hnb. destruct (libinvXZ_sizes nb d Hd Hl Hnb) as (S & C & B).
  unfold lib_transient, LIB_CAP, SLACK, BIG_CAP. split; [exact S| lia].
Qed.



Lemma AK_live_gz_okX : forall libinv : DS -> Prop, GzCloseRunNoWf.gzclose_run_nowf_stmt -> ZKillGzFacts.LIBG_law libinv ->
  ZKillGzFacts.LIBK_gz_law libinv -> (forall d : DS, dinv d -> libinv d -> lib_transient 15 (d_blocks d)) ->
  forall g (d : DS) (X : list (bptr * Z)) i, dinv d -> libinv d -> d_alloc_n d + GZCLOSE_TICKS_S < 2^31 -> callerX X ->
    h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
    mspecL LBUDGET (QD X d) (zkillD_gzP g (hclr i d))
           (fun r s mo => QD X (snd r) s mo /\ dinv (snd r) /\ libinv (snd r) /\ kill_frame_gz (hclr i d) (snd r)).
Proof.
  intros libinv RUN LG LK LT g d X i Hd Hl Hr HX Hp. unfold zkillD_gzP, zkillD_gz.
  replace (QD X d) with (QD X (hclr i d)) by (unfold QD; rewrite ZKillFacts.held_hclr; reflexivity).
  destruct (LG d i g Hd Hl Hp) as [Hok (rest & HPm)].
  pose proof (vw_alloc_n _ (di_wf _ Hd)) as Ha. pose proof (di_ids _ Hd) as [Fi NDd].
  assert (Hdc : dinv (hclr i d)) by exact (dinv_clear_slot d i Hd).
  assert (Ec : d_blocks (hclr i d) = d_blocks d) by (destruct d; reflexivity).
  assert (Ea : d_alloc_n (hclr i d) = d_alloc_n d) by (destruct d; reflexivity).
  destruct (RUN g Hok (ZHooksS.gs0 (hclr i d)) eq_refl) as (a & gh' & Erun & Hs & Hc & Hev & Htk & Hn & Hreq & _ & Hkept).
  cbn [ZHooksS.gs_tick ZHooksS.gs0] in Htk, Hev. rewrite Ea in Htk, Hev. cbv beta in Hkept.
  assert (Hn' : Z.of_nat (GzRunS.gz_ntick (ZHooksS.gs_log gh')) <= GZCLOSE_TICKS_S) by (unfold GzCloseM.GZCLOSE_TICKS_S, GZCLOSE_TICKS_S in *; lia).
  assert (HT : lib_transient (nZA (ZHooksS.gs_log gh')) (d_blocks (hclr i d))).
  { pose proof (ZKillGzFactsQ.nZA_le_ntick (ZHooksS.gs_log gh')) as Hle. unfold GZCLOSE_TICKS_S in Hn'.
    rewrite Ec. destruct (LT d Hd Hl) as (T1 & T2 & T3). split; [exact T1| split; lia]. }
  unfold GZCLOSE_TICKS_S in Hn', Hr.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq in Htk by lia.
  pose proof (DinvKeepGz.events_ids _ _ _ _ Hev ltac:(lia) ltac:(rewrite DinvKeepGz.gz_ntick_rev; lia)) as [FZ NZ].
  rewrite DinvKeepGz.gz_ntick_rev in FZ.
  assert (Rr : forall b, In b rest -> Z.of_N b < d_alloc_n d).
  { intros b Hb. assert (Hin : In b (map fst (d_blocks d))) by (apply (Permutation_in _ (Permutation_sym HPm)); apply in_or_app; left; exact Hb).
    apply in_map_iff in Hin as (x & <- & Hx). exact (proj1 (Forall_forall _ _) Fi x Hx). }
  assert (Ro : forall b, In b (GzStateS.gz_blks g) -> Z.of_N b < d_alloc_n d).
  { intros b Hb. assert (Hin : In b (map fst (d_blocks d))) by (apply (Permutation_in _ (Permutation_sym HPm)); apply in_or_app; right; exact Hb).
    apply in_map_iff in Hin as (x & <- & Hx). exact (proj1 (Forall_forall _ _) Fi x Hx). }
  assert (Dj : forall b, In b (GzStateS.gz_blks g) -> ~ In b rest).
  { intros b Hb. apply (ZKillGzFactsQ.nodup_app_disj rest (GzStateS.gz_blks g) b); [exact (Permutation_NoDup HPm NDd)| exact Hb]. }
  apply (ZKillFacts.dspecL_at _ X (hclr i d)
           (fun (_ : unit) d' s mo => QD X d' s mo /\ dinv d' /\ libinv d' /\ kill_frame_gz (hclr i d) d')); [| exact HX].
  eapply dspecL_bind.
  { eapply ZLiftSFactsP.zliftS_L; [exact Erun| exact Hreq| exact Hdc| exact HT]. }
  intros a'. cbv beta. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret. apply dspecL_ret. intros d1 s mo (-> & (ps & Hlen & ->) & [HQ _]).
  assert (PB : Permutation (map fst (rapply (rev (ZHooksS.gs_log gh')) ps (d_blocks (hclr i d)))) rest).
  { clear HQ HX HT.
    pose proof (ZKillGzFactsQ.rapply_gz (rev (ZHooksS.gs_log gh')) (d_alloc_n d) (GzStateS.gz_blks g) [] (GzStateS.gz_blks g) rest ps
                  (d_blocks (hclr i d)) (d_alloc_n d) Hev ltac:(rewrite nZA_rev; exact Hlen)) as R.
    rewrite Hkept, app_nil_r in R. rewrite Ec. apply R; clear R; try assumption.
    - intros b Hb. left. exact Hb.
    - intros b [].
    - lia.
    - rewrite DinvKeepGz.gz_ntick_rev. lia. }
  assert (KF : kill_frame_gz (hclr i d) (ZLiftSFacts.zapplyS (rev (ZHooksS.gs_log gh')) ps gh' (hclr i d))).
  { constructor.
    - unfold ZLiftSFacts.zapplyS. destruct (hclr i d); reflexivity.
    - unfold ZLiftSFacts.zapplyS. cbn. intros x Hx.
      destruct (ZKillGzFactsQ.rapply_entry _ _ _ x Hx) as [H|H]; [exact H|]. exfalso.
      pose proof (proj1 (Forall_forall _ _) FZ _ H) as H1. cbv beta in H1.
      assert (Hin : In (fst x) rest) by (apply (Permutation_in _ PB); apply in_map; exact Hx).
      pose proof (Rr _ Hin). lia.
    - unfold ZLiftSFacts.zapplyS. cbn. unfold GZCLOSE_TICKS_S. lia. }
  split; [exact HQ|]. split; [| split; [| exact KF]].
  - pose proof (DinvKeepD.dinv_zapply_ids (hclr i d) (rev (ZHooksS.gs_log gh')) ps (ZHooksS.gs_tick gh') Hdc
                  ltac:(rewrite Ea, Htk; split; assumption) ltac:(rewrite Ea; lia)) as D'.
    unfold ZLiftSFacts.zapplyS. destruct D' as [W L' A' H00 HBY HID]; destruct W; constructor; [constructor| | | | |]; cbn in *; assumption.
  - apply (LK d i g _ Hd Hl Hp KF). unfold ZKillGzFacts.gz_kill_blocks.
    assert (E1 : d_blocks (ZLiftSFacts.zapplyS (rev (ZHooksS.gs_log gh')) ps gh' (hclr i d)) = rapply (rev (ZHooksS.gs_log gh')) ps (d_blocks (hclr i d)))
      by (unfold ZLiftSFacts.zapplyS; destruct (hclr i d); reflexivity).
    rewrite E1. etransitivity; [apply Permutation_app_tail; exact PB|]. symmetry. exact HPm.
Qed.

Lemma z_killD_XL : forall (GZ : GzCloseRunNoWf.gzclose_run_nowf_stmt) (X : list (bptr * Z)) nb (d0 : DS) slot e, dinv d0 -> libinvXZ nb d0 ->
  (length nb <= 5)%nat ->
  nthN slot (d_h d0) h_empty = e -> dinv (hclr slot d0) -> d_alloc_n d0 + GZCLOSE_TICKS_S < 2^31 ->
  dspecL (atQ X (hclr slot d0)) (KILLP (h_kind e) (h_p e) (h_n e))
         (stQ X (fun d' => (dinv d' /\ libinvXZ nb d') /\ (kill_frame (hclr slot d0) d' \/ kill_frame_gz (hclr slot d0) d'))).
Proof.
  intros GZ X nb d0 slot e Hd Hl Hnb He Hdc Hroom. unfold z_killS.
  assert (KF0 : kill_frame (hclr slot d0) (hclr slot d0)) by (split; [destruct d0; reflexivity| apply incl_refl]).
  assert (NL : lib_payload (h_p e) = false -> libinvXZ nb (hclr slot d0)) by (intros Hp; apply LIX_clear; [exact Hl| rewrite He; exact Hp]).
  destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ep.
  - eapply resQ_stQ; [apply ret_Q|]. split; [split; [exact Hdc| apply NL; reflexivity]| left; exact KF0].
  - eapply resQ_stQ; [apply ret_Q|]. split; [split; [exact Hdc| apply NL; reflexivity]| left; exact KF0].
  - eapply dspecL_post; [apply at_mspecL|].
    + intros HC. replace (QD X (hclr slot d0)) with (QD X d0) by (destruct d0; reflexivity).
      apply (AK_live_def_ok (libinvXZ nb) (LIBKXZ_def nb)); [exact Hd| exact Hl| exact HC| rewrite He; exact Ep].
    + intros [] d s mo ((HG & H1 & H2 & H3) & HC); cbn in *. split; [split; [split; assumption| left; exact H3]| split; [exact HG| exact HC]].
  - eapply dspecL_post; [apply at_mspecL|].
    + intros HC. replace (QD X (hclr slot d0)) with (QD X d0) by (destruct d0; reflexivity).
      apply (AK_live_inf_ok (libinvXZ nb) (LIBKXZ_inf nb)); [exact Hd| exact Hl| exact HC| rewrite He; exact Ep].
    + intros [] d s mo ((HG & H1 & H2 & H3) & HC); cbn in *. split; [split; [split; assumption| left; exact H3]| split; [exact HG| exact HC]].
  - eapply dspecL_post; [apply at_mspecL|].
    + intros HC. replace (QD X (hclr slot d0)) with (QD X d0) by (destruct d0; reflexivity).
      apply (AK_live_gz_okX (libinvXZ nb) GZ (LIBGXZ nb) (LIBKXZ_gz nb) (fun d' Hd' Hl' => libinvXZ_transient15 nb d' Hd' Hl' Hnb)); [exact Hd| exact Hl| exact Hroom| exact HC| rewrite He; exact Ep].
    + intros [] d s mo ((HG & H1 & H2 & H3) & HC); cbn in *. split; [split; [split; assumption| right; exact H3]| split; [exact HG| exact HC]].
  - eapply resQ_stQ; [apply ret_Q|]. split; [split; [exact Hdc| apply NL; reflexivity]| left; exact KF0].
  - eapply resQ_stQ; [apply ret_Q|]. split; [split; [exact Hdc| apply NL; reflexivity]| left; exact KF0].
Qed.

Lemma dsl_hclear_XL : forall (GZ : GzCloseRunNoWf.gzclose_run_nowf_stmt) (X : list (bptr * Z)) nb (d0 : DS) slot, dinv d0 -> libinvXZ nb d0 ->
  (length nb <= 5)%nat ->
  d_alloc_n d0 + GZCLOSE_TICKS_S < 2^31 ->
  dspecL (atQ X d0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hclear KILLP slot) (stQ X (fun d' => (dinv d' /\ libinvXZ nb d') /\ hclear_rel slot d0 d')).
Proof.
  intros GZ X nb d0 slot Hd Hl Hnb Hroom. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hclear.
  eapply bind_Q; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.handle_at; apply pure_Q; reflexivity|]. cbn [fst snd].
  destruct (Z.eqb_spec (h_kind (nthN slot (d_h d0) h_empty)) 0) as [E|NE].
  - eapply resQ_stQ; [apply ret_Q|]. split; [split; [exact Hd| exact Hl]| left; split; [| reflexivity]].
    rewrite nthN_nth in *. destruct (Nat.ltb_spec (N.to_nat slot) (length (d_h d0))) as [Hlt|Hge].
    + apply (proj1 (Forall_forall _ _) (di_h0 _ Hd)); [| exact E]. apply nth_In. exact Hlt.
    + apply nth_overflow. lia.
  - eapply bind_Q; [apply modify_Q; reflexivity|]. fold (hclr slot d0).
    eapply stQ_weaken; [eapply (z_killD_XL GZ X nb); [exact Hd| exact Hl| exact Hnb| reflexivity| apply dinv_clear_slot; exact Hd| exact Hroom]|].
    intros d [H1 H2]. split; [exact H1| right; auto].
Qed.

 
 
 
 
Lemma dsl_u8_XL : forall (X : list (bptr * Z)) nb k (d0 d : DS), MPXL nb k d0 d -> dspecL (atQ X d) (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u8 PState bptr zt zobj) (stQ X (MPXL nb k d0)).
Proof.
  intros X nb k d0 d (D & L & F). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u8. eapply resQ_stQ; [apply pure_Q; cbn [fst snd]; destruct (d_fe d <=? d_pc d); reflexivity|].
  cbn [fst snd]. destruct (Z.leb_spec (d_fe d) (d_pc d)) as [Hge|Hlt]; cbn [fst snd].
  - split; [exact D| split; [exact L| exact F]].
  - split; [| split].
    + destruct D as [W LV A H00 HBY HID]. destruct W. constructor; [constructor| | | | |]; cbn in *; try assumption; lia.
    + eapply LIX_vm; [exact L| destruct d; reflexivity| destruct d; reflexivity].
    + pose proof (mfL_pc _ _ _ F). pose proof (mfL_fe _ _ _ F). destruct F; destruct d; constructor; cbn in *; try assumption; lia.
Qed.
Lemma dsl_choice_XL : forall (X : list (bptr * Z)) nb k (d0 d : DS) m, MPXL nb k d0 d -> m <> 0%N ->
  dspecL (atQ X d) (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_choice PState bptr zt zobj m) (stQv X (fun v d' => (v < m)%N /\ MPXL nb k d0 d')).
Proof.
  intros X nb k d0 d m M Hm. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_choice.
  eapply (bind_stQ _ _ X _ (MPXL nb k d0)); [apply dsl_u8_XL; exact M|]. intros b d1 M1.
  eapply resQ_stQv; [apply ret_Q|]. split; [| exact M1]. destruct (N.eqb_spec m 0) as [E|_]; [congruence| apply N.mod_upper_bound; exact Hm].
Qed.

Lemma hput_fileXL : forall (GZ : GzCloseRunNoWf.gzclose_run_nowf_stmt) (X : list (bptr * Z)) nb k (d0 d : DS) kind (o : zobj) n,
  MPXL nb k d0 d -> 0 <= k -> d_alloc_n d0 + k + GZCLOSE_TICKS_S < 2^31 -> (length (obj_blks (Some o)) <= 5)%nat ->
  lib_payload (Some o) = true -> OI_D o -> Permutation nb (obj_blks (Some o)) -> 1 <= kind <= 64 -> 0 <= n < 2^64 ->
  dspecL (atQ X d) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hput Lz KILLP kind (Some o) n)
         (stQv X (fun slot d' => MPL (k + GZCLOSE_TICKS_S) d0 d' /\ (slot < 16)%N /\ nthN slot (d_h d') h_empty = {| h_kind := kind; h_p := Some o; h_n := n |})).
Proof.
  intros GZ X nb k d0 d kind o n M Hk Hroom H5 Hlib HOI HP Hkind Hn. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hput.
  eapply bind_stQv; [apply (dsl_choice_XL X nb k d0 d _ M); cbv; discriminate|]. intros slot d1 [Hslot M1]. destruct M1 as (D1 & L1 & F1).
  pose proof (vw_h_len _ (di_wf _ D1)) as Hlen1.
  assert (Hr1 : d_alloc_n d1 + GZCLOSE_TICKS_S < 2^31) by (destruct F1; lia).
  eapply (bind_stQ _ _ X _ (fun d2 => (dinv d2 /\ libinvXZ nb d2) /\ mfL GZCLOSE_TICKS_S d1 d2 /\ nthN slot (d_h d2) h_empty = h_empty /\ length (d_h d2) = 16%nat)).
  - eapply stQ_weaken; [apply (dsl_hclear_XL GZ X nb); [exact D1| exact L1| rewrite (Permutation_length HP); exact H5| exact Hr1]|].
    intros d2 [[D2 L2] HR]. pose proof (hclear_rel_slots slot d1 d2 HR) as (S1 & S2 & S3).
    split; [split; assumption|]. split; [| split; [exact S1| rewrite S3; exact Hlen1]].
    pose proof (mfL_pc _ _ _ F1). pose proof (mfL_fe _ _ _ F1).
    destruct HR as [[_ ->]|[_ [[E _]|[E _ T]]]]; [apply mfL_refl; [unfold GZCLOSE_TICKS_S; lia| destruct F1; lia]| |].
    + rewrite E. destruct d1; constructor; cbn in *; try reflexivity; try lia; unfold GZCLOSE_TICKS_S; try lia; exists []; reflexivity.
    + rewrite E. destruct d1; constructor; cbn in *; try reflexivity; try lia; unfold GZCLOSE_TICKS_S in *; try lia; exists []; reflexivity.
  - intros [] d2 ([D2 L2] & F2 & HE & Hlen2).
    eapply bind_Q; [apply modify_Q; reflexivity|].
    eapply resQ_stQv; [apply ret_Q|].
    split; [| split; [exact Hslot| cbn [d_h sd_h]; rewrite nthN_nth, set_nthN_set_nth; destruct d2; cbn [DState.d_h DState.sd_h] in *; apply nth_set_nth_same; rewrite Hlen2; cbv [DSL_HANDLES Lz] in Hslot; lia]].
    split; [| split].
    + apply dinv_set_h; [exact D2| rewrite length_set_nthN; exact Hlen2| | |].
      * rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D2))| cbn; lia].
      * rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D2)| cbn; intros; lia].
      * rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D2)|]. unfold hbytes_ok. cbn [h_p]. intros bs' [E|E]; injection E as Eo; rewrite Eo in Hlib; cbn in Hlib; discriminate Hlib.
    + unfold libinvZ. apply (LIX_file OI_D nb d2 slot); [exact L2| rewrite Hlen2; cbv [DSL_HANDLES Lz] in Hslot; lia| | rewrite HE; cbn [h_p obj_blks]; rewrite app_nil_r; exact HP|].
      * intros o' E _. cbn [h_p] in E. injection E as <-. exact HOI.
      * cbn [h_p]. eapply Nat.le_trans; [apply nbigE_le_lenX; exact (proj2 (di_ids _ D2))| exact H5].
    + assert (F3 : mfL 0 d2 (sd_h d2 (set_nthN slot (d_h d2) {| h_kind := kind; h_p := Some o; h_n := n |}))).
      { pose proof (mfL_pc _ _ _ F2). pose proof (mfL_fe _ _ _ F2). pose proof (mfL_pc _ _ _ F1). pose proof (mfL_fe _ _ _ F1).
        destruct d2; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity. }
      replace (k + GZCLOSE_TICKS_S) with (k + GZCLOSE_TICKS_S + 0) by lia.
      eapply mfL_trans; [eapply mfL_trans; [exact F1| exact F2| exact Hk| unfold GZCLOSE_TICKS_S; lia]| exact F3| unfold GZCLOSE_TICKS_S; lia| lia].
Qed.

 
 
 
 



 


Theorem zliftD_newL : forall {A B} (m : zhooks zghost -> SM zghost A) (g : A -> MDP B) X k n (d0 d1 : DS)
                            (req garb : Z -> Z -> Z) (Rf : A -> Prop) (Rs : Z -> A -> list zev -> Prop) (Q : B -> DS -> assn PState),
  MPL k d0 d1 -> 0 <= k -> 0 <= n <= 7 -> k + n <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
  run_lemmaN n req garb m Rf Rs ->
  (forall a d2, Rf a -> MPL (k + n) d0 d2 -> dspecL (atQ X d2) (g a) Q) ->
  (forall a d2 es, Rs (d_alloc_n d1) a es -> MPXL (za_ids es) (k + n) d0 d2 -> dspecL (atQ X d2) (g a) Q) ->
  dspecL (atQ X d1) (bindD (ZHooksD.zliftD raw_malloc raw_free req garb m) g) Q.
Proof.
  intros A B m g X k n d0 d1 req garb Rf Rs Q (D1 & L1 & F1) Hk Hn Hkn Hroom RUN Hf Hs.
  destruct (RUN (d_alloc_n d1) (d_sched32 d1) (d_cfg d1)) as (a & g' & Hrun & Hsc & Hcf & CASES).
  pose proof (vw_alloc_n _ (di_wf _ D1)) as Ha1. pose proof (mfL_alloc_n _ _ _ F1) as Hf1.
  destruct CASES as [[LT HRf]|(CH & Hlen & Htk & HRs)].
  -  
    pose proof (logT_tick n _ _ LT ltac:(cbn; lia) ltac:(cbn; lia)) as Htick. cbn [zg_tick] in Htick.
    eapply dspecL_bind.
    { apply (zliftD_L X d1 req garb m a g' Hrun); [exact (lt_req _ _ _ LT)| exact D1|].
      apply lib_transient_start; [exact (LI_facts_ok OI_D _ D1 L1)| pose proof (lt_nza _ _ _ LT); lia]. }
    intros a'. apply dspecL_pointwise. intros d s mo (-> & (ps & Hlenp & ->) & HG).
    rewrite (zapply_balanced _ ps _ d1 (lt_bal _ _ _ LT)) in HG |- * by (rewrite Hlenp; apply Nat.le_refl).
    eapply dspecL_pre; [apply Hf; [exact HRf|]| intros d' s' mo' (-> & -> & ->); split; [reflexivity| exact HG]].
    split; [apply dinv_sd_alloc_n; [exact D1| lia| lia]|].
    split; [destruct L1 as (P & O & S & BG); split; [destruct d1; exact P| split; [destruct d1; exact O| split; [destruct d1; exact S| destruct d1; exact BG]]]|].
    destruct F1; destruct d1; constructor; cbn in *; try assumption; try lia.
  -  
    pose proof (chrono_nZA _ _ _ CH) as HnZA. rewrite nZA_rev, length_rev in HnZA.
    assert (Htick : zg_tick g' = d_alloc_n d1 + Z.of_nat (length (zg_log g'))).
    { rewrite Htk, ticks_eq; [lia| lia| unfold ARM_TICKS_MAX in *; lia]. }
    eapply dspecL_bind.
    { apply (zliftD_L X d1 req garb m a g' Hrun); [rewrite <- (rev_involutive (zg_log g')); apply Forall_rev; eapply chrono_req; exact CH| exact D1|].
      apply lib_transient_start; [exact (LI_facts_ok OI_D _ D1 L1)| rewrite HnZA; lia]. }
    intros a'. apply dspecL_pointwise. intros d s mo (-> & (ps & Hlenp & ->) & HG).
    destruct (rapply_chrono (rev (zg_log g')) 0 (d_alloc_n d1) ps (d_blocks d1) CH ltac:(rewrite Hlenp, nZA_rev; reflexivity)) as (nbk & E & M & S).
    unfold zapply in HG |- *. rewrite E in HG |- *.
    destruct (chrono_ids (rev (zg_log g')) 0 (d_alloc_n d1) CH ltac:(lia) ltac:(rewrite length_rev; cbn; unfold ARM_TICKS_MAX in *; lia)) as [Fi Di].
    rewrite length_rev in Fi. cbn [Z.of_nat] in Fi. rewrite Z.add_0_r in Fi.
    eapply dspecL_pre; [apply (Hs a (sd_alloc_n (sd_blocks d1 (nbk ++ d_blocks d1)) (zg_tick g')) (rev (zg_log g')) HRs)| intros d' s' mo' (-> & -> & ->); split; [reflexivity| exact HG]].
     
    assert (IDS : ids_ok (nbk ++ d_blocks d1) (zg_tick g')).
    { apply (ids_ok_app nbk (d_blocks d1) (d_alloc_n d1)); [exact (di_ids _ D1)| rewrite M; apply Forall_rev; eapply Forall_impl; [| exact Fi]; cbv beta; intros; lia
                                                         | rewrite M; apply List.NoDup_rev; exact Di| lia]. }
    assert (BG' : Forall (fun e => (nbigE (nbk ++ d_blocks d1) (obj_blks (h_p e)) <= 5)%nat) (d_h d1)).
    { destruct L1 as (P & _ & _ & BG). apply Forall_forall. intros e Hin. pose proof (proj1 (Forall_forall _ _) BG e Hin) as He. cbv beta in He |- *.
      rewrite nbigE_app, (nbigE_fresh nbk (d_blocks d1)); [exact He| exact (proj2 IDS)|].
      intros b Hb. eapply Permutation_in; [symmetry; exact P|]. unfold slots_blks. apply in_flat_map. exists e. split; [exact Hin| exact Hb]. }
    split; [| split].
    +  
      destruct D1 as [W LV AR H00 HBY HID]. destruct W. constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
      all: try exact IDS.
    +  
      destruct L1 as (P & O & Sz & _). split; [| split; [destruct d1; exact O| split; [destruct d1; cbn in *; apply Forall_app; split; [exact S| exact Sz]| destruct d1; exact BG']]].
      destruct d1; cbn in *. rewrite map_app, M. etransitivity; [apply Permutation_app; [symmetry; apply Permutation_rev| exact P]| apply Permutation_refl].
    + destruct F1; destruct d1; constructor; cbn in *; try assumption; try lia.
Qed.
