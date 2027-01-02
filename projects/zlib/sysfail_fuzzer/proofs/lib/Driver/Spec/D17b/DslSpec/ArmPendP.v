(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzCloseRunNoWf.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLiftKit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvX. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import OIdef. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmChainP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZKillGzFacts ZKillGzFactsP ZKillGzFactsQ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsGen.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).
#[local] Abbreviation MP := (ArmKitP.MP libinvZ).
#[local] Abbreviation KILLP := (z_killS zkillD_defP zkillD_infP zkillD_gzP).

 
 
 
Definition libinvXZ (nb : list N) : DS -> Prop := libinvX OI_D nb.
Definition MPX (nb : list N) (k : Z) (d0 d : DS) : Prop := dinv d /\ libinvXZ nb d /\ mf k d0 d.

Lemma libinvXZ_nil : forall d, libinvXZ [] d <-> libinvZ d.
Proof. intros d. exact (libinvX_nil OI_D d). Qed.
Lemma MPX_nil : forall k d0 d, MPX [] k d0 d <-> MP k d0 d.
Proof. intros k d0 d. unfold MPX, ArmKitP.MP. rewrite libinvXZ_nil. tauto. Qed.
Lemma MPX_perm : forall nb nb' k d0 d, MPX nb k d0 d -> Permutation nb nb' -> MPX nb' k d0 d.
Proof. intros nb nb' k d0 d (D & L & F) HP. split; [exact D|]. split; [eapply LIX_perm; [exact L| exact HP]| exact F]. Qed.
Lemma MPX_mono : forall nb k k' d0 d, MPX nb k d0 d -> k <= k' -> MPX nb k' d0 d.
Proof. intros nb k k' d0 d (D & L & F) Hk. split; [exact D|]. split; [exact L| eapply mf_mono; [exact F| exact Hk]]. Qed.

Lemma LIBKXZ_def : forall nb (d : DS) i z ds, dinv d -> libinvXZ nb d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
  libinvXZ nb (kill_effect_def ds (hclr i d)).
Proof. intros nb. exact (LIBKX_def OI_D OI_D_def nb). Qed.
Lemma LIBKXZ_inf : forall nb (d : DS) i z st, dinv d -> libinvXZ nb d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
  libinvXZ nb (kill_effect_inf st (hclr i d)).
Proof. intros nb. exact (LIBKX_inf OI_D OI_D_inf nb). Qed.
 
Lemma LIBGXZ : forall nb, ZKillGzFacts.LIBG_law (libinvXZ nb).
Proof. intros nb. exact (ZKillGzFactsP.LIBG_libinvX OI_D (fun o H => H) nb). Qed.
Lemma LIBKXZ_gz : forall nb, ZKillGzFacts.LIBK_gz_law (libinvXZ nb).
Proof. intros nb. exact (ZKillGzFactsP.LIBK_gz_libinvX OI_D nb). Qed.

 
 
 
Lemma note_factsX : forall nb k (d0 d : DS) line, MPX nb k d0 d -> 0 <= k -> d_out_bytes d + 239 < 2^63 ->
  MPX nb (k + 1) d0 (vnote_upd Lz true line d).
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
  - assert (F1 : mf 1 d (vnote_upd Lz true line d)).
    { unfold vnote_upd. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F). destruct d; cbn -[note_clip Z.ltb Z.add Z.of_N fnv_fold] in *.
      destruct d_terse; [| destruct (Z.ltb_spec (Z.of_N 262144) (d_out_written + zlength (note_clip Lz line)))];
        constructor; cbn -[note_clip Z.add Z.of_N fnv_fold]; try reflexivity; try lia; try (exists []; reflexivity). eexists [_]; reflexivity. }
    eapply mf_trans; [exact F| exact F1| exact Hk| lia].
Qed.

Lemma note_X : forall X nb k (d0 d : DS) line, MPX nb k d0 d -> 0 <= k -> d_out_bytes d + 239 < 2^63 ->
  dspecP (atG X d) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_note ps_so set_so_ps Lz line) (stG X (MPX nb (k + 1) d0)).
Proof.
  intros X nb k d0 d line M Hk Hob. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_note. eapply resG_stG; [apply dsl_vnote_v_G; apply Lz_line_ok|]. apply note_factsX; assumption.
Qed.

Lemma tget_X : forall X nb k (d0 d : DS), MPX nb k d0 d ->
  dspecP (atG X d) (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget PState bptr zt zobj) (stGv X (fun t d' => t = d_t d /\ MPX nb k d0 d')).
Proof. intros X nb k d0 d M. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget. eapply resG_stGv; [apply pure_G; reflexivity|]. cbn [fst snd]. split; [reflexivity| exact M]. Qed.

Lemma tput_X : forall X nb k (d0 d : DS) t, MPX nb k d0 d -> dspecP (atG X d) (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tput PState bptr zt zobj t) (stG X (MPX nb k d0)).
Proof.
  intros X nb k d0 d t (D & L & F). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tput. eapply resG_stG; [apply modify_G; destruct d; reflexivity|].
  split; [| split].
  - destruct D as [W LV A H00 HBY HID]. destruct W. constructor; [constructor| | | | |]; cbn in *; assumption.
  - eapply LIX_vm; [exact L| destruct d; reflexivity| destruct d; reflexivity].
  - destruct F; destruct d; constructor; cbn in *; try assumption.
Qed.

 
 
 
Lemma z_killD_X : forall (GZ : GzCloseRunNoWf.gzclose_run_nowf_stmt) X nb (d0 : DS) slot e, dinv d0 -> libinvXZ nb d0 ->
  nthN slot (d_h d0) h_empty = e -> dinv (hclr slot d0) -> d_alloc_n d0 + GZCLOSE_TICKS_S < 2^31 ->
  dspecP (atG X (hclr slot d0)) (KILLP (h_kind e) (h_p e) (h_n e))
         (stG X (fun d' => (dinv d' /\ libinvXZ nb d') /\ (kill_frame (hclr slot d0) d' \/ kill_frame_gz (hclr slot d0) d'))).
Proof.
  intros GZ X nb d0 slot e Hd Hl He Hdc Hroom. unfold z_killS.
  assert (KF0 : kill_frame (hclr slot d0) (hclr slot d0)) by (split; [destruct d0; reflexivity| apply incl_refl]).
  assert (NL : lib_payload (h_p e) = false -> libinvXZ nb (hclr slot d0)) by (intros Hp; apply LIX_clear; [exact Hl| rewrite He; exact Hp]).
  destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ep.
  - eapply resG_stG; [apply ret_G|]. split; [split; [exact Hdc| apply NL; reflexivity]| left; exact KF0].
  - eapply resG_stG; [apply ret_G|]. split; [split; [exact Hdc| apply NL; reflexivity]| left; exact KF0].
  - eapply dspecP_post; [apply at_mspecP|].
    + replace (dheld (hclr slot d0)) with (dheld d0) by (destruct d0; reflexivity).
      apply (AK_specP_def_ok (libinvXZ nb) (LIBKXZ_def nb)); [exact Hd| exact Hl| rewrite He; exact Ep].
    + intros [] d s mo (HG & H1 & H2 & H3); cbn in *. split; [split; [split; assumption| left; exact H3]| exact HG].
  - eapply dspecP_post; [apply at_mspecP|].
    + replace (dheld (hclr slot d0)) with (dheld d0) by (destruct d0; reflexivity).
      apply (AK_specP_inf_ok (libinvXZ nb) (LIBKXZ_inf nb)); [exact Hd| exact Hl| rewrite He; exact Ep].
    + intros [] d s mo (HG & H1 & H2 & H3); cbn in *. split; [split; [split; assumption| left; exact H3]| exact HG].
  - eapply dspecP_post; [apply at_mspecP|].
    + replace (dheld (hclr slot d0)) with (dheld d0) by (destruct d0; reflexivity).
      apply (ZKillGzFactsQ.AK_specP_gz_ok (libinvXZ nb) GZ (LIBGXZ nb) (LIBKXZ_gz nb)); [exact Hd| exact Hl| exact Hroom| rewrite He; exact Ep].
    + intros [] d s mo (HG & H1 & H2 & H3); cbn in *. split; [split; [split; assumption| right; exact H3]| exact HG].
  - eapply resG_stG; [apply ret_G|]. split; [split; [exact Hdc| apply NL; reflexivity]| left; exact KF0].
  - eapply resG_stG; [apply ret_G|]. split; [split; [exact Hdc| apply NL; reflexivity]| left; exact KF0].
Qed.

Lemma dsl_hclear_X : forall (GZ : GzCloseRunNoWf.gzclose_run_nowf_stmt) X nb (d0 : DS) slot, dinv d0 -> libinvXZ nb d0 ->
  d_alloc_n d0 + GZCLOSE_TICKS_S < 2^31 ->
  dspecP (atG X d0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hclear KILLP slot) (stG X (fun d' => (dinv d' /\ libinvXZ nb d') /\ hclear_rel slot d0 d')).
Proof.
  intros GZ X nb d0 slot Hd Hl Hroom. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hclear.
  eapply bind_G; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.handle_at; apply pure_G; reflexivity|]. cbn [fst snd].
  destruct (Z.eqb_spec (h_kind (nthN slot (d_h d0) h_empty)) 0) as [E|NE].
  - eapply resG_stG; [apply ret_G|]. split; [split; [exact Hd| exact Hl]| left; split; [| reflexivity]].
    rewrite nthN_nth in *. destruct (Nat.ltb_spec (N.to_nat slot) (length (d_h d0))) as [Hlt|Hge].
    + apply (proj1 (Forall_forall _ _) (di_h0 _ Hd)); [| exact E]. apply nth_In. exact Hlt.
    + apply nth_overflow. lia.
  - eapply bind_G; [apply modify_G; reflexivity|]. fold (hclr slot d0).
    eapply stG_weaken; [eapply (z_killD_X GZ); [exact Hd| exact Hl| reflexivity| apply dinv_clear_slot; exact Hd| exact Hroom]|].
    intros d [H1 H2]. split; [exact H1| right; auto].
Qed.

 
 
 
 
Lemma dsl_u8_X : forall X nb k (d0 d : DS), MPX nb k d0 d -> dspecP (atG X d) (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u8 PState bptr zt zobj) (stG X (MPX nb k d0)).
Proof.
  intros X nb k d0 d (D & L & F). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u8. eapply resG_stG; [apply pure_G; cbn [fst snd]; destruct (d_fe d <=? d_pc d); reflexivity|].
  cbn [fst snd]. destruct (Z.leb_spec (d_fe d) (d_pc d)) as [Hge|Hlt]; cbn [fst snd].
  - split; [exact D| split; [exact L| exact F]].
  - split; [| split].
    + destruct D as [W LV A H00 HBY HID]. destruct W. constructor; [constructor| | | | |]; cbn in *; try assumption; lia.
    + eapply LIX_vm; [exact L| destruct d; reflexivity| destruct d; reflexivity].
    + pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F). destruct F; destruct d; constructor; cbn in *; try assumption; lia.
Qed.
Lemma dsl_choice_X : forall X nb k (d0 d : DS) m, MPX nb k d0 d -> m <> 0%N ->
  dspecP (atG X d) (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_choice PState bptr zt zobj m) (stGv X (fun v d' => (v < m)%N /\ MPX nb k d0 d')).
Proof.
  intros X nb k d0 d m M Hm. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_choice.
  eapply (bind_stG _ _ X _ (MPX nb k d0)); [apply dsl_u8_X; exact M|]. intros b d1 M1.
  eapply resG_stGv; [apply ret_G|]. split; [| exact M1]. destruct (N.eqb_spec m 0) as [E|_]; [congruence| apply N.mod_upper_bound; exact Hm].
Qed.

 
Lemma nbigE_le_lenX : forall (bs : list (N * (bptr * Z))) ids, List.NoDup (map fst bs) -> (nbigE bs ids <= length ids)%nat.
Proof.
  intros bs ids HN. unfold nbigE. rewrite <- (length_map fst (List.filter _ bs)). apply NoDup_incl_length.
  - induction bs as [|x bs IH]; cbn [List.filter map]; [constructor|]. inversion HN as [|y l Hx HN' Ey]; subst.
    destruct (bigE x && inb (fst x) ids); cbn [map]; [| exact (IH HN')]. constructor; [| exact (IH HN')].
    intros Hin. apply Hx. apply in_map_iff in Hin as (z & Ez & Hz). apply filter_In in Hz as [Hz _].
    rewrite <- Ez. apply in_map. exact Hz.
  - intros b Hb. apply in_map_iff in Hb as (y & <- & Hy). apply filter_In in Hy as [_ Hy].
    apply andb_prop in Hy as [_ Hy]. apply inb_In. exact Hy.
Qed.

Lemma hput_fileX : forall (GZ : GzCloseRunNoWf.gzclose_run_nowf_stmt) X nb k (d0 d : DS) kind (o : zobj) n,
  MPX nb k d0 d -> 0 <= k -> d_alloc_n d0 + k + GZCLOSE_TICKS_S < 2^31 -> (length (obj_blks (Some o)) <= 5)%nat ->
  lib_payload (Some o) = true -> OI_D o -> Permutation nb (obj_blks (Some o)) -> 1 <= kind <= 64 -> 0 <= n < 2^64 ->
  dspecP (atG X d) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hput Lz KILLP kind (Some o) n)
         (stGv X (fun slot d' => MP (k + GZCLOSE_TICKS_S) d0 d' /\ (slot < 16)%N /\ nthN slot (d_h d') h_empty = {| h_kind := kind; h_p := Some o; h_n := n |})).
Proof.
  intros GZ X nb k d0 d kind o n M Hk Hroom H5 Hlib HOI HP Hkind Hn. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hput.
  eapply bind_stGv; [apply (dsl_choice_X X nb k d0 d _ M); cbv; discriminate|]. intros slot d1 [Hslot M1]. destruct M1 as (D1 & L1 & F1).
  pose proof (vw_h_len _ (di_wf _ D1)) as Hlen1.
  assert (Hr1 : d_alloc_n d1 + GZCLOSE_TICKS_S < 2^31) by (destruct F1; lia).
  eapply (bind_stG _ _ X _ (fun d2 => (dinv d2 /\ libinvXZ nb d2) /\ mf GZCLOSE_TICKS_S d1 d2 /\ nthN slot (d_h d2) h_empty = h_empty /\ length (d_h d2) = 16%nat)).
  - eapply stG_weaken; [apply (dsl_hclear_X GZ); [exact D1| exact L1| exact Hr1]|].
    intros d2 [[D2 L2] HR]. pose proof (hclear_rel_slots slot d1 d2 HR) as (S1 & S2 & S3).
    split; [split; assumption|]. split; [| split; [exact S1| rewrite S3; exact Hlen1]].
    pose proof (mf_pc _ _ _ F1). pose proof (mf_fe _ _ _ F1).
    destruct HR as [[_ ->]|[_ [[E _]|[E _ T]]]]; [apply mf_refl; [unfold GZCLOSE_TICKS_S; lia| destruct F1; lia]| |].
    + rewrite E. destruct d1; constructor; cbn in *; try reflexivity; try lia; unfold GZCLOSE_TICKS_S; try lia; exists []; reflexivity.
    + rewrite E. destruct d1; constructor; cbn in *; try reflexivity; try lia; unfold GZCLOSE_TICKS_S in *; try lia; exists []; reflexivity.
  - intros [] d2 ([D2 L2] & F2 & HE & Hlen2).
    eapply bind_G; [apply modify_G; reflexivity|].
    eapply resG_stGv; [apply ret_G|].
    split; [| split; [exact Hslot| cbn [d_h sd_h]; rewrite nthN_nth, set_nthN_set_nth; destruct d2; cbn [DState.d_h DState.sd_h] in *; apply nth_set_nth_same; rewrite Hlen2; cbv [DSL_HANDLES Lz] in Hslot; lia]].
    split; [| split].
    + apply dinv_set_h; [exact D2| rewrite length_set_nthN; exact Hlen2| | |].
      * rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D2))| cbn; lia].
      * rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D2)| cbn; intros; lia].
      * rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D2)|]. unfold hbytes_ok. cbn [h_p]. intros bs' [E|E]; injection E as Eo; rewrite Eo in Hlib; cbn in Hlib; discriminate Hlib.
    + unfold libinvZ. apply (LIX_file OI_D nb d2 slot); [exact L2| rewrite Hlen2; cbv [DSL_HANDLES Lz] in Hslot; lia| | rewrite HE; cbn [h_p obj_blks]; rewrite app_nil_r; exact HP|].
      * intros o' E _. cbn [h_p] in E. injection E as <-. exact HOI.
      * cbn [h_p]. eapply Nat.le_trans; [apply nbigE_le_lenX; exact (proj2 (di_ids _ D2))| exact H5].
    + assert (F3 : mf 0 d2 (sd_h d2 (set_nthN slot (d_h d2) {| h_kind := kind; h_p := Some o; h_n := n |}))).
      { pose proof (mf_pc _ _ _ F2). pose proof (mf_fe _ _ _ F2). pose proof (mf_pc _ _ _ F1). pose proof (mf_fe _ _ _ F1).
        destruct d2; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity. }
      replace (k + GZCLOSE_TICKS_S) with (k + GZCLOSE_TICKS_S + 0) by lia.
      eapply mf_trans; [eapply mf_trans; [exact F1| exact F2| exact Hk| unfold GZCLOSE_TICKS_S; lia]| exact F3| unfold GZCLOSE_TICKS_S; lia| lia].
Qed.

 
 
 
 
Fixpoint za_ids (es : list zev) : list N := match es with [] => [] | ZA b _ :: es' => b :: za_ids es' | _ :: es' => za_ids es' end.
 
Fixpoint chrono (i : nat) (t : Z) (es : list zev) : Prop :=
  match es with
  | [] => True
  | ZA b r :: es' => b = Z.to_N (ticks i t) /\ 1 <= r <= LIBREQ_MAX /\ chrono (S i) t es'
  | _ :: _ => False
  end.



Definition run_lemmaN (n : Z) {A} (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A)
           (Rf : A -> Prop) (Rs : Z -> A -> list zev -> Prop) : Prop :=
  forall t sc cf, exists a g', m (hooksD req garb) (mkG t sc cf []) = Prog.MRet (a, g')
    /\ zg_sched32 g' = sc /\ zg_cfg g' = cf
    /\ ( (logT n (mkG t sc cf []) g' /\ Rf a)
       \/ (chrono 0 t (rev (zg_log g')) /\ Z.of_nat (length (zg_log g')) <= n /\ zg_tick g' = ticks (length (zg_log g')) t
           /\ Rs t a (rev (zg_log g'))) ).

Lemma chrono_nZA : forall es i t, chrono i t es -> nZA es = length es.
Proof. induction es as [|[b r| tk| b] es IH]; cbn; intros i t H; try tauto. f_equal. apply (IH (S i) t). tauto. Qed.
Lemma chrono_req : forall es i t, chrono i t es -> Forall req_okT es.
Proof. induction es as [|[b r| tk| b] es IH]; cbn; intros i t H; try tauto; constructor; [cbn; tauto| eapply IH; apply H]. Qed.
Lemma chrono_ids : forall es i t, chrono i t es -> 0 <= t -> t + Z.of_nat i + Z.of_nat (length es) < 2^32 ->
  Forall (fun b => t + Z.of_nat i <= Z.of_N b < t + Z.of_nat i + Z.of_nat (length es)) (za_ids es) /\ List.NoDup (za_ids es).
Proof.
  induction es as [|[b r| tk| b] es IH]; cbn [chrono za_ids length]; intros i t H Ht Hn; try tauto.
  - split; constructor.
  - destruct H as (-> & _ & H). destruct (IH (S i) t H Ht ltac:(lia)) as [F D].
    rewrite ticks_eq by lia. split.
    + constructor; [lia|]. eapply Forall_impl; [| exact F]. cbv beta. intros x Hx. lia.
    + constructor; [| exact D]. intros Hin. pose proof (proj1 (Forall_forall _ _) F _ Hin) as Hx. cbv beta in Hx. lia.
Qed.

 
Lemma rapply_chrono : forall es i t ps (bs : list (N * (bptr * Z))), chrono i t es -> length ps = nZA es ->
  exists nbk, rapply es ps bs = nbk ++ bs /\ map fst nbk = rev (za_ids es) /\ Forall (fun b => 1 <= snd (snd b) <= LIBREQ_MAX) nbk.
Proof.
  induction es as [|[b r| tk| b] es IH]; cbn; intros i t ps bs H Hlen.
  - exists []. repeat split; try reflexivity. constructor.
  - destruct ps as [|p ps]; [discriminate Hlen|]. destruct H as (Hb & Hr & H).
    destruct (IH (S i) t ps ((b, (p, r)) :: bs) H ltac:(cbn in Hlen; lia)) as (nbk & E & M & S).
    exists (nbk ++ [(b, (p, r))]). split; [rewrite E, <- app_assoc; reflexivity|].
    split; [rewrite map_app, M; reflexivity|]. apply Forall_app. split; [exact S| constructor; [cbn; exact Hr| constructor]].
  - destruct H.
  - destruct H.
Qed.

Lemma ids_ok_app : forall nbk (bs : list (N * (bptr * Z))) t t',
  ids_ok bs t -> Forall (fun b => t <= Z.of_N b < t') (map fst nbk) -> List.NoDup (map fst nbk) -> t <= t' -> ids_ok (nbk ++ bs) t'.
Proof.
  intros nbk bs t t' [F D] Fn Dn Ht. split.
  - rewrite Forall_app. split; [| eapply Forall_impl; [| exact F]; cbv beta; intros; lia].
    apply Forall_forall. intros x Hx. pose proof (proj1 (Forall_forall _ _) Fn (fst x) (in_map fst _ _ Hx)). cbv beta in *. lia.
  - rewrite map_app. apply List.NoDup_app; [exact Dn| exact D|].
    intros x Hx Hx'. pose proof (proj1 (Forall_forall _ _) Fn x Hx) as A. pose proof (proj1 (Forall_forall _ _) F) as B.
    apply in_map_iff in Hx' as (y & <- & Hy). specialize (B y Hy). cbv beta in *. lia.
Qed.

Theorem zliftD_new : forall {A B} (m : zhooks zghost -> SM zghost A) (g : A -> MDP B) X k n (d0 d1 : DS)
                            (req garb : Z -> Z -> Z) (Rf : A -> Prop) (Rs : Z -> A -> list zev -> Prop) (Q : B -> DS -> assn PState),
  MP k d0 d1 -> 0 <= k -> 0 <= n -> k + n <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
  run_lemmaN n req garb m Rf Rs ->
  (forall a d2, Rf a -> MP (k + n) d0 d2 -> dspecP (atG X d2) (g a) Q) ->
  (forall a d2 es, Rs (d_alloc_n d1) a es -> MPX (za_ids es) (k + n) d0 d2 -> dspecP (atG X d2) (g a) Q) ->
  dspecP (atG X d1) (bindD (ZHooksD.zliftD raw_malloc raw_free req garb m) g) Q.
Proof.
  intros A B m g X k n d0 d1 req garb Rf Rs Q (D1 & L1 & F1) Hk Hn Hkn Hroom RUN Hf Hs.
  destruct (RUN (d_alloc_n d1) (d_sched32 d1) (d_cfg d1)) as (a & g' & Hrun & Hsc & Hcf & CASES).
  pose proof (vw_alloc_n _ (di_wf _ D1)) as Ha1. pose proof (mf_alloc_n _ _ _ F1) as Hf1.
  destruct CASES as [[LT HRf]|(CH & Hlen & Htk & HRs)].
  -  
    pose proof (logT_tick n _ _ LT ltac:(cbn; lia) ltac:(cbn; lia)) as Htick. cbn [zg_tick] in Htick.
    eapply dspecP_bind; [apply (zliftD_G X d1 req garb m a g' Hrun); apply req_okT_P_all; exact (lt_req _ _ _ LT)|].
    intros a'. apply dspecP_pointwise. intros d s mo (-> & (ps & Hlenp & ->) & HG).
    rewrite (zapply_balanced _ ps _ d1 (lt_bal _ _ _ LT)) in HG |- * by (rewrite Hlenp; apply Nat.le_refl).
    eapply dspecP_pre; [apply Hf; [exact HRf|]| intros d' s' mo' (-> & -> & ->); split; [reflexivity| exact HG]].
    split; [apply dinv_sd_alloc_n; [exact D1| lia| lia]|].
    split; [destruct L1 as (P & O & S & BG); split; [destruct d1; exact P| split; [destruct d1; exact O| split; [destruct d1; exact S| destruct d1; exact BG]]]|].
    destruct F1; destruct d1; constructor; cbn in *; try assumption; try lia.
  -  
    pose proof (chrono_nZA _ _ _ CH) as HnZA. rewrite nZA_rev, length_rev in HnZA.
    assert (Htick : zg_tick g' = d_alloc_n d1 + Z.of_nat (length (zg_log g'))).
    { rewrite Htk, ticks_eq; [lia| lia| unfold ARM_TICKS_MAX in *; lia]. }
    eapply dspecP_bind; [apply (zliftD_G X d1 req garb m a g' Hrun); apply req_okT_P_all; rewrite <- (rev_involutive (zg_log g')); apply Forall_rev; eapply chrono_req; exact CH|].
    intros a'. apply dspecP_pointwise. intros d s mo (-> & (ps & Hlenp & ->) & HG).
    destruct (rapply_chrono (rev (zg_log g')) 0 (d_alloc_n d1) ps (d_blocks d1) CH ltac:(rewrite Hlenp, nZA_rev; reflexivity)) as (nbk & E & M & S).
    unfold zapply in HG |- *. rewrite E in HG |- *.
    destruct (chrono_ids (rev (zg_log g')) 0 (d_alloc_n d1) CH ltac:(lia) ltac:(rewrite length_rev; cbn; unfold ARM_TICKS_MAX in *; lia)) as [Fi Di].
    rewrite length_rev in Fi. cbn [Z.of_nat] in Fi. rewrite Z.add_0_r in Fi.
    eapply dspecP_pre; [apply (Hs a (sd_alloc_n (sd_blocks d1 (nbk ++ d_blocks d1)) (zg_tick g')) (rev (zg_log g')) HRs)| intros d' s' mo' (-> & -> & ->); split; [reflexivity| exact HG]].
     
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
