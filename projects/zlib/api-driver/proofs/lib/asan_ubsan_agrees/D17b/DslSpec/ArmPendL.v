(* [comment removed for export]









 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZLiftKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import OIdef. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmChainP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmChainL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmPendP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export ZArmsD ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).
#[local] Abbreviation MPL := (ArmKitL.MPL libinvZ).
#[local] Abbreviation KILLP := (z_killD zkillD_defP zkillD_infP).

(* ===================================================================== *)
(** ** The pending invariant at the instance, live-byte frame *)
(* ===================================================================== *)
Definition MPXL (nb : list N) (k : Z) (d0 d : DS) : Prop := dinv d /\ libinvXZ nb d /\ mfL k d0 d.
Lemma MPXL_nil : forall k d0 d, MPXL [] k d0 d <-> MPL k d0 d.
Proof. intros k d0 d. unfold MPXL, ArmKitL.MPL. rewrite libinvXZ_nil. tauto. Qed.
Lemma MPXL_perm : forall nb nb' k d0 d, MPXL nb k d0 d -> Permutation nb nb' -> MPXL nb' k d0 d.
Proof. intros nb nb' k d0 d (D & L & F) HP. split; [exact D|]. split; [eapply LIX_perm; [exact L| exact HP]| exact F]. Qed.
Lemma MPXL_mono : forall nb k k' d0 d, MPXL nb k d0 d -> k <= k' -> MPXL nb k' d0 d.
Proof. intros nb k k' d0 d (D & L & F) Hk. split; [exact D|]. split; [exact L| eapply mfL_mono; [exact F| exact Hk]]. Qed.


(* ===================================================================== *)
(** ** note / tget / tput under pending *)
(* ===================================================================== *)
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
  dspecL (atQ X d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_note ps_so set_so_ps Lz line) (stQ X (MPXL nb (k + 1) d0)).
Proof.
  intros X nb k d0 d line M Hk Hob. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_note. eapply resQ_stQ; [apply dsl_vnote_v_L; apply Lz_line_ok|]. apply note_factsXL; assumption.
Qed.

Lemma tget_XL : forall (X : list (bptr * Z)) nb k (d0 d : DS), MPXL nb k d0 d ->
  dspecL (atQ X d) (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget PState bptr zt zobj) (stQv X (fun t d' => t = d_t d /\ MPXL nb k d0 d')).
Proof. intros X nb k d0 d M. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget. eapply resQ_stQv; [apply pure_Q; reflexivity|]. cbn [fst snd]. split; [reflexivity| exact M]. Qed.

Lemma tput_XL : forall (X : list (bptr * Z)) nb k (d0 d : DS) t, MPXL nb k d0 d -> dspecL (atQ X d) (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tput PState bptr zt zobj t) (stQ X (MPXL nb k d0)).
Proof.
  intros X nb k d0 d t (D & L & F). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tput. eapply resQ_stQ; [apply modify_Q; destruct d; reflexivity|].
  split; [| split].
  - destruct D as [W LV A H00 HBY HID]. destruct W. constructor; [constructor| | | | |]; cbn in *; assumption.
  - eapply LIX_vm; [exact L| destruct d; reflexivity| destruct d; reflexivity].
  - destruct F; destruct d; constructor; cbn in *; try assumption.
Qed.

(* ===================================================================== *)
(** ** dsl_hclear under pending: the destructors keep [libinvXZ nb] (LIBKX) *)
(* ===================================================================== *)
Lemma z_killD_XL : forall (X : list (bptr * Z)) nb (d0 : DS) slot e, dinv d0 -> libinvXZ nb d0 -> nthN slot (d_h d0) h_empty = e -> dinv (hclr slot d0) ->
  dspecL (atQ X (hclr slot d0)) (KILLP (h_kind e) (h_p e) (h_n e))
         (stQ X (fun d' => (dinv d' /\ libinvXZ nb d') /\ kill_frame (hclr slot d0) d')).
Proof.
  intros X nb d0 slot e Hd Hl He Hdc. unfold z_killD.
  assert (KF0 : kill_frame (hclr slot d0) (hclr slot d0)) by (split; [destruct d0; reflexivity| apply incl_refl]).
  assert (NL : lib_payload (h_p e) = false -> libinvXZ nb (hclr slot d0)) by (intros Hp; apply LIX_clear; [exact Hl| rewrite He; exact Hp]).
  destruct (h_p e) as [[bs|bs|z ds|z st]|] eqn:Ep.
  - eapply resQ_stQ; [apply ret_Q|]. split; [split; [exact Hdc| apply NL; reflexivity]| exact KF0].
  - eapply resQ_stQ; [apply ret_Q|]. split; [split; [exact Hdc| apply NL; reflexivity]| exact KF0].
  - eapply dspecL_post; [apply at_mspecL|].
    + intros HC. replace (QD X (hclr slot d0)) with (QD X d0) by (destruct d0; reflexivity).
      apply (AK_live_def_ok (libinvXZ nb) (LIBKXZ_def nb)); [exact Hd| exact Hl| exact HC| rewrite He; exact Ep].
    + intros [] d s mo ((HG & H1 & H2 & H3) & HC); cbn in *. split; [split; [split; assumption| exact H3]| split; [exact HG| exact HC]].
  - eapply dspecL_post; [apply at_mspecL|].
    + intros HC. replace (QD X (hclr slot d0)) with (QD X d0) by (destruct d0; reflexivity).
      apply (AK_live_inf_ok (libinvXZ nb) (LIBKXZ_inf nb)); [exact Hd| exact Hl| exact HC| rewrite He; exact Ep].
    + intros [] d s mo ((HG & H1 & H2 & H3) & HC); cbn in *. split; [split; [split; assumption| exact H3]| split; [exact HG| exact HC]].
  - eapply resQ_stQ; [apply ret_Q|]. split; [split; [exact Hdc| apply NL; reflexivity]| exact KF0].
Qed.

Lemma dsl_hclear_XL : forall (X : list (bptr * Z)) nb (d0 : DS) slot, dinv d0 -> libinvXZ nb d0 ->
  dspecL (atQ X d0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hclear KILLP slot) (stQ X (fun d' => (dinv d' /\ libinvXZ nb d') /\ hclear_rel slot d0 d')).
Proof.
  intros X nb d0 slot Hd Hl. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hclear.
  eapply bind_Q; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.handle_at; apply pure_Q; reflexivity|]. cbn [fst snd].
  destruct (Z.eqb_spec (h_kind (nthN slot (d_h d0) h_empty)) 0) as [E|NE].
  - eapply resQ_stQ; [apply ret_Q|]. split; [split; [exact Hd| exact Hl]| left; split; [| reflexivity]].
    rewrite nthN_nth in *. destruct (Nat.ltb_spec (N.to_nat slot) (length (d_h d0))) as [Hlt|Hge].
    + apply (proj1 (Forall_forall _ _) (di_h0 _ Hd)); [| exact E]. apply nth_In. exact Hlt.
    + apply nth_overflow. lia.
  - eapply bind_Q; [apply modify_Q; reflexivity|]. fold (hclr slot d0).
    eapply stQ_weaken; [eapply z_killD_XL; [exact Hd| exact Hl| reflexivity| apply dinv_clear_slot; exact Hd]|].
    intros d [H1 H2]. split; [exact H1| right; auto].
Qed.

(* ===================================================================== *)
(** ** dsl_hput of a LIBRARY payload naming the pending ids: back to the boundary invariant *)
(* ===================================================================== *)
(** a program byte / the slot choice: VM reads under pending *)
Lemma dsl_u8_XL : forall (X : list (bptr * Z)) nb k (d0 d : DS), MPXL nb k d0 d -> dspecL (atQ X d) (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u8 PState bptr zt zobj) (stQ X (MPXL nb k d0)).
Proof.
  intros X nb k d0 d (D & L & F). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u8. eapply resQ_stQ; [apply pure_Q; cbn [fst snd]; destruct (d_fe d <=? d_pc d); reflexivity|].
  cbn [fst snd]. destruct (Z.leb_spec (d_fe d) (d_pc d)) as [Hge|Hlt]; cbn [fst snd].
  - split; [exact D| split; [exact L| exact F]].
  - split; [| split].
    + destruct D as [W LV A H00 HBY HID]. destruct W. constructor; [constructor| | | | |]; cbn in *; try assumption; lia.
    + eapply LIX_vm; [exact L| destruct d; reflexivity| destruct d; reflexivity].
    + pose proof (mfL_pc _ _ _ F). pose proof (mfL_fe _ _ _ F). destruct F; destruct d; constructor; cbn in *; try assumption; lia.
Qed.
Lemma dsl_choice_XL : forall (X : list (bptr * Z)) nb k (d0 d : DS) m, MPXL nb k d0 d -> m <> 0%N ->
  dspecL (atQ X d) (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice PState bptr zt zobj m) (stQv X (fun v d' => (v < m)%N /\ MPXL nb k d0 d')).
Proof.
  intros X nb k d0 d m M Hm. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice.
  eapply (bind_stQ _ _ X _ (MPXL nb k d0)); [apply dsl_u8_XL; exact M|]. intros b d1 M1.
  eapply resQ_stQv; [apply ret_Q|]. split; [| exact M1]. destruct (N.eqb_spec m 0) as [E|_]; [congruence| apply N.mod_upper_bound; exact Hm].
Qed.

Lemma hput_fileXL : forall (X : list (bptr * Z)) nb k (d0 d : DS) kind (o : zobj) n,
  MPXL nb k d0 d -> 0 <= k ->
  lib_payload (Some o) = true -> OI_D o -> Permutation nb (obj_blks (Some o)) -> 1 <= kind <= 64 -> 0 <= n < 2^64 ->
  dspecL (atQ X d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput Lz KILLP kind (Some o) n)
         (stQv X (fun slot d' => MPL k d0 d' /\ (slot < 16)%N /\ nthN slot (d_h d') h_empty = {| h_kind := kind; h_p := Some o; h_n := n |})).
Proof.
  intros X nb k d0 d kind o n M Hk Hlib HOI HP Hkind Hn. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput.
  eapply bind_stQv; [apply (dsl_choice_XL X nb k d0 d _ M); cbv; discriminate|]. intros slot d1 [Hslot M1]. destruct M1 as (D1 & L1 & F1).
  pose proof (vw_h_len _ (di_wf _ D1)) as Hlen1.
  eapply (bind_stQ _ _ X _ (fun d2 => (dinv d2 /\ libinvXZ nb d2) /\ mfL 0 d1 d2 /\ nthN slot (d_h d2) h_empty = h_empty /\ length (d_h d2) = 16%nat)).
  - eapply stQ_weaken; [apply dsl_hclear_XL; [exact D1| exact L1]|].
    intros d2 [[D2 L2] HR]. pose proof (hclear_rel_slots slot d1 d2 HR) as (S1 & S2 & S3).
    split; [split; assumption|]. split; [| split; [exact S1| rewrite S3; exact Hlen1]].
    destruct HR as [[_ ->]|[_ [E _]]]; [apply mfL_refl; [lia| destruct F1; lia]|].
    rewrite E. pose proof (mfL_pc _ _ _ F1). pose proof (mfL_fe _ _ _ F1). destruct d1; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
  - intros [] d2 ([D2 L2] & F2 & HE & Hlen2).
    eapply bind_Q; [apply modify_Q; reflexivity|].
    eapply resQ_stQv; [apply ret_Q|].
    split; [| split; [exact Hslot| cbn [d_h sd_h]; rewrite nthN_nth, set_nthN_set_nth; destruct d2; cbn [DState.d_h DState.sd_h] in *; apply nth_set_nth_same; rewrite Hlen2; cbv [DSL_HANDLES Lz] in Hslot; lia]].
    split; [| split].
    + apply dinv_set_h; [exact D2| rewrite length_set_nthN; exact Hlen2| | |].
      * rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D2))| cbn; lia].
      * rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D2)| cbn; intros; lia].
      * rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D2)|]. unfold hbytes_ok. cbn [h_p]. intros bs' [E|E]; injection E as Eo; rewrite Eo in Hlib; cbn in Hlib; discriminate Hlib.
    + unfold libinvZ. apply (LIX_file OI_D nb d2 slot); [exact L2| rewrite Hlen2; cbv [DSL_HANDLES Lz] in Hslot; lia| | rewrite HE; cbn [h_p obj_blks]; rewrite app_nil_r; exact HP].
      intros o' E _. cbn [h_p] in E. injection E as <-. exact HOI.
    + assert (F3 : mfL 0 d2 (sd_h d2 (set_nthN slot (d_h d2) {| h_kind := kind; h_p := Some o; h_n := n |}))).
      { pose proof (mfL_pc _ _ _ F2). pose proof (mfL_fe _ _ _ F2). pose proof (mfL_pc _ _ _ F1). pose proof (mfL_fe _ _ _ F1).
        destruct d2; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity. }
      replace k with (k + 0 + 0) by lia. eapply mfL_trans; [eapply mfL_trans; [exact F1| exact F2| exact Hk| lia]| exact F3| lia| lia].
Qed.

(* ===================================================================== *)
(** ** THE UNBALANCED ATOM: an allocating zmodel entry point whose grants may stay *)
(* ===================================================================== *)
(** the ids of a log's grants, oldest first *)
(** What an allocating entry point's RUN LEMMA states (schedule-parametric, from an empty log): it answers [MRet] with the schedule
    word / config untouched, and EITHER the log is balanced within [n] ticks and [Rf] holds of the result (every failure path: the
    entry point's own cleanup), OR the log is a chronological run of at most [n] grants, the tick advanced by their number, and [Rs]
    holds of the start tick, the result and that log (the success: the result names exactly those ids). *)

(** replaying a chronological log: the grants join the table, newest first *)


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
  - (* failure: balanced — as ZLiftKit.zliftD_mf *)
    pose proof (logT_tick n _ _ LT ltac:(cbn; lia) ltac:(cbn; lia)) as Htick. cbn [zg_tick] in Htick.
    eapply dspecL_bind.
    { apply (zliftD_L X d1 req garb m a g' Hrun); [exact (lt_req _ _ _ LT)| exact D1|].
      apply lib_transient_start; [exact (LI_facts_ok OI_D _ D1 L1)| pose proof (lt_nza _ _ _ LT); lia]. }
    intros a'. apply dspecL_pointwise. intros d s mo (-> & (ps & Hlenp & ->) & HG).
    rewrite (zapply_balanced _ ps _ d1 (lt_bal _ _ _ LT)) in HG |- * by (rewrite Hlenp; apply Nat.le_refl).
    eapply dspecL_pre; [apply Hf; [exact HRf|]| intros d' s' mo' (-> & -> & ->); split; [reflexivity| exact HG]].
    split; [apply dinv_sd_alloc_n; [exact D1| lia| lia]|].
    split; [destruct L1 as (P & O & S); split; [destruct d1; exact P| split; [destruct d1; exact O| destruct d1; exact S]]|].
    destruct F1; destruct d1; constructor; cbn in *; try assumption; try lia.
  - (* success: the grants stay *)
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
    split; [| split].
    + (* dinv: the new ids are the fresh ticks *)
      destruct D1 as [W LV AR H00 HBY HID]. destruct W. constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
      apply (ids_ok_app nbk (d_blocks d1) (d_alloc_n d1)); [exact HID| rewrite M; apply Forall_rev; eapply Forall_impl; [| exact Fi]; cbv beta; intros; lia| rewrite M; apply List.NoDup_rev; exact Di| lia].
    + (* the invariant with the new ids pending *)
      destruct L1 as (P & O & Sz). split; [| split; [destruct d1; exact O| destruct d1; cbn in *; apply Forall_app; split; [exact S| exact Sz]]].
      destruct d1; cbn in *. rewrite map_app, M. etransitivity; [apply Permutation_app; [symmetry; apply Permutation_rev| exact P]| apply Permutation_refl].
    + destruct F1; destruct d1; constructor; cbn in *; try assumption; try lia.
Qed.
