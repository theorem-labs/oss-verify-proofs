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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZLiftKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsFacts12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import OIdef. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmChainP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmPendP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmChainL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmPendL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export ZArmsD ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).
#[local] Abbreviation MP := (ArmKitP.MP libinvZ).
#[local] Abbreviation MPL := (ArmKitL.MPL libinvZ).

(* ===================================================================== *)
(* [comment removed for export] *)
(* ===================================================================== *)
(** the dinv / frame halves of any [hstore] of a library payload *)
Lemma hstore_dinv : forall (d : DS) i kind (o' : zobj) n',
  dinv d -> lib_payload (Some o') = true -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  dinv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
Proof.
  intros d i kind o' n' D Hl Hk Hn'. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
  apply dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hl].
Qed.
Lemma hstore_mf0 : forall k (d0 d : DS) hs, mf k d0 d -> mf 0 d (sd_h d hs).
Proof.
  intros k d0 d hs F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma hstore_mfL0 : forall k (d0 d : DS) hs, mfL k d0 d -> mfL 0 d (sd_h d hs).
Proof.
  intros k d0 d hs F. pose proof (mfL_pc _ _ _ F). pose proof (mfL_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

Theorem hstore_growX : forall X nb k (d0 d : DS) (i : N) kind (o o' : zobj) n n',
  MPX nb k d0 d -> 0 <= k -> (i < 16)%N ->
  h_p (nthN i (d_h d) h_empty) = Some o -> h_kind (nthN i (d_h d) h_empty) = kind -> h_n (nthN i (d_h d) h_empty) = n ->
  Permutation (obj_blks (Some o')) (nb ++ obj_blks (Some o)) -> lib_payload (Some o') = true -> OI_D o' -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  dspecP (atG X d) (hstore (ptr:=bptr) i kind o' n') (stG X (MP k d0)).
Proof.
  intros X nb k d0 d i kind o o' n n' (D & L & F) Hk Hi Ho Hkd Hn HP Hl HOI Hkind Hn'. unfold hstore.
  pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
  eapply resG_stG; [apply modify_G; reflexivity|].
  split; [apply hstore_dinv; assumption| split].
  - unfold libinvZ. apply (LIX_file OI_D nb d i); [exact L| rewrite Hlen; lia| intros o2 E _; cbn [h_p] in E; injection E as <-; exact HOI|].
    cbn [h_p]. rewrite Ho. symmetry. exact HP.
  - replace k with (k + 0) by lia. eapply mf_trans; [exact F| exact (hstore_mf0 _ _ _ _ F)| exact Hk| lia].
Qed.

Theorem hstore_growXL : forall (X : list (bptr * Z)) nb k (d0 d : DS) (i : N) kind (o o' : zobj) n n',
  MPXL nb k d0 d -> 0 <= k -> (i < 16)%N ->
  h_p (nthN i (d_h d) h_empty) = Some o -> h_kind (nthN i (d_h d) h_empty) = kind -> h_n (nthN i (d_h d) h_empty) = n ->
  Permutation (obj_blks (Some o')) (nb ++ obj_blks (Some o)) -> lib_payload (Some o') = true -> OI_D o' -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  dspecL (atQ X d) (hstore (ptr:=bptr) i kind o' n') (stQ X (MPL k d0)).
Proof.
  intros X nb k d0 d i kind o o' n n' (D & L & F) Hk Hi Ho Hkd Hn HP Hl HOI Hkind Hn'. unfold hstore.
  pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
  eapply resQ_stQ; [apply modify_Q; rewrite !held_blocks || idtac; destruct d; reflexivity|].
  split; [apply hstore_dinv; assumption| split].
  - unfold libinvZ. apply (LIX_file OI_D nb d i); [exact L| rewrite Hlen; lia| intros o2 E _; cbn [h_p] in E; injection E as <-; exact HOI|].
    cbn [h_p]. rewrite Ho. symmetry. exact HP.
  - replace k with (k + 0) by lia. eapply mfL_trans; [exact F| exact (hstore_mfL0 _ _ _ _ F)| exact Hk| lia].
Qed.

(* ===================================================================== *)
(** ** SHRINK: the library invariant with OWED ids, a frees-only entry point, the settling re-file *)
(* ===================================================================== *)
Definition libinvW (F : list N) (d : DS) : Prop :=
  Permutation (F ++ map fst (d_blocks d)) (slots_blks (d_h d))
  /\ Forall (fun e => forall o, h_p e = Some o -> lib_payload (Some o) = true -> OI_D o) (d_h d)
  /\ Forall (fun b => 1 <= snd (snd b) <= LIBREQ_MAX) (d_blocks d).
Definition MPW (F : list N) (k : Z) (d0 d : DS) : Prop := dinv d /\ libinvW F d /\ mf k d0 d.
Definition MPWL (F : list N) (k : Z) (d0 d : DS) : Prop := dinv d /\ libinvW F d /\ mfL k d0 d.

(** slot [i]'s named ids are part of the table's name list *)
Lemma slots_blks_nth_split : forall h i, (N.to_nat i < length h)%nat ->
  Permutation (slots_blks h) (obj_blks (h_p (nthN i h h_empty)) ++ slots_blks (set_nthN i h h_empty)).
Proof.
  intros h i Hi. pose proof (slots_blks_set_nthN h i h_empty Hi) as P. cbn [h_p obj_blks] in P. rewrite app_nil_r in P.
  etransitivity; [symmetry; exact P| apply Permutation_app_comm].
Qed.

(** settling: the new payload names the owed ids no more *)
Lemma LIW_file : forall F (d : DS) i (e' : handle zobj),
  libinvW F d -> (N.to_nat i < length (d_h d))%nat ->
  (forall o', h_p e' = Some o' -> lib_payload (Some o') = true -> OI_D o') ->
  Permutation (obj_blks (h_p (nthN i (d_h d) h_empty))) (F ++ obj_blks (h_p e')) ->
  libinvZ (sd_h d (set_nthN i (d_h d) e')).
Proof.
  intros F d i e' (P & O & S) Hi HOI HP. unfold libinvZ, libinvD.
  destruct d; cbn [DState.d_h DState.d_blocks DState.sd_h] in *. split; [| split; [| exact S]].
  - pose proof (slots_blks_set_nthN d_h i e' Hi) as HQ.
    (* slots(set i e') ++ old == slots h ++ new == (F ++ bs) ++ new;  old == F ++ new  =>  slots(set i e') == bs *)
    apply Permutation_app_inv_r with (l := obj_blks (h_p (nthN i d_h h_empty))).
    etransitivity; [| symmetry; exact HQ].
    etransitivity; [apply Permutation_app_head; exact HP|].
    etransitivity; [apply Permutation_app_swap_app|]. rewrite app_assoc. apply Permutation_app_tail. exact P.
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact O| exact HOI].
Qed.

(** a FREES-ONLY run lemma: no tick, the log is [map ZF F] (newest first), [RF] relates the answer to the freed ids *)
Definition run_lemmaF {A} (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) (RF : A -> list N -> Prop) : Prop :=
  forall t sc cf, exists a g' F, m (hooksD req garb) (mkG t sc cf []) = Prog.MRet (a, g')
    /\ zg_sched32 g' = sc /\ zg_cfg g' = cf /\ zg_tick g' = t /\ zg_log g' = map ZF F /\ RF a F.

Lemma frees_req_okP (F : list N) : Forall req_okP (map ZF F).
Proof. apply Forall_map. apply Forall_forall. intros; exact I. Qed.

(** the replay of slot [i]'s frees from the standing invariant: the table owes them afterwards *)
Lemma libinvW_of_frees : forall (d : DS) i o F rest ps,
  dinv d -> libinvZ d -> h_p (nthN i (d_h d) h_empty) = Some o -> (N.to_nat i < 16)%nat ->
  Permutation (obj_blks (Some o)) (F ++ rest) ->
  libinvW F (sd_blocks d (rapply (map ZF (rev F)) ps (d_blocks d))).
Proof.
  intros d i o F rest ps D (P & O & S) Ho Hi HF. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
  pose proof (slots_blks_nth_split (d_h d) i ltac:(rewrite Hlen; exact Hi)) as SP. rewrite Ho in SP. cbn [h_p] in SP |- *.
  assert (PB : Permutation (map fst (d_blocks d)) (rev F ++ (rest ++ slots_blks (set_nthN i (d_h d) h_empty)))).
  { etransitivity; [exact P|]. etransitivity; [exact SP|]. rewrite app_assoc. apply Permutation_app_tail.
    etransitivity; [exact HF|]. apply Permutation_app_tail. apply Permutation_rev. }
  pose proof (rapply_frees_perm (rev F) ps (d_blocks d) _ PB) as PR.
  split; [| split; [destruct d; exact O| destruct d; cbn [DState.d_blocks DState.sd_blocks]; apply incl_Forall with (l1 := d_blocks); [apply rapply_frees_incl; apply frees_onlyZ_map| exact S]]].
  destruct d; cbn [DState.d_blocks DState.sd_blocks DState.d_h] in *.
  etransitivity; [| symmetry; exact SP]. etransitivity; [apply Permutation_app_head; exact PR|].
  rewrite app_assoc. apply Permutation_app_tail. symmetry. exact HF.
Qed.

Theorem zliftD_freeW : forall {A B} (m : zhooks zghost -> SM zghost A) (g : A -> MDP B) X k (d0 d1 : DS)
                              (req garb : Z -> Z -> Z) (RF : A -> list N -> Prop) i o (Q : B -> DS -> assn PState),
  MP k d0 d1 -> h_p (nthN i (d_h d1) h_empty) = Some o -> (i < 16)%N ->
  run_lemmaF req garb m RF ->
  (forall a F, RF a F -> exists rest, Permutation (obj_blks (Some o)) (F ++ rest)) ->
  (forall a F d2, RF a F -> MPW F k d0 d2 -> d_h d2 = d_h d1 -> d_t d2 = d_t d1 -> dspecP (atG X d2) (g a) Q) ->
  dspecP (atG X d1) (bindD (ZHooksD.zliftD raw_malloc raw_free req garb m) g) Q.
Proof.
  intros A B m g X k d0 d1 req garb RF i o Q (D1 & L1 & F1) Ho Hi RUN HRF Hg.
  destruct (RUN (d_alloc_n d1) (d_sched32 d1) (d_cfg d1)) as (a & g' & F & Hrun & Hsc & Hcf & Htk & Hlog & HR).
  eapply dspecP_bind; [apply (zliftD_G X d1 req garb m a g' Hrun); rewrite Hlog; apply frees_req_okP|].
  intros a'. apply dspecP_pointwise. intros d s mo (-> & (ps & Hlenp & ->) & HG).
  destruct (HRF a F HR) as [rest HP].
  eapply dspecP_pre; [apply (Hg a F)| intros d' s' mo' (-> & -> & ->); split; [reflexivity| exact HG]];
    [exact HR| | unfold zapply; destruct d1; reflexivity| unfold zapply; destruct d1; reflexivity].
  unfold zapply. rewrite Htk, Hlog, <- map_rev.
  assert (EA : forall bs, sd_alloc_n (sd_blocks d1 bs) (d_alloc_n d1) = sd_blocks d1 bs) by (intros bs; destruct d1; reflexivity). rewrite EA.
  split; [| split].
  - pose proof (dinv_zapply (map ZF (rev F)) ps d1 (frees_onlyZ_map _) D1) as D2. unfold zapply in D2. rewrite EA in D2. exact D2.
  - eapply (libinvW_of_frees d1 i o F rest ps D1 L1 Ho ltac:(lia) HP).
  - destruct F1; destruct d1; constructor; cbn in *; try assumption; try lia.
Qed.

Theorem hstore_shrinkW : forall X F k (d0 d : DS) (i : N) kind (o o' : zobj) n n',
  MPW F k d0 d -> 0 <= k -> (i < 16)%N ->
  h_p (nthN i (d_h d) h_empty) = Some o -> h_kind (nthN i (d_h d) h_empty) = kind -> h_n (nthN i (d_h d) h_empty) = n ->
  Permutation (obj_blks (Some o)) (F ++ obj_blks (Some o')) -> lib_payload (Some o') = true -> OI_D o' -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  dspecP (atG X d) (hstore (ptr:=bptr) i kind o' n') (stG X (MP k d0)).
Proof.
  intros X F k d0 d i kind o o' n n' (D & L & Fr) Hk Hi Ho Hkd Hn HP Hl HOI Hkind Hn'. unfold hstore.
  pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
  eapply resG_stG; [apply modify_G; reflexivity|].
  split; [apply hstore_dinv; assumption| split].
  - apply (LIW_file F d i); [exact L| rewrite Hlen; lia| intros o2 E _; cbn [h_p] in E; injection E as <-; exact HOI|].
    cbn [h_p]. rewrite Ho. exact HP.
  - replace k with (k + 0) by lia. eapply mf_trans; [exact Fr| exact (hstore_mf0 _ _ _ _ Fr)| exact Hk| lia].
Qed.

(** L twins of the shrink pass *)
Theorem zliftD_freeWL : forall {A B} (m : zhooks zghost -> SM zghost A) (g : A -> MDP B) (X : list (bptr * Z)) k (d0 d1 : DS)
                              (req garb : Z -> Z -> Z) (RF : A -> list N -> Prop) i o (Q : B -> DS -> assn PState),
  MPL k d0 d1 -> h_p (nthN i (d_h d1) h_empty) = Some o -> (i < 16)%N ->
  run_lemmaF req garb m RF ->
  (forall a F, RF a F -> exists rest, Permutation (obj_blks (Some o)) (F ++ rest)) ->
  (forall a F d2, RF a F -> MPWL F k d0 d2 -> d_h d2 = d_h d1 -> d_t d2 = d_t d1 -> dspecL (atQ X d2) (g a) Q) ->
  dspecL (atQ X d1) (bindD (ZHooksD.zliftD raw_malloc raw_free req garb m) g) Q.
Proof.
  intros A B m g X k d0 d1 req garb RF i o Q (D1 & L1 & F1) Ho Hi RUN HRF Hg.
  destruct (RUN (d_alloc_n d1) (d_sched32 d1) (d_cfg d1)) as (a & g' & F & Hrun & Hsc & Hcf & Htk & Hlog & HR).
  eapply dspecL_bind; [apply (zliftD_frees_L X d1 req garb m a g' Hrun); rewrite Hlog; apply frees_onlyZ_map|].
  intros a'. apply dspecL_pointwise. intros d s mo (-> & -> & HQ).
  destruct (HRF a F HR) as [rest HP].
  eapply dspecL_pre; [apply (Hg a F)| intros d' s' mo' (-> & -> & ->); split; [reflexivity| exact HQ]];
    [exact HR| | unfold zapply; destruct d1; reflexivity| unfold zapply; destruct d1; reflexivity].
  unfold zapply. rewrite Htk, Hlog, <- map_rev.
  assert (EA : forall bs, sd_alloc_n (sd_blocks d1 bs) (d_alloc_n d1) = sd_blocks d1 bs) by (intros bs; destruct d1; reflexivity). rewrite EA.
  split; [| split].
  - pose proof (dinv_zapply (map ZF (rev F)) [] d1 (frees_onlyZ_map _) D1) as D2. unfold zapply in D2. rewrite EA in D2. exact D2.
  - eapply (libinvW_of_frees d1 i o F rest [] D1 L1 Ho ltac:(lia) HP).
  - destruct F1; destruct d1; constructor; cbn in *; try assumption; try lia.
Qed.

Theorem hstore_shrinkWL : forall (X : list (bptr * Z)) F k (d0 d : DS) (i : N) kind (o o' : zobj) n n',
  MPWL F k d0 d -> 0 <= k -> (i < 16)%N ->
  h_p (nthN i (d_h d) h_empty) = Some o -> h_kind (nthN i (d_h d) h_empty) = kind -> h_n (nthN i (d_h d) h_empty) = n ->
  Permutation (obj_blks (Some o)) (F ++ obj_blks (Some o')) -> lib_payload (Some o') = true -> OI_D o' -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  dspecL (atQ X d) (hstore (ptr:=bptr) i kind o' n') (stQ X (MPL k d0)).
Proof.
  intros X F k d0 d i kind o o' n n' (D & L & Fr) Hk Hi Ho Hkd Hn HP Hl HOI Hkind Hn'. unfold hstore.
  pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
  eapply resQ_stQ; [apply modify_Q; rewrite !held_blocks || idtac; destruct d; reflexivity|].
  split; [apply hstore_dinv; assumption| split].
  - apply (LIW_file F d i); [exact L| rewrite Hlen; lia| intros o2 E _; cbn [h_p] in E; injection E as <-; exact HOI|].
    cbn [h_p]. rewrite Ho. exact HP.
  - replace k with (k + 0) by lia. eapply mfL_trans; [exact Fr| exact (hstore_mfL0 _ _ _ _ Fr)| exact Hk| lia].
Qed.

(* ===================================================================== *)
(** ** The unbalanced atom WITH the table/statics kept (ArmPendP.zliftD_new / ArmPendL.zliftD_newL + [d_h], [d_t] unchanged: the
    GROW arms re-file an EXISTING slot afterwards) *)
(* ===================================================================== *)
Theorem zliftD_newK : forall {A B} (m : zhooks zghost -> SM zghost A) (g : A -> MDP B) X k n (d0 d1 : DS)
                            (req garb : Z -> Z -> Z) (Rf : A -> Prop) (Rs : Z -> A -> list zev -> Prop) (Q : B -> DS -> assn PState),
  MP k d0 d1 -> 0 <= k -> 0 <= n -> k + n <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
  run_lemmaN n req garb m Rf Rs ->
  (forall a d2, Rf a -> MP (k + n) d0 d2 -> d_h d2 = d_h d1 -> d_t d2 = d_t d1 -> dspecP (atG X d2) (g a) Q) ->
  (forall a d2 es, Rs (d_alloc_n d1) a es -> MPX (za_ids es) (k + n) d0 d2 -> d_h d2 = d_h d1 -> d_t d2 = d_t d1 -> dspecP (atG X d2) (g a) Q) ->
  dspecP (atG X d1) (bindD (ZHooksD.zliftD raw_malloc raw_free req garb m) g) Q.
Proof.
  intros A B m g X k n d0 d1 req garb Rf Rs Q (D1 & L1 & F1) Hk Hn Hkn Hroom RUN Hf Hs.
  destruct (RUN (d_alloc_n d1) (d_sched32 d1) (d_cfg d1)) as (a & g' & Hrun & Hsc & Hcf & CASES).
  pose proof (vw_alloc_n _ (di_wf _ D1)) as Ha1. pose proof (mf_alloc_n _ _ _ F1) as Hf1.
  destruct CASES as [[LT HRf]|(CH & Hlen & Htk & HRs)].
  - (* failure: balanced — as ZLiftKit.zliftD_mf *)
    pose proof (logT_tick n _ _ LT ltac:(cbn; lia) ltac:(cbn; lia)) as Htick. cbn [zg_tick] in Htick.
    eapply dspecP_bind; [apply (zliftD_G X d1 req garb m a g' Hrun); apply req_okT_P_all; exact (lt_req _ _ _ LT)|].
    intros a'. apply dspecP_pointwise. intros d s mo (-> & (ps & Hlenp & ->) & HG).
    rewrite (zapply_balanced _ ps _ d1 (lt_bal _ _ _ LT)) in HG |- * by (rewrite Hlenp; apply Nat.le_refl).
    eapply dspecP_pre; [eapply Hf; [exact HRf| | |]| intros d' s' mo' (-> & -> & ->); split; [reflexivity| exact HG]]. 2-3: (destruct d1; reflexivity).
    split; [apply dinv_sd_alloc_n; [exact D1| lia| lia]|].
    split; [destruct L1 as (P & O & S); split; [destruct d1; exact P| split; [destruct d1; exact O| destruct d1; exact S]]|].
    destruct F1; destruct d1; constructor; cbn in *; try assumption; try lia.
  - (* success: the grants stay *)
    pose proof (chrono_nZA _ _ _ CH) as HnZA. rewrite nZA_rev, length_rev in HnZA.
    assert (Htick : zg_tick g' = d_alloc_n d1 + Z.of_nat (length (zg_log g'))).
    { rewrite Htk, ticks_eq; [lia| lia| unfold ARM_TICKS_MAX in *; lia]. }
    eapply dspecP_bind; [apply (zliftD_G X d1 req garb m a g' Hrun); apply req_okT_P_all; rewrite <- (rev_involutive (zg_log g')); apply Forall_rev; eapply chrono_req; exact CH|].
    intros a'. apply dspecP_pointwise. intros d s mo (-> & (ps & Hlenp & ->) & HG).
    destruct (rapply_chrono (rev (zg_log g')) 0 (d_alloc_n d1) ps (d_blocks d1) CH ltac:(rewrite Hlenp, nZA_rev; reflexivity)) as (nbk & E & M & S).
    unfold zapply in HG |- *. rewrite E in HG |- *.
    destruct (chrono_ids (rev (zg_log g')) 0 (d_alloc_n d1) CH ltac:(lia) ltac:(rewrite length_rev; cbn; unfold ARM_TICKS_MAX in *; lia)) as [Fi Di].
    rewrite length_rev in Fi. cbn [Z.of_nat] in Fi. rewrite Z.add_0_r in Fi.
    eapply dspecP_pre; [eapply (Hs a (sd_alloc_n (sd_blocks d1 (nbk ++ d_blocks d1)) (zg_tick g')) (rev (zg_log g')) HRs); [| destruct d1; reflexivity| destruct d1; reflexivity]| intros d' s' mo' (-> & -> & ->); split; [reflexivity| exact HG]].
    split; [| split].
    + (* dinv: the new ids are the fresh ticks *)
      destruct D1 as [W LV AR H00 HBY HID]. destruct W. constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
      apply (ids_ok_app nbk (d_blocks d1) (d_alloc_n d1)); [exact HID| rewrite M; apply Forall_rev; eapply Forall_impl; [| exact Fi]; cbv beta; intros; lia| rewrite M; apply List.NoDup_rev; exact Di| lia].
    + (* the invariant with the new ids pending *)
      destruct L1 as (P & O & Sz). split; [| split; [destruct d1; exact O| destruct d1; cbn in *; apply Forall_app; split; [exact S| exact Sz]]].
      destruct d1; cbn in *. rewrite map_app, M. etransitivity; [apply Permutation_app; [symmetry; apply Permutation_rev| exact P]| apply Permutation_refl].
    + destruct F1; destruct d1; constructor; cbn in *; try assumption; try lia.
Qed.

Theorem zliftD_newKL : forall {A B} (m : zhooks zghost -> SM zghost A) (g : A -> MDP B) X k n (d0 d1 : DS)
                            (req garb : Z -> Z -> Z) (Rf : A -> Prop) (Rs : Z -> A -> list zev -> Prop) (Q : B -> DS -> assn PState),
  MPL k d0 d1 -> 0 <= k -> 0 <= n <= 7 -> k + n <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
  run_lemmaN n req garb m Rf Rs ->
  (forall a d2, Rf a -> MPL (k + n) d0 d2 -> d_h d2 = d_h d1 -> d_t d2 = d_t d1 -> dspecL (atQ X d2) (g a) Q) ->
  (forall a d2 es, Rs (d_alloc_n d1) a es -> MPXL (za_ids es) (k + n) d0 d2 -> d_h d2 = d_h d1 -> d_t d2 = d_t d1 -> dspecL (atQ X d2) (g a) Q) ->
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
    eapply dspecL_pre; [eapply Hf; [exact HRf| | |]| intros d' s' mo' (-> & -> & ->); split; [reflexivity| exact HG]]. 2-3: (destruct d1; reflexivity).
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
    eapply dspecL_pre; [eapply (Hs a (sd_alloc_n (sd_blocks d1 (nbk ++ d_blocks d1)) (zg_tick g')) (rev (zg_log g')) HRs); [| destruct d1; reflexivity| destruct d1; reflexivity]| intros d' s' mo' (-> & -> & ->); split; [reflexivity| exact HG]].
    split; [| split].
    + (* dinv: the new ids are the fresh ticks *)
      destruct D1 as [W LV AR H00 HBY HID]. destruct W. constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
      apply (ids_ok_app nbk (d_blocks d1) (d_alloc_n d1)); [exact HID| rewrite M; apply Forall_rev; eapply Forall_impl; [| exact Fi]; cbv beta; intros; lia| rewrite M; apply List.NoDup_rev; exact Di| lia].
    + (* the invariant with the new ids pending *)
      destruct L1 as (P & O & Sz). split; [| split; [destruct d1; exact O| destruct d1; cbn in *; apply Forall_app; split; [exact S| exact Sz]]].
      destruct d1; cbn in *. rewrite map_app, M. etransitivity; [apply Permutation_app; [symmetry; apply Permutation_rev| exact P]| apply Permutation_refl].
    + destruct F1; destruct d1; constructor; cbn in *; try assumption; try lia.
Qed.
