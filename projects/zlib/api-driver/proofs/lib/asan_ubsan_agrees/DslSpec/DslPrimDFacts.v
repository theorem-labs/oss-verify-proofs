(* [comment removed for export]




 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KLink KEv KEvP ModelInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts DslLogic.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DslPrimD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** pruned raw_free (the pool's KEvP lost it at assembly; from KEv.raw_free_spec, as KEvP.raw_malloc_specP) *)
Lemma raw_free_specP : forall X G p, frame_ok G -> mspecP (OWN (p :: X) G) (raw_free p) (fun _ => OWN X G).
Proof. intros X G p HG. apply mspec_mspecP. apply raw_free_spec. exact HG. Qed.

Lemma GI_cons_perm : forall p X Y s mo, Permutation X Y -> GI (p :: X) s mo -> GI (p :: Y) s mo.
Proof. intros p X Y s mo HP HG. eapply GI_perm; [| exact HG]. apply perm_skip. exact HP. Qed.

Section Inst.
  Context {T H : Type}.
  #[local] Abbreviation DS := (dstate bptr T H).
  #[local] Abbreviation MDP := (DslMonad.MD PState bptr T H).
  Implicit Types (d : DS).

  (** the (block name, REQUEST size) pairs the VM (arena: 16+n each) and the library (by schedule tick) hold; their names *)
  Definition held d : list (bptr * Z) := d_arena d ++ map snd (d_blocks d).
  Definition dheld d : list bptr := map fst (held d).
  Lemma dheld_app : forall d, dheld d = map fst (d_arena d) ++ map (fun b => fst (snd b)) (d_blocks d).
  Proof. intros d. unfold dheld, held. rewrite map_app, map_map. reflexivity. Qed.

  Definition atG (X : list bptr) (d0 : DS) : dassn PState bptr T H := fun d s mo => d = d0 /\ GI (dheld d0 ++ X) s mo.
  Definition resG {A} (X : list bptr) (a1 : A) (d1 : DS) : A -> dassn PState bptr T H :=
    fun a d s mo => a = a1 /\ d = d1 /\ GI (dheld d1 ++ X) s mo.

  (** composing pointwise triples *)
  Lemma bind_G : forall {A B} (m : MDP A) (f : A -> MDP B) X (P : dassn PState bptr T H) (a1 : A) (d1 : DS) (Q : B -> dassn PState bptr T H),
    dspecP P m (resG X a1 d1) -> dspecP (atG X d1) (f a1) Q -> dspecP P (bindD m f) Q.
  Proof.
    intros A B m f X P a1 d1 Q Hm Hf. eapply dspecP_bind; [exact Hm|].
    intros a d. apply mspecP_pointwise. intros s mo (-> & -> & HG).
    eapply mspecP_pre; [exact (Hf d1)|]. intros s' mo' (-> & ->). split; [reflexivity| exact HG].
  Qed.

  Lemma conseq_G : forall {A} (m : MDP A) X (d0 : DS) (a1 a2 : A) (d1 d2 : DS),
    dspecP (atG X d0) m (resG X a1 d1) -> a1 = a2 -> d1 = d2 -> dspecP (atG X d0) m (resG X a2 d2).
  Proof. intros A m X d0 a1 a2 d1 d2 Hm -> ->. exact Hm. Qed.

  (** when the caller's extra names are a permutation away *)
  Lemma atG_perm : forall {A} (m : MDP A) X Y (d0 : DS) (Q : A -> dassn PState bptr T H),
    Permutation X Y -> dspecP (atG X d0) m Q -> dspecP (atG Y d0) m Q.
  Proof.
    intros A m X Y d0 Q HP Hm. eapply dspecP_pre; [exact Hm|]. intros d s mo [-> HG]. split; [reflexivity|].
    eapply GI_perm; [| exact HG]. apply Permutation_app_head. apply Permutation_sym. exact HP.
  Qed.

  (* ----------------------------------------------------------------- *)
  (** *** pure steps *)
  (* ----------------------------------------------------------------- *)
  Lemma pure_G : forall {A} (f : DS -> A * DS) X (d0 : DS),
    dheld (snd (f d0)) = dheld d0 -> dspecP (atG X d0) (pureD f) (resG X (fst (f d0)) (snd (f d0))).
  Proof.
    intros A f X d0 Hh. apply dspecP_pure. intros d s mo [-> HG]. split; [reflexivity|]. split; [reflexivity|]. rewrite Hh. exact HG.
  Qed.

  Lemma modify_G : forall (f : DS -> DS) X (d0 : DS),
    dheld (f d0) = dheld d0 -> dspecP (atG X d0) (modify f) (resG X tt (f d0)).
  Proof. intros f X d0 Hh. unfold modify. apply dspecP_modify. intros d s mo [-> HG]. split; [reflexivity|]. split; [reflexivity|]. rewrite Hh. exact HG. Qed.

  (** a modify whose ownership is ALREADY stated for the new D-state (after a malloc/free changed the held list) *)
  Lemma modify_G' : forall (f : DS -> DS) X (d0 : DS),
    dspecP (fun d s mo => d = d0 /\ GI (dheld (f d0) ++ X) s mo) (modify f) (resG X tt (f d0)).
  Proof. intros f X d0. unfold modify. apply dspecP_modify. intros d s mo [-> HG]. split; [reflexivity|]. split; [reflexivity| exact HG]. Qed.

  Lemma ret_G : forall {A} (a : A) X (d0 : DS), dspecP (atG X d0) (ret a) (resG X a d0).
  Proof. intros A a X d0. unfold ret. apply dspecP_ret. intros d s mo [-> HG]. split; [reflexivity|]. split; [reflexivity| exact HG]. Qed.

  Lemma retD_G : forall {A} (a : A) X (d0 : DS), dspecP (atG X d0) (retD a) (resG X a d0).
  Proof. intros A a X d0. apply dspecP_ret. intros d s mo [-> HG]. split; [reflexivity|]. split; [reflexivity| exact HG]. Qed.

  Lemma getD_G : forall X (d0 : DS), dspecP (atG X d0) getD (resG X d0 d0).
  Proof. intros X d0 d. unfold getD. apply mspecP_ret. intros s mo [-> HG]. cbn. split; [reflexivity|]. split; [reflexivity| exact HG]. Qed.

  (* the cursor readers, the filler, the schedule, the handle readers are [pureD]s used through [pure_G] after [unfold] *)

  (* ----------------------------------------------------------------- *)
  (** *** output *)
  (* ----------------------------------------------------------------- *)
  Lemma emitD_G : forall X (d0 : DS) bs, zlength bs <= PIECE_MAX ->
    dspecP (atG X d0) (emitD ps_so set_so_ps bs) (resG X tt d0).
  Proof.
    intros X d0 bs Hbs. unfold emitD, atG, resG.
    eapply dspecP_post; [apply dspecP_liftP_pt; apply mspec_mspecP; apply stdout_fwritex_GI; exact Hbs|].
    intros [] d s mo [-> HG]. auto.
  Qed.

  Lemma zlength_note_clip : forall L line, zlength (note_clip L line) <= Z.of_N (N.pred (DSL_LINE_MAX L)).
  Proof. intros L line. unfold note_clip, zlength. pose proof (length_ltakeN_le (N.pred (DSL_LINE_MAX L)) line). lia. Qed.

  (** the D-state after [dsl_vnote_v L fold line] (what the machine's out_bytes/digest/out_written cells become) *)
  Definition vnote_upd (L : dsl_limits) (fold : bool) (line : list Z) d : DS :=
    let l := note_clip L line in
    let n := zlength l in
    let d1 := sd_digest (sd_out_bytes d (d_out_bytes d + n)) (if fold then fnv_fold (d_digest d) l else d_digest d) in
    if d_terse d then d1
    else if Z.of_N (DSL_OUT_MAX L) <? d_out_written d + n then d1
    else sd_out (sd_out_written d1 (d_out_written d + n)) (l :: d_out d).
  (** whether the line reaches fwrite *)
  Definition vnote_emits (L : dsl_limits) (line : list Z) d : bool :=
    negb (d_terse d) && negb (Z.of_N (DSL_OUT_MAX L) <? d_out_written d + zlength (note_clip L line)).

  Lemma dsl_vnote_v_G : forall L X (d0 : DS) fold line, Z.of_N (N.pred (DSL_LINE_MAX L)) <= PIECE_MAX ->
    dspecP (atG X d0) (dsl_vnote_v ps_so set_so_ps L fold line) (resG X tt (vnote_upd L fold line d0)).
  Proof.
    intros L X d0 fold line HL. unfold dsl_vnote_v.
    eapply bind_G; [apply getD_G|].
    eapply bind_G; [apply modify_G; reflexivity|].
    unfold vnote_upd. destruct (d_terse d0) eqn:Et.
    - apply ret_G.
    - destruct (Z.of_N (DSL_OUT_MAX L) <? d_out_written d0 + zlength (note_clip L line)) eqn:Ec.
      + apply ret_G.
      + eapply bind_G; [apply modify_G; reflexivity|]. cbn [d_out_written d_out d_digest d_out_bytes sd_out_bytes sd_digest].
        eapply conseq_G; [apply emitD_G; pose proof (zlength_note_clip L line); lia| reflexivity|].
        destruct d0; reflexivity.
  Qed.

  (* ----------------------------------------------------------------- *)
  (** *** the arena *)
  (* ----------------------------------------------------------------- *)
  (** the D-state after a GRANTED [dsl_zalloc L n] that returned block [p] *)
  Definition zalloc_push (L : dsl_limits) (n : N) (p : bptr) d : DS :=
    let total := Z.of_N (DSL_ARENA_HDR L + n)%N in
    sd_arena_calls (sd_live (sd_arena d ((p, total) :: d_arena d)) (d_live d + total)) (N.succ (d_arena_calls d)).
  (** whether the caps grant the request *)
  Definition zalloc_ok (L : dsl_limits) (n : N) d : bool :=
    negb (DSL_BUF_MAX L <? n)%N && negb (DSL_LIVE_MAX L <? Z.to_N (d_live d) + (DSL_ARENA_HDR L + n))%N.

  Lemma dsl_zalloc_G : forall L X (d0 : DS) n, (DSL_ARENA_HDR L + DSL_BUF_MAX L < 4294967296)%N ->
    dspecP (atG X d0) (dsl_zalloc raw_malloc L n)
           (fun b d s mo => (b = false /\ zalloc_ok L n d0 = false /\ d = d0 /\ GI (dheld d0 ++ X) s mo)
                         \/ (b = true /\ zalloc_ok L n d0 = true /\ exists p, d = zalloc_push L n p d0 /\ GI (dheld (zalloc_push L n p d0) ++ X) s mo)).
  Proof.
    intros L X d0 n HL. unfold dsl_zalloc, zalloc_ok.
    eapply bind_G; [apply getD_G|].
    destruct (DSL_BUF_MAX L <? n)%N eqn:E1; [| assert (n <= DSL_BUF_MAX L)%N by (apply N.ltb_ge in E1; exact E1)].
    { eapply dspecP_post; [apply ret_G|]. intros b d s mo (-> & -> & HG). left. auto. }
    destruct (DSL_LIVE_MAX L <? Z.to_N (d_live d0) + (DSL_ARENA_HDR L + n))%N eqn:E2.
    { eapply dspecP_post; [apply ret_G|]. intros b d s mo (-> & -> & HG). left. auto. }
    eapply dspecP_bind.
    { eapply dspecP_liftP_pt. apply (raw_malloc_specP (dheld d0 ++ X) Gso); [apply frame_ok_Gso| lia|].
      unfold size_overflows. apply Z.leb_gt. lia. }
    intros [p|].
    - eapply dspecP_pre.
      + eapply bind_G; [apply (modify_G' _ X d0)|].
        eapply dspecP_post; [apply ret_G|]. intros b d s mo (-> & -> & HG). right. split; [reflexivity|]. split; [reflexivity|].
        exists p. split; [reflexivity| exact HG].
      + intros d s mo [-> [HG _]]. split; [reflexivity|]. exact HG.
    - eapply dspecP_pre; [apply dspecP_false|]. intros d s mo [_ []].
  Qed.

End Inst.
