(** * GzD.GRef — moving submission 5's PState refinements to port-small's GSt (              , 2026-10-20).

    [GRef cg cp]: every refinement of [cp] from [gs_p s] is one of [cg] from [s], the post's state being
    [set_p p s] (the ghost kept).  It relates [lift c] to [c], the same state-blind code at both states
    ([msys], [mret], [munr], [mloop], a [mget] whose value is unused), and is closed under [mbind].  So the
    driver's state-blind parts on GSt (read_all, the diagnostics, the frees) take submission 5's PState proofs
    unchanged: [GRef_implM]. *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import MState Exec ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Stdio Driver Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section GRef.
Context {CE__ : Ceiling}.
Variable segs : list Segment.

Definition GRef {A} (cg : M GSt A) (cp : M PState A) : Prop :=
  forall s (Q : A -> GSt -> machine_state -> Prop) ms,
    implM segs cp (gs_p s) (fun a p ms' => Q a (set_p p s) ms') ms -> implM segs cg s Q ms.

(** The use: a PState refinement of [cp] from [gs_p s] is a GSt one of [cg] from [s]. *)
Lemma GRef_implM : forall {A} (cg : M GSt A) (cp : M PState A) s (P : A -> PState -> machine_state -> Prop) ms,
  GRef cg cp -> implM segs cp (gs_p s) P ms ->
  implM segs cg s (fun a g ms' => P a (gs_p g) ms' /\ gs_fds g = gs_fds s /\ gs_fs g = gs_fs s) ms.
Proof.
  intros A cg cp s P ms G H. apply G. eapply implM_mono; [exact H|]. intros a p ms' HP. cbn. auto.
Qed.

Lemma impl_bind_inv : forall {R S} (t : itree node R) (f : R -> itree node S) Q ms,
  impl segs (at_node segs) (@ITree.bind node R S t f) Q ms ->
  impl segs (at_node segs) t (fun r ms' => impl segs (at_node segs) (f r) Q ms') ms.
Proof.
  induction t as [r|n k IH|k IH]; intros f Q ms H; cbn in *.
  - apply evt_done. exact H.
  - eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. apply IH. apply Hk.
  - destruct H as [bs H]. exists bs. apply IH. exact H.
Qed.

Lemma GRef_ret : forall {A} (a : A), GRef (mret a) (mret a).
Proof. intros A a [p f fs] Q ms H. exact H. Qed.

Lemma GRef_unr : forall {A}, GRef (munr (A := A)) munr.
Proof. intros A s Q ms _. apply implM_unr. Qed.

Lemma GRef_lift : forall {A} (c : M PState A), GRef (lift c) c.
Proof. intros A c s Q ms H. apply implM_lift. exact H. Qed.

Lemma GRef_sys : forall {A} n (dec : resp -> option A), GRef (msys n dec) (msys n dec).
Proof.
  intros A n dec [p f fs] Q ms H. unfold implM, msys, enode in *. cbn in H |- *.
  eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. specialize (Hk rsp).
  destruct (dec rsp); exact Hk.
Qed.

Lemma GRef_bind : forall {A B} (cg : M GSt A) (cp : M PState A) (kg : A -> M GSt B) (kp : A -> M PState B),
  GRef cg cp -> (forall a, GRef (kg a) (kp a)) -> GRef (mbind cg kg) (mbind cp kp).
Proof.
  intros A B cg cp kg kp HC HK s Q ms H.
  apply (implM_bind segs cg kg s (fun a s1 ms1 => implM segs (kg a) s1 Q ms1)); [| intros a s1 ms1 X; exact X].
  apply HC. unfold implM, mbind, ebind in H. apply impl_bind_inv in H.
  unfold implM. eapply impl_mono; [exact H|]. intros [|[a p]] ms1 H1; [exact I|].
  apply HK. exact H1.
Qed.

Lemma GRef_get_const : forall {A} (kg : M GSt A) (kp : M PState A),
  GRef kg kp -> GRef (mbind mget (fun _ => kg)) (mbind mget (fun _ => kp)).
Proof. intros A kg kp HK s Q ms H. exact (HK s Q ms H). Qed.

Lemma GRef_loop : forall {X R} n (bg : X -> M GSt (X + R)) (bp : X -> M PState (X + R)),
  (forall x, GRef (bg x) (bp x)) -> forall x, GRef (mloop n bg x) (mloop n bp x).
Proof.
  induction n as [|n IH]; intros bg bp HB x; cbn [mloop].
  - apply GRef_unr.
  - apply GRef_bind; [apply HB|]. intros [x'|r]; [apply IH; exact HB| apply GRef_ret].
Qed.

Ltac gref_step :=
  lazymatch goal with
  | |- GRef (mbind mget (fun _ => _)) (mbind mget (fun _ => _)) => apply GRef_get_const
  | |- GRef (mbind _ _) (mbind _ _) => apply GRef_bind; [| intros ?; cbv beta]
  | |- GRef (mret _) (mret _) => apply GRef_ret
  | |- GRef munr munr => apply GRef_unr
  | |- GRef (msys _ _) (msys _ _) => apply GRef_sys
  | |- GRef (lift _) _ => apply GRef_lift
  | |- GRef (mloop _ _ _) (mloop _ _ _) => apply GRef_loop; intros ?; cbv beta zeta
  | |- GRef (match ?x with _ => _ end) _ => destruct x
  end.

(** The state-blind stdio and driver code. *)
Lemma GRef_writev : forall fd buf s, GRef (stdio_writev fd buf s) (stdio_writev fd buf s).
Proof. intros. unfold stdio_writev, wv_body. cbv zeta. repeat gref_step. Qed.

Lemma GRef_stderr_pieces : forall ps buf, GRef (stderr_pieces buf ps) (stderr_pieces buf ps).
Proof.
  induction ps as [|p ps IH]; intros buf; cbn [stderr_pieces]; [apply GRef_ret|].
  lazymatch goal with |- GRef (if ?b then _ else _) _ => destruct b end;
    [apply GRef_bind; [apply GRef_writev| intros _; apply IH]| apply IH].
Qed.

Lemma GRef_diag : forall d, GRef (s_diag d) (s_diag d).
Proof.
  intros d. destruct d; cbn [s_diag]; unfold stderr_fprintf, stderr_fwrite;
    first [ apply GRef_bind; [apply GRef_stderr_pieces| intros ?; apply GRef_writev]
          | lazymatch goal with |- GRef (if ?b then _ else _) _ => destruct b end;
            [apply GRef_writev| apply GRef_ret] ].
Qed.

Lemma GRef_io_diag : forall d, GRef (io_diag io_g d) (io_diag io d).
Proof. intros d. exact (GRef_diag d). Qed.

Lemma GRef_read_all : forall rstage path,
  GRef (read_all io_g drv_malloc_g drv_free_g rstage path) (read_all io raw_malloc raw_free rstage path).
Proof.
  intros rstage path. unfold read_all, read_loop_body, drv_malloc_g, drv_free_g. cbv zeta.
  repeat first [ apply GRef_io_diag | gref_step ].
Qed.

End GRef.
