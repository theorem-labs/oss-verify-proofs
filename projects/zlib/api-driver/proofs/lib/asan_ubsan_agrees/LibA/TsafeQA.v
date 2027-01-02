(*           (side-2         ,           item 1; DEV r0           , twin only): ITreeAU2.tsafeA with a POST, so the
   safety of a model program composes by bind. [tsafeQ RNG A t mo Q] is tsafeA with
   (i)  a post [Q] on every normal end (the end's value, footprint, allowed set and kernel model), and
   (ii) the allowed set's per-node step [astep] as a parameter: ITreeAU2's [alw_le] today ([tsafeQ_tsafeA]), or a
        DONTNEED-aware step if the library takes note mok-step0's item 4.
   The accounting [acct] is a parameter too (ITreeAU2.acct_ok NMAX at the instance). *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2.
Import Exc.

Section TsafeQ.
Variable node : Type.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable nsafe : node -> Model -> Prop.
Variable fstep : node -> resp -> footprint -> footprint -> Prop.
Variable astep : node -> resp -> alw -> alw -> Prop.
Variable acct : footprint -> alw -> Model -> Prop.

Fixpoint tsafeQ {R} (RNG : footprint) (A : alw) (t : itree node R) (mo : Model)
    (Q : R -> footprint -> alw -> Model -> Prop) : Prop :=
  acct RNG A mo /\
  match t with
  | Ret r => Q r RNG A mo
  | Vis n k => nsafe n mo /\
      forall rsp mo' evs, nstep n mo rsp mo' evs ->
        exists RNG' A', fstep n rsp RNG RNG' /\ astep n rsp A A' /\ tsafeQ RNG' A' (k rsp) mo' Q
  end.

Lemma tsafeQ_acct : forall {R} RNG A (t : itree node R) mo Q, tsafeQ RNG A t mo Q -> acct RNG A mo.
Proof. intros R RNG A [r|n k] mo Q H; exact (proj1 H). Qed.

Lemma tsafeQ_ret : forall {R} RNG A (r : R) mo Q, acct RNG A mo -> Q r RNG A mo -> tsafeQ RNG A (Ret r) mo Q.
Proof. intros. split; assumption. Qed.

Lemma tsafeQ_mono : forall {R} (t : itree node R) RNG A mo (Q Q' : R -> footprint -> alw -> Model -> Prop),
  tsafeQ RNG A t mo Q -> (forall r RNG' A' mo', acct RNG' A' mo' -> Q r RNG' A' mo' -> Q' r RNG' A' mo') ->
  tsafeQ RNG A t mo Q'.
Proof.
  intros R t; induction t as [r|n k IH]; intros RNG A mo Q Q' H HQ; cbn in *.
  - destruct H as [Ha Hq]. split; [exact Ha| exact (HQ _ _ _ _ Ha Hq)].
  - destruct H as (Ha & Hs & Hk). split; [exact Ha|]. split; [exact Hs|].
    intros rsp mo' evs Hst. destruct (Hk rsp mo' evs Hst) as (RNG' & A' & HF & HA & HT).
    exists RNG', A'. split; [exact HF|]. split; [exact HA|]. eapply IH; [exact HT| exact HQ].
Qed.

(** bind: the continuation starts from every normal end of [t], with the end's accounting *)
Lemma tsafeQ_bind : forall {X Y} (t : itree node X) (f : X -> itree node Y) RNG A mo Q1 Q,
  tsafeQ RNG A t mo Q1 ->
  (forall x RNG' A' mo', acct RNG' A' mo' -> Q1 x RNG' A' mo' -> tsafeQ RNG' A' (f x) mo' Q) ->
  tsafeQ RNG A (bind node t f) mo Q.
Proof.
  intros X Y t; induction t as [x|n k IH]; intros f RNG A mo Q1 Q H Hf; cbn [bind].
  - destruct H as [Ha Hq]. exact (Hf _ _ _ _ Ha Hq).
  - destruct H as (Ha & Hs & Hk). split; [exact Ha|]. split; [exact Hs|].
    intros rsp mo' evs Hst. destruct (Hk rsp mo' evs Hst) as (RNG' & A' & HF & HA & HT).
    exists RNG', A'. split; [exact HF|]. split; [exact HA|]. eapply IH; [exact HT| exact Hf].
Qed.

(** the exception layer: a post on the Ok ends only (an Unr end is a leaf, J3's business, not this one's) *)
Definition eQ {X} (Q : X -> footprint -> alw -> Model -> Prop) : exc X -> footprint -> alw -> Model -> Prop :=
  fun r RNG A mo => match r with Unr => True | Ok x => Q x RNG A mo end.

Lemma tsafeQ_ret_unr : forall {X} RNG A mo (Q : X -> footprint -> alw -> Model -> Prop),
  acct RNG A mo -> tsafeQ RNG A (Ret Unr) mo (eQ Q).
Proof. intros. split; [assumption| exact I]. Qed.

Lemma tsafeQ_ret_ok : forall {X} RNG A (x : X) mo (Q : X -> footprint -> alw -> Model -> Prop),
  acct RNG A mo -> Q x RNG A mo -> tsafeQ RNG A (Ret (Ok x)) mo (eQ Q).
Proof. intros. split; assumption. Qed.

Lemma tsafeQ_ebind : forall {X Y} (t : itree node (exc X)) (f : X -> itree node (exc Y)) RNG A mo Q1 Q,
  tsafeQ RNG A t mo (eQ Q1) ->
  (forall x RNG' A' mo', acct RNG' A' mo' -> Q1 x RNG' A' mo' -> tsafeQ RNG' A' (f x) mo' (eQ Q)) ->
  tsafeQ RNG A (ebind t f) mo (eQ Q).
Proof.
  intros X Y t f RNG A mo Q1 Q H Hf. unfold ebind. eapply tsafeQ_bind; [exact H|].
  intros [|x] RNG' A' mo' Ha Hq; cbn in Hq.
  - apply tsafeQ_ret_unr. exact Ha.
  - exact (Hf _ _ _ _ Ha Hq).
Qed.

Lemma tsafeQ_epost_mono : forall {X} (t : itree node (exc X)) RNG A mo (Q Q' : X -> footprint -> alw -> Model -> Prop),
  tsafeQ RNG A t mo (eQ Q) -> (forall x RNG' A' mo', acct RNG' A' mo' -> Q x RNG' A' mo' -> Q' x RNG' A' mo') ->
  tsafeQ RNG A t mo (eQ Q').
Proof.
  intros X t RNG A mo Q Q' H HQ. eapply tsafeQ_mono; [exact H|]. intros [|x] RNG' A' mo' Ha Hq; cbn in *; auto.
Qed.

(** one node of the allocator / kernel interface *)
Lemma tsafeQ_enode : forall {X} n (pl : resp -> option X) RNG A mo (Q : X -> footprint -> alw -> Model -> Prop),
  acct RNG A mo -> nsafe n mo ->
  (forall rsp mo' evs, nstep n mo rsp mo' evs ->
     exists RNG' A', fstep n rsp RNG RNG' /\ astep n rsp A A' /\ acct RNG' A' mo' /\
       forall x, pl rsp = Some x -> Q x RNG' A' mo') ->
  tsafeQ RNG A (@enode node X n pl) mo (eQ Q).
Proof.
  intros X n pl RNG A mo Q Ha Hs Hk. cbn. split; [exact Ha|]. split; [exact Hs|].
  intros rsp mo' evs Hst. destruct (Hk rsp mo' evs Hst) as (RNG' & A' & HF & HA & Ha' & HQ).
  exists RNG', A'. split; [exact HF|]. split; [exact HA|].
  destruct (pl rsp) as [x|] eqn:E; cbn.
  - split; [exact Ha'| exact (HQ x eq_refl)].
  - split; [exact Ha'| exact I].
Qed.

End TsafeQ.

(** today's instance: ITreeAU2's step [alw_le] and accounting [acct_ok NMAX] give back ITreeAU2.tsafeA *)
Lemma tsafeQ_tsafeA : forall (node : Type) nstep nsafe fstep (NMAX : nat) {R} RNG A (t : itree node R) mo Q,
  @tsafeQ node nstep nsafe fstep (fun _ _ => alw_le) (acct_ok NMAX) R RNG A t mo Q ->
  @tsafeA node nstep nsafe fstep NMAX R RNG A t mo.
Proof.
  intros node nstep nsafe fstep NMAX R RNG A t; revert RNG A. induction t as [r|n k IH]; intros RNG A mo Q H; cbn in *.
  - destruct H as [Ha _]. split; [exact Ha| exact I].
  - destruct H as (Ha & Hs & Hk). split; [exact Ha|]. split; [exact Hs|].
    intros rsp mo' evs Hst. destruct (Hk rsp mo' evs Hst) as (RNG' & A' & HF & HA & HT).
    exists RNG', A'. split; [exact HF|]. split; [exact HA|]. exact (IH rsp RNG' A' mo' Q HT).
Qed.
