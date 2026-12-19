(** * MgT.TdW —         (minigzip S3's TD facts, 2026-11-03): the TD record S3 is written against
    (       's [Mg3.MgS3TD.TDI]), at submission 5's model safety, and the TD facts of the callees that write only
    stderr.

    [tdW Inv m P]: for every block list [X] the caller owns, from a state with [Inv] and [GR X] ([GzM.MOwn.own_g X]:
    the allocator owns [X], the ghost is lps's fd table and file system, stdout's buffer is in range; [gwf]: one
    entry per fd, the file system's keys sorted, as lps keeps them), the run of [m] on lps's steps
    ([Spec.MSafe.mspec]: every node safe, every answer lps gives followed, no [Unr] leaf) ends with [P] and [GR X]
    again.  This is gzio's model side's form (GzM), so its file action specs (GzM.MFile) and allocator specs
    (GzM.MOwn) are TD facts here once they keep [gwf].
    - [TDW]: the record; its five rules are [Spec.MSafe]'s ([tdW_sall]: a path's leaf is a leaf, [etwf_all]).
    - [tdW_stderr], [tdW_error], [tdW_perror]: stderr_fprintf / mg_error / mg_perror, which write stderr only
      ([GzM.MStdio.stderr_fprintf_R] / [stderr_fwrite_R]); each piece below 2^62 bytes. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Stdio Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzModelE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MStdio MOwn.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgS3TD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(** A safe run whose every leaf meets [P'] ends, on every path, with [P'] as well. *)
Lemma etwf_all : forall {A St} (t : itree node (exc (A * St))) mo (Q : A * St -> Model -> Prop)
    (P' : A -> St -> Prop),
  etwf t mo Q -> all_ret (okS P') t -> etwf t mo (fun p mo' => Q p mo' /\ P' (fst p) (snd p)).
Proof.
  intros A St t. unfold etwf. induction t as [r|n k IH|k IH]; intros mo Q P' H HA; cbn in H, HA |- *.
  - destruct r as [|[a s]]; [exact H|]. cbn in HA |- *. split; assumption.
  - destruct H as [Hs Hk]. split; [exact Hs|]. intros rsp mo' evs Hst. apply IH; [exact (Hk rsp mo' evs Hst)| exact (HA rsp)].
  - intros bs. apply IH; [exact (H bs)| exact (HA bs)].
Qed.

(** The ghost's shape, as lps keeps its model: one entry per fd, the file system's keys strictly sorted, and the
    three channels bound (the harness never closes them; so open's lowest free fd is 3 or more). *)
Definition chan012 (s : GSt) : Prop :=
  fd_lookup (gs_fds s) (Z_to_bv 64 0) <> None /\ fd_lookup (gs_fds s) (Z_to_bv 64 1) <> None
  /\ fd_lookup (gs_fds s) (Z_to_bv 64 2) <> None.

Definition gwf (s : GSt) : Prop :=
  List.NoDup (map fst (gs_fds s)) /\ Fs.fs_sorted (gs_fs s) = true /\ chan012 s.

Section TdW.
Context {CE__ : Ceiling}.

(** The hidden relation: the caller's blocks owned, the ghost lps's, and the ghost's shape. *)
Definition GR (X : list bptr) : @assn GSt := fun s mo => own_g X s mo /\ gwf s.

Definition tdW {A : Type} (Inv : GSt -> Prop) (m : M GSt A) (P : A -> GSt -> Prop) : Prop :=
  forall X, mspec (fun s mo => Inv s /\ GR X s mo) m (fun a s mo => P a s /\ GR X s mo).

Lemma tdW_ret : forall {A} (Inv : GSt -> Prop) (a : A) (P : A -> GSt -> Prop),
  (forall s, Inv s -> P a s) -> tdW Inv (mret a) P.
Proof. intros A Inv a P H X. apply mspec_ret. intros s mo [HI HO]. split; [exact (H s HI)| exact HO]. Qed.

Lemma tdW_bind : forall {A B} (Inv : GSt -> Prop) (m : M GSt A) (k : A -> M GSt B) (Q : A -> GSt -> Prop)
    (P : B -> GSt -> Prop),
  tdW Inv m Q -> (forall a, tdW (Q a) (k a) P) -> tdW Inv (mbind m k) P.
Proof. intros A B Inv m k Q P Hm Hk X. eapply mspec_bind; [exact (Hm X)|]. intros a. exact (Hk a X). Qed.

Lemma tdW_conseq : forall {A} (Inv Inv' : GSt -> Prop) (m : M GSt A) (P P' : A -> GSt -> Prop),
  (forall s, Inv' s -> Inv s) -> tdW Inv m P -> (forall a s, P a s -> P' a s) -> tdW Inv' m P'.
Proof.
  intros A Inv Inv' m P P' HI Hm HP X. eapply mspec_conseq; [exact (Hm X)| |].
  - intros s mo [H1 H2]. split; [exact (HI s H1)| exact H2].
  - intros a s mo [H1 H2]. split; [exact (HP a s H1)| exact H2].
Qed.

Lemma tdW_ex : forall {A X} (Inv : X -> GSt -> Prop) (m : M GSt A) (P : A -> GSt -> Prop),
  (forall x, tdW (Inv x) m P) -> tdW (fun s => exists x, Inv x s) m P.
Proof. intros A X Inv m P H Y s mo [[x HI] HO]. exact (H x Y s mo (conj HI HO)). Qed.

Lemma tdW_sall : forall {A} (Inv : GSt -> Prop) (m : M GSt A) (P P' : A -> GSt -> Prop),
  tdW Inv m P -> SALL Inv m P' -> tdW Inv m (fun a s => P a s /\ P' a s).
Proof.
  intros A Inv m P P' Hm HS X s mo [HI HO].
  pose proof (etwf_all (m s) mo _ P' (Hm X s mo (conj HI HO)) (HS s HI)) as H.
  eapply etwf_mono; [exact H|]. intros [a s'] mo' [[H1 H2] H3]. cbn in *. split; [split|]; assumption.
Qed.

Definition TDW : TDI := mkTDI (@tdW) (@tdW_ret) (@tdW_bind) (@tdW_conseq) (@tdW_ex) (@tdW_sall).

(** ** TD with the blocks a call takes ([O]) and gives ([O' a]):        's [tdo] (12:15Z), at this instance. *)

Definition tdoW {A : Type} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P : A -> GSt -> Prop) : Prop :=
  forall X, mspec (fun s mo => Inv s /\ GR (O ++ X) s mo) m (fun a s mo => P a s /\ GR (O' a ++ X) s mo).

Lemma tdoW_td : forall {A} (Inv : GSt -> Prop) (m : M GSt A) (P : A -> GSt -> Prop),
  tdoW [] Inv m (fun _ => []) P <-> tdW Inv m P.
Proof. intros A Inv m P. split; intros H X; exact (H X). Qed.

Lemma tdoW_ret : forall {A} (O : list bptr) (Inv : GSt -> Prop) (a : A) (P : A -> GSt -> Prop),
  (forall s, Inv s -> P a s) -> tdoW O Inv (mret a) (fun _ => O) P.
Proof. intros A O Inv a P H X. apply mspec_ret. intros s mo [HI HO]. split; [exact (H s HI)| exact HO]. Qed.

Lemma tdoW_bind : forall {A B} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (k : A -> M GSt B)
    (O1 : A -> list bptr) (Q : A -> GSt -> Prop) (O2 : B -> list bptr) (P : B -> GSt -> Prop),
  tdoW O Inv m O1 Q -> (forall a, tdoW (O1 a) (Q a) (k a) O2 P) -> tdoW O Inv (mbind m k) O2 P.
Proof. intros A B O Inv m k O1 Q O2 P Hm Hk X. eapply mspec_bind; [exact (Hm X)|]. intros a. exact (Hk a X). Qed.

Lemma tdoW_conseq : forall {A} (O : list bptr) (Inv Inv' : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P P' : A -> GSt -> Prop),
  (forall s, Inv' s -> Inv s) -> tdoW O Inv m O' P -> (forall a s, P a s -> P' a s) -> tdoW O Inv' m O' P'.
Proof.
  intros A O Inv Inv' m O' P P' HI Hm HP X. eapply mspec_conseq; [exact (Hm X)| |].
  - intros s mo [H1 H2]. split; [exact (HI s H1)| exact H2].
  - intros a s mo [H1 H2]. split; [exact (HP a s H1)| exact H2].
Qed.

Lemma tdoW_ex : forall {A Y} (O : list bptr) (Inv : Y -> GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P : A -> GSt -> Prop),
  (forall x, tdoW O (Inv x) m O' P) -> tdoW O (fun s => exists x, Inv x s) m O' P.
Proof. intros A Y O Inv m O' P H X s mo [[x HI] HO]. exact (H x X s mo (conj HI HO)). Qed.

Lemma tdoW_sall : forall {A} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P P' : A -> GSt -> Prop),
  tdoW O Inv m O' P -> SALL Inv m P' -> tdoW O Inv m O' (fun a s => P a s /\ P' a s).
Proof.
  intros A O Inv m O' P P' Hm HS X s mo [HI HO].
  pose proof (etwf_all (m s) mo _ P' (Hm X s mo (conj HI HO)) (HS s HI)) as H.
  eapply etwf_mono; [exact H|]. intros [a s'] mo' [[H1 H2] H3]. cbn in *. split; [split|]; assumption.
Qed.

Lemma tdoW_frame : forall {A} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P : A -> GSt -> Prop) (Y : list bptr),
  tdoW O Inv m O' P -> tdoW (O ++ Y) Inv m (fun a => O' a ++ Y) P.
Proof.
  intros A O Inv m O' P Y H X. eapply mspec_conseq; [exact (H (Y ++ X))| |].
  - intros s mo [HI [Ho Hw]]. split; [exact HI| split; [rewrite <- app_assoc in Ho; exact Ho| exact Hw]].
  - intros a s mo [HP [Ho Hw]]. split; [exact HP| split; [rewrite <- app_assoc; exact Ho| exact Hw]].
Qed.

Lemma tdoW_perm : forall {A} (O1 O2 : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O1' O2' : A -> list bptr)
    (P : A -> GSt -> Prop),
  Permutation O1 O2 -> (forall a, Permutation (O1' a) (O2' a)) -> tdoW O1 Inv m O1' P -> tdoW O2 Inv m O2' P.
Proof.
  intros A O1 O2 Inv m O1' O2' P HO HO' H X. eapply mspec_conseq; [exact (H X)| |].
  - intros s mo [HI [Ho Hw]]. split; [exact HI| split; [| exact Hw]].
    eapply own_g_perm; [| exact Ho]. apply Permutation_app_tail. apply Permutation_sym. exact HO.
  - intros a s mo [HP [Ho Hw]]. split; [exact HP| split; [| exact Hw]].
    eapply own_g_perm; [| exact Ho]. apply Permutation_app_tail. exact (HO' a).
Qed.

(** ** The stderr writers *)

Lemma tdW_stderr : forall (ps : list (list Z)) (Inv : GSt -> Prop),
  Forall (fun p => zlength p < 2 ^ 62) ps -> tdW Inv (stderr_fprintf ps) (fun _ _ => True).
Proof.
  intros ps Inv Hps X. eapply mspec_conseq; [apply (stderr_fprintf_R (GR X) ps Hps)| |].
  - intros s mo [_ H]. exact H.
  - intros a s mo H. split; [exact I| exact H].
Qed.

Lemma cstr_zlength : forall l, zlength (cstr l) <= zlength l.
Proof.
  induction l as [|x l IH]; [cbn; lia|]. cbn [cstr]. destruct (x =? 0); unfold zlength in *; cbn [length] in *; lia.
Qed.

Lemma tdW_error : forall (msg : option (list Z)) (Inv : GSt -> Prop),
  (forall l, msg = Some l -> zlength l < 2 ^ 62) -> tdW Inv (mg_error msg) (fun _ _ => True).
Proof.
  intros msg Inv Hm. unfold mg_error. apply tdW_stderr. unfold pieces_error.
  assert (Hl : zlength (match msg with Some s => cstr s | None => NULL_STR end) < 2 ^ 62).
  { destruct msg as [l|]; [pose proof (cstr_zlength l); pose proof (Hm l eq_refl); lia| vm_compute; reflexivity]. }
  repeat constructor; try exact Hl; vm_compute; reflexivity.
Qed.

Lemma tdW_perror : forall (strerror : Z -> list Z) (msg : list Z) (e : Z) (Inv : GSt -> Prop),
  zlength msg < 2 ^ 62 -> zlength (strerror e) < 2 ^ 62 ->
  tdW Inv (mg_perror strerror msg e) (fun _ _ => True).
Proof.
  intros strerror msg e Inv Hm Hs X. unfold mg_perror.
  eapply mspec_conseq with (P := GR X) (Q := fun _ => GR X).
  - eapply mspec_seq.
    { apply mspec_if; intros _; [apply mspec_ret; intros s mo H; exact H|].
      eapply mspec_seq; [apply stderr_fwrite_R; exact Hm|]. intros _.
      eapply mspec_seq; [apply stderr_fwrite_R; vm_compute; reflexivity|]. intros _.
      apply stderr_fwrite_R; vm_compute; reflexivity. }
    intros _. eapply mspec_seq; [apply stderr_fwrite_R; exact Hs|]. intros _.
    apply stderr_fwrite_R; vm_compute; reflexivity.
  - intros s mo [_ H]. exact H.
  - intros a s mo H. split; [exact I| exact H].
Qed.

End TdW.
