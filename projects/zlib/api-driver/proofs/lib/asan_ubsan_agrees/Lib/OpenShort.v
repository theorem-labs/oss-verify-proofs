(** * Lib.OpenShort — openat(AT_FDCWD, name, O_RDONLY) on #2049 for the two names [getname] answers itself
    (         h1,           )

    [Run.valid_argv] admits an argv[1] that is the empty name or a name of [path_max] bytes or more, and a
    driver opens argv[1] at once.  The model answers both before any walk ([Open.openat_body_spec]): a name with
    no NUL within PATH_MAX is -ENAMETOOLONG, the empty name is -ENOENT; [getname_flags]' -ENOMEM stands beside
    each ([Namei.getname_refusals]).  Neither answer changes the model.
    - [oshort E]: the answer [E] or -ENOMEM, the model unchanged.
    - [openat_short_sound] / [openat_short_complete] / [openat_short_modeled]: [oshort] is exactly the model's
      answer set, copy-ins removed, and the model never declines the call.
    - [orel0x]: the hub's read-word open relation on ANY name: [oshort] for the two short names, else
      [RelSpecF.orel] at word 0; [orel0x_plain] / [orel0x_short] / [orel0x_cases] read it. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Syscall.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Open Namei File.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RelSpec RelSpecF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

(** The answer [E], or [getname_flags]' -ENOMEM; the model unchanged. *)
Definition oshort (E : Z) (m : Model) (rsp : SyscallEffect) (m' : Model) : Prop :=
  (rsp = efferr_r E \/ rsp = efferr_r ENOMEM) /\ m' = m.

Section OShort.
  Variables (dirfd pathp flags : word) (i : SyscallInput) (m : Model) (E : Z).
  Hypotheses (Hfl : Z.ldiff (bv_unsigned flags) open_ignored_flags = 0%Z)
    (Hsh : (read_cstr (in_mem i) pathp = CstrTooLong /\ E = ENAMETOOLONG)
           \/ (read_cstr (in_mem i) pathp = CstrOk [] /\ E = ENOENT)).

  Lemma osh_mod : modeled_open_flags flags = true.
  Proof. destruct (oflags_facts flags 0%Z Hfl eq_refl) as (_ & _ & H). exact H. Qed.

  Lemma osh_fetched : openat_name_fetched i pathp = false.
  Proof. unfold openat_name_fetched. destruct Hsh as [[-> _] | [-> _]]; reflexivity. Qed.

  Lemma osh_reached : forall md, walk_reached md i m pathp = None.
  Proof. intros md. unfold walk_reached. destruct Hsh as [[-> _] | [-> _]]; reflexivity. Qed.

  Lemma osh_body_iff : forall o, openat_body_spec i m dirfd pathp flags i m o <-> o = Ok (efferr_r E) m [].
  Proof.
    intros o. unfold openat_body_spec. destruct Hsh as [[Hc HE] | [Hc HE]]; rewrite Hc, HE.
    - apply err_ret_outcome.
    - assert (Hpe : path_eqb [] [] = true) by reflexivity. rewrite Hpe. apply err_ret_outcome.
  Qed.

  Lemma osh_core_iff : forall o, openat_core_spec dirfd pathp flags i m o <-> o = Ok (efferr_r E) m [].
  Proof.
    intros o. unfold openat_core_spec. split; intros H.
    - apply bind_input_model in H. rewrite osh_mod, osh_fetched in H. cbn [negb andb] in H.
      unfold walk_refusals in H.
      destruct H as [H | (_ & es & e & Hr & _)]; [exact (proj1 (osh_body_iff o) H)|].
      rewrite osh_reached in Hr. discriminate Hr.
    - apply bind_input_model. rewrite osh_mod, osh_fetched. cbn [negb andb]. unfold walk_refusals. left.
      exact (proj2 (osh_body_iff o) H).
  Qed.

  Lemma osh_E_ne : errno_ret E <> errno_ret ENOMEM.
  Proof.
    intros He. apply (f_equal bv_unsigned) in He.
    destruct Hsh as [[_ HE] | [_ HE]]; rewrite HE in He;
      rewrite !errno_ret_unsigned in He; unfold ENOMEM, ENOENT, ENAMETOOLONG in *; lia.
  Qed.

  Lemma openat_short_sound : forall eff m' evs,
    openat_spec dirfd pathp flags i m (Ok eff m' evs) -> evs = [] /\ oshort E m (with_copyins [] eff) m'.
  Proof.
    intros eff m' evs H. unfold openat_spec in H. apply bind_input_iff in H. cbv beta in H.
    unfold getname_refusals in H.
    destruct H as [H | (_ & reads & e & _ & He & Ho & _)].
    - apply record_copyins_iff in H. destruct H as (ce & Hc & ->).
      apply (proj1 (osh_core_iff _)) in Hc. apply Ok_inj in Hc as (-> & -> & ->).
      split; [reflexivity|]. split; [left; reflexivity| reflexivity].
    - apply Ok_inj in Ho as (-> & -> & ->). split; [reflexivity|].
      cbn in He. destruct He as [<- | []]. split; [right; reflexivity| reflexivity].
  Qed.

  Lemma openat_short_complete : forall rsp m',
    oshort E m rsp m' -> exists eff, with_copyins [] eff = rsp /\ openat_spec dirfd pathp flags i m (Ok eff m' []).
  Proof.
    intros rsp m' [[-> | ->] ->].
    - set (R := [(pathp, cstr_access_len_aux (in_mem i) pathp path_max)]).
      exists (with_copyins (R ++ eff_copyins (efferr_r E)) (efferr_r E)). split; [reflexivity|].
      unfold openat_spec. apply bind_input_iff. unfold getname_refusals. left.
      apply record_copyins_ok. apply (proj2 (osh_core_iff _)). reflexivity.
    - exists (with_copyins [] (efferr_r ENOMEM)). split; [reflexivity|].
      unfold openat_spec. apply bind_input_iff. unfold getname_refusals. right.
      split.
      + intros Hu. apply record_copyins_iff in Hu. cbn [after_copyins] in Hu. apply (proj1 (osh_core_iff _)) in Hu.
        discriminate Hu.
      + (*                [in_eq], not [left; reflexivity]: [left] put the goal in head normal form, and the kernel
           re-converted that against [getname_alloc_reads] at Qed (22-33 s). Statement unchanged. *)
        exists [], ENOMEM. split; [exact (in_eq _ _)|]. split; [left; reflexivity|]. split; [reflexivity|].
        intros m1 evs1 Hs. apply record_copyins_iff in Hs. destruct Hs as (ce & Hc & He).
        apply (proj1 (osh_core_iff _)) in Hc. apply Ok_inj in Hc as (-> & _ & _).
        apply (f_equal eff_ret) in He. exact (osh_E_ne (eq_sym He)).
  Qed.

  Lemma openat_short_modeled : ~ openat_spec dirfd pathp flags i m Unmodeled.
  Proof.
    intros H. unfold openat_spec in H. apply bind_input_iff in H. cbv beta in H.
    unfold getname_refusals in H.
    destruct H as [H | (_ & reads & e & _ & _ & Ho & _)]; [|discriminate Ho].
    apply record_copyins_iff in H. cbn [after_copyins] in H. apply (proj1 (osh_core_iff _)) in H. discriminate H.
  Qed.
End OShort.

(** The hub's read-word open relation on any name. *)
Definition orel0x (p : path) (m : Model) (rsp : SyscallEffect) (m' : Model) : Prop :=
  if (path_max <=? length p)%nat then oshort ENAMETOOLONG m rsp m'
  else match p with [] => oshort ENOENT m rsp m' | _ :: _ => orel 0 p m rsp m' end.

Lemma orel0x_cases : forall p : path, (p <> [] /\ (length p < path_max)%nat) \/ (p = [] \/ (path_max <= length p)%nat).
Proof.
  intros p. destruct p as [|b q]; [right; left; reflexivity|].
  destruct (Nat.leb_spec0 path_max (length (b :: q))) as [H|H]; [right; right; exact H| left; split; [discriminate| lia]].
Qed.

Lemma orel0x_plain : forall p m rsp m', p <> [] -> (length p < path_max)%nat ->
  orel0x p m rsp m' <-> orel 0 p m rsp m'.
Proof.
  intros p m rsp m' Hne Hl. unfold orel0x.
  replace (path_max <=? length p)%nat with false by (symmetry; apply Nat.leb_gt; exact Hl).
  destruct p; [congruence| reflexivity].
Qed.

Lemma oshort_err : forall E m rsp m', oshort E m rsp m' ->
  m' = m /\ exists e, rsp = efferr_r e /\ (e = E \/ e = ENOMEM).
Proof.
  intros E m rsp m' [Hr ->]. split; [reflexivity|].
  destruct Hr as [-> | ->]; eexists; (split; [reflexivity|]); [left|right]; reflexivity.
Qed.

Lemma orel0x_short : forall p m rsp m', p = [] \/ (path_max <= length p)%nat -> orel0x p m rsp m' ->
  m' = m /\ exists e, rsp = efferr_r e /\ (e = ENOENT \/ e = ENAMETOOLONG \/ e = ENOMEM).
Proof.
  intros p m rsp m' Hs H. unfold orel0x in H.
  destruct (path_max <=? length p)%nat eqn:Ep.
  - destruct (oshort_err _ _ _ _ H) as [-> (e & -> & He)]. split; [reflexivity|]. exists e. split; [reflexivity| tauto].
  - apply Nat.leb_gt in Ep. destruct Hs as [-> | Hs]; [|lia].
    change (oshort ENOENT m rsp m') in H.
    destruct (oshort_err _ _ _ _ H) as [-> (e & -> & He)]. split; [reflexivity|]. exists e. split; [reflexivity| tauto].
Qed.

(** Every short answer is an errno of the hub's range. *)
Lemma orel0x_short_range : forall e, e = ENOENT \/ e = ENAMETOOLONG \/ e = ENOMEM -> (1 <= e <= 4095)%Z.
Proof. intros e [-> | [-> | ->]]; unfold ENOENT, ENAMETOOLONG, ENOMEM; lia. Qed.
