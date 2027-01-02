(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * LM.LimComp —                    (LimMono on lps           the arms the generic pass leaves open).  NEW.
    The compositional LimF / LimP driver of mmap-port's LM/LimArmH3 (its combinator lemmas and limc_step / limp_step,
    copied unchanged), with NO table index in it, so a table shift does not touch it, plus:
    - [limF_modify] / [limP_modify] side goals for a state update that cases on a model field ([raise_sigpipe], the
      stat pins): the update's head is unfolded and its cases split, each closed by conversion;
    - [lim_comp_F] / [lim_comp_P]: the arm tactics (the generated statements' own form, cbn'd): the arm
      [fun i => S (args of i) i] is proved through its spec at the input's own arguments.
    It reads the model only through lps's monad (Monad.v: pure / bind / unmodeled / choose / alt / emit / input /
    get_model / modify). *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import SyscallTable Dispatch Syscall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimTac.
Import ListNotations.

(** ** LimF over the monad (LM/LimArmH3) *)
Lemma limF_pure {A} (x : A) : LimF (pure x).
Proof. intros L i m o H. unfold pure in *. subst o. reflexivity. Qed.

Lemma limF_unmodeled {A} : LimF (@unmodeled A).
Proof. intros L i m o H. unfold unmodeled in *. subst o. reflexivity. Qed.

Lemma limF_choose {A} (P : A -> Prop) : LimF (choose P).
Proof. intros L i m o (x & Hx & ->). exists x. split; [exact Hx| reflexivity]. Qed.

Lemma limF_alt {A} (c1 c2 : Sys A) : LimF c1 -> LimF c2 -> LimF (alt c1 c2).
Proof. intros H1 H2 L i m o [H|H]; [left; exact (H1 L i m o H)| right; exact (H2 L i m o H)]. Qed.

Lemma limF_emit evs : LimF (emit evs).
Proof. intros L i m o H. unfold emit in *. subst o. reflexivity. Qed.

Lemma limF_input : LimF input.
Proof. intros L i m o H. unfold input in *. subst o. reflexivity. Qed.

Lemma limF_modify (f : Model -> Model) : (forall L m, f (setlim L m) = setlim L (f m)) -> LimF (modify f).
Proof. intros C L i m o H. unfold modify in *. subst o. cbn [setlim_o]. rewrite C. reflexivity. Qed.

Lemma limF_bind {A B} (c : Sys A) (k : A -> Sys B) : LimF c -> (forall x, LimF (k x)) -> LimF (bind c k).
Proof.
  intros Hc Hk L i m o H. unfold bind in *. destruct o as [y m2 evs|]; cbn [setlim_o].
  - destruct H as (x & m1 & evs1 & evs2 & H1 & H2 & ->).
    exists x, (setlim L m1), evs1, evs2. split; [exact (Hc L i m _ H1)|]. split; [exact (Hk x L i m1 _ H2)| reflexivity].
  - destruct H as [H1 | (x & m1 & evs1 & H1 & H2)].
    + left. exact (Hc L i m _ H1).
    + right. exists x, (setlim L m1), evs1. split; [exact (Hc L i m _ H1)| exact (Hk x L i m1 _ H2)].
Qed.

Lemma limF_gm {A} (k : Model -> Sys A) : (forall m0, LimF (k m0)) -> (forall L m0, k (setlim L m0) = k m0) ->
  LimF (bind get_model k).
Proof.
  intros Hk E L i m o H. rewrite bind_get_model in H |- *. rewrite E. exact (Hk m L i m o H).
Qed.

(** ** LimP over the monad (LM/LimArmH3) *)
Lemma limP_pure {A} (x : A) : LimP (pure x).
Proof. intros i m y m' evs H. unfold pure in H. injection H as _ <- _. reflexivity. Qed.

Lemma limP_unmodeled {A} : LimP (@unmodeled A).
Proof. intros i m y m' evs H. unfold unmodeled in H. discriminate H. Qed.

Lemma limP_choose {A} (P : A -> Prop) : LimP (choose P).
Proof. intros i m y m' evs (x & _ & H). injection H as _ <- _. reflexivity. Qed.

Lemma limP_alt {A} (c1 c2 : Sys A) : LimP c1 -> LimP c2 -> LimP (alt c1 c2).
Proof. intros H1 H2 i m y m' evs [H|H]; [exact (H1 _ _ _ _ _ H)| exact (H2 _ _ _ _ _ H)]. Qed.

Lemma limP_emit evs : LimP (emit evs).
Proof. intros i m y m' evs' H. unfold emit in H. injection H as _ <- _. reflexivity. Qed.

Lemma limP_input : LimP input.
Proof. intros i m y m' evs H. unfold input in H. injection H as _ <- _. reflexivity. Qed.

Lemma limP_gm0 : LimP get_model.
Proof. intros i m y m' evs H. unfold get_model in H. injection H as _ <- _. reflexivity. Qed.

Lemma limP_modify (f : Model -> Model) : (forall m, vm_limit (m_vmmaps (f m)) = vm_limit (m_vmmaps m)) -> LimP (modify f).
Proof. intros C i m y m' evs H. unfold modify in H. injection H as _ E _. subst m'. apply C. Qed.

Lemma limP_bind {A B} (c : Sys A) (k : A -> Sys B) : LimP c -> (forall x, LimP (k x)) -> LimP (bind c k).
Proof.
  intros Hc Hk i m y m2 evs H. unfold bind in H. destruct H as (x & m1 & evs1 & evs2 & H1 & H2 & _).
  rewrite (Hk x _ _ _ _ _ H2). exact (Hc _ _ _ _ _ H1).
Qed.

(** ** lps 7706's refusal forms (Namei.getname_refusals / walk_refusals): the wrapped arm [s], or beside it a bare
    errno that leaves the model as it was, when [s] neither declines nor gives that errno.  LimF of [s] carries the
    two "neither" premises across [setlim] backwards too, because [setlim] at m's own limit undoes [setlim]
    ([setlim_setlim], [setlim_eta]). *)
Lemma limF_back {A} (s : Sys A) : LimF s -> forall L i m o,
  s i (setlim L m) o -> s i m (setlim_o (vm_limit (m_vmmaps m)) o).
Proof.
  intros Hs L i m o H. pose proof (Hs (vm_limit (m_vmmaps m)) i (setlim L m) o H) as H2.
  rewrite setlim_setlim, (setlim_eta (vm_limit (m_vmmaps m)) m eq_refl) in H2. exact H2.
Qed.

Lemma limF_getname_refusals lead pathp (s : Sys SyscallEffect) : LimF s -> LimF (getname_refusals lead pathp s).
Proof.
  intros Hs L i m o [H | (HU & reads & e & Hin & He & -> & Hno)].
  - left. exact (Hs L i m o H).
  - right. split.
    + intro HU'. apply HU. exact (limF_back s Hs L i m Unmodeled HU').
    + exists reads, e. split; [exact Hin|]. split; [exact He|]. split; [reflexivity|].
      intros m1 evs1 H1. exact (Hno _ _ (limF_back s Hs L i m _ H1)).
Qed.

Lemma limP_getname_refusals lead pathp (s : Sys SyscallEffect) : LimP s -> LimP (getname_refusals lead pathp s).
Proof.
  intros Hs i m y m' evs [H | (_ & reads & e & _ & _ & E & _)]; [exact (Hs _ _ _ _ _ H)|].
  injection E as _ <- _. reflexivity.
Qed.

Lemma limF_walk_refusals md pathp (s : Sys SyscallEffect) : LimF s -> LimF (walk_refusals md pathp s).
Proof.
  intros Hs L i m o [H | (HU & es & e & Hw & He & -> & Hno)].
  - left. exact (Hs L i m o H).
  - right. split.
    + intro HU'. apply HU. exact (limF_back s Hs L i m Unmodeled HU').
    + assert (EW : walk_reached md i (setlim L m) pathp = walk_reached md i m pathp).
      { unfold walk_reached. change (m_fs (setlim L m)) with (m_fs m).
        change (m_cwd (setlim L m)) with (m_cwd m). reflexivity. }
      exists es, e. rewrite EW. split; [exact Hw|]. split; [exact He|]. split; [reflexivity|].
      intros m1 evs1 H1. exact (Hno _ _ (limF_back s Hs L i m _ H1)).
Qed.

Lemma limP_walk_refusals md pathp (s : Sys SyscallEffect) : LimP s -> LimP (walk_refusals md pathp s).
Proof.
  intros Hs i m y m' evs [H | (_ & es & e & _ & _ & E & _)]; [exact (Hs _ _ _ _ _ H)|].
  injection E as _ <- _. reflexivity.
Qed.

(** ** the driver: one combinator per step, a match cased where it stands, a definition unfolded at the head only.
             each step starts with beta / iota / zeta (7706's arms bind [let]s and match on option-valued updates); a
    match on a function-valued [option] (Fs.ReadWrite's [fault] / [place] updates) unfolds its scrutinee's head
    instead of casing it (a case on it would forget which update it is); a relation the combinators do not cover is
    tried once by hand and kept only if that closes it. *)
Ltac lim_head_of t := match t with ?f _ => lim_head_of f | _ => t end.

(** a state update's side goal: by conversion, else its head unfolded and every case split (the cases read model
    fields [setlim] keeps, so each scrutinee is first put in its [m] form) *)
Ltac lim_upd_split :=
  repeat (cbv beta iota zeta; try lim_scrut;
          match goal with |- context [match ?x with _ => _ end] => let E := fresh "E" in destruct x eqn:E end);
  reflexivity.

Ltac lim_upd_F :=
  intros; first
  [ reflexivity
  | match goal with |- ?l = _ => let h := lim_head_of l in progress unfold h end; lim_upd_split ].

Ltac lim_upd_P :=
  intros; first
  [ reflexivity
  | match goal with |- vm_limit (m_vmmaps ?l) = _ => let h := lim_head_of l in progress unfold h end;
    lim_upd_split ].

Ltac lim_raw_F :=
  solve [ intros ? ? ? ? ?Hr; cbv beta iota zeta in *; repeat lim_dest2; subst;
          first [reflexivity | lim_fin2 | lim_fin] ].

Ltac lim_raw_P :=
  solve [ intros ? ? ? ? ? ?Hr; cbv beta iota zeta in *; repeat lim_dest2; subst; reflexivity ].

(** [k (setlim L m) = k m] for a [k] that does not read the limit: unfold the arm's own functions that take the model,
    turn every field read of [setlim L m] into the read of [m].  A bare [reflexivity] compares [setlim L m] with [m]
    itself at every call and takes 20 s on a path arm. *)
Ltac lim_same :=
  intros; cbv beta iota zeta;
  repeat match goal with
  | |- context [?f (setlim ?L ?m)] =>
      lazymatch type of (f (setlim L m)) with
      | context [Sys _] => let h := lim_head_of f in progress unfold h; cbv beta iota zeta
      | _ => progress change (f (setlim L m)) with (f m)
      end
  end;
  reflexivity.

Ltac limc_step :=
  cbv beta iota zeta;
  first
  [ apply limF_gm; [intro| lim_same]
  | apply limF_bind; [| intro]
  | apply limF_getname_refusals
  | apply limF_walk_refusals
  | apply limF_alt
  | apply limF_pure | apply limF_unmodeled | apply limF_choose | apply limF_emit | apply limF_input
  | apply limF_modify; solve [lim_upd_F]
  | match goal with
    | |- LimF (match ?x with _ => _ end) =>
        lazymatch type of x with
        | option (Sys _ -> Sys _) =>
            first [ let h := lim_head_of x in progress unfold h
                  | lazymatch x with match ?y with _ => _ end => destruct y end ]
        | _ => destruct x
        end
    | |- LimF (fun _ _ _ => _) => lim_raw_F
    | |- LimF ?S => let h := lim_head_of S in progress unfold h
    end ].

Ltac limp_step :=
  cbv beta iota zeta;
  first
  [ apply limP_bind; [| intro]
  | apply limP_getname_refusals
  | apply limP_walk_refusals
  | apply limP_alt
  | apply limP_pure | apply limP_unmodeled | apply limP_choose | apply limP_emit | apply limP_input | apply limP_gm0
  | apply limP_modify; solve [lim_upd_P]
  | match goal with
    | |- LimP (match ?x with _ => _ end) =>
        lazymatch type of x with
        | option (Sys _ -> Sys _) =>
            first [ let h := lim_head_of x in progress unfold h
                  | lazymatch x with match ?y with _ => _ end => destruct y end ]
        | _ => destruct x
        end
    | |- LimP (fun _ _ _ => _) => lim_raw_P
    | |- LimP ?S => let h := lim_head_of S in progress unfold h
    end ].

(** ** the arm tactics, on the generated statement [LimF / LimP (sa_spec (nth k spec_table (mkSpecArm 0 unmodeled)))]:
    the arm is [fun i => S (args of i) i]; the spec at the input's own arguments, [S], is read off the hypothesis and
    proved LimF / LimP by the driver, then applied *)
Ltac lim_comp_F :=
  unfold spec_table; cbn [nth sa_spec]; unfold LimF; intros ?L ?i ?m ?o ?H; cbv beta in *;
  match goal with
  | H : ?S ?i ?m ?o |- ?S ?i (setlim ?L ?m) (setlim_o ?L ?o) =>
      let G := fresh "G" in assert (G : LimF S) by (repeat limc_step); exact (G L i m o H)
  end.

Ltac lim_comp_P :=
  unfold spec_table; cbn [nth sa_spec]; unfold LimP; intros ?i ?m ?y ?m' ?evs ?H; cbv beta in *;
  match goal with
  | H : ?S ?i ?m (Ok ?y ?m' ?evs) |- _ =>
      let G := fresh "G" in assert (G : LimP S) by (repeat limp_step); exact (G i m y m' evs H)
  end.
