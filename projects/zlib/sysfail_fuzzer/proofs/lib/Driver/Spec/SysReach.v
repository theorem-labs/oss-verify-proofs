(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState GzErrorS.
Open Scope Z_scope.

 
Definition sys_step1 (s s' : SysState.sysS) : Prop :=
  (exists e flags r e', SysState.sys_open s e flags = (r, e', s'))
  \/ (exists e fd n r e' bs, SysState.sys_read s e fd n false = (r, e', bs, s'))
  \/ (exists e fd src n r e', SysState.sys_write s e fd src n false = (r, e', s'))
  \/ (exists e fd off wh r e', SysState.sys_lseek s e fd off wh = (r, e', s'))
  \/ (exists e fd r e', SysState.sys_close s e fd = (r, e', s'))
  \/ (exists e fd cmd arg r e', SysState.sys_fcntl s e fd cmd arg = (r, e', s')).

 
Inductive SysReach : SysState.sysS -> SysState.sysS -> Prop :=
| sr_refl : forall s, SysReach s s
| sr_step : forall s s1 s', sys_step1 s s1 -> SysReach s1 s' -> SysReach s s'.

Lemma sysreach_trans : forall s s1 s', SysReach s s1 -> SysReach s1 s' -> SysReach s s'.
Proof.
  intros s s1 s' H. revert s'. induction H as [s|s s0 s1' S R IH]; intros s' H'; [exact H'|].
  exact (sr_step s s0 s' S (IH s' H')).
Qed.

Lemma sysreach_one : forall s s', sys_step1 s s' -> SysReach s s'.
Proof. intros s s' S. exact (sr_step s s' s' S (sr_refl s')). Qed.

 
Lemma sysreach_keep : forall (P : SysState.sysS -> Prop),
  (forall s s', sys_step1 s s' -> P s -> P s') -> forall s s', SysReach s s' -> P s -> P s'.
Proof.
  intros P K s s' H. induction H as [s|s s1 s' S R IH]; intros Ps; [exact Ps|].
  exact (IH (K s s1 S Ps)).
Qed.

 
Definition gz_sysreach {A : Type} (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) : Prop :=
  forall garb gh a gh', m (ZHooksS.hooksS garb) gh = MRet (a, gh') -> SysReach (ZHooksS.gs_sys gh) (ZHooksS.gs_sys gh').

 
Lemma gz_sysreach_keep : forall {A} (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A)
    (P : SysState.sysS -> Prop) garb gh a gh',
  gz_sysreach m -> (forall s s', sys_step1 s s' -> P s -> P s') ->
  m (ZHooksS.hooksS garb) gh = MRet (a, gh') -> P (ZHooksS.gs_sys gh) -> P (ZHooksS.gs_sys gh').
Proof. intros A m P garb gh a gh' R K E Ps. exact (sysreach_keep P K _ _ (R garb gh a gh' E) Ps). Qed.

 
Lemma gz_sysreach_ret : forall {A} (a : A), gz_sysreach (fun _ => ZIface.sret a).
Proof. intros A a garb gh a' gh' E. unfold ZIface.sret in E. injection E as _ <-. apply sr_refl. Qed.

Lemma gz_sysreach_bind : forall {A B} (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A)
    (k : A -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS B),
  gz_sysreach m -> (forall a, gz_sysreach (k a)) ->
  gz_sysreach (fun hk => ZIface.sbind (m hk) (fun a => k a hk)).
Proof.
  intros A B m k Rm Rk garb gh b gh' E. unfold ZIface.sbind in E.
  destruct (m (ZHooksS.hooksS garb) gh) as [[a gh1]| | |] eqn:E1; cbn in E; try discriminate.
  exact (sysreach_trans _ _ _ (Rm garb gh a gh1 E1) (Rk a garb gh1 b gh' E)).
Qed.

Lemma gz_sysreach_if : forall {A} (c : bool) (m1 m2 : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A),
  gz_sysreach m1 -> gz_sysreach m2 -> gz_sysreach (fun hk => if c then m1 hk else m2 hk).
Proof. intros A c m1 m2 R1 R2. destruct c; [exact R1 | exact R2]. Qed.

 
Lemma gz_sysreach_same : forall {A} (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A),
  (forall garb gh a gh', m (ZHooksS.hooksS garb) gh = MRet (a, gh') -> ZHooksS.gs_sys gh' = ZHooksS.gs_sys gh) ->
  gz_sysreach m.
Proof. intros A m H garb gh a gh' E. rewrite (H garb gh a gh' E). apply sr_refl. Qed.

Lemma gz_sysreach_malloc : forall size, gz_sysreach (fun hk => ZHooksS.gh_malloc hk size).
Proof.
  intros size. apply gz_sysreach_same. intros garb gh a gh' E. simpl in E. unfold ZHooksS.tramp_alloc in E.
  match type of E with context [if ?c then _ else _] => destruct c end; injection E as _ <-; reflexivity.
Qed.

Lemma gz_sysreach_free : forall b, gz_sysreach (fun hk => ZHooksS.gh_free hk b).
Proof.
  intros b. apply gz_sysreach_same. intros garb gh a gh' E. simpl in E. unfold ZHooksS.tramp_free in E.
  injection E as _ <-. reflexivity.
Qed.

Lemma gz_sysreach_zalloc : forall items size, gz_sysreach (fun hk => ZIface.zalloc (ZHooksS.gh_z hk) items size).
Proof.
  intros items size. apply gz_sysreach_same. intros garb gh a gh' E. simpl in E. unfold ZHooksS.tramp_alloc in E.
  match type of E with context [if ?c then _ else _] => destruct c end; injection E as _ <-; reflexivity.
Qed.

Lemma gz_sysreach_zfree : forall b, gz_sysreach (fun hk => ZIface.zfree (ZHooksS.gh_z hk) b).
Proof.
  intros b. apply gz_sysreach_same. intros garb gh a gh' E. simpl in E. unfold ZHooksS.tramp_free in E.
  injection E as _ <-. reflexivity.
Qed.

Lemma gz_sysreach_errno : gz_sysreach (fun hk => ZHooksS.gh_errno hk).
Proof. apply gz_sysreach_same. intros garb gh a gh' E. simpl in E. injection E as _ <-. reflexivity. Qed.

Lemma gz_sysreach_set_errno : forall v, gz_sysreach (fun hk => ZHooksS.gh_set_errno hk v).
Proof. intros v. apply gz_sysreach_same. intros garb gh a gh' E. simpl in E. injection E as _ <-. reflexivity. Qed.

Lemma gz_sysreach_read : forall fd n, gz_sysreach (fun hk => ZHooksS.gh_read hk fd n).
Proof.
  intros fd n garb gh a gh' E. simpl in E. unfold ZHooksS.sys_read_step in E.
  destruct (SysState.sys_read _ _ fd n false) as [[[r e'] bs] s'] eqn:S.
  injection E as _ <-. apply sysreach_one. right; left. exists (ZHooksS.gs_errno gh), fd, n, r, e', bs. exact S.
Qed.

Lemma gz_sysreach_write : forall fd bs, gz_sysreach (fun hk => ZHooksS.gh_write hk fd bs).
Proof.
  intros fd bs garb gh a gh' E. simpl in E. unfold ZHooksS.sys_step in E.
  destruct (SysState.sys_write _ _ fd bs _ false) as [[r e'] s'] eqn:S.
  injection E as _ <-. apply sysreach_one. right; right; left.
  eexists (ZHooksS.gs_errno gh), fd, bs, _, r, e'. exact S.
Qed.

Lemma gz_sysreach_lseek : forall fd off wh, gz_sysreach (fun hk => ZHooksS.gh_lseek hk fd off wh).
Proof.
  intros fd off wh garb gh a gh' E. simpl in E. unfold ZHooksS.sys_step in E.
  destruct (SysState.sys_lseek _ _ fd off wh) as [[r e'] s'] eqn:S.
  injection E as _ <-. apply sysreach_one. right; right; right; left. exists (ZHooksS.gs_errno gh), fd, off, wh, r, e'.
  exact S.
Qed.

Lemma gz_sysreach_open : forall path fl md, gz_sysreach (fun hk => ZHooksS.gh_open hk path fl md).
Proof.
  intros path fl md garb gh a gh' E. simpl in E. unfold ZHooksS.sys_step in E.
  destruct (SysState.sys_open _ _ fl) as [[r e'] s'] eqn:S.
  injection E as _ <-. apply sysreach_one. left. exists (ZHooksS.gs_errno gh), fl, r, e'. exact S.
Qed.

Lemma gz_sysreach_close : forall fd, gz_sysreach (fun hk => ZHooksS.gh_close hk fd).
Proof.
  intros fd garb gh a gh' E. simpl in E. unfold ZHooksS.sys_step in E.
  destruct (SysState.sys_close _ _ fd) as [[r e'] s'] eqn:S.
  injection E as _ <-. apply sysreach_one. right; right; right; right; left. exists (ZHooksS.gs_errno gh), fd, r, e'.
  exact S.
Qed.

Lemma gz_sysreach_fcntl : forall fd cmd arg, gz_sysreach (fun hk => ZHooksS.gh_fcntl hk fd cmd arg).
Proof.
  intros fd cmd arg garb gh a gh' E. simpl in E. unfold ZHooksS.sys_step in E.
  destruct (SysState.sys_fcntl _ _ fd cmd arg) as [[r e'] s'] eqn:S.
  injection E as _ <-. apply sysreach_one. right; right; right; right; right.
  exists (ZHooksS.gs_errno gh), fd, cmd, arg, r, e'. exact S.
Qed.

 
Definition gz_runkeep {A : Type} (md : Z) (out : A -> gzst)
    (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) : Prop :=
  forall garb gh a gh', m (ZHooksS.hooksS garb) gh = MRet (a, gh') ->
    SysReach (ZHooksS.gs_sys gh) (ZHooksS.gs_sys gh') /\ gz_mode (out a) = md.

Lemma gz_runkeep_sysreach : forall {A} md (out : A -> gzst) m, gz_runkeep md out m -> gz_sysreach m.
Proof. intros A md out m R garb gh a gh' E. exact (proj1 (R garb gh a gh' E)). Qed.

Lemma gz_runkeep_ret : forall {A} md (out : A -> gzst) (a : A), gz_mode (out a) = md ->
  gz_runkeep md out (fun _ => ZIface.sret a).
Proof.
  intros A md out a M garb gh a' gh' E. unfold ZIface.sret in E. injection E as <- <-. split; [apply sr_refl | exact M].
Qed.

 
Lemma gz_runkeep_const : forall {A} md (h : gzst) m, gz_sysreach m -> gz_mode h = md ->
  @gz_runkeep A md (fun _ => h) m.
Proof. intros A md h m R M garb gh a gh' E. split; [exact (R garb gh a gh' E) | exact M]. Qed.

 
Lemma gz_runkeep_bind : forall {A B} md (o1 : A -> gzst) (o2 : B -> gzst)
    (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A)
    (k : A -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS B),
  gz_runkeep md o1 m -> (forall a, gz_mode (o1 a) = md -> gz_runkeep md o2 (k a)) ->
  gz_runkeep md o2 (fun hk => ZIface.sbind (m hk) (fun a => k a hk)).
Proof.
  intros A B md o1 o2 m k Rm Rk garb gh b gh' E. unfold ZIface.sbind in E.
  destruct (m (ZHooksS.hooksS garb) gh) as [[a gh1]| | |] eqn:E1; cbn in E; try discriminate.
  destruct (Rm garb gh a gh1 E1) as (S1 & M1).
  destruct (Rk a M1 garb gh1 b gh' E) as (S2 & M2).
  split; [exact (sysreach_trans _ _ _ S1 S2) | exact M2].
Qed.

 
Lemma gz_runkeep_bind_const : forall {A B} md (o2 : B -> gzst)
    (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A)
    (k : A -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS B),
  gz_sysreach m -> (forall a, gz_runkeep md o2 (k a)) ->
  gz_runkeep md o2 (fun hk => ZIface.sbind (m hk) (fun a => k a hk)).
Proof.
  intros A B md o2 m k Rm Rk garb gh b gh' E. unfold ZIface.sbind in E.
  destruct (m (ZHooksS.hooksS garb) gh) as [[a gh1]| | |] eqn:E1; cbn in E; try discriminate.
  destruct (Rk a garb gh1 b gh' E) as (S2 & M2).
  split; [exact (sysreach_trans _ _ _ (Rm garb gh a gh1 E1) S2) | exact M2].
Qed.

Lemma gz_runkeep_if : forall {A} md (out : A -> gzst) (c : bool) m1 m2,
  gz_runkeep md out m1 -> gz_runkeep md out m2 -> gz_runkeep md out (fun hk => if c then m1 hk else m2 hk).
Proof. intros A md out c m1 m2 R1 R2. destruct c; [exact R1 | exact R2]. Qed.

 
Lemma gz_error_m_mode : forall g e m a, gz_mode (gz_error_m g e m a) = gz_mode g.
Proof. intros g e m a. unfold gz_error_m. destruct m; [destruct (e =? Z_MEM_ERROR); [|destruct a]|]; reflexivity. Qed.

Lemma gz_runkeep_gz_error_h : forall g e m,
  gz_runkeep (gz_mode g) (fun g' => g') (fun hk => GzErrorS.gz_error_h hk g e m).
Proof.
  intros g e m garb gh a gh' E. unfold GzErrorS.gz_error_h, ZIface.sbind in E.
  assert (F : forall s, exists s1, GzErrorS.gz_msg_free_h (ZHooksS.hooksS garb) g s = MRet (tt, s1)
                                  /\ ZHooksS.gs_sys s1 = ZHooksS.gs_sys s).
  { intros s. unfold GzErrorS.gz_msg_free_h. destruct (gz_msg_freed g).
    - simpl. unfold ZHooksS.tramp_free. eexists. split; [reflexivity | reflexivity].
    - unfold ZIface.sret. eexists. split; [reflexivity | reflexivity]. }
  destruct (F gh) as (gh1 & F1 & S1). rewrite F1 in E. cbn [mbind fst snd] in E.
  destruct m as [str|].
  - destruct (e =? Z_MEM_ERROR).
    + unfold ZIface.sret in E. injection E as <- <-. rewrite S1. split; [apply sr_refl|].
      first [apply gz_error_m_mode | (repeat match goal with |- context [if ?c then _ else _] => destruct c end);
                                     reflexivity].
    + unfold ZIface.sbind in E. simpl in E. unfold ZHooksS.tramp_alloc in E.
      match type of E with context [if ?c then _ else _] => destruct c end;
        cbn in E; unfold ZIface.sret in E; injection E as <- <-; cbn [ZHooksS.gs_sys ZHooksS.gs_with];
        rewrite S1; (split; [apply sr_refl | first [apply gz_error_m_mode |
          (repeat match goal with |- context [if ?c then _ else _] => destruct c end); reflexivity]]).
  - unfold ZIface.sret in E. injection E as <- <-. rewrite S1. split; [apply sr_refl|].
    first [apply gz_error_m_mode | (repeat match goal with |- context [if ?c then _ else _] => destruct c end);
                                   reflexivity].
Qed.
