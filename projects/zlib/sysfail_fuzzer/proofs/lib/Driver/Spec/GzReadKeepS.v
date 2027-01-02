(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateSync InflateHead GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState GzErrorS GzReadM GzReadFuel SysReach GzReadSysPf.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

 
Definition rk {A : Type} (md : Z) (out : A -> gzst) (x : SMG A) : Prop :=
  forall gh a gh', x gh = MRet (a, gh') ->
    SysReach.SysReach (ZHooksS.gs_sys gh) (ZHooksS.gs_sys gh') /\ gz_mode (out a) = md.
Definition sr {A : Type} (x : SMG A) : Prop :=
  forall gh a gh', x gh = MRet (a, gh') -> SysReach.SysReach (ZHooksS.gs_sys gh) (ZHooksS.gs_sys gh').

Lemma runkeep_of_rk : forall {A} md (out : A -> gzst) (m : ZHooksS.gzhooks ZHooksS.zgS -> SMG A),
  (forall garb, rk md out (m (ZHooksS.hooksS garb))) -> SysReach.gz_runkeep md out m.
Proof. intros A md out m H garb gh a gh' E. exact (H garb gh a gh' E). Qed.
Lemma rk_of_runkeep : forall {A} md (out : A -> gzst) (m : ZHooksS.gzhooks ZHooksS.zgS -> SMG A),
  SysReach.gz_runkeep md out m -> forall garb, rk md out (m (ZHooksS.hooksS garb)).
Proof. intros A md out m H garb gh a gh' E. exact (H garb gh a gh' E). Qed.

Lemma rk_ret : forall {A} md (out : A -> gzst) (a : A), gz_mode (out a) = md -> rk md out (ZIface.sret a).
Proof.
  intros A md out a M gh a' gh' E. unfold ZIface.sret in E. injection E as E1 E2. subst a' gh'.
  split; [apply SysReach.sr_refl | exact M].
Qed.
Lemma rk_bind : forall {A B} md (o1 : A -> gzst) (o2 : B -> gzst) (x : SMG A) (k : A -> SMG B),
  rk md o1 x -> (forall a, gz_mode (o1 a) = md -> rk md o2 (k a)) -> rk md o2 (ZIface.sbind x k).
Proof.
  intros A B md o1 o2 x k Hx Hk gh b gh2 E. unfold ZIface.sbind in E.
  destruct (x gh) as [[a gh1]|bs k'|c|k'] eqn:E1; cbn [mbind fst snd] in E; try discriminate.
  destruct (Hx gh a gh1 E1) as (S1 & M1). destruct (Hk a M1 gh1 b gh2 E) as (S2 & M2).
  split; [exact (SysReach.sysreach_trans _ _ _ S1 S2) | exact M2].
Qed.
Lemma rk_bind_s : forall {A B} md (o2 : B -> gzst) (x : SMG A) (k : A -> SMG B),
  sr x -> (forall a, rk md o2 (k a)) -> rk md o2 (ZIface.sbind x k).
Proof.
  intros A B md o2 x k Hx Hk gh b gh2 E. unfold ZIface.sbind in E.
  destruct (x gh) as [[a gh1]|bs k'|c|k'] eqn:E1; cbn [mbind fst snd] in E; try discriminate.
  destruct (Hk a gh1 b gh2 E) as (S2 & M2).
  split; [exact (SysReach.sysreach_trans _ _ _ (Hx gh a gh1 E1) S2) | exact M2].
Qed.
Lemma rk_bind_ret : forall {A B} md (o2 : B -> gzst) (a : A) (k : A -> SMG B),
  rk md o2 (k a) -> rk md o2 (ZIface.sbind (ZIface.sret a) k).
Proof. intros A B md o2 a k H gh b gh' E. unfold ZIface.sbind, ZIface.sret in E. cbn [mbind fst snd] in E. exact (H gh b gh' E). Qed.
Lemma rk_md : forall {A} md md' (out : A -> gzst) (x : SMG A), rk md' out x -> md' = md -> rk md out x.
Proof. intros A md md' out x H <-. exact H. Qed.

Lemma sr_ret : forall {A} (a : A), sr (ZIface.sret a).
Proof. intros A a gh a' gh' E. unfold ZIface.sret in E. injection E as E1 E2. subst gh'. apply SysReach.sr_refl. Qed.
Lemma sr_bind : forall {A B} (x : SMG A) (k : A -> SMG B), sr x -> (forall a, sr (k a)) -> sr (ZIface.sbind x k).
Proof.
  intros A B x k Hx Hk gh b gh2 E. unfold ZIface.sbind in E.
  destruct (x gh) as [[a gh1]|bs k'|c|k'] eqn:E1; cbn [mbind fst snd] in E; try discriminate.
  exact (SysReach.sysreach_trans _ _ _ (Hx gh a gh1 E1) (Hk a gh1 b gh2 E)).
Qed.
Lemma sr_same : forall {A} (x : SMG A),
  (forall gh a gh', x gh = MRet (a, gh') -> ZHooksS.gs_sys gh' = ZHooksS.gs_sys gh) -> sr x.
Proof. intros A x H gh a gh' E. rewrite (H gh a gh' E). apply SysReach.sr_refl. Qed.

 
Lemma sr_read : forall garb fd n, sr (ZHooksS.gh_read (ZHooksS.hooksS garb) fd n).
Proof. intros garb fd n gh a gh' E. exact (SysReach.gz_sysreach_read fd n garb gh a gh' E). Qed.
Lemma sr_errno : forall garb, sr (ZHooksS.gh_errno (ZHooksS.hooksS garb)).
Proof. intros garb gh a gh' E. exact (SysReach.gz_sysreach_errno garb gh a gh' E). Qed.
Lemma sr_set_errno : forall garb v, sr (ZHooksS.gh_set_errno (ZHooksS.hooksS garb) v).
Proof. intros garb v gh a gh' E. exact (SysReach.gz_sysreach_set_errno v garb gh a gh' E). Qed.
Lemma sr_malloc : forall garb n, sr (ZHooksS.gh_malloc (ZHooksS.hooksS garb) n).
Proof. intros garb n gh a gh' E. exact (SysReach.gz_sysreach_malloc n garb gh a gh' E). Qed.
Lemma sr_free : forall garb b, sr (ZHooksS.gh_free (ZHooksS.hooksS garb) b).
Proof. intros garb b gh a gh' E. exact (SysReach.gz_sysreach_free b garb gh a gh' E). Qed.
 
Lemma sr_init2 : forall garb zc wb,
  sr (Inflate.inflateInit2_m InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) zc wb).
Proof. intros garb zc wb. apply sr_same. exact (GzReadSysPf.init2_sysk garb zc wb). Qed.
Lemma sr_resetH : forall garb st z, sr (InflateSync.inflateResetH_m (ZHooksS.gh_z (ZHooksS.hooksS garb)) st z).
Proof. intros garb st z. apply sr_same. exact (GzReadSysPf.resetH_sysk garb st z). Qed.
Lemma sr_hm : forall garb st zc fl hd,
  sr (InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) st zc fl hd).
Proof. intros garb st zc fl hd. apply sr_same. exact (GzReadSysPf.hm_sysk garb st zc fl hd). Qed.

 
#[local] Ltac md_ok := cbn; first [reflexivity | assumption | congruence].
#[local] Ltac sr_go :=
  repeat (cbv beta iota zeta;
    match goal with
    | |- sr (ZIface.sret _) => apply sr_ret
    | |- sr (ZIface.sbind (ZHooksS.gh_read _ _ _) _) => apply sr_bind; [apply sr_read | intros ?]
    | |- sr (match ?x with _ => _ end) => destruct x
    end).

 
Section ReadKeep1.
  Variable strerr : Z -> list Z.
  Variable gzerr : forall {G : Type}, ZHooksS.gzhooks G -> gzst -> Z -> option (list Z) -> ZIface.SM G gzst.
  Hypothesis ER : forall g e msg, SysReach.gz_runkeep (gz_mode g) (fun g' => g') (fun hk => gzerr hk g e msg).

  Lemma rk_bind_er : forall {B} garb md (o2 : B -> gzst) g e msg (k : gzst -> SMG B),
    gz_mode g = md -> (forall g', gz_mode g' = md -> rk md o2 (k g')) ->
    rk md o2 (ZIface.sbind (gzerr (ZHooksS.hooksS garb) g e msg) k).
  Proof using ER.
    intros B garb md o2 g e msg k M Hk. eapply rk_bind; [| exact Hk].
    apply (rk_md md (gz_mode g)); [exact (rk_of_runkeep _ _ _ (ER g e msg) garb) | exact M].
  Qed.

  Lemma load_loop_sr : forall garb fuel fd len acc, sr (GzReadM.gz_load_loop (ZHooksS.hooksS garb) fuel fd len acc).
  Proof.
    intros garb fuel. induction fuel as [|f IH]; intros fd len acc; cbn [GzReadM.gz_load_loop]; [apply sr_ret|].
    sr_go. all: first [apply IH | apply sr_ret].
  Qed.

  Lemma load_rk : forall garb g len,
    rk (gz_mode g) snd (GzReadM.gz_load_m strerr (@gzerr) (ZHooksS.hooksS garb) g len).
  Proof using ER.
    intros garb g len. unfold GzReadM.gz_load_m. cbv zeta.
    apply rk_bind_s; [apply sr_set_errno| intros _].
    apply rk_bind_s; [apply load_loop_sr| intros [ret bytes]]. cbv beta iota.
    destruct (ret <? 0); [| destruct (ret =? 0); apply rk_ret; md_ok].
    apply rk_bind_s; [apply sr_errno| intros e].
    match goal with |- context [if e =? ?c then _ else _] => destruct (e =? c) end.
    - destruct (negb (length bytes =? 0)%nat); [apply rk_ret; md_ok|].
      apply rk_bind_er; [md_ok| intros g2 M2]. apply rk_ret; md_ok.
    - apply rk_bind_er; [md_ok| intros g2 M2]. apply rk_ret; md_ok.
  Qed.

  Lemma rk_bind_load : forall {B} garb md (o2 : B -> gzst) g len (k : Z * list Z * gzst -> SMG B),
    gz_mode g = md -> (forall r, gz_mode (snd r) = md -> rk md o2 (k r)) ->
    rk md o2 (ZIface.sbind (GzReadM.gz_load_m strerr (@gzerr) (ZHooksS.hooksS garb) g len) k).
  Proof using ER.
    intros B garb md o2 g len k M Hk. eapply rk_bind; [| exact Hk].
    apply (rk_md md (gz_mode g)); [exact (load_rk garb g len) | exact M].
  Qed.

  Lemma avail_rk : forall garb g, rk (gz_mode g) snd (GzReadM.gz_avail_m strerr (@gzerr) (ZHooksS.hooksS garb) g).
  Proof using ER.
    intros garb g. unfold GzReadM.gz_avail_m.
    destruct (negb _); [apply rk_ret; md_ok|]. destruct (negb _); [apply rk_ret; md_ok|].
    destruct (gz_in g) as [[bi ii]|]; [| apply rk_ret; md_ok]. cbv zeta.
    apply rk_bind_load; [md_ok| intros [[rc bytes] g1] M1]. cbn [snd] in M1. cbv beta iota.
    destruct (rc =? -1); apply rk_ret; md_ok.
  Qed.

  Lemma rk_bind_avail : forall {B} garb md (o2 : B -> gzst) g (k : Z * gzst -> SMG B),
    gz_mode g = md -> (forall r, gz_mode (snd r) = md -> rk md o2 (k r)) ->
    rk md o2 (ZIface.sbind (GzReadM.gz_avail_m strerr (@gzerr) (ZHooksS.hooksS garb) g) k).
  Proof using ER.
    intros B garb md o2 g k M Hk. eapply rk_bind; [| exact Hk].
    apply (rk_md md (gz_mode g)); [exact (avail_rk garb g) | exact M].
  Qed.

   
  Lemma inf_reset_rk : forall garb g, rk (gz_mode g) (fun g' => g') (GzReadM.gz_inf_reset (ZHooksS.hooksS garb) g).
  Proof.
    intros garb g. unfold GzReadM.gz_inf_reset.
    destruct (gz_strm g); try (apply rk_ret; md_ok).
    apply rk_bind_s; [apply sr_resetH| intros [[st' z'] rc]]. apply rk_ret; md_ok.
  Qed.
  Lemma rk_bind_ireset : forall {B} garb md (o2 : B -> gzst) g (k : gzst -> SMG B),
    gz_mode g = md -> (forall g', gz_mode g' = md -> rk md o2 (k g')) ->
    rk md o2 (ZIface.sbind (GzReadM.gz_inf_reset (ZHooksS.hooksS garb) g) k).
  Proof.
    intros B garb md o2 g k M Hk. eapply rk_bind; [| exact Hk].
    apply (rk_md md (gz_mode g)); [exact (inf_reset_rk garb g) | exact M].
  Qed.
  Lemma free_opt_sr : forall garb b, sr (GzReadM.gz_free_opt (ZHooksS.hooksS garb) b).
  Proof. intros garb b. destruct b as [b|]; [apply sr_free | apply sr_ret]. Qed.

  #[local] Ltac md_ok2 := cbn [fst snd] in *; cbn;
    first [reflexivity | assumption | congruence
          | (repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; cbn;
             first [reflexivity | assumption | congruence])].
  #[local] Ltac rk_go :=
    repeat (cbv beta iota zeta;
      match goal with
      | |- rk _ _ (ZIface.sret _) => apply rk_ret; md_ok2
      | |- rk _ _ (ZIface.sbind (ZIface.sret _) _) => apply rk_bind_ret
      | |- rk _ _ (ZIface.sbind (ZHooksS.gh_read _ _ _) _) => apply rk_bind_s; [apply sr_read | intros ?]
      | |- rk _ _ (ZIface.sbind (ZHooksS.gh_errno _) _) => apply rk_bind_s; [apply sr_errno | intros ?]
      | |- rk _ _ (ZIface.sbind (ZHooksS.gh_set_errno _ _) _) => apply rk_bind_s; [apply sr_set_errno | intros ?]
      | |- rk _ _ (ZIface.sbind (ZHooksS.gh_malloc _ _) _) => apply rk_bind_s; [apply sr_malloc | intros ?]
      | |- rk _ _ (ZIface.sbind (ZHooksS.gh_free _ _) _) => apply rk_bind_s; [apply sr_free | intros ?]
      | |- rk _ _ (ZIface.sbind (GzReadM.gz_free_opt _ _) _) => apply rk_bind_s; [apply free_opt_sr | intros ?]
      | |- rk _ _ (ZIface.sbind (Inflate.inflateInit2_m _ _ _ _) _) => apply rk_bind_s; [apply sr_init2 | intros ?]
      | |- rk _ _ (ZIface.sbind (InflateHead.inflate_hm _ _ _ _ _ _) _) => apply rk_bind_s; [apply sr_hm | intros ?]
      | |- rk _ _ (ZIface.sbind (gzerr _ _ _ _) _) => apply rk_bind_er; [md_ok2 | intros ? ?]
      | |- rk _ _ (ZIface.sbind (GzReadM.gz_avail_m _ _ _ _) _) => apply rk_bind_avail; [md_ok2 | intros ? ?]
      | |- rk _ _ (ZIface.sbind (GzReadM.gz_load_m _ _ _ _ _) _) => apply rk_bind_load; [md_ok2 | intros ? ?]
      | |- rk _ _ (ZIface.sbind (GzReadM.gz_inf_reset _ _) _) => apply rk_bind_ireset; [md_ok2 | intros ? ?]
      | |- rk _ _ (ZIface.sbind (match ?x with _ => _ end) _) => destruct x
      | |- rk _ _ (match ?x with _ => _ end) => destruct x
      end).

  Lemma look_alloc_rk : forall garb g,
    rk (gz_mode g) snd (GzReadM.gz_look_alloc (@gzerr) (ZHooksS.hooksS garb) g).
  Proof using ER. intros garb g. unfold GzReadM.gz_look_alloc. rk_go. Qed.

  Lemma look_rk : forall garb g, rk (gz_mode g) snd (GzReadM.gz_look_m strerr (@gzerr) (ZHooksS.hooksS garb) g).
  Proof using ER.
    intros garb g. unfold GzReadM.gz_look_m.
    eapply rk_bind; [apply look_alloc_rk| intros [ok g1] M1]. cbn [snd] in M1. rk_go.
  Qed.

  Lemma decomp_loop_rk : forall garb fuel had ret acc g,
    rk (gz_mode g) snd (GzReadM.gz_decomp_loop strerr (@gzerr) (ZHooksS.hooksS garb) fuel had ret acc g).
  Proof using ER.
    intros garb fuel. induction fuel as [|f IH]; intros had ret acc g; cbn [GzReadM.gz_decomp_loop];
      [apply rk_ret; md_ok2|].
    rk_go. all: eapply rk_md; [apply IH | md_ok2].
  Qed.

  Lemma decomp_rk : forall garb fuel g tgt n,
    rk (gz_mode g) snd (GzReadM.gz_decomp_m strerr (@gzerr) (ZHooksS.hooksS garb) fuel g tgt n).
  Proof using ER.
    intros garb fuel g tgt n. unfold GzReadM.gz_decomp_m.
    eapply rk_bind; [apply decomp_loop_rk| intros [[ret bytes] g1] M1]. cbn [snd] in M1. rk_go.
  Qed.
End ReadKeep1.

 
Lemma rd_look_runkeep : forall strerr g,
  SysReach.gz_runkeep (gz_mode g) snd (fun hk => GzReadFuel.rd_look strerr hk g).
Proof.
  intros strerr g. apply runkeep_of_rk. intros garb.
  exact (look_rk strerr (@GzErrorS.gz_error_h) SysReach.gz_runkeep_gz_error_h garb g).
Qed.
Lemma rd_decomp_runkeep : forall strerr f g tgt n,
  SysReach.gz_runkeep (gz_mode g) snd (fun hk => GzReadFuel.rd_decomp strerr f hk g tgt n).
Proof.
  intros strerr f g tgt n. apply runkeep_of_rk. intros garb.
  exact (decomp_rk strerr (@GzErrorS.gz_error_h) SysReach.gz_runkeep_gz_error_h garb f g tgt n).
Qed.

 
Section ReadKeep2.
  Variable strerr : Z -> list Z.
  Variable gzerr : forall {G : Type}, ZHooksS.gzhooks G -> gzst -> Z -> option (list Z) -> ZIface.SM G gzst.
  Variable look : forall {G : Type}, ZHooksS.gzhooks G -> gzst -> ZIface.SM G (Z * gzst).
  Variable decomp : forall {G : Type}, ZHooksS.gzhooks G -> gzst -> GzReadM.gz_target -> Z -> ZIface.SM G (Z * list Z * gzst).
  Hypothesis ER : forall g e msg, SysReach.gz_runkeep (gz_mode g) (fun g' => g') (fun hk => gzerr hk g e msg).
  Hypothesis LK : forall g, SysReach.gz_runkeep (gz_mode g) snd (fun hk => look hk g).
  Hypothesis DC : forall g tgt n, SysReach.gz_runkeep (gz_mode g) snd (fun hk => decomp hk g tgt n).

  Lemma rb_er : forall {B} garb md (o2 : B -> gzst) g e msg (k : gzst -> SMG B),
    gz_mode g = md -> (forall g', gz_mode g' = md -> rk md o2 (k g')) ->
    rk md o2 (ZIface.sbind (gzerr (ZHooksS.hooksS garb) g e msg) k).
  Proof using ER. intros B garb md o2 g e msg k M Hk. exact (@rk_bind_er (@gzerr) ER B garb md o2 g e msg k M Hk). Qed.
  Lemma rb_load : forall {B} garb md (o2 : B -> gzst) g len (k : Z * list Z * gzst -> SMG B),
    gz_mode g = md -> (forall r, gz_mode (snd r) = md -> rk md o2 (k r)) ->
    rk md o2 (ZIface.sbind (GzReadM.gz_load_m strerr (@gzerr) (ZHooksS.hooksS garb) g len) k).
  Proof using ER.
    intros B garb md o2 g len k M Hk. exact (@rk_bind_load strerr (@gzerr) ER B garb md o2 g len k M Hk).
  Qed.
  Lemma rb_look : forall {B} garb md (o2 : B -> gzst) g (k : Z * gzst -> SMG B),
    gz_mode g = md -> (forall r, gz_mode (snd r) = md -> rk md o2 (k r)) ->
    rk md o2 (ZIface.sbind (look (ZHooksS.hooksS garb) g) k).
  Proof using LK.
    intros B garb md o2 g k M Hk. eapply rk_bind; [| exact Hk].
    apply (rk_md md (gz_mode g)); [exact (rk_of_runkeep _ _ _ (LK g) garb) | exact M].
  Qed.
  Lemma rb_decomp : forall {B} garb md (o2 : B -> gzst) g tgt n (k : Z * list Z * gzst -> SMG B),
    gz_mode g = md -> (forall r, gz_mode (snd r) = md -> rk md o2 (k r)) ->
    rk md o2 (ZIface.sbind (decomp (ZHooksS.hooksS garb) g tgt n) k).
  Proof using DC.
    intros B garb md o2 g tgt n k M Hk. eapply rk_bind; [| exact Hk].
    apply (rk_md md (gz_mode g)); [exact (rk_of_runkeep _ _ _ (DC g tgt n) garb) | exact M].
  Qed.

  #[local] Ltac md_ok3 := cbn [fst snd] in *; cbn;
    first [reflexivity | assumption | congruence
          | (repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; cbn;
             first [reflexivity | assumption | congruence])].
  #[local] Ltac rk_go3 :=
    repeat (cbv beta iota zeta;
      match goal with
      | |- rk _ _ (ZIface.sret _) => apply rk_ret; md_ok3
      | |- rk _ _ (ZIface.sbind (ZIface.sret _) _) => apply rk_bind_ret
      | |- rk _ _ (ZIface.sbind (ZHooksS.gh_errno _) _) => apply rk_bind_s; [apply sr_errno | intros ?]
      | |- rk _ _ (ZIface.sbind (gzerr _ _ _ _) _) => apply rb_er; [md_ok3 | intros ? ?]
      | |- rk _ _ (ZIface.sbind (GzReadM.gz_load_m _ _ _ _ _) _) => apply rb_load; [md_ok3 | intros ? ?]
      | |- rk _ _ (ZIface.sbind (look _ _) _) => apply rb_look; [md_ok3 | intros ? ?]
      | |- rk _ _ (ZIface.sbind (decomp _ _ _ _) _) => apply rb_decomp; [md_ok3 | intros ? ?]
      | |- rk _ _ (ZIface.sbind (match ?x with _ => _ end) _) => destruct x
      | |- rk _ _ (match ?x with _ => _ end) => destruct x
      end).

  Lemma fetch_loop_rk : forall garb fuel g,
    rk (gz_mode g) snd (GzReadM.gz_fetch_loop strerr (@gzerr) (@look) (@decomp) (ZHooksS.hooksS garb) fuel g).
  Proof using ER LK DC.
    intros garb fuel. induction fuel as [|f IH]; intros g; cbn [GzReadM.gz_fetch_loop]; [apply rk_ret; md_ok3|].
    rk_go3. all: eapply rk_md; [apply IH | md_ok3].
  Qed.
  Lemma fetch_rk : forall garb fuel g,
    rk (gz_mode g) snd (GzReadM.gz_fetch_m strerr (@gzerr) (@look) (@decomp) (ZHooksS.hooksS garb) fuel g).
  Proof using ER LK DC. intros garb fuel g. unfold GzReadM.gz_fetch_m. rk_go3. all: apply fetch_loop_rk. Qed.
  Lemma rb_fetch : forall {B} garb md (o2 : B -> gzst) fuel g (k : Z * gzst -> SMG B),
    gz_mode g = md -> (forall r, gz_mode (snd r) = md -> rk md o2 (k r)) ->
    rk md o2 (ZIface.sbind (GzReadM.gz_fetch_m strerr (@gzerr) (@look) (@decomp) (ZHooksS.hooksS garb) fuel g) k).
  Proof using ER LK DC.
    intros B garb md o2 fuel g k M Hk. eapply rk_bind; [| exact Hk].
    apply (rk_md md (gz_mode g)); [exact (fetch_rk garb fuel g) | exact M].
  Qed.

  Lemma skip_loop_rk : forall garb fuel ffuel g,
    rk (gz_mode g) snd (GzReadM.gz_skip_loop strerr (@gzerr) (@look) (@decomp) (ZHooksS.hooksS garb) fuel ffuel g).
  Proof using ER LK DC.
    intros garb fuel ffuel. induction fuel as [|f IH]; intros g; cbn [GzReadM.gz_skip_loop]; [apply rk_ret; md_ok3|].
    rk_go3.
    all: first [ (apply rb_fetch; [md_ok3 | intros ? ?]; rk_go3) | idtac ].
    all: eapply rk_md; [apply IH | md_ok3].
  Qed.
  Lemma skip_rk : forall garb fuel ffuel g,
    rk (gz_mode g) snd (GzReadM.gz_skip_m strerr (@gzerr) (@look) (@decomp) (ZHooksS.hooksS garb) fuel ffuel g).
  Proof using ER LK DC. intros garb fuel ffuel g. unfold GzReadM.gz_skip_m. apply skip_loop_rk. Qed.

  Lemma read_loop_rk : forall garb fuel ffuel len acc g,
    rk (gz_mode g) snd (GzReadM.gz_read_loop strerr (@gzerr) (@look) (@decomp) (ZHooksS.hooksS garb) fuel ffuel len acc g).
  Proof using ER LK DC.
    intros garb fuel ffuel. induction fuel as [|f IH]; intros len acc g; cbn [GzReadM.gz_read_loop];
      [apply rk_ret; md_ok3|].
    rk_go3.
    all: first [ (apply rb_fetch; [md_ok3 | intros ? ?]; rk_go3) | idtac ].
    all: eapply rk_md; [apply IH | md_ok3].
  Qed.

  Lemma read_rk : forall garb fuel sfuel ffuel len g,
    rk (gz_mode g) snd (GzReadM.gz_read_m strerr (@gzerr) (@look) (@decomp) (ZHooksS.hooksS garb) fuel sfuel ffuel len g).
  Proof using ER LK DC.
    intros garb fuel sfuel ffuel len g. unfold GzReadM.gz_read_m. rk_go3.
    all: first [ (eapply rk_bind; [eapply rk_md; [apply skip_rk | md_ok3] | intros ? ?]; rk_go3) | idtac ].
    all: eapply rk_bind; [eapply rk_md; [apply read_loop_rk | md_ok3] | intros ? ?]; rk_go3.
  Qed.

  Lemma gzread_rk : forall garb fuel sfuel ffuel len g,
    rk (gz_mode g) snd (GzReadM.gzread_m strerr (@gzerr) (@look) (@decomp) (ZHooksS.hooksS garb) fuel sfuel ffuel len g).
  Proof using ER LK DC.
    intros garb fuel sfuel ffuel len g. unfold GzReadM.gzread_m. rk_go3.
    all: eapply rk_bind; [eapply rk_md; [apply read_rk | md_ok3] | intros ? ?]; rk_go3.
  Qed.

   
  Lemma gz_fetch_m_runkeep : forall fuel g,
    SysReach.gz_runkeep (gz_mode g) snd (fun hk => GzReadM.gz_fetch_m strerr (@gzerr) (@look) (@decomp) hk fuel g).
  Proof using ER LK DC. intros fuel g. apply runkeep_of_rk. intros garb. exact (fetch_rk garb fuel g). Qed.
  Lemma gz_skip_m_runkeep : forall sfuel ffuel g,
    SysReach.gz_runkeep (gz_mode g) snd (fun hk => GzReadM.gz_skip_m strerr (@gzerr) (@look) (@decomp) hk sfuel ffuel g).
  Proof using ER LK DC. intros sfuel ffuel g. apply runkeep_of_rk. intros garb. exact (skip_rk garb sfuel ffuel g). Qed.
  Lemma gz_read_m_runkeep : forall fuel sfuel ffuel len g,
    SysReach.gz_runkeep (gz_mode g) snd
      (fun hk => GzReadM.gz_read_m strerr (@gzerr) (@look) (@decomp) hk fuel sfuel ffuel len g).
  Proof using ER LK DC.
    intros fuel sfuel ffuel len g. apply runkeep_of_rk. intros garb. exact (read_rk garb fuel sfuel ffuel len g).
  Qed.
  Lemma gzread_m_runkeep : forall fuel sfuel ffuel len g,
    SysReach.gz_runkeep (gz_mode g) snd
      (fun hk => GzReadM.gzread_m strerr (@gzerr) (@look) (@decomp) hk fuel sfuel ffuel len g).
  Proof using ER LK DC.
    intros fuel sfuel ffuel len g. apply runkeep_of_rk. intros garb. exact (gzread_rk garb fuel sfuel ffuel len g).
  Qed.
End ReadKeep2.

 
Lemma gz_fetch_m_runkeep_rd : forall strerr f fuel g,
  SysReach.gz_runkeep (gz_mode g) snd
    (fun hk => GzReadM.gz_fetch_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f)
                 hk fuel g).
Proof.
  intros strerr f. exact (gz_fetch_m_runkeep strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
                            (@GzReadFuel.rd_decomp strerr f) SysReach.gz_runkeep_gz_error_h (rd_look_runkeep strerr)
                            (rd_decomp_runkeep strerr f)).
Qed.
Lemma gz_skip_m_runkeep_rd : forall strerr f sfuel ffuel g,
  SysReach.gz_runkeep (gz_mode g) snd
    (fun hk => GzReadM.gz_skip_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f)
                 hk sfuel ffuel g).
Proof.
  intros strerr f. exact (gz_skip_m_runkeep strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
                            (@GzReadFuel.rd_decomp strerr f) SysReach.gz_runkeep_gz_error_h (rd_look_runkeep strerr)
                            (rd_decomp_runkeep strerr f)).
Qed.
Lemma gz_read_m_runkeep_rd : forall strerr f fuel sfuel ffuel len g,
  SysReach.gz_runkeep (gz_mode g) snd
    (fun hk => GzReadM.gz_read_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f)
                 hk fuel sfuel ffuel len g).
Proof.
  intros strerr f. exact (gz_read_m_runkeep strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
                            (@GzReadFuel.rd_decomp strerr f) SysReach.gz_runkeep_gz_error_h (rd_look_runkeep strerr)
                            (rd_decomp_runkeep strerr f)).
Qed.
Lemma gzread_m_runkeep_rd : forall strerr f fuel sfuel ffuel len g,
  SysReach.gz_runkeep (gz_mode g) snd
    (fun hk => GzReadM.gzread_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f)
                 hk fuel sfuel ffuel len g).
Proof.
  intros strerr f. exact (gzread_m_runkeep strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
                            (@GzReadFuel.rd_decomp strerr f) SysReach.gz_runkeep_gz_error_h (rd_look_runkeep strerr)
                            (rd_decomp_runkeep strerr f)).
Qed.
