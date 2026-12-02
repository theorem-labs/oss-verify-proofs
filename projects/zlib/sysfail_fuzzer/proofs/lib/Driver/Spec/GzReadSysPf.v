(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState Inflate InflateSync InflateHead GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzReadCarS.
Import ListNotations.
Open Scope Z_scope.

 
Definition sysk {A : Type} (m : ZIface.SM ZHooksS.zgS A) : Prop :=
  forall gh a gh', m gh = Prog.MRet (a, gh') -> ZHooksS.gs_sys gh' = ZHooksS.gs_sys gh.

Lemma sysk_ret : forall {A : Type} (a : A), sysk (ZIface.sret a).
Proof. intros A a gh a' gh' E. unfold ZIface.sret in E. injection E as E1 E2. rewrite <- E2. reflexivity. Qed.

Lemma sysk_bind : forall {A B : Type} (m : ZIface.SM ZHooksS.zgS A) (k : A -> ZIface.SM ZHooksS.zgS B),
  sysk m -> (forall a, sysk (k a)) -> sysk (ZIface.sbind m k).
Proof.
  intros A B m k Hm Hk gh b gh2 E. unfold ZIface.sbind in E.
  destruct (m gh) as [[a gh1]|bs k'|c|k'] eqn:E1; cbn [Prog.mbind fst snd] in E; try discriminate.
  rewrite (Hk a _ _ _ E). exact (Hm _ _ _ E1).
Qed.

Lemma sysk_tramp_alloc : forall garb req, sysk (ZHooksS.tramp_alloc req garb).
Proof.
  intros garb req gh a gh' E. unfold ZHooksS.tramp_alloc in E. cbv zeta in E.
  match type of E with context [if ?c then _ else _] => destruct c end;
    injection E as E1 E2; rewrite <- E2; reflexivity.
Qed.

Lemma sysk_tramp_free : forall b, sysk (ZHooksS.tramp_free b).
Proof. intros b gh a gh' E. unfold ZHooksS.tramp_free in E. injection E as E1 E2. rewrite <- E2. reflexivity. Qed.

Lemma sysk_zalloc : forall garb n s, sysk (ZIface.zalloc (ZHooksS.gh_z (ZHooksS.hooksS garb)) n s).
Proof. intros garb n s. exact (sysk_tramp_alloc garb (ZHooksD.req_zc n s)). Qed.

Lemma sysk_zfree : forall garb b, sysk (ZIface.zfree (ZHooksS.gh_z (ZHooksS.hooksS garb)) b).
Proof. intros garb b. exact (sysk_tramp_free b). Qed.

 
#[local] Ltac sysk_go :=
  repeat (cbv beta iota zeta;
    match goal with
    | |- sysk (ZIface.sret _) => apply sysk_ret
    | |- sysk (ZIface.sbind _ _) => apply sysk_bind
    | |- sysk (ZIface.zalloc _ _ _) => apply sysk_zalloc
    | |- sysk (ZIface.zfree _ _) => apply sysk_zfree
    | |- sysk (match ?x with _ => _ end) => destruct x
    | |- forall _, _ => intros ?
    end).

Lemma reset2_sysk : forall garb s z wb,
  sysk (Inflate.inflateReset2 InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) s z wb).
Proof. intros garb s z wb. unfold Inflate.inflateReset2. sysk_go. Qed.

Lemma init2_sysk : forall garb zc wb,
  sysk (Inflate.inflateInit2_m InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) zc wb).
Proof.
  intros garb zc wb. unfold Inflate.inflateInit2_m. sysk_go.
  all: apply reset2_sysk.
Qed.

Lemma resetH_sysk : forall garb st z,
  sysk (InflateSync.inflateResetH_m (ZHooksS.gh_z (ZHooksS.hooksS garb)) st z).
Proof. intros garb st z. unfold InflateSync.inflateResetH_m, InflateSync.inflateResetH. sysk_go. Qed.

Lemma updatewindow_sysk : forall garb s src e cp,
  sysk (Inflate.updatewindow (ZHooksS.gh_z (ZHooksS.hooksS garb)) s src e cp).
Proof. intros garb s src e cp. unfold Inflate.updatewindow. sysk_go. Qed.

Lemma leave_sysk : forall garb fl w,
  sysk (InflateHead.inf_leave_h (ZHooksS.gh_z (ZHooksS.hooksS garb)) fl w).
Proof.
  intros garb fl w. unfold InflateHead.inf_leave_h. sysk_go.
  all: apply updatewindow_sysk.
Qed.

Lemma hm_sysk : forall garb st zc fl hd,
  sysk (InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) st zc fl hd).
Proof.
  intros garb st zc fl hd. unfold InflateHead.inflate_hm. sysk_go.
  all: apply leave_sysk.
Qed.

Lemma gz_init2_sys : GzReadCarS.gz_init2_sys_stmt.
Proof. intros garb z. exact (init2_sysk garb (ZIface.mkZCall [] 0 z) 31). Qed.

Lemma gz_resetH_sys : GzReadCarS.gz_resetH_sys_stmt.
Proof. intros garb st z. exact (resetH_sysk garb st z). Qed.

Lemma gz_inflate_hm_sys : GzReadCarS.gz_inflate_hm_sys_stmt.
Proof.
  intros garb st inp left z.
  exact (hm_sysk garb st (ZIface.mkZCall inp left z) ZIface.Z_NO_FLUSH GzHeader.gz_header_zero).
Qed.
