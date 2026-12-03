(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateSync InflateHead GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState StrError GzErrorS GzReadM GzReadFuel GzRdOpsM GzGetsM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzWriteRun GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLiftSRT.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

 
Definition rq {A : Type} (Q : A -> Prop) (x : SMG A) : Prop :=
  forall gh a gh', x gh = MRet (a, gh') -> Forall ZLiftSRT.req0 (ZHooksS.gs_log gh) ->
    Forall ZLiftSRT.req0 (ZHooksS.gs_log gh') /\ Q a.

Lemma rq_ret : forall {A} (Q : A -> Prop) (a : A), Q a -> rq Q (ZIface.sret a).
Proof. intros A Q a H gh a' gh' E L. cbv [ZIface.sret] in E. injection E as <- <-. split; [exact L| exact H]. Qed.
Lemma rq_bind : forall {A B} (Q1 : A -> Prop) (Q : B -> Prop) (x : SMG A) (k : A -> SMG B),
  rq Q1 x -> (forall a, Q1 a -> rq Q (k a)) -> rq Q (ZIface.sbind x k).
Proof.
  intros A B Q1 Q x k Hx Hk gh b gh2 E L. unfold ZIface.sbind in E.
  destruct (x gh) as [[a gh1]|bs k'|c|k'] eqn:E1; cbn [mbind fst snd] in E; try discriminate.
  destruct (Hx _ _ _ E1 L) as [L1 Q1a]. exact (Hk a Q1a _ _ _ E L1).
Qed.
Lemma rq_bind_ret : forall {A B} (Q : B -> Prop) (v : A) (k : A -> SMG B), rq Q (k v) -> rq Q (ZIface.sbind (ZIface.sret v) k).
Proof. intros A B Q v k H gh b gh' E L. unfold ZIface.sbind, ZIface.sret in E. cbn [mbind fst snd] in E. exact (H _ _ _ E L). Qed.
Lemma rq_conseq : forall {A} (Q Q' : A -> Prop) (x : SMG A), rq Q x -> (forall a, Q a -> Q' a) -> rq Q' x.
Proof. intros A Q Q' x H HQ gh a gh' E L. destruct (H _ _ _ E L) as [L' Qa]. exact (conj L' (HQ a Qa)). Qed.
Lemma rq_true : forall {A} (Q : A -> Prop) (x : SMG A), rq (fun _ => True) x -> (forall a, Q a) -> rq Q x.
Proof. intros A Q x H HQ. eapply rq_conseq; [exact H| intros a _; exact (HQ a)]. Qed.

 
Lemma rq_tramp_alloc : forall req garb, 0 <= req -> rq (fun _ => True) (ZHooksS.tramp_alloc req garb).
Proof.
  intros req garb Hr gh a gh' E L. unfold ZHooksS.tramp_alloc in E.
  match type of E with (if ?c then _ else _) = _ => destruct c end;
    injection E as <- <-; cbn [ZHooksS.gs_log ZHooksS.gs_with]; split; try exact I; constructor; first [exact I| exact Hr| exact L].
Qed.
Lemma rq_malloc : forall garb n, 0 <= n -> rq (fun _ => True) (ZHooksS.gh_malloc (ZHooksS.hooksS garb) n).
Proof. intros garb n H. exact (rq_tramp_alloc n garb H). Qed.
Lemma rq_zalloc : forall garb i s, rq (fun _ => True) (ZIface.zalloc (ZHooksS.gh_z (ZHooksS.hooksS garb)) i s).
Proof.
  intros garb i s. apply rq_tramp_alloc. unfold ZHooksD.req_zc, ZIface.mul32, ZIface.wrap32.
  apply Z.land_nonneg. right. lia.
Qed.
Lemma rq_tramp_free : forall b, rq (fun _ => True) (ZHooksS.tramp_free b).
Proof.
  intros b gh a gh' E L. unfold ZHooksS.tramp_free in E. injection E as <- <-. cbn [ZHooksS.gs_log ZHooksS.gs_with].
  split; [constructor; [exact I| exact L]| exact I].
Qed.
Lemma rq_free : forall garb b, rq (fun _ => True) (ZHooksS.gh_free (ZHooksS.hooksS garb) b).
Proof. intros garb b. exact (rq_tramp_free b). Qed.
Lemma rq_zfree : forall garb b, rq (fun _ => True) (ZIface.zfree (ZHooksS.gh_z (ZHooksS.hooksS garb)) b).
Proof. intros garb b. exact (rq_tramp_free b). Qed.
Lemma rq_read : forall garb fd n, rq (fun _ => True) (ZHooksS.gh_read (ZHooksS.hooksS garb) fd n).
Proof.
  intros garb fd n gh a gh' E L. cbn [ZHooksS.gh_read ZHooksS.hooksS] in E. unfold ZHooksS.sys_read_step in E.
  destruct (SysState.sys_read _ _ _ _ _) as [[[r e'] bs] s'] in E. injection E as <- <-.
  cbn [ZHooksS.gs_log ZHooksS.gs_with]. split; [exact L| exact I].
Qed.
Lemma rq_errno : forall garb, rq (fun _ => True) (ZHooksS.gh_errno (ZHooksS.hooksS garb)).
Proof. intros garb gh a gh' E L. cbn [ZHooksS.gh_errno ZHooksS.hooksS] in E. injection E as <- <-. split; [exact L| exact I]. Qed.
Lemma rq_set_errno : forall garb v, rq (fun _ => True) (ZHooksS.gh_set_errno (ZHooksS.hooksS garb) v).
Proof.
  intros garb v gh a gh' E L. cbn [ZHooksS.gh_set_errno ZHooksS.hooksS] in E. injection E as <- <-.
  cbn [ZHooksS.gs_log ZHooksS.gs_with]. split; [exact L| exact I].
Qed.

 
Ltac qof T :=
  lazymatch T with
  | gzst => constr:(fun g : gzst => 0 <= gz_want g)
  | prod _ gzst => constr:(fun r : T => 0 <= gz_want (snd r))
  | _ => constr:(fun _ : T => True)
  end.

Lemma want_error_m : forall g err msg al, gz_want (gz_error_m g err msg al) = gz_want g.
Proof.
  intros g err msg al. unfold gz_error_m. destruct msg as [s|]; [| reflexivity].
  destruct (err =? Z_MEM_ERROR); [reflexivity|]. destruct al; reflexivity.
Qed.

 
Ltac rq_close :=
  cbv beta in *; cbn [fst snd] in *;
  repeat (cbn in *;
          match goal with
          | |- context [gz_want (gz_error_m _ _ _ _)] => rewrite want_error_m
          | |- context [gz_want (if ?c then _ else _)] => destruct c
          | |- context [gz_want (match ?c with _ => _ end)] => destruct c
          end);
  cbn in *; first [exact I | assumption | lia].

 
Ltac rq_go leaf :=
  repeat (cbv beta iota zeta;
    first
    [ leaf
    | match goal with
      | |- rq _ (ZIface.sret _) => apply rq_ret; rq_close
      | |- rq _ (ZIface.sbind (ZIface.sret _) _) => apply rq_bind_ret
      | |- rq _ (@ZIface.sbind _ ?A _ _ _) => let Q1 := qof A in apply (rq_bind Q1); [| intros ?a ?Ha]
      | |- rq _ (ZIface.zalloc _ _ _) => apply rq_true; [apply rq_zalloc| intros; exact I]
      | |- rq _ (ZIface.zfree _ _) => apply rq_true; [apply rq_zfree| intros; exact I]
      | |- rq _ (ZHooksS.gh_read _ _ _) => apply rq_true; [apply rq_read| intros; exact I]
      | |- rq _ (ZHooksS.gh_errno _) => apply rq_true; [apply rq_errno| intros; exact I]
      | |- rq _ (ZHooksS.gh_set_errno _ _) => apply rq_true; [apply rq_set_errno| intros; exact I]
      | |- rq _ (ZHooksS.gh_free _ _) => apply rq_true; [apply rq_free| intros; exact I]
      | |- rq _ (ZHooksS.gh_malloc _ _) => apply rq_true; [apply rq_malloc; rq_close| intros; exact I]
      | |- rq _ (match ?x with _ => _ end) => destruct x
      end ]).
Ltac no_leaf := fail.

 
Lemma reset2_rq : forall garb s z wb,
  rq (fun _ => True) (Inflate.inflateReset2 InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) s z wb).
Proof. intros garb s z wb. unfold Inflate.inflateReset2. rq_go no_leaf. Qed.
Lemma init2_rq : forall garb zc wb,
  rq (fun _ => True) (Inflate.inflateInit2_m InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) zc wb).
Proof.
  intros garb zc wb. unfold Inflate.inflateInit2_m.
  rq_go ltac:(first [apply rq_true; [apply reset2_rq| intros; exact I]]).
Qed.
Lemma resetH_rq : forall garb st z,
  rq (fun _ => True) (InflateSync.inflateResetH_m (ZHooksS.gh_z (ZHooksS.hooksS garb)) st z).
Proof. intros garb st z. unfold InflateSync.inflateResetH_m, InflateSync.inflateResetH. rq_go no_leaf. Qed.
Lemma updatewindow_rq : forall garb s src e cp,
  rq (fun _ => True) (Inflate.updatewindow (ZHooksS.gh_z (ZHooksS.hooksS garb)) s src e cp).
Proof. intros garb s src e cp. unfold Inflate.updatewindow. rq_go no_leaf. Qed.
Lemma leave_rq : forall garb fl w, rq (fun _ => True) (InflateHead.inf_leave_h (ZHooksS.gh_z (ZHooksS.hooksS garb)) fl w).
Proof.
  intros garb fl w. unfold InflateHead.inf_leave_h.
  rq_go ltac:(first [apply rq_true; [apply updatewindow_rq| intros; exact I]]).
Qed.
Lemma hm_rq : forall garb st zc fl hd,
  rq (fun _ => True) (InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) st zc fl hd).
Proof.
  intros garb st zc fl hd. unfold InflateHead.inflate_hm.
  rq_go ltac:(first [apply rq_true; [apply leave_rq| intros; exact I]]).
Qed.

 
Lemma error_h_rq : forall garb g err msg, 0 <= gz_want g ->
  rq (fun g' => 0 <= gz_want g') (GzErrorS.gz_error_h (ZHooksS.hooksS garb) g err msg).
Proof.
  intros garb g err msg W. unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h, gz_msg_size.
  rq_go no_leaf.
Qed.

 
Section ReadRQ.
  Variable strerr : Z -> list Z.
  #[local] Abbreviation ER := (@GzErrorS.gz_error_h).

  Ltac leafE := first [ apply error_h_rq; rq_close ].

  Lemma load_loop_rq : forall garb fuel fd len acc, rq (fun _ => True) (GzReadM.gz_load_loop (ZHooksS.hooksS garb) fuel fd len acc).
  Proof.
    intros garb fuel. induction fuel as [|f IH]; intros fd len acc; cbn [GzReadM.gz_load_loop];
      rq_go ltac:(first [apply IH]).
  Qed.
  Lemma load_rq : forall garb g len, 0 <= gz_want g ->
    rq (fun r => 0 <= gz_want (snd r)) (GzReadM.gz_load_m strerr ER (ZHooksS.hooksS garb) g len).
  Proof.
    intros garb g len W. unfold GzReadM.gz_load_m.
    rq_go ltac:(first [apply rq_true; [apply load_loop_rq| intros; exact I] | leafE]).
  Qed.
  Lemma avail_rq : forall garb g, 0 <= gz_want g ->
    rq (fun r => 0 <= gz_want (snd r)) (GzReadM.gz_avail_m strerr ER (ZHooksS.hooksS garb) g).
  Proof.
    intros garb g W. unfold GzReadM.gz_avail_m.
    rq_go ltac:(first [apply load_rq; rq_close]).
  Qed.
  Lemma inf_reset_rq : forall garb g, 0 <= gz_want g ->
    rq (fun g' => 0 <= gz_want g') (GzReadM.gz_inf_reset (ZHooksS.hooksS garb) g).
  Proof.
    intros garb g W. unfold GzReadM.gz_inf_reset.
    rq_go ltac:(first [apply rq_true; [apply resetH_rq| intros; exact I]]).
  Qed.
  Lemma free_opt_rq : forall garb b, rq (fun _ => True) (GzReadM.gz_free_opt (ZHooksS.hooksS garb) b).
  Proof. intros garb b. unfold GzReadM.gz_free_opt. rq_go no_leaf. Qed.
  Lemma look_alloc_rq : forall garb g, 0 <= gz_want g ->
    rq (fun r => 0 <= gz_want (snd r)) (GzReadM.gz_look_alloc ER (ZHooksS.hooksS garb) g).
  Proof.
    intros garb g W. unfold GzReadM.gz_look_alloc.
    rq_go ltac:(first [apply rq_true; [apply init2_rq| intros; exact I]
                      | apply rq_true; [apply free_opt_rq| intros; exact I]
                      | leafE]).
    all: first [apply Z.mod_pos_bound; lia | rq_close].
  Qed.
  Lemma look_rq : forall garb g, 0 <= gz_want g ->
    rq (fun r => 0 <= gz_want (snd r)) (GzReadM.gz_look_m strerr ER (ZHooksS.hooksS garb) g).
  Proof.
    intros garb g W. unfold GzReadM.gz_look_m.
    rq_go ltac:(first [apply look_alloc_rq; rq_close | apply avail_rq; rq_close | apply inf_reset_rq; rq_close]).
  Qed.
  Lemma decomp_loop_rq : forall garb fuel had ret acc g, 0 <= gz_want g ->
    rq (fun r => 0 <= gz_want (snd r)) (GzReadM.gz_decomp_loop strerr ER (ZHooksS.hooksS garb) fuel had ret acc g).
  Proof.
    intros garb fuel. induction fuel as [|f IH]; intros had ret acc g W; cbn [GzReadM.gz_decomp_loop];
      rq_go ltac:(first [apply IH; rq_close | apply avail_rq; rq_close
                        | apply rq_true; [apply hm_rq| intros; exact I] | leafE]).
  Qed.
  Lemma decomp_rq : forall garb fuel g tgt n, 0 <= gz_want g ->
    rq (fun r => 0 <= gz_want (snd r)) (GzReadM.gz_decomp_m strerr ER (ZHooksS.hooksS garb) fuel g tgt n).
  Proof.
    intros garb fuel g tgt n W. unfold GzReadM.gz_decomp_m.
    rq_go ltac:(first [apply decomp_loop_rq; rq_close]).
  Qed.
End ReadRQ.

 
Section ReadRQ2.
  Variable strerr : Z -> list Z.
  Variable fdc : nat.
  #[local] Abbreviation ER := (@GzErrorS.gz_error_h).
  #[local] Abbreviation LK := (fun G => @GzReadFuel.rd_look strerr G).
  #[local] Abbreviation DC := (fun G => @GzReadFuel.rd_decomp strerr fdc G).

  Lemma look_rd_rq : forall garb g, 0 <= gz_want g ->
    rq (fun r => 0 <= gz_want (snd r)) (GzReadFuel.rd_look strerr (ZHooksS.hooksS garb) g).
  Proof. intros garb g W. unfold GzReadFuel.rd_look. exact (look_rq strerr garb g W). Qed.
  Lemma decomp_rd_rq : forall garb g tgt n, 0 <= gz_want g ->
    rq (fun r => 0 <= gz_want (snd r)) (GzReadFuel.rd_decomp strerr fdc (ZHooksS.hooksS garb) g tgt n).
  Proof. intros garb g tgt n W. unfold GzReadFuel.rd_decomp. exact (decomp_rq strerr garb fdc g tgt n W). Qed.

  Ltac leaf2 :=
    first [ apply error_h_rq; rq_close | apply look_rd_rq; rq_close | apply decomp_rd_rq; rq_close
          | apply load_rq; rq_close ].

  Lemma fetch_loop_rq : forall garb fuel g, 0 <= gz_want g ->
    rq (fun r => 0 <= gz_want (snd r)) (GzReadM.gz_fetch_loop strerr ER LK DC (ZHooksS.hooksS garb) fuel g).
  Proof.
    intros garb fuel. induction fuel as [|f IH]; intros g W; cbn [GzReadM.gz_fetch_loop];
      rq_go ltac:(first [leaf2 | apply IH; rq_close]).
  Qed.
  Lemma fetch_rq : forall garb fuel g, 0 <= gz_want g ->
    rq (fun r => 0 <= gz_want (snd r)) (GzReadM.gz_fetch_m strerr ER LK DC (ZHooksS.hooksS garb) fuel g).
  Proof. intros garb fuel g W. unfold GzReadM.gz_fetch_m. rq_go ltac:(first [apply fetch_loop_rq; rq_close]). Qed.
  Lemma skip_loop_rq : forall garb fuel ffuel g, 0 <= gz_want g ->
    rq (fun r => 0 <= gz_want (snd r)) (GzReadM.gz_skip_loop strerr ER LK DC (ZHooksS.hooksS garb) fuel ffuel g).
  Proof.
    intros garb fuel ffuel. induction fuel as [|f IH]; intros g W; cbn [GzReadM.gz_skip_loop];
      rq_go ltac:(first [leaf2 | apply IH; rq_close | apply fetch_rq; rq_close]).
  Qed.
  Lemma skip_rq : forall garb fuel ffuel g, 0 <= gz_want g ->
    rq (fun r => 0 <= gz_want (snd r)) (GzReadM.gz_skip_m strerr ER LK DC (ZHooksS.hooksS garb) fuel ffuel g).
  Proof. intros garb fuel ffuel g W. unfold GzReadM.gz_skip_m. exact (skip_loop_rq garb fuel ffuel g W). Qed.
  Lemma read_loop_rq : forall garb fuel ffuel len acc g, 0 <= gz_want g ->
    rq (fun r => 0 <= gz_want (snd r)) (GzReadM.gz_read_loop strerr ER LK DC (ZHooksS.hooksS garb) fuel ffuel len acc g).
  Proof.
    intros garb fuel ffuel. induction fuel as [|f IH]; intros len acc g W; cbn [GzReadM.gz_read_loop];
      rq_go ltac:(first [leaf2 | apply IH; rq_close | apply fetch_rq; rq_close]).
  Qed.
  Lemma read_rq : forall garb fuel sfuel ffuel len g, 0 <= gz_want g ->
    rq (fun r => 0 <= gz_want (snd r)) (GzReadM.gz_read_m strerr ER LK DC (ZHooksS.hooksS garb) fuel sfuel ffuel len g).
  Proof.
    intros garb fuel sfuel ffuel len g W. unfold GzReadM.gz_read_m.
    rq_go ltac:(first [apply skip_rq; rq_close | apply read_loop_rq; rq_close]).
  Qed.
  Lemma gzread_rq : forall garb fuel sfuel ffuel len g, 0 <= gz_want g ->
    rq (fun r => 0 <= gz_want (snd r)) (GzReadM.gzread_m strerr ER LK DC (ZHooksS.hooksS garb) fuel sfuel ffuel len g).
  Proof.
    intros garb fuel sfuel ffuel len g W. unfold GzReadM.gzread_m.
    rq_go ltac:(first [leaf2 | apply read_rq; rq_close]).
  Qed.

  Ltac leaf3 := first [ leaf2 | apply read_rq; rq_close | apply skip_rq; rq_close ].
  Lemma gzgetc_rq : forall garb fuel sfuel ffuel g, 0 <= gz_want g ->
    rq (fun r => 0 <= gz_want (snd r)) (GzRdOpsM.gzgetc_m strerr ER LK DC (ZHooksS.hooksS garb) fuel sfuel ffuel g).
  Proof.
    intros garb fuel sfuel ffuel g W. unfold GzRdOpsM.gzgetc_m, GzRdOpsM.gz_again_clear. rq_go leaf3.
  Qed.
  Lemma gzgetc_macro_rq : forall garb fuel sfuel ffuel g, 0 <= gz_want g ->
    rq (fun r => 0 <= gz_want (snd r)) (GzRdOpsM.gzgetc_macro_m strerr ER LK DC (ZHooksS.hooksS garb) fuel sfuel ffuel g).
  Proof.
    intros garb fuel sfuel ffuel g W. unfold GzRdOpsM.gzgetc_macro_m.
    rq_go ltac:(first [apply gzgetc_rq; rq_close]).
  Qed.
  Lemma gzfread_rq : forall garb fuel sfuel ffuel size nitems g, 0 <= gz_want g ->
    rq (fun r => 0 <= gz_want (snd r)) (GzRdOpsM.gzfread_m strerr ER LK DC (ZHooksS.hooksS garb) fuel sfuel ffuel size nitems g).
  Proof.
    intros garb fuel sfuel ffuel size nitems g W. unfold GzRdOpsM.gzfread_m, GzRdOpsM.gz_again_clear. rq_go leaf3.
  Qed.
  Lemma gzungetc_rq : forall garb sfuel ffuel c g, 0 <= gz_want g ->
    rq (fun r => 0 <= gz_want (snd r)) (GzRdOpsM.gzungetc_m strerr ER LK DC (ZHooksS.hooksS garb) sfuel ffuel c g).
  Proof.
    intros garb sfuel ffuel c g W. unfold GzRdOpsM.gzungetc_m, GzRdOpsM.gz_again_clear. rq_go leaf3.
  Qed.
  Lemma gzgets_loop_rq : forall garb fuel ffuel left acc g, 0 <= gz_want g ->
    rq (fun r => 0 <= gz_want (snd r)) (GzGetsM.gzgets_loop strerr ER LK DC (ZHooksS.hooksS garb) fuel ffuel left acc g).
  Proof.
    intros garb fuel ffuel. induction fuel as [|f IH]; intros left acc g W; cbn [GzGetsM.gzgets_loop];
      rq_go ltac:(first [leaf2 | apply IH; rq_close | apply fetch_rq; rq_close]).
  Qed.
  Lemma gzgets_rq : forall garb sfuel ffuel len g, 0 <= gz_want g ->
    rq (fun r => 0 <= gz_want (snd r)) (GzGetsM.gzgets_m strerr ER LK DC (ZHooksS.hooksS garb) sfuel ffuel len g).
  Proof.
    intros garb sfuel ffuel len g W. unfold GzGetsM.gzgets_m.
    rq_go ltac:(first [leaf3 | apply gzgets_loop_rq; rq_close]).
  Qed.
End ReadRQ2.

 
 
Lemma reqs0_of_rq : forall {A} garb (Q : A -> Prop) (m : ZHooksS.gzhooks ZHooksS.zgS -> SMG A),
  rq Q (m (ZHooksS.hooksS garb)) -> ZLiftSRT.gz_reqs0S garb m.
Proof.
  intros A garb Q m H gh a gh' L E. destruct (H gh a gh' E) as [L' _]; [rewrite L; constructor|]. exact L'.
Qed.

 
Lemma want_of_OI : forall g, OIdef.OI_D (DslZlibS.ZO_gz g) -> 0 <= gz_want g.
Proof.
  intros g H. apply OIdef.OI_D_gz in H. destruct H as (_ & [(_ & RH & _)|(_ & (WK & _) & _)] & _).
  - pose proof (GzReadM.gz_rhinv_want g RH). lia.
  - destruct WK as (_ & W & _). lia.
Qed.

#[local] Abbreviation strerr := StrError.strerror_m.



 
Definition gzread_reqs_stmt : Prop :=
  forall (fdc fuel sfuel ffuel : nat) g len, OIdef.OI_D (DslZlibS.ZO_gz g) ->
    ZLiftSRT.gz_reqs0S ZHooksD.G0 (fun hk => GzReadM.gzread_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
                                   (@GzReadFuel.rd_decomp strerr fdc) hk fuel sfuel ffuel len g).
 
Definition gzfread_reqs_stmt : Prop :=
  forall (fdc fuel sfuel ffuel : nat) g size nitems, OIdef.OI_D (DslZlibS.ZO_gz g) ->
    ZLiftSRT.gz_reqs0S ZHooksD.G0 (fun hk => GzRdOpsM.gzfread_m strerr (@GzErrorS.gz_error_h) (fun G => @GzReadFuel.rd_look strerr G)
                                   (fun G => @GzReadFuel.rd_decomp strerr fdc G) hk fuel sfuel ffuel size nitems g).
 
Definition gzgetc_reqs_stmt : Prop :=
  forall (fdc fuel sfuel ffuel : nat) g, OIdef.OI_D (DslZlibS.ZO_gz g) ->
    ZLiftSRT.gz_reqs0S ZHooksD.G0 (fun hk => GzRdOpsM.gzgetc_m strerr (@GzErrorS.gz_error_h) (fun G => @GzReadFuel.rd_look strerr G)
                                   (fun G => @GzReadFuel.rd_decomp strerr fdc G) hk fuel sfuel ffuel g).
 
Definition gzgetc_macro_reqs_stmt : Prop :=
  forall (fdc fuel sfuel ffuel : nat) g, OIdef.OI_D (DslZlibS.ZO_gz g) ->
    ZLiftSRT.gz_reqs0S ZHooksD.G0 (fun hk => GzRdOpsM.gzgetc_macro_m strerr (@GzErrorS.gz_error_h) (fun G => @GzReadFuel.rd_look strerr G)
                                   (fun G => @GzReadFuel.rd_decomp strerr fdc G) hk fuel sfuel ffuel g).
 
Definition gzungetc_reqs_stmt : Prop :=
  forall (fdc sfuel ffuel : nat) g c, OIdef.OI_D (DslZlibS.ZO_gz g) ->
    ZLiftSRT.gz_reqs0S ZHooksD.G0 (fun hk => GzRdOpsM.gzungetc_m strerr (@GzErrorS.gz_error_h) (fun G => @GzReadFuel.rd_look strerr G)
                                   (fun G => @GzReadFuel.rd_decomp strerr fdc G) hk sfuel ffuel c g).
 
Definition gzgets_reqs_stmt : Prop :=
  forall (fdc sfuel ffuel : nat) g len, OIdef.OI_D (DslZlibS.ZO_gz g) ->
    ZLiftSRT.gz_reqs0S ZHooksD.G0 (fun hk => GzGetsM.gzgets_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
                                   (@GzReadFuel.rd_decomp strerr fdc) hk sfuel ffuel len g).

Theorem gzread_reqs : gzread_reqs_stmt.
Proof.
  intros fdc fuel sfuel ffuel g len H. eapply reqs0_of_rq.
  exact (gzread_rq strerr fdc ZHooksD.G0 fuel sfuel ffuel len g (want_of_OI g H)).
Qed.
Theorem gzfread_reqs : gzfread_reqs_stmt.
Proof.
  intros fdc fuel sfuel ffuel g size nitems H. eapply reqs0_of_rq.
  exact (gzfread_rq strerr fdc ZHooksD.G0 fuel sfuel ffuel size nitems g (want_of_OI g H)).
Qed.
Theorem gzgetc_reqs : gzgetc_reqs_stmt.
Proof.
  intros fdc fuel sfuel ffuel g H. eapply reqs0_of_rq.
  exact (gzgetc_rq strerr fdc ZHooksD.G0 fuel sfuel ffuel g (want_of_OI g H)).
Qed.
Theorem gzgetc_macro_reqs : gzgetc_macro_reqs_stmt.
Proof.
  intros fdc fuel sfuel ffuel g H. eapply reqs0_of_rq.
  exact (gzgetc_macro_rq strerr fdc ZHooksD.G0 fuel sfuel ffuel g (want_of_OI g H)).
Qed.
Theorem gzungetc_reqs : gzungetc_reqs_stmt.
Proof.
  intros fdc sfuel ffuel g c H. eapply reqs0_of_rq.
  exact (gzungetc_rq strerr fdc ZHooksD.G0 sfuel ffuel c g (want_of_OI g H)).
Qed.
Theorem gzgets_reqs : gzgets_reqs_stmt.
Proof.
  intros fdc sfuel ffuel g len H. eapply reqs0_of_rq.
  exact (gzgets_rq strerr fdc ZHooksD.G0 sfuel ffuel len g (want_of_OI g H)).
Qed.
