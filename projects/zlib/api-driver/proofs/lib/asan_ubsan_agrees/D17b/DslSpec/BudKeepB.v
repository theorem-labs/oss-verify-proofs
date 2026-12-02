(*         (C, the arm budget;                    ): the deflate arms that need no stream fact keep the budget, one frame
   up. want_def hands out a stream inside the budget (one of the state's, or a fresh one: measure 0); every store of a def
   stream then stores a stream inside it, by BudApi: def_new 3, tune 5, setdict 6, getdict 7, header 8, prime 9, query 11,
   copy 12, reset 13. (params 4 and push 10 read C' and need the stream's facts: BudKeepC.) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2.
Import -(notations) ZIface DeflateState InflateState Deflate DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsGen. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import BudApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export BudKeepA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section DefOps.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation MD := (DslMonad.MD St ptr zt zobj).
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation KILLD := (z_killD (zkillD_def dmalloc dfree) (zkillD_inf dmalloc dfree)).
  #[local] Abbreviation ZS := (z_stepD_all dmalloc dfree get_so set_so).

  Lemma dT_pre_and : forall {A} (m : MD A) (P : DS -> Prop) (C : Prop) Q, (C -> dT P m Q) -> dT (fun d => P d /\ C) m Q.
  Proof. intros A m P C Q H d s [HP HC]. exact (H HC d s HP). Qed.

  Lemma dT_hget_val : forall B kind, dT (dbud B) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hget (St:=St) (ptr:=ptr) Lz kind)
    (fun g d => dbud B d /\ match g with Some (slot, e) => nthN slot (d_h d) h_empty = e | None => True end).
  Proof.
    intros B kind. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hget. eapply dT_bind; [apply KR_dbud, KH_KR, KH_choice| intros start].
    apply dT_pure. intros d Bd. destruct (hscan _ _ _ _ _ _); cbn; auto.
  Qed.

  Lemma dT_zlift_val : forall {A} req garb (m : zhooks zghost -> SM zghost A) (R : A -> Prop) B,
    (forall t sc cf a g', m (hooksD req garb) (mkG t sc cf []) = Prog.MRet (a, g') -> R a) ->
    dT (dbud B) (ZHooksD.zliftD dmalloc dfree req garb m) (fun a d => dbud B d /\ R a).
  Proof.
    intros A req garb m R B HR. unfold ZHooksD.zliftD, DslPrimD.ret, DslPrimD.modify.
    apply dT_at. intros d0 B0.
    eapply (dT_bind _ _ _ (fun d1 d => d1 = d0 /\ d = d0)); [apply dT_get; intros d ->; split; reflexivity| intros d1].
    apply dT_at. intros d2 [-> ->].
    destruct (m _ _) as [[a g]|bs k|code|k] eqn:E; [| apply dT_unr ..].
    apply (dT_conseq _ (dbud B) _ (fun a0 d => dbud B d /\ R a0)); [| intros d Ed; subst d; exact B0| auto].
    eapply dT_bind; [apply (KR_dbud _ B (KH_KR _ (KH_replay dmalloc dfree _)))| intros ?].
    eapply (dT_bind _ _ _ (fun _ => dbud B)); [apply dT_modify; intros d Bd; eapply dbud_eqh; [exact Bd| reflexivity]| intros ?].
    apply dT_ret. intros d Bd. split; [exact Bd| exact (HR _ _ _ _ _ E)].
  Qed.

  Lemma dT_hput_bnd : forall B kind p n, (forall z ds, p = Some (ZO_def z ds) -> sp3 ds <= B) ->
    dT (dbud B) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput (St:=St) Lz KILLD kind p n) (fun _ => dbud B).
  Proof.
    intros B kind p n Hp. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput, DslPrimD.ret, DslPrimD.modify.
    eapply dT_bind; [apply KR_dbud, KH_KR, KH_choice| intros slot].
    eapply dT_bind; [apply KR_dbud, KR_hclear| intros ?].
    eapply (dT_bind _ _ _ (fun _ => dbud B)); [| intros ?; apply dT_ret; auto].
    apply dT_modify. intros d Bd. apply dbud_set; [exact Bd|]. cbn. intros z ds E. exact (Hp z ds E).
  Qed.

  Lemma dT_hstore_bnd : forall B slot kind p n, (forall z ds, p = ZO_def z ds -> sp3 ds <= B) ->
    dT (dbud B) (hstore (St:=St) (ptr:=ptr) slot kind p n) (fun _ => dbud B).
  Proof.
    intros B slot kind p n Hp. unfold hstore, DslPrimD.modify. apply dT_modify. intros d Bd.
    apply dbud_set; [exact Bd|]. cbn. intros z ds E. injection E as E. exact (Hp z ds E).
  Qed.

  (** want_def's answer: a stream inside the budget *)
  Definition WB (B : Z) (w : option defh) : Prop :=
    match w with Some (_, _, _, ds) => sp3 ds <= B | None => True end.

  Lemma dT_want_def : forall B, 0 <= B ->
    dT (dbud B) (want_def dmalloc dfree get_so set_so) (fun w d => dbud B d /\ WB B w).
  Proof.
    intros B HB. unfold want_def, DslPrimD.ret, znote. cbv zeta.
    eapply dT_bind; [apply dT_hget_val| intros g]. destruct g as [[slot e]|].
    - apply dT_at. intros d0 [Bd Es]. destruct (h_p e) as [[bs|bs|z ds|z st]|] eqn:He;
        apply dT_ret; intros d Ed; subst d; split; try exact Bd; cbn; try exact I.
      subst e. exact (Bd slot z ds He).
    - apply dT_pre_and. intros _.
      eapply dT_bind; [apply KR_dbud, KH_KR, KH_zalloc| intros ok]. destruct (negb ok); [apply dT_ret; cbn; auto|].
      repeat (eapply dT_bind; [apply KR_dbud, KH_KR, KH_choice| intros ?]).
      eapply dT_bind; [eapply (dT_zlift_val _ _ _ (fun a => forall ds, fst a = Some ds -> sp3 ds = 0)); intros xt xsc xcf xa xg xE xds; exact (init2_sp3 xt xsc xcf _ _ _ _ _ _ xa xg xds xE)| intros r].
      apply dT_pre_and. intros Hr. destruct r as [os zr]. cbn [fst] in Hr.
      eapply dT_bind; [apply KR_dbud, KH_KR, KH_note| intros ?].
      destruct os as [ds|]; [| apply dT_ret; cbn; auto]. destruct (zr_rc zr =? Z_OK); [| apply dT_ret; cbn; auto].
      pose proof (Hr ds eq_refl) as H0.
      eapply dT_bind; [apply dT_hput_bnd; intros z' ds' E; injection E as _ <-; lia| intros slot].
      apply dT_ret. intros d Bd. split; [exact Bd| cbn; lia].
  Qed.

  (** a zmodel call's answer: a stream it returns is inside [X] (deflateInit2_: measure 0; deflateCopy: the source's) *)
  Definition zres {R} (X : Z) (a : option deflate_state * R) : Prop := forall ds', fst a = Some ds' -> sp3 ds' <= X.

  (** a stored stream's measure, from the API call that made it (BudApi) and want_def's bound *)
  Ltac kb_bound :=
    repeat match goal with
           | Heq : (if ?b then _ else _) = _ |- _ => destruct b
           | Heq : (match ?e with (_, _) => _ end) = _ |- _ => destruct e as [? ?] eqn:?
           | Heq : (_, _) = (_, _) |- _ => injection Heq; clear Heq; intros; subst
           | H : zres ?X (Some ?ds, ?r) |- _ => pose proof (H ds eq_refl); clear H
           end;
    repeat match goal with
           | Heq : deflateTune_m ?s ?a ?b ?c ?e = (?x, _) |- _ =>
               pose proof (tune_sp3 s a b c e) as ?; rewrite Heq in *; cbn [fst] in *; clear Heq
           | Heq : deflateSetHeader_m ?s ?h = (?x, _) |- _ =>
               pose proof (sethdr_sp3 s h) as ?; rewrite Heq in *; cbn [fst] in *; clear Heq
           | Heq : deflatePrime_m ?s ?b ?v = (?x, _) |- _ =>
               pose proof (prime_sp3 s b v) as ?; rewrite Heq in *; cbn [fst] in *; clear Heq
           | Heq : deflateResetKeep_m ?s ?zc = (?x, _) |- _ =>
               pose proof (resetkeep_sp3 s zc) as ?; rewrite Heq in *; cbn [fst] in *; clear Heq
           | Heq : deflateReset_m ?s ?zc = (?x, _) |- _ =>
               pose proof (reset_sp3 s zc) as ?; rewrite Heq in *; cbn [fst] in *; clear Heq
           | Heq : deflateSetDictionary_m ?s ?zc ?dd = (?x, _) |- _ =>
               pose proof (setdict_sp3 s zc dd) as ?; rewrite Heq in *; cbn [fst] in *; clear Heq
           (* zlib 1.4 (      ,           ): the rows the arms run at 1.4 (BudApi's 1.4 block) *)
           | Heq : Api14.deflatePrime14_m ?s ?b ?v = (?x, _) |- _ =>
               pose proof (prime14_sp3 s b v) as ?; rewrite Heq in *; cbn [fst] in *; clear Heq
           | Heq : Api14.deflateReset14_m ?s ?zc = (?x, _) |- _ =>
               pose proof (reset14_sp3 s zc) as ?; rewrite Heq in *; cbn [fst] in *; clear Heq
           | Heq : Api14.deflateSetDictionary14_m ?s ?zc ?dd = (?x, _) |- _ =>
               pose proof (setdict14_sp3 s zc dd) as ?; rewrite Heq in *; cbn [fst] in *; clear Heq
           end;
    unfold BUD_W in *; lia.
  (** one step of a walk that keeps [dbud X] *)
  Ltac kb_step :=
    lazymatch goal with
    | |- dT (dbud ?X) (bindD (hstore _ _ (ZO_def _ _) _) _) _ =>
        eapply (dT_bind _ _ _ (fun _ => dbud X)); [apply dT_hstore_bnd; intros ? ? Ehs; injection Ehs as <- <-; kb_bound| intros ?]
    | |- dT (dbud ?X) (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput _ _ _ (Some (ZO_def _ _)) _) _) _ =>
        eapply (dT_bind _ _ _ (fun _ => dbud X)); [apply dT_hput_bnd; intros ? ? Ehs; injection Ehs as <- <-; kb_bound| intros ?]
    | |- dT (dbud ?X) (bindD (ZHooksD.zliftD _ _ _ _ (fun hk => Api14.deflateCopy14_m hk _)) _) _ =>
        eapply dT_bind; [apply (dT_zlift_val _ _ _ (zres X));
                         intros ? ? ? ? ? Ez ? Hz; rewrite (copy_sp3 _ _ _ _ _ _ Ez Hz); unfold BUD_W in *; lia| intros ?];
        apply dT_pre_and; intros ?
    | |- dT (dbud ?X) (bindD (ZHooksD.zliftD _ _ _ _ (fun hk => if _ then deflateInit2_m hk _ _ _ _ _ _ else deflateInit2_m hk _ _ _ _ _ _)) _) _ =>
        eapply dT_bind; [apply (dT_zlift_val _ _ _ (zres X));
                         intros ? ? ? ? ? Ez ? Hz; cbv beta in Ez;
                         match type of Ez with (if ?b then _ else _) _ = _ => destruct b end;
                         rewrite (init2_sp3 _ _ _ _ _ _ _ _ _ _ _ _ Ez Hz); unfold BUD_W in *; lia| intros ?];
        apply dT_pre_and; intros ?
    | |- dT (dbud ?X) (bindD _ _) _ => eapply (dT_bind _ _ _ (fun _ => dbud X)); [solve [apply KR_dbud; kr_tac]| intros ?]
    | |- dT _ (if _ then _ else _) _ => apply dT_if
    | |- dT _ (match ?x with _ => _ end) _ => destruct x eqn:?
    | |- dT _ (DslPrimD.ret _) _ => apply dT_ret; auto
    | |- dT _ (retD _) _ => apply dT_ret; auto
    | |- dT _ (refuseD _ _) _ => apply KR_dbud, KH_KR, KH_refuse
    | |- dT _ (let _ := _ in _) _ => cbv zeta
    end.
  Ltac kb_tac := repeat kb_step.

  (** the head of every deflate arm: want_def, then the walk at the budget one frame up with want_def's bound in hand *)
  Lemma dT_head : forall {A} B (f : option defh -> MD A), 0 <= B ->
    (forall w, WB B w -> dT (dbud (B + BUD_W)) (f w) (fun _ => dbud (B + BUD_W))) ->
    dT (dbud B) (bindD (want_def dmalloc dfree get_so set_so) f) (fun _ => dbud (B + BUD_W)).
  Proof.
    intros A B f HB H. eapply dT_bind; [apply dT_want_def; exact HB| intros w].
    apply (dT_conseq _ (fun d => dbud (B + BUD_W) d /\ WB B w) _ (fun _ => dbud (B + BUD_W)));
      [| intros d [Bd Ww]; split; [eapply dbud_mono; [exact Bd| unfold BUD_W; lia]| exact Ww] | auto].
    apply dT_pre_and. intros Ww. exact (H w Ww).
  Qed.
  Ltac kb_head HB :=
    apply dT_head; [exact HB| intros w WBw; destruct w as [[[[slot hn] z] ds]|]; cbn [WB] in WBw].

  Lemma kb_op5 : forall B, 0 <= B -> dT (dbud B) (ZS 5) (fun _ => dbud (B + BUD_W)).
  Proof. intros B HB. cbn [z_stepD_all]. unfold op_def_tune, znote. cbv zeta. kb_head HB; kb_tac. Qed.
  Lemma kb_op7 : forall B, 0 <= B -> dT (dbud B) (ZS 7) (fun _ => dbud (B + BUD_W)).
  Proof. intros B HB. cbn [z_stepD_all]. unfold op_def_getdict_r2, znote, zreport. cbv zeta. kb_head HB; kb_tac. Qed.
  Lemma kb_op11 : forall B, 0 <= B -> dT (dbud B) (ZS 11) (fun _ => dbud (B + BUD_W)).
  Proof. intros B HB. cbn [z_stepD_all]. unfold op_def_query, znote. cbv zeta. kb_head HB; kb_tac. Qed.
  (* zlib 1.4 (      ,           ): arm 13 (kb_op13) is in BudKeepC: 1.4's deflateResetKeep leaves the measure 0 only
     for a stream whose strstart is a u32, a stream fact (BudApi.resetkeep14_sp3) *)
  Lemma kb_op6 : forall B, 0 <= B -> dT (dbud B) (ZS 6) (fun _ => dbud (B + BUD_W)).
  Proof. intros B HB. cbn [z_stepD_all]. unfold op_def_setdict, znote. cbv zeta. kb_head HB; kb_tac. Qed.
  Lemma kb_op9 : forall B, 0 <= B -> dT (dbud B) (ZS 9) (fun _ => dbud (B + BUD_W)).
  Proof. intros B HB. cbn [z_stepD_all]. unfold op_def_prime, znote. cbv zeta. kb_head HB; kb_tac. Qed.
  Lemma kb_op12 : forall B, 0 <= B -> dT (dbud B) (ZS 12) (fun _ => dbud (B + BUD_W)).
  Proof. intros B HB. cbn [z_stepD_all]. unfold op_def_copy, znote. cbv zeta. kb_head HB; kb_tac. Qed.
  Lemma kb_op3 : forall B, 0 <= B -> dT (dbud B) (ZS 3) (fun _ => dbud (B + BUD_W)).
  Proof.
    intros B HB. cbn [z_stepD_all]. unfold op_def_new, znote. cbv zeta.
    apply (dT_conseq _ (dbud (B + BUD_W)) _ (fun _ => dbud (B + BUD_W)));
      [| intros d Bd; eapply dbud_mono; [exact Bd| unfold BUD_W; lia]| auto].
    kb_tac.
  Qed.
  (** header: the reset in front of the header store hands on a stream inside the budget *)
  Lemma kb_op8 : forall B, 0 <= B -> dT (dbud B) (ZS 8) (fun _ => dbud (B + BUD_W)).
  Proof.
    intros B HB. cbn [z_stepD_all]. unfold op_def_header, znote. cbv zeta. kb_head HB; [| kb_tac].
    eapply (dT_bind _ _ _ (fun pre d => dbud (B + BUD_W) d
                                        /\ match pre with Some (ds1, _, _, _) => sp3 ds1 <= B + BUD_W | None => True end)).
    - destruct (_ && _).
      + destruct (Api14.deflateReset14_m ds _) as [dsr zr] eqn:Er. pose proof (reset14_sp3 ds (mkZCall [] 0 z)) as R0.
        rewrite Er in R0. cbn [fst] in R0. destruct (zr_rc zr =? Z_OK).
        * eapply (dT_bind _ _ _ (fun _ => dbud (B + BUD_W)));
            [apply dT_hstore_bnd; intros ? ? Ehs; injection Ehs as <- <-; unfold BUD_W in *; lia| intros ?].
          apply dT_ret. intros d Bd. split; [exact Bd| unfold BUD_W in *; lia].
        * eapply (dT_bind _ _ _ (fun _ => dbud (B + BUD_W)));
            [apply dT_hstore_bnd; intros ? ? Ehs; injection Ehs as <- <-; unfold BUD_W in *; lia| intros ?].
          apply dT_ret. intros d Bd. split; [exact Bd| exact I].
      + apply dT_ret. intros d Bd. split; [exact Bd| unfold BUD_W in *; lia].
    - intros pre. destruct pre as [[[[ds1 z1] hn1] rw]|].
      + apply dT_pre_and. intros W1. kb_tac.
      + apply dT_pre_and. intros _. kb_tac.
  Qed.
End DefOps.
