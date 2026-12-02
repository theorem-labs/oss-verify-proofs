(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2.
Import -(notations) ZIface DeflateState InflateState Deflate DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsGen. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import BudApi.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import BudKeepB.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiBlkDefU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdRdiSymLoU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require BlkApi.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Export BlkKeepC.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section BlkOps.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation MD := (DslMonad.MD St ptr zt zobj).
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation KILLD := (z_killS (zkillD_def dmalloc dfree) (zkillD_inf dmalloc dfree) (zkillD_gz dmalloc dfree)).
  #[local] Abbreviation ZS := (z_stepD_all dmalloc dfree get_so set_so).
  #[local] Abbreviation DBLK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.dsk_blk.

   
  Definition zresK {R} (a : option deflate_state * R) : Prop := forall ds', fst a = Some ds' -> DBLK ds'.

   
  Ltac kk_bound :=
    repeat match goal with
           | Heq : (if ?b then _ else _) = _ |- _ => destruct b
           | Heq : (match ?e with (_, _) => _ end) = _ |- _ => destruct e as [? ?] eqn:?
           | Heq : (_, _) = (_, _) |- _ => injection Heq; clear Heq; intros; subst
           | H : zresK (Some ?ds, ?r) |- _ => pose proof (H ds eq_refl); clear H
           end;
    repeat match goal with
           | Heq : deflateTune_m ?s ?a ?b ?c ?e = (?x, _) |- _ =>
               pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdRdiSymLoU.blk_tune s a b c e) as ?;
               rewrite Heq in *; cbn [fst] in *; clear Heq
           | Heq : deflateSetHeader_m ?s ?h = (?x, _) |- _ =>
               pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdRdiSymLoU.blk_sethdr s h) as ?;
               rewrite Heq in *; cbn [fst] in *; clear Heq
           | Heq : Api14.deflatePrime14_m ?s ?b ?v = (?x, _) |- _ =>
               pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdRdiSymLoU.blk_prime14 s b v) as ?;
               rewrite Heq in *; cbn [fst] in *; clear Heq
           | Heq : Api14.deflateReset14_m ?s ?zc = (?x, _) |- _ =>
               pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdRdiSymLoU.blk_reset14 s zc) as ?;
               rewrite Heq in *; cbn [fst] in *; clear Heq
           end;
    first [ solve [auto] | solve [repeat (match goal with Hb : _ -> _ |- _ => apply Hb end); assumption] | auto ].

   
  Ltac kk_step :=
    lazymatch goal with
    | |- dT dblk (bindD (hstore _ _ (ZO_def _ _) _) _) _ =>
        eapply (dT_bind _ _ _ (fun _ => dblk)); [apply dT_hstore_blk; intros ? ? Ehs; injection Ehs as <- <-; kk_bound| intros ?]
    | |- dT dblk (bindD (DslPrimD.dsl_hput _ _ _ (Some (ZO_def _ _)) _) _) _ =>
        eapply (dT_bind _ _ _ (fun _ => dblk)); [apply dT_hput_blk; intros ? ? Ehs; injection Ehs as <- <-; kk_bound| intros ?]
    | |- dT dblk (bindD (ZHooksD.zliftD _ _ _ _ (fun hk => Api14.deflateCopy14_m hk _)) _) _ =>
        eapply dT_bind; [apply (dT_zlift_blk dmalloc dfree _ _ _ zresK);
                         intros ? ? ? ? ? Ez ? Hz;
                         eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.BlkApi.blk_copy_run; [exact Ez| exact Hz| assumption]
                        | intros ?];
        apply dT_pre_and; intros ?
    | |- dT dblk (bindD (ZHooksD.zliftD _ _ _ _ (fun hk => if _ then deflateInit2_m hk _ _ _ _ _ _ else deflateInit2_m hk _ _ _ _ _ _)) _) _ =>
        eapply dT_bind; [apply (dT_zlift_blk dmalloc dfree _ _ _ zresK);
                         intros ? ? ? ? ? Ez ? Hz; cbv beta in Ez;
                         match type of Ez with (if ?b then _ else _) _ = _ => destruct b end;
                         exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.BlkApi.blk_init2_run _ _ _ _ _ _ _ _ _ _ _ _ Ez Hz)
                        | intros ?];
        apply dT_pre_and; intros ?
    | |- dT dblk (bindD _ _) _ => eapply (dT_bind _ _ _ (fun _ => dblk)); [solve [apply KR_dblk; kr_tac]| intros ?]
    | |- dT _ (if _ then _ else _) _ => apply dT_if
    | |- dT _ (match ?x with _ => _ end) _ => destruct x eqn:?
    | |- dT _ (DslPrimD.ret _) _ => apply dT_ret; auto
    | |- dT _ (retD _) _ => apply dT_ret; auto
    | |- dT _ (refuseD _ _) _ => apply KR_dblk, KH_KR, KH_refuse
    | |- dT _ (let _ := _ in _) _ => cbv zeta
    end.
  Ltac kk_tac := repeat kk_step.

   
  Lemma dT_head_blk : forall {A} (f : option defh -> MD A),
    (forall w, WK w -> dT dblk (f w) (fun _ => dblk)) ->
    dT dblk (bindD (want_def dmalloc dfree get_so set_so) f) (fun _ => dblk).
  Proof.
    intros A f H. eapply dT_bind; [apply dT_want_def_blk| intros w].
    apply dT_pre_and. intros Ww. exact (H w Ww).
  Qed.
  Ltac kk_head :=
    apply dT_head_blk; intros w WKw; destruct w as [[[[slot hn] z] ds]|]; cbn [WK] in WKw.

  Lemma kk_op5 : dT dblk (ZS 5) (fun _ => dblk).
  Proof. cbn [z_stepD_all]. unfold op_def_tune, znote. cbv zeta. kk_head; kk_tac. Qed.
  Lemma kk_op7 : dT dblk (ZS 7) (fun _ => dblk).
  Proof. cbn [z_stepD_all]. unfold op_def_getdict_r2, znote, zreport. cbv zeta. kk_head; kk_tac. Qed.
  Lemma kk_op11 : dT dblk (ZS 11) (fun _ => dblk).
  Proof. cbn [z_stepD_all]. unfold op_def_query, znote. cbv zeta. kk_head; kk_tac. Qed.
  Lemma kk_op9 : dT dblk (ZS 9) (fun _ => dblk).
  Proof. cbn [z_stepD_all]. unfold op_def_prime, znote. cbv zeta. kk_head; kk_tac. Qed.
  Lemma kk_op12 : dT dblk (ZS 12) (fun _ => dblk).
  Proof. cbn [z_stepD_all]. unfold op_def_copy, znote. cbv zeta. kk_head; kk_tac. Qed.
  Lemma kk_op3 : dT dblk (ZS 3) (fun _ => dblk).
  Proof. cbn [z_stepD_all]. unfold op_def_new, znote. cbv zeta. kk_tac. Qed.

  

  Lemma kk_op8 : dT dblk (ZS 8) (fun _ => dblk).
  Proof.
    cbn [z_stepD_all]. unfold op_def_header, znote. cbv zeta. kk_head; [| kk_tac].
    eapply (dT_bind _ _ _ (fun pre d => dblk d
                                        /\ match pre with Some (ds1, _, _, _) => DBLK ds1 | None => True end)).
    - destruct (_ && _).
      + destruct (Api14.deflateReset14_m ds _) as [dsr zr] eqn:Er.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdRdiSymLoU.blk_reset14 ds (mkZCall [] 0 z) WKw) as R0.
        rewrite Er in R0. cbn [fst] in R0. destruct (zr_rc zr =? Z_OK).
        * eapply (dT_bind _ _ _ (fun _ => dblk));
            [apply dT_hstore_blk; intros ? ? Ehs; injection Ehs as <- <-; first [exact R0| exact WKw]| intros ?].
          apply dT_ret. intros d Bd. split; [exact Bd| first [exact R0| exact WKw]].
        * eapply (dT_bind _ _ _ (fun _ => dblk));
            [apply dT_hstore_blk; intros ? ? Ehs; injection Ehs as <- <-; first [exact R0| exact WKw]| intros ?].
          apply dT_ret. intros d Bd. split; [exact Bd| exact I].
      + apply dT_ret. intros d Bd. split; [exact Bd| first [exact WKw| exact I]].
    - intros pre. destruct pre as [[[[ds1 z1] hn1] rw]|].
      + apply dT_pre_and. intros W1. kk_tac.
      + apply dT_pre_and. intros _. kk_tac.
  Qed.
End BlkOps.
