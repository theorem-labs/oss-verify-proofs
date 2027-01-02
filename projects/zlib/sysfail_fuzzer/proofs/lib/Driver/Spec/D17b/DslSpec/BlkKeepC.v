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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require BlkApi.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Export BlkKeepB.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section BlkWant.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation MD := (DslMonad.MD St ptr zt zobj).
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation KILLD := (z_killS (zkillD_def dmalloc dfree) (zkillD_inf dmalloc dfree) (zkillD_gz dmalloc dfree)).
  #[local] Abbreviation DBLK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.dsk_blk.

   
  Definition WK (w : option defh) : Prop :=
    match w with Some (_, _, _, ds) => DBLK ds | None => True end.

  Lemma dT_want_def_blk :
    dT dblk (want_def dmalloc dfree get_so set_so) (fun w d => dblk d /\ WK w).
  Proof.
    unfold want_def, DslPrimD.ret, znote. cbv zeta.
    eapply dT_bind; [apply dT_hget_blk| intros g]. destruct g as [[slot e]|].
    - apply dT_at. intros d0 [Bd Es]. destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|] eqn:He;
        apply dT_ret; intros d Ed; subst d; split; try exact Bd; cbn [WK]; try exact I.
      subst e. exact (Bd slot z ds He).
    - apply dT_pre_and. intros _.
      eapply dT_bind; [apply KR_dblk, KH_KR, KH_zalloc| intros ok]. destruct (negb ok); [apply dT_ret; cbn [WK]; auto|].
      repeat (eapply dT_bind; [apply KR_dblk, KH_KR, KH_choice| intros ?]).
      eapply dT_bind; [eapply (dT_zlift_blk dmalloc dfree _ _ _ (fun a => forall ds, fst a = Some ds -> DBLK ds));
                         intros xt xsc xcf xa xg xE xds;
                         exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.BlkApi.blk_init2_run xt xsc xcf _ _ _ _ _ _ xa xg xds xE)
                      | intros r].
      apply dT_pre_and. intros Hr. destruct r as [os zr]. cbn [fst] in Hr.
      eapply dT_bind; [apply KR_dblk, KH_KR, KH_note| intros ?].
      destruct os as [ds|]; [| apply dT_ret; cbn [WK]; auto]. destruct (zr_rc zr =? Z_OK); [| apply dT_ret; cbn [WK]; auto].
      pose proof (Hr ds eq_refl) as H0.
      eapply dT_bind; [apply dT_hput_blk; intros z' ds' E; injection E as _ <-; exact H0| intros slot].
      apply dT_ret. intros d Bd. split; [exact Bd| cbn [WK]; exact H0].
  Qed.
End BlkWant.
