(* seat P (           , on loan to             )             AN ORIG TWIN, A DRAFT, NEVER COMPILED: the staged form-A text                             re-pathed by tool (names moved under Orig: 5) *)
(*        (seat of             )           , A LABELLED TRIAL in F/trial/tc2 (the dsk_blk carrier for the driver's
   arm 4;             's word B2, step 1): want_def hands out a stream that has dsk_blk: the MIRROR of
   BudKeepB.dT_want_def for [BlkDef.dblk]: one of the state's def streams (it has dsk_blk by dblk), or a fresh one
   from deflateInit2_ under the DSL's hooks (      's BlkApi.blk_init2_run, where the budget cites BudApi.init2_sp3).
   - [WK w]: want_def's answer has dsk_blk;
   - [dT_want_def_blk]: want_def keeps dblk and its answer has WK.
   The per-op triples (3, 4, 5, 6, 8, 9, 10, 12, 13) follow in a further text.
   A NEW standalone text; no existing text is touched. No open proof and no assumed statement. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD DslZlibD ZArmsD ZArmsGen. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import BudApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import BudKeepB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require BlkApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Export BlkKeepB.   (* LAST *)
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
  #[local] Abbreviation KILLD := (z_killD (zkillD_def dmalloc dfree) (zkillD_inf dmalloc dfree)).
  #[local] Abbreviation DBLK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiBlkDefU.dsk_blk.

  (** want_def's answer: a stream that has dsk_blk *)
  Definition WK (w : option defh) : Prop :=
    match w with Some (_, _, _, ds) => DBLK ds | None => True end.

  Lemma dT_want_def_blk :
    dT dblk (want_def dmalloc dfree get_so set_so) (fun w d => dblk d /\ WK w).
  Proof.
    unfold want_def, DslPrimD.ret, znote. cbv zeta.
    eapply dT_bind; [apply dT_hget_blk| intros g]. destruct g as [[slot e]|].
    - apply dT_at. intros d0 [Bd Es]. destruct (h_p e) as [[bs|bs|z ds|z st]|] eqn:He;
        apply dT_ret; intros d Ed; subst d; split; try exact Bd; cbn [WK]; try exact I.
      subst e. exact (Bd slot z ds He).
    - apply dT_pre_and. intros _.
      eapply dT_bind; [apply KR_dblk, KH_KR, KH_zalloc| intros ok]. destruct (negb ok); [apply dT_ret; cbn [WK]; auto|].
      repeat (eapply dT_bind; [apply KR_dblk, KH_KR, KH_choice| intros ?]).
      eapply dT_bind; [eapply (dT_zlift_blk dmalloc dfree _ _ _ (fun a => forall ds, fst a = Some ds -> DBLK ds));
                         intros xt xsc xcf xa xg xE xds;
                         exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BlkApi.blk_init2_run xt xsc xcf _ _ _ _ _ _ xa xg xds xE)
                      | intros r].
      apply dT_pre_and. intros Hr. destruct r as [os zr]. cbn [fst] in Hr.
      eapply dT_bind; [apply KR_dblk, KH_KR, KH_note| intros ?].
      destruct os as [ds|]; [| apply dT_ret; cbn [WK]; auto]. destruct (zr_rc zr =? Z_OK); [| apply dT_ret; cbn [WK]; auto].
      pose proof (Hr ds eq_refl) as H0.
      eapply dT_bind; [apply dT_hput_blk; intros z' ds' E; injection E as _ <-; exact H0| intros slot].
      apply dT_ret. intros d Bd. split; [exact Bd| cbn [WK]; exact H0].
  Qed.
End BlkWant.
