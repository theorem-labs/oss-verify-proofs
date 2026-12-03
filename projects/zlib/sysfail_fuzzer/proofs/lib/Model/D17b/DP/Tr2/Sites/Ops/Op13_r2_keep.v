(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD DslZlibD ZArmsD ZArmsGen VmRep ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import BudKeepD BudKeepA BudLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require Import BudApi BudKeepB.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import BlkKeepD BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdRdiSymLoU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require Import BlkKeepB BlkKeepC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Sites.Ops Require Op13_r2.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section Op13Keep.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).

   
  Lemma kb_op13_r2 : forall B, 0 <= B ->
    dT (dbud B) (Op13_r2.op_def_reset_r2 dmalloc dfree get_so set_so) (fun _ => dbud (B + BUD_W)).
  Proof.
    intros B HB. unfold Op13_r2.op_def_reset_r2. cbv zeta.
    apply dT_head; [exact HB|]. intros w WBw.
    destruct w as [[[[slot hn] z] ds]|]; cbn [WB] in WBw; cbv beta iota.
    - destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [ds' zr] eqn:Er.
      pose proof (reset14_sp3 ds (mkZCall [] 0 z)) as R0. rewrite Er in R0. cbn [fst] in R0.
      cbv beta iota zeta.
      eapply (dT_bind _ _ _ (fun _ => dbud (B + BUD_W)));
        [apply dT_hstore_bnd; intros ? ? Ehs; injection Ehs as <- <-; unfold BUD_W in *; lia| intros ?].
      eapply (dT_bind _ _ _ (fun _ => dbud (B + BUD_W))); [solve [apply KR_dbud; kr_tac]| intros ?].
      apply dT_ret; auto.
    - apply dT_ret; auto.
  Qed.

   
  Lemma kk_op13_r2 : dT dblk (Op13_r2.op_def_reset_r2 dmalloc dfree get_so set_so) (fun _ => dblk).
  Proof.
    unfold Op13_r2.op_def_reset_r2. cbv zeta.
    eapply dT_bind; [apply (dT_want_def_blk dmalloc dfree get_so set_so)| intros w]. cbv beta.
    destruct w as [[[[slot hn] z] ds]|]; cbn [WK]; cbv beta iota.
    - apply dT_pre_and. intros WKw.
      destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [ds' zr] eqn:Er.
      pose proof (ZdRdiSymLoU.blk_reset14 ds (mkZCall [] 0 z) WKw) as R. rewrite Er in R. cbn [fst] in R.
      cbv beta iota zeta.
      eapply (dT_bind _ _ _ (fun _ => dblk)); [apply dT_hstore_blk; intros ? ? Ehs; injection Ehs as <- <-; exact R| intros ?].
      eapply (dT_bind _ _ _ (fun _ => dblk)); [solve [apply KR_dblk; kr_tac]| intros ?].
      apply dT_ret; auto.
    - apply dT_ret. intros d [Kd _]. exact Kd.
  Qed.
End Op13Keep.

Section Keep13.
  Variable zstepD : N -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PState bptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PState bptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PState bptr zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.

   
  Theorem bud_keep_13_r2 : zstepD 13%N = Op13_r2.op_def_reset_r2P ->
    bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 13%N.
  Proof.
    intros Z13 d s B HB _ _ BD.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 13%N d s) with (zstepD 13%N d s).
    rewrite Z13. unfold Op13_r2.op_def_reset_r2P.
    exact (kb_op13_r2 raw_malloc raw_free ps_so set_so_ps B ltac:(unfold BUD_F in HB; lia) d s BD).
  Qed.

   
  Theorem blk_keep_13_r2 : zstepD 13%N = Op13_r2.op_def_reset_r2P ->
    blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 13%N.
  Proof.
    intros Z13 d s B _ _ _ _ KD.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 13%N d s) with (zstepD 13%N d s).
    rewrite Z13. unfold Op13_r2.op_def_reset_r2P.
    exact (kk_op13_r2 raw_malloc raw_free ps_so set_so_ps d s KD).
  Qed.
End Keep13.
