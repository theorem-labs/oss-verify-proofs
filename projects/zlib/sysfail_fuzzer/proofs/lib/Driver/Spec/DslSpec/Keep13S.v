(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsGen. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import BudApi BudKeepB.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdRdiSymLoU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudConcS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import BlkKeepB BlkKeepC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BlkLift.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

Section Op13Keep.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).

   
  Lemma kb_op13_r2S : forall B, 0 <= B ->
    dT (dbud B) (z_stepD_all dmalloc dfree get_so set_so 13%N) (fun _ => dbud (B + BUD_W)).
  Proof.
    intros B HB. cbn [z_stepD_all]. unfold op_def_reset_r2. cbv zeta.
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

   
  Lemma kk_op13_r2S : dT dblk (z_stepD_all dmalloc dfree get_so set_so 13%N) (fun _ => dblk).
  Proof.
    cbn [z_stepD_all]. unfold op_def_reset_r2. cbv zeta.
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

 
Theorem bud_keep_13_trueS : forall (sc : Z) zsd zsi zsg zsf,
  BudLift.bud_keep (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG zsd zsi zsg zsf (fun _ => True) 13%N.
Proof.
  intros sc zsd zsi zsg zsf d s B HB _ _ BD.
  assert (Hk : (13 <= 26)%N) by lia. rewrite (step_le26S sc zsd zsi zsg zsf 13 d s Hk).
  assert (H0 : 0 <= B) by (unfold BUD_F in HB; lia).
  exact (kb_op13_r2S raw_malloc raw_free ps_so set_so_ps B H0 d s BD).
Qed.

Theorem blk_keep_13_trueS : forall (sc : Z) zsd zsi zsg zsf,
  BlkLift.blk_keep (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG zsd zsi zsg zsf (fun _ => True) 13%N.
Proof.
  intros sc zsd zsi zsg zsf d s B _ _ _ _ KD.
  assert (Hk : (13 <= 26)%N) by lia. rewrite (step_le26S sc zsd zsi zsg zsf 13 d s Hk).
  exact (kk_op13_r2S raw_malloc raw_free ps_so set_so_ps d s KD).
Qed.
