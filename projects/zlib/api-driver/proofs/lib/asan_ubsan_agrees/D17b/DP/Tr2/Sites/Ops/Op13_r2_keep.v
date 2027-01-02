(*                     (           ,    ,      "Op<k>_r2_keep files keep their form"; form of          's Op21_r2_keep.v and
            's Op22_r2_keep.v): the BUDGET fact of the r2 op 13 (sites/ops/Op13_r2.v, 127eb034). PROVED here, no hypothesis
   beyond Z13:
   - kb_op13_r2: op_def_reset_r2 keeps the budget one frame up: the 11-15 D17b/DslSpec/BudKeepC.v:562 kb_op13 walk over the r2
     op, which has no flag byte, no deflateResetKeep and no refusal, so neither PSd nor SB is needed: want_def by
     BudKeepB.dT_head (its stream inside the budget), deflateReset14 by BudApi.reset14_sp3 (measure 0 or unchanged), the
     store by BudKeepB.dT_hstore_bnd, the note and the return keep everything (KR);
   - bud_keep_13_r2: from Z13 : zstepD 13 = Op13_r2.op_def_reset_r2P, the Section hypothesis BK13 of P_A13_proof.v (11-15
     D17b/DslSpec/BudConc.v:42 bud_keep_nd, its k = 13 case, at the keep predicate (fun _ => True)).
   So P_C_COMPOSE discharges BK13 := bud_keep_13_r2 _ _ _ _ _ Z13.
   - kk_op13_r2 / blk_keep_13_r2 (VERSION 2; SUPERSEDES version 1, md5         , which had bud_keep_13_r2 only): the op keeps
     dblk: the 11-15 D17b/DslSpec/BlkKeepPs.v:69 kk_op13 walk over the r2 op (no flag byte, no deflateResetKeep, no
     refusal, so the budget's precondition and dsk_rdi are not needed): want_def by BlkKeepC.dT_want_def_blk (its stream has
     dsk_blk), deflateReset14 by ZdRdiSymLoU.blk_reset14, the store by BlkKeepB.dT_hstore_blk, the note and the return keep
     everything (KR); blk_keep_13_r2 from Z13 is the Section hypothesis BKK13 of P_A13_proof.v (11-15 BlkConc.v:42
     blk_keep_nd, k = 13). So P_C_COMPOSE also discharges BKK13 := blk_keep_13_r2 _ _ _ _ _ Z13.
     BlkKeepC, BlkKeepB and D17b/DU/Zd/ZdRdiSymLoU are      's builds (round l0p, after       's     re-pointing).
   Image-free. Tree path: D17b/DP/Tr2/Sites/Ops/Op13_r2_keep.v. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD DslZlibD ZArmsD ZArmsGen VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudKeepD BudKeepA BudLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import BudApi BudKeepB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BlkKeepD BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiSymLoU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import BlkKeepB BlkKeepC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops Require Op13_r2.   (* LAST; used qualified only *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section Op13Keep.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).

  (** (11-15 D17b/DslSpec/BudKeepC.v:562 kb_op13, over the r2 op) *)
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

  (** (11-15 D17b/DslSpec/BlkKeepPs.v:69 kk_op13, over the r2 op) *)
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
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PState bptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PState bptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PState bptr zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.

  (** BK13 from Z13 (11-15 BudConc.v:42 bud_keep_nd, k = 13) *)
  Theorem bud_keep_13_r2 : zstepD 13%N = Op13_r2.op_def_reset_r2P ->
    bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 13%N.
  Proof.
    intros Z13 d s B HB _ _ BD.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 13%N d s) with (zstepD 13%N d s).
    rewrite Z13. unfold Op13_r2.op_def_reset_r2P.
    exact (kb_op13_r2 raw_malloc raw_free ps_so set_so_ps B ltac:(unfold BUD_F in HB; lia) d s BD).
  Qed.

  (** BKK13 from Z13 (11-15 BlkConc.v:42 blk_keep_nd, k = 13) *)
  Theorem blk_keep_13_r2 : zstepD 13%N = Op13_r2.op_def_reset_r2P ->
    blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 13%N.
  Proof.
    intros Z13 d s B _ _ _ _ KD.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 13%N d s) with (zstepD 13%N d s).
    rewrite Z13. unfold Op13_r2.op_def_reset_r2P.
    exact (kk_op13_r2 raw_malloc raw_free ps_so set_so_ps d s KD).
  Qed.
End Keep13.
