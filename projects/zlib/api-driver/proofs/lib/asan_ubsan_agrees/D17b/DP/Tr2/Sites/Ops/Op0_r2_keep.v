(*                             the budget facts of the r2 op 0 (           ,    ; the form of          's Op21_r2_keep.v         ).
   PROVED here, no hypothesis beyond Z0:
   - KR_op_info_r2: op_info_r2 (sites/ops/Op0_r2.v) files no def stream (11-15 DslSpec/BudKeepA.v:136 KR_op0's proof, over the
     r2 op: the 11-15 op_info minus the choice byte, the crctab field and the zerror report: dsl_u32, one note, one report, ret);
   - bud_keep_0_r2 / blk_keep_0_r2: from Z0 : zstepD 0 = op_info_r2 ps_so set_so_ps, the two Section hypotheses BK0 / BKK0 of
     the arm (11-15 D17b/DslSpec/BudConc.v:42 bud_keep_nd and BlkConc.v:42 blk_keep_nd, their k = 0 case, with tall_of_KR /
     tall_of_KR_blk restated by RULING     from BudConc.v:27 / BlkConc.v:37, as in Op21_r2_keep.v).
   So P_C_COMPOSE discharges BK0 := bud_keep_0_r2 _ _ _ _ _ Z0 and BKK0 := blk_keep_0_r2 _ _ _ _ _ Z0.
   Image-free. Tree path: D17b/DP/Tr2/Sites/Ops/Op0_r2_keep.v. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD DslZlibD ZArmsD ZArmsGen VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudKeepD BudKeepA BlkKeepD BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops Require Import Op0_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

Section Op0Keep.
  Context {St ptr : Type}.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).

  (** (11-15 DslSpec/BudKeepA.v:136, over the r2 op) *)
  Lemma KR_op_info_r2 : KR (op_info_r2 (St:=St) (ptr:=ptr) get_so set_so).
  Proof. unfold op_info_r2. repeat kr_step. Qed.
End Op0Keep.

(** (11-15 D17b/DslSpec/BudConc.v:27, restated by    ) a KR program keeps every budget, one frame up *)
Lemma tall_of_KR : forall (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PState bptr zt zobj Z) d s B, KR m -> dbud B d ->
  tall (fun p : (Z * DS) * PState => dbud (B + BUD_W) (snd (fst p))) (m d s).
Proof.
  intros m d s B H BD. eapply tall_mono; [exact (KR_dbud m B H d s BD)|]. cbn. intros p Hp.
  eapply dbud_mono; [exact Hp| unfold BUD_W; lia].
Qed.

(** (11-15 D17b/DslSpec/BlkConc.v:37, restated by    ) a KR program keeps dblk *)
Lemma tall_of_KR_blk : forall (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PState bptr zt zobj Z) d s, KR m -> dblk d ->
  tall (fun p : (Z * DS) * PState => dblk (snd (fst p))) (m d s).
Proof. intros m d s H KD. exact (KR_dblk m H d s KD). Qed.

Section Keep0.
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PState bptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PState bptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PState bptr zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.

  (** BK0 from Z0 (11-15 BudConc.v:42 bud_keep_nd, k = 0) *)
  Theorem bud_keep_0_r2 : zstepD 0%N = op_info_r2 ps_so set_so_ps ->
    bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 0%N.
  Proof.
    intros Z0 d s B _ _ _ BD.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 0%N d s) with (zstepD 0%N d s).
    rewrite Z0. apply tall_of_KR; [apply KR_op_info_r2| exact BD].
  Qed.

  (** BKK0 from Z0 (11-15 BlkConc.v:42 blk_keep_nd, k = 0) *)
  Theorem blk_keep_0_r2 : zstepD 0%N = op_info_r2 ps_so set_so_ps ->
    blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 0%N.
  Proof.
    intros Z0 d s B _ _ _ _ KD.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 0%N d s) with (zstepD 0%N d s).
    rewrite Z0. apply tall_of_KR_blk; [apply KR_op_info_r2| exact KD].
  Qed.
End Keep0.
