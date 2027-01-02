(*                      (                     , for       ; sites/du/KILL_INF_r2.TAKEN): THE PROOF of                               
   (      , md5         ;            , R3.4,    ) AT THE DU INSTANCE librep := D17b/DU/Tr2/LibRepP.librepP srep_def ZiRepU.srep_inf
   trep tfp, hp := hpP. The UBSan (DU) twin of          's plain                           (        ), same proof.
   11-15 route: the plain w2 D17b/DP/Zi/ZiKillP.v l.484-500 (Section Discharge: kill_inf_P_ok from free's contract FREE and the
   inflateEnd walk), carried to DU as 11-15 D17b/DU/Zi/ZiKillU.v does (ZiEndWalkUProof.end_walkU_ok), lifted from the x form by
                                      ; r2 twins used:                          (         , the DU twin of          's plain
   Tr2/Sp/ZiKillP.v) and          's G11 texts D17b/DU/Zi/ZiEndWalkUProof, ZiLawsU, HookRawUProof.       11-15 ZiKillU is not on r2,
   so the site is proved directly. The premises are ZiKillP's Section Discharge's, word for word: the deflate-side representation's
   laws srep_def_frame / srep_def_map, trep_frame / trep_fp, and FREE : rfree_stmt (free's contract; an accepted kind,    ).
   Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.KILL_INF_r2_proof (   ,    ). Every proof is closed with Qed. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep ArmSpec SpinePure DslMonad DslPrimD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame ArmStmtP LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZiKillP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import KILL_INF_r2.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section KillInfProof.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable trep : mem -> zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis FREE : rfree_stmt.

  Theorem KILL_INF_r2_proof : KILL_INF_r2_stmt (librepP srep_def ZiRepU.srep_inf trep tfp) hpP.
  Proof.
    unfold KILL_INF_r2_stmt. intros F d i z st pv SLOT.
    apply kill_stmtP_of_x.
    exact (ZiKillP.kill_inf_P_ok srep_def trep tfp srep_def_frame srep_def_map trep_frame trep_fp FREE F d i z st pv SLOT).
  Qed.
End KillInfProof.
