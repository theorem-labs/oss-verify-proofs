(*                      (                  , for       ; sites/KILL_DEF_r2.TAKEN): THE PROOF of sites/KILL_DEF_r2.v (      ,
   md5         ;         R3.4,    ) AT THE INSTANCE librep := Tr2/LibRepP.librepP ZdRepP.srep_def srep_inf trep tfp, hp := hpP.
   11-15 route (w2 plain texts): D17b/DP/Zd/ZdKillP.v l.406-424 (Section Discharge: kill_def_P_ok from free's contract FREE and
   the deflateEnd walk ZdEndWalk1P.dend_walkP_proof over HookRawPProof.zfree_hook_raw_ok), lifted from the x form by
   LibRepP.kill_stmtP_of_x; here its r2 twins: D17b/DP/Tr2/Sp/ZdKillP.v (         , the 11-15 text over the r2 vocabulary) and
   D17b/DP/Tr2/LibRepP.kill_stmtP_of_x. The premises are ZdKillP's Section Discharge's, word for word: the inflate-side
   representation's laws srep_inf_frame / srep_inf_map, trep_frame / trep_fp, and FREE : rfree_stmt (   ). deflateEnd's bytes
   are equal to the 11-15 build (bytecompare          , 76/76), so its walks are the 11-15 texts, re-pointed by        (   ) and
   built in       round l0x (D17b/DP/Zd/ZdEndWalk1P          over DU ZdEndWalk1U          and DU Sp/A_closeL         ).
   Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.KILL_DEF_r2_proof (   ). Closed proof, kernel primitives only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec SpinePure DslMonad DslPrimD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame ArmStmtP LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdKillP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import KILL_DEF_r2.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section KillDefProof.
  Context {rc : runConstT}.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis FREE : rfree_stmt.

  Theorem KILL_DEF_r2_proof : KILL_DEF_r2_stmt (librepP ZdRepP.srep_def srep_inf trep tfp) hpP.
  Proof.
    unfold KILL_DEF_r2_stmt. intros F d i z ds pv SLOT.
    apply kill_stmtP_of_x.
    exact (ZdKillP.kill_def_P_ok srep_inf trep tfp srep_inf_frame srep_inf_map trep_frame trep_fp FREE F d i z ds pv SLOT).
  Qed.
End KillDefProof.
