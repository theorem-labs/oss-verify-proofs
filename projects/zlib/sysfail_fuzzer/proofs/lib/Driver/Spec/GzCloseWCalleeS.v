(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzCloseM GzCloseCalleeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzCloseWCallee.
  Context {rc : runConstT}.
   
  Variable psegsS : list Segment.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
   
  Variable f_deflateEnd : Z.
  Variable DEND_STACK_S : Z.

  #[local] Abbreviation cpre := (GzCallP.gz_call_pre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).

   
   
   
  Definition dend_gz_spec_zS_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (pv : Z)
           (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (lo B : Z),
      bv_unsigned a0 = pv ->
      gz_defrep m (bmapS (DState.d_blocks d) LBL) pv z ds -> Deflate.deflateStateCheck ds = false ->
      GzCloseCalleeS.ids_listed bmapS d LBL (gz_def_blks ds) ->
      (exists k, In k LBL /\ blk_addr k <= pv /\ pv + 112 <= blk_addr k + blk_size k
                 /\ forall b, In b (gz_def_blks ds) -> bmapS (DState.d_blocks d) LBL b <> Some k) ->
      cpre DEND_STACK_S 0 m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzCloseM.gzc_strm_end hk (GzDef z ds)) d) st
        (GzCloseCalleeS.callee_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B m d
           (fun a => gz_blks_fp (bmapS (DState.d_blocks d) LBL) (gz_def_blks ds) a \/ (pv + 56 <= a < pv + 64))
           (gz_def_blks ds) (fun _ => True))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_deflateEnd) fc None m (seg_rom psegsS)).
End GzCloseWCallee.
