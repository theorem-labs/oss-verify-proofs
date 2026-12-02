(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateSync InflateCarReq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzCloseCalleeS GzReadCalleeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzReadCalleeN.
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
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variables (f_inflateInit2_ f_inflateReset f_memcpy a_zversion : Z).
  Variables (IINIT2_STACK_S IRESET_STACK_S MEMCPY_STACK_S IINIT2_TICKS_S : Z).

  #[local] Abbreviation cpre := (GzCallP.gz_call_pre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).

   
   
   
  Definition ireset_gz_spec_zS_stmtN : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (pv : Z)
           (z : ZIface.zstrm) (s : InflateState.inflate_state) (lo B : Z),
      bv_unsigned a0 = pv ->
      gz_infrep m (bmapS (DState.d_blocks d) LBL) pv z s ->
      InflateCarReq.CARq s -> InflateCarReq.CARw s ->
      GzCloseCalleeS.ids_listed bmapS d LBL (gz_inf_blks s) ->
      GzReadCalleeS.strm_in_listed bmapS d LBL pv (gz_inf_blks s) ->
      cpre IRESET_STACK_S 0 m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => InflateSync.inflateResetH_m (ZHooksS.gh_z hk) s z) d) st
        (GzReadCalleeS.callee_postR psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B m
           (fun a => (pv + 12 <= a < pv + GzReadCalleeS.ZSTRM_SIZE_R)
                     \/ gz_blks_fp (bmapS (DState.d_blocks d) LBL) (gz_inf_blks s) a)
           (fun res => snd res)
           (fun res d' LBL' m' => let '(sz, _) := res in let '(s', z') := sz in
              exists fr, fr = match InflateState.is_window_blk s, InflateState.is_window_blk s' with
                              | Some bw, None => [bw] | _, _ => [] end
              /\ GzCloseCalleeS.freed_post bmapS d d' LBL LBL' fr
              /\ Permutation (gz_inf_blks s) (fr ++ gz_inf_blks s')
              /\ gz_infrep m' (bmapS (DState.d_blocks d') LBL') pv z' s'
              /\ InflateCarReq.CARq s'))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_inflateReset) fc None m (seg_rom psegsS)).
End GzReadCalleeN.
