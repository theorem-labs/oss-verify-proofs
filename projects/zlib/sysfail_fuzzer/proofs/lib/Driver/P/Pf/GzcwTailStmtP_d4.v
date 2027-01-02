(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzCloseM GzCloseCalleeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallConcP GzCloseS AddrPS GzZrC0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzcwSeqP_d1 GzcwInvP_d1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.
#[local] Abbreviation Lof d LBL := (GzCallConcP.gzc_bmap (DState.d_blocks d) LBL).

Section GzcwTail.
  Context {rc : runConstT}.

  Definition gzw_tail_stmt (Tg : Z) : Prop :=
    forall (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (fc0 : bv 32) (lo B p : Z)
           (g0 : gzst) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j : list byte) (m1 : mem)
           (mF : mem) (stF : PState) (dF : DS) (LBLF : list block) (fcF : bv 32) (g2 : gzst) (ret1 : Z)
           (raF t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
      0 < p -> 0 <= Tg ->
       
      GzZrC0.ZCPRE GzCloseS.GZCLOSE_STACK_S GzCloseM.GZCLOSE_TICKS_S m0 st0 d0 LB LBL0 ra sp tp fc0 lo B ->
      Frame.munch [(bv_unsigned sp - 32, bv_unsigned sp)] m0 m1 -> Frame.wmono PS m0 m1 ->
       
      GzcwInvP_d1.INVW GzCloseS.GZCLOSE_STACK_S d0 LB LBL0 ra sp tp lo B p g0 s0 s1 j m1 mF stF dF LBLF fcF g2 ->
      GzZrC0.ZWH mF dF LBLF p g2 ->
      DState.d_alloc_n dF + Tg <= DState.d_alloc_n d0 + GzCloseM.GZCLOSE_TICKS_S ->
       
      - 2 ^ 31 <= ret1 < 2 ^ 31 ->
       
      gz_self g2 = gz_self g0 ->
      (forall b, In b (gz_blks g2) -> In b (gz_blks g0) \/ DState.d_alloc_n d0 <= Z.of_N b) ->
       
      Lof d0 LBL0 (gz_self g0) = Lof dF LBLF (gz_self g2) ->
      (forall b k, In b (gz_blks g2) -> Lof dF LBLF b = Some k -> In k LBL0 ->
         exists b0, In b0 (gz_blks g0) /\ Lof d0 LBL0 b0 = Some k) ->
      (forall k, In k LBL0 -> In k LBLF \/ exists b0, In b0 (gz_blks g0) /\ Lof d0 LBL0 b0 = Some k) ->
      implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzcwSeqP_d1.cw_k2 ret1 g2 hk) dF) stF
        (GzCloseS.gzclose_post_s PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
           GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL0 lo m0
           (GzCloseS.gzc_L GzCallConcP.gzc_bmap d0 LBL0) p g0 B)
        (MS (mkR raF (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 ret1)
                 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (AddrPS.f_gzclose_w + 96)) fcF None mF (seg_rom PS)).
End GzcwTail.
