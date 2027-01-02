(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes ITree Nodes SysStep RunConst FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzReadM GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS DPSImg GzCallP GzReadP GzqStmtPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRun GzBoundS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.                
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation psegsS := DPSImg.psegsS.

Section GzqCallK.
  Context {rc : runConstT}.
   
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
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZLOOK_DEPTH_S : Z.

   
  Definition gzdirect_postK (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (d : DS) (LB LBL : list block)
      (lo p B : Z) (g : gzst) (m : mem) : ((Z * gzst) * DS) -> PState -> machine_state -> Prop :=
    fun res st' ms' => let '((r, g'), d') := res in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (LBL' : list block),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom psegsS)
      /\ GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL
           (gzfp (bmapS (DState.d_blocks d) LBL) p g) lo m st' d' m' LBL' fc' B
      /\ gzrep psegsS gz_defrep gz_infrep m' (bmapS (DState.d_blocks d') LBL') p g'
      /\ gz_in_heap (bmapS (DState.d_blocks d') LBL') g' LBL'
      /\ (gz_mode g' = GZ_READ -> GzReadM.gz_rhinv g' /\ GzReadRun.gz_wq g' /\ GzReadRun.gz_ui g'
            /\ GzReadRun.gz_msgok g' /\ GzReadRun.gz_rdWB g' /\ (gz_how g' = COPY -> gz_avail_in g' = 0))
      /\ (gz_mode g' = GZ_READ -> GzReadPW2.rd_f2s g' d')
       
      /\ GzCallP.gz_lkeep bmapS d d' LBL LBL'
       
      /\ (forall b, In b (gz_blks g) -> In b (gz_blks g') ->
            bmapS (DState.d_blocks d') LBL' b = bmapS (DState.d_blocks d) LBL b)
       
      /\ (GzqS.gzdirect_looks g = false ->
            (forall a, p <= a < p + 248 -> m' (wa a) = m (wa a))
            /\ (forall b k a, In b (gz_owned g) -> In b (gz_blks g') -> bmapS (DState.d_blocks d) LBL b = Some k ->
                  blk_addr k <= a < blk_addr k + blk_size k -> m' (wa a) = m (wa a))).

   
  Definition gzdirect_stmtPSK : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B : Z),
      bv_unsigned a0 = p ->
      0 < p ->
      gzrep psegsS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
      gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
      (gz_mode g = GZ_READ -> GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
         /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g /\ (gz_how g = COPY -> gz_avail_in g = 0)
         /\ GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP) ->
      (gz_mode g = GZ_READ -> GzReadPW2.rd_f2s g d) ->
      @GzCallP.gz_call_pre rc psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
        (GzqStmtPS.GZDIRECT_STACK_S GZLOOK_DEPTH_S) GzReadP.GZLOOK_TICKS_S m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (gzdirect_z g d) st
        (gzdirect_postK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gzdirect) fc None m (seg_rom psegsS)).

   
  Lemma gzdirect_postK_post : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m res st' ms',
    gzdirect_postK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m res st' ms' ->
    GzqStmtPS.gzdirect_post RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep
      ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m res st' ms'.
  Proof using Type.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m [[r g'] d'] st' ms'
      (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F' & fc' & m' & LBL' & E & P1 & P2 & P3 & P4 & _).
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fc', m', LBL'.
    exact (conj E (conj P1 (conj P2 (conj P3 (fun HR => proj1 (P4 HR)))))).
  Qed.
End GzqCallK.
