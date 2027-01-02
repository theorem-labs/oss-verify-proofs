(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzErrorS GzSetparamsM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP GzSetparamsS.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzSetparamsU.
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
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> gzst -> Prop.
  Variable strerror_m : Z -> list Z.
  Variable f_gzsetparams : Z.
  Variable GZSETPARAMS_STACK_S : Z.

  

  Definition gzsetparams_stmtU : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
           (p : Z) (g : gzst) (level strategy lo B : Z),
      bv_unsigned a0 = p -> (0 < p /\ p mod 8 = 0) ->
      bv_signed a1 = level -> gz_s32 level -> bv_signed a2 = strategy -> gz_s32 strategy ->
      GzSetparamsS.gzsp_handle psegsS bmapS gz_defrep gz_infrep gz_rhinv m (DState.d_blocks d) LBL p g ->
      GzCallP.gz_call_pre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
        GZSETPARAMS_STACK_S GzSetparamsS.GZSETPARAMS_TICKS m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (GzSetparamsS.gzsetparams_z strerror_m g level strategy d) st
        (GzSetparamsS.gzsetparams_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep
           gz_infrep gz_rhinv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL (DState.d_blocks d) p g lo m B d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gzsetparams) fc None m (seg_rom psegsS)).

   
  Lemma gzsetparams_U_of_plain :
    @GzSetparamsS.gzsetparams_stmtP rc psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
      bmapS gz_defrep gz_infrep gz_rhinv strerror_m f_gzsetparams GZSETPARAMS_STACK_S ->
    gzsetparams_stmtU.
  Proof.
    intros H. unfold GzSetparamsS.gzsetparams_stmtP in H. unfold gzsetparams_stmtU.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g level strategy lo B Hp Hal.
    exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m st d LB LBL p g level strategy lo B Hp (proj1 Hal)).
  Qed.
End GzSetparamsU.
