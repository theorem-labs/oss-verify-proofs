(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzHandleSU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzSeekU.
  Context {rc : runConstT}.
   
  Variable psegsS : list Segment.
  Variable SYS_B : Z.
  Variables (f_gzrewind f_gzseek64 f_gzseek : Z).
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variables (GZREWIND_STACK_S GZSEEK64_STACK_S GZSEEK_STACK_S : Z).

   
   
   
  Definition gz_seek_preU (D TICKS : Z) (a0 ra : word) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z)
      (g : gzst) (sp tp : word) (fc : bv 32) (lo B : Z) : Prop :=
    @GzSeekPS.gz_seek_pre rc psegsS SYS_B RHEAP lbl_relS bmapS sched_rep rauxv_okS RATPS prelro0S gz_defrep gz_infrep
      D TICKS a0 ra m st d LB LBL p g sp tp fc lo B
    /\ GzHandleSU.gz_ptrU p.    

   
   
   
  Definition gzrewind_spec_sU_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B : Z),
      gz_seek_preU GZREWIND_STACK_S GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      implM psegsS (GzSeekPS.gzrewind_z g d) st
        (GzSeekPS.gz_seek_post psegsS SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS gz_defrep gz_infrep
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gzrewind) fc None m (seg_rom psegsS)).

   
   
   
  Definition gzseek64_spec_sU_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (offset whence lo B : Z),
      bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
      gz_seek_preU GZSEEK64_STACK_S GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      GzBoundS.gz_bndU g ->    
      implM psegsS (GzSeekPS.gzseek64_z g offset whence d) st
        (GzSeekPS.gz_seek_post psegsS SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS gz_defrep gz_infrep
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gzseek64) fc None m (seg_rom psegsS)).

   
   
   
  Definition gzseek_spec_sU_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (offset whence lo B : Z),
      bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
      gz_seek_preU GZSEEK_STACK_S GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      GzBoundS.gz_bndU g ->    
      implM psegsS (GzSeekPS.gzseek_z g offset whence d) st
        (GzSeekPS.gz_seek_post psegsS SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS gz_defrep gz_infrep
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gzseek) fc None m (seg_rom psegsS)).

   
   
   
  Lemma gz_seek_preU_pre : forall D TICKS a0 ra m st d LB LBL p g sp tp fc lo B,
    gz_seek_preU D TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
    @GzSeekPS.gz_seek_pre rc psegsS SYS_B RHEAP lbl_relS bmapS sched_rep rauxv_okS RATPS prelro0S gz_defrep gz_infrep
      D TICKS a0 ra m st d LB LBL p g sp tp fc lo B.
  Proof. intros D TICKS a0 ra m st d LB LBL p g sp tp fc lo B H. exact (proj1 H). Qed.

  Lemma gzrewind_U_of_plain :
    @GzSeekPS.gzrewind_spec_s_stmt rc psegsS SYS_B f_gzrewind RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS
      prelro0S gz_defrep gz_infrep GZREWIND_STACK_S ->
    gzrewind_spec_sU_stmt.
  Proof.
    intros H. unfold GzSeekPS.gzrewind_spec_s_stmt in H. unfold gzrewind_spec_sU_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g lo B Hp.
    exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m st d LB LBL p g lo B (proj1 Hp)).
  Qed.

  Lemma gzseek64_U_of_plain :
    @GzSeekPS.gzseek64_spec_s_stmt rc psegsS SYS_B f_gzseek64 RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS
      prelro0S gz_defrep gz_infrep GZSEEK64_STACK_S ->
    gzseek64_spec_sU_stmt.
  Proof.
    intros H. unfold GzSeekPS.gzseek64_spec_s_stmt in H. unfold gzseek64_spec_sU_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g offset whence lo B H1 H2 H3 Hp _.
    exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m st d LB LBL p g offset whence lo B H1 H2 H3 (proj1 Hp)).
  Qed.

  Lemma gzseek_U_of_plain :
    @GzSeekPS.gzseek_spec_s_stmt rc psegsS SYS_B f_gzseek RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS
      prelro0S gz_defrep gz_infrep GZSEEK_STACK_S ->
    gzseek_spec_sU_stmt.
  Proof.
    intros H. unfold GzSeekPS.gzseek_spec_s_stmt in H. unfold gzseek_spec_sU_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g offset whence lo B H1 H2 H3 Hp _.
    exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m st d LB LBL p g offset whence lo B H1 H2 H3 (proj1 Hp)).
  Qed.
End GzSeekU.
