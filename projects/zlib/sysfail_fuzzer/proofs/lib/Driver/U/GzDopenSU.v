(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzDopenM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzDopenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzOpenSU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzDopenU.
  Context {rc : runConstT}.
   
  Variable psegsS : list Segment.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variables (f_gz_open f_gz_error : Z).
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variables (GZOPEN_STACK_S GZERROR_STACK_S : Z).
  Variable f_gzdopen : Z.
  Variable GZDOPEN_STACK_S : Z.

   
  Definition gzdopen_spec_sU_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
           (mode : list Z) (fd lo B : Z),
      bv_signed a0 = fd -> gz_s32 fd ->
      GzOpenS.cstr psegsS str_out m (bv_unsigned a1) mode -> 0 < bv_unsigned a1 ->
      GzOpenS.kept SYS_B sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a1) mode ->
      GzOpenS.cpre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZDOPEN_STACK_S GzDopenS.GZDOPEN_TICKS
        m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (GzDopenS.gzdopen_z fd mode d) st
        (GzOpenSU.gz_open_postU psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gzdopen) fc None m (seg_rom psegsS)).

   
  Lemma gzdopen_U_plain :
    gzdopen_spec_sU_stmt ->
    @GzDopenS.gzdopen_spec_s_stmt rc psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS
      prelro0S rclientS bmapS gz_defrep gz_infrep f_gzdopen GZDOPEN_STACK_S.
  Proof.
    intros H. unfold gzdopen_spec_sU_stmt in H. unfold GzDopenS.gzdopen_spec_s_stmt. intros.
    eapply implM_mono.
    - eapply H; eassumption.
    - intros res st' ms' HQ. apply GzOpenSU.gz_open_postU_post. exact HQ.
  Qed.
End GzDopenU.
