(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzOpenS.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzOpenB.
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

   
  Definition path_slackB (LBs : list block) (sp tp : word) (a : Z) (path : list Z) : Prop :=
    exists b : block,
      In b LBs /\ blk_addr b <= a /\ a + Z.of_nat (length path) + 1 <= blk_addr b + blk_size b
      /\ GzOpenS.kept_ro psegsS SYS_B sched_fp rclientS LBs sp tp a (Z.of_nat (length path) + 1).

  Definition gz_open_spec_s_stmtB : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
           (path mode : list Z) (fd lo B : Z),
      GzOpenS.cstr psegsS str_out m (bv_unsigned a0) path -> 0 < bv_unsigned a0 ->
      GzOpenS.kept SYS_B sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a0) path ->
      path_slackB (LB ++ LBL) sp tp (bv_unsigned a0) path ->
      Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX ->
      bv_signed a1 = fd -> gz_s32 fd ->
      GzOpenS.cstr psegsS str_out m (bv_unsigned a2) mode -> 0 < bv_unsigned a2 ->
      GzOpenS.kept SYS_B sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a2) mode ->
      @GzOpenS.cpre rc psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS
        m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (GzOpenS.gz_open_z path fd mode d) st
        (GzOpenS.gz_open_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gz_open) fc None m (seg_rom psegsS)).

   
  Lemma gz_open_spec_s_stmtB_of :
    @GzOpenS.gz_open_spec_s_stmt rc psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS
      prelro0S rclientS f_gz_open bmapS gz_defrep gz_infrep GZOPEN_STACK_S -> gz_open_spec_s_stmtB.
  Proof.
    intros H. unfold gz_open_spec_s_stmtB. intros until B. intros Hc Hp Hk _ Hl Hf Hs Hcm Hpm Hkm Hpre.
    exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m st d LB LBL path mode fd lo B Hc Hp Hk Hl Hf Hs Hcm Hpm Hkm Hpre).
  Qed.
End GzOpenB.
