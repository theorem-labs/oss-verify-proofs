(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame RunConst MState PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzPathS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzOpenSB.
Local Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section Call.
  Context {rc : runConstT}.
  Variables (segments : list Segment) (pc SYS_B : Z).
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable GZOPEN_STACK_S : Z.
  Variable finish : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (LB LBL : list block) (lo B : Z) (m : mem) (d : DS),
    (option GzStateS.gzst * DS) -> PState -> machine_state -> Prop.

  Definition statement : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
           (path mode : list Z) (lo B : Z),
      GzOpenS.cstr segments str_out m (bv_unsigned a0) path -> 0 < bv_unsigned a0 ->
      GzOpenS.kept SYS_B sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a0) path ->
      GzOpenSB.path_slackB segments SYS_B sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a0) path ->
      Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX ->
      GzOpenS.cstr segments str_out m (bv_unsigned a1) mode -> 0 < bv_unsigned a1 ->
      GzOpenS.kept SYS_B sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a1) mode ->
      @GzOpenS.cpre rc segments SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZOPEN_STACK_S
        GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
      implM segments (GzOpenS.gz_open_z path (-1) mode d) st
        (finish ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 pc) fc None m (seg_rom segments)).
End Call.
