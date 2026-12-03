(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image AddrEval ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsSkipSiteA GzSkipWalkA GzipGetsBufferedEntryA GzipReadFrameA GzRdOpsNrLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma run R m p len top lo gp tp junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms :
  GzRdOpsNrLeafPfA.nrl_geoA 176 top lo -> GzRdOpsNrLeafPfA.nrl_fpA R 176 top ->
  rw_cells psegsAS m (top-176) (GzipGetsBufferedEntryA.slots junk p len (p+120)++
    GzipReadFrameA.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  mem_inv psegsAS m -> stk psegsAS m lo (top-176) ->
  GzipGetsSkipSiteA.failed p ra ra gp tp m top ms ->
  ExecF.evtF psegsAS R (fun last=>exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr,
    last=MS (mkR ra (wz top) gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (ret_pc ra) (ms_fcsr ms) None m (seg_rom psegsAS) /\ stk psegsAS m lo top) ms.
Proof.
  intros (LO & SP16 & SPH & SPL & IL) (RIMG & RSTK) FR MI ST
    (link & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & fc & ->).
  unfold GzSkipWalkA.sk_msA,GzipGetsSkipSiteA.loop,GzipGetsSkipSiteA.registers,GzipGetsBufferedEntryA.slots,GzipReadFrameA.grd_savedA in *;
    cbn [app GzSkipWalkA.r_s0 GzSkipWalkA.r_s1 GzSkipWalkA.r_s2 GzSkipWalkA.r_s3 GzSkipWalkA.r_s4 GzSkipWalkA.r_s5
      GzSkipWalkA.r_s6 GzSkipWalkA.r_s7 GzSkipWalkA.r_s8 GzSkipWalkA.r_s9 GzSkipWalkA.r_s10 GzSkipWalkA.r_s11] in *.
  change (top + - (176)) with (top-176).
  do 14 zstep. release_frame FR ST top. zstep. replace (top-176+176) with top by ring.
  apply evtF_done. exists t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr. exact (conj eq_refl ST).
Qed.
