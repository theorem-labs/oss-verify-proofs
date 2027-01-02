(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image AddrEval ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsSeekHeadAU GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation back := (wz (AddrAUS.f_gzgets+304)).
Module W := GzipGetsSeekHeadAU.

Theorem run R m p n top lo gp tp junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x3 x4 x7 x8 x9 x10 x11 t3 t4 t5 t6 fr fc :
  GzRdOpsNrLeafPfAU.nrl_geoA 144 top lo -> GzRdOpsNrLeafPfAU.nrl_fpA R 144 top ->
  rw_cells psegsAUS m (top-144) ([CB 40 junk]++GzipReadFrameA.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  mem_inv psegsAUS m -> stk psegsAUS m lo (top-144) ->
  evtF psegsAUS R (fun last=>last=MS (mkR ra (wz top) gp tp t0 t1 t2 s0 s1 (wz 0) (wz (-1)) a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None m (seg_rom psegsAUS) /\ stk psegsAUS m lo top)
    (MS (W.returned_regs p top back gp tp t0 t1 t2 n (-1) a1 a2 a3 a4 a5 a6 a7 x3 x4 x7 x8 x9 x10 x11 t3 t4 t5 t6)
      fr back fc None m (seg_rom psegsAUS)).
Proof.
  intros (LO & SP16 & SPH & SPL & IL) (RIMG & RSTK) FR MI ST. eapply evtF_cut;[apply W.error_return|].
  intros cut ->;unfold W.returned_regs,GzipReadFrameA.grd_savedA in *;cbn [app] in FR.
  do 16 zstep. release_frame FR ST top. zstep. replace (top-144+144) with top by ring;apply evtF_done;exact (conj eq_refl ST).
Qed.
