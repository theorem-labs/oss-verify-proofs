(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzRdOpsNrLeafPfAU GzRdOpsKNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadWrapperAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAUS.f_gzread+off)).
Local Notation ev := (ExecF.evtF psegsAUS).
Lemma finish ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
  orig_ra orig_s0 orig_s1 orig_s2 orig_s3 orig_s4 orig_s5 orig_s6 orig_s7 orig_s8 fr fc m R lo len :
  0<len<2^31 -> GzRdOpsNrLeafPfAU.nrl_geoA 80 sp lo -> GzRdOpsNrLeafPfAU.nrl_fpA R 80 sp ->
  rw_cells psegsAUS m (sp-80) (GzipReadWrapperAU.saved orig_ra orig_s0 orig_s1 orig_s2 orig_s3 orig_s4 orig_s5 orig_s6 orig_s7 orig_s8) ->
  stk psegsAUS m lo (sp-80) -> mem_inv psegsAUS m ->
  ev R (fun ms =>
    ms=MS (mkR orig_ra (wz sp) gp tp t0 t1 t2 orig_s0 orig_s1 (wz len) a1 a2 a3 a4 a5 a6 a7
      orig_s2 orig_s3 orig_s4 orig_s5 orig_s6 orig_s7 orig_s8 s9 s10 s11 t3 t4 t5 t6)
      fr (ret_pc orig_ra) fc None m (seg_rom psegsAUS) /\ stk psegsAUS m lo sp)
    (MS (mkR ra (wz (sp-80)) gp tp t0 t1 t2 s0 s1 (wz len) a1 a2 a3 a4 a5 a6 a7
          s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (pc 268) fc None m (seg_rom psegsAUS)).
Proof.
  intros positive geometry fp saved_frame stack memory.
  pose proof (proj1 fp) as RIMG.
  zstep. zstep. rewrite Z.add_0_r,GzipReadFrameA.swrap32_smallL by lia. zstep. brF_t nonzero.
  eapply GzipReadWrapperAU.leave; first [eassumption|lia].
Qed.
