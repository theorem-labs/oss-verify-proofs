(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation pc off := (wz (AddrAUS.f_gzfread+off)).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFreadBufferEnterAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzFwritePfA.
Module Native := GzRdOpsNrLeafPfAU.
Section Leaf.
Context {rc:runConstT}.
Theorem finish (R:footprint) (Q:machine_state->Prop) (fr:bvmap 5 word) (fc:bv 32) (m:word->option byte)
    (sp lo size count:Z) (junk:list byte)
    (ra old0 old1 old2 old3 old4 old5 link gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) :
  0<size<2^64 -> 0<=count<2^64 -> mem_inv image m -> stk image m lo (sp-64) ->
  Native.nrl_geoA 64 sp lo -> Native.nrl_fpA R 64 sp ->
  rw_cells image m (sp-64) (GzipFreadBufferEnterAU.saved ra old0 old1 old2 old3 old4 old5 junk) ->
  (stk image m lo sp ->
   Q (MS (mkR ra (wz sp) gp tp t0 t1 t2 old0 old1 (wz (count/size)) a1 a2 a3 a4 a5 a6 a7
       old2 old3 old4 old5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None m (seg_rom image))) ->
  evtF image R Q (MS (mkR link (wz (sp-64)) gp tp t0 t1 t2 (wz size) s1 (wz count) a1 a2 a3 a4 a5 a6 a7
       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (pc 0x150) fc None m (seg_rom image)).
Proof.
  intros sz n mi ST (low & aligned & high & floor & img) (imagefp & stackfp) FR next.
  assert (lo_range:0<=lo) by (destruct ST;assumption).
  unfold GzipFreadBufferEnterAU.saved in FR. zstep. brF_f nonzero.
  zstep. rewrite GzFwritePfA.gzg_divu_wz by lia.
  do 9 zstep. release_frame FR ST sp. zstep. replace (sp-64+64) with sp by lia. apply evtF_done. apply next. exact ST.
Qed.
End Leaf.
