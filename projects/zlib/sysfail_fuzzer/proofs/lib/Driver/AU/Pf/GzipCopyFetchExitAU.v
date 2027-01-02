(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU GzipReadFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz:=(Z_to_bv 64). Local Notation image:=psegsAUS.
Theorem return_to_fetch code top lo R m ra gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    link c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 f fc pad :
  let sp:=top-192 in code=0 \/ code= -1 ->
  rw_cells image m sp (CB 88 pad::grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  nrl_geoA 192 top lo -> nrl_fpA R 192 top -> mem_inv image m -> stk image m lo sp ->
  evtF image R (fun ms=>ms=MS (mkR ra (wz top) gp tp t0 t1 t2 s0 s1 (wz code) (wz code) a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) f (ret_pc ra) fc None m (seg_rom image))
    (MS (mkR link (wz sp) gp tp t0 t1 t2 c0 c1 (wz code) a1 a2 a3 a4 a5 a6 a7 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
       t3 t4 t5 t6) f (wz (AddrAUS.f_gz_fetch+692)) fc None m (seg_rom image)).
Proof.
  intros sp possible FR (bottom & align & high & floor & img) (RIMG & RSTK) MI ST.
  unfold sp,grd_savedA,HIGHMEM_LO in *. destruct possible as [-> | ->].
  all:do 3 zstep;do 14 zstep;zstep;release_frame FR ST top;zstep;apply evtF_done;
    replace (top-192+192) with top by ring;reflexivity.
Qed.
