(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU GzipReadFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).


Definition frame_size:Z:=192.
Definition resume:=wz (AddrAUS.f_gz_fetch+444).

Theorem from_look top lo R m saved_bytes link gp tp t0 t1 t2 current0 current1 b1 b2 b3 b4 b5 b6 b7
    current2 current3 current4 current5 current6 current7 current8 current9 current10 current11 t3 t4 t5 t6 fr fc
    ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :
  let sp:=top-frame_size in
  nrl_geoA frame_size top lo -> nrl_fpA R frame_size top -> mem_inv psegsAUS m -> stk psegsAUS m lo sp ->
  rw_cells psegsAUS m sp (CB 88 saved_bytes::grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  evtF psegsAUS R (fun last=>exists y1,
    last=MS (mkR ra (wz top) gp tp t0 t1 t2 s0 s1 (wz (-1)) y1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6) fr (ret_pc ra) fc None m (seg_rom psegsAUS) /\ stk psegsAUS m lo top)
    (MS (mkR link (wz sp) gp tp t0 t1 t2 current0 current1 (wz (-1)) b1 b2 b3 b4 b5 b6 b7
       current2 current3 current4 current5 current6 current7 current8 current9 current10 current11 t3 t4 t5 t6)
       fr resume fc None m (seg_rom psegsAUS)).
Proof.
  intros sp (lower & align & high & floor & img) (RIMG & RSTK) MI ST FR.
  unfold sp,frame_size,resume,grd_savedA,HIGHMEM_LO in *. do 2 zstep. try if_true.
  do 14 zstep. zstep. release_frame FR ST top. zstep.
  replace (top-192+192) with top by ring.
  apply evtF_done;eexists;split;[reflexivity|exact ST].
Qed.
