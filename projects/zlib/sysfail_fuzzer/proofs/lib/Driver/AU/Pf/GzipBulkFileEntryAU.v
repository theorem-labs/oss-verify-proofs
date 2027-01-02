(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU GzipReadFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Module F:=GzipBulkReadFrameAU.
Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Definition link:=wz (AddrAUS.f_gz_read+760).
Definition count_address top:=top-240+132.
Lemma call p dst n got remain top lo R m ra gp tp t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 temp t3 t4 t5 t6 fr fc :
  let q:=top-240 in nrl_geoA 240 top lo -> nrl_fpA R 240 top ->
  evtF image R (fun last=>last=MS (F.registers link (wz q) gp tp t0 t1 t2 p got remain (wz p) (wz dst) (wz n)
        (wz (count_address top)) a4 a5 a6 a7 temp (wz dst) t3 t4 t5 t6) fr (wz AddrAUS.f_gz_load) fc None m (seg_rom image))
    (MS (F.registers ra (wz q) gp tp t0 t1 t2 p got remain a0 a1 (wz n) a3 a4 a5 a6 a7 temp (wz dst) t3 t4 t5 t6)
        fr (wz (AddrAUS.f_gz_read+744)) fc None m (seg_rom image)).
Proof.
  intros q (low & align & high & floor & im) (RIMG & RSTK).
  unfold F.registers,link,q,count_address,HIGHMEM_LO in *. do 4 zstep. apply evtF_done;reflexivity.
Qed.
Lemma progress p dst got remain top lo R m gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 temp t3 t4 t5 t6 fr fc :
  let q:=top-240 in nrl_geoA 240 top lo -> nrl_fpA R 240 top ->
  let regs:=F.registers link (wz q) gp tp t0 t1 t2 p got remain a0 a1 a2 a3 a4 a5 a6 a7 temp (wz dst) t3 t4 t5 t6 in
  evtF image R (fun last=>last=MS regs fr (wz (AddrAUS.f_gz_read+544)) fc None m (seg_rom image))
    (MS regs fr (ret_pc link) fc None m (seg_rom image)).
Proof.
  intros q geo (RIMG & RSTK) regs. replace (ret_pc link) with (wz (AddrAUS.f_gz_read+760)) by (apply bv_eq;vm_compute;reflexivity).
  unfold regs,F.registers. zstep. apply evtF_done;reflexivity.
Qed.
