(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Mem Cells PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadFrameAU GzRdOpsNrLeafPfAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipReadFrameAU. Local Notation wz:=(Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadFrameAU.
Module Reg:=GzipBulkReadFrameAU.
Definition at_head R m lo p dst got n ra (sp:word) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc ms :=
  let top:=bv_unsigned sp in let q:=top-240 in
  exists j1 old link t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 temp t3 t4 t5 t6 fr,
    ms=MS (Reg.registers link (wz q) gp tp t0 t1 t2 p got n a0 a1 a2 a3 a4 a5 a6 a7 temp (wz dst) t3 t4 t5 t6)
       fr (wz (AddrAUS.f_gz_read+376)) fc None m (seg_rom psegsAUS) /\
    F.grd_midA m R top lo (Reg.fixed p++CB 4 j1::C4 old::F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) /\
    gz_blkA m p /\ gz_fpA R p /\ p+248<=lo.
