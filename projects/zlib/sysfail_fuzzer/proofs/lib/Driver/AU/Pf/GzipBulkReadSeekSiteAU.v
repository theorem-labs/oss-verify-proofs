(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzipReadFrameAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadFieldsAU GzWKitAU.
Local Notation wz:=(Z_to_bv 64). Local Notation img:=psegsAUS.
Local Notation pc n:=(wz (AddrAUS.f_gz_read+n)).
Local Notation link:=(pc 128).

Lemma enter top R m ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  let q:=wz (top-240) in nrl_fpA R 240 top ->
  evtF img R (fun ms=>ms=MS (mkR link q gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
     fr (wz AddrAUS.f_gz_skip) fc None m (seg_rom img))
    (MS (mkR ra q gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
     fr (pc 124) fc None m (seg_rom img)).
Proof. intros q (RIMG & RSTK). unfold q. zstep. apply evtF_done;reflexivity. Qed.

Lemma success top R m gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  let q:=wz (top-240) in nrl_fpA R 240 top ->
  evtF img R (fun ms=>ms=MS (mkR link q gp tp t0 t1 t2 s0 s1 (wz 0) (wz (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
     fr (pc 136) fc None m (seg_rom img))
    (MS (mkR link q gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
     fr link fc None m (seg_rom img)).
Proof. intros q (RIMG & RSTK). unfold q. do 2 zstep. apply evtF_done;reflexivity. Qed.

Lemma failure top lo R m ra gp tp t0 t1 t2 x0 x1 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
  s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  let q:=top-240 in nrl_geoA 240 top lo -> nrl_fpA R 240 top ->
  rw_cells img m (q+136) (grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  evtF img R (fun ms=>ms=MS (mkR ra (wz top) gp tp t0 t1 t2 s0 s1 (wz 0) (wz (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
     fr (ret_pc ra) fc None m (seg_rom img))
    (MS (mkR link (wz q) gp tp t0 t1 t2 x0 x1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6)
     fr link fc None m (seg_rom img)).
Proof.
  intros q (LO & SP16 & SPH & SPL & IL) (RIMG & RSTK) FR. unfold q,HIGHMEM_LO,grd_savedA in *.
  do 2 zstep. if_true. do 18 zstep. replace (top-240+240) with top by lia. apply evtF_done;reflexivity.
Qed.
