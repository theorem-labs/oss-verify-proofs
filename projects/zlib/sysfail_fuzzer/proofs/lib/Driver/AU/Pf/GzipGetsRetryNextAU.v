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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzRdOpsNrLeafPfAU GzRdOpsKNrLeafPfAU.
Module ByteRead := GzRdOpsKNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzWKitAU GzipReadFieldsAU GzipReadWrapperStatusAU GzipGetsOneWalkAU.
Module Gr := GzipReadFrameA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation io := AddrAUS.d_sc_io.
Local Notation frame_size := 144 (only parsing).

Local Notation pc off := (wz (AddrAUS.f_gzgets+off)).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsSeekHeadAU.
Module H := GzipGetsSeekHeadAU.

Lemma without_skip R m p top ra gp tp n t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x3 x4 x7 x8 x9 x10 x11 t3 t4 t5 t6 fr fc :
  gz_blkA m p -> gz_fpA R p -> rw_cells psegsAUS m (p+112) [C8 (wz 0)] ->
  evtF psegsAUS R (fun ms=>ms=MS (H.returned_regs p top ra gp tp t0 t1 t2 n 0 (wz 0) a2 a3 a4 a5 a6 a7
    x3 x4 x7 x8 x9 x10 x11 t3 t4 t5 t6) fr (pc 312) fc None m (seg_rom psegsAUS))
    (MS (mkR ra (wz (top-144)) gp tp t0 t1 t2 (wz n) (wz 0) a0 a1 a2 a3 a4 a5 a6 a7
      (wz p) x3 x4 (wz io) (wz SHB) x7 x8 x9 x10 x11 t3 t4 t5 t6) fr (pc 268) fc None m (seg_rom psegsAUS)).
Proof.
  intros (AL & SZ & RV) (FPB & FPS) SK. GzipReadFieldsAU.gr_sv p AL SZ RV FPS.
  do 3 zstep. GzWKitAU.vsh p 112 SV ESV. GzWKitAU.shz_rd SZ 14. do 2 zstep. if_false.
  do 2 zstep. if_true. apply evtF_done;reflexivity.
Qed.

Lemma after_success R m p top ra gp tp t0 t1 t2 n a1 a2 a3 a4 a5 a6 a7 x3 x4 x7 x8 x9 x10 x11 t3 t4 t5 t6 fr fc :
  evtF psegsAUS R (fun ms=>ms=MS (H.returned_regs p top ra gp tp t0 t1 t2 n 0 (wz (-1)) a2 a3 a4 a5 a6 a7
    x3 x4 x7 x8 x9 x10 x11 t3 t4 t5 t6) fr (pc 312) fc None m (seg_rom psegsAUS))
    (MS (H.returned_regs p top ra gp tp t0 t1 t2 n 0 a1 a2 a3 a4 a5 a6 a7 x3 x4 x7 x8 x9 x10 x11 t3 t4 t5 t6)
      fr (pc 304) fc None m (seg_rom psegsAUS)).
Proof. unfold H.returned_regs;do 2 zstep;if_false;apply evtF_done;reflexivity. Qed.
