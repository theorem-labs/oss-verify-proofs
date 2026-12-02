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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzWKitAU GzipReadFieldsAU GzipBulkReadFrameAU.
Module Gr := GzipReadFrameA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation io := AddrAUS.d_sc_io.
Local Notation pc off := (wz (AddrAUS.f_gz_read+off)).
Local Notation regs := GzipBulkReadFrameAU.registers.
Local Notation view r off f fc m := (MS r f (pc off) fc None m (seg_rom psegsAUS)).
Local Notation cover R := (rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo)).

Lemma enter R m p got remaining link sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 temp dest t3 t4 t5 t6 fr fc :
  cover R ->
  evtF psegsAUS R (fun ms=>ms=MS (regs (pc 352) sp gp tp t0 t1 t2 p got remaining (wz p) a1 a2 a3 a4 a5 a6 a7 temp dest t3 t4 t5 t6)
    fr (wz AddrAUS.f_gz_fetch) fc None m (seg_rom psegsAUS))
    (view (regs link sp gp tp t0 t1 t2 p got remaining a0 a1 a2 a3 a4 a5 a6 a7 temp dest t3 t4 t5 t6) 344 fr fc m).
Proof. intros image. unfold regs. do 2 zstep. apply evtF_done;reflexivity. Qed.

Definition next code have : Z := if ((code=? -1) && (have=?0))%bool then 1064 else 376.

Theorem returned R m p got remaining link sp gp tp t0 t1 t2 code hv a1 a2 a3 a4 a5 a6 a7 temp dest t3 t4 t5 t6 fr fc :
  cover R -> (code=0 \/ code= -1) -> (code= -1 ->
    gz_blkA m p /\ gz_fpA R p /\ rw_cells psegsAUS m p [C4 (wz hv)] /\ 0<=hv<2^31) ->
  evtF psegsAUS R (fun ms=>exists b0 b1,ms=view
    (regs link sp gp tp t0 t1 t2 p got remaining b0 b1 a2 a3 a4 a5 a6 a7 temp dest t3 t4 t5 t6) (next code hv) fr fc m)
    (view (regs link sp gp tp t0 t1 t2 p got remaining (wz code) a1 a2 a3 a4 a5 a6 a7 temp dest t3 t4 t5 t6) 352 fr fc m).
Proof.
  intros image [->| ->] failed;unfold regs,next.
  - change (0 =? -1) with false. cbn [andb].
    do 2 zstep. if_false. do 4 zstep. if_false. apply evtF_done;do 2 eexists;reflexivity.
  - change (-1 =? -1) with true. cbn [andb].
    destruct (failed eq_refl) as ((AL & SZ & RV) & (FPB & FPS) & have & bounds).
    GzipReadFieldsAU.gr_sv p AL SZ RV FPS. GzipReadFieldsAU.first_shadow SZ SV.
    do 2 zstep. if_true. do 2 zstep. if_false. zstep.
    rewrite (sx32_small hv) by lia. zstep.
    destruct (Z.eqb_spec hv 0) as [->|nonzero].
    + if_false. zstep. unfold id in ESV;subst SV. apply evtF_done;do 2 eexists;reflexivity.
    + let K:=fresh "Hnonzero" in brF_t K;clear K. do 4 zstep. if_false. unfold id in ESV;subst SV. apply evtF_done;do 2 eexists;reflexivity.
Qed.
