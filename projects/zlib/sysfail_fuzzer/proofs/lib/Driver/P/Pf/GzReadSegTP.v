(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzReadSegP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Notation mem := (word -> option byte) (only parsing).

Section ReadT.
Variables (A lo : Z).
Variables (mode fd path size want inp outp direct how start level strategy reset seek msg : Z).
Variables (pad0 pad1 : list byte) (ni ti to : Z) (zp1 zp2 : list byte).

Local Notation hd have nxt pos eof past skip err :=
  (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek
           err msg pad0 pad1).
Local Notation zpub no ao := (zs_head ni 0 ti no ao to zp1 zp2).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : AddrPS.img_hi <= lo.

#[local] Notation grd_main := (GzReadSegP.grd_main A lo).
#[local] Notation grd_skip := (GzReadSegP.grd_skip A lo).
#[local] Notation grd_ret := (GzReadSegP.grd_ret lo).

Lemma grd_len0T : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegsS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 112 -> bv_unsigned sp < 2^63 -> mem_inv psegsS m ->
  evt psegsS (grd_ret 0 [(bv_unsigned sp - 112, bv_unsigned sp)] (fun _ => True) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (wz 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_RD) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros STK LO1 SP63 MI.
  pose proof (munch_refl [(bv_unsigned sp - 112, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold GZ_RD. carve_frame 112%nat STK.
  do 8 zs. do 7 zs. br_true. do 9 zs. do 8 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold grd_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| exact I].
Qed.

 
Lemma grd_noskipT : forall (len buf have nxt pos eof past err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegsS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 112 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (hd have nxt pos eof past 0 err) -> 0 < len < 2^31 -> mem_inv psegsS m ->
  evt psegsS (grd_main len buf 0 [(bv_unsigned sp - 112, bv_unsigned sp)] (fun m' => rw_cells psegsS m' A (hd have nxt pos eof past 0 err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz buf) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_RD) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros STK LO1 SP63 GH HL MI.
  pose proof (munch_refl [(bv_unsigned sp - 112, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold GZ_RD. carve_frame 112%nat STK.
  do 8 zs. do 7 zs. br_false. do 5 zs. br_true. do 5 zs.
  apply evt_done. unfold grd_main. do 21 eexists. split; [reflexivity|].
  split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

 
Lemma grd_toskipT : forall (len buf have nxt pos eof past skip err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegsS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 112 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (hd have nxt pos eof past skip err) -> 0 < skip < 2^63 -> 0 < len < 2^31 -> mem_inv psegsS m ->
  evt psegsS (grd_skip len buf skip [(bv_unsigned sp - 112, bv_unsigned sp)] (fun m' => rw_cells psegsS m' A (hd have nxt pos eof past skip err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz buf) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_RD) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros STK LO1 SP63 GH HS HL MI.
  pose proof (munch_refl [(bv_unsigned sp - 112, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold GZ_RD. carve_frame 112%nat STK.
  do 8 zs. do 7 zs. br_false. do 5 zs. br_false. do 2 zs.
  apply evt_done. unfold grd_skip. do 24 eexists. split; [reflexivity|].
  split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

 
 
 

 
End ReadT.
