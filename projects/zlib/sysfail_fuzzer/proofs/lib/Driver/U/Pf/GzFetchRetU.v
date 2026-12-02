(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Port Require Import RehostTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Port Require Import RehostU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzFetchWalkU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Notation mem := (word -> option byte) (only parsing).

Section FetchRet.
Variables (A lo : Z) (gp tp : word).
Variables (pos mode fd path size want inp outp direct ag start past level strategy reset skip err msg : Z).
Variables (pa pd pad1 : list byte).

Local Notation head have nxt jk how eof :=
  (GzFetchWalkU.glk_hd have nxt pos mode fd path size want inp outp direct jk how ag start eof past level strategy
     reset skip err msg pa pd pad1).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : AddrUS.img_hi <= lo.
Hypothesis HA63 : A + GZ_STATE_SIZE < 2 ^ 63.
Hypothesis HAal : A mod 8 = 0.

Local Notation frm j s1 s0 ra := [CB 8 j; C8 s1; C8 s0; C8 ra].

Lemma gft_copy_ret_eq : forall (r have nxt jk how eof : Z) (j : list byte)
    (ra ra' sp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells DUSImg.psegsUS m (bv_unsigned sp + -32) (frm j s1 s0 ra) ->
  stk DUSImg.psegsUS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2 ^ 63 ->
  rw_cells DUSImg.psegsUS m A (head have nxt jk how eof) -> (r = 0 \/ r = -1) ->
  mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6) F (ret_pc ra) fc None m (seg_rom DUSImg.psegsUS))
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz 2) (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
            s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz GzFetchWalkU.PC_GFT_LRET) fc None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HA63 HAal.
  intros until m. intros FRm STK LO1 SP63 GH Hr MI.
  unfold GzFetchWalkU.glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63. unfold GzFetchWalkU.PC_GFT_LRET.
  destruct Hr as [-> | ->].
  all: do 6 zs; release_frame FRm STK (bv_unsigned sp); zs.
  all: repeat match goal with |- context [Z.b2z ?c + -1] =>
         let v := eval vm_compute in (Z.b2z c + -1) in change (Z.b2z c + -1) with v end.
  all: apply evt_done; do 14 eexists; reflexivity.
Qed.

 
Variables (ti to : Z) (zp1 zp2 : list byte).
Local Notation zpub ni ain no ao := (zs_head ni ain ti no ao to zp1 zp2).

Lemma gft_head_gzip_eq : forall (have nxt jk eof ni ain no ao : Z)
    (ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells DUSImg.psegsUS m A (head have nxt jk 2 eof) -> rw_cells DUSImg.psegsUS m (A + 136) (zpub ni ain no ao) ->
  0 <= size < 2 ^ 30 -> mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (fun ms' => exists a1 m',
               ms' = MS (mkR (wz GzFetchWalkU.PC_GFT_DECOMP) sp gp tp t0 t1 t2 (wz A) (wz 2) (wz A) a1 a2 a3 a4 a5 a6 a7
                             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz GDC_DECOMP) fc None m'
                        (seg_rom DUSImg.psegsUS)
               /\ rw_cells DUSImg.psegsUS m' A (head have nxt jk 2 eof)
               /\ rw_cells DUSImg.psegsUS m' (A + 136) (zpub ni ain outp (size * 2))
               /\ munch [(A + 160, A + 172)] m m' /\ wmono DUSImg.psegsUS m m' /\ mem_inv DUSImg.psegsUS m')
    (MS (mkR ra' sp gp tp t0 t1 t2 (wz A) (wz 2) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
        (wz GzFetchWalkU.PC_GFT_HEAD) fc None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HA63 HAal.
  intros until m. intros GH ZP Hsz MI.
  pose proof (munch_refl [(A + 160, A + 172)] m) as MU. pose proof (wmono_refl DUSImg.psegsUS m) as WM.
  unfold GzFetchWalkU.glk_hd in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold GzFetchWalkU.PC_GFT_HEAD, GzFetchWalkU.PC_GFT_DECOMP, GDC_DECOMP.
  do 2 zs. br_false. zs. br_false. do 7 zs.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [unfold GzFetchWalkU.glk_hd; exact GH|].
  split; [unfold zs_head; rewrite Z.shiftl_mul_pow2 in ZP by lia; exact ZP|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

 
Lemma gft_ret_eq : forall (r have nxt jk how eof : Z) (j : list byte)
    (ra ra' sp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells DUSImg.psegsUS m (bv_unsigned sp + -32) (frm j s1 s0 ra) ->
  stk DUSImg.psegsUS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2 ^ 63 ->
  rw_cells DUSImg.psegsUS m A (head have nxt jk how eof) ->
  mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6) F (ret_pc ra) fc None m (seg_rom DUSImg.psegsUS))
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz 2) a0 (wz r) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
            s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz GzFetchWalkU.PC_GFT_RET) fc None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HA63 HAal.
  intros until m. intros FRm STK LO1 SP63 GH MI.
  unfold GzFetchWalkU.glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63. unfold GzFetchWalkU.PC_GFT_RET.
  do 5 zs. release_frame FRm STK (bv_unsigned sp). zs.
  apply evt_done. do 14 eexists. reflexivity.
Qed.

 
Lemma gft_ret0_eq : forall (have nxt jk how eof : Z) (j : list byte)
    (ra ra' sp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells DUSImg.psegsUS m (bv_unsigned sp + -32) (frm j s1 s0 ra) ->
  stk DUSImg.psegsUS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2 ^ 63 ->
  rw_cells DUSImg.psegsUS m A (head have nxt jk how eof) ->
  mem_inv DUSImg.psegsUS m ->
  evt DUSImg.psegsUS (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6) F (ret_pc ra) fc None m (seg_rom DUSImg.psegsUS))
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz 2) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
            s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz GzFetchWalkU.PC_GFT_RET0) fc None m (seg_rom DUSImg.psegsUS)).
Proof using HA HAlo Hlo HA63 HAal.
  intros until m. intros FRm STK LO1 SP63 GH MI.
  unfold GzFetchWalkU.glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63. unfold GzFetchWalkU.PC_GFT_RET0.
  do 5 zs. release_frame FRm STK (bv_unsigned sp). zs.
  apply evt_done. do 14 eexists. reflexivity.
Qed.
End FetchRet.
