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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzReadSegP GzReadSegGP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Notation mem := (word -> option byte) (only parsing).
Section ReadAny.
Variables (A lo : Z).
Variables (mode fd path size want inp outp direct how start level strategy reset seek msg : Z).
Variables (pad1 : list byte).
Local Notation hdp p0 have nxt pos eof past skip err :=
  (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek
           err msg p0 pad1).
Local Notation CTX P := (0 < A -> A + GZ_STATE_SIZE <= lo -> AddrPS.img_hi <= lo -> P).
 
Definition grc_read_any_spec : Prop := CTX (
  forall (p0 : list byte) (len buf got h have nxt pos eof past skip err : Z) (E : word)
    (ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m A (hdp p0 have nxt pos eof past skip err) -> - 2^31 <= fd < 2^31 ->
  0 <= h < len -> len < 2^31 -> 0 <= buf -> buf + len < 2^64 ->
  evt psegsS (fun ms' => exists t0' t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
               ms' = MS (mkR (wz PC_GRC_RET) (wz (bv_unsigned sp + -112)) gp tp t0' t1' t2' (wz A) (wz len) (wz fd)
                             (wz (buf + h)) (wz (Z.min (len - h) 1073741824)) a3' a4' a5' a6' a7'
                             (wz buf) (wz got) E (wz (-1)) (wz 1) (wz 4294967295) (wz 11) (wz h) (wz len) (wz len)
                             t3' t4' t5' t6')
                        F (wz GI_READ) fc None m (seg_rom psegsS))
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) E (wz (-1)) (wz 1) (wz 4294967295) (wz 11) (wz h) (wz len) (wz len) t3 t4 t5 t6)
        F (wz PC_GRC_LOOP) fc None m (seg_rom psegsS))).
End ReadAny.
Definition grc_read_any_stmt : Prop := ltac:(rgs_close grc_read_any_spec).
Local Ltac ctx_head :=
  intros A lo mode fd path size want inp outp direct how start level strategy reset seek msg pad1 HA HAlo Hlo.
Theorem grc_read_any_ok : grc_read_any_stmt.
Proof.
  unfold grc_read_any_stmt, grc_read_any_spec. ctx_head.
  intros until m. intros GH HFD HH HL HB HB2.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRC_LOOP. do 3 zs.
  destruct (Z_lt_dec (len - h) 1073741824) as [LT|GE].
  - br_true. do 5 zs. rewrite Z.min_l by lia. rewrite ?(Z.mod_small h 4294967296) by lia.
    apply evt_done. do 12 eexists. reflexivity.
  - br_false. do 6 zs. rewrite Z.min_r by lia. rewrite ?(Z.mod_small h 4294967296) by lia.
    apply evt_done. do 12 eexists. reflexivity.
Qed.
