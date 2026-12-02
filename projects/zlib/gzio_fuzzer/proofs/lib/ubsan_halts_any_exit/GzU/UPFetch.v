(* SPDX-License-Identifier: MIT *)
(** * GzU.UPFetch — U4: gz_fetch's contract on gzio's UBSan image ([usegs]), the empty-file paths, from
    GzR.PFetch (its gz_fetch part) and GzR.RFetch's gz_fetch segments

    gz_fetch at 0x19068 (its 32-byte frame holds s2, s1, s0 and ra; the state's alignment is checked after the
    frame): with [how = LOOK] it calls gz_look; on an empty file gz_look leaves [how = LOOK], so gz_fetch returns
    what gz_look returned ([gfu_to_look], [gfu_after_look]).  The callee: gz_look's contract
    ([GzReadContracts.gz_look_stmt] at [usegs], proved in GzU/UPLook).  gzdirect's part of GzR.PFetch is
    GzU/UPDirect. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image
  ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall GzLeaf GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContracts GzReadCalls GzRFrame PDecomp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import URLook UImage GzPcU UTrap UGiPcs UPAvailKit UReadKit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition PC_GFU_LOOK : Z := 0x194e0.   (* return from gz_look in gz_fetch *)

Local Ltac brf K := if_cases K; zify_cond K.
Local Ltac utrap_cmp K :=
  exfalso; revert K;
  repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
  simpl; intros K; first [discriminate K | lia].
Lemma gfu_land_ones64 : forall v, Z.land v 18446744073709551615 = v mod 18446744073709551616.
Proof. intros v. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma gfu_land_ones32 : forall v, Z.land v 4294967295 = v mod 4294967296.
Proof. intros v. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. reflexivity. Qed.
Local Ltac upre K := rewrite ?gfu_land_ones64, ?gfu_land_ones32 in K; rewrite ?zb_lxor_ones in K by lia.
Local Ltac utrap_slt K := exfalso; upre K; slt_norm K; lia.
Local Ltac utrap_lin K := exfalso; upre K; lia.
Local Ltac br_trap := let K := fresh "K" in if_cases K; br_norm K; [utrap_close K | clear K].
Local Ltac ubrx := let K := fresh "K" in brf K; try first [utrap_close K | utrap_cmp K | utrap_slt K | utrap_lin K];
  try clear K.

(* ------------------------------------------------------------------------- *)
(* The segments                                                              *)
(* ------------------------------------------------------------------------- *)

Definition PC_GFU_HEAD : Z := 0x194a4.
Definition PC_GFU_DECOMP : Z := 0x194cc.
Definition PC_GFU_TEST : Z := 0x194f0.
Definition PC_GFU_RET : Z := 0x19570.
Definition PC_GFU_RET0 : Z := 0x19510.
Definition GDC_DECOMP_U : Z := 0x19884.

Section FetchSeg.
Variables (A lo : Z) (gp tp : word).
Variables (pos mode fd path size want inp outp direct ag start past level strategy reset skip err msg : Z).
Variables (pa pd pad1 : list byte) (ti to : Z) (zp1 zp2 : list byte).

Local Notation head have nxt jk how eof :=
  (glk_hd have nxt pos mode fd path size want inp outp direct jk how ag start eof past level strategy reset skip err msg
          pa pd pad1).
Local Notation zpub ni ain no ao := (zs_head ni ain ti no ao to zp1 zp2).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : 0x3fae0 <= lo.
Hypothesis HA63 : A + GZ_STATE_SIZE < 2^63.

Local Notation frm j s1 s0 ra := [CB 8 j; C8 s1; C8 s0; C8 ra].

Local Notation FR ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 :=
  (mkR ra' sp gp tp t0 t1 t2 (wz A) (wz 2) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).

Lemma gft_entry_m1 : forall (have nxt jk how eof : Z)
    (ra sp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  A mod 16 = 0 ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head have nxt jk how eof) ->
  err <> -5 -> err <> 0 -> ag = 0 -> - 2 ^ 31 <= err < 2 ^ 31 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
               /\ stk usegs m' lo (bv_unsigned sp) /\ rw_cells usegs m' A (head have nxt jk how eof))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_FETCH) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros HAal STK LO1 SP63 GH Hm5 Hm0 Hag Herr MI. subst ag.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold GZ_FETCH. carve_frame 32%nat STK.
  do 7 zs. br_trap. do 3 zs. br_false. zs. br_false. do 2 zs. br_true.
  do 5 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold glk_hd; exact GH.
Qed.

Lemma gft_entry_go : forall (have nxt jk how eof : Z)
    (ra sp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  A mod 16 = 0 ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head have nxt jk how eof) ->
  (err = -5 \/ err = 0 \/ ag <> 0) -> - 2 ^ 31 <= err < 2 ^ 31 -> - 2 ^ 31 <= ag < 2 ^ 31 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists a0 a1 m' j,
               ms' = MS (FR ra (wz (bv_unsigned sp + -32)) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                            s11 t3 t4 t5 t6) F (wz PC_GFU_HEAD) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' (bv_unsigned sp + -32) (frm j s1 s0 ra)
               /\ stk usegs m' lo (bv_unsigned sp + -32)
               /\ rw_cells usegs m' A (head have nxt jk how eof)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_FETCH) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros HAal STK LO1 SP63 GH Hgo Herr Hag MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold GZ_FETCH, PC_GFU_HEAD. carve_frame 32%nat STK.
  do 7 zs. br_trap. do 3 zs.
  destruct (Z.eq_dec err (-5)) as [E5|N5].
  - br_true. zs.
    apply evt_done. do 4 eexists. split; [reflexivity|].
    split; [exact FR|]. split; [exact STK|]. split; [unfold glk_hd; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - br_false. zs. destruct (Z.eq_dec err 0) as [E0|N0].
    + br_true. zs.
      apply evt_done. do 4 eexists. split; [reflexivity|].
      split; [exact FR|]. split; [exact STK|]. split; [unfold glk_hd; exact GH|].
      split; [exact MU|]. split; [exact WM| eassumption].
    + br_false. do 2 zs. assert (Hag0 : ag <> 0) by (destruct Hgo as [E|[E|E]]; [contradiction| contradiction| exact E]).
      br_false. zs.
      apply evt_done. do 4 eexists. split; [reflexivity|].
      split; [exact FR|]. split; [exact STK|]. split; [unfold glk_hd; exact GH|].
      split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma gft_head_look : forall (have nxt jk eof : Z)
    (ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells usegs m A (head have nxt jk 0 eof) -> mem_inv usegs m ->
  evt usegs (fun ms' => ms' = MS (FR (wz PC_GFU_LOOK) sp t0 t1 t2 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                     s10 s11 t3 t4 t5 t6) F (wz GZ_LOOK) fc None m (seg_rom usegs))
    (MS (FR ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFU_HEAD) fc
        None m (seg_rom usegs)).
Proof.
  intros until m. intros GH MI. unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold PC_GFU_HEAD, PC_GFU_LOOK, GZ_LOOK.
  do 2 zs. br_true. do 2 zs.
  apply evt_done. reflexivity.
Qed.

Lemma gft_head_gzip : forall (have nxt jk eof ni ain no ao : Z)
    (ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells usegs m A (head have nxt jk 2 eof) -> rw_cells usegs m (A + 136) (zpub ni ain no ao) ->
  0 <= size < 2 ^ 30 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists a1 m',
               ms' = MS (FR (wz PC_GFU_DECOMP) sp t0 t1 t2 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                            t3 t4 t5 t6) F (wz GDC_DECOMP_U) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' A (head have nxt jk 2 eof)
               /\ rw_cells usegs m' (A + 136) (zpub ni ain outp (size * 2))
               /\ munch [(A + 136, A + 184)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (FR ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFU_HEAD) fc
        None m (seg_rom usegs)).
Proof.
  intros until m. intros GH ZP Hsz MI.
  pose proof (munch_refl [(A + 136, A + 184)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold glk_hd in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold PC_GFU_HEAD, PC_GFU_DECOMP, GDC_DECOMP_U.
  do 2 zs. br_false. zs. br_false. do 7 zs.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [unfold glk_hd; exact GH|].
  split; [unfold zs_head; rewrite Z.shiftl_mul_pow2 in ZP by lia; exact ZP|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma gft_ret : forall (r have nxt jk how eof : Z) (j : list byte)
    (ra ra' sp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) (frm j s1 s0 ra) ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head have nxt jk how eof) ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
               /\ stk usegs m' lo (bv_unsigned sp) /\ rw_cells usegs m' A (head have nxt jk how eof))
    (MS (FR ra' (wz (bv_unsigned sp + -32)) t0 t1 t2 a0 (wz r) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
            t6) F (wz PC_GFU_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FRm STK LO1 SP63 GH MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63. unfold PC_GFU_RET.
  do 5 zs. release_frame FRm STK (bv_unsigned sp). zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold glk_hd; exact GH.
Qed.

Lemma gft_ret0 : forall (have nxt jk how eof : Z) (j : list byte)
    (ra ra' sp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) (frm j s1 s0 ra) ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head have nxt jk how eof) ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
               /\ stk usegs m' lo (bv_unsigned sp) /\ rw_cells usegs m' A (head have nxt jk how eof))
    (MS (FR ra' (wz (bv_unsigned sp + -32)) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
            t6) F (wz PC_GFU_RET0) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FRm STK LO1 SP63 GH MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63. unfold PC_GFU_RET0.
  do 5 zs. release_frame FRm STK (bv_unsigned sp). zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold glk_hd; exact GH.
Qed.

Lemma gft_look_m1 : forall (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  mem_inv usegs m ->
  evt usegs (fun ms' => ms' = MS (FR (wz PC_GFU_LOOK) sp t0 t1 t2 (wz (-1)) (wz (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                                     s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFU_RET) fc None m (seg_rom usegs))
    (MS (FR (wz PC_GFU_LOOK) sp t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
        (wz PC_GFU_LOOK) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros MI. unfold PC_GFU_LOOK, PC_GFU_RET.
  do 2 zs. br_true.
  apply evt_done. reflexivity.
Qed.

Lemma gft_look_look : forall (have nxt jk eof : Z)
    (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells usegs m A (head have nxt jk 0 eof) -> mem_inv usegs m ->
  evt usegs (fun ms' => exists a0, ms' = MS (FR (wz PC_GFU_LOOK) sp t0 t1 t2 a0 (wz (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
                                                s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFU_RET0) fc None m
                                         (seg_rom usegs))
    (MS (FR (wz PC_GFU_LOOK) sp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
        (wz PC_GFU_LOOK) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH MI. unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63. unfold PC_GFU_LOOK, PC_GFU_RET0.
  do 2 zs. br_false. do 2 zs. br_true.
  apply evt_done. eexists. reflexivity.
Qed.

Lemma gft_look_go : forall (have nxt jk how eof : Z)
    (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells usegs m A (head have nxt jk how eof) -> how <> 0 -> - 2 ^ 31 <= how < 2 ^ 31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists a0, ms' = MS (FR (wz PC_GFU_LOOK) sp t0 t1 t2 a0 (wz (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
                                                s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFU_TEST) fc None m
                                         (seg_rom usegs))
    (MS (FR (wz PC_GFU_LOOK) sp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
        (wz PC_GFU_LOOK) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH Hh Hhr MI. unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold PC_GFU_LOOK, PC_GFU_TEST.
  do 2 zs. br_false. do 2 zs. br_false.
  apply evt_done. eexists. reflexivity.
Qed.

Lemma gft_dc_m1 : forall (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  mem_inv usegs m ->
  evt usegs (fun ms' => ms' = MS (FR (wz PC_GFU_DECOMP) sp t0 t1 t2 (wz (-1)) (wz (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
                                     s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFU_RET) fc None m (seg_rom usegs))
    (MS (FR (wz PC_GFU_DECOMP) sp t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GFU_DECOMP) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros MI. unfold PC_GFU_DECOMP, PC_GFU_RET.
  do 2 zs. br_false. zs.
  apply evt_done. reflexivity.
Qed.

Lemma gft_dc_go : forall (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  mem_inv usegs m ->
  evt usegs (fun ms' => ms' = MS (FR (wz PC_GFU_DECOMP) sp t0 t1 t2 (wz 0) (wz (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                                     s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFU_TEST) fc None m (seg_rom usegs))
    (MS (FR (wz PC_GFU_DECOMP) sp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GFU_DECOMP) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros MI. unfold PC_GFU_DECOMP, PC_GFU_TEST.
  do 2 zs. br_true.
  apply evt_done. reflexivity.
Qed.

(** The loop test, x.have <> 0: to the return of 0. *)
Lemma gft_test_have : forall (have nxt jk how eof : Z)
    (ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells usegs m A (head have nxt jk how eof) ->
  have <> 0 -> - 2 ^ 31 <= have < 2 ^ 31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists a0, ms' = MS (FR ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                                                s11 t3 t4 t5 t6) F (wz PC_GFU_RET0) fc None m (seg_rom usegs))
    (MS (FR ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFU_TEST) fc
        None m (seg_rom usegs)).
Proof.
  intros until m. intros GH Hc Hhv MI.
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63. unfold PC_GFU_TEST, PC_GFU_RET0.
  do 2 zs. br_true.
  apply evt_done. eexists. reflexivity.
Qed.

(** x.have = 0, eof and no input: to the return of 0 (a1 = 0). *)
Lemma gft_test_eof : forall (nxt jk how eof ni ain no ao : Z)
    (ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells usegs m A (head 0 nxt jk how eof) -> rw_cells usegs m (A + 136) (zpub ni ain no ao) ->
  eof <> 0 -> ain = 0 -> - 2 ^ 31 <= eof < 2 ^ 31 ->
  0 <= ain < 2 ^ 32 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists a0, ms' = MS (FR ra' sp t0 t1 t2 a0 (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                                                s11 t3 t4 t5 t6) F (wz PC_GFU_RET) fc None m (seg_rom usegs))
    (MS (FR ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFU_TEST) fc
        None m (seg_rom usegs)).
Proof.
  intros until m. intros GH ZP Hef Hain Hef2 Hai MI.
  unfold glk_hd in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo, HA63. unfold PC_GFU_TEST, PC_GFU_RET.
  subst ain. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs.
  apply evt_done. eexists. reflexivity.
Qed.

(** The loop test, again: x.have = 0 and (no eof or input left): to the head. *)
Lemma gft_test_loop : forall (nxt jk how eof ni ain no ao : Z)
    (ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells usegs m A (head 0 nxt jk how eof) -> rw_cells usegs m (A + 136) (zpub ni ain no ao) ->
  (eof = 0 \/ ain <> 0) -> - 2 ^ 31 <= eof < 2 ^ 31 -> 0 <= ain < 2 ^ 31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists a0, ms' = MS (FR ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                                                s11 t3 t4 t5 t6) F (wz PC_GFU_HEAD) fc None m (seg_rom usegs))
    (MS (FR ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFU_TEST) fc
        None m (seg_rom usegs)).
Proof.
  intros until m. intros GH ZP Hc Hef Hai MI.
  unfold glk_hd in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo, HA63. unfold PC_GFU_TEST, PC_GFU_HEAD.
  do 2 zs. br_false. do 2 zs. destruct (Z.eq_dec eof 0) as [E0|E0].
  - br_true. apply evt_done. eexists. reflexivity.
  - br_false. destruct Hc as [Hc|Hc]; [contradiction|]. do 2 zs. br_true.
    apply evt_done. eexists. reflexivity.
Qed.

End FetchSeg.

Section RelF.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.

(** next_out = out, avail_out = size << 1. *)
Definition pf_gz (g : G) : G := set_nout 0 (set_aout (g_size g * 2) g).

(** [gz_fields] for it, with any next_out / avail_out words (a read handle pins them nowhere). *)
Lemma pf_fields_gz : forall (g : G) inp outp nxt start skip ni no how eof past rst ao no' ao',
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  gz_fields addr (pf_gz g) inp outp nxt start skip ni no' how eof past rst ao'.
Proof.
  intros g inp outp nxt start skip ni no how eof past rst ao no' ao' (H1 & H2 & H3 & H4 & H5 & H6 & H7 & _) Hm.
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 _))))))).
  try (apply conj); intros Hc; exfalso; try unfold comp_live in Hc;
    lazymatch type of Hc with _ /\ _ => destruct Hc as (_ & Hc & _) | _ => idtac end;
    change (g_mode g = GZ_WRITE) in Hc; rewrite Hm in Hc; unfold GZ_READ, GZ_WRITE in Hc; lia.
Qed.

Lemma pf_ok_gz : forall g : G, gz_ok g -> g_size g < 2 ^ 30 -> gz_ok (pf_gz g).
Proof.
  intros g (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
            H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26) Hs.
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj _ (conj _
         (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))).
  - change (0 <= 0 <= 2 * g_size g). lia.
  - change (0 <= g_size g * 2 < 2 ^ 32 /\ (g_mode g <> GZ_READ -> g_size g * 2 <= 2 * g_size g)). lia.
Qed.

(** 1.4's gz_skip_have does nothing when nothing is pending. *)
Lemma pf_skip_have0 : forall g : G, x_have (g_x g) = 0 -> 0 <= g_skip g ->
  g_seek g = (if g_skip g =? 0 then 0 else 1) -> gz_skip_have g = g.
Proof.
  intros g Hh Hs Hk. unfold gz_skip_have. rewrite Hh.
  replace (0 >? g_skip g) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia).
  destruct g as [self [xh xn xp] mode fd path size want inb out direct junk how again start eof past level strategy
                 reset skip seek err msg strm].
  cbn in Hh, Hs, Hk |- *. subst xh. unfold set_skip14. cbn. rewrite Z.sub_0_r, !Z.add_0_r, <- Hk. reflexivity.
Qed.

End RelF.

Section Fetch.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Hypothesis Hsf : 32 + stack_of FGz_look <= stack_of FGz_fetch.
Hypothesis Hsfd : 32 + stack_of FGz_decomp <= stack_of FGz_fetch.
Hypothesis Hsf64 : 64 <= stack_of FGz_fetch.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Hypothesis Halign : law_owned_align addr env.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable rd_eof : St -> Z -> Prop.
Hypothesis LAWS : env_laws usegs addr env frame client.
Hypothesis law_img : forall c s m O sp tp lo, env c s m O sp tp lo -> 0x3fae0 <= lo /\ bv_unsigned sp < 2 ^ 63.
Hypothesis law_below : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => snd iv <= lo) (fp_of addr O).
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis LOOKC :
  gz_look_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.
Hypothesis DECOMP :
  gz_decomp_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_eof.

Local Notation gzh := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).
Local Notation rpos := (rd_pos usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).
Local Notation rres := (rd_res usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).

Lemma pf_implM_gbind' : forall {A B} (x : @M St A) (f : A -> @M St B) s Q ms,
  implM usegs x s (fun a s' ms' => implM usegs (f a) s' Q ms') ms -> implM usegs (gbind gops x f) s Q ms.
Proof using gbind_mbind. intros A B x f s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma pf_implM_gret : forall {A} (a : A) s Q ms, evt usegs (Q a s) ms -> implM usegs (gret gops a) s Q ms.
Proof using gret_mret. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

Ltac laws :=
  let L := fresh "L" in
  pose proof LAWS as L;
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L;
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).

(* ------------------------------------------------------------------------- *)
(* The model                                                                 *)
(* ------------------------------------------------------------------------- *)

(** One round at LOOK. *)
Lemma pf_model_look : forall n (g : G) s (Q : G * Z -> St -> machine_state -> Prop) ms,
  g_how g = LOOK ->
  implM usegs (gz_look gops gfuel g) s (fun z s' ms' =>
     (snd z = 0 \/ snd z = -1)
     /\ (snd z = -1 -> evt usegs (Q (fst z, -1) s') ms')
     /\ (snd z = 0 -> g_how (fst z) = LOOK -> evt usegs (Q (fst z, 0) s') ms')
     /\ (snd z = 0 -> g_how (fst z) <> LOOK ->
           if (x_have (g_x (fst z)) =? 0) && ((g_eof (fst z) =? 0) || negb (s_ain (g_strm (fst z)) =? 0))
           then implM usegs (gz_fetch_loop gops gfuel n (fst z)) s' Q ms'
           else evt usegs (Q (fst z, 0) s') ms')) ms ->
  implM usegs (gz_fetch_loop gops gfuel (S n) g) s Q ms.
Proof.
  intros n g s Q ms Ehow H. cbn [gz_fetch_loop]. apply pf_implM_gbind'. rewrite Ehow, Z.eqb_refl. cbv beta iota.
  apply pf_implM_gbind'. eapply implM_mono; [exact H|]. intros [ga ra] s' ms' (Hr & Hm1 & Hl & Hg).
  cbn [fst snd] in Hr, Hm1, Hl, Hg. cbv beta iota.
  destruct Hr as [-> | ->].
  - change (0 =? -1) with false. cbv beta iota.
    destruct (Z.eq_dec (g_how ga) LOOK) as [E|E].
    + rewrite E, Z.eqb_refl. cbv beta iota. apply pf_implM_gret. apply evt_done. cbv beta iota.
      apply pf_implM_gret. exact (Hl eq_refl E).
    + replace (g_how ga =? LOOK) with false by (symmetry; apply Z.eqb_neq; exact E). cbv beta iota.
      apply pf_implM_gret. apply evt_done. cbv beta iota.
      specialize (Hg eq_refl E).
      destruct ((x_have (g_x ga) =? 0) && ((g_eof ga =? 0) || negb (s_ain (g_strm ga) =? 0)));
        [exact Hg| apply pf_implM_gret; exact Hg].
  - change (-1 =? -1) with true. cbv beta iota. apply pf_implM_gret. apply evt_done. cbv beta iota.
    apply pf_implM_gret. exact (Hm1 eq_refl).
Qed.

(** One round at GZIP: next_out / avail_out, gz_decomp; its 0 ends the loop. *)
Lemma pf_model_gzip : forall n (g : G) s (Q : G * Z -> St -> machine_state -> Prop) ms,
  g_how g = GZIP ->
  implM usegs (gz_decomp gops gfuel (pf_gz g) false) s (fun z s' ms' =>
     (snd z = -1 -> evt usegs (Q (fst (fst z), -1) s') ms')
     /\ (snd z <> -1 ->
           (x_have (g_x (fst (fst z))) =? 0) && ((g_eof (fst (fst z)) =? 0) || negb (s_ain (g_strm (fst (fst z))) =? 0))
           = false
           /\ evt usegs (Q (fst (fst z), 0) s') ms')) ms ->
  implM usegs (gz_fetch_loop gops gfuel (S n) g) s Q ms.
Proof.
  intros n g s Q ms Ehow H. cbn [gz_fetch_loop]. apply pf_implM_gbind'. rewrite Ehow.
  change (GZIP =? LOOK) with false. change (GZIP =? COPY) with false. change (GZIP =? GZIP) with true.
  cbv beta iota zeta.
  apply pf_implM_gbind'. eapply implM_mono; [exact H|]. intros [[gb acc] rb] s' ms' (Hm1 & Hgo).
  cbn [fst snd] in Hm1, Hgo. cbv beta iota.
  destruct (Z.eq_dec rb (-1)) as [->|N].
  - change (-1 =? -1) with true. cbv beta iota. apply pf_implM_gret. apply evt_done. cbv beta iota.
    apply pf_implM_gret. exact (Hm1 eq_refl).
  - replace (rb =? -1) with false by (symmetry; apply Z.eqb_neq; exact N). cbv beta iota.
    apply pf_implM_gret. apply evt_done. cbv beta iota. destruct (Hgo N) as [Et Hev]. rewrite Et. cbv beta iota.
    apply pf_implM_gret. exact Hev.
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_fetch                                                                  *)
(* ------------------------------------------------------------------------- *)

Section Run.
Variables (g0 : G) (c : Cl) (sE : St) (mE : mem) (sp tp gp ra : word) (lo : Z).
Variables (s0r s1r s2r s3r s4r s5r s6r s7r s8r s9r s10 s11 : word).
Hypothesis HenvE : env c sE mE (own (Some g0)) sp tp lo.
Hypothesis HlenE : lo <= bv_unsigned sp - stack_of FGz_fetch.
Hypothesis HspE : bv_unsigned sp mod 16 = 0.
Hypothesis Hhv0 : x_have (g_x g0) = 0.

Local Notation usp := (bv_unsigned sp).
Local Notation A := (addr (g_self g0)).
Local Notation FR ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :=
  (mkR ra' (wz (usp + -32)) gp tp t0 t1 t2 (wz A) (wz 2) a0 a1 a2 a3 a4 a5 a6 a7 s2r s3r s4r s5r s6r s7r s8r s9r
       s10 s11 t3 t4 t5 t6).

Local Notation Qf :=
  (gz_post usegs env frame ra sp gp tp s0r s1r s2r s3r s4r s5r s6r s7r s8r s9r s10 s11 c sE mE lo [] []
     (fun r : G * Z => own (Some (fst r))) (rpos g0 A)).

(** Inside gz_fetch's frame, with the handle [g] at [A]. *)
Definition pf_hinv (g : G) (s : St) (m : mem) : Prop :=
  env c s m (own (Some g)) (wz (usp + -32)) tp lo /\ frame c sE s mE m sp []
  /\ (exists j, rw_cells usegs m (usp + -32) [CB 8 j; C8 s1r; C8 s0r; C8 ra])
  /\ stk usegs m lo (usp + -32)
  /\ gzh s m A (Some g) /\ g_mode g = GZ_READ /\ gz_er (Some g) /\ rd_ok rd_eof (Some g) s
  /\ same_pos g0 g /\ mem_inv usegs m.

Lemma pf_env0 : 0x3fae0 <= lo /\ usp < 2 ^ 63 /\ A + GZ_STATE_SIZE <= lo.
Proof.
  destruct (law_img _ _ _ _ _ _ _ HenvE) as [H1 H2]. split; [exact H1|]. split; [exact H2|].
  pose proof (law_below _ _ _ _ _ _ _ HenvE) as Hb.
  change (fp_of addr (own (Some g0))) with (gz_fp addr dblocks iblocks g0) in Hb.
  rewrite Forall_forall in Hb. exact (Hb _ (in_gzfp_self addr dblocks iblocks g0)).
Qed.

Lemma pf_spi : bv_unsigned (wz (usp + -32)) = usp + -32.
Proof. pose proof pf_env0 as (H1 & H2 & H3). rewrite unsigned_lit; lia. Qed.

Lemma pf_sp32_mod : bv_unsigned (wz (usp + -32)) mod 16 = 0.
Proof. rewrite pf_spi. pose proof HspE. Z.div_mod_to_equations. lia. Qed.

(** The handle's head and z_stream head in [RFetch]'s form, and the rest of the relation. *)
Lemma pf_rel : forall (s : St) (m : mem) (g : G), gzh s m A (Some g) -> g_mode g = GZ_READ -> gz_er (Some g) ->
  exists nxt inp outp start skip ni no ti to rst ao pad0 pad1 p1 p2,
    rw_cells usegs m A (glk_hd (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
                          (g_size g) (g_want g) inp outp (g_direct g) (g_junk g) (g_how g) (g_again g) start
                          (g_eof g) (g_past g) (g_level g) (g_strategy g) rst skip (g_err g) (msg_addr addr g)
                          (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1)
    /\ rw_cells usegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2)
    /\ rw_cells usegs m A (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
                             (g_size g) (g_want g) inp outp (g_direct g) (g_how g) start (g_eof g) (g_past g)
                             (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g)
                             (pad0_14 g pad0) pad1)
    /\ gz_fields addr g inp outp nxt start skip ni no (g_how g) (g_eof g) (g_past g) rst ao
    /\ gz_mem usegs addr dblocks iblocks m g inp outp ni
    /\ gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to
    /\ ivs_disjoint (gz_fp addr dblocks iblocks g)
    /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g)
    /\ A = addr (g_self g) /\ gz_ok g /\ 0 < A /\ A + GZ_STATE_SIZE < 2 ^ 63
    /\ (16 <= length pad0)%nat.
Proof.
  intros s m g [[Hfile Hrel] Hok] Hm Her. destruct (Hok g eq_refl) as (Hgok & H0 & H1).
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hf & Hmem & Hz & Hdisj & Hrng).
  pose proof Hf as (_ & _ & _ & Hfrd & _). destruct (Hfrd Hm) as (Est & Ehw & Eef & Eps). subst how eof past.
  rewrite Eain in Hzs.
  exists nxt, inp, outp, start, skip, ni, no, ti, to, rst, ao, pad0, pad1, p1, p2.
  split; [exact (glk_hd_of g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm Hhead)|].
  split; [exact Hzs|]. split; [exact Hhead|]. split; [exact Hf|]. split; [exact Hmem|]. split; [exact Hz|].
  split; [exact Hdisj|]. split; [exact Hrng|]. split; [exact Hfile|]. split; [exact Hgok|].
  split; [exact H0|]. split; [exact H1|]. eapply head_cells_pad0_len; exact Hhead.
Qed.

(** gz_fetch's return from 0x19544 with s1 = [r] and the handle [g]. *)
Lemma pf_ret : forall (g : G) (r : Z) s m (ra' t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  pf_hinv g s m -> (r = 0 \/ r = -1) -> look_res (g, r) -> frm0 fc ->
  evt usegs (Qf (g, r) s) (MS (FR ra' t0 t1 t2 a0 (wz r) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz PC_GFU_RET) fc None m
                              (seg_rom usegs)).
Proof.
  laws. intros g r s m ra' t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
    (Henv & Hfr & [j FRm] & STK & Hgz & Hm & Her & Hrok & Hpos & MI) Hr Hlr Hfc.
  pose proof pf_env0 as (Hlo0 & Hsp63 & HAlo). pose proof pf_spi as Hspi.
  destruct (pf_rel s m g Hgz Hm Her) as (nxt & inp & outp & start & skip & ni & no & ti & to & rst & ao & pad0 & pad1 &
    p1 & p2 & GH & ZP & Hhead & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA0 & HA63 & L16).
  assert (STKt : stk usegs m (bv_unsigned (wz (usp + -32))) usp).
  { rewrite Hspi. replace (usp + -32) with (usp - 32) by lia.
    exact (pf_frame_stk m lo usp 32 _ STK FRm eq_refl ltac:(lia)). }
  pose proof (Lpop c s m _ sp (wz (usp + -32)) tp lo sE mE _ Henv HenvE ltac:(rewrite Hspi; lia) STKt) as Henv4.
  eapply evt_mono.
  { eapply gft_ret with (A := A) (lo := lo) (r := r) (j := j); first [exact FRm | exact STK | exact GH | exact MI | lia]. }
  intros ms' (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & m' & -> & MU & WM & MI' & STK' & _).
  assert (MU' : munch ((lo, usp) :: fp_of addr (own (Some g))) m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  destruct (Lown c s m m' _ sp tp lo Henv4 MU' WM MI') as [Henv5 Hfr5].
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [exact Henv5|]. split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr5)|]. split; [apply keeps_nil|].
  unfold rd_pos. split; [|split; [exact Hpos| exact Hlr]].
  unfold rd_res, rd_after. cbn [fst snd]. split; [rewrite pa_gzw_wz; reflexivity|].
  split; [exact Hr|]. split; [exact Hm|]. split; [|split; [exact Her| exact Hrok]].
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgz| exact Eain| exact MU| exact WM|].
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hb.
  change (Forall (fun iv => snd iv <= lo) (gz_fp addr dblocks iblocks g)) in Hb.
  eapply Forall_impl; [|exact Hb]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
  split; [lia| exact I].
Qed.

(** gz_fetch's return from 0x194e4 with s1 = [r] and the handle [g]. *)
Lemma pf_ret0 : forall (g : G) s m (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  pf_hinv g s m -> look_res (g, 0) -> frm0 fc ->
  evt usegs (Qf (g, 0) s) (MS (FR ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz PC_GFU_RET0) fc None m
                              (seg_rom usegs)).
Proof.
  laws. intros g s m ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
    (Henv & Hfr & [j FRm] & STK & Hgz & Hm & Her & Hrok & Hpos & MI) Hlr Hfc.
  pose proof pf_env0 as (Hlo0 & Hsp63 & HAlo). pose proof pf_spi as Hspi.
  destruct (pf_rel s m g Hgz Hm Her) as (nxt & inp & outp & start & skip & ni & no & ti & to & rst & ao & pad0 & pad1 &
    p1 & p2 & GH & ZP & Hhead & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA0 & HA63 & L16).
  assert (STKt : stk usegs m (bv_unsigned (wz (usp + -32))) usp).
  { rewrite Hspi. replace (usp + -32) with (usp - 32) by lia.
    exact (pf_frame_stk m lo usp 32 _ STK FRm eq_refl ltac:(lia)). }
  pose proof (Lpop c s m _ sp (wz (usp + -32)) tp lo sE mE _ Henv HenvE ltac:(rewrite Hspi; lia) STKt) as Henv4.
  eapply evt_mono.
  { eapply gft_ret0 with (A := A) (lo := lo)  (j := j); first [exact FRm | exact STK | exact GH | exact MI | lia]. }
  intros ms' (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & m' & -> & MU & WM & MI' & STK' & _).
  assert (MU' : munch ((lo, usp) :: fp_of addr (own (Some g))) m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  destruct (Lown c s m m' _ sp tp lo Henv4 MU' WM MI') as [Henv5 Hfr5].
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [exact Henv5|]. split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr5)|]. split; [apply keeps_nil|].
  unfold rd_pos. split; [|split; [exact Hpos| exact Hlr]].
  unfold rd_res, rd_after. cbn [fst snd]. split; [rewrite pa_gzw_wz; reflexivity|].
  split; [left; reflexivity|]. split; [exact Hm|]. split; [|split; [exact Her| exact Hrok]].
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgz| exact Eain| exact MU| exact WM|].
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hb.
  change (Forall (fun iv => snd iv <= lo) (gz_fp addr dblocks iblocks g)) in Hb.
  eapply Forall_impl; [|exact Hb]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
  split; [lia| exact I].
Qed.

(** A round at GZIP from the loop head: next_out / avail_out, gz_decomp; its -1 is passed on, and its 0 (at eof,
    nothing produced) ends the loop with 0. *)
Lemma pf_gzip : forall n (g : G) s m (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  pf_hinv g s m -> g_how g = GZIP -> frm0 fc ->
  implM usegs (gz_fetch_loop gops gfuel n g) s Qf
    (MS (FR ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz PC_GFU_HEAD) fc None m (seg_rom usegs)).
Proof.
  laws. intros n g s m ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc INV Ehow Hfc.
  destruct n as [|n]; [cbn [gz_fetch_loop]; rewrite gunr_munr; apply implM_unr|].
  pose proof INV as (Henv & Hfr & [j FRm] & STK & Hgz & Hm & Her & Hrok & Hpos & MI).
  pose proof pf_env0 as (Hlo0 & Hsp63 & HAlo). pose proof pf_spi as Hspi. pose proof pf_sp32_mod as Hsp32.
  destruct (pf_rel s m g Hgz Hm Her) as (nxt & inp & outp & start & skip & ni & no & ti & to & rst & ao & pad0 & pad1 &
    p1 & p2 & GH & ZP & Hhead & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA0 & HA63 & L16).
  destruct (Her g eq_refl Hm) as (EL & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & Hob &
                                  Hjk & Hbuf).
  assert (Hsz : g_size g <> 0).
  { destruct EL as [E|(_ & _ & S)]; [|exact S]. rewrite Ehow in E. unfold GZIP, LOOK in E. lia. }
  assert (Hsz30 : 0 <= g_size g < 2 ^ 30) by lia.
  assert (Hhvg : x_have (g_x g) = 0).
  { destruct Hpos as (_ & _ & _ & P4 & _). rewrite P4. exact Hhv0. }
  pose proof Hfields as (_ & Hfo & _). destruct (Hfo (conj Hsz (or_introl Hm))) as (po & Epo & Eoutp).
  assert (Hout_o : In (outp, outp + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
  { apply in_gzfp_owned. rewrite Eoutp. apply (in_fp addr _ (po, zlen (b_data (g_out g)))).
    apply in_owned_out; [exact Hsz| exact Epo]. }
  pose proof (proj1 (Forall_forall _ _) Hrng _ Hout_o) as Horng. cbn [fst snd] in Horng. unfold zlen in Horng.
  apply pf_model_gzip; [exact Ehow|].
  rewrite Ehow in GH.
  eapply implM_evt.
  { eapply gft_head_gzip with (A := A); first [exact GH | exact ZP | exact MI | lia]. }
  intros ms (a1' & m' & -> & GH' & ZP' & MU & WM & MI').
  (* the stores are the handle's own *)
  assert (MUo : munch ((lo, bv_unsigned (wz (usp + -32))) :: fp_of addr (own (Some g))) m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
    split; [|exact I]. change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hx.
    pose proof (outside_in _ _ _ _ Hx (in_gzfp_self addr dblocks iblocks g)) as Hn. rewrite <- Hfile in Hn.
    unfold GZ_STATE_SIZE in Hn. lia. }
  destruct (Lown c s m m' _ _ tp lo Henv MUo WM MI') as [Henv' Hfr'].
  (* the handle gz_decomp gets *)
  assert (GH2 : rw_cells usegs m' A
                  (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
                     (g_size g) (g_want g) inp outp (g_direct g) (g_how g) start (g_eof g) (g_past g)
                     (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g)
                     (pad0_14 g pad0) pad1)).
  { apply (pa_rw_cells_eq usegs m m' _ _ Hhead). intros x Hx. rewrite gz_head_size in Hx. apply MU.
    cbn [outside]. split; [lia| exact I]. }
  assert (ZP2 : rw_cells usegs m' (addr (g_self g) + GZ_OFF_STRM)
                  (zs_head ni (s_ain (g_strm (pf_gz g))) ti outp (g_size g * 2) to p1 p2)).
  { rewrite <- Hfile. change (s_ain (g_strm (pf_gz g))) with (s_ain (g_strm g)). rewrite Eain. exact ZP'. }
  rewrite Hfile in GH2, Hz.
  assert (Hrel2 : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g)) (pf_gz g)).
  { refine (gz_rel_hz usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
              m m' g (pf_gz g) nxt inp outp start skip ni ni outp ti to (g_how g) (g_eof g) (g_past g) rst (g_size g * 2)
              pad0 pad1 p1 p2 nxt start skip no (g_how g) (g_eof g) (g_past g) rst ao Hfields Hmem Hz Hdisj Hrng
              _ WM GH2 ZP2 _ Eain eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
    - eapply munch_weaken; [|exact MU]. intros x Hx. unfold hz_iv, GZ_OFF_STRM, ZSTREAM_PUB in Hx.
      cbn [outside] in Hx |- *. destruct Hx as [Hx _]. rewrite <- Hfile in Hx. split; [lia| exact I].
    - eapply pf_fields_gz; [exact Hfields| exact Hm]. }
  assert (Hgza : gzh s m' A (Some (pf_gz g))).
  { split; [split; [exact Hfile| rewrite Hfile; exact Hrel2]|].
    intros g1 E. injection E as <-. split; [apply pf_ok_gz; [exact Hgok| lia]| split; assumption]. }
  pose proof (pa_zs_outP m' _ _ _ _ _ _ _ _ _ ZP') as Hc2.
  pose proof (DECOMP (pf_gz g) A outp false Ehow Hhvg ltac:(change (g_size g * 2 < 2 ^ 31); lia)
                ltac:(lia)) as DC.
  unfold gz_contract, call_contract in DC.
  change (wz GDC_DECOMP_U) with (wz (gzio_pc_u FGz_decomp)).
  eapply implM_mono.
  { eapply DC; [exact Henv' | | rewrite Hspi; lia | exact Hsp32 | exact Hfc].
    cbv beta. split; [| exact Hc2]. split; [split; [exact Hgza| reflexivity]|]. split; [exact Hm|].
    split; [intros g1 E Hm1; injection E as <-; exact (Her g eq_refl Hm1)|].
    intros g1 E Hm1. injection E as <-. exact (Hrok g eq_refl Hm1). }
  intros [[gb acc] rb] s' ms' Hp. unfold gz_post in Hp.
  destruct Hp as (k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 & k12 & k13 & k14 & F' & fc' & m'' & -> &
                  Hfc' & Henv2 & Hfr2 & Hk2 & ((Hres & Hpos1 & Hlr1) & Heof1 & Hacc)).
  destruct Hres as (Ea0 & Hrr & Hm1 & Hgz2 & Her1 & Hrok1).
  cbn [fst snd] in Ea0, Hrr, Hm1, Hgz2, Her1, Hrok1, Hpos1, Hlr1, Heof1, Hacc, Henv2.
  rewrite pa_gzw_wz in Ea0. subst k3.
  rewrite ret_pc_even by (unfold PC_GFU_DECOMP; lia).
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  assert (FRm' : rw_cells usegs m' (usp + -32) [CB 8 j; C8 s1r; C8 s0r; C8 ra]).
  { apply (pa_rw_cells_eq usegs m m' _ _ FRm). intros x Hx. apply MU. cbn [outside].
    cbn [cells_size csize Nat.add] in Hx. unfold GZ_STATE_SIZE in HAlo. split; [lia| exact I]. }
  assert (T1 : pf_hinv gb s' m'').
  { split; [exact Henv2|].
    split.
    { eapply Ltrans; [eapply Ltrans; [exact Hfr| eapply Lmono; [exact Hfr'| rewrite Hspi; lia| intros x Hx; exact Hx]]|].
      eapply Lmono; [exact Hfr2| rewrite Hspi; lia| intros x Hx; exact Hx]. }
    split; [exists j; apply (pa_rw_cells_eq usegs m' m'' _ _ FRm'); intros x Hx;
            eapply Labove; [exact Hfr2| rewrite Hspi; lia| exact I]|].
    split; [pose proof (Lstk _ _ _ _ _ _ _ Henv2) as S2; rewrite Hspi in S2; exact S2|].
    split; [exact Hgz2|]. split; [exact Hm1|]. split; [exact Her1|]. split; [exact Hrok1|].
    split; [exact (same_pos_trans g0 (pf_gz g) gb Hpos Hpos1)| exact MI2]. }
  destruct (pf_rel s' m'' gb Hgz2 Hm1 Her1) as (nxt' & inp' & outp' & start' & skip' & ni' & no' & ti' & to' & rst' &
    ao' & pad0' & pad1' & p1' & p2' & GHb & ZPb & _ & _ & _ & _ & _ & _ & _ & Hgokb & _).
  pose proof Hgokb as (Hhvb & _ & _ & _ & _ & _ & _ & _ & _ & _ & Heofb & _). unfold in_int in Heofb.
  cbn [fst snd].
  split.
  - (* gz_decomp's -1 *)
    intros Erm. subst rb.
    eapply evt_cut; [eapply gft_dc_m1; exact MI2|]. intros ms ->.
    apply (pf_ret gb (-1) s' m''); [exact T1| right; reflexivity| exact Hlr1| exact Hfc'].
  - (* its 0: at eof with nothing produced, so the loop test returns 0 *)
    intros Nrm. destruct Hrr as [Er0|Er1]; [subst rb| exfalso; exact (Nrm Er1)].
    specialize (Heof1 eq_refl).
    destruct (Her1 gb eq_refl Hm1) as (_ & _ & Eainb & _).
    assert (Ehvb : x_have (g_x gb) = 0).
    { destruct Hpos1 as (_ & _ & _ & P4 & _). rewrite P4. exact Hhvg. }
    split; [rewrite Ehvb, Heof1, Eainb; reflexivity|].
    eapply evt_cut; [eapply gft_dc_go; exact MI2|]. intros ms ->.
    rewrite Ehvb in GHb.
    eapply evt_cut.
    { eapply gft_test_eof with (A := A);
        first [exact GHb | exact ZPb | (rewrite Heof1; lia) | reflexivity | exact MI2 | lia]. }
    intros ms (a0'' & ->).
    apply (pf_ret gb 0 s' m''); [exact T1| left; reflexivity| exact Hlr1| exact Hfc'].
Qed.

(** A round at LOOK from the loop head: gz_look; -1 is passed on, LOOK returns 0, and a 'G' handle (now GZIP) goes
    to the loop test: at eof 0, else a round at GZIP. *)
Lemma pf_look : forall n (g : G) s m (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  pf_hinv g s m -> g_how g = LOOK -> frm0 fc ->
  implM usegs (gz_fetch_loop gops gfuel n g) s Qf
    (MS (FR ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz PC_GFU_HEAD) fc None m (seg_rom usegs)).
Proof.
  laws. intros n g s m ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc INV Ehow Hfc.
  destruct n as [|n]; [cbn [gz_fetch_loop]; rewrite gunr_munr; apply implM_unr|].
  pose proof INV as (Henv & Hfr & [j FRm] & STK & Hgz & Hm & Her & Hrok & Hpos & MI).
  pose proof pf_env0 as (Hlo0 & Hsp63 & HAlo). pose proof pf_spi as Hspi. pose proof pf_sp32_mod as Hsp32.
  destruct (pf_rel s m g Hgz Hm Her) as (nxt & inp & outp & start & skip & ni & no & ti & to & rst & ao & pad0 & pad1 &
    p1 & p2 & GH & ZP & _ & _ & _ & _ & _ & _ & Hfile & Hgok & HA0 & HA63 & L16).
  assert (Hhvg : x_have (g_x g) = 0).
  { destruct Hpos as (_ & _ & _ & P4 & _). rewrite P4. exact Hhv0. }
  apply pf_model_look; [exact Ehow|].
  rewrite Ehow in GH.
  eapply implM_evt; [eapply gft_head_look with (A := A); first [exact GH | exact MI]|]. intros ms ->.
  pose proof (LOOKC g A Hhvg) as LK. unfold gz_contract, call_contract in LK.
  change (wz GZ_LOOK) with (wz (gzio_pc_u FGz_look)).
  eapply implM_mono.
  { eapply LK; [exact Henv| | rewrite Hspi; lia| exact Hsp32| exact Hfc].
    cbv beta. unfold rd_live. exact (conj (conj Hgz eq_refl) (conj Hm (conj Her Hrok))). }
  intros [ga ra2] s' ms' Hp. unfold gz_post in Hp.
  destruct Hp as (k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 & k12 & k13 & k14 & F' & fc' & m'' & -> &
                  Hfc' & Henv2 & Hfr2 & Hk2 & (Hres & Hpos1 & Hlr1)).
  destruct Hres as (Ea0 & Hrr & Hm1 & Hgz2 & Her1 & Hrok1).
  cbn [fst snd] in Ea0, Hrr, Hm1, Hgz2, Her1, Hrok1, Hpos1, Hlr1, Henv2.
  rewrite pa_gzw_wz in Ea0. subst k3.
  rewrite ret_pc_even by (unfold PC_GFU_LOOK; lia).
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  assert (T1 : pf_hinv ga s' m'').
  { split; [exact Henv2|].
    split; [eapply Ltrans; [exact Hfr| eapply Lmono; [exact Hfr2| rewrite Hspi; lia| intros x Hx; exact Hx]]|].
    split; [exists j; apply (pa_rw_cells_eq usegs m m'' _ _ FRm); intros x Hx;
            eapply Labove; [exact Hfr2| rewrite Hspi; lia| exact I]|].
    split; [pose proof (Lstk _ _ _ _ _ _ _ Henv2) as S2; rewrite Hspi in S2; exact S2|].
    split; [exact Hgz2|]. split; [exact Hm1|]. split; [exact Her1|]. split; [exact Hrok1|].
    split; [exact (same_pos_trans g0 g ga Hpos Hpos1)| exact MI2]. }
  destruct (pf_rel s' m'' ga Hgz2 Hm1 Her1) as (nxt' & inp' & outp' & start' & skip' & ni' & no' & ti' & to' & rst' &
    ao' & pad0' & pad1' & p1' & p2' & GHa & ZPa & _ & _ & _ & _ & _ & _ & _ & Hgoka & _).
  pose proof Hgoka as (Hhva & _ & _ & _ & _ & _ & _ & _ & Hhwa & _ & Heofa & _). unfold in_int in Hhwa, Heofa.
  destruct (Her1 ga eq_refl Hm1) as (ELa & _ & Eaina & _).
  assert (Ehva : x_have (g_x ga) = 0).
  { destruct Hpos1 as (_ & _ & _ & P4 & _). rewrite P4. exact Hhvg. }
  cbn [fst snd].
  split; [exact Hrr|]. split; [|split].
  - (* -1 *)
    intros Erm. subst ra2.
    eapply evt_cut; [eapply gft_look_m1; exact MI2|]. intros ms ->.
    apply (pf_ret ga (-1) s' m''); [exact T1| right; reflexivity| exact Hlr1| exact Hfc'].
  - (* still LOOK: 0 *)
    intros E0 Eh. subst ra2. rewrite Eh in GHa.
    eapply evt_cut; [eapply gft_look_look with (A := A); first [exact GHa | exact MI2 | lia]|].
    intros ms (a0'' & ->).
    apply (pf_ret0 ga s' m''); [exact T1| exact Hlr1| exact Hfc'].
  - (* a 'G' handle, now GZIP: the loop test *)
    intros E0 Eh. subst ra2.
    assert (Ehg : g_how ga = GZIP) by (destruct ELa as [E|(E & _)]; [contradiction| exact E]).
    rewrite Ehva, Eaina.
    destruct (Z.eq_dec (g_eof ga) 0) as [Ef|Ef].
    + (* no eof yet: decompress *)
      rewrite Ef. change ((0 =? 0) && ((0 =? 0) || negb (0 =? 0))) with true. cbv beta iota.
      eapply implM_evt.
      { eapply gft_look_go with (A := A); first [exact GHa | (rewrite Ehg; unfold GZIP; lia) | exact MI2 | lia]. }
      intros ms (a0'' & ->).
      rewrite Ehva in GHa.
      eapply implM_evt.
      { eapply gft_test_loop with (A := A); first [exact GHa | exact ZPa | (left; exact Ef) | exact MI2 | lia]. }
      intros ms (a0''' & ->).
      apply (pf_gzip n ga s' m''); [exact T1| exact Ehg| exact Hfc'].
    + (* eof: 0 *)
      replace (g_eof ga =? 0) with false by (symmetry; apply Z.eqb_neq; exact Ef).
      change ((0 =? 0) && (false || negb (0 =? 0))) with false. cbv beta iota.
      eapply evt_cut.
      { eapply gft_look_go with (A := A); first [exact GHa | (rewrite Ehg; unfold GZIP; lia) | exact MI2 | lia]. }
      intros ms (a0'' & ->).
      rewrite Ehva in GHa.
      eapply evt_cut.
      { eapply gft_test_eof with (A := A);
          first [exact GHa | exact ZPa | exact Ef | reflexivity | exact MI2 | lia]. }
      intros ms (a0''' & ->).
      apply (pf_ret ga 0 s' m''); [exact T1| left; reflexivity| exact Hlr1| exact Hfc'].
Qed.

Hypothesis HgfE : gzh sE mE A (Some g0).
Hypothesis Hmode0 : g_mode g0 = GZ_READ.
Hypothesis Her0 : gz_er (Some g0).
Hypothesis Hrok0 : rd_ok rd_eof (Some g0) sE.

(** gz_fetch from its entry. *)
Lemma pf_main : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  frm0 fc ->
  implM usegs (gz_fetch gops gfuel g0) sE Qf
    (MS (mkR ra sp gp tp t0 t1 t2 s0r s1r (wz A) a1 a2 a3 a4 a5 a6 a7 s2r s3r s4r s5r s6r s7r s8r s9r s10 s11 t3 t4 t5 t6)
        F (wz GZ_FETCH) fc None mE (seg_rom usegs)).
Proof.
  laws. intros t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hfc.
  pose proof pf_env0 as (Hlo0 & Hsp63 & HAlo). pose proof pf_spi as Hspi.
  pose proof (handle_align addr dblocks iblocks env Halign c sE mE g0 sp tp lo HenvE) as HAal.
  pose proof (Lmi _ _ _ _ _ _ _ HenvE) as MI0. pose proof (Lstk _ _ _ _ _ _ _ HenvE) as STK0.
  destruct (pf_rel sE mE g0 HgfE Hmode0 Her0) as (nxt & inp & outp & start & skip & ni & no & ti & to & rst & ao & pad0 &
    pad1 & p1 & p2 & GH & ZP & _ & _ & _ & _ & _ & _ & Hfile & Hgok & HA0 & HA63 & L16).
  destruct (Her0 g0 eq_refl Hmode0) as (EL & _ & Eain & _ & _ & _ & _ & _ & Herr & _).
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hie & _ & _ & _ & _ & _ & _ &
                      _ & Hag).
  unfold in_int in Hie, Hag.
  pose proof (law_below _ _ _ _ _ _ _ HenvE) as Hb.
  change (fp_of addr (own (Some g0))) with (gz_fp addr dblocks iblocks g0) in Hb.
  unfold gz_fetch.
  destruct (negb ((g_err g0 =? Z_OK) || (g_err g0 =? Z_BUF_ERROR)) && (g_again g0 =? 0)) eqn:Ent.
  - (* a serious error, no stall: -1 at once *)
    apply andb_true_iff in Ent. destruct Ent as [E1 E2]. apply negb_true_iff, orb_false_iff in E1.
    destruct E1 as [Eo Eb]. apply Z.eqb_neq in Eo, Eb. apply Z.eqb_eq in E2.
    apply pf_implM_gret.
    eapply evt_mono.
    { eapply gft_entry_m1 with (A := A) (lo := lo);
        first [exact STK0 | exact GH | exact MI0 | exact E2 | (unfold Z_BUF_ERROR in Eb; exact Eb)
               | (unfold Z_OK in Eo; exact Eo) | lia]. }
    intros ms' (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & m' & -> & MU & WM & MI' & STK' & _).
    assert (MU' : munch ((lo, usp) :: fp_of addr (own (Some g0))) mE m').
    { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [exact Hx| exact I]. }
    destruct (Lown c sE mE m' _ sp tp lo HenvE MU' WM MI') as [Henv5 Hfr5].
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv5|]. split; [exact Hfr5|]. split; [apply keeps_nil|].
    unfold rd_pos. split; [|split; [exact (same_pos_refl g0)|]].
    + unfold rd_res, rd_after. cbn [fst snd]. split; [rewrite pa_gzw_wz; reflexivity|].
      split; [right; reflexivity|]. split; [exact Hmode0|]. split; [|split; [exact Her0| exact Hrok0]].
      eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact HgfE| exact Eain| exact MU| exact WM|].
      eapply Forall_impl; [|exact Hb]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
      split; [lia| exact I].
    + unfold look_res. cbn [fst snd]. split; [intros E; discriminate E| intros _; split; assumption].
  - (* the loop *)
    assert (Hgo : g_err g0 = -5 \/ g_err g0 = 0 \/ g_again g0 <> 0).
    { apply andb_false_iff in Ent. destruct Ent as [E|E].
      - apply negb_false_iff, orb_true_iff in E. destruct E as [E|E]; apply Z.eqb_eq in E;
          [right; left; exact E| left; exact E].
      - right; right. apply Z.eqb_neq in E. exact E. }
    eapply implM_evt.
    { eapply gft_entry_go with (A := A) (lo := lo);
        first [exact STK0 | exact GH | exact MI0 | exact Hgo | lia]. }
    intros ms (a0' & a1' & m1 & j & -> & FR1 & STK1 & GH1 & MU1 & WM1 & MI1).
    assert (MU1' : munch ((lo, usp) :: fp_of addr (own (Some g0))) mE m1).
    { eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [exact Hx| exact I]. }
    assert (T0 : pf_hinv g0 sE m1).
    { split; [apply (Lpush c sE mE m1 _ sp _ tp lo HenvE); [rewrite Hspi; lia| exact MU1'| exact WM1| exact MI1]|].
      split; [apply (Lloc c sE mE m1 sp [] lo MU1 WM1); exists (own (Some g0)), tp, lo; split; [exact HenvE| lia]|].
      split; [exists j; exact FR1|]. split; [exact STK1|].
      split.
      { eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact HgfE| exact Eain| exact MU1| exact WM1|].
        eapply Forall_impl; [| exact Hb]. intros [x y] Hxy. cbn [fst snd disjoint_from] in *. split; [lia| exact I]. }
      split; [exact Hmode0|]. split; [exact Her0|]. split; [exact Hrok0|].
      split; [exact (same_pos_refl g0)| exact MI1]. }
    destruct EL as [Ehow|(Ehow & _ & _)].
    + exact (pf_look gfuel g0 sE m1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc T0 Ehow Hfc).
    + exact (pf_gzip gfuel g0 sE m1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc T0 Ehow Hfc).
Qed.

End Run.

Theorem gz_fetch_ok_u :
  gz_fetch_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_eof.
Proof using LOOKC DECOMP Hsfd zri_frame zrd_frame law_below law_img LAWS client Halign Hsf64 Hsf gunr_munr gbind_mbind gret_mret.
  unfold gz_fetch_stmt, gz_contract, call_contract. intros g file Hhave.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as ([Hf Ha0] & Hmode & Her & Hrok).
  pose proof Hf as Hf0. destruct Hf as [[Hfile _] _]. subst file a0.
  change (wz (gzio_pc_u FGz_fetch)) with (wz GZ_FETCH).
  eapply pf_main; eassumption.
Qed.

End Fetch.
