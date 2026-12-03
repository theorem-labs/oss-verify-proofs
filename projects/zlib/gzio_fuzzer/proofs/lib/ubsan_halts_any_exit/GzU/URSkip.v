(* SPDX-License-Identifier: MIT *)
(** * GzU.URSkip — U4: gz_skip (zlib 1.3.1 gzread.c) on gzio's UBSan image ([usegs]), the machine
    segments of the empty-file paths, from GzR.RRead's skip loop

    On the UBSan image gz_skip is a function of its own ([GzPcU.GZ_SKIP_PC_U] = 0x18da8); GzR.RRead walks it inlined
    in gz_read.  Its 32-byte frame (s1, s0, ra; the low 8 bytes unused) is pushed first; s0 holds the state and s1
    the bytes left to skip; the loop head is at 0x18de4.
    - [gsk_zero]: len = 0: return 0 (before the alignment check);
    - [gsk_to_head]: the state's alignment, then the loop head with [rem = len];
    - [gsk_have_done]: bytes in [out], [rem <= have]: x.have, x.next, x.pos stepped by [rem], return 0;
    - [gsk_have_more]: bytes in [out], [have < rem]: stepped by [have], back to the head with [rem - have];
    - [gsk_eof]: [out] empty, the file at its end, nothing pending: return 0;
    - [gsk_to_fetch]: [out] empty, [eof] not set: gz_fetch(state);
    - [gsk_fetch_err], [gsk_fetch_ok]: gz_fetch returned -1 (return -1) or 0 (back to the head).
    UBSan's checks: the state's alignment ([A mod 16 = 0]); [x.next + n] neither wraps nor is NULL ([0 < nxt] and
    [nxt + have < 2^63]); [x.pos + n] and [rem - n] do not overflow ([- 2^62 <= pos], [pos + rem <= 2^62]).
    The state is the 128-byte head of [GzRel.gz_head] at [A] and the z_stream's public part at [A + 128]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLeaf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage GzPcU UTrap UGiPcs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition PC_GSK_HEAD : Z := 0x19140.   (* the loop head *)
Definition PC_GSK_FRET : Z := 0x191d4.   (* return from gz_fetch in gz_skip *)
Definition PC_GSK_CHK : Z := 0x19138.    (* the skip check after gz_fetch *)
Definition PC_GSK_ERET : Z := 0x19238.   (* return from gz_error in gz_skip *)

Lemma gsk_signed : forall x, 0 <= x < 2^63 -> bv_signed (wz x) = x.
Proof.
  intros x H. rewrite zb_signed, unsigned_lit by lia. destruct (Z.ltb_spec0 x (2^63)); lia.
Qed.

(* UBSan's wrap / NULL checks ([add], then [bltu]; [snez] / [seqz] of two pointers, [xor]ed) and signed-overflow
   checks ([slt] / [slti] / [sgtz] compared), as GzU/URAvail closes them *)
Local Ltac utrap_cmp K :=
  exfalso; revert K;
  repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
  simpl; intros K; first [discriminate K | lia].
Lemma land_ones64_s : forall v, Z.land v 18446744073709551615 = v mod 18446744073709551616.
Proof. intros v. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma land_ones32_s : forall v, Z.land v 4294967295 = v mod 4294967296.
Proof. intros v. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. reflexivity. Qed.
Local Ltac upre K := rewrite ?land_ones64_s, ?land_ones32_s in K; rewrite ?zb_lxor_ones in K by lia.
Local Ltac utrap_slt K := exfalso; upre K; slt_norm K; lia.
Local Ltac utrap_lin K := exfalso; upre K; lia.
Local Ltac ubrx := let K := fresh "K" in brf K; try first [utrap_close K | utrap_cmp K | utrap_slt K | utrap_lin K];
  try clear K.

(** Branches on a signed compare of small nonnegative values. *)
Local Ltac br_true_s := let K := fresh "K" in if_cases K; br_norm K; rewrite ?gsk_signed in K by lia;
  [clear K | exfalso; lia].
Local Ltac br_false_s := let K := fresh "K" in if_cases K; br_norm K; rewrite ?gsk_signed in K by lia;
  [exfalso; lia | clear K].

Section Skip.
Variables (A lo : Z).
Variables (mode fd path size want inp outp direct how start eof level strategy reset seek err msg : Z).
Variables (pad0 pad1 : list byte) (ni ti no ao to : Z) (zp1 zp2 : list byte).

Local Notation hd have nxt pos past skip :=
  (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek
           err msg pad0 pad1).
Local Notation zpub := (zs_head ni 0 ti no ao to zp1 zp2).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : 0x3fae0 <= lo.

(** gz_skip's frame: s1, s0, ra (the low 8 bytes unused). *)
Definition gsk_frame (m : mem) (sp ra s0 s1 : word) : Prop :=
  exists j, rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra].

(** At the loop head (s1 = -1, the fetch error code). *)
Definition gsk_head (W : list (Z * Z)) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (-1)) a0 a1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz PC_GSK_HEAD) fc None m' (seg_rom usegs)
    /\ gsk_frame m' sp ra s0 s1 /\ stk usegs m' lo (bv_unsigned sp + -32) /\ P m'
    /\ munch W m m' /\ wmono usegs m m' /\ mem_inv usegs m'.

(** gz_skip's return with result [r]. *)
Definition gsk_ret (r : Z) (W : list (Z * Z)) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch W m m' /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp) /\ P m'.

Lemma gsk_to_head : forall (have nxt pos past skip : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  A mod 16 = 0 ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos past skip) -> mem_inv usegs m ->
  evt usegs (gsk_head [(lo, bv_unsigned sp)] (fun m' => rw_cells usegs m' A (hd have nxt pos past skip))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_SKIP_PC_U) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros HAal STK LO1 SP63 GH MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold GZ_SKIP_PC_U. carve_frame 32%nat STK.
  do 7 zs. ubrx. do 2 zs.
  apply evt_done. unfold gsk_head. do 17 eexists. split; [reflexivity|].
  split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** [skip <= have]: skip [skip] bytes of [out]; return 0. *)
Lemma gsk_have_done : forall (have nxt pos past skip : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gsk_frame m sp ra s0 s1 -> stk usegs m lo (bv_unsigned sp + -32) ->
  lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos past skip) -> 0 < have < 2^31 -> 0 <= skip <= have ->
  0 < nxt -> nxt + have < 2^63 -> - 2^62 <= pos -> pos + skip <= 2^62 -> mem_inv usegs m ->
  evt usegs (gsk_ret 0 [(A, A + 136)]
               (fun m' => rw_cells usegs m' A (hd (have - skip) (nxt + skip) (pos + skip) past 0))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (-1)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_HEAD) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros [j FR] STK LO1 SP63 GH HH HR HN0 HN HP0 HP MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GSK_HEAD. do 2 zs. br_false. do 3 zs.
  destruct (Z.eq_dec skip have) as [E|E].
  - subst skip. br_false_s. zs.
    do 7 zs. ubrx. do 4 zs. ubrx. do 6 zs. ubrx. do 5 zs. ubrx. do 2 zs. br_false.
    do 6 zs. release_frame FR STK (bv_unsigned sp). zs.
    rewrite ?(Z.mod_small have 4294967296) in GH by lia. rewrite ?(Z.add_comm have nxt) in GH.
    rewrite ?Z.sub_diag in GH.
    apply evt_done. unfold gsk_ret. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| unfold gz_head; rewrite ?Z.sub_diag; exact GH].
  - br_true_s.
    do 7 zs. ubrx. do 4 zs. ubrx. do 6 zs. ubrx. do 5 zs. ubrx. do 2 zs. br_false.
    do 6 zs. release_frame FR STK (bv_unsigned sp). zs.
    rewrite ?(Z.mod_small skip 4294967296) in GH by lia. rewrite ?(Z.add_comm skip nxt) in GH.
    rewrite ?Z.sub_diag in GH.
    apply evt_done. unfold gsk_ret. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| unfold gz_head; rewrite ?Z.sub_diag; exact GH].
Qed.

(** [have < skip]: skip all of [out]; back to the head with [skip - have]. *)
Lemma gsk_have_more : forall (have nxt pos past skip : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gsk_frame m sp ra s0 s1 -> stk usegs m lo (bv_unsigned sp + -32) ->
  lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos past skip) -> 0 < have < 2^31 -> have < skip < 2^63 ->
  0 < nxt -> nxt + have < 2^63 -> - 2^62 <= pos -> pos + skip <= 2^62 -> mem_inv usegs m ->
  evt usegs (gsk_head [(A, A + 136)]
               (fun m' => rw_cells usegs m' A (hd (have - have) (nxt + have) (pos + have) past (skip - have)))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (-1)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_HEAD) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros [j FR] STK LO1 SP63 GH HH HR HN0 HN HP0 HP MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GSK_HEAD. do 2 zs. br_false. do 3 zs. br_false_s. zs.
  do 7 zs. ubrx. do 4 zs. ubrx. do 6 zs. ubrx. do 5 zs. ubrx. do 2 zs. br_true.
  rewrite ?(Z.mod_small have 4294967296) in GH by lia. rewrite ?(Z.mod_small have 4294967296) by lia.
  rewrite ?(Z.add_comm have nxt) in GH.
  apply evt_done. unfold gsk_head. do 17 eexists. split; [reflexivity|].
  split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** [out] empty and the file at its end, nothing pending, no gzip member open without error: past = 1, skip = 0,
    return 0. *)
Lemma gsk_eof : forall (have nxt pos past skip : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gsk_frame m sp ra s0 s1 -> stk usegs m lo (bv_unsigned sp + -32) ->
  lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos past skip) -> have = 0 -> rw_cells usegs m (A + 136) zpub ->
  eof <> 0 -> - 2^31 <= eof < 2^31 -> (how <> 2 \/ err <> 0) -> - 2^31 <= how < 2^31 -> - 2^31 <= err < 2^31 ->
  mem_inv usegs m ->
  evt usegs (gsk_ret 0 [(A, A + 136)] (fun m' => rw_cells usegs m' A (hd have nxt pos 1 0))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (-1)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_HEAD) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros [j FR] STK LO1 SP63 GH H0 ZP HE HEr Hne Hhw Her MI. subst have.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GSK_HEAD. do 2 zs. br_true. do 2 zs. br_false. do 2 zs. br_true.
  destruct (Z.eq_dec how 2) as [Eh|Eh].
  - subst how. destruct Hne as [Hne|Hne]; [congruence|].
    do 3 zs. br_false. do 2 zs. br_true.
    do 8 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. unfold gsk_ret. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| unfold gz_head; rewrite ?Z.sub_diag; exact GH].
  - do 3 zs. br_true.
    do 8 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. unfold gsk_ret. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| unfold gz_head; rewrite ?Z.sub_diag; exact GH].
Qed.

(** [out] empty, [eof] not set: gz_fetch. *)
Lemma gsk_to_fetch : forall (have nxt pos past skip : Z)
    (ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m A (hd have nxt pos past skip) -> have = 0 -> eof = 0 ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
               ms' = MS (mkR (wz PC_GSK_FRET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (-1)) (wz A)
                             a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GZ_FETCH) fc None m (seg_rom usegs))
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (-1)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_HEAD) fc None m (seg_rom usegs)).
Proof using HAlo.
  intros until m. intros GH H0 HE. subst have eof.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GSK_HEAD. do 2 zs. br_true. do 2 zs. br_true. do 2 zs.
  apply evt_done. do 14 eexists. reflexivity.
Qed.

(** gz_fetch failed and [out] is empty: gz_skip returns -1. *)
Lemma gsk_fetch_err : forall (have nxt pos past skip : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gsk_frame m sp ra s0 s1 -> stk usegs m lo (bv_unsigned sp + -32) ->
  lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos past skip) -> have = 0 -> mem_inv usegs m ->
  evt usegs (gsk_ret (-1) [] (fun _ => True) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GSK_FRET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (-1)) (wz (-1)) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_FRET) fc None m (seg_rom usegs)).
Proof using HAlo.
  intros until m. intros [j FR] STK LO1 SP63 GH H0 MI. subst have.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GSK_FRET. zs. br_false. do 2 zs. br_false. do 5 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold gsk_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| exact I].
Qed.

(** gz_fetch returned 0: to the skip check. *)
Lemma gsk_fetch_ok :
    forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  evt usegs (fun ms' => exists a1, ms' = MS (mkR (wz PC_GSK_FRET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A)
                                                (wz (-1)) (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                                t3 t4 t5 t6)
                                           F (wz PC_GSK_CHK) fc None m (seg_rom usegs))
    (MS (mkR (wz PC_GSK_FRET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (-1)) (wz 0) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_FRET) fc None m (seg_rom usegs)).
Proof using.
  intros until m.
  unfold PC_GSK_FRET. zs. br_true.
  apply evt_done. eexists. reflexivity.
Qed.

(** The skip check, nothing left to skip: return 0. *)
Lemma gsk_chk_done : forall (have nxt pos past skip : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gsk_frame m sp ra s0 s1 -> stk usegs m lo (bv_unsigned sp + -32) ->
  lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos past skip) -> skip = 0 -> mem_inv usegs m ->
  evt usegs (gsk_ret 0 [] (fun _ => True) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (-1)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_CHK) fc None m (seg_rom usegs)).
Proof using HAlo.
  intros until m. intros [j FR] STK LO1 SP63 GH H0 MI. subst skip.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GSK_CHK. do 2 zs. br_true. do 5 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold gsk_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| exact I].
Qed.

(** The skip check, more to skip: the loop head. *)
Lemma gsk_chk_more : forall (have nxt pos past skip : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gsk_frame m sp ra s0 s1 -> stk usegs m lo (bv_unsigned sp + -32) ->
  rw_cells usegs m A (hd have nxt pos past skip) -> 0 < skip < 2^63 -> mem_inv usegs m ->
  evt usegs (gsk_head [] (fun m' => rw_cells usegs m' A (hd have nxt pos past skip))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (-1)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_CHK) fc None m (seg_rom usegs)).
Proof using HAlo.
  intros until m. intros FR STK GH HS MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GSK_CHK. do 2 zs. br_false.
  apply evt_done. unfold gsk_head. do 17 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Definition PC_GSK_EMSG : Z := 0x102b0.   (* "unexpected end of file" *)

(** [out] empty, the file at its end, nothing pending, a gzip member open without error:
    gz_error(state, Z_BUF_ERROR, "unexpected end of file"). *)
Lemma gsk_to_err : forall (have nxt pos past skip : Z)
    (ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m A (hd have nxt pos past skip) -> have = 0 -> rw_cells usegs m (A + 136) zpub ->
  eof <> 0 -> - 2^31 <= eof < 2^31 -> how = 2 -> err = 0 ->
  evt usegs (fun ms' => exists t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x0 x1 x2,
               ms' = MS (mkR (wz PC_GSK_ERET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (-1)) x0
                             x1 x2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GZ_ERROR_FN) fc None m (seg_rom usegs)
               /\ x0 = wz A /\ x1 = wz (-5) /\ x2 = wz PC_GSK_EMSG)
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (-1)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_HEAD) fc None m (seg_rom usegs)).
Proof using HAlo.
  intros until m. intros GH H0 ZP HE HEr Hh He. subst have how err.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GSK_HEAD. do 2 zs. br_true. do 2 zs. br_false. do 2 zs. br_true.
  do 3 zs. br_false. do 2 zs. br_false. do 5 zs.
  apply evt_done. do 15 eexists. split; [reflexivity|]. repeat split; reflexivity.
Qed.

(** gz_error returned: past = 1, skip = 0, return 0. *)
Lemma gsk_after_err : forall (have nxt pos past skip : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gsk_frame m sp ra s0 s1 -> stk usegs m lo (bv_unsigned sp + -32) ->
  lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos past skip) -> mem_inv usegs m ->
  evt usegs (gsk_ret 0 [(A, A + 136)] (fun m' => rw_cells usegs m' A (hd have nxt pos 1 0))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GSK_ERET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (-1)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_ERET) fc None m (seg_rom usegs)).
Proof using HAlo HA.
  intros until m. intros [j FR] STK LO1 SP63 GH MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GSK_ERET.
  do 8 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold gsk_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| unfold gz_head; rewrite ?Z.sub_diag; exact GH].
Qed.

End Skip.
