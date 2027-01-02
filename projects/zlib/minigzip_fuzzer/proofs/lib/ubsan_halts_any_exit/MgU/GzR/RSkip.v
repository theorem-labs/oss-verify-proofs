(** * MgU.GzR.RSkip — gz_skip (zlib 1.4 gzread.c) on minigzip_fuzzer's UBSan image MU (0x20edc): the machine
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
      segments (RE-WALKED for zlib 1.4 by       , 2026-11-12: see the 1.4 note at the end of this header;        , H-ubsan U5 (a), 2026-11-04). NEW: the plain build inlines gz_skip into gz_read (GzR/RRead's
      skip loop); under UBSan it is out of line, called by gz_read when a seek is pending.

    gz_skip(state, len) has a 32-byte frame (ra, s0, s1 at 24, 16, 8; 8 free bytes): s0 = state, s1 = len left. Its
    UBSan checks: the state 8-aligned at entry; [next + n] neither wraps nor is null, [x.pos + n] and [len - n] do
    not overflow (signed), in the copy of [out].
    - [gsk_len0]: len = 0: return 0;
    - [gsk_entry]: the frame pushed, to the loop head 0x20ad4;
    - [gsk_have_more] / [gsk_have_done]: [out] holds bytes: n = min(len, have) skipped (have -= n, next += n,
      x.pos += n, len -= n), the loop again or return 0;
    - [gsk_eof]: [out] empty at the end of the file: return 0;
    - [gsk_to_fetch]: [out] empty, not at the end: gz_fetch(state); [gsk_fetch_err] (return -1), [gsk_fetch_ok]
      (the loop again).
    The state is the 136-byte head of [GzRel.gz_head] at [A] and the z_stream's public part at [A + 136].

    ZLIB 1.4 (the lines above describe the 1.3.1 walk; what holds now): gz_skip(state) takes no length: it works
    off state->skip (the head's word at 112); s0 = state, s1 = -1. Segments:
    - [gsk_entry]: the frame pushed, to the loop head 0x20f08;
    - [gsk_have_more] / [gsk_have_done]: [out] holds bytes: k = min(skip, have) skipped (have -= k, next += k,
      x.pos += k, skip -= k: 1.4's gz_skip_have), the loop again or return 0;
    - [out] empty at the end of the input: [gsk_eof_skip] (past = 1, skip = 0, return 0), [gsk_eof_err] (GZIP and
      no error yet: gz_error(state, Z_BUF_ERROR, "unexpected end of file")), [gsk_eoferr_ret];
    - [gsk_to_fetch]: [out] empty, not at the end: gz_fetch(state); after it [gsk_fetch_ok] / [gsk_fetch_m1_have]
      (to the skip test 0x20f00), [gsk_fetch_m1_none] (return -1);
    - the skip test: [gsk_test_more] (the loop again), [gsk_test_done] (return 0). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RLook.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RFetch.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RLoad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition PC_GSK_FRET : Z := (symaddr (Symbols.Ubsan.s_gz_skip + 0xc0)%Z).   (* return from gz_fetch *)
Definition PC_GSK_LOOP : Z := (symaddr (Symbols.Ubsan.s_gz_skip + 0x2c)%Z).   (* the loop head *)
Definition PC_GSK_TEST : Z := (symaddr (Symbols.Ubsan.s_gz_skip + 0x24)%Z).   (* after a fetch: if (state->skip == 0) return 0 *)
Definition PC_GSK_EOFERR : Z := (symaddr (Symbols.Ubsan.s_gz_skip + 0x124)%Z). (* return from gz_error at the end of the input *)

(** gz_skip's frame at [sp - 32]: 8 free bytes, s1, s0, ra. *)
Definition gsk_frame (m : mem) (sp ra s0 s1 : word) : Prop :=
  exists j, rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra].

(** The signed compares UBSan's checks leave, each decided. *)
Ltac gsk_cmp :=
  repeat match goal with |- context [?x mod 4294967296] => rewrite (Z.mod_small x 4294967296) by lia end;
  repeat match goal with
         | |- context [Z.lxor (?x mod 18446744073709551616) 9223372036854775808] => rewrite (grd_lxor63 x) by lia
         | |- context [Z.lxor ?x 9223372036854775808] => rewrite (grd_lxor63p x) by lia
         end;
  repeat match goal with
         | |- context [Z.b2z (?a <? ?b)] =>
             first [replace (a <? b) with false by (symmetry; apply Z.ltb_ge; lia)
                   | replace (a <? b) with true by (symmetry; apply Z.ltb_lt; lia)]
         end;
  cbn [Z.b2z].

(** Branches on a signed compare of nonnegative values (the plain GzR/RRead's). *)
Ltac br_true_s := let K := fresh "K" in if_cases K; br_norm K; rewrite ?grd_signed in K by lia; [clear K | exfalso; lia].
Ltac br_false_s := let K := fresh "K" in if_cases K; br_norm K; rewrite ?grd_signed in K by lia; [exfalso; lia | clear K].

Section Skip.
Variables (A lo : Z).
Variables (mode fd path size want inp outp direct how start level strategy reset seek msg : Z).
Variables (pad0 pad1 : list byte) (ni ti to : Z) (zp1 zp2 : list byte).

Local Notation hd have nxt pos eof past skip err :=
  (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek
           err msg pad0 pad1).
Local Notation zpub ain no ao := (zs_head ni ain ti no ao to zp1 zp2).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.
Hypothesis HAal : A mod 8 = 0.

(** The register file in the loop: s0 = state, s1 = -1. *)
Local Notation SR ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 :=
  (mkR ra' sp gp tp t0 t1 t2 (wz A) (wz (-1)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).

(** gz_skip's return with result [r]. *)
Definition gsk_ret (r : Z) (W : list (Z * Z)) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch W m m' /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp) /\ P m'.

(** Entry: the frame pushed, s0 = state, s1 = -1, to the loop head. *)
Lemma gsk_entry : forall
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2^63 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists a0 m',
               ms' = MS (SR ra (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz PC_GSK_LOOP) fc None m' (seg_rom usegs)
               /\ gsk_frame m' sp ra s0 s1 /\ stk usegs m' lo (bv_unsigned sp + -32)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_SKIP_R) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 SP63 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  pose proof (gzl_land7 A HAal) as HAl7.
  unfold GZ_STATE_SIZE in HAlo.
  unfold GZ_SKIP_R, PC_GSK_LOOP. carve_frame 32%nat STK.
  do 7 zs. rewrite ?HAl7. br_false. do 2 zs.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [eexists; exact FR|]. split; [exact STK|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** [out] holds [have] bytes, fewer than [skip]: all of them skipped (1.4's gz_skip_have), the loop again. *)
Lemma gsk_have_more : forall (have nxt pos eof past skip err : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gsk_frame m sp ra s0 s1 -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos eof past skip err) -> 0 < have < 2^31 -> have < skip < 2^63 ->
  0 < nxt -> nxt + have < 2^63 -> - 2^63 <= pos -> pos + have < 2^63 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (SR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz PC_GSK_LOOP) fc None m' (seg_rom usegs)
               /\ gsk_frame m' sp ra s0 s1
               /\ rw_cells usegs m' A (hd (have - have) (nxt + have) (pos + have) eof past (skip - have) err)
               /\ munch [(A, A + 136)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (SR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_LOOP) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros [j FR] LO1 SP63 GH HH HL HN HN2 HP HP2 MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GSK_LOOP.
  do 2 zs. br_false. do 3 zs. br_false_s. zs.
  do 7 zs. br_false.
  do 4 zs. grd_nz. br_false.
  do 6 zs. gsk_cmp. br_false.
  do 5 zs. gsk_cmp. br_false.
  do 2 zs. br_true.
  apply evt_done. do 16 eexists. split; [reflexivity|].
  split; [eexists; exact FR|]. split; [unfold gz_head; rewrite ?(Z.mod_small have 4294967296) in GH by lia;
          replace (have + nxt) with (nxt + have) in GH by lia; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** [out] holds at least [skip] bytes: [skip] of them skipped, skip = 0, gz_skip returns 0. *)
Lemma gsk_have_done : forall (have nxt pos eof past skip err : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gsk_frame m sp ra s0 s1 -> stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 32 ->
  bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos eof past skip err) -> have < 2^31 -> 0 < skip <= have ->
  0 < nxt -> nxt + skip < 2^63 -> - 2^63 <= pos -> pos + skip < 2^63 -> mem_inv usegs m ->
  evt usegs (gsk_ret 0 [(A, A + 136)]
               (fun m' => rw_cells usegs m' A (hd (have - skip) (nxt + skip) (pos + skip) eof past (skip - skip) err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (SR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_LOOP) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros [j FR] STK LO1 SP63 GH HH HL HN HN2 HP HP2 MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GSK_LOOP.
  do 2 zs. br_false. do 3 zs.
  destruct (Z_lt_le_dec skip have) as [E|E]; [br_true_s| br_false_s; zs; assert (Ee : have = skip) by lia; subst have].
  all: do 7 zs; br_false.
  all: do 4 zs; grd_nz; br_false.
  all: do 6 zs; gsk_cmp; br_false.
  all: do 5 zs; gsk_cmp; br_false.
  all: do 2 zs; br_false.
  all: zs.
  all: do 5 zs; release_frame FR STK (bv_unsigned sp); zs.
  all: apply evt_done; unfold gsk_ret; do 15 eexists; split; [reflexivity|].
  all: split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact STK|].
  all: unfold gz_head; rewrite ?(Z.mod_small skip 4294967296) in GH by lia;
       replace (skip + nxt) with (nxt + skip) in GH by lia; exact GH.
Qed.

(** [out] empty at the end of the input, and not (GZIP with no error yet): past = 1, skip = 0, gz_skip returns 0. *)
Lemma gsk_eof_skip : forall (nxt pos eof past skip err no ao : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gsk_frame m sp ra s0 s1 -> stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 32 ->
  bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd 0 nxt pos eof past skip err) -> rw_cells usegs m (A + 136) (zpub 0 no ao) ->
  eof <> 0 -> - 2^31 <= eof < 2^31 -> (how <> 2 \/ err <> 0) -> - 2^31 <= how < 2^31 -> - 2^31 <= err < 2^31 ->
  mem_inv usegs m ->
  evt usegs (gsk_ret 0 [(A, A + 136)] (fun m' => rw_cells usegs m' A (hd 0 nxt pos eof 1 0 err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (SR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_LOOP) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros [j FR] STK LO1 SP63 GH ZP HE HEr HC HWr Herr MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GSK_LOOP.
  do 2 zs. br_true. do 2 zs. br_false. do 2 zs. br_true. do 3 zs.
  destruct (Z.eq_dec how 2) as [W2|W2];
    [br_false; assert (E0 : err <> 0) by (destruct HC as [HC|HC]; [contradiction| exact HC]); do 2 zs; br_true
    | br_true].
  all: do 8 zs; release_frame FR STK (bv_unsigned sp); zs.
  all: apply evt_done; unfold gsk_ret; do 15 eexists; split; [reflexivity|].
  all: split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact STK| unfold gz_head; exact GH].
Qed.

(** [out] empty at the end of the input, GZIP with no error yet: gz_error(state, Z_BUF_ERROR, "unexpected end of
    file"). *)
Lemma gsk_eof_err : forall (nxt pos eof past skip no ao : Z)
    (ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m A (hd 0 nxt pos eof past skip 0) -> rw_cells usegs m (A + 136) (zpub 0 no ao) ->
  eof <> 0 -> - 2^31 <= eof < 2^31 -> how = 2 -> mem_inv usegs m ->
  evt usegs (fun ms' => ms' = MS (SR (wz PC_GSK_EOFERR) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (-5))
                                     (wz GRD_MSG_EOF) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (wz GZ_ERROR_FN) fc None m (seg_rom usegs))
    (MS (SR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_LOOP) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH ZP HE HEr HW MI.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GSK_LOOP, PC_GSK_EOFERR, GZ_ERROR_FN, GRD_MSG_EOF.
  do 2 zs. br_true. do 2 zs. br_false. do 2 zs. br_true. do 3 zs. br_false. do 2 zs. br_false. do 5 zs.
  apply evt_done. reflexivity.
Qed.

(** gz_error returned at the end of the input: past = 1, skip = 0, gz_skip returns 0. *)
Lemma gsk_eoferr_ret : forall (have nxt pos eof past skip err : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gsk_frame m sp ra s0 s1 -> stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 32 ->
  bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos eof past skip err) -> mem_inv usegs m ->
  evt usegs (gsk_ret 0 [(A, A + 136)] (fun m' => rw_cells usegs m' A (hd have nxt pos eof 1 0 err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) s1' a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_EOFERR) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros [j FR] STK LO1 SP63 GH MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GSK_EOFERR.
  do 8 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold gsk_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| unfold gz_head; exact GH].
Qed.

(** [out] empty, not at the end ([eof = 0] or input pending): gz_fetch(state). *)
Lemma gsk_to_fetch : forall (nxt pos eof past skip err ain no ao : Z)
    (ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m A (hd 0 nxt pos eof past skip err) -> rw_cells usegs m (A + 136) (zpub ain no ao) ->
  (eof = 0 \/ ain <> 0) -> - 2^31 <= eof < 2^31 -> 0 <= ain < 2^31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists a1',
               ms' = MS (SR (wz PC_GSK_FRET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) a1'
                            a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GZ_FETCH) fc None m (seg_rom usegs))
    (MS (SR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_LOOP) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH ZP HE HEr HAr MI.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GSK_LOOP, PC_GSK_FRET, GZ_FETCH.
  do 2 zs. br_true.
  destruct (Z.eq_dec eof 0) as [E0|E0];
    [subst eof; do 2 zs; br_true
    | destruct HE as [HE|HE]; [contradiction|]; do 2 zs; br_false; do 2 zs; br_false].
  all: do 2 zs.
  all: apply evt_done; eexists; reflexivity.
Qed.

(** gz_fetch returned 0: to the skip test. *)
Lemma gsk_fetch_ok : forall
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  evt usegs (fun ms' => ms' = MS (SR (wz PC_GSK_FRET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz 0) a1 a2 a3
                                     a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (wz PC_GSK_TEST) fc None m (seg_rom usegs))
    (MS (SR (wz PC_GSK_FRET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_FRET) fc None m (seg_rom usegs)).
Proof.
  intros until m. unfold PC_GSK_FRET, PC_GSK_TEST. zs. br_true.
  apply evt_done. reflexivity.
Qed.

(** gz_fetch failed but left output (1.4: it is consumed first): to the skip test. *)
Lemma gsk_fetch_m1_have : forall (have nxt pos eof past skip err : Z)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m A (hd have nxt pos eof past skip err) -> 0 < have < 2^31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists a0', ms' = MS (SR (wz PC_GSK_FRET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 a0' a1 a2
                                                 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                             F (wz PC_GSK_TEST) fc None m (seg_rom usegs))
    (MS (SR (wz PC_GSK_FRET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_FRET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH HH MI.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GSK_FRET, PC_GSK_TEST. zs. br_false. do 2 zs. br_true.
  apply evt_done. eexists. reflexivity.
Qed.

(** gz_fetch failed and left no output: gz_skip returns -1. *)
Lemma gsk_fetch_m1_none : forall (nxt pos eof past skip err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gsk_frame m sp ra s0 s1 -> stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 32 ->
  bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd 0 nxt pos eof past skip err) -> mem_inv usegs m ->
  evt usegs (gsk_ret (-1) [] (fun m' => rw_cells usegs m' A (hd 0 nxt pos eof past skip err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (SR (wz PC_GSK_FRET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_FRET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros [j FR] STK LO1 SP63 GH MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GSK_FRET. zs. br_false. do 2 zs. br_false.
  do 5 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold gsk_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| unfold gz_head; exact GH].
Qed.

(** The skip test after a fetch, skip still pending: the loop again. *)
Lemma gsk_test_more : forall (have nxt pos eof past skip err : Z)
    (ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m A (hd have nxt pos eof past skip err) -> 0 < skip < 2^63 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists a1', ms' = MS (SR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 a0 a1' a2
                                                 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                             F (wz PC_GSK_LOOP) fc None m (seg_rom usegs))
    (MS (SR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_TEST) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH HS MI.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GSK_TEST, PC_GSK_LOOP. do 2 zs. br_false.
  apply evt_done. eexists. reflexivity.
Qed.

(** The skip test after a fetch, nothing left to skip: gz_skip returns 0. *)
Lemma gsk_test_done : forall (have nxt pos eof past err : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gsk_frame m sp ra s0 s1 -> stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 32 ->
  bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos eof past 0 err) -> mem_inv usegs m ->
  evt usegs (gsk_ret 0 [] (fun m' => rw_cells usegs m' A (hd have nxt pos eof past 0 err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (SR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GSK_TEST) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros [j FR] STK LO1 SP63 GH MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GSK_TEST. do 2 zs. br_true.
  do 5 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold gsk_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| unfold gz_head; exact GH].
Qed.

End Skip.
