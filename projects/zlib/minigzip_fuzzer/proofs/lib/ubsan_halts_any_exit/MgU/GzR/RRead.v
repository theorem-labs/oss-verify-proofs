(** * MgU.GzR.RRead — gz_read (zlib 1.4 gzread.c) on minigzip_fuzzer's UBSan image MU (0x20a30): the machine
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
      segments (RE-WALKED for zlib 1.4 by       , 2026-11-12: see the 1.4 note at the end of this header) of the entry, the copy loop's [out] arm, its gz_fetch arm and the progress update (       , H-ubsan
      U5 (a), 2026-11-04; from the plain GzR/RRead).

    Under UBSan gz_read has an 80-byte frame: ra, s0 .. s6 at 72 .. 16, the local [n] at 12, 12 free bytes below
    ([grd_frame]; [grd_framek] once [n] is stored). It checks the state 8-aligned at entry, calls gz_skip
    (MgU.GzR.RSkip) and gz_load (MgU.GzR.RLoad, with [have = &n]) out of line, and checks [next + n] and [buf + n]
    for wrap and null and [x.pos + n] for signed overflow. In the copy loop (0x20748) s0 = state, s1 = len left,
    s2 = got, s3 = buf, s4 = -1, s5 = 2^32 - 1, s6 = 1, and [n = len] is stored at sp + 12 each round.
    - entry: [grd_len0] (len = 0: return 0), [grd_noseek] (the copy loop); a seek pending: [grd_seek_pre] (the frame
      pushed), [grd_seek_call] (seek cleared, gz_skip(state, skip)), [grd_skip_m1] (gz_skip failed: return 0),
      [grd_skip_ok] (the copy loop);
    - bytes in [out]: [grm_to_memcpy] (memcpy(buf, next, k), k = min(len, have)), [grm_cpy] (memcpy returned:
      have -= k, next += k, to the progress update 0x207b4);
    - the progress update (len -= k, got += k, x.pos += k, buf += k): [grp_more] (the loop again), [grp_done]
      (return got);
    - [grm_cpy_more] / [grm_cpy_done]: [grm_cpy] then the progress update, as one segment each;
    - [out] empty: [grm_past_a] / [grm_past_b] (at the end: n stored; past = 1, return got), [grm_to_fetch] (gz_fetch), [grm_fetch_err]
      (return 0), [grm_fetch_ok] (the loop again); the direct arms (gz_load, gz_decomp) are MgU.GzR.RReadG's.
    The state is the 136-byte head of [GzRel.gz_head] at [A] and the z_stream's public part at [A + 136].

    ZLIB 1.4 (the lines above describe the 1.3.1 walk; what holds now): in the copy loop (0x20a94) s0 = state,
    s1 = got, s2 = len left, s3 = buf, s4 = -1, s5 = 2^32 - 1, s6 = 1. Segments:
    - entry: [grd_len0], [grd_noskip], [grd_toskip] (skip <> 0: gz_skip(state), out of line), [grd_skip_m1],
      [grd_skip_ok];
    - bytes in [out]: [grm_to_memcpy], [grm_cpy] (to the progress update with a1 = k and the flag a0 = 0, or -1 when
      an error is pending: 1.4 stops the loop after this copy);
    - the progress update [PC_GRP] (a0 = the flag, a1 = the bytes): [grp_more] (flag 0, len left: the loop),
      [grp_done] (nothing left: the exit test), [grp_stop] (flag -1: the exit test);
    - the exit test [PC_GRD_EXIT]: [grm_exit_past] (len left and eof: past = 1), [grm_exit_nopast]; after the
      end-of-input arm ([PC_GRD_EXIT2]): [grm_exit2_past];
    - [out] empty at the end of the input: [grm_eof_skip], [grm_eof_err] (GZIP and no error yet: gz_error(state,
      Z_BUF_ERROR, "unexpected end of file")), [grm_eoferr_ret];
    - [out] empty, gz_fetch: [grm_to_fetch], [grm_fetch_ok], [grm_fetch_m1_have] (a failed fetch that left output:
      the loop), [grm_fetch_m1_none] (the exit test);
    - the direct arms (gz_load, gz_decomp) are MgU.GzR.RReadG's. *)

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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition GZ_RD : Z := (symaddr Symbols.Ubsan.s_gz_read).
Definition PC_GRD_SKIPRET : Z := (symaddr (Symbols.Ubsan.s_gz_read + 0x4c)%Z).  (* return from gz_skip *)
Definition PC_GRD_MAIN : Z := (symaddr (Symbols.Ubsan.s_gz_read + 0x64)%Z).     (* the copy loop *)
Definition PC_GRD_MCPY : Z := (symaddr (Symbols.Ubsan.s_gz_read + 0xa0)%Z).     (* return from memcpy *)
Definition PC_GRP : Z := (symaddr (Symbols.Ubsan.s_gz_read + 0xdc)%Z).          (* the progress update: a0 = the flag, a1 = the bytes delivered *)
Definition PC_GRD_MFETCH : Z := (symaddr (Symbols.Ubsan.s_gz_read + 0x15c)%Z).   (* return from gz_fetch in the copy loop *)
Definition PC_GRD_EXIT : Z := (symaddr (Symbols.Ubsan.s_gz_read + 0x1bc)%Z).     (* if (len && state->eof) state->past = 1; return got *)
Definition PC_GRD_EXIT2 : Z := (symaddr (Symbols.Ubsan.s_gz_read + 0x1c0)%Z).    (* the same after the end-of-input arm (len <> 0 there) *)
Definition PC_GRD_EOFERR : Z := (symaddr (Symbols.Ubsan.s_gz_read + 0x224)%Z).   (* return from gz_error at the end of the input *)
Definition GRD_MSG_EOF : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x18)%Z).     (* "unexpected end of file" *)
Definition GI_MEMCPY : Z := (symaddr Symbols.Ubsan.s_memcpy).
Definition GZ_SKIP_R : Z := (symaddr Symbols.Ubsan.s_gz_skip).

Lemma grd_signed : forall x, 0 <= x < 2^63 -> bv_signed (wz x) = x.
Proof.
  intros x H. rewrite zb_signed, unsigned_lit by lia. destruct (Z.ltb_spec0 x (2^63)); lia.
Qed.

(** gz_read's frame at [sp - 80]: 16 free bytes (the local [n] at 12 among them), s6 .. s0, ra. *)
Definition grd_frame (m : mem) (sp ra s0 s1 s2 s3 s4 s5 s6 : word) : Prop :=
  exists j, rw_cells usegs m (bv_unsigned sp + -80) [CB 16 j; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** The frame with [n = k] stored at sp + 12. *)
Definition grd_framek (m : mem) (sp ra s0 s1 s2 s3 s4 s5 s6 : word) (k : Z) : Prop :=
  exists j, rw_cells usegs m (bv_unsigned sp + -80)
              [CB 12 j; C4 (wz k); C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Lemma grd_framek_frame : forall m sp ra s0 s1 s2 s3 s4 s5 s6 k,
  grd_framek m sp ra s0 s1 s2 s3 s4 s5 s6 k -> grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6.
Proof.
  intros m sp ra s0 s1 s2 s3 s4 s5 s6 k [j FR].
  pose proof (rw_cells_merge usegs m _ [] [CB 12 j; C4 (wz k)] [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
                FR) as H.
  cbn [app cells_size csize Nat.add] in H. eexists. exact H.
Qed.

(** The signed compare as the stepper has it (bit 63 flipped, then unsigned): x + 2^63 for a signed 64-bit x. *)
Lemma grd_lxor63p : forall x, 0 <= x < 2 ^ 63 -> Z.lxor x 9223372036854775808 = x + 9223372036854775808.
Proof.
  intros x H. symmetry. apply Z.add_nocarry_lxor. apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.bits_0. change 9223372036854775808 with (2 ^ 63). rewrite Z.pow2_bits_eqb by lia.
  destruct (Z.eqb_spec 63 n) as [<-|N]; [|apply andb_false_r].
  rewrite andb_true_r. apply Z.testbit_false; [lia|]. rewrite Z.div_small by lia. reflexivity.
Qed.

Lemma grd_lxor63 : forall x, - 2 ^ 63 <= x < 2 ^ 63 ->
  Z.lxor (x mod 18446744073709551616) 9223372036854775808 = x + 9223372036854775808.
Proof.
  intros x H. destruct (Z_lt_le_dec x 0) as [N|P].
  - replace (x mod 18446744073709551616) with ((x + 9223372036854775808) + 9223372036854775808)
      by (apply Z.mod_unique with (-1); lia).
    rewrite <- (grd_lxor63p (x + 9223372036854775808)) by lia.
    rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r. reflexivity.
  - rewrite Z.mod_small by lia. apply grd_lxor63p. lia.
Qed.

(** UBSan's signed-overflow check on [x + n] (no overflow): the compares as [x + 2^63], both false. *)
Ltac grd_ovf :=
  repeat match goal with |- context [?x mod 4294967296] => rewrite (Z.mod_small x 4294967296) by lia end;
  repeat match goal with
         | |- context [Z.lxor (?x mod 18446744073709551616) 9223372036854775808] => rewrite (grd_lxor63 x) by lia
         | |- context [Z.lxor ?x 9223372036854775808] => rewrite (grd_lxor63p x) by lia
         end;
  repeat match goal with
         | |- context [Z.b2z (?a <? ?b)] => replace (a <? b) with false by (symmetry; apply Z.ltb_ge; lia)
         end;
  cbn [Z.b2z].

(** [size << 1] as sllw has it. *)
Lemma grd_swrap_shl1 : forall s, 0 <= s -> 2 * s < 2^31 -> bv_swrap 32 (Z.shiftl s 1) = 2 * s.
Proof.
  intros s H1 H2. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z.
  rewrite Z.mod_small by lia. lia.
Qed.

(** UBSan's null check on [p + n] (p nonnull, p + n does not wrap to 0): its 0/1 operands, then the xor. *)
Ltac grd_nz :=
  repeat match goal with
         | |- context [?x <? 1] => replace (x <? 1) with false by (symmetry; apply Z.ltb_ge; lia)
         | |- context [0 <? ?x] => replace (0 <? x) with true by (symmetry; apply Z.ltb_lt; lia)
         end;
  cbn [Z.b2z Z.lxor].

(** The flag after a copy from [out] ([seqz a0, err; addi a0, a0, -1]): 0 when err = 0, -1 otherwise. *)
Lemma grd_flag : forall r, - 2 ^ 31 <= r < 2 ^ 31 ->
  wz (Z.b2z (r mod 18446744073709551616 <? 1) + -1) = wz (if r =? 0 then 0 else -1).
Proof.
  intros r H. destruct (Z.eq_dec r 0) as [->|N]; [reflexivity|].
  replace (r =? 0) with false by (symmetry; apply Z.eqb_neq; exact N).
  replace (r mod 18446744073709551616 <? 1) with false by (symmetry; apply Z.ltb_ge; Z.div_mod_to_equations; lia).
  reflexivity.
Qed.

Section Read.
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

(** The register file in the loop: s0 = state, s1 = [got], s2 = [len] left, s3 = [buf], s4 = -1, s5 = 2^32 - 1,
    s6 = 1. *)
Local Notation LR ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 len buf got s7 s8 s9 s10 s11 t3 t4 t5 t6 :=
  (mkR ra' sp gp tp t0 t1 t2 (wz A) (wz got) a0 a1 a2 a3 a4 a5 a6 a7 (wz len) (wz buf) (wz (-1)) (wz 4294967295)
       (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6).

(** At the copy loop: [len] left, the next byte to [buf], [got] so far. *)
Definition grd_main (len buf got : Z) (W : list (Z * Z)) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (LR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 len buf got s7 s8 s9 s10 s11
                 t3 t4 t5 t6)
             F (wz PC_GRD_MAIN) fc None m' (seg_rom usegs)
    /\ grd_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 /\ stk usegs m' lo (bv_unsigned sp + -80) /\ P m'
    /\ munch W m m' /\ wmono usegs m m' /\ mem_inv usegs m'.

(** At the exit test: [len] left, [got] so far. *)
Definition grd_exit (len buf got : Z) (W : list (Z * Z)) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (LR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 len buf got s7 s8 s9 s10 s11
                 t3 t4 t5 t6)
             F (wz PC_GRD_EXIT) fc None m' (seg_rom usegs)
    /\ grd_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 /\ stk usegs m' lo (bv_unsigned sp + -80) /\ P m'
    /\ munch W m m' /\ wmono usegs m m' /\ mem_inv usegs m'.

(** gz_read's return with result [r]. *)
Definition grd_ret (r : Z) (W : list (Z * Z)) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch W m m' /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp) /\ P m'.

(* ------------------------------------------------------------------------- *)
(* Entry                                                                     *)
(* ------------------------------------------------------------------------- *)

Lemma grd_len0 : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 80 -> bv_unsigned sp < 2^63 -> mem_inv usegs m ->
  evt usegs (grd_ret 0 [(lo, bv_unsigned sp)] (fun _ => True) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (wz 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_RD) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 SP63 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold GZ_RD. carve_frame 80%nat STK.
  do 10 zs. br_true. do 12 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold grd_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| exact I].
Qed.

(** No skip pending: the copy loop with got = 0. *)
Lemma grd_noskip : forall (len buf have nxt pos eof past err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 80 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos eof past 0 err) -> 0 < len < 2^31 -> mem_inv usegs m ->
  evt usegs (grd_main len buf 0 [(lo, bv_unsigned sp)] (fun m' => rw_cells usegs m' A (hd have nxt pos eof past 0 err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz buf) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_RD) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH HL MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  pose proof (gzl_land7 A HAal) as HAl7.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold GZ_RD, PC_GRD_MAIN. carve_frame 80%nat STK.
  do 10 zs. br_false. do 3 zs. rewrite ?HAl7. br_false. do 4 zs. br_true. do 4 zs.
  apply evt_done. unfold grd_main. do 17 eexists. split; [reflexivity|].
  split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** A skip pending: the frame pushed, gz_skip(state). *)
Lemma grd_toskip : forall (len buf have nxt pos eof past skip err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 80 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos eof past skip err) -> 0 < skip < 2^63 -> 0 < len < 2^31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR (wz PC_GRD_SKIPRET) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) s1 (wz A)
                             a1 a2 a3 a4 a5 a6 a7 (wz len) (wz buf) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GZ_SKIP_R) fc None m' (seg_rom usegs)
               /\ grd_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 /\ stk usegs m' lo (bv_unsigned sp + -80)
               /\ rw_cells usegs m' A (hd have nxt pos eof past skip err)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz buf) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_RD) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 SP63 GH HS HL MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  pose proof (gzl_land7 A HAal) as HAl7.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold GZ_RD, PC_GRD_SKIPRET, GZ_SKIP_R. carve_frame 80%nat STK.
  do 10 zs. br_false. do 3 zs. rewrite ?HAl7. br_false. do 4 zs. br_false. do 2 zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** gz_skip failed: gz_read returns 0. *)
Lemma grd_skip_m1 :
  forall (ra ra' sp gp tp t0 t1 t2 s0 s1 s0' s1' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s2' s3' s4' s5' s6' s7 s8 s9 s10 s11
          t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 -> stk usegs m lo (bv_unsigned sp + -80) ->
  lo <= bv_unsigned sp - 80 -> bv_unsigned sp < 2^63 -> mem_inv usegs m ->
  evt usegs (grd_ret 0 [] (fun _ => True) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0' s1' (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6'
             s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_SKIPRET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros [j FR] STK LO1 SP63 MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold PC_GRD_SKIPRET. do 2 zs. br_true. do 12 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold grd_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| exact I].
Qed.

(** gz_skip returned 0: the copy loop with got = 0; nothing stored. *)
Lemma grd_skip_ok : forall (len buf : Z)
    (ra' sp gp tp t0 t1 t2 s1' a1 a2 a3 a4 a5 a6 a7 s4' s5' s6' s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  evt usegs (fun ms' => exists a0' a1',
               ms' = MS (LR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 a0' a1' a2 a3 a4 a5 a6 a7 len buf 0
                            s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz PC_GRD_MAIN) fc None m (seg_rom usegs))
    (MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) s1' (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz len) (wz buf) s4'
             s5' s6' s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_SKIPRET) fc None m (seg_rom usegs)).
Proof.
  intros until m. unfold PC_GRD_SKIPRET, PC_GRD_MAIN. do 2 zs. br_false. do 4 zs.
  apply evt_done. do 2 eexists. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The copy loop: bytes in [out]                                             *)
(* ------------------------------------------------------------------------- *)

(** Bytes in [out]: n = len stored, then k = min(len, have) stored, memcpy(buf, next, k). *)
Lemma grm_to_memcpy : forall (len buf got have nxt pos eof past skip err : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 -> lo <= bv_unsigned sp - 80 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos eof past skip err) -> 0 < have < 2^31 -> 0 < len < 2^31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (LR (wz PC_GRD_MCPY) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2
                            (wz buf) (wz nxt) (wz (Z.min len have)) a3 a4 a5 a6 a7 len buf got
                            s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GI_MEMCPY) fc None m' (seg_rom usegs)
               /\ grd_framek m' sp ra s0 s1 s2 s3 s4 s5 s6 (Z.min len have)
               /\ munch [(bv_unsigned sp - 68, bv_unsigned sp - 64)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (LR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 len buf got
            s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros [j FR] LO1 SP63 GH HH HL MI.
  pose proof (munch_refl [(bv_unsigned sp - 68, bv_unsigned sp - 64)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MAIN, PC_GRD_MCPY, GI_MEMCPY. do 2 zs. br_true. do 3 zs. br_false. do 2 zs.
  destruct (Z_lt_le_dec have len) as [E|E].
  - br_false. do 7 zs. rewrite ?(Z.mod_small have 4294967296) by lia. rewrite (Z.min_r len have) by lia.
    apply evt_done. do 13 eexists. split; [reflexivity|].
    split; [eexists; exact FR|]. split; [exact MU|]. split; [exact WM| eassumption].
  - br_true. do 5 zs. rewrite ?(Z.mod_small len 4294967296) by lia. rewrite (Z.min_l len have) by lia.
    apply evt_done. do 13 eexists. split; [reflexivity|].
    split; [eexists; exact FR|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** memcpy returned: next + k checked (no wrap, not null), have -= k, next += k; to the progress update with
    a1 = k and the flag a0 = (err = 0 ? 0 : -1) (1.4: a deferred error stops the loop after this copy). *)
Lemma grm_cpy : forall (len buf got k have nxt pos eof past skip err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_framek m sp ra s0 s1 s2 s3 s4 s5 s6 k -> lo <= bv_unsigned sp - 80 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos eof past skip err) -> 0 < k <= have -> have < 2^31 ->
  0 < nxt -> nxt + k < 2^63 -> - 2^31 <= err < 2^31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists a2' a3' m',
               ms' = MS (LR (wz PC_GRD_MCPY) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2
                            (wz (if err =? 0 then 0 else -1)) (wz k) a2' a3' a4 a5 a6 a7 len buf got
                            s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz PC_GRP) fc None m' (seg_rom usegs)
               /\ grd_framek m' sp ra s0 s1 s2 s3 s4 s5 s6 k
               /\ rw_cells usegs m' A (hd (have - k) (nxt + k) pos eof past skip err)
               /\ munch [(A, A + 136)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (LR (wz PC_GRD_MCPY) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 len buf got
            s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MCPY) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros [j FR] LO1 SP63 GH HK HH HN HN2 Herr MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MCPY, PC_GRP.
  do 4 zs. br_false.
  do 4 zs. grd_nz. br_false.
  do 7 zs. rewrite (grd_flag err Herr).
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [eexists; exact FR|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(* ------------------------------------------------------------------------- *)
(* The progress update (a0 = the flag, a1 = the bytes delivered)             *)
(* ------------------------------------------------------------------------- *)

(** [k] delivered, [len - k <> 0] and flag 0: buf + k checked (no wrap, not null), x.pos + k checked (no signed
    overflow); len -= k, got += k, x.pos += k, buf += k, the copy loop again. *)
Lemma grp_more : forall (len buf got k have nxt pos eof past skip err : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 -> stk usegs m lo (bv_unsigned sp + -80) ->
  lo <= bv_unsigned sp - 80 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos eof past skip err) -> 0 <= k < len -> len < 2^31 ->
  0 < buf -> buf + len < 2^63 -> - 2^63 <= pos -> pos + k < 2^63 -> 0 <= got -> got + len < 2^31 ->
  mem_inv usegs m ->
  evt usegs (grd_main (len - k) (buf + k) (got + k) [(A, A + 136)]
               (fun m' => rw_cells usegs m' A (hd have nxt (pos + k) eof past skip err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (LR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz 0) (wz k) a2 a3 a4 a5 a6 a7 len buf got
            s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRP) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros [j FR] STK LO1 SP63 GH HK HL HB HB2 HP HP2 HG HG2 MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRP, PC_GRD_MAIN.
  do 4 zs. br_false.
  do 4 zs. grd_nz. br_false.
  do 5 zs. grd_ovf. br_false.
  do 5 zs. br_false. zs. br_true.
  apply evt_done. unfold grd_main. do 17 eexists. split; [reflexivity|].
  split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** All [len] delivered: to the exit test with nothing left. *)
Lemma grp_done : forall (len buf got have nxt pos eof past skip err : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 -> stk usegs m lo (bv_unsigned sp + -80) ->
  lo <= bv_unsigned sp - 80 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos eof past skip err) -> 0 < len < 2^31 ->
  0 < buf -> buf + len < 2^63 -> - 2^63 <= pos -> pos + len < 2^63 -> 0 <= got -> got + len < 2^31 ->
  mem_inv usegs m ->
  evt usegs (grd_exit 0 (buf + len) (got + len) [(A, A + 136)]
               (fun m' => rw_cells usegs m' A (hd have nxt (pos + len) eof past skip err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (LR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 a0 (wz len) a2 a3 a4 a5 a6 a7 len buf got
            s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRP) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros [j FR] STK LO1 SP63 GH HL HB HB2 HP HP2 HG HG2 MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRP, PC_GRD_EXIT.
  do 4 zs. br_false.
  do 4 zs. grd_nz. br_false.
  do 5 zs. grd_ovf. br_false.
  do 5 zs. rewrite ?Z.sub_diag. br_true.
  apply evt_done. unfold grd_exit. do 17 eexists. split; [reflexivity|].
  split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** [k] delivered, [len - k <> 0] and flag -1 (a deferred error, or a failed load / decompress): to the exit test. *)
Lemma grp_stop : forall (len buf got k have nxt pos eof past skip err : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 -> stk usegs m lo (bv_unsigned sp + -80) ->
  lo <= bv_unsigned sp - 80 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos eof past skip err) -> 0 <= k < len -> len < 2^31 ->
  0 < buf -> buf + len < 2^63 -> - 2^63 <= pos -> pos + k < 2^63 -> 0 <= got -> got + len < 2^31 ->
  mem_inv usegs m ->
  evt usegs (grd_exit (len - k) (buf + k) (got + k) [(A, A + 136)]
               (fun m' => rw_cells usegs m' A (hd have nxt (pos + k) eof past skip err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (LR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz (-1)) (wz k) a2 a3 a4 a5 a6 a7 len buf got
            s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRP) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros [j FR] STK LO1 SP63 GH HK HL HB HB2 HP HP2 HG HG2 MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRP, PC_GRD_EXIT.
  do 4 zs. br_false.
  do 4 zs. grd_nz. br_false.
  do 5 zs. grd_ovf. br_false.
  do 5 zs. br_false. zs. br_false. zs.
  apply evt_done. unfold grd_exit. do 17 eexists. split; [reflexivity|].
  split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(* ------------------------------------------------------------------------- *)
(* The exit                                                                  *)
(* ------------------------------------------------------------------------- *)

(** The exit test with bytes still wanted at the end of the file: past = 1, gz_read returns [got]. *)
Lemma grm_exit_past : forall (len buf got have nxt pos eof past skip err : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 -> stk usegs m lo (bv_unsigned sp + -80) ->
  lo <= bv_unsigned sp - 80 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos eof past skip err) -> 0 < len < 2^31 -> eof <> 0 -> - 2^31 <= eof < 2^31 ->
  mem_inv usegs m ->
  evt usegs (grd_ret got [(A, A + 136)] (fun m' => rw_cells usegs m' A (hd have nxt pos eof 1 skip err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (LR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 len buf got
            s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_EXIT) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros [j FR] STK LO1 SP63 GH HL HE HEr MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_EXIT. zs. br_false. do 2 zs. br_false. do 2 zs.
  do 10 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold grd_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| unfold gz_head; exact GH].
Qed.

(** The exit test with nothing left, or not at the end of the file: gz_read returns [got]; nothing stored. *)
Lemma grm_exit_nopast : forall (len buf got have nxt pos eof past skip err : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 -> stk usegs m lo (bv_unsigned sp + -80) ->
  lo <= bv_unsigned sp - 80 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos eof past skip err) -> 0 <= len < 2^31 -> (len = 0 \/ eof = 0) ->
  mem_inv usegs m ->
  evt usegs (grd_ret got [] (fun m' => rw_cells usegs m' A (hd have nxt pos eof past skip err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (LR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 len buf got
            s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_EXIT) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros [j FR] STK LO1 SP63 GH HL HC MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_EXIT.
  destruct (Z.eq_dec len 0) as [L0|L0].
  - subst len. zs. br_true.
    do 10 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. unfold grd_ret. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| unfold gz_head; exact GH].
  - assert (E0 : eof = 0) by (destruct HC as [HC|HC]; [contradiction| exact HC]). subst eof.
    zs. br_false. do 2 zs. br_true.
    do 10 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. unfold grd_ret. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| unfold gz_head; exact GH].
Qed.

(** The exit after the end-of-input arm (len <> 0 known there), eof set: past = 1, gz_read returns [got]. *)
Lemma grm_exit2_past : forall (len buf got have nxt pos eof past skip err : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 -> stk usegs m lo (bv_unsigned sp + -80) ->
  lo <= bv_unsigned sp - 80 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd have nxt pos eof past skip err) -> eof <> 0 -> - 2^31 <= eof < 2^31 ->
  mem_inv usegs m ->
  evt usegs (grd_ret got [(A, A + 136)] (fun m' => rw_cells usegs m' A (hd have nxt pos eof 1 skip err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (LR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 len buf got
            s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_EXIT2) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros [j FR] STK LO1 SP63 GH HE HEr MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_EXIT2. do 2 zs. br_false. do 2 zs.
  do 10 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold grd_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| unfold gz_head; exact GH].
Qed.

(* ------------------------------------------------------------------------- *)
(* The copy loop: [out] empty at the end of the input                        *)
(* ------------------------------------------------------------------------- *)

(** [out] empty, eof and no input left, and not (GZIP with no error yet): n stored, to the exit after the arm. *)
Lemma grm_eof_skip : forall (len buf got nxt pos eof past skip err no ao : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 -> lo <= bv_unsigned sp - 80 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd 0 nxt pos eof past skip err) -> rw_cells usegs m (A + 136) (zpub 0 no ao) ->
  eof <> 0 -> - 2^31 <= eof < 2^31 -> (how <> 2 \/ err <> 0) -> - 2^31 <= how < 2^31 -> - 2^31 <= err < 2^31 ->
  0 < len < 2^31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists a0' a1' m',
               ms' = MS (LR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 a0' a1' a2 a3 a4 a5 a6 a7 len buf got
                            s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz PC_GRD_EXIT2) fc None m' (seg_rom usegs)
               /\ grd_framek m' sp ra s0 s1 s2 s3 s4 s5 s6 len
               /\ rw_cells usegs m' A (hd 0 nxt pos eof past skip err)
               /\ munch [(bv_unsigned sp - 68, bv_unsigned sp - 64)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (LR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 len buf got
            s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros [j FR] LO1 SP63 GH ZP HE HEr HC HWr Herr HL MI.
  pose proof (munch_refl [(bv_unsigned sp - 68, bv_unsigned sp - 64)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MAIN, PC_GRD_EXIT2. do 2 zs. br_true. do 3 zs. br_true. do 2 zs. br_false. do 2 zs. br_true.
  do 3 zs.
  destruct (Z.eq_dec how 2) as [W2|W2].
  - br_false. assert (E0 : err <> 0) by (destruct HC as [HC|HC]; [contradiction| exact HC]). do 2 zs. br_true.
    apply evt_done. do 3 eexists. split; [reflexivity|].
    split; [eexists; exact FR|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - br_true.
    apply evt_done. do 3 eexists. split; [reflexivity|].
    split; [eexists; exact FR|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** [out] empty, eof and no input left, GZIP with no error yet: n stored, gz_error(state, Z_BUF_ERROR, "unexpected
    end of file"). *)
Lemma grm_eof_err : forall (len buf got nxt pos eof past skip no ao : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 -> lo <= bv_unsigned sp - 80 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd 0 nxt pos eof past skip 0) -> rw_cells usegs m (A + 136) (zpub 0 no ao) ->
  eof <> 0 -> - 2^31 <= eof < 2^31 -> how = 2 ->
  0 < len < 2^31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists m',
               ms' = MS (LR (wz PC_GRD_EOFERR) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz (-5))
                            (wz GRD_MSG_EOF) a3 a4 a5 a6 a7 len buf got s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GZ_ERROR_FN) fc None m' (seg_rom usegs)
               /\ grd_framek m' sp ra s0 s1 s2 s3 s4 s5 s6 len
               /\ rw_cells usegs m' A (hd 0 nxt pos eof past skip 0)
               /\ munch [(bv_unsigned sp - 68, bv_unsigned sp - 64)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (LR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 len buf got
            s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros [j FR] LO1 SP63 GH ZP HE HEr HW HL MI.
  pose proof (munch_refl [(bv_unsigned sp - 68, bv_unsigned sp - 64)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MAIN, PC_GRD_EOFERR, GZ_ERROR_FN, GRD_MSG_EOF.
  do 2 zs. br_true. do 3 zs. br_true. do 2 zs. br_false. do 2 zs. br_true.
  do 3 zs. br_false. do 2 zs. br_false. do 5 zs.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eexists; exact FR|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** gz_error returned at the end of the input: to the exit after the arm; nothing stored. *)
Lemma grm_eoferr_ret : forall (len buf got : Z)
    (ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  evt usegs (fun ms' => ms' = MS (LR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 len buf got
                                     s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (wz PC_GRD_EXIT2) fc None m (seg_rom usegs))
    (MS (LR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 len buf got
            s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_EOFERR) fc None m (seg_rom usegs)).
Proof.
  intros until m. unfold PC_GRD_EOFERR, PC_GRD_EXIT2. zs.
  apply evt_done. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The copy loop: [out] empty, gz_fetch                                      *)
(* ------------------------------------------------------------------------- *)

(** [out] empty, not at the end ([eof = 0] or input pending), [how = LOOK] or [n < 2 size]: n stored, gz_fetch. *)
Lemma grm_to_fetch : forall (len buf got nxt pos eof past skip err ain no ao : Z)
    (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 -> lo <= bv_unsigned sp - 80 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (hd 0 nxt pos eof past skip err) -> rw_cells usegs m (A + 136) (zpub ain no ao) ->
  (eof = 0 \/ ain <> 0) -> (how = 0 \/ len < 2 * size) ->
  - 2^31 <= eof < 2^31 -> 0 <= ain < 2^31 -> - 2^31 <= how < 2^31 -> 0 <= size < 2^30 -> 0 < len < 2^31 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (LR (wz PC_GRD_MFETCH) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A)
                            a1 a2 a3 a4 a5 a6 a7 len buf got s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GZ_FETCH) fc None m' (seg_rom usegs)
               /\ grd_framek m' sp ra s0 s1 s2 s3 s4 s5 s6 len
               /\ munch [(bv_unsigned sp - 68, bv_unsigned sp - 64)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (LR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 len buf got
            s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros [j FR] LO1 SP63 GH ZP HE HW HEr HAr HWr HS HL MI.
  pose proof (munch_refl [(bv_unsigned sp - 68, bv_unsigned sp - 64)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MAIN, PC_GRD_MFETCH, GZ_FETCH. do 2 zs. br_true. do 3 zs. br_true.
  destruct (Z.eq_dec eof 0) as [E0|E0];
    [subst eof; do 2 zs; br_true
    | destruct HE as [HE|HE]; [contradiction|]; do 2 zs; br_false; do 2 zs; br_false].
  all: destruct (Z.eq_dec how 0) as [W0|W0];
    [do 2 zs; br_true
    | destruct HW as [HW|HW]; [contradiction|]; do 2 zs; br_false; do 4 zs;
      rewrite ?grd_swrap_shl1 by lia; br_false].
  all: do 2 zs.
  all: apply evt_done; do 15 eexists; split; [reflexivity|].
  all: split; [eexists; exact FR|]; split; [exact MU|]; split; [exact WM| eassumption].
Qed.

(** gz_fetch returned 0: the copy loop again (len <> 0). *)
Lemma grm_fetch_ok : forall (len buf got : Z)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  0 < len < 2^31 ->
  evt usegs (fun ms' => ms' = MS (LR (wz PC_GRD_MFETCH) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz 0)
                                     a1 a2 a3 a4 a5 a6 a7 len buf got s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (wz PC_GRD_MAIN) fc None m (seg_rom usegs))
    (MS (LR (wz PC_GRD_MFETCH) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 len buf got
            s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MFETCH) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros HL.
  unfold PC_GRD_MFETCH, PC_GRD_MAIN. zs. br_false. do 2 zs. zs. br_false. zs. br_true.
  apply evt_done. reflexivity.
Qed.

(** gz_fetch failed but left output (1.4: it is delivered first): the copy loop again. *)
Lemma grm_fetch_m1_have : forall (len buf got have nxt pos eof past skip err : Z)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m A (hd have nxt pos eof past skip err) -> 0 < have < 2^31 -> 0 < len < 2^31 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists a0', ms' = MS (LR (wz PC_GRD_MFETCH) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 a0'
                                                 a1 a2 a3 a4 a5 a6 a7 len buf got s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                             F (wz PC_GRD_MAIN) fc None m (seg_rom usegs))
    (MS (LR (wz PC_GRD_MFETCH) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 len buf got
            s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MFETCH) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH HH HL MI.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MFETCH, PC_GRD_MAIN. zs. br_true. do 4 zs.
  repeat match goal with
         | |- context [0 <? ?x] => replace (0 <? x) with true by (symmetry; apply Z.ltb_lt; lia)
         end.
  cbn [Z.b2z]. try change (1 + -1) with 0.
  zs. br_false. zs. br_true.
  apply evt_done. eexists. reflexivity.
Qed.

(** gz_fetch failed and left no output: to the exit test. *)
Lemma grm_fetch_m1_none : forall (len buf got nxt pos eof past skip err : Z)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m A (hd 0 nxt pos eof past skip err) -> 0 < len < 2^31 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists a0', ms' = MS (LR (wz PC_GRD_MFETCH) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 a0'
                                                 a1 a2 a3 a4 a5 a6 a7 len buf got s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                             F (wz PC_GRD_EXIT) fc None m (seg_rom usegs))
    (MS (LR (wz PC_GRD_MFETCH) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 len buf got
            s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MFETCH) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH HL MI.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MFETCH, PC_GRD_EXIT. zs. br_true. do 4 zs.
  try (replace (0 <? 0) with false by reflexivity). cbn [Z.b2z]. try change (0 + -1) with (-1).
  zs. br_false. zs. br_false. zs.
  apply evt_done. eexists. reflexivity.
Qed.

End Read.
