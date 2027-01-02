(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* rb14-reloc r1 (                     ): 1.3.1 -> 1.4 round-trip image addresses; source md5                                  *)
(** * ZL2W.U_run_init — G-W unit (plain 1.3.1 image): run_init(r, pl) at        , 63 instructions
      (          ,           ).  RtLoop's run setup: memset(r, 0, 320); r->pl = pl; r->efd = -1;
      deflateInit2(&r->ds, level, Z_DEFLATED, window_bits, mem_level, strategy), checked;
      r->is's zalloc / zfree / opaque / next_in / avail_in set; inflateInit2(&r->is, inf_window_bits), checked;
      r->cbuf = rt_xmalloc(65536); r->obuf = rt_xmalloc(65536) (rt_xmalloc inlined: malloc, abort on NULL).

    The compiler clears r + 8 .. r + 320 with memset (r->pl is stored right after), and passes deflateInit2_ /
    inflateInit2_ the version string at         and the stream size 112.

    Stated in SEGMENTS cut at each call outside the harness (memset        , deflateInit2_        , inflateInit2_
           , malloc        ), as U_run_end is.  The failing arms jump to abort (       ); the premises exclude them.

    rt_run: pl 0, ds 8 (z_stream, 112), is 120 (z_stream, 112), cbuf 232, obuf 240, efd 288 (int).
    z_stream: next_in 0, avail_in 8 (uInt), total_in 16, next_out 24, avail_out 32, total_out 40, msg 48, state 56,
    zalloc 64, zfree 72, opaque 80, data_type 88, adler 96, reserved 104.
    rt_settings at pl: level 0, strategy 4, format 8, window 12, window_bits 16, mem_level 20, inf_window_bits 24. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImage.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImage.rt_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition run_init_entry0 : Z := (symaddr Symbols.Plain.s_run_init).
Definition run_init_ret1 : Z := (symaddr (Symbols.Plain.s_run_init + 0x38)%Z).   (* after jal memset *)
Definition run_init_ret2 : Z := (symaddr (Symbols.Plain.s_run_init + 0x84)%Z).   (* after jal deflateInit2_ *)
Definition run_init_ret3 : Z := (symaddr (Symbols.Plain.s_run_init + 0xb4)%Z).   (* after jal inflateInit2_ *)
Definition run_init_ret4 : Z := (symaddr (Symbols.Plain.s_run_init + 0xc0)%Z).   (* after the first jal malloc *)
Definition run_init_ret5 : Z := (symaddr (Symbols.Plain.s_run_init + 0xd0)%Z).   (* after the second jal malloc *)
Definition ri_memset_entry : Z := (symaddr Symbols.Plain.s_memset).
Definition ri_deflateInit2_entry : Z := (symaddr Symbols.Plain.s_deflateInit2_).
Definition ri_inflateInit2_entry : Z := (symaddr Symbols.Plain.s_inflateInit2_).
Definition ri_malloc_entry : Z := (symaddr Symbols.Plain.s_default_malloc).
Definition ri_zalloc_fn : Z := (symaddr Symbols.Plain.s_rt_zalloc).
Definition ri_zfree_fn : Z := (symaddr Symbols.Plain.s_rt_zfree).
Definition ri_version : Z := (symaddr (Symbols.Plain.Sec.s_rodata + 0x125)%Z).

Definition zb (k : nat) : list byte := repeat (Z_to_bv 8 0) k.

(** the 48-byte frame, as run_init's prologue fills it *)
Definition ri_frame (ra s0 s1 s2 s3 s4 : word) : list cell := [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** Segment 1: entry to memset's entry, memset(r + 8, 0, 312). *)
Definition run_init_s1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R PL : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 48 ->
    0 <= R -> R + 320 <= 2 ^ 64 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz run_init_ret1) (wz (bv_unsigned sp - 48)) gp tp t0 t1 t2 (wz R) (wz PL) (wz (R + 8))
                               (wz 0) (wz 312) a3 a4 a5 a6 a7 (wz (R + 8)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz ri_memset_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp - 48) (ri_frame ra s0 s1 s2 s3 s4)
                 /\ stk psegs m' lo (bv_unsigned sp - 48)
                 /\ munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz R) (wz PL) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz run_init_entry0) fc None m (seg_rom psegs)).

(** rt_run after memset and segment 2's stores: pl, ds's zalloc / zfree, efd = -1, the rest 0 *)
Definition ri_run1 (PL : Z) : list cell :=
  [C8 (wz PL); CB 64 (zb 64); C8 (wz ri_zalloc_fn); C8 (wz ri_zfree_fn); CB 200 (zb 200); C4 (wz (-1)); CB 28 (zb 28)].

(** r->is after segment 3's stores (it was 0 from memset): next_in, avail_in, zalloc, zfree, opaque *)
Definition ri_is1 : list cell :=
  [C8 (wz 0); C4 (wz 0); CB 52 (zb 52); C8 (wz ri_zalloc_fn); C8 (wz ri_zfree_fn); C8 (wz 0); CB 24 (zb 24)].

(** Segment 2: memset returned (r + 8 .. r + 320 are 0); r->pl, r->efd, ds.zalloc, ds.zfree stored; on to
    deflateInit2_(&r->ds, level, 8, window_bits, mem_level, strategy, version, 112). *)
Definition run_init_s2_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R PL lv st fmt win wb ml iwb : Z) (j0 : list byte),
    0 <= R -> R + 320 <= 2 ^ 64 -> 0 <= PL -> PL + 28 <= 2 ^ 64 ->
    (R + 320 <= PL \/ PL + 28 <= R) ->
    rw_cells psegs m R [CB 8 j0; CB 312 (zb 312)] ->
    ro_cells psegs m PL [C4 (wz lv); C4 (wz st); C4 (wz fmt); C4 (wz win); C4 (wz wb); C4 (wz ml); C4 (wz iwb)] ->
    - 2 ^ 31 <= lv < 2 ^ 31 -> - 2 ^ 31 <= st < 2 ^ 31 -> - 2 ^ 31 <= wb < 2 ^ 31 -> - 2 ^ 31 <= ml < 2 ^ 31 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists m' : mem,
                 ms' = MS (mkR (wz run_init_ret2) sp gp tp t0 t1 t2 (wz R) (wz PL) (wz (R + 8))
                               (wz lv) (wz 8) (wz wb) (wz ml) (wz st) (wz ri_version) (wz 112)
                               (wz (R + 8)) (wz ri_zalloc_fn) (wz ri_zfree_fn) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz ri_deflateInit2_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' R (ri_run1 PL)
                 /\ munch [(R, R + 320)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz PL) a0 a1 a2 a3 a4 a5 a6 a7 (wz (R + 8)) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz run_init_ret1) fc None m (seg_rom psegs)).

(** Segment 3: deflateInit2_ returned Z_OK; r->is's fields stored; on to
    inflateInit2_(&r->is, inf_window_bits, version, 112). *)
Definition run_init_s3_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R PL iwb : Z),
    0 <= R -> R + 320 <= 2 ^ 64 -> 0 <= PL -> PL + 28 <= 2 ^ 64 ->
    (R + 232 <= PL + 24 \/ PL + 28 <= R + 120) ->
    rw_cells psegs m (R + 120) [CB 112 (zb 112)] ->
    ro_cells psegs m (PL + 24) [C4 (wz iwb)] -> - 2 ^ 31 <= iwb < 2 ^ 31 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists m' : mem,
                 ms' = MS (mkR (wz run_init_ret3) sp gp tp t0 t1 t2 (wz R) (wz PL) (wz (R + 120))
                               (wz iwb) (wz ri_version) (wz 112) a4 a5 a6 a7
                               s2 (wz ri_zalloc_fn) (wz ri_zfree_fn) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz ri_inflateInit2_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 120) ri_is1
                 /\ munch [(R + 120, R + 232)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz PL) (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 (wz ri_zalloc_fn) (wz ri_zfree_fn)
               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz run_init_ret2) fc None m (seg_rom psegs)).

(** Segment 4: inflateInit2_ returned Z_OK; on to malloc(65536).  No memory is touched. *)
Definition run_init_s4_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz run_init_ret4) sp gp tp t0 t1 t2 s0 s1 (wz 65536)
                               a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz ri_malloc_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz run_init_ret3) fc None m (seg_rom psegs)).

(** Segment 5: the first malloc returned [p], not NULL: r->cbuf = p; on to malloc(65536) again. *)
Definition run_init_s5_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 p a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (R : Z),
    0 <= R -> R + 320 <= 2 ^ 64 ->
    rw_cells psegs m (R + 232) [C8 x] ->
    bv_unsigned p <> 0 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists m' : mem,
                 ms' = MS (mkR (wz run_init_ret5) sp gp tp t0 t1 t2 (wz R) s1 (wz 65536)
                               a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz ri_malloc_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 232) [C8 p]
                 /\ munch [(R + 232, R + 240)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) s1 p a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz run_init_ret4) fc None m (seg_rom psegs)).

(** Segment 6: the second malloc returned [p], not NULL: r->obuf = p; the frame is released; return. *)
Definition run_init_s6_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 p a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x : word)
         (rax s0x s1x s2x s3x s4x : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ri_frame rax s0x s1x s2x s3x s4x) ->
    0 <= R -> R + 320 <= 2 ^ 64 ->
    rw_cells psegs m (R + 240) [C8 x] ->
    (R + 248 <= bv_unsigned sp \/ bv_unsigned sp + 48 <= R + 240) ->
    bv_unsigned p <> 0 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists m' : mem,
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 48)) gp tp t0 t1 t2 s0x s1x p
                               a1 a2 a3 a4 a5 a6 a7 s2x s3x s4x s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 240) [C8 p]
                 /\ stk psegs m' lo (bv_unsigned sp + 48)
                 /\ munch [(R + 240, R + 248)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) s1 p a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz run_init_ret5) fc None m (seg_rom psegs)).

Theorem run_init_s1_proof : run_init_s1_stmt.
Proof.
  unfold run_init_s1_stmt, run_init_entry0, run_init_ret1, ri_memset_entry, ri_frame. intros until PL.
  intros ST LO HR0 HR1 MI.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  carve_frame 48%nat ST.
  do 14 zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [exact MU|]. split; [exact WM|exact MI].
Qed.

(** lw sign-extends: an int in range reads back as itself *)
Lemma ri_sx32_small : forall x, - 2 ^ 31 <= x < 2 ^ 31 -> sx32 (wz x) = wz x.
Proof.
  intros x Hx. unfold sx32. f_equal. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ (Z.of_N 32 - 1)) with (2 ^ 31). change (2 ^ Z.of_N 32) with (2 ^ 32). change (2 ^ Z.of_N 64) with (2 ^ 64).
  change (2 ^ 32 / 2) with (2 ^ 31).
  rewrite (Z.mod_eq x (2 ^ 64)) by lia.
  replace (x - 2 ^ 64 * (x / 2 ^ 64) + 2 ^ 31) with ((x + 2 ^ 31) + (- (2 ^ 32 * (x / 2 ^ 64))) * 2 ^ 32) by ring.
  rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia.
Qed.

(** a store of a literal leaves Z_to_le_bytes behind, which the cell tactics do not read; name it as a cell *)
Ltac fix_lit_store :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?v)) _) =>
      change (Z_to_le_bytes 8 v) with (le8 (wz v)); mem_after_store
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?v)) _) =>
      change (Z_to_le_bytes 4 v) with (le4 (wz v)); mem_after_store
  end.
Ltac zsl := zstep; try fix_lit_store.

Theorem run_init_s2_proof : run_init_s2_stmt.
Proof.
  unfold run_init_s2_stmt, run_init_ret1, run_init_ret2, ri_deflateInit2_entry, ri_zalloc_fn, ri_zfree_fn, ri_version.
  intros until j0. intros HR0 HR1 HP0 HP1 DJ RUN SET Rlv Rst Rwb Rml MI.
  pose proof (munch_refl [(R, R + 320)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  do 19 zsl.
  rewrite !ri_sx32_small by lia.
  match goal with H : rw_cells _ ?mm R _ |- _ => change (rw_cells psegs mm R (ri_run1 PL)) in H end.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [exact MU|]. split; [exact WM|exact MI].
Qed.

Theorem run_init_s3_proof : run_init_s3_stmt.
Proof.
  unfold run_init_s3_stmt, run_init_ret2, run_init_ret3, ri_inflateInit2_entry, ri_zalloc_fn, ri_zfree_fn, ri_version.
  intros until iwb. intros HR0 HR1 HP0 HP1 DJ IS SET Riwb MI.
  pose proof (munch_refl [(R + 120, R + 232)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 11 zsl.
  rewrite !ri_sx32_small by lia.
  match goal with H : rw_cells _ ?mm (R + 120) _ |- _ => change (rw_cells psegs mm (R + 120) ri_is1) in H end.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [exact MU|]. split; [exact WM|exact MI].
Qed.

Theorem run_init_s4_proof : run_init_s4_stmt.
Proof.
  unfold run_init_s4_stmt, run_init_ret3, run_init_ret4, ri_malloc_entry. intros until m.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep.
  apply evt_done. reflexivity.
Qed.

Theorem run_init_s5_proof : run_init_s5_stmt.
Proof.
  unfold run_init_s5_stmt, run_init_ret4, run_init_ret5, ri_malloc_entry. intros until R.
  intros HR0 HR1 CB HP MI.
  pose proof (munch_refl [(R + 232, R + 240)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [exact MU|]. split; [exact WM|exact MI].
Qed.

Theorem run_init_s6_proof : run_init_s6_stmt.
Proof.
  unfold run_init_s6_stmt, run_init_ret5, ri_frame. intros until R.
  intros ST LO FR HR0 HR1 CB DJ HP MI.
  pose proof (munch_refl [(R + 240, R + 248)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep.
  do 8 zstep.
  release_frame FR ST (bv_unsigned sp + 48).
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [exact ST|]. split; [exact MU|]. split; [exact WM|exact MI].
Qed.
