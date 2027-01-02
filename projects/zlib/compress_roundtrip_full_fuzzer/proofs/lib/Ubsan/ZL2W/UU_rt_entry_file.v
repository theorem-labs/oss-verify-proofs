(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* ZL2W/UU_rt_entry_file.v: LLVMFuzzerTestOneInput.file's statements for zlib-compress_roundtrip_full_fuzzer-repro-ubsan, written by a STATEMENT unit from the frozen plain file U_rt_entry_file.v (md5                                 ).
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
   Every segment Theorem is proved below; the owner reviews and freezes the file.
           (          ,              group A): WRITTEN ANEW for the v6 harness (the release build; image
   Tgt_compress_roundtrip_full_fuzzer_ubsan).  The v6 file pass is the plain twin's (U_rt_entry_file, v6): the
   names "sys" / "proc" go on only when getcwd(buf, 2) fails with ERANGE; open (O_RDONLY | O_NOFOLLOW |
   O_NONBLOCK) and fstat must answer a regular file, twice.  The segments follow the plain twin's v6 cut and names
   (lffu_ + the plain suffix); the UBSan code adds: rt_xmalloc for malloc (no NULL arm), the path copy's
   pointer-wrap check, errno's pointer checks (non-NULL, 4-aligned), and the loop's checks (nd <> 0, index < 9,
   pointer wrap), each excluded by a premise; the loop's registers are the UBSan ones (s6 = k, s3 = total,
   s7 = 9, s8 = &d[k % nd], s4 = &d[0], s5 = ~s4).  Every program point is written as symbol + offset of the v6
   UBSan build (ZL2W/RtSymsU; [symaddr] elaborates to the number). *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Core.ZL2W.U_rt_u16 Core.ZL2W.U_rt_u16c Core.ZL2W.U_rt_piece Core.ZL2W.U_run_init Core.ZL2W.U_inflate_call
  Core.ZL2W.U_cells_conv Core.ZL2W.U_deflate_step Core.ZL2W.U_rt_entry_plan Core.ZL2W.U_rt_entry_file
  Core.ZL2W.UU_rt_cur Ubsan.ZL2W.UU_rt_alloc Core.ZL2W.UU_run_init Core.ZL2W.UU_inflate_call
  Ubsan.ZL2W.UU_deflate_step Ubsan.ZL2W.UU_stream_done Ubsan.ZL2W.UU_run_end.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtSymsU.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageU.rtu_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation symaddr x := ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).

(** the callees *)
Definition lffu_memchr : Z := symaddr (RtSymsU.s_memchr + 0x0).
Definition lffu_bcmp : Z := symaddr (RtSymsU.s_bcmp + 0x0).
Definition lffu_getcwd : Z := symaddr (RtSymsU.s_getcwd + 0x0).
Definition lffu_errno : Z := symaddr (RtSymsU.s___errno_location + 0x0).
Definition lffu_memcpy : Z := symaddr (RtSymsU.s_memcpy + 0x0).
Definition lffu_open : Z := symaddr (RtSymsU.s_open + 0x0).
Definition lffu_fstat : Z := symaddr (RtSymsU.s_fstat + 0x0).
Definition lffu_free : Z := symaddr (RtSymsU.s_free + 0x0).
Definition lffu_close : Z := symaddr (RtSymsU.s_close + 0x0).
Definition lffu_read : Z := symaddr (RtSymsU.s_read + 0x0).

(** the static string "sys" the harness compares a three-byte name with (in .rodata) *)
Definition lffu_sys : Z := symaddr (RtSymsU.sec_rodata + 0x4d).
(** O_RDONLY | O_NOFOLLOW | O_NONBLOCK, the harness's open flags *)
Definition lffu_oflags : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x324)%Z).

(** the return addresses: LLVMFuzzerTestOneInput + offset after each call *)
Definition lffu_ret_mc1 : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x1d0).  (* after the first jal memchr *)
Definition lffu_ret_mc2 : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x1e4).  (* after the second jal memchr *)
Definition lffu_ret_bc : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x460).   (* after jal bcmp (the "sys" compare) *)
Definition lffu_ret_gc : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x5c0).   (* after jal getcwd *)
Definition lffu_ret_er : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x5c8).   (* after jal __errno_location *)
Definition lffu_ret_mp : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x46c).   (* after jal rt_xmalloc (the path) *)
Definition lffu_ret_cp : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x47c).   (* after jal memcpy *)
Definition lffu_ret_o1 : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x49c).   (* after the first jal open *)
Definition lffu_ret_s1 : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x4ac).   (* after the first jal fstat *)
Definition lffu_ret_o2 : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x4d4).   (* after the second jal open *)
Definition lffu_ret_fp : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x4e0).   (* after jal free (the path), both opens done *)
Definition lffu_ret_s2 : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x4f0).   (* after the second jal fstat *)
Definition lffu_ret_cx : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x5a8).   (* after jal close (the first descriptor, before the path's free) *)
Definition lffu_ret_fpx : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x5b0).  (* after jal free (the path), an early exit *)
Definition lffu_ret_ri : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x514).   (* after jal run_init *)
Definition lffu_ret_mb : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x51c).   (* after jal rt_xmalloc (buf) *)
Definition lffu_ret_me : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x52c).   (* after jal rt_xmalloc (ebuf) *)
Definition lffu_ret_rd : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x570).   (* after the loop's jal read *)
Definition lffu_ret_ds : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x594).   (* after the loop's jal deflate_step *)
Definition lffu_ret_dsf : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x600).  (* after the closing jal deflate_step *)
Definition lffu_ret_sd : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x644).   (* after jal stream_done *)
Definition lffu_ret_rd2 : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x660).  (* after the EOF check's jal read *)
Definition lffu_ret_re : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x610).   (* after jal run_end *)
Definition lffu_ret_fb : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x618).   (* after jal free (buf) *)
Definition lffu_ret_fe : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x620).   (* after jal free (ebuf) *)
Definition lffu_ret_c0 : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x628).   (* after jal close (the first descriptor) *)
Definition lffu_ret_cl : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x630).   (* after jal close (the second descriptor, or the first one alone) *)

(** The saved registers of the entry's frame (1008 bytes: sp+0 .. sp+911 locals, then s10 .. s0, ra), in address
    order; the plain image saves s0 .. s8 only. *)
Definition lfu_saved (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : word) : list cell :=
  [C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** The frame as an early-return segment takes it: its 912 bytes, then the saved registers. *)
Notation lffu_frame rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x jk :=
  ([CB 912 jk] ++ lfu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) (only parsing).

(** UBSan's loop registers: s4 = &plan.d[0] = sp + 56 and s5 = its complement (the pointer-wrap checks compare
    against it), set by the plan code before the first memchr. *)
Definition lfu_s5 (sp : word) : Z := 2 ^ 64 - 1 - (bv_unsigned sp + 56).

(** Helper (this file only): xor with 2^64-1 is complement within 64 bits (used by UBSan's bltu checks). *)
Lemma lfu_lxor_ones : forall s, 0 <= s < 2^64 -> Z.lxor s 18446744073709551615 = 18446744073709551615 - s.
Proof.
  intros s Hs. change 18446744073709551615 with (Z.ones 64).
  assert (H : Z.land s (Z.lxor s (Z.ones 64)) = 0).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.lxor_spec, Z.bits_0.
    destruct (Z.ltb_spec i 64) as [L|L].
    - rewrite Z.ones_spec_low by lia. destruct (Z.testbit s i); reflexivity.
    - rewrite Z.ones_spec_high by lia. replace (Z.testbit s i) with false; [reflexivity|].
      symmetry. apply Z.bits_above_log2; [lia|]. destruct (Z.eq_dec s 0) as [->|NZ]; [cbn; lia|].
      apply Z.log2_lt_pow2; [lia|]. eapply Z.lt_le_trans; [exact (proj2 Hs)| apply Z.pow_le_mono_r; lia]. }
  pose proof (Z.add_nocarry_lxor s (Z.lxor s (Z.ones 64)) H) as E.
  rewrite <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l in E. rewrite Z.ones_equiv in E |- *. change (2^64) with 18446744073709551616 in *. lia.
Qed.

(** ** The name checks *)

(** Segment F1r: the first memchr found a '/' in the name: LLVMFuzzerTestOneInput returns 0. *)
Definition lffu_f1r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x : word) (jk : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo M : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (lffu_frame rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x jk) ->
    0 < M < 2 ^ 64 ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 1008)) gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 1008))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz M) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffu_ret_mc1) fc None m (seg_rom psegs)).

Theorem lffu_f1r_proof : lffu_f1r_stmt.
Proof.
  unfold lffu_f1r_stmt, lffu_ret_mc1, lfu_saved. intros until M.
  intros ST LO FR RM MI. cbn [app] in FR.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 15 zstep.
  release_frame FR ST (bv_unsigned sp + 1008).
  apply evt_done. split; [reflexivity | exact ST].
Qed.

(** Segment F1c: no '/' in the name: on to memchr(name, 0, len). *)
Definition lffu_f1c_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffu_ret_mc2) sp gp tp t0 t1 t2 (wz N) (wz P) (wz P) (wz 0) (wz N) a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffu_memchr) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) (wz P) (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffu_ret_mc1) fc None m (seg_rom psegs)).

Theorem lffu_f1c_proof : lffu_f1c_stmt.
Proof.
  unfold lffu_f1c_stmt, lffu_ret_mc1, lffu_ret_mc2, lffu_memchr. intros until P.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F2r: the second memchr found a NUL in the name: LLVMFuzzerTestOneInput returns 0. *)
Definition lffu_f2r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x : word) (jk : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo M : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (lffu_frame rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x jk) ->
    0 < M < 2 ^ 64 ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 1008)) gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 1008))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz M) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffu_ret_mc2) fc None m (seg_rom psegs)).

Theorem lffu_f2r_proof : lffu_f2r_stmt.
Proof.
  unfold lffu_f2r_stmt, lffu_ret_mc2, lfu_saved. intros until M.
  intros ST LO FR RM MI. cbn [app] in FR.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 15 zstep.
  release_frame FR ST (bv_unsigned sp + 1008).
  apply evt_done. split; [reflexivity | exact ST].
Qed.

(** Segment F2s: no NUL, and the name has three bytes: on to bcmp(name, "sys", 3). *)
Definition lffu_f2s_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (P : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffu_ret_bc) sp gp tp t0 t1 t2 (wz 3) (wz P) (wz P) (wz lffu_sys) (wz 3) a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffu_bcmp) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz 3) (wz P) (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffu_ret_mc2) fc None m (seg_rom psegs)).

Theorem lffu_f2s_proof : lffu_f2s_stmt.
Proof.
  unfold lffu_f2s_stmt, lffu_ret_mc2, lffu_ret_bc, lffu_bcmp, lffu_sys. intros until P.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [|exfalso; lia].
  do 5 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F2m: no NUL, and the name has neither three nor four bytes: on to rt_xmalloc(len + 1) for a
    NUL-terminated copy. *)
Definition lffu_f2m_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P : Z),
    0 <= N < 2 ^ 63 -> N <> 3 -> N <> 4 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffu_ret_mp) sp gp tp t0 t1 t2 (wz N) (wz P) (wz (N + 1)) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_xmalloc_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) (wz P) (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffu_ret_mc2) fc None m (seg_rom psegs)).

Theorem lffu_f2m_proof : lffu_f2m_stmt.
Proof.
  unfold lffu_f2m_stmt, lffu_ret_mc2, lffu_ret_mp, rtu_xmalloc_entry. intros until P. intros RN N3 N4.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. zstep. if_cases KC; zify_cond KC; [|exfalso; lia].
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F2g: no NUL, and the name is the four bytes "proc": on to getcwd(buf, 2), buf = sp + 592.  (The
    four-byte compare is the plain twin's, the same instructions: U_rt_entry_file.lff_proc_word.) *)
Definition lffu_f2g_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (P : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    ro_cells psegs m P [C1 (Z_to_bv 8 112); C1 (Z_to_bv 8 114); C1 (Z_to_bv 8 111); C1 (Z_to_bv 8 99)] ->
    0 <= P -> P + 4 <= 2 ^ 64 ->
    evt psegs (fun ms' => exists (a2' a3' : word),
                 ms' = MS (mkR (wz lffu_ret_gc) sp gp tp t0 t1 t2 (wz 4) (wz P) (wz (bv_unsigned sp + 592)) (wz 2)
                               a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffu_getcwd) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz 4) (wz P) (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffu_ret_mc2) fc None m (seg_rom psegs)).

Theorem lffu_f2g_proof : lffu_f2g_stmt.
Proof.
  unfold lffu_f2g_stmt, lffu_ret_mc2, lffu_ret_gc, lffu_getcwd. intros until P. intros SP0 SP1 CN RP RP4.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
  do 12 zstep.
  zstep. if_cases KD; zify_cond KD; [exfalso; vm_compute in KD; lia|].
  do 4 zstep.
  apply evt_done. do 2 eexists. reflexivity.
Qed.

(** Segment F2pm: no NUL, the name has four bytes and they are not "proc": on to rt_xmalloc(len + 1). *)
Definition lffu_f2pm_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (b0 b1 b2 b3 : byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (P : Z),
    ro_cells psegs m P [C1 b0; C1 b1; C1 b2; C1 b3] ->
    0 <= P -> P + 4 <= 2 ^ 64 ->
    lff_proc4 (bv_unsigned b0) (bv_unsigned b1) (bv_unsigned b2) (bv_unsigned b3) = false ->
    evt psegs (fun ms' => exists (a1' a2' a3' : word),
                 ms' = MS (mkR (wz lffu_ret_mp) sp gp tp t0 t1 t2 (wz 4) (wz P) (wz 5) a1' a2' a3' a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_xmalloc_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz 4) (wz P) (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffu_ret_mc2) fc None m (seg_rom psegs)).

Theorem lffu_f2pm_proof : lffu_f2pm_stmt.
Proof.
  unfold lffu_f2pm_stmt, lffu_ret_mc2, lffu_ret_mp, rtu_xmalloc_entry. intros until P. intros CN RP RP4 NP.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
  do 12 zstep.
  zstep. if_cases KD.
  2: { exfalso. apply negb_false_iff in KD. apply lff_proc_word in KD. rewrite KD in NP. discriminate NP. }
  do 2 zstep.
  apply evt_done. do 3 eexists. reflexivity.
Qed.

(** Segment F3g: bcmp answered 0 (the name is "sys"): on to getcwd(buf, 2), buf = sp + 592. *)
Definition lffu_f3g_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffu_ret_gc) sp gp tp t0 t1 t2 s0 s1 (wz (bv_unsigned sp + 592)) (wz 2)
                               a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffu_getcwd) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffu_ret_bc) fc None m (seg_rom psegs)).

Theorem lffu_f3g_proof : lffu_f3g_stmt.
Proof.
  unfold lffu_f3g_stmt, lffu_ret_bc, lffu_ret_gc, lffu_getcwd. intros until m. intros SP0 SP1.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F3m: bcmp answered non-zero (the name is not "sys"): on to rt_xmalloc(len + 1). *)
Definition lffu_f3m_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N R : Z),
    0 <= N < 2 ^ 63 -> R <> 0 -> - 2 ^ 31 <= R < 2 ^ 31 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffu_ret_mp) sp gp tp t0 t1 t2 (wz N) s1 (wz (N + 1)) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_xmalloc_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) s1 (wz R) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffu_ret_bc) fc None m (seg_rom psegs)).

Theorem lffu_f3m_proof : lffu_f3m_stmt.
Proof.
  unfold lffu_f3m_stmt, lffu_ret_bc, lffu_ret_mp, rtu_xmalloc_entry. intros until R. intros RN RR RR2.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F4r: getcwd answered a buffer (not NULL: the working directory is the root): LLVMFuzzerTestOneInput
    returns 0. *)
Definition lffu_f4r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x : word) (jk : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo G : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (lffu_frame rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x jk) ->
    0 < G < 2 ^ 64 ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 1008)) gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 1008))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz G) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffu_ret_gc) fc None m (seg_rom psegs)).

Theorem lffu_f4r_proof : lffu_f4r_stmt.
Proof.
  unfold lffu_f4r_stmt, lffu_ret_gc, lfu_saved. intros until G.
  intros ST LO FR RG MI. cbn [app] in FR.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 15 zstep.
  release_frame FR ST (bv_unsigned sp + 1008).
  apply evt_done. split; [reflexivity | exact ST].
Qed.

(** Segment F4e: getcwd answered NULL: on to __errno_location(). *)
Definition lffu_f4e_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffu_ret_er) sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffu_errno) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffu_ret_gc) fc None m (seg_rom psegs)).

Theorem lffu_f4e_proof : lffu_f4e_stmt.
Proof.
  unfold lffu_f4e_stmt, lffu_ret_gc, lffu_ret_er, lffu_errno. intros until m.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F5r: errno (the int at the address A __errno_location answered) is not ERANGE: LLVMFuzzerTestOneInput
    returns 0.  UBSan's checks on the pointer (not NULL, 4-aligned) are the premises 0 < A and A mod 4 = 0. *)
Definition lffu_f5r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x : word) (jk : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo A E : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (lffu_frame rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x jk) ->
    ro_cells psegs m A [C4 (wz E)] -> 0 < A -> A + 4 <= 2 ^ 64 -> A mod 4 = 0 ->
    0 <= E < 2 ^ 31 -> E <> lff_erange ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists a1' : word,
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 1008)) gp tp t0 t1 t2 s0x s1x (wz 0) a1' a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 1008))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffu_ret_er) fc None m (seg_rom psegs)).

(** the 4-alignment check: A & 3 = 0 *)
Lemma lffu_land3 : forall A, 0 <= A -> A mod 4 = 0 -> Z.land A 3 = 0.
Proof.
  intros A HA HM. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. change (2 ^ 2) with 4. exact HM.
Qed.

Theorem lffu_f5r_proof : lffu_f5r_stmt.
Proof.
  unfold lffu_f5r_stmt, lffu_ret_er, lff_erange, lfu_saved. intros until E.
  intros ST LO FR CE RA RA4 RAL RE NE MI. cbn [app] in FR.
  pose proof (lffu_land3 A ltac:(lia) RAL) as L3.
  zstep. if_cases KZ; zify_cond KZ; [exfalso; lia|].
  zstep. zstep. if_cases KL; zify_cond KL; rewrite ?unsigned_lit in KL by lia; rewrite ?L3 in KL;
    [exfalso; first [lia | apply KL; reflexivity | discriminate KL] |].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 15 zstep.
  release_frame FR ST (bv_unsigned sp + 1008).
  apply evt_done. eexists. split; [reflexivity | exact ST].
Qed.

(** Segment F5m: errno is ERANGE (the working directory is longer than "/"): on to rt_xmalloc(len + 1).  UBSan's
    pointer checks as in F5r. *)
Definition lffu_f5m_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N A : Z),
    ro_cells psegs m A [C4 (wz lff_erange)] -> 0 < A -> A + 4 <= 2 ^ 64 -> A mod 4 = 0 -> 0 <= N < 2 ^ 63 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffu_ret_mp) sp gp tp t0 t1 t2 (wz N) s1 (wz (N + 1)) (wz lff_erange) a2 a3 a4 a5
                               a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_xmalloc_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffu_ret_er) fc None m (seg_rom psegs)).

Theorem lffu_f5m_proof : lffu_f5m_stmt.
Proof.
  unfold lffu_f5m_stmt, lffu_ret_er, lffu_ret_mp, rtu_xmalloc_entry, lff_erange. intros until A. intros CE RA RA4 RAL RN.
  pose proof (lffu_land3 A ltac:(lia) RAL) as L3.
  zstep. if_cases KZ; zify_cond KZ; [exfalso; lia|].
  zstep. zstep. if_cases KL; zify_cond KL; rewrite ?unsigned_lit in KL by lia; rewrite ?L3 in KL;
    [exfalso; first [lia | apply KL; reflexivity | discriminate KL] |].
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** ** The path copy, the two opens and their fstat checks *)

(** Segment F6: rt_xmalloc returned the path copy [C] (not NULL): s2 = C; on to memcpy(C, name, len). *)
Definition lffu_f6_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P C : Z),
    0 < C < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffu_ret_cp) sp gp tp t0 t1 t2 (wz N) (wz P) (wz C) (wz P) (wz N) a3 a4 a5 a6 a7
                               (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffu_memcpy) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) (wz P) (wz C) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffu_ret_mp) fc None m (seg_rom psegs)).

Theorem lffu_f6_proof : lffu_f6_stmt.
Proof.
  unfold lffu_f6_stmt, lffu_ret_mp, lffu_ret_cp, lffu_memcpy. intros until C. intros RC.
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F7: memcpy returned: the copy is NUL-terminated (C[len] = 0); on to open(C, O_RDONLY | O_NOFOLLOW |
    O_NONBLOCK) for the data.  UBSan's pointer-wrap check (C + len must not wrap) is the premise E < 2 ^ 64. *)
Definition lffu_f7_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (xb : byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P C E : Z),
    0 < C -> E = C + N -> E < 2 ^ 64 -> 0 <= N ->
    rw_cells psegs m E [C1 xb] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lffu_ret_o1) sp gp tp t0 t1 t2 (wz E) (wz P) (wz C) (wz lffu_oflags) a2 a3 a4 a5 a6 a7
                               (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffu_open) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' E [C1 (Z_to_bv 8 0)]
                 /\ munch [(E, E + 1)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) (wz P) a0 a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffu_ret_cp) fc None m (seg_rom psegs)).

Theorem lffu_f7_proof : lffu_f7_stmt.
Proof.
  unfold lffu_f7_stmt, lffu_ret_cp, lffu_ret_o1, lffu_open, lffu_oflags. intros until E.
  intros RC EQ RE RN CB MI.
  pose proof (munch_refl [(E, E + 1)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. if_cases KA; try rewrite lfu_lxor_ones in KA by lia; zify_cond KA; [exfalso; lia|].
  zstep. rewrite <- EQ. zstep.
  change (le1 (wz 0)) with [Z_to_bv 8 0]. mem_after_store.
  do 4 zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment F8f: the first open failed (fd < 0): on to free(the path copy). *)
Definition lffu_f8f_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (C FD0 : Z),
    - 2 ^ 31 <= FD0 < 0 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffu_ret_fpx) sp gp tp t0 t1 t2 s0 s1 (wz C) a1 a2 a3 a4 a5 a6 a7
                               (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffu_free) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz FD0) a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffu_ret_o1) fc None m (seg_rom psegs)).

Theorem lffu_f8f_proof : lffu_f8f_stmt.
Proof.
  unfold lffu_f8f_stmt, lffu_ret_o1, lffu_ret_fpx, lffu_free. intros until FD0. intros RF.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F8c: the first open gave the data's descriptor FD0 >= 0: s0 = FD0; on to fstat(FD0, &st),
    &st = sp + 456. *)
Definition lffu_f8c_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (C FD0 : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 -> 0 <= FD0 < 2 ^ 31 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffu_ret_s1) sp gp tp t0 t1 t2 (wz FD0) s1 (wz FD0) (wz (bv_unsigned sp + 456))
                               a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffu_fstat) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz FD0) a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffu_ret_o1) fc None m (seg_rom psegs)).

Theorem lffu_f8c_proof : lffu_f8c_stmt.
Proof.
  unfold lffu_f8c_stmt, lffu_ret_o1, lffu_ret_s1, lffu_fstat. intros until FD0. intros SP0 SP1 RF.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F9e: the first fstat failed (non-zero): on to close(FD0). *)
Definition lffu_f9e_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD0 R : Z),
    R <> 0 -> - 2 ^ 31 <= R < 2 ^ 31 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffu_ret_cx) sp gp tp t0 t1 t2 (wz FD0) s1 (wz FD0) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffu_close) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz FD0) s1 (wz R) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffu_ret_s1) fc None m (seg_rom psegs)).

Theorem lffu_f9e_proof : lffu_f9e_stmt.
Proof.
  unfold lffu_f9e_stmt, lffu_ret_s1, lffu_ret_cx, lffu_close. intros until R. intros RR RR2.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F9n: the first fstat answered 0, and st_mode (sp + 472) is not a regular file: on to close(FD0). *)
Definition lffu_f9n_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD0 MODE : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp + 472) [C4 (wz MODE)] -> 0 <= MODE < 2 ^ 32 -> lff_isreg MODE = false ->
    evt psegs (fun ms' => exists a1' : word,
                 ms' = MS (mkR (wz lffu_ret_cx) sp gp tp t0 t1 t2 (wz FD0) s1 (wz FD0) a1' a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffu_close) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz FD0) s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffu_ret_s1) fc None m (seg_rom psegs)).

Theorem lffu_f9n_proof : lffu_f9n_stmt.
Proof.
  unfold lffu_f9n_stmt, lffu_ret_s1, lffu_ret_cx, lffu_close, lff_isreg. intros until MODE. intros SP0 SP1 CM RM NR.
  apply Z.eqb_neq in NR.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 5 zstep. if_cases KB; zify_cond KB; rewrite (lff_zx32 MODE RM) in KB; [|exfalso; lia].
  do 2 zstep.
  apply evt_done. eexists. reflexivity.
Qed.

(** Segment F9o: the first fstat answered a regular file: on to open(C, O_RDONLY | O_NOFOLLOW | O_NONBLOCK) again
    for the expected bytes. *)
Definition lffu_f9o_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (C FD0 MODE : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp + 472) [C4 (wz MODE)] -> 0 <= MODE < 2 ^ 32 -> lff_isreg MODE = true ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffu_ret_o2) sp gp tp t0 t1 t2 (wz FD0) s1 (wz C) (wz lffu_oflags) a2 a3 a4 a5 a6 a7
                               (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffu_open) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz FD0) s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffu_ret_s1) fc None m (seg_rom psegs)).

Theorem lffu_f9o_proof : lffu_f9o_stmt.
Proof.
  unfold lffu_f9o_stmt, lffu_ret_s1, lffu_ret_o2, lffu_open, lffu_oflags, lff_isreg. intros until MODE.
  intros SP0 SP1 CM RM IR. apply Z.eqb_eq in IR.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 5 zstep. if_cases KB; zify_cond KB; rewrite (lff_zx32 MODE RM) in KB; [exfalso; lia|].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F10: close(FD0) returned (an fstat check failed): on to free(the path copy). *)
Definition lffu_f10_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (C : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffu_ret_fpx) sp gp tp t0 t1 t2 s0 s1 (wz C) a1 a2 a3 a4 a5 a6 a7
                               (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffu_free) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffu_ret_cx) fc None m (seg_rom psegs)).

Theorem lffu_f10_proof : lffu_f10_stmt.
Proof.
  unfold lffu_f10_stmt, lffu_ret_cx, lffu_ret_fpx, lffu_free. intros until C.
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F10r / F26: a free (the path copy, an early exit) or a close (the cleanup's last, or after the second
    open failed) returned: LLVMFuzzerTestOneInput returns 0.  Two return sites, one statement each. *)
Definition lffu_f10r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x : word) (jk : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (lffu_frame rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x jk) ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 1008)) gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 1008))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffu_ret_fpx) fc None m (seg_rom psegs)).

Theorem lffu_f10r_proof : lffu_f10r_stmt.
Proof.
  unfold lffu_f10r_stmt, lffu_ret_fpx, lfu_saved. intros until lo.
  intros ST LO FR MI. cbn [app] in FR.
  do 16 zstep.
  release_frame FR ST (bv_unsigned sp + 1008).
  apply evt_done. split; [reflexivity | exact ST].
Qed.

Definition lffu_f26_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x : word) (jk : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (lffu_frame rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x jk) ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 1008)) gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 1008))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffu_ret_cl) fc None m (seg_rom psegs)).

Theorem lffu_f26_proof : lffu_f26_stmt.
Proof.
  unfold lffu_f26_stmt, lffu_ret_cl, lfu_saved. intros until lo.
  intros ST LO FR MI. cbn [app] in FR.
  do 16 zstep.
  release_frame FR ST (bv_unsigned sp + 1008).
  apply evt_done. split; [reflexivity | exact ST].
Qed.

(** Segment F11: the second open returned FD1: s1 = FD1; on to free(the path copy). *)
Definition lffu_f11_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (C FD1 : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffu_ret_fp) sp gp tp t0 t1 t2 s0 (wz FD1) (wz C) a1 a2 a3 a4 a5 a6 a7
                               (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffu_free) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz FD1) a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffu_ret_o2) fc None m (seg_rom psegs)).

Theorem lffu_f11_proof : lffu_f11_stmt.
Proof.
  unfold lffu_f11_stmt, lffu_ret_o2, lffu_ret_fp, lffu_free. intros until FD1.
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F12x: the path copy is freed and the second open had failed (FD1 < 0): on to close(FD0). *)
Definition lffu_f12x_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD0 FD1 : Z),
    - 2 ^ 31 <= FD1 < 0 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffu_ret_cl) sp gp tp t0 t1 t2 (wz FD0) (wz FD1) (wz FD0) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffu_close) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz FD0) (wz FD1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffu_ret_fp) fc None m (seg_rom psegs)).

Theorem lffu_f12x_proof : lffu_f12x_stmt.
Proof.
  unfold lffu_f12x_stmt, lffu_ret_fp, lffu_ret_cl, lffu_close. intros until FD1. intros RF.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F12f: the path copy is freed and both descriptors are open: on to fstat(FD1, &st). *)
Definition lffu_f12f_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD0 FD1 : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 -> 0 <= FD1 < 2 ^ 31 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffu_ret_s2) sp gp tp t0 t1 t2 (wz FD0) (wz FD1) (wz FD1) (wz (bv_unsigned sp + 456))
                               a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffu_fstat) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz FD0) (wz FD1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffu_ret_fp) fc None m (seg_rom psegs)).

Theorem lffu_f12f_proof : lffu_f12f_stmt.
Proof.
  unfold lffu_f12f_stmt, lffu_ret_fp, lffu_ret_s2, lffu_fstat. intros until FD1. intros SP0 SP1 RF.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F13e: the second fstat failed (non-zero): on to close(FD0), then close(FD1) (F25). *)
Definition lffu_f13e_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD0 R : Z),
    R <> 0 -> - 2 ^ 31 <= R < 2 ^ 31 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffu_ret_c0) sp gp tp t0 t1 t2 (wz FD0) s1 (wz FD0) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffu_close) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz FD0) s1 (wz R) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffu_ret_s2) fc None m (seg_rom psegs)).

Theorem lffu_f13e_proof : lffu_f13e_stmt.
Proof.
  unfold lffu_f13e_stmt, lffu_ret_s2, lffu_ret_c0, lffu_close. intros until R. intros RR RR2.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F13n: the second fstat answered 0 and st_mode is not a regular file: on to close(FD0). *)
Definition lffu_f13n_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD0 MODE : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp + 472) [C4 (wz MODE)] -> 0 <= MODE < 2 ^ 32 -> lff_isreg MODE = false ->
    evt psegs (fun ms' => exists a1' : word,
                 ms' = MS (mkR (wz lffu_ret_c0) sp gp tp t0 t1 t2 (wz FD0) s1 (wz FD0) a1' a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffu_close) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz FD0) s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffu_ret_s2) fc None m (seg_rom psegs)).

Theorem lffu_f13n_proof : lffu_f13n_stmt.
Proof.
  unfold lffu_f13n_stmt, lffu_ret_s2, lffu_ret_c0, lffu_close, lff_isreg. intros until MODE. intros SP0 SP1 CM RM NR.
  apply Z.eqb_neq in NR.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 5 zstep. if_cases KB; zify_cond KB; rewrite (lff_zx32 MODE RM) in KB; [|exfalso; lia].
  do 2 zstep.
  apply evt_done. eexists. reflexivity.
Qed.

(** Segment F13r: the second fstat answered a regular file: on to run_init(&r, &plan), &r = sp + 592,
    &plan = sp + 8. *)
Definition lffu_f13r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD0 MODE : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp + 472) [C4 (wz MODE)] -> 0 <= MODE < 2 ^ 32 -> lff_isreg MODE = true ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffu_ret_ri) sp gp tp t0 t1 t2 (wz FD0) s1 (wz (bv_unsigned sp + 592))
                               (wz (bv_unsigned sp + 8)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_run_init_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz FD0) s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffu_ret_s2) fc None m (seg_rom psegs)).

Theorem lffu_f13r_proof : lffu_f13r_stmt.
Proof.
  unfold lffu_f13r_stmt, lffu_ret_s2, lffu_ret_ri, rtu_run_init_entry, lff_isreg. intros until MODE.
  intros SP0 SP1 CM RM IR. apply Z.eqb_eq in IR.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 5 zstep. if_cases KB; zify_cond KB; rewrite (lff_zx32 MODE RM) in KB; [exfalso; lia|].
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** ** The run (UBSan registers: s6 = k, s3 = total, s7 = 9, s8 = &d[k % nd], s4 = &d[0] = sp + 56, s5 = ~s4) *)

(** Segment F14: run_init returned: on to rt_xmalloc(65536) for the read buffer. *)
Definition lffu_f14_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    evt psegs (fun ms' => ms' = MS (mkR (wz lffu_ret_mb) sp gp tp t0 t1 t2 s0 s1 (wz 65536) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_xmalloc_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffu_ret_ri) fc None m (seg_rom psegs)).

Theorem lffu_f14_proof : lffu_f14_stmt.
Proof.
  unfold lffu_f14_stmt, lffu_ret_ri, lffu_ret_mb, rtu_xmalloc_entry. intros until m.
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F15: rt_xmalloc returned the read buffer BUF: s2 = BUF, r.efd = FD1 (stored at sp + 880); on to
    rt_xmalloc(65536) for the expected-bytes buffer. *)
Definition lffu_f15_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (xe : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD1 BUF : Z),
    0 <= bv_unsigned sp ->
    bv_unsigned sp + 1008 <= 2 ^ 64 ->
    rw_cells psegs m (bv_unsigned sp + 880) [C4 xe] ->
    0 <= FD1 < 2 ^ 31 ->
    0 < BUF < 2 ^ 64 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lffu_ret_me) sp gp tp t0 t1 t2 s0 (wz FD1) (wz 65536) a1 a2 a3 a4 a5 a6 a7 (wz BUF) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_xmalloc_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp + 880) [C4 (wz FD1)]
                 /\ munch [(bv_unsigned sp + 880, bv_unsigned sp + 884)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz FD1) (wz BUF) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffu_ret_mb) fc None m (seg_rom psegs)).

Theorem lffu_f15_proof : lffu_f15_stmt.
Proof.
  unfold lffu_f15_stmt, lffu_ret_mb, lffu_ret_me, rtu_xmalloc_entry. intros until BUF.
  intros SP0 SP1 CE RF RB MI.
  pose proof (munch_refl [(bv_unsigned sp + 880, bv_unsigned sp + 884)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 4 zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment F16: rt_xmalloc returned the expected-bytes buffer EBUF: r.ebuf = EBUF (at sp + 888), k = 0,
    total = 0, s8 = &plan.d[0]; the loop's first read: on to read(FD0, BUF, d[0].in).  UBSan's checks (nd = 0,
    index >= 9, pointer wrap) are excluded by the premises. *)
Definition lffu_f16_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (xe : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD0 FD1 BUF EBUF ND DIN : Z),
    0 <= bv_unsigned sp ->
    bv_unsigned sp + 1008 <= 2 ^ 64 ->
    rw_cells psegs m (bv_unsigned sp + 888) [C8 xe] ->
    ro_cells psegs m (bv_unsigned sp + 44) [C4 (wz ND)] ->
    ro_cells psegs m (bv_unsigned sp + 56) [C8 (wz DIN)] ->
    1 <= ND <= 8 ->
    0 < EBUF < 2 ^ 64 ->
    0 <= DIN < 2 ^ 64 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lffu_ret_rd) sp gp tp t0 t1 t2 (wz FD0) (wz FD1) (wz FD0) (wz BUF) (wz DIN) a3 a4 a5 a6 a7 (wz BUF) (wz 0) (wz (bv_unsigned sp + 56)) (wz (lfu_s5 sp)) (wz 0) (wz 9) (wz (bv_unsigned sp + 56)) s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffu_read) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp + 888) [C8 (wz EBUF)]
                 /\ munch [(bv_unsigned sp + 888, bv_unsigned sp + 896)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz FD0) (wz FD1) (wz EBUF) a1 a2 a3 a4 a5 a6 a7 (wz BUF) s3 (wz (bv_unsigned sp + 56)) (wz (lfu_s5 sp)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffu_ret_me) fc None m (seg_rom psegs)).

Theorem lffu_f16_proof : lffu_f16_stmt.
Proof.
  unfold lffu_f16_stmt, lffu_ret_me, lffu_ret_rd, lffu_read. intros until DIN.
  intros SP0 SP1 CE CND CDI RND RE RDI MI.
  pose proof (munch_refl [(bv_unsigned sp + 888, bv_unsigned sp + 896)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 4 zstep.
  zstep.
  zstep. if_cases KB; unfold zx32 in KB; zify_cond KB; [exfalso; lia|].
  zstep.
  zstep. if_cases KC; unfold bv_ltu in KC; rewrite (U_inflate_call.ic_remu_zx32 0 ND) in KC by lia; zify_cond KC; [exfalso; lia|].
  do 3 zstep.
  zstep. if_cases KD; unfold bv_ltu in KD; rewrite (U_inflate_call.ic_remu_zx32 0 ND) in KD by lia; rewrite (Z.mod_0_l ND) in KD by lia; rewrite (U_inflate_call.ic_times24 0) in KD by lia; unfold lfu_s5 in KD; zify_cond KD; [exfalso; lia|].
  rewrite (U_inflate_call.ic_remu_zx32 0 ND) by lia.
  rewrite (U_inflate_call.ic_times24 (0 mod ND)) by (rewrite Z.mod_0_l by lia; lia).
  rewrite (Z.mod_0_l ND) by lia. rewrite Z.mul_0_r.
  zstep. rewrite ?Z.add_0_r.
  do 4 zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment F17e: the loop's read failed (< 0): on to run_end(&r, 0), the cleanup. *)
Definition lffu_f17e_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (NR : Z),
    0 <= bv_unsigned sp ->
    bv_unsigned sp + 1008 <= 2 ^ 64 ->
    - 2 ^ 63 <= NR < 0 ->
    evt psegs (fun ms' => ms' = MS (mkR (wz lffu_ret_re) sp gp tp t0 t1 t2 s0 s1 (wz (bv_unsigned sp + 592)) (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_run_end_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz NR) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffu_ret_rd) fc None m (seg_rom psegs)).

Theorem lffu_f17e_proof : lffu_f17e_stmt.
Proof.
  unfold lffu_f17e_stmt, lffu_ret_rd, lffu_ret_re, rtu_run_end_entry. intros until NR. intros SP0 SP1 RN.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F17z: the loop's read hit EOF (0 bytes): the closing step, on to deflate_step(&r, BUF, 0, Z_FINISH,
    d[k % nd].out).  [Q] = s8 = &d[k % nd]. *)
Definition lffu_f17z_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (BUF Q DIN DOUT DFL : Z),
    0 <= bv_unsigned sp ->
    bv_unsigned sp + 1008 <= 2 ^ 64 ->
    ro_cells psegs m Q [C8 (wz DIN); C8 (wz DOUT); C4 (wz DFL)] ->
    0 <= DOUT < 2 ^ 64 ->
    evt psegs (fun ms' => ms' = MS (mkR (wz lffu_ret_dsf) sp gp tp t0 t1 t2 s0 s1 (wz (bv_unsigned sp + 592)) (wz BUF) (wz 0) (wz 4) (wz DOUT) a5 a6 a7 (wz BUF) s3 s4 s5 s6 s7 (wz Q) s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_deflate_step_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz BUF) s3 s4 s5 s6 s7 (wz Q) s9 s10 s11 t3 t4 t5 t6)
          F (wz lffu_ret_rd) fc None m (seg_rom psegs)).

Theorem lffu_f17z_proof : lffu_f17z_stmt.
Proof.
  unfold lffu_f17z_stmt, lffu_ret_rd, lffu_ret_dsf, rtu_deflate_step_entry. intros until DFL.
  intros SP0 SP1 CQ RDO.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [|exfalso; lia].
  do 5 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F17p: the loop's read gave NR > 0 bytes: total += NR; on to deflate_step(&r, BUF, NR,
    d[k % nd].flush, d[k % nd].out). *)
Definition lffu_f17p_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (BUF TOT NR Q DIN DOUT DFL : Z),
    0 <= bv_unsigned sp ->
    bv_unsigned sp + 1008 <= 2 ^ 64 ->
    ro_cells psegs m Q [C8 (wz DIN); C8 (wz DOUT); C4 (wz DFL)] ->
    0 <= DOUT < 2 ^ 64 ->
    0 <= DFL < 2 ^ 31 ->
    0 < NR < 2 ^ 63 ->
    0 <= TOT ->
    NR + TOT < 2 ^ 64 ->
    evt psegs (fun ms' => ms' = MS (mkR (wz lffu_ret_ds) sp gp tp t0 t1 t2 s0 s1 (wz (bv_unsigned sp + 592)) (wz BUF) (wz NR) (wz DFL) (wz DOUT) a5 a6 a7 (wz BUF) (wz (NR + TOT)) s4 s5 s6 s7 (wz Q) s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_deflate_step_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz NR) a1 a2 a3 a4 a5 a6 a7 (wz BUF) (wz TOT) s4 s5 s6 s7 (wz Q) s9 s10 s11 t3 t4 t5 t6)
          F (wz lffu_ret_rd) fc None m (seg_rom psegs)).

Theorem lffu_f17p_proof : lffu_f17p_stmt.
Proof.
  unfold lffu_f17p_stmt, lffu_ret_rd, lffu_ret_ds, rtu_deflate_step_entry. intros until DFL.
  intros SP0 SP1 CQ RDO RDF RNR RT RNT.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  do 6 zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  apply evt_done. reflexivity.
Qed.

(** Segment F18l: the loop's deflate_step returned 0 (go on): k + 1; the next read: on to read(FD0, BUF,
    d[(k + 1) mod nd].in).  UBSan's checks (nd = 0, index >= 9, pointer wrap) are excluded by the premises; s4,
    s5, s7 are the loop's constants. *)
Definition lffu_f18l_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD0 FD1 BUF K ND Q DIN : Z),
    0 <= bv_unsigned sp ->
    bv_unsigned sp + 1008 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp + 44) [C4 (wz ND)] ->
    1 <= ND <= 8 ->
    0 <= K < 2 ^ 62 ->
    Q = bv_unsigned sp + 56 + 24 * ((K + 1) mod ND) ->
    ro_cells psegs m Q [C8 (wz DIN)] ->
    0 <= DIN < 2 ^ 64 ->
    evt psegs (fun ms' => ms' = MS (mkR (wz lffu_ret_rd) sp gp tp t0 t1 t2 (wz FD0) (wz FD1) (wz FD0) (wz BUF) (wz DIN) a3 a4 a5 a6 a7 (wz BUF) s3 (wz (bv_unsigned sp + 56)) (wz (lfu_s5 sp)) (wz (K + 1)) (wz 9) (wz Q) s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffu_read) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz FD0) (wz FD1) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz BUF) s3 (wz (bv_unsigned sp + 56)) (wz (lfu_s5 sp)) (wz K) (wz 9) s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffu_ret_ds) fc None m (seg_rom psegs)).

Theorem lffu_f18l_proof : lffu_f18l_stmt.
Proof.
  unfold lffu_f18l_stmt, lffu_ret_ds, lffu_ret_rd, lffu_read. intros until DIN.
  intros SP0 SP1 CND RND RK EQ CQ RDI.
  pose proof (Z.mod_pos_bound (K + 1) ND ltac:(lia)) as RJ.
  zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  zstep. zstep. if_cases KB; unfold zx32 in KB; zify_cond KB; [exfalso; lia|].
  zstep. zstep. if_cases KC; unfold bv_ltu in KC; rewrite (U_inflate_call.ic_remu_zx32 (K + 1) ND) in KC by lia; zify_cond KC; [exfalso; lia|].
  do 3 zstep.
  zstep. if_cases KD; unfold bv_ltu in KD; rewrite (U_inflate_call.ic_remu_zx32 (K + 1) ND) in KD by lia; rewrite (U_inflate_call.ic_times24 ((K + 1) mod ND)) in KD by lia; unfold lfu_s5 in KD; zify_cond KD; [exfalso; lia|].
  rewrite (U_inflate_call.ic_remu_zx32 (K + 1) ND) by lia.
  rewrite (U_inflate_call.ic_times24 ((K + 1) mod ND)) by lia.
  zstep. rewrite <- EQ.
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F18e: the loop's deflate_step returned non-zero (stop): on to run_end(&r, 0), the cleanup. *)
Definition lffu_f18e_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (K G : Z),
    0 <= bv_unsigned sp ->
    bv_unsigned sp + 1008 <= 2 ^ 64 ->
    0 <= K < 2 ^ 62 ->
    G <> 0 ->
    - 2 ^ 31 <= G < 2 ^ 31 ->
    evt psegs (fun ms' => ms' = MS (mkR (wz lffu_ret_re) sp gp tp t0 t1 t2 s0 s1 (wz (bv_unsigned sp + 592)) (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz (K + 1)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_run_end_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz G) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz K) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffu_ret_ds) fc None m (seg_rom psegs)).

Theorem lffu_f18e_proof : lffu_f18e_stmt.
Proof.
  unfold lffu_f18e_stmt, lffu_ret_ds, lffu_ret_re, rtu_run_end_entry. intros until G. intros SP0 SP1 RK RG RG2.
  zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F19s: the closing deflate_step returned 0: on to stream_done(&r, total). *)
Definition lffu_f19s_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (TOT : Z),
    0 <= bv_unsigned sp ->
    bv_unsigned sp + 1008 <= 2 ^ 64 ->
    evt psegs (fun ms' => ms' = MS (mkR (wz lffu_ret_sd) sp gp tp t0 t1 t2 s0 s1 (wz (bv_unsigned sp + 592)) (wz TOT) a2 a3 a4 a5 a6 a7 s2 (wz TOT) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_stream_done_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 (wz TOT) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffu_ret_dsf) fc None m (seg_rom psegs)).

Theorem lffu_f19s_proof : lffu_f19s_stmt.
Proof.
  unfold lffu_f19s_stmt, lffu_ret_dsf, lffu_ret_sd, rtu_stream_done_entry. intros until TOT. intros SP0 SP1.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F19e: the closing deflate_step returned non-zero (stop): on to run_end(&r, 0), the cleanup. *)
Definition lffu_f19e_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (G : Z),
    0 <= bv_unsigned sp ->
    bv_unsigned sp + 1008 <= 2 ^ 64 ->
    G <> 0 ->
    - 2 ^ 31 <= G < 2 ^ 31 ->
    evt psegs (fun ms' => ms' = MS (mkR (wz lffu_ret_re) sp gp tp t0 t1 t2 s0 s1 (wz (bv_unsigned sp + 592)) (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_run_end_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz G) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffu_ret_dsf) fc None m (seg_rom psegs)).

Theorem lffu_f19e_proof : lffu_f19e_stmt.
Proof.
  unfold lffu_f19e_stmt, lffu_ret_dsf, lffu_ret_re, rtu_run_end_entry. intros until G. intros SP0 SP1 RG RG2.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F20: stream_done returned, and the expected-bytes buffer is used up (e_off = e_have): the EOF check,
    on to read(FD1, EBUF, 65536). *)
Definition lffu_f20_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD1 EBUF EH : Z),
    0 <= bv_unsigned sp ->
    bv_unsigned sp + 1008 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp + 888) [C8 (wz EBUF); C8 (wz EH); C8 (wz EH)] ->
    0 <= EBUF < 2 ^ 64 ->
    0 <= EH < 2 ^ 64 ->
    evt psegs (fun ms' => ms' = MS (mkR (wz lffu_ret_rd2) sp gp tp t0 t1 t2 s0 (wz FD1) (wz FD1) (wz EBUF) (wz 65536) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffu_read) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz FD1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffu_ret_sd) fc None m (seg_rom psegs)).

Theorem lffu_f20_proof : lffu_f20_stmt.
Proof.
  unfold lffu_f20_stmt, lffu_ret_sd, lffu_ret_rd2, lffu_read. intros until EH.
  intros SP0 SP1 CE RE RH.
  zstep. zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F21: the EOF check's read returned NR <= 0 (no expected byte left over): on to run_end(&r, 1). *)
Definition lffu_f21_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (NR : Z),
    0 <= bv_unsigned sp ->
    bv_unsigned sp + 1008 <= 2 ^ 64 ->
    - 2 ^ 63 <= NR <= 0 ->
    evt psegs (fun ms' => ms' = MS (mkR (wz lffu_ret_re) sp gp tp t0 t1 t2 s0 s1 (wz (bv_unsigned sp + 592)) (wz 1) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_run_end_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz NR) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffu_ret_rd2) fc None m (seg_rom psegs)).

Theorem lffu_f21_proof : lffu_f21_stmt.
Proof.
  unfold lffu_f21_stmt, lffu_ret_re, lffu_ret_rd2, rtu_run_end_entry. intros until NR.
  intros SP0 SP1 RN.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segments F22 - F25, the cleanup: run_end returned, then free(BUF), free(EBUF), close(FD0), close(FD1). *)
Definition lffu_f22_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (BUF : Z),
    evt psegs (fun ms' => ms' = MS (mkR (wz lffu_ret_fb) sp gp tp t0 t1 t2 s0 s1 (wz BUF) a1 a2 a3 a4 a5 a6 a7 (wz BUF) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffu_free) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz BUF) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffu_ret_re) fc None m (seg_rom psegs)).

Theorem lffu_f22_proof : lffu_f22_stmt.
Proof.
  unfold lffu_f22_stmt, lffu_ret_re, lffu_ret_fb, lffu_free. intros until BUF.
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

Definition lffu_f23_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (EBUF : Z),
    0 <= bv_unsigned sp ->
    bv_unsigned sp + 1008 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp + 888) [C8 (wz EBUF)] ->
    0 <= EBUF < 2 ^ 64 ->
    evt psegs (fun ms' => ms' = MS (mkR (wz lffu_ret_fe) sp gp tp t0 t1 t2 s0 s1 (wz EBUF) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffu_free) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffu_ret_fb) fc None m (seg_rom psegs)).

Theorem lffu_f23_proof : lffu_f23_stmt.
Proof.
  unfold lffu_f23_stmt, lffu_ret_fb, lffu_ret_fe, lffu_free. intros until EBUF.
  intros SP0 SP1 CE RE.
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

Definition lffu_f24_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD0 : Z),
    evt psegs (fun ms' => ms' = MS (mkR (wz lffu_ret_c0) sp gp tp t0 t1 t2 (wz FD0) s1 (wz FD0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffu_close) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz FD0) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffu_ret_fe) fc None m (seg_rom psegs)).

Theorem lffu_f24_proof : lffu_f24_stmt.
Proof.
  unfold lffu_f24_stmt, lffu_ret_fe, lffu_ret_c0, lffu_close. intros until FD0.
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

Definition lffu_f25_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD1 : Z),
    evt psegs (fun ms' => ms' = MS (mkR (wz lffu_ret_cl) sp gp tp t0 t1 t2 s0 (wz FD1) (wz FD1) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffu_close) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz FD1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffu_ret_c0) fc None m (seg_rom psegs)).

Theorem lffu_f25_proof : lffu_f25_stmt.
Proof.
  unfold lffu_f25_stmt, lffu_ret_c0, lffu_ret_cl, lffu_close. intros until FD1.
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.
