(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.U_rt_entry_file — G-W unit (the plain image of record): LLVMFuzzerTestOneInput's streaming-file mode,
      from the first memchr's return to the function's return.  The harness's file pass: the rest of the input names
      a file (no '/', no NUL); the names "sys" and "proc" go on only when getcwd(buf, 2) fails with ERANGE (the
      working directory is not the root); the name is copied and opened (O_RDONLY | O_NOFOLLOW | O_NONBLOCK), fstat
      must answer a regular file, it is opened again (the expected bytes) and fstat again; run_init; the loop reads
      d[k % nd].in bytes at a time and runs deflate_step on each piece; at EOF a closing Z_FINISH step; stream_done,
      the expected-bytes buffer empty, the expected file at EOF; run_end; the cleanup.

    Stated in SEGMENTS cut at every call (memchr, bcmp, getcwd, __errno_location, malloc, memcpy, open, fstat, free,
    close, read, run_init, deflate_step, stream_done, run_end), so each segment is loop-free; the read loop lives in
    the composition.  The frame is U_rt_entry_plan's (992 bytes): the plan at sp + 8 (nd at sp + 44, d[] at
    sp + 56), the struct stat at sp + 456 (st_mode at sp + 472), getcwd's two-byte buffer and the rt_run at
    sp + 592 (r.efd at sp + 880, r.ebuf at sp + 888, r.e_off at sp + 896, r.e_have at sp + 904).  A NULL malloc
    answer goes to abort, which the composition does not walk (the model's abort). *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_run_init Core.ZL2W.U_rt_piece
  Core.ZL2W.U_inflate_call Core.ZL2W.U_deflate_step Core.ZL2W.U_rt_entry_plan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImage.rt_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** a word register holds its value modulo 2^64 (the loop's counters wrap as the C keeps them) *)
Lemma lff_wz_mod : forall x, wz (x mod 2 ^ 64) = wz x.
Proof. intros x. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. apply Zmod_mod. Qed.

(** the callees (memchr, bcmp, getcwd, __errno_location, malloc, memcpy, open, fstat, free, close, read) *)
Definition lff_memchr : Z := (symaddr Symbols.Plain.s_memchr).
Definition lff_bcmp : Z := (symaddr Symbols.Plain.s_bcmp).
Definition lff_getcwd : Z := (symaddr Symbols.Plain.s_getcwd).
Definition lff_errno : Z := (symaddr Symbols.Plain.s____errno_location).
Definition lff_malloc : Z := (symaddr Symbols.Plain.s_default_malloc).
Definition lff_memcpy : Z := (symaddr Symbols.Plain.s_memcpy).
Definition lff_open : Z := (symaddr Symbols.Plain.s_open).
Definition lff_fstat : Z := (symaddr Symbols.Plain.s___fstat).
Definition lff_free : Z := (symaddr Symbols.Plain.s_free).
Definition lff_close : Z := (symaddr Symbols.Plain.s_close).
Definition lff_read : Z := (symaddr Symbols.Plain.s_read).

(** the static string "sys" the harness compares a three-byte name with *)
Definition lff_sys : Z := (symaddr (Symbols.Plain.Sec.s_rodata + 0x4d)%Z).
(** O_RDONLY | O_NOFOLLOW | O_NONBLOCK, the harness's open flags *)
Definition lff_oflags : Z := (symaddr (Symbols.Plain.s_inflate_table + 0x5dc)%Z).
(** ERANGE *)
Definition lff_erange : Z := 34.

(** the return addresses: LLVMFuzzerTestOneInput + offset after each call *)
Definition lff_ret_mc1 : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x23c)%Z).   (* +0x23c: after the first jal memchr *)
Definition lff_ret_mc2 : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x250)%Z).   (* +0x250: after the second jal memchr *)
Definition lff_ret_bc : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x498)%Z).    (* +0x498: after jal bcmp (the "sys" compare) *)
Definition lff_ret_gc : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x5ec)%Z).    (* +0x5ec: after jal getcwd *)
Definition lff_ret_er : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x5f4)%Z).    (* +0x5f4: after jal __errno_location *)
Definition lff_ret_mp : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x4a4)%Z).    (* +0x4a4: after jal malloc (the path) *)
Definition lff_ret_cp : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x4b8)%Z).    (* +0x4b8: after jal memcpy *)
Definition lff_ret_o1 : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x4d0)%Z).    (* +0x4d0: after the first jal open *)
Definition lff_ret_s1 : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x4e0)%Z).    (* +0x4e0: after the first jal fstat *)
Definition lff_ret_o2 : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x508)%Z).    (* +0x508: after the second jal open *)
Definition lff_ret_fp : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x514)%Z).    (* +0x514: after jal free (the path), both opens done *)
Definition lff_ret_s2 : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x524)%Z).    (* +0x524: after the second jal fstat *)
Definition lff_ret_cx : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x5d4)%Z).    (* +0x5d4: after jal close (the first descriptor, before the path's free) *)
Definition lff_ret_fpx : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x5dc)%Z).   (* +0x5dc: after jal free (the path), an early exit *)
Definition lff_ret_ri : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x548)%Z).    (* +0x548: after jal run_init *)
Definition lff_ret_mb : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x550)%Z).    (* +0x550: after jal malloc (buf) *)
Definition lff_ret_me : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x564)%Z).    (* +0x564: after jal malloc (ebuf) *)
Definition lff_ret_rd : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x59c)%Z).    (* +0x59c: after the loop's jal read *)
Definition lff_ret_ds : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x5c0)%Z).    (* +0x5c0: after the loop's jal deflate_step *)
Definition lff_ret_dsf : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x620)%Z).   (* +0x620: after the closing jal deflate_step *)
Definition lff_ret_sd : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x660)%Z).    (* +0x660: after jal stream_done *)
Definition lff_ret_rd2 : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x67c)%Z).   (* +0x67c: after the EOF check's jal read *)
Definition lff_ret_re : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x630)%Z).    (* +0x630: after jal run_end *)
Definition lff_ret_fb : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x638)%Z).    (* +0x638: after jal free (buf) *)
Definition lff_ret_fe : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x640)%Z).    (* +0x640: after jal free (ebuf) *)
Definition lff_ret_c0 : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x648)%Z).    (* +0x648: after jal close (the first descriptor) *)
Definition lff_ret_cl : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x650)%Z).    (* +0x650: after jal close (the second descriptor, or the first one alone) *)

(** the return path shared by the early exits (+0x450): LLVMFuzzerTestOneInput returns 0 *)
Definition lff_ret0 : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x450)%Z).

(** S_IFMT and S_IFREG: st_mode names a regular file *)
Definition lff_isreg (mode : Z) : bool := Z.land mode 61440 =? 32768.

(** lwu: the 32-bit cell's value, zero-extended *)
Lemma lff_zx32 : forall x, 0 <= x < 2 ^ 32 -> bv_unsigned (zx32 (wz x)) = x.
Proof.
  intros x Hx. unfold zx32. rewrite (unsigned_lit x) by lia. rewrite (Z.mod_small x) by lia.
  rewrite (unsigned_lit x) by lia. reflexivity.
Qed.

(** The frame as an early-return segment takes it: its 912 bytes, then the saved registers. *)
Notation lff_frame rax s0x s1x s2x s3x s4x s5x s6x s7x s8x jk :=
  ([CB 912 jk] ++ U_rt_entry_plan.lf_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x) (only parsing).

(** ** The name checks *)

(** Segment F1r: the first memchr found a '/' in the name: LLVMFuzzerTestOneInput returns 0. *)
Definition lff_f1r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x : word) (jk : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo M : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (lff_frame rax s0x s1x s2x s3x s4x s5x s6x s7x s8x jk) ->
    0 < M < 2 ^ 64 ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 992)) gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 992))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz M) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lff_ret_mc1) fc None m (seg_rom psegs)).

Theorem lff_f1r_proof : lff_f1r_stmt.
Proof.
  unfold lff_f1r_stmt, lff_ret_mc1, U_rt_entry_plan.lf_saved. intros until M.
  intros ST LO FR RM MI. cbn [app] in FR.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 13 zstep.
  release_frame FR ST (bv_unsigned sp + 992).
  apply evt_done. split; [reflexivity | exact ST].
Qed.

(** Segment F1c: no '/' in the name: on to memchr(name, 0, len). *)
Definition lff_f1c_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_mc2) sp gp tp t0 t1 t2 (wz N) (wz P) (wz P) (wz 0) (wz N) a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lff_memchr) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) (wz P) (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lff_ret_mc1) fc None m (seg_rom psegs)).

Theorem lff_f1c_proof : lff_f1c_stmt.
Proof.
  unfold lff_f1c_stmt, lff_ret_mc1, lff_ret_mc2, lff_memchr. intros until P.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F2r: the second memchr found a NUL in the name: LLVMFuzzerTestOneInput returns 0. *)
Definition lff_f2r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x : word) (jk : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo M : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (lff_frame rax s0x s1x s2x s3x s4x s5x s6x s7x s8x jk) ->
    0 < M < 2 ^ 64 ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 992)) gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 992))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz M) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lff_ret_mc2) fc None m (seg_rom psegs)).

Theorem lff_f2r_proof : lff_f2r_stmt.
Proof.
  unfold lff_f2r_stmt, lff_ret_mc2, U_rt_entry_plan.lf_saved. intros until M.
  intros ST LO FR RM MI. cbn [app] in FR.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 13 zstep.
  release_frame FR ST (bv_unsigned sp + 992).
  apply evt_done. split; [reflexivity | exact ST].
Qed.

(** Segment F2s: no NUL, and the name has three bytes: on to bcmp(name, "sys", 3). *)
Definition lff_f2s_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (P : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_bc) sp gp tp t0 t1 t2 (wz 3) (wz P) (wz P) (wz lff_sys) (wz 3) a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lff_bcmp) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz 3) (wz P) (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lff_ret_mc2) fc None m (seg_rom psegs)).

Theorem lff_f2s_proof : lff_f2s_stmt.
Proof.
  unfold lff_f2s_stmt, lff_ret_mc2, lff_ret_bc, lff_bcmp, lff_sys. intros until P.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [|exfalso; lia].
  do 5 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F2m: no NUL, and the name has neither three nor four bytes: on to malloc(len + 1) for a NUL-terminated
    copy. *)
Definition lff_f2m_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P : Z),
    0 <= N < 2 ^ 63 -> N <> 3 -> N <> 4 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_mp) sp gp tp t0 t1 t2 (wz N) (wz P) (wz (N + 1)) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lff_malloc) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) (wz P) (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lff_ret_mc2) fc None m (seg_rom psegs)).

Theorem lff_f2m_proof : lff_f2m_stmt.
Proof.
  unfold lff_f2m_stmt, lff_ret_mc2, lff_ret_mp, lff_malloc. intros until P. intros RN N3 N4.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. zstep. if_cases KC; zify_cond KC; [|exfalso; lia].
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** the four name bytes are "proc" *)
Definition lff_proc4 (b0 b1 b2 b3 : Z) : bool := (b0 =? 112) && (b1 =? 114) && (b2 =? 111) && (b3 =? 99).

(** an OR of a shifted value and a value below the shift is their sum *)
Lemma lff_lor_disj : forall a b k, 0 <= k -> 0 <= b < 2 ^ k -> Z.lor (Z.shiftl a k) b = Z.shiftl a k + b.
Proof.
  intros a b k Hk Hb.
  assert (H0 : Z.land (Z.shiftl a k) b = 0).
  { apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
    destruct (Z.lt_ge_cases n k) as [Hl|Hg].
    - rewrite Z.shiftl_spec_low by lia. reflexivity.
    - rewrite <- (Z.mod_small b (2 ^ k)) by lia. rewrite Z.mod_pow2_bits_high by lia. apply andb_false_r. }
  rewrite (Z.add_nocarry_lxor _ _ H0). symmetry. apply Z.lxor_lor. exact H0.
Qed.

(** the image's four-byte compare (three lbu, one lb, shifts and ORs, against the word "proc") holds only for the
    bytes "proc" *)
Lemma lff_proc_word : forall b0 b1 b2 b3 : byte,
  bv_eqb (wz (Z.lor (Z.lor (Z.shiftl (bv_unsigned (sxb b3)) 24 mod 18446744073709551616)
                           (Z.shiftl (bv_unsigned b2) 16 mod 18446744073709551616))
                    (Z.lor (Z.shiftl (bv_unsigned b1) 8 mod 18446744073709551616) (bv_unsigned b0))))
         (wz 1668248176) = true ->
  lff_proc4 (bv_unsigned b0) (bv_unsigned b1) (bv_unsigned b2) (bv_unsigned b3) = true.
Proof.
  intros b0 b1 b2 b3 H.
  pose proof (bv_unsigned_in_range 8 b0) as R0. pose proof (bv_unsigned_in_range 8 b1) as R1.
  pose proof (bv_unsigned_in_range 8 b2) as R2. pose proof (bv_unsigned_in_range 8 b3) as R3.
  unfold bv_modulus in R0, R1, R2, R3. change (2 ^ Z.of_N 8) with 256 in R0, R1, R2, R3.
  apply LinuxProcessSemantics.LinuxProcessSem.Fs.bv_eqb_eq in H. apply (f_equal bv_unsigned) in H.
  rewrite !Z_to_bv_unsigned in H.
  unfold sxb, bv_signed, bv_swrap in H. rewrite Z_to_bv_unsigned in H.
  unfold bv_wrap, bv_half_modulus, bv_modulus in H.
  change (2 ^ Z.of_N 64) with 18446744073709551616 in H. change (2 ^ Z.of_N 8) with 256 in H.
  change (256 `div` 2) with 128 in H.
  set (x0 := bv_unsigned b0) in *. set (x1 := bv_unsigned b1) in *.
  set (x2 := bv_unsigned b2) in *. set (x3 := bv_unsigned b3) in *.
  set (sx := ((x3 + 128) mod 256 - 128) mod 18446744073709551616) in H.
  assert (RS : 0 <= sx < 18446744073709551616) by (apply Z.mod_pos_bound; lia).
  set (y := sx mod 2 ^ 40).
  assert (RY : 0 <= y < 2 ^ 40) by (apply Z.mod_pos_bound; lia).
  assert (EA : Z.shiftl sx 24 mod 18446744073709551616 = Z.shiftl y 24).
  { rewrite !Z.shiftl_mul_pow2 by lia. change 18446744073709551616 with (2 ^ 40 * 2 ^ 24).
    apply Z.mul_mod_distr_r; lia. }
  assert (EB : Z.shiftl x2 16 mod 18446744073709551616 = x2 * 2 ^ 16).
  { rewrite Z.shiftl_mul_pow2 by lia. apply Z.mod_small. lia. }
  assert (EC : Z.shiftl x1 8 mod 18446744073709551616 = Z.shiftl x1 8).
  { rewrite Z.shiftl_mul_pow2 by lia. apply Z.mod_small. lia. }
  rewrite EA, EB, EC in H.
  rewrite (lff_lor_disj y (x2 * 2 ^ 16) 24) in H by lia.
  rewrite (lff_lor_disj x1 x0 8) in H by lia.
  replace (Z.shiftl y 24 + x2 * 2 ^ 16) with (Z.shiftl (y * 2 ^ 8 + x2) 16) in H
    by (rewrite !Z.shiftl_mul_pow2 by lia; ring).
  rewrite (lff_lor_disj (y * 2 ^ 8 + x2) (Z.shiftl x1 8 + x0) 16) in H
    by (try rewrite Z.shiftl_mul_pow2 by lia; lia).
  rewrite !Z.shiftl_mul_pow2 in H by lia.
  rewrite (Z.mod_small _ 18446744073709551616) in H by lia.
  rewrite (Z.mod_small 1668248176 18446744073709551616) in H by lia.
  assert (E0 : x0 = 112) by lia. assert (E1 : x1 = 114) by lia. assert (E2 : x2 = 111) by lia.
  assert (EY : y = 99) by lia.
  assert (E3 : x3 = 99).
  { unfold y, sx in EY. destruct (Z.lt_ge_cases x3 128) as [Hl|Hg].
    - rewrite (Z.mod_small (x3 + 128) 256) in EY by lia.
      rewrite (Z.mod_small (x3 + 128 - 128) 18446744073709551616) in EY by lia.
      rewrite Z.mod_small in EY by lia. lia.
    - exfalso. rewrite (Z.mod_eq (x3 + 128) 256) in EY by lia.
      replace ((x3 + 128) / 256) with 1 in EY by (apply Z.div_unique with (x3 - 128); lia).
      replace (x3 + 128 - 256 * 1 - 128) with (x3 - 256) in EY by ring.
      rewrite (Z.mod_eq (x3 - 256) 18446744073709551616) in EY by lia.
      replace ((x3 - 256) / 18446744073709551616) with (-1) in EY
        by (apply Z.div_unique with (x3 - 256 + 18446744073709551616); lia).
      rewrite Z.mod_eq in EY by lia.
      replace ((x3 - 256 - 18446744073709551616 * -1) / 2 ^ 40) with (2 ^ 24 - 1) in EY
        by (apply Z.div_unique with (x3 - 256 + 2 ^ 40); lia).
      lia. }
  unfold lff_proc4. rewrite E0, E1, E2, E3. reflexivity.
Qed.

(** Segment F2g: no NUL, and the name is the four bytes "proc": on to getcwd(buf, 2), buf = sp + 592. *)
Definition lff_f2g_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (P : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    ro_cells psegs m P [C1 (Z_to_bv 8 112); C1 (Z_to_bv 8 114); C1 (Z_to_bv 8 111); C1 (Z_to_bv 8 99)] ->
    0 <= P -> P + 4 <= 2 ^ 64 ->
    evt psegs (fun ms' => exists (a2' a3' : word),
                 ms' = MS (mkR (wz lff_ret_gc) sp gp tp t0 t1 t2 (wz 4) (wz P) (wz (bv_unsigned sp + 592)) (wz 2)
                               a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lff_getcwd) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz 4) (wz P) (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lff_ret_mc2) fc None m (seg_rom psegs)).

Theorem lff_f2g_proof : lff_f2g_stmt.
Proof.
  unfold lff_f2g_stmt, lff_ret_mc2, lff_ret_gc, lff_getcwd. intros until P. intros SP0 SP1 CN RP RP4.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
  do 12 zstep.
  zstep. if_cases KD; zify_cond KD; [exfalso; vm_compute in KD; lia|].
  do 4 zstep.
  apply evt_done. do 2 eexists. reflexivity.
Qed.

(** Segment F2pm: no NUL, the name has four bytes and they are not "proc": on to malloc(len + 1). *)
Definition lff_f2pm_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (b0 b1 b2 b3 : byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (P : Z),
    ro_cells psegs m P [C1 b0; C1 b1; C1 b2; C1 b3] ->
    0 <= P -> P + 4 <= 2 ^ 64 ->
    lff_proc4 (bv_unsigned b0) (bv_unsigned b1) (bv_unsigned b2) (bv_unsigned b3) = false ->
    evt psegs (fun ms' => exists (a1' a2' a3' : word),
                 ms' = MS (mkR (wz lff_ret_mp) sp gp tp t0 t1 t2 (wz 4) (wz P) (wz 5) a1' a2' a3' a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lff_malloc) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz 4) (wz P) (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lff_ret_mc2) fc None m (seg_rom psegs)).

Theorem lff_f2pm_proof : lff_f2pm_stmt.
Proof.
  unfold lff_f2pm_stmt, lff_ret_mc2, lff_ret_mp, lff_malloc. intros until P. intros CN RP RP4 NP.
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
Definition lff_f3g_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_gc) sp gp tp t0 t1 t2 s0 s1 (wz (bv_unsigned sp + 592)) (wz 2)
                               a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lff_getcwd) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lff_ret_bc) fc None m (seg_rom psegs)).

Theorem lff_f3g_proof : lff_f3g_stmt.
Proof.
  unfold lff_f3g_stmt, lff_ret_bc, lff_ret_gc, lff_getcwd. intros until m. intros SP0 SP1.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F3m: bcmp answered non-zero (the name is not "sys"): on to malloc(len + 1). *)
Definition lff_f3m_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N R : Z),
    0 <= N < 2 ^ 63 -> R <> 0 -> - 2 ^ 31 <= R < 2 ^ 31 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_mp) sp gp tp t0 t1 t2 (wz N) s1 (wz (N + 1)) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lff_malloc) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) s1 (wz R) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lff_ret_bc) fc None m (seg_rom psegs)).

Theorem lff_f3m_proof : lff_f3m_stmt.
Proof.
  unfold lff_f3m_stmt, lff_ret_bc, lff_ret_mp, lff_malloc. intros until R. intros RN RR RR2.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F4r: getcwd answered a buffer (not NULL: the working directory is the root): LLVMFuzzerTestOneInput
    returns 0. *)
Definition lff_f4r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x : word) (jk : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo G : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (lff_frame rax s0x s1x s2x s3x s4x s5x s6x s7x s8x jk) ->
    0 < G < 2 ^ 64 ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 992)) gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 992))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz G) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lff_ret_gc) fc None m (seg_rom psegs)).

Theorem lff_f4r_proof : lff_f4r_stmt.
Proof.
  unfold lff_f4r_stmt, lff_ret_gc, U_rt_entry_plan.lf_saved. intros until G.
  intros ST LO FR RG MI. cbn [app] in FR.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 13 zstep.
  release_frame FR ST (bv_unsigned sp + 992).
  apply evt_done. split; [reflexivity | exact ST].
Qed.

(** Segment F4e: getcwd answered NULL: on to __errno_location(). *)
Definition lff_f4e_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_er) sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lff_errno) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lff_ret_gc) fc None m (seg_rom psegs)).

Theorem lff_f4e_proof : lff_f4e_stmt.
Proof.
  unfold lff_f4e_stmt, lff_ret_gc, lff_ret_er, lff_errno. intros until m.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F5r: errno (the int at the address __errno_location answered) is not ERANGE: LLVMFuzzerTestOneInput
    returns 0. *)
Definition lff_f5r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x : word) (jk : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo A E : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (lff_frame rax s0x s1x s2x s3x s4x s5x s6x s7x s8x jk) ->
    ro_cells psegs m A [C4 (wz E)] -> 0 <= A -> A + 4 <= 2 ^ 64 ->
    0 <= E < 2 ^ 31 -> E <> lff_erange ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists a1' : word,
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 992)) gp tp t0 t1 t2 s0x s1x (wz 0) a1' a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 992))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lff_ret_er) fc None m (seg_rom psegs)).

Theorem lff_f5r_proof : lff_f5r_stmt.
Proof.
  unfold lff_f5r_stmt, lff_ret_er, lff_erange, U_rt_entry_plan.lf_saved. intros until E.
  intros ST LO FR CE RA RA4 RE NE MI. cbn [app] in FR.
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 13 zstep.
  release_frame FR ST (bv_unsigned sp + 992).
  apply evt_done. eexists. split; [reflexivity | exact ST].
Qed.

(** Segment F5m: errno is ERANGE (the working directory is longer than "/"): on to malloc(len + 1). *)
Definition lff_f5m_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N A : Z),
    ro_cells psegs m A [C4 (wz lff_erange)] -> 0 <= A -> A + 4 <= 2 ^ 64 -> 0 <= N < 2 ^ 63 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_mp) sp gp tp t0 t1 t2 (wz N) s1 (wz (N + 1)) (wz lff_erange) a2 a3 a4 a5
                               a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lff_malloc) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lff_ret_er) fc None m (seg_rom psegs)).

Theorem lff_f5m_proof : lff_f5m_stmt.
Proof.
  unfold lff_f5m_stmt, lff_ret_er, lff_ret_mp, lff_malloc, lff_erange. intros until A. intros CE RA RA4 RN.
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** ** The path copy, the two opens and their fstat checks *)

(** Segment F6: malloc returned the path copy [C] (not NULL): s2 = C; on to memcpy(C, name, len). *)
Definition lff_f6_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P C : Z),
    0 < C < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_cp) sp gp tp t0 t1 t2 (wz N) (wz P) (wz C) (wz P) (wz N) a3 a4 a5 a6 a7
                               (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lff_memcpy) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) (wz P) (wz C) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lff_ret_mp) fc None m (seg_rom psegs)).

Theorem lff_f6_proof : lff_f6_stmt.
Proof.
  unfold lff_f6_stmt, lff_ret_mp, lff_ret_cp, lff_memcpy. intros until C. intros RC.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F7: memcpy returned: the copy is NUL-terminated (C[len] = 0); on to open(C, O_RDONLY | O_NOFOLLOW |
    O_NONBLOCK) for the data. *)
Definition lff_f7_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (xb : byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P C E : Z),
    0 < C -> E = C + N -> E < 2 ^ 64 -> 0 <= N ->
    rw_cells psegs m E [C1 xb] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lff_ret_o1) sp gp tp t0 t1 t2 (wz E) (wz P) (wz C) (wz lff_oflags) a2 a3 a4 a5 a6 a7
                               (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lff_open) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' E [C1 (Z_to_bv 8 0)]
                 /\ munch [(E, E + 1)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) (wz P) a0 a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lff_ret_cp) fc None m (seg_rom psegs)).

Theorem lff_f7_proof : lff_f7_stmt.
Proof.
  unfold lff_f7_stmt, lff_ret_cp, lff_ret_o1, lff_open, lff_oflags. intros until E.
  intros RC EQ RE RN CB MI.
  pose proof (munch_refl [(E, E + 1)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. rewrite <- EQ. zstep.
  change (le1 (wz 0)) with [Z_to_bv 8 0]. mem_after_store.
  do 4 zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment F8f: the first open failed (fd < 0): on to free(the path copy). *)
Definition lff_f8f_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (C FD0 : Z),
    - 2 ^ 31 <= FD0 < 0 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_fpx) sp gp tp t0 t1 t2 s0 s1 (wz C) a1 a2 a3 a4 a5 a6 a7
                               (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lff_free) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz FD0) a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lff_ret_o1) fc None m (seg_rom psegs)).

Theorem lff_f8f_proof : lff_f8f_stmt.
Proof.
  unfold lff_f8f_stmt, lff_ret_o1, lff_ret_fpx, lff_free. intros until FD0. intros RF.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F8c: the first open gave the data's descriptor FD0 >= 0: s0 = FD0; on to fstat(FD0, &st),
    &st = sp + 456. *)
Definition lff_f8c_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (C FD0 : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 -> 0 <= FD0 < 2 ^ 31 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_s1) sp gp tp t0 t1 t2 (wz FD0) s1 (wz FD0) (wz (bv_unsigned sp + 456))
                               a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lff_fstat) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz FD0) a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lff_ret_o1) fc None m (seg_rom psegs)).

Theorem lff_f8c_proof : lff_f8c_stmt.
Proof.
  unfold lff_f8c_stmt, lff_ret_o1, lff_ret_s1, lff_fstat. intros until FD0. intros SP0 SP1 RF.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F9e: the first fstat failed (non-zero): on to close(FD0). *)
Definition lff_f9e_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD0 R : Z),
    R <> 0 -> - 2 ^ 31 <= R < 2 ^ 31 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_cx) sp gp tp t0 t1 t2 (wz FD0) s1 (wz FD0) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lff_close) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz FD0) s1 (wz R) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lff_ret_s1) fc None m (seg_rom psegs)).

Theorem lff_f9e_proof : lff_f9e_stmt.
Proof.
  unfold lff_f9e_stmt, lff_ret_s1, lff_ret_cx, lff_close. intros until R. intros RR RR2.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F9n: the first fstat answered 0, and st_mode (sp + 472) is not a regular file: on to close(FD0). *)
Definition lff_f9n_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD0 MODE : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp + 472) [C4 (wz MODE)] -> 0 <= MODE < 2 ^ 32 -> lff_isreg MODE = false ->
    evt psegs (fun ms' => exists a1' : word,
                 ms' = MS (mkR (wz lff_ret_cx) sp gp tp t0 t1 t2 (wz FD0) s1 (wz FD0) a1' a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lff_close) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz FD0) s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lff_ret_s1) fc None m (seg_rom psegs)).

Theorem lff_f9n_proof : lff_f9n_stmt.
Proof.
  unfold lff_f9n_stmt, lff_ret_s1, lff_ret_cx, lff_close, lff_isreg. intros until MODE. intros SP0 SP1 CM RM NR.
  apply Z.eqb_neq in NR.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 5 zstep. if_cases KB; zify_cond KB; rewrite (lff_zx32 MODE RM) in KB; [|exfalso; lia].
  do 2 zstep.
  apply evt_done. eexists. reflexivity.
Qed.

(** Segment F9o: the first fstat answered a regular file: on to open(C, O_RDONLY | O_NOFOLLOW | O_NONBLOCK) again
    for the expected bytes. *)
Definition lff_f9o_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (C FD0 MODE : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp + 472) [C4 (wz MODE)] -> 0 <= MODE < 2 ^ 32 -> lff_isreg MODE = true ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_o2) sp gp tp t0 t1 t2 (wz FD0) s1 (wz C) (wz lff_oflags) a2 a3 a4 a5 a6 a7
                               (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lff_open) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz FD0) s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lff_ret_s1) fc None m (seg_rom psegs)).

Theorem lff_f9o_proof : lff_f9o_stmt.
Proof.
  unfold lff_f9o_stmt, lff_ret_s1, lff_ret_o2, lff_open, lff_oflags, lff_isreg. intros until MODE.
  intros SP0 SP1 CM RM IR. apply Z.eqb_eq in IR.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 5 zstep. if_cases KB; zify_cond KB; rewrite (lff_zx32 MODE RM) in KB; [exfalso; lia|].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F10: close(FD0) returned (an fstat check failed): on to free(the path copy). *)
Definition lff_f10_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (C : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_fpx) sp gp tp t0 t1 t2 s0 s1 (wz C) a1 a2 a3 a4 a5 a6 a7
                               (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lff_free) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lff_ret_cx) fc None m (seg_rom psegs)).

Theorem lff_f10_proof : lff_f10_stmt.
Proof.
  unfold lff_f10_stmt, lff_ret_cx, lff_ret_fpx, lff_free. intros until C.
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F10r / F26: a free (the path copy, an early exit) or a close (the cleanup's last, or after the second
    open failed) returned: LLVMFuzzerTestOneInput returns 0.  Two return sites, one statement each. *)
Definition lff_f10r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x : word) (jk : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (lff_frame rax s0x s1x s2x s3x s4x s5x s6x s7x s8x jk) ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 992)) gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 992))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lff_ret_fpx) fc None m (seg_rom psegs)).

Theorem lff_f10r_proof : lff_f10r_stmt.
Proof.
  unfold lff_f10r_stmt, lff_ret_fpx, U_rt_entry_plan.lf_saved. intros until lo.
  intros ST LO FR MI. cbn [app] in FR.
  do 14 zstep.
  release_frame FR ST (bv_unsigned sp + 992).
  apply evt_done. split; [reflexivity | exact ST].
Qed.

Definition lff_f26_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x : word) (jk : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (lff_frame rax s0x s1x s2x s3x s4x s5x s6x s7x s8x jk) ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 992)) gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 992))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lff_ret_cl) fc None m (seg_rom psegs)).

Theorem lff_f26_proof : lff_f26_stmt.
Proof.
  unfold lff_f26_stmt, lff_ret_cl, U_rt_entry_plan.lf_saved. intros until lo.
  intros ST LO FR MI. cbn [app] in FR.
  do 14 zstep.
  release_frame FR ST (bv_unsigned sp + 992).
  apply evt_done. split; [reflexivity | exact ST].
Qed.

(** Segment F11: the second open returned FD1: s1 = FD1; on to free(the path copy). *)
Definition lff_f11_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (C FD1 : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_fp) sp gp tp t0 t1 t2 s0 (wz FD1) (wz C) a1 a2 a3 a4 a5 a6 a7
                               (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lff_free) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz FD1) a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lff_ret_o2) fc None m (seg_rom psegs)).

Theorem lff_f11_proof : lff_f11_stmt.
Proof.
  unfold lff_f11_stmt, lff_ret_o2, lff_ret_fp, lff_free. intros until FD1.
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F12x: the path copy is freed and the second open had failed (FD1 < 0): on to close(FD0). *)
Definition lff_f12x_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD0 FD1 : Z),
    - 2 ^ 31 <= FD1 < 0 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_cl) sp gp tp t0 t1 t2 (wz FD0) (wz FD1) (wz FD0) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lff_close) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz FD0) (wz FD1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lff_ret_fp) fc None m (seg_rom psegs)).

Theorem lff_f12x_proof : lff_f12x_stmt.
Proof.
  unfold lff_f12x_stmt, lff_ret_fp, lff_ret_cl, lff_close. intros until FD1. intros RF.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F12f: the path copy is freed and both descriptors are open: on to fstat(FD1, &st). *)
Definition lff_f12f_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD0 FD1 : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 -> 0 <= FD1 < 2 ^ 31 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_s2) sp gp tp t0 t1 t2 (wz FD0) (wz FD1) (wz FD1) (wz (bv_unsigned sp + 456))
                               a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lff_fstat) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz FD0) (wz FD1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lff_ret_fp) fc None m (seg_rom psegs)).

Theorem lff_f12f_proof : lff_f12f_stmt.
Proof.
  unfold lff_f12f_stmt, lff_ret_fp, lff_ret_s2, lff_fstat. intros until FD1. intros SP0 SP1 RF.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F13e: the second fstat failed (non-zero): on to close(FD0), then close(FD1) (F25). *)
Definition lff_f13e_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD0 R : Z),
    R <> 0 -> - 2 ^ 31 <= R < 2 ^ 31 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_c0) sp gp tp t0 t1 t2 (wz FD0) s1 (wz FD0) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lff_close) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz FD0) s1 (wz R) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lff_ret_s2) fc None m (seg_rom psegs)).

Theorem lff_f13e_proof : lff_f13e_stmt.
Proof.
  unfold lff_f13e_stmt, lff_ret_s2, lff_ret_c0, lff_close. intros until R. intros RR RR2.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F13n: the second fstat answered 0 and st_mode is not a regular file: on to close(FD0). *)
Definition lff_f13n_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD0 MODE : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp + 472) [C4 (wz MODE)] -> 0 <= MODE < 2 ^ 32 -> lff_isreg MODE = false ->
    evt psegs (fun ms' => exists a1' : word,
                 ms' = MS (mkR (wz lff_ret_c0) sp gp tp t0 t1 t2 (wz FD0) s1 (wz FD0) a1' a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lff_close) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz FD0) s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lff_ret_s2) fc None m (seg_rom psegs)).

Theorem lff_f13n_proof : lff_f13n_stmt.
Proof.
  unfold lff_f13n_stmt, lff_ret_s2, lff_ret_c0, lff_close, lff_isreg. intros until MODE. intros SP0 SP1 CM RM NR.
  apply Z.eqb_neq in NR.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 5 zstep. if_cases KB; zify_cond KB; rewrite (lff_zx32 MODE RM) in KB; [|exfalso; lia].
  do 2 zstep.
  apply evt_done. eexists. reflexivity.
Qed.

(** Segment F13r: the second fstat answered a regular file: on to run_init(&r, &plan), &r = sp + 592,
    &plan = sp + 8. *)
Definition lff_f13r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD0 MODE : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp + 472) [C4 (wz MODE)] -> 0 <= MODE < 2 ^ 32 -> lff_isreg MODE = true ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_ri) sp gp tp t0 t1 t2 (wz FD0) s1 (wz (bv_unsigned sp + 592))
                               (wz (bv_unsigned sp + 8)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz run_init_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz FD0) s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lff_ret_s2) fc None m (seg_rom psegs)).

Theorem lff_f13r_proof : lff_f13r_stmt.
Proof.
  unfold lff_f13r_stmt, lff_ret_s2, lff_ret_ri, run_init_entry, lff_isreg. intros until MODE.
  intros SP0 SP1 CM RM IR. apply Z.eqb_eq in IR.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 5 zstep. if_cases KB; zify_cond KB; rewrite (lff_zx32 MODE RM) in KB; [exfalso; lia|].
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** ** The run *)

(** Segment F14: run_init returned: on to malloc(65536) for the read buffer. *)
Definition lff_f14_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_mb) sp gp tp t0 t1 t2 s0 s1 (wz 65536) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lff_malloc) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lff_ret_ri) fc None m (seg_rom psegs)).

Theorem lff_f14_proof : lff_f14_stmt.
Proof.
  unfold lff_f14_stmt, lff_ret_ri, lff_ret_mb, lff_malloc. intros until m.
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F15: malloc returned the read buffer BUF (not NULL): s2 = BUF, r.efd = FD1 (sp + 880); on to
    malloc(65536) for the expected-bytes buffer. *)
Definition lff_f15_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 xe : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD1 BUF : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    rw_cells psegs m (bv_unsigned sp + 880) [C4 xe] -> 0 <= FD1 < 2 ^ 31 -> 0 < BUF < 2 ^ 64 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lff_ret_me) sp gp tp t0 t1 t2 s0 (wz FD1) (wz 65536) a1 a2 a3 a4 a5 a6 a7
                               (wz BUF) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lff_malloc) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp + 880) [C4 (wz FD1)]
                 /\ munch [(bv_unsigned sp + 880, bv_unsigned sp + 884)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz FD1) (wz BUF) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lff_ret_mb) fc None m (seg_rom psegs)).

Theorem lff_f15_proof : lff_f15_stmt.
Proof.
  unfold lff_f15_stmt, lff_ret_mb, lff_ret_me, lff_malloc. intros until BUF.
  intros SP0 SP1 CE RF RB MI.
  pose proof (munch_refl [(bv_unsigned sp + 880, bv_unsigned sp + 884)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 4 zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment F16: malloc returned the expected-bytes buffer EBUF (not NULL): r.ebuf = EBUF (sp + 888), k = 0,
    total = 0; the loop's first read: on to read(FD0, BUF, d[0].in).  s4 = &d[0] = sp + 56 (the plan part's). *)
Definition lff_f16_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 xe : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD0 FD1 BUF EBUF ND DIN : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    rw_cells psegs m (bv_unsigned sp + 888) [C8 xe] ->
    ro_cells psegs m (bv_unsigned sp + 44) [C4 (wz ND)] -> ro_cells psegs m (bv_unsigned sp + 56) [C8 (wz DIN)] ->
    1 <= ND <= 8 -> 0 < EBUF < 2 ^ 64 -> 0 <= DIN < 2 ^ 64 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lff_ret_rd) sp gp tp t0 t1 t2 (wz FD0) (wz FD1) (wz FD0) (wz BUF) (wz DIN) a3 a4 a5
                               a6 a7 (wz BUF) (wz 0) (wz (bv_unsigned sp + 56)) (wz 0) (wz (bv_unsigned sp + 56))
                               s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lff_read) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp + 888) [C8 (wz EBUF)]
                 /\ munch [(bv_unsigned sp + 888, bv_unsigned sp + 896)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz FD0) (wz FD1) (wz EBUF) a1 a2 a3 a4 a5 a6 a7 (wz BUF) s3
               (wz (bv_unsigned sp + 56)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lff_ret_me) fc None m (seg_rom psegs)).

Theorem lff_f16_proof : lff_f16_stmt.
Proof.
  unfold lff_f16_stmt, lff_ret_me, lff_ret_rd, lff_read. intros until DIN.
  intros SP0 SP1 CE CND CDI RND RE RDI MI.
  pose proof (munch_refl [(bv_unsigned sp + 888, bv_unsigned sp + 896)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 3 zstep.
  do 5 zstep.
  rewrite (U_inflate_call.ic_remu_zx32 0 ND) by lia.
  rewrite (U_inflate_call.ic_times24 (0 mod ND)) by (rewrite Z.mod_0_l by lia; lia).
  rewrite (Z.mod_0_l ND) by lia. rewrite Z.mul_0_r.
  zstep. rewrite ?Z.add_0_r.
  do 4 zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment F17e: the loop's read failed (< 0): on to run_end(&r, 0), the cleanup. *)
Definition lff_f17e_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (NR : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 -> - 2 ^ 63 <= NR < 0 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_re) sp gp tp t0 t1 t2 s0 s1 (wz (bv_unsigned sp + 592)) (wz 0) a2 a3 a4 a5
                               a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz run_end_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz NR) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lff_ret_rd) fc None m (seg_rom psegs)).

Theorem lff_f17e_proof : lff_f17e_stmt.
Proof.
  unfold lff_f17e_stmt, lff_ret_rd, lff_ret_re, run_end_entry. intros until NR. intros SP0 SP1 RN.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F17z: the loop's read hit EOF (0 bytes): the closing step, on to
    deflate_step(&r, BUF, 0, Z_FINISH, d[k % nd].out).  [Q] = s6 = &d[k % nd]. *)
Definition lff_f17z_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (BUF Q DIN DOUT DFL : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    ro_cells psegs m Q [C8 (wz DIN); C8 (wz DOUT); C4 (wz DFL)] -> 0 <= DOUT < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_dsf) sp gp tp t0 t1 t2 s0 s1 (wz (bv_unsigned sp + 592)) (wz BUF) (wz 0)
                               (wz 4) (wz DOUT) a5 a6 a7 (wz BUF) s3 s4 s5 (wz Q) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz deflate_step_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz BUF) s3 s4 s5 (wz Q) s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lff_ret_rd) fc None m (seg_rom psegs)).

Theorem lff_f17z_proof : lff_f17z_stmt.
Proof.
  unfold lff_f17z_stmt, lff_ret_rd, lff_ret_dsf, deflate_step_entry. intros until DFL.
  intros SP0 SP1 CQ RDO.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [|exfalso; lia].
  do 5 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F17p: the loop's read gave NR > 0 bytes: total += NR (uLong, so mod 2^64: the register is
    [wz (NR + TOT)]); on to deflate_step(&r, BUF, NR, d[k % nd].flush, d[k % nd].out). *)
Definition lff_f17p_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (BUF TOT NR Q DIN DOUT DFL : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    ro_cells psegs m Q [C8 (wz DIN); C8 (wz DOUT); C4 (wz DFL)] -> 0 <= DOUT < 2 ^ 64 -> 0 <= DFL < 2 ^ 31 ->
    0 < NR < 2 ^ 63 -> 0 <= TOT < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_ds) sp gp tp t0 t1 t2 s0 s1 (wz (bv_unsigned sp + 592)) (wz BUF) (wz NR)
                               (wz DFL) (wz DOUT) a5 a6 a7 (wz BUF) (wz (NR + TOT)) s4 s5 (wz Q) s7 s8 s9 s10 s11
                               t3 t4 t5 t6)
                          F (wz deflate_step_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz NR) a1 a2 a3 a4 a5 a6 a7 (wz BUF) (wz TOT) s4 s5 (wz Q) s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lff_ret_rd) fc None m (seg_rom psegs)).

Theorem lff_f17p_proof : lff_f17p_stmt.
Proof.
  unfold lff_f17p_stmt, lff_ret_rd, lff_ret_ds, deflate_step_entry. intros until DFL.
  intros SP0 SP1 CQ RDO RDF RNR RT.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  do 6 zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  apply evt_done. reflexivity.
Qed.

(** Segment F18l: the loop's deflate_step returned 0 (go on): k + 1 (unsigned long, so mod 2^64); the next read:
    on to read(FD0, BUF, d[((k + 1) mod 2^64) mod nd].in). *)
Definition lff_f18l_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD0 FD1 BUF K ND Q DIN : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp + 44) [C4 (wz ND)] -> 1 <= ND <= 8 -> 0 <= K < 2 ^ 64 ->
    Q = bv_unsigned sp + 56 + 24 * (((K + 1) mod 2 ^ 64) mod ND) ->
    ro_cells psegs m Q [C8 (wz DIN)] -> 0 <= DIN < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_rd) sp gp tp t0 t1 t2 (wz FD0) (wz FD1) (wz FD0) (wz BUF) (wz DIN) a3 a4 a5
                               a6 a7 (wz BUF) s3 (wz (bv_unsigned sp + 56)) (wz (K + 1)) (wz Q) s7 s8 s9 s10 s11
                               t3 t4 t5 t6)
                          F (wz lff_read) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz FD0) (wz FD1) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz BUF) s3
               (wz (bv_unsigned sp + 56)) (wz K) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lff_ret_ds) fc None m (seg_rom psegs)).

Theorem lff_f18l_proof : lff_f18l_stmt.
Proof.
  unfold lff_f18l_stmt, lff_ret_ds, lff_ret_rd, lff_read. intros until DIN.
  intros SP0 SP1 CND RND RK EQ CQ RDI.
  pose proof (Z.mod_pos_bound (K + 1) (2 ^ 64) ltac:(lia)) as RW.
  set (W := (K + 1) mod 2 ^ 64) in *.
  assert (EW : wz (K + 1) = wz W) by (unfold W; symmetry; apply lff_wz_mod).
  clearbody W.
  pose proof (Z.mod_pos_bound W ND ltac:(lia)) as RJ.
  zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 5 zstep.
  rewrite EW.
  rewrite (U_inflate_call.ic_remu_zx32 W ND) by lia.
  rewrite (U_inflate_call.ic_times24 (W mod ND)) by lia.
  zstep. rewrite <- EQ.
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F18e: the loop's deflate_step returned non-zero (stop): on to run_end(&r, 0), the cleanup. *)
Definition lff_f18e_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (K G : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 -> 0 <= K < 2 ^ 64 -> G <> 0 -> - 2 ^ 31 <= G < 2 ^ 31 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_re) sp gp tp t0 t1 t2 s0 s1 (wz (bv_unsigned sp + 592)) (wz 0) a2 a3 a4 a5
                               a6 a7 s2 s3 s4 (wz (K + 1)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz run_end_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz G) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz K) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lff_ret_ds) fc None m (seg_rom psegs)).

Theorem lff_f18e_proof : lff_f18e_stmt.
Proof.
  unfold lff_f18e_stmt, lff_ret_ds, lff_ret_re, run_end_entry. intros until G. intros SP0 SP1 RK RG RG2.
  zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F19s: the closing deflate_step returned 0: on to stream_done(&r, total). *)
Definition lff_f19s_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (TOT : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_sd) sp gp tp t0 t1 t2 s0 s1 (wz (bv_unsigned sp + 592)) (wz TOT) a2 a3 a4 a5
                               a6 a7 s2 (wz TOT) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz stream_done_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 (wz TOT) s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lff_ret_dsf) fc None m (seg_rom psegs)).

Theorem lff_f19s_proof : lff_f19s_stmt.
Proof.
  unfold lff_f19s_stmt, lff_ret_dsf, lff_ret_sd, stream_done_entry. intros until TOT. intros SP0 SP1.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F19e: the closing deflate_step returned non-zero (stop): on to run_end(&r, 0), the cleanup. *)
Definition lff_f19e_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (G : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 -> G <> 0 -> - 2 ^ 31 <= G < 2 ^ 31 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_re) sp gp tp t0 t1 t2 s0 s1 (wz (bv_unsigned sp + 592)) (wz 0) a2 a3 a4 a5
                               a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz run_end_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz G) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lff_ret_dsf) fc None m (seg_rom psegs)).

Theorem lff_f19e_proof : lff_f19e_stmt.
Proof.
  unfold lff_f19e_stmt, lff_ret_dsf, lff_ret_re, run_end_entry. intros until G. intros SP0 SP1 RG RG2.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F20: stream_done returned, and the expected-bytes buffer is used up (e_off = e_have): the EOF check,
    on to read(FD1, EBUF, 65536). *)
Definition lff_f20_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD1 EBUF EH : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp + 888) [C8 (wz EBUF); C8 (wz EH); C8 (wz EH)] ->
    0 <= EBUF < 2 ^ 64 -> 0 <= EH < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_rd2) sp gp tp t0 t1 t2 s0 (wz FD1) (wz FD1) (wz EBUF) (wz 65536) a3 a4 a5
                               a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lff_read) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz FD1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lff_ret_sd) fc None m (seg_rom psegs)).

Theorem lff_f20_proof : lff_f20_stmt.
Proof.
  unfold lff_f20_stmt, lff_ret_sd, lff_ret_rd2, lff_read. intros until EH. intros SP0 SP1 CE RE RH.
  zstep. zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F21: the EOF check's read returned NR <= 0 (no expected byte left over): on to run_end(&r, 1). *)
Definition lff_f21_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (NR : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 -> - 2 ^ 63 <= NR <= 0 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_re) sp gp tp t0 t1 t2 s0 s1 (wz (bv_unsigned sp + 592)) (wz 1) a2 a3 a4 a5
                               a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz run_end_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz NR) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lff_ret_rd2) fc None m (seg_rom psegs)).

Theorem lff_f21_proof : lff_f21_stmt.
Proof.
  unfold lff_f21_stmt, lff_ret_rd2, lff_ret_re, run_end_entry. intros until NR. intros SP0 SP1 RN.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** ** The cleanup (F22 - F25): run_end returned, then free(BUF), free(EBUF), close(FD0), close(FD1); F26 above is
    the return. *)
Definition lff_f22_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (BUF : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_fb) sp gp tp t0 t1 t2 s0 s1 (wz BUF) a1 a2 a3 a4 a5 a6 a7
                               (wz BUF) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lff_free) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz BUF) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lff_ret_re) fc None m (seg_rom psegs)).

Theorem lff_f22_proof : lff_f22_stmt.
Proof.
  unfold lff_f22_stmt, lff_ret_re, lff_ret_fb, lff_free. intros until BUF.
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

Definition lff_f23_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (EBUF : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp + 888) [C8 (wz EBUF)] -> 0 <= EBUF < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_fe) sp gp tp t0 t1 t2 s0 s1 (wz EBUF) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lff_free) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lff_ret_fb) fc None m (seg_rom psegs)).

Theorem lff_f23_proof : lff_f23_stmt.
Proof.
  unfold lff_f23_stmt, lff_ret_fb, lff_ret_fe, lff_free. intros until EBUF. intros SP0 SP1 CE RE.
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

Definition lff_f24_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD0 : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_c0) sp gp tp t0 t1 t2 (wz FD0) s1 (wz FD0) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lff_close) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz FD0) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lff_ret_fe) fc None m (seg_rom psegs)).

Theorem lff_f24_proof : lff_f24_stmt.
Proof.
  unfold lff_f24_stmt, lff_ret_fe, lff_ret_c0, lff_close. intros until FD0.
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

Definition lff_f25_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD1 : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lff_ret_cl) sp gp tp t0 t1 t2 s0 (wz FD1) (wz FD1) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lff_close) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz FD1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lff_ret_c0) fc None m (seg_rom psegs)).

Theorem lff_f25_proof : lff_f25_stmt.
Proof.
  unfold lff_f25_stmt, lff_ret_c0, lff_ret_cl, lff_close. intros until FD1.
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

