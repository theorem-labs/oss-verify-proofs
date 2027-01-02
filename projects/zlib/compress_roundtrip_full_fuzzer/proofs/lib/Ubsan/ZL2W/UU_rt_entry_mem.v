(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* ZL2W/UU_rt_entry_mem.v: LLVMFuzzerTestOneInput.mem's statements for zlib-compress_roundtrip_full_fuzzer-repro-ubsan, written by a STATEMENT unit from the frozen plain file U_rt_entry_mem.v (md5                                 ).
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
   Every segment Theorem is proved (Qed); the owner reviews and freezes the file.
           (          ,              group A): PORTED to the v6 harness (the release build; image
   Tgt_compress_roundtrip_full_fuzzer_ubsan).  The v6 whole-file code has the same instructions as before; only the
   stack offsets moved (frame 896 -> 1008: uncompress2's dlen at sp+456 and slen at sp+584 with the file mode's
   struct stat between them, the rt_run at sp+592, the plan at sp+8).  W4 / W5c / W5z take the plain twin's v6 cell
   shape (the 120 bytes [J] between dlen and slen).  Every program point is written as symbol + offset of the v6 UBSan
   build (ZL2W/RtSymsU; [symaddr] elaborates to the number). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Core.ZL2W.U_rt_u16 Core.ZL2W.U_rt_u16c Core.ZL2W.U_rt_piece Core.ZL2W.U_run_init Core.ZL2W.U_inflate_call
  Core.ZL2W.U_cells_conv Core.ZL2W.U_deflate_step Core.ZL2W.U_rt_entry_plan Core.ZL2W.U_rt_entry_mem
  Core.ZL2W.UU_rt_cur Ubsan.ZL2W.UU_rt_alloc Core.ZL2W.UU_run_init Core.ZL2W.UU_inflate_call
  Ubsan.ZL2W.UU_deflate_step Ubsan.ZL2W.UU_stream_done Ubsan.ZL2W.UU_run_end.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtSymsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageU.rtu_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation symaddr x := ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).

(** UBSan build: rt_xmalloc (rt_xmalloc+0x0) stands where the plain image calls malloc (it aborts on NULL itself, so
    no NULL arm here); the trap arms [unimp] (LLVMFuzzerTestOneInput+0x634) and [jal abort] (+0x66c) are excluded by
    the premises (each guard's condition is spelled out in the segment).  Register map of the loop: s0 = len,
    s1 = data, s2 = flush, s3 = k, s4 = sp + 56 (the d[] table), s5 = ~s4, s6 = off, s7 = finished, s8 = 9,
    s9 = (data <> 0), s10 = 4. *)
Definition lmu_compress2 : Z := symaddr (RtSymsU.s_compress2 + 0x0).
Definition lmu_uncompress2 : Z := symaddr (RtSymsU.s_uncompress2 + 0x0).
Definition lmu_memcmp : Z := symaddr (RtSymsU.s_bcmp + 0x0).
Definition lmu_ret_cb : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x240).   (* after jal compressBound *)
Definition lmu_ret_m1 : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x248).   (* after the first jal rt_xmalloc *)
Definition lmu_ret_c2 : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x264).   (* after jal compress2 *)
Definition lmu_ret_m2 : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x270).   (* after the second jal rt_xmalloc *)
Definition lmu_ret_u2 : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x294).   (* after jal uncompress2 *)
Definition lmu_ret_mc : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x2c0).   (* after jal bcmp (memcmp) *)
Definition lmu_ret_f1 : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x2cc).   (* after the first jal free *)
Definition lmu_ret_f2 : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x2d4).   (* after the second jal free *)
Definition lmu_ret_ri : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x2e4).   (* after jal run_init *)
Definition lmu_ret_ds : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x384).   (* after the loop's jal deflate_step *)
Definition lmu_ret_dsf : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x3f0).  (* after the closing jal deflate_step *)
Definition lmu_ret_sd : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x3fc).   (* after jal stream_done *)
Definition lmu_ret_re : Z := symaddr (RtSymsU.s_LLVMFuzzerTestOneInput + 0x410).   (* after jal run_end *)

(** the d[] table's base (s4) and its overflow guard (s5 = ~s4) *)
Definition lmu_s4 (sp : word) : Z := bv_unsigned sp + 56.
Definition lmu_s5 (sp : word) : Z := 2 ^ 64 - 1 - (bv_unsigned sp + 56).

Definition lmu_piece (N OFF DIN : Z) : Z := Z.min (N - OFF) DIN.
Definition lmu_flush (FLAST N OFF DIN DFL : Z) : Z :=
  if negb (FLAST =? 0) && (lmu_piece N OFF DIN + OFF =? N) then 4 else DFL.
Definition lmu_s6 (FLUSH S6 : Z) : Z := if FLUSH =? 4 then 1 else S6.

(** the saved registers, low address first: s10 .. s0, ra (sp+912 .. sp+1000) *)
Definition lmu_saved (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : word) : list cell :=
  [C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** Segment W1: compressBound returned [B]: s3 = B; on to rt_xmalloc(B) (a0 = B). *)
Definition lmu_w1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P B : Z),
    0 <= B < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lmu_ret_m1) sp gp tp t0 t1 t2 (wz N) (wz P) (wz B) a1 a2 a3 a4 a5
                               a6 a7 s2 (wz B) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_xmalloc_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) (wz P) (wz B) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lmu_ret_cb) fc None m (seg_rom psegs)).

Theorem lmu_w1_proof : lmu_w1_stmt.
Proof.
  unfold lmu_w1_stmt, lmu_ret_cb, lmu_ret_m1, rtu_xmalloc_entry. intros until B. intros RB.
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment W2: rt_xmalloc returned the compressed buffer [C] (not NULL): s2 = C, destLen = B at sp+592; on to
    compress2(C, &destLen, data, len, level). *)
Definition lmu_w2_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 xd : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P B C LV : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp + 8) [C4 (wz LV)] -> - 2 ^ 31 <= LV < 2 ^ 31 ->
    rw_cells psegs m (bv_unsigned sp + 592) [C8 xd] ->
    0 <= B < 2 ^ 64 -> 0 < C < 2 ^ 64 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lmu_ret_c2) sp gp tp t0 t1 t2 (wz N) (wz P) (wz C) (wz (bv_unsigned sp + 592)) (wz P)
                               (wz N) (wz LV) a5 a6 a7 (wz C) (wz B) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lmu_compress2) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp + 592) [C8 (wz B)]
                 /\ munch [(bv_unsigned sp + 592, bv_unsigned sp + 600)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) (wz P) (wz C) a1 a2 a3 a4 a5 a6 a7 s2 (wz B) s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lmu_ret_m1) fc None m (seg_rom psegs)).

Theorem lmu_w2_proof : lmu_w2_stmt.
Proof.
  unfold lmu_w2_stmt, lmu_ret_m1, lmu_ret_c2, lmu_compress2. intros until LV.
  intros SP0 SP1 CLV RLV CD RB RC MI.
  pose proof (munch_refl [(bv_unsigned sp + 592, bv_unsigned sp + 600)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 7 zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment W3: compress2 returned Z_OK (a0 = 0; a nonzero answer goes to abort): on to rt_xmalloc(len). *)
Definition lmu_w3_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P : Z),
    0 <= N < 2 ^ 63 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lmu_ret_m2) sp gp tp t0 t1 t2 (wz N) (wz P) (wz N) a1 a2 a3 a4 a5
                               a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_xmalloc_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) (wz P) (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lmu_ret_c2) fc None m (seg_rom psegs)).

Theorem lmu_w3_proof : lmu_w3_stmt.
Proof.
  unfold lmu_w3_stmt, lmu_ret_c2, lmu_ret_m2, rtu_xmalloc_entry. intros until P. intros RN.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment W4: rt_xmalloc returned the uncompressed buffer [U]: s3 = U, dlen = len (sp+456) and slen = the
    compressed length CL (sp+584, read from sp+592); on to uncompress2(U, &dlen, C, &slen).  The 120 bytes [J]
    between them (the file mode's struct stat) are not touched. *)
Definition lmu_w4_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x464 x472 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P C U CL : Z) (J : list byte),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    rw_cells psegs m (bv_unsigned sp + 456) [C8 x472; CB 120 J; C8 x464; C8 (wz CL)] ->
    0 <= N < 2 ^ 64 -> 0 < U < 2 ^ 64 -> 0 <= CL < 2 ^ 64 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lmu_ret_u2) sp gp tp t0 t1 t2 (wz N) (wz P) (wz U) (wz (bv_unsigned sp + 456)) (wz C)
                               (wz (bv_unsigned sp + 584)) a4 a5 a6 a7 (wz C) (wz U) s4 s5 s6 s7 s8 s9 s10 s11
                               t3 t4 t5 t6)
                          F (wz lmu_uncompress2) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp + 456) [C8 (wz N); CB 120 J; C8 (wz CL); C8 (wz CL)]
                 /\ munch [(bv_unsigned sp + 456, bv_unsigned sp + 592)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) (wz P) (wz U) a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lmu_ret_m2) fc None m (seg_rom psegs)).

Theorem lmu_w4_proof : lmu_w4_stmt.
Proof.
  unfold lmu_w4_stmt, lmu_ret_m2, lmu_ret_u2, lmu_uncompress2. intros until J.
  intros SP0 SP1 RW RN RU RCL MI.
  pose proof (munch_refl [(bv_unsigned sp + 456, bv_unsigned sp + 592)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 9 zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment W5c: uncompress2 returned Z_OK (a0 = 0) with dlen = len and slen = CL (the two abort guards), len > 0:
    on to memcmp(U, data, len). *)
Definition lmu_w5c_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P U CL : Z) (J : list byte),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp + 456) [C8 (wz N); CB 120 J; C8 (wz CL); C8 (wz CL)] ->
    1 <= N < 2 ^ 64 -> 0 <= CL < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lmu_ret_mc) sp gp tp t0 t1 t2 (wz N) (wz P) (wz U) (wz P) (wz N) a3 a4 a5 a6 a7
                               s2 (wz U) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lmu_memcmp) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) (wz P) (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 (wz U) s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lmu_ret_u2) fc None m (seg_rom psegs)).

Theorem lmu_w5c_proof : lmu_w5c_stmt.
Proof.
  unfold lmu_w5c_stmt, lmu_ret_u2, lmu_ret_mc, lmu_memcmp. intros until J.
  intros SP0 SP1 CLN RN RCL.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. zstep. zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
  zstep. if_cases KD; zify_cond KD; [exfalso; lia|].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment W5z: as W5c with len = 0: no bytes to compare; on to free(U). *)
Definition lmu_w5z_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (P U CL : Z) (J : list byte),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp + 456) [C8 (wz 0); CB 120 J; C8 (wz CL); C8 (wz CL)] -> 0 <= CL < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lmu_ret_f1) sp gp tp t0 t1 t2 (wz 0) (wz P) (wz U) (wz CL) a2 a3 a4 a5 a6 a7
                               s2 (wz U) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_free) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz 0) (wz P) (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 (wz U) s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lmu_ret_u2) fc None m (seg_rom psegs)).

Theorem lmu_w5z_proof : lmu_w5z_stmt.
Proof.
  unfold lmu_w5z_stmt, lmu_ret_u2, lmu_ret_f1, rtu_free. intros until J.
  intros SP0 SP1 CLN RCL.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. zstep. zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
  zstep. if_cases KD; zify_cond KD; [|exfalso; lia].
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment W6: memcmp returned 0 (the round trip is exact): on to free(U). *)
Definition lmu_w6_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P U : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lmu_ret_f1) sp gp tp t0 t1 t2 (wz N) (wz P) (wz U) a1 a2 a3 a4 a5 a6 a7
                               s2 (wz U) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_free) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) (wz P) (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 (wz U) s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lmu_ret_mc) fc None m (seg_rom psegs)).

Theorem lmu_w6_proof : lmu_w6_stmt.
Proof.
  unfold lmu_w6_stmt, lmu_ret_mc, lmu_ret_f1, rtu_free. intros until U.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment W7: the first free returned: on to free(C). *)
Definition lmu_w7_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (C : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lmu_ret_f2) sp gp tp t0 t1 t2 s0 s1 (wz C) a1 a2 a3 a4 a5 a6 a7
                               (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_free) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lmu_ret_f1) fc None m (seg_rom psegs)).

Theorem lmu_w7_proof : lmu_w7_stmt.
Proof.
  unfold lmu_w7_stmt, lmu_ret_f1, lmu_ret_f2, rtu_free. intros until C.
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment W8: the second free returned: s1 = the data pointer reloaded from sp+0; on to run_init(&r, &plan)
    with r at sp+592 and the plan at sp+8. *)
Definition lmu_w8_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (P : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp) [C8 (wz P)] ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lmu_ret_ri) sp gp tp t0 t1 t2 s0 (wz P) (wz (bv_unsigned sp + 592))
                               (wz (bv_unsigned sp + 8)) a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_run_init_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lmu_ret_f2) fc None m (seg_rom psegs)).

Theorem lmu_w8_proof : lmu_w8_stmt.
Proof.
  unfold lmu_w8_stmt, lmu_ret_f2, lmu_ret_ri, rtu_run_init_entry. intros until P. intros SP0 SP1 RP.
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment W9l: run_init returned, len > 0: r.exp = data (sp+856), r.exp_n = len (sp+864); the loop starts
    (k = 0, off = 0, finished = 0, s9 = (data <> 0) = 1: the pointer-arithmetic guard needs data <> 0); its first
    step: on to deflate_step(&r, data, piece, flush, d[0].out). *)
Definition lmu_w9l_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 xe xn : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P ND FLAST DIN DOUT DFL : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    rw_cells psegs m (bv_unsigned sp + 856) [C8 xe; C8 xn] ->
    ro_cells psegs m (bv_unsigned sp + 40) [C4 (wz FLAST); C4 (wz ND)] ->
    ro_cells psegs m (bv_unsigned sp + 56) [C8 (wz DIN); C8 (wz DOUT); C4 (wz DFL)] ->
    1 <= N < 2 ^ 63 -> 1 <= P -> P + N < 2 ^ 64 -> 1 <= ND <= 8 -> 0 <= FLAST <= 1 ->
    0 <= DIN < 2 ^ 64 -> 0 <= DOUT < 2 ^ 64 -> 0 <= DFL < 2 ^ 31 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lmu_ret_ds) sp gp tp t0 t1 t2 (wz N) (wz P) (wz (bv_unsigned sp + 592)) (wz (P + 0))
                               (wz (lmu_piece N 0 DIN)) (wz (lmu_flush FLAST N 0 DIN DFL)) (wz DOUT) a5 a6 a7
                               (wz (lmu_flush FLAST N 0 DIN DFL)) (wz 0) (wz (lmu_s4 sp)) (wz (lmu_s5 sp))
                               (wz (lmu_piece N 0 DIN + 0)) (wz 0) (wz 9) (wz 1) (wz 4) s11 t3 t4 t5 t6)
                          F (wz rtu_deflate_step_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp + 856) [C8 (wz P); C8 (wz N)]
                 /\ munch [(bv_unsigned sp + 856, bv_unsigned sp + 872)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) (wz P) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz (lmu_s4 sp)) (wz (lmu_s5 sp)) s6 s7
               s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lmu_ret_ri) fc None m (seg_rom psegs)).

Theorem lmu_w9l_proof : lmu_w9l_stmt.
Proof.
  unfold lmu_w9l_stmt, lmu_ret_ri, lmu_ret_ds, rtu_deflate_step_entry. intros until DFL.
  intros SP0 SP1 RW RF RD RN RP RPN RND RFL RDI RDO RDF MI.
  replace (bv_unsigned sp + 56) with (lmu_s4 sp) in RD by (unfold lmu_s4; lia).
  assert (E4 : lmu_s4 sp = bv_unsigned sp + 56) by (unfold lmu_s4; lia).
  assert (R0 : mul_div M_REMU (wz 0) (wz ND) = wz 0).
  { rewrite <- (Z_to_bv_bv_unsigned (mul_div M_REMU (wz 0) (wz ND))).
    rewrite (U_rt_piece.remu_val 0 ND) by lia. rewrite Z.mod_0_l by lia. reflexivity. }
  pose proof (munch_refl [(bv_unsigned sp + 856, bv_unsigned sp + 872)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  U_run_init.zsl. U_run_init.zsl. zstep. if_cases KS; zify_cond KS; [exfalso; lia|].
  do 5 zstep.
  zstep. rewrite ?U_inflate_call.ic_zx32_small by lia. zstep. rewrite ?bv_eqb_wz by lia.
  if_cases KC; zify_cond KC; [exfalso; lia|].
  zstep. rewrite R0.
  zstep. if_cases KD; zify_cond KD; [exfalso; lia|].
  do 3 zstep. zstep. if_cases KE; zify_cond KE; [exfalso; lia|].
  zstep. zstep. if_cases KF; zify_cond KF; [exfalso; lia|].
  zstep. zstep. zstep.
  assert (HX : Z.lxor (Z.b2z (0 <? P)) (Z.b2z (0 + P <? 1)) = 1).
  { destruct (0 <? P) eqn:E1; destruct (0 + P <? 1) eqn:E2; cbn [Z.b2z].
    - exfalso; apply Z.ltb_lt in E2; lia.
    - reflexivity.
    - exfalso; apply Z.ltb_ge in E1; lia.
    - exfalso; apply Z.ltb_ge in E1; lia. }
  rewrite HX. if_cases KG; zify_cond KG; [exfalso; lia|].
  assert (HPA : N - 0 < DIN -> lmu_piece N 0 DIN = N) by (intro; unfold lmu_piece; lia).
  assert (HPB : DIN <= N - 0 -> lmu_piece N 0 DIN = DIN) by (intro; unfold lmu_piece; lia).
  assert (HFt : FLAST <> 0 -> lmu_piece N 0 DIN + 0 = N -> lmu_flush FLAST N 0 DIN DFL = 4).
  { intros H1 H2. unfold lmu_flush.
    destruct (FLAST =? 0) eqn:E1; [apply Z.eqb_eq in E1; lia|].
    destruct (lmu_piece N 0 DIN + 0 =? N) eqn:E2; [reflexivity | apply Z.eqb_neq in E2; lia]. }
  assert (HFf : (FLAST = 0 \/ lmu_piece N 0 DIN + 0 <> N) -> lmu_flush FLAST N 0 DIN DFL = DFL).
  { intros H1. unfold lmu_flush.
    destruct (FLAST =? 0) eqn:E1; [reflexivity|].
    destruct (lmu_piece N 0 DIN + 0 =? N) eqn:E2; [apply Z.eqb_eq in E2; apply Z.eqb_neq in E1; lia | reflexivity]. }
  assert (HB : Z.land (Z.b2z (0 <? FLAST)) (Z.b2z (0 <? 1)) = FLAST)
    by (assert (FLAST = 0 \/ FLAST = 1) as [E|E] by lia; rewrite E; reflexivity).
  assert (HS9 : Z.b2z (0 <? P) = 1) by (rewrite (proj2 (Z.ltb_lt 0 P)) by lia; reflexivity).
  assert (HBB : forall x, 0 <= x -> (Z.land (Z.b2z (0 <? FLAST)) (Z.b2z (Z.lxor x N <? 1)) <> 0 <-> (FLAST <> 0 /\ x = N))).
  { intros x Hx.
    assert (Hn : 0 <= Z.lxor x N) by (apply Z.lxor_nonneg; split; intros; lia).
    assert (HF01 : FLAST = 0 \/ FLAST = 1) by lia.
    destruct (Z.eq_dec x N) as [E|E].
    - subst x. rewrite Z.lxor_nilpotent. destruct HF01 as [E0|E0]; rewrite E0; cbn; split; intros H; first [ (exfalso; apply H; reflexivity) | (exfalso; destruct H as [H _]; apply H; reflexivity) | (split; [discriminate|reflexivity]) | (intro H2; discriminate H2) | discriminate | lia ].
    - assert (Hz : Z.lxor x N <> 0) by (intro H; apply E; exact (proj1 (Z.lxor_eq_0_iff _ _) H)).
      rewrite (proj2 (Z.ltb_ge (Z.lxor x N) 1)) by lia. cbn [Z.b2z]. rewrite Z.land_0_r.
      split; [intro H; exfalso; apply H; reflexivity | intros [_ H]; exfalso; apply E; exact H]. }
  do 4 zstep.
  if_cases KH; zify_cond KH.
  - do 9 zstep. if_cases KI; zify_cond KI.
    all: rewrite U_run_init.ri_sx32_small in KI by lia.
    all: rewrite unsigned_lit in KI by lia.
    all: rewrite Z.sub_0_r, Z.lxor_nilpotent in KI.
    all: rewrite HB in KI.
    all: match type of KI with _ = 0 => do 5 zstep | _ => do 4 zstep end.
    all: first [ rewrite (HFt ltac:(lia) ltac:(rewrite HPA; lia)) | rewrite (HFf ltac:(first [lia | rewrite HPA; lia])) ].
    all: rewrite HPA by lia.
    all: rewrite ?Z.sub_0_r, ?Z.add_0_r, ?Z.add_0_l.
    all: rewrite ?HS9.
    all: try rewrite U_run_init.ri_sx32_small by lia.
    all: apply evt_done; eexists; split; [reflexivity|]; split; [eassumption|]; split; [eassumption|]; split; eassumption.
  - do 10 zstep. if_cases KI; zify_cond KI.
    all: rewrite U_run_init.ri_sx32_small in KI by lia.
    all: rewrite unsigned_lit in KI by lia.
    all: try rewrite Z.add_0_r in KI.
    all: match type of KI with
         | _ = 0 => assert (KI' : ~ (FLAST <> 0 /\ DIN = N)) by (rewrite <- (HBB DIN ltac:(lia)); intro H; exact (H KI)); clear KI; rename KI' into KI
         | _ => rewrite (HBB DIN ltac:(lia)) in KI end.
    all: match type of KI with ~ (_ /\ _) => do 5 zstep | _ => do 4 zstep end.
    all: first [ rewrite (HFt ltac:(lia) ltac:(rewrite HPB; lia)) | rewrite (HFf ltac:(first [lia | rewrite HPB; lia])) ].
    all: rewrite HPB by lia.
    all: rewrite ?Z.sub_0_r, ?Z.add_0_r, ?Z.add_0_l.
    all: rewrite ?HS9.
    all: try rewrite U_run_init.ri_sx32_small by lia.
    all: apply evt_done; eexists; split; [reflexivity|]; split; [eassumption|]; split; [eassumption|]; split; eassumption.
Qed.

(** Segment W10l: the loop's deflate_step returned (its answer is not looked at in whole-file mode): finished |=
    (flush = Z_FINISH), k + 1, off = the new offset OFF; data remains (OFF < len): the next step, on to
    deflate_step(&r, data + OFF, piece, flush, d[(k + 1) mod nd].out).  The guards: nd <> 0, (k+1) mod nd < 9,
    the table offset <= s5, data + OFF without overflow and (data <> 0) xor (data + OFF = 0). *)
Definition lmu_w10l_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P K S6 FLUSH OFF ND FLAST Q DIN DOUT DFL : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp + 40) [C4 (wz FLAST); C4 (wz ND)] ->
    Q = bv_unsigned sp + 56 + 24 * ((K + 1) mod ND) ->
    ro_cells psegs m Q [C8 (wz DIN); C8 (wz DOUT); C4 (wz DFL)] ->
    1 <= N < 2 ^ 63 -> 1 <= P -> P + N < 2 ^ 64 -> 1 <= ND <= 8 -> 0 <= FLAST <= 1 ->
    0 <= K < 2 ^ 62 -> 0 <= S6 <= 1 -> 0 <= FLUSH < 2 ^ 31 -> 0 < OFF < N ->
    0 <= DIN < 2 ^ 64 -> 0 <= DOUT < 2 ^ 64 -> 0 <= DFL < 2 ^ 31 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lmu_ret_ds) sp gp tp t0 t1 t2 (wz N) (wz P) (wz (bv_unsigned sp + 592))
                               (wz (P + OFF)) (wz (lmu_piece N OFF DIN)) (wz (lmu_flush FLAST N OFF DIN DFL)) (wz DOUT)
                               a5 a6 a7 (wz (lmu_flush FLAST N OFF DIN DFL)) (wz (K + 1)) (wz (lmu_s4 sp))
                               (wz (lmu_s5 sp)) (wz (lmu_piece N OFF DIN + OFF)) (wz (lmu_s6 FLUSH S6)) (wz 9) (wz 1)
                               (wz 4) s11 t3 t4 t5 t6)
                          F (wz rtu_deflate_step_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) (wz P) a0 a1 a2 a3 a4 a5 a6 a7 (wz FLUSH) (wz K) (wz (lmu_s4 sp))
               (wz (lmu_s5 sp)) (wz OFF) (wz S6) (wz 9) (wz 1) (wz 4) s11 t3 t4 t5 t6)
          F (wz lmu_ret_ds) fc None m (seg_rom psegs)).

Theorem lmu_w10l_proof : lmu_w10l_stmt.
Proof.
  unfold lmu_w10l_stmt, lmu_ret_ds, rtu_deflate_step_entry. intros until DFL.
  intros SP0 SP1 RFN RQ RQC RN RP RPN RNDR RFL RK RS6 RFU ROFF RDI RDO RDF.
  assert (E4 : lmu_s4 sp = bv_unsigned sp + 56) by (unfold lmu_s4; lia).
  rewrite RQ in RQC.
  replace (bv_unsigned sp + 56 + 24 * ((K + 1) mod ND)) with (lmu_s4 sp + 24 * ((K + 1) mod ND)) in RQC
    by (rewrite E4; lia).
  pose proof (Z.mod_pos_bound (K + 1) ND ltac:(lia)) as RJ.
  assert (R1 : mul_div M_REMU (wz (K + 1)) (wz ND) = wz ((K + 1) mod ND)).
  { rewrite <- (Z_to_bv_bv_unsigned (mul_div M_REMU (wz (K + 1)) (wz ND))).
    rewrite (U_rt_piece.remu_val (K + 1) ND) by lia. reflexivity. }
  set (rr := (K + 1) mod ND) in *. clearbody rr.
  assert (RB1 : 0 <= lmu_s4 sp + 24 * rr) by lia.
  assert (RB2 : lmu_s4 sp + 24 * rr + 24 <= 2 ^ 64) by lia.
  assert (HA' : exists A, A = lmu_s4 sp + 24 * rr) by (eexists; reflexivity). destruct HA' as [A HA].
  rewrite <- HA in RQC, RB1, RB2.
  assert (Lo : forall r : Z, 0 <= r < 8 -> (r * 2^5) mod 18446744073709551616 - (r * 2^3) mod 18446744073709551616 = 24 * r)
    by (intros r H; rewrite !Z.mod_small by lia; lia).
  assert (HPA : N - OFF < DIN -> lmu_piece N OFF DIN = N - OFF) by (intro; unfold lmu_piece; lia).
  assert (HPB : DIN <= N - OFF -> lmu_piece N OFF DIN = DIN) by (intro; unfold lmu_piece; lia).
  assert (HFt : FLAST <> 0 -> lmu_piece N OFF DIN + OFF = N -> lmu_flush FLAST N OFF DIN DFL = 4).
  { intros H1 H2. unfold lmu_flush.
    destruct (FLAST =? 0) eqn:E1; [apply Z.eqb_eq in E1; lia|].
    destruct (lmu_piece N OFF DIN + OFF =? N) eqn:E2; [reflexivity | apply Z.eqb_neq in E2; lia]. }
  assert (HFf : (FLAST = 0 \/ lmu_piece N OFF DIN + OFF <> N) -> lmu_flush FLAST N OFF DIN DFL = DFL).
  { intros H1. unfold lmu_flush.
    destruct (FLAST =? 0) eqn:E1; [reflexivity|].
    destruct (lmu_piece N OFF DIN + OFF =? N) eqn:E2; [apply Z.eqb_eq in E2; apply Z.eqb_neq in E1; lia | reflexivity]. }
  assert (HS6a : FLUSH = 4 -> lmu_s6 FLUSH S6 = 1) by (intro H; unfold lmu_s6; rewrite H; reflexivity).
  assert (HS6b : FLUSH <> 4 -> lmu_s6 FLUSH S6 = S6)
    by (intro H; unfold lmu_s6; destruct (FLUSH =? 4) eqn:E; [apply Z.eqb_eq in E; lia | reflexivity]).
  assert (HS9 : Z.b2z (0 <? OFF + P) = 1) by (rewrite (proj2 (Z.ltb_lt 0 (OFF + P))) by lia; reflexivity).
  assert (HBB : forall x, 0 <= x -> (Z.land (Z.b2z (0 <? FLAST)) (Z.b2z (Z.lxor x N <? 1)) <> 0 <-> (FLAST <> 0 /\ x = N))).
  { intros x Hx.
    assert (Hn : 0 <= Z.lxor x N) by (apply Z.lxor_nonneg; split; intros; lia).
    assert (HF01 : FLAST = 0 \/ FLAST = 1) by lia.
    destruct (Z.eq_dec x N) as [E|E].
    - subst x. rewrite Z.lxor_nilpotent. destruct HF01 as [E0|E0]; rewrite E0; cbn; split; intros H; first [ (exfalso; apply H; reflexivity) | (exfalso; destruct H as [H _]; apply H; reflexivity) | (split; [discriminate|reflexivity]) | (intro H2; discriminate H2) | discriminate | lia ].
    - assert (Hz : Z.lxor x N <> 0) by (intro H; apply E; exact (proj1 (Z.lxor_eq_0_iff _ _) H)).
      rewrite (proj2 (Z.ltb_ge (Z.lxor x N) 1)) by lia. cbn [Z.b2z]. rewrite Z.land_0_r.
      split; [intro H; exfalso; apply H; reflexivity | intros [_ H]; exfalso; apply E; exact H]. }
  zstep. if_cases KA; zify_cond KA.
  all: try (match type of KA with _ = 4 => zstep | _ => idtac end).
  all: zstep.
  all: zstep.
  all: (if_cases KB; zify_cond KB; try (exfalso; lia)).
  all: (zstep; rewrite ?U_inflate_call.ic_zx32_small by lia; zstep; rewrite ?bv_eqb_wz by lia;
  if_cases KC; zify_cond KC; try (exfalso; lia);
  zstep; rewrite R1;
  zstep; if_cases KD; zify_cond KD; try (exfalso; lia);
  do 3 zstep; rewrite ?Z.shiftl_mul_pow2 by lia; try rewrite Lo by lia;
  zstep; if_cases KE; try unfold lmu_s5 in KE; zify_cond KE; try (exfalso; lia);
  zstep; zstep; if_cases KF; zify_cond KF; try (exfalso; lia);
  zstep; zstep; zstep;
  assert (HX : Z.lxor 1 (Z.b2z (OFF + P <? 1)) = 1)
    by (destruct (OFF + P <? 1) eqn:E2; [exfalso; apply Z.ltb_lt in E2; lia | reflexivity]);
  rewrite HX; if_cases KG; zify_cond KG; try (exfalso; lia);
  zstep; (try rewrite ?Z.shiftl_mul_pow2 by lia); (try rewrite Lo by lia); (try rewrite <- HA); zstep; zstep; zstep;
  if_cases KH; zify_cond KH;
  [ (do 9 zstep; if_cases KI; zify_cond KI;
  rewrite U_run_init.ri_sx32_small in KI by lia;
  rewrite unsigned_lit in KI by lia;
  (match type of KI with
   | _ = 0 => assert (KI' : ~ (FLAST <> 0 /\ (N - OFF + OFF) = N)) by (rewrite <- (HBB (N - OFF + OFF) ltac:(lia)); intro H; exact (H KI)); clear KI; rename KI' into KI
   | _ => rewrite (HBB (N - OFF + OFF) ltac:(lia)) in KI end);
  (match type of KI with ~ (_ /\ _) => do 5 zstep | _ => do 4 zstep end);
  first [ rewrite (HFt ltac:(lia) ltac:(rewrite HPA; lia)) | rewrite (HFf ltac:(first [lia | rewrite HPA; lia])) ];
  rewrite HPA by lia;
  rewrite ?HS9;
  try rewrite U_run_init.ri_sx32_small by lia;
  first [ rewrite (HS6a ltac:(lia)) | rewrite (HS6b ltac:(lia)) ];
  try replace (OFF + P) with (P + OFF) by lia;
  apply evt_done; reflexivity) | (do 10 zstep; if_cases KI; zify_cond KI;
  rewrite U_run_init.ri_sx32_small in KI by lia;
  rewrite unsigned_lit in KI by lia;
  (match type of KI with
   | _ = 0 => assert (KI' : ~ (FLAST <> 0 /\ (DIN + OFF) = N)) by (rewrite <- (HBB (DIN + OFF) ltac:(lia)); intro H; exact (H KI)); clear KI; rename KI' into KI
   | _ => rewrite (HBB (DIN + OFF) ltac:(lia)) in KI end);
  (match type of KI with ~ (_ /\ _) => do 5 zstep | _ => do 4 zstep end);
  first [ rewrite (HFt ltac:(lia) ltac:(rewrite HPB; lia)) | rewrite (HFf ltac:(first [lia | rewrite HPB; lia])) ];
  rewrite HPB by lia;
  rewrite ?HS9;
  try rewrite U_run_init.ri_sx32_small by lia;
  first [ rewrite (HS6a ltac:(lia)) | rewrite (HS6b ltac:(lia)) ];
  try replace (OFF + P) with (P + OFF) by lia;
  apply evt_done; reflexivity) ]).
Qed.

(** Segment W10f: as W10l with the data used up (OFF = len) and no Z_FINISH sent yet: the closing step, on to
    deflate_step(&r, data + len, 0, Z_FINISH, d[(k + 1) mod nd].out).  (The closing path has no table-offset
    guard; its pointer guard needs data <> 0 as len >= 1.) *)
Definition lmu_w10f_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s8 s9 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P K FLUSH ND DOUT : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp + 44) [C4 (wz ND)] ->
    ro_cells psegs m (bv_unsigned sp + 64 + 24 * ((K + 1) mod ND)) [C8 (wz DOUT)] ->
    1 <= N < 2 ^ 63 -> 1 <= P -> P + N < 2 ^ 64 -> 1 <= ND <= 8 ->
    0 <= K < 2 ^ 62 -> 0 <= FLUSH < 2 ^ 31 -> FLUSH <> 4 -> 0 <= DOUT < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lmu_ret_dsf) sp gp tp t0 t1 t2 (wz N) (wz P) (wz (bv_unsigned sp + 592)) (wz (P + N))
                               (wz 0) (wz 4) (wz DOUT) a5 a6 a7 (wz FLUSH) (wz (K + 1)) (wz (lmu_s4 sp)) s5
                               (wz N) (wz 0) s8 s9 (wz 4) s11 t3 t4 t5 t6)
                          F (wz rtu_deflate_step_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) (wz P) a0 a1 a2 a3 a4 a5 a6 a7 (wz FLUSH) (wz K) (wz (lmu_s4 sp))
               s5 (wz N) (wz 0) s8 s9 (wz 4) s11 t3 t4 t5 t6)
          F (wz lmu_ret_ds) fc None m (seg_rom psegs)).

Theorem lmu_w10f_proof : lmu_w10f_stmt.
Proof.
  unfold lmu_w10f_stmt, lmu_ret_ds, lmu_ret_dsf, rtu_deflate_step_entry. intros until DOUT.
  intros SP0 SP1 RND RO RN RP RPN RNDR RK RFL RFN RDO.
  assert (E4 : lmu_s4 sp = bv_unsigned sp + 56) by (unfold lmu_s4; lia).
  replace (bv_unsigned sp + 64 + 24 * ((K + 1) mod ND)) with (lmu_s4 sp + 24 * ((K + 1) mod ND) + 8) in RO
    by (rewrite E4; lia).
  assert (Lo : forall r : Z, 0 <= r < 8 -> (r * 2^5) mod 18446744073709551616 - (r * 2^3) mod 18446744073709551616 = 24 * r)
    by (intros r H; rewrite !Z.mod_small by lia; lia).
  pose proof (Z.mod_pos_bound (K + 1) ND ltac:(lia)) as RJ.
  assert (R1 : mul_div M_REMU (wz (K + 1)) (wz ND) = wz ((K + 1) mod ND)).
  { rewrite <- (Z_to_bv_bv_unsigned (mul_div M_REMU (wz (K + 1)) (wz ND))).
    rewrite (U_rt_piece.remu_val (K + 1) ND) by lia. reflexivity. }
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. if_cases KC; zify_cond KC; [|exfalso; lia].
  zstep. zstep. if_cases KD; zify_cond KD; [exfalso; lia|].
  zstep. zstep. zstep. zstep.
  assert (HX : Z.lxor (Z.b2z (0 <? P)) (Z.b2z (P + N <? 1)) = 1).
  { destruct (0 <? P) eqn:E1; destruct (P + N <? 1) eqn:E2; cbn [Z.b2z].
    - exfalso; apply Z.ltb_lt in E2; lia.
    - reflexivity.
    - exfalso; apply Z.ltb_ge in E1; lia.
    - exfalso; apply Z.ltb_ge in E1; lia. }
  rewrite HX. if_cases KE; zify_cond KE; [exfalso; lia|].
  zstep. rewrite ?U_inflate_call.ic_zx32_small by lia. zstep. rewrite ?bv_eqb_wz by lia.
  if_cases KF; zify_cond KF; [exfalso; lia|].
  zstep. rewrite R1.
  zstep. zstep. if_cases KG; zify_cond KG; [exfalso; lia|].
  do 4 zstep. rewrite !Z.shiftl_mul_pow2 by lia. rewrite Lo by lia.
  do 5 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment W10s: as W10l with the data used up and Z_FINISH already sent: on to stream_done(&r, len). *)
Definition lmu_w10s_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s8 s9 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P K S6 FLUSH : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    1 <= N < 2 ^ 63 -> 0 <= K < 2 ^ 62 -> 0 <= S6 <= 1 -> 0 <= FLUSH < 2 ^ 31 -> lmu_s6 FLUSH S6 = 1 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lmu_ret_sd) sp gp tp t0 t1 t2 (wz N) (wz P) (wz (bv_unsigned sp + 592)) (wz N)
                               a2 a3 a4 a5 a6 a7 (wz FLUSH) (wz (K + 1)) s4 s5 (wz N) (wz 1) s8 s9 (wz 4)
                               s11 t3 t4 t5 t6)
                          F (wz rtu_stream_done_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) (wz P) a0 a1 a2 a3 a4 a5 a6 a7 (wz FLUSH) (wz K) s4 s5 (wz N) (wz S6)
               s8 s9 (wz 4) s11 t3 t4 t5 t6)
          F (wz lmu_ret_ds) fc None m (seg_rom psegs)).

Theorem lmu_w10s_proof : lmu_w10s_stmt.
Proof.
  unfold lmu_w10s_stmt, lmu_ret_ds, rtu_stream_done_entry. intros until FLUSH.
  intros SP0 SP1 RN RK RS6 RFL HS6.
  destruct (Z.eqb_spec FLUSH 4) as [F4 | F4].
  - subst FLUSH.
    zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
    zstep. zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
    zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
    do 4 zstep.
    apply evt_done. reflexivity.
  - assert (HF : (FLUSH =? 4) = false) by (apply Z.eqb_neq; exact F4).
    unfold lmu_s6 in HS6. rewrite HF in HS6. cbn in HS6. subst S6.
    zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
    zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
    zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
    do 4 zstep.
    apply evt_done. reflexivity.
Qed.

(** Segment W9z: run_init returned, len = 0: r.exp = data, r.exp_n = 0; no loop step; the closing step, on to
    deflate_step(&r, data, 0, Z_FINISH, d[0].out). *)
Definition lmu_w9z_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 xe xn : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (P ND DOUT : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    rw_cells psegs m (bv_unsigned sp + 856) [C8 xe; C8 xn] ->
    ro_cells psegs m (bv_unsigned sp + 44) [C4 (wz ND)] -> ro_cells psegs m (bv_unsigned sp + 64) [C8 (wz DOUT)] ->
    0 <= P < 2 ^ 64 -> 1 <= ND <= 8 -> 0 <= DOUT < 2 ^ 64 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lmu_ret_dsf) sp gp tp t0 t1 t2 (wz 0) (wz P) (wz (bv_unsigned sp + 592)) (wz P)
                               (wz 0) (wz 4) (wz DOUT) a5 a6 a7 s2 (wz 0) (wz (lmu_s4 sp))
                               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_deflate_step_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp + 856) [C8 (wz P); C8 (wz 0)]
                 /\ munch [(bv_unsigned sp + 856, bv_unsigned sp + 872)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz 0) (wz P) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz (lmu_s4 sp)) s5 s6 s7
               s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lmu_ret_ri) fc None m (seg_rom psegs)).

Theorem lmu_w9z_proof : lmu_w9z_stmt.
Proof.
  unfold lmu_w9z_stmt, lmu_ret_ri, lmu_ret_dsf, rtu_deflate_step_entry. intros until DOUT.
  intros SP0 SP1 RW RD RO RP RND RDO MI.
  replace (bv_unsigned sp + 64) with (lmu_s4 sp + 8) in RO by (unfold lmu_s4; lia).
  assert (E4 : lmu_s4 sp = bv_unsigned sp + 56) by (unfold lmu_s4; lia).
  assert (R0 : mul_div M_REMU (wz 0) (wz ND) = wz 0).
  { rewrite <- (Z_to_bv_bv_unsigned (mul_div M_REMU (wz 0) (wz ND))).
    rewrite (U_rt_piece.remu_val 0 ND) by lia. rewrite Z.mod_0_l by lia. reflexivity. }
  pose proof (munch_refl [(bv_unsigned sp + 856, bv_unsigned sp + 872)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  U_run_init.zsl. U_run_init.zsl. zstep. if_cases KS; zify_cond KS; [|exfalso; lia].
  zstep. zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. zstep. zstep.
  assert (HX : Z.lxor (Z.b2z (0 <? P)) (Z.b2z (P <? 1)) = 1).
  { destruct (0 <? P) eqn:E1; destruct (P <? 1) eqn:E2; cbn [Z.b2z].
    - exfalso; apply Z.ltb_lt in E1; apply Z.ltb_lt in E2; lia.
    - reflexivity.
    - reflexivity.
    - exfalso; apply Z.ltb_ge in E1; apply Z.ltb_ge in E2; lia. }
  rewrite HX. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. rewrite ?U_inflate_call.ic_zx32_small by lia. zstep. rewrite ?bv_eqb_wz by lia.
  if_cases KC; zify_cond KC; [exfalso; lia|].
  zstep. rewrite R0.
  zstep. zstep. if_cases KD; zify_cond KD; [exfalso; lia|].
  do 9 zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment W11: the closing deflate_step returned: on to stream_done(&r, len). *)
Definition lmu_w11_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lmu_ret_sd) sp gp tp t0 t1 t2 (wz N) s1 (wz (bv_unsigned sp + 592)) (wz N)
                               a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_stream_done_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lmu_ret_dsf) fc None m (seg_rom psegs)).

Theorem lmu_w11_proof : lmu_w11_stmt.
Proof.
  unfold lmu_w11_stmt, lmu_ret_dsf, lmu_ret_sd, rtu_stream_done_entry. intros until N.
  intros SP0 SP1.
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment W12: stream_done returned, and r.exp_off (sp+872) = len (every expected byte was compared; else abort):
    on to run_end(&r, 1). *)
Definition lmu_w12_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 1008 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp + 872) [C8 (wz N)] -> 0 <= N < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lmu_ret_re) sp gp tp t0 t1 t2 (wz N) s1 (wz (bv_unsigned sp + 592)) (wz 1)
                               a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_run_end_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lmu_ret_sd) fc None m (seg_rom psegs)).

Theorem lmu_w12_proof : lmu_w12_stmt.
Proof.
  unfold lmu_w12_stmt, lmu_ret_sd, lmu_ret_re, rtu_run_end_entry. intros until N.
  intros SP0 SP1 CEO RN.
  zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment W13: run_end returned: LLVMFuzzerTestOneInput returns 0.  No memory is touched; the 1008-byte frame is
    released (ra, s0..s10 restored). *)
Definition lmu_w13_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x : word) (jk : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp)
      ([CB 912 jk] ++ lmu_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x) ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 1008)) gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 1008))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lmu_ret_re) fc None m (seg_rom psegs)).

Theorem lmu_w13_proof : lmu_w13_stmt.
Proof.
  unfold lmu_w13_stmt, lmu_ret_re. intros until lo.
  intros ST LO FR MI. unfold lmu_saved in FR. cbn [app map] in FR.
  do 15 zstep.
  release_frame FR ST (bv_unsigned sp + 1008).
  apply evt_done. split; [reflexivity | exact ST].
Qed.
