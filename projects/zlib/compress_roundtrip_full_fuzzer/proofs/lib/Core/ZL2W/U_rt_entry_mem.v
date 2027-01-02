(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* rb14-reloc r1 (                     ): 1.3.1 -> 1.4 round-trip image addresses; source md5                                  *)
(** * ZL2W.U_rt_entry_mem — G-W unit (plain 1.3.1 image): LLVMFuzzerTestOneInput's whole-file mode, from
      compressBound's return to the function's return (          ,           ).  RtLoop's whole-file pass: oneshot
      (compressBound, compress2, uncompress2, the length and byte checks), then run_init, the streaming loop over
      the data (deflate_step per plan step, Z_FINISH on the last piece when finish_last), a closing Z_FINISH step if
      none was sent, stream_done, the exp_off check, run_end.

    Stated in SEGMENTS cut at every call (malloc        , compress2        , uncompress2        , memcmp        ,
    free        , run_init, deflate_step from two sites, stream_done, run_end), so each segment is loop-free; the
    loop lives in the composition.  The frame is U_rt_entry_plan's. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_run_init Core.ZL2W.U_rt_piece
  Core.ZL2W.U_inflate_call Core.ZL2W.U_deflate_step Core.ZL2W.U_rt_entry_plan.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImage.rt_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition lm_malloc : Z := (symaddr Symbols.Plain.s_default_malloc).
Definition lm_free : Z := (symaddr Symbols.Plain.s_free).
Definition lm_compress2 : Z := (symaddr Symbols.Plain.s_compress2).
Definition lm_uncompress2 : Z := (symaddr Symbols.Plain.s_uncompress2).
Definition lm_memcmp : Z := (symaddr Symbols.Plain.s_bcmp).
Definition lm_ret_cb : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x2ac)%Z).   (* after jal compressBound *)
Definition lm_ret_m1 : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x2bc)%Z).   (* after the first jal malloc *)
Definition lm_ret_c2 : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x2dc)%Z).   (* after jal compress2 *)
Definition lm_ret_m2 : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x2ec)%Z).   (* after the second jal malloc *)
Definition lm_ret_u2 : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x314)%Z).   (* after jal uncompress2 *)
Definition lm_ret_mc : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x340)%Z).   (* after jal memcmp *)
Definition lm_ret_f1 : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x34c)%Z).   (* after the first jal free *)
Definition lm_ret_f2 : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x354)%Z).   (* after the second jal free *)
Definition lm_ret_ri : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x364)%Z).   (* after jal run_init *)
Definition lm_ret_ds : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x3e0)%Z).   (* after the loop's jal deflate_step *)
Definition lm_ret_dsf : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x430)%Z).  (* after the closing jal deflate_step *)
Definition lm_ret_sd : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x43c)%Z).   (* after jal stream_done *)
Definition lm_ret_re : Z := (symaddr (Symbols.Plain.s_LLVMFuzzerTestOneInput + 0x450)%Z).   (* after jal run_end *)

(** Segment W1: compressBound returned [B]: s3 = B; on to malloc(B + (B = 0)). *)
Definition lm_w1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P B : Z),
    0 <= B < 2 ^ 63 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lm_ret_m1) sp gp tp t0 t1 t2 (wz N) (wz P) (wz (B + Z.b2z (B =? 0))) a1 a2 a3 a4 a5
                               a6 a7 s2 (wz B) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lm_malloc) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) (wz P) (wz B) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lm_ret_cb) fc None m (seg_rom psegs)).

Lemma lm_seqz : forall x, 0 <= x -> (x <? 1) = (x =? 0).
Proof. intros x H. destruct (Z.ltb_spec x 1); destruct (Z.eqb_spec x 0); try reflexivity; lia. Qed.

Theorem lm_w1_proof : lm_w1_stmt.
Proof.
  unfold lm_w1_stmt, lm_ret_cb, lm_ret_m1, lm_malloc. intros until B. intros RB.
  do 4 zstep. rewrite (lm_seqz B) by lia.
  apply evt_done. reflexivity.
Qed.

(** Segment W2: malloc returned the compressed buffer [C] (not NULL): s2 = C, destLen = B at sp+592; on to
    compress2(C, &destLen, data, len, level). *)
Definition lm_w2_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 xd : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P B C LV : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp + 8) [C4 (wz LV)] -> - 2 ^ 31 <= LV < 2 ^ 31 ->
    rw_cells psegs m (bv_unsigned sp + 592) [C8 xd] ->
    0 <= B < 2 ^ 64 -> 0 < C < 2 ^ 64 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lm_ret_c2) sp gp tp t0 t1 t2 (wz N) (wz P) (wz C) (wz (bv_unsigned sp + 592)) (wz P)
                               (wz N) (wz LV) a5 a6 a7 (wz C) (wz B) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lm_compress2) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp + 592) [C8 (wz B)]
                 /\ munch [(bv_unsigned sp + 592, bv_unsigned sp + 600)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) (wz P) (wz C) a1 a2 a3 a4 a5 a6 a7 s2 (wz B) s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lm_ret_m1) fc None m (seg_rom psegs)).

Theorem lm_w2_proof : lm_w2_stmt.
Proof.
  unfold lm_w2_stmt, lm_ret_m1, lm_ret_c2, lm_compress2. intros until LV.
  intros SP0 SP1 CLV RLV CD RB RC MI.
  pose proof (munch_refl [(bv_unsigned sp + 592, bv_unsigned sp + 600)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 7 zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment W3: compress2 returned Z_OK: on to malloc(len + (len = 0)) for the uncompressed copy. *)
Definition lm_w3_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P : Z),
    0 <= N < 2 ^ 63 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lm_ret_m2) sp gp tp t0 t1 t2 (wz N) (wz P) (wz (N + Z.b2z (N =? 0))) a1 a2 a3 a4 a5
                               a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lm_malloc) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) (wz P) (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lm_ret_c2) fc None m (seg_rom psegs)).

Theorem lm_w3_proof : lm_w3_stmt.
Proof.
  unfold lm_w3_stmt, lm_ret_c2, lm_ret_m2, lm_malloc. intros until P. intros RN.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 3 zstep. rewrite (lm_seqz N) by lia.
  apply evt_done. reflexivity.
Qed.

(** Segment W4: malloc returned the uncompressed buffer [U] (not NULL): s3 = U, the lengths dlen = len (sp+456)
    and slen = the compressed length CL (sp+584, read from sp+592); on to uncompress2(U, &dlen, C, &slen).  The
    120 bytes [J] between them (the file mode's struct stat) are not touched. *)
Definition lm_w4_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x448 x456 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P C U CL : Z) (J : list byte),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    rw_cells psegs m (bv_unsigned sp + 456) [C8 x456; CB 120 J; C8 x448; C8 (wz CL)] ->
    0 <= N < 2 ^ 64 -> 0 < U < 2 ^ 64 -> 0 <= CL < 2 ^ 64 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lm_ret_u2) sp gp tp t0 t1 t2 (wz N) (wz P) (wz U) (wz (bv_unsigned sp + 456)) (wz C)
                               (wz (bv_unsigned sp + 584)) a4 a5 a6 a7 (wz C) (wz U) s4 s5 s6 s7 s8 s9 s10 s11
                               t3 t4 t5 t6)
                          F (wz lm_uncompress2) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp + 456) [C8 (wz N); CB 120 J; C8 (wz CL); C8 (wz CL)]
                 /\ munch [(bv_unsigned sp + 456, bv_unsigned sp + 592)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) (wz P) (wz U) a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lm_ret_m2) fc None m (seg_rom psegs)).

Theorem lm_w4_proof : lm_w4_stmt.
Proof.
  unfold lm_w4_stmt, lm_ret_m2, lm_ret_u2, lm_uncompress2. intros until J.
  intros SP0 SP1 CLN RN RU RCL MI.
  pose proof (munch_refl [(bv_unsigned sp + 456, bv_unsigned sp + 592)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 9 zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment W5c: uncompress2 returned Z_OK with dlen = len and slen = CL, len > 0: on to memcmp(U, data, len). *)
Definition lm_w5c_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P U CL : Z) (J : list byte),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp + 456) [C8 (wz N); CB 120 J; C8 (wz CL); C8 (wz CL)] ->
    1 <= N < 2 ^ 64 -> 0 <= CL < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lm_ret_mc) sp gp tp t0 t1 t2 (wz N) (wz P) (wz U) (wz P) (wz N) a3 a4 a5 a6 a7
                               s2 (wz U) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lm_memcmp) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) (wz P) (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 (wz U) s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lm_ret_u2) fc None m (seg_rom psegs)).

Theorem lm_w5c_proof : lm_w5c_stmt.
Proof.
  unfold lm_w5c_stmt, lm_ret_u2, lm_ret_mc, lm_memcmp. intros until J.
  intros SP0 SP1 CLN RN RCL.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. zstep. zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
  zstep. if_cases KD; zify_cond KD; [exfalso; lia|].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment W5z: as W5c with len = 0: no bytes to compare; on to free(U). *)
Definition lm_w5z_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (P U CL : Z) (J : list byte),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp + 456) [C8 (wz 0); CB 120 J; C8 (wz CL); C8 (wz CL)] -> 0 <= CL < 2 ^ 64 ->
    evt psegs (fun ms' => exists (a1' : word),
                 ms' = MS (mkR (wz lm_ret_f1) sp gp tp t0 t1 t2 (wz 0) (wz P) (wz U) a1' a2 a3 a4 a5 a6 a7
                               s2 (wz U) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lm_free) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz 0) (wz P) (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 (wz U) s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lm_ret_u2) fc None m (seg_rom psegs)).

Theorem lm_w5z_proof : lm_w5z_stmt.
Proof.
  unfold lm_w5z_stmt, lm_ret_u2, lm_ret_f1, lm_free. intros until J.
  intros SP0 SP1 CLN RCL.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. zstep. zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
  zstep. if_cases KD; zify_cond KD; [|exfalso; lia].
  do 2 zstep.
  apply evt_done. eexists. reflexivity.
Qed.

(** Segment W6: memcmp returned 0 (the round trip is exact): on to free(U). *)
Definition lm_w6_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P U : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lm_ret_f1) sp gp tp t0 t1 t2 (wz N) (wz P) (wz U) a1 a2 a3 a4 a5 a6 a7
                               s2 (wz U) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lm_free) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) (wz P) (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 (wz U) s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lm_ret_mc) fc None m (seg_rom psegs)).

Theorem lm_w6_proof : lm_w6_stmt.
Proof.
  unfold lm_w6_stmt, lm_ret_mc, lm_ret_f1, lm_free. intros until U.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment W7: the first free returned: on to free(C). *)
Definition lm_w7_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (C : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lm_ret_f2) sp gp tp t0 t1 t2 s0 s1 (wz C) a1 a2 a3 a4 a5 a6 a7
                               (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lm_free) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lm_ret_f1) fc None m (seg_rom psegs)).

Theorem lm_w7_proof : lm_w7_stmt.
Proof.
  unfold lm_w7_stmt, lm_ret_f1, lm_ret_f2, lm_free. intros until C.
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment W8: the second free returned: on to run_init(&r, &plan), s3 = sp. *)
Definition lm_w8_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lm_ret_ri) sp gp tp t0 t1 t2 s0 s1 (wz (bv_unsigned sp + 592)) (wz (bv_unsigned sp + 8)) a2 a3 a4 a5 a6 a7
                               s2 (wz (bv_unsigned sp + 8)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz run_init_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lm_ret_f2) fc None m (seg_rom psegs)).

Theorem lm_w8_proof : lm_w8_stmt.
Proof.
  unfold lm_w8_stmt, lm_ret_f2, lm_ret_ri, run_init_entry. intros until m. intros SP0 SP1.
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

Lemma lm_snez : forall f, 0 <= f <= 1 -> (0 <? f) = negb (f =? 0).
Proof. intros f H. assert (C : f = 0 \/ f = 1) by lia. destruct C as [-> | ->]; reflexivity. Qed.

Lemma lm_seqz_xor : forall a b, 0 <= a -> 0 <= b -> (Z.lxor a b <? 1) = (a =? b).
Proof.
  intros a b Ha Hb. destruct (Z.eqb_spec a b) as [-> | NE].
  - rewrite Z.lxor_nilpotent. reflexivity.
  - assert (N0 : Z.lxor a b <> 0) by (intro H; apply NE; apply (proj1 (Z.lxor_eq_0_iff a b)); exact H).
    assert (P0 : 0 <= Z.lxor a b) by (apply Z.lxor_nonneg; split; intros; lia).
    apply Z.ltb_ge. lia.
Qed.

Lemma lm_land_b2z : forall x y : bool, Z.land (Z.b2z x) (Z.b2z y) = Z.b2z (x && y).
Proof. intros [|] [|]; reflexivity. Qed.

Local Ltac lm_if :=
  repeat match goal with
         | |- context [if true then ?a else ?b] => change (if true then a else b) with a
         | |- context [if false then ?a else ?b] => change (if false then a else b) with b
         end.

(** the streaming loop's step: the piece is min(len - off, d.in); flush is Z_FINISH on the piece that ends the
    data when finish_last, else d.flush *)
Definition lm_piece (N OFF DIN : Z) : Z := Z.min (N - OFF) DIN.
Definition lm_flush (FLAST N OFF DIN DFL : Z) : Z :=
  if negb (FLAST =? 0) && (lm_piece N OFF DIN + OFF =? N) then 4 else DFL.

(** Segment W9l: run_init returned, len > 0: r.exp = data, r.exp_n = len; the loop starts (k = 0, off = 0,
    finished = 0); its first step: on to deflate_step(&r, data, piece, flush, d[0].out). *)
Definition lm_w9l_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 xe xn : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P ND FLAST DIN DOUT DFL : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    rw_cells psegs m (bv_unsigned sp + 856) [C8 xe; C8 xn] ->
    ro_cells psegs m (bv_unsigned sp + 40) [C4 (wz FLAST); C4 (wz ND)] ->
    ro_cells psegs m (bv_unsigned sp + 56) [C8 (wz DIN); C8 (wz DOUT); C4 (wz DFL)] ->
    1 <= N < 2 ^ 63 -> 0 <= P -> P + N < 2 ^ 64 -> 1 <= ND <= 8 -> 0 <= FLAST <= 1 ->
    0 <= DIN < 2 ^ 64 -> 0 <= DOUT < 2 ^ 64 -> 0 <= DFL < 2 ^ 31 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a5' : word) (m' : mem),
                 ms' = MS (mkR (wz lm_ret_ds) sp gp tp t0 t1 t2 (wz N) (wz P) (wz (bv_unsigned sp + 592)) (wz (P + 0))
                               (wz (lm_piece N 0 DIN)) (wz (lm_flush FLAST N 0 DIN DFL)) (wz DOUT) a5' a6 a7
                               (wz (lm_flush FLAST N 0 DIN DFL)) (wz (bv_unsigned sp + 8)) (wz (bv_unsigned sp + 56)) (wz 0) (wz 0)
                               (wz (lm_piece N 0 DIN + 0)) (wz 4) s9 s10 s11 t3 t4 t5 t6)
                          F (wz deflate_step_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp + 856) [C8 (wz P); C8 (wz N)]
                 /\ munch [(bv_unsigned sp + 856, bv_unsigned sp + 872)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) (wz P) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (bv_unsigned sp + 8)) (wz (bv_unsigned sp + 56)) s5 s6 s7 s8
               s9 s10 s11 t3 t4 t5 t6)
          F (wz lm_ret_ri) fc None m (seg_rom psegs)).

Theorem lm_w9l_proof : lm_w9l_stmt.
Proof.
  unfold lm_w9l_stmt, lm_ret_ri, lm_ret_ds, deflate_step_entry. intros until DFL.
  intros SP0 SP1 CEX CFL CST RN RP RPN RND RFL RDI RDO RDF MI.
  pose proof (Z.mod_pos_bound 0 ND ltac:(lia)) as RJ.
  pose proof (munch_refl [(bv_unsigned sp + 856, bv_unsigned sp + 872)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 3 zstep.
  do 5 zstep.
  rewrite (U_inflate_call.ic_remu_zx32 0 ND) by lia.
  rewrite (U_inflate_call.ic_times24 (0 mod ND)) by (rewrite Z.mod_0_l by lia; lia).
  rewrite (Z.mod_0_l ND) by lia. rewrite Z.mul_0_r.
  zstep. rewrite ?Z.add_0_r.
  zstep. zstep. zstep. if_cases KB; zify_cond KB; [| zstep].
  all: do 5 zstep.
  all: rewrite ?U_run_init.ri_sx32_small by lia; rewrite unsigned_lit by lia.
  all: rewrite (lm_snez FLAST RFL).
  all: match goal with |- context [Z.lxor ?X ?Y <? 1] => rewrite (lm_seqz_xor X Y) by lia end.
  all: zstep; rewrite lm_land_b2z.
  all: zstep; zstep; zstep.
  all: match goal with |- context [Z.b2z (?c1 && ?c2)] => destruct (c1 && c2) eqn:EC end; cbn [Z.b2z].
  all: if_cases KC; zify_cond KC; try (exfalso; lia).
  2: zstep. 4: zstep.
  all: do 5 zstep; rewrite ?U_run_init.ri_sx32_small by lia.
  all: unfold lm_flush, lm_piece.
  1, 2: rewrite (Z.min_l (N - 0) DIN) by lia.
  all: try rewrite (Z.min_r (N - 0) DIN) by lia.
  all: rewrite ?Z.add_0_r; rewrite EC; lm_if.
  all: apply evt_done; do 2 eexists; split; [reflexivity|].
  all: split; [eassumption|]; split; [eassumption|]; split; eassumption.
Qed.

Definition lm_s6 (FLUSH S6 : Z) : Z := if FLUSH =? 4 then 1 else S6.

(** Segment W10l: the loop's deflate_step returned (its answer is not looked at in whole-file mode): finished |=
    (flush = Z_FINISH), k + 1, off = the new offset OFF; data remains (OFF < len): the next step, on to
    deflate_step(&r, data + OFF, piece, flush, d[(k + 1) mod nd].out). *)
Definition lm_w10l_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P K S6 FLUSH OFF ND FLAST Q DIN DOUT DFL : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp + 40) [C4 (wz FLAST); C4 (wz ND)] ->
    Q = bv_unsigned sp + 56 + 24 * ((K + 1) mod ND) ->
    ro_cells psegs m Q [C8 (wz DIN); C8 (wz DOUT); C4 (wz DFL)] ->
    1 <= N < 2 ^ 63 -> 0 <= P -> P + N < 2 ^ 64 -> 1 <= ND <= 8 -> 0 <= FLAST <= 1 ->
    0 <= K < 2 ^ 62 -> 0 <= S6 <= 1 -> 0 <= FLUSH < 2 ^ 31 -> 0 < OFF < N ->
    0 <= DIN < 2 ^ 64 -> 0 <= DOUT < 2 ^ 64 -> 0 <= DFL < 2 ^ 31 ->
    evt psegs (fun ms' => exists (a5' : word),
                 ms' = MS (mkR (wz lm_ret_ds) sp gp tp t0 t1 t2 (wz N) (wz P) (wz (bv_unsigned sp + 592))
                               (wz (P + OFF)) (wz (lm_piece N OFF DIN)) (wz (lm_flush FLAST N OFF DIN DFL)) (wz DOUT)
                               a5' a6 a7 (wz (lm_flush FLAST N OFF DIN DFL)) (wz (bv_unsigned sp + 8)) (wz (bv_unsigned sp + 56)) (wz (K + 1))
                               (wz (lm_s6 FLUSH S6)) (wz (lm_piece N OFF DIN + OFF)) (wz 4) s9 s10 s11 t3 t4 t5 t6)
                          F (wz deflate_step_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) (wz P) a0 a1 a2 a3 a4 a5 a6 a7 (wz FLUSH) (wz (bv_unsigned sp + 8)) (wz (bv_unsigned sp + 56))
               (wz K) (wz S6) (wz OFF) (wz 4) s9 s10 s11 t3 t4 t5 t6)
          F (wz lm_ret_ds) fc None m (seg_rom psegs)).

Theorem lm_w10l_proof : lm_w10l_stmt.
Proof.
  unfold lm_w10l_stmt, lm_ret_ds, deflate_step_entry, lm_s6. intros until DFL.
  intros SP0 SP1 CFL EQ CST RN RP RPN RND RFL RK RS6 RFU ROFF RDI RDO RDF.
  pose proof (Z.mod_pos_bound (K + 1) ND ltac:(lia)) as RJ.
  zstep. if_cases KA; zify_cond KA; [| zstep].
  all: zstep; zstep; zstep; if_cases KB; zify_cond KB; [|exfalso; lia].
  all: do 5 zstep.
  all: rewrite (U_inflate_call.ic_remu_zx32 (K + 1) ND) by lia.
  all: rewrite (U_inflate_call.ic_times24 ((K + 1) mod ND)) by lia.
  all: zstep; rewrite <- EQ.
  all: zstep; zstep; zstep; if_cases KC; zify_cond KC; [| zstep].
  all: do 5 zstep.
  all: rewrite ?U_run_init.ri_sx32_small by lia; rewrite unsigned_lit by lia.
  all: rewrite (lm_snez FLAST RFL).
  all: match goal with |- context [Z.lxor ?X ?Y <? 1] => rewrite (lm_seqz_xor X Y) by lia end.
  all: zstep; rewrite lm_land_b2z.
  all: zstep; zstep; zstep.
  all: match goal with |- context [Z.b2z (?c1 && ?c2)] => destruct (c1 && c2) eqn:EC end; cbn [Z.b2z].
  all: if_cases KD; zify_cond KD; try (exfalso; lia).
  2: zstep. 4: zstep. 6: zstep. 8: zstep.
  all: do 5 zstep; rewrite ?U_run_init.ri_sx32_small by lia.
  all: unfold lm_flush, lm_piece.
  all: try rewrite (Z.min_r (N - OFF) DIN) by lia; try rewrite (Z.min_l (N - OFF) DIN) by lia.
  all: rewrite EC; lm_if.
  all: destruct (Z.eqb_spec FLUSH 4); try (exfalso; lia); lm_if.
  all: apply evt_done; eexists; reflexivity.
Qed.

(** Segment W10f: as W10l with the data used up (OFF = len) and no Z_FINISH sent yet: the closing step, on to
    deflate_step(&r, data + len, 0, Z_FINISH, d[(k + 1) mod nd].out). *)
Definition lm_w10f_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P K FLUSH ND DOUT : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp + 44) [C4 (wz ND)] ->
    ro_cells psegs m (bv_unsigned sp + 8 + 24 * ((K + 1) mod ND) + 56) [C8 (wz DOUT)] ->
    1 <= N < 2 ^ 63 -> 0 <= P -> P + N < 2 ^ 64 -> 1 <= ND <= 8 ->
    0 <= K < 2 ^ 62 -> 0 <= FLUSH < 2 ^ 31 -> FLUSH <> 4 -> 0 <= DOUT < 2 ^ 64 ->
    evt psegs (fun ms' => exists (a5' : word),
                 ms' = MS (mkR (wz lm_ret_dsf) sp gp tp t0 t1 t2 (wz N) (wz P) (wz (bv_unsigned sp + 592)) (wz (P + N))
                               (wz 0) (wz 4) (wz DOUT) a5' a6 a7 (wz FLUSH) (wz (bv_unsigned sp + 8)) (wz (bv_unsigned sp + 56)) (wz (K + 1))
                               (wz 0) (wz N) (wz 4) s9 s10 s11 t3 t4 t5 t6)
                          F (wz deflate_step_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) (wz P) a0 a1 a2 a3 a4 a5 a6 a7 (wz FLUSH) (wz (bv_unsigned sp + 8)) (wz (bv_unsigned sp + 56))
               (wz K) (wz 0) (wz N) (wz 4) s9 s10 s11 t3 t4 t5 t6)
          F (wz lm_ret_ds) fc None m (seg_rom psegs)).

Theorem lm_w10f_proof : lm_w10f_stmt.
Proof.
  unfold lm_w10f_stmt, lm_ret_ds, lm_ret_dsf, deflate_step_entry. intros until DOUT.
  intros SP0 SP1 CND CDO RN RP RPN RND RK RFU RF4 RDO.
  pose proof (Z.mod_pos_bound (K + 1) ND ltac:(lia)) as RJ.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  zstep. zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. if_cases KC; zify_cond KC; [|exfalso; lia].
  do 5 zstep.
  rewrite (U_inflate_call.ic_remu_zx32 (K + 1) ND) by lia.
  rewrite (U_inflate_call.ic_times24 ((K + 1) mod ND)) by lia.
  do 7 zstep.
  apply evt_done. eexists. reflexivity.
Qed.

(** Segment W10s: as W10l with the data used up and Z_FINISH already sent: on to stream_done(&r, len). *)
Definition lm_w10s_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P K S6 FLUSH : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    1 <= N < 2 ^ 63 -> 0 <= K < 2 ^ 62 -> 0 <= S6 <= 1 -> 0 <= FLUSH < 2 ^ 31 -> lm_s6 FLUSH S6 = 1 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lm_ret_sd) sp gp tp t0 t1 t2 (wz N) (wz P) (wz (bv_unsigned sp + 592)) (wz N)
                               a2 a3 a4 a5 a6 a7 (wz FLUSH) (wz (bv_unsigned sp + 8)) (wz (bv_unsigned sp + 56)) (wz (K + 1))
                               (wz 1) (wz N) (wz 4) s9 s10 s11 t3 t4 t5 t6)
                          F (wz stream_done_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) (wz P) a0 a1 a2 a3 a4 a5 a6 a7 (wz FLUSH) (wz (bv_unsigned sp + 8)) (wz (bv_unsigned sp + 56))
               (wz K) (wz S6) (wz N) (wz 4) s9 s10 s11 t3 t4 t5 t6)
          F (wz lm_ret_ds) fc None m (seg_rom psegs)).

Theorem lm_w10s_proof : lm_w10s_stmt.
Proof.
  unfold lm_w10s_stmt, lm_ret_ds, lm_ret_sd, stream_done_entry, lm_s6. intros until FLUSH.
  intros SP0 SP1 RN RK RS6 RFU E6.
  zstep. if_cases KA; zify_cond KA; [| zstep].
  all: zstep; zstep; zstep; if_cases KB; zify_cond KB; [exfalso; lia|].
  1: destruct (Z.eqb_spec FLUSH 4); [exfalso; lia|]; subst S6.
  all: zstep; if_cases KC; zify_cond KC; [exfalso; lia|].
  all: do 4 zstep.
  all: apply evt_done; reflexivity.
Qed.

(** Segment W9z: run_init returned, len = 0: r.exp = data, r.exp_n = 0; no loop step; the closing step, on to
    deflate_step(&r, data, 0, Z_FINISH, d[0].out). *)
Definition lm_w9z_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 xe xn : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (P ND DOUT : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    rw_cells psegs m (bv_unsigned sp + 856) [C8 xe; C8 xn] ->
    ro_cells psegs m (bv_unsigned sp + 44) [C4 (wz ND)] -> ro_cells psegs m (bv_unsigned sp + 64) [C8 (wz DOUT)] ->
    0 <= P < 2 ^ 64 -> 1 <= ND <= 8 -> 0 <= DOUT < 2 ^ 64 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a5' : word) (m' : mem),
                 ms' = MS (mkR (wz lm_ret_dsf) sp gp tp t0 t1 t2 (wz 0) (wz P) (wz (bv_unsigned sp + 592)) (wz P)
                               (wz 0) (wz 4) (wz DOUT) a5' a6 a7 s2 (wz (bv_unsigned sp + 8)) (wz (bv_unsigned sp + 56)) (wz 0)
                               s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz deflate_step_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp + 856) [C8 (wz P); C8 (wz 0)]
                 /\ munch [(bv_unsigned sp + 856, bv_unsigned sp + 872)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz 0) (wz P) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (bv_unsigned sp + 8)) (wz (bv_unsigned sp + 56)) s5 s6 s7 s8
               s9 s10 s11 t3 t4 t5 t6)
          F (wz lm_ret_ri) fc None m (seg_rom psegs)).

Theorem lm_w9z_proof : lm_w9z_stmt.
Proof.
  unfold lm_w9z_stmt, lm_ret_ri, lm_ret_dsf, deflate_step_entry. intros until DOUT.
  intros SP0 SP1 CEX CND CDO RP RND RDO MI.
  pose proof (munch_refl [(bv_unsigned sp + 856, bv_unsigned sp + 872)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  U_run_init.zsl. U_run_init.zsl. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  zstep. do 5 zstep.
  rewrite (U_inflate_call.ic_remu_zx32 0 ND) by lia.
  rewrite (U_inflate_call.ic_times24 (0 mod ND)) by (rewrite Z.mod_0_l by lia; lia).
  rewrite (Z.mod_0_l ND) by lia. rewrite Z.mul_0_r.
  zstep. rewrite ?Z.add_0_r.
  do 6 zstep. rewrite ?Z.add_0_r.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment W11: the closing deflate_step returned: on to stream_done(&r, len). *)
Definition lm_w11_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lm_ret_sd) sp gp tp t0 t1 t2 (wz N) s1 (wz (bv_unsigned sp + 592)) (wz N)
                               a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz stream_done_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lm_ret_dsf) fc None m (seg_rom psegs)).

Theorem lm_w11_proof : lm_w11_stmt.
Proof.
  unfold lm_w11_stmt, lm_ret_dsf, lm_ret_sd, stream_done_entry. intros until N. intros SP0 SP1.
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment W12: stream_done returned, and r.exp_off = len (every expected byte was compared): on to
    run_end(&r, 1). *)
Definition lm_w12_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N : Z),
    0 <= bv_unsigned sp -> bv_unsigned sp + 992 <= 2 ^ 64 ->
    ro_cells psegs m (bv_unsigned sp + 872) [C8 (wz N)] -> 0 <= N < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lm_ret_re) sp gp tp t0 t1 t2 (wz N) s1 (wz (bv_unsigned sp + 592)) (wz 1)
                               a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz run_end_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz N) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lm_ret_sd) fc None m (seg_rom psegs)).

Theorem lm_w12_proof : lm_w12_stmt.
Proof.
  unfold lm_w12_stmt, lm_ret_sd, lm_ret_re, run_end_entry. intros until N.
  intros SP0 SP1 CEO RN.
  zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment W13: run_end returned: LLVMFuzzerTestOneInput returns 0.  No memory is touched; the frame is
    released. *)
Definition lm_w13_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x : word) (jk : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp)
      ([CB 912 jk] ++ U_rt_entry_plan.lf_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x) ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 992)) gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 992))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lm_ret_re) fc None m (seg_rom psegs)).

Theorem lm_w13_proof : lm_w13_stmt.
Proof.
  unfold lm_w13_stmt, lm_ret_re, U_rt_entry_plan.lf_saved. intros until lo.
  intros ST LO FR MI. cbn [app] in FR.
  do 13 zstep.
  release_frame FR ST (bv_unsigned sp + 992).
  apply evt_done. split; [reflexivity | exact ST].
Qed.
