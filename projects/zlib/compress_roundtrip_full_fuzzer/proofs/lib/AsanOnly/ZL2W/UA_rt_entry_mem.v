(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* ZL2W/UA_rt_entry_mem.v: LLVMFuzzerTestOneInput.mem's statements for zlib-compress_roundtrip_full_fuzzer-repro-asan, written by a STATEMENT unit from the frozen plain file U_rt_entry_mem.v (md5                                 ).
   Every segment Theorem began as a stub; the owner reviewed, proved and froze the file.
   Owner's review (          ,           ): Theorem stubs added for the two release-return statements (w14f, w14r),
   which the draft stated without one.
             (             group A1,           ): PORTED to the v6 harness (the release build; LLVMFuzzerTestOneInput
   changed: the file-mode pass).  Every program point is written as symbol + offset of the v6 asan build
   (ZL2W/RtSymsA; [symaddr] elaborates to the number).  What the v6 code forces, and nothing else: the ASan frame is
   1568 bytes (196 shadow bytes), the plan sits at FR + 1072 (d[] at FR + 1120, its shadow at shad FR + 134), and the
   registers: s7 = len N, s9 = data P, s5 = SHB, s6 = r = FR + 32 throughout, s10 = &dlen = FR + 448 (set by the
   plan), s8 = the compressed buffer C, s4 = &destLen = FR + 416 (read from 32(s1)), &slen = FR + 480 read from 40(s1);
   in the loop s4 = the new offset, s8 = k, s11 = finished, s10 = 4; s4 = the fake-stack frame F0 again (read from the
   local at S1, where the mode dispatch stored it) after the loop and before run_init; FR read back into s11 from
   40(s1) before the release.

   Whole-file part, cut at every call as in plain.  The ASan frame FR (1568 bytes, on the fake stack or carved on the
   real stack) holds r = FR + 32, destLen FR + 416, dlen FR + 448, slen FR + 480, plan FR + 1072 (d[] at plan + 48);
   s1 = the realigned sp with the locals 0(s1) = the fake-stack pointer F0 (0 on the real-stack arm), 32(s1) = FR + 416,
   40(s1) = FR + 480 (FR from run_init on), 48(s1) = d, 56(s1) = plan; s3 = shad FR, s5 = SHB (the shadow offset).
   Frame variables are scope-poisoned (0xf8) outside their lifetime; the shadow bytes written are rw cells.  Every
   shadow-checked read has its zero-granule premise (zshR), so the report calls are excluded. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  Asan.ZL2W.RtKitA2 Core.ZL2W.U_rt_u16 Core.ZL2W.U_rt_u16c Core.ZL2W.U_rt_piece Core.ZL2W.U_run_init
  Core.ZL2W.U_inflate_call Core.ZL2W.U_cells_conv Core.ZL2W.U_deflate_step Core.ZL2W.U_rt_entry_plan
  Core.ZL2W.U_rt_entry_mem Core.ZL2W.UU_rt_cur Asan.ZL2W.UA_rt_u16 Asan.ZL2W.UA_run_end AsanOnly.ZL2W.UA_run_init
  AsanOnly.ZL2W.UA_inflate_call AsanOnly.ZL2W.UA_deflate_step AsanOnly.ZL2W.UA_stream_done AsanOnly.ZL2W.UA_rt_alloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtSymsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageA.rta_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation symaddr x := ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).
Local Ltac solve_load ::=
  first [ solve_load_sh1 psegs | solve_load_shzR psegs | solve_load_shzL psegs | solve_load_base | solve_load_image ].
Local Ltac fix_lit_store :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?v)) _) =>
      change (Z_to_le_bytes 8 v) with (le8 (wz v)); mem_after_store
  end.
Local Ltac zsl := zstep; try fix_lit_store.
Lemma lma_le1 : forall v : Z, le1 (wz v) = [Z_to_bv 8 v].
Proof.
  intros v. unfold le1. cbn [Z_to_le_bytes]. f_equal. apply bv_eq.
  rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (Z.of_N 64) with 64%Z. change (Z.of_N 8) with 8%Z.
  symmetry. apply (Znumtheory.Zmod_div_mod (2 ^ 8) (2 ^ 64) v); try (apply Z.pow_pos_nonneg; lia).
  exists (2 ^ 56). change (2 ^ 64) with (2 ^ 56 * 2 ^ 8)%Z. lia.
Qed.
Local Ltac zsb :=
  zstep;
  try lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (wz ?v))) _) =>
      rewrite (lma_le1 v); mem_after_store
  end.

Definition lma_malloc : Z := symaddr (RtSymsA.s___wrap_malloc + 0x0).
Definition lma_free : Z := symaddr (RtSymsA.s___wrap_free + 0x0).
Definition lma_compress2 : Z := symaddr (RtSymsA.s_compress2 + 0x0).
Definition lma_uncompress2 : Z := symaddr (RtSymsA.s_uncompress2 + 0x0).
Definition lma_memcmp : Z := symaddr (RtSymsA.s___wrap_bcmp + 0x0).               (* the v6 harness compares with bcmp *)
Definition lma_fake_release : Z := symaddr (RtSymsA.s___asan_stack_free_5 + 0x0).
Definition lma_real_release : Z := symaddr (RtSymsA.s___asan_set_shadow_00 + 0x0).
Definition lma_ret_cb : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x834).   (* after jal compressBound *)
Definition lma_ret_m1 : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x844).   (* after the first jal malloc *)
Definition lma_ret_c2 : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x874).   (* after jal compress2 *)
Definition lma_ret_m2 : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x884).   (* after the second jal malloc *)
Definition lma_ret_u2 : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x8b4).   (* after jal uncompress2 *)
Definition lma_ret_mc : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x8e4).   (* after jal bcmp *)
Definition lma_ret_f1 : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x8f0).   (* after the first jal free *)
Definition lma_ret_f2 : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x8f8).   (* after the second jal free *)
Definition lma_ret_ri : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x9bc).   (* after jal run_init *)
Definition lma_ret_ds : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0xa80).   (* after the loop's jal deflate_step *)
Definition lma_ret_dsf : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0xb04).  (* after the closing jal deflate_step *)
Definition lma_ret_sd : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0xb10).   (* after jal stream_done *)
Definition lma_ret_re : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0xb24).   (* after jal run_end *)
Definition lma_ret_rf : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0xcc4).   (* after the fake-stack release (jal __asan_stack_free_5) *)
Definition lma_ret_rr : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0xcd4).   (* after the real-stack release (jal __asan_set_shadow_00) *)

(** the frame FR (1568 bytes, 32-aligned), the spill area at S1 (the 96 bytes from the realigned sp), and the frame's
    196 shadow bytes are pairwise disjoint *)
Definition lma_env (FR S1 : Z) : Prop :=
  0 <= FR /\ FR + 1568 <= 2 ^ 64 /\ FR mod 32 = 0 /\ 0 <= S1 /\ S1 + 96 <= 2 ^ 64 /\
  (FR + 1568 <= S1 \/ S1 + 96 <= FR) /\
  (shad FR + 196 <= FR \/ FR + 1568 <= shad FR) /\
  (shad FR + 196 <= S1 \/ S1 + 96 <= shad FR).

Definition lma_piece (N OFF DIN : Z) : Z := Z.min (N - OFF) DIN.
Definition lma_flush (FLAST N OFF DIN DFL : Z) : Z :=
  if negb (FLAST =? 0) && (lma_piece N OFF DIN + OFF =? N) then 4 else DFL.
Definition lma_s6 (FLUSH S6 : Z) : Z := if FLUSH =? 4 then 1 else S6.

(** Segment W1: compressBound returned [B] (a0 = B): s2 = B; on to malloc(B + (B = 0)). *)
Definition lma_w1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s8 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P B : Z),
    0 <= B < 2 ^ 63 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz (lma_ret_m1)) sp gp tp t0 t1 t2 s0 s1 (wz (B + Z.b2z (B =? 0))) a1 a2 a3 a4 a5 a6 a7 (wz (B)) s3 s4 s5 s6 (wz (N)) s8 (wz (P)) s10 s11 t3 t4 t5 t6)
                          F (wz (lma_malloc)) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (B)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz (N)) s8 (wz (P)) s10 s11 t3 t4 t5 t6)
          F (wz (lma_ret_cb)) fc None m (seg_rom psegs)).

Lemma lma_seqz : forall x, 0 <= x -> (x <? 1) = (x =? 0).
Proof. intros x H. destruct (Z.ltb_spec x 1); destruct (Z.eqb_spec x 0); try reflexivity; lia. Qed.

Theorem lma_w1_proof : lma_w1_stmt.
Proof.
  unfold lma_w1_stmt, lma_ret_cb, lma_ret_m1, lma_malloc. intros until B. intros RB.
  do 4 zstep. rewrite (lma_seqz B) by lia.
  apply evt_done. reflexivity.
Qed.

(** Segment W2: malloc returned the compressed buffer [C] (not NULL): s8 = C; the shadow of destLen (frame + 416) is cleared, s4 = &destLen (read from 32(s1)), destLen = B stored; the level LV is read from the plan; on to compress2(C, &destLen, data, len, level). *)
Definition lma_w2_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s8 s10 s11 t3 t4 t5 t6 xd : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P B C LV FR : Z) (j52 : list byte),
    lma_env FR (bv_unsigned s1) ->
    ro_cells psegs m (bv_unsigned s1 + 56) [C8 (wz ((FR + 1072)))] ->
    ro_cells psegs m (bv_unsigned s1 + 32) [C8 (wz ((FR + 416)))] ->
    ro_cells psegs m (FR + 1072) [C4 (wz LV)] ->
    - 2 ^ 31 <= LV < 2 ^ 31 ->
    rw_cells psegs m (shad FR + 52) [CB 1 j52] ->
    rw_cells psegs m (FR + 416) [C8 xd] ->
    0 <= B < 2 ^ 64 ->
    0 < C < 2 ^ 64 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz (lma_ret_c2)) sp gp tp t0 t1 t2 s0 s1 (wz (C)) (wz (FR + 416)) (wz (P)) (wz (N)) (wz (LV)) a5 a6 a7 (wz (B)) (wz (shad FR)) (wz (FR + 416)) s5 s6 (wz (N)) (wz (C)) (wz (P)) s10 s11 t3 t4 t5 t6)
                          F (wz (lma_compress2)) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (FR + 416) [C8 (wz B)]
                 /\ rw_cells psegs m' (shad FR + 52) [CB 1 [Z_to_bv 8 0]]
                 /\ munch [(shad FR + 52, shad FR + 53); (FR + 416, FR + 424)] m m'
                 /\ wmono psegs m m'
                 /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (C)) a1 a2 a3 a4 a5 a6 a7 (wz (B)) (wz (shad FR)) s4 s5 s6 (wz (N)) s8 (wz (P)) s10 s11 t3 t4 t5 t6)
          F (wz (lma_ret_m1)) fc None m (seg_rom psegs)).

Lemma lma_c1 : forall (m : mem) A b, rw_cells psegs m A [C1 b] -> rw_cells psegs m A [CB 1 [b]].
Proof.
  intros m A b H. unfold rw_cells, cells_at in *. destruct H as [[_ H1] H2].
  refine (conj (conj _ _) _).
  - cbn. auto.
  - cbn in *. exact H1.
  - cbn in *. exact H2.
Qed.

Lemma lma_cs_map : forall bs : list byte, cells_size (map C1 bs) = length bs /\ cells_bytes (map C1 bs) = bs /\ cells_wf (map C1 bs).
Proof.
  induction bs as [|b bs IH]; [cbn; auto|]. destruct IH as (I1 & I2 & I3).
  cbn [map cells_size cells_bytes cells_wf length csize cbytes cell_wf]. rewrite I1, I2. auto.
Qed.
Lemma lma_c1s : forall (m : mem) A (bs : list byte), rw_cells psegs m A (map C1 bs) -> rw_cells psegs m A [CB (length bs) bs].
Proof.
  intros m A bs H. destruct (lma_cs_map bs) as (I1 & I2 & I3).
  unfold rw_cells, cells_at in *. destruct H as [[_ H1] H2].
  refine (conj (conj _ _) _).
  - cbn. auto.
  - rewrite I2 in H1. cbn [cells_bytes cbytes]. rewrite app_nil_r. exact H1.
  - rewrite I1 in H2. cbn [cells_size csize]. rewrite Nat.add_0_r. exact H2.
Qed.

Theorem lma_w2_proof : lma_w2_stmt.
Proof.
  unfold lma_w2_stmt, lma_ret_m1, lma_ret_c2, lma_compress2. intros until j52.
  intros ENV RPL RDL RLV CLV SH RD RB RC MI.
  pose proof (munch_refl [(shad FR + 52, shad FR + 53); (FR + 416, FR + 424)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  destruct ENV as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8).
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep.
  change (le1 (wz 0)) with (le1 (zxb (Z_to_bv 8 0))). mem_after_store.
  zstep.
  zstep. zstep. zsl.
  do 5 zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [apply lma_c1; first [exact SH | eassumption]|].
  split; [eassumption|]. split; [eassumption|eassumption].
Qed.

(** Segment W3: compress2 returned Z_OK (a0 = 0): on to malloc(len + (len = 0)) for the uncompressed copy (s10 = &dlen already holds FR + 448). *)
Definition lma_w3_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s8 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P FR : Z),
    lma_env FR (bv_unsigned s1) ->
    0 <= N < 2 ^ 63 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz (lma_ret_m2)) sp gp tp t0 t1 t2 s0 s1 (wz (N + Z.b2z (N =? 0))) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz (N)) s8 (wz (P)) s10 s11 t3 t4 t5 t6)
                          F (wz (lma_malloc)) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (0)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz (N)) s8 (wz (P)) s10 s11 t3 t4 t5 t6)
          F (wz (lma_ret_c2)) fc None m (seg_rom psegs)).

Theorem lma_w3_proof : lma_w3_stmt.
Proof.
  unfold lma_w3_stmt, lma_ret_c2, lma_ret_m2, lma_malloc. intros until FR. intros ENV RN.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 3 zstep. rewrite (lma_seqz N) by lia.
  apply evt_done. reflexivity.
Qed.

(** Segment W4: malloc returned the uncompressed buffer [U] (not NULL): s2 = U, the shadow of dlen / slen cleared, dlen = len (frame + 448) and slen = the compressed length CL (frame + 480, its address read from 40(s1); CL read from destLen at frame + 416); on to uncompress2(U, &dlen, C, &slen). *)
Definition lma_w4_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s11 t3 t4 t5 t6 x448 x480 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P C U CL FR : Z) (j56 j60 : list byte),
    lma_env FR (bv_unsigned s1) ->
    rw_cells psegs m (shad FR + 56) [CB 1 j56] ->
    rw_cells psegs m (shad FR + 60) [CB 1 j60] ->
    rw_cells psegs m (FR + 448) [C8 x448] ->
    rw_cells psegs m (FR + 480) [C8 x480] ->
    rw_cells psegs m (FR + 416) [C8 (wz CL)] ->
    ro_cells psegs m (bv_unsigned s1 + 40) [C8 (wz (FR + 480))] ->
    0 <= N < 2 ^ 64 ->
    0 < U < 2 ^ 64 ->
    0 <= CL < 2 ^ 64 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz (lma_ret_u2)) sp gp tp t0 t1 t2 s0 s1 (wz (U)) (wz (FR + 448)) (wz (C)) (wz (FR + 480)) a4 a5 a6 a7 (wz (U)) (wz (shad FR)) (wz (FR + 416)) s5 s6 (wz (N)) (wz (C)) (wz (P)) (wz (FR + 448)) s11 t3 t4 t5 t6)
                          F (wz (lma_uncompress2)) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (FR + 448) [C8 (wz N)]
                 /\ rw_cells psegs m' (FR + 480) [C8 (wz CL)]
                 /\ rw_cells psegs m' (FR + 416) [C8 (wz CL)]
                 /\ rw_cells psegs m' (shad FR + 56) [CB 1 [Z_to_bv 8 0]]
                 /\ rw_cells psegs m' (shad FR + 60) [CB 1 [Z_to_bv 8 0]]
                 /\ munch [(shad FR + 56, shad FR + 57); (FR + 448, FR + 456); (shad FR + 60, shad FR + 61); (FR + 480, FR + 488)] m m'
                 /\ wmono psegs m m'
                 /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (U)) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) (wz (FR + 416)) s5 s6 (wz (N)) (wz (C)) (wz (P)) (wz (FR + 448)) s11 t3 t4 t5 t6)
          F (wz (lma_ret_m2)) fc None m (seg_rom psegs)).

Theorem lma_w4_proof : lma_w4_stmt.
Proof.
  unfold lma_w4_stmt, lma_ret_m2, lma_ret_u2, lma_uncompress2. intros until j60.
  intros ENV R56 R60 R448 R480 R416 RSL NR UR CR MI.
  pose proof (munch_refl [(shad FR + 56, shad FR + 57); (FR + 448, FR + 456); (shad FR + 60, shad FR + 61); (FR + 480, FR + 488)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  destruct ENV as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8).
  zstep. if_cases KA.
  { zify_cond KA. exfalso. lia. }
  zify_cond KA.
  zstep. zsb.
  zsl.
  zsb.
  zstep.
  zstep.
  zsl.
  do 4 zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
  split; [apply lma_c1; eassumption|]. split; [apply lma_c1; eassumption|].
  split; [eassumption|]. split; [eassumption|eassumption].
Qed.

(** Segment W5c: uncompress2 returned Z_OK (a0 = 0) with dlen = len and slen = destLen = CL, len > 0: on to bcmp(U, data, len). *)
Definition lma_w5c_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s5 s6 s8 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P U CL FR : Z),
    lma_env FR (bv_unsigned s1) ->
    ro_cells psegs m (FR + 448) [C8 (wz (N))] ->
    ro_cells psegs m (FR + 480) [C8 (wz (CL))] ->
    ro_cells psegs m (FR + 416) [C8 (wz (CL))] ->
    ro_cells psegs m (bv_unsigned s1 + 40) [C8 (wz (FR + 480))] ->
    1 <= N < 2 ^ 64 ->
    0 <= CL < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz (lma_ret_mc)) sp gp tp t0 t1 t2 s0 s1 (wz (U)) (wz (P)) (wz (N)) a3 a4 a5 a6 a7 (wz (U)) s3 (wz (FR + 416)) s5 s6 (wz (N)) s8 (wz (P)) (wz (FR + 448)) s11 t3 t4 t5 t6)
                          F (wz (lma_memcmp)) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (0)) a1 a2 a3 a4 a5 a6 a7 (wz (U)) s3 (wz (FR + 416)) s5 s6 (wz (N)) s8 (wz (P)) (wz (FR + 448)) s11 t3 t4 t5 t6)
          F (wz (lma_ret_u2)) fc None m (seg_rom psegs)).

Theorem lma_w5c_proof : lma_w5c_stmt.
Proof.
  unfold lma_w5c_stmt, lma_ret_u2, lma_ret_mc, lma_memcmp. intros until FR.
  intros ENV R448 R480 R416 RSL NR CR.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. zstep. zstep. zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
  zstep. if_cases KD; zify_cond KD; [exfalso; lia|].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment W5z: as W5c with len = 0: no bytes to compare; on to free(U). *)
Definition lma_w5z_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s5 s6 s8 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (P U CL FR : Z),
    lma_env FR (bv_unsigned s1) ->
    ro_cells psegs m (FR + 448) [C8 (wz 0)] ->
    ro_cells psegs m (FR + 480) [C8 (wz CL)] ->
    ro_cells psegs m (FR + 416) [C8 (wz CL)] ->
    ro_cells psegs m (bv_unsigned s1 + 40) [C8 (wz (FR + 480))] ->
    0 <= CL < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz (lma_ret_f1)) sp gp tp t0 t1 t2 s0 s1 (wz (U)) (wz (CL)) a2 a3 a4 a5 a6 a7 (wz (U)) s3 (wz (FR + 416)) s5 s6 (wz (0)) s8 (wz (P)) (wz (FR + 448)) s11 t3 t4 t5 t6)
                          F (wz (lma_free)) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (0)) a1 a2 a3 a4 a5 a6 a7 (wz (U)) s3 (wz (FR + 416)) s5 s6 (wz (0)) s8 (wz (P)) (wz (FR + 448)) s11 t3 t4 t5 t6)
          F (wz (lma_ret_u2)) fc None m (seg_rom psegs)).

Theorem lma_w5z_proof : lma_w5z_stmt.
Proof.
  unfold lma_w5z_stmt, lma_ret_u2, lma_free. intros until FR.
  intros ENV R448 R480 R416 RSL CR.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. zstep. zstep. zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
  zstep. if_cases KD; zify_cond KD; [|exfalso; lia].
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment W6: bcmp returned 0 (the round trip is exact): on to free(U). *)
Definition lma_w6_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s8 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P U : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz (lma_ret_f1)) sp gp tp t0 t1 t2 s0 s1 (wz (U)) a1 a2 a3 a4 a5 a6 a7 (wz (U)) s3 s4 s5 s6 (wz (N)) s8 (wz (P)) s10 s11 t3 t4 t5 t6)
                          F (wz (lma_free)) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (0)) a1 a2 a3 a4 a5 a6 a7 (wz (U)) s3 s4 s5 s6 (wz (N)) s8 (wz (P)) s10 s11 t3 t4 t5 t6)
          F (wz (lma_ret_mc)) fc None m (seg_rom psegs)).

Theorem lma_w6_proof : lma_w6_stmt.
Proof.
  unfold lma_w6_stmt, lma_ret_mc, lma_ret_f1, lma_free. intros until U.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment W7: the first free returned: on to free(C) (C in s8). *)
Definition lma_w7_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (C : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz (lma_ret_f2)) sp gp tp t0 t1 t2 s0 s1 (wz (C)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 (wz (C)) s9 s10 s11 t3 t4 t5 t6)
                          F (wz (lma_free)) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 (wz (C)) s9 s10 s11 t3 t4 t5 t6)
          F (wz (lma_ret_f1)) fc None m (seg_rom psegs)).

Theorem lma_w7_proof : lma_w7_stmt.
Proof.
  unfold lma_w7_stmt, lma_ret_f1, lma_ret_f2, lma_free. intros until C.
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment W8: the second free returned: the shadow of destLen / dlen / slen is poisoned again, s4 = the fake-stack frame (read from the local at S1), FR is kept in the local at S1 + 40, and the run record's shadow (frame + 32 .. + 352) cleared; on to run_init(r = frame + 32, plan). *)
Definition lma_w8_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s7 s8 s9 s10 t3 t4 t5 t6 x0 x40 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FR : Z) (jr j52 j56 j60 : list byte),
    lma_env FR (bv_unsigned s1) ->
    ro_cells psegs m (bv_unsigned s1 + 56) [C8 (wz ((FR + 1072)))] ->
    ro_cells psegs m (bv_unsigned s1) [C8 x0] ->
    rw_cells psegs m (bv_unsigned s1 + 40) [C8 x40] ->
    rw_cells psegs m (shad FR + 4) [CB 40 jr] ->
    rw_cells psegs m (shad FR + 52) [CB 1 j52] ->
    rw_cells psegs m (shad FR + 56) [CB 1 j56] ->
    rw_cells psegs m (shad FR + 60) [CB 1 j60] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz (lma_ret_ri)) sp gp tp t0 t1 t2 s0 s1 (wz (FR + 32)) (wz ((FR + 1072))) a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) x0 s5 (wz (FR + 32)) s7 s8 s9 s10 (wz FR) t3 t4 t5 t6)
                          F (wz (rta_run_init_entry)) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (shad FR + 4) [CB 40 (repeat (Z_to_bv 8 0) 40)]
                 /\ rw_cells psegs m' (shad FR + 52) [CB 1 [Z_to_bv 8 (-8)]]
                 /\ rw_cells psegs m' (shad FR + 56) [CB 1 [Z_to_bv 8 (-8)]]
                 /\ rw_cells psegs m' (shad FR + 60) [CB 1 [Z_to_bv 8 (-8)]]
                 /\ rw_cells psegs m' (bv_unsigned s1 + 40) [C8 (wz FR)]
                 /\ munch [(shad FR + 52, shad FR + 53); (shad FR + 56, shad FR + 57); (shad FR + 60, shad FR + 61); (bv_unsigned s1 + 40, bv_unsigned s1 + 48); (shad FR + 4, shad FR + 44)] m m'
                 /\ wmono psegs m m'
                 /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) s4 s5 (wz (FR + 32)) s7 s8 s9 s10 (wz FR) t3 t4 t5 t6)
          F (wz (lma_ret_f2)) fc None m (seg_rom psegs)).

Theorem lma_w8_proof : lma_w8_stmt.
Proof.
  unfold lma_w8_stmt, lma_ret_ri, lma_ret_f2, rta_run_init_entry. intros until j60.
  intros ENV RPL R0 R40 SR SH52 SH56 SH60 MI.
  pose proof (munch_refl [(shad FR + 52, shad FR + 53); (shad FR + 56, shad FR + 57); (shad FR + 60, shad FR + 61); (bv_unsigned s1 + 40, bv_unsigned s1 + 48); (shad FR + 4, shad FR + 44)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  destruct ENV as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8).
  zstep. zsb. zsb. zsb. zstep. zstep. do 40 zsb. do 3 zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact (lma_c1s _ _ (repeat (Z_to_bv 8 0) 40) SR)|].
  split; [apply lma_c1; eassumption|]. split; [apply lma_c1; eassumption|]. split; [apply lma_c1; eassumption|].
  split; [eassumption|].
  split; [eassumption|]. split; [eassumption|eassumption].
Qed.

(** Segment W9l: run_init returned, len > 0: r.exp = data, r.exp_n = len; the loop starts (k = 0 in s8, off = 0, finished = 0 in s11, s10 = 4); its first step (every plan / d[] access checked against zero shadow): on to deflate_step(r, data, piece, flush, d[0].out). *)
Definition lma_w9l_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s8 s10 s11 t3 t4 t5 t6 xe xn : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P ND FLAST DIN DOUT DFL FR : Z),
    lma_env FR (bv_unsigned s1) ->
    rw_cells psegs m (FR + 296) [C8 xe; C8 xn] ->
    ro_cells psegs m (bv_unsigned s1 + 48) [C8 (wz (FR + 1120))] ->
    ro_cells psegs m (bv_unsigned s1 + 56) [C8 (wz ((FR + 1072)))] ->
    ro_cells psegs m (FR + 1104) [C4 (wz FLAST); C4 (wz ND)] ->
    ro_cells psegs m (FR + 1120) [C8 (wz DIN); C8 (wz DOUT); C4 (wz DFL)] ->
    zshR psegs m (FR + 1120) 3 ->
    1 <= N < 2 ^ 63 ->
    0 <= P ->
    P + N < 2 ^ 64 ->
    1 <= ND <= 8 ->
    0 <= FLAST <= 1 ->
    0 <= DIN < 2 ^ 64 ->
    0 <= DOUT < 2 ^ 64 ->
    0 <= DFL < 2 ^ 31 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz (lma_ret_ds)) sp gp tp t0 t1 t2 s0 s1 (wz (FR + 32)) (wz (P + 0)) (wz (lma_piece N 0 DIN)) (wz (lma_flush FLAST N 0 DIN DFL)) (wz (DOUT)) a5 a6 a7 (wz (lma_flush FLAST N 0 DIN DFL)) s3 (wz (lma_piece N 0 DIN + 0)) (wz (SHB)) (wz (FR + 32)) (wz (N)) (wz (0)) (wz (P)) (wz (4)) (wz (0)) t3 t4 t5 t6)
                          F (wz (rta_deflate_step_entry)) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (FR + 296) [C8 (wz P); C8 (wz N)]
                 /\ munch [(FR + 296, FR + 312)] m m'
                 /\ wmono psegs m m'
                 /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (SHB)) (wz (FR + 32)) (wz (N)) s8 (wz (P)) s10 s11 t3 t4 t5 t6)
          F (wz (lma_ret_ri)) fc None m (seg_rom psegs)).

Local Ltac lma_if :=
  repeat match goal with
         | |- context [if true then ?a else ?b] => change (if true then a else b) with a
         | |- context [if false then ?a else ?b] => change (if false then a else b) with b
         end.
Lemma lma_eqb00 : bv_eqb (wz 0) (wz 0) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem lma_w9l_proof : lma_w9l_stmt.
Proof.
  unfold lma_w9l_stmt, lma_ret_ri, lma_ret_ds, rta_deflate_step_entry. intros until FR.
  intros ENV RXE R48 R56 RFL RD ZS NR PR PN NDR FLR DINR DOUTR DFLR MI.
  pose proof (munch_refl [(FR + 296, FR + 312)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  destruct ENV as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8).
  pose proof (Z.mod_0_l ND ltac:(lia)) as RJ.
  zsl. zsl. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 10 zstep.
  rewrite (U_inflate_call.ic_remu_zx32 0 ND) by lia.
  rewrite (U_inflate_call.ic_times24 (0 mod ND)) by lia.
  rewrite RJ. rewrite Z.mul_0_r.
  do 2 zstep. rewrite ?Z.add_0_r.
  assert (ZS1 : zshR psegs m1 (FR + 1120) 3).
  { unfold zshR in *. apply (bytes_at_transport psegs [(FR + 296, FR + 312)] m m1 _ _ ZS MU).
    cbn [disjoint_from length repeat Z.of_nat Pos.of_succ_nat Pos.succ]. unfold shad, SHB in *. lia. }
  assert (ZS' : zshR psegs m1 ((FR + 1120) mod 18446744073709551616) 3).
  { rewrite (Z.mod_small (FR + 1120) 18446744073709551616) by lia. exact ZS1. }
  do 4 zstep. if_cases KS; zify_cond KS; [exfalso; lia|].
  zstep. zstep. zstep. if_cases KB; zify_cond KB; [| zstep].
  all: do 5 zstep.
  all: if_cases KC; zify_cond KC; [exfalso; lia|].
  all: do 5 zstep.
  all: rewrite ?U_run_init.ri_sx32_small by lia; rewrite unsigned_lit by lia.
  all: rewrite (lm_snez FLAST FLR).
  all: zstep.
  all: try (match goal with |- context [Z.lxor ?X ?Y <? 1] => rewrite (lm_seqz_xor X Y) by lia end).
  all: zstep; try rewrite lm_land_b2z.
  all: zstep.
  all: match goal with |- context [Z.b2z (?c1 && ?c2)] => destruct (c1 && c2) eqn:EC end; cbn [Z.b2z].
  all: if_cases KD; zify_cond KD; try (exfalso; lia).
  2: zstep. 4: zstep.
  all: do 5 zstep.
  all: zstep.
  all: rewrite ?lma_eqb00; cbn [negb]; lma_if.
  all: do 5 zstep; rewrite ?U_run_init.ri_sx32_small by lia.
  all: unfold lma_flush, lma_piece.
  1, 2: rewrite (Z.min_l (N - 0) DIN) by lia.
  all: try rewrite (Z.min_r (N - 0) DIN) by lia.
  all: rewrite ?Z.sub_0_r in EC |- *; rewrite ?Z.add_0_r; rewrite ?EC; lma_if.
  all: apply evt_done; eexists; split; [reflexivity|].
  all: split; [eassumption|]; split; [eassumption|]; split; eassumption.
Qed.

(** Segment W10l: the loop's deflate_step returned (its answer is not looked at in whole-file mode): finished |= (flush = Z_FINISH), k + 1, off = the new offset OFF; data remains (OFF < len): the next step, on to deflate_step(r, data + OFF, piece, flush, d[(k + 1) mod nd].out). *)
Definition lma_w10l_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P K S6 FLUSH OFF ND FLAST DIN DOUT DFL FR : Z),
    lma_env FR (bv_unsigned s1) ->
    ro_cells psegs m (bv_unsigned s1 + 48) [C8 (wz (FR + 1120))] ->
    ro_cells psegs m (bv_unsigned s1 + 56) [C8 (wz ((FR + 1072)))] ->
    ro_cells psegs m (FR + 1104) [C4 (wz FLAST); C4 (wz ND)] ->
    ro_cells psegs m (FR + 1120 + 24 * ((K + 1) mod ND)) [C8 (wz DIN); C8 (wz DOUT); C4 (wz DFL)] ->
    zshR psegs m (FR + 1120 + 24 * ((K + 1) mod ND)) 3 ->
    1 <= N < 2 ^ 63 ->
    0 <= P ->
    P + N < 2 ^ 64 ->
    1 <= ND <= 8 ->
    0 <= FLAST <= 1 ->
    0 <= K < 2 ^ 62 ->
    0 <= S6 <= 1 ->
    0 <= FLUSH < 2 ^ 31 ->
    0 < OFF < N ->
    0 <= DIN < 2 ^ 64 ->
    0 <= DOUT < 2 ^ 64 ->
    0 <= DFL < 2 ^ 31 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz (lma_ret_ds)) sp gp tp t0 t1 t2 s0 s1 (wz (FR + 32)) (wz (P + OFF)) (wz (lma_piece N OFF DIN)) (wz (lma_flush FLAST N OFF DIN DFL)) (wz (DOUT)) a5 a6 a7 (wz (lma_flush FLAST N OFF DIN DFL)) s3 (wz (lma_piece N OFF DIN + OFF)) (wz (SHB)) (wz (FR + 32)) (wz (N)) (wz (K + 1)) (wz (P)) (wz (4)) (wz (lma_s6 FLUSH S6)) t3 t4 t5 t6)
                          F (wz (rta_deflate_step_entry)) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (FLUSH)) s3 (wz (OFF)) (wz (SHB)) (wz (FR + 32)) (wz (N)) (wz (K)) (wz (P)) (wz (4)) (wz (S6)) t3 t4 t5 t6)
          F (wz (lma_ret_ds)) fc None m (seg_rom psegs)).

Theorem lma_w10l_proof : lma_w10l_stmt.
Proof.
  unfold lma_w10l_stmt, lma_ret_ds, rta_deflate_step_entry, lma_s6. intros until FR.
  intros ENV R48 R56 RFL RD ZS NR PR PN NDR FLR KR S6R FUR OFFR DINR DOUTR DFLR.
  destruct ENV as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8).
  pose proof (Z.mod_pos_bound (K + 1) ND ltac:(lia)) as RJ.
  assert (ZS' : zshR psegs m ((FR + 1120 + 24 * ((K + 1) mod ND)) mod 18446744073709551616) 3).
  { rewrite (Z.mod_small (FR + 1120 + 24 * ((K + 1) mod ND)) 18446744073709551616) by lia. exact ZS. }
  zstep. if_cases KA; zify_cond KA; [| zstep].
  all: zstep; zstep; zstep; if_cases KB; zify_cond KB; [|exfalso; lia].
  all: do 6 zstep.
  all: rewrite (U_inflate_call.ic_remu_zx32 (K + 1) ND) by lia.
  all: rewrite (U_inflate_call.ic_times24 ((K + 1) mod ND)) by lia.
  all: do 2 zstep.
  all: assert (AB : 0 <= FR + 1120 + 24 * ((K + 1) mod ND) /\ FR + 1120 + 24 * ((K + 1) mod ND) + 24 <= 2 ^ 64 /\
                    (FR + 1120 + 24 * ((K + 1) mod ND)) mod 8 = 0) by (split; [lia|split; [lia|]]; Z.div_mod_to_equations; lia).
  all: assert (AM : (FR + 1120 + 24 * ((K + 1) mod ND)) mod 18446744073709551616 = FR + 1120 + 24 * ((K + 1) mod ND))
         by (apply Z.mod_small; lia).
  all: rewrite ?AM in *.
  all: remember (FR + 1120 + 24 * ((K + 1) mod ND)) as A eqn:HA.
  all: do 4 zstep.
  all: if_cases KS; zify_cond KS; [exfalso; lia|].
  all: zstep; zstep; zstep; if_cases KC; zify_cond KC; [| zstep].
  all: do 5 zstep.
  all: if_cases KE; zify_cond KE; [exfalso; lia|].
  all: do 5 zstep.
  all: rewrite ?U_run_init.ri_sx32_small by lia; rewrite unsigned_lit by lia.
  all: rewrite (lm_snez FLAST FLR).
  all: zstep.
  all: try (match goal with |- context [Z.lxor ?X ?Y <? 1] => rewrite (lm_seqz_xor X Y) by lia end).
  all: zstep; try rewrite lm_land_b2z.
  all: zstep.
  all: match goal with |- context [Z.b2z (?c1 && ?c2)] => destruct (c1 && c2) eqn:EC end; cbn [Z.b2z].
  all: if_cases KD; zify_cond KD; try (exfalso; lia).
  2: zstep. 4: zstep. 6: zstep. 8: zstep.
  all: do 5 zstep.
  all: zstep.
  all: rewrite ?lma_eqb00; cbn [negb]; lma_if.
  all: do 5 zstep; rewrite ?U_run_init.ri_sx32_small by lia.
  all: unfold lma_flush, lma_piece.
  all: try rewrite (Z.min_r (N - OFF) DIN) by lia; try rewrite (Z.min_l (N - OFF) DIN) by lia.
  all: rewrite ?EC; lma_if.
  all: destruct (Z.eqb_spec FLUSH 4); try (exfalso; lia); lma_if.
  all: apply evt_done; reflexivity.
Qed.

(** Segment W10f: as W10l with the data used up (OFF = len) and no Z_FINISH sent yet: s4 = the fake-stack frame again (read from the local at S1); the closing step, on to deflate_step(r, data + len, 0, Z_FINISH, d[(k + 1) mod nd].out). *)
Definition lma_w10f_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 t3 t4 t5 t6 x0 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P K FLUSH ND DOUT FR : Z),
    lma_env FR (bv_unsigned s1) ->
    ro_cells psegs m (bv_unsigned s1 + 56) [C8 (wz ((FR + 1072)))] ->
    ro_cells psegs m (bv_unsigned s1) [C8 x0] ->
    ro_cells psegs m (FR + 1108) [C4 (wz ND)] ->
    ro_cells psegs m (FR + 24 * ((K + 1) mod ND) + 1128) [C8 (wz DOUT)] ->
    zshR psegs m (FR + 24 * ((K + 1) mod ND) + 1128) 1 ->
    1 <= N < 2 ^ 63 ->
    0 <= P ->
    P + N < 2 ^ 64 ->
    1 <= ND <= 8 ->
    0 <= K < 2 ^ 62 ->
    0 <= FLUSH < 2 ^ 31 ->
    FLUSH <> 4 ->
    0 <= DOUT < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz (lma_ret_dsf)) sp gp tp t0 t1 t2 s0 s1 (wz (FR + 32)) (wz (P + N)) (wz (0)) (wz (4)) (wz (DOUT)) a5 a6 a7 (wz (FLUSH)) s3 x0 (wz (SHB)) (wz (FR + 32)) (wz (N)) (wz (K + 1)) (wz (P)) (wz (4)) (wz (0)) t3 t4 t5 t6)
                          F (wz (rta_deflate_step_entry)) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (FLUSH)) s3 (wz (N)) (wz (SHB)) (wz (FR + 32)) (wz (N)) (wz (K)) (wz (P)) (wz (4)) (wz (0)) t3 t4 t5 t6)
          F (wz (lma_ret_ds)) fc None m (seg_rom psegs)).

Theorem lma_w10f_proof : lma_w10f_stmt.
Proof.
  unfold lma_w10f_stmt, lma_ret_ds, lma_ret_dsf, rta_deflate_step_entry. intros until FR.
  intros ENV R56 R0 RND RDO ZS NR PR PN NDR KR FR0 F4 DOR.
  destruct ENV as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8).
  pose proof (Z.mod_pos_bound (K + 1) ND ltac:(lia)) as RJ.
  assert (ZS' : zshR psegs m ((FR + 1072 + 24 * ((K + 1) mod ND) + 56) mod 18446744073709551616) 1).
  { replace ((FR + 1072 + 24 * ((K + 1) mod ND) + 56) mod 18446744073709551616) with (FR + 24 * ((K + 1) mod ND) + 1128)
      by (rewrite (Z.mod_small (FR + 1072 + 24 * ((K + 1) mod ND) + 56) 18446744073709551616) by lia; lia).
    exact ZS. }
  assert (RDO' : ro_cells psegs m (FR + 1072 + 24 * ((K + 1) mod ND) + 56) [C8 (wz DOUT)]).
  { replace (FR + 1072 + 24 * ((K + 1) mod ND) + 56) with (FR + 24 * ((K + 1) mod ND) + 1128) by lia.
    exact RDO. }
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  zstep. zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. zstep. zstep. if_cases KC; zify_cond KC; [|exfalso; lia].
  do 8 zstep.
  rewrite (U_inflate_call.ic_remu_zx32 (K + 1) ND) by lia.
  rewrite (U_inflate_call.ic_times24 ((K + 1) mod ND)) by lia.
  zstep.

  do 2 zstep.
  zstep. if_cases KS; zify_cond KS; [exfalso; lia|].
  do 6 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment W10s: as W10l with the data used up and Z_FINISH already sent: s4 = the fake-stack frame again (read from the local at S1); on to stream_done(r, len). *)
Definition lma_w10s_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s5 t3 t4 t5 t6 x0 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P K S6 FLUSH FR : Z),
    lma_env FR (bv_unsigned s1) ->
    ro_cells psegs m (bv_unsigned s1) [C8 x0] ->
    1 <= N < 2 ^ 63 ->
    0 <= K < 2 ^ 62 ->
    0 <= S6 <= 1 ->
    0 <= FLUSH < 2 ^ 31 ->
    lma_s6 FLUSH S6 = 1 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz (lma_ret_sd)) sp gp tp t0 t1 t2 s0 s1 (wz (FR + 32)) (wz (N)) a2 (wz (N)) a4 a5 a6 a7 (wz (FLUSH)) s3 x0 s5 (wz (FR + 32)) (wz (N)) (wz (K + 1)) (wz (P)) (wz (4)) (wz (1)) t3 t4 t5 t6)
                          F (wz (rta_stream_done_entry)) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (FLUSH)) s3 (wz (N)) s5 (wz (FR + 32)) (wz (N)) (wz (K)) (wz (P)) (wz (4)) (wz (S6)) t3 t4 t5 t6)
          F (wz (lma_ret_ds)) fc None m (seg_rom psegs)).

Theorem lma_w10s_proof : lma_w10s_stmt.
Proof.
  unfold lma_w10s_stmt, lma_ret_ds, lma_ret_sd, rta_stream_done_entry. intros until FR.
  intros ENV R0 NR KR S6R FR0 S6E.
  destruct (Z.eqb_spec FLUSH 4) as [E4 | N4].
  - zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
    do 3 zstep.
    zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
    do 2 zstep.
    zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
    do 4 zstep.
    apply evt_done. reflexivity.
  - assert (E6 : S6 = 1) by (unfold lma_s6 in S6E; rewrite (proj2 (Z.eqb_neq FLUSH 4) N4) in S6E; exact S6E).
    subst S6.
    zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
    do 2 zstep.
    zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
    do 2 zstep.
    zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
    do 4 zstep.
    apply evt_done. reflexivity.
Qed.

(** Segment W9z: run_init returned, len = 0: r.exp = data, r.exp_n = 0; no loop step (k = 0 in s8); the closing step, on to deflate_step(r, data, 0, Z_FINISH, d[0].out). *)
Definition lma_w9z_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s8 s10 s11 t3 t4 t5 t6 xe xn : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (P ND DOUT FR : Z),
    lma_env FR (bv_unsigned s1) ->
    rw_cells psegs m (FR + 296) [C8 xe; C8 xn] ->
    ro_cells psegs m (bv_unsigned s1 + 56) [C8 (wz ((FR + 1072)))] ->
    ro_cells psegs m (FR + 1108) [C4 (wz ND)] ->
    ro_cells psegs m (FR + 1128) [C8 (wz DOUT)] ->
    zshR psegs m (FR + 1128) 1 ->
    0 <= P < 2 ^ 64 ->
    1 <= ND <= 8 ->
    0 <= DOUT < 2 ^ 64 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz (lma_ret_dsf)) sp gp tp t0 t1 t2 s0 s1 (wz (FR + 32)) (wz (P + 0)) (wz (0)) (wz (4)) (wz (DOUT)) a5 a6 a7 s2 s3 s4 (wz (SHB)) (wz (FR + 32)) (wz (0)) (wz (0)) (wz (P)) s10 s11 t3 t4 t5 t6)
                          F (wz (rta_deflate_step_entry)) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (FR + 296) [C8 (wz P); C8 (wz 0)]
                 /\ munch [(FR + 296, FR + 312)] m m'
                 /\ wmono psegs m m'
                 /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (SHB)) (wz (FR + 32)) (wz (0)) s8 (wz (P)) s10 s11 t3 t4 t5 t6)
          F (wz (lma_ret_ri)) fc None m (seg_rom psegs)).

Theorem lma_w9z_proof : lma_w9z_stmt.
Proof.
  unfold lma_w9z_stmt, lma_ret_ri, lma_ret_dsf, rta_deflate_step_entry. intros until FR.
  intros ENV RXE R56 RND RDO ZS PR NDR DOR MI.
  pose proof (munch_refl [(FR + 296, FR + 312)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  destruct ENV as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8).
  pose proof (Z.mod_0_l ND ltac:(lia)) as RJ.
  zsl. zsl. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 7 zstep.
  rewrite (U_inflate_call.ic_remu_zx32 0 ND) by lia.
  rewrite (U_inflate_call.ic_times24 (0 mod ND)) by lia.
  rewrite RJ. rewrite Z.mul_0_r.
  do 2 zstep.
  assert (ZS1 : zshR psegs m1 (FR + 1128) 1).
  { unfold zshR in *. apply (bytes_at_transport psegs [(FR + 296, FR + 312)] m m1 _ _ ZS MU).
    cbn [disjoint_from length repeat Z.of_nat Pos.of_succ_nat Pos.succ]. unfold shad, SHB in *. lia. }
  assert (ZS' : zshR psegs m1 ((FR + 1072 + 24 * 0 + 56) mod 18446744073709551616) 1).
  { replace ((FR + 1072 + 24 * 0 + 56) mod 18446744073709551616) with (FR + 1128)
      by (rewrite (Z.mod_small (FR + 1072 + 24 * 0 + 56) 18446744073709551616) by lia; lia).
    exact ZS1. }
  assert (RDO' : ro_cells psegs m1 (FR + 1072 + 24 * 0 + 56) [C8 (wz DOUT)]).
  { replace (FR + 1072 + 24 * 0 + 56) with (FR + 1128) by lia. exact RDO. }
  do 4 zstep. if_cases KS; zify_cond KS; [exfalso; lia|].
  do 6 zstep. rewrite ?Z.add_0_r.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** Segment W11: the closing deflate_step returned: on to stream_done(r, len). *)
Definition lma_w11_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N FR : Z),
    lma_env FR (bv_unsigned s1) ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz (lma_ret_sd)) sp gp tp t0 t1 t2 s0 s1 (wz (FR + 32)) (wz (N)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz (FR + 32)) (wz (N)) s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz (rta_stream_done_entry)) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz (FR + 32)) (wz (N)) s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (lma_ret_dsf)) fc None m (seg_rom psegs)).

Theorem lma_w11_proof : lma_w11_stmt.
Proof.
  unfold lma_w11_stmt, lma_ret_dsf, lma_ret_sd, rta_stream_done_entry. intros until FR.
  intros ENV.
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment W12: stream_done returned, and r.exp_off = len (every expected byte was compared): on to run_end(r, 1). *)
Definition lma_w12_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N FR : Z),
    lma_env FR (bv_unsigned s1) ->
    ro_cells psegs m (FR + 312) [C8 (wz N)] ->
    0 <= N < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz (lma_ret_re)) sp gp tp t0 t1 t2 s0 s1 (wz (FR + 32)) (wz (1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz (FR + 32)) (wz (N)) s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz (rta_run_end_entry)) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz (FR + 32)) (wz (N)) s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (lma_ret_sd)) fc None m (seg_rom psegs)).

Theorem lma_w12_proof : lma_w12_stmt.
Proof.
  unfold lma_w12_stmt, lma_ret_sd, lma_ret_re, rta_run_end_entry. intros until FR.
  intros ENV RN NR.
  zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment W13: run_end returned: the run record's shadow is poisoned, FR read back into s11 from the local at S1 + 40,
    the plan's shadow poisoned, the frame's retired magic stored, and the frame released by s4 = F0:
    __asan_stack_free_5 (fake-stack arm, F0 <> 0, a1 = 1568) or __asan_set_shadow_00 (real-stack arm, F0 = 0,
    a0 = the shadow, a1 = 196). *)
Definition lma_w13_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x0 : word)
         (jr jp : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FR F0 : Z),
    lma_env FR (bv_unsigned s1) ->
    rw_cells psegs m (shad FR + 4) [CB 40 jr] -> rw_cells psegs m (shad FR + 134) [CB 54 jp] ->
    rw_cells psegs m FR [C8 x0] ->
    ro_cells psegs m (bv_unsigned s1 + 40) [C8 (wz FR)] ->
    0 <= F0 < 2 ^ 64 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz (if F0 =? 0 then lma_ret_rr else lma_ret_rf)) sp gp tp t0 t1 t2 s0 s1
                               (wz (if F0 =? 0 then shad FR else F0)) (wz (if F0 =? 0 then 196 else 1568))
                               a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) (wz F0) s5 s6 s7 s8 s9 s10 (wz FR) t3 t4 t5 t6)
                          F (wz (if F0 =? 0 then lma_real_release else lma_fake_release)) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (shad FR + 4) [CB 40 (repeat (Z_to_bv 8 (-8)) 40)]
                 /\ rw_cells psegs m' (shad FR + 134) [CB 54 (repeat (Z_to_bv 8 (-8)) 54)]
                 /\ rw_cells psegs m' FR [C8 (wz 0x45e0360e)]
                 /\ munch [(shad FR + 4, shad FR + 44); (shad FR + 134, shad FR + 188); (FR, FR + 8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) (wz F0) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lma_ret_re) fc None m (seg_rom psegs)).

Theorem lma_w13_proof : lma_w13_stmt.
Proof.
  unfold lma_w13_stmt, lma_ret_re, lma_ret_rr, lma_ret_rf, lma_real_release, lma_fake_release. intros until F0.
  intros ENV SR SJ SF RS1 F0R MI.
  pose proof (munch_refl [(shad FR + 4, shad FR + 44); (shad FR + 134, shad FR + 188); (FR, FR + 8)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  destruct ENV as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8).
  zstep. do 40 zsb. zstep. zstep. do 54 zsb.
  zstep. zstep. zsl. zstep.
  if_cases KA; zify_cond KA.
  - assert (E0 : F0 = 0) by lia. subst F0. do 3 zstep.
    apply evt_done. eexists. split; [reflexivity|].
    split; [exact (lma_c1s _ _ (repeat (Z_to_bv 8 (-8)) 40) SR)|].
    split; [exact (lma_c1s _ _ (repeat (Z_to_bv 8 (-8)) 54) SJ)|].
    split; [exact SF|]. split; [eassumption|]. split; [eassumption|eassumption].
  - do 3 zstep.
    assert (EQF : (F0 =? 0) = false) by (apply Z.eqb_neq; lia). rewrite EQF.
    apply evt_done. eexists. split; [reflexivity|].
    split; [exact (lma_c1s _ _ (repeat (Z_to_bv 8 (-8)) 40) SR)|].
    split; [exact (lma_c1s _ _ (repeat (Z_to_bv 8 (-8)) 54) SJ)|].
    split; [exact SF|]. split; [eassumption|]. split; [eassumption|eassumption].
Qed.

(** Segment W14f: the frame's release returned (fake-stack arm, then the jump to LLVMFuzzerTestOneInput + 0xcd4): a0 = 0, sp = s0 - 192, the callee-saved registers and ra restored from the saved frame (the       zero at +0, the spill area +8 .. +88), and the ret to the caller. *)
Definition lma_w14f_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x x0 : word) (jk : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    stk psegs m lo (bv_unsigned s0 - 192) -> lo <= bv_unsigned s0 - 192 -> bv_unsigned s0 <= 2 ^ 64 ->
    rw_cells psegs m (bv_unsigned s0 - 192)
      [C8 x0; CB 80 jk; C8 s11x; C8 s10x; C8 s9x; C8 s8x; C8 s7x; C8 s6x; C8 s5x; C8 s4x; C8 s3x; C8 s2x; C8 s1x; C8 s0x; C8 rax] ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned s0)) gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned s0))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lma_ret_rf) fc None m (seg_rom psegs)).

Theorem lma_w14f_proof : lma_w14f_stmt.
Proof.
  unfold lma_w14f_stmt, lma_ret_rf. intros until lo.
  intros ST LO TP RW MI.
  assert (E192 : bv_unsigned s0 - 192 = bv_unsigned s0 + -192) by lia.
  rewrite E192 in RW, ST, LO.
  do 18 zstep.
  release_frame RW ST (bv_unsigned s0).
  apply evt_done. split; [reflexivity | exact ST].
Qed.

(** Segment W14r: the frame's release returned (real-stack arm): a0 = 0, sp = s0 - 192, the callee-saved registers and ra restored from the saved frame (the       zero at +0, the spill area +8 .. +88), and the ret to the caller. *)
Definition lma_w14r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x x0 : word) (jk : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    stk psegs m lo (bv_unsigned s0 - 192) -> lo <= bv_unsigned s0 - 192 -> bv_unsigned s0 <= 2 ^ 64 ->
    rw_cells psegs m (bv_unsigned s0 - 192)
      [C8 x0; CB 80 jk; C8 s11x; C8 s10x; C8 s9x; C8 s8x; C8 s7x; C8 s6x; C8 s5x; C8 s4x; C8 s3x; C8 s2x; C8 s1x; C8 s0x; C8 rax] ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned s0)) gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned s0))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lma_ret_rr) fc None m (seg_rom psegs)).

Theorem lma_w14r_proof : lma_w14r_stmt.
Proof.
  unfold lma_w14r_stmt, lma_ret_rr. intros until lo.
  intros ST LO TP RW MI.
  assert (E192 : bv_unsigned s0 - 192 = bv_unsigned s0 + -192) by lia.
  rewrite E192 in RW, ST, LO.
  do 17 zstep.
  release_frame RW ST (bv_unsigned s0).
  apply evt_done. split; [reflexivity | exact ST].
Qed.
