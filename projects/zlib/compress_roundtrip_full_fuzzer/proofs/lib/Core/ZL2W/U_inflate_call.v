(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* rb14-reloc r1 (                     ): 1.3.1 -> 1.4 round-trip image addresses; source md5                                  *)
(** * ZL2W.U_inflate_call — G-W unit (plain 1.3.1 image): inflate_call(r, moved) at        , 109 instructions,
      with expect inlined (          ,           ).  RtLoop's inflate_call: the next inflate step
      st = pl->i[ik % ni]; ik++; is.next_out = obuf; is.avail_out = st.out; inflate(&is, st.flush), checked;
      *moved; then expect(r, obuf, got): in whole-file mode one memcmp against exp + exp_off, in streaming-file
      mode a loop of read / memcmp against the second descriptor.

    Stated in SEGMENTS cut at every call (inflate        , read        , memcmp        ).  Every loop iteration of
    expect's streaming loop makes a call, so each segment is loop-free; the loop itself lives in the composition.
    Segments (pre pc -> post): s1 entry -> inflate; from inflate's return (ic_ret1), one per path: s2m0 whole-file
    got = 0 -> return 0, s2m1 whole-file -> memcmp, s2f0 streaming got = 0 -> return 0, s2fr streaming -> read,
    s2fc streaming -> memcmp; s3 whole-file memcmp returned 0 -> return 0; s4n read < 0 -> return 1, s4p read > 0
    -> memcmp; s5r last chunk matched -> return 0, s5c chunk matched, more to check -> read.  The abort paths
    (bad inflate code, too few expected bytes, read = 0, a mismatch) are excluded by premises; the composition
    proves they are not taken.

    rt_plan: s 0 (28), file_mode 28, finish_last 32, nd 36, ni 40, d[8] 48, i[8] 240; rt_step: in 0, out 8,
    flush 16 (24 bytes).  rt_run: see U_stream_done. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_run_init Core.ZL2W.U_rt_piece.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImage.rt_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition ic_ret1 : Z := (symaddr (Symbols.Plain.s_inflate_call + 0x74)%Z).   (* after jal inflate *)
Definition ic_inflate : Z := (symaddr Symbols.Plain.s_inflate).

Definition ic_frame (ra s0 s1 s2 s3 s4 s5 s6 : word) : list cell :=
  [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** the step index as the image computes it: ik remu (zero-extended) ni, times 24 by two shifts *)
Lemma ic_remu_zx32 : forall x y, 0 <= x < 2 ^ 64 -> 1 <= y < 2 ^ 32 ->
  bv_unsigned (mul_div M_REMU (wz x) (zx32 (wz y))) = x mod y.
Proof.
  intros x y Hx Hy. unfold zx32. rewrite (unsigned_lit y) by lia. rewrite (Z.mod_small y) by lia.
  apply U_rt_piece.remu_val; lia.
Qed.

Lemma ic_times24 : forall k, 0 <= k < 2 ^ 31 ->
  Z.shiftl k 5 mod 18446744073709551616 - Z.shiftl k 3 mod 18446744073709551616 = 24 * k.
Proof.
  intros k Hk. rewrite !Z.shiftl_mul_pow2 by lia. change (2 ^ 5) with 32. change (2 ^ 3) with 8.
  rewrite !Z.mod_small by lia. lia.
Qed.

(** Segment 1: entry to inflate's entry.  The step is pl->i[ik % ni]; is.next_out / is.avail_out are set and ik
    is advanced; s2 keeps is.avail_in (in0), s3 the step's address minus 240. *)
Definition ic_s1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (x1 x2 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R PL MV OB IK NI AIN SIN SOUT SFL : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 ->
    0 <= R -> R + 320 <= 2 ^ 64 -> 0 <= PL -> PL + 432 <= 2 ^ 64 ->
    ro_cells psegs m R [C8 (wz PL)] ->
    ro_cells psegs m (R + 128) [C4 (wz AIN)] -> 0 <= AIN < 2 ^ 31 ->
    rw_cells psegs m (R + 144) [C8 x1; C4 x2] ->
    ro_cells psegs m (R + 240) [C8 (wz OB)] ->
    rw_cells psegs m (R + 248) [C8 (wz IK)] -> 0 <= IK < 2 ^ 64 - 1 ->
    ro_cells psegs m (PL + 40) [C4 (wz NI)] -> 1 <= NI <= 8 ->
    ro_cells psegs m (PL + 24 * (IK mod NI) + 248) [C8 (wz SOUT)] ->
    ro_cells psegs m (PL + 24 * (IK mod NI) + 256) [C4 (wz SFL)] ->
    0 <= SOUT < 2 ^ 64 -> 0 <= SFL < 2 ^ 31 ->
    (R + 320 <= PL \/ PL + 432 <= R) ->
    (bv_unsigned sp <= R \/ R + 320 <= lo) -> (bv_unsigned sp <= PL \/ PL + 432 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a2' a3' : word) (m' : mem),
                 ms' = MS (mkR (wz ic_ret1) (wz (bv_unsigned sp - 64)) gp tp t0 t1 t2 (wz R) (wz MV) (wz (R + 120))
                               (wz SFL) a2' a3' a4 a5 a6 a7 (wz AIN) (wz (PL + 24 * (IK mod NI))) s4 s5 s6 s7 s8 s9
                               s10 s11 t3 t4 t5 t6)
                          F (wz ic_inflate) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp - 64) (ic_frame ra s0 s1 s2 s3 s4 s5 s6)
                 /\ stk psegs m' lo (bv_unsigned sp - 64)
                 /\ rw_cells psegs m' (R + 144) [C8 (wz OB); C4 (wz SOUT)]
                 /\ rw_cells psegs m' (R + 248) [C8 (wz (IK + 1))]
                 /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (R + 144, R + 156); (R + 248, R + 256)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz R) (wz MV) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz inflate_call_entry) fc None m (seg_rom psegs)).

(** After inflate returned [RET] (Z_OK 0, Z_STREAM_END 1 or Z_BUF_ERROR -5): got = st.out - is.avail_out, inf_end
    set on Z_STREAM_END, *moved = got != 0 || is.avail_in != in0; then expect.  One statement per path. *)
Definition ic_moved (k AIN2 AIN : Z) : Z := if (k =? 0) && (AIN2 =? AIN) then 0 else 1.
Definition ic_ret2 : Z := (symaddr (Symbols.Plain.s_inflate_call + 0x170)%Z).   (* after jal memcmp, whole-file mode *)
Definition ic_ret3 : Z := (symaddr (Symbols.Plain.s_inflate_call + 0xf0)%Z).   (* after jal read *)
Definition ic_ret4 : Z := (symaddr (Symbols.Plain.s_inflate_call + 0x128)%Z).   (* after jal memcmp, streaming-file mode *)
Definition ic_read : Z := (symaddr Symbols.Plain.s_read).
Definition ic_memcmp : Z := (symaddr Symbols.Plain.s_bcmp).

(** the cells every post-inflate path reads or writes *)
Definition ic_common (m : mem) (R MV S3 SOUT AOUT AIN2 EFD OB : Z) (xie xmv : word) : Prop :=
  ro_cells psegs m (S3 + 248) [C8 (wz SOUT)] /\ ro_cells psegs m (R + 152) [C4 (wz AOUT)]
  /\ ro_cells psegs m (R + 128) [C4 (wz AIN2)] /\ rw_cells psegs m (R + 256) [C4 xie]
  /\ rw_cells psegs m MV [C4 xmv] /\ ro_cells psegs m (R + 288) [C4 (wz EFD)]
  /\ ro_cells psegs m (R + 240) [C8 (wz OB)].

Definition ic_ranges (R MV S3 RET SOUT AOUT AIN2 AIN EFD : Z) : Prop :=
  0 <= R /\ R + 320 <= 2 ^ 64 /\ 0 <= MV /\ MV + 4 <= 2 ^ 64 /\ 0 <= S3 /\ S3 + 260 <= 2 ^ 64
  /\ (RET = 0 \/ RET = 1 \/ RET = -5) /\ 0 <= AOUT <= SOUT /\ SOUT < 2 ^ 32
  /\ 0 <= AIN2 < 2 ^ 31 /\ 0 <= AIN < 2 ^ 31 /\ - 2 ^ 31 <= EFD < 2 ^ 31
  /\ (MV + 4 <= R \/ R + 320 <= MV) /\ (S3 + 260 <= R \/ R + 320 <= S3 + 248)
  /\ (MV + 4 <= S3 + 248 \/ S3 + 260 <= MV).

Definition ic_ie (RET : Z) (xie : word) : word := if RET =? 1 then wz 1 else xie.

Lemma ic_zx32_small : forall x, 0 <= x < 2 ^ 32 -> zx32 (wz x) = wz x.
Proof. intros x Hx. unfold zx32. rewrite (unsigned_lit x) by lia. rewrite (Z.mod_small x) by lia. reflexivity. Qed.

Lemma ic_moved0 : forall a b, 0 <= a -> 0 <= b -> Z.b2z (0 <? Z.lxor a b) = ic_moved 0 a b.
Proof.
  intros a b Ha Hb. unfold ic_moved. cbn [Z.eqb andb].
  destruct (Z.eqb_spec a b) as [E | E].
  - subst b. rewrite Z.lxor_nilpotent. reflexivity.
  - assert (N : Z.lxor a b <> 0) by (intro H; apply E; apply (proj1 (Z.lxor_eq_0_iff a b)); exact H).
    assert (P : 0 <= Z.lxor a b) by (apply Z.lxor_nonneg; split; intros; lia).
    destruct (Z.ltb_spec 0 (Z.lxor a b)); [reflexivity | lia].
Qed.

(** whole-file mode, got = 0: expect returns 0 at once; inflate_call returns 0. *)
Definition ic_s2m0_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x xie xmv : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R MV S3 RET SOUT AOUT AIN2 AIN EFD OB EN EO : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ic_frame rax s0x s1x s2x s3x s4x s5x s6x) ->
    ic_common m R MV S3 SOUT AOUT AIN2 EFD OB xie xmv -> ic_ranges R MV S3 RET SOUT AOUT AIN2 AIN EFD ->
    EFD < 0 -> SOUT = AOUT ->
    ro_cells psegs m (R + 272) [C8 (wz EN)] -> rw_cells psegs m (R + 280) [C8 (wz EO)] -> 0 <= EO <= EN -> EN < 2 ^ 64 ->
    (bv_unsigned sp + 64 <= R \/ R + 320 <= lo) -> (bv_unsigned sp + 64 <= MV \/ MV + 4 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a1' a2' a3' : word) (m' : mem),
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 64)) gp tp t0 t1 t2 s0x s1x (wz 0) a1' a2' a3' a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 256) [C4 (ic_ie RET xie)]
                 /\ rw_cells psegs m' MV [C4 (wz (ic_moved 0 AIN2 AIN))]
                 /\ rw_cells psegs m' (R + 280) [C8 (wz EO)]
                 /\ stk psegs m' lo (bv_unsigned sp + 64)
                 /\ munch [(R + 256, R + 260); (MV, MV + 4); (R + 280, R + 288)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz MV) (wz RET) a1 a2 a3 a4 a5 a6 a7 (wz AIN) (wz S3) s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (wz ic_ret1) fc None m (seg_rom psegs)).

Theorem ic_s2m0_proof : ic_s2m0_stmt.
Proof.
  unfold ic_s2m0_stmt, ic_ret1, ic_frame. intros until EO.
  intros ST LO FR [C1 [C2 [C3 [C4 [C5 [C6 C7]]]]]] RG EFN KZ CEN CEO REO REN D1 D2 MI.
  destruct RG as (R0 & R1 & M0 & M1 & S0 & S1 & RRET & RAO & RSO & RA2 & RA & REF & DJ1 & DJ2 & DJ3).
  pose proof (munch_refl [(R + 256, R + 260); (MV, MV + 4); (R + 280, R + 288)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  subst SOUT.
  destruct RRET as [-> | [-> | ->]].
  - zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
    zstep. zstep. zstep. zstep. if_cases KB; zify_cond KB; [|exfalso; lia].
    rewrite (ic_zx32_small AOUT) by lia.
    zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
    zstep. zstep. zstep.
    rewrite !U_run_init.ri_sx32_small by lia. rewrite unsigned_lit by lia. rewrite (ic_moved0 AIN2 AIN) by lia.
    zstep. zstep. rewrite !U_run_init.ri_sx32_small by lia.
    zstep. zstep. zstep. if_cases KD; zify_cond KD; [|exfalso; lia].
    zstep. zstep. zstep. zstep. if_cases KE; zify_cond KE; [exfalso; lia|].
    zstep. if_cases KF; zify_cond KF; [|exfalso; lia].
    zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    release_frame FR ST (bv_unsigned sp + 64).
    replace (EO + (AOUT - AOUT)) with EO in * by lia.
    apply evt_done. do 4 eexists. split; [reflexivity|].
    change (ic_ie 0 xie) with xie.
    split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [eassumption|]. split; eassumption.
  - zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
    zstep. zstep. zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
    zstep. U_run_init.zsl.
    rewrite (ic_zx32_small AOUT) by lia.
    zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
    zstep. zstep. zstep.
    rewrite !U_run_init.ri_sx32_small by lia. rewrite unsigned_lit by lia. rewrite (ic_moved0 AIN2 AIN) by lia.
    zstep. zstep. rewrite !U_run_init.ri_sx32_small by lia.
    zstep. zstep. zstep. if_cases KD; zify_cond KD; [|exfalso; lia].
    zstep. zstep. zstep. zstep. if_cases KE; zify_cond KE; [exfalso; lia|].
    zstep. if_cases KF; zify_cond KF; [|exfalso; lia].
    zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    release_frame FR ST (bv_unsigned sp + 64).
    replace (EO + (AOUT - AOUT)) with EO in * by lia.
    apply evt_done. do 4 eexists. split; [reflexivity|].
    change (ic_ie 1 xie) with (wz 1).
    split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [eassumption|]. split; eassumption.
  - zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
    zstep. zstep. if_cases KA2; zify_cond KA2; [exfalso; lia|].
    zstep. zstep. zstep. zstep. if_cases KB; zify_cond KB; [|exfalso; lia].
    rewrite (ic_zx32_small AOUT) by lia.
    zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
    zstep. zstep. zstep.
    rewrite !U_run_init.ri_sx32_small by lia. rewrite unsigned_lit by lia. rewrite (ic_moved0 AIN2 AIN) by lia.
    zstep. zstep. rewrite !U_run_init.ri_sx32_small by lia.
    zstep. zstep. zstep. if_cases KD; zify_cond KD; [|exfalso; lia].
    zstep. zstep. zstep. zstep. if_cases KE; zify_cond KE; [exfalso; lia|].
    zstep. if_cases KF; zify_cond KF; [|exfalso; lia].
    zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    release_frame FR ST (bv_unsigned sp + 64).
    replace (EO + (AOUT - AOUT)) with EO in * by lia.
    apply evt_done. do 4 eexists. split; [reflexivity|].
    change (ic_ie (-5) xie) with xie.
    split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [eassumption|]. split; eassumption.
Qed.

Theorem ic_s1_proof : ic_s1_stmt.
Proof.
  unfold ic_s1_stmt, inflate_call_entry, ic_ret1, ic_inflate, ic_frame. intros until SFL.
  intros ST LO HR0 HR1 HP0 HP1 CPL CAIN RAIN COUT COB CIK RIK CNI RNI CSO CSF RSO RSFL DJ D1 D2 MI.
  pose proof (Z.mod_pos_bound IK NI ltac:(lia)) as RIX.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (R + 144, R + 156); (R + 248, R + 256)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  carve_frame 64%nat ST.
  do 22 zstep.
  rewrite (ic_remu_zx32 IK NI) by lia. rewrite (ic_times24 (IK mod NI)) by lia.
  do 7 zstep.
  rewrite !U_run_init.ri_sx32_small by lia.
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
  split; [eassumption|]. split; eassumption.
Qed.

(** whole-file mode, got > 0 and room in the expected bytes: on to memcmp(obuf, exp + exp_off, got). *)
Definition ic_s2m1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x xie xmv : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R MV S3 RET SOUT AOUT AIN2 AIN EFD OB EXP EN EO : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ic_frame rax s0x s1x s2x s3x s4x s5x s6x) ->
    ic_common m R MV S3 SOUT AOUT AIN2 EFD OB xie xmv -> ic_ranges R MV S3 RET SOUT AOUT AIN2 AIN EFD ->
    EFD < 0 -> AOUT < SOUT ->
    ro_cells psegs m (R + 264) [C8 (wz EXP); C8 (wz EN)] -> rw_cells psegs m (R + 280) [C8 (wz EO)] ->
    0 <= EO <= EN -> 0 <= EXP -> EXP + EN < 2 ^ 64 -> SOUT - AOUT <= EN - EO -> 0 <= OB < 2 ^ 64 ->
    (bv_unsigned sp + 64 <= R \/ R + 320 <= lo) -> (bv_unsigned sp + 64 <= MV \/ MV + 4 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz ic_ret2) sp gp tp t0 t1 t2 (wz R) (wz (SOUT - AOUT)) (wz OB) (wz (EXP + EO))
                               (wz (SOUT - AOUT)) (wz 1) a4 a5 a6 a7 (wz OB) (wz EO) s4 s5 s6 s7 s8 s9 s10 s11
                               t3 t4 t5 t6)
                          F (wz ic_memcmp) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 256) [C4 (ic_ie RET xie)]
                 /\ rw_cells psegs m' MV [C4 (wz 1)]
                 /\ rw_cells psegs m' (bv_unsigned sp) (ic_frame rax s0x s1x s2x s3x s4x s5x s6x)
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(R + 256, R + 260); (MV, MV + 4)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz MV) (wz RET) a1 a2 a3 a4 a5 a6 a7 (wz AIN) (wz S3) s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (wz ic_ret1) fc None m (seg_rom psegs)).

Theorem ic_s2m1_proof : ic_s2m1_stmt.
Proof.
  unfold ic_s2m1_stmt, ic_ret1, ic_ret2, ic_memcmp, ic_frame. intros until EO.
  intros ST LO FR [C1 [C2 [C3 [C4 [C5 [C6 C7]]]]]] RG EFN KP CEX CEO REO RX REX RK ROB D1 D2 MI.
  destruct RG as (R0 & R1 & M0 & M1 & S0 & S1 & RRET & RAO & RSO & RA2 & RA & REF & DJ1 & DJ2 & DJ3).
  pose proof (munch_refl [(R + 256, R + 260); (MV, MV + 4)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  destruct RRET as [-> | [-> | ->]]; unfold ic_ie; cbn [Z.eqb Pos.eqb].
  1: zstep; zstep; if_cases KA; zify_cond KA; [|exfalso; lia];
     zstep; zstep; zstep; zstep; if_cases KB; zify_cond KB; [|exfalso; lia].
  2: zstep; zstep; if_cases KA; zify_cond KA; [|exfalso; lia];
     zstep; zstep; zstep; zstep; if_cases KB; zify_cond KB; [exfalso; lia|];
     zstep; U_run_init.zsl.
  3: zstep; zstep; if_cases KA; zify_cond KA; [exfalso; lia|];
     zstep; zstep; if_cases KA2; zify_cond KA2; [exfalso; lia|];
     zstep; zstep; zstep; zstep; if_cases KB; zify_cond KB; [|exfalso; lia].
  all: rewrite (ic_zx32_small AOUT) by lia.
  all: zstep; if_cases KC; zify_cond KC; [|exfalso; lia].
  all: U_run_init.zsl; zstep; rewrite !U_run_init.ri_sx32_small by lia.
  all: zstep; zstep; zstep; if_cases KD; zify_cond KD; [|exfalso; lia].
  all: zstep; zstep; zstep; zstep; if_cases KE; zify_cond KE; [exfalso; lia|].
  all: zstep; if_cases KF; zify_cond KF; [exfalso; lia|].
  all: zstep; zstep; zstep; zstep; zstep.
  all: apply evt_done; eexists; split; [reflexivity|].
  all: split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|].
  all: split; [eassumption|]; split; eassumption.
Qed.

(** streaming-file mode, got = 0: expect returns 0 at once; inflate_call returns 0. *)
Definition ic_s2f0_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x xie xmv : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R MV S3 RET SOUT AOUT AIN2 AIN EFD OB : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ic_frame rax s0x s1x s2x s3x s4x s5x s6x) ->
    ic_common m R MV S3 SOUT AOUT AIN2 EFD OB xie xmv -> ic_ranges R MV S3 RET SOUT AOUT AIN2 AIN EFD ->
    0 <= EFD -> SOUT = AOUT -> 0 <= OB < 2 ^ 64 ->
    (bv_unsigned sp + 64 <= R \/ R + 320 <= lo) -> (bv_unsigned sp + 64 <= MV \/ MV + 4 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a1' a2' a3' : word) (m' : mem),
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 64)) gp tp t0 t1 t2 s0x s1x (wz 0) a1' a2' a3' a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 256) [C4 (ic_ie RET xie)]
                 /\ rw_cells psegs m' MV [C4 (wz (ic_moved 0 AIN2 AIN))]
                 /\ stk psegs m' lo (bv_unsigned sp + 64)
                 /\ munch [(R + 256, R + 260); (MV, MV + 4)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz MV) (wz RET) a1 a2 a3 a4 a5 a6 a7 (wz AIN) (wz S3) s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (wz ic_ret1) fc None m (seg_rom psegs)).

Theorem ic_s2f0_proof : ic_s2f0_stmt.
Proof.
  unfold ic_s2f0_stmt, ic_ret1, ic_frame. intros until OB.
  intros ST LO FR [C1 [C2 [C3 [C4 [C5 [C6 C7]]]]]] RG EFN KZ ROB D1 D2 MI.
  destruct RG as (R0 & R1 & M0 & M1 & S0 & S1 & RRET & RAO & RSO & RA2 & RA & REF & DJ1 & DJ2 & DJ3).
  pose proof (munch_refl [(R + 256, R + 260); (MV, MV + 4)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  subst SOUT.
  destruct RRET as [-> | [-> | ->]]; unfold ic_ie; cbn [Z.eqb Pos.eqb].
  1: zstep; zstep; if_cases KA; zify_cond KA; [|exfalso; lia];
     zstep; zstep; zstep; zstep; if_cases KB; zify_cond KB; [|exfalso; lia].
  2: zstep; zstep; if_cases KA; zify_cond KA; [|exfalso; lia];
     zstep; zstep; zstep; zstep; if_cases KB; zify_cond KB; [exfalso; lia|];
     zstep; U_run_init.zsl.
  3: zstep; zstep; if_cases KA; zify_cond KA; [exfalso; lia|];
     zstep; zstep; if_cases KA2; zify_cond KA2; [exfalso; lia|];
     zstep; zstep; zstep; zstep; if_cases KB; zify_cond KB; [|exfalso; lia].
  all: rewrite (ic_zx32_small AOUT) by lia.
  all: zstep; if_cases KC; zify_cond KC; [exfalso; lia|].
  all: zstep; zstep; zstep.
  all: rewrite !U_run_init.ri_sx32_small by lia; rewrite unsigned_lit by lia; rewrite (ic_moved0 AIN2 AIN) by lia.
  all: zstep; zstep; rewrite !U_run_init.ri_sx32_small by lia.
  all: zstep; zstep; zstep; if_cases KD; zify_cond KD; [exfalso; lia|].
  all: zstep; if_cases KF; zify_cond KF; [|exfalso; lia].
  all: zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep.
  all: release_frame FR ST (bv_unsigned sp + 64).
  all: apply evt_done; do 4 eexists; split; [reflexivity|].
  all: split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|].
  all: split; eassumption.
Qed.

(** streaming-file mode, got > 0, the buffered expected bytes used up (e_off = e_have):
    on to read(efd, ebuf, min(got, 65536)). *)
Definition ic_s2fr_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x xie xmv : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R MV S3 RET SOUT AOUT AIN2 AIN EFD OB EBUF EH : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ic_frame rax s0x s1x s2x s3x s4x s5x s6x) ->
    ic_common m R MV S3 SOUT AOUT AIN2 EFD OB xie xmv -> ic_ranges R MV S3 RET SOUT AOUT AIN2 AIN EFD ->
    0 <= EFD -> AOUT < SOUT -> 0 <= OB < 2 ^ 64 ->
    ro_cells psegs m (R + 296) [C8 (wz EBUF); C8 (wz EH); C8 (wz EH)] -> 0 <= EBUF < 2 ^ 64 -> 0 <= EH < 2 ^ 64 ->
    (bv_unsigned sp + 64 <= R \/ R + 320 <= lo) -> (bv_unsigned sp + 64 <= MV \/ MV + 4 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz ic_ret3) sp gp tp t0 t1 t2 (wz R) (wz (SOUT - AOUT)) (wz EFD) (wz EBUF)
                               (wz (Z.min (SOUT - AOUT) 65536)) (wz 1) a4 a5 a6 a7 (wz OB) (wz EBUF) (wz EH) s5
                               (wz EH) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz ic_read) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 256) [C4 (ic_ie RET xie)]
                 /\ rw_cells psegs m' MV [C4 (wz 1)]
                 /\ rw_cells psegs m' (bv_unsigned sp) (ic_frame rax s0x s1x s2x s3x s4x s5x s6x)
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(R + 256, R + 260); (MV, MV + 4)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz MV) (wz RET) a1 a2 a3 a4 a5 a6 a7 (wz AIN) (wz S3) s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (wz ic_ret1) fc None m (seg_rom psegs)).

Theorem ic_s2fr_proof : ic_s2fr_stmt.
Proof.
  unfold ic_s2fr_stmt, ic_ret1, ic_ret3, ic_read, ic_frame. intros until EH.
  intros ST LO FR [C1 [C2 [C3 [C4 [C5 [C6 C7]]]]]] RG EFN KP ROB CEB REB REH D1 D2 MI.
  destruct RG as (R0 & R1 & M0 & M1 & S0 & S1 & RRET & RAO & RSO & RA2 & RA & REF & DJ1 & DJ2 & DJ3).
  pose proof (munch_refl [(R + 256, R + 260); (MV, MV + 4)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  destruct RRET as [-> | [-> | ->]]; unfold ic_ie; cbn [Z.eqb Pos.eqb].
  1: zstep; zstep; if_cases KA; zify_cond KA; [|exfalso; lia];
     zstep; zstep; zstep; zstep; if_cases KB; zify_cond KB; [|exfalso; lia].
  2: zstep; zstep; if_cases KA; zify_cond KA; [|exfalso; lia];
     zstep; zstep; zstep; zstep; if_cases KB; zify_cond KB; [exfalso; lia|];
     zstep; U_run_init.zsl.
  3: zstep; zstep; if_cases KA; zify_cond KA; [exfalso; lia|];
     zstep; zstep; if_cases KA2; zify_cond KA2; [exfalso; lia|];
     zstep; zstep; zstep; zstep; if_cases KB; zify_cond KB; [|exfalso; lia].
  all: rewrite (ic_zx32_small AOUT) by lia.
  all: zstep; if_cases KC; zify_cond KC; [|exfalso; lia].
  all: U_run_init.zsl; zstep; rewrite !U_run_init.ri_sx32_small by lia.
  all: zstep; zstep; zstep; if_cases KD; zify_cond KD; [exfalso; lia|].
  all: zstep; if_cases KF; zify_cond KF; [exfalso; lia|].
  all: zstep; zstep; zstep; zstep; if_cases KG; zify_cond KG; [exfalso; lia|].
  all: zstep; zstep; zstep; if_cases KH; zify_cond KH;
    [ zstep; zstep; zstep; rewrite (Z.min_l (SOUT - AOUT) 65536) by lia
    | zstep; zstep; zstep; zstep; rewrite (Z.min_r (SOUT - AOUT) 65536) by lia ].
  all: rewrite !U_run_init.ri_sx32_small by lia.
  all: apply evt_done; eexists; split; [reflexivity|].
  all: split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|].
  all: split; [eassumption|]; split; eassumption.
Qed.

(** streaming-file mode, got > 0, buffered expected bytes left (e_off < e_have):
    on to memcmp(obuf, ebuf + e_off, min(e_have - e_off, got)). *)
Definition ic_s2fc_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x xie xmv : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R MV S3 RET SOUT AOUT AIN2 AIN EFD OB EBUF EH EOFF : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ic_frame rax s0x s1x s2x s3x s4x s5x s6x) ->
    ic_common m R MV S3 SOUT AOUT AIN2 EFD OB xie xmv -> ic_ranges R MV S3 RET SOUT AOUT AIN2 AIN EFD ->
    0 <= EFD -> AOUT < SOUT -> 0 <= OB < 2 ^ 64 ->
    ro_cells psegs m (R + 296) [C8 (wz EBUF); C8 (wz EH); C8 (wz EOFF)] ->
    0 <= EBUF -> 0 <= EOFF < EH -> EBUF + EH < 2 ^ 64 ->
    (bv_unsigned sp + 64 <= R \/ R + 320 <= lo) -> (bv_unsigned sp + 64 <= MV \/ MV + 4 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz ic_ret4) sp gp tp t0 t1 t2 (wz R) (wz (SOUT - AOUT)) (wz OB) (wz (EBUF + EOFF))
                               (wz (Z.min (EH - EOFF) (SOUT - AOUT))) (wz 1) a4 a5 a6 a7 (wz OB) (wz EBUF) (wz EH)
                               (wz (Z.min (EH - EOFF) (SOUT - AOUT))) (wz EOFF) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz ic_memcmp) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 256) [C4 (ic_ie RET xie)]
                 /\ rw_cells psegs m' MV [C4 (wz 1)]
                 /\ rw_cells psegs m' (bv_unsigned sp) (ic_frame rax s0x s1x s2x s3x s4x s5x s6x)
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(R + 256, R + 260); (MV, MV + 4)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz MV) (wz RET) a1 a2 a3 a4 a5 a6 a7 (wz AIN) (wz S3) s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (wz ic_ret1) fc None m (seg_rom psegs)).

Theorem ic_s2fc_proof : ic_s2fc_stmt.
Proof.
  unfold ic_s2fc_stmt, ic_ret1, ic_ret4, ic_memcmp, ic_frame. intros until EOFF.
  intros ST LO FR [C1 [C2 [C3 [C4 [C5 [C6 C7]]]]]] RG EFN KP ROB CEB REB REO REH D1 D2 MI.
  destruct RG as (R0 & R1 & M0 & M1 & S0 & S1 & RRET & RAO & RSO & RA2 & RA & REF & DJ1 & DJ2 & DJ3).
  pose proof (munch_refl [(R + 256, R + 260); (MV, MV + 4)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  destruct RRET as [-> | [-> | ->]]; unfold ic_ie; cbn [Z.eqb Pos.eqb].
  1: zstep; zstep; if_cases KA; zify_cond KA; [|exfalso; lia];
     zstep; zstep; zstep; zstep; if_cases KB; zify_cond KB; [|exfalso; lia].
  2: zstep; zstep; if_cases KA; zify_cond KA; [|exfalso; lia];
     zstep; zstep; zstep; zstep; if_cases KB; zify_cond KB; [exfalso; lia|];
     zstep; U_run_init.zsl.
  3: zstep; zstep; if_cases KA; zify_cond KA; [exfalso; lia|];
     zstep; zstep; if_cases KA2; zify_cond KA2; [exfalso; lia|];
     zstep; zstep; zstep; zstep; if_cases KB; zify_cond KB; [|exfalso; lia].
  all: rewrite (ic_zx32_small AOUT) by lia.
  all: zstep; if_cases KC; zify_cond KC; [|exfalso; lia].
  all: U_run_init.zsl; zstep; rewrite !U_run_init.ri_sx32_small by lia.
  all: zstep; zstep; zstep; if_cases KD; zify_cond KD; [exfalso; lia|].
  all: zstep; if_cases KF; zify_cond KF; [exfalso; lia|].
  all: zstep; zstep; zstep; zstep; if_cases KG; zify_cond KG; [|exfalso; lia].
  all: zstep; zstep; if_cases KH; zify_cond KH;
    [ zstep; zstep; zstep; zstep; rewrite (Z.min_l (EH - EOFF) (SOUT - AOUT)) by lia
    | zstep; zstep; zstep; zstep; zstep; rewrite (Z.min_r (EH - EOFF) (SOUT - AOUT)) by lia ].
  all: apply evt_done; eexists; split; [reflexivity|].
  all: split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|].
  all: split; [eassumption|]; split; eassumption.
Qed.

(** whole-file mode, memcmp returned 0 (the bytes matched): exp_off += got; inflate_call returns 0. *)
Definition ic_s3_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R K EO : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ic_frame rax s0x s1x s2x s3x s4x s5x s6x) ->
    0 <= R -> R + 320 <= 2 ^ 64 ->
    rw_cells psegs m (R + 280) [C8 (wz EO)] -> 0 <= EO -> 0 <= K -> EO + K < 2 ^ 64 ->
    (bv_unsigned sp + 64 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 64)) gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 280) [C8 (wz (EO + K))]
                 /\ stk psegs m' lo (bv_unsigned sp + 64)
                 /\ munch [(R + 280, R + 288)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz K) (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 (wz EO) s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (wz ic_ret2) fc None m (seg_rom psegs)).

Theorem ic_s3_proof : ic_s3_stmt.
Proof.
  unfold ic_s3_stmt, ic_ret2, ic_frame. intros until EO.
  intros ST LO FR R0 R1 CEO REO RK RKE D1 MI.
  pose proof (munch_refl [(R + 280, R + 288)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  release_frame FR ST (bv_unsigned sp + 64).
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** streaming-file mode, read returned [N] < 0: inflate_call returns 1. *)
Definition ic_s4n_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo N : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ic_frame rax s0x s1x s2x s3x s4x s5x s6x) ->
    - 2 ^ 63 <= N < 0 ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 64)) gp tp t0 t1 t2 s0x s1x (wz 1) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 64))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz N) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ic_ret3) fc None m (seg_rom psegs)).

Theorem ic_s4n_proof : ic_s4n_stmt.
Proof.
  unfold ic_s4n_stmt, ic_ret3, ic_frame. intros until N.
  intros ST LO FR RN MI.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  release_frame FR ST (bv_unsigned sp + 64).
  apply evt_done. split; [reflexivity | exact ST].
Qed.

(** streaming-file mode, read returned [N] > 0 bytes into ebuf: e_have = N, e_off = 0; on to
    memcmp(q, ebuf, min(N, k)) with k the bytes still to check. *)
Definition ic_s4p_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x xeh xeo : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R K Q N EBUF : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ic_frame rax s0x s1x s2x s3x s4x s5x s6x) ->
    0 <= R -> R + 320 <= 2 ^ 64 ->
    ro_cells psegs m (R + 296) [C8 (wz EBUF)] -> rw_cells psegs m (R + 304) [C8 xeh; C8 xeo] ->
    0 <= EBUF < 2 ^ 64 -> 0 < N < 2 ^ 63 -> 1 <= K < 2 ^ 32 -> 0 <= Q < 2 ^ 64 ->
    (bv_unsigned sp + 64 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz ic_ret4) sp gp tp t0 t1 t2 (wz R) (wz K) (wz Q) (wz EBUF) (wz (Z.min N K))
                               a3 a4 a5 a6 a7 (wz Q) (wz EBUF) (wz N) (wz (Z.min N K)) (wz 0) s7 s8 s9 s10 s11
                               t3 t4 t5 t6)
                          F (wz ic_memcmp) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 304) [C8 (wz N); C8 (wz 0)]
                 /\ rw_cells psegs m' (bv_unsigned sp) (ic_frame rax s0x s1x s2x s3x s4x s5x s6x)
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(R + 304, R + 320)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz K) (wz N) a1 a2 a3 a4 a5 a6 a7 (wz Q) s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (wz ic_ret3) fc None m (seg_rom psegs)).

Theorem ic_s4p_proof : ic_s4p_stmt.
Proof.
  unfold ic_s4p_stmt, ic_ret3, ic_ret4, ic_memcmp, ic_frame. intros until EBUF.
  intros ST LO FR R0 R1 CEB CEH REB RN RK RQ D1 MI.
  pose proof (munch_refl [(R + 304, R + 320)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. zstep. zstep. U_run_init.zsl.
  zstep. zstep. if_cases KH; zify_cond KH;
    [ zstep; zstep; zstep; zstep; rewrite (Z.min_l N K) by lia; replace (N - 0) with N by lia
    | zstep; zstep; zstep; zstep; zstep; rewrite (Z.min_r N K) by lia ].
  all: apply evt_done; eexists; split; [reflexivity|].
  all: split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|].
  all: split; eassumption.
Qed.

(** streaming-file mode, memcmp returned 0 and the chunk [S5] was the last one (k = S5):
    e_off += S5; inflate_call returns 0. *)
Definition ic_s5r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x xeo : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R K Q EH EOFF : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ic_frame rax s0x s1x s2x s3x s4x s5x s6x) ->
    0 <= R -> R + 320 <= 2 ^ 64 ->
    rw_cells psegs m (R + 312) [C8 xeo] ->
    1 <= K < 2 ^ 32 -> 0 <= Q -> Q + K < 2 ^ 64 -> 0 <= EOFF -> EOFF + K < 2 ^ 64 -> 0 <= EH < 2 ^ 64 ->
    (bv_unsigned sp + 64 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 64)) gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6x s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 312) [C8 (wz (EOFF + K))]
                 /\ stk psegs m' lo (bv_unsigned sp + 64)
                 /\ munch [(R + 312, R + 320)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz K) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz Q) s3 (wz EH) (wz K) (wz EOFF)
               s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ic_ret4) fc None m (seg_rom psegs)).

Theorem ic_s5r_proof : ic_s5r_stmt.
Proof.
  unfold ic_s5r_stmt, ic_ret4, ic_frame. intros until EOFF.
  intros ST LO FR R0 R1 CEO RK RQ RQK REO REK REH D1 MI.
  pose proof (munch_refl [(R + 312, R + 320)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. zstep. zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  release_frame FR ST (bv_unsigned sp + 64).
  replace (K + EOFF) with (EOFF + K) in * by lia.
  apply evt_done. eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

(** streaming-file mode, memcmp returned 0, more to check (S5 < k), and the chunk used up the buffered bytes
    (e_off + S5 = e_have): q += S5, k -= S5, e_off = e_have; round the loop to read(efd, ebuf, min(k, 65536)). *)
Definition ic_s5c_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x xeo : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R K Q EBUF EH EOFF S5 EFD : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ic_frame rax s0x s1x s2x s3x s4x s5x s6x) ->
    0 <= R -> R + 320 <= 2 ^ 64 ->
    ro_cells psegs m (R + 288) [C4 (wz EFD)] -> rw_cells psegs m (R + 312) [C8 xeo] ->
    0 <= EFD < 2 ^ 31 -> 1 <= S5 < K -> K < 2 ^ 32 -> 0 <= Q -> Q + K < 2 ^ 64 ->
    0 <= EOFF -> EOFF + S5 = EH -> EH < 2 ^ 64 -> 0 <= EBUF < 2 ^ 64 ->
    (bv_unsigned sp + 64 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz ic_ret3) sp gp tp t0 t1 t2 (wz R) (wz (K - S5)) (wz EFD) (wz EBUF)
                               (wz (Z.min (K - S5) 65536)) a3 a4 a5 a6 a7 (wz (Q + S5)) (wz EBUF) (wz EH) (wz S5)
                               (wz EH) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz ic_read) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 312) [C8 (wz EH)]
                 /\ rw_cells psegs m' (bv_unsigned sp) (ic_frame rax s0x s1x s2x s3x s4x s5x s6x)
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(R + 312, R + 320)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz K) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz Q) (wz EBUF) (wz EH) (wz S5)
               (wz EOFF) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ic_ret4) fc None m (seg_rom psegs)).

Theorem ic_s5c_proof : ic_s5c_stmt.
Proof.
  unfold ic_s5c_stmt, ic_ret3, ic_ret4, ic_read, ic_frame. intros until EFD.
  intros ST LO FR R0 R1 CFD CEO RFD RS5 RK RQ RQK REO REH REH2 REB D1 MI.
  pose proof (munch_refl [(R + 312, R + 320)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. zstep. zstep. zstep. if_cases KB; zify_cond KB; [|exfalso; lia].
  zstep. if_cases KG; zify_cond KG; [exfalso; lia|].
  zstep. zstep. zstep. if_cases KH; zify_cond KH;
    [ zstep; zstep; zstep; rewrite (Z.min_l (K - S5) 65536) by lia
    | zstep; zstep; zstep; zstep; rewrite (Z.min_r (K - S5) 65536) by lia ].
  all: rewrite !U_run_init.ri_sx32_small by lia.
  all: replace (S5 + EOFF) with EH in * by lia.
  all: apply evt_done; eexists; split; [reflexivity|].
  all: split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|].
  all: split; eassumption.
Qed.
