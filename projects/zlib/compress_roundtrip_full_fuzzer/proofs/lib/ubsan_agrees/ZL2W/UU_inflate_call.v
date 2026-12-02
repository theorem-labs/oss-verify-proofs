(* ZL2W/UU_inflate_call.v: inflate_call's statements for zlib-compress_roundtrip_full_fuzzer-repro-ubsan, written by a STATEMENT unit from the frozen plain file U_inflate_call.v (md5                                 ).
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
   Every segment Theorem carries its own proof; the owner reviews and freezes the file. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require Import RtImageU U_rt_u16 U_rt_piece U_run_init U_inflate_call UU_rt_cur UU_run_init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require U_cells_conv.


Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageU.rtu_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** inflate_call(r, moved) at         (UBSan image), 138 instructions, frame 64: ra at 56, s0..s5 at 48..8, sp+0 unused.
    Calls: inflate         (returns to        ), read         (to        ), memcmp         (whole-file site to
           , streaming site to        ); abort        .  UBSan traps ([unimp] at        ): r and moved alignment,
    pl and ebuf / exp / obuf null checks, pointer-overflow checks; excluded by premises, as the abort paths are.
    Layout as in the plain file: rt_plan i[8] at 240 (step: in 0, out 8, flush 16); rt_run: is at 120 (avail_in
    128, next_out 144, avail_out 152), obuf 240, ik 248, inf_end 256, moved-state, exp 264, exp_n 272, exp_off 280,
    efd 288, ebuf 296, e_h 304, e_off 312. *)

Definition icu_inflate : Z := (symaddr Symbols.Ubsan.s_inflate).
Definition icu_ret1 : Z := (symaddr (Symbols.Ubsan.s_inflate_call + 0x94)%Z).   (* after jal inflate *)
Definition icu_read : Z := (symaddr Symbols.Ubsan.s_read).
Definition icu_memcmp : Z := (symaddr Symbols.Ubsan.s_bcmp).
Definition icu_ret2 : Z := (symaddr (Symbols.Ubsan.s_inflate_call + 0x1e0)%Z).   (* after jal memcmp, whole-file mode *)
Definition icu_ret3 : Z := (symaddr (Symbols.Ubsan.s_inflate_call + 0x114)%Z).   (* after jal read *)
Definition icu_ret4 : Z := (symaddr (Symbols.Ubsan.s_inflate_call + 0x16c)%Z).   (* after jal memcmp, streaming-file mode *)

(** the cells every post-inflate path reads or writes; ST is the step's address (pl + 240 + 24 (ik mod ni)) *)
Definition icu_common (m : mem) (R MV ST SOUT AOUT AIN2 EFD OB : Z) (xie xmv : word) : Prop :=
  ro_cells psegs m (ST + 8) [C8 (wz SOUT)] /\ ro_cells psegs m (R + 152) [C4 (wz AOUT)]
  /\ ro_cells psegs m (R + 128) [C4 (wz AIN2)] /\ rw_cells psegs m (R + 256) [C4 xie]
  /\ rw_cells psegs m MV [C4 xmv] /\ ro_cells psegs m (R + 288) [C4 (wz EFD)]
  /\ ro_cells psegs m (R + 240) [C8 (wz OB)].

Definition icu_ranges (R MV ST RET SOUT AOUT AIN2 AIN EFD : Z) : Prop :=
  0 <= R /\ R + 320 <= 2 ^ 64 /\ 0 <= MV /\ MV + 4 <= 2 ^ 64 /\ MV mod 4 = 0 /\ 0 <= ST /\ ST + 20 <= 2 ^ 64
  /\ (RET = 0 \/ RET = 1 \/ RET = -5) /\ 0 <= AOUT <= SOUT /\ SOUT < 2 ^ 32
  /\ 0 <= AIN2 < 2 ^ 31 /\ 0 <= AIN < 2 ^ 31 /\ - 2 ^ 31 <= EFD < 2 ^ 31
  /\ (MV + 4 <= R \/ R + 320 <= MV) /\ (ST + 20 <= R \/ R + 320 <= ST + 8)
  /\ (MV + 4 <= ST + 8 \/ ST + 20 <= MV).

Lemma icu_zx32_small : forall x, 0 <= x < 2 ^ 32 -> zx32 (wz x) = wz x.
Proof. intros x Hx. unfold zx32. rewrite (unsigned_lit x) by lia. rewrite (Z.mod_small x) by lia. reflexivity. Qed.

Lemma icu_xor_ones64 : forall x, 0 <= x < 2 ^ 64 -> Z.lxor x 18446744073709551615 = 18446744073709551615 - x.
Proof.
  intros x Hx.
  pose proof (Z.add_lxor_2land x 18446744073709551615) as H.
  assert (L : Z.land x 18446744073709551615 = x).
  { destruct (Z.eq_dec x 0) as [->|Hn]; [reflexivity|].
    change 18446744073709551615 with (Z.ones 64). apply Z.land_ones_low; [lia|].
    apply Z.log2_lt_pow2; lia. }
  rewrite L in H. lia.
Qed.

Lemma icu_xor_guard : forall a b, 0 < a -> 0 < b -> Z.lxor (Z.b2z (0 <? a)) (Z.b2z (b <? 1)) = 1.
Proof.
  intros a b Ha Hb.
  assert (E1 : (0 <? a) = true) by (apply Z.ltb_lt; lia).
  assert (E2 : (b <? 1) = false) by (apply Z.ltb_ge; lia).
  rewrite E1, E2. reflexivity.
Qed.

Lemma icu_land3 : forall x, 0 <= x -> Z.land x 3 = x mod 4.
Proof. intros x Hx. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. reflexivity. Qed.

(** Segment 1: entry to inflate's entry. *)
Definition icu_s1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (x1 x2 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R PL MV OB IK NI AIN SIN SOUT SFL : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 ->
    0 <= R -> R mod 8 = 0 -> R + 320 <= 2 ^ 64 -> 0 < PL -> PL mod 8 = 0 -> PL + 432 <= 2 ^ 64 ->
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
    evt psegs (fun ms' => exists (u : word) (m' : mem),
                 ms' = MS (mkR (wz icu_ret1) (wz (bv_unsigned sp - 64)) gp tp t0 t1 t2 (wz R) (wz MV) (wz (R + 120))
                               (wz SFL) (wz SOUT) a3 a4 a5 a6 a7 (wz AIN) (wz (PL + 240 + 24 * (IK mod NI))) s4 s5 s6
                               s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz icu_inflate) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp - 64) (ic_frame ra s0 s1 s2 s3 s4 s5 u)
                 /\ stk psegs m' lo (bv_unsigned sp - 64)
                 /\ rw_cells psegs m' (R + 144) [C8 (wz OB); C4 (wz SOUT)]
                 /\ rw_cells psegs m' (R + 248) [C8 (wz (IK + 1))]
                 /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (R + 144, R + 156); (R + 248, R + 256)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz R) (wz MV) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz rtu_inflate_call_entry) fc None m (seg_rom psegs)).

Definition icu_s2m0_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x ux xie xmv : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R MV ST RET SOUT AOUT AIN2 AIN EFD OB EN EO : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ic_frame rax s0x s1x s2x s3x s4x s5x ux) ->
    icu_common m R MV ST SOUT AOUT AIN2 EFD OB xie xmv -> icu_ranges R MV ST RET SOUT AOUT AIN2 AIN EFD ->
    EFD < 0 -> SOUT = AOUT ->
    ro_cells psegs m (R + 272) [C8 (wz EN)] -> rw_cells psegs m (R + 280) [C8 (wz EO)] -> 0 <= EO <= EN -> EN < 2 ^ 64 ->
    (bv_unsigned sp + 64 <= R \/ R + 320 <= lo) -> (bv_unsigned sp + 64 <= MV \/ MV + 4 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a1' a2' a3' : word) (m' : mem),
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 64)) gp tp t0 t1 t2 s0x s1x (wz 0) a1' a2' a3' a4 a5 a6 a7
                               s2x s3x s4x s5x s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 256) [C4 (ic_ie RET xie)]
                 /\ rw_cells psegs m' MV [C4 (wz (ic_moved 0 AIN2 AIN))]
                 /\ rw_cells psegs m' (R + 280) [C8 (wz EO)]
                 /\ stk psegs m' lo (bv_unsigned sp + 64)
                 /\ munch [(R + 256, R + 260); (MV, MV + 4); (R + 280, R + 288)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz MV) (wz RET) a1 a2 a3 a4 a5 a6 a7 (wz AIN) (wz ST) s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (wz icu_ret1) fc None m (seg_rom psegs)).

Definition icu_s2m1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x ux xie xmv : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R MV ST RET SOUT AOUT AIN2 AIN EFD OB EXP EN EO : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ic_frame rax s0x s1x s2x s3x s4x s5x ux) ->
    icu_common m R MV ST SOUT AOUT AIN2 EFD OB xie xmv -> icu_ranges R MV ST RET SOUT AOUT AIN2 AIN EFD ->
    EFD < 0 -> AOUT < SOUT ->
    ro_cells psegs m (R + 264) [C8 (wz EXP); C8 (wz EN)] -> rw_cells psegs m (R + 280) [C8 (wz EO)] ->
    0 <= EO <= EN -> 0 < EXP -> EXP + EN < 2 ^ 64 -> SOUT - AOUT <= EN - EO -> 0 < OB < 2 ^ 64 ->
    (bv_unsigned sp + 64 <= R \/ R + 320 <= lo) -> (bv_unsigned sp + 64 <= MV \/ MV + 4 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz icu_ret2) sp gp tp t0 t1 t2 (wz R) (wz (SOUT - AOUT)) (wz OB) (wz (EXP + EO))
                               (wz (SOUT - AOUT)) (wz 1) a4 a5 a6 a7 (wz OB) (wz EO) s4 s5 s6 s7 s8 s9 s10 s11
                               t3 t4 t5 t6)
                          F (wz icu_memcmp) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 256) [C4 (ic_ie RET xie)]
                 /\ rw_cells psegs m' MV [C4 (wz 1)]
                 /\ rw_cells psegs m' (bv_unsigned sp) (ic_frame rax s0x s1x s2x s3x s4x s5x ux)
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(R + 256, R + 260); (MV, MV + 4)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz MV) (wz RET) a1 a2 a3 a4 a5 a6 a7 (wz AIN) (wz ST) s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (wz icu_ret1) fc None m (seg_rom psegs)).

Definition icu_s2f0_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x ux xie xmv : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R MV ST RET SOUT AOUT AIN2 AIN EFD OB : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ic_frame rax s0x s1x s2x s3x s4x s5x ux) ->
    icu_common m R MV ST SOUT AOUT AIN2 EFD OB xie xmv -> icu_ranges R MV ST RET SOUT AOUT AIN2 AIN EFD ->
    0 <= EFD -> SOUT = AOUT -> 0 <= OB < 2 ^ 64 ->
    (bv_unsigned sp + 64 <= R \/ R + 320 <= lo) -> (bv_unsigned sp + 64 <= MV \/ MV + 4 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a1' a2' a3' : word) (m' : mem),
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 64)) gp tp t0 t1 t2 s0x s1x (wz 0) a1' a2' a3' a4 a5 a6 a7
                               s2x s3x s4x s5x s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 256) [C4 (ic_ie RET xie)]
                 /\ rw_cells psegs m' MV [C4 (wz (ic_moved 0 AIN2 AIN))]
                 /\ stk psegs m' lo (bv_unsigned sp + 64)
                 /\ munch [(R + 256, R + 260); (MV, MV + 4)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz MV) (wz RET) a1 a2 a3 a4 a5 a6 a7 (wz AIN) (wz ST) s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (wz icu_ret1) fc None m (seg_rom psegs)).

Definition icu_s2fr_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x ux xie xmv : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R MV ST RET SOUT AOUT AIN2 AIN EFD OB EBUF EH : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ic_frame rax s0x s1x s2x s3x s4x s5x ux) ->
    icu_common m R MV ST SOUT AOUT AIN2 EFD OB xie xmv -> icu_ranges R MV ST RET SOUT AOUT AIN2 AIN EFD ->
    0 <= EFD -> AOUT < SOUT -> 0 <= OB < 2 ^ 64 ->
    ro_cells psegs m (R + 296) [C8 (wz EBUF); C8 (wz EH); C8 (wz EH)] -> 0 <= EBUF < 2 ^ 64 -> 0 <= EH < 2 ^ 64 ->
    (bv_unsigned sp + 64 <= R \/ R + 320 <= lo) -> (bv_unsigned sp + 64 <= MV \/ MV + 4 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz icu_ret3) sp gp tp t0 t1 t2 (wz R) (wz (SOUT - AOUT)) (wz EFD) (wz EBUF)
                               (wz (Z.min (SOUT - AOUT) 65536)) (wz 1) a4 a5 a6 a7 (wz OB) (wz ST) (wz EH) (wz EH)
                               s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz icu_read) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 256) [C4 (ic_ie RET xie)]
                 /\ rw_cells psegs m' MV [C4 (wz 1)]
                 /\ rw_cells psegs m' (bv_unsigned sp) (ic_frame rax s0x s1x s2x s3x s4x s5x ux)
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(R + 256, R + 260); (MV, MV + 4)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz MV) (wz RET) a1 a2 a3 a4 a5 a6 a7 (wz AIN) (wz ST) s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (wz icu_ret1) fc None m (seg_rom psegs)).

Definition icu_s2fc_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x ux xie xmv : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R MV ST RET SOUT AOUT AIN2 AIN EFD OB EBUF EH EOFF : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ic_frame rax s0x s1x s2x s3x s4x s5x ux) ->
    icu_common m R MV ST SOUT AOUT AIN2 EFD OB xie xmv -> icu_ranges R MV ST RET SOUT AOUT AIN2 AIN EFD ->
    0 <= EFD -> AOUT < SOUT -> 0 < OB < 2 ^ 64 ->
    ro_cells psegs m (R + 296) [C8 (wz EBUF); C8 (wz EH); C8 (wz EOFF)] ->
    0 < EBUF -> 0 <= EOFF < EH -> EBUF + EH < 2 ^ 64 ->
    (bv_unsigned sp + 64 <= R \/ R + 320 <= lo) -> (bv_unsigned sp + 64 <= MV \/ MV + 4 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz icu_ret4) sp gp tp t0 t1 t2 (wz R) (wz (SOUT - AOUT)) (wz OB) (wz (EBUF + EOFF))
                               (wz (Z.min (EH - EOFF) (SOUT - AOUT))) (wz 1) a4 a5 a6 a7 (wz OB)
                               (wz (Z.min (EH - EOFF) (SOUT - AOUT))) (wz EOFF) (wz EH)
                               s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz icu_memcmp) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 256) [C4 (ic_ie RET xie)]
                 /\ rw_cells psegs m' MV [C4 (wz 1)]
                 /\ rw_cells psegs m' (bv_unsigned sp) (ic_frame rax s0x s1x s2x s3x s4x s5x ux)
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(R + 256, R + 260); (MV, MV + 4)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz MV) (wz RET) a1 a2 a3 a4 a5 a6 a7 (wz AIN) (wz ST) s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (wz icu_ret1) fc None m (seg_rom psegs)).

(** whole-file memcmp returned 0: expect advances exp_off by K and returns 0. *)
Definition icu_s3_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x ux : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo R K EO : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ic_frame rax s0x s1x s2x s3x s4x s5x ux) ->
    0 <= R -> R + 320 <= 2 ^ 64 ->
    rw_cells psegs m (R + 280) [C8 (wz EO)] -> 0 <= EO -> 0 <= K -> EO + K < 2 ^ 64 ->
    (bv_unsigned sp + 64 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a1' a2' a3' : word) (m' : mem),
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 64)) gp tp t0 t1 t2 s0x s1x (wz 0) a1' a2' a3' a4 a5 a6 a7
                               s2x s3x s4x s5x s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 280) [C8 (wz (EO + K))]
                 /\ stk psegs m' lo (bv_unsigned sp + 64)
                 /\ munch [(R + 280, R + 288)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz K) (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 (wz EO) s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (wz icu_ret2) fc None m (seg_rom psegs)).

(** streaming read returned a negative count: inflate_call returns 1. *)
Definition icu_s4n_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x ux : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo N : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ic_frame rax s0x s1x s2x s3x s4x s5x ux) ->
    - 2 ^ 63 <= N < 0 ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 64)) gp tp t0 t1 t2 s0x s1x (wz 1) a1 a2 a3 a4 a5 a6 a7
                               s2x s3x s4x s5x s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 64))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz N) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz icu_ret3) fc None m (seg_rom psegs)).

(** streaming read returned N > 0 (N = 0 aborts): e_h = N, e_off = 0, then memcmp(obuf, ebuf, min N K). *)
Definition icu_s4p_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x ux xeh xeo : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R K Q N EBUF : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ic_frame rax s0x s1x s2x s3x s4x s5x ux) ->
    0 <= R -> R + 320 <= 2 ^ 64 ->
    ro_cells psegs m (R + 296) [C8 (wz EBUF)] -> rw_cells psegs m (R + 304) [C8 xeh; C8 xeo] ->
    0 < EBUF < 2 ^ 64 -> 0 < N < 2 ^ 63 -> 1 <= K < 2 ^ 32 -> 0 < Q < 2 ^ 64 ->
    (bv_unsigned sp + 64 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz icu_ret4) sp gp tp t0 t1 t2 (wz R) (wz K) (wz Q) (wz EBUF) (wz (Z.min N K))
                               a3 a4 a5 a6 a7 (wz Q) (wz (Z.min N K)) (wz 0) (wz N) s6 s7 s8 s9 s10 s11
                               t3 t4 t5 t6)
                          F (wz icu_memcmp) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 304) [C8 (wz N); C8 (wz 0)]
                 /\ rw_cells psegs m' (bv_unsigned sp) (ic_frame rax s0x s1x s2x s3x s4x s5x ux)
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(R + 304, R + 320)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz K) (wz N) a1 a2 a3 a4 a5 a6 a7 (wz Q) s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (wz icu_ret3) fc None m (seg_rom psegs)).

(** streaming memcmp matched and the chunk was all that was left (K = chunk): e_off += K, return 0. *)
Definition icu_s5r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x ux xeo : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R K Q EH EOFF : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ic_frame rax s0x s1x s2x s3x s4x s5x ux) ->
    0 <= R -> R + 320 <= 2 ^ 64 ->
    rw_cells psegs m (R + 312) [C8 xeo] ->
    1 <= K < 2 ^ 32 -> 0 < Q -> Q + K < 2 ^ 64 -> 0 <= EOFF -> EOFF + K < 2 ^ 64 -> 0 <= EH < 2 ^ 64 ->
    (bv_unsigned sp + 64 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a1' a2' a3' : word) (m' : mem),
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 64)) gp tp t0 t1 t2 s0x s1x (wz 0) a1' a2' a3' a4 a5 a6 a7
                               s2x s3x s4x s5x s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 312) [C8 (wz (EOFF + K))]
                 /\ stk psegs m' lo (bv_unsigned sp + 64)
                 /\ munch [(R + 312, R + 320)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz K) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz Q) (wz K) (wz EOFF) (wz EH)
               s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz icu_ret4) fc None m (seg_rom psegs)).

(** streaming memcmp matched, chunk S5 < K: e_off = e_h, then the loop reads again. *)
Definition icu_s5c_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x ux xeo : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (lo R K Q EBUF EH EOFF S5 EFD : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) (ic_frame rax s0x s1x s2x s3x s4x s5x ux) ->
    0 <= R -> R + 320 <= 2 ^ 64 ->
    ro_cells psegs m (R + 288) [C4 (wz EFD)] -> ro_cells psegs m (R + 296) [C8 (wz EBUF)] ->
    rw_cells psegs m (R + 304) [C8 (wz EH); C8 xeo] ->
    0 <= EFD < 2 ^ 31 -> 1 <= S5 < K -> K < 2 ^ 32 -> 0 < Q -> Q + K < 2 ^ 64 ->
    0 <= EOFF -> EOFF + S5 = EH -> EH < 2 ^ 64 -> 0 <= EBUF < 2 ^ 64 ->
    (bv_unsigned sp + 64 <= R \/ R + 320 <= lo) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz icu_ret3) sp gp tp t0 t1 t2 (wz R) (wz (K - S5)) (wz EFD) (wz EBUF)
                               (wz (Z.min (K - S5) 65536)) a3 a4 a5 a6 a7 (wz (Q + S5)) (wz S5) (wz EH) (wz EH)
                               s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz icu_read) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (R + 312) [C8 (wz EH)]
                 /\ rw_cells psegs m' (bv_unsigned sp) (ic_frame rax s0x s1x s2x s3x s4x s5x ux)
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(R + 312, R + 320)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 (wz R) (wz K) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz Q) (wz S5) (wz EOFF) (wz EH)
               s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz icu_ret4) fc None m (seg_rom psegs)).

Theorem icu_s1_proof : icu_s1_stmt.
Proof.
  unfold icu_s1_stmt, rtu_inflate_call_entry, icu_ret1, icu_inflate, ic_frame. intros until SFL.
  intros HST LO HR0 HR8 HR1 HP0 HP8 HP1 CPL CAIN RAIN COUT COB CIK RIK CNI RNI CSO CSF RSO RSFL DJ D1 D2 MI.
  pose proof (Z.mod_pos_bound IK NI ltac:(lia)) as RIX.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (R + 144, R + 156); (R + 248, R + 256)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct HST as [? _]; assumption).
  replace (PL + 24 * (IK mod NI) + 248) with (PL + 240 + 24 * (IK mod NI) + 8) in CSO by lia.
  replace (PL + 24 * (IK mod NI) + 256) with (PL + 240 + 24 * (IK mod NI) + 16) in CSF by lia.
  carve_frame 64%nat HST.
  do 11 zstep.
  if_cases KA; zify_cond KA; try (rewrite UU_rt_cur.land7_mod8 in KA by lia; exfalso; lia).
  zstep. zstep. if_cases KB; zify_cond KB; try (rewrite ?unsigned_lit in KB by lia; rewrite ?UU_rt_cur.land7_mod8 in KB by lia; exfalso; lia).
  zstep. zstep. zstep. if_cases KC; zify_cond KC; try (rewrite ?unsigned_lit in KC by lia; rewrite ?UU_rt_cur.land7_mod8 in KC by lia; exfalso; lia).
  zstep. zstep. if_cases KD; zify_cond KD; try (rewrite ?icu_zx32_small in KD by lia; rewrite ?unsigned_lit in KD by lia; rewrite ?UU_rt_cur.land7_mod8 in KD by lia; exfalso; lia).
  do 6 zstep.
  rewrite (ic_remu_zx32 IK NI) by lia. rewrite (ic_times24 (IK mod NI)) by lia.
  zstep. zstep. if_cases KE; zify_cond KE; try (rewrite ?icu_xor_ones64 in KE by lia; rewrite ?unsigned_lit in KE by lia; rewrite ?UU_rt_cur.land7_mod8 in KE by lia; exfalso; lia).
  do 10 zstep.
  rewrite !U_run_init.ri_sx32_small by lia.
  zstep.
  pose proof (U_cells_conv.cc_cb8 psegs _ _ [] _ _ FR) as FRW.
  apply evt_done. do 2 eexists. split; [repeat (f_equal; try reflexivity) | ].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
  split; [eassumption|]. split; eassumption.
Qed.

Theorem icu_s2m0_proof : icu_s2m0_stmt.
Proof.
  unfold icu_s2m0_stmt, icu_ret1, ic_frame. intros until EO.
  intros HST LO FR [C1 [C2 [C3 [C4 [C5 [C6 C7]]]]]] RG EFN KZ CEN CEO REO REN D1 D2 MI.
  destruct RG as (R0 & R1 & M0 & M1 & MA & S0 & S1 & RRET & RAO & RSO & RA2 & RA & REF & DJ1 & DJ2 & DJ3).
  pose proof (munch_refl [(R + 256, R + 260); (MV, MV + 4); (R + 280, R + 288)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  subst SOUT.
  destruct RRET as [-> | [-> | ->]].
  - zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
    zstep. zstep. zstep. zstep. if_cases KB; zify_cond KB; [|exfalso; lia].
    rewrite (icu_zx32_small AOUT) by lia.
    zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
    zstep. zstep. zstep.
    rewrite !U_run_init.ri_sx32_small by lia. rewrite unsigned_lit by lia. rewrite (ic_moved0 AIN2 AIN) by lia.
    zstep. zstep. if_cases KT; zify_cond KT; [rewrite icu_land3 in KT by lia; exfalso; lia|].
    zstep. zstep. rewrite !U_run_init.ri_sx32_small by lia.
    zstep. zstep. zstep. if_cases KD; zify_cond KD; [|exfalso; lia].
    zstep. zstep. zstep. zstep. if_cases KE; zify_cond KE; [exfalso; lia|].
    zstep. if_cases KF; zify_cond KF; [|exfalso; lia].
    do 13 zstep.
    release_frame FR HST (bv_unsigned sp + 64).
    replace (EO + (AOUT - AOUT)) with EO in * by lia.
    apply evt_done. do 4 eexists. split; [reflexivity|].
    change (ic_ie 0 xie) with xie.
    split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [eassumption|]. split; eassumption.
  - zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
    zstep. zstep. zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
    zstep. U_run_init.zsl.
    rewrite (icu_zx32_small AOUT) by lia.
    zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
    zstep. zstep. zstep.
    rewrite !U_run_init.ri_sx32_small by lia. rewrite unsigned_lit by lia. rewrite (ic_moved0 AIN2 AIN) by lia.
    zstep. zstep. if_cases KT; zify_cond KT; [rewrite icu_land3 in KT by lia; exfalso; lia|].
    zstep. zstep. rewrite !U_run_init.ri_sx32_small by lia.
    zstep. zstep. zstep. if_cases KD; zify_cond KD; [|exfalso; lia].
    zstep. zstep. zstep. zstep. if_cases KE; zify_cond KE; [exfalso; lia|].
    zstep. if_cases KF; zify_cond KF; [|exfalso; lia].
    do 13 zstep.
    release_frame FR HST (bv_unsigned sp + 64).
    replace (EO + (AOUT - AOUT)) with EO in * by lia.
    apply evt_done. do 4 eexists. split; [reflexivity|].
    change (ic_ie 1 xie) with (wz 1).
    split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [eassumption|]. split; eassumption.
  - zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
    zstep. zstep. if_cases KA2; zify_cond KA2; [exfalso; lia|].
    zstep. zstep. zstep. zstep. if_cases KB; zify_cond KB; [|exfalso; lia].
    rewrite (icu_zx32_small AOUT) by lia.
    zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
    zstep. zstep. zstep.
    rewrite !U_run_init.ri_sx32_small by lia. rewrite unsigned_lit by lia. rewrite (ic_moved0 AIN2 AIN) by lia.
    zstep. zstep. if_cases KT; zify_cond KT; [rewrite icu_land3 in KT by lia; exfalso; lia|].
    zstep. zstep. rewrite !U_run_init.ri_sx32_small by lia.
    zstep. zstep. zstep. if_cases KD; zify_cond KD; [|exfalso; lia].
    zstep. zstep. zstep. zstep. if_cases KE; zify_cond KE; [exfalso; lia|].
    zstep. if_cases KF; zify_cond KF; [|exfalso; lia].
    do 13 zstep.
    release_frame FR HST (bv_unsigned sp + 64).
    replace (EO + (AOUT - AOUT)) with EO in * by lia.
    apply evt_done. do 4 eexists. split; [reflexivity|].
    change (ic_ie (-5) xie) with xie.
    split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [eassumption|]. split; eassumption.
Qed.




Theorem icu_s2m1_proof : icu_s2m1_stmt.
Proof.
  unfold icu_s2m1_stmt, icu_ret1, icu_ret2, icu_memcmp, ic_frame. intros until EO.
  intros HST LO FR [C1 [C2 [C3 [C4 [C5 [C6 C7]]]]]] RG EFN KP CEX CEO REO RX REX RK ROB D1 D2 MI.
  destruct RG as (R0 & R1 & M0 & M1 & MA & S0 & S1 & RRET & RAO & RSO & RA2 & RA & REF & DJ1 & DJ2 & DJ3).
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
  all: rewrite (icu_zx32_small AOUT) by lia.
  all: zstep; if_cases KC; zify_cond KC; [|exfalso; lia].
  all: zstep; zstep; if_cases KT; zify_cond KT; [rewrite icu_land3 in KT by lia; exfalso; lia|].
  all: zstep; zstep; rewrite !U_run_init.ri_sx32_small by lia.
  all: zstep; zstep; zstep; if_cases KD; zify_cond KD; [|exfalso; lia].
  all: zstep; zstep; zstep; zstep; if_cases KE; zify_cond KE; [exfalso; lia|].
  all: zstep; if_cases KF; zify_cond KF; [exfalso; lia|].
  all: zstep; zstep; zstep; if_cases KX; zify_cond KX; [exfalso; lia|].
  all: zstep; zstep; zstep; zstep; if_cases KY; zify_cond KY; [rewrite icu_xor_guard in KY by lia; exfalso; lia|].
  all: zstep; zstep; zstep.
  all: try (replace (EO + EXP) with (EXP + EO) in * by lia).
  all: apply evt_done; eexists; split; [reflexivity|].
  all: split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|].
  all: split; [eassumption|]; split; eassumption.
Qed.




Theorem icu_s2f0_proof : icu_s2f0_stmt.
Proof.
  unfold icu_s2f0_stmt, icu_ret1, ic_frame. intros until OB.
  intros HST LO FR [C1 [C2 [C3 [C4 [C5 [C6 C7]]]]]] RG EFN KZ ROB D1 D2 MI.
  destruct RG as (R0 & R1 & M0 & M1 & MA & S0 & S1 & RRET & RAO & RSO & RA2 & RA & REF & DJ1 & DJ2 & DJ3).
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
  all: rewrite (icu_zx32_small AOUT) by lia.
  all: zstep; if_cases KC; zify_cond KC; [exfalso; lia|].
  all: zstep; zstep; zstep.
  all: rewrite !U_run_init.ri_sx32_small by lia; rewrite unsigned_lit by lia; rewrite (ic_moved0 AIN2 AIN) by lia.
  all: zstep; zstep; if_cases KT; zify_cond KT; [rewrite icu_land3 in KT by lia; exfalso; lia|].
  all: zstep; zstep; rewrite !U_run_init.ri_sx32_small by lia.
  all: zstep; zstep; zstep; if_cases KD; zify_cond KD; [exfalso; lia|].
  all: zstep; if_cases KG; zify_cond KG; [|exfalso; lia].
  all: zstep; zstep; do 9 zstep.
  all: release_frame FR HST (bv_unsigned sp + 64).
  all: apply evt_done; do 4 eexists; split; [reflexivity|].
  all: split; [eassumption|]; split; [eassumption|]; split; [eassumption|].
  all: split; [eassumption|]; split; eassumption.
Qed.




Theorem icu_s2fr_proof : icu_s2fr_stmt.
Proof.
  unfold icu_s2fr_stmt, icu_ret1, icu_ret3, icu_read, ic_frame. intros until EH.
  intros HST LO FR [C1 [C2 [C3 [C4 [C5 [C6 C7]]]]]] RG EFN KLT ROB REB EBB EHB D1 D2 MI.
  destruct RG as (R0 & R1 & M0 & M1 & MA & S0 & S1 & RRET & RAO & RSO & RA2 & RA & REF & DJ1 & DJ2 & DJ3).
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
  all: rewrite (icu_zx32_small AOUT) by lia.
  all: zstep; if_cases KC; zify_cond KC; [|exfalso; lia].
  all: zstep; zstep; if_cases KT; zify_cond KT; [rewrite icu_land3 in KT by lia; exfalso; lia|].
  all: zstep; zstep; rewrite !U_run_init.ri_sx32_small by lia.
  all: zstep; zstep; zstep; if_cases KD; zify_cond KD; [exfalso; lia|].
  all: zstep; if_cases KG; zify_cond KG; [exfalso; lia|].
  all: zstep; zstep; zstep; if_cases KE; zify_cond KE; [exfalso; lia|].
  all: zstep; zstep; zstep; if_cases KM; zify_cond KM;
    [ rewrite (Z.min_l (SOUT - AOUT) 65536) by lia | zstep; rewrite (Z.min_r (SOUT - AOUT) 65536) by lia ].
  all: zstep; zstep; zstep.
  all: rewrite ?U_run_init.ri_sx32_small by lia.
  all: apply evt_done; eexists; split; [reflexivity|].
  all: split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|].
  all: split; [eassumption|]; split; eassumption.
Qed.





Theorem icu_s2fc_proof : icu_s2fc_stmt.
Proof.
  unfold icu_s2fc_stmt, icu_ret1, icu_ret4, icu_memcmp, ic_frame. intros until EOFF.
  intros HST LO FR [C1 [C2 [C3 [C4 [C5 [C6 C7]]]]]] RG EFN KLT POB REB EBB EOB EHB D1 D2 MI.
  destruct RG as (R0 & R1 & M0 & M1 & MA & S0 & S1 & RRET & RAO & RSO & RA2 & RA & REF & DJ1 & DJ2 & DJ3).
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
  all: rewrite (icu_zx32_small AOUT) by lia.
  all: zstep; if_cases KC; zify_cond KC; [|exfalso; lia].
  all: zstep; zstep; if_cases KT; zify_cond KT; [rewrite icu_land3 in KT by lia; exfalso; lia|].
  all: zstep; zstep; rewrite !U_run_init.ri_sx32_small by lia.
  all: zstep; zstep; zstep; if_cases KD; zify_cond KD; [exfalso; lia|].
  all: zstep; if_cases KG; zify_cond KG; [exfalso; lia|].
  all: zstep; zstep; zstep; if_cases KE; zify_cond KE; [|exfalso; lia].
  all: zstep; zstep; if_cases KS; zify_cond KS;
    [ rewrite (Z.min_l (EH - EOFF) (SOUT - AOUT)) by lia | zstep; rewrite (Z.min_r (EH - EOFF) (SOUT - AOUT)) by lia ].
  all: zstep; zstep; zstep; if_cases KP; zify_cond KP; [exfalso; lia|].
  all: zstep; zstep; zstep; zstep; if_cases KQ; zify_cond KQ; [rewrite ?icu_xor_guard in KQ by lia; exfalso; lia|].
  all: zstep; zstep; zstep.
  all: try (replace (EOFF + EBUF) with (EBUF + EOFF) by lia).
  all: apply evt_done; eexists; split; [reflexivity|].
  all: split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|].
  all: split; [eassumption|]; split; eassumption.
Qed.



Theorem icu_s3_proof : icu_s3_stmt.
Proof.
  unfold icu_s3_stmt, icu_ret2, ic_frame. intros until EO.
  intros HST LO FR R0 R1 CEO REO RK RKE D1 MI.
  pose proof (munch_refl [(R + 280, R + 288)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. if_cases KA; zify_cond KA; try (exfalso; lia).
  zstep. zstep. zstep. zstep.
  do 9 zstep.
  release_frame FR HST (bv_unsigned sp + 64).
  apply evt_done. do 4 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.


Theorem icu_s4n_proof : icu_s4n_stmt.
Proof.
  unfold icu_s4n_stmt, icu_ret3, ic_frame. intros until N.
  intros HST LO FR RN MI.
  zstep. if_cases KA; zify_cond KA; try (exfalso; lia).
  do 10 zstep.
  release_frame FR HST (bv_unsigned sp + 64).
  apply evt_done. split; [reflexivity | exact HST].
Qed.


Theorem icu_s4p_proof : icu_s4p_stmt.
Proof.
  unfold icu_s4p_stmt, icu_ret3, icu_ret4, icu_memcmp, ic_frame. intros until EBUF.
  intros HST LO FR R0 R1 REB REH EBB NB KB QB RB MI.
  pose proof (munch_refl [(R + 304, R + 320)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. if_cases KZ; zify_cond KZ; [exfalso; lia|].
  zstep. zstep. U_run_init.zsl. zstep. zstep. if_cases KMN; zify_cond KMN; [zstep | zstep].
  all: try (cbn [Z.of_nat] in *).
  all: try (cbn [Z.of_nat] in *).
  all: zstep; zstep; zstep; if_cases KP; zify_cond KP; [exfalso; lia|].
  all: zstep; zstep; zstep; zstep; if_cases KQ; zify_cond KQ; [rewrite ?icu_xor_guard in KQ by lia; exfalso; lia|].
  all: zstep; zstep; zstep.
  all: first [rewrite (Z.min_r N K) by lia | rewrite (Z.min_l N K) by lia].
  all: try (replace (0 + EBUF) with EBUF by lia).
  all: apply evt_done; eexists; split; [reflexivity|].
  all: split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; eassumption.
Qed.



Theorem icu_s5r_proof : icu_s5r_stmt.
Proof.
  unfold icu_s5r_stmt, icu_ret4, ic_frame. intros until EOFF.
  intros HST LO FR R0 R1 CEO RK RQ RQK REO REK REH D1 MI.
  pose proof (munch_refl [(R + 312, R + 320)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. if_cases KA; zify_cond KA; try (exfalso; lia).
  zstep. zstep. if_cases KB; zify_cond KB; try (exfalso; lia).
  zstep. zstep. zstep. zstep. if_cases KC; zify_cond KC; try (rewrite ?icu_xor_guard in KC by lia; exfalso; lia).
  zstep. zstep. zstep. zstep.
  zstep. if_cases KD; zify_cond KD; try (exfalso; lia).
  zstep. zstep.
  do 9 zstep.
  release_frame FR HST (bv_unsigned sp + 64).
  try (replace (K + EOFF) with (EOFF + K) in * by lia).
  apply evt_done. do 4 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.


Lemma icu_tail8 : forall m A A' a b, A' = A + 8 -> rw_cells psegs m A [C8 a; C8 b] -> rw_cells psegs m A' [C8 b].
Proof.
  intros m A A' a b -> [[Hwf Hb] [W0 [W1 W2]]].
  cbn [cells_bytes] in Hb. rewrite app_nil_r in Hb.
  apply bytes_at_app in Hb as [_ H2]. change (cbytes (C8 a)) with (le8 a) in H2. change (cbytes (C8 b)) with (le8 b) in H2. rewrite length_le8 in H2.
  cbn [cells_size csize Nat.add] in *.
  split.
  - split; [cbn; tauto|]. cbn [cells_bytes]. rewrite app_nil_r. change (cbytes (C8 b)) with (le8 b).
    replace (A + 8) with (A + Z.of_nat 8) by (cbn; lia). exact H2.
  - cbn [cells_size csize Nat.add].
    unfold wr_at. split; [lia|]. split; [cbn; lia|].
    intros i Hi. replace (A + 8 + i) with (A + (8 + i)) by lia. apply W2. cbn in *. lia.
Qed.

Theorem icu_s5c_proof : icu_s5c_stmt.
Proof.
  unfold icu_s5c_stmt, icu_ret3, icu_ret4, icu_read, ic_frame. intros until EFD.
  intros HST LO FR R0 R1 CFD CEB REH RFD RS5 RK RQ RQK REO REFS REH64 REB D1 MI.
  pose proof (munch_refl [(R + 312, R + 320)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. zstep. zstep. zstep. if_cases KC; zify_cond KC; [rewrite icu_xor_guard in KC by lia; exfalso; lia|].
  zstep. zstep. zstep. zstep.
  zstep. if_cases KG; zify_cond KG; [|exfalso; lia].
  zstep. if_cases KE; zify_cond KE; [exfalso; lia|].
  zstep. zstep. zstep. if_cases KH; zify_cond KH;
    [ zstep; zstep; zstep; rewrite (Z.min_l (K - S5) 65536) by lia
    | zstep; zstep; zstep; zstep; rewrite (Z.min_r (K - S5) 65536) by lia ].
  all: rewrite ?U_run_init.ri_sx32_small by lia.
  all: try (replace (EOFF + S5) with EH in * by lia).
  all: try (replace (S5 + EOFF) with EH in * by lia).
  all: try (replace (EH + 0) with EH by lia).
  all: try (replace (S5 + EOFF) with EH in * by lia).
  all: try (replace (EH + 0) with EH by lia).
  all: try (replace (S5 + Q) with (Q + S5) by lia).
  all: apply evt_done; eexists; split; [reflexivity|].
  all: split; [ eapply icu_tail8 with (A := R + 304); [lia | eassumption] | ].
  all: repeat split.
  all: try (eassumption); try (lia); try (rewrite <- REFS; eassumption); try (rewrite REFS in *; eassumption); try (rewrite <- REFS in *; eassumption).
  all: try (replace (Z.of_nat (length (cells_bytes [C8 (wz EH)]))) with 8 by reflexivity).
  all: try (cbn [cells_bytes length Z.of_nat]; lia).
  all: try (intros i Hi; cbn [cells_bytes nth_error]; first [eassumption | reflexivity]).
  all: try (pose proof (bv_unsigned_in_range 64 sp); lia).
  all: replace (Z.of_nat (length (cells_bytes [C8 ux; C8 s5x; C8 s4x; C8 s3x; C8 s2x; C8 s1x; C8 s0x; C8 rax]))) with 64 by reflexivity.
  all: pose proof (rw_cells_bound psegs _ (bv_unsigned sp) _ FR) as FB; cbn in FB; pose proof (bv_unsigned_in_range 64 sp).
  all: try lia.
  all: try (match goal with H : rw_cells psegs _ _ [C8 _; C8 _; C8 _; C8 _; C8 _; C8 _; C8 _; C8 _] |- _ => destruct H as [[_ [_ [_ Hb]]] _]; exact Hb end).
  all: try (cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia).
  all: try (match goal with H : rw_cells psegs _ _ [C8 _; C8 _; C8 _; C8 _; C8 _; C8 _; C8 _; C8 _] |- _ => destruct H as [_ [_ [_ Hw]]]; exact Hw end).
  all: try (destruct HST as [HS0 [HS1 HS2]]; first [exact HS0 | exact HS1 | exact HS2 | (pose proof (bv_unsigned_in_range 64 sp); lia)]).
  all: try (destruct HST as [HS0 [HS1 HS2]]; match goal with Ha : (_ <= _ < _) |- _ => first [exact (proj1 (HS2 _ Ha)) | exact (proj2 (HS2 _ Ha))] end).
Qed.



