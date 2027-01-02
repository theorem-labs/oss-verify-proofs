(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: the walks of ptarget_run_proof (Plain/RF_target_run.v), main (Plain/RF_main*.v),
   stdout_writefn_spec (Plain/F_stdout_write.v) and stdio_write_spec (Plain/F_stdio_write.v), each once for the plain
   and UBSan images over the code hypothesis, by the shared stepper over the footprint of every access (SymPlain.v); one
   Section per function; from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_target_run.v (lines 47-57, 149-185:
   bad_test; the statement of trun_init, adapted as the walk step tr_init over field addresses);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_main_C.v (lines 27-28, 30-38, 49-63,
   80-99: byte_range, sx8, signed_byte, land15_mod, land_shiftl_small, lor_shiftl_add, lor_mul_add and cfg15_Z, outside
   their section, with their Proof using lines and pin_clear steps dropped, sx8 and lor_mul_add renamed with p12_);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_main_A.v (lines 114-130: the
   statement of main_prologue, adapted as the walk step mw_pro over field addresses);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_stdio_write.v (lines 34-45, 87-88,
   90-93, 95-96, 98-104, 106-115, 117-130, 132-138, 140-159, 161-182, 189-319, 321-416: zlength_to_bytes,
   length_to_bytes, zlength_skipn, to_bytes_skipn, iov_total_1 and iov_total_2; the section Body's frame, data_ok,
   data_ok_task, iov_rel, data_ok_now, data_ok_skipn, data_ok_skipn_w, frame_iov2, frame_iov1, ok_path, loop_L2 and
   stdio_write_body with its context, renamed with sw_ (ok_path as sw_ok, loop_L2 as sw_loop, stdio_write_body as
   sw_body) and adapted to field addresses and the walk's code hypotheses), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; and copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_stdio_write.v (lines 222-242, 366-386:
   the tactics cont and cont0 in the proofs of loop_L2 and stdio_write_body, renamed sw_cont and sw_cont0). *)
(* Modified by Theorem Labs, 2026-12: 18 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so
   its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the proofs of sw_data_ok_now, sw_data_ok_skipn, sw_data_ok_skipn_w, sw_ok and
   sw_body have a Proof using line (sw_ok also a pin_clear step), so that their closed statements stay as they were; a
   comment is added. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   8 comments are reworded. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs
  Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import InitMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps
  SymPort SymAmo SymAmoAdd SymStep1 SymAcc SymStore SymRet SymZb SymPlain.
Import OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymPort SymAmo SymAmoAdd SymStep1 SymAcc SymStore SharedWalkSteps.SymLd SymRet SymZb SymPlain.
Local Ltac is_concrete_map R ::= is_concrete_map_of_tac R.
Local Ltac map_cbv_get ::= map_cbv_get_of_tac.
Local Ltac map_cbv_set ::= map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= mem_after_store_opt_of_tac.
Local Ltac solve_load ::= solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::= step_core_of_stepfast segs R F pc fc rv
  m ro.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= zstep_of_stepfast.
Local Ltac StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepF.zstep ::= zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Monad Stdio.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require SysStep.
(** target_run's walk over a footprint RNG, first segment. *)
Section TargetRunW.
Local Ltac acc_hint ::= first [ acc_zrg
  | lazymatch goal with |- acc_in _ (wa ?e, ?n) => change (wa e) with (Z_to_bv 64 e : word); solve_acc1 end ].
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption
  | match goal with H : rng _ _ _ |- _ => eapply rng_sub'; [exact H | lia] end ].
Local Ltac StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.

(** target_run: 344 bytes, 86 instructions, the same in all four builds. *)
Definition target_run_items (d_52 c_96 c_116 s_oft_exit_guard s_atexit c_200 s_emit_printf c_244 d_304 d_316 : Z)
    : list item :=
  [IW 0xfb010113; IW 0x04113423; IW 0x04813023; IW 0x02913c23; IW 0x03213823; IW 0x03313423; IW 0x03413023;
   IW 0x01513c23; IW 0x01613823; IW 0x01713423; IW 0x00068413; IW 0x00060493; IW 0x00058913; IA 11 d_52;
   IL (addi_word 20 11) d_52 4; IW 0x000a4583; IW 0x00050993; IW 0x02058e63; IW 0x04090c63; IW 0x0009c503;
   IW 0x00357513; IW 0x00150a93; IW 0x04040863; IW 0x00040513; IJ 1 c_96; IW 0x02050a63; IW 0x00050913;
   IW 0x00048593; IW 0x00040613; IJ 1 c_116; IW 0x00090493; IW 0x0340006f; IW 0x00100513; IW 0x00aa0023;
   IA 10 s_oft_exit_guard; IL (addi_word 10 10) s_oft_exit_guard 4; IJ 1 s_atexit; IW 0x08050e63; IW 0x00200513;
   IW 0x0680006f; IW 0x00100a93; IW 0xfa041ce3; IW 0x00000913; IW 0x010a0493; IW 0x00000b13; IW 0xffe00b93;
   IW 0x00100513; IW 0x00aa0223; IW 0x00048513; IW 0x00040593; IJ 1 c_200; IW 0x00050993; IW 0x000a0223;
   IW 0x00050593; IJ 1 s_emit_printf; IW 0xfff9899b; IW 0x0179f463; IW 0x00100b13; IW 0xfffa8a9b; IW 0xfc0a96e3;
   IW 0x00090513; IJ 1 c_244; IW 0x001b3513; IW 0xfff50513; IW 0x04e57513; IW 0x04813083; IW 0x04013403;
   IW 0x03813483; IW 0x03013903; IW 0x02813983; IW 0x02013a03; IW 0x01813a83; IW 0x01013b03; IW 0x00813b83;
   IW 0x05010113; IW 0x00008067; IA 10 d_304; IL (load_word 3 10 10) d_304 4; IW 0xf00508e3; IA 10 d_316;
   IL (addi_word 10 10) d_316 4; IW 0x00850593; IW 0x00b13023; IW 0x00010593; IW 0x000000ef; IW 0xef5ff06f].
Local Arguments target_run_items : simpl never.

Local Open Scope Z_scope.
(** The loop's test of the target's result. *)
Lemma bad_test : forall r, -2^31 <= r < 2^31 ->
  negb (bv_ltu (Z_to_bv 64 (bv_swrap 32 (Z.land r 18446744073709551615 + -1))) (Z_to_bv 64 (-2))) =
  ((r =? 0) || (r =? -1))%bool.
Proof.
  intros r Hr. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  unfold bv_ltu. rewrite !Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64)%Z with 18446744073709551616%Z. change (2 ^ Z.of_N 32)%Z with 4294967296%Z.
  change (4294967296 / 2)%Z with 2147483648%Z. change (2^64) with 18446744073709551616.
  destruct (Z.eqb_spec r 0) as [->|N0]; [vm_compute; reflexivity|].
  destruct (Z.eqb_spec r (-1)) as [->|N1]; [vm_compute; reflexivity|].
  cbn [orb]. apply Bool.negb_false_iff. apply Z.ltb_lt. Z.div_mod_to_equations. lia.
Qed.

Section TRW.
Local Open Scope Z_scope.
Variable segs : list Segment.
Variables img_lo img_hi kimg : Z.
Variables za d_52 c_96 c_116 s_oft_exit_guard s_atexit c_200 s_emit_printf c_244 d_304 d_316 : Z.
Variables patx patx_e : Z.
Variable RNG : footprint.
Variables ATXPRE ATXPOST : (word -> option byte) -> Prop.
Hypothesis ZCA : code_at segs za (fill za (target_run_items d_52 c_96 c_116 s_oft_exit_guard s_atexit c_200
  s_emit_printf c_244 d_304 d_316)).
Hypothesis ZOK : items_okb za 0 (target_run_items d_52 c_96 c_116 s_oft_exit_guard s_atexit c_200 s_emit_printf
  c_244 d_304 d_316) = true.
Hypothesis ZRG_d_52 : (img_lo <= d_52 /\ d_52 + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_d_304 : (img_lo <= d_304 /\ d_304 + 0x1000 <= img_hi)%Z.
Hypothesis ZIMG : (0 <= img_lo /\ img_lo + (img_hi - img_lo) <= 0x7fff8000)%Z.
Hypothesis ZIR : rng RNG img_lo (img_hi - img_lo).
Hypothesis ZOD_0 : (d_304 + 8 <= d_52)%Z.
Hypothesis ZOD_1 : (d_52 + 5 <= patx)%Z.
Hypothesis ZOD_2 : (patx <= patx_e)%Z.
Hypothesis ZOD_3 : (patx_e <= kimg)%Z.
Hypothesis ZB_atx : zbundle (forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z),
    stk segs m lo (bv_unsigned sp) -> ATXPRE m -> mem_inv segs m -> a0 = Z_to_bv 64 s_oft_exit_guard ->
    (lo <= bv_unsigned sp - 48)%Z -> (kimg <= lo)%Z -> rng RNG lo (bv_unsigned sp - lo) ->
    evtF segs RNG (fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte),
        ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                      t3 t4 t5 t6)
                 F (ret_pc ra) fc None m' (seg_rom segs)
        /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (patx, patx_e)] m m' /\ wmono segs m m'
        /\ mem_inv segs m' /\ stk segs m' lo (bv_unsigned sp) /\ ATXPOST m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 s_atexit) fc None m (seg_rom segs))).
Hypothesis ZK_atx : forall W m m', munch W m m' -> wmono segs m m' ->
  Forall (fun iv => (kimg <= fst iv)%Z \/ (snd iv <= patx)%Z) W -> ATXPRE m -> ATXPRE m'.
(* memcpy at the footprint, in P2.v's form (memcpy_zh_g, memcpy_postg): XCM holds what only one build's memcpy
   needs. *)
Variable XCM : (word -> option byte) -> Z -> Z -> Z -> Z -> Z -> Prop.
Hypothesis ZB_mc : zbundle (forall (lo : Z) ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 (F : bvmap 5 word) fc (m : word -> option byte) (q Dst Src N : Z) (src junk : list byte),
    bytes_at segs m Src src -> length src = Z.to_nat N -> rw_cells segs m Dst [CB (Z.to_nat N) junk] ->
    (Src + N <= Dst \/ Dst + N <= Src) -> (0 <= N < 2^64) -> (0 <= Src < 2^64) -> (0 <= Dst < 2^64) ->
    mem_inv segs m -> (0 <= q < 2^64) -> stk segs m lo q -> lo <= q -> (Dst + N <= lo \/ q <= Dst) ->
    rng RNG lo (q - lo) -> rng RNG Src N -> rng RNG Dst N -> XCM m q lo Dst Src N ->
    evtF segs RNG (fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
        ms' = MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 Dst) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                      s8 s9 s10 s11 t3 t4 t5 t6)
                 F (ret_pc ra) fc None m' (seg_rom segs)
        /\ munch [(lo, q); (Dst, Dst + N)] m m' /\ wmono segs m m' /\ mem_inv segs m'
        /\ stk segs m' lo q
        /\ rw_cells segs m' Dst [CB (Z.to_nat N) src]
        /\ bytes_at segs m' Src src)
      (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 Dst) (Z_to_bv 64 Src) (Z_to_bv 64 N) a3 a4 a5 a6 a7 s2
             s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 c_116) fc None m (seg_rom segs))).
Local Ltac zstep ::= try ret_norm; pcnorm; sstep8c ZCA ZOK.
Local Ltac StepF.step ::= try ret_norm; pcnorm; sstep8_1 ZCA ZOK.
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.

(** From target_run's entry, its first call (the init flag 0): the frame, the flag set, atexit's call with
    oft_exit_guard, the fuzz-init GOT slot read as 0, to the test of the data length at [za + 72]. *)
Lemma tr_init : forall (Q : machine_state -> Prop) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z),
  stk segs m lo (bv_unsigned sp) -> mem_inv segs m ->
  rw_cells segs m d_52 [C1 (Z_to_bv 8 0)] -> rw_cells segs m d_304 [C8 (Z_to_bv 64 0)] -> ATXPRE m ->
  (kimg <= lo)%Z -> (lo <= bv_unsigned sp - 128)%Z -> rng RNG lo (bv_unsigned sp - lo) ->
  (forall (m' : word -> option byte) (jb : list byte) (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
     rw_cells segs m' (bv_unsigned sp + -80) [CB 8 jb; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
     stk segs m' lo (bv_unsigned sp + -80) ->
     rw_cells segs m' d_52 [C1 (Z_to_bv 8 1)] -> ATXPOST m' ->
     munch [(bv_unsigned sp - 128, bv_unsigned sp); (d_52, d_52 + 1); (patx, patx_e)] m m' -> wmono segs m m' ->
     mem_inv segs m' ->
     evtF segs RNG Q (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp x5 x6 x7 a3 a2 (Z_to_bv 64 0) x11 x12 x13 x14
                            x15 x16 x17 a1 a0 (Z_to_bv 64 d_52) s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
                       F (Z_to_bv 64 (za + 72)) fc None m' (seg_rom segs))) ->
  evtF segs RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
    t6)
                      F (Z_to_bv 64 za) fc None m (seg_rom segs)).
Proof.
  intros until lo. intros ST MI IF GFI APRE KLO LO RST K.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl [(bv_unsigned sp - 128, bv_unsigned sp); (d_52, d_52 + 1); (patx, patx_e)]%Z m) as MU.
  pose proof (munch_refl [(bv_unsigned sp - 128, bv_unsigned sp); (d_52, d_52 + 1)]%Z m) as MU1.
  pose proof (wmono_refl segs m) as WM.
  rewrite <- (Z.add_0_r za).
  zstep. carve_frame 80%nat ST.
  do 9 zstep.
  do 8 zstep. if_cases K0; zify_cond K0; [| exfalso; lia]. clear K0.
  do 4 zstep.
  lazymatch type of MU1 with munch _ _ ?mx =>
    assert (APRE1 : ATXPRE mx) by (eapply ZK_atx; [exact MU1 | exact WM | | exact APRE];
                                    repeat constructor; cbn [fst snd]; lia) end.
  clear MU1.
  call_sp ZB_atx; try first [ eassumption | reflexivity | lia | eapply rng_sub'; [exact RST | lia] ].
  zstep. if_cases K1; zify_cond K1; [| exfalso; revert K1; clear; intros K1; rewrite ?unsigned_lit in K1 by lia; lia].
  clear K1.
  do 3 zstep. if_cases K2; zify_cond K2; [| exfalso; revert K2; clear; intros K2; rewrite ?unsigned_lit in K2 by lia;
    lia].
  clear K2.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) => eapply (K mx) end; eassumption.
Qed.

(** At [za + 72]: the calls count from the config byte (read when the length L is not 0), then malloc's call with
    the payload length when it is not 0, else the empty payload at the loop head [za + 184]. *)
Lemma tr_disp : forall (Q : machine_state -> Prop) x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6
    s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (L A plen c2 : Z),
  s2 = Z_to_bv 64 L -> s0 = Z_to_bv 64 plen -> s3 = Z_to_bv 64 (A + 2) ->
  0 <= L < 2^64 -> 0 <= plen < 2^64 -> 0 <= c2 < 256 ->
  (L <> 0 -> ov_read_bytes segs m (Z_to_bv 64 (A + 2)) 1 = Some [Z_to_bv 8 c2]) ->
  (L <> 0 -> rng RNG (A + 2) 1) ->
  (plen <> 0 ->
     evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 100)) sp gp tp t0 t1 t2 s0 s1 s0 a1 a2 a3 a4 a5 a6 a7 s2 s3
                            (Z_to_bv 64 d_52) (Z_to_bv 64 (1 + Z.land (if 0 <? L then c2 else 0) 3)) s6 s7 s8 s9
                            s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 c_96) fc None m (seg_rom segs))) ->
  (plen = 0 -> forall x10 : word,
     evtF segs RNG Q (MS (mkR x1 sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (d_52 + 16)) x10 a1 a2 a3 a4 a5 a6 a7
                            (Z_to_bv 64 0) s3 (Z_to_bv 64 d_52) (Z_to_bv 64 (1 + Z.land (if 0 <? L then c2 else 0) 3))
                            (Z_to_bv 64 0) (Z_to_bv 64 (-2)) s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 (za + 184)) fc None m (seg_rom segs))) ->
  evtF segs RNG Q (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 d_52) s5 s6 s7 s8 s9
                         s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 (za + 72)) fc None m (seg_rom segs)).
Proof.
  intros until c2. intros -> -> -> RL RP RC RD RA KC KE.
  zstep. if_cases KL; zify_cond KL.
  - assert (EL : (0 <? L) = false) by (apply Z.ltb_ge; rewrite ?unsigned_lit in KL by lia; lia).
    rewrite EL in KC, KE. clear RD RA.
    zstep. zstep. if_cases KP; zify_cond KP.
    + rewrite ?unsigned_lit in KP by lia. zstep. zstep. eapply KC; lia.
    + rewrite ?unsigned_lit in KP by lia. do 4 zstep. eapply KE; lia.
  - rewrite ?unsigned_lit in KL by lia.
    specialize (RD KL). specialize (RA KL).
    assert (EL : (0 <? L) = true) by (apply Z.ltb_lt; lia). rewrite EL in KC, KE.
    zstep. clear RD.
    zstep. zstep.
    replace (bv_unsigned (Z_to_bv 8 c2)) with c2
      by (rewrite Z_to_bv_unsigned; unfold bv_wrap; symmetry; apply Z.mod_small; unfold bv_modulus; cbn; lia).
    replace (Z.land c2 3 + 1) with (1 + Z.land c2 3) by lia.
    zstep. if_cases KP; zify_cond KP.
    + rewrite ?unsigned_lit in KP by lia. do 4 zstep. eapply KE; lia.
    + rewrite ?unsigned_lit in KP by lia. zstep. zstep. eapply KC; lia.
Qed.

(** At [za + 100], malloc's result 0: target_run returns 2. *)
Lemma tr_null : forall (Q : machine_state -> Prop) ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    y8 y9 a1 a2 a3 a4 a5 a6 a7 y18 y19 y20 y21 y22 y23 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32)
    (m : word -> option byte) (lo : Z) (jb : list byte) (x1 : word),
  rw_cells segs m (bv_unsigned sp + -80) [CB 8 jb; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  stk segs m lo (bv_unsigned sp + -80) -> (lo <= bv_unsigned sp - 128) -> (0 <= lo) ->
  rng RNG lo (bv_unsigned sp - lo) ->
  (stk segs m lo (bv_unsigned sp) ->
   evtF segs RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 2) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                          s10 s11 t3 t4 t5 t6)
                     F (ret_pc ra) fc None m (seg_rom segs))) ->
  evtF segs RNG Q (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 y8 y9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6
                         a7 y18 y19 y20 y21 y22 y23 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (ret_pc (Z_to_bv 64 (za + 100))) fc None m (seg_rom segs)).
Proof.
  intros until x1. intros FR ST LO L0 RST K.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  zstep. if_cases K1; zify_cond K1; [| exfalso; apply K1; reflexivity].
  zstep. zstep. do 9 zstep. release_frame FR ST (bv_unsigned sp). zstep. zstep.
  apply K. exact ST.
Qed.

(** At [za + 100], malloc's result D not 0: memcpy of the payload into D, to the loop head [za + 184]. *)
Lemma tr_copy : forall (Q : machine_state -> Prop) (sp : word) gp tp t0 t1 t2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    y18 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32)
    (m : word -> option byte) (lo D PAY n : Z) (src junk : list byte) (x1 : word),
  s4 = Z_to_bv 64 d_52 ->
  0 < D < 2^64 -> 0 <= PAY < 2^64 -> 0 <= n < 2^64 ->
  bytes_at segs m PAY src -> length src = Z.to_nat n -> rw_cells segs m D [CB (Z.to_nat n) junk] ->
  (PAY + n <= D \/ D + n <= PAY) -> (D + n <= lo \/ bv_unsigned sp + -80 <= D) ->
  mem_inv segs m -> stk segs m lo (bv_unsigned sp + -80) -> (lo <= bv_unsigned sp - 128) -> (0 <= lo) ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG PAY n -> rng RNG D n -> XCM m (bv_unsigned sp + -80) lo D PAY n ->
  (forall (m' : word -> option byte) (u1 u2 u3 c1 c2 c3 c4 c5 c6 c7 u4 u5 u6 u7 : word),
     munch [(lo, bv_unsigned sp + -80); (D, D + n)] m m' -> wmono segs m m' -> mem_inv segs m' ->
     stk segs m' lo (bv_unsigned sp + -80) ->
     rw_cells segs m' D [CB (Z.to_nat n) src] -> bytes_at segs m' PAY src ->
     evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 120)) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp u1 u2 u3
                            (Z_to_bv 64 n) (Z_to_bv 64 D) (Z_to_bv 64 D) c1 c2 c3 c4 c5 c6 c7 (Z_to_bv 64 D) s3 s4 s5
                            (Z_to_bv 64 0) (Z_to_bv 64 (-2)) s8 s9 s10 s11 u4 u5 u6 u7)
                       F (Z_to_bv 64 (za + 184)) fc None m' (seg_rom segs))) ->
  evtF segs RNG Q (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 PAY)
                         (Z_to_bv 64 D) a1 a2 a3 a4 a5 a6 a7 y18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (ret_pc (Z_to_bv 64 (za + 100))) fc None m (seg_rom segs)).
Proof.
  intros until x1. intros -> RD RPA RN SRC LEN DST SEP SEPS MI ST LO L0 RST RSRC RDST XC K.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl [(lo, bv_unsigned sp + -80); (D, D + n)] m) as MU.
  pose proof (wmono_refl segs m) as WM.
  zstep. if_cases K1; zify_cond K1; [exfalso; rewrite ?unsigned_lit in K1 by lia; lia|]. clear K1.
  zstep. zstep. zstep. zstep.
  call (ZB_mc lo); try first [ eassumption | reflexivity | lia | eapply rng_sub'; [exact RST | lia] ].
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** At the loop head [za + 184]: the in-callback flag set, the target's call with the payload. *)
Lemma tr_fuzz : forall (Q : machine_state -> Prop) x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7
    s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (c : byte),
  rw_cells segs m (d_52 + 4) [C1 c] -> mem_inv segs m ->
  (forall m' : word -> option byte,
     munch [(d_52 + 4, d_52 + 5)] m m' -> wmono segs m m' -> mem_inv segs m' ->
     rw_cells segs m' (d_52 + 4) [C1 (Z_to_bv 8 1)] ->
     evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 204)) sp gp tp t0 t1 t2 s0 s1 s1 s0 a2 a3 a4 a5 a6 a7 s2 s3
                            (Z_to_bv 64 d_52) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 c_200) fc None m' (seg_rom segs))) ->
  evtF segs RNG Q (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 d_52) s5 s6 s7 s8 s9
                         s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 (za + 184)) fc None m (seg_rom segs)).
Proof.
  intros until c. intros PN MI K.
  pose proof (munch_refl [(d_52 + 4, d_52 + 5)] m) as MU.
  pose proof (wmono_refl segs m) as WM.
  zstep. zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** At the target's return [za + 204]: the in-callback flag cleared, emit_printf's call with the result. *)
Lemma tr_emit : forall (Q : machine_state -> Prop) x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7
    s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (c : byte),
  rw_cells segs m (d_52 + 4) [C1 c] -> mem_inv segs m ->
  (forall m' : word -> option byte,
     munch [(d_52 + 4, d_52 + 5)] m m' -> wmono segs m m' -> mem_inv segs m' ->
     rw_cells segs m' (d_52 + 4) [C1 (Z_to_bv 8 0)] ->
     evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 220)) sp gp tp t0 t1 t2 s0 s1 a0 a0 a2 a3 a4 a5 a6 a7 s2 a0
                            (Z_to_bv 64 d_52) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 s_emit_printf) fc None m' (seg_rom segs))) ->
  evtF segs RNG Q (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 d_52) s5 s6 s7 s8 s9
                         s10 s11 t3 t4 t5 t6)
                      F (ret_pc (Z_to_bv 64 (za + 204))) fc None m (seg_rom segs)).
Proof.
  intros until c. intros PN MI K.
  pose proof (munch_refl [(d_52 + 4, d_52 + 5)] m) as MU.
  pose proof (wmono_refl segs m) as WM.
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** At emit_printf's return [za + 220]: the bad flag from the target's result r, the count k down; back to the loop
    head while k is not 1, else free's call with the copy. *)
Lemma tr_loop : forall (Q : machine_state -> Prop) x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s8 s9
    s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (r k b : Z),
  (-2^31 <= r < 2^31) -> 1 <= k <= 4 -> 0 <= b <= 1 ->
  (k <> 1 -> forall x19 : word,
     evtF segs RNG Q (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 x19 s4 (Z_to_bv 64 (k - 1))
                            (Z_to_bv 64 (if (r =? 0) || (r =? -1) then b else 1)) (Z_to_bv 64 (-2)) s8 s9 s10 s11
                            t3 t4 t5 t6)
                       F (Z_to_bv 64 (za + 184)) fc None m (seg_rom segs))) ->
  (k = 1 -> forall x19 : word,
     evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 248)) sp gp tp t0 t1 t2 s0 s1 s2 a1 a2 a3 a4 a5 a6 a7 s2 x19 s4
                            (Z_to_bv 64 0) (Z_to_bv 64 (if (r =? 0) || (r =? -1) then b else 1)) (Z_to_bv 64 (-2))
                            s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 c_244) fc None m (seg_rom segs))) ->
  evtF segs RNG Q (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 r) s4 (Z_to_bv 64 k)
                         (Z_to_bv 64 b) (Z_to_bv 64 (-2)) s8 s9 s10 s11 t3 t4 t5 t6)
                      F (ret_pc (Z_to_bv 64 (za + 220))) fc None m (seg_rom segs)).
Proof.
  intros until b. intros RR RK RB KL KF.
  assert (TAIL : forall (x22 : word) (b' : Z), x22 = Z_to_bv 64 b' -> b' = (if (r =? 0) || (r =? -1) then b else 1) ->
    evtF segs RNG Q (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2
                           (Z_to_bv 64 (bv_swrap 32 (Z.land r 18446744073709551615 + -1))) s4 (Z_to_bv 64 k) x22
                           (Z_to_bv 64 (-2)) s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 (za + 232)) fc None m (seg_rom segs))).
  { intros x22 b' -> ->.
    zstep. rewrite (SysStep.swrap32_small (k + -1)) by lia. zstep. if_cases KK; zify_cond KK.
    - rewrite ?unsigned_lit in KK by lia. eapply KL; lia.
    - rewrite ?unsigned_lit in KK by lia. zstep. zstep. rewrite KK. eapply KF; lia. }
  zstep. zstep.
  replace (r mod 18446744073709551616) with (Z.land r 18446744073709551615)
    by (change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; reflexivity).
  rewrite (bad_test r) by lia. if_cases KB.
  - apply (TAIL (Z_to_bv 64 b) b); [reflexivity|]. first [ reflexivity | rewrite KB; reflexivity | cbn [orb] in KB |- *;
    rewrite KB; reflexivity | destruct (r =? 0), (r =? -1); cbn in KB |- *; first [ reflexivity | discriminate KB ] ].
  - zstep. apply (TAIL (Z_to_bv 64 1) 1); [reflexivity|]. first [ reflexivity | rewrite KB; reflexivity
    | cbn [orb] in KB |- *; rewrite KB; reflexivity | destruct (r =? 0), (r =? -1); cbn in KB |- *; first [ reflexivity
    | discriminate KB ] ].
Qed.

(** At free's return [za + 248]: the result 0 or 78 from the bad flag b, the frame released, the return. *)
Lemma tr_ret : forall (Q : machine_state -> Prop) ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    y8 y9 a0 a1 a2 a3 a4 a5 a6 a7 y18 y19 y20 y21 y23 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32)
    (m : word -> option byte) (lo b : Z) (jb : list byte) (x1 : word),
  rw_cells segs m (bv_unsigned sp + -80) [CB 8 jb; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  stk segs m lo (bv_unsigned sp + -80) -> (lo <= bv_unsigned sp - 128) -> (0 <= lo) -> 0 <= b <= 1 ->
  rng RNG lo (bv_unsigned sp - lo) ->
  (stk segs m lo (bv_unsigned sp) ->
   evtF segs RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (if b =? 0 then 0 else 78)) a1 a2 a3 a4 a5 a6 a7
                          s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                     F (ret_pc ra) fc None m (seg_rom segs))) ->
  evtF segs RNG Q (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 y8 y9 a0 a1 a2 a3 a4 a5 a6
                         a7 y18 y19 y20 y21 (Z_to_bv 64 b) y23 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (ret_pc (Z_to_bv 64 (za + 248))) fc None m (seg_rom segs)).
Proof.
  intros until x1. intros FR ST LO L0 RB RST K.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  zstep. zstep. zstep.
  replace (Z.land ((Z.b2z (b <? 1) + -1) mod 18446744073709551616) 78) with (if b =? 0 then 0 else 78)
    by (assert (Eb : b = 0 \/ b = 1) by lia; destruct Eb as [-> | ->]; reflexivity).
  do 9 zstep. release_frame FR ST (bv_unsigned sp). zstep. zstep.
  apply K. exact ST.
Qed.

End TRW.
End TargetRunW.

(** main's walk over a footprint RNG. *)
Section MainW.
Local Ltac acc_hint ::= first [ acc_zrg
  | lazymatch goal with |- acc_in _ (wa ?e, ?n) => change (wa e) with (Z_to_bv 64 e : word); solve_acc1 end ].
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption
  | match goal with H : rng _ _ _ |- _ => eapply rng_sub'; [exact H | lia] end ].
Local Ltac StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.

(** main: 708 bytes, 177 instructions, the same in all four builds. *)
Definition main_items (s_open c_80 d_96 c_124 c_200 c_228 s_close c_348 s_target_run c_384 d_408 d_424 c_432 d_452
    d_480 c_496 d_568 d_596 d_628 s_exit d_668 : Z) : list item :=
  [IW 0xfb010113; IW 0x04113423; IW 0x04813023; IW 0x02913c23; IW 0x03213823; IW 0x03313423; IW 0x03413023;
   IW 0x01513c23; IW 0x01613823; IW 0x01713423; IW 0x00200413; IW 0x16851663; IW 0x0085b903; IW 0x00090513;
   IW 0x00000593; IJ 1 s_open; IW 0x24054863; IW 0x00050a13; IW 0x00010537; IW 0x00010ab7; IJ 1 c_80;
   IW 0x24050a63; IW 0x00050b93; IW 0x00000993; IA 10 d_96; IL (addi_word 22 10) d_96 4; IW 0x03501263;
   IW 0x0280006f; IW 0x01348533; IW 0x000b0593; IW 0x000b8613; IJ 1 c_124; IW 0x013b89b3; IW 0x00048b93;
   IW 0x01598663; IW 0x000b8493; IW 0x03c0006f; IW 0x01a9d513; IW 0x1a051863; IW 0x00199a93; IW 0x000a8513;
   IJ 1 c_80; IW 0x1c050063; IW 0x00050493; IW 0x00098a63; IW 0x00048513; IW 0x000b8593; IW 0x00098613; IJ 1 c_124;
   IW 0x000b8513; IJ 1 c_200; IW 0x413a8633; IW 0x00010537; IW 0x00a66463; IW 0x00010637; IW 0x000a0513;
   IW 0x000b0593; IJ 1 c_228; IW 0x14054263; IW 0x00050b93; IW 0xf80510e3; IW 0x000a0513; IJ 1 s_close;
   IW 0x00500513; IW 0x0b357c63; IW 0x00148a83; IW 0x0004c503; IW 0x039a9593; IW 0x0315d593; IW 0x00a5e933;
   IW 0x00690513; IW 0x0aa9ec63; IW 0x00248413; IW 0x01240533; IW 0x00154583; IW 0x00054603; IW 0x00254683;
   IW 0x00354703; IW 0x00859593; IW 0x00c5e5b3; IW 0x41298a33; IW 0x00450993; IW 0x01069693; IW 0x0187151b;
   IW 0x00a6e533; IW 0x00a5e533; IW 0xffaa0a13; IJ 1 c_348; IW 0x00040513; IW 0x00090593; IW 0x00098613;
   IW 0x000a0693; IJ 1 s_target_run; IW 0x000ac663; IW 0x00050413; IW 0x0780006f; IJ 1 c_384; IW 0x0fb00593;
   IW 0x00050413; IW 0x06b56463; IW 0x0fb00413; IW 0x0600006f; IA 10 d_408; IL (load_word 3 10 10) d_408 4;
   IW 0x00053503; IW 0x0005b603; IA 11 d_424; IL (addi_word 11 11) d_424 4; IJ 1 c_432; IW 0x0480006f; IA 10 d_408;
   IL (load_word 3 10 10) d_408 4; IW 0x00053683; IA 10 d_452; IW 0x01f00593; IL (addi_word 10 10) d_452 8;
   IW 0x01c0006f; IA 10 d_408; IL (load_word 3 10 10) d_408 4; IW 0x00053683; IA 10 d_480; IW 0x01f00593;
   IL (addi_word 10 10) d_480 8; IW 0x00100613; IJ 1 c_496; IW 0x00048513; IJ 1 c_200; IW 0x00040513;
   IW 0x04813083; IW 0x04013403; IW 0x03813483; IW 0x03013903; IW 0x02813983; IW 0x02013a03; IW 0x01813a83;
   IW 0x01013b03; IW 0x00813b83; IW 0x05010113; IW 0x00008067; IA 10 d_408; IL (load_word 3 10 10) d_408 4;
   IW 0x00053503; IA 11 d_568; IL (addi_word 11 11) d_568 4; IW 0x00090613; IW 0x01c0006f; IA 10 d_408;
   IL (load_word 3 10 10) d_408 4; IW 0x00053503; IA 11 d_596; IL (addi_word 11 11) d_596 4; IW 0x04000637;
   IJ 1 c_432; IW 0x0240006f; IA 10 d_408; IL (load_word 3 10 10) d_408 4; IW 0x00053683; IA 10 d_628;
   IW 0x01300593; IL (addi_word 10 10) d_628 8; IW 0x00100613; IJ 1 c_496; IW 0x00200513; IJ 1 s_exit; IA 10 d_408;
   IL (load_word 3 10 10) d_408 4; IW 0x00053503; IA 11 d_668; IL (addi_word 11 11) d_668 4; IW 0xf9dff06f;
   IA 10 d_408; IL (load_word 3 10 10) d_408 4; IW 0x00053683; IA 10 d_628; IW 0x01300593;
   IL (addi_word 10 10) d_628 8; IW 0xfc1ff06f].
Local Arguments main_items : simpl never.

Local Open Scope Z_scope.
(* The range of a byte, for the header's bytes. *)
Lemma byte_range : forall b : byte, 0 <= bv_unsigned b < 256.
Proof.
  intros b. pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R. lia. Qed.

Definition p12_sx8 (c : Z) : Z := if c <? 128 then c else c - 256.
Lemma signed_byte : forall b : byte, bv_signed b = p12_sx8 (bv_unsigned b).
Proof.
  intros b. pose proof (byte_range b) as R. unfold bv_signed, p12_sx8.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  cbn -[bv_unsigned Z.modulo Z.add Z.sub Z.ltb Z.mul]. change (2 ^ 8 / 2) with 128. change (2 ^ 8) with 256.
  destruct (Z.ltb_spec (bv_unsigned b) 128).
  - rewrite Z.mod_small; lia.
  - replace (bv_unsigned b + 128) with ((bv_unsigned b - 128) + 1 * 256) by lia. rewrite Z_mod_plus_full.
    rewrite Z.mod_small; lia.
Qed.

Lemma land15_mod : forall x, Z.land x 32767 = x mod 32768.
Proof.
  intros. change 32767 with (Z.ones 15). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma land_shiftl_small : forall a b k, 0 <= k -> 0 <= a < 2^k -> Z.land (Z.shiftl b k) a = 0.
Proof.
  intros a b k Hk Ha. rewrite Z.shiftl_mul_pow2 by lia.
  replace a with (Z.land a (Z.ones k)) by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  rewrite (Z.land_comm a), Z.land_assoc, Z.land_ones by lia. rewrite Z_mod_mult. apply Z.land_0_l.
Qed.
Lemma lor_shiftl_add : forall a b k, 0 <= k -> 0 <= a < 2^k -> Z.lor (Z.shiftl b k) a = a + b * 2^k.
Proof.
  intros a b k Hk Ha. rewrite <- Z.lxor_lor by (apply land_shiftl_small; lia).
  rewrite <- Z.add_nocarry_lxor by (apply land_shiftl_small; lia). rewrite Z.shiftl_mul_pow2 by lia. lia.
Qed.
Lemma p12_lor_mul_add : forall a b k, 0 <= k -> 0 <= a < 2^k -> Z.lor (b * 2^k) a = a + b * 2^k.
Proof.
  intros a b k Hk Ha. rewrite <- Z.shiftl_mul_pow2 by lia. rewrite lor_shiftl_add by lia. rewrite Z.shiftl_mul_pow2 by
  lia. reflexivity. Qed.

Lemma cfg15_Z : forall u0 u1, 0 <= u0 < 256 -> 0 <= u1 < 256 ->
  Z.lor (Z.shiftr (Z.land (Z.shiftl ((p12_sx8 u1) mod 2^64) 57) 18446744073709551615) 49) u0 =
  Z.land (u0 + u1 * 256) 32767.
Proof.
  intros u0 u1 H0 H1.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.shiftr_div_pow2 by lia.
  rewrite land15_mod.
  assert (E : (p12_sx8 u1 mod 2 ^ 64 * 2 ^ 57) mod 2 ^ 64 / 2 ^ 49 = (u1 mod 128) * 2^8).
  { unfold p12_sx8. destruct (Z.ltb_spec u1 128).
    - rewrite (Z.mod_small u1) by lia. rewrite (Z.mod_small u1) by lia.
      rewrite Z.mod_small by (split; [lia|]; change (2^64) with (2^7 * 2^57); apply Z.mul_lt_mono_pos_r; lia).
      change (2^57) with (2^49 * 2^8). rewrite Z.mul_assoc, (Z.mul_comm u1), <- Z.mul_assoc. rewrite Z.mul_comm.
      rewrite Z.div_mul by lia. lia.
    - replace ((u1 - 256) mod 2^64) with (2^64 - 256 + u1) by (Z.div_mod_to_equations; nia).
      replace ((2 ^ 64 - 256 + u1) * 2 ^ 57) with ((u1 - 128) * 2^57 + (2^57 - 1) * 2^64) by lia.
      rewrite Z.mod_add by lia. rewrite Z.mod_small by lia.
      replace (u1 mod 128) with (u1 - 128) by (Z.div_mod_to_equations; lia).
      change (2^57) with (2^8 * 2^49). rewrite Z.mul_assoc. rewrite Z.div_mul by lia. reflexivity. }
  rewrite E. rewrite p12_lor_mul_add by lia. Z.div_mod_to_equations. lia.
Qed.

Section MW.
Local Open Scope Z_scope.
(* Every lemma takes all section variables, so that one argument list serves each lemma at its use. *)
Local Set Default Proof Using "All".
Variable segs : list Segment.
Variables img_lo img_hi kimg : Z.
Variables za s_open c_80 d_96 c_124 c_200 c_228 s_close c_348 s_target_run c_384 d_408 d_424 c_432 d_452 d_480 c_496
  d_568 d_596 d_628 s_exit d_668 : Z.
Variable s_stderr : Z.
Variable RNG : footprint.
Hypothesis ZCA : code_at segs za (fill za (main_items s_open c_80 d_96 c_124 c_200 c_228 s_close c_348 s_target_run
  c_384 d_408 d_424 c_432 d_452 d_480 c_496 d_568 d_596 d_628 s_exit d_668)).
Hypothesis ZOK : items_okb za 0 (main_items s_open c_80 d_96 c_124 c_200 c_228 s_close c_348 s_target_run c_384 d_408
  d_424 c_432 d_452 d_480 c_496 d_568 d_596 d_628 s_exit d_668) = true.
Hypothesis ZRG_d_408 : (img_lo <= d_408 /\ d_408 + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s_stderr : (img_lo <= s_stderr /\ s_stderr + 0x1000 <= img_hi)%Z.
Hypothesis ZIMG : (0 <= img_lo /\ img_lo + (img_hi - img_lo) <= 0x7fff8000)%Z.
Hypothesis ZIR : rng RNG img_lo (img_hi - img_lo).
(* memcpy at the footprint, in TRw's form: XCM holds what only one build's memcpy needs. *)
Variable XCM : (word -> option byte) -> Z -> Z -> Z -> Z -> Z -> Prop.
Hypothesis ZB_mc : zbundle (forall (lo : Z) ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 (F : bvmap 5 word) fc (m : word -> option byte) (q Dst Src N : Z) (src junk : list byte),
    bytes_at segs m Src src -> length src = Z.to_nat N -> rw_cells segs m Dst [CB (Z.to_nat N) junk] ->
    (Src + N <= Dst \/ Dst + N <= Src) -> (0 <= N < 2^64) -> (0 <= Src < 2^64) -> (0 <= Dst < 2^64) ->
    mem_inv segs m -> (0 <= q < 2^64) -> stk segs m lo q -> lo <= q -> (Dst + N <= lo \/ q <= Dst) ->
    rng RNG lo (q - lo) -> rng RNG Src N -> rng RNG Dst N -> XCM m q lo Dst Src N ->
    evtF segs RNG (fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
        ms' = MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 Dst) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                      s8 s9 s10 s11 t3 t4 t5 t6)
                 F (ret_pc ra) fc None m' (seg_rom segs)
        /\ munch [(lo, q); (Dst, Dst + N)] m m' /\ wmono segs m m' /\ mem_inv segs m'
        /\ stk segs m' lo q
        /\ rw_cells segs m' Dst [CB (Z.to_nat N) src]
        /\ bytes_at segs m' Src src)
      (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 Dst) (Z_to_bv 64 Src) (Z_to_bv 64 N) a3 a4 a5 a6 a7 s2
             s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 c_124) fc None m (seg_rom segs))).
Local Ltac zstep ::= try ret_norm; pcnorm; sstep8c ZCA ZOK.
Local Ltac StepF.step ::= try ret_norm; pcnorm; sstep8_1 ZCA ZOK.
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.

(** From main's entry: the 80-byte frame, s0 := 2, to the test of argc at [za + 44]. *)
Lemma mw_pro : forall (Q : machine_state -> Prop) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z),
  stk segs m lo (bv_unsigned sp) -> mem_inv segs m ->
  (kimg <= lo)%Z -> (lo <= bv_unsigned sp - 80)%Z -> rng RNG lo (bv_unsigned sp - lo) ->
  (forall (m' : word -> option byte) (jb : list byte),
     rw_cells segs m' (bv_unsigned sp + -80) [CB 8 jb; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
     stk segs m' lo (bv_unsigned sp + -80) ->
     munch [(bv_unsigned sp - 80, bv_unsigned sp)] m m' -> wmono segs m m' -> mem_inv segs m' ->
     evtF segs RNG Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 2) s1 a0 a1 a2 a3 a4
                            a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 (za + 44)) fc None m' (seg_rom segs))) ->
  evtF segs RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
                           t6)
                      F (Z_to_bv 64 za) fc None m (seg_rom segs)).
Proof.
  intros until lo. intros ST MI KLO LO RST K.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  rewrite <- (Z.add_0_r za).
  zstep. carve_frame 80%nat ST.
  do 9 zstep. zstep.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) => eapply (K mx) end; eassumption.
Qed.

(** At [za + 44], argc 2: on to [za + 48]. *)
Lemma mw_argc2 : forall (Q : machine_state -> Prop) x1 sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
    s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  evtF segs RNG Q (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 2) s1 (Z_to_bv 64 2) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                         s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (za + 48)) fc None m (seg_rom segs)) ->
  evtF segs RNG Q (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 2) s1 (Z_to_bv 64 2) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                         s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (za + 44)) fc None m (seg_rom segs)).
Proof.
  intros until m. intros K.
  zstep. if_cases K0; zify_cond K0; try (exfalso; lia). exact K.
Qed.

(** At [za + 44], argc n not 2: the usage diagnostic's call of fprintf (stderr's FILE, the format at [d_424],
    argv[0]), returning to [za + 436]. *)
Lemma mw_usage : forall (Q : machine_state -> Prop) x1 sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
    s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (n P : Z) (fs w0 : word),
  0 <= n < 2^64 -> n <> 2 -> a1 = Z_to_bv 64 P ->
  rw_cells segs m d_408 [C8 (Z_to_bv 64 s_stderr)] -> rw_cells segs m s_stderr [C8 fs] ->
  ov_read_bytes segs m (Z_to_bv 64 P) 8 = Some (le8 w0) -> rng RNG P 8 ->
  evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 436)) sp gp tp t0 t1 t2 (Z_to_bv 64 2) s1 fs (Z_to_bv 64 d_424) w0 a3
                         a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 c_432) fc None m (seg_rom segs)) ->
  evtF segs RNG Q (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 2) s1 (Z_to_bv 64 n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                         s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (za + 44)) fc None m (seg_rom segs)).
Proof.
  intros until w0. intros RN N2 -> GOT SE RD RR K.
  zstep. if_cases K0; zify_cond K0; try (exfalso; revert K0; clear -RN N2; intros K0;
    rewrite ?unsigned_lit in K0 by lia; lia). clear K0.
  do 6 zstep. exact K.
Qed.

(** At [za + 48]: argv[1] read from argv at P, open's call (path argv[1], flags 0), returning to [za + 64]. *)
Lemma mw_open : forall (Q : machine_state -> Prop) x1 sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
    s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (P : Z) (w1 : word),
  ov_read_bytes segs m (Z_to_bv 64 (P + 8)) 8 = Some (le8 w1) -> rng RNG (P + 8) 8 ->
  evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 64)) sp gp tp t0 t1 t2 s0 s1 w1 (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7 w1 s3
                         s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 s_open) fc None m (seg_rom segs)) ->
  evtF segs RNG Q (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 P) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                         s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (za + 48)) fc None m (seg_rom segs)).
Proof.
  intros until w1. intros RD RR K.
  do 4 zstep. exact K.
Qed.

(** At open's return [za + 64], a negative result r: the "cannot open" diagnostic's call of fprintf (stderr's FILE,
    the format at [d_668], the path in s2), returning to [za + 612]. *)
Lemma mw_open_err : forall (Q : machine_state -> Prop) sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (r : Z) (fs : word),
  2^63 <= r < 2^64 ->
  rw_cells segs m d_408 [C8 (Z_to_bv 64 s_stderr)] -> rw_cells segs m s_stderr [C8 fs] ->
  evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 612)) sp gp tp t0 t1 t2 s0 s1 fs (Z_to_bv 64 d_668) s2 a3 a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 c_432) fc None m (seg_rom segs)) ->
  evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 64)) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3
                         s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc (Z_to_bv 64 (za + 64))) fc None m (seg_rom segs)).
Proof.
  intros until fs. intros RR GOT SE K.
  zstep. if_cases K0; zify_cond K0; try (exfalso; revert K0; clear -RR; intros K0;
    rewrite ?unsigned_lit in K0 by lia; lia). clear K0.
  do 8 zstep. exact K.
Qed.

(** At open's return [za + 64], a descriptor fd: malloc's call for 65536 bytes, returning to [za + 84]. *)
Lemma mw_open_ok : forall (Q : machine_state -> Prop) sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (fd : Z),
  0 <= fd < 2^63 ->
  evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 84)) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 65536) a1 a2 a3 a4 a5 a6 a7
                         s2 s3 (Z_to_bv 64 fd) (Z_to_bv 64 65536) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 c_80) fc None m (seg_rom segs)) ->
  evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 64)) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 fd) a1 a2 a3 a4 a5 a6 a7 s2 s3
                         s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc (Z_to_bv 64 (za + 64))) fc None m (seg_rom segs)).
Proof.
  intros until fd. intros RF K.
  zstep. if_cases K0; zify_cond K0; try (exfalso; revert K0; clear -RF; intros K0;
    rewrite ?unsigned_lit in K0 by lia; lia). clear K0.
  do 4 zstep. exact K.
Qed.

(** At malloc's return [za + 84], the null pointer: the "out of memory" message's call of fwrite (the message at
    [d_628], 19 bytes, 1, stderr's FILE), returning to [za + 648]. *)
Lemma mw_m1_null : forall (Q : machine_state -> Prop) sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (fs : word),
  rw_cells segs m d_408 [C8 (Z_to_bv 64 s_stderr)] -> rw_cells segs m s_stderr [C8 fs] ->
  evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 648)) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 d_628) (Z_to_bv 64 19)
                         (Z_to_bv 64 1) fs a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 c_496) fc None m (seg_rom segs)) ->
  evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 84)) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3
                         s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc (Z_to_bv 64 (za + 84))) fc None m (seg_rom segs)).
Proof.
  intros until fs. intros GOT SE K.
  zstep. if_cases K0; zify_cond K0; try (exfalso; revert K0; clear; intros K0;
    rewrite ?unsigned_lit in K0 by lia; lia). clear K0.
  do 9 zstep. exact K.
Qed.

(** At malloc's return [za + 84], a block A: s7 := A, s3 := 0, s6 := [d_96] (the read stage), to the loop's first
    test at [za + 104]. *)
Lemma mw_m1_ok : forall (Q : machine_state -> Prop) sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (A : Z),
  0 < A < 2^64 ->
  (forall x10 : word,
     evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 84)) sp gp tp t0 t1 t2 s0 s1 x10 a1 a2 a3 a4 a5 a6 a7 s2
                            (Z_to_bv 64 0) s4 s5 (Z_to_bv 64 d_96) (Z_to_bv 64 A) s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 (za + 104)) fc None m (seg_rom segs))) ->
  evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 84)) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 A) a1 a2 a3 a4 a5 a6 a7 s2 s3
                         s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc (Z_to_bv 64 (za + 84))) fc None m (seg_rom segs)).
Proof.
  intros until A. intros RA K.
  zstep. if_cases K0; zify_cond K0; try (exfalso; revert K0; clear -RA; intros K0;
    rewrite ?unsigned_lit in K0 by lia; lia). clear K0.
  do 4 zstep. eapply K.
Qed.

(** At the loop's first test [za + 104] (s5, the capacity, not 0): to [za + 140]. *)
Lemma mw_head0 : forall (Q : machine_state -> Prop) x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (cap : Z),
  0 < cap < 2^64 ->
  evtF segs RNG Q (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (Z_to_bv 64 cap) s6 s7 s8 s9
                         s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (za + 140)) fc None m (seg_rom segs)) ->
  evtF segs RNG Q (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (Z_to_bv 64 cap) s6 s7 s8 s9
                         s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (za + 104)) fc None m (seg_rom segs)).
Proof.
  intros until cap. intros RC K.
  zstep. if_cases K0; zify_cond K0; try (exfalso; revert K0; clear -RC; intros K0;
    rewrite ?unsigned_lit in K0 by lia; lia). exact K.
Qed.

(** At the loop's test [za + 136]: length len equal to the capacity cap to the growth at [za + 148], else to
    [za + 140]. *)
Lemma mw_head : forall (Q : machine_state -> Prop) x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s6 s7
    s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (len cap : Z),
  0 <= len < 2^64 -> 0 <= cap < 2^64 ->
  (len = cap -> evtF segs RNG Q (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 len) s4
                                       (Z_to_bv 64 cap) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                  F (Z_to_bv 64 (za + 148)) fc None m (seg_rom segs))) ->
  (len <> cap -> evtF segs RNG Q (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 len) s4
                                        (Z_to_bv 64 cap) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                   F (Z_to_bv 64 (za + 140)) fc None m (seg_rom segs))) ->
  evtF segs RNG Q (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 len) s4 (Z_to_bv 64 cap)
                         s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (za + 136)) fc None m (seg_rom segs)).
Proof.
  intros until cap. intros RL RC KG KN.
  zstep. if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia.
  - apply KG. lia.
  - apply KN. lia.
Qed.

(** At [za + 140]: s1 := s7, to the read's set-up at [za + 204]. *)
Lemma mw_nogrow : forall (Q : machine_state -> Prop) x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
    s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  evtF segs RNG Q (MS (mkR x1 sp gp tp t0 t1 t2 s0 s7 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                         t5 t6)
                    F (Z_to_bv 64 (za + 204)) fc None m (seg_rom segs)) ->
  evtF segs RNG Q (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                         t5 t6)
                    F (Z_to_bv 64 (za + 140)) fc None m (seg_rom segs)).
Proof.
  intros until m. intros K.
  do 2 zstep. exact K.
Qed.

(** At [za + 204]: the count cnt (65536 at most, and the room cap - len), read's call (descriptor in s4, the stage
    in s6), returning to [za + 232]. *)
Lemma mw_read : forall (Q : machine_state -> Prop) x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s6 s7
    s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (len cap : Z),
  0 <= len < cap -> cap < 2^63 ->
  (forall cnt : Z, cnt = Z.min (cap - len) 65536 ->
     evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 232)) sp gp tp t0 t1 t2 s0 s1 s4 s6 (Z_to_bv 64 cnt) a3 a4 a5 a6 a7 s2
                            (Z_to_bv 64 len) s4 (Z_to_bv 64 cap) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 c_228) fc None m (seg_rom segs))) ->
  evtF segs RNG Q (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 len) s4 (Z_to_bv 64 cap)
                         s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (za + 204)) fc None m (seg_rom segs)).
Proof.
  intros until cap. intros RL RC K.
  do 3 zstep. if_cases KW; zify_cond KW; rewrite ?unsigned_lit in KW by lia.
  - do 3 zstep. refine (K (cap - len) _). lia.
  - do 4 zstep. refine (K 65536 _). lia.
Qed.

(** At read's return [za + 232], a negative result r: the read-error diagnostic's call of fprintf (stderr's FILE,
    the format at [d_568], the path in s2), returning to [za + 612]. *)
Lemma mw_read_err : forall (Q : machine_state -> Prop) sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (r : Z) (fs : word),
  2^63 <= r < 2^64 ->
  rw_cells segs m d_408 [C8 (Z_to_bv 64 s_stderr)] -> rw_cells segs m s_stderr [C8 fs] ->
  evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 612)) sp gp tp t0 t1 t2 s0 s1 fs (Z_to_bv 64 d_568) s2 a3 a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 c_432) fc None m (seg_rom segs)) ->
  evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 232)) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3
                         s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc (Z_to_bv 64 (za + 232))) fc None m (seg_rom segs)).
Proof.
  intros until fs. intros RR GOT SE K.
  zstep. if_cases K0; zify_cond K0; try (exfalso; revert K0; clear -RR; intros K0;
    rewrite ?unsigned_lit in K0 by lia; lia). clear K0.
  do 7 zstep. exact K.
Qed.

(** At [za + 148], the buffer full at length len: len of 2^26 or more to the "too big" diagnostic's call of fprintf
    (stderr's FILE, the format at [d_596], 2^26), returning to [za + 612]; less to malloc's call for 2 len bytes,
    returning to [za + 168]. *)
Lemma mw_full : forall (Q : machine_state -> Prop) x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7
    s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (len : Z) (fs : word),
  0 <= len < 2^64 ->
  rw_cells segs m d_408 [C8 (Z_to_bv 64 s_stderr)] -> rw_cells segs m s_stderr [C8 fs] ->
  (2^26 <= len ->
   evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 612)) sp gp tp t0 t1 t2 s0 s1 fs (Z_to_bv 64 d_596)
                          (Z_to_bv 64 67108864) a3 a4 a5 a6 a7 s2 (Z_to_bv 64 len) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
                          t6)
                     F (Z_to_bv 64 c_432) fc None m (seg_rom segs))) ->
  (len < 2^26 ->
   evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 168)) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (2 * len)) a1 a2 a3 a4 a5 a6
                          a7 s2 (Z_to_bv 64 len) s4 (Z_to_bv 64 (2 * len)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                     F (Z_to_bv 64 c_80) fc None m (seg_rom segs))) ->
  evtF segs RNG Q (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 len) s4 s5 s6 s7 s8 s9
                         s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (za + 148)) fc None m (seg_rom segs)).
Proof.
  intros until fs. intros RL GOT SE KT KG.
  zstep. zstep. if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia.
  - rewrite Z.shiftr_div_pow2 in K0 by lia.
    do 6 zstep. apply KT.
    destruct (Z.lt_ge_cases len (2^26)) as [H|H]; [exfalso; apply K0; apply Z.div_small; lia | exact H].
  - rewrite Z.shiftr_div_pow2 in K0 by lia. apply Z.div_small_iff in K0; [|lia].
    do 3 zstep.
    replace (Z.shiftl len 1) with (2 * len) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
    apply KG. lia.
Qed.

(** At malloc's return [za + 168], the null pointer: the "out of memory" message's call of fwrite (the message at
    [d_628], 19 bytes, 1, stderr's FILE), returning to [za + 648]. *)
Lemma mw_m2_null : forall (Q : machine_state -> Prop) sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (fs : word),
  rw_cells segs m d_408 [C8 (Z_to_bv 64 s_stderr)] -> rw_cells segs m s_stderr [C8 fs] ->
  evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 648)) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 d_628) (Z_to_bv 64 19)
                         (Z_to_bv 64 1) fs a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 c_496) fc None m (seg_rom segs)) ->
  evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 168)) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3
                         s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc (Z_to_bv 64 (za + 168))) fc None m (seg_rom segs)).
Proof.
  intros until fs. intros GOT SE K.
  zstep. if_cases K0; zify_cond K0; try (exfalso; revert K0; clear; intros K0;
    rewrite ?unsigned_lit in K0 by lia; lia). clear K0.
  do 8 zstep. exact K.
Qed.

(** At malloc's return [za + 168], a block A2 for the buffer at A of length len: memcpy of the buffer to A2, then
    free's call for A, returning to [za + 204]. *)
Lemma mw_m2_ok : forall (Q : machine_state -> Prop) gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s8 s9
    s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo q A A2 len : Z)
    (src junk : list byte),
  0 < len < 2^63 -> 0 < A2 -> A2 + len < 2^64 -> 0 <= A < 2^64 -> 0 <= q < 2^64 ->
  bytes_at segs m A src -> length src = Z.to_nat len -> rw_cells segs m A2 [CB (Z.to_nat len) junk] ->
  (A + len <= A2 \/ A2 + len <= A) ->
  mem_inv segs m -> stk segs m lo q -> lo <= q -> (A2 + len <= lo \/ q <= A2) ->
  rng RNG lo (q - lo) -> rng RNG A len -> rng RNG A2 len -> XCM m q lo A2 A len ->
  (forall (m' : word -> option byte) (u1 u2 u3 c1 c2 c3 c4 c5 c6 c7 u4 u5 u6 u7 : word),
     munch [(lo, q); (A2, A2 + len)] m m' -> wmono segs m m' -> mem_inv segs m' -> stk segs m' lo q ->
     rw_cells segs m' A2 [CB (Z.to_nat len) src] -> bytes_at segs m' A src ->
     evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 204)) (Z_to_bv 64 q) gp tp u1 u2 u3 s0 (Z_to_bv 64 A2)
                            (Z_to_bv 64 A) c1 c2 c3 c4 c5 c6 c7 s2 (Z_to_bv 64 len) s4 s5 s6 (Z_to_bv 64 A) s8 s9
                            s10 s11 u4 u5 u6 u7)
                       F (Z_to_bv 64 c_200) fc None m' (seg_rom segs))) ->
  evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 168)) (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 A2) a1 a2 a3 a4
                         a5 a6 a7 s2 (Z_to_bv 64 len) s4 s5 s6 (Z_to_bv 64 A) s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc (Z_to_bv 64 (za + 168))) fc None m (seg_rom segs)).
Proof.
  intros until junk. intros RN RA2 RAN RA RQ SRC LEN DST SEP MI ST LOQ SEPS RST RSRC RDST XC K.
  pose proof (munch_refl [(lo, q); (A2, A2 + len)] m) as MU.
  pose proof (wmono_refl segs m) as WM.
  zstep. if_cases K0; zify_cond K0; try (exfalso; revert K0; clear -RA2 RAN; intros K0;
    rewrite ?unsigned_lit in K0 by lia; lia). clear K0.
  zstep. zstep. if_cases K1; zify_cond K1; try (exfalso; revert K1; clear -RN; intros K1;
    rewrite ?unsigned_lit in K1 by lia; lia). clear K1.
  do 4 zstep.
  call (ZB_mc lo); try first [ eassumption | reflexivity | lia ].
  do 2 zstep.
  eapply K; eassumption.
Qed.

(** At read's return [za + 232], the result 0 (end of file): close's call with the descriptor in s4, returning to
    [za + 252]. *)
Lemma mw_read_eof : forall (Q : machine_state -> Prop) sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 252)) sp gp tp t0 t1 t2 s0 s1 s4 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                         (Z_to_bv 64 0) s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 s_close) fc None m (seg_rom segs)) ->
  evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 232)) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3
                         s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc (Z_to_bv 64 (za + 232))) fc None m (seg_rom segs)).
Proof.
  intros until m. intros K.
  zstep. if_cases K0; zify_cond K0; try (exfalso; revert K0; clear; intros K0;
    rewrite ?unsigned_lit in K0 by lia; lia). clear K0.
  zstep. zstep. if_cases K1; zify_cond K1; try (exfalso; revert K1; clear; intros K1;
    rewrite ?unsigned_lit in K1 by lia; lia). clear K1.
  do 2 zstep. exact K.
Qed.

(** At read's return [za + 232], n bytes read into the stage at Src: memcpy of them to the buffer's end A + len,
    then len + n in s3 and A in s7, to the loop's test at [za + 136]. *)
Lemma mw_read_data : forall (Q : machine_state -> Prop) gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s7 s8
    s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo q A len Src n : Z)
    (src junk : list byte),
  0 < n < 2^63 -> 0 <= A -> 0 <= len -> A + len + n < 2^64 -> 0 <= Src < 2^64 -> 0 <= q < 2^64 ->
  bytes_at segs m Src src -> length src = Z.to_nat n -> rw_cells segs m (A + len) [CB (Z.to_nat n) junk] ->
  (Src + n <= A + len \/ A + len + n <= Src) ->
  mem_inv segs m -> stk segs m lo q -> lo <= q -> (A + len + n <= lo \/ q <= A + len) ->
  rng RNG lo (q - lo) -> rng RNG Src n -> rng RNG (A + len) n -> XCM m q lo (A + len) Src n ->
  (forall (m' : word -> option byte) (len' : Z) (u1 u2 u3 c1 c2 c3 c4 c5 c6 c7 u4 u5 u6 u7 : word),
     len' = n + len ->
     munch [(lo, q); (A + len, A + len + n)] m m' -> wmono segs m m' -> mem_inv segs m' -> stk segs m' lo q ->
     rw_cells segs m' (A + len) [CB (Z.to_nat n) src] -> bytes_at segs m' Src src ->
     evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 128)) (Z_to_bv 64 q) gp tp u1 u2 u3 s0 (Z_to_bv 64 A)
                            (Z_to_bv 64 (A + len)) c1 c2 c3 c4 c5 c6 c7 s2 (Z_to_bv 64 len') s4 s5 (Z_to_bv 64 Src)
                            (Z_to_bv 64 A) s8 s9 s10 s11 u4 u5 u6 u7)
                       F (Z_to_bv 64 (za + 136)) fc None m' (seg_rom segs))) ->
  evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 232)) (Z_to_bv 64 q) gp tp t0 t1 t2 s0 (Z_to_bv 64 A) (Z_to_bv 64 n) a1
                         a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 len) s4 s5 (Z_to_bv 64 Src) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc (Z_to_bv 64 (za + 232))) fc None m (seg_rom segs)).
Proof.
  intros until junk. intros RN RA RL RAN RS RQ SRC LEN DST SEP MI ST LOQ SEPS RST RSRC RDST XC K.
  pose proof (munch_refl [(lo, q); (A + len, A + len + n)] m) as MU.
  pose proof (wmono_refl segs m) as WM.
  zstep. if_cases K0; zify_cond K0; try (exfalso; revert K0; clear -RN; intros K0;
    rewrite ?unsigned_lit in K0 by lia; lia). clear K0.
  zstep. zstep. if_cases K1; zify_cond K1; try (exfalso; revert K1; clear -RN; intros K1;
    rewrite ?unsigned_lit in K1 by lia; lia). clear K1.
  do 4 zstep.
  call (ZB_mc lo); try first [ eassumption | reflexivity | lia ].
  do 2 zstep.
  eapply K; first [ eassumption | lia ].
Qed.

(** At close's return [za + 252], the input of length len: less than 6 bytes to the "short header" message's call
    of fwrite (the message at [d_452], 31 bytes, 1, stderr's FILE), returning to [za + 500]; else to [za + 260]. *)
Lemma mw_len6 : forall (Q : machine_state -> Prop) x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7
    s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (len : Z) (fs : word),
  0 <= len < 2^64 ->
  rw_cells segs m d_408 [C8 (Z_to_bv 64 s_stderr)] -> rw_cells segs m s_stderr [C8 fs] ->
  (len < 6 ->
   evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 500)) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 d_452) (Z_to_bv 64 31)
                          (Z_to_bv 64 1) fs a4 a5 a6 a7 s2 (Z_to_bv 64 len) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                     F (Z_to_bv 64 c_496) fc None m (seg_rom segs))) ->
  (6 <= len ->
   evtF segs RNG Q (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 5) a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 len) s4 s5 s6
                          s7 s8 s9 s10 s11 t3 t4 t5 t6)
                     F (Z_to_bv 64 (za + 260)) fc None m (seg_rom segs))) ->
  evtF segs RNG Q (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 len) s4 s5 s6 s7 s8 s9
                         s10 s11 t3 t4 t5 t6)
                    F (ret_pc (Z_to_bv 64 (za + 252))) fc None m (seg_rom segs)).
Proof.
  intros until fs. intros RL GOT SE KS KN.
  zstep. zstep. if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia.
  - do 9 zstep. apply KS. lia.
  - apply KN. lia.
Qed.

(** At [za + 260], the input at A of length len (6 or more), its first bytes d0 and d1: the config length L, the
    low 15 bits of d0 + 256 d1, in s2 and the signed d1 in s5; len under 6 + L to the "config overrun" message's
    call of fwrite (the message at [d_480], 31 bytes, 1, stderr's FILE), returning to [za + 500]; else to
    [za + 288]. *)
Lemma mw_cfg : forall (Q : machine_state -> Prop) x1 sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8
    s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (A len L : Z) (d0 d1 : byte)
    (fs : word),
  0 <= A -> 6 <= len < 2^63 -> A + len < 2^64 -> L = Z.land (bv_unsigned d0 + bv_unsigned d1 * 256) 32767 ->
  ov_read_bytes segs m (Z_to_bv 64 A) 1 = Some [d0] -> ov_read_bytes segs m (Z_to_bv 64 (A + 1)) 1 = Some [d1] ->
  rng RNG A len ->
  rw_cells segs m d_408 [C8 (Z_to_bv 64 s_stderr)] -> rw_cells segs m s_stderr [C8 fs] ->
  (len < 6 + L ->
   evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 500)) sp gp tp t0 t1 t2 s0 (Z_to_bv 64 A) (Z_to_bv 64 d_480)
                          (Z_to_bv 64 31) (Z_to_bv 64 1) fs a4 a5 a6 a7 (Z_to_bv 64 L) (Z_to_bv 64 len) s4
                          (Z_to_bv 64 (p12_sx8 (bv_unsigned d1))) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                     F (Z_to_bv 64 c_496) fc None m (seg_rom segs))) ->
  (6 + L <= len -> forall x10 x11 : word,
   evtF segs RNG Q (MS (mkR x1 sp gp tp t0 t1 t2 s0 (Z_to_bv 64 A) x10 x11 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 L)
                          (Z_to_bv 64 len) s4 (Z_to_bv 64 (p12_sx8 (bv_unsigned d1))) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                     F (Z_to_bv 64 (za + 288)) fc None m (seg_rom segs))) ->
  evtF segs RNG Q (MS (mkR x1 sp gp tp t0 t1 t2 s0 (Z_to_bv 64 A) a0 a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 len) s4 s5
                         s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (za + 260)) fc None m (seg_rom segs)).
Proof.
  intros until fs. intros RA RL RAL EL R0 R1 RB GOT SE KO KN.
  pose proof (byte_range d0) as Rd0. pose proof (byte_range d1) as Rd1.
  zstep. zstep. zstep. zstep. zstep.
  match goal with |- context [Z.lor (Z.shiftr ?X 49) (bv_unsigned d0)] =>
    assert (E2 : Z.lor (Z.shiftr X 49) (bv_unsigned d0) = L) end.
  { rewrite EL, <- (cfg15_Z _ _ Rd0 Rd1). f_equal. f_equal.
    change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
    replace (bv_unsigned (sxb d1)) with (p12_sx8 (bv_unsigned d1) mod 2^64)
      by (unfold sxb; rewrite Z_to_bv_unsigned, signed_byte; reflexivity).
    reflexivity. }
  rewrite E2. clear E2.
  replace (sxb d1) with (Z_to_bv 64 (p12_sx8 (bv_unsigned d1))) by (unfold sxb; rewrite signed_byte; reflexivity).
  assert (RLL : 0 <= L < 32768) by (rewrite EL, land15_mod; Z.div_mod_to_equations; lia).
  zstep. zstep. if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia.
  - do 8 zstep. apply KO. lia.
  - eapply KN. lia.
Qed.

(** At fwrite's return [za + 500] after a header diagnostic: free's call for the buffer (s1), returning to
    [za + 508]. *)
Lemma mw_dfree : forall (Q : machine_state -> Prop) sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
    s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 508)) sp gp tp t0 t1 t2 s0 s1 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                         s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 c_200) fc None m (seg_rom segs)) ->
  evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 500)) sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                         s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc (Z_to_bv 64 (za + 500))) fc None m (seg_rom segs)).
Proof.
  intros until m. intros K.
  do 2 zstep. exact K.
Qed.

(** At [za + 288], the input at A of length len, config length L (6 + L at most len): the four bitmap bytes at
    A + 2 + L read, alloc_init's call (the bitmap word in a0, not stated here), returning to [za + 352], with
    s0 = A + 2, s3 = A + 6 + L (the payload) and s4 = len - 6 - L (its length). *)
Lemma mw_bm : forall (Q : machine_state -> Prop) x1 sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9
    s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (A len L : Z)
    (q0 q1 q2 q3 : byte),
  0 <= A -> 0 <= L -> 6 + L <= len < 2^63 -> A + len < 2^64 ->
  ov_read_bytes segs m (Z_to_bv 64 (A + 2 + L)) 1 = Some [q0] ->
  ov_read_bytes segs m (Z_to_bv 64 (A + 2 + L + 1)) 1 = Some [q1] ->
  ov_read_bytes segs m (Z_to_bv 64 (A + 2 + L + 2)) 1 = Some [q2] ->
  ov_read_bytes segs m (Z_to_bv 64 (A + 2 + L + 3)) 1 = Some [q3] ->
  rng RNG A len ->
  (forall (x10 x11 x12 x13 x14 : word) (p n : Z), p = A + 6 + L -> n = len - 6 - L ->
   evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 352)) sp gp tp t0 t1 t2 (Z_to_bv 64 (A + 2)) (Z_to_bv 64 A) x10 x11 x12
                          x13 x14 a5 a6 a7 (Z_to_bv 64 L) (Z_to_bv 64 p) (Z_to_bv 64 n) s5 s6 s7 s8 s9 s10 s11 t3 t4
                          t5 t6)
                     F (Z_to_bv 64 c_348) fc None m (seg_rom segs))) ->
  evtF segs RNG Q (MS (mkR x1 sp gp tp t0 t1 t2 s0 (Z_to_bv 64 A) a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 L)
                         (Z_to_bv 64 len) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (za + 288)) fc None m (seg_rom segs)).
Proof.
  intros until q3. intros RA RL RN RAL R0 R1 R2 R3 RB K.
  do 16 zstep.
  eapply K; lia.
Qed.

(** At alloc_init's return [za + 352]: target_run's call with (A + 2, L, the payload p, its length n), returning to
    [za + 372]. *)
Lemma mw_run : forall (Q : machine_state -> Prop) sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
    s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 372)) sp gp tp t0 t1 t2 s0 s1 s0 s2 s3 s4 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                         s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 s_target_run) fc None m (seg_rom segs)) ->
  evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 352)) sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                         s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc (Z_to_bv 64 (za + 352))) fc None m (seg_rom segs)).
Proof.
  intros until m. intros K.
  do 5 zstep. exact K.
Qed.

(** At target_run's return [za + 372], the header's second byte as a signed number, sc, in s5: 0 or more to free's
    call for the buffer (s1) with the status a0 kept in s0, returning to [za + 508]; negative to alloc_count's
    call, returning to [za + 388]. *)
Lemma mw_runret : forall (Q : machine_state -> Prop) sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6
    s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (sc : Z),
  -128 <= sc < 128 ->
  (0 <= sc ->
   evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 508)) sp gp tp t0 t1 t2 a0 s1 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                          (Z_to_bv 64 sc) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                     F (Z_to_bv 64 c_200) fc None m (seg_rom segs))) ->
  (sc < 0 ->
   evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 388)) sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                          (Z_to_bv 64 sc) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                     F (Z_to_bv 64 c_384) fc None m (seg_rom segs))) ->
  evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 372)) sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                         (Z_to_bv 64 sc) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc (Z_to_bv 64 (za + 372))) fc None m (seg_rom segs)).
Proof.
  intros until sc. intros RS KP KN.
  zstep. if_cases K0; zify_cond K0.
  - zstep. apply KN. revert K0. clear -RS. intros K0. Z.div_mod_to_equations. lia.
  - do 4 zstep. apply KP. revert K0. clear -RS. intros K0. Z.div_mod_to_equations. lia.
Qed.

(** At alloc_count's return [za + 388], the count n: the status min(n, 251) in s0, free's call for the buffer (s1),
    returning to [za + 508]. *)
Lemma mw_count : forall (Q : machine_state -> Prop) sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
    s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (n : Z),
  0 <= n < 2^64 ->
  (forall x11 : word,
   evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 508)) sp gp tp t0 t1 t2 (Z_to_bv 64 (if n <? 251 then n else 251)) s1
                          s1 x11 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                     F (Z_to_bv 64 c_200) fc None m (seg_rom segs))) ->
  evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 388)) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 n) a1 a2 a3 a4 a5 a6 a7 s2 s3
                         s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc (Z_to_bv 64 (za + 388))) fc None m (seg_rom segs)).
Proof.
  intros until n. intros RN K.
  zstep. zstep. zstep. if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia.
  - zstep. zstep. rewrite (proj2 (Z.ltb_lt n 251)) in K by lia. eapply K.
  - do 4 zstep. rewrite (proj2 (Z.ltb_ge n 251)) in K by lia. eapply K.
Qed.

(** At [za + 508] (free's return, or the usage diagnostic's): the status s0 as the result, the saved registers and
    the frame back, the return to ra. *)
Lemma mw_ret : forall (Q : machine_state -> Prop) ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    y1 y8 y9 a0 a1 a2 a3 a4 a5 a6 a7 y18 y19 y20 y21 y22 y23 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32)
    (m : word -> option byte) (lo : Z) (jb : list byte),
  rw_cells segs m (bv_unsigned sp + -80) [CB 8 jb; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  stk segs m lo (bv_unsigned sp + -80) -> (lo <= bv_unsigned sp - 80) -> (0 <= lo) ->
  rng RNG lo (bv_unsigned sp - lo) ->
  (stk segs m lo (bv_unsigned sp) ->
   evtF segs RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 y8 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                          t5 t6)
                     F (ret_pc ra) fc None m (seg_rom segs))) ->
  evtF segs RNG Q (MS (mkR y1 (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 y8 y9 a0 a1 a2 a3 a4 a5 a6 a7 y18
                         y19 y20 y21 y22 y23 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (za + 508)) fc None m (seg_rom segs)).
Proof.
  intros until jb. intros FR ST LO L0 RST K.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  zstep. do 9 zstep. release_frame FR ST (bv_unsigned sp). zstep. zstep.
  apply K. exact ST.
Qed.

(** At the usage diagnostic's return [za + 436]: to [za + 508]. *)
Lemma mw_j436 : forall (Q : machine_state -> Prop) x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
    s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  evtF segs RNG Q (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                         t5 t6)
                    F (Z_to_bv 64 (za + 508)) fc None m (seg_rom segs)) ->
  evtF segs RNG Q (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                         t5 t6)
                    F (ret_pc (Z_to_bv 64 (za + 436))) fc None m (seg_rom segs)).
Proof.
  intros until m. intros K.
  zstep. exact K.
Qed.

(** A return into main at [za + k] (k even, within main's 708 bytes): the plain pc. *)
Lemma mw_rp : forall (Q : machine_state -> Prop) R F fc rv m ro (k : Z),
  0 <= k <= 708 -> k mod 2 = 0 ->
  evtF segs RNG Q (MS R F (Z_to_bv 64 (za + k)) fc rv m ro) ->
  evtF segs RNG Q (MS R F (ret_pc (Z_to_bv 64 (za + k))) fc rv m ro).
Proof.
  intros until k. intros RK EK K.
  eapply evtF_ret_code; [exact ZCA | | exact EK | exact K].
  replace (Z.of_nat (length (fill za (main_items s_open c_80 d_96 c_124 c_200 c_228 s_close c_348 s_target_run c_384
    d_408 d_424 c_432 d_452 d_480 c_496 d_568 d_596 d_628 s_exit d_668)))) with 708 by reflexivity.
  exact RK.
Qed.

(** At a diagnostic's return [za + 612] or the "out of memory" message's return [za + 648]: exit's call with
    status 2, returning to [za + 656]. *)
Lemma mw_exit2 : forall (Q : machine_state -> Prop) x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (k : Z),
  k = 612 \/ k = 648 ->
  evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 656)) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 2) a1 a2 a3 a4 a5 a6 a7 s2 s3
                         s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 s_exit) fc None m (seg_rom segs)) ->
  evtF segs RNG Q (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                         t5 t6)
                    F (ret_pc (Z_to_bv 64 (za + k))) fc None m (seg_rom segs)).
Proof.
  intros until k. intros [-> | ->] K.
  - do 3 zstep. exact K.
  - do 2 zstep. exact K.
Qed.

End MW.

(** The start-up stage's call of exit after main returns: one [jal] at [zb]. *)
Section ST2.
Local Open Scope Z_scope.
Variable segs : list Segment.
Variables zb s_exit : Z.
Variable RNG : footprint.
Hypothesis ZCB : code_at segs zb (fill zb [IJ 1 s_exit]).
Hypothesis ZOKB : items_okb zb 0 [IJ 1 s_exit] = true.
Local Ltac zstep ::= try ret_norm; pcnorm; sstep8c ZCB ZOKB.

Lemma mw_st2 : forall (Q : machine_state -> Prop) x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  evtF segs RNG Q (MS (mkR (Z_to_bv 64 (zb + 4)) sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                         s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 s_exit) fc None m (seg_rom segs)) ->
  evtF segs RNG Q (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                         t5 t6)
                    F (ret_pc (Z_to_bv 64 zb)) fc None m (seg_rom segs)).
Proof.
  intros until m. intros K.
  rewrite <- (Z.add_0_r zb). zstep. exact K.
Qed.

End ST2.
End MainW.

(** __stdout_write's walk over a footprint RNG. *)
Section StdoutWriteW.
Local Ltac acc_hint ::= first [ acc_zrg
  | lazymatch goal with |- acc_in _ (wa ?e, ?n) => change (wa e) with (Z_to_bv 64 e : word); solve_acc1 end ].
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption
  | match goal with H : rng _ _ _ |- _ => eapply rng_sub'; [exact H | lia] end ].
Local Ltac StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.

(** __stdout_write: 160 bytes, 40 instructions, the same in all four builds. *)
Definition __stdout_write_items (g___stack_chk_guard s___stdio_write s___stack_chk_fail_local : Z) : list item :=
  [IW 0xfe010113; IW 0x00113c23; IW 0x00813823; IA 13 g___stack_chk_guard;
   IL (load_word 3 8 13) g___stack_chk_guard 4; IW 0x00043683; IW 0x00d13423; IW 0x00054683;
   IA 14 s___stdio_write; IL (addi_word 14 14) s___stdio_write 4; IW 0x0406f693;
   IW 0x04e53423; IW 0x04069663; IW 0x07852683; IW 0x00005737; IW 0x4137071b; IW 0x01d00893; IW 0x00060793;
   IW 0x00010613; IW 0x00050813; IW 0x00068513; IW 0x00058693; IW 0x00070593; IW 0x00000073; IW 0x00068593;
   IW 0x00078613; IW 0x00050693; IW 0x00080513; IW 0x00068663; IW 0xfff00693; IW 0x08d52823; IJ 1 s___stdio_write;
   IW 0x00043583; IW 0x00813603; IW 0x00c59a63; IW 0x01813083; IW 0x01013403; IW 0x02010113; IW 0x00008067;
   IJ 1 s___stack_chk_fail_local].
Local Arguments __stdout_write_items : simpl never.

Local Open Scope Z_scope.
(** A FILE's 232 bytes, its flags word first as 4 bytes (the walk reads its low byte). *)
Definition sow_file (flags : word) (cl wend wpos wbase wfn sk buf bsz fd : Z) (mode lbf : word) (tail : list byte)
    : list cell :=
  [CB 4 (le4 flags); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 cl);
   C8 (Z_to_bv 64 wend); C8 (Z_to_bv 64 wpos); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 wbase); C8 (Z_to_bv 64 0);
   C8 (Z_to_bv 64 wfn); C8 (Z_to_bv 64 sk); C8 (Z_to_bv 64 buf); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 0);
   C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 fd); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 mode;
   C4 (Z_to_bv 64 0xffffffff); C4 lbf; C4 (Z_to_bv 64 0); CB 80 tail].

Section SOW.
Variable segs : list Segment.
Variables img_lo img_hi : Z.
Variables za g___stack_chk_guard s___stdio_write s___stack_chk_fail_local : Z.
Variable RNG : footprint.
Hypothesis ZCA :
  code_at segs za (fill za (__stdout_write_items g___stack_chk_guard s___stdio_write s___stack_chk_fail_local)).
Hypothesis ZOK :
  items_okb za 0 (__stdout_write_items g___stack_chk_guard s___stdio_write s___stack_chk_fail_local) = true.
Hypothesis ZRG_g___stack_chk_guard : (img_lo <= g___stack_chk_guard /\ g___stack_chk_guard + 0x1000 <= img_hi)%Z.
Hypothesis ZIMG : (0 <= img_lo /\ img_lo + (img_hi - img_lo) <= 0x7fff8000)%Z.
Hypothesis ZIR : rng RNG img_lo (img_hi - img_lo).
Local Ltac zstep ::= try ret_norm; pcnorm; sstep8c ZCA ZOK.
Local Ltac StepF.step ::= try ret_norm; pcnorm; sstep8_1 ZCA ZOK.
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Ltac step_ecall ::= try ret_norm; pcnorm; let HF := fresh "ZHF" in sfetchq ZCA ZOK HF;
  eapply (evtF_ecall _ _ _ _ _ _ _ _ _ _ _ HF); [vm_compute; reflexivity | clear HF; simp_regs].
Local Ltac sow_use := let ZU := fresh "ZU" in pose proof (ZCA, ZOK, ZRG_g___stack_chk_guard, ZIMG, ZIR) as ZU; clear ZU.

(** From __stdout_write's entry with the FILE at [Fp]: the frame, the canary saved, the write field set to
    __stdio_write; with the flags' bit 64 clear, the ioctl's call made (the svc pending at [za + 92]). *)
Lemma sow_entry : forall (Q : machine_state -> Prop) ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo Fp : Z)
    (flags : word) (cl wend wpos wbase wfn sk buf bsz fd : Z) (mode lbf : word) (tail : list byte) (gd : Z)
    (canary : word),
  stk segs m lo (bv_unsigned sp) -> mem_inv segs m ->
  rw_cells segs m Fp (sow_file flags cl wend wpos wbase wfn sk buf bsz fd mode lbf tail) ->
  rw_cells segs m g___stack_chk_guard [C8 (Z_to_bv 64 gd)] -> rw_cells segs m gd [C8 canary] ->
  Z.land (bv_unsigned flags mod 256) 64 = 0 ->
  (lo <= bv_unsigned sp - 32) -> (0 <= Fp) -> (Fp + 232 <= lo) -> (0 <= gd) -> (gd + 8 <= lo) ->
  (g___stack_chk_guard + 8 <= lo) ->
  (Fp + 232 <= gd \/ gd + 8 <= Fp) -> (Fp + 232 <= g___stack_chk_guard \/ g___stack_chk_guard + 8 <= Fp) ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG Fp 232 -> rng RNG gd 8 ->
  (forall (m' : word -> option byte) (jb : list byte),
     rw_cells segs m' (bv_unsigned sp + -32) [CB 8 jb; C8 canary; C8 s0; C8 ra] ->
     stk segs m' lo (bv_unsigned sp + -32) ->
     rw_cells segs m' Fp (sow_file flags cl wend wpos wbase s___stdio_write sk buf bsz fd mode lbf tail) ->
     rw_cells segs m' g___stack_chk_guard [C8 (Z_to_bv 64 gd)] -> rw_cells segs m' gd [C8 canary] ->
     munch [(bv_unsigned sp - 32, bv_unsigned sp); (Fp, Fp + 232)] m m' -> wmono segs m m' -> mem_inv segs m' ->
     Q (MSsvc (mkR ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 gd) s1 (sx32 (Z_to_bv 64 fd))
                   (Z_to_bv 64 21523) (Z_to_bv 64 (bv_unsigned sp + -32)) a1 (Z_to_bv 64 21523) a2 (Z_to_bv 64 Fp)
                   (Z_to_bv 64 29) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (za + 92)) (Z_to_bv 64 29) fc None m' (seg_rom segs))) ->
  evtF segs RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 Fp) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                         s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 za) fc None m (seg_rom segs)).
Proof.
  sow_use. intros until canary. intros ST MI FC GOT GRD FL LO F0 FLO G0 GLO DLO FG FD RST RF RG K.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp); (Fp, Fp + 232)] m) as MU.
  pose proof (wmono_refl segs m) as WM.
  unfold sow_file in FC.
  rewrite <- (Z.add_0_r za).
  zstep. carve_frame 32%nat ST.
  do 7 zstep. change (firstn 1 (skipn 0 (le4 flags))) with (le1 flags). rewrite zext_extract_le1. unfold zx8.
  do 4 zstep.
  if_cases K1; zify_cond K1. 1:{ exfalso. exact (K1 FL). }
  do 10 zstep. step_ecall.
  eapply K; eassumption.
Qed.

(** After the ioctl, its result r not 0 (an error): the line-buffer field set to -1, __stdio_write's call. *)
Lemma sow_lbf : forall (Q : machine_state -> Prop) ra (sp : word) gp tp t0 t1 t2 s0 s1 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9
    s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo Fp : Z)
    (flags : word) (cl wend wpos wbase sk buf bsz fd : Z) (mode lbf : word) (tail : list byte) (gd : Z)
    (canary : word) (jb : list byte) (r : word),
  bv_unsigned r <> 0 ->
  rw_cells segs m (bv_unsigned sp + -32) [CB 8 jb; C8 canary; C8 s0; C8 ra] ->
  stk segs m lo (bv_unsigned sp + -32) -> mem_inv segs m ->
  rw_cells segs m Fp (sow_file flags cl wend wpos wbase s___stdio_write sk buf bsz fd mode lbf tail) ->
  rw_cells segs m g___stack_chk_guard [C8 (Z_to_bv 64 gd)] -> rw_cells segs m gd [C8 canary] ->
  (lo <= bv_unsigned sp - 32) -> (0 <= Fp) -> (Fp + 232 <= lo) -> (0 <= gd) -> (gd + 8 <= lo) ->
  (g___stack_chk_guard + 8 <= lo) ->
  (Fp + 232 <= gd \/ gd + 8 <= Fp) -> (Fp + 232 <= g___stack_chk_guard \/ g___stack_chk_guard + 8 <= Fp) ->
  rng RNG Fp 232 ->
  (forall (m' : word -> option byte),
     rw_cells segs m' (bv_unsigned sp + -32) [CB 8 jb; C8 canary; C8 s0; C8 ra] ->
     stk segs m' lo (bv_unsigned sp + -32) -> mem_inv segs m' ->
     rw_cells segs m' Fp (sow_file flags cl wend wpos wbase s___stdio_write sk buf bsz fd mode (Z_to_bv 64 (-1))
                            tail) ->
     rw_cells segs m' g___stack_chk_guard [C8 (Z_to_bv 64 gd)] -> rw_cells segs m' gd [C8 canary] ->
     munch [(Fp, Fp + 232)] m m' -> wmono segs m m' ->
     evtF segs RNG Q (MS (mkR (Z_to_bv 64 (za + 128)) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2
                            (Z_to_bv 64 gd) s1 (Z_to_bv 64 Fp) a1 a2 (Z_to_bv 64 (-1)) (Z_to_bv 64 21523) a2
                            (Z_to_bv 64 Fp) (Z_to_bv 64 29) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 s___stdio_write) fc None m' (seg_rom segs))) ->
  evtF segs RNG Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 gd) s1 r
                         (Z_to_bv 64 21523) (Z_to_bv 64 (bv_unsigned sp + -32)) a1 (Z_to_bv 64 21523) a2
                         (Z_to_bv 64 Fp) (Z_to_bv 64 29) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 (za + 96)) fc None m (seg_rom segs)).
Proof.
  sow_use. intros until r. intros R0 FR ST MI FC GOT GRD LO F0 FLO G0 GLO DLO FG FD RF K.
  pose proof (munch_refl [(Fp, Fp + 232)] m) as MU.
  pose proof (wmono_refl segs m) as WM.
  unfold sow_file in FC.
  do 5 zstep. if_cases K1; zify_cond K1. 1:{ exfalso. exact (R0 K1). }
  zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** At __stdio_write's return [za + 128]: the canary checked, the frame released, the return. *)
Lemma sow_ret : forall (Q : machine_state -> Prop) x1 ra (sp : word) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo gd : Z)
    (canary : word) (jb : list byte),
  rw_cells segs m (bv_unsigned sp + -32) [CB 8 jb; C8 canary; C8 s0; C8 ra] ->
  stk segs m lo (bv_unsigned sp + -32) -> rw_cells segs m gd [C8 canary] ->
  (lo <= bv_unsigned sp - 32) -> (0 <= lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG gd 8 ->
  (stk segs m lo (bv_unsigned sp) ->
   evtF segs RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 canary canary a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                          s11 t3 t4 t5 t6)
                     F (ret_pc ra) fc None m (seg_rom segs))) ->
  evtF segs RNG Q (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 gd) s1 a0 a1 a2 a3 a4
                         a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (ret_pc (Z_to_bv 64 (za + 128))) fc None m (seg_rom segs)).
Proof.
  sow_use. intros until jb. intros FR ST GRD LO L0 RST RG K.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  zstep. zstep. zstep. if_cases K1; zify_cond K1. 1:{ exfalso. apply K1. reflexivity. }
  do 4 zstep. release_frame FR ST (bv_unsigned sp).
  apply K. exact ST.
Qed.

End SOW.
End StdoutWriteW.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Tac ITree Nodes Decode MonadX.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Stdio_pure PropExec.
Local Ltac zs_idioms ::= SFModel.zs_idioms_sf.
Local Ltac zs_idioms_in H ::= SFModel.zs_idioms_sf_in H.
Local Ltac zs_wrap e ::= zs_wrap_land e.
Local Ltac zs_wrap_in e H ::= zs_wrap_land_in e H.
(** __stdio_write's walk at the footprint allF: the proof of Plain/F_stdio_write.v over the code facts, the
    FILE as SOW's sow_file, the stack guard's GOT slot and the guard as arguments, __syscall_ret's success
    path as the callee hypothesis ZB_sro, the post as the continuation KQ. *)
Section StdioWriteW.
Import Lib.Tac Lib.ITree Lib.Nodes Lib.Decode Lib.MonadX.
Import Spec.Prelim Spec.Monad Spec.Stdio.
Import Common.Stdio_pure Common.PropExec.
Import LibA.StepF.
Import zshared.OffsetPair zshared.OffsetLo zshared.CodeAt zshared.SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast
  SharedWalkSteps.SymStep2
  zshared.SymPort zshared.SymAmo zshared.SymAmoAdd zshared.SymStep1 zshared.SymAcc zshared.SymStore
    SharedWalkSteps.SymLd
  zshared.SymRet zshared.SymZb zshared.SymPlain.
Import ListNotations.
Open Scope bv_scope.
Import lib.ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac acc_hint ::= acc_allF.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ assumption | apply rng_allF; lia ].
Local Ltac StepF.solve_rng ::= first [ apply rng_allF; lia | solve_rng_sym ].
Local Ltac StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.

(** __stdio_write: 400 bytes, 100 instructions, the same in all four builds. *)
Definition __stdio_write_items (g___stack_chk_guard s___syscall_ret s___stack_chk_fail_local : Z) : list item :=
  [IW 0xf9010113; IW 0x06113423; IW 0x06813023; IW 0x04913c23; IW 0x05213823; IW 0x05313423; IW 0x05413023;
   IW 0x03513c23; IW 0x03613823; IW 0x00060413; IW 0x00050493; IA 10 g___stack_chk_guard; IL
     (load_word 3 21 10) g___stack_chk_guard 4;
   IW 0x000ab503; IW 0x02a13423; IW 0x0284b503; IW 0x0384b603; IW 0x40c50b33; IW 0x00c546b3; IW 0x00c13423;
   IW 0x01613823; IW 0x00b13c23; IW 0x02813023; IW 0x008b0b33; IW 0x00d03933; IW 0x00c50663; IW 0x00810993;
   IW 0x0080006f; IW 0x01810993; IW 0x0784a503; IW 0x00190913; IW 0x04200893; IW 0x00098593; IW 0x00090613;
   IW 0x00000073; IJ 1 s___syscall_ret; IW 0x09651863; IW 0x0584b503; IW 0x0604b583; IW 0x00b505b3; IW 0x02b4b023;
   IW 0x02a4b423; IW 0x02a4bc23; IW 0x00040513; IW 0x000ab583; IW 0x02813603; IW 0x0cc59a63; IW 0x06813083;
   IW 0x06013403; IW 0x05813483; IW 0x05013903; IW 0x04813983; IW 0x04013a03; IW 0x03813a83; IW 0x03013b03;
   IW 0x07010113; IW 0x00008067; IW 0x00800713; IW 0x000a0593; IW 0x00e98733; IW 0x00073783; IW 0x40ab0b33;
   IW 0x0784a503; IW 0x40c9093b; IW 0x40d787b3; IW 0x00f73023; IW 0x04200893; IW 0x00090613; IW 0x00000073;
   IJ 1 s___syscall_ret; IW 0x000a0993; IW 0xf7650ce3; IW 0x02054c63; IW 0x0089b583; IW 0x00a5b633; IW 0x00461a13;
   IW 0x01498a33; IW 0x000a3703; IW 0x40c006b3; IW 0x00b6f6b3; IW 0x40d506b3; IW 0x00d70733; IW 0x00ea3023;
   IW 0xf8a5fce3; IW 0x01800713; IW 0xf95ff06f; IW 0x00000513; IW 0x0004a583; IW 0x0009091b; IW 0x00200613;
   IW 0x0205e593; IW 0x00b4a023; IW 0x0204b023; IW 0x0204b423; IW 0x0204bc23; IW 0xf2c90ae3; IW 0x0089b503;
   IW 0x40a40533; IW 0xf29ff06f; IJ 1 s___stack_chk_fail_local].
Local Arguments __stdio_write_items : simpl never.

Local Open Scope Z_scope.
Local Notation mem := (word -> option byte).

(* Lengths of byte lists and of the buffers of a writev. *)
Lemma zlength_to_bytes : forall l, zlength (to_bytes l) = zlength l.
Proof. intros l. unfold zlength, to_bytes. rewrite length_map. reflexivity. Qed.
Lemma length_to_bytes : forall l, length (to_bytes l) = length l.
Proof. intros l. unfold to_bytes. apply length_map. Qed.
Lemma zlength_skipn : forall {A} n (l : list A), zlength (skipn n l) = zlength l - Z.of_nat (Nat.min n (length l)).
Proof. intros A n l. unfold zlength. rewrite length_skipn. lia. Qed.
Lemma to_bytes_skipn : forall n l, to_bytes (skipn n l) = skipn n (to_bytes l).
Proof. intros n l. unfold to_bytes. rewrite skipn_map. reflexivity. Qed.
Lemma iov_total_1 : forall b, iov_total [b] = zlength b.
Proof. intros b. unfold iov_total, zlength. cbn. rewrite app_nil_r. reflexivity. Qed.
Lemma iov_total_2 : forall a b, iov_total [a; b] = zlength a + zlength b.
Proof. intros a b. unfold iov_total, zlength. cbn. rewrite app_nil_r, length_app. lia. Qed.

(* The callee __syscall_ret's success path, entered at [za_sret] (zshared/SysPShared.v, sysret_ok_spec, at allF). *)
Definition sw_sro_stmt (segs : list Segment) (za_sret : Z) : Prop :=
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  (bv_unsigned a0 < 18446744073709547521)%Z ->
  evtF segs allF (fun ms' => exists a1', ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
    s6
                                                    s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m (seg_rom
                                                      segs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 za_sret) fc None m (seg_rom segs)).

Section SW.
Context {St : Type}.
Variable segs : list Segment.
Variables za g___stack_chk_guard s___syscall_ret s___stack_chk_fail_local : Z.
Hypothesis ZCA :
  code_at segs za (fill za (__stdio_write_items g___stack_chk_guard s___syscall_ret s___stack_chk_fail_local)).
Hypothesis ZOK :
  items_okb za 0 (__stdio_write_items g___stack_chk_guard s___syscall_ret s___stack_chk_fail_local) = true.
Hypothesis ZB_sro : sw_sro_stmt segs s___syscall_ret.
Local Ltac zstep ::= try ret_norm; pcnorm; sstep8c ZCA ZOK.
Local Ltac StepF.step ::= try ret_norm; pcnorm; sstep8_1 ZCA ZOK.
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Ltac step_ecall ::= try ret_norm; pcnorm; let HF := fresh "ZHF" in sfetchq ZCA ZOK HF;
  eapply (evtF_ecall _ _ _ _ _ _ _ _ _ _ _ HF); [vm_compute; reflexivity | clear HF; simp_regs].
Local Ltac sw_use := let ZU := fresh "ZU" in pose proof (ZCA, ZOK, ZB_sro) as ZU; clear ZU.
(* After a writev: the response's a0, the pc past the ecall at [za + k]. *)
Local Ltac sw_nret k k4 :=
  cbv beta delta [efferr_ci eff0_ci efferr eff0];
  rewrite SysStep.nret_MSsvc, ?SysStep.mkR_set_a0; simp_regs; rewrite SysStep.apply_mem_none, lit_add_lit;
  replace (za + k + 4) with (za + k4) by lia; apply (evtF_evt segs allF).
(* The call of __syscall_ret: its success path (a0 is the writev's count). *)
Local Ltac sw_sret :=
  zstep; eapply evtF_cut;
  [ eapply ZB_sro; rewrite unsigned_lit by lia; lia
  | let ms' := fresh "ms'" in let a1' := fresh "a1'" in intros ms' (a1' & ->) ].

Section Body.
  Variables (ra sp gp tp s0i s1i s2i s3i s4i s5i s6i s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32).
  Variables (m : mem) (st : St) (Fp : Z) (flags : word) (cl wend B bufsize wfn sk fd : Z) (mode lbf : word)
            (tail : list byte) (buf s : list Z) (S lo gd : Z) (canary : word).
  Variable Q : unit -> St -> machine_state -> Prop.
  Local Notation q := (bv_unsigned sp + -112).
  Hypothesis FD : fd = 1 \/ fd = 2.
  Hypothesis LO : lo <= bv_unsigned sp - 112.
  Hypothesis G0 : 0 <= g___stack_chk_guard. Hypothesis GLO : g___stack_chk_guard + 8 <= lo.
  Hypothesis GD0 : 0 <= gd. Hypothesis GDLO : gd + 8 <= lo.
  Hypothesis Fp0 : 0 <= Fp. Hypothesis FPLO : Fp + 232 <= lo.
  Hypothesis FSEP1 : Fp + 232 <= g___stack_chk_guard \/ g___stack_chk_guard + 8 <= Fp.
  Hypothesis FSEP2 : Fp + 232 <= gd \/ gd + 8 <= Fp.
  Hypothesis B0 : 0 <= B. Hypothesis BS0 : 0 <= bufsize. Hypothesis BUFLE : zlength buf <= bufsize.
  Hypothesis BShi : B + bufsize < 2^64.
  Hypothesis S0 : 0 <= S < 2^64. Hypothesis Shi : S + zlength s <= 2^64.
  Hypothesis SP47 : bv_unsigned sp < 2^47. Hypothesis B47 : B + bufsize <= 2^47. Hypothesis S47 : S + zlength s <= 2^47.
  Hypothesis SEPS : s = [] \/ ((S + zlength s <= lo \/ bv_unsigned sp <= S) /\
    (S + zlength s <= Fp + 32 \/ Fp + 64 <= S)).
  Hypothesis SEPB : buf = [] \/ ((B + zlength buf <= lo \/ bv_unsigned sp <= B) /\
    (B + zlength buf <= Fp + 32 \/ Fp + 64 <= B)).
  Hypothesis FC0 : rw_cells segs m Fp (sow_file flags cl wend (B + zlength buf) B wfn sk B bufsize fd mode lbf tail).
  Hypothesis ST0 : stk segs m lo (bv_unsigned sp).
  Hypothesis GOT0 : rw_cells segs m g___stack_chk_guard [C8 (Z_to_bv 64 gd)].
  Hypothesis GRD0 : rw_cells segs m gd [C8 canary].
  Hypothesis MI0 : mem_inv segs m.
  Hypothesis BUFB : bytes_at segs m B (to_bytes buf).
  Hypothesis SRC : bytes_at segs m S (to_bytes s).
  (* The continuation: the post's facts at the return. *)
  Hypothesis KQ : forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    munch [(bv_unsigned sp - 112, bv_unsigned sp); (Fp + 32, Fp + 64)] m m' -> wmono segs m m' -> mem_inv segs m' ->
    stk segs m' lo (bv_unsigned sp) ->
    rw_cells segs m' Fp (sow_file flags cl (B + bufsize) B B wfn sk B bufsize fd mode lbf tail) ->
    rw_cells segs m' g___stack_chk_guard [C8 (Z_to_bv 64 gd)] -> rw_cells segs m' gd [C8 canary] ->
    Q tt st (MS (mkR ra sp gp tp t0 t1 t2 s0i s1i (Z_to_bv 64 (zlength s)) a1 a2 a3 a4 a5 a6 a7 s2i s3i s4i s5i s6i s7
                     s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom segs)).

  Definition sw_frame (j0 : list byte) (w1 w2 w3 w4 : word) : list cell :=
    [CB 8 j0; C8 w1; C8 w2; C8 w3; C8 w4; C8 canary; C8 s6i; C8 s5i; C8 s4i; C8 s3i; C8 s2i; C8 s1i; C8 s0i; C8 ra].

  Definition sw_data_ok (p : Z) (l : list Z) : Prop :=
    bytes_at segs m p (to_bytes l)
    /\ p + zlength l <= 2^47
    /\ (l = [] \/ ((p + zlength l <= lo \/ bv_unsigned sp <= p) /\ (p + zlength l <= Fp + 32 \/ Fp + 64 <= p))).

  Lemma sw_data_ok_task : forall p l, sw_data_ok p l -> p + Z.of_nat (length (to_bytes l)) <= 0x800000000000.
  Proof using segs sp m Fp lo. intros p l (_ & H & _). rewrite length_to_bytes.
    unfold zlength in H. exact H. Qed.

  Definition sw_iov_rel (iov : list (list Z)) (iovp iovcnt : Z) (w1 w2 w3 w4 : word) : Prop :=
    match iov with
    | [b] => iovp = q + 24 /\ iovcnt = 1 /\ w4 = Z_to_bv 64 (zlength b) /\ sw_data_ok (bv_unsigned w3) b
    | [a; b] => iovp = q + 8 /\ iovcnt = 2 /\ w2 = Z_to_bv 64 (zlength a) /\ w4 = Z_to_bv 64 (zlength b)
             /\ sw_data_ok (bv_unsigned w1) a /\ sw_data_ok (bv_unsigned w3) b
    | _ => False
    end.

  (* The Proof using lines of sw_data_ok_now, sw_data_ok_skipn, sw_data_ok_skipn_w, sw_ok and sw_body fix which section
     variables each closed statement takes; without them that depends on the facts that lia picks. *)
  Lemma sw_data_ok_now : forall m1 p l,
    sw_data_ok p l -> munch [(bv_unsigned sp - 112, bv_unsigned sp); (Fp + 32, Fp + 64)] m m1 ->
    bytes_at segs m1 p (to_bytes l).
  Proof using FPLO GDLO GLO LO S0 buf s.
    intros m1 p l (BA & _ & SEP) MU. pose proof (bytes_at_bound _ _ _ _ BA) as BB. rewrite length_to_bytes in BB.
    destruct SEP as [-> | [S1 S2]].
    - apply bytes_at_nil. cbn in BB. lia.
    - apply (bytes_at_transport _ _ _ m1 _ _ BA MU). cbn [disjoint_from]. rewrite length_to_bytes.
      unfold zlength in *. lia.
  Qed.

  Lemma sw_data_ok_skipn : forall p l k, sw_data_ok p l -> 0 <= k <= zlength l ->
    sw_data_ok (p + k) (skipn (Z.to_nat k) l).
  Proof using FPLO GDLO GLO LO S0 buf s.
    intros p l k (BA & T47 & SEP) Hk. pose proof (bytes_at_bound _ _ _ _ BA) as BB. rewrite length_to_bytes in BB.
    split; [|split; [rewrite zlength_skipn; unfold zlength in *; lia|]].
    - rewrite to_bytes_skipn. replace (p + k) with (p + Z.of_nat (Z.to_nat k)) by lia.
      rewrite <- (firstn_skipn (Z.to_nat k) (to_bytes l)) in BA. apply bytes_at_app in BA as [_ BA].
      rewrite length_firstn, length_to_bytes in BA.
      replace (Nat.min (Z.to_nat k) (length l)) with (Z.to_nat k) in BA by (unfold zlength in Hk; lia).
      exact BA.
    - destruct (Z.eq_dec k (zlength l)) as [->|NE].
      + left. apply skipn_all2. unfold zlength. lia.
      + destruct SEP as [-> | [S1 S2]]. { exfalso. unfold zlength in *. cbn in *. lia. }
        right. rewrite zlength_skipn. unfold zlength in *. split; lia.
  Qed.

  Lemma sw_data_ok_skipn_w : forall p l k, sw_data_ok p l -> 0 <= k <= zlength l ->
    sw_data_ok (bv_unsigned (Z_to_bv 64 (p + k))) (skipn (Z.to_nat k) l).
  Proof using FPLO GDLO GLO LO S0 buf s.
    intros p l k D Hk. pose proof (bytes_at_bound _ _ _ _ (proj1 D)) as BB. rewrite length_to_bytes in BB.
    change (Z.of_nat (length l)) with (zlength l) in BB. pose proof (proj1 (proj2 D)) as T47.
    rewrite unsigned_lit by lia. apply sw_data_ok_skipn; assumption.
  Qed.

  Lemma sw_frame_iov2 : forall m1 j0 w1 w2 w3 w4, rw_cells segs m1 q (sw_frame j0 w1 w2 w3 w4) ->
    bytes_at segs m1 (bv_unsigned sp + -104) (iovec_bytes [(w1, w2); (w3, w4)]).
  Proof using segs ra sp s0i s1i s2i s3i s4i s5i s6i canary.
    intros m1 j0 w1 w2 w3 w4 FR.
    change (sw_frame j0 w1 w2 w3 w4) with ([CB 8 j0] ++ [C8 w1; C8 w2; C8 w3; C8 w4]
      ++ [C8 canary; C8 s6i; C8 s5i; C8 s4i; C8 s3i; C8 s2i; C8 s1i; C8 s0i; C8 ra]) in FR.
    apply rw_cells_app in FR as [_ FR]. apply rw_cells_app in FR as [FR _].
    cbn [cells_size csize Nat.add] in FR. replace (q + Z.of_nat 8) with (bv_unsigned sp + -104) in FR by lia.
    eapply bytes_at_ext; [exact (SysStep.rw_cells_bytes_at _ _ _ _ FR)|].
    cbn [cells_bytes cbytes iovec_bytes flat_map fst snd].
    rewrite !app_nil_r, <- ?app_assoc. reflexivity.
  Qed.
  Lemma sw_frame_iov1 : forall m1 j0 w1 w2 w3 w4, rw_cells segs m1 q (sw_frame j0 w1 w2 w3 w4) ->
    bytes_at segs m1 (bv_unsigned sp + -88) (iovec_bytes [(w3, w4)]).
  Proof using segs ra sp s0i s1i s2i s3i s4i s5i s6i canary.
    intros m1 j0 w1 w2 w3 w4 FR.
    change (sw_frame j0 w1 w2 w3 w4) with ([CB 8 j0; C8 w1; C8 w2] ++ [C8 w3; C8 w4]
      ++ [C8 canary; C8 s6i; C8 s5i; C8 s4i; C8 s3i; C8 s2i; C8 s1i; C8 s0i; C8 ra]) in FR.
    apply rw_cells_app in FR as [_ FR]. apply rw_cells_app in FR as [FR _].
    cbn [cells_size csize Nat.add] in FR. replace (q + Z.of_nat 24) with (bv_unsigned sp + -88) in FR by lia.
    eapply bytes_at_ext; [exact (SysStep.rw_cells_bytes_at _ _ _ _ FR)|].
    cbn [cells_bytes cbytes iovec_bytes flat_map fst snd].
    rewrite !app_nil_r, <- ?app_assoc. reflexivity.
  Qed.

  (** The full write: the FILE's buffer emptied, the canary checked, the return with the count of [s]. *)
  Lemma sw_ok : forall (m1 : mem) (j0 : list byte) (w1 w2 w3 w4 : word)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x28 x29 x30 x31 : word),
    rw_cells segs m1 q (sw_frame j0 w1 w2 w3 w4) ->
    rw_cells segs m1 Fp (sow_file flags cl wend (B + zlength buf) B wfn sk B bufsize fd mode lbf tail) ->
    rw_cells segs m1 g___stack_chk_guard [C8 (Z_to_bv 64 gd)] -> rw_cells segs m1 gd [C8 canary] ->
    mem_inv segs m1 ->
    munch [(bv_unsigned sp - 112, bv_unsigned sp); (Fp + 32, Fp + 64)] m m1 -> wmono segs m m1 ->
    stk segs m1 lo q ->
    evtF segs allF (Q tt st)
        (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -112)) gp tp x5 x6 x7 (Z_to_bv 64 (zlength s)) (Z_to_bv 64 Fp)
                 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 gd) x22 s7 s8 s9 s10 s11 x28 x29 x30 x31)
            F (Z_to_bv 64 (za + 148)) fc None m1 (seg_rom segs)).
  Proof using FPLO FSEP1 FSEP2 KQ LO ZB_sro ZCA ZOK. ltac2:(PinC.pin_clear [@FPLO; @FSEP1; @FSEP2; @KQ; @LO; @ZB_sro;
    @ZCA; @ZOK]).
    sw_use. intros until x31. intros FR FC GOT GUARD MI MU WM ST.
    pose proof (bv_unsigned_in_range 64 sp) as SPHI. unfold bv_modulus in SPHI. cbn in SPHI.
    unfold sw_frame, sow_file in *.
    do 7 zstep.
    do 3 zstep. if_cases K1; zify_cond K1. 1:{ exfalso. apply K1. reflexivity. }
    do 10 zstep.
    release_frame FR ST (bv_unsigned sp).
    apply evtF_done. eapply KQ; eassumption.
  Qed.

  Local Ltac sw_cont IH total iov' FR FC GOT GUARD MI MU WM ST DATA :=
    let rsp := fresh "rsp" in let ans := fresh "ans" in let Hdec := fresh "Hdec" in let ci := fresh "ci" in
    let Hans := fresh "Hans" in let Hcase := fresh "Hcase" in let Keq := fresh "Keq" in
    intros rsp ans Hdec; apply dec_writev_Some in Hdec as (ci & -> & Hans & Hcase);
    replace (iov_total iov') with total in Hcase by (rewrite ?iov_total_1, ?iov_total_2, ?zlength_skipn;
      unfold zlength in *; lia);
    apply implM_from_evt; sw_nret 272 276;
    sw_sret;
    zstep; zstep; (if_cases Keq; zify_cond Keq);
    [ apply evtF_done; replace (ans =? iov_total iov') with true by (symmetry; apply Z.eqb_eq; rewrite ?iov_total_1,
      ?iov_total_2, ?zlength_skipn; unfold zlength in *; lia);
      apply implM_ret; apply (evtF_evt segs allF);
      eapply sw_ok; first [exact FR | exact FC | exact GOT | exact GUARD | exact MI | exact MU | exact WM | exact ST]
    | apply evtF_done; replace (ans =? iov_total iov') with false by (symmetry; apply Z.eqb_neq; rewrite ?iov_total_1,
      ?iov_total_2, ?zlength_skipn; unfold zlength in *; lia);
      replace (Z_to_bv 64 total : word) with (Z_to_bv 64 (iov_total iov') : word)
        by (f_equal; rewrite ?iov_total_1, ?iov_total_2, ?zlength_skipn; unfold zlength in *; lia);
      lazymatch type of FR with rw_cells _ ?mf _ (CB 8 ?j0 :: C8 ?v1 :: C8 ?v2 :: C8 ?v3 :: C8 ?v4 :: _) =>
        eapply (IH iov' _ mf j0 v1 v2 v3 v4) end;
      first [exact FR | exact FC | exact GOT | exact GUARD | exact MI | exact MU | exact WM | exact ST
            | rewrite ?iov_total_1, ?iov_total_2, ?zlength_skipn; unfold zlength in *; lia
            | cbn [sw_iov_rel]; DATA ] ].

  (** The loop at [za + 288]: [c] bytes of [iov] written, the rest to write. *)
  Lemma sw_loop : forall (fuel : nat) (iov : list (list Z)) (c : Z) (m1 : mem) (j0 : list byte) (w1 w2 w3 w4 : word)
      (iovp iovcnt : Z) (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x28 x29 x30 x31 : word),
    sw_iov_rel iov iovp iovcnt w1 w2 w3 w4 ->
    rw_cells segs m1 q (sw_frame j0 w1 w2 w3 w4) ->
    rw_cells segs m1 Fp (sow_file flags cl wend (B + zlength buf) B wfn sk B bufsize fd mode lbf tail) ->
    rw_cells segs m1 g___stack_chk_guard [C8 (Z_to_bv 64 gd)] -> rw_cells segs m1 gd [C8 canary] ->
    mem_inv segs m1 ->
    munch [(bv_unsigned sp - 112, bv_unsigned sp); (Fp + 32, Fp + 64)] m m1 -> wmono segs m m1 ->
    stk segs m1 lo q ->
    0 <= c < iov_total iov -> iov_total iov <= 67108864 ->
    implM segs (stdio_write_loop fuel fd (iov_advance iov c)) st Q
        (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -112)) gp tp x5 x6 x7 (Z_to_bv 64 (zlength s)) (Z_to_bv 64 Fp)
                 (Z_to_bv 64 c) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 iovcnt) (Z_to_bv 64 iovp) x20 (Z_to_bv 64 gd)
                 (Z_to_bv 64 (iov_total iov)) s7 s8 s9 s10 s11 x28 x29 x30 x31)
            F (Z_to_bv 64 (za + 288)) fc None m1 (seg_rom segs)).
  Proof.
    sw_use. induction fuel as [|fuel IH]; intros until x31; intros IR FR FC GOT GUARD MI MU WM ST Hc TOT.
    { cbn [stdio_write_loop]. apply implM_unr. }
    pose proof (bv_unsigned_in_range 64 sp) as SPHI. unfold bv_modulus in SPHI. cbn in SPHI.
    unfold sw_frame, sow_file in *.
    destruct iov as [|a [|b [|? ?]]]; try contradiction.
    -
      rename a into b. destruct IR as (-> & -> & -> & DB).
      pose proof (bytes_at_bound _ _ _ _ (proj1 DB)) as BB. rewrite length_to_bytes in BB.
      change (Z.of_nat (length b)) with (zlength b) in BB.
      rewrite iov_total_1 in *.
      assert (Zb : 0 <= zlength b) by (unfold zlength; lia).
      cbn [stdio_write_loop]. apply implM_sysk. apply (evtF_evt segs allF).
      zstep. if_cases Kneg; zify_cond Kneg. { exfalso. lia. }
      zstep. zstep.
      replace (zlength b <? c) with false by (symmetry; apply Z.ltb_ge; lia). cbn [Z.b2z].
      change (iov_advance [b] c) with [skipn (Z.to_nat c) b].
      do 5 zstep. rewrite Z.land_0_l. zstep. rewrite Z.sub_0_r. zstep. zstep. zstep.
      if_cases Kd; zify_cond Kd. 2:{ exfalso. lia. }
      zstep. zstep. zstep. do 8 zstep.
      replace (sx32 (Z_to_bv 64 fd)) with (Z_to_bv 64 fd : word) by (symmetry; apply sx32_small; lia).
      step_ecall.
      split.
      { at_node_red; split_spine; try reflexivity; try lia;
          try (cbn [map concat length]; rewrite ?app_nil_r, ?length_app, ?length_to_bytes, ?length_skipn;
            unfold zlength in *; lia);
          try (rewrite unsigned_lit by lia; cbn [map length]; lia).
        eexists [(_, _)]. split.
        + rewrite unsigned_lit by lia. eapply sw_frame_iov1. exact FR.
        + constructor; [|constructor]. split; [|split].
          * cbn [snd]. rewrite length_to_bytes, length_skipn. f_equal. unfold zlength in *. lia.
          * cbn [fst]. apply (sw_data_ok_task _ _ (sw_data_ok_skipn_w _ _ c DB ltac:(lia))).
          * cbn [fst]. apply (sw_data_ok_now _ _ _ (sw_data_ok_skipn_w _ _ c DB ltac:(lia)) MU). }
      sw_cont IH (zlength b - c) [skipn (Z.to_nat c) b] FR FC GOT GUARD MI MU WM ST
           ltac:(idtac; split; [lia|]; split; [reflexivity|]; split; [f_equal; rewrite zlength_skipn;
             unfold zlength in *; lia|];
                 apply (sw_data_ok_skipn_w _ _ c DB ltac:(lia))).
    -
      destruct IR as (-> & -> & -> & -> & DA & DB).
      pose proof (bytes_at_bound _ _ _ _ (proj1 DA)) as BA. pose proof (bytes_at_bound _ _ _ _ (proj1 DB)) as BB.
      rewrite length_to_bytes in BA, BB.
      change (Z.of_nat (length a)) with (zlength a) in BA. change (Z.of_nat (length b)) with (zlength b) in BB.
      rewrite iov_total_2 in *.
      assert (Za : 0 <= zlength a) by (unfold zlength; lia). assert (Zb : 0 <= zlength b) by (unfold zlength; lia).
      cbn [stdio_write_loop]. apply implM_sysk. apply (evtF_evt segs allF).
      zstep. if_cases Kneg; zify_cond Kneg. { exfalso. lia. }
      zstep. zstep.
      destruct (Z.ltb_spec0 (zlength a) c) as [DROP|NODROP].
      +
        replace (zlength a <? c) with true by (symmetry; apply Z.ltb_lt; lia). cbn [Z.b2z].
        replace (iov_advance [a; b] c) with [skipn (Z.to_nat (c - zlength a)) b]
          by (cbn [iov_advance]; destruct (Z.ltb_spec0 (zlength a) c); [reflexivity|lia]).
        do 5 zstep.
        replace (Z.land 18446744073709551615 (zlength a)) with (zlength a)
          by (change 18446744073709551615 with (2^64-1); rewrite zb_land_mask_l by lia; rewrite Z.mod_small by lia;
            reflexivity).
        zstep. zstep. zstep. zstep. if_cases Kd; zify_cond Kd. { exfalso. lia. }
        zstep. zstep.
        do 8 zstep.
        replace (sx32 (Z_to_bv 64 fd)) with (Z_to_bv 64 fd : word) by (symmetry; apply sx32_small; lia).
        zstep. zstep. step_ecall.
        split.
        { at_node_red; split_spine; try reflexivity; try lia;
            try (cbn [map concat length]; rewrite ?app_nil_r, ?length_app, ?length_to_bytes, ?length_skipn;
              unfold zlength in *; lia);
            try (rewrite unsigned_lit by lia; cbn [map length]; lia).
          eexists [(_, _)]. split.
          + rewrite unsigned_lit by lia. eapply sw_frame_iov1. exact FR.
          + constructor; [|constructor]. split; [|split].
            * cbn [snd]. rewrite length_to_bytes, length_skipn. f_equal. unfold zlength in *. lia.
            * cbn [fst]. apply (sw_data_ok_task _ _ (sw_data_ok_skipn_w _ _ (c - zlength a) DB ltac:(lia))).
            * cbn [fst]. apply (sw_data_ok_now _ _ _ (sw_data_ok_skipn_w _ _ (c - zlength a) DB ltac:(lia)) MU). }
        sw_cont IH (zlength a + zlength b - c) [skipn (Z.to_nat (c - zlength a)) b] FR FC GOT GUARD MI MU WM ST
             ltac:(idtac; split; [lia|]; split; [reflexivity|]; split; [f_equal; rewrite zlength_skipn;
               unfold zlength in *; lia|];
                   apply (sw_data_ok_skipn_w _ _ (c - zlength a) DB ltac:(lia))).
      +
        replace (zlength a <? c) with false by (symmetry; apply Z.ltb_ge; lia). cbn [Z.b2z].
        replace (iov_advance [a; b] c) with [skipn (Z.to_nat c) a; b]
          by (cbn [iov_advance]; destruct (Z.ltb_spec0 (zlength a) c); [lia|reflexivity]).
        do 5 zstep. rewrite Z.land_0_l. zstep. rewrite Z.sub_0_r. zstep. zstep. zstep.
        if_cases Kd; zify_cond Kd. 2:{ exfalso. lia. }
        zstep. zstep. zstep. do 8 zstep.
        replace (sx32 (Z_to_bv 64 fd)) with (Z_to_bv 64 fd : word) by (symmetry; apply sx32_small; lia).
        step_ecall.
        split.
        { at_node_red; split_spine; try reflexivity; try lia;
            try (cbn [map concat length]; rewrite ?app_nil_r, ?length_app, ?length_to_bytes, ?length_skipn;
              unfold zlength in *; lia);
            try (rewrite unsigned_lit by lia; cbn [map length]; lia).
          eexists [(_, _); (_, _)]. split.
          + rewrite unsigned_lit by lia. eapply sw_frame_iov2. exact FR.
          + constructor; [|constructor; [|constructor]]; (split; [|split]).
            * cbn [snd]. rewrite length_to_bytes, length_skipn. f_equal. unfold zlength in *. lia.
            * cbn [fst]. apply (sw_data_ok_task _ _ (sw_data_ok_skipn_w _ _ c DA ltac:(lia))).
            * cbn [fst]. apply (sw_data_ok_now _ _ _ (sw_data_ok_skipn_w _ _ c DA ltac:(lia)) MU).
            * cbn [snd]. rewrite length_to_bytes. reflexivity.
            * cbn [fst]. apply (sw_data_ok_task _ _ DB).
            * cbn [fst]. apply (sw_data_ok_now _ _ _ DB MU). }
        sw_cont IH (zlength a + zlength b - c) [skipn (Z.to_nat c) a; b] FR FC GOT GUARD MI MU WM ST
             ltac:(idtac; split; [lia|]; split; [reflexivity|]; split; [f_equal; rewrite zlength_skipn;
               unfold zlength in *; lia|];
                   split; [reflexivity|]; split; [apply (sw_data_ok_skipn_w _ _ c DA ltac:(lia)) | exact DB]).
  Qed.

  Local Ltac sw_cont0 total iov0 iovp iovcnt FR FC GOT GUARD MI MU WM ST DATA :=
    let rsp := fresh "rsp" in let ans := fresh "ans" in let Hdec := fresh "Hdec" in let ci := fresh "ci" in
    let Hans := fresh "Hans" in let Hcase := fresh "Hcase" in let Keq := fresh "Keq" in
    intros rsp ans Hdec; apply dec_writev_Some in Hdec as (ci & -> & Hans & Hcase);
    replace (iov_total iov0) with total in Hcase by (rewrite ?iov_total_1, ?iov_total_2; unfold zlength in *; lia);
    apply implM_from_evt; sw_nret 136 140;
    sw_sret;
    zstep; (if_cases Keq; zify_cond Keq);
    [ apply evtF_done; replace (ans =? iov_total iov0) with false by (symmetry; apply Z.eqb_neq; rewrite ?iov_total_1,
      ?iov_total_2; unfold zlength in *; lia);
      let L := fresh "L" in
      lazymatch type of FR with rw_cells _ ?mf _ (CB 8 ?j0 :: C8 ?v1 :: C8 ?v2 :: C8 ?v3 :: C8 ?v4 :: _) =>
        pose proof (fun fuel x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x28 x29 x30 x31 =>
                      sw_loop fuel iov0 ans mf j0 v1 v2 v3 v4 iovp iovcnt x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20
                        x28 x29 x30 x31) as L end;
      cbv beta in L; rewrite ?iov_total_1, ?iov_total_2 in L;
      eapply L; clear L;
      first [exact FR | exact FC | exact GOT | exact GUARD | exact MI | exact MU | exact WM | exact ST
            | unfold zlength in *; lia
            | cbn [sw_iov_rel]; DATA ]
    | apply evtF_done; replace (ans =? iov_total iov0) with true by (symmetry; apply Z.eqb_eq; rewrite ?iov_total_1,
      ?iov_total_2; unfold zlength in *; lia);
      apply implM_ret; apply (evtF_evt segs allF);
      eapply sw_ok; first [exact FR | exact FC | exact GOT | exact GUARD | exact MI | exact MU | exact WM | exact ST] ].

  (** __stdio_write from its entry [za]. *)
  Lemma sw_body : forall (x5 x6 x7 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    implM segs (stdio_write (St:=St) fd buf s) st Q
          (MS (mkR ra sp gp tp x5 x6 x7 s0i s1i (Z_to_bv 64 Fp) (Z_to_bv 64 S) (Z_to_bv 64
            (zlength s)) x13 x14 x15 x16 x17
                   s2i s3i s4i s5i s6i s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F (Z_to_bv 64 za) fc None m (seg_rom segs)).
  Proof using B0 B47 BS0 BUFB BUFLE FC0 FD FPLO FSEP1 FSEP2 Fp0 G0 GD0 GDLO GLO GOT0 GRD0 KQ LO MI0 S0 S47 SEPB SEPS
    SP47 SRC ST0 ZB_sro ZCA ZOK.
    sw_use. intros.
    pose proof (bv_unsigned_in_range 64 sp) as SPHI. unfold bv_modulus in SPHI. cbn in SPHI.
    pose proof GOT0 as GOT. pose proof GRD0 as GUARD. pose proof FC0 as FC. pose proof ST0 as ST. pose proof MI0 as MI.
    unfold sow_file in *.
    pose proof (bytes_at_bound _ _ _ _ BUFB) as BB. pose proof (bytes_at_bound _ _ _ _ SRC) as BS.
    rewrite length_to_bytes in BB, BS. change (Z.of_nat (length buf)) with (zlength buf) in BB. change (Z.of_nat
      (length s)) with (zlength s) in BS.
    assert (Zb : 0 <= zlength buf) by (unfold zlength; lia). assert (Zs : 0 <= zlength s) by (unfold zlength; lia).
    assert (DBUF : sw_data_ok B buf) by (split; [exact BUFB | split; [lia | exact SEPB]]).
    assert (DS : sw_data_ok S s) by (split; [exact SRC | split; [lia | exact SEPS]]).
    pose proof (munch_refl [(bv_unsigned sp - 112, bv_unsigned sp); (Fp + 32, Fp + 64)] m) as MU.
    pose proof (wmono_refl segs m) as WM.
    unfold stdio_write, WRITE_MAX.
    destruct (Z.ltb_spec0 67108864 (zlength buf + zlength s)) as [BIG|LENS]. { apply implM_unr. }
    apply Z.nlt_ge in LENS.
    cbn [stdio_write_loop]. apply implM_sysk. apply (evtF_evt segs allF).
    rewrite <- (Z.add_0_r za).
    zstep. carve_frame 112%nat ST.
    do 12 zstep. do 12 zstep.
    replace (B + zlength buf - B) with (zlength buf) in * by lia.
    lazymatch type of FR with rw_cells _ _ _ (CB 8 ?j :: _) => set (j0 := j) in FR end.
    destruct buf as [|b0 buf'] eqn:Ebuf; rewrite <- ?Ebuf in *.
    -
      replace (zlength buf) with 0 in FR |- * by (rewrite Ebuf; reflexivity).
      rewrite !Z.add_0_r, !Z.add_0_l. rewrite Z.lxor_nilpotent. change (Z.b2z (0 <? 0)) with 0.
      zstep. if_cases Kb; zify_cond Kb. 2:{ exfalso. lia. }
      zstep. zstep.
      replace (sx32 (Z_to_bv 64 fd)) with (Z_to_bv 64 fd : word) by (symmetry; apply sx32_small; lia).
      zstep. change (0 + 1) with 1. zstep. zstep. zstep. step_ecall.
      split.
      { at_node_red; split_spine; try reflexivity; try lia;
          try (cbn [map concat length]; rewrite ?app_nil_r, ?length_app, ?length_to_bytes; unfold zlength in *; lia);
          try (rewrite unsigned_lit by lia; cbn [map length]; lia).
        eexists [(_, _)]. split.
        + rewrite unsigned_lit by lia. eapply sw_frame_iov1. exact FR.
        + constructor; [|constructor]. split; [|split].
          * cbn [snd]. rewrite length_to_bytes. reflexivity.
          * cbn [fst]. rewrite unsigned_lit by lia. apply (sw_data_ok_task _ _ DS).
          * cbn [fst]. rewrite unsigned_lit by lia. apply (sw_data_ok_now _ _ _ DS MU). }
      sw_cont0 (zlength s) [s] (bv_unsigned sp + -88) 1 FR FC GOT GUARD MI MU WM ST
            ltac:(idtac; split; [lia|]; split; [reflexivity|]; split; [reflexivity|]; rewrite unsigned_lit by lia;
              exact DS).
    -
      assert (NB1 : 1 <= zlength buf) by (rewrite Ebuf; unfold zlength; cbn [length]; lia).
      replace (match buf with [] => [s] | _ :: _ => [buf; s] end) with [buf; s] by (rewrite Ebuf; reflexivity).
      assert (XNZ : Z.lxor (B + zlength buf) B <> 0).
      { intros E. rewrite <- (Z.add_0_r B) in E at 2. apply Z.lxor_eq in E. lia. }
      pose proof (Z_lxor_range (B + zlength buf) B ltac:(lia) ltac:(lia)) as XR.
      replace (0 <? Z.lxor (B + zlength buf) B) with true by (symmetry; apply Z.ltb_lt; lia). cbn [Z.b2z].
      zstep. if_cases Kb; zify_cond Kb. 1:{ exfalso. lia. }
      zstep. zstep. zstep.
      replace (sx32 (Z_to_bv 64 fd)) with (Z_to_bv 64 fd : word) by (symmetry; apply sx32_small; lia).
      zstep. change (1 + 1) with 2. zstep. zstep. zstep. step_ecall.
      split.
      { at_node_red; split_spine; try reflexivity; try lia;
          try (cbn [map concat length]; rewrite ?app_nil_r, ?length_app, ?length_to_bytes; unfold zlength in *; lia);
          try (rewrite unsigned_lit by lia; cbn [map length]; lia).
        eexists [(_, _); (_, _)]. split.
        + rewrite unsigned_lit by lia. eapply sw_frame_iov2. exact FR.
        + constructor; [|constructor; [|constructor]]; (split; [|split]).
          * cbn [snd]. rewrite length_to_bytes. reflexivity.
          * cbn [fst]. rewrite unsigned_lit by lia. apply (sw_data_ok_task _ _ DBUF).
          * cbn [fst]. rewrite unsigned_lit by lia. apply (sw_data_ok_now _ _ _ DBUF MU).
          * cbn [snd]. rewrite length_to_bytes. reflexivity.
          * cbn [fst]. rewrite unsigned_lit by lia. apply (sw_data_ok_task _ _ DS).
          * cbn [fst]. rewrite unsigned_lit by lia. apply (sw_data_ok_now _ _ _ DS MU). }
      sw_cont0 (zlength buf + zlength s) [buf; s] (bv_unsigned sp + -104) 2 FR FC GOT GUARD MI MU WM ST
            ltac:(idtac; split; [lia|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|];
                  rewrite !unsigned_lit by lia; split; [exact DBUF | exact DS]).
  Qed.
End Body.
End SW.
End StdioWriteW.
