(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_small R_m2s I_consts I_qck RT_iface D_defs D_kit D_clx I_lift N_cmpw N_cmp Zh_needs.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_N_cmpl () := "C4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface3rtsK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface3ARTC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9rng_classI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface7rt_liveC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface7fs_sizeK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface6rt_sp0I47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface=af_live_rangeK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface?af_frames_rangeI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface<af_sp0_rangeK46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega7EnvRing5PExpr04C56Stdlib6ZArith6BinInt1Z2ltK47Corelib4Init9Datatypes4prod01C46Stdlib5Lists4List2InI47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9rt_framesK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08K47Corelib7Numbers7BinNums1Z01I47Corelib7Numbers7BinNums1Z00I47Corelib4Init9Datatypes3nat00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9STACK_WINC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface8SEGTOP_AC46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op203K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface:USTACK_TOPI46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9fdfs_onlyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS:mat_stableC45stdpp9bitvector;definitions7Z_to_bvC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3powC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem8bytes_atC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface;checked_srcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface7call_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface4ASTAC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS3cpsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface:af_sp0_winC45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MStateCZ_to_bv_bv_unsignedC47Corelib4Init5Logic6eq_symC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6N_cmpw:icells_cmpC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5R_m2s9m2s_cellsC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegK46Stdlib9micromega7EnvRing5PExpr07C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6I_lift9chk_ok_ofC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5I_qck6chk_okC47Corelib4Init5Logic5proj2c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6N_cmpl=rng_class_posC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5I_qck8qc_wordsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5I_qck6rng_okC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8I_consts=region_in_memC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib9LiaTuning9zify_doneK46Stdlib9micromega5Tauto8GFormula06K47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5N_cmp:ibcmp_likeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6N_cmpw;memcmp_likeI47Corelib4Init5Peano2le00C46Stdlib9micromega;ZifyClasses;rew_iff_revC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6N_cmpw8mcl_postC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec3evtC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6I_lift9asta_evt'C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs;ASTA_unpackC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3mkRC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState6ret_pcC47Corelib4Init5Logic3iffC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface6ret_stC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface8rt_afterC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9in_rangesC47Corelib4Init5Logic7f_equalK47Corelib4Init5Logic2or02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface7aclientC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6I_lift:icpt_afterC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState2MSK47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs;ASTA_conseqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5RzCPS<cps_realizesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8Zh_needs>bcmp_icontractC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface8entry_stC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9icpt_postI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit2AS8ShapeAlg8realizes00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3stkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow3accC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses7rew_iffC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface:rt_pres_exC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8Zh_needs6e_bcmpI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface8RT_STACKC56Stdlib6ZArith4Znat5Nat2Z6inj_leI4ELinuxProcessSemantics?LinuxProcessSem5State5Model00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs4TP_AI4ELinuxProcessSemantics?LinuxProcessSem3Run6config00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit2AS8ShapeAlg4TSetI47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01K46Stdlib9micromega=RingMicromega3Op201C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5R_m2s>kHighShadowEndI47Corelib4Init5Logic5False00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section Lift.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis RIP : rip_stmt.
Hypothesis AF_SHW : forall Σ m p n, ART RT Σ m -> 0 < n -> rng_class RT Σ p n -> qc_words m p n /\ region_in_mem p n.
Hypothesis AF_CMP : forall Σ m, ART RT Σ m -> icells_cmp m /\ m2s_cells m.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, kHighShadowEnd in *; lia.

Lemma rng_class_pos : forall Σ m s n, ART RT Σ m -> 0 < n -> rng_class RT Σ s n -> 0 < s.
Proof using AF.

  intros Σ m s n HA Hn HR.
  pose proof (af_sp0_range RT AF Σ m HA) as SP0.
  destruct HR as [(p & k & IN & H1 & H2) | [(f & k & IN & H1 & H2) | [(H1 & H2) | (H1 & H2)]]].
  - pose proof (af_live_range RT AF Σ m p k HA IN) as (P & _). lia.
  - pose proof (af_frames_range RT AF Σ m f k HA IN) as (P & _). lia.
  - unfold SEGTOP_A, STACK_WIN, USTACK_TOP in *. lia.
  - lia.
Qed.

Theorem bcmp_zh_ok : bcmp_icontract RT.
Proof using AF RIP AF_SHW AF_CMP.


intros __ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p1 p2 l1 l2 lo FDO MST H.
refine (@eq_ind_r (@stdpp.bitvector.definitions.bv (@Npos 64%positive)) (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) p1) (fun (a00 : (@stdpp.bitvector.definitions.bv (@Npos 64%positive))) => (forall (_ : (a1 = (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) p2))), (forall (_ : (a2 = (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) (@Z.of_nat (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1))))), (forall (_ : (tp = (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) (@D_defs.TP_A)))), (forall (_ : ((@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l2) = (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1))), (forall (_ : ((0%Z < (@Z.of_nat (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1)))%Z /\ ((@Z.of_nat (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1)) < (@Z.pow 2%Z 26%Z))%Z)), (forall (_ : (@Mem.bytes_at (@ImageA.bsegs) m p1 l1)), (forall (_ : (@Mem.bytes_at (@ImageA.bsegs) m p2 l2)), (forall (_ : (@RT_iface.checked_src RT __ m sp lo p1 (@Z.of_nat (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1)))), (forall (_ : (@RT_iface.checked_src RT __ m sp lo p2 (@Z.of_nat (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1)))), (forall (_ : (@RT_iface.ART RT __ m)), (forall (_ : (@Mem.mem_inv (@ImageA.bsegs) m)), (forall (_ : (@RT_iface.call_ok RT __ m sp lo)), (@RzCPS.cps (@ImageA.bsegs) (@RT_iface.ASTA RT __ PMc (@eq LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.machine_state (@RT_iface.entry_st ra sp gp tp t0 t1 t2 s0 s1 a00 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc (@Zh_needs.e_bcmp) m))) (fun (c : LinuxProcessSemantics.LinuxProcessSem.Run.config) => (@ex (@stdpp.bitvector.definitions.bv (@Npos 64%positive)) (fun (v : (@stdpp.bitvector.definitions.bv (@Npos 64%positive))) => (@RT_iface.icpt_post RT __ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v lo 0%Z 0%Z m (fun (_ : (forall (_ : (@stdpp.bitvector.definitions.bv (@Npos 64%positive))), (@option (@stdpp.bitvector.definitions.bv (@Npos 8%positive))))) => (@iff (v = (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) 0%Z)) (l1 = l2))) c)))))))))))))))))) _ a0 H); cbv beta.
intros H0.
refine (@eq_ind_r (@stdpp.bitvector.definitions.bv (@Npos 64%positive)) (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) p2) (fun (a10 : (@stdpp.bitvector.definitions.bv (@Npos 64%positive))) => (forall (_ : (a2 = (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) (@Z.of_nat (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1))))), (forall (_ : (tp = (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) (@D_defs.TP_A)))), (forall (_ : ((@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l2) = (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1))), (forall (_ : ((0%Z < (@Z.of_nat (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1)))%Z /\ ((@Z.of_nat (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1)) < (@Z.pow 2%Z 26%Z))%Z)), (forall (_ : (@Mem.bytes_at (@ImageA.bsegs) m p1 l1)), (forall (_ : (@Mem.bytes_at (@ImageA.bsegs) m p2 l2)), (forall (_ : (@RT_iface.checked_src RT __ m sp lo p1 (@Z.of_nat (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1)))), (forall (_ : (@RT_iface.checked_src RT __ m sp lo p2 (@Z.of_nat (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1)))), (forall (_ : (@RT_iface.ART RT __ m)), (forall (_ : (@Mem.mem_inv (@ImageA.bsegs) m)), (forall (_ : (@RT_iface.call_ok RT __ m sp lo)), (@RzCPS.cps (@ImageA.bsegs) (@RT_iface.ASTA RT __ PMc (@eq LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.machine_state (@RT_iface.entry_st ra sp gp tp t0 t1 t2 s0 s1 (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) p1) a10 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc (@Zh_needs.e_bcmp) m))) (fun (c : LinuxProcessSemantics.LinuxProcessSem.Run.config) => (@ex (@stdpp.bitvector.definitions.bv (@Npos 64%positive)) (fun (v : (@stdpp.bitvector.definitions.bv (@Npos 64%positive))) => (@RT_iface.icpt_post RT __ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v lo 0%Z 0%Z m (fun (_ : (forall (_ : (@stdpp.bitvector.definitions.bv (@Npos 64%positive))), (@option (@stdpp.bitvector.definitions.bv (@Npos 8%positive))))) => (@iff (v = (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) 0%Z)) (l1 = l2))) c))))))))))))))))) _ a1 H0); cbv beta.
intros H1.
refine (@eq_ind_r (@stdpp.bitvector.definitions.bv (@Npos 64%positive)) (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) (@Z.of_nat (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1))) (fun (a20 : (@stdpp.bitvector.definitions.bv (@Npos 64%positive))) => (forall (_ : (tp = (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) (@D_defs.TP_A)))), (forall (_ : ((@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l2) = (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1))), (forall (_ : ((0%Z < (@Z.of_nat (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1)))%Z /\ ((@Z.of_nat (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1)) < (@Z.pow 2%Z 26%Z))%Z)), (forall (_ : (@Mem.bytes_at (@ImageA.bsegs) m p1 l1)), (forall (_ : (@Mem.bytes_at (@ImageA.bsegs) m p2 l2)), (forall (_ : (@RT_iface.checked_src RT __ m sp lo p1 (@Z.of_nat (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1)))), (forall (_ : (@RT_iface.checked_src RT __ m sp lo p2 (@Z.of_nat (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1)))), (forall (_ : (@RT_iface.ART RT __ m)), (forall (_ : (@Mem.mem_inv (@ImageA.bsegs) m)), (forall (_ : (@RT_iface.call_ok RT __ m sp lo)), (@RzCPS.cps (@ImageA.bsegs) (@RT_iface.ASTA RT __ PMc (@eq LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.machine_state (@RT_iface.entry_st ra sp gp tp t0 t1 t2 s0 s1 (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) p1) (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) p2) a20 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc (@Zh_needs.e_bcmp) m))) (fun (c : LinuxProcessSemantics.LinuxProcessSem.Run.config) => (@ex (@stdpp.bitvector.definitions.bv (@Npos 64%positive)) (fun (v : (@stdpp.bitvector.definitions.bv (@Npos 64%positive))) => (@RT_iface.icpt_post RT __ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v lo 0%Z 0%Z m (fun (_ : (forall (_ : (@stdpp.bitvector.definitions.bv (@Npos 64%positive))), (@option (@stdpp.bitvector.definitions.bv (@Npos 8%positive))))) => (@iff (v = (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) 0%Z)) (l1 = l2))) c)))))))))))))))) _ a2 H1); cbv beta.
intros _H LEN NB B1 B2 CS1 CS2 ART0 MI0 CALL.

intros T cf Hc Hk.
assert (SP0R : ((((@RT_iface.SEGTOP_A) + (@RT_iface.STACK_WIN))%Z <= (@RT_iface.rt_sp0 RT __))%Z /\ ((@RT_iface.rt_sp0 RT __) <= (@RT_iface.USTACK_TOP))%Z)) by exact (@RT_iface.af_sp0_range RT AF __ m ART0).
assert (SP0W : (140735340871680%Z <= (@RT_iface.rt_sp0 RT __))%Z) by exact (@RT_iface.af_sp0_win RT AF __ m ART0).
destruct CALL as [ST [LOW [LOR [SPT SPA]]]].
set (usp := (@stdpp.bitvector.definitions.bv_unsigned (@Npos 64%positive) sp) : Z) in *.
set (n := (@Z.of_nat (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1)) : Z) in *.
assert (ESP : (sp = (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) usp))).
{
  symmetry.
  exact (@MState.Z_to_bv_bv_unsigned sp).
}
destruct ((AF_CMP __ m ART0)) as [ICM M2S].
destruct CS1 as [CS10 SEP1].
destruct CS2 as [CS20 SEP2].
refine (let CH1 : (@I_qck.chk_ok m p1 n) := ?[g1] in ?[g2]).
[g1]: {
  refine (@I_lift.chk_ok_of RT AF_SHW __ m p1 n ART0 ?[g3] CS10).
  [g3]: { first [ lia | ul | (unfold zlength in *; first [ lia | ul ]) | (unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (unfold zlength in *; unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (match goal with |- ?G => idtac "P5354W-GOAL" G end; repeat (match goal with H : ?T |- _ => idtac "P5354W-HYP" H T; revert H end); fail) ]. }
}
[g2]: {
  refine (let CH2 : (@I_qck.chk_ok m p2 n) := ?[g4] in ?[g5]).
  [g4]: {
    refine (@I_lift.chk_ok_of RT AF_SHW __ m p2 n ART0 ?[g6] CS20).
    [g6]: { first [ lia | ul | (unfold zlength in *; first [ lia | ul ]) | (unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (unfold zlength in *; unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (match goal with |- ?G => idtac "P5354W-GOAL" G end; repeat (match goal with H : ?T |- _ => idtac "P5354W-HYP" H T; revert H end); fail) ]. }
  }
  [g5]: {
    assert (R1 : ((0%Z < p1)%Z /\ ((p1 + n)%Z < (@Z.pow 2%Z 47%Z))%Z)).
    {
      split.
      {
        refine (@rng_class_pos __ m p1 n ART0 ?[g7] ?[g8]).
        [g7]: { first [ lia | ul | (unfold zlength in *; first [ lia | ul ]) | (unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (unfold zlength in *; unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (match goal with |- ?G => idtac "P5354W-GOAL" G end; repeat (match goal with H : ?T |- _ => idtac "P5354W-HYP" H T; revert H end); fail) ]. }
        [g8]: {
          refine (@proj2 (@Shadow.acc (@ImageA.bsegs) m p1 n) (@RT_iface.rng_class RT __ p1 n) ?[g9]).
          [g9]: {
            refine (CS10 ?[g10]).
            [g10]: { first [ lia | ul | (unfold zlength in *; first [ lia | ul ]) | (unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (unfold zlength in *; unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (match goal with |- ?G => idtac "P5354W-GOAL" G end; repeat (match goal with H : ?T |- _ => idtac "P5354W-HYP" H T; revert H end); fail) ]. }
          }
        }
      }
      {
        destruct CH1 as [_H0 H2].
        first [ lia | ul | (unfold zlength in *; first [ lia | ul ]) | (unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (unfold zlength in *; unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (match goal with |- ?G => idtac "P5354W-GOAL" G end; repeat (match goal with H : ?T |- _ => idtac "P5354W-HYP" H T; revert H end); fail) ].
      }
    }
    assert (R2 : ((0%Z < p2)%Z /\ ((p2 + n)%Z < (@Z.pow 2%Z 47%Z))%Z)).
    {
      split.
      {
        refine (@rng_class_pos __ m p2 n ART0 ?[g11] ?[g12]).
        [g11]: { first [ lia | ul | (unfold zlength in *; first [ lia | ul ]) | (unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (unfold zlength in *; unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (match goal with |- ?G => idtac "P5354W-GOAL" G end; repeat (match goal with H : ?T |- _ => idtac "P5354W-HYP" H T; revert H end); fail) ]. }
        [g12]: {
          refine (@proj2 (@Shadow.acc (@ImageA.bsegs) m p2 n) (@RT_iface.rng_class RT __ p2 n) ?[g13]).
          [g13]: {
            refine (CS20 ?[g14]).
            [g14]: { first [ lia | ul | (unfold zlength in *; first [ lia | ul ]) | (unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (unfold zlength in *; unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (match goal with |- ?G => idtac "P5354W-GOAL" G end; repeat (match goal with H : ?T |- _ => idtac "P5354W-HYP" H T; revert H end); fail) ]. }
          }
        }
      }
      {
        destruct CH2 as [_H0 H2].
        first [ lia | ul | (unfold zlength in *; first [ lia | ul ]) | (unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (unfold zlength in *; unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (match goal with |- ?G => idtac "P5354W-GOAL" G end; repeat (match goal with H : ?T |- _ => idtac "P5354W-HYP" H T; revert H end); fail) ].
      }
    }
    refine (let W1 : (@Exec.evt (@ImageA.bsegs) (@N_cmpw.mcl_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc l1 l2 lo m) (@RT_iface.entry_st ra sp gp tp t0 t1 t2 s0 s1 (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) p1) (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) p2) (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc (@Zh_needs.e_bcmp) m)) := ?[g15] in ?[g16]).
    [g15]: {
      
      set (HL := (@N_cmp.ibcmp_like RIP) : (@N_cmpw.memcmp_like 287192%Z 4640%Z)) in *.
      refine (HL ra sp gp tp t0 t1 t2 s0 s1 (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) p1) (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) p2) (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p1 p2 l1 l2 lo (@eq_refl (@stdpp.bitvector.definitions.bv (@Npos 64%positive)) (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) p1)) (@eq_refl (@stdpp.bitvector.definitions.bv (@Npos 64%positive)) (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) p2)) (@eq_refl (@stdpp.bitvector.definitions.bv (@Npos 64%positive)) (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) (@Z.of_nat (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1)))) LEN ?[g17] B1 B2 ?[g18] ?[g19] ?[g20] ?[g21] SEP1 SEP2 CH1 CH2 M2S ICM ST ?[g22] ?[g23] ?[g24] SPA MI0).
      [g17]: {
        change (@Peano.le 1%nat (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1)).
        change (@Peano.le 1%nat (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1)).
        
        assert (heq_usp : (usp = (@stdpp.bitvector.definitions.bv_unsigned (@Npos 64%positive) sp))).
        {
          change ((@stdpp.bitvector.definitions.bv_unsigned (@Npos 64%positive) sp) = (@stdpp.bitvector.definitions.bv_unsigned (@Npos 64%positive) sp)).
          reflexivity.
        }
        assert (heq_n : (n = (@Z.of_nat (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1)))).
        {
          change ((@Z.of_nat (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1)) = (@Z.of_nat (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1))).
          reflexivity.
        }
        refine (@Stdlib.micromega.ZifyClasses.rew_iff_rev (@Peano.le 1%nat (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1)) (1%Z <= (@Z.of_nat (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1)))%Z (@Stdlib.micromega.ZifyClasses.mkrel nat Z Peano.le (@Z.of_nat) (@Z.le) (@Stdlib.ZArith.Znat.Nat2Z.inj_le) 1%nat 1%Z (@eq_refl Z 1%Z) (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1) (@Z.of_nat (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1)) (@eq_refl Z (@Z.of_nat (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1)))) ?[g25]).
        [g25]: { first [ lia | ul | (unfold zlength in *; first [ lia | ul ]) | (unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (unfold zlength in *; unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (match goal with |- ?G => idtac "P5354W-GOAL" G end; repeat (match goal with H : ?T |- _ => idtac "P5354W-HYP" H T; revert H end); fail) ]. }
      }
      [g18]: {
        change (0%Z < p1)%Z.
        change (0%Z < p1)%Z.
        
        first [ lia | ul | (unfold zlength in *; first [ lia | ul ]) | (unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (unfold zlength in *; unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (match goal with |- ?G => idtac "P5354W-GOAL" G end; repeat (match goal with H : ?T |- _ => idtac "P5354W-HYP" H T; revert H end); fail) ].
      }
      [g19]: {
        change ((p1 + (@Z.of_nat (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1)))%Z < (@Z.pow 2%Z 47%Z))%Z.
        change ((p1 + n)%Z < (@Z.pow 2%Z 47%Z))%Z.
        
        first [ lia | ul | (unfold zlength in *; first [ lia | ul ]) | (unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (unfold zlength in *; unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (match goal with |- ?G => idtac "P5354W-GOAL" G end; repeat (match goal with H : ?T |- _ => idtac "P5354W-HYP" H T; revert H end); fail) ].
      }
      [g20]: {
        change (0%Z < p2)%Z.
        change (0%Z < p2)%Z.
        
        first [ lia | ul | (unfold zlength in *; first [ lia | ul ]) | (unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (unfold zlength in *; unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (match goal with |- ?G => idtac "P5354W-GOAL" G end; repeat (match goal with H : ?T |- _ => idtac "P5354W-HYP" H T; revert H end); fail) ].
      }
      [g21]: {
        change ((p2 + (@Z.of_nat (@length (@stdpp.bitvector.definitions.bv (@Npos 8%positive)) l1)))%Z < (@Z.pow 2%Z 47%Z))%Z.
        change ((p2 + n)%Z < (@Z.pow 2%Z 47%Z))%Z.
        
        first [ lia | ul | (unfold zlength in *; first [ lia | ul ]) | (unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (unfold zlength in *; unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (match goal with |- ?G => idtac "P5354W-GOAL" G end; repeat (match goal with H : ?T |- _ => idtac "P5354W-HYP" H T; revert H end); fail) ].
      }
      [g22]: {
        change (lo <= (usp - 4640%Z)%Z)%Z.
        change (lo <= (usp - 4640%Z)%Z)%Z.
        
        first [ lia | ul | (unfold zlength in *; first [ lia | ul ]) | (unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (unfold zlength in *; unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (match goal with |- ?G => idtac "P5354W-GOAL" G end; repeat (match goal with H : ?T |- _ => idtac "P5354W-HYP" H T; revert H end); fail) ].
      }
      [g23]: {
        change (((@R_m2s.kHighShadowEnd) + 8%Z)%Z <= lo)%Z.
        change (((@R_m2s.kHighShadowEnd) + 8%Z)%Z <= lo)%Z.
        
        first [ lia | ul | (unfold zlength in *; first [ lia | ul ]) | (unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (unfold zlength in *; unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (match goal with |- ?G => idtac "P5354W-GOAL" G end; repeat (match goal with H : ?T |- _ => idtac "P5354W-HYP" H T; revert H end); fail) ].
      }
      [g24]: {
        change (usp <= (@Z.pow 2%Z 47%Z))%Z.
        change (usp <= (@Z.pow 2%Z 47%Z))%Z.
        
        first [ lia | ul | (unfold zlength in *; first [ lia | ul ]) | (unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (unfold zlength in *; unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (match goal with |- ?G => idtac "P5354W-GOAL" G end; repeat (match goal with H : ?T |- _ => idtac "P5354W-HYP" H T; revert H end); fail) ].
      }
    }
    [g16]: {
      set (W1' := (fun (ms : LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.machine_state) => (fun (H2 : ((@RT_iface.entry_st ra sp gp tp t0 t1 t2 s0 s1 (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) p1) (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) p2) (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc (@Zh_needs.e_bcmp) m) = ms)) => (@eq_ind LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.machine_state (@RT_iface.entry_st ra sp gp tp t0 t1 t2 s0 s1 (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) p1) (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) p2) (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc (@Zh_needs.e_bcmp) m) (fun (ms0 : LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.machine_state) => (@Exec.evt (@ImageA.bsegs) (@N_cmpw.mcl_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc l1 l2 lo m) ms0)) W1 ms H2))) : (forall (ms : LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.machine_state), (forall (_ : ((@RT_iface.entry_st ra sp gp tp t0 t1 t2 s0 s1 (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) p1) (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) p2) (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc (@Zh_needs.e_bcmp) m) = ms)), (@Exec.evt (@ImageA.bsegs) (@N_cmpw.mcl_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc l1 l2 lo m) ms)))) in *.
      refine (@RzCPS.cps_realizes (@ImageA.bsegs) (@RT_iface.ASTA RT __ PMc (@eq LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.machine_state (@RT_iface.entry_st ra sp gp tp t0 t1 t2 s0 s1 (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) p1) (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) p2) (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc (@Zh_needs.e_bcmp) m))) (@RT_iface.ASTA RT __ PMc (@N_cmpw.mcl_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc l1 l2 lo m)) T cf (@I_lift.asta_evt' RT AF __ PMc (@eq LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.machine_state (@RT_iface.entry_st ra sp gp tp t0 t1 t2 s0 s1 (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) p1) (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) p2) (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc (@Zh_needs.e_bcmp) m)) (@N_cmpw.mcl_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc l1 l2 lo m) MST W1') Hc ?[g26]).
      [g26]: {
        intros c1 Hc1.
        destruct ((@D_defs.ASTA_unpack RT __ PMc (@N_cmpw.mcl_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc l1 l2 lo m) c1 Hc1)) as [ms1 [[u0 [u1 [u2 [v [b1 [b2 [b3 [b4 [b5 [b6 [b7 [u3 [u4 [u5 [u6 [m' [x x0]]]]]]]]]]]]]]]]] Hc1']].
        refine (@eq_ind_r LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.machine_state (@MState.MS (@Frame.mkR ra sp gp tp u0 u1 u2 s0 s1 v b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6) F (@MState.ret_pc ra) fc (@None (@stdpp.bitvector.definitions.bv (@Npos 64%positive))) m' (@PropExec.seg_rom (@ImageA.bsegs))) (fun (ms10 : LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.machine_state) => (forall (Hc1'0 : (@RT_iface.ASTA RT __ PMc (@eq LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.machine_state ms10) c1)), (forall (_ : ((@Frame.munch (@cons (@prod Z Z) (@pair Z Z lo (@stdpp.bitvector.definitions.bv_unsigned (@Npos 64%positive) sp)) (@nil (@prod Z Z))) m m') /\ ((@Frame.wmono (@ImageA.bsegs) m m') /\ ((@Mem.mem_inv (@ImageA.bsegs) m') /\ ((@Frame.stk (@ImageA.bsegs) m' lo (@stdpp.bitvector.definitions.bv_unsigned (@Npos 64%positive) sp)) /\ (@iff (v = (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) 0%Z)) (l1 = l2))))))), (@RzCPS.rz (@ImageA.bsegs) c1 T)))) _ ms1 x Hc1' x0); cbv beta.
        intros Hc1'0 H2.
        destruct H2 as [MU [WM [MI [ST' RES]]]].
        refine (Hk c1 ?[g27]).
        [g27]: {
          exists v.
          
          refine (@D_defs.ASTA_conseq RT __ PMc (@eq LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.machine_state (@MState.MS (@Frame.mkR ra sp gp tp u0 u1 u2 s0 s1 v b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6) F (@MState.ret_pc ra) fc (@None (@stdpp.bitvector.definitions.bv (@Npos 64%positive))) m' (@PropExec.seg_rom (@ImageA.bsegs)))) (fun (ms : LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.machine_state) => (@ex (forall (_ : (@stdpp.bitvector.definitions.bv (@Npos 64%positive))), (@option (@stdpp.bitvector.definitions.bv (@Npos 8%positive)))) (fun (m'0 : (forall (_ : (@stdpp.bitvector.definitions.bv (@Npos 64%positive))), (@option (@stdpp.bitvector.definitions.bv (@Npos 8%positive))))) => ((@RT_iface.ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m'0 ms) /\ ((@RT_iface.rt_after RT __ (@stdpp.bitvector.definitions.bv_unsigned (@Npos 64%positive) sp) lo m m'0) /\ ((@RT_iface.rt_pres_ex (@RT_iface.rt_live RT __) (@RT_iface.rt_frames RT __) (@stdpp.bitvector.definitions.bv_unsigned (@Npos 64%positive) sp) 0%Z 0%Z m m'0) /\ (@iff (v = (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) 0%Z)) (l1 = l2)))))))) c1 Hc1'0 ?[g28]).
          [g28]: {
            intros ms H2.
            refine (@eq_ind LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.machine_state (@MState.MS (@Frame.mkR ra sp gp tp u0 u1 u2 s0 s1 v b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6) F (@MState.ret_pc ra) fc (@None (@stdpp.bitvector.definitions.bv (@Npos 64%positive))) m' (@PropExec.seg_rom (@ImageA.bsegs))) (fun (ms0 : LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.machine_state) => (@ex (forall (_ : (@stdpp.bitvector.definitions.bv (@Npos 64%positive))), (@option (@stdpp.bitvector.definitions.bv (@Npos 8%positive)))) (fun (m'0 : (forall (_ : (@stdpp.bitvector.definitions.bv (@Npos 64%positive))), (@option (@stdpp.bitvector.definitions.bv (@Npos 8%positive))))) => ((@RT_iface.ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m'0 ms0) /\ ((@RT_iface.rt_after RT __ (@stdpp.bitvector.definitions.bv_unsigned (@Npos 64%positive) sp) lo m m'0) /\ ((@RT_iface.rt_pres_ex (@RT_iface.rt_live RT __) (@RT_iface.rt_frames RT __) (@stdpp.bitvector.definitions.bv_unsigned (@Npos 64%positive) sp) 0%Z 0%Z m m'0) /\ (@iff (v = (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) 0%Z)) (l1 = l2)))))))) _ ms H2); cbv beta.
            assert (a : ((@RT_iface.ART RT __ m') /\ (@RT_iface.rt_pres_ex (@RT_iface.rt_live RT __) (@RT_iface.rt_frames RT __) usp 0%Z 0%Z m m'))).
            {
              refine (@I_lift.icpt_after RT AF __ m m' usp lo (@cons (@prod Z Z) (@pair Z Z lo usp) (@nil (@prod Z Z))) 0%Z 0%Z ART0 LOW ?[g29] ?[g30] MU WM ?[g31] ?[g32]).
              [g29]: { first [ lia | ul | (unfold zlength in *; first [ lia | ul ]) | (unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (unfold zlength in *; unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (match goal with |- ?G => idtac "P5354W-GOAL" G end; repeat (match goal with H : ?T |- _ => idtac "P5354W-HYP" H T; revert H end); fail) ]. }
              [g30]: { first [ lia | ul | (unfold zlength in *; first [ lia | ul ]) | (unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (unfold zlength in *; unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (match goal with |- ?G => idtac "P5354W-GOAL" G end; repeat (match goal with H : ?T |- _ => idtac "P5354W-HYP" H T; revert H end); fail) ]. }
              [g31]: {
                intros x1 H3.
                destruct H3 as [l [h [[E | H3] Hx]]].
                {
                  assert (H3 : (usp = h)) by exact (@f_equal (@prod Z Z) Z (fun (e : (@prod Z Z)) => (match e as y return Z with | Corelib.Init.Datatypes.pair x2 x3 => x3 end)) (@pair Z Z lo usp) (@pair Z Z l h) E).
                  assert (H4 : (lo = l)) by exact (@f_equal (@prod Z Z) Z (fun (e : (@prod Z Z)) => (match e as y return Z with | Corelib.Init.Datatypes.pair x2 x3 => x2 end)) (@pair Z Z lo usp) (@pair Z Z l h) E).
                  refine (@eq_ind Z lo (fun (l0 : Z) => (forall (Hx0 : ((l0 <= x1)%Z /\ (x1 < h)%Z)), (forall (_ : (usp = h)), (((0%Z <= x1)%Z /\ (x1 < (0%Z + 0%Z)%Z)%Z) \/ ((lo <= x1)%Z /\ (x1 < usp)%Z))))) _ l H4 Hx H3); cbv beta.
                  intros Hx0 H5.
                  refine (@eq_ind Z usp (fun (h0 : Z) => (forall (Hx1 : ((lo <= x1)%Z /\ (x1 < h0)%Z)), (((0%Z <= x1)%Z /\ (x1 < (0%Z + 0%Z)%Z)%Z) \/ ((lo <= x1)%Z /\ (x1 < usp)%Z)))) _ h H5 Hx0); cbv beta.
                  intros Hx1.
                  right.
                  
                  first [ lia | ul | (unfold zlength in *; first [ lia | ul ]) | (unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (unfold zlength in *; unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (match goal with |- ?G => idtac "P5354W-GOAL" G end; repeat (match goal with H : ?T |- _ => idtac "P5354W-HYP" H T; revert H end); fail) ].
                }
                { destruct H3 as []. }
              }
              [g32]: {
                intros i Hi.
                first [ lia | ul | (unfold zlength in *; first [ lia | ul ]) | (unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (unfold zlength in *; unfold rng_ok, region_in_mem, kLowMemEnd, kHighMemEnd, kHighShadowEnd in *; first [ lia | ul ]) | (match goal with |- ?G => idtac "P5354W-GOAL" G end; repeat (match goal with H : ?T |- _ => idtac "P5354W-HYP" H T; revert H end); fail) ].
              }
            }
            destruct a as [ART' PRES].
            exists m'.
            split.
            {
              refine (@eq_ind_r (@stdpp.bitvector.definitions.bv (@Npos 64%positive)) (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) usp) (fun (sp0 : (@stdpp.bitvector.definitions.bv (@Npos 64%positive))) => (@RT_iface.ret_st ra sp0 gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' (@MState.MS (@Frame.mkR ra sp0 gp tp u0 u1 u2 s0 s1 v b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6) F (@MState.ret_pc ra) fc (@None (@stdpp.bitvector.definitions.bv (@Npos 64%positive))) m' (@PropExec.seg_rom (@ImageA.bsegs))))) _ sp ESP); cbv beta.
              exists u0.
              exists u1.
              exists u2.
              exists b1.
              exists b2.
              exists b3.
              exists b4.
              exists b5.
              exists b6.
              exists b7.
              exists u3.
              exists u4.
              exists u5.
              exists u6.
              exists F.
              exists fc.
              reflexivity.
            }
            {
              split.
              {
                split.
                { exact ART'. }
                {
                  split.
                  { exact MI. }
                  {
                    split.
                    { exact WM. }
                    { exact ST'. }
                  }
                }
              }
              {
                split.
                { exact PRES. }
                { exact RES. }
              }
            }
          }
        }
      }
    }
  }
}
Qed.
End Lift.
