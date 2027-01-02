(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_infl_c_tab.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 78 of its 240 lines of code are new or changed and 162 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr Mem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_infl_defs Z_infl_c_tab.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateOkb RefInflateA_DIST1 InffastMem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs RT_iface D_defs D_kit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit ZA_ienv Z_dimgA Z_iimgA Z_infl_defsA Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Z_infl_c_tabA () := "I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem;ro_bytes_atC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B7Z_iimgA9ZA_LENFIXC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr4u32sC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview4av32C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8lenfix_aK47Corelib7Numbers7BinNums1Z02K47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I47Corelib7Numbers7BinNums1Z00I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula04I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K47Corelib7Numbers7BinNums1Z01K46Stdlib9micromega=RingMicromega3Op203K47Corelib7Numbers7BinNums8positive01K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic2eq00C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init9Datatypes:comparison03C47Corelib4Init5Logic6eq_indI47Corelib4Init5Logic5False00I47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C47Corelib4Init5Logic9False_indC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z3powC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Image@ro_bytes_b_soundC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Image:ro_bytes_bC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface3rtsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface3ARTC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface;af_acc_litsI47Corelib5Lists7ListDef6Forall00I47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow3accC47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3sndC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface8ACC_LITSC47Corelib4Init5Logic5proj1C46Stdlib5Lists4List2InC46Stdlib5Lists4List=Forall_forallK47Corelib4Init9Datatypes4prod01K47Corelib4Init5Logic2or02I47Corelib4Init5Logic2or00K47Corelib4Init5Logic2or01K47Corelib4Init9Datatypes4list02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B6ZA_kit:zsh_of_accK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C46Stdlib9micromega;ZifyClasses;rew_iff_revC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3mulC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega8ZifyInst7Inj_Z_ZC46Stdlib9micromega;ZifyClasses5mkappI47Corelib4Init9Datatypes3nat00C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr07".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import Z_infl_c_tab.

Lemma rod_lenfixA : forall m, mem_inv bsegs m -> bytes_at bsegs m ZA_LENFIX (u32s (av32 lenfix_a 512)).
Proof.
  ltac2:(KReplay.run1 (kr_t_Z_infl_c_tabA ()) [] "p%1p'2g0000S10g000SS11g0011S12Q12Q12Q12Q12Q12g001VS13O1O1S14O1S15O1O1O1S16O1O1g002;Q10Q11Q15O1O1S17O1pB1000g002]g0043S18f0O2g005JQ18f1g006dS19g008>g009Qg00:fg00<DS1:Q12Q12Q12Q16O1O1O1O1O2O1S1;f0g00<bg00=BS1<O1g00=nQ1<O1g00>Ng00>lS1=O1g00?JQ1=O1g00?hg00@LS1>Q1=O1g00A7g00AVS1?Q1?g00B6S1@g00BVQ1=g00CAS1AQ1=g00CdS1BO2g00DBQ1AQ1=Q1:Q12Q12Q12Q12Q12Q12Q12g00DiS1CQ1CQ12Q12Q12Q12Q12Q1CQ14O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1DO2O4g00ENO7g00EnQ1>Q1=O1Q1@O2g00FPf0f2g00GBg00G\S1Eg00H<S1FO2S1Gg00H\S1HQ1Eg00I6f0f2O2Q1FO3dg00IbQ1=Q1Bf1O3O4i204__ffpB2120i218__varmappB2121i225__witpB2122g00JAS1IQ1BQ1DO2f0i237__arithpB2123Q1IQ1BQ19O2eQ1Hg00J]S1Jg00KCS1Kg00KiS1LO3g00LOQ1JQ1KQ1JQ1Jp-0f0g00LkS1Mg00MHQ1Mi241cn011240003000000i251epB0125g00MdQ1Lf0O6Q1Mg00N@Q1Mf0O2i261HpB2126i271xpB0127Q1Ig00N_Q19g00O<g00O\Q17Q1;O2O1O2g00P<Q1:Q12Q13O1O1Q1:Q16O1O2O2dg00PYQ18Q1;Q19Q1GQ1HQ1Eg00R:Q18Q19Q1;O3Q1FO3dO4O8i282MIpB0128i291mpB0129o").
Qed.
Lemma rod_distfixA : forall m, mem_inv bsegs m -> bytes_at bsegs m ZA_DISTFIX (u32s (av32 distfix_a 32)).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI| unfold ZA_DISTFIX; lia | vm_compute; intros; discriminate | apply ro_bytes_b_sound; vm_compute; reflexivity].
Qed.

Section Segs.
Variable segs : list Segment.
Lemma u32s_read_subG : forall m A ws (i : Z) w (o n : nat) a,
  bytes_at segs m A (u32s ws) -> nth_error ws (Z.to_nat i) = Some w -> 0 <= i -> (o + n <= 4)%nat -> a = wa (A + 4 * i + Z.of_nat o) ->
  ov_read_bytes segs m a n = Some (firstn n (skipn o (le4 w))).
Proof.
  intros m A ws i w o n a Hb Hn Hi Hon ->.
  destruct (u32s_split _ _ _ Hn) as (pre & post & E & Hlen & Eu & Hlu).
  replace (A + 4 * i + Z.of_nat o) with (A + Z.of_nat (4 * Z.to_nat i + o)) by lia.
  rewrite (bytes_at_ov_read segs m A (u32s ws) (4 * Z.to_nat i + o) n Hb).
  2:{ rewrite Eu, !length_app, length_le4, Hlu. lia. }
  f_equal. rewrite Eu, skipn_app, Hlu. rewrite skipn_all2 by (rewrite Hlu; lia). cbn [app].
  replace (4 * Z.to_nat i + o - 4 * Z.to_nat i)%nat with o by lia.
  rewrite skipn_app, firstn_app. rewrite length_skipn, length_le4.
  replace (n - (4 - o))%nat with 0%nat by lia. rewrite firstn_O, app_nil_r. reflexivity.
Qed.
End Segs.

Lemma code_rdA : forall m L s p i (o n : nat) a,
  mem_inv bsegs m -> icodes bsegs m L s -> cp_ofs_ok p -> 0 <= i < ctab_size p -> (o + n <= 4)%nat ->
  a = wa (cp_addr haII L p + 4 * i + Z.of_nat o) ->
  ov_read_bytes bsegs m a n = Some (firstn n (skipn o (le4 (wz (code_at s p i))))).
Proof.
  intros m L s p i o n a MI GC HP Hi Hon ->. destruct p as [ofs| |]; cbn [cp_addr code_at ctab_size cp_ofs_ok haII ii_lenfix ii_distfix] in *.
  - destruct GC as [GB _].
    apply (u32s_read_subG bsegs m (il_As L + 1384) (av32 (is_codes s) 1444) (ofs + i) _ o n); [exact GB| apply av32_nth; lia| lia| exact Hon| f_equal; lia].
  - apply (u32s_read_subG bsegs m ZA_LENFIX (av32 lenfix_a 512) i _ o n); [exact (rod_lenfixA m MI)| apply av32_nth; lia| lia| exact Hon| reflexivity].
  - apply (u32s_read_subG bsegs m ZA_DISTFIX (av32 distfix_a 32) i _ o n); [exact (rod_distfixA m MI)| apply av32_nth; lia| lia| exact Hon| reflexivity].
Qed.

Lemma code_rd_bitsA : forall m L s p i a, mem_inv bsegs m -> icodes bsegs m L s -> cp_ofs_ok p -> 0 <= i < ctab_size p ->
  a = wa (cp_addr haII L p + 4 * i + 1) -> ov_read_bytes bsegs m a 1 = Some [Z_to_bv 8 (code_bits (code_at s p i))].
Proof. intros m L s p i a MI GC HP Hi ->. rewrite <- le4_code_bits. apply (code_rdA m L s p i 1 1); try assumption; [lia| reflexivity]. Qed.
Lemma code_rd_opA : forall m L s p i a, mem_inv bsegs m -> icodes bsegs m L s -> cp_ofs_ok p -> 0 <= i < ctab_size p ->
  a = wa (cp_addr haII L p + 4 * i) -> ov_read_bytes bsegs m a 1 = Some [Z_to_bv 8 (code_op (code_at s p i))].
Proof. intros m L s p i a MI GC HP Hi ->. rewrite <- le4_code_op. apply (code_rdA m L s p i 0 1); try assumption; [lia| f_equal; cbn; lia]. Qed.
Lemma code_rd_valA : forall m L s p i a, mem_inv bsegs m -> icodes bsegs m L s -> cp_ofs_ok p -> 0 <= i < ctab_size p ->
  a = wa (cp_addr haII L p + 4 * i + 2) -> ov_read_bytes bsegs m a 2 = Some (le2 (wz (code_val (code_at s p i)))).
Proof. intros m L s p i a MI GC HP Hi ->. rewrite <- le4_code_val. apply (code_rdA m L s p i 2 2); try assumption; [lia| reflexivity]. Qed.

Section G.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma zsh_lenfix : forall Σ (m : mem), ART RT Σ m -> zsh bsegs m ZA_LENFIX 256.
Proof.
  ltac2:(KReplay.run1 (kr_t_Z_infl_c_tabA ()) [] "p%1p%2p%3p%4p'2g00SUp,2RTO1g0000S10g000SS11g0011S12Q12Q12Q12Q12Q12g001VS13O1O1S14O1S15O1S16O1S17O1S18O1O1g002;Q10Q11Q15O1O1O1pB1000g00Tjp,2RTf1f0O3g00V?p,2RTp,2AFf2f1f0O5g00W\S19g00X=g00>lS1:Q1:O2S1;Q1;g00X]S1<g0043S1=f2g00Z0Q1:Q1:f0O3S1>g00ZMQ1:Q1:f0O3S1?O4i201rpB0120g00ZjS1@O3g00\DQ19Q1;Q1;Q1<Q1=f3Q1>Q1?O4pB0120S1AQ1@O3Q1;g00\_S1BQ1;f0Q1@O3S1CQ1;Q1<Q1=f6Q1>Q1?O4pB0120f1O1pB1000i211xpB1121pB1000Q1;Q1CQ1;Q1<Q1=f5Q1>Q1?O4pB0120f1O1pB1000pB1121Q19Q1;Q1;Q1<Q1=f4Q1>Q1?O4pB0120Q1@O3pB1000g00]6Q1;Q1AQ1@O3f0g00]XS1DQ1:Q1:g006dS1Eg00<DS1FQ12Q12Q12Q12Q12Q18O1S1GO1S1HO1S1IO1S1JO1S1KO1S1LO4S1Mg00^8S1Ng00H\S1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12g00DiS1PQ16O1S1QO1O1S1RO1S1SO1S1TO1S1UO1O1O1O1O1O1O1O1Q1FQ12Q1PQ1PQ12Q13O1O1S1VO1S1WO1O1S1XO4S1YQ1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q12Q1PQ1PQ12Q12Q12Q12Q12Q1PQ14O1S1ZO1S1[O1S1\O1O1O1S1]O1S1^O1O1O1O1O1O1O1O1O1S1_Q1LO4S1`O3g00^RS1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q1PQ1UO1O1O1O1O1O1O1O1Q1FQ1PQ12Q1VO1S1bO1O1S1cO4S1dQ1`O3S1eQ1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q12Q1PQ1TO1S1fO1O1O1O1O1O1O1O1Q1FQ1\O1S1gO4S1hQ1`O3S1iQ1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q1PQ1PQ1fO1O1O1O1O1O1O1O1Q1FQ14O1S1jO4S1kQ1`O3S1lQ1aQ1OQ1;Q1DQ1:Q1:Q1FQ1PQ1PQ12Q1PQ12Q12Q1PQ1PQ1PQ1PQ1PQ1PQ17O1O1O1O1O1O1O1O1O1O1O1O1O1Q1FQ1PQ12Q1PQ12Q1PQ13O1O1S1mO1S1nO1S1oO1O1O4S1pQ1`O3S1qQ1aQ1lQ1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q1PQ1PQ12Q1PQ1SO1S1rO1O1O1O1O1O1O1O1O1Q1FQ16O1O4S1sQ1`O3S1tQ1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q12Q1PQ1rO1S1uO1S1vO1O1O1O1O1O1O1Q1FQ1WO1S1wO4S1xQ1`O3S1yQ1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q1PQ1vO1O1O1O1O1O1O1Q1FQ13O1O4S1zQ1`O3S1{Q1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q1PQ1uO1S1|O1O1O1O1O1O1O1Q1wO4S1}Q1`O3S1~Q1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q1PQ1|O1O1O1O1O1O1O1Q1FQ1nO1S20O4S21Q1`O3S22Q1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q12Q12Q12Q1PQ1RO1S23O1S24O1S25O1S26O1O1O1O1O1O1O1Q1wO4S27Q1`O3S28Q1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q1PQ26O1O1O1O1O1O1O1Q1FQ12Q1bO1O1S29O4S2:Q1`O3S2;Q1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q1PQ1PQ25O1O1O1O1O1O1O1O1Q20O4S2<Q1`O3S2=Q1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q12Q1PQ24O1O1O1O1O1O1O1O1O1Q1cO4S2>Q1`O3S2?Q1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q12Q12Q1PQ23O1O1O1O1O1O1O1O1O1O1Q1FQ1JO1O4S2@Q1`O3S2AQ1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q1PQ1QO1O1O1O1O1O1O1O1O1O1O1O1O1Q1FQ12Q1KO1O1O4S2BQ1`O3S2CQ1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q1PQ12Q12Q12Q1PQ1PQ12Q1PQ15O1S2DO1O1O1S2EO1O1O1O1O1O1O1O1O1O1O1Q1FQ1IO1O4S2FQ1`O3S2GQ1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q1PQ1PQ12Q1PQ2EO1O1O1O1O1O1O1O1O1O1O1Q1FQ1HO1S2HO4S2IQ1`O3S2JQ1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q1PQ2DO1S2KO1S2LO1O1O1O1O1O1O1O1O1O1O1O1Q1FQ12Q12Q1]O1S2MO1S2NO1O4S2OQ1`O3S2PQ1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q1PQ12Q1PQ1PQ12Q1PQ2LO1S2QO1O1O1O1O1O1O1O1O1O1O1Q1FQ12Q12Q12Q1PQ1PQ1PQ13O1O1S2RO1S2SO1S2TO1O1O1S2UO4S2VQ1`O3S2WQ1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q1PQ12Q12Q1PQ2QO1S2XO1S2YO1O1O1O1O1O1O1O1O1Q1FQ12Q12Q1PQ12Q2RO1S2ZO1S2[O1O1O1S2\O4S2]Q1`O3S2^Q1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q1PQ1PQ1PQ2YO1O1O1O1O1O1O1O1O1Q2UO4S2_Q1`O3S2`Q1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q12Q1PQ1PQ2XO1O1O1O1O1O1O1O1O1O1Q1FQ12Q12Q1PQ1ZO1S2aO1S2bO1O1O4S2cQ1`O3S2dQ1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q1PQ2KO1S2eO1S2fO1S2gO1S2hO1S2iO1O1O1O1O1O1O1O1Q1FQ2aO1S2jO4S2kQ1`O3S2lQ1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q1PQ2iO1O1O1O1O1O1O1O1Q2\O4S2mQ1`O3S2nQ1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q1PQ1PQ1PQ2hO1O1O1O1O1O1O1O1O1Q2UO4S2oQ1`O3S2pQ1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q1PQ1PQ1PQ2gO1O1O1O1O1O1O1O1O1O1Q1jO4S2qQ1`O3S2rQ1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q1PQ12Q1PQ12Q1PQ2fO1S2sO1O1O1O1O1O1O1O1O1O1Q1FQ2bO1O4S2tQ1`O3S2uQ1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q12Q12Q1PQ2sO1S2vO1S2wO1O1O1O1O1O1O1O1Q1FQ1PQ1WO1O1S2xO4S2yQ1`O3S2zQ1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q1PQ2wO1O1O1O1O1O1O1O1Q1FQ1PQ1nO1O1O4S2{Q1`O3S2|Q1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q12Q1PQ2vO1S2}O1O1O1O1O1O1O1O1Q29O4S2~Q1`O3S30Q1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q1PQ2}O1O1O1O1O1O1O1O1Q1FQ1PQ12Q1mO1O1O1S31O4S32Q1`O3S33Q1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q1PQ2eO1S34O1S35O1S36O1S37O1O1O1O1O1O1O1O1Q29O4S38Q1`O3S39Q1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q1PQ37O1O1O1O1O1O1O1O1Q2jO4S3:Q1`O3S3;Q1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q12Q1PQ36O1S3<O1O1O1O1O1O1O1O1Q1FQ2[O1O4S3=Q1`O3S3>Q1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q1PQ3<O1O1O1O1O1O1O1O1Q1gO4S3?Q1`O3S3@Q1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q1PQ12Q12Q1PQ35O1S3AO1S3BO1O1O1O1O1O1O1O1Q31O4S3CQ1`O3S3DQ1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q1PQ1PQ3BO1O1O1O1O1O1O1O1Q1FQ1oO1O4S3EQ1`O3S3FQ1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q1PQ12Q1PQ3AO1O1O1O1O1O1O1O1O1Q1FQ1PQ1[O1O1O4S3GQ1`O3S3HQ1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q12Q12Q12Q1PQ34O1S3IO1S3JO1S3KO1O1O1O1O1O1O1O1Q1FQ12Q2ZO1O1S3LO4S3MQ1`O3S3NQ1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q1PQ3KO1O1O1O1O1O1O1O1Q1XO4S3OQ1`O3S3PQ1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q12Q1PQ3JO1S3QO1O1O1O1O1O1O1O1Q3LO4S3RQ1`O3S3SQ1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q1PQ3QO1O1O1O1O1O1O1O1Q1XO4S3TQ1`O3S3UQ1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q12Q12Q1PQ3IO1S3VO1S3WO1O1O1O1O1O1O1O1Q1FQ2TO1S3XO4S3YQ1`O3S3ZQ1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q1PQ3WO1O1O1O1O1O1O1O1Q1cO4S3[Q1`O3S3\Q1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q12Q1PQ3VO1O1O1O1O1O1O1O1O1Q2xO4S3]Q1`O3S3^Q1aQ1OQ1;Q1`Q1`O3S3_Q1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q12Q1PQ1PQ1PQ12Q1PQ1\O1S3`O1O1O1O1O1O1O1O1O1O1O1O1Q1FQ1GO1O4S3aQ1`O3Q1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q12Q2NO1O1O1O1O1O1O1O1Q1FQ12Q1PQ2SO1S3bO1O1S3cO4S3dQ1`O3Q1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q1PQ1PQ2NO1O1O1O1O1O1O1O1Q3cO4S3eQ1`O3Q1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q12Q1PQ1PQ2MO1O1O1O1O1O1O1O1O1Q1FQ18O1S3fO4S3gQ1`O3Q1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q1PQ12Q12Q1^O1O1O1O1O1O1O1O1O1Q3fO4S3hQ1`O3Q1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q1PQ1PQ12Q12Q12Q1PQ3`O1O1O1S3iO1O1O1O1O1O1O1O1O1Q3XO4S3jQ1`O3Q1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q1PQ12Q1PQ3iO1S3kO1O1O1O1O1O1O1O1Q1XO4S3lQ1`O3Q1aQ1OQ1;Q1DQ1:Q1:Q1FQ12Q12Q12Q12Q12Q1PQ1PQ3kO1O1O1O1O1O1O1O1Q3LO4S3mQ1`O3g00LkO2O2O2O2O2O2O2O2S3nO2S3oO2S3pO2S3qO2S3rO2S3sO2S3tO2S3uO2S3vO2S3wO2S3xO2S3yO2S3zO2S3{O2S3|O2S3}O2S3~O2S40O2S41O2S42O2S43O2S44O2S45O2S46O2S47O2S48O2S49O2S4:O2S4;O2S4<O2S4=O2S4>O2S4?O2S4@O2S4AO2S4BO2S4CO2S4DO2S4EO2S4FO2S4GO2S4HO2S4IO2S4JO2S4KO2S4LO2S4MO2Q1NQ1eQ4MQ1NQ1iQ4LQ1NQ1lQ4KQ1NQ1qQ4JQ1NQ1lQ4IQ1NQ1tQ4HQ1NQ1yQ4GQ1NQ1{Q4FQ1NQ1~Q4EQ1NQ22Q4DQ1NQ28Q4CQ1NQ2;Q4BQ1NQ2=Q4AQ1NQ2?Q4@Q1NQ2AQ4?Q1NQ2CQ4>Q1NQ2GQ4=Q1NQ2JQ4<Q1NQ2PQ4;Q1NQ2WQ4:Q1NQ2^Q49Q1NQ2`Q48Q1NQ2dQ47Q1NQ2lQ46Q1NQ2nQ45Q1NQ2pQ44Q1NQ2rQ43Q1NQ2uQ42Q1NQ2zQ41Q1NQ2|Q40Q1NQ30Q3~Q1NQ33Q3}Q1NQ39Q3|Q1NQ3;Q3{Q1NQ3>Q3zQ1NQ3@Q3yQ1NQ3DQ3xQ1NQ3FQ3wQ1NQ3HQ3vQ1NQ3NQ3uQ1NQ3PQ3tQ1NQ3SQ3sQ1NQ3UQ3rQ1NQ3ZQ3qQ1NQ3\Q3pQ1NQ3^Q3og00^lQ3_Q3ng00GBS4NQ1;Q1`O2O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q1BQ1;Q1`g00_FS4OQ1;Q1YQ4OQ1;Q1dQ4OQ1;Q1hQ4OQ1;Q1kQ4OQ1;Q1pQ4OQ1;Q1kQ4OQ1;Q1sQ4OQ1;Q1xQ4OQ1;Q1zQ4OQ1;Q1}Q4OQ1;Q21Q4OQ1;Q27Q4OQ1;Q2:Q4OQ1;Q2<Q4OQ1;Q2>Q4OQ1;Q2@Q4OQ1;Q2BQ4OQ1;Q2FQ4OQ1;Q2IQ4OQ1;Q2OQ4OQ1;Q2VQ4OQ1;Q2]Q4OQ1;Q2_Q4OQ1;Q2cQ4OQ1;Q2kQ4OQ1;Q2mQ4OQ1;Q2oQ4OQ1;Q2qQ4OQ1;Q2tQ4OQ1;Q2yQ4OQ1;Q2{Q4OQ1;Q2~Q4OQ1;Q32Q4OQ1;Q38Q4OQ1;Q3:Q4OQ1;Q3=Q4OQ1;Q3?Q4OQ1;Q3CQ4OQ1;Q3EQ4OQ1;Q3GQ4OQ1;Q3MQ4OQ1;Q3OQ4OQ1;Q3RQ4OQ1;Q3TQ4OQ1;Q3YQ4OQ1;Q3[Q4OQ1;Q3]Q4OQ1;Q1`Q4OQ1;Q3aQ4OQ1;Q3dQ4OQ1;Q3eQ4OQ1;Q3gQ4OQ1;Q3hQ4OQ1;Q3jQ4OQ1;Q3lQ4OQ1;Q3mg00<bS4PQ1;O1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3eQ1BQ1;Q1MQ1@O3eO6Q1AQ1MO1g00_ff3Q1Eg00a@S4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4QQ4Qg00a_O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S4RQ4NQ1:g00CdS4SO2Q4Pg00=BS4TO1g00=nS4UQ4TO1g00>NS4VQ1:O1g00?JS4WQ1:O1g00?hS4Xg00@LS4YQ1:O1g00A7S4Zg00AVS4[Q4[g00B6S4\g00BVS4]Q1:g00CAS4^Q1:Q4SO2g00DBQ4^Q1:Q1_O2S4_O4g00ENS4`O7g00EnQ4YQ1:O1Q4\O2S4ag00FPf0f2Q4Ng00G\S4bg00H<S4cO2Q1OQ4bg00I6f0f2O2Q4cO3dg00IbQ1:Q4Sf1O3O4S4di224__ffpB2122i238__varmappB2123i245__witpB2124g00JAS4eQ4SQ1_O2f0i257__arithpB2125Q4eQ4SQ1EO2eg00b>g00biS4fg00N_S4gQ1_g00cES4hQ1FQ15O1S4ig00O<S4jQ4RO1S4kO2S4lO2S4mg00P<Q1FQ12Q13O1O1S4nQ1FQ1PQ3bO1S4oO1S4pO2S4qO2S4rQ4fQ4gQ1_Q4hQ4iQ2HO2S4sO2S4tQ4qO2S4ug00cbQ1:Q1:Q4fQ1:f0pB0121Q4fQ1:Q1:g00dGQ4ff1f0O2O1i261ypB0126pB0121Q4mQ4tg00deS4vQ1:Q1:Q1:Q1:Q1:Q1:Q4gQ1:f0pB0121Q1:f0pB0121Q1:f0pB0121Q4gQ1:Q1:Q4NQ1:g00eKS4wQ1:Q1:g00enS4xQ4gf1f0O2O4O2i271mpB0127i281npB0128Q1_Q1_Q4NQ1:Q1_O2Q4lQ4sQ4vQ1:Q1:Q1:Q1:Q1:Q1:Q4hQ1:f0pB0121Q1:f0pB0121Q1:f0pB0121Q4hQ1:Q1:Q4NQ1:Q4wQ1:Q1:Q4xQ4hf1f0O2O4O2pB0127pB0128Q4iQ4iQ4NQ1:Q4iO2Q4kQ2Hg00fRg00g7S4yQ1:Q1:Q1:Q4jQ4jQ1:f0pB0121Q1:f0pB0121Q4yQ4NQ1:Q4jf0O1O2pB0121Q4RQ2HQ4NQ1:Q2HO2O<OBOBQ4qQ4qQ4NQ1:Q4qO2O<g00gVQ4nQ4pO2Q4fQ4SQ4nO2Q4eQ4SQ4pO2Q4fQ4SQ4qO2pB1000pB1000Q4eQ4SQ4nO2S4zg00MHS4{g00h>Q4nQ4pf1O3pB0000i292HapB0129Q4zQ4{Q4eQ4SQ4qO2pB1000pB1129Q4PQ4TO1Q4UQ4TO1Q4VQ1:O1Q4WQ1:O1Q4XQ4YQ1:O1Q4ZQ4[Q4[Q4\Q4]Q1:g00hbQ1:Q4_g00iEQ1:Q4^Q1:Q4iO2Q4^Q1:Q2HO2O3O3g00ihg00jOQ1:Q4^Q1:Q4nO2Q11Q4oO1O3O4Q4`O7Q4aQ4dpB2122pB2123pB2124Q4uf0pB2125i2:6__sat0pB212:i2;6__sat1pB212;O4Q4reQ4fQ4gQ1EQ4lO2Q4qO2ef0O7i2<2A1pB212<i2=1LpB212=i2>2HApB012>pB0127i2?2ΣpB012?o").
Qed.
Lemma zsh_distfix : forall Σ (m : mem), ART RT Σ m -> zsh bsegs m ZA_DISTFIX 16.
Proof.
  intros Σ m HA. pose proof (af_acc_lits RT AF Σ m HA) as L.
  pose proof (proj1 (Forall_forall _ _) L (ZA_DISTFIX, 128) ltac:(unfold ACC_LITS, ZA_DISTFIX; cbn; repeat (first [left; reflexivity| right]))) as A1.
  cbn [fst snd] in A1. apply (zsh_of_acc m ZA_DISTFIX 16); [reflexivity| unfold ZA_DISTFIX; lia| unfold ZA_DISTFIX; cbn; lia| exact A1].
Qed.

Lemma code_granule0 : forall Σ (m : mem) L p i (o : Z) E,
  ART RT Σ m -> In (il_As L, ZI_SIZE) (rt_live RT Σ) -> il_As L mod 8 = 0 -> cp_ofs_ok p -> 0 <= i < ctab_size p -> 0 <= o <= 3 ->
  E = cp_addr haII L p + 4 * i + o -> ov_read_bytes bsegs m (wz (Z.shiftr E 3 + SHB)) 1 = Some [Z_to_bv 8 0].
Proof.
  intros Σ m L p i o E HA INs HAs HP Hi Ho ->. destruct p as [ofs| |]; cbn [cp_addr ctab_size cp_ofs_ok haII ii_lenfix ii_distfix] in *.
  - apply (shz_rd RT AF Σ m (il_As L) ZI_SIZE (il_As L + 1384 + 4 * ofs + 4 * i + o)); [exact HA| exact INs| exact HAs| reflexivity| lia| reflexivity].
  - apply (shz_rdS bsegs m ZA_LENFIX 256 (ZA_LENFIX + 4 * i + o) _ (zsh_lenfix Σ m HA)); [reflexivity| unfold ZA_LENFIX; lia| unfold ZA_LENFIX; cbn; lia| reflexivity].
  - apply (shz_rdS bsegs m ZA_DISTFIX 16 (ZA_DISTFIX + 4 * i + o) _ (zsh_distfix Σ m HA)); [reflexivity| unfold ZA_DISTFIX; lia| unfold ZA_DISTFIX; cbn; lia| reflexivity].
Qed.

Lemma cp_addr_bnd : forall L p i, cp_ofs_ok p -> 0 <= i < ctab_size p -> 0 < il_As L ->
  0 < cp_addr haII L p /\ cp_addr haII L p + 4 * i + 4 <= Z.max (il_As L + 7160) 0x24c60.   (* dict's distfix end (0x24be0 + 128); the b-series has 0x24c60 + 128 *)
Proof.
  intros L p i HP Hi HA. destruct p as [ofs| |]; cbn [cp_addr ctab_size cp_ofs_ok haII ii_lenfix ii_distfix] in *; unfold ZA_LENFIX, ZA_DISTFIX in *; lia.
Qed.

End G.

Ltac ma_close_imeml RT AF m c :=
  lazymatch goal with |- IMEML ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono bsegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA IMEML_intro
    ltac:(idtac; lazymatch goal with FRM : rw_cells bsegs m1 (ix_spb X) _ |- _ => do 10 eexists; unfold islots; cbv zeta; ired; close_cells FRM end)
  end end.

Definition code_lo (v : Z) : Z := code_op v + 256 * code_bits v.
Definition code_w (v : Z) : Z := code_lo v + 65536 * code_val v.

Lemma land255_mod : forall a, Z.land a 255 = a mod 256.
Proof. intros a. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma code_op_eq : forall v, code_op v = v mod 256.
Proof. intros v. unfold code_op. apply land255_mod. Qed.
Lemma code_bits_eq : forall v, code_bits v = (v / 256) mod 256.
Proof. intros v. unfold code_bits. rewrite land255_mod, Z.shiftr_div_pow2 by lia. reflexivity. Qed.

Lemma code_lo_range : forall v, 0 <= code_lo v < 65536.
Proof. intros v. unfold code_lo. pose proof (code_op_range v). pose proof (code_bits_range v). lia. Qed.
Lemma code_w_range : forall v, 0 <= code_w v < 4294967296.
Proof. intros v. unfold code_w. pose proof (code_lo_range v). pose proof (code_val_range v). lia. Qed.

Lemma code_lo_eq : forall v, code_lo v = v mod 65536.
Proof.
  intros v. unfold code_lo. rewrite code_op_eq, code_bits_eq.
  Z.div_mod_to_equations. lia.
Qed.

Lemma le4_code_lo : forall v, firstn 2 (skipn 0 (le4 (wz v))) = le2 (wz (code_lo v)).
Proof.
  intros v. rewrite code_lo_eq. unfold le4, le2. cbn [Z_to_le_bytes firstn skipn]. rewrite !Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  rewrite ?Z.shiftr_div_pow2 by lia. change (2^8) with 256.
  f_equal; [|f_equal]; apply bv_eq; rewrite !Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul];
    Z.div_mod_to_equations; lia.
Qed.

Lemma code_rd_loA : forall m L s p i a, mem_inv bsegs m -> icodes bsegs m L s -> cp_ofs_ok p -> 0 <= i < ctab_size p ->
  a = wa (cp_addr haII L p + 4 * i) -> ov_read_bytes bsegs m a 2 = Some (le2 (wz (code_lo (code_at s p i)))).
Proof. intros m L s p i a MI GC HP Hi ->. rewrite <- le4_code_lo. apply (code_rdA m L s p i 0 2); try assumption; try lia. f_equal; cbn; lia. Qed.

Lemma code_w_or : forall v, Z.lor (code_val v ≪ 16) (code_lo v) = code_w v.
Proof.
  intros v. pose proof (code_lo_range v) as R. pose proof (code_val_range v) as RV. unfold code_w.
  rewrite Z.shiftl_mul_pow2 by lia. rewrite lor_hi_lo by (try lia; change (2^16) with 65536; lia). change (2^16) with 65536. lia.
Qed.
Lemma code_w_sh8 : forall v, code_w v ≫ 8 = code_bits v + 256 * code_val v.
Proof.
  intros v. rewrite Z.shiftr_div_pow2 by lia. change (2^8) with 256. unfold code_w, code_lo.
  pose proof (code_op_range v). pose proof (code_bits_range v). pose proof (code_val_range v). Z.div_mod_to_equations. lia.
Qed.
Lemma code_w_op : forall v, Z.land (code_w v) 255 = code_op v.
Proof.
  intros v. rewrite land255_mod. unfold code_w, code_lo.
  pose proof (code_op_range v). pose proof (code_bits_range v). pose proof (code_val_range v). Z.div_mod_to_equations. lia.
Qed.
Lemma code_w_val : forall v, code_w v ≫ 16 = code_val v.
Proof.
  intros v. rewrite Z.shiftr_div_pow2 by lia. change (2^16) with 65536. unfold code_w, code_lo.
  pose proof (code_op_range v). pose proof (code_bits_range v). pose proof (code_val_range v). Z.div_mod_to_equations. lia.
Qed.

Lemma land_lo8 : forall x msk, 0 <= msk < 256 -> Z.land x msk = Z.land (x mod 256) msk.
Proof.
  intros x msk Hm. rewrite <- land255_mod. rewrite <- Z.land_assoc. f_equal.
  rewrite Z.land_comm. rewrite land255_mod. symmetry. apply Z.mod_small. lia.
Qed.
Lemma code_w_sh8_land : forall v msk, 0 <= msk < 256 -> Z.land (code_w v ≫ 8) msk = Z.land (code_bits v) msk.
Proof.
  intros v msk Hm. rewrite (land_lo8 _ msk Hm). rewrite code_w_sh8. f_equal.
  pose proof (code_bits_range v). pose proof (code_val_range v). Z.div_mod_to_equations. lia.
Qed.
Lemma code_w_bits : forall v, Z.land (code_w v ≫ 8) 255 = code_bits v.
Proof. intros v. rewrite code_w_sh8_land by lia. rewrite land255_mod. apply Z.mod_small. apply code_bits_range. Qed.

Lemma byte_lt64_land192 : forall b, 0 <= b < 64 -> Z.land b 192 = 0.
Proof.
  intros b Hb.
  assert (H : forallb (fun i : nat => Z.land (Z.of_nat i) 192 =? 0) (seq 0 64) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H (Z.to_nat b) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in H by lia. apply Z.eqb_eq in H. exact H.
Qed.
Lemma byte_lt32_land224 : forall b, 0 <= b < 32 -> Z.land b 224 = 0.
Proof.
  intros b Hb.
  assert (H : forallb (fun i : nat => Z.land (Z.of_nat i) 224 =? 0) (seq 0 32) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H (Z.to_nat b) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in H by lia. apply Z.eqb_eq in H. exact H.
Qed.
Lemma land31_small : forall b, 0 <= b < 32 -> Z.land b 31 = b.
Proof. intros b Hb. change 31 with (Z.ones 5). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

Lemma code_w_g192 : forall v, code_bits v < 64 -> Z.land (code_w v ≫ 8) 192 = 0.
Proof. intros v H. rewrite code_w_sh8_land by lia. apply byte_lt64_land192. pose proof (code_bits_range v). lia. Qed.
Lemma code_w_g31 : forall v, code_bits v < 32 -> Z.land (code_w v ≫ 8) 31 = code_bits v.
Proof. intros v H. rewrite code_w_sh8_land by lia. apply land31_small. pose proof (code_bits_range v). lia. Qed.
Lemma code_w_g63 : forall v, code_bits v < 64 -> Z.land (code_w v ≫ 8) 63 = code_bits v.
Proof. intros v H. rewrite code_w_sh8_land by lia. change 63 with (Z.ones 6). rewrite Z.land_ones by lia. apply Z.mod_small. pose proof (code_bits_range v). lia. Qed.

Lemma code_w_ge000 : forall v, code_bits v < 32 -> Z.land (code_w v) 57344 = 0.
Proof.
  intros v H. pose proof (code_w_range v) as R.
  assert (LO : Z.land (Z.land (code_w v) 57344) 255 = 0).
  { rewrite <- Z.land_assoc. change (Z.land 57344 255) with 0. apply Z.land_0_r. }
  assert (HI : (Z.land (code_w v) 57344) ≫ 8 = 0).
  { rewrite Z.shiftr_land. change (57344 ≫ 8) with 224. rewrite code_w_sh8_land by lia. apply byte_lt32_land224. pose proof (code_bits_range v). lia. }
  assert (NN : 0 <= Z.land (code_w v) 57344) by (apply Z.land_nonneg; lia).
  rewrite land255_mod in LO. rewrite Z.shiftr_div_pow2 in HI by lia. change (2^8) with 256 in HI.
  Z.div_mod_to_equations. lia.
Qed.

Lemma code_w_or_step : forall v,
  Z.lor (Z.land (Z.land (code_val v) 18446744073709551615 ≪ 16) 18446744073709551615) (Z.land (code_lo v) 18446744073709551615) = code_w v.
Proof.
  intros v. pose proof (code_val_range v) as RV. pose proof (code_lo_range v) as RL.
  rewrite (land_ones64 (code_val v)) by lia. rewrite (land_ones64 (code_lo v)) by lia.
  rewrite (land_ones64 (code_val v ≪ 16)) by (rewrite Z.shiftl_mul_pow2 by lia; change (2^16) with 65536; lia).
  apply code_w_or.
Qed.

Lemma ddrop_facts' : forall r n, 0 <= n <= ir_bits r -> ir_bits r <= 63 -> 0 <= ir_hold r < 2^64 ->
  ir_in (ddrop r n) = ir_in r /\ ir_out (ddrop r n) = ir_out r /\ ir_ret (ddrop r n) = ir_ret r /\ ir_put (ddrop r n) = ir_put r
  /\ ir_left (ddrop r n) = ir_left r /\ ir_bits (ddrop r n) = ir_bits r - n /\ 0 <= ir_hold (ddrop r n) < 2^64
  /\ ir_have (ddrop r n) = ir_have r /\ ir_next (ddrop r n) = ir_next r.
Proof.
  intros r n Hn Hb Hh. unfold ddrop. destruct r; cbn in *. rewrite wrap32_id by lia.
  pose proof (shiftr_le ir_hold n ltac:(lia) ltac:(lia)). repeat split; try reflexivity; lia.
Qed.

Lemma shl32_shr29 : forall h, 0 <= h < 4294967296 -> Z.land (h ≪ 32) 18446744073709551615 ≫ 29 = 8 * h.
Proof.
  intros h Hh. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. rewrite land_ones64 by (change (2^32) with 4294967296; lia).
  change (2^32) with (8 * 2^29). rewrite Z.mul_assoc, Z.div_mul by lia. lia.
Qed.
Lemma shl32_shr32 : forall h, 0 <= h < 4294967296 -> (h ≪ 32) ≫ 32 = h.
Proof. intros h Hh. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. apply Z.div_mul. lia. Qed.

Lemma code_w_land15 : forall v, Z.land (code_w v) 15 = Z.land (code_op v) 15.
Proof. intros v. rewrite (land_lo8 (code_w v) 15) by lia. rewrite <- land255_mod, code_w_op. reflexivity. Qed.
Lemma land15_small : forall b, 0 <= b < 16 -> Z.land b 15 = b.
Proof. intros b Hb. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

Lemma addw_land64 : forall a b, - 2^31 <= a + b < 2^31 -> bv_swrap 32 (Z.land a 18446744073709551615 + b) = a + b.
Proof.
  intros a b H. rewrite (bv_swrap32_eqm _ (a + b)); [apply bv_swrap32_id; lia|].
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite (Z.mod_eq a (2^64)) by lia.
  replace (a - 2 ^ 64 * (a / 2 ^ 64) + b - (a + b)) with ((- (2^32 * (a / 2^64))) * 2^32) by lia.
  apply Z_mod_mult.
Qed.
Lemma subw_land64 : forall a b, - 2^31 <= a - b < 2^31 -> bv_swrap 32 (a - Z.land b 18446744073709551615) = a - b.
Proof.
  intros a b H. rewrite (bv_swrap32_eqm _ (a - b)); [apply bv_swrap32_id; lia|].
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite (Z.mod_eq b (2^64)) by lia.
  replace (a - (b - 2 ^ 64 * (b / 2 ^ 64)) - (a - b)) with ((2^32 * (b / 2^64)) * 2^32) by lia.
  apply Z_mod_mult.
Qed.

Lemma le4_swrap32_r : forall x, le4 (wz x) = le4 (wz (swrap32 x)).
Proof.
  intros x. apply le4_wz_mod. rewrite Z_to_bv_unsigned. unfold swrap32, two31. rewrite wrap32_mod.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (2^32) with 4294967296. Z.div_mod_to_equations. lia.
Qed.
