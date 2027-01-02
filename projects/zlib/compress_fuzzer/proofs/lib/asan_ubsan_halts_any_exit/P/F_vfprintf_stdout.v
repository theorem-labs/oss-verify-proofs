(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/F_vfprintf_stdout.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import SFModel Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Monad PrintfModel PrintfFormats Stdio.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Printf_lib F_memset F_memcpy F_fwritex F_pop_arg Printf_mlib F_printf_iface F_printf_core F_printf_snsink F_towrite F_vfprintf F_vsnprintf.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Printf_pieces Printf_stdio_iface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_F_vfprintf_stdout () := "I47Corelib4Init9Datatypes4list00I47Corelib4Init9Datatypes4prod00I47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes6option00I47Corelib4Init5Logic3and00I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4bool00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Stdio9so_activeK47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Image5psegsK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P6Layout:file_cellsC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6Prelim7zlengthC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Stdio6so_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Stdio8so_firstC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Stdio9so_lbf_nlC56Stdlib6ZArith6BinInt1Z4landC45stdpp9bitvector;definitions;bv_unsignedK47Corelib7Numbers7BinNums1Z01K47Corelib4Init9Datatypes4list02I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell05K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K47Corelib4Init9Datatypes4list01C47Corelib5Lists7ListDef6firstnC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Stdio8to_bytesC56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5wmonoI47Corelib5Lists7ListDef6Forall00I47Corelib4Init5Logic2or00C47Corelib4Init9Datatypes3sndC47Corelib4Init9Datatypes3fstK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5FrameBrw_cells_transportC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P?F_printf_snsinkDForall_disjoint_fromC56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells:cells_sizeI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula04I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega;ZifyClasses;rew_iff_revC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega8ZifyInst7Inj_Z_ZC46Stdlib9micromega;ZifyClasses5mkappI47Corelib4Init9Datatypes3nat00K46Stdlib9micromega7EnvRing5PExpr03C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P>F_printf_iface?sink_frame_stmt".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

Local Ltac clear_big := repeat match goal with
  | H : rw_cells _ _ _ _ |- _ => clear H
  | H : ro_cells _ _ _ _ |- _ => clear H
  | H : bytes_at _ _ _ _ |- _ => clear H
  | H : u8arr _ _ _ _ |- _ => clear H
  | H : u32arr _ _ _ _ |- _ => clear H
  | H : u64arr _ _ _ _ |- _ => clear H
  | H : u8ro _ _ _ _ |- _ => clear H
  | H : stk _ _ _ _ |- _ => clear H
  | H : munch _ _ _ |- _ => clear H
  | H : wmono _ _ _ |- _ => clear H
  | H : mem_inv _ _ |- _ => clear H
  end.
Local Ltac tslia ::= first [ exact I | clear_big; first [ tlia | split; [ tlia | exact I ] ] ].
Open Scope Z_scope.
Open Scope mspec_scope.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac lia ::= clear_big; lia3.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac zs := zstep; try (fix_litstore; mem_after_store_opt).
Ltac fix_ret := lazymatch goal with |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
  replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end.
Ltac ienter := lazymatch goal with |- Monad.implM _ _ _ _ _ => unfold Monad.implM; apply impl_from_evt | |- ITree.impl _ _ _ _ _ => apply impl_from_evt | _ => idtac end.
Ltac ileave := lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end;
               lazymatch goal with |- ITree.impl _ _ (?c ?s) (epost (fun p => ?Q (fst p) (snd p))) ?ms => change (Monad.implM psegs c s Q ms) | _ => idtac end.

Lemma land_mod_low : forall f c k, 0 <= k -> 0 <= c < 2^k -> Z.land f c = Z.land (f mod 2^k) c.
Proof.
  intros f c k Hk Hc. rewrite <- (Z.land_ones f k) by lia. rewrite <- Z.land_assoc, (Z.land_comm (Z.ones k) c), Z.land_ones by lia.
  rewrite Z.mod_small by lia. reflexivity.
Qed.

Lemma land_sub_mask : forall u a b, Z.land a b = b -> Z.land u a = 0 -> Z.land u b = 0.
Proof. intros u a b Hab Hu. rewrite <- Hab, Z.land_assoc, Hu. apply Z.land_0_l. Qed.
Lemma mod_128_of_32 : forall a, (a mod 2^32) mod 128 = a mod 128.
Proof.
  intros a. change 128 with (2^7). rewrite <- !Z.land_ones by lia. rewrite <- Z.land_assoc. reflexivity.
Qed.
Lemma sx32_mod128 : forall w : word, bv_unsigned (sx32 w) mod 128 = bv_unsigned w mod 128.
Proof.
  intros w. unfold sx32. rewrite unsigned_lit_wrap, swrap32_eq. pose proof (bv_unsigned_in_range 64 w) as R.
  unfold bv_modulus in R. change (2 ^ Z.of_N 64)%Z with 18446744073709551616%Z in R. change (2^64)%Z with 18446744073709551616%Z.
  rewrite <- (mod_128_of_32 (bv_unsigned w)). change (2^32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.
Lemma land_low7 : forall a c, 0 <= c < 128 -> Z.land a c = Z.land (a mod 128) c.
Proof. intros a c Hc. change 128 with (2^7). apply land_mod_low; lia. Qed.

Lemma flags_noerr_nowr : forall (flags : word), Z.land (bv_unsigned flags) 72 = 0 ->
  Z.land (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583) 8 = 0.
Proof.
  intros flags H. rewrite <- Z.land_assoc. change (Z.land 18446744073709551583 8) with 8.
  rewrite land_low7, sx32_mod128, <- land_low7 by lia. revert H. apply land_sub_mask. reflexivity.
Qed.
Lemma flags_noerr_104 : forall (flags : word), Z.land (bv_unsigned flags) 72 = 0 ->
  Z.land (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583) 104 = 0.
Proof.
  intros flags H. rewrite <- Z.land_assoc. change (Z.land 18446744073709551583 104) with 72.
  rewrite land_low7, sx32_mod128, <- land_low7 by lia. exact H.
Qed.
Lemma flags_olderr_72 : forall (flags2 flags : word), Z.land (bv_unsigned flags2) 104 = 0 ->
  Z.land (Z.lor (bv_unsigned (sx32 flags2)) (Z.land (bv_unsigned (sx32 flags)) 32)) 72 = 0.
Proof.
  intros flags2 flags H. rewrite Z.land_lor_distr_l. rewrite <- (Z.land_assoc _ 32 72). change (Z.land 32 72) with 0. rewrite Z.land_0_r, Z.lor_0_r.
  rewrite land_low7, sx32_mod128, <- land_low7 by lia. revert H. apply land_sub_mask. reflexivity.
Qed.

Section StdoutSinkProofs.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Let SINK := SINK_stdout (St:=St) get_so.

  Lemma stdout_sink_frame : sink_frame_stmt RSTDOUT RSTDOUT_BUF 1024 SINK.
  Proof using get_so.
    ltac2:(KReplay.run1 (kr_t_F_vfprintf_stdout ()) [] "p%1p%2p%3p'2g0000S10g000Pg0010S11Q11O2S12O1g001NS13g0021S14g002OS15Q15Q15Q15Q15Q15g0034S16O1O1O1S17O1O1O1S18O1S19O1S1:g003YQ13Q14Q17O1O1S1;O1pB1000S1<Q1<p,2Stp,4SINKf2f0O2g004;S1=g004VS1>g0050S1?g005PS1@p,6get_sof1O1O1g006kS1AO3g007KS1BQ1:Q1:Q1BQ1:Q1:Q1BQ10Q1;O1S1CQ1CQ1BQ1CQ1CQ1=g007eS1Dg009=S1Ef7g00:SS1FQ15Q15Q15Q15Q15g00;1S1GQ15Q1GQ15Q1GQ1GQ15Q15Q1GQ15Q1GQ15Q16O1O1S1HO1S1IO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1Jg00;VS1Kf3g00=0S1LQ1FQ15Q15Q15Q1GQ1GQ15Q1GQ1GQ1GQ1GQ1GQ1GQ15Q1GQ15Q1GQ1HO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1MQ1FQ15Q15Q15Q15Q18O1O1O1O1O1S1NO2S1OQ1LQ1Mg00=MS1PQ11g00>gS1Qp,6get_sof5O1O1S1RO2S1SO2Q1MQ1?Q11g00@?S1Tp,6get_sof5O1O1Q1FQ15Q15Q1GQ15Q15Q15Q15Q15Q1GQ1GQ1GQ1GQ15Q1GQ17O1O1O1O1S1UO1O1O1O1O1O1O1O1O1O1O1S1VQ1FQ15Q15Q1GQ1GQ15Q1GQ1GQ15Q1GQ15Q1UO1O1O1O1O1O1O1O1O1O1O1S1Wn0100000020000Q1MQ1NQ1FQ16O1f2Q1?Q11g00AYS1Xp,6get_sof5O1O1Q1FQ1IO1S1YQ1FQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ1GQ16O1O1S1ZO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1[n0100000020001f1O;O4Q1=Q1>Q11g00C4S1\g00CRS1]Q19f3O2Q1FQ15Q15Q15Q1GQ15Q1GQ16O1O1O1O1O1O1O1S1^O2g00D<S1_O3S1`Q1=Q1DQ1Ef7Q1Mg00DZS1ag00E:S1bg00FQS1cg00GhS1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dg00HGO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1eO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1ff0O2g00HfS1gQ1bO1O3S1hO4Q1=Q1>Q1Cg00IFS1iQ1;g00IeS1jQ11Q1RO2f0O3g00JES1kQ1RO1O3g00K_S1lQ1SQ1NO2O2O2O2O2i208bufbytespB0120O2i214tailpB0121O2i224modepB0122O2i235flagspB0123O2g00L;S1mf5f4f3O3g00MQS1nQ1Ef5f4O3g00NgS1oQ12Q12g00OHS1pQ1lg00ObQ11Q11f0O3S1qQ1JO2Q1lQ1LQ1JQ1FQ15Q15Q15Q1GQ15Q1ZO1O1O1O1O1O1S1rO2S1sg00P?Q11Q11f0O3S1tO2O2i242ivpB0124S1uf7O3Q1oQ12Q12Q1pQ1lQ1qQ1MO2Q1lQ1OQ1tO2O2pB0124S1vf8O3p,4SINKf7f6O2pB1000pB1000pB1000pB1000f0Q1>Q1?Q1@p,6get_sof3O1O1Q1AO3Q1BQ1:Q1:Q1BQ1:Q1:Q1BQ1CQ1CQ1BQ1CQ1CQ1=Q1DQ1Ef:Q1JQ1Kf3Q1OQ1LQ1MQ1PQ11Q1Qp,6get_sof8O1O1S1wO2S1xO2Q1MQ1?Q11Q1Tp,6get_sof8O1O1Q1VQ1Wn0100000020000Q1MQ1NQ1FQ16O1f2Q1?Q11Q1Xp,6get_sof8O1O1Q1YQ1[n0100000020001f1O;O4Q1=Q1`Q1=Q1DQ1Ef:Q1MQ1hO4Q1=Q1>Q1CQ1iQ1;Q1jQ11Q1wO2f0O3Q1kQ1wO1O3Q1lQ1xQ1NO2O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123O2Q1BQ1:Q1:Q1BQ1:Q1:Q1BQ1CQ1CQ1BQ1CQ1CQ1=Q1DQ1Ef;Q1JQ1Kf3Q1OQ1LQ1MQ1PQ11Q1Qp,6get_sof9O1O1S1yO2S1zO2Q1MQ1?Q11Q1Tp,6get_sof9O1O1Q1VQ1Wn0100000020000Q1MQ1NQ1FQ16O1f2Q1?Q11Q1Xp,6get_sof9O1O1Q1YQ1[n0100000020001f1O;O4Q1=Q1`Q1=Q1DQ1Ef;Q1MQ1hO4Q1=Q1>Q1CQ1iQ1;Q1jQ11Q1yO2f0O3Q1kQ1yO1O3Q1lQ1zQ1NO2O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123Q1mf9f8f7O3Q1nQ1Ef9f8O3Q1oQ12Q1uf;O3Q1oQ12Q1vf<O3p,4SINKf;f:O2pB1000pB1000pB1000pB1000f0Q1:Q1BQ1:Q1:Q1BQ1CQ1CQ1BQ1CQ1CQ1=Q1DQ1Ef=Q1JQ1Kf3Q1OQ1LQ1MQ1PQ11Q1Qp,6get_sof;O1O1S1{O2S1|O2Q1MQ1?Q11Q1Tp,6get_sof;O1O1Q1VQ1Wn0100000020000Q1MQ1NQ1FQ16O1f2Q1?Q11Q1Xp,6get_sof;O1O1Q1YQ1[n0100000020001f1O;O4Q1=Q1`Q1=Q1DQ1Ef=Q1MQ1hO4Q1=Q1>Q1CQ1iQ1;Q1jQ11Q1{O2f0O3Q1kQ1{O1O3Q1lQ1|Q1NO2O2O2O2O2pB0120O2pB0121O2pB0122O2Q1BQ1:Q1:Q1BQ1CQ1CQ1BQ1CQ1CQ1=Q1DQ1Ef>Q1JQ1Kf4Q1OQ1LQ1MQ1PQ11Q1Qp,6get_sof<O1O1S1}O2S1~O2Q1MQ1?Q11Q1Tp,6get_sof<O1O1Q1VQ1Wn0100000020000Q1MQ1NQ1FQ16O1f2Q1?Q11Q1Xp,6get_sof<O1O1Q1YQ1[n0100000020001f1O;O4Q1=Q1>Q11Q1\Q1]Q19f4O2Q1^O2Q1_O3Q1=Q1DQ1Ef>Q1MQ1hO4Q1=Q1>Q1CQ1iQ1;Q1jQ11Q1}O2f0O3Q1kQ1}O1O3Q1lQ1~Q1NO2O2O2O2O2pB0120O2pB0121O2pB0122Q1mf=f<f;O3Q1nQ1Ef=f<O3Q1oQ12Q1uf?O3Q1oQ12Q1vf@O3p,4SINKf?f>O2pB1000pB1000pB1000pB1000f0Q1:Q1BQ1CQ1CQ1BQ1CQ1CQ1=Q1DQ1Ef@Q1JQ1Kf6Q1OQ1LQ1MQ1PQ11Q1Qp,6get_sof>O1O1S20O2S21O2Q1MQ1?Q11Q1Tp,6get_sof>O1O1Q1VQ1Wn0100000020000Q1MQ1NQ1FQ16O1f2Q1?Q11Q1Xp,6get_sof>O1O1Q1YQ1[n0100000020001f1O;O4Q1=Q1>Q11Q1\Q1]Q19f6O2Q1^O2Q1_O3Q1=Q1DQ1Ef@Q1MQ1hO4Q1=Q1>Q1CQ1iQ1;Q1jQ11Q20O2f0O3Q1kQ20O1O3Q1lQ21Q1NO2O2O2O2O2pB0120O2pB0121O2Q1BQ1CQ1CQ1BQ1CQ1CQ1=Q1DQ1EfAQ1JQ1Kf7Q1OQ1LQ1MQ1PQ11Q1Qp,6get_sof?O1O1S22O2S23O2Q1MQ1?Q11Q1Tp,6get_sof?O1O1Q1VQ1Wn0100000020000Q1MQ1NQ1FQ16O1f3Q1?Q11Q1Xp,6get_sof?O1O1Q1YQ1[n0100000020001f1O;O4Q1=Q1>Q11Q1\Q1]Q19f7O2Q1^O2Q1_O3Q1=Q1DQ1EfAQ1MQ1hO4Q1=Q1>Q1CQ1iQ1;Q1jQ11Q22O2f0O3Q1kQ22O1O3Q1lQ23Q1NO2O2O2O2O2pB0120O2pB0121Q1mfAf@f?O3Q1nQ1EfAf@O3Q1oQ12Q1ufCO3Q1oQ12Q1vfDO3p,4SINKfCfBO2pB1000pB1000pB1000pB1000f0Q1CQ1BQ1CQ1CQ1=Q1DQ1EfCQ1JQ1Kf9Q1OQ1LQ1MQ1PQ11Q1Qp,6get_sofAO1O1S24O2S25O2Q1MQ1?Q11Q1Tp,6get_sofAO1O1Q1VQ1Wn0100000020000Q1MQ1NQ1FQ16O1f5Q1?Q11Q1Xp,6get_sofAO1O1Q1YQ1[n0100000020001f1O;O4Q1=Q1>Q11Q1\Q1]Q19f9O2Q1^O2Q1_O3Q1=Q1DQ1EfCQ1MQ1hO4Q1=Q1>Q1CQ1iQ1;Q1jQ11Q24O2f0O3Q1kQ24O1O3Q1lQ25Q1NO2O2O2O2O2pB0120O2Q1BQ1CQ1CQ1=Q1DQ1EfDQ1JQ1Kf:Q1OQ1LQ1MQ1PQ11Q1Qp,6get_sofBO1O1S26O2S27O2Q1MQ1?Q11Q1Tp,6get_sofBO1O1Q1VQ1Wn0100000020000Q1MQ1NQ1FQ16O1f6Q1?Q11Q1Xp,6get_sofBO1O1Q1YQ1[n0100000020001f2O;O4Q1=Q1>Q11Q1\Q1]Q19f:O2Q1^O2Q1_O3Q1=Q1DQ1EfDQ1MQ1hO4Q1=Q1>Q1CQ1iQ1;Q1jQ11Q26O2f0O3Q1kQ26O1O3Q1lQ27Q1NO2O2O2O2O2pB0120Q1mfEfDfCO3Q1nQ1EfEfDO3Q1oQ12Q1ufGO3Q1oQ12Q1vfHO3p,4SINKfGfFO2pB1000pB1000pB1000pB1000f0Q1CQ1=Q1DQ1EfFQ1JQ1Kf<Q1OQ1LQ1MQ1PQ11Q1Qp,6get_sofDO1O1S28O2S29O2Q1MQ1?Q11Q1Tp,6get_sofDO1O1Q1VQ1Wn0100000020000Q1MQ1NQ1FQ16O1f8Q1?Q11Q1Xp,6get_sofDO1O1Q1YQ1[n0100000020001f4O;O4Q1=Q1>Q11Q1\Q1]Q19f<O2Q1^O2Q1_O3Q1=Q1DQ1EfFQ1MQ1hO4Q1=Q1>Q1CQ1iQ1;Q1jQ11Q28O2f0O3Q1kQ28O1O3Q1lQ29Q1NO2O2O2O2O2Q1=Q1DQ1EfGQ1JQ1Kf=Q1OQ1LQ1MQ1PQ11Q1Qp,6get_sofEO1O1S2:O2S2;O2Q1MQ1?Q11Q1Tp,6get_sofEO1O1Q1VQ1Wn0100000020000Q1MQ1NQ1FQ16O1f9Q1?Q11Q1Xp,6get_sofEO1O1Q1YQ1[n0100000020001f5O;O4Q1=Q1>Q11Q1\Q1]Q19f=O2Q1^O2Q1_O3Q1=Q1DQ1EfGQ1MQ1aQ1bQ1cQ1ff1O2Q1gQ1bO1O3O4Q1=Q1>Q1CQ1iQ1;Q1jQ11Q2:O2f1O3Q1kQ2:O1O3Q1lQ2;Q1NO2O2O2O2Q1mfIfHfGO3Q1nQ1EfIfHO3Q1oQ12Q1ufKO3Q1oQ12Q1vfLO3p,4SINKfKfJO2pB1000pB1000pB1000pB1000f0Q1DQ1EfIQ1JQ1Kf?Q1OQ1LQ1MQ1PQ11Q1Qp,6get_sofGO1O1O2O2Q1MQ1?Q11Q1Tp,6get_sofGO1O1Q1VQ1Wn0100000020000Q1MQ1NQ1FQ16O1f;Q1?Q11Q1Xp,6get_sofGO1O1Q1YQ1[n0100000020001f7O;O4Q1=Q1>Q11Q1\Q1]Q19f@O2Q1^O2Q1_O3Q1=Q1DQ1EfJQ1MQ1aQ1bQ1cQ1ff4O2Q1gQ1bO1O3O4Q1=Q1>Q1CQ1iQ1;Q1jQ11Q1Qp,6get_sofHO1O1S2<O2f4O3Q1kQ2<O1O3Q1lQ1PQ11Q2<O2Q1NO2O2O2O2Q1=Q1>Q11Q1\Q1]Q19fAO2Q1^O2Q1_O3Q1=Q1DQ1EfKQ1MQ1aQ1bQ1cQ1ff5O2Q1gQ1bO1O3O4Q1=Q1>Q1CQ1iQ1;Q1jQ11Q1Qp,6get_sofIO1O1S2=O2f5O3Q1kQ2=O1O3Q1lQ1PQ11Q2=O2Q1NO2O2O2Q1mfMfLfKO3Q1nQ1EfMfLO3Q1oQ12Q1ufOO3Q1oQ12Q1vfPO3p,4SINKfOfNO2pB1000pB1000pB1000pB1000f0Q1>Q11Q1\Q1]Q19fCO2Q1^O2Q1_O3Q1=Q1DQ1EfNQ1MQ1aQ1bQ1cQ1ff8O2Q1gQ1bO1O3O4Q1=Q1>Q1CQ1iQ1;Q1jQ11Q1Qp,6get_sofLO1O1S2>O2f8O3Q1kQ2>O1O3Q1lQ1PQ11Q2>O2Q1NO2O2O2Q1=Q1DQ1EfOQ1MQ1aQ1bQ1cQ1ff9O2Q1gQ1bO1O3O4Q1=Q1>Q1CQ1iQ1;Q1jQ11Q1Qp,6get_sofMO1O1S2?O2f9O3Q1kQ2?O1O3Q1lQ1PQ11Q2?O2Q1NO2O2Q1mfQfPfOO3Q1nQ1EfQfPO3Q1oQ12Q1ufSO3Q1oQ12Q1vfTO3p,4SINKfSfRO2pB1000pB1000pB1000pB1000f0Q1DQ1EfQQ1MQ1aQ1bQ1cQ1ff;O2Q1gQ1bO1O3O4Q1=Q1>Q1CQ1iQ1;Q1jQ11Q1Qp,6get_sofPO1O1S2@O2f<O3Q1kQ2@O1O3Q1lQ1PQ11Q2@O2Q1NO2O2Q1=Q1>Q1CQ1iQ1;Q1jQ11Q1Qp,6get_sofQO1O1S2AO2f=O3Q1kQ2AO1O3Q1lQ1PQ11Q2AO2Q1NO2Q1mfUfTfSO3Q1nQ1EfUfTO3Q1oQ12Q1ufWO3Q1oQ12Q1vfXO3p,4SINKfWfVO2pB1000pB1000pB1000pB1000f0Q1>Q1CQ1iQ1;Q1jQ11Q1Qp,6get_sofSO1O1S2BO2f?O3Q1kQ2BO1O3Q1lQ1PQ11Q1Qp,6get_sofTO1O1O2Q1NO2Q1mfXfWfVO3Q1nQ1EfXfWO3Q1oQ12Q1ufZO3Q1oQ12Q1vf[O3g00P\S2CQ1>Q1?Q1@p,6get_sofYO1O1Q1AO3Q1BQ1:Q1:Q1BQ1:Q1:Q1BQ1CQ1CQ1BQ1CQ1CQ1=Q1DQ1Ef^Q1JQ1Kf3Q1OQ1LQ1MQ1PQ11Q1Qp,6get_sof]O1O1S2DO2S2EO2Q1MQ1?Q11Q1Tp,6get_sof]O1O1Q1VQ1Wn0100000020000Q1MQ1NQ1FQ16O1f2Q1?Q11Q1Xp,6get_sof]O1O1Q1YQ1[n0100000020001f1O;O4Q1=Q1`Q1=Q1DQ1Ef^Q1MQ1hO4Q1=Q1>Q1CQ1iQ1;Q1jQ11Q2DO2f0O3Q1kQ2DO1O3Q1lQ2EQ1NO2O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123S2FO2fUg00Q7S2GQ1:Q2FfQQ2GQ1:Q1:Q1BQ1CQ1CQ1BQ1CQ1CQ1=Q1DQ1Ef]Q1JQ1KfTQ1OQ1LQ1MQ1PQ11Q1Qp,6get_sof\O1O1S2HO2S2IO2Q1MQ1?Q11Q1Tp,6get_sof\O1O1Q1VQ1Wn0100000020000Q1MQ1NQ1FQ16O1f2Q1?Q11Q1Xp,6get_sof\O1O1Q1YQ1[n0100000020001f1O;O4Q1=Q1>Q11Q1\Q1]Q19fTO2Q1^O2Q1_O3Q1=Q1DQ1Ef]Q1MQ1hO4Q1=Q1>Q1CQ1iQ1;Q1jQ11Q2HO2f0O3Q1kQ2HO1O3Q1lQ2IQ1NO2O2O2O2O2pB0120O2pB0121O2pB0122fMQ2GQ1CQ1CQ1BQ1CQ1CQ1=Q1DQ1Ef\Q1JQ1KfSQ1OQ1LQ1MQ1PQ11Q1Qp,6get_sof[O1O1S2JO2S2KO2Q1MQ1?Q11Q1Tp,6get_sof[O1O1Q1VQ1Wn0100000020000Q1MQ1NQ1FQ16O1fOQ1?Q11Q1Xp,6get_sof[O1O1Q1YQ1[n0100000020001f1O;O4Q1=Q1>Q11Q1\Q1]Q19fSO2Q1^O2Q1_O3Q1=Q1DQ1Ef\Q1MQ1hO4Q1=Q1>Q1CQ1iQ1;Q1jQ11Q2JO2f0O3Q1kQ2JO1O3Q1lQ2KQ1NO2O2O2O2O2pB0120O2pB0121fIQ2GQ1CQ1CQ1=Q1DQ1Ef[Q1JQ1KfRQ1OQ1LQ1MQ1PQ11Q1Qp,6get_sofZO1O1S2LO2S2MO2Q1MQ1?Q11Q1Tp,6get_sofZO1O1Q1VQ1Wn0100000020000Q1MQ1NQ1FQ16O1fNQ1?Q11Q1Xp,6get_sofZO1O1Q1YQ1[n0100000020001fJO;O4Q1=Q1>Q11Q1\Q1]Q19fRO2Q1^O2Q1_O3Q1=Q1DQ1Ef[Q1MQ1hO4Q1=Q1>Q1CQ1iQ1;Q1jQ11Q2LO2f0O3Q1kQ2LO1O3Q1lQ2MQ1NO2O2O2O2O2pB0120fEQ2CQ1DQ1EfZQ1JQ1KfQQ1OQ1LQ1MQ1PQ11Q1Qp,6get_sofYO1O1S2NO2S2OO2Q1MQ1?Q11Q1Tp,6get_sofYO1O1Q1VQ1Wn0100000020000Q1MQ1NQ1FQ16O1fMQ1?Q11Q1Xp,6get_sofYO1O1Q1YQ1[n0100000020001fIO;S2PO4Q1=Q1>Q11Q1\Q1]Q19fQO2Q1^O2Q1_O3S2QQ1=Q1DQ1EfZQ1MQ1aQ1bQ1cQ1ffEO2Q1gQ1bO1O3S2RO4S2SQ1=Q1>Q1CQ1iQ1;Q1jQ11Q2NO2fEO3Q1kQ2NO1O3S2TQ1lQ2OQ1NO2S2UO2S2VO2S2WO2g00QQS2XQ1Ef\f[fZQ1JQ2PfAf3f2g00S4S2Yf\Q1JQ1rQ1Jg00TaS2Zg00UAS2[Q2PO1O1S2\f1Q1gg00V\S2]O1Q10Q2]O1g00WHS2^Q11O1g00WfS2_Q11O1g00XDS2`g00XhS2aQ11O1g00YSS2bg00Z2S2cQ2cg00ZRS2dg00[2S2eQ11g00[]S2fQ11Q1JO2S2gg00\@S2hQ2gO4g00\gS2iO7g00]GQ2aQ11O1Q2dO2S2jg00]if0f2g00^[S2kQ1?Q1AO2Q1>Q1?g00_5f0f2O2Q1AO3dg00_aQ11Q1_f1O3O4S2li254__ffpB2125i268__varmappB2126i275__witpB2127Q1lQ1JQ1JO2f0i287__arithpB2128g00`@S2mQ1lQ1LQ1JQ2ZQ1eO1S2nO2S2oQ1sO2Q1lQ1sQ1sO2S2pg00`kS2qQ11Q11Q1lQ11f0i291xpB0129Q1lQ11Q11g00aPQ1lf1f0O2O1i2:1ypB012:pB0129S2rQ2oQ1sg00anS2sQ11Q11Q11Q11Q11Q11Q1LQ11f0pB0129Q11f0pB0129Q11f0pB0129Q1LQ11Q11Q2kQ11g00bTQ11Q11g00c7Q1Lf1f0O2O4O2i2;1mpB012;i2<1npB012<S2tQ1JQ1JQ2kQ11Q1JO2Q2nQ1rg00c[S2ug00d@S2vQ11Q11Q11Q2ZQ2ZQ11f0pB0129Q11f0pB0129Q2vQ2kQ11Q2Zf0O1O2pB0129S2wQ1eQ1rQ2kQ11Q1rO2O<S2xOBQ1sQ1sQ2kQ11Q1sO2O<Q1gQ2]O1Q10Q2]O1Q2^Q11O1Q2_Q11O1Q2`Q2aQ11O1Q2bQ2cQ2cQ2dQ2eQ11g00d_S2yQ11Q2gQ2fQ11Q1rO2S2zO3S2{Q2hQ2{O4Q2iO7Q2jQ2lpB2125pB2126pB2127Q2pf0pB2128O4Q1lQ1LQ1JQ2\O2Q1sO2eQ2mQ1lQ1_Q2nO2Q1lQ1_Q1rO2S2|Q2qQ11Q11Q1lQ11f0pB0129Q1lQ2rQ1_Q1_Q2kQ11Q1_O2S2}Q2nQ1rQ2xO<Q1gQ2]O1Q10Q2]O1Q2^Q11O1Q2_Q11O1Q2`Q2aQ11O1Q2bQ2cQ2cQ2dQ2eQ11Q2fQ11Q1_O2S2~Q2hQ2zO4Q2iO7Q2jQ2lpB2125pB2126pB2127Q2|f0pB2128O4Q1lQ1_Q2\O2eO9O:Q2CQ2QQ2Wf=Q2CQ2SQ2VQ2XQ1Ef\f[fZQ1MQ2Rf9f3f2Q2Yf\Q1MQ1NQ1MQ2ZQ2[Q2RO1O1S30f0Q1gQ2]O1Q10Q2]O1Q2^Q11O1Q2_Q11O1Q2`Q2aQ11O1Q2bQ2cQ2cQ2dQ2eQ11Q2fQ11Q1MO2S31Q2hQ31O4Q2iO7Q2jQ2lpB2125pB2126pB2127Q1lQ1MQ1MO2f0pB2128Q2mQ1lQ1LQ1MQ2ZQ1fO1S32O2S33Q1OO2Q1lQ1OQ1OO2S34Q2qQ11Q11Q1lQ11f0pB0129Q1lQ2rQ33Q1OQ2sQ11Q11Q11Q11Q11Q11Q1LQ11f0pB0129Q11f0pB0129Q11f0pB0129Q1LQ2tQ1MQ1MQ2kQ11Q1MO2Q32Q1NQ2uQ2vQ11Q11Q11Q2ZQ2ZQ11f0pB0129Q11f0pB0129Q2wQ1fQ1NQ2kQ11Q1NO2O<S35OBQ1OQ1OQ2kQ11Q1OO2O<Q1gQ2]O1Q10Q2]O1Q2^Q11O1Q2_Q11O1Q2`Q2aQ11O1Q2bQ2cQ2cQ2dQ2eQ11Q2yQ11Q31Q2fQ11Q1NO2S36O3S37Q2hQ37O4Q2iO7Q2jQ2lpB2125pB2126pB2127Q34f0pB2128O4Q1lQ1LQ1MQ30O2Q1OO2eQ2mQ1lQ1_Q32O2Q1lQ1_Q1NO2S38Q2qQ11Q11Q1lQ11f0pB0129Q1lQ2rQ1_Q1_Q2}Q32Q1NQ35O<Q1gQ2]O1Q10Q2]O1Q2^Q11O1Q2_Q11O1Q2`Q2aQ11O1Q2bQ2cQ2cQ2dQ2eQ11Q2~Q2hQ36O4Q2iO7Q2jQ2lpB2125pB2126pB2127Q38f0pB2128O4Q1lQ1_Q30O2eO9O:Q2CQ2TQ2Uf5f4O4O4O4O4O4O4O4O4O4i2=2D2pB012=i2>2D1pB012>i2?2WMpB012?i2@2MUpB012@i2A3LENpB012Ai2B3PFXpB012Bf1f0O2n2001000010121000000i2C1HpB012Ci2D3BUFpB012Df1f0O2n2111000010121000000pB012Ci2E2FLpB012Ef1f0O2n2011000010121000000pB012Ci2F2FCpB012Ff1f0O2n2111000010121000000pB012CpB0120f1f0O2n2011000010121129000pB012CpB0121f1f0O2n2011000010121129000pB012CpB0122f1f0O2n2011000010121129000pB012CpB0123f1f0O2n2011000010121129000pB012Ci2G3ACTpB012Gf1f0O2n2011000010121000000pB012Ci2H2stpB012Hi2I2m'pB012IpB012;i2J1WpB012Jg00eBp,2StQ1JQ1MQ1Np,4SINKO5eo").
Qed.

  Lemma file_cells_flags_byte : forall m A flags wend wpos wbase writefn buf bufsize fd mode lbf tail,
    rw_cells psegs m A (file_cells flags wend wpos wbase writefn buf bufsize fd mode lbf tail) ->
    rw_cells psegs m A [CB 1 [Z_to_bv 8 (bv_unsigned flags)]].
  Proof using .
    intros until tail. intros FC. unfold file_cells in FC.
    apply (proj1 (rw_cells_app psegs m A [_] _)) in FC. destruct FC as [F0 _].
    pose proof (rw_cells_recast m A _ [CB 1 [Z_to_bv 8 (bv_unsigned flags)]; CB 3 (Z_to_le_bytes 3 (Z.shiftr (bv_unsigned flags) 8))] F0
                  ltac:(cbn; repeat split) ltac:(reflexivity)) as F1.
    apply (proj1 (rw_cells_app psegs m A [_] _)) in F1. exact (proj1 F1).
  Qed.

  Lemma stdout_sink_flags : sink_flags_stmt RSTDOUT SINK.
  Proof using get_so.
    unfold sink_flags_stmt. intros m st (ACT & flags & mode & tail & bufbytes & FC & FL & _).
    exists (Z_to_bv 8 (bv_unsigned flags)). split; [eapply file_cells_flags_byte; exact FC|].
    rewrite Z_to_bv_unsigned. change (bv_wrap 8 (bv_unsigned flags)) with ((bv_unsigned flags) mod 2^8).
    rewrite <- land_mod_low by lia. eapply land_sub_mask; [|exact FL]. reflexivity.
  Qed.

  Lemma topok_none : topok_stmt TOPOK_none.
  Proof using . unfold topok_stmt, TOPOK_none. intros. exact I. Qed.
End StdoutSinkProofs.

Lemma implM_upd_l {St B} : forall (f : St -> St) (k : unit -> M St B) s Q ms,
  Monad.implM psegs (k tt) (f s) Q ms -> Monad.implM psegs (mbind (mupd f) k) s Q ms.
Proof. intros. exact H. Qed.

Section Stdout.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Hypothesis GS : forall x so, get_so (set_so so x) = so.
  Hypothesis SS : forall x so so', set_so so' (set_so so x) = set_so so' x.
  Hypothesis FWX : fwritex_stdout_stmt.

  Let OUT := OUT_stdout get_so set_so.
  Let SINK := SINK_stdout (St:=St) get_so.

  Definition vfprintf_stdout_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (lo : Z) (canary : word) (m : mem) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ munch [(lo, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ frm0 fc'
      /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
      /\ stk psegs m' lo (bv_unsigned sp)
      /\ stdout_file m' (get_so st')
      /\ ssp_cells m' canary.

  Definition vfprintf_stdout_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St)
           (A VA : Z) (fmt : list Z) (slots : list word) (args : list parg) (ps : list (list Z)) (r : Z)
           (lo : Z) (canary : word),
      let q := bv_unsigned sp in
      a0 = Z_to_bv 64 RSTDOUT -> a1 = Z_to_bv 64 A -> a2 = Z_to_bv 64 VA ->
      stdout_file m (get_so st) ->
      bytes_at psegs m A (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
      va_area m VA slots -> args_ok RSTDOUT RSTDOUT_BUF 1024 m lo q (q - VF_FRAME) slots args ->
      printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
      stk psegs m lo q -> (lo <= q - VF_DEPTH) -> (GLOBALS_TOP <= lo) -> (q < 2^63) ->
      ssp_cells m canary -> mem_inv psegs m -> frm0 fc ->
      (65536 <= A) -> (A + zlength fmt <= STATIC_SPLIT) ->
      (q <= VA) -> (VA + 8 * zlength slots <= 2^64) ->
      Monad.implM psegs (stdout_towrite get_so set_so ;;; outsk OUT ps (mret tt)) st
        (vfprintf_stdout_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 0x22fa4) fc None m (seg_rom psegs)).

  Theorem vfprintf_stdout_proof : vfprintf_stdout_stmt.
  Proof using FWX GS SS.
    unfold vfprintf_stdout_stmt. intros until canary. cbv zeta.
    intros -> -> -> SF BY HF P1 VAA AOK PP FPC ST LO GLO QHI SSP MI FRM HA0 HA QVA VAHI.
    unfold VF_FRAME, VF_DEPTH, PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT in *.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof (bytes_at_bound _ _ _ _ BY) as AB. pose proof (zb_length fmt) as LZB. rewrite LZB in AB.
    pose proof (u64s_length slots) as LU. unfold va_area in VAA. unfold zlength in *.
    destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232)]%Z m) as MU1.
    destruct SF as (flags & mode & tail & bufbytes & FC & FL72 & BUF & PFX & BLEN & INACT). unfold file_cells in FC.
    pose proof (rw_CB_length _ _ _ _ BUF) as LBB.

    unfold stdout_towrite, upd_so. apply implM_upd_l.
    apply (printf_model_outs psegs OUT (OUTFP_stdout (St:=St)) fmt args ps r (fun _ => mret tt) _ _ _ PP).
    ienter.
    carve_frame 368%nat ST.

    apply (rw_cells_split_CB psegs _ _ [] 368 junk [] [8; 8; 248; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
    do 12 zs. do 14 zs.

    pose proof printf_core1_proof as PC1. unfold printf_core1_stmt in PC1.
    eapply evt_cut.
    { eapply PC1; rewrite ?unsigned_lit by lia; unfold PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, zlength;
        [ exact BY | exact HF | exact P1 | reflexivity | exact ST | lia | lia | lia
        | unfold ssp_cells, got_ssp, ssp_guard; split; [exact SSP1 | exact SSP2] | assumption | lia | lia | lia ]. }
    cbv beta. intros ms' P. clear PC1. unfold printf_core1_post in P.
    destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & m' & -> & MUc & WMc & MIc & STc & SSPc).
    rewrite !unsigned_lit in MUc, STc by lia.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call psegs mm m' MUc WMc; clear MUc WMc; try clear MI end.
    fix_ret.
    clear SSP1 SSP2. destruct SSPc as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.

    zs. if_lit. zs. zs. if_lit. zs. zs. zs. zs. zs. zs. if_lit. zs. zs. zs.
    destruct (so_active (get_so st)) eqn:ACT.
    -
      if_lit. cbv beta iota in FC.
      zs. zs. zs. zs. zs. zs.
      apply (proj1 (rw_cells_app psegs _ _ [_] _)) in FR. destruct FR as [APC FR]. cbn [cells_size csize Nat.add app] in FR.
      replace (bv_unsigned sp + -368 + Z.of_nat 8) with (bv_unsigned sp + -360) in FR by lia.
      ileave.
      pose proof (printf_core_proof St RSTDOUT RSTDOUT_BUF 1024 SINK TOPOK_none OUT (OUTFP_stdout (St:=St))
                    (stdout_sink_frame get_so) (stdout_sink_flags get_so) topok_none (FWX St get_so set_so GS SS)) as PC2.
      unfold printf_core_stmt in PC2.
      assert (FL' : Z.land (bv_unsigned (Z_to_bv 64 (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583))) 104 = 0).
      { rewrite unsigned_lit. apply flags_noerr_104. exact FL72.
        pose proof (Z_land_range (bv_unsigned (sx32 flags)) 18446744073709551583). pose proof (bv_unsigned_in_range 64 (sx32 flags)) as R3.
        unfold bv_modulus in R3. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R3. lia. }
      eapply implM_bind.
      { eapply PC2 with (i := 0%Z) (slots := slots) (lo := lo) (VA := VA) (canary := canary) (args := args) (fmt := fmt);
          clear PC2; rewrite ?unsigned_lit by lia; unfold PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, TOPOK_none, zlength.
        all: try lia. all: try exact I.
        - unfold SINK, SINK_stdout. rewrite GS, ACT. split; [reflexivity|].
          exists (Z_to_bv 64 (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583)), mode, tail, bufbytes.
          split; [unfold file_cells; exact FC|]. split; [exact FL'|]. split; [exact BUF|]. split; [exact PFX | exact BLEN].
        - exact BY.
        - exact HF.
        - reflexivity.
        - replace (VA + 8 * 0) with VA by lia. exact APC.
        - exact VAA.
        - cbn [skipn Z.to_nat]. eapply args_ok_vf; [exact AOK | lia | exact MU1].
        - rewrite FPC. apply Forall_nil.
        - exact STc.
        - split; [exact SSP1 | exact SSP2].
        - assumption.
        - exact FRM. }
      cbv beta. intros r' st' ms' P. clear PC2 MU1.
      unfold printf_core_post in P. rewrite !unsigned_lit in P by lia.
      destruct P as (y5 & y6 & y7 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & apv & m3 & -> & MUc & WMc & MI3 & FRM' & FOK & ST3 & SNK3 & SSP3 & APC3 & Hr).
      unfold SR in MUc. cbn [app] in MUc.
      lazymatch type of MUc with munch _ ?mm _ => transport_after_call psegs mm m3 MUc WMc; clear MUc WMc end.
      apply implM_ret. fix_ret.
      destruct SNK3 as (ACT3 & flags2 & mode2 & tail2 & bufbytes2 & FC3 & FL3 & BUF3 & PFX3 & BLEN3). unfold file_cells in FC3.
      clear SSP1 SSP2. destruct SSP3 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.

      zs. zs. zs. if_lit.
      zs. zs. zs. zs. zs. zs. zs. zs. if_lit.
      zs. zs. zs. if_cases Kc; zify_cond Kc. { exfalso. clear -Kc. apply Kc. reflexivity. }
      do 9 zs.

      replace (Z.land (bv_unsigned (sx32 flags2)) 32) with 0
        by (rewrite land_low7, sx32_mod128, <- land_low7 by lia; symmetry; revert FL3; apply land_sub_mask; reflexivity).
      change (Z.b2z (0 <? 1) + -1) with 0. change (Z.land (bv_swrap 32 0) 18446744073709551615) with 0.
      rewrite land_W64_small by (unfold INT_MAX in Hr; lia). rewrite Z.lor_0_l.

      lazymatch goal with AP : rw_cells _ ?mm (bv_unsigned sp + -368)%Z _, FR : rw_cells _ ?mm (bv_unsigned sp + -360)%Z ?rest |- _ =>
        assert (FALL : rw_cells psegs mm (bv_unsigned sp + -368) ([C8 apv] ++ rest));
        [ apply (proj2 (rw_cells_app psegs _ _ _ _)); split; [exact AP|]; cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact FR | lia]
        | clear AP FR ] end.
      cbn [app] in FALL.
      release_frame FALL ST3 (bv_unsigned sp).
      apply evt_done. unfold vfprintf_stdout_post. repeat (lazymatch goal with |- ex _ => eexists end).
      split; [cbv delta [mkR]; reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FRM'|]. split; [exact FOK|].
      split; [exact ST3|].
      split.
      { exists (Z_to_bv 64 (Z.lor (bv_unsigned (sx32 flags2)) (Z.land (bv_unsigned (sx32 flags)) 32))), mode2, tail2, bufbytes2.
        rewrite ACT3. split; [unfold file_cells; exact FC3|].
        split; [| split; [exact BUF3 | split; [exact PFX3 | split; [exact BLEN3 | intros; discriminate]]]].
        rewrite unsigned_lit; [apply flags_olderr_72; exact FL3|].
        pose proof (bv_unsigned_in_range 64 (sx32 flags2)) as R1. pose proof (bv_unsigned_in_range 64 (sx32 flags)) as R2.
        unfold bv_modulus in R1, R2. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R1, R2.
        pose proof (Z_land_range (bv_unsigned (sx32 flags)) 32).
        split; [apply Z.lor_nonneg; lia|].
        apply (lor_lt_pow2 _ _ 64); lia. }
      split; [exact SSP1 | exact SSP2].
    -
      if_lit. cbv beta iota in FC. zs. zs. zs.
      pose proof towrite_proof as TW. unfold towrite_stmt in TW.
      eapply evt_cut.
      { eapply TW; clear TW; rewrite ?unsigned_lit by lia; [ exact FC | | lia | lia | lia | assumption ].
        rewrite unsigned_lit; [apply flags_noerr_nowr; exact FL72|].
        pose proof (Z_land_range (bv_unsigned (sx32 flags)) 18446744073709551583). pose proof (bv_unsigned_in_range 64 (sx32 flags)) as R3.
        unfold bv_modulus in R3. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R3. lia. }
      cbv beta. intros ms' P. clear TW.
      destruct P as (x5' & x6' & x7' & c1 & c2 & c3 & c4 & c5 & c6 & c7 & x28' & x29' & x30' & x31' & mode' & m'' & -> & MUc & WMc & MIt & FCt).
      rewrite !unsigned_lit in MUc, FCt by lia. clear FC.
      lazymatch type of MUc with munch _ ?mm _ => transport_after_call psegs mm m'' MUc WMc; clear MUc WMc; try clear MIc end.
      fix_ret.
      zs. if_lit. zs. zs. zs. zs. zs. zs.
      apply (proj1 (rw_cells_app psegs _ _ [_] _)) in FR. destruct FR as [APC FR]. cbn [cells_size csize Nat.add app] in FR.
      replace (bv_unsigned sp + -368 + Z.of_nat 8) with (bv_unsigned sp + -360) in FR by lia.
      ileave.
      pose proof (printf_core_proof St RSTDOUT RSTDOUT_BUF 1024 SINK TOPOK_none OUT (OUTFP_stdout (St:=St))
                    (stdout_sink_frame get_so) (stdout_sink_flags get_so) topok_none (FWX St get_so set_so GS SS)) as PC2.
      unfold printf_core_stmt in PC2.
      assert (FL' : Z.land (bv_unsigned (Z_to_bv 64 (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583))) 104 = 0).
      { rewrite unsigned_lit. apply flags_noerr_104. exact FL72.
        pose proof (Z_land_range (bv_unsigned (sx32 flags)) 18446744073709551583). pose proof (bv_unsigned_in_range 64 (sx32 flags)) as R3.
        unfold bv_modulus in R3. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R3. lia. }
      eapply implM_bind.
      { eapply PC2 with (i := 0%Z) (slots := slots) (lo := lo) (VA := VA) (canary := canary) (args := args) (fmt := fmt);
          clear PC2; rewrite ?unsigned_lit by lia; unfold PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, TOPOK_none, zlength.
        all: try lia. all: try exact I.
        - unfold SINK, SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [reflexivity|].
          exists (Z_to_bv 64 (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583)), mode', tail, bufbytes.
          change (zlength (@nil Z)) with 0. rewrite Z.add_0_r.
          split; [exact FCt|]. split; [exact FL'|]. split; [exact BUF|]. split; [reflexivity | lia].
        - exact BY.
        - exact HF.
        - reflexivity.
        - replace (VA + 8 * 0) with VA by lia. exact APC.
        - exact VAA.
        - cbn [skipn Z.to_nat]. eapply args_ok_vf; [exact AOK | lia | exact MU1].
        - rewrite FPC. apply Forall_nil.
        - exact STc.
        - split; [exact SSP1 | exact SSP2].
        - assumption.
        - exact FRM. }
      cbv beta. intros r' st' ms' P. clear PC2 MU1.
      unfold printf_core_post in P. rewrite !unsigned_lit in P by lia.
      destruct P as (y5 & y6 & y7 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & apv & m3 & -> & MUc & WMc & MI3 & FRM' & FOK & ST3 & SNK3 & SSP3 & APC3 & Hr).
      unfold SR in MUc. cbn [app] in MUc.
      lazymatch type of MUc with munch _ ?mm _ => transport_after_call psegs mm m3 MUc WMc; clear MUc WMc end.
      apply implM_ret. fix_ret.
      destruct SNK3 as (ACT3 & flags2 & mode2 & tail2 & bufbytes2 & FC3 & FL3 & BUF3 & PFX3 & BLEN3). unfold file_cells in FC3.
      clear SSP1 SSP2. destruct SSP3 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.

      zs. zs. zs. if_lit.
      zs. zs. zs. zs. zs. zs. zs. zs. if_lit.
      zs. zs. zs. if_cases Kc; zify_cond Kc. { exfalso. clear -Kc. apply Kc. reflexivity. }
      do 9 zs.

      replace (Z.land (bv_unsigned (sx32 flags2)) 32) with 0
        by (rewrite land_low7, sx32_mod128, <- land_low7 by lia; symmetry; revert FL3; apply land_sub_mask; reflexivity).
      change (Z.b2z (0 <? 1) + -1) with 0. change (Z.land (bv_swrap 32 0) 18446744073709551615) with 0.
      rewrite land_W64_small by (unfold INT_MAX in Hr; lia). rewrite Z.lor_0_l.

      lazymatch goal with AP : rw_cells _ ?mm (bv_unsigned sp + -368)%Z _, FR : rw_cells _ ?mm (bv_unsigned sp + -360)%Z ?rest |- _ =>
        assert (FALL : rw_cells psegs mm (bv_unsigned sp + -368) ([C8 apv] ++ rest));
        [ apply (proj2 (rw_cells_app psegs _ _ _ _)); split; [exact AP|]; cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact FR | lia]
        | clear AP FR ] end.
      cbn [app] in FALL.
      release_frame FALL ST3 (bv_unsigned sp).
      apply evt_done. unfold vfprintf_stdout_post. repeat (lazymatch goal with |- ex _ => eexists end).
      split; [cbv delta [mkR]; reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FRM'|]. split; [exact FOK|].
      split; [exact ST3|].
      split.
      { exists (Z_to_bv 64 (Z.lor (bv_unsigned (sx32 flags2)) (Z.land (bv_unsigned (sx32 flags)) 32))), mode2, tail2, bufbytes2.
        rewrite ACT3. split; [unfold file_cells; exact FC3|].
        split; [| split; [exact BUF3 | split; [exact PFX3 | split; [exact BLEN3 | intros; discriminate]]]].
        rewrite unsigned_lit; [apply flags_olderr_72; exact FL3|].
        pose proof (bv_unsigned_in_range 64 (sx32 flags2)) as R1. pose proof (bv_unsigned_in_range 64 (sx32 flags)) as R2.
        unfold bv_modulus in R1, R2. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R1, R2.
        pose proof (Z_land_range (bv_unsigned (sx32 flags)) 32).
        split; [apply Z.lor_nonneg; lia|].
        apply (lor_lt_pow2 _ _ 64); lia. }
      split; [exact SSP1 | exact SSP2].
  Qed.
End Stdout.

Lemma stdout_file_stk : forall m m' so lo hi, stdout_file m so -> munch [(lo, hi)] m m' -> wmono psegs m m' -> 376832 <= lo -> stdout_file m' so.
Proof.
  intros m m' so lo hi (flags & mode & tail & bufbytes & FC & FL & BUF & PFX & LEN & INACT) MU WM Hlo.
  exists flags, mode, tail, bufbytes. split; [|split; [exact FL | split; [| split; [exact PFX | split; [exact LEN | exact INACT]]]]].
  - eapply rw_cells_transport; [exact FC | exact MU | exact WM | cbn [disjoint_from cells_size file_cells csize Nat.add]; lia].
  - eapply rw_cells_transport; [exact BUF | exact MU | exact WM | cbn [disjoint_from cells_size csize Nat.add]; lia].
Qed.

Theorem emit_printf_proof : forall (St : Type) (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St),
  emit_printf_stmt get_so set_so.
Proof.
  intros St get_so set_so. unfold emit_printf_stmt. intros until canary. intros GS SS FWX SF Ha1 ST LO GLO QHI SSP MI FRM.
  unfold EMIT_DEPTH, GLOBALS_TOP in *.
  pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
  destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
  pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (munch_refl [(lo, bv_unsigned sp)]%Z m) as MU1.

  unfold stdout_vprintf.
  change (out_pieces get_so set_so pieces_emit_0) with (outsk (OUT_stdout get_so set_so) pieces_emit_0 (mret tt)).
  ienter.
  carve_frame 80%nat ST.
  do 15 zs.

  do 7 zs.
  apply (proj1 (rw_cells_app psegs _ _ [_;_;_] _)) in FR. destruct FR as [FR VAC]. cbn [cells_size csize Nat.add app] in VAC.
  replace (bv_unsigned sp + -80 + Z.of_nat 24)%Z with (bv_unsigned sp + -56)%Z in VAC by lia.
  pose proof (rw_cells_bytes_at' _ _ _ _ VAC) as VAA. cbn [cells_bytes cbytes] in VAA.
  change (le8 a1 ++ le8 a2 ++ le8 a3 ++ le8 a4 ++ le8 a5 ++ le8 a6 ++ le8 a7 ++ []) with (u64s [a1; a2; a3; a4; a5; a6; a7]) in VAA.
  ileave.
  pose proof (vfprintf_stdout_proof get_so set_so GS SS FWX) as VF. unfold vfprintf_stdout_stmt in VF. cbv zeta in VF.
  eapply implM_post_evt.
  { eapply VF with (A := A_FMT_emit) (VA := bv_unsigned sp + -56) (fmt := FMT_emit) (slots := [a1; a2; a3; a4; a5; a6; a7]) (args := [PA_i 0])
                   (r := 2) (lo := lo) (canary := canary);
      clear VF; rewrite ?unsigned_lit by lia; unfold VF_FRAME, VF_DEPTH, GLOBALS_TOP, STATIC_SPLIT, zlength; cbn [length].
    all: try reflexivity. all: try lia.
    - eapply stdout_file_stk; [exact SF | exact MU1 | exact WM | lia].
    - apply fmt_bytes_at; [exact MI | vm_compute; reflexivity | unfold A_FMT_emit; lia | vm_compute; discriminate].
    - unfold FMT_emit. forall_range.
    - exact VAA.
    - cbn [args_ok arg_ok]. split; [|exact I]. split; [lia|]. rewrite Ha1. reflexivity.
    - exact ST.
    - split; [exact SSP1 | exact SSP2].
    - exact MI.
    - exact FRM.
    - unfold A_FMT_emit, FMT_emit. cbn [length]. lia.
    - unfold A_FMT_emit, FMT_emit. cbn [length]. lia. }
  cbv beta. intros [] st' ms' P. clear MU1.
  unfold vfprintf_stdout_post in P. rewrite !unsigned_lit in P by lia.
  destruct P as (y5 & y6 & y7 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & m3 & -> & MUc & WMc & MI3 & FRM' & FOK & ST3 & SF3 & SSP3).
  lazymatch type of MUc with munch _ ?mm _ => transport_after_call psegs mm m3 MUc WMc; clear MUc WMc; try clear MI end.
  fix_ret.
  zs. zs. zs.
  lazymatch goal with FR : rw_cells _ ?mm (bv_unsigned sp + -80)%Z ?hd, VAC : rw_cells _ ?mm (bv_unsigned sp + -56)%Z ?rest |- _ =>
    assert (FALL : rw_cells psegs mm (bv_unsigned sp + -80) (hd ++ rest));
    [ apply (proj2 (rw_cells_app psegs _ _ _ _)); split; [exact FR|]; cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact VAC | lia]
    | clear FR VAC ] end.
  cbn [app] in FALL.
  release_frame FALL ST3 (bv_unsigned sp).
  apply evt_done. unfold emit_printf_post. repeat (lazymatch goal with |- ex _ => eexists end).
  split; [cbv delta [mkR]; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI3|]. split; [exact FRM'|]. split; [exact FOK|].
  split; [exact ST3|]. split; [exact SF3|]. exact SSP3.
Qed.
