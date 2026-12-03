(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode RzCPS.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio Canon.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Printf_stdio_iface Printf_pieces Printf_bridge.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import X_bridge X_bridge2.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_I_vpbridge () := "C47Corelib4Init5Logic8eq_ind_rC46Stdlib5Lists4List8nil_consC47Corelib4Init5Logic6eq_indC4ELinuxProcessSemantics?LinuxProcessSem2Fs2FsI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5ITree5itree00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5ITree<ebind_ret_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5ITree9ebind_visC46Stdlib5Lists4List:firstn_nilK47Corelib4Init5Logic2eq01I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Stdio9stdout_st00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:I_vpbridge7vso_setC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon9zeros_outC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec6Prelim7zlengthK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3mulI47Corelib4Init9Datatypes4list00K47Corelib7Numbers7BinNums8positive01K47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02C47Corelib4Init9Datatypes3appK47Corelib4Init9Datatypes3nat02C47Corelib4Init9Datatypes6lengthC47Corelib4Init3Nat3addC56Stdlib6ZArith6BinInt1Z3addI47Corelib4Init5Logic2eq00C47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkrelC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega;ZifyClasses;rew_iff_revC46Stdlib5Lists4List:length_appC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon;zeros_out_SC47Corelib4Init9Datatypes7nat_indC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkappK46Stdlib9micromega5Tauto8GFormula04I47Corelib7Numbers7BinNums1Z00I47Corelib4Init9Datatypes3nat00C56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC56Stdlib6ZArith4Znat5Nat2Z8inj_succC46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K47Corelib7Numbers7BinNums8positive03K47Corelib4Init9Datatypes3nat01C46Stdlib9micromega8ZifyInst7Inj_Z_ZK47Corelib7Numbers7BinNums1Z01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Stdio9so_activeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Stdio6so_bufC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Stdio9so_lbf_nlC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Stdio=after_last_nlI47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z6ltb_geC47Corelib4Init5Logic6eq_symI47Corelib4Init9Datatypes4prod00I:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5ITree3Exc3exc00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Monad1MC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Monad4munrC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Stdio>stdout_fwritexC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Stdio8so_firstC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z6to_natC47Corelib4Init9Datatypes3sndK46Stdlib9micromega7EnvRing5PExpr04C47Corelib4Init5Logic9False_indK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Stdio9stdout_st01C47Corelib5Lists7ListDef5skipnC46Stdlib5Lists4List7skipn_0K47Corelib4Init9Datatypes4prod01C47Corelib4Init9Datatypes3fstC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1PBPrintf_stdio_iface:OUT_stdoutK:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5ITree3Exc3exc02K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5ITree5itree01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Stdio>stdout_writefnC47Corelib5Lists7ListDef6firstnC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5ITree5ebindK47Corelib4Init9Datatypes4bool02K46Stdlib9micromega=RingMicromega3Op203I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes4node00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1PBPrintf_stdio_iface7OUT_MAXI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Stdio=STDOUT_BUFSIZI47Corelib4Init5Logic4True00I47Corelib4Init5Logic5False00K47Corelib4Init5Logic4True01C47Corelib4Init5Peano2ltc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:I_vpbridgeBzlength_zeros_out'C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface:emit0_nextC46Stdlib5Lists4List9app_assocC46Stdlib5Lists4List9app_nil_rC56Stdlib6ZArith6BinInt1Z2ltC46Stdlib9micromega;ZifyClasses7rew_iffK46Stdlib9micromega:ZMicromega;ZArithProof03K47Corelib4Init5Logic2or01C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK47Corelib7Numbers7BinNums1N02K46Stdlib9micromega7EnvRing5PExpr07c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:I_vpbridge8OUT_pureK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8so_linesc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:I_vpbridge7vso_getC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Stdio>stdout_towriteC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Monad4mretC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P=Printf_pieces5outskc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:I_vpbridge9emit_progC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Monad5mbindC56Stdlib6ZArith4Znat5Nat2Z6inj_ltK46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init9Datatypes:comparison00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon3evwC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg6t_emitC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8X_bridge2TTC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg4t_eqK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes4node05C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5StdioBstdout_stdio_writeI47Corelib4Init9Datatypes6option00K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6Decode4sret01K47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes6efferrC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6Decode9dec_ioctlK:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5ITree3Exc3exc01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Stdio<stdio_writevC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Stdio7WV_FUELC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Stdio7wv_bodyC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Monad5mloopI45stdpp9bitvector;definitions2bv00C45stdpp9bitvector;definitions7Z_to_bvK4ELinuxProcessSemantics?LinuxProcessSem5State5event02C46Stdlib5Lists4List6concatC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Stdio8to_bytesC47Corelib5Lists7ListDef3mapI47Corelib4Init5Peano2le00C46Stdlib9micromega;ZifyClasses9and_morphC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith6BinInt1Z8max_specK46Stdlib9micromega5Tauto8GFormula06C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Stdio9iov_totalC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A9X_bridge2:TT_wv_loopC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg9t_eq_reflC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg:t_eq_transC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8X_bridge8TT_ebindK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5ITree5itree02K47Corelib4Init5Logic2or02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Monad4msysK46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6Decode4sret00C56Stdlib6ZArith4Znat5Nat2Z6inj_leC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Stdio;stdout_initC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg4TSetI4ELinuxProcessSemantics?LinuxProcessSem5State5event00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Stdio:TIOCGWINSZC4ELinuxProcessSemantics?LinuxProcessSem5State6ENOTTYC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5ITree4respC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8X_bridge3tokC46Stdlib5Lists4List2InC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A9X_bridge2;tok_wv_loopC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A8X_bridge9tok_ebindK47Corelib4Init5Logic3and01I47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface9emit0_outc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:I_vpbridge<TT_emit_initC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg=t_emit_nil_eqC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8ShapeAlg8t_eq_symc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:I_vpbridge?emit_prog_linesc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:I_vpbridge=tok_emit_initc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:I_vpbridge7leaf_soK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6Decode4sret02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P=Printf_bridgeCstdio_writev_leavesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P=Printf_bridge<tforall_bindC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P=Printf_bridge7tforallC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5ITree4bindc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:I_vpbridge@leaves_emit_init".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Definition vso_get (so : stdout_st) : stdout_st := so.
Definition vso_set (so : stdout_st) (_ : stdout_st) : stdout_st := so.
Lemma vso_GS : forall x so, vso_get (vso_set so x) = so.
Proof.
ltac2:(KReplay.run1 (kr_t_I_vpbridge ()) [] "h02soh11xp;2p-1p10000p4p710R0p9p1000Np4p710R1p1000kp4p710p8P1P0p8p1001Gp4p70P0p8p10025p4p710P0p8p1003Vp4p73110P0p8p1005<p4p73110P0p8p1006_p4p710P0p8g007>j20Tg007XR0f0,00X00W1o"). Qed.
Lemma vso_SS : forall x so so', vso_set so' (vso_set so x) = vso_set so' x.
Proof.
ltac2:(KReplay.run1 (kr_t_I_vpbridge ()) [] "h02soh13so'h21xp;2g009>j21Tg007>j20Tg007XR0f0f2'1,00X10X00W2o"). Qed.

Definition emit_prog : @M stdout_st unit :=
  stdout_towrite vso_get vso_set ;;; outsk (OUT_stdout vso_get vso_set) pieces_emit_0 (mret tt).

(* compress's Lib/ITree has ebind_ret_ok (l.425), this library's does not; the twin proofs use it. *)
Lemma ebind_ret_ok : forall (node A B : Type) (a : A) (f : A -> itree node (exc B)),
  @ebind node A B (@Ret node (exc A) (@Ok A a)) f = f a.
Proof. reflexivity. Qed.

(* compress's Lib/ITree l.428 (ebind_vis), absent from this library's Lib/ITree; node explicit. *)
Lemma ebind_vis : forall (node A B : Type) (n : node) (k : resp -> itree node (exc A)) (f : A -> itree node (exc B)),
  @ebind node A B (@Vis node (exc A) n k) f = @Vis node (exc B) n (fun rsp => @ebind node A B (k rsp) f).
Proof. reflexivity. Qed.

Lemma zlength_zeros_out' : forall k, zlength (zeros_out k) = 2 * Z.of_nat k.
Proof.
  induction k as [|k IH]; [reflexivity|]. rewrite zeros_out_S. unfold zlength in *. rewrite length_app. cbn [length]. lia.
Qed.

Lemma OUT_pure : forall p so, so_active so = true -> zlength (so_buf so) + zlength p <= 1024 ->
  (so_lbf_nl so = false \/ after_last_nl p = 0) -> zlength p <= OUT_MAX ->
  OUT_stdout (fun so : stdout_st => so) (fun (so _ : stdout_st) => so) p so
  = Ret (Ok (tt, mkStdout true (so_buf so ++ p) (so_lbf_nl so) (so_first so))).
Proof.
  intros p so ACT FIT NL MX. unfold OUT_stdout.
  replace (OUT_MAX <? zlength p) with false by (symmetry; apply Z.ltb_ge; lia).
  unfold stdout_fwritex, stdout_towrite, upd_so, mupd, rd_so, mbind, mget, mret. cbn [ebind bind fst snd].
  rewrite ACT. unfold STDOUT_BUFSIZ.
  replace (1024 - zlength (so_buf so) <? zlength p) with false by (symmetry; apply Z.ltb_ge; lia).
  destruct (so_lbf_nl so) eqn:NLB.
  - destruct NL as [NL|NL]; [discriminate|]. rewrite NL. cbn [Z.ltb Z.compare]. cbn [ebind bind fst snd].
    change (Z.to_nat 0) with 0%nat. rewrite skipn_O. destruct so; cbn in *; subst; reflexivity.
  - cbn [ebind bind fst snd]. destruct so; cbn in *; subst; reflexivity.
Qed.

Lemma emit_prog_lines : forall k, (k < 500)%nat ->
  emit_prog (so_lines k) = Ret (Ok (tt, emit0_next (so_lines k))).
Proof.
  intros k Hk. unfold emit_prog, pieces_emit_0. cbn [outsk].
  unfold stdout_towrite, upd_so, mupd, mbind, mret. cbn [ebind bind fst snd].
  unfold so_lines, vso_get, vso_set. cbn [so_active so_buf so_lbf_nl so_first].
  pose proof (zlength_zeros_out' k) as ZL. unfold zlength in ZL.
  do 5 (rewrite OUT_pure;
    [ cbn [ebind bind fst snd]
    | reflexivity
    | cbn [so_buf]; rewrite ?app_nil_r; unfold zlength; rewrite ?length_app; cbn [length]; lia
    | left; reflexivity
    | unfold OUT_MAX, zlength; cbn; lia ]).
  unfold emit0_next, so_lines. cbn [so_first so_buf]. rewrite !app_nil_r, <- app_assoc. reflexivity.
Qed.

Lemma TT_emit_init : forall (T : unit * stdout_st -> TSet), T (tt, so_lines 0) [] ->
  t_eq (TT (emit_prog stdout_init) T) (t_emit (evw 1 [48; 10]) (T (tt, so_lines 0))).
Proof.
  intros T HT. unfold emit_prog, pieces_emit_0. cbn [outsk].
  unfold stdout_towrite, upd_so, mupd, mbind, mret. rewrite ebind_ret_ok. cbn [fst snd].
  unfold stdout_init, vso_get, vso_set. cbn [so_active so_buf so_lbf_nl so_first].
  do 4 (rewrite OUT_pure;
    [ rewrite ebind_ret_ok; cbn [fst snd]
    | reflexivity
    | cbn [so_buf]; rewrite ?app_nil_r; unfold zlength; cbn [length app]; lia
    | right; reflexivity
    | unfold OUT_MAX, zlength; cbn; lia ]).
  rewrite (@TT_ebind (unit * stdout_st) (unit * stdout_st)). cbn [TT fst snd].
  set (so4 := {| so_active := _ ; so_buf := _ ; so_lbf_nl := _ ; so_first := _ |}).
  assert (E4 : so4 = mkStdout true [48] true true) by reflexivity. rewrite E4. clear so4 E4.
  unfold OUT_stdout. replace (OUT_MAX <? zlength [10]) with false by reflexivity.
  unfold stdout_fwritex, stdout_towrite, upd_so, mupd, rd_so, mbind, mget, mret.
  rewrite !ebind_ret_ok. cbn [fst snd so_active so_buf so_lbf_nl so_first].
  change (STDOUT_BUFSIZ - zlength [48] <? zlength [10]) with false. change (0 <? after_last_nl [10]) with true. cbv iota beta.
  change (firstn (Z.to_nat (after_last_nl [10])) [10]) with [10]. change (skipn (Z.to_nat (after_last_nl [10])) [10]) with (@nil Z).
  rewrite (@TT_ebind (unit * stdout_st) (unit * stdout_st)). cbn [TT fst snd].
  unfold stdout_writefn, upd_so, mupd, rd_so, mbind, mget, mret. rewrite !ebind_ret_ok. cbn [fst snd so_active so_buf so_lbf_nl so_first].
  rewrite ebind_ret_ok. cbn [fst snd].
  rewrite (@TT_ebind (unit * stdout_st) (unit * stdout_st)).
  rewrite (@TT_ebind (sret * stdout_st) (unit * stdout_st)).
  unfold msys, enode. cbn [TT].
  replace (dec_ioctl (efferr ENOTTY)) with (Some (SErr ENOTTY)) by (vm_compute; reflexivity).
  cbn [TT fst snd so_active so_buf so_lbf_nl so_first].
  unfold stdout_stdio_write, rd_so, upd_so, mupd, mbind, mget, mret. rewrite ebind_ret_ok. cbn [fst snd so_active so_buf so_lbf_nl so_first].
  rewrite ebind_ret_ok. cbn [fst snd so_active so_buf so_lbf_nl so_first].
  rewrite (@TT_ebind (unit * stdout_st) (unit * stdout_st)). cbn [TT fst snd so_active so_buf so_lbf_nl so_first app].
  unfold stdio_writev. change (iov_start [48] [10]) with [[48]; [10]].
  eapply t_eq_trans.
  { apply (TT_wv_loop (WV_FUEL [[48]; [10]]) 1 [[48]; [10]] (mkStdout true [48] false false));
      [cbn; lia | unfold WV_FUEL, iov_total, zlength; cbn; lia | unfold iov_total, zlength; cbn; lia | ].
    exact HT. }
  apply t_eq_refl.
Qed.

Lemma tok_emit_init : tok [1] (emit_prog stdout_init).
Proof.
  unfold emit_prog, pieces_emit_0. cbn [outsk].
  unfold stdout_towrite, upd_so, mupd, mbind, mret. rewrite ebind_ret_ok. cbn [fst snd].
  unfold stdout_init, vso_get, vso_set. cbn [so_active so_buf so_lbf_nl so_first].
  do 4 (rewrite OUT_pure;
    [ rewrite ebind_ret_ok; cbn [fst snd]
    | reflexivity
    | cbn [so_buf]; rewrite ?app_nil_r; unfold zlength; cbn [length app]; lia
    | right; reflexivity
    | unfold OUT_MAX, zlength; cbn; lia ]).
  apply tok_ebind; [| intros x; exact I].
  set (so4 := {| so_active := _ ; so_buf := _ ; so_lbf_nl := _ ; so_first := _ |}).
  assert (E4 : so4 = mkStdout true [48] true true) by reflexivity. rewrite E4. clear so4 E4.
  unfold OUT_stdout. replace (OUT_MAX <? zlength [10]) with false by reflexivity.
  unfold stdout_fwritex, stdout_towrite, upd_so, mupd, rd_so, mbind, mget, mret.
  rewrite !ebind_ret_ok. cbn [fst snd so_active so_buf so_lbf_nl so_first].
  change (STDOUT_BUFSIZ - zlength [48] <? zlength [10]) with false. change (0 <? after_last_nl [10]) with true. cbv iota beta.
  change (firstn (Z.to_nat (after_last_nl [10])) [10]) with [10].
  apply tok_ebind; [| intros x; exact I].
  unfold stdout_writefn, upd_so, mupd, rd_so, mbind, mget, mret. rewrite !ebind_ret_ok. cbn [fst snd so_active so_buf so_lbf_nl so_first].
  rewrite ebind_ret_ok. cbn [fst snd].
  unfold msys, enode. rewrite !ebind_vis. cbn [tok]. split; [left; reflexivity|].
  replace (dec_ioctl (efferr ENOTTY)) with (Some (SErr ENOTTY)) by (vm_compute; reflexivity).
  rewrite !ebind_ret_ok. cbn [fst snd so_active so_buf so_lbf_nl so_first].
  unfold stdout_stdio_write, rd_so, upd_so, mupd, mbind, mget, mret. rewrite !ebind_ret_ok. cbn [fst snd so_active so_buf so_lbf_nl so_first].
  apply tok_ebind; [| intros x; exact I].
  unfold stdio_writev. change (iov_start [48] [10]) with [[48]; [10]].
  apply tok_wv_loop; [left; reflexivity | cbn; lia | unfold WV_FUEL, iov_total, zlength; cbn; lia | unfold iov_total, zlength; cbn; lia].
Qed.

Lemma TT_emit : forall so (T : unit * stdout_st -> TSet),
  (so = stdout_init \/ exists k, (k < 500)%nat /\ so = so_lines k) -> T (tt, emit0_next so) [] ->
  t_eq (TT (emit_prog so) T) (t_emit (evw 1 (emit0_out so)) (T (tt, emit0_next so))).
Proof.
  intros so T [-> | (k & Hk & ->)] HT.
  - exact (TT_emit_init T HT).
  - rewrite (emit_prog_lines k Hk). cbn [TT]. unfold emit0_out, so_lines. cbn [so_first evw map].
    apply t_eq_sym, t_emit_nil_eq. exact HT.
Qed.

Lemma tok_emit : forall so, (so = stdout_init \/ exists k, (k < 500)%nat /\ so = so_lines k) -> tok [1] (emit_prog so).
Proof.
  intros so [-> | (k & Hk & ->)].
  - exact tok_emit_init.
  - rewrite (emit_prog_lines k Hk). cbn. exact I.
Qed.

Definition leaf_so (so' : stdout_st) (r : exc (unit * stdout_st)) : Prop :=
  match r with Ok q => snd q = so' | Unr => True end.

Lemma leaves_emit_init : tforall (leaf_so (so_lines 0)) (emit_prog stdout_init).
Proof.
  unfold emit_prog, pieces_emit_0. cbn [outsk].
  unfold stdout_towrite, upd_so, mupd, mbind, mret. rewrite ebind_ret_ok. cbn [fst snd].
  unfold stdout_init, vso_get, vso_set. cbn [so_active so_buf so_lbf_nl so_first].
  do 4 (rewrite OUT_pure;
    [ rewrite ebind_ret_ok; cbn [fst snd]
    | reflexivity
    | cbn [so_buf]; rewrite ?app_nil_r; unfold zlength; cbn [length app]; lia
    | right; reflexivity
    | unfold OUT_MAX, zlength; cbn; lia ]).
  set (so4 := {| so_active := _ ; so_buf := _ ; so_lbf_nl := _ ; so_first := _ |}).
  assert (E4 : so4 = mkStdout true [48] true true) by reflexivity. rewrite E4. clear so4 E4.
  unfold ebind at 1. eapply (tforall_bind (leaf_so (so_lines 0))); [| intros [|[[] s']] H; cbn in *; [exact I| exact H]].
  unfold OUT_stdout. replace (OUT_MAX <? zlength [10]) with false by reflexivity.
  unfold stdout_fwritex, stdout_towrite, upd_so, mupd, rd_so, mbind, mget, mret.
  rewrite !ebind_ret_ok. cbn [fst snd so_active so_buf so_lbf_nl so_first].
  change (STDOUT_BUFSIZ - zlength [48] <? zlength [10]) with false. change (0 <? after_last_nl [10]) with true. cbv iota beta.
  change (firstn (Z.to_nat (after_last_nl [10])) [10]) with [10]. change (skipn (Z.to_nat (after_last_nl [10])) [10]) with (@nil Z).
  unfold ebind at 1. eapply (tforall_bind (leaf_so (so_lines 0))); [| intros [|[[] s']] H; cbn in *; [exact I| subst s'; reflexivity]].
  unfold stdout_writefn, upd_so, mupd, rd_so, mbind, mget, mret. rewrite !ebind_ret_ok. cbn [fst snd so_active so_buf so_lbf_nl so_first].
  rewrite ebind_ret_ok. cbn [fst snd].
  unfold ebind at 1. eapply (tforall_bind (leaf_so (mkStdout true [48] false false))).
  - unfold msys, enode, ebind. cbn [ITree.bind tforall]. intros x.
    destruct (dec_ioctl x) as [[e|v]|]; cbn; [reflexivity | exact I | exact I].
  - intros [|[[] s']] H; [exact I|]. cbn [leaf_so fst snd] in H. subst s'.
    unfold stdout_stdio_write, rd_so, upd_so, mupd, mbind, mget, mret. rewrite !ebind_ret_ok. cbn [fst snd so_active so_buf so_lbf_nl so_first].
    unfold ebind at 1. eapply tforall_bind; [apply stdio_writev_leaves|].
    intros [|[[] s']] H; [exact I|]. cbn [leaf_so fst snd] in H. subst s'. reflexivity.
Qed.

Lemma leaves_emit : forall so, (so = stdout_init \/ exists k, (k < 500)%nat /\ so = so_lines k) ->
  tforall (leaf_so (emit0_next so)) (emit_prog so).
Proof.
  intros so [-> | (k & Hk & ->)].
  - exact leaves_emit_init.
  - rewrite (emit_prog_lines k Hk). cbn. reflexivity.
Qed.
