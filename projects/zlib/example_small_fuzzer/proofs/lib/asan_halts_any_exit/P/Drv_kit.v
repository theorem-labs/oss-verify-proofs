(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Drv_kit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 5 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)



From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP MonadX.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.MallocP Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import Prelim STree Malloc Monad Stdio ZApi ZHarness ZInst ZTarget Target Driver Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Str_tac.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Exit Printf_stdio_iface Zlib_iface Driver_iface.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P.Str_tac.Layout OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P.Exit OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P.Printf_stdio_iface OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P.Zlib_iface OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P.Driver_iface.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_Drv_kit () := "I47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes6option00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Stdio9stdout_st00C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P7Drv_kit<WithCeiling08agree_onC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P7Drv_kit<WithCeiling0;stdout_addrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P4Exit;stdout_fileI47Corelib4Init5Logic2ex00I47Corelib4Init9Datatypes4list00I47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Image5psegsK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P7Str_tac6Layout:file_cellsI47Corelib4Init9Datatypes4bool00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Stdio9so_activeC56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Prelim7zlengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Stdio6so_bufC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Stdio8so_firstC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Stdio9so_lbf_nlI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z4landC45stdpp9bitvector;definitions;bv_unsignedK47Corelib4Init9Datatypes4list02I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell00K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell05K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K47Corelib4Init9Datatypes4list01C47Corelib5Lists7ListDef6firstnC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Stdio8to_bytesC56Stdlib6ZArith6BinInt1Z2leK47Corelib4Init9Datatypes4bool02K47Corelib4Init5Logic2ex01K47Corelib4Init5Logic3and01C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P7Drv_kit<WithCeiling0>rw_cells_agreeC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells:cells_sizeK47Corelib4Init5Logic2or01C46Stdlib9micromega;ZifyClasses7rew_iffC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses6eq_iffK47Corelib4Init5Logic2eq01C46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega8ZifyInst7Inj_Z_ZC46Stdlib9micromega;ZifyClasses5mkappI47Corelib4Init9Datatypes3nat00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr03K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK47Corelib4Init5Logic2or02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem8bytes_atC46Stdlib5Lists4List9nth_errorC56Stdlib6ZArith6BinInt1Z6to_natK47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem2waC47Corelib4Init5Logic8eq_ind_rC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Arr?nth_error_splitC47Corelib4Init9Datatypes3appC46Stdlib9micromega;ZifyClasses;rew_iff_revC56Stdlib6ZArith6BinInt1Z3maxC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega=RingMicromega3Op201C47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismC47Corelib7Classes?RelationClasses=eq_TransitiveC47Corelib7Classes9MorphismsNReflexive_partial_app_morphismC47Corelib7Classes9Morphisms:respectfulI4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00C47Corelib7Classes9Morphisms@reflexive_properC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes9MorphismsJreflexive_eq_dom_reflexiveC47Corelib7Classes?RelationClasses<eq_ReflexiveC47Corelib7Classes9Morphisms?eq_proper_proxyC46Stdlib;setoid_ring>Algebra_syntax8equalityC46Stdlib;setoid_ring6Ncring;eq_notationC57Corelib7BinNums6PosDef3Pos3addC56Stdlib6ZArith6BinInt1Z7pos_subC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3oppC46Stdlib;setoid_ring>Ncring_initial4ZopsC46Stdlib;setoid_ring6Ncring>ring_plus_compC46Stdlib;setoid_ring>Ncring_initial2ZrC47Corelib7Classes?RelationClasses8symmetryC47Corelib7Classes?RelationClasses<eq_SymmetricC47Corelib5Lists7ListDef5skipnC35stdpp7tactics<f_equal_helpC47Corelib4Init3Nat3subC56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib5Arith8PeanoNat3Nat8sub_diagC46Stdlib5Lists4List:skipn_all2I47Corelib4Init5Peano2le00C56Stdlib6ZArith4Znat5Nat2Z6inj_leC46Stdlib5Lists4List9skipn_appC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem@bytes_at_ov_readC47Corelib4Init3Nat3addC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC56Stdlib6ZArith4Znat5Nat2Z8inj_succC46Stdlib5Lists4List:length_appC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P7Drv_kit<WithCeiling1<upd_so_keepsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P7Drv_kit5keepsI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec4Prog6PState00C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P7Drv_kit<WithCeiling16but_soC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Stdio6upd_soC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec4Prog5ps_soC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec4Prog9set_so_psC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P7Drv_kit<WithCeiling1Bstdio_writev_keepsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Stdio<stdio_writevC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P7Drv_kit:keeps_bindC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Monad5mbindC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Monad4mgetC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Monad4mretC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Monad1MK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Stdio9stdout_st01I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6Decode4sret00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Monad4msysK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes4node05C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Stdio:TIOCGWINSZC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6Decode9dec_ioctlC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Monad4munrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P7Drv_kit9keeps_getC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P7Drv_kit8keeps_ifC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P7Drv_kit9keeps_sysC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P7Drv_kit9keeps_unrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P7Drv_kit9keeps_retC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Stdio>stdout_writefnC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Stdio:out_piecesC47Corelib4Init9Datatypes8list_indC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Stdio>stdout_fwritexC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P7Drv_kit<WithCeiling1Dstdout_writefn_keepsC56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Stdio=STDOUT_BUFSIZC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Stdio=after_last_nlC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Stdio>stdout_vprintfC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec4Prog4bptrI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Malloc4cptrC47Corelib4Init5Logic3iffC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Malloc<Malloc_iface8bptr_eqbI47Corelib7Numbers7BinNums1N00K47Corelib4Init9Datatypes4prod01C47Corelib4Init9Datatypes4andbC56Stdlib6NArith6BinNat1N3eqbC56Stdlib6ZArith6BinInt1Z3eqbC47Corelib7Classes?RelationClasses>iff_TransitiveC46Stdlib4Bool4Bool=andb_true_iffC47Corelib7Classes>Morphisms_Prop@and_iff_morphismC47Corelib7Classes9MorphismsFreflexive_proper_proxyC47Corelib7Classes?RelationClasses=iff_ReflexiveC56Stdlib6NArith6BinNat1N6eqb_eqC56Stdlib6ZArith6BinInt1Z6eqb_eqC47Corelib4Init5Logic7f_equalC47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3snd".
Open Scope Z_scope.

Notation psegs := Image.psegs.
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.




From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import Rnd.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Definition agree_on (P : Z -> Prop) (m m' : mem) : Prop :=
  forall a, 0 <= a < 2^64 -> P a ->
    m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).

Lemma agree_on_refl : forall P m, agree_on P m m.
Proof. intros P m a _ _. auto. Qed.
Lemma agree_on_trans : forall P m1 m2 m3, agree_on P m1 m2 -> agree_on P m2 m3 -> agree_on P m1 m3.
Proof. intros P m1 m2 m3 H1 H2 a Ha HP. destruct (H1 a Ha HP) as [E1 W1]. destruct (H2 a Ha HP) as [E2 W2]. split; [congruence|auto]. Qed.
Lemma agree_on_mono : forall (P P' : Z -> Prop) m m', agree_on P m m' -> (forall a, P' a -> P a) -> agree_on P' m m'.
Proof. intros P P' m m' H HP a Ha Hp. apply H; auto. Qed.

Lemma agree_on_of_munch : forall W m m', munch W m m' -> wmono psegs m m' -> agree_on (fun a => outside W a) m m'.
Proof.
  intros W m m' MU WM a Ha Ho. split; [| intros H; apply WM; exact H].
  apply MU. unfold wa. rewrite unsigned_lit by lia. exact Ho.
Qed.


Lemma agree_of_heap_pres : forall LB SP m m', rheap_pres LB SP m m' -> agree_on (rclient_addr LB SP) m m'.
Proof. intros LB SP m m' H. exact H. Qed.
Lemma agree_of_lx_pres : forall LB SP X m m', lx_pres LB SP X m m' -> agree_on (lx_client LB SP X) m m'.
Proof. intros LB SP X m m' H. exact H. Qed.
Lemma agree_of_drv_pres : forall LB SP m m', rdrv_pres LB SP m m' -> agree_on (lx_client LB SP DRVW) m m'.
Proof. intros LB SP m m' H. exact H. Qed.

Lemma bytes_at_agree : forall P m m' A bs,
  agree_on P m m' -> bytes_at psegs m A bs -> (forall a, A <= a < A + Z.of_nat (length bs) -> P a) ->
  bytes_at psegs m' A bs.
Proof.
  intros P m m' A bs HP (H0 & H1 & HB) HR. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite <- (HB i Hi). unfold mrd.
  destruct (HP (A + Z.of_nat i) ltac:(lia) ltac:(apply HR; lia)) as [E _]. rewrite E. reflexivity.
Qed.

Lemma wr_at_agree : forall P m m' A n,
  agree_on P m m' -> wr_at psegs m A n -> (forall a, A <= a < A + n -> P a) -> wr_at psegs m' A n.
Proof.
  intros P m m' A n HP (H0 & H1 & HW) HR. split; [exact H0|]. split; [exact H1|].
  intros i Hi. destruct (HP (A + i) ltac:(lia) ltac:(apply HR; lia)) as [_ W]. apply W. apply HW. exact Hi.
Qed.

Lemma rw_cells_agree : forall P m m' A cs,
  agree_on P m m' -> rw_cells psegs m A cs -> (forall a, A <= a < A + Z.of_nat (cells_size cs) -> P a) ->
  rw_cells psegs m' A cs.
Proof.
  intros P m m' A cs HP [[Hwf HB] HW] HR. split; [split; [exact Hwf|]|].
  - eapply bytes_at_agree; eauto. rewrite cells_bytes_length by assumption. exact HR.
  - eapply wr_at_agree; eauto.
Qed.

Lemma stk_agree : forall P m m' lo hi,
  agree_on P m m' -> stk psegs m lo hi -> (forall a, lo <= a < hi -> P a) -> stk psegs m' lo hi.
Proof.
  intros P m m' lo hi HP ST HR. destruct ST as (H0 & H1 & HW). split; [exact H0|]. split; [exact H1|].
  intros i Hi. destruct (HP i ltac:(lia) ltac:(apply HR; lia)) as [E W]. destruct (HW i Hi) as [W0 [b Hb]].
  split; [apply W, W0|]. exists b. unfold mrd in *. rewrite E. exact Hb.
Qed.


Definition stdout_addr (a : Z) : Prop := (RSTDOUT <= a < RSTDOUT + 232) \/ (RSTDOUT_BUF <= a < RSTDOUT_BUF + 1024).
Definition stderr_addr (a : Z) : Prop := RSTDERR <= a < RSTDERR + 232.
Definition ssp_addr (a : Z) : Prop := (got_ssp <= a < got_ssp + 8) \/ (ssp_guard <= a < ssp_guard + 8).
Definition lxs_addr (a : Z) : Prop :=
  (LX_GOT_STDERR <= a < LX_GOT_STDERR + 8) \/ (LX_STDERR_PTR <= a < LX_STDERR_PTR + 8).

Definition zls_addr (a : Z) : Prop :=
  (ZL_RELRO_LO <= a < ZL_RELRO_HI) \/ (ZL_GOT_LO <= a < ZL_GOT_HI) \/ (ZH_STATICS <= a < ZH_STATICS + 16) \/ (ZL_MREPL <= a < ZL_MREPL + 4).

Lemma stdout_file_agree : forall P m m' so,
  agree_on P m m' -> (forall a, stdout_addr a -> P a) -> stdout_file m so -> stdout_file m' so.
Proof.
  ltac2:(KReplay.run1 (kr_t_Drv_kit ()) [] "p%1p%2p'2g0000S10p-0pB1000g000NS11g0011S12g001OS13Q13Q13Q13Q13Q13g0024S14O1O1S15O1S16O1O1O1S17O1S18O1S19g002YQ11Q12Q16O1O1S1:O1pB1000S1;Q1;g003;g004Wf3f2f1O3Q10g006<f0O1f6f1O1pB1000i201apB1120g007dS1<f4f2O2g009<S1=Q19Q19Q1=Q19Q19Q1=g009VS1>Q1:O1S1?Q1?Q1=Q1?Q1?g00:6S1@g00:QS1Ag00;hS1Bf9g00==S1CQ13Q13Q13Q13g00=[S1DQ1DQ13Q13Q13Q1DQ13Q13Q13Q1DQ13Q1DQ13Q14O1O1S1EO1S1FO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1Gg00>@S1Hf3g00?aS1IQ10g00@AS1Jf7O1g00A[S1KQ1CQ13Q13Q13Q13Q13Q1DQ1DQ13Q1DQ1DQ13Q1DQ13Q1DQ13Q1DQ1EO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1LQ1CQ13Q13Q13Q13Q17O1O1O1O1O1S1MO2S1Ng00B8S1On0100000020100Q1IQ10Q1Jf7O1Q1KQ1Lg00BVS1PQ10g00CoS1Qf7O1O2S1RO2Q1On0100000020000Q1IQ10Q1Jf7O1Q1LQ1On0100000020000Q1IQ10g00EFS1Sf7O1Q1CQ13Q13Q13Q1DQ1DQ13Q13Q1DQ13Q1DQ13Q1DQ13Q1DQ16O1O1O1O1S1TO1O1O1O1O1O1O1O1O1O1O1S1UQ1CQ13Q13Q13Q13Q13Q13Q13Q13Q1DQ13Q1TO1O1O1O1O1O1O1O1O1O1O1S1Vn0100000020000Q1LQ1MQ1CQ14O1f2Q1IQ10g00F_S1Wf7O1Q1CQ1FO1S1XQ1CQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ1DQ14O1O1S1YO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1Zn0100000020001f1O;O4Q1@g00H9S1[Q10g00HSS1\g00I1S1]Q18f3O2Q1CQ13Q13Q13Q1DQ15O1O1O1O1O1S1^O2Q1OO3S1_Q1@Q1AQ1Bf9Q1Lg00I[S1`g00J;S1ag00KQS1bg00LgS1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cQ1cg00MFO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1dO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1ef0O2g00MeS1fQ1aO1O3S1gO4Q1@Q1[Q1?g00NES1hQ1:g00NdS1iQ10Q1Qf7O1O2f0O3g00ODS1jQ1Qf7O1O1O3Q1@g00P]S1kQ1RQ1MO2Q1[Q1IQ1Jf7O1g00Q9S1lO3Q1[Q1>Q10O1Q1Qf8O1Q1fQ10O1O3pB1000O2O2O2O2O2i218bufbytespB0121O2i224tailpB0122O2i234modepB0123O2i245flagspB0124Q1<f5f4O2f0Q19Q1=Q19Q19Q1=Q1?Q1?Q1=Q1?Q1?Q1@Q1AQ1Bf;Q1GQ1Hf3Q1IQ10Q1Jf9O1Q1NQ1On0100000020100Q1IQ10Q1Jf9O1Q1KQ1LQ1PQ10Q1Qf9O1O2S1mO2Q1On0100000020000Q1IQ10Q1Jf9O1Q1LQ1On0100000020000Q1IQ10Q1Sf9O1Q1UQ1Vn0100000020000Q1LQ1MQ1CQ14O1f2Q1IQ10Q1Wf9O1Q1XQ1Zn0100000020001f1O;O4Q1@Q1_Q1@Q1AQ1Bf;Q1LQ1gO4Q1@Q1[Q1?Q1hQ1:Q1iQ10Q1Qf9O1O2f0O3Q1jQ1Qf9O1O1O3Q1@Q1kQ1mQ1MO2Q1[Q1IQ1Jf9O1Q1lO3Q1[Q1>Q10O1Q1Qf:O1Q1fQ10O1O3pB1000O2O2O2O2O2pB0121O2pB0122O2pB0123O2Q1=Q19Q19Q1=Q1?Q1?Q1=Q1?Q1?Q1@Q1AQ1Bf<Q1GQ1Hf4Q1IQ10Q1Jf:O1Q1NQ1On0100000020100Q1IQ10Q1Jf:O1Q1KQ1LQ1PQ10Q1Qf:O1O2S1nO2Q1On0100000020000Q1IQ10Q1Jf:O1Q1LQ1On0100000020000Q1IQ10Q1Sf:O1Q1UQ1Vn0100000020000Q1LQ1MQ1CQ14O1f2Q1IQ10Q1Wf:O1Q1XQ1Zn0100000020001f1O;O4Q1@Q1[Q10Q1\Q1]Q18f4O2Q1^O2Q1OO3Q1@Q1AQ1Bf<Q1LQ1gO4Q1@Q1[Q1?Q1hQ1:Q1iQ10Q1Qf:O1O2f0O3Q1jQ1Qf:O1O1O3Q1@Q1kQ1nQ1MO2Q1[Q1IQ1Jf:O1Q1lO3Q1[Q1>Q10O1Q1Qf;O1Q1fQ10O1O3pB1000O2O2O2O2O2pB0121O2pB0122O2pB0123Q1<f9f8O2f0Q19Q1=Q1?Q1?Q1=Q1?Q1?Q1@Q1AQ1Bf>Q1GQ1Hf6Q1IQ10Q1Jf<O1Q1NQ1On0100000020100Q1IQ10Q1Jf<O1Q1KQ1LQ1PQ10Q1Qf<O1O2S1oO2Q1On0100000020000Q1IQ10Q1Jf<O1Q1LQ1On0100000020000Q1IQ10Q1Sf<O1Q1UQ1Vn0100000020000Q1LQ1MQ1CQ14O1f2Q1IQ10Q1Wf<O1Q1XQ1Zn0100000020001f1O;O4Q1@Q1[Q10Q1\Q1]Q18f6O2Q1^O2Q1OO3Q1@Q1AQ1Bf>Q1LQ1gO4Q1@Q1[Q1?Q1hQ1:Q1iQ10Q1Qf<O1O2f0O3Q1jQ1Qf<O1O1O3Q1@Q1kQ1oQ1MO2Q1[Q1IQ1Jf<O1Q1lO3Q1[Q1>Q10O1Q1Qf=O1Q1fQ10O1O3pB1000O2O2O2O2O2pB0121O2pB0122O2Q1=Q1?Q1?Q1=Q1?Q1?Q1@Q1AQ1Bf?Q1GQ1Hf7Q1IQ10Q1Jf=O1Q1NQ1On0100000020100Q1IQ10Q1Jf=O1Q1KQ1LQ1PQ10Q1Qf=O1O2S1pO2Q1On0100000020000Q1IQ10Q1Jf=O1Q1LQ1On0100000020000Q1IQ10Q1Sf=O1Q1UQ1Vn0100000020000Q1LQ1MQ1CQ14O1f3Q1IQ10Q1Wf=O1Q1XQ1Zn0100000020001f1O;O4Q1@Q1[Q10Q1\Q1]Q18f7O2Q1^O2Q1OO3Q1@Q1AQ1Bf?Q1LQ1gO4Q1@Q1[Q1?Q1hQ1:Q1iQ10Q1Qf=O1O2f0O3Q1jQ1Qf=O1O1O3Q1@Q1kQ1pQ1MO2Q1[Q1IQ1Jf=O1Q1lO3Q1[Q1>Q10O1Q1Qf>O1Q1fQ10O1O3pB1000O2O2O2O2O2pB0121O2pB0122Q1<f=f<O2f0Q1?Q1=Q1?Q1?Q1@Q1AQ1BfAQ1GQ1Hf9Q1IQ10Q1Jf?O1Q1NQ1On0100000020100Q1IQ10Q1Jf?O1Q1KQ1LQ1PQ10Q1Qf?O1O2S1qO2Q1On0100000020000Q1IQ10Q1Jf?O1Q1LQ1On0100000020000Q1IQ10Q1Sf?O1Q1UQ1Vn0100000020000Q1LQ1MQ1CQ14O1f5Q1IQ10Q1Wf?O1Q1XQ1Zn0100000020001f1O;O4Q1@Q1[Q10Q1\Q1]Q18f9O2Q1^O2Q1OO3Q1@Q1AQ1BfAQ1LQ1gO4Q1@Q1[Q1?Q1hQ1:Q1iQ10Q1Qf?O1O2f0O3Q1jQ1Qf?O1O1O3Q1@Q1kQ1qQ1MO2Q1[Q1IQ1Jf?O1Q1lO3Q1[Q1>Q10O1Q1Qf@O1Q1fQ10O1O3pB1000O2O2O2O2O2pB0121O2Q1=Q1?Q1?Q1@Q1AQ1BfBQ1GQ1Hf:Q1IQ10Q1Jf@O1Q1NQ1On0100000020100Q1IQ10Q1Jf@O1Q1KQ1LQ1PQ10Q1Qf@O1O2S1rO2Q1On0100000020000Q1IQ10Q1Jf@O1Q1LQ1On0100000020000Q1IQ10Q1Sf@O1Q1UQ1Vn0100000020000Q1LQ1MQ1CQ14O1f6Q1IQ10Q1Wf@O1Q1XQ1Zn0100000020001f2O;O4Q1@Q1[Q10Q1\Q1]Q18f:O2Q1^O2Q1OO3Q1@Q1AQ1BfBQ1LQ1gO4Q1@Q1[Q1?Q1hQ1:Q1iQ10Q1Qf@O1O2f0O3Q1jQ1Qf@O1O1O3Q1@Q1kQ1rQ1MO2Q1[Q1IQ1Jf@O1Q1lO3Q1[Q1>Q10O1Q1QfAO1Q1fQ10O1O3pB1000O2O2O2O2O2pB0121Q1<fAf@O2f0Q1?Q1@Q1AQ1BfDQ1GQ1Hf<Q1IQ10Q1JfBO1Q1NQ1On0100000020100Q1IQ10Q1JfBO1Q1KQ1LQ1PQ10Q1QfBO1O2S1sO2Q1On0100000020000Q1IQ10Q1JfBO1Q1LQ1On0100000020000Q1IQ10Q1SfBO1Q1UQ1Vn0100000020000Q1LQ1MQ1CQ14O1f8Q1IQ10Q1WfBO1Q1XQ1Zn0100000020001f4O;O4Q1@Q1[Q10Q1\Q1]Q18f<O2Q1^O2Q1OO3Q1@Q1AQ1BfDQ1LQ1gO4Q1@Q1[Q1?Q1hQ1:Q1iQ10Q1QfBO1O2f0O3Q1jQ1QfBO1O1O3Q1@Q1kQ1sQ1MO2Q1[Q1IQ1JfBO1Q1lO3Q1[Q1>Q10O1Q1QfCO1Q1fQ10O1O3pB1000O2O2O2O2O2Q1@Q1AQ1BfEQ1GQ1Hf=Q1IQ10Q1JfCO1Q1NQ1On0100000020100Q1IQ10Q1JfCO1Q1KQ1LQ1PQ10Q1QfCO1O2S1tO2Q1On0100000020000Q1IQ10Q1JfCO1Q1LQ1On0100000020000Q1IQ10Q1SfCO1Q1UQ1Vn0100000020000Q1LQ1MQ1CQ14O1f9Q1IQ10Q1WfCO1Q1XQ1Zn0100000020001f5O;O4Q1@Q1[Q10Q1\Q1]Q18f=O2Q1^O2Q1OO3Q1@Q1AQ1BfEQ1LQ1`Q1aQ1bQ1ef1O2Q1fQ1aO1O3O4Q1@Q1[Q1?Q1hQ1:Q1iQ10Q1QfCO1O2f1O3Q1jQ1QfCO1O1O3Q1@Q1kQ1tQ1MO2Q1[Q1IQ1JfCO1Q1lO3Q1[Q1>Q10O1Q1QfDO1Q1fQ10O1O3pB1000O2O2O2O2Q1<fEfDO2f0Q1AQ1BfGQ1GQ1Hf?Q1IQ10Q1JfEO1Q1NQ1On0100000020100Q1IQ10Q1JfEO1Q1KQ1LQ1PQ10Q1QfEO1O2O2Q1On0100000020000Q1IQ10Q1JfEO1Q1LQ1On0100000020000Q1IQ10Q1SfEO1Q1UQ1Vn0100000020000Q1LQ1MQ1CQ14O1f;Q1IQ10Q1WfEO1Q1XQ1Zn0100000020001f7O;O4Q1@Q1[Q10Q1\Q1]Q18f@O2Q1^O2Q1OO3Q1@Q1AQ1BfHQ1LQ1`Q1aQ1bQ1ef4O2Q1fQ1aO1O3O4Q1@Q1[Q1?Q1hQ1:Q1iQ10Q1QfFO1O2f4O3Q1jQ1QfFO1O1O3Q1@Q1kQ1PQ10Q1QfFO1O2Q1MO2Q1[Q1IQ1JfFO1Q1lO3Q1[Q1>Q10O1Q1QfGO1Q1fQ10O1O3pB1000O2O2O2O2Q1@Q1[Q10Q1\Q1]Q18fAO2Q1^O2Q1OO3Q1@Q1AQ1BfIQ1LQ1`Q1aQ1bQ1ef5O2Q1fQ1aO1O3O4Q1@Q1[Q1?Q1hQ1:Q1iQ10Q1QfGO1O2f5O3Q1jQ1QfGO1O1O3Q1@Q1kQ1PQ10Q1QfGO1O2Q1MO2Q1[Q1IQ1JfGO1Q1lO3Q1[Q1>Q10O1Q1QfHO1Q1fQ10O1O3pB1000O2O2O2Q1<fIfHO2f0Q1[Q10Q1\Q1]Q18fCO2Q1^O2Q1OO3Q1@Q1AQ1BfLQ1LQ1`Q1aQ1bQ1ef8O2Q1fQ1aO1O3O4Q1@Q1[Q1?Q1hQ1:Q1iQ10Q1QfJO1O2f8O3Q1jQ1QfJO1O1O3Q1@Q1kQ1PQ10Q1QfJO1O2Q1MO2Q1[Q1IQ1JfJO1Q1lO3Q1[Q1>Q10O1Q1QfKO1Q1fQ10O1O3pB1000O2O2O2Q1@Q1AQ1BfMQ1LQ1`Q1aQ1bQ1ef9O2Q1fQ1aO1O3O4Q1@Q1[Q1?Q1hQ1:Q1iQ10Q1QfKO1O2f9O3Q1jQ1QfKO1O1O3Q1@Q1kQ1PQ10Q1QfKO1O2Q1MO2Q1[Q1IQ1JfKO1Q1lO3Q1[Q1>Q10O1Q1QfLO1Q1fQ10O1O3pB1000O2O2Q1<fMfLO2f0Q1AQ1BfOQ1LQ1`Q1aQ1bQ1ef;O2Q1fQ1aO1O3O4Q1@Q1[Q1?Q1hQ1:Q1iQ10Q1QfNO1O2f<O3Q1jQ1QfNO1O1O3Q1@Q1kQ1PQ10Q1QfNO1O2Q1MO2Q1[Q1IQ1JfNO1Q1lO3Q1[Q1>Q10O1Q1QfOO1Q1fQ10O1O3pB1000O2O2Q1@Q1[Q1?Q1hQ1:Q1iQ10Q1QfOO1O2f=O3Q1jQ1QfOO1O1O3Q1@Q1kQ1PQ10Q1QfOO1O2Q1MO2Q1[Q1IQ1JfOO1Q1lO3Q1[Q1>Q10O1Q1QfPO1Q1fQ10O1O3pB1000O2Q1<fQfPO2f0Q1[Q1?Q1hQ1:Q1iQ10Q1QfQO1O2f?O3Q1jQ1QfQO1O1O3Q1@Q1kQ1PQ10Q1QfRO1O2Q1MO2Q1[Q1IQ1JfRO1Q1lO3Q1[Q1>Q10O1Q1QfSO1Q1fQ10O1O3pB1000O2Q1@Q1kQ1PQ10Q1QfSO1O2Q1MO2Q1[Q1IQ1JfSO1Q1lO3Q1[Q1>Q10O1Q1QfTO1Q1fQ10O1O3pB1000Q1<fUfTO2f0Q1kQ1PQ10Q1QfUO1O2Q1MO2Q1[Q1IQ1JfVO1Q1lO3Q1[Q1>Q10O1Q1QfWO1Q1fQ10O1O3pB1000g00QYS1uQ19Q19Q1=Q19Q19Q1=Q1?Q1?Q1=Q1?Q1?Q1@Q1AQ1Bf\Q1GQ1Hf3Q1IQ10Q1Jf[O1Q1NQ1On0100000020100Q1IQ10Q1Jf[O1Q1KQ1LQ1PQ10Q1Qf[O1O2S1vO2Q1On0100000020000Q1IQ10Q1Jf[O1Q1LQ1On0100000020000Q1IQ10Q1Sf[O1Q1UQ1Vn0100000020000Q1LQ1MQ1CQ14O1f2Q1IQ10Q1Wf[O1Q1XQ1Zn0100000020001f1O;O4Q1@Q1_Q1@Q1AQ1Bf\Q1LQ1gO4Q1@Q1[Q1?Q1hQ1:Q1iQ10Q1Qf[O1O2f0O3Q1jQ1Qf[O1O1O3Q1@Q1kQ1vQ1MO2Q1[Q1IQ1Jf[O1Q1lO3Q1[Q1>Q10O1Q1Qf\O1Q1fQ10O1O3pB1000O2O2O2O2O2pB0121O2pB0122O2pB0123O2pB0124fQQ1uQ19Q19Q1=Q1?Q1?Q1=Q1?Q1?Q1@Q1AQ1Bf[Q1GQ1HfTQ1IQ10Q1JfZO1Q1NQ1On0100000020100Q1IQ10Q1JfZO1Q1KQ1LQ1PQ10Q1QfZO1O2S1wO2Q1On0100000020000Q1IQ10Q1JfZO1Q1LQ1On0100000020000Q1IQ10Q1SfZO1Q1UQ1Vn0100000020000Q1LQ1MQ1CQ14O1f2Q1IQ10Q1WfZO1Q1XQ1Zn0100000020001f1O;O4Q1@Q1[Q10Q1\Q1]Q18fTO2Q1^O2Q1OO3Q1@Q1AQ1Bf[Q1LQ1gO4Q1@Q1[Q1?Q1hQ1:Q1iQ10Q1QfZO1O2f0O3Q1jQ1QfZO1O1O3Q1@Q1kQ1wQ1MO2Q1[Q1IQ1JfZO1Q1lO3Q1[Q1>Q10O1Q1Qf[O1Q1fQ10O1O3pB1000O2O2O2O2O2pB0121O2pB0122O2pB0123fMQ1uQ1?Q1?Q1=Q1?Q1?Q1@Q1AQ1BfZQ1GQ1HfSQ1IQ10Q1JfYO1Q1NQ1On0100000020100Q1IQ10Q1JfYO1Q1KQ1LQ1PQ10Q1QfYO1O2S1xO2Q1On0100000020000Q1IQ10Q1JfYO1Q1LQ1On0100000020000Q1IQ10Q1SfYO1Q1UQ1Vn0100000020000Q1LQ1MQ1CQ14O1fOQ1IQ10Q1WfYO1Q1XQ1Zn0100000020001f1O;O4Q1@Q1[Q10Q1\Q1]Q18fSO2Q1^O2Q1OO3Q1@Q1AQ1BfZQ1LQ1gO4Q1@Q1[Q1?Q1hQ1:Q1iQ10Q1QfYO1O2f0O3Q1jQ1QfYO1O1O3Q1@Q1kQ1xQ1MO2Q1[Q1IQ1JfYO1Q1lO3Q1[Q1>Q10O1Q1QfZO1Q1fQ10O1O3pB1000O2O2O2O2O2pB0121O2pB0122fIQ1uQ1?Q1?Q1@Q1AQ1BfYQ1GQ1HfRQ1IQ10Q1JfXO1Q1NQ1On0100000020100Q1IQ10Q1JfXO1Q1KQ1LQ1PQ10Q1QfXO1O2S1yO2Q1On0100000020000Q1IQ10Q1JfXO1Q1LQ1On0100000020000Q1IQ10Q1SfXO1Q1UQ1Vn0100000020000Q1LQ1MQ1CQ14O1fNQ1IQ10Q1WfXO1Q1XQ1Zn0100000020001fJO;S1zO4Q1@Q1[Q10Q1\Q1]Q18fRO2Q1^O2Q1OO3Q1@Q1AQ1BfYQ1LQ1gO4Q1@Q1[Q1?Q1hQ1:Q1iQ10Q1QfXO1O2f0O3Q1jQ1QfXO1O1O3Q1@Q1kQ1yQ1MO2Q1[Q1IQ1JfXO1Q1lO3Q1[Q1>Q10O1Q1QfYO1Q1fQ10O1O3pB1000O2O2O2O2O2pB0121fEg00R3S1{Q1AQ1BfXQ1GQ1HfQQ1IQ10Q1JfWO1Q1NQ1On0100000020100Q1IQ10Q1JfWO1Q1KQ1LQ1PQ10Q1QfWO1O2S1|O2Q1On0100000020000Q1IQ10Q1JfWO1Q1LQ1On0100000020000Q1IQ10Q1SfWO1Q1UQ1Vn0100000020000Q1LQ1MQ1CQ14O1fMQ1IQ10Q1WfWO1Q1XQ1Zn0100000020001fIO;S1}O4Q1@Q1[Q10Q1\Q1]Q18fQO2Q1^O2Q1OO3S1~Q1@Q1AQ1BfXQ1LQ1`Q1aQ1bQ1efEO2Q1fQ1aO1O3S20O4S21Q1@Q1[Q1?Q1hQ1:Q1iQ10Q1QfWO1O2fEO3Q1jQ1QfWO1O1O3S22Q1@Q1kQ1|Q1MO2S23Q1[Q1IQ1JfWO1Q1lO3Q1[Q1>Q10O1Q1QfXO1Q1fQ10O1O3pB1000S24O2S25O2S26O2S27O2g00RNS28fZfYfXQ1GQ1}fVfAQ10Q1@Q1kQ1Gf0O2S29g00T9S2:f0Q1KQ1Gg00TUS2;g00U5S2<Q1zO1O1O2O2O2fWf1g00VOQ1@Q1kQ1Gf1O2S2=Q2:f1Q1KQ1GQ1CQ13Q13Q13Q1DQ13Q1YO1O1O1O1O1O1S2>O2S2?O2O2S2@Q1@Q1kQ1Lf1O2S2AQ2:f1Q1NO2O2S2Bg00ViS2CQ1@Q2=Q2:f1Q1KQ1GQ2;Q1dO1S2DO2S2EO2S2FO2Q2@g00WPS2GQ2=Q2FQ2=Q2:f1Q1KQ1GQ10f0i251xpB0125Q2>O1S2HO2S2IO2g00X9S2JQ2=Q2=g00X_S2Kp-0Q2=O2Q1[p-0Q2=Q2=O3eO3g00Y9S2LQ10Q10Q2:Q10f0pB0125Q2:Q10Q10g00Y^Q2:f1f0O2O1i261ypB0126pB0125S2Mf1f1Q2KQ10f1O2S2NQ2EQ2Ig00Z<S2OQ10Q10Q10Q10Q10Q10Q1KQ10f0pB0125Q10f0pB0125Q10f0pB0125Q1KQ10Q10Q2KQ10g00ZbQ10Q10g00[EQ1Kf1f0O2O4O2i271mpB0127i281npB0128S2PQ1GQ1GQ2KQ10Q1GO2Q2DQ2Hg00[iS2Qg00\NS2RQ10Q10Q10Q2;Q2;Q10f0pB0125Q10f0pB0125Q2RQ2KQ10Q2;f0O1O2pB0125S2SQ1dQ2>Q2KQ10Q2>O2O<OBO<O6f0O4Q2@Q10Q1fg00\mS2TO1Q1>Q2TO1g00]YQ10f1O2S2Ug00^7S2VQ10O1g00^US2Wg00_9S2XQ10O1g00_dS2Yg00`CS2ZQ2Zg00`cS2[g00aCS2\Q2XQ10O1Q2YQ2ZQ2ZQ2[g00agS2]Q2XQ10O1Q2YQ2ZQ2ZQ2[g00bKS2^Q10g00c6S2_Q10Q1GO2S2`g00cYS2ag00d@Q10Q14O2S2bO4g00dcS2cO7Q2]Q2XQ10O1Q2YQ2ZQ2ZQ2[Q2^Q10Q2bg00eCS2dg00ejS2eQ10Q2`Q2_Q10Q2>O2O3O4Q2cO7O7S2fg00fMS2gQ2ZO1Q2fO8g00foQ2XQ10O1Q2[O2S2hg00gQf0f2Q2KQ1Ig00hCS2iO2Q1[Q1Ig00hcf0f2O2Q2iO3dg00iOQ10Q1Of1O3O4S2ji294__ffpB2129i2:8__varmappB212:i2;5__witpB212;i2<4__x1pB012<Q10Q1@Q29Q2:f0Q2?O2O2Q2@pB1000pB112<f0f3f1O2S2ki2=7__arithpB212=i2>3Ha0pB212>O3O2i2?2HapB012?pB0120O8Q1{Q1~Q27f=Q1{Q21Q26Q28fZfYfXQ1LQ20fVf9Q10Q1@Q1kQ1Lf0O2S2lQ2:f0Q1KQ1LQ2;Q2<Q1`Q1aQ1bQ1efFO2Q1fQ1aO1O3O1O1O2O2O2fWf1g00inQ2@Q2BQ2CQ1@Q2AQ2:f1Q1KQ1LQ2;Q1eO1S2mO2S2nO2S2oO2Q2BQ2GQ2AQ2oQ2AQ2:f1Q1KQ1LQ10f0pB0125Q1MO1S2pO2S2qO2Q2JQ2AQ2AQ2Kp-0Q2AO2Q1[p-0Q2AQ2AO3eO3Q2LQ10Q10Q2:Q10f0pB0125Q2:Q2Mf1f1Q2NQ2nQ2qQ2OQ10Q10Q10Q10Q10Q10Q1KQ10f0pB0125Q10f0pB0125Q10f0pB0125Q1KQ2PQ1LQ1LQ2KQ10Q1LO2Q2mQ2pQ2QQ2RQ10Q10Q10Q2;Q2;Q10f0pB0125Q10f0pB0125Q2SQ1eQ1MQ2KQ10Q1MO2O<OBO<O6f0O4Q2BQ10Q1fQ2TO1Q1>Q2TO1Q2UQ2VQ10O1Q2WQ2XQ10O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ10O1Q2YQ2ZQ2ZQ2[Q2]Q2XQ10O1Q2YQ2ZQ2ZQ2[Q2^Q10Q2_Q10Q1LO2S2rQ2aQ2bO4Q2cO7Q2]Q2XQ10O1Q2YQ2ZQ2ZQ2[Q2^Q10Q2bQ2dQ2eQ10Q2rQ2_Q10Q1MO2O3O4Q2cO7O7S2sQ2gQ2ZO1Q2sO8Q2hQ2jpB2129pB212:pB212;pB012<Q10Q1@Q2lQ2:f0Q1NO2O2Q2BpB1000pB112<Q2kpB212=pB212>O3O2pB012?pB0120O8Q1{Q22Q25f5Q1{Q23Q24f1f0O4O4O4O4O4O4O4O4O4i2@3INApB012@i2A2BLpB012Af1f0O2n2001000000121000000i2B1HpB012Bi2C2BPpB012Cf1f0O2n2001000000121000000pB012Bi2D3BUFpB012Df1f0O2n2111000000121000000pB012Bi2E2FLpB012Ef1f0O2n2011000000121000000pB012Bi2F2FCpB012Ff1f0O2n2111000000121000000pB012Bi2G4bufbpB012Gf1f0O2n2011000000121125000pB012BpB0122f1f0O2n2011000000121125000pB012BpB0123f1f0O2n2011000000121125000pB012BpB0124f1f0O2n2011000000121125000pB012Bi2H2HPpB012Hi2I2AGpB012Ii2J2sopB012Ji2K2m'pB012KpB0127i2L1PpB012Lo").
Qed.

Lemma stderr_wfile_agree : forall P m m',
  agree_on P m m' -> (forall a, stderr_addr a -> P a) -> stderr_wfile m -> stderr_wfile m'.
Proof.
  intros P m m' AG HP (flags & mode & e & wend & tail & FC & FL). exists flags, mode, e, wend, tail. split; [| exact FL].
  eapply rw_cells_agree; [exact AG| exact FC|]. intros a Ha. apply HP. unfold stderr_addr. unfold file_cells in Ha. cbn in Ha. lia.
Qed.

Lemma ssp_cells_agree : forall P m m' c,
  agree_on P m m' -> (forall a, ssp_addr a -> P a) -> ssp_cells m c -> ssp_cells m' c.
Proof.
  intros P m m' c AG HP [H1 H2]. unfold ssp_cells, ssp_addr, got_ssp, ssp_guard in *. split.
  - eapply rw_cells_agree; [exact AG| exact H1|]. intros a Ha. apply HP. cbn in Ha. lia.
  - eapply rw_cells_agree; [exact AG| exact H2|]. intros a Ha. apply HP. cbn in Ha. lia.
Qed.

Lemma lx_statics_agree : forall P m m',
  agree_on P m m' -> (forall a, lxs_addr a -> P a) -> lx_statics m -> lx_statics m'.
Proof.
  intros P m m' AG HP (A1 & A2). unfold lx_statics.
  unfold lxs_addr, LX_GOT_STDERR, LX_STDERR_PTR in *.
  Ltac tr AG HP A := eapply rw_cells_agree; [exact AG| exact A| intros a Ha; apply HP; cbn in Ha; lia].
  split; [tr AG HP A1| tr AG HP A2].
Qed.

Lemma zl_statics_agree : forall P m m',
  agree_on P m m' -> (forall a, zls_addr a -> P a) -> zl_statics m -> zl_statics m'.
Proof.
  intros P m m' AG HP (N1 & N2 & (v1 & v2 & C) & MRP). unfold zl_statics, zls_addr in *.
  assert (TR : forall a : word, P (bv_unsigned a) -> m a = None -> m' a = None).
  { intros a Pa E. pose proof (bv_unsigned_in_range 64 a) as Ra. change (bv_modulus 64) with (2^64) in Ra.
    destruct (AG (bv_unsigned a) Ra Pa) as [E' _]. unfold wa in E'. rewrite Z_to_bv_bv_unsigned in E'. congruence. }
  split; [intros a Ha; apply TR; [apply HP; left; exact Ha| apply N1; exact Ha]|].
  split; [intros a Ha; apply TR; [apply HP; right; left; exact Ha| apply N2; exact Ha]|].
  split; [exists v1, v2; eapply rw_cells_agree; [exact AG| exact C|]; intros a Ha; apply HP; right; right; left; unfold ZH_STATICS in *; cbn in Ha; lia|].
  eapply rw_cells_agree; [exact AG| exact MRP|]. intros a Ha. apply HP. right; right; right. unfold ZL_MREPL in *. cbn in Ha. lia.
Qed.


Lemma stderr_wfile0_agree : forall P m m',
  agree_on P m m' -> (forall a, stderr_addr a -> P a) -> stderr_wfile0 m -> stderr_wfile0 m'.
Proof.
  intros P m m' AG HP (flags & mode & e & wend & tail & F1 & F2 & F3 & F4).
  exists flags, mode, e, wend, tail. split; [| split; [exact F2| split; [exact F3| exact F4]]].
  eapply rw_cells_agree; [exact AG| exact F1|]. intros a Ha. apply HP. unfold stderr_addr. unfold file_cells in Ha. cbn in Ha. lia.
Qed.

Lemma rauxv_ok_agree : forall P m m' B,
  agree_on P m m' -> (forall a, B <= a -> P a) -> (forall a, RAUXV_CELL <= a < RAUXV_CELL + 8 -> P a) ->
  rauxv_ok m B -> rauxv_ok m' B.
Proof.
  intros P m m' B AG HP HC (av & vs & r & rnd & C & A1 & A2 & H).
  exists av, vs, r, rnd. split; [|split; [|split; [|exact H]]].
  - eapply rw_cells_agree; [exact AG| exact C|]. intros a Ha. apply HC. cbn in Ha. lia.
  - eapply bytes_at_agree; [exact AG| exact A1|]. intros a Ha. apply HP. lia.
  - eapply bytes_at_agree; [exact AG| exact A2|]. intros a Ha. apply HP. cbn in Ha. lia.
Qed.


Lemma stdout_addr_client : forall LB SP X a, stdout_addr a -> ~ rin_ivs X a -> lx_client LB SP X a.
Proof.
  intros LB SP X a Ha Hx. split; [exact Hx|]. right; right. unfold stdout_addr, ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO, RMallocRep.RATP, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP in *. lia.
Qed.
Lemma stderr_addr_client : forall LB SP X a, stderr_addr a -> ~ rin_ivs X a -> lx_client LB SP X a.
Proof.
  intros LB SP X a Ha Hx. split; [exact Hx|]. right; right. unfold stderr_addr, ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO, RMallocRep.RATP, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP in *. lia.
Qed.
Lemma lxs_addr_client : forall LB SP X a, lxs_addr a -> ~ rin_ivs X a -> lx_client LB SP X a.
Proof.
  intros LB SP X a Ha Hx. split; [exact Hx|]. right; right. unfold lxs_addr, ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO, RMallocRep.RATP, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP,
    LX_GOT_STDERR, LX_STDERR_PTR in *. lia.
Qed.
Lemma zls_addr_client : forall LB SP X a, zls_addr a -> ~ rin_ivs X a -> lx_client LB SP X a.
Proof.
  intros LB SP X a Ha Hx. split; [exact Hx|]. right; right. unfold zls_addr, ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO, RMallocRep.RATP, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP,
    ZL_RELRO_LO, ZL_RELRO_HI, ZL_GOT_LO, ZL_GOT_HI, ZH_STATICS, ZL_MREPL in *. lia.
Qed.

Lemma adp_cells_agree : forall P m m' k,
  agree_on P m m' -> (forall a, drv_addr a -> P a) -> adp_cells k m -> adp_cells k m'.
Proof.
  intros P m m' k AG HP (A1 & A2 & A3 & A4 & A5 & A6).
  unfold adp_cells, drv_addr, RINIT_FLAG, RIN_CB, RATX_FIN, RATX_LOCK, RATX_HEAD, RATX_A0 in *.
  split; [eapply rw_cells_agree; [exact AG| exact A1| intros a Ha; apply HP; cbn in Ha; lia]|].
  split; [eapply rw_cells_agree; [exact AG| exact A2| intros a Ha; apply HP; cbn in Ha; lia]|].
  split; [eapply rw_cells_agree; [exact AG| exact A3| intros a Ha; apply HP; cbn in Ha; lia]|].
  split; [eapply rw_cells_agree; [exact AG| exact A4| intros a Ha; apply HP; cbn in Ha; lia]|].
  split; [eapply rw_cells_agree; [exact AG| exact A5| intros a Ha; apply HP; cbn in Ha; lia]|].
  eapply rw_cells_agree; [exact AG| exact A6| intros a Ha; apply HP; cbn in Ha; lia].
Qed.
Lemma rdrv_statics_agree : forall P m m',
  agree_on P m m' -> (forall a, drv_addr a -> P a) -> rdrv_statics m -> rdrv_statics m'.
Proof. intros P m m' AG HP [k Hk]. exists k. eapply adp_cells_agree; [exact AG| exact HP| exact Hk]. Qed.
Lemma drv_addr_client : forall LB SP X a, drv_addr a -> ~ rin_ivs X a -> lx_client LB SP X a.
Proof.
  intros LB SP X a Ha Hx. split; [exact Hx|]. right; right. unfold drv_addr, RINIT_FLAG, RATX_FIN, ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO, RMallocRep.RATP, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP in *. lia.
Qed.
Lemma stack_client : forall LB SP X a, SP <= a -> ~ rin_ivs X a -> lx_client LB SP X a.
Proof. intros LB SP X a Ha Hx. split; [exact Hx| left; exact Ha]. Qed.
Lemma block_client : forall LB SP X b a, In b LB -> blk_addr b <= a < blk_addr b + blk_size b -> ~ rin_ivs X a -> lx_client LB SP X a.
Proof. intros LB SP X b a Hb Ha Hx. split; [exact Hx| right; left]. exists b. auto. Qed.




Lemma implM_get_bind : forall {A} (f : PState -> M PState A) s Q ms,
  implM psegs (f s) s Q ms -> implM psegs (mbind mget f) s Q ms.
Proof. intros A f s Q ms H. unfold implM, mbind, mget in *. cbn. exact H. Qed.
Lemma implM_ret_bind : forall {A B} (a : A) (f : A -> M PState B) s Q ms,
  implM psegs (f a) s Q ms -> implM psegs (mbind (mret a) f) s Q ms.
Proof. intros A B a f s Q ms H. unfold implM, mbind, mret in *. cbn. exact H. Qed.
Lemma implM_upd_bind : forall {A} (g : PState -> PState) (k : unit -> M PState A) s Q ms,
  implM psegs (k tt) (g s) Q ms -> implM psegs (mbind (mupd g) k) s Q ms.
Proof. intros A g k s Q ms H. unfold implM, mbind, mupd in *. cbn. exact H. Qed.
Lemma implM_if : forall {A} (b : bool) (t e : M PState A) s Q ms,
  (b = true -> implM psegs t s Q ms) -> (b = false -> implM psegs e s Q ms) -> implM psegs (if b then t else e) s Q ms.
Proof. intros A b t e s Q ms Ht He. destruct b; auto. Qed.


Lemma implM_frame_pure : forall {A} (c : M PState A) s Q (phi : Prop) ms,
  phi -> implM psegs c s Q ms -> implM psegs c s (fun a s' ms' => phi /\ Q a s' ms') ms.
Proof. intros A c s Q phi ms Hphi H. eapply implM_mono; [exact H|]. intros; split; auto. Qed.





Lemma bytes_at_read1 : forall m A bs (i : Z) b a,
  bytes_at psegs m A bs -> 0 <= i -> nth_error bs (Z.to_nat i) = Some b -> a = wa (A + i) ->
  ov_read_bytes psegs m a 1 = Some [b].
Proof.
  ltac2:(KReplay.run1 (kr_t_Drv_kit ()) [] "p%1p%2p%3p'2g000NS10g0011S11g001OS12Q12Q12Q12Q12Q12g0024S13O1O1O1S14O1O1O1O1O1S15g002YS16Q10Q11Q14O1O1S17O1S18pB1000S19g0000S1:g009VS1;Q17O1S1<Q1:Q17Q15g00jHg00;hS1=f5f4f3O4g00P]S1>g00B8S1?f3O2g00H9S1@Q18g00k^Q17f5g00l<S1Af4O1O3g00l\S1BQ17f3O2O3Q1@Q15f3g00m>S1Cg00A[S1Df7f5O2O1O3g00nNS1EQ15Q1CQ1Df8f6O2O1Q15Q1@Q16Q1<O1S1Fg00nlS1GQ1=f:f0g00LgS1Hg00MFS1IO1O4Q1BQ1<g00I[S1JQ17f6g00MeS1KQ17O1S1LO3O2O3i201apB0120g0101Q17f7Q1Af6O1f5f1O5g009<S1MQ1<Q1<Q1MQ1<Q1<g00:6S1NQ1@Q1<f9g011NS1OQ17f1Q1JQ17f7f0O3O3O3Q1@g00\NS1Pg00NdS1QQ17f1O2S1RQ1Af8O1O3O2i214postpB0121O2i223prepB0122O2Q1MQ1<Q1<Q1MQ1<Q1<Q1NQ1@Q1<f:Q1OQ17f1Q1JQ17f8f0O3O3O3Q1@Q1PQ1RQ1Af9O1O3O2pB0121O2pB0122Q1@Q1FQ1GQ1=f;Q1CQ1Df:f8O2O1Q1HQ1IO1O4Q1BQ1<Q1JQ17f7Q1LO3O2O3f0Q1<Q1MQ1<Q1<Q1NQ1@Q1<f<Q1OQ17f1Q1JQ17f:f0O3O3O3Q1@Q1PQ1RQ1Af;O1O3O2pB0121O2Q1MQ1<Q1<Q1NQ1@Q1<f=Q1OQ17f2Q1JQ17f;f0O3O3O3Q1@Q1PQ1QQ17f2O2Q1Af<O1O3O2pB0121Q1@Q1FQ1GQ1=f?Q1CQ1Df>f<O2O1Q1HQ1IO1O4Q1BQ1<Q1JQ17f;Q1LO3O2O3f0Q1<Q1NQ1@Q1<f?Q1OQ17f4Q1JQ17f=f0O3O3O3Q1@Q1PQ1QQ17f4O2Q1Af>O1O3O2Q1NQ1@Q1<f@Q1OQ17f5Q1JQ17f>f1O3O3O3Q1@Q1PQ1QQ17f5O2Q1Af?O1O3Q1@Q1FQ1GQ1=fCQ1CQ1DfBf@O2O1Q1HQ1IO1O4Q1BQ1<Q1JQ17f?Q1LO3O2O3f0Q1@Q1<fBQ1OQ17f7Q1JQ17f@f3O3O3O3Q1@Q1PQ1QQ17f8O2Q1AfBO1O3g011kS1SQ1@Q1:g00TUS1TQ1AfCO1O1S1UfCO3S1VQ1@Q1:g012VS1WQ1?fCO2S1XfCO3g00Y9S1YQ1:Q1:Q1@Q1:O1Q1:f0i231xpB0123Q1@Q1:O1Q1:Q1:g00Y^Q1@Q1:f1f0O3O1i241ypB0124pB0123Q1UQ1Xg00[iS1ZQ1PQ1:Q1:Q1:Q1TQ1TQ1:f0pB0123Q1:f0pB0123Q1Pg00X_S1[Q1:Q1Tf0O1O2pB0123Q1AfCO1Q1XQ1ZQ1:Q1PQ1:Q1:Q1AQ1:f0pB0123Q1TQ1:Q1WQ1?f0O2pB0123S1\g0133S1]fCfCQ1[Q1:fCO2S1^O<S1_O<fCfCQ1^O<g00ViS1`Q1@Q1PQ1QQ17f9O2S1aQ1AfCO1O3Q1@Q1:Q1TQ1aO1S1bQ1XO3S1cQ1YQ1PQ1:Q1@Q1PO1Q1TQ1@Q1:O1Q1PQ1Pg013`Q1@Q1:Q1Tf1O1Q1Tf0O1O3Q1@Q1Pf1f0O3g014=f1f0O2O3pB0124pB0123S1dQ1aQ1bQ1[Q1:Q1bO2Q1AfCO1Q1\fCO1Q1_O<f0O4Q1cg014`S1eQ1QQ17f:O2S1fO1Q1>Q1?Q1TQ1fO1S1gO2g015ES1hQ1?fEO2g015gS1iQ1Ng00T9S1jQ1?fEO2Q1@Q1:Q1WQ1?fEO2S1kfEO3O2Q1NQ1>fEQ1?O2Q1@Q1:Q1kQ1?O3O2O2Q1WQ1?fFO2S1lQ1:p-0Q1:Q1:Q1Jg00\mS1mg016AS1ng016mS1oQ1:g017VS1pQ1:Q1HQ1HQ1IO1O1S1qO2S1rQ1oQ1:Q1pQ1:Q1HQ1IO1O2S1sQ1pQ1:Q1IO2S1tO3O3g018?S1uO2Q1JQ1mQ1nQ1oQ1:Q1pQ1:Q1HQ1qO1O2Q1oQ1:g018kS1vQ1:g019TQ1:g01:5S1wQ13O1O2S1xQ1rO3Q1tO3S1yO3Q1uO2Q1JQ1mQ1nQ1yQ1uO2Q1KQ1mO1O3O3O3Q1;Q1mO1g01:SS1zQ1:g00]YS1{Q1:f2O2S1|f1g01;1Q1:O1O4S1}g00^7S1~Q1:O1g00^US20g00_9S21Q1:O1g00_dS22g00`CS23Q23g00`cS24g01;OQ21Q1:O1Q22Q23Q23Q24g00aCS25Q21Q1:O1Q22Q23Q23Q24g01<3Q21Q1:O1Q22Q23Q23Q24f4O6g00agS26Q21Q1:O1Q22Q23Q23Q24g00bKS27Q1:g00d@S28Q1:Q13O2S29g01<WS2:Q28Q1:Q12Q13O1O2S2;O4g00dcS2<O7S2=O7Q25Q21Q1:O1Q22Q23Q23Q24Q26Q21Q1:O1Q22Q23Q23Q24Q27Q1:Q2;g00cYS2>g00c6S2?Q1:Q1?O2S2@O4Q2<O7Q26Q21Q1:O1Q22Q23Q23Q24Q27Q1:Q29Q2:Q2@O4Q2<O7O7O7g00fMS2AQ23O1Q20Q21Q1:O1Q22Q23Q23Q24Q26Q21Q1:O1Q22Q23Q23Q24Q27Q1:Q2@Q2>Q2;O4Q2<O7Q2AQ23O1Q2=O8O8g00foQ21Q1:O1Q24O2S2Bg00gQf0f2Q1[g00?aS2Cg00hCS2DO2Q1@Q2Cg00hcf0f2O2Q2DO3dg00iOQ1:Q1?f1O3O4S2Ei254__ffpB2125i268__varmappB2126i275__witpB2127i284__x1pB0128i294__x2pB0129i2:4__p1pB012:p-0Q1:Q1:Q1iQ1Nf2Q1@Q1:f0f1O3S2FO2Q1NQ1>f1Q1?O2Q1@Q1:f0Q1?O3O2O2Q1>Q1?f2O2S2GQ1@Q1:f2f3O3pB1000pB1000pB1128pB1129pB112:f0Q1jQ1?fHO2fHf1f2fDO5i2;7__arithpB212;i2<2z3pB212<i2=2H3pB212=i2>4cstrpB212>i2?3Hl0pB212?O4Q1VQ1@Q1:Q1TQ1AfDO1O1S2HfDO3g01=>S2IQ1FQ1@Q1FO1S2Jg01>8S2KQ1FO1Q1GQ1=fHQ1CQ1DfGfEO2S2LO1S2MQ1HQ1IO1O4Q1GQ1=fHQ1CQ1DfGQ1TQ1AfEO1O1S2NO2S2OO1S2PQ1HQ1IO1O4g01>hS2QQ19Q15Q1PQ1Fi2@1npB112@S2Ri2A4addrpB112AS2SQ1@Q19O1S2Tg01?cS2UQ15Q2RQ1@Q15O1S2VQ2UQ1PQ1FQ1@Q1PO1Q2JO4S2WO4S2XQ1GQ1=O1Q2QQ1;g01@JS2YO1Q19Q2SpB1000S2ZQ1@Q1;Q2YO1O1S2[Q2UQ19Q2SQ2TQ2XO4S2\Q1Gg01AIS2]Q1;Q2YO1Q2ZpB1000S2^Q2UQ1;Q2YO1Q2ZQ2[Q2\O4S2_g01B6S2`Q2^Q2_g01BlS2aQ1;Q2YO1Q2ZQ2\Q2aQ19Q2SQ2XQ2aQ15Q2RQ2WQ2aQ1PQ1FQ2Jg01CcS2bQ1FO1O4O4O4O4O3Q1GO4Q1=g01DRS2cQ1;Q2YO1Q1=O2O8fHQ2cQ19fHO2Q2MQ2PQ2]Q1:Q15pB1120S2dQ2UQ1:Q15g01E>Q1:g01EkQ1:Q1?g00==S2eQ13O1Q1:Q1:Q1:Q1:f1f0Q1:Q1:f1f2Q2eg01FSf1f0O2S2fO1g01G4S2gf1f0O2i2B2y'n011240003001012B1012BQ1:Q1:f1f2Q2gf0f1O2Q1wQ2fO1n011240003001012B1012Bi2C2x'n011230003001012C1012CpB0124pB0123S2hg01GUS2ig01H2S2jg01HOS2kQ1@Q1:O1g01HlS2lO9O2S2mQ2VO4S2nQ2`Q2dQ2nQ2aQ1:Q15Q2VQ2bQ15O1O4O3Q1CQ2LQ2OQ2QQ1:Q1:Q1:pB1124Q2mQ2UQ1:Q1:Q1@Q1:O1Q2mO4Q1Dg01IUQ1:Q1?Q2eQ13O1Q2hQ2iQ2jQ2kQ1@Q1:O1Q2lg01J@O:fGQ2cQ1:fGO2fEQ2Ng01JgQ1:Q1@Q1:O1g01KRQ1:O1Q2NfEf0O6O;O7Q1HQ1IO1Q1HQ1IO1Q2cQ1PQ1HQ1IO1O2S2oO>Q1BQ1<Q1JQ17fDQ1LO3S2pO2S2qQ2qQ2cQ1FQ2qO2O9i2D5lemmapB012Df0Q1EQ1FQ1BQ1<g00NES2rQ17Q1HQ1IO1g01LAS2sQ17Q1AfDO1fEO3O3S2tO2Q1FQ1@Q1Ff0Q2qO3i2E1opB012Eg01L_Q1<Q1FQ1BQ1<O1S2uQ2uQ2tQ1JQ17fCQ1LO3S2vQ1[Q1<Q1FpB1000Q2uO2Q1@Q1<fEQ1OQ17f:Q1JQ17fCf6O3S2wO3S2xO3Q2IQ1<Q1@Q1<O1S2yQ2KQ1<O1Q2rQ17Q1HQ1IO1Q2sQ17Q1AfEO1fFO3S2zO3Q2rQ17Q1HQ1IO1Q2sQ17Q1AfEO1Q1OQ17f;Q1JQ17fDf7O3S2{O3S2|O3S2}O3Q2QQ1PQ1<Q1<i2F1lpB112FS2~Q1@Q1PO1Q2UQ1<Q1<Q2yQ2yO4S30Q2rQ17O1S31Q2]Q1PQ2~pB1000S32Q2UQ1PQ2~Q1@Q1PO1Q30O4S33Q2`Q32Q33Q2aQ1PQ2~Q30Q2aQ1<Q1<Q2yQ2bQ1<O1O4O4O3S34Q31O4Q1HQ1IO1Q2oQ2zQ2}Q2QQ1PQ2~Q1@Q1PO1Q30Q2sQ17O1S35Q2]Q32Q33Q34Q35O4Q1AfEO1Q2cQ1PQ1AfEO1O2fFQ2|f0O;O;Q2pQ2pQ2cQ1<Q2pO2O9pB012Df2Q1EQ1<Q1OQ17Q2sQ17Q1AfDO1f:O3S36Q2sQ17g01M<S37Q1AfDO1Q1fO2Q2wO3O3Q1<Q1@Q1<Q2rQ17Q1HQ1IO1f0O3Q2pO3pB012FQ1EQ1<Q1LQ1<Q1@Q1<Q2rQ17Q1HQ1IO1Q1OQ17f0Q2sQ17Q37Q1AfEO1Q1QQ17f;O2S38O2Q2{O3O3O3Q2pO3pB012FQ1EQ1PQ1AfDO1Q1PQ1@Q1<Q2rQ17Q1HQ1IO1Q1OQ17Q1LQ2sQ17Q37Q1AfEO1f0O2Q2{O3O3O3Q2pO3pB012@Q1EQ1PQ1IQ1PQ1@Q1<Q2rQ17Q1HQ1IO1Q1OQ17Q1LQ2sQ17f0Q2{O3O3O3Q2pO3pB012@Q1[Q1<Q2vO2g01MSQ1AfDO1Q1AfDO1O2g01N3Q1AfDO1O1O6Q1ff1O6Q36g01NXQ17Q1AfDO1f:Q1Sg01O7S39Q1fQ1AfDO1O2Q1>Q1gQ1WQ1?fDO2S3:O2Q1YQ1PQ1:Q39Q1TQ1>g01OQS3;Q1fQ1gQ1[Q1:Q1gO2S3<Q1AfDO1Q3:Q1ZQ1:Q1PQ1:Q1:Q1AQ1:f0pB0123Q1TQ1\Q1]fDfDQ1[Q1:fDO2O<S3=O<Q1`Q1@Q1PQ1fQ1AfDO1O3Q1@Q1:Q1gQ3:O3S3>Q1YQ1PQ1:Q1@Q1PO1Q1TQ1@Q1:O1Q1dQ1fQ1gQ3<Q1AfDO1Q1\fDO1Q3=O<f1O4S3?Q3>Q1eQ38O1Q1>Q1?Q1TQ38O1O2Q1hQ1?fFO2Q1iQ1NQ1jQ1?fFO2Q1@Q1:Q1lfFO3O2Q1NQ1>fFQ1?O2Q1@Q1:Q1lQ1?O3O2O2Q1WQ1?fGO2S3@Q1:Q1:Q1:Q1KQ1mO1Q1;Q1mO1Q1}Q1~Q1:O1Q20Q21Q1:O1Q22Q23Q23Q24Q2=Q2AQ23O1Q26Q21Q1:O1Q22Q23Q23Q24Q27Q1:Q29Q2>Q2;O4Q2<O7O8Q2BQ2EpB2125pB2126pB2127pB0128pB0129Q1:Q1:Q2FQ1>f1f2O2pB1000pB1128pB1129f0f1Q1TQ1QQ17f?O2O1f4O3pB212;pB212<pB212=pB212>pB212?O4O4O6Q2sQ17Q1AfDO1Q2xO3g01P3Q17Q1AfDO1f:Q2wO4O6O2O8Q1GQ1=fGQ1CQ1DfFQ2HO2O1Q1HQ1IO1O4g01PQQ1=fGfFfEQ1AfDO1Q1HQ1IO1fAQ1EQ1<Q2xQ1<Q39g01QoS3AQ1AfEO1Q1HQ1IO1O2S3BQ1QQ17f0O2O2i2G2bspB012GQ1EQ1PQ3AQ1fQ1QQ17Q2wO2O2S3CQ1PQ39Q3Bf0O2pB012@Q1SQ39Q3AQ1AfDO1Q1HQ1IO1O2S3DQ3AQ1fQ1HQ1QQ17f6O2S3EO1S3FO2S3GO2Q1>Q1DQ3:Q2eQ13O1O2S3HQ1DQ1gQ1DQ1TQ3EO1S3IQ2eQ13O1O2S3JO2S3KO2Q1YQ1PQ1:Q39Q1TQ1>Q3;Q3DQ3Hg00Z<S3LQ1PQ1PQ1PQ1:Q1:Q1:g01RFS3MQ1TQ1TQ1TQ1Dg01RfS3NQ1AfDO1Q3:Q3=Q1HQ1IO1Q2eQ13O1Q1[Q1:Q2eQ13O1O2OBQ3GQ3KQ3LQ1PQ1PQ1PQ1:Q1:Q1:Q3MQ1TQ1TQ1TQ1DQ3NQ1fQ1gQ3<Q3FQ3JQ1ZQ1PQ1PQ1:Q1:Q1HQ1TQ1TQ1:Q1Df0Q2eQ13O1O2pB0123g01SIQ3EQ3IQ1[Q1:Q3IO2O<OBO<Q3?Q3>Q1eQ1QQ17f7O2S3OO1Q1>Q1?Q1TQ3OO1O2Q1eQ1QQ17f<O2S3PO1Q1>Q1?Q1TQ3PO1S3QO2Q1hQ1?fGO2Q1iQ1NQ1jQ1?fGO2Q1@Q1:Q3@fGO3O2Q1NQ1>fGQ1?O2Q1@Q1:Q3@Q1?O3O2O2Q1WQ1?fHO2Q1:Q1:Q1:Q1:Q1JQ1mQ1nQ1oQ1:Q1rQ1oQ1:Q1vQ1:Q1xQ1sO3Q1tO3O3Q1uO2Q1KQ1mO1O3Q1;Q1mO1Q1zQ1:Q1|f1Q1{Q1:f3O2O4Q1~Q1:O1Q20Q21Q1:O1Q22Q23Q23Q24Q26Q21Q1:O1Q22Q23Q23Q24Q27Q1:Q2@Q2>Q28Q1:g00=[Q13O1O2S3RO4Q2<O7Q2AQ23O1Q20Q21Q1:O1Q22Q23Q23Q24Q26Q21Q1:O1Q22Q23Q23Q24Q27Q1:Q2;Q2:Q29O4Q2<O7Q2AQ23O1Q26Q21Q1:O1Q22Q23Q23Q24Q27Q1:g00ejS3SQ1:Q29Q2?Q1:Q2eQ13O1O2S3TO3Q2>Q3SQ1:Q2;Q3SQ1:Q3RQ3TO3O3O4Q2<O7O8O8Q2BQ2EpB2125pB2126pB2127pB0128pB0129i2H4__x3pB012HQ1:Q1:Q1:Q2GQ1@Q1:f2f1O3Q1>Q1Df2Q2eQ13O1O2Q1Df3Q1Df4Q2eQ13O1O2O2O2pB1000pB1000pB1128pB1129pB112Hf0Q3QQ1TQ1QQ17f@O2O1f1f4f5O5pB212;pB212<pB212=i2I5cstr0pB212IpB212>pB212?O4Q39Q3DQ3CO2eQ1QQ17Q2xO2g01SmQ17f:Q2wO3O6fEf2O6O8O6O2i2J1HpB212Ji2K3Hl1pB012Ki2L1EpB012Lf1f0O2n2001000010121000000pB012Ji2M2l2pB012Mf1f0O2n2011000010121123000pB012Ji2N2l1pB012Nf1f0O2n2011000010121123000i2O1epB212Of4f0O6pB012Ji2P2HnpB012Pi2Q2HipB012Qi2R2HBpB012RpB0120i2S1bpB012Si2T1ipB012TpB012Gi2U1ApB012Ui2V1mpB012Vo").
Qed.

Lemma to_bytes_length : forall l, length (to_bytes l) = length l.
Proof. intros. unfold to_bytes. apply length_map. Qed.

Lemma to_bytes_nth : forall (l : list Z) i c, nth_error l i = Some c -> nth_error (to_bytes l) i = Some (Z_to_bv 8 c).
Proof. intros l i c H. unfold to_bytes. rewrite nth_error_map, H. reflexivity. Qed.

Lemma znth_nth_error : forall (l : list Z) (i : Z), 0 <= i < zlength l -> nth_error l (Z.to_nat i) = Some (znth l i).
Proof.
  intros l i Hi. unfold znth, zlength in *. replace (i <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  destruct (nth_error l (Z.to_nat i)) as [x|] eqn:E.
  - f_equal. symmetry. apply nth_error_nth. exact E.
  - apply nth_error_None in E. lia.
Qed.




Fixpoint tall {R} (P : R -> Prop) (t : itree node (exc R)) : Prop :=
  match t with
  | Ret Unr => True
  | Ret (Ok r) => P r
  | Vis _ k => forall rsp, tall P (k rsp)
  end.

Lemma tall_mono : forall {R} (P P' : R -> Prop) t, tall P t -> (forall r, P r -> P' r) -> tall P' t.
Proof.
  induction t as [[|r]|n k IH]; cbn; intros H HP.
  - exact I.
  - apply HP. exact H.
  - intros rsp. eapply IH; [apply H| exact HP].
Qed.

Lemma tall_ebind : forall {A B} (P : A -> Prop) (Q : B -> Prop) (t : itree node (exc A)) (f : A -> itree node (exc B)),
  tall P t -> (forall a, P a -> tall Q (f a)) -> tall Q (ebind t f).
Proof.
  induction t as [[|a]|n k IH]; cbn; intros f H HF; [exact I| apply HF; exact H|].
  intros rsp. apply IH; [apply H| exact HF].
Qed.

Lemma impl_tall : forall {R} (t : itree node (exc R)) (P : R -> Prop) (Q : R -> machine_state -> Prop) ms,
  impl psegs (at_node psegs) t (epost Q) ms -> tall P t ->
  impl psegs (at_node psegs) t (epost (fun r ms' => Q r ms' /\ P r)) ms.
Proof.
  intros R t. induction t as [[|r]|n k IH]; cbn; intros P Q ms H HP.
  - exact H.
  - eapply evt_mono; [exact H|]. cbn. intros ms' HQ. split; [exact HQ| exact HP].
  - eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. apply IH; [apply Hk| apply HP].
Qed.

Section Keeps.
  Context {St B : Type} (f : St -> B).

  Definition keeps {A} (c : M St A) : Prop := forall s, tall (fun p => f (snd p) = f s) (c s).

  Lemma keeps_ret : forall {A} (a : A), keeps (mret a).
  Proof. intros A a s. reflexivity. Qed.
  Lemma keeps_unr : forall {A}, keeps (munr (A:=A)).
  Proof. intros A s. exact I. Qed.
  Lemma keeps_get : keeps mget.
  Proof. intros s. reflexivity. Qed.
  Lemma keeps_upd : forall g, (forall s, f (g s) = f s) -> keeps (mupd g).
  Proof. intros g Hg s. cbn. apply Hg. Qed.
  Lemma keeps_sys : forall {A} n (dec : resp -> option A), keeps (msys n dec).
  Proof. intros A n dec s. cbn. intros rsp. destruct (dec rsp); cbn; [reflexivity| exact I]. Qed.
  Lemma keeps_bind : forall {A C} (m : M St A) (k : A -> M St C), keeps m -> (forall a, keeps (k a)) -> keeps (mbind m k).
  Proof.
    intros A C m k Hm Hk s. unfold mbind. eapply tall_ebind; [apply Hm|]. cbn. intros [a s1] E. cbn in E.
    eapply tall_mono; [apply Hk|]. cbn. intros [c s2] E2. cbn in E2 |- *. congruence.
  Qed.
  Lemma keeps_getk : forall {C} (k : St -> M St C), (forall s0, keeps (k s0)) -> keeps (mbind mget k).
  Proof. intros C k Hk s. unfold mbind, mget. cbn. apply Hk. Qed.
  Lemma keeps_loop : forall {X R} fuel (body : X -> M St (X + R)), (forall x, keeps (body x)) -> forall x, keeps (mloop fuel body x).
  Proof.
    induction fuel as [|fuel IH]; intros body HB x; cbn; [apply keeps_unr|].
    apply keeps_bind; [apply HB|]. intros [x'|r]; [apply IH; exact HB| apply keeps_ret].
  Qed.
  Lemma keeps_if : forall {A} (b : bool) (m1 m2 : M St A), keeps m1 -> keeps m2 -> keeps (if b then m1 else m2).
  Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
End Keeps.
Arguments keeps {St B} f {A} c.

End WithCeiling0.
Ltac keeps_step :=
  first [ apply keeps_ret | apply keeps_unr | apply keeps_sys | apply keeps_get
        | apply keeps_getk | apply keeps_bind | apply keeps_if
        | apply keeps_upd; [intros; reflexivity] ].
Ltac keeps_tac :=
  repeat (intros; cbn beta;
          first [ solve [auto]
                | keeps_step
                | lazymatch goal with
                  | |- keeps _ (match ?x with _ => _ end) => destruct x
                  end ]).

Section WithCeiling1. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Lemma implM_keepsf : forall {B A} (f : PState -> B) (c : M PState A) s Q ms,
  implM psegs c s Q ms -> keeps f c -> implM psegs c s (fun r s' ms' => Q r s' ms' /\ f s' = f s) ms.
Proof.
  intros B A0 f c s Q ms H K. unfold implM in *.
  eapply impl_epost_mono; [eapply impl_tall; [exact H| apply K]|]. cbn. intros [a s'] ms' [HQ E]. split; [exact HQ| exact E].
Qed.


Definition but_so (s : PState) : PState := set_so_ps stdout_init s.

Lemma upd_so_keeps : forall g, keeps but_so (upd_so ps_so set_so_ps g).
Proof. intros g. unfold upd_so. apply keeps_upd. intros [? ? ? ?]; reflexivity. Qed.

Lemma stdio_writev_keeps : forall fd buf s0, keeps but_so (stdio_writev (St:=PState) fd buf s0).
Proof. intros fd buf s0. unfold stdio_writev. apply keeps_loop. intros x. unfold wv_body. keeps_tac. Qed.

Lemma stdout_writefn_keeps : forall l, keeps but_so (stdout_writefn ps_so set_so_ps l).
Proof.
  ltac2:(KReplay.run1 (kr_t_Drv_kit ()) [] "p%1p'2g009VS10g0000S11O1g01TLg003;S12Q12pB1000g01V5S13g01WJS14Q14g01XbS15g00`CS16g01ZES17Q14g01[\S18g01]1S19f0O4O5i201gpB1120g01^JQ11Q10Q11O1Q10Q11O1Q13Q14Q14Q15Q16g01`9S1:Q14f2f1f0O4O5i212s0pB1121i223bufpB1122i232fdpB1123g01aVS1;Q14Q14Q15Q12Q16g01c0S1<Q14Q14Q12g01dFQ14O1Q14g01e[S1=Q14Q12Q18f0O1O3i241spB0124O5S1>Q12Q1<Q14Q16Q16g00?ag01g0Q14Q16O2S1?g00EFS1@f0O1Q1<Q14Q16Q16Q17Q14Q18Q19Q12g01hBS1Ag00@AS1Bf0O1g00CoS1Cf0O1g00F_S1Df0O1g00Q9S1EO4i252sopB0125S1FO4S1GQ16Q1<Q14g01i^S1HQ16g01k5Q14Q1Hg01lJg00==S1Ig0024S1JO1g01m`O2S1Kg01o;S1LO4S1MQ1HQ1HQ1?f0Q17Q14Q18Q19Q12Q1AQ1Bf0O1Q1Cf0O1Q1EQ1@f0O1O4pB0125S1NO4S1Og020UQ14Q16O2S1Pi261ri271ei281vn0112600021012710128S1QpB0126S1RO5S1SpB0000S1TO5S1UQ1=Q14Q16g00dcS1VO3S1Wn0100000020100S1XQ16Q1<Q14Q12Q16Q1>Q12Q1<Q14Q16Q16Q1:Q14Q1IQ1JO1Q1Cf0O1f5O4S1YQ16Q17Q14Q18Q19Q12Q1Ag00hCg00MeQ11O1Q1Df0O1Q1@f0O1O4pB0125S1ZO4S1[pB0000S1\O5S1]pB0125S1^O5S1_pB0000S1`O5S1apB0125S1bg021jQ14Q14Q15O3Q13Q14Q14Q15Q12Q1>O5eS1cQ12Q1;Q14Q14Q15Q16Q16Q1XQ1`g023CQ14Q14Q15Q16Q1@f0O1Q1UQ1WQ1;Q14Q14Q15Q16Q16Q1GQ1Tf2Q1FO1Q13Q14Q14Q15Q16Q1GO5eQ16Q1;Q14Q14Q15Q1HQ16Q1MQ1Rg024[Q14Q14Q15Q1HQ1KQ1LO6Q13Q14Q14Q15Q1HQ1MO5eQ1HQ1HQ13Q14Q14Q15Q16Q1QO5S1df0Q11f6Q1NO1Q13Q14Q14Q15Q16Q1OO5epB0127f0O1Q11g0264Q14Q14Q15Q16O4Q13Q14Q14Q15Q16Q1PO5epB0128f0O1n0112400021012710128Q1dei291apB0129O9Q13Q14Q14Q15Q16Q1SO5epB0129O9Q13Q14Q14Q15Q16Q1UO5eg027MQ14Q14Q15Q16Q1VO5Q13Q14Q14Q15Q16Q1WO5eO9Q13Q14Q14Q15Q16Q1XO5eQ16Q1;Q14Q14Q15Q12Q16Q1>Q1^Q1cQ12Q1;Q14Q14Q15Q16Q16Q1YQ1\f3Q1IQ1JO1Q1Cf0O1f5O3Q13Q14Q14Q15Q16Q1YO5eQ16f5Q1ZO1Q13Q14Q14Q15Q16Q1[O5epB0129O9Q13Q14Q14Q15Q16Q1]O5epB0129O9Q13Q14Q14Q15Q16Q1_O5epB0129O9Q13Q14Q14Q15Q16Q1aO5epB0129O9Q13Q14Q14Q15Q16Q1<Q14Q12Q16Q1>Q1bO5O5ei2:2H0pB212:i2;1HpB212;Q13Q14Q14Q15Q16g028fQ14Q18Q19f0O4O5ei2<1lpB012<o").
Qed.

Lemma stdout_vprintf_keeps : forall ps, keeps but_so (stdout_vprintf ps_so set_so_ps ps).
Proof.
  ltac2:(KReplay.run1 (kr_t_Drv_kit ()) [] "p%1p'2g009VS10Q10g0000S11O1O1S12g01aVS13g01WJS14Q14g01XbS15g00`CS16Q16g01ZES17Q14g01[\S18g01]1S19g003;S1:g00?aS1;Q1:g00@AS1<f0O1f0g01hBS1=g00hCg00MeS1>Q11O1g00F_S1?f0O1g00EFS1@f0O1O4n0100000020000i202sopB0120S1AO4S1BQ16g02:ES1CQ14Q18Q19f1O4pB0000g01TLS1DQ1AO1Q16g02;`Q10Q11O1Q12g01V5S1EQ14Q14Q15Q16Q1CQ14Q18Q19f0O4O5S1Fi212pspB0121g027MQ14Q14Q15Q16g00dcS1GO5S1HQ1EQ14Q14Q15Q16Q1CQ14Q18Q19Q1>Q10Q11O1O1O4O5eQ10Q11O1Q12Q1FQ13Q14Q14Q15Q16Q16g02<BQ14Q18Q19f2O4S1IQ16Q1CQ14Q18Q19f2O4pB0000Q1DQ1:Q1:pB1000Q1EQ14Q14Q15Q16Q17Q14Q18Q19f0O4O5i221gpB1122g02=aQ10Q11O1Q1EQ14Q14Q15Q16g028fS1JQ14Q18Q19f0O4O5i231lpB1123Q13Q14Q14Q15Q16Q16Q1BQ16g01c0S1KQ14Q1:Q16Q1KQ14Q14Q1:g01dFQ14O1Q14g01e[S1LQ14Q1:Q18f0O1O3i241spB0124O5S1MQ1:Q1;g01g0Q14Q16O2S1Ng02?RS1Og01H2g02?og00BVS1PQ11g00CoS1Qf0O1O2O2Q1PQ11f6O2O2S1RQ1JQ14Q18Q19f6O4S1SQ1;Q1NQ1?f0O1Q1KQ14Q16Q16Q1;Q1NQ1Og00B8g02AMS1Tf6O1O2S1UQ1JQ14Q18Q19g00NEQ11g00l<S1VQ1Tf6O1O1f6O3S1WO4S1XQ1LQ14Q16Q1GO3S1Yn0100000020000S1ZQ16Q17Q14Q18Q19Q1:Q1=Q1<f0O1g011NS1[Q11Q1Qf0O1g01LAQ11Q1VQ1Tf8O1O1f8O3O3Q1?f0O1Q1@f0O1O4pB0120S1\O4S1]pB0000S1^O5S1_Q17Q14Q18Q19Q1:Q1=Q1<f0O1Q1[Q11Q1Qf0O1f7O3Q1?f0O1Q1@f0O1O4pB0120S1`O4S1an0100000020100S1bn0100000020001S1cpB0120S1dO5S1epB0000S1ff1Q1AO1Q1EQ14Q14Q15Q16Q1BO5eQ16Q13Q14Q14Q15Q1:Q16Q1MQ1dg021jQ14Q14Q15O3Q1EQ14Q14Q15Q1:Q1MO5eQ1:g023CS1gQ14Q14Q15Q16Q1RQ1SQ1bf2f6O1Q1EQ14Q14Q15Q16Q1SO5eQ1gQ14Q14Q15Q16Q1?f0O1Q1_Q1aQ13Q14Q14Q15Q16Q16Q1ZQ1^Q1gQ14Q14Q15Q16Q1UQ1XQ1Yf2Q1WO1Q1EQ14Q14Q15Q16Q1XO5eQ1HQ1EQ14Q14Q15Q16Q1YO5eO9Q1EQ14Q14Q15Q16Q1ZO5eQ16f4Q1\O1Q1EQ14Q14Q15Q16Q1]O5ei251apB0125O9Q1EQ14Q14Q15Q16Q1_O5ef3Q1`O1Q1EQ14Q14Q15Q16Q1aO5eO9Q1EQ14Q14Q15Q16Q1bO5eO9Q1EQ14Q14Q15Q16Q1cO5epB0125O9Q1EQ14Q14Q15Q16Q1eO5epB0125O9Q1EQ14Q14Q15Q16Q1KQ14Q16Q16Q1BQ1fO5O5ei262H0pB2126i271HpB2127Q1EQ14Q14Q15Q16Q1IO5eQ16f1pB0125O9Q1EQ14Q14Q15Q16Q1CQ14Q18Q19g00I[Q10Q11O1f2f1O3O4O5ei282IHpB0128pB0121i292pcpB0129f1O5i2:2_HpB012:O9Q1EQ14Q14Q15Q16g02BkQ14Q18Q19f0O4O5epB0121o").
Qed.

Lemma but_so_eq : forall s s', but_so s' = but_so s -> ps_m s' = ps_m s /\ ps_brk s' = ps_brk s /\ ps_fa s' = ps_fa s.
Proof. intros [? ? ? ?] [? ? ? ?] E. unfold but_so, set_so_ps in E. cbn in E. injection E as -> -> ->. cbn. auto. Qed.



Definition RHEAP_frame_stmt : Prop := forall s LB m m' W,
  RHEAP s LB m -> munch W m m' -> wmono psegs m m' -> Forall (rclient_write_ok LB) W -> RHEAP s LB m'.
Definition RHEAP_block_range_stmt : Prop := forall s LB m b, RHEAP s LB m -> In b LB -> rblock_range (blk_addr b) (blk_size b).
Definition RHEAP_blocks_nodup_stmt : Prop := forall s LB m, RHEAP s LB m -> List.NoDup (map blk_id LB).
Definition RHEAP_blocks_disjoint_stmt : Prop := forall s LB m b1 b2,
  RHEAP s LB m -> In b1 LB -> In b2 LB -> blk_id b1 <> blk_id b2 ->
  blk_addr b1 + blk_size b1 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b1.


Lemma RHEAP_ssp : forall s LB m, RHEAP s LB m -> ssp_cells m rr_guard.
Proof.
  intros s LB m (st & LB0 & _ & _ & MR & _). destruct MR as (_ & _ & (G1 & G2 & G3 & G4 & G5) & _).
  unfold ssp_cells, got_ssp, ssp_guard. unfold RMallocRep.RGOT_SSP, RMallocRep.RSSP_GUARD in G4, G5. split; [exact G4| exact G5].
Qed.

Lemma bptr_eqb_eq : forall p q : bptr, bptr_eqb p q = true <-> p = q.
Proof.
  ltac2:(KReplay.run1 (kr_t_Drv_kit ()) [] "p%1p%2p'2g02DJS10g02E^S11g02F>S12g0000S13Q10g02GTS14g00H9S15g00?aS16g02GmS17f1f0O2g00hCS18O3Q15Q10f1f0O3O2i201qpB1120f0Q12Q11g02IOS19Q13Q13Q10Q14Q15Q16Q17g02ImS1:Q12Q13f2f1O4S1;f0O2Q18O3Q15Q10Q1;f0O3O2pB1120i211zpB1121f0Q19Q13Q13Q10Q11Q12Q13Q14Q15Q16Q17Q1:Q12Q13Q1:Q19Q13f4f3O4f2O4S1<f0O2Q18O3Q15Q10Q1<f0O3O2f0Q12Q11Q19Q13Q13Q14Q15Q16Q17Q1:Q12Q13Q1:Q19Q13f8f7O4f6O4S1=Q1:Q12Q13f1f0O4S1>O2Q18O3Q15Q10Q1=Q1>O3O2pB1121f0Q19Q13Q13Q14Q15Q16g02JMS1?Q1?g02JkS1@f;f2O2S1Ag02KHS1Bf:f1O2S1CO2S1DQ1Bf9f0O2S1EO2Q18O3g00:6S1FQ15Q16Q1DQ18O3S1GQ15Q16Q1EQ18O3S1HO2O2g01=>S1Ip-0Q14g02KeS1JQ15Q16Q1?Q1?Q1@f<f3O2S1KQ1Bf;f2O2S1LO2S1MQ1CO2Q18O3Q1FQ15Q16Q1MQ18O3S1NQ15Q16Q1CQ18O3S1OO2S1Pf0Q15Q10Q1:Q12Q13Q1:Q19Q13f<f;O4S1Qf:O4S1RQ1:Q12Q13Q1:Q19Q13f3f2O4f1O4S1SO3S1TQ1Tg01DRp-0Q1TO2S1UO9i225lemmapB0122g02LVS1VQ1DQ1EO2Q14Q1GQ1FQ15Q16Q1AQ18O3S1WQ1OO2O2Q1Ip-0Q14Q1JQ1PQ1FQ1FQ15Q16Q1KQ18O3S1XQ15Q16Q1LQ18O3S1YO2S1ZQ1OO2S1[g02M7S1\Q1NQ1Zf0Q1OQ1Og02MiS1]p-0Q14g01B6p-0Q14g02N\O3S1^Q1OO4S1_O6Q1TQ1TQ1UO9pB0122Q1VQ1AQ1CO2Q14Q1WQ15Q19f;f2O3S1`O2Q1Ip-0Q14Q1JQ1[Q1FQ1FQ15Q19f<f3O3S1aQ1YO2S1bQ1OO2S1cQ1\Q1ZQ1bQ1\Q1XQ1af0Q1YQ1YQ1]p-0Q14Q1^Q1YO4O6Q1OQ1OQ1_O6Q1TQ1TQ1UO9pB0122g02OLf;f2O2Q14Q1OQ15Q13f:f1O3S1dO2Q1Ip-0Q14Q1JQ1cQ1FQ1FQ1aQ15Q13f;f2O3S1eO2S1fQ1OO2S1gQ1\Q1bQ1fg01>hS1hp-0p-0p-0i231BpB1123Q14g01?cp-0p-0Q14Q14O4S1iQ1FQ1\Q1aQ1]p-0Q14Q1^Q1aO4Q1YQ1ef0O;Q1OQ1OQ1_O6Q1TQ1TQ1UO9pB0122g02OlS1jf:f1O2Q14Q1HQ15Q13f9f0O3S1kO2Q1Ip-0Q14Q1JQ1gQ1FQ1fQ1dO2S1lQ1hp-0p-0p-0pB1123Q14Q1iQ1FQ1\Q1fQ1]p-0Q14Q1^Q1fO4Q1OQ1df0O;Q1TQ1TQ1UO9pB0122Q1jf9f0O2g00R3S1mQ1FQ1FQ1`Q1dO2Q1kO2S1nQ1TpB1000Q15Q10Q1:Q12Q13Q1:Q19Q13f;f:O4f9O4S1oQ1:Q12Q13Q1:Q19Q13f2f1O4f0O4S1pO3S1qQ1lpB1000Q1nQ1FQ1fQ1dQ15Q10Q1:Q12Q13Q1:Q19Q13f=f<O4f;O4S1rQ1<O3f0Q1FQ15Q19f>f5O3S1sQ15Q13f=f4O3O2Q1FQ15Q19f?f6O3S1tQ15Q13f>f5O3S1uQ1uQ15Q10Q1:Q12Q13Q1:Q19Q13fAf@O4f?O4Q1=O3pB1000f0Q15Q19fAf8O3g00nNS1vQ19f9Q19Q15Q13fBf9O3S1wQ1wQ15Q10Q1:Q12Q13Q1:Q19Q13f2fDO4fCO4Q1RO3pB1000pB1000i241rpB0124Q15Q13fAf8O3S1xQ1vQ13f9Q13Q1wQ15Q10Q1:Q12Q13Q1:Q19Q13f<f1O4fCO4Q1RO3pB1000i251opB0125Q1xQ1vQ13f9Q13Q15Q10Q1:Q12Q13Q1Qf0O4Q1RO3pB0121g00X_S1yQ10Q1oO2fBf0O6i261HpB0126fBf0O6pB0126fBf0O6pB0126f1f0O2n2001000000121000000pB0126f1f0O2n2001000000121000000pB0126Q1qg02PLS1zQ10Q13Q10Q11Q12Q13Q13f0f0i271pi281cn2001127000120128121i291epB0129Q1RQ1Sf0O6Q1dQ1zQ10Q13Q10Q11Q12Q13Q13f0Q11Q19Q13Q13f1f0i2:1nn200112700012012:121n2001127000120128121pB0129Q1rQ1<f1O6Q15Q13f<f3O3Q1zQ10Q19Q10Q11Q12Q13Q19f0Q11Q19Q13Q19f1f1n200112700012012:121n2001127000120128121pB0129Q1:Q12Q13Q1:Q19Q13f>f=O4f<O4Q1:Q12Q13Q1:Q19Q13f5f4O4f3O4f2O6Q1sQ1tQ1vQ19f7Q19Q15Q13f@f7O3S1{Q1{Q1FQ1FQ15Q19f2f:O3Q1wO2Q1xO2pB1000pB1000pB0124Q15Q13f?f6O3S1|Q1vQ13f7Q13Q1{Q1FQ1FQ15Q19f:f:O3S1}Q15Q13f1f9O3O2Q1xO2pB1000pB0125Q1|Q1vQ13f7Q13Q1FQ1FQ1}Q15Q13f9f9O3O2Q15Q13f0f8O3O2pB0121Q1mQ1FQ15Q19f9f9O3S1~Q15Q13f8f8O3S20O2Q15Q13f7f7O3Q1mQ1~Q20Q1yQ19f9O2Q1yQ13f8O2O4Q1yQ13f7O2O4f@f0O6pB0126f@f0O6pB0126f@f0O6pB0126f0O1pB2126f0O1pB2126f0O1pB2126i2;1EpB012;O4O2O2O2O2O2Q14Q15Q16Q1?Q1?Q1@g02PiS21Q19Q13Q21Q12Q13Q1oO3S22O3Q21Q19Q13Q21Q12Q13Q1pO3S23O3O2Q1Bg02QFS24Q19Q13Q22O3Q24Q19Q13Q23O3O2O2Q1BQ24Q12Q13Q1oO3Q24Q12Q13Q1pO3O2O2Q18O3Q1qO2eQ14Q15Q16Q17Q1oQ1pO2Q18O3Q1qO2ei2<2z'pB012<i2=2o'pB012=i2>2r'pB012>f1f0O2n200112700012112:121pB0128f1f0O2n2001127000121128121pB0120pB0121pB0125pB0124f1f0O2n200112700012112:121pB0128f1f0O2n2001127000121128121pB0127o").
Qed.

Lemma lb_remove_head : forall pb D n LB, List.NoDup (map blk_id ((pb, D, n) :: LB)) -> lb_remove pb ((pb, D, n) :: LB) = LB.
Proof.
  intros pb D n LB ND. cbn [map] in ND. inversion ND as [|x l NI ND']; subst. clear ND.
  unfold lb_remove. cbn. replace (bptr_eqb pb pb) with true by (symmetry; apply bptr_eqb_eq; reflexivity). cbn.
  induction LB as [|b LB IH]; [reflexivity|]. cbn.
  destruct (bptr_eqb (blk_id b) pb) eqn:E.
  - exfalso. apply NI. left. apply bptr_eqb_eq in E. exact E.
  - cbn. f_equal. apply IH; [intros Hin; apply NI; right; exact Hin| inversion ND'; assumption].
Qed.
End WithCeiling1.
