(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: its proofs adapted for zlib/example_large_fuzzer. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState ITree Nodes Decode.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Relim () := "C4ELinuxProcessSemantics?LinuxProcessSem2Fs4pathC47Corelib4Init5Logic8eq_ind_rC4ELinuxProcessSemantics?LinuxProcessSem2Fs2FsC4ELinuxProcessSemantics?LinuxProcessSem5State7PipeBufC4ELinuxProcessSemantics?LinuxProcessSem5State9alloc_topK47Corelib4Init5Logic2eq01I47Corelib7Numbers7BinNums1Z00I4ELinuxProcessSemantics?LinuxProcessSem5State6VmMaps00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes4minvK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes4list00C4ELinuxProcessSemantics?LinuxProcessSem5State9m_vm_lazyK47Corelib4Init9Datatypes4list01I47Corelib4Init5Logic2eq00C4ELinuxProcessSemantics?LinuxProcessSem5StateAm_vm_materializedC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes9minv_lazyC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5NodesAminv_materializedK47Corelib4Init5Logic3and01I4ELinuxProcessSemantics?LinuxProcessSem5State5Model00K47Corelib7Numbers7BinNums8positive03C4ELinuxProcessSemantics?LinuxProcessSem5State;with_vmmapsc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Relim5relimc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Relim7relim_hK4ELinuxProcessSemantics?LinuxProcessSem5State5Model01K4ELinuxProcessSemantics?LinuxProcessSem5State7VmState01I4ELinuxProcessSemantics?LinuxProcessSem5State7FdState00I4ELinuxProcessSemantics?LinuxProcessSem5State7VmState00I4ELinuxProcessSemantics?LinuxProcessSem5State7IoState00I4ELinuxProcessSemantics?LinuxProcessSem5State7FsState00I4ELinuxProcessSemantics?LinuxProcessSem5State9ProcState00I4ELinuxProcessSemantics?LinuxProcessSem5State8LimState00I4ELinuxProcessSemantics?LinuxProcessSem5State9TimeState00C4ELinuxProcessSemantics?LinuxProcessSem5State8with_fdsI4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry00C4ELinuxProcessSemantics?LinuxProcessSem5State8with_tidC4ELinuxProcessSemantics?LinuxProcessSem5State;with_haltedC4ELinuxProcessSemantics?LinuxProcessSem5State?vm_forget_rangeC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap@forget_vm_rangesK47Corelib4Init9Datatypes4list02C45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z3addc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5RelimErelim_vm_forget_rangeK47Corelib4Init9Datatypes4prod01C47Corelib4Init9Datatypes8list_indC4ELinuxProcessSemantics?LinuxProcessSem5State5m_fdsC4ELinuxProcessSemantics?LinuxProcessSem5State4m_fsI47Corelib4Init9Datatypes6option00C4ELinuxProcessSemantics?LinuxProcessSem5State5m_tidC4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap@mmap_noreserve_bC4ELinuxProcessSemantics?LinuxProcessSem5State;vm_add_lazyC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapAwith_mmap_backingI47Corelib4Init9Datatypes4bool00C4ELinuxProcessSemantics?LinuxProcessSem5State=vm_live_bytesC4ELinuxProcessSemantics?LinuxProcessSem5State>vm_backed_mapsC4ELinuxProcessSemantics?LinuxProcessSem5StateAmaps_subtract_allC4ELinuxProcessSemantics?LinuxProcessSem5State:live_bytesC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3mulc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5RelimGm_vm_materialized_relimc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Relim?m_vm_lazy_relimc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5RelimDvm_backed_maps_relimc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Relim>m_vmmaps_relimC4ELinuxProcessSemantics?LinuxProcessSem5State?vm_backing_usedC4ELinuxProcessSemantics?LinuxProcessSem5State9page_sizec99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5RelimAwith_vmmaps_relimC4ELinuxProcessSemantics?LinuxProcessSem5State=lazy_interiorC47Corelib4Init9Datatypes3appC4ELinuxProcessSemantics?LinuxProcessSem5State?with_vm_backingc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5RelimArelim_with_vmmapsC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapCwith_mmap_destroyedc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5RelimGrelim_with_mmap_backingC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapEwith_mmap_replacementK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib7Numbers7BinNums1Z01I46Stdlib9micromega:ZMicromega;ZArithProof00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes4bool01K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega7EnvRing5PExpr01C56Stdlib6ZArith6BinInt1Z2leC45stdpp9bitvector;definitionsDbv_unsigned_in_rangeC45stdpp9bitvector;definitions:bv_modulusC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula05K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01C56Stdlib6ZArith6BinInt1Z8ltb_specC56Stdlib6ZArith6BinInt1Z3ltbI47Corelib4Init9Datatypes8BoolSpec00C56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3minC45stdpp9bitvector;definitions7Z_to_bvC56Stdlib6ZArith6BinInt1Z3maxC45stdpp9bitvector;definitions7bv_wrapK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z4of_NC46Stdlib9micromega;ZifyClasses6eq_iffC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith6BinInt1Z8max_specC56Stdlib6ZArith6BinInt1Z8min_specC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing5PExpr07C56Stdlib6ZArith6BinInt1Z9mod_smallC45stdpp9bitvector;definitions@Z_to_bv_unsignedC56Stdlib6ZArith6BinInt1Z6mod_leC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC4ELinuxProcessSemantics?LinuxProcessSem5State;iv_subtractC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkrelI47Corelib4Init5Logic2or00K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega5Tauto8GFormula06I47Corelib7Numbers7BinNums1N00K46Stdlib9micromega=RingMicromega3Op205C46Stdlib9micromega8ZifyInst7Inj_Z_ZI47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00C4ELinuxProcessSemantics?LinuxProcessSem5State=maps_subtractc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5RelimFlive_bytes_iv_subtractc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Relim>live_bytes_appC47Corelib7Classes?RelationClassesCPreOrder_Transitivec99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5RelimHlive_bytes_maps_subtractC47Corelib7Classes?RelationClasses<transitivityC56Stdlib6ZArith6BinInt1Z;le_preorderc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Relim8vm_cleanK46Stdlib9micromega7EnvRing5PExpr05C46Stdlib9micromega;ZifyClasses;rew_iff_revI47Corelib4Init9Datatypes3nat00C4ELinuxProcessSemantics?LinuxProcessSem5State7vm_mapsC4ELinuxProcessSemantics?LinuxProcessSem5State;vm_noaccessc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5RelimLlive_bytes_maps_subtract_allC56Stdlib6ZArith6BinInt1Z7add_0_rC56Stdlib6ZArith6BinInt1Z7mul_0_lc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5RelimHvm_backing_used_le_live'C56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z7div_posC56Stdlib6ZArith6BinInt1ZAmul_nonneg_nonnegC4ELinuxProcessSemantics?LinuxProcessSem5State?page_round_up_ZC4ELinuxProcessSemantics?LinuxProcessSem5State;vm_reservedC4ELinuxProcessSemantics?LinuxProcessSem5State<vm_start_brkC4ELinuxProcessSemantics?LinuxProcessSem5State6vm_brkC4ELinuxProcessSemantics?LinuxProcessSem5State8vm_limitC4ELinuxProcessSemantics?LinuxProcessSem5State<vm_mmap_baseC4ELinuxProcessSemantics?LinuxProcessSem5State:vm_init_spK4ELinuxProcessSemantics?LinuxProcessSem5State6VmMaps01c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5RelimDvm_clean_with_vmmapsC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm8MprotectCmprotect_model_next".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition relim_h (L : Z) (h : VmMaps) : VmMaps :=
  mkVmMapsFull (vm_reserved h) (vm_maps h) (vm_noaccess h) (vm_start_brk h) (vm_brk h) L (vm_mmap_base h) (vm_init_sp h).
Definition relim (L : Z) (mo : Model) : Model := with_vmmaps (relim_h L (m_vmmaps mo)) mo.

Lemma alloc_top_relim : forall L h, alloc_top (relim_h L h) = alloc_top h.
Proof.
ltac2:(KReplay.run1 (kr_t_Relim ()) [] "h01Lh11hp;1p;2p10000p4p70p1000`p4p710R0p8p1001>p4p70P0p8p1001lp4p70P0p8g002bj11Tg003Zj20Tg0044R0g004Rf0#1,00W1W0o"). Qed.

Definition vm_clean (mo : Model) : Prop := m_vm_lazy mo = [] /\ m_vm_materialized mo = [].

Lemma minv_clean : forall mo, minv mo -> vm_clean mo.
Proof.
ltac2:(KReplay.run1 (kr_t_Relim ()) [] "h01Hh12mop;1p;2p;3p;4g005Ij1<Tg006gj10Tg007Lj15Tg007jj14Tg008Mj2;Tg008mj13Tg009Mj1:Tg00:Ej11Tg00:ej32Tg00;?j16Tg00<?j27Tg00=bj28Tg00?Mj49Tg00?hf0R0#<g00@^#0#0#0#0#0#0#5#4R1/;1R2#3f1R3#:%1232%31%63%113217301830C9W0W1o"). Qed.

Lemma relim_with_vmmaps : forall L h mo, relim L (with_vmmaps h mo) = with_vmmaps (relim_h L h) (relim L mo).
Proof.
  intros L h mo; destruct mo as [? [? ? ?] ? ? ? ? ?]; reflexivity.
Qed.
Lemma relim_with_fds : forall L f mo, relim L (with_fds f mo) = with_fds f (relim L mo).
Proof.
  intros L f mo; destruct mo as [? [? ? ?] ? ? ? ? ?]; reflexivity.
Qed.
Lemma relim_with_tid : forall L t mo, relim L (with_tid t mo) = with_tid t (relim L mo).
Proof.
  intros L t mo; destruct mo as [? [? ? ?] ? ? ? ? ?]; reflexivity.
Qed.
Lemma relim_with_halted : forall L c mo, relim L (with_halted c mo) = with_halted c (relim L mo).
Proof.
  intros L c mo; destruct mo as [? [? ? ?] ? ? ? ? ?]; reflexivity.
Qed.
Lemma relim_vm_forget_range : forall L lo hi mo, relim L (vm_forget_range lo hi mo) = vm_forget_range lo hi (relim L mo).
Proof.
  intros L lo hi mo; destruct mo as [? [? ? ?] ? ? ? ? ?]; reflexivity.
Qed.
Lemma relim_forget_vm_ranges : forall L rs mo, relim L (forget_vm_ranges rs mo) = forget_vm_ranges rs (relim L mo).
Proof.
ltac2:(KReplay.run1 (kr_t_Relim ()) [] "p'0h02moh12rsh21mh32IHh41Lh51ah62a0h71lh81ni001bi011pp;1p;2p;3p;4p;6p;5g006gj13Tg007Lj1BTg007jj1<Tg008MR0j2:Tg008mj1ATg00QXj20Tg00B=j21Tg003Zj28Tg00:Ej1;Tg00R]j36Tg00S=j24Tg00Sgj27Tg00PZj35Tg00TDj4@Tg000`j69Tg00V4j4=Tg00VTj5>Tg00:ej3?Tg00?hR1f1R2f0R33?p=2g0044g00@^#3#3#3#3#3#3#BR4#<R5/:5R6#AR7P6f3R81023R9'11183,02'2^01X17f2R:/13R;,81%;6R</03,1:10<;'2eX01P0P5P5f5R0/191103,02'2^01f6R<A668:R;/03'111<3,0;'2^01[^77P3f8R;/1911;3,02'2^01P1f9R;f4R9,44R<1448,7<R=;53R>'1R?,0:1440R0170<f:/1235,08R0,23X21P111;3R495<=R@1083/20X2110:@,81P?P;P<P=P3C@E910:>,1;P2P>O1E9P5P5P9P8C==66:R:/03,1;10:4'2eX01W3X17X85X55P2P3O2n2001101000121100100X66P3D>W1W4o"). Qed.
Lemma m_fds_relim : forall L mo, m_fds (relim L mo) = m_fds mo.
Proof.
  intros L mo; destruct mo as [? [? ? ?] ? ? ? ? ?]; reflexivity.
Qed.
Lemma m_fs_relim : forall L mo, m_fs (relim L mo) = m_fs mo.
Proof.
  intros L mo; destruct mo as [? [? ? ?] ? ? ? ? ?]; reflexivity.
Qed.
Lemma m_tid_relim : forall L mo, m_tid (relim L mo) = m_tid mo.
Proof.
  intros L mo; destruct mo as [? [? ? ?] ? ? ? ? ?]; reflexivity.
Qed.
Lemma m_vmmaps_relim : forall L mo, m_vmmaps (relim L mo) = relim_h L (m_vmmaps mo).
Proof.
  intros L mo; destruct mo as [? [? ? ?] ? ? ? ? ?]; reflexivity.
Qed.
Lemma m_vmmaps_with_vmmaps : forall h mo, m_vmmaps (with_vmmaps h mo) = h.
Proof.
ltac2:(KReplay.run1 (kr_t_Relim ()) [] "h01hh12mop;2g003Zj20Tg004RR0g00?hf1,00W1W0o"). Qed.
Lemma m_vmmaps_with_mmap_backing : forall flags a n mo, m_vmmaps (with_mmap_backing flags a n mo) = m_vmmaps mo.
Proof.
ltac2:(KReplay.run1 (kr_t_Relim ()) [] "p'0h01ah11bi001bh25flagsh32moh41np;1p;3p;2p;4g006gj10Tg007Lj18Tg007jj14Tg00Zjj13Tg00[oj37Tg00Z3j11Tg00:ej32Tg003Zj25Tg00\ij46Tg00@^#0#0#0#0#0#0#8#4R0g00?hR1f3R2#3g00]oR3P3g004RR4P3P1f0R1f4f2R3772P3n0100000020000#1%1332P1f1R5#1,54R6P6n0110000020000b1P2P3P5P1C6#1%11524eW3X40X00W2o"). Qed.
Lemma m_vm_lazy_relim : forall L mo, m_vm_lazy (relim L mo) = m_vm_lazy mo.
Proof.
  intros L mo; destruct mo as [? [? ? ?] ? ? ? ? ?]; reflexivity.
Qed.
Lemma m_vm_materialized_relim : forall L mo, m_vm_materialized (relim L mo) = m_vm_materialized mo.
Proof.
  intros L mo; destruct mo as [? [? ? ?] ? ? ? ? ?]; reflexivity.
Qed.
Lemma with_vmmaps_relim : forall L h mo, with_vmmaps h (relim L mo) = with_vmmaps h mo.
Proof.
  intros L h mo; destruct mo as [? [? ? ?] ? ? ? ? ?]; reflexivity.
Qed.
Lemma vm_live_bytes_relim : forall L h, vm_live_bytes (relim_h L h) = vm_live_bytes h.
Proof.
ltac2:(KReplay.run1 (kr_t_Relim ()) [] "h01Lh11hp;1p;2g00^Oj11Tg003Zj20Tg0044R0g004Rf0#1,00W1W0o"). Qed.
Lemma vm_backed_maps_relim : forall L h, vm_backed_maps (relim_h L h) = vm_backed_maps h.
Proof.
ltac2:(KReplay.run1 (kr_t_Relim ()) [] "h01Lh11hp;1p;2g006gj10Tg007Lj16Tg007jj12Tg008Mj21Tg008mj15Tg00_Kj14Tg003Zj23Tg0044g004Rg00@^#0#0#0#0#0#0#6#2R0/10#5f0#4'3W1W0o"). Qed.
Lemma vm_backing_used_relim : forall L mo, vm_backing_used (relim L mo) = vm_backing_used mo.
Proof.
ltac2:(KReplay.run1 (kr_t_Relim ()) [] "h01lh11Lh22moh31vp;1p;2p;3p;6g00Z3j1<Tg00C]j2HTg00_Kj16Tg00B=j2=Tg009Mj1;Tg00`Hj24Tg00aHj13Tg006gj10Tg007Lj1ATg007jj1@Tg00;?j15Tg00bAj28Tg00baj19Tg00cAj2:Tg00Sgj21Tg00:ej32Tg008Mj2GTg008mj1?Tg003Zj2FTg00c^j2ETg000`j67Tg00ePj2DTg00g:j2CTg00hij2BTg00jRj1>Tg0044R0g00?hg004RR1f1R2f0R3#<R4'HR5%63f2/=2R6#;R7'4#3g00@^#0#0#0#0#0#0#A#@R8%56'8#9g00kPR6':R9'1%<2#6R:%;2'4#3R;%52,88#9/:6'1R<520X311G88#?R1%64R=1437#3/19=20<X01P1%;3R714:3#3/19=20<X01%?8R1%53R91883#9/:6,1;=20<X0114=7#31889#9/:6'1,F01=23R6#51E23E7%;61D23E7%651C24E7%<61B23E7%>6%>3520eW2W1o"). Qed.
Lemma vm_backing_used_with_vmmaps_relim : forall L h mo,
  vm_backing_used (with_vmmaps h (relim L mo)) = vm_backing_used (with_vmmaps h mo).
Proof.
ltac2:(KReplay.run1 (kr_t_Relim ()) [] "h01Lh11hh21mh32mop;2p;1p;3p;6g00ACj20Tg00jRj11Tg00:ej33Tg003Zj22Tg00B=j26Tg00lHj35Tg000`j64Tg0044R0g004Rg00?hR1P1f1R2f0R3'0R4%13f2R5/02#1530X21%14,201653,02A5523E4W3W1W0o"). Qed.
Lemma relim_with_mmap_backing : forall L flags a n mo,
  relim L (with_mmap_backing flags a n mo) = with_mmap_backing flags a n (relim L mo).
Proof.
  intros L flags a n mo. unfold with_mmap_backing.
  destruct (mmap_noreserve_b flags); [|reflexivity].
  destruct mo as [? [? ? ?] ? ? ? ? ?]; reflexivity.
Qed.
Lemma relim_with_mmap_destroyed : forall L a n h mo,
  relim L (with_mmap_destroyed a n h mo) = with_mmap_destroyed a n (relim_h L h) (relim L mo).
Proof.
ltac2:(KReplay.run1 (kr_t_Relim ()) [] "h01mh11Lh21ah31hh42moh51np;1p;2p;3p;6p;4g006gj10Tg007Lj1>Tg007jj1<Tg00S=j25Tg00Sgj29Tg00ACj23Tg00B=j22Tg00PZj31Tg00C]j27Tg00:ej34Tg003Zj2;Tg010Kj3:Tg000`j66Tg00TDj4=Tg0127j48Tg0044g00@^#0#0#0#0#0#0#>R0#<R1g004Rg00?hR2P2f3R3,50R4f2R5,50,94R6f4R7f1R8f0R9'3R:'2R;311507R01904R<f5R=/7512=8'331R=9429X02P21778R>1279R?'3R@A10<9=42=X02A146@,;2P;A:789E6A146:,27P7P4P6P:C=E6P3P5P8P9C8,27P3P5P>P?C8542eW4W3X51W2W1o"). Qed.
Lemma relim_with_mmap_replacement : forall L flags a n mo,
  relim L (with_mmap_replacement flags a n mo) = with_mmap_replacement flags a n (relim L mo).
Proof.
ltac2:(KReplay.run1 (kr_t_Relim ()) [] "h01mh11Lh21ah35flagsh42moh51np;1p;2p;3p;4p;6p;5g006gj10Tg007Lj1=Tg007jj1<Tg00S=j23Tg00Sgj28Tg00PZj35Tg00B=j22Tg00\ij41Tg00:ej34Tg003Zj2;Tg00TDj49Tg000`j66Tg013?j5:Tg0151j47Tg0044g00@^#0#0#0#0#0#0#=R0#<R1g00?hR2P2f3R3f2R4f1R5f4R61304R71305,87R8f0R935R:'2R;C1P6P3P41303R01807f5/2535C1R09429X02P21269R<9578R=P6P3P4P9C1=420X02P3P4P5P=C1,;2P;P6P7P8P9C9E6P3P4P5P:C1,26P6P3P4P5P:D:E6P3P4P5P9C7,26P3P4P5P<C7542eW4X51X21W3W1o"). Qed.

Lemma live_bytes_app : forall l1 l2, live_bytes (l1 ++ l2) = live_bytes l1 + live_bytes l2.
Proof.
ltac2:(KReplay.run1 (kr_t_Relim ()) [] "p'0h02l2h12l1h24__x1h34__x2h44__x3h52IHh67__arithh74__ffh88__varmaph95__with:1ah;2a0h<1lh=1nh>1zi001bi011pp;1p;2p;3p;4p;7p;6p;5g006gj13Tg007Lj1MTg007jj1BTg008MR0j2>Tg008mj18Tg00o0j34Tg00aHj11Tg00Sgj20Tg003Zj2;Tg00:Ej17Tg00R]j39Tg00S=j2=Tg016;j2<Tg016Yj4LTg0177j1KTg017Uj1ITg018@j26Tg018cj1HTg019Hj35Tg019kj4ETg01:Vj7DTg01;:j2ATg01;\j2CTg00:ej3:Tg01<Hj3@Tg01<gj4FTg000`j6GTg00V4j4?Tg00VTj5JTg0044R1f1R2f0R33:p=2g00@^R4#3R5#3#3#3#3#3#MR6#BR7/>7R8#8R9P8A4823#1%12R:%13R;'0'2^09R<X19g01=YR=/0;,;1%78R>=483#1%1>/0;'2eX09P0P7P7f3R0f2R>598R?=483#1%1?/0;'2^09\<^<9P3P1%1>/0;f4R?,=6R6/03%10R@,06/0:'2X>1g01>7RA#7%8AP11<1>P21<10CL%K1%I1RAg01>cg01?BRBPBg01?bRBP11614RC1615R5%H4,61R4551551g01@BA51C5=514CEg01@iFD1AABP3P>g00]oRBg01AIRA';1C3>=:BAdA@1=2CFb7b8b9X21X31X41102>,031032/0>'2^21^31^41P3P:P@P6O3b6A48>3#1P2P3O1EGP7P7P?P0C?=98>R>=483#1%1>/0;'2eX09X5<X19X=7X:7P2P3O2n2001101010121100100X;8P3DJW1o"). Qed.

Lemma live_bytes_nonneg : forall l, 0 <= live_bytes l.
Proof.
ltac2:(KReplay.run1 (kr_t_Relim ()) [] "p'0h01lh17__arithh24__ffh34__p1h48__varmaph55__with64__x1h74__x2h81Hh92IHh:1ah;2a0h<1ni001bi011pp;1p;2p;3p;4p;6p;7p;5p;8g006gj11Tg007Lj1\Tg007jj1ITg008MR0j2DTg008mj1@Tg00aHj12Tg00:Ej1;Tg01Aij1FTg0177j1ETg017Uj1CTg01BGj2BTg01;:j2VTg003Zj2UTg01;\j2STg00:ej3RTg01<Hj3QTg01<gj4JTg01Bjj2<Tg00R]j35Tg01CFj2HTg00S=j28Tg01D9j1GTg01Dbj2:Tg01E>j29Tg01EYj1>Tg01F8j26Tg01Faj37Tg01GJj2KTg016;j2LTg016Yj4MTg018@j2=Tg01H6j6NTg01HZj7OTg01I>j1PTg019Hj3ATg00Sgj2TTg00V4j4[Tg00VTj5ZTg019kj4YTg01:Vj7WTg01I`j8XTg01=YR1f0R2'<p=0g0044R3f1R4g01JDP2CYp=4P4g01>cR5g01?BR6P6g01?bR7P2g01@iFWp=3f3R8P5P6P6P7f2R9P4P2GXp=?g00@^R:#1R;#1#1#1#1#1#\R<#IR=/D=R>#@R?P>%22#0R@X0?g01>7RA#;RB%@ARC%F3RD%E3RE%C3RF1B31RG/4G'31VF7RHP2P9g00]oRIg01AIRJ'U1S29=RIJdAQ314CJRJb2b4b51<11P2b1%;>#2#0eP0P=P=A5>94#2#0\@^0?P21H<918<9R0#0%G<R1,:0'9p-0R0g01JkRI#>RK#>,63163K163I573573g01KJ'K=5ABPCP31L39P4PDCMPEPFPFP5P6P6P71=3:R:,4G,3FPFP5P6P6P7f4R7ENFO%P6R6PF1=3;R;,4G,3FP6AA3:;,4G,3FC?C?PHPJb2b4b5X63X73W3%02/99%091T98#0[[^63^73^30P218<7R7/:1%28P7P4P9O5b1b8P=P=P8P9C[=5>4#2#0eX9@X0?X<=X:=P4P2O2n2001101000121100100X;>P2DZW0o"). Qed.

Lemma live_bytes_iv_subtract : forall a sz lo hi, lo <= hi -> live_bytes (iv_subtract a sz lo hi) <= bv_unsigned sz.
Proof.
ltac2:(KReplay.run1 (kr_t_Relim ()) [] "p'0h04__p1h14__x1h24__p2h34__x2h44__x3h54__x4h66__sat3h74__x5h83Ha0h93Hs0h:7__arithh;4__ffh<8__varmaph=5__with>6__sat2h?2H1h@4__p3hA6__sat4hB1zhC2z1hD2H0hE2H2hF2HahG6__sat5hH1bi001bhI2b0hJ1xhK2z2hL1HhM4__p4hN6__sat1hO4__x6hP3HlhhQ2HshR1ahS2hihT2lohU1mhV1nhW2szhX1yp%0p&0p;1p;2p;3p;4p;6p;<p;Bp;7p;8g006gj1NTg007Lk10YTg007jk10HTg01Bjj21Tg01CFk20XTg00S=j23Tg01D9k10GTg01DbR0j20Tg01E>j25Tg01L6j2pTg01LXj2]Tg01M5S00j3|Tg008Mk20WTg008mj1~Tg01MYj22Tg01N6j2DTg01NSj2;Tg00V4j4QTg00:Ej1{Tg00R]j39Tg00Sgj24Tg01O9j2LTg01OVj2gTg01P<j1wTg01PZR1j2^Tg01Q7j2GTg01QWR2j1rTg003Zj2HTg00:ej3<Tg01R5j3bTg01R[k109Tg01S9k406Tg01S\j6eTg01TEj4fTg01Tlk200Tg01UNj2mTg01V0k20VTg01VXk30TTg01W<k20STg01EYj1YTg01W]k10RTg01X;k20QTg01X\j3lTg01F8j2}Tg01Aik10NTg0177k10MTg017Uk10LTg018cj1zTg018@j2TTg01I>k10FTg01BGj2yTg01;:k20ETg01;\k20DTg01<Hk30CTg01<gk40?Tg01YEk30<Tg01Yhj3qTg01ZKj2sTg01[:j4uTg01[Zj2oTg01\Kk40@Tg00o0k30BTg00aHj1xTg01]Em<08Tg01]jmB07Tg01^Pm<0ITg01_5j2iTg01Faj3hTg01GJj2[Tg016;k20JTg016Yk40KTg01_Ok303Tg019kj4VTg01H6k60OTg01:Vj7WTg01HZj7nTg019Hk302Tg01I`j8\Tg01`2k701Tg000`k60UTg01=YR3f0R4'1p=6f3R5f2R6f1R740B#x/14p=A1443p=Cg0044R8/H4p=@g01`VR9P8P8P8P2P2f5R2f4R:P5P6P7P4N<08p>05P8P8P8P8P8P8P1P4P7P6P1P5P:P2f6R1f7R;f8R<f9R=NB07p>04P8P8P0P;P0P1P2P:P5P6P7P4N<0Ip=dA<874,56p=>10:5A<867'5/i4p=E1}84p=XAh874p=7Ah874g01KJR0'[p=cg01>7R>?974p>0PAh867/[0=9>4p=?A9>7499>6p=j20J84p=UP8P6P7P4H0Kp=8B03874p=RP8P7g01a4R?P4CVp=:P7g01>cR@g01?BRAPAg01?bRBP4J0Op=JP5P@PAPAPBP6P@PAPAPBP7g01@iRCFWP4Fnp=BP8P7g01@BRDP4CVp=SP5P@PAPAPBP6P7P@PAPAPBP4PCFWFnp==P8P7g01JDREP4CVp=PB02874p=KP6P@PAPAPBP8P7PEP4CVPCFWp=MP:P@PAPAPBP5P@PAPAPBP6PCFWP7P4G\p=OP2P@PAPAPBP:P@PAPAPBP5P6K01P7P4G\p=F102:/55A<874,56'ip>0>A<867,55/i4p=_A<874p=t1[601[70=9>459>p>0=P6P@PAPAPBP8P7PDP4CVPCFWp=`P6P@PAPAPBP8P7P?P4CVPCFWp=aP1P@PAPAPBP2P:P5P@PAPAPBP6P7P4G\G\p=IP8P:P5P6P7P4J0Up=Z1[40p>0;P6P@PAPAPBP7P4Fnp=k1[70=9>4p=vP5P@PAPAPBP6P7P4G\p>0:%x7/14p>0Ag00@^R@#NR0#NRC#N#N#N#NR?$0YRD$0HRE117420XD:RF13D:RG#6&0GD,0G'5RGPFPG13D1RG/p:10G:11:G1]G:S013|13D;/]2g00]oRFQ0013D<RH/01111H20WEERHPF%~HS02P7PEPEf:RI13D=RJ13DIRK,2<'D,;DCQ%{HRL59HPLn0100000020000PFQ0214KJRM,];RNPEPE1LK;RO,;D12MO,;DCQ=9HLPLn0100000020000PJCAP710J;1p;MS0310;M11M;;|NS04f;RN,3DRM/4K,]<S05PFQ00f<RK,3DRO/4MRM,0=S0611M=S07PHPEPEf>RMf=RP,3DRQ13DMRR,2K'DRS,;DS08CQ=9HLS09PFQ02P7PEPE1LRNRT,;D14RQ/2TRT,;DS0:CQ=9HLS0;PLn0100000020000S0<PQCAP714QOS0=,0IS0>1gDSROf?S0?,3DRU/4R1LUK'2RV,;D,3D#C,44/1RXB81gDTS0@12PU,DRRW,gD%C4S0A'4/1RXB8PS%w0RX%w?R?'^RY,GV#C,44/1RXB8PTQ0A,4W/1RXB8%6QRW%rDRV,^XRZ,0QR['510QY,5WR\PWP[PWP4XJ8R[P?O1R],^XR^,0Qp-0R_/HWA<_WWe9bWWP[1074$09XX8XJ8S0BPQPQ%@QPZP^P[P[P[P8P8g01a[1^74H06#@XU8XV8PXPX%@XPVP]P[P[%r4#@XJ9PDP?%@?J05N:04S0CGdEeP<CfR9P\%6UR]10UZRV'510UY,5]R`P]PVP]10U^1H_]A<_]]e9b]]P[Q0BPUPU%@UPZP^Q0CGdEePICfR]P`f@RV,3DRa000PS0DPaPP1LaPRbPP11Pa?>baDES0EfARb,3DRP/LMRcP8fBS0F,3DS0G,2VRV,mPPPPV1DPVS0HPP11VPQ0H;>VDEQ0GfCRV,3DS0I,2b'DP820VX?Rb103XRd%6?103YS0J[Re[Rf%6XRgg01b?RhB0TX?7UWFR?%6YS0K\h^FgRgP7g01b[20S3X'HPdeS0LO1RdPeg01JkRh#YRi#YRj#YRk#YRl#XRm%XjRj%XiRi'7'cRn%YlRl#XRo&0R@-0Q8S0M=l8m1}8hRh,7iRp'7'c%XkRk/7iS0N%{>Ri-0Pn5?o3j%~>R>%U:Rn%U1786%U2S0O&0N8Rq785Rr787&0M8Rs&0L8RtPtPtPt%z@Ru,T8Rv%z0,T8Rw1T80R0'RRx':1Jt<S0PCBPt1Jt=Pt1T8@R@/SxC=&0FARAPtPtPt1JtIPt1T8CRC%Nu,T8Ru'SC=PtPt1Pu01JtNCBPAPtPt1K0vRx,:uPAPtPt1:0wPAPtPt1PwuPA1RxC1y83Rx'K,K@=MtvDODODOEFEF20EtBRBP4P6g01AIRy,HF20D46=<FydB0C837H0?R3b;b<b=X18X38X48X58X78XO8X0_X2_X@_XM_P612:7RyP1P;P4PyJ0>P=P:P11116/5IC_145:S0Q,0;10:;11<=141;/2<#C,42/1;[[[[[^18^38^48^58^78^O8^0_^2_^@_^M_P4fH,3DRy,t1fERz,0yfFS0R/2yS0SfG,3DR{'11t:{PzQ0RP1P{PyP:P2P;PIPMfDR|O?b:bAb6bAbKbEbCb?b8b91GTYS0TP9P\P]P`Q0DQ0EPcP8PbPfP?PgPdPe17jp,7kS0UQ0M=l8oR}17mh'7R~%Yl#XS0V/7~17kh=?oi40=5?oP>A8n6q?87rS0WPsPtPtPtPt1:@wA`tvwS0XCBPt1Jt;S0YPt1Sv@C=S0ZPAPtPtQ0PPt1y8X>0<8DRX,:0C=PAPt1K@0Rr9atwS0[PAPtPt1:@CPAPtPt1PCwPAPt1RrvRr9MtxS0\Pt1:rXC=DODOFIEFPBP3b;b<b=X18X38X48X58X78X0_X2_P4P:P6P:A>264S0]DE106Y,5;1465S0^,01105111;<1421S0_/2;Rr#610rY'5[[[[[^18^38^48^58^78^0_^2_P413DzRr#6S0`Q0R,3DR~,1VS0aPVP|P:PrP~P2P;P<PKQ0FO<b:b6b>b6bCb?b8b99qTYDZ1GSYS0bP9P\P]P`12MaRl,mUS0cPUPl1DUlS0dPU11lUQ0d;>lDES0dQ0?/2PRl,DaRUP8PbPfP?PgPdPe17jhRh17kpS0e,7mQ0VQ0NQ0U=?}i3?5?o5?}P>Q0WPsPtPtPtPt1R0CR},:wA`t@wS0WCBPtQ0YPt1S@}C=S0VPAPtPtQ0PPt1:wXC=PAPt1KCw9atvPAPtAatC0S0NPAPtAMt0vPAPtAMtx@R}Pt1:@XC=FIFIEFPBP3b;b<b=X18X38X48X58X78X0_X2_P:1275RjP4P:A>24jDE102YRj,5;Q0_,0:101:1121%62/5j[[[[[^18^38^48^58^78^0_^2_P4Q0`12|~Rj/1rS0`PrP~PVP|P:P2P;P<PKQ0FO<b:b6b>b6bCb?b8b99qSYDZQ0@#CS0F,4O/1QeQ0:,3DS0:1sDTS0_DZQ08,3DS081sDSS0UDZPHQ09Q0;PQCAeWDP4O1Q0=/1IS0=POQ0A/1RXB8S0APSPYP9P\P]P`Q0cQ0dPUP8PbPfP?PgPdPeQ0M=l8kRI/7pS0M$0;S0d1cIh;jiP>%U5RI?86qA8n:q787PsPtPt1Jt1RpQ0W5ktQ0VPAPtPtPt1PxwQ0PCBPAPtQ0NPAP}FIEFPBP3b;b<b=X18X38X48X58X0_X2_X@_P:P4P512769>24C_%6:/5;10:5%65[[[^18^38^48^58^0_^2_^@_P410rYS0NQ0`10rjPrP~P|P:P2P;PKO:b:b6b>b6bCb?b8b9P9P\P]P`PbPfP?PgPdPePiP>PqPsAatxXPBP3b;b<b=Q0JP4b:b>bNb>b8b9S0JCuQ0b/1S%6RRS10RZRX'510RY,5SRKPSPXPS10R^1H_SA<_SSe9bSSP[Q0BPRPR%@RPZP^Q0CGdEeP=CfRRPK%6aRS10aZRX'510aY,5SRjPSPXPS10a^1H_SA<_SSe9bSSP[Q0BPaPa%@aPZP^Q0CGdEePNCfRNPj1malPaPlPUPa11la?>UlDEQ0HP81o4Y%64RUQ0K1G6Y#6[[PbPfP?PgPdPe17mhRl1vli5?oP>Q0O98q6A8n5qRo787PsPtPtPtQ0YPt1Su0C=PtPt1RvwRl/P0A`tulCBPAPtPtPt1Px0Q0PCBRlPAPtAMt@uPAPtPt1:wvPA1K@x=Mt0RxDOFIEFPBP3b;b<b=X18X38X48X58X78X0_X2_P2P:P71265Rv/17?>:vC_%66/5;Rv11611012%C:/12[[[[^18^38^48^58^78^0_^2_P410{YRaQ0S,0{P2PyQ0RP{1G2YP1P<P=PMO;b:bAb6bAbGbKbEb8b9b?%CO/1QeQ08Q0UDZPHQ09PLPQCAeWDP4O1n200210000001021100011000bIbHWLP4O111;JQ03Q04Q05PFQ00Q06Q07PHPLQ0<PQCAP7Q0>Q0@Q0APTPYP9P\P]P`Q0DQ0EPcP8PbPfP?PgPdPeQ0e/vi9?khP>%U6?87oPsPtPtQ0X9ktpQ0ZPAPtPlPAPtQ0[PAQ0\FIEFPBP3b;b<b=X18X38X48X58X0_X2_X@_P:P6P5Q0]C_Q0^,02Q0Q/22#6[\v[^18^38^48^58^0_^2_^@_P4Q0NQ0a10~VPVP:PrP~P2P;P<O:b:b6b>b6bCb?b8b9Q0JCuQ0T/1TPRPKPNPj200PMPPPMPcPM11MP?>cPDEQ0GQ0?'LP8PbPfP?Pg13D|,4r/26Rr/oY%6rQ0K14{~/2:/GY#6[[P6Q0LO1PeQ0dQ0M,cm;jiP>Q0O98I6A8n2q787PsPtPtPtPt1:wCA`tuCCBPtQ0YPt1SuwC=PAPtPlPAPt1Kw0/Ru9Mt@PAPxFIEFPBP3b;b<b=X18X38X48X58X78X0_X2_P5P6P:P6A>2:5DE1425/21,16%C5/1:[\v[^18^38^48^58^78^0_^2_P4Pa11zyP2PyPzP{14y{/22/GYP1P<P=O:b:bGb6bAbGbKbEb8b9b?Q0F/1QeQ0:Q0_DZPHPLQ0;PQCAeWDP4O1Q0=P9P\P]P`PbPfP?PgPdPePiP>%U7PsPt1Jt59kt}PAP}H0:PBP3b;b<b=X18X0_15U7%67[^18^0_P4Q0I/0YQ0IP2O3b:b>bNb>b8b9PWePHPLPLPQCAeWDP4O1n200210000001021100011000bIbHWLP4O1n200210000001021100011000bIbHPHPFQ02Q01PEPEP113D2R212:G'D,;DCQ=9HLPLn0100000020000PFQ0214G2RF,]5PEPE1LG5RG,;D12FG,;DCQ=9HLPLn0100000020000P2CAebQbFP:P5P6P7H0@13D5+0AeWPXS8XT8XWEWRo"). Qed.

Lemma live_bytes_maps_subtract : forall maps lo hi, lo <= hi -> live_bytes (maps_subtract maps lo hi) <= live_bytes maps.
Proof.
ltac2:(KReplay.run1 (kr_t_Relim ()) [] "p'0h02hih12loh24mapsh33Hlhh42IHh57__arithh64__ffh78__varmaph85__with94__x1h:4__x2h;4__x3h<4__x4h=1Hh>1ah?2a0h@1lhA2szhB1zi001bi011pp;1p;2p;3p;4p;5p;6p;7p;8g006gj13Tg007Lj1\Tg007jj1JTg008MR0j2GTg008mj1CTg01Bjj21Tg01cAj32Tg00aHj10Tg00:Ej1<Tg01Aij1HTg0177j1FTg017Uj1ETg01BGj2DTg01;:j2VTg003Zj2UTg01;\j2TTg00:ej3PTg01<Hj3MTg01<gj4LTg00R]j38Tg01\Kj4=Tg00Sgj24Tg00S=j2:Tg01d=j5ITg01EYj1;Tg01F8j29Tg01Faj3BTg01GJj2KTg016;j2ATg016Yj4>Tg018@j25Tg018cj1NTg01I>j1OTg019Hj3?Tg00o0j3QTg01enj2RTg000`j6STg00V4j4[Tg00VTj5ZTg019kj4YTg01:Vj7WTg01I`j8XTg0044R1f1R2g01JDf0R3CYp=7P2g01>cR4g01?BR5P5g01?bR6P3g01@iFWp=6f3R7P4P5P5P6f2R4P2P3GXp=@g00@^R8#3R9#3R:#3#3#3#3#\R;#JR</G<R=#CR>P=1123R?A2742#0%07'1[^01^11R@X2>g01>7RA#<RB%CARC%H1RD%F1RE%E1RFg01=YRG,D1RH/7H'61VF6R6P3P4g00]oRHg01AIRI'U1T34=PHIdAM1G2CLRIb6b7b811GGP3b5%<=RG?242#0%0G'1eX3?X01X11P0P<P<f5R0f4RG58=RH?242#0%0H'1\?^01^11\@^@>P3P1f6RHP0P4P2C=RJ#0RKA2G42RL#0'41:;H%00RM'4,13XB1PHP0P4P2P3DI1:;0,1KPGP7P4P2O3A2074#0/1Mg01JkRM#;RK#;,91191K191M5B15B1g01KJ'K=8ABPCP1P11A1GP4PDC>P21A17C>PEPF1518RE%N8,51R8'7,6F%O5R5PF1519R9151:R:'7,6FP5A?1E9A?18:'7,6FC@C@P6PIb6b7b8X91X:1X;1X<11134114G144714G0'1[[^91^:1^;1^<1P3f7R7#0f8RI,:;A270G#0f9PIP0PGC=#0P4P2O6b5b4b=AQ=JL#01RJLESP<P<PHP0C[=8=GRG?242#0%0G'1eX3?X01X11X4@X2>XA<X><P2P3O2n2001101000121100100X?=P3DZW2o"). Qed.

Lemma live_bytes_maps_subtract_all : forall cuts maps, live_bytes (maps_subtract_all maps cuts) <= live_bytes maps.
Proof.
ltac2:(KReplay.run1 (kr_t_Relim ()) [] "p'0h04__x1h14mapsh24cutsh37__arithh44__ffh54__p1h68__varmaph75__with84__x2h91Hh:2IHh;1ah<2a0h=1lh>1ni001bi011pp;1p;2p;3p;4p;6p;7p;8p;5g006gj12Tg007Lj1[Tg007jj1FTg008MR0j2BTg008mj1>Tg00`Hj23Tg00aHj11Tg01BjR1j20Tg00:Ej18Tg016;j27Tg0177j1ATg017Uj1@Tg018@j2<Tg01;:j2VTg003Zj2UTg01;\j2TTg00:ej3QTg01<Hj3JTg01<gj4ITg00R]j39Tg01gWj3ETg00S=j24Tg00Sgj2=Tg01cAj3DTg01CFj2GTg01D9j1HTg01Dbj2;Tg01E>j2:Tg01Aij1CTg016Yj4KTg01BGj2LTg01H6j6MTg01HZj7NTg01I>j1OTg019Hj3PTg01I`j8?Tg01hMj4RTg01j@j8STg00V4j4ZTg00VTj5YTg019kj4XTg01:Vj7WTg0044R2f1R3g01JDf0R4CXp=6P3g01>cR5g01?BR6P6g01?bR7P4g01@iFWp=5g00@^R8#2R9#2#2#2#2#2#[R:#FR;/B;R<#>R=P<1343#1%14R>'0^1=R?X2=g01>7R@#8RA%>@R@1723%A2RB%@2RC1<28R8/68'51VC7RDP4f2REg00]oRFg01AIRG'U1T4E=QFGdg01=YRG=J23CIRFb4b6b7X021044^02P4%13O1b3%8<,34#1/0>eX1=P0P;P;f3R0=9<E,34#1/0>^1=\?^==P4P2P1g01jo9E21f4R1,4:RH14:0RI,=HRJ5D4RK/3E#1%1KP>P3PKO1P4PHPJ1G:010GI%H:RJ,;I':p-0RIPAP@P2172EP3%C2CKPBPCP5P6P6P7PCP5P6P6P71L2G1<29R9'6,5CPCP5P6P6P7P1EMFN%O6AP289,68,5CG?PDPFb4b6b7X02X82W510G3/:E1=3E,03[^02^82^5IP4f5,4:RI/;JPIf6,4:P3O4b3b9CRGSP;P;P1P0CZ=9<E,34#1/0>eX1=X:?X2=X>;X;;P3P4O2n2001101000121100100X<<P4DYW2o"). Qed.

Lemma vm_backing_used_clean : forall mo, vm_clean mo ->
  vm_backing_used mo = live_bytes (vm_backed_maps (m_vmmaps mo)).
Proof.
ltac2:(KReplay.run1 (kr_t_Relim ()) [] "h01xh14__x1h24__x2h31lh41mh51nh61Hh72Hlh82Hmh97__arithh:4__ffh;8__varmaph<5__with=2moh>1yp;1p;2p;3p;<p;4p;7p;6p;Bg01kTj1_Tg006gj16Tg007Lj1STg007jj1HTg008Mj2^Tg008mj1<Tg009Mj1;Tg00:Ej19Tg00:ej34j1WTg00;?j18Tg00jRj1@Tg00Z3j1:Tg00_Kj1>Tg00aHj15Tg00`Hj2?Tg00bAj2=Tg00baR0j17Tg00cAR1j22Tg00SgR2j21Tg01R[j1VTg003Zj23Tg01^Pl<MTg016;j2ITg01Aij1JTg016Yj4KTg0177j1GTg017Uj1LTg018@j2ATg01BGj2FTg01m7j3PTg019Hj3QTg019kj4ETg01:Vj7TTg01;:j2UTg01;\j2]Tg01<Hj3\Tg01<gj4[Tg01mZj4ZTg000`j6CTg01S9j4YTg01]El<XTg01]jlBDTg0044R3f1R4f0R534p=0P3P3g01a[P5CYp=Bg01nER6P3P3P3P0P0f3R0f2R7P4g01JkR8g01=YR9P5M<Xp=RP3P3P3P3P3P3P1f6R:f5R;f4R<P1P0P7P9P4g00kPR1P1P5MBDp=OP3P3P3P3P3P3P2P5P4P7P2P0P<P;P:f7f8f9MBDp=Ng00?h%_5g01E>g00@^R2#6R=#6#6#6#6#6#S#HR>/^>R?#<R@%;4%9?R?34%<>RA%84%9>RB34%@7%:7#>#5'0P5%;0=4@?%8<=4ABP@P?%::#>R</?5#5%8:,=>#7/21'1%5<R:'0X3@PAPB1?<?#51=>5#7/21'1/0:X3A%:;#>RA#5R<%78R8/21R@'1R0/0<1291RC,1<RD/0<P3P3%W3REP5X03RFPE1045#VX>3X03P0PDPFPFPF1145#B,33X43X53P<P<133<RDP@PCPFPFPF1245#B,33X43X53P8PFPF%75,33X061339CR1331FOM:NP<P<PDM<Mg01>7RD#9%<DP31I37P4%J3CK%G3%L3RDg01>cg01?BR6P6g01?bR6P31A32R21F391A3=5P35Q3g01@BP2CEg01@iFT1UD6P5P7g00]oR6g01AIRD'31]57=46DdA\394C[b:b;b<X13X231294,15/05^13^23P5P1P:O2b9CZ1?A?#51=>B#7/21'1/0<e%8;P5EC%;;P4EC%@;/0<eW8W7P4P5O2n2001000000121000000W6W=o"). Qed.

Lemma vm_backing_used_le_live' : forall mo, m_vm_materialized mo = [] ->
  vm_backing_used mo <= vm_live_bytes (m_vmmaps mo).
Proof.
ltac2:(KReplay.run1 (kr_t_Relim ()) [] "h01zh12Hmh21lh32mop;1p;3p;2p;8p;6g006gj10Tg007Lj1JTg007jj1BTg008mj1?Tg00;?j1>Tg00:Ej1ITg00:ej3FTg00Z3j1:Tg00_Kj19Tg009Mj18Tg00`Hj24Tg00aHj12Tg00bAj27Tg00baj1=Tg00cAj26Tg00Sgj23Tg00^Oj1;Tg01BjR0j21Tg01gWj3HTg01ndj1ETg01oZj1DTg020Tj2<Tg01j@j8ATg022Kj1CTg000`j65Tg022lj1@Tg00jRj1GTg00?hg00@^#0#0#0#0#0#0#J#BR1#?R2f0R3#>%I1R43FP2P4f2R5#:R6#9%85'4#2R51713#=g00kPR7'6'3%;6R6'1X22g0044R2g01=YR81353/16X02P2f1R5#:R9#9%85R:'4#2R;1136X02P2P0g01jo9H20%E9R2%D9R0'4R6/4:#2%26%221<:61<02GA%;9R9,1;e13;8%C;E51687%@7E51714#=/67,3;/19e%>5P3E5%G5/19eW1W3o"). Qed.

Lemma vm_backing_used_le_live : forall mo, vm_clean mo ->
  vm_backing_used mo <= vm_live_bytes (m_vmmaps mo).
Proof.
ltac2:(KReplay.run1 (kr_t_Relim ()) [] "h01Hh12Hmh22_Hh32mop;1p;2p;3g01kTj1>Tg006gj10Tg007Lj17Tg007jj16Tg008Mj2=Tg008mj15Tg009Mj13Tg00:Ej12Tg00:ej31Tg00;?j14Tg00jRj18Tg00Z3j19Tg00^Oj1:Tg01Bjj2<Tg023Mj2;Tg00?hf0R0#>g01E>g00@^#0#0#0#0#0#0#7#6R1/=1R2#5R3f1R4#3%22R231%51R5%44%21R131f2R6#8%96#:'<P0f3#3=132f4#4=151f5/;0W1W2P4P0O2n2001000000120000000W0W3o"). Qed.

Lemma vm_clean_with_vmmaps : forall h mo, vm_clean mo -> vm_clean (with_vmmaps h mo).
Proof.
ltac2:(KReplay.run1 (kr_t_Relim ()) [] "h01Ah11Bh21Hh31hh42mop;1p;2p;3p;4g01kTj17Tg006gj11Tg007Lj1:Tg007jj18Tg008Mj2;Tg008mj16Tg009Mj13Tg00:Ej14Tg00:ej30Tg00;?j12Tg00ACj25Tg00?Mj49Tg004Rg00?hf0R0#7g01E>g00@^#1#1#1#1#1#1#:#8R1/;1R2#6R3f1R4#3%42R230%61R5%24%41R130f3R6f2'5#7P0%36=032f4#2=051f6f5'5R6#3=032%26=051P4P0C9W1W0P4P0O2n2001000000120000000W2W4W3o"). Qed.

Lemma page_round_up_Z_nonneg : forall x, 0 <= x -> 0 <= page_round_up_Z x.
Proof.
ltac2:(KReplay.run1 (kr_t_Relim ()) [] "h07__arithh14__ffh28__varmaph35__with44__x1h52Hxh61xp;2p;1p;3p;8p;4p;7g01Bjj21Tg01P<j16Tg00Sgj29Tg01MYj2PTg025@j2NTg00:Ej1?Tg008mj1>Tg016;j2<Tg0177j1;Tg017Uj18Tg01BGj23Tg018@j2:Tg01I>j1OTg019Hj3MTg01_Oj3KTg01I`j8FTg01;:j2@Tg003Zj2ATg01;\j2BTg00:ej3=Tg01<Hj3CTg01<gj4DTg01Aij1ETg019kj45Tg01Dbj2GTg025]j4HTg026>j4ITg026ij1JTg006gj17Tg01:Vj7LTf0R0#7#7p=0g0044R1f1R2g01JDP0C5p=4P2g01>cR3g01?BR4P4g01?bR5P0g01@iFLp=2g01=YR6/10R7g00@^R8#0#0#0#0#0#0#6R9,92%68R:'PR;/N9P9P;P9g01>7R<#?R=%><R<1<12%;1R>%81R?P3P4P4P51316R31:18R8'4,2?%O41319R49M18131:5K1,43,2?GF1@?5R5P0f2R:g00]oR8g01AIR@'A1B0:==8@dAC162CDR@b1b2b3X41116;\7^41P0P:P2O2b0P=P<%E1R:P>P1P3g01a4P4C5,2?P5P@b1b2b31G69P0b0CHP=P<P:P>1434,2?P5P@b1b2b31169P0b0CI%J2,16eW5X61o"). Qed.

Lemma vm_clean_mprotect_model_next : forall m a n, vm_clean m -> vm_clean (mprotect_model_next m a n).
Proof.
ltac2:(KReplay.run1 (kr_t_Relim ()) [] "h02Hch11ah21mh31np;1p;2p;3p;8g006gj10Tg007Lj1BTg007jj14Tg01kTj12Tg00Z3j1ATg027gj1:Tg01ndj17Tg01oZj15Tg00S=j21Tg00Sgj26Tg01cAj33Tg028aj18Tg029\j19Tg02:Qj1@Tg02;Hj1?Tg02<Cj1;Tg02=<j8<Tg02>3j3=Tg02?bj3>Tg00?hg00@^#0#0#0#0#0#0#BR0#4R1f2R2#2f3R3#AR4#:%74%541102R5f1R6,10,6533%84%94%@4%?4%;4G<f07=3A>326#2eW0X31W1W2o"). Qed.

Fixpoint tlive {R} (B : Z) (t : itree node R) (mo : Model) : Prop :=
  match t with
  | Ret _ => True
  | Vis n k => forall rsp mo' evs, nstep n mo rsp mo' evs -> vm_live_bytes (m_vmmaps mo') <= B /\ tlive B (k rsp) mo'
  end.

Definition nstep_lim (B : Z) (n : node) (mo : Model) (rsp : resp) (mo' : Model) (evs : list event) : Prop :=
  nstep n mo rsp mo' evs /\ vm_live_bytes (m_vmmaps mo') <= B.

