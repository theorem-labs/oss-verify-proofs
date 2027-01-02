(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/RT_iclifts.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 20 of its 46 lines of code are new or changed and 49 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Mem Frame Cells Step Arr ImageA RzCPS.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface RT_state RT_rep RT_facts RT_artfacts RT_icfacts I_consts I_qck R_m2s I_memcpyw I_memsetw I_memchrw I_strnlenw I_strlen R_isPoisoned I_lift I_lift2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RT_iclifts () := "C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface3rtsK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface3ARTC56Stdlib6ZArith6BinInt1Z2ltC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9rng_classI47Corelib4Init9Datatypes4prod00C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface7fs_sizeK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3subI47Corelib4Init5Logic2or00K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B:RT_icfacts<rta_shw_liveC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B:RT_icfacts=rta_shw_frameC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B:RT_icfacts=rta_shw_stackC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B:RT_icfacts;rta_shw_imgK47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface7rt_liveC46Stdlib5Lists4List2InI47Corelib4Init5Logic3and00I47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9rt_framesC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface6rt_sp0C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B5I_qck8qc_wordsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8I_consts=region_in_memK46Stdlib9micromega5Tauto8GFormula04I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B6RT_rep3RTAI47Corelib4Init9Datatypes3nat00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9STACK_WINC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface8SEGTOP_AC46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface:USTACK_TOPI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega=RingMicromega3Op203I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B:RT_icfacts>rta_icells_allC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B:RT_icfacts=rta_icells_slC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B6I_lift;memcpy_liftC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B;RT_artfacts=rta_art_factsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B<R_isPoisoned9rip_proofc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B:RT_iclifts6rta_icc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B:RT_iclifts7rta_shwC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B6I_lift;memset_liftC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B6I_lift;memchr_liftC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B6I_lift<strnlen_liftC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B7I_lift2;strlen_liftc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B:RT_iclifts6rta_slC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B7I_lift2@asan_memset_liftC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B7I_lift2@asan_memcpy_lift".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma rta_shw : forall Σ m p n, ART RTA Σ m -> 0 < n -> rng_class RTA Σ p n -> qc_words m p n /\ region_in_mem p n.
Proof.
  intros Σ m p n HA Hn HC. cbn [ART rt_live rt_frames rt_sp0 RTA] in *. unfold rtA_live, rtA_frames, rtA_sp0 in *.
  destruct HC as [(p0 & k0 & Hin & H1 & H2)|[(f & k & Hin & H1 & H2)|[(H1 & H2)|(H1 & H2)]]].
  - exact (rta_shw_live Σ m HA p0 k0 p n Hin H1 H2 ltac:(lia)).
  - exact (rta_shw_frame Σ m HA f k p n Hin H1 H2 ltac:(lia)).
  - exact (rta_shw_stack Σ m HA p n H1 H2 ltac:(lia)).
  - exact (rta_shw_img Σ m HA p n H1 H2 ltac:(lia)).
Qed.

Lemma rta_ic : forall Σ m, ART RTA Σ m -> icells m /\ icells_ms m /\ icells_mc m /\ icells_sn m /\ m2s_cells m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_iclifts ()) [] "h02HAh11mh22Σp;1p;3g0000j16Tg001Ej10Tg001jj12Tg002Hj11Tg002kj15Tg003Mj34Tg00_Aj33Tg00SBR0#6g00Yh#0#0#0R1#0#0#0#2#1%21#1#5[f1R1f0R2540f2?312W0W1W2o"). Qed.
Lemma rta_sl : forall Σ m, ART RTA Σ m -> icells_sl m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_iclifts ()) [] "h02HAh11mh22Σp;1p;3g0000j16Tg001Ej10Tg001jj12Tg002Hj11Tg002kj15Tg003Mj34Tg00`cj33Tg00SBR0#6g00Yh#0#0#0R1#0#0#0#2#1%21#1#5[f1R1f0R2540f2?312W0W1W2o"). Qed.

Theorem rta_memcpy : memcpy_icontract RTA e_memcpy.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_iclifts ()) [] "p;5g00bDj50Tg00SBg00c_g00eAg00f`g00h:D0o"). Qed.
Theorem rta_memset : memset_icontract RTA e_memset.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_iclifts ()) [] "p;5g00iUj50Tg00SBg00c_g00eAg00f`g00h:D0o"). Qed.
Theorem rta_memchr : memchr_icontract RTA.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_iclifts ()) [] "p;5g00k0j50Tg00SBg00c_g00eAg00f`g00h:D0o"). Qed.
Theorem rta_strnlen : strnlen_icontract RTA.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_iclifts ()) [] "p;5g00lKj50Tg00SBg00c_g00eAg00f`g00h:D0o"). Qed.
Theorem rta_strlen : strlen_icontract RTA.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_iclifts ()) [] "p;6g00mgj60Tg00SBg00c_g00eAg00f`g00h:g00oCE0o"). Qed.
Theorem rta_asan_memset : memset_icontract RTA e_asan_memset.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_iclifts ()) [] "p;5g010]j50Tg00SBg00c_g00eAg00f`g00h:D0o"). Qed.
Theorem rta_asan_memcpy : memcpy_icontract RTA e_asan_memcpy.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_iclifts ()) [] "p;5g012>j50Tg00SBg00c_g00eAg00f`g00h:D0o"). Qed.
