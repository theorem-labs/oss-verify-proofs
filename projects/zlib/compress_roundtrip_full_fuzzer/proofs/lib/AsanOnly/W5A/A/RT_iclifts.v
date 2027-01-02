(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5a-carry (            ): A/RT_iclifts.v, source md5                                 , kr md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Mem
  ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr Asan.Lib.ImageA Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_facts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_artfacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_icfacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_consts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_qck.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_memcpyw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_memsetw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_memchrw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_strnlenw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_strlen.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.KReplay.
Ltac2 kr_t_RT_iclifts () := "C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface3rtsK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface3ARTC56Stdlib6ZArith6BinInt1Z2ltC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface9rng_classI47Corelib4Init9Datatypes4prod00C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface7fs_sizeK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3subI47Corelib4Init5Logic2or00K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A:RT_icfacts<rta_shw_liveC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A:RT_icfacts=rta_shw_frameC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A:RT_icfacts=rta_shw_stackC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A:RT_icfacts;rta_shw_imgK47Corelib4Init9Datatypes4prod01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface7rt_liveC46Stdlib5Lists4List2InI47Corelib4Init5Logic3and00I47Corelib4Init5Logic2ex00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface9rt_framesC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface6rt_sp0C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A5I_qck8qc_wordsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8I_consts=region_in_memK46Stdlib9micromega5Tauto8GFormula04I47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6RT_rep3RTAI47Corelib4Init9Datatypes3nat00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface9STACK_WINC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface8SEGTOP_AC46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums1Z01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A8RT_iface:USTACK_TOPI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega=RingMicromega3Op203I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A:RT_icfacts>rta_icells_allC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A:RT_icfacts=rta_icells_slC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6I_lift;memcpy_liftC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A;RT_artfacts=rta_art_factsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A<R_isPoisoned9rip_proofc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A:RT_iclifts6rta_icc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A:RT_iclifts7rta_shwC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6I_lift;memset_liftC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6I_lift;memchr_liftC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A6I_lift<strnlen_liftC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A7I_lift2;strlen_liftc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A:RT_iclifts6rta_slC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A7I_lift2@asan_memset_liftC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib;asan_agrees3W5A1A7I_lift2@asan_memcpy_lift".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma rta_shw : forall Σ m p n, ART RTA Σ m -> 0 < n -> rng_class RTA Σ p n -> qc_words m p n /\ region_in_mem p n.
Proof.
  (*          (    bound cascade, MEASUREMENT): the stored replay proof hangs once the stack clause of rng_class is
     USTACK_TOP - 10; the four region facts of RT_icfacts' Section SHW, one per rng_class disjunct *)
  intros Σ m p n HA Hn HR. change (ART_A Σ m) in HA.
  destruct HR as [(q & k & Hin & H1 & H2) | [(f & k & Hin & H1 & H2) | [(H1 & H2) | (H1 & H2)]]].
  - first [exact (rta_shw_live Σ m HA q k p n Hin H1 H2 ltac:(lia)) | exact (rta_shw_live Σ m q k p n Hin H1 H2 ltac:(lia))].
  - first [exact (rta_shw_frame Σ m HA f k p n Hin H1 H2 ltac:(lia)) | exact (rta_shw_frame Σ m f k p n Hin H1 H2 ltac:(lia))].
  - first [exact (rta_shw_stack Σ m HA p n H1 H2 ltac:(lia)) | exact (rta_shw_stack Σ m p n H1 H2 ltac:(lia))].
  - first [exact (rta_shw_img Σ m HA p n H1 H2 ltac:(lia)) | exact (rta_shw_img Σ m p n H1 H2 ltac:(lia))].
Qed.

Lemma rta_ic : forall Σ m, ART RTA Σ m -> icells m /\ icells_ms m /\ icells_mc m /\ icells_sn m /\ m2s_cells m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_iclifts ()) [] "h02HAh11mh22Σp;1p;3g0000j16Tg001Jj10Tg001oj12Tg002Mj11Tg0030j15Tg003Rj34Tg00`Vj33Tg00TCR0#6g00[8#0#0#0R1#0#0#0#2#1%21#1#5[f1R1f0R2540f2?312W0W1W2o"). Qed.
Lemma rta_sl : forall Σ m, ART RTA Σ m -> icells_sl m.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_iclifts ()) [] "h02HAh11mh22Σp;1p;3g0000j16Tg001Jj10Tg001oj12Tg002Mj11Tg0030j15Tg003Rj34Tg00b=j33Tg00TCR0#6g00[8#0#0#0R1#0#0#0#2#1%21#1#5[f1R1f0R2540f2?312W0W1W2o"). Qed.

Theorem rta_memcpy : memcpy_icontract RTA e_memcpy.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_iclifts ()) [] "p;5g00ccj50Tg00TCg00eCg00fjg00hNg00imD0o"). Qed.
Theorem rta_memset : memset_icontract RTA e_memset.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_iclifts ()) [] "p;5g00kMj50Tg00TCg00eCg00fjg00hNg00imD0o"). Qed.
Theorem rta_memchr : memchr_icontract RTA.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_iclifts ()) [] "p;5g00lmj50Tg00TCg00eCg00fjg00hNg00imD0o"). Qed.
Theorem rta_strnlen : strnlen_icontract RTA.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_iclifts ()) [] "p;5g00nMj50Tg00TCg00eCg00fjg00hNg00imD0o"). Qed.
Theorem rta_strlen : strlen_icontract RTA.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_iclifts ()) [] "p;6g00onj60Tg00TCg00eCg00fjg00hNg00img011OE0o"). Qed.
Theorem rta_asan_memset : memset_icontract RTA e_asan_memset.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_iclifts ()) [] "p;5g012nj50Tg00TCg00eCg00fjg00hNg00imD0o"). Qed.
Theorem rta_asan_memcpy : memcpy_icontract RTA e_asan_memcpy.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_iclifts ()) [] "p;5g014Tj50Tg00TCg00eCg00fjg00hNg00imD0o"). Qed.
