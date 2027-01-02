(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): W5E/MemcpyEvtA.v from W5D/MemcpyEvtA.v, stage md5                                  *)
(** * W5E.MemcpyEvtA — MCPY: DrvContractsA.memcpy_evtA from I_lift's own Section premises (       ,           ,
             ).  NEW.
    memcpy_evtA RT is the machine (evt) half of c14 W5A/A/I_lift.memcpy_lift: the same walk W1 (imemcpy_spec RIP at
    e_memcpy), then memcpy_lift's tail (icpt_after: ART and the client frame across the copy; the destination's bytes),
    under evt_mono instead of cps / ASTA.  FDO / MST (the model-side premises) are gone with the ASTA wrapper.
    The Section premises are I_lift's, word for word: AF, RIP, AF_IC, AF_SHW.  chk_ok_of and icpt_after are copied
    from I_lift's Section Lift (their proofs unchanged), so this text does not depend on how End Lift generalizes them.
    The RT := RTBA discharge of the four premises is W5D/MemcpyEvtRtba. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.StrFun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_small.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_consts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_qck.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.IcptSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_read.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_memcpyw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_memcpy.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_memsetw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_memchrw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_strnlenw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_strnlen.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.DrvContractsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.

Section MEvt.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis RIP : rip_stmt.
Hypothesis AF_IC : forall Σ m, ART RT Σ m -> icells m /\ icells_ms m /\ icells_mc m /\ icells_sn m /\ m2s_cells m.
Hypothesis AF_SHW : forall Σ m p n, ART RT Σ m -> 0 < n -> rng_class RT Σ p n -> qc_words m p n /\ region_in_mem p n.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, kHighShadowEnd in *; lia.

Lemma chk_ok_ofE : forall Σ m p n, ART RT Σ m -> 0 <= n <= 2^40 -> (0 < n -> acc asegs m p n /\ rng_class RT Σ p n) ->
  chk_ok m p n.
Proof using AF_SHW.
  intros Σ m p n ART0 Hn H. destruct (Z.eq_dec n 0) as [->|NZ].
  - split; [intros i Hi; lia| split; [intros Hc; lia| intros Hc; lia]].
  - destruct (H ltac:(lia)) as (AC & RC). destruct (AF_SHW Σ m p n ART0 ltac:(lia) RC) as (QW & RIM).
    split; [exact AC| split; [exact QW| intros _; split; [exact RIM| lia]]].
Qed.

Lemma icpt_afterE : forall Σ m m' usp lo (W : list (Z * Z)) d n,
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> lo <= usp -> usp <= USTACK_TOP ->
  munch W m m' -> wmono asegs m m' ->
  (forall x, in_ranges W x -> (d <= x < d + n) \/ (lo <= x < usp)) ->
  (forall i, 0 <= i < n -> aclient (rt_live RT Σ) (rt_frames RT Σ) usp (d + i)) ->
  ART RT Σ m' /\ rt_pres_ex (rt_live RT Σ) (rt_frames RT Σ) usp d n m m'.
Proof using AF.
  intros Σ m m' usp lo W d n ART0 L1 L2 L3 MU WM HW HD. split.
  - apply (af_frame RT AF Σ m m' lo ART0 L1); [| exact WM].
    intros a Ha. apply MU. apply outside_of_not_in_ranges'. intros Hin. destruct (HW _ Hin) as [Hd|Hs].
    + apply Ha. assert (E : bv_unsigned a = d + (bv_unsigned a - d)) by lia. rewrite E.
      specialize (HD (bv_unsigned a - d) ltac:(lia)).
      destruct HD as [H|[H|[H|[H|H]]]]; [left; lia| right; left; exact H| right; right; left; exact H
                                          | right; right; right; left; exact H| right; right; right; right; exact H].
    + apply Ha. left. ul.
  - intros a Ha Hout. apply MU. apply outside_of_not_in_ranges'. intros Hin. destruct (HW _ Hin) as [Hd|Hs]; [exact (Hout Hd)|].
    destruct (aclient_split RT AF Σ m usp _ ART0 Ha); ul.
Qed.

Theorem memcpy_evt_lift : memcpy_evtA RT.
Proof using AF RIP AF_IC AF_SHW.
  intros Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m d s bs lo
    -> -> -> D0 S0 NB BS CSRC CDST OV ART0 MI0 CALL.
  set (n := Z.of_nat (length bs)) in *.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  destruct CALL as (ST & LOW & LOR & SPT & SPA).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  destruct (AF_IC Σ m ART0) as (IC & _ & _ & _ & M2S).
  destruct CSRC as (CS & SEPS). destruct CDST as (CD & DCL & DWR).
  assert (CHS : chk_ok m s n) by (apply (chk_ok_ofE Σ m s n ART0); [lia| exact CS]).
  assert (CHD : chk_ok m d n) by (apply (chk_ok_ofE Σ m d n ART0); [lia| exact CD]).
  destruct (wr_at_rw_CB m d n DWR ltac:(lia)) as (junk & DST).
  unfold n in DST. rewrite Nat2Z.id in DST.
  assert (SEPD : n = 0 \/ d + n <= lo \/ usp <= d).
  { destruct (Z.eq_dec n 0) as [E|NE]; [left; exact E| right].
    destruct (range_side d n lo usp); [| ul| lia| right; lia| left; lia].
    intros i Hi. destruct (aclient_split RT AF Σ m usp (d + i) ART0 (DCL i Hi)); [left; lia| right; ul]. }
  assert (RS : n = 0 \/ s + n <= 2^47).
  { destruct (Z.eq_dec n 0) as [E|NE]; [left; exact E| right]. destruct CHS as (_ & _ & RO). destruct (RO ltac:(lia)) as (RIM & _).
    unfold region_in_mem, kLowMemEnd, kHighShadowEnd, kHighMemEnd in RIM. lia. }
  assert (RD : n = 0 \/ d + n <= 2^47).
  { destruct (Z.eq_dec n 0) as [E|NE]; [left; exact E| right]. destruct CHD as (_ & _ & RO). destruct (RO ltac:(lia)) as (RIM & _).
    unfold region_in_mem, kLowMemEnd, kHighShadowEnd, kHighMemEnd in RIM. lia. }
  assert (W1 : evt asegs (imemcpy_post ra (Z_to_bv 64 usp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc d s bs lo m)
                 (entry_st ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 d) (Z_to_bv 64 s) (Z_to_bv 64 n) a3 a4 a5 a6 a7
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_memcpy m)).
  { unfold entry_st, e_memcpy. rewrite ESP.
    pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
    lstep.
    apply (imemcpy_spec RIP) with (junk := junk); try reflexivity; try assumption; rewrite ?(unsigned_lit usp) by ul; try ul;
      try assumption. }
  eapply evt_mono; [exact W1|]. clear W1. intros ms PO.
  unfold imemcpy_post in PO.
  destruct PO as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI & ST' & DC & SC).
  rewrite (unsigned_lit usp) in MU, ST' by ul.
  destruct (icpt_afterE Σ m m' usp lo _ d n ART0 LOW ltac:(ul) ltac:(ul) MU WM) as (ART' & PRES).
  { intros x (l & h & Hin & Hx). cbn in Hin. destruct Hin as [E|[E|[]]]; injection E as <- <-; [left; lia| right; ul]. }
  { intros i Hi. apply DCL. exact Hi. }
  exists m'. split; [rewrite ESP; do 16 eexists; reflexivity|].
  split; [split; [exact ART'| split; [exact MI| split; [exact WM| exact ST']]]|].
  split; [exact PRES|].
  destruct DC as [[_ DB] _]. cbn [cells_bytes cbytes] in DB. rewrite app_nil_r in DB. exact DB.
Qed.

End MEvt.
