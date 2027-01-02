(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.RtbaSlotsA — g-residue (                 ): open slots of       's A5InstA (                  ) at
      RT := RTBA AR (W5D/RtbArA), from my RTB texts through       's [art_rtba_rtb].  NEW.  Each theorem is the
      slot's Section hypothesis at the instance's choices (rt_slot5 := slot5_B, rt_flag5 := flag5_B):
    - [ART_flag_place_RTBA]: RTB_flag.rtb_flag_place;
    - [FZ_R0_A]: every leaf of rt_fuzz_one returns 0 (it ends `;;; ret 0`), at any effects / zlib ops whose bind and
      return are Spec.Monad's (RtMSpecA.reffA is). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.SysStep ubsan_halts.Lib.Frame
  ubsan_halts.Lib.Exec Asan.Lib.RzCPS ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTB_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTB_flag.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTB_sha.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTB_art.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_facts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_usage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtM2ShA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvVprLeafA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.DrvKeepA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA AsanOnly.ZL2W.RtEnvA0
  AsanOnly.ZL2W.RtEnvA5 AsanOnly.ZL2W.RtEnvAX.
Local Notation mem := (word -> option byte).
Import ListNotations.
Open Scope Z_scope.

Section RtbaSlots.
(*        TEST COPY (RtbArA r3, the MALLC ceiling link): RTBA is at a ceiling; g-residue's text otherwise *)
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}.
(*        TEST COPY r2 (RtbArA r4): and at the run's layout LAY *)
Context {LAY : layoutA}.

(** ART_flag_place (A5InstA l.147) at RT := RTBA, rt_slot5 := slot5_B, rt_flag5 := flag5_B *)
Theorem ART_flag_place_RTBA : forall (B : rts (@RTBA CE__ AR__ LAY)) (m : mem) f, ART (@RTBA CE__ AR__ LAY) B m -> slot5_B B f ->
  RtEnvA0.RTA_SEGTOP <= flag5_B B f /\ flag5_B B f + 1 <= rt_sp0 (@RTBA CE__ AR__ LAY) B - RtEnvAX.STACK_WIN_X
  /\ RtEnvA5.apart_shA (flag5_B B f, flag5_B B f + 1)
  /\ (forall p n, In (p, n) (rt_live (@RTBA CE__ AR__ LAY) B) -> flag5_B B f + 1 <= p \/ p + n <= flag5_B B f)
  /\ (forall g, slot5_B B g -> flag5_B B f + 1 <= g \/ g + RtEnvAX.rta_ff_cls <= flag5_B B f).
Proof.
  intros B m f H S. exact (rtb_flag_place B m f (art_rtba_rtb B m H) S).
Qed.

(** sha_tables at RTB: the three plan tables are CS_ACC rows (RT_rep), so ART_A's static_acc gives them
    (RT_facts.rta_acc_static_cs); RTB_sha.ART_sha_RTB's one premise *)
Lemma sha_tables_RTB : forall (B : rts RTB) (m : mem), ART RTB B m -> RtM2ShA.sha_tables m.
Proof.
  intros [S g] m H. change (ART_B (S, g) m) in H. pose proof H as (HA & _). cbn [fst] in HA.
  unfold RtM2ShA.sha_tables, RtM2ShA.rta_strategy_tbl, RtM2ShA.rta_dflush_tbl, RtM2ShA.rta_iflush_tbl.
  split; [| split];
    match goal with |- acc _ _ ?a ?n => apply (RT_facts.rta_acc_static_cs S m HA (a, a + n));
      [unfold CS_ACC; solve [repeat (first [left; reflexivity | right])] | cbn; lia | cbn; lia] end.
Qed.

(** ART_sha (A5InstA l.145) at RT := RTBA *)
Theorem ART_sha_RTBA : forall (B : rts (@RTBA CE__ AR__ LAY)) (m : mem), ART (@RTBA CE__ AR__ LAY) B m -> RtM2ShA.sha_consts m.
Proof.
  intros B m H. exact (ART_sha_RTB sha_tables_RTB B m (art_rtba_rtb B m H)).
Qed.

(** the allow list's two facts from the A runtime's well-formedness (layout_ok's l_al0 and allow_main windows,
    budget_wf's aw windows, and RT_state.aw_credit0) *)
Lemma allowB_of_wf : forall S : rtsA, rt_wf S -> A_wf (rtA_allow S) /\ A_bytes (aw S) <= CREDIT0.
Proof.
  intros S W. pose proof W as (LOK & RW & _ & SW & _ & _ & BW & _).
  pose proof BW as (_ & AWF & _).
  pose proof (RT_usage.al0_facts (lay S) LOK) as (AL & _).
  pose proof (RT_usage.allow_main_wf (lay S) LOK) as AM.
  split.
  - unfold rtA_allow, A_wf in *. apply Forall_app; split; [exact AWF|]. apply Forall_app; split; [exact AL| exact AM].
  - exact (proj2 (aw_credit0 S RW SW BW)).
Qed.

(** s4: the allow predicate, RT_Ballow.allowB's body word for word (W5AB/RT_Ballow.v,             's, is RED in
    k20 at its l.38, so it is restated here, not imported) *)
Definition allowBA (B : rtsB) : Prop := A_wf (rtA_allow (fst B)) /\ A_bytes (aw (fst B)) <= CREDIT0.

(** ART_allowB (A5InstA l.146) at RT := RTBA, rt_allowB := allowBA *)
Theorem ART_allowB_RTBA : forall (B : rts (@RTBA CE__ AR__ LAY)) (m : mem), ART (@RTBA CE__ AR__ LAY) B m -> allowBA B.
Proof.
  intros [S g] m H. pose proof (art_rtba_rtb (S, g) m H) as HB. change (ART_B (S, g) m) in HB.
  pose proof HB as (HA & _). cbn [fst] in HA. unfold allowBA. cbn [fst].
  exact (allowB_of_wf S (ART_wf S m HA)).
Qed.

(** s5: AF (A5InstA l.124) at RT := RTBA, from RTB_art.rtb_art_facts.  Every field reads ART RTBA through
    art_rtba_rtb; the two that conclude ART keep the layout link: af_frame at the same state, af_frame_release by
    RTB_art r2's rtb_frame_release_fst (the release keeps fst B, so its layout) *)
Theorem AF_RTBA : art_facts (@RTBA CE__ AR__ LAY).
Proof.
  pose proof rtb_art_facts as F.
  apply mkAF.
  - intros Σ m H. exact (af_client_consts RTB F Σ m (art_rtba_rtb Σ m H)).
  - intros Σ m m' sp H HS HK WM. apply rtba_of_rtb;
      [exact (af_frame RTB F Σ m m' sp (art_rtba_rtb Σ m H) HS HK WM)| exact (rtba_link Σ m H)
      | exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.DrvKeepA.drv_frame_RTBA Σ m m' sp H
        HS HK)].
  - exact (af_with_fds RTB F).
  - exact (af_mat_stable RTB F).
  - intros Σ m p n H. exact (af_acc_live RTB F Σ m p n (art_rtba_rtb Σ m H)).
  - intros Σ m p n H. exact (af_live_slack RTB F Σ m p n (art_rtba_rtb Σ m H)).
  - intros Σ m a n H. exact (af_acc_stack RTB F Σ m a n (art_rtba_rtb Σ m H)).
  - intros Σ m a n H. exact (af_acc_static RTB F Σ m a n (art_rtba_rtb Σ m H)).
  - intros Σ m p n H. exact (af_live_range RTB F Σ m p n (art_rtba_rtb Σ m H)).
  - intros Σ m p1 n1 p2 n2 l1 l2 H. exact (af_live_disj RTB F Σ m p1 n1 p2 n2 l1 l2 (art_rtba_rtb Σ m H)).
  - intros Σ m f k H. exact (af_frames_range RTB F Σ m f k (art_rtba_rtb Σ m H)).
  - intros Σ m H. exact (af_sp0_range RTB F Σ m (art_rtba_rtb Σ m H)).
  - intros Σ m H. exact (af_sp0_win RTB F Σ m (art_rtba_rtb Σ m H)).
  - intros Σ m f k fr H E.
    destruct (rtb_frame_release_fst Σ m f k fr (art_rtba_rtb Σ m H) E)
      as (Σ' & fl & EF & FL1 & FL2 & R1 & R2 & R3 & R4 & R5 & RK).
    exists Σ', fl. split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
    split; [exact R5|].
    intros m' MU WM FZ. destruct (RK m' MU WM FZ) as (A' & K).
    split; [| exact K]. apply rtba_of_rtb; [exact A'| |].
    + apply (lay_link_lay Σ Σ'); [rewrite EF; reflexivity| exact (rtba_link Σ m H)].
    + (* s6 (RtbArA r2): the flag write misses the drv footprint (RTB_art r3's place of fl) *)
      apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.DrvKeepA.drv_munch [(fl, fl + 1)] m
        m' (rtba_drv Σ m H) MU).
      intros x Hx. cbn [outside]. split; [| exact I].
      destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.DrvKeepA.drv_fp_range x Hx); lia.
  - intros Σ m f k H. exact (af_frames_align RTB F Σ m f k (art_rtba_rtb Σ m H)).
  - intros Σ m f1 k1 f2 k2 l1 l2 H. exact (af_frames_disj RTB F Σ m f1 k1 f2 k2 l1 l2 (art_rtba_rtb Σ m H)).
  - intros Σ m f k H. exact (af_fshadow_apart RTB F Σ m f k (art_rtba_rtb Σ m H)).
  - intros Σ m H. exact (af_got_lib RTB F Σ m (art_rtba_rtb Σ m H)).
  - intros Σ m H. exact (af_acc_lits RTB F Σ m (art_rtba_rtb Σ m H)).
  - intros Σ m f k H. exact (af_frames_hi RTB F Σ m f k (art_rtba_rtb Σ m H)).
  - intros Σ m f k H. exact (af_frames_wr RTB F Σ m f k (art_rtba_rtb Σ m H)).
  - intros Σ m H. exact (af_vsh_bytes RTB F Σ m (art_rtba_rtb Σ m H)).
Qed.
End RtbaSlots.

(** FZ_R0 (A5InstA l.144): rt_fuzz_one's leaves return 0, at the instance's effects and zlib ops (s2: the model's
    effects read the Ceiling and AsanRes instances, as A5InstA's Section has them) *)
Section FzR0.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}.
Theorem FZ_R0_A : forall (cu : list Z -> Z -> Z * list Z * Z) (u2win : list Z -> Z -> bool) fuel d s r s',
  mleaf (rt_fuzz_one OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.reffA
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rzc_specA cu u2win) fuel d) s r s' -> r
    = 0.
Proof.
  intros cu u2win fuel d s r s' H. unfold rt_fuzz_one in H. destruct (plan_decode d) as [pl rest].
  cbn [e_bind e_ret OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.reffA] in H.
  apply mleaf_bind in H. destruct H as (a & s1 & _ & H2). apply mleaf_ret in H2. exact (proj1 H2).
Qed.
End FzR0.
