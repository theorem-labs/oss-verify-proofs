(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                              B twin (EDITED): from                   md5           *)
(*               (          ): W5E/RtcaMallocV.v from W5D/RtcaMallocV.v, stage md5                                  *)
(** * W5E.RtcaMallocV — malloc's V contract at       's RTCA (          ,           ;           s1 (i)).  NEW.
    [rtca_mallocV_gen : RT_ifaceVI.malloc_contractV_gen RTCA], the MALLOCV premise of inflate_JdC_c14 (and of the
    W5AD / W5AR inflate clones) at the instance        's uncompress2 bridge runs at.  malloc pushes no fake frame, so
    it runs at RTCA with the A frames uncompress2 has pushed.  From the A side's closed V contract
    (W5D/MallocJRtba.mallocV_closed : RT_malloc.malloc_contractV, at MALLOC_NMAX) as W5D/MallocJA.rtbLD_mallocV lifts
    it to RTB_LD, with RTB's [frames S = []] dropped:
    - ART_C's class-5 conjuncts carry by RTC_smV.cls5_keep: malloc's footprint W misses the fake-stack box
      (fsb_miss), and the box's four regions are exactly the class-5 cells ([fsb_box_cls5] below);
    - lay_link carries since malloc keeps the layout (RtbArA.lay_link_lay); drv_consts by RT_fsbmiss.fsb_drv_keep;
    - rt_pres widens to the class-5 frames by RTC_smV.rt_pres_app5;
    - rt_frames RTCA = A frames ++ class-5 frames is kept (malloc keeps the A frames, the class-5 state rides along). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Frame ubsan_halts.Lib.Exec
  Asan.Lib.RzCPS ubsan_halts.Lib.MState ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_ok.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fsbmiss.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_malloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_stackmalloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceVIw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTC_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTC_smV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.RtcArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.MallocJRtba.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Import ListNotations.
Open Scope Z_scope.
Local Notation asegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).

(** the fake-stack box's four regions are the class-5 cells *)
Lemma fsb_box_cls5 : forall (L : layoutA) (W : list ivl) (a n : Z),
  fsb_box L W -> 0 <= n -> cls5_cell (l_FSB L) a n -> disjoint_from W a n.
Proof.
  intros L W a n (A & B & C & D) Hn HC.
  unfold cls5_cell in HC. destruct HC as [H|[H|[H|H]]].
  - apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_fsbmiss.dsj_sub W _ _ _ _ A);
    lia.
  - apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_fsbmiss.dsj_sub W _ _ _ _ B);
    lia.
  - apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_fsbmiss.dsj_sub W _ _ _ _ C);
    lia.
  - apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_fsbmiss.dsj_sub W _ _ _ _ D);
    unfold shad; lia.
Qed.

(* ASan 1.4 wild path (              ,           s1): the A side's closed WIDE V contract, as
   MallocJRtba.mallocV_closed is the finite one (the same two core arguments) *)
Definition mallocV_closed_w :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_malloc.malloc_contractV_w :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_malloc.rta_mallocV_w
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_malcore_m.core_prim
       (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_refill.refill_ok
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_sys_nodesV.fixed_commit_okV))
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_malsec.mal_core_sec
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_sys_nodesV.grant_node_okV
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_sys_nodesV.fixed_commit_pab_okV).

Section RtcaMalloc.
Context {CE__ : Ceiling} {AR__ : RtMSpecA.AsanRes}.
Context {LAY : layoutA}.
Local Notation RTCA := (@RtcArA.RTCA CE__ AR__ LAY).

Theorem rtca_mallocV_gen : malloc_contractV_gen RTCA.
Proof.
  intros [S g] PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m n lo
    VGS MST Hn Ha0 Htp Hlen Hcr ART0 MI CALL UW.
  change (@ART_CA CE__ AR__ LAY (S, g) m) in ART0. destruct ART0 as (HC & HL & HD).
  pose proof HC as (HA & HI5 & FL5 & FF5 & OK5 & HH5 & BR5).
  change (Z.of_nat (length (live S)) < LIVE_MAX) in Hlen.
  change (mcost n <= credit S) in Hcr.
  change (call_ok RTA S m sp lo) in CALL.
  pose proof CALL as (ST & LOW & LOR & SPT & SPA).
  change (rtA_sp0 S - STACK_WIN <= lo) in LOW.
  destruct (sm_pre S m 1%nat lo HA ltac:(lia) LOW) as (FC & FH & FL & OK & NB & HH & FF & TLS & (dtvbeg & Hdb & TGA) & TC
    & (tb & te & TT) & M2S & FSOK & HLO & FSL & HD0 & HDL & HX & HXL & HT & HTL).
  assert (HnW : 1 <= n <= MALLOC_NMAX) by (rewrite MALLOC_NMAX_val; lia).
  eapply cps_conseq.
  { exact (MallocJRtba.mallocV_closed S PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 F fc m n lo VGS MST HnW Ha0 Htp Hlen Hcr HA MI CALL UW). }
  { intros c Hc. exact Hc. }
  intros c (S' & p & HAS & Hlive & Hfr & _ & _ & Hcr' & Hp0 & Hpm & Hpn & _ & EL).
  cbn [rt_live rt_frames rt_credit RTA] in Hlive, Hfr, Hcr'. unfold rtA_live, rtA_frames, rtA_credit in Hlive, Hfr, Hcr'.
  assert (D5 : forall W, fsb_miss (lay S) W -> forall a k, 0 <= k -> cls5_cell (l_FSB (lay S)) a k -> disjoint_from W a k)
    by (intros W FM a k Hk HC5; exact (fsb_box_cls5 (lay S) W a k (fsb_miss_box _ _ FM) Hk HC5)).
  exists (S', g), p.
  split.
  - unfold ASTA in HAS |- *. eapply AST_conseq; [exact HAS| |intros mo Hmo; exact Hmo].
    intros ms (m' & RET & (HA' & MI' & WM & STK) & PRES & WR & ACC & (W & MU & FM)).
    exists m'. split; [exact RET|]. split; [|split; [|split; [exact WR| exact ACC]]].
    + split; [|exact (conj MI' (conj WM STK))].
      destruct (cls5_keep S S' g m m' W EL FSOK (D5 W FM) MU WM HI5 FL5 FF5 OK5 BR5) as (HI' & FL' & FF' & BR').
      split; [exact (conj HA' (conj HI' (conj FL' (conj FF' (conj OK5 (conj HH5 BR'))))))|].
      split; [exact (@lay_link_lay CE__ AR__ LAY (S, g) (S', g) EL HL)|].
      exact (fsb_drv_keep W m m' MU (proj2 FM) HD).
    + exact (rt_pres_app5 (live S) (frames S) S g (bv_unsigned sp) m m' W PRES MU FSOK (D5 W FM) OK5).
  - split; [exact Hlive|].
    split; [change (frames S' ++ frames_B (S', g) = frames S ++ frames_B (S, g)); unfold frames_B, FSB_B; cbn [fst snd];
            rewrite Hfr, EL; reflexivity|].
    split; [change (l_sp0 (lay S') = l_sp0 (lay S)); rewrite EL; reflexivity|].
    split; [change (l_vsh (lay S') = l_vsh (lay S)); rewrite EL; reflexivity|].
    split; [exact Hcr'|].
    exact (conj Hp0 (conj Hpm Hpn)).
Qed.

(* ASan 1.4 wild path (              ,           s1): the same proof over the WIDE contract *)
Theorem rtca_mallocV_gen_w : malloc_contractV_gen_w RTCA.
Proof.
  intros [S g] PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m n lo
    VGS MST Hn Ha0 Htp Hlen Hcr ART0 MI CALL UW.
  change (@ART_CA CE__ AR__ LAY (S, g) m) in ART0. destruct ART0 as (HC & HL & HD).
  pose proof HC as (HA & HI5 & FL5 & FF5 & OK5 & HH5 & BR5).
  change (Z.of_nat (length (live S)) < LIVE_MAX) in Hlen.
  change (mcost n <= credit S) in Hcr.
  change (call_ok RTA S m sp lo) in CALL.
  pose proof CALL as (ST & LOW & LOR & SPT & SPA).
  change (rtA_sp0 S - STACK_WIN <= lo) in LOW.
  destruct (sm_pre S m 1%nat lo HA ltac:(lia) LOW) as (FC & FH & FL & OK & NB & HH & FF & TLS & (dtvbeg & Hdb & TGA) & TC
    & (tb & te & TT) & M2S & FSOK & HLO & FSL & HD0 & HDL & HX & HXL & HT & HTL).
  assert (HnW : 1 <= n <= MALLOC_NMAX) by (rewrite MALLOC_NMAX_val; lia).
  eapply cps_conseq.
  { exact (mallocV_closed_w S PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 F fc m n lo VGS MST HnW Ha0 Htp Hlen Hcr HA MI CALL UW). }
  { intros c Hc. exact Hc. }
  intros c (S' & p & HAS & Hlive & Hfr & _ & _ & Hcr' & Hp0 & Hpm & Hpn & _ & EL).
  cbn [rt_live rt_frames rt_credit RTA] in Hlive, Hfr, Hcr'. unfold rtA_live, rtA_frames, rtA_credit in Hlive, Hfr, Hcr'.
  assert (D5 : forall W, fsb_miss (lay S) W -> forall a k, 0 <= k -> cls5_cell (l_FSB (lay S)) a k -> disjoint_from W a k)
    by (intros W FM a k Hk HC5; exact (fsb_box_cls5 (lay S) W a k (fsb_miss_box _ _ FM) Hk HC5)).
  exists (S', g), p.
  split.
  - unfold ASTA in HAS |- *. eapply AST_conseq; [exact HAS| |intros mo Hmo; exact Hmo].
    intros ms (m' & RET & (HA' & MI' & WM & STK) & PRES & WR & ACC & (W & MU & FM)).
    exists m'. split; [exact RET|]. split; [|split; [|split; [exact WR| exact ACC]]].
    + split; [|exact (conj MI' (conj WM STK))].
      destruct (cls5_keep S S' g m m' W EL FSOK (D5 W FM) MU WM HI5 FL5 FF5 OK5 BR5) as (HI' & FL' & FF' & BR').
      split; [exact (conj HA' (conj HI' (conj FL' (conj FF' (conj OK5 (conj HH5 BR'))))))|].
      split; [exact (@lay_link_lay CE__ AR__ LAY (S, g) (S', g) EL HL)|].
      exact (fsb_drv_keep W m m' MU (proj2 FM) HD).
    + exact (rt_pres_app5 (live S) (frames S) S g (bv_unsigned sp) m m' W PRES MU FSOK (D5 W FM) OK5).
  - split; [exact Hlive|].
    split; [change (frames S' ++ frames_B (S', g) = frames S ++ frames_B (S, g)); unfold frames_B, FSB_B; cbn [fst snd];
            rewrite Hfr, EL; reflexivity|].
    split; [change (l_sp0 (lay S') = l_sp0 (lay S)); rewrite EL; reflexivity|].
    split; [change (l_vsh (lay S') = l_vsh (lay S)); rewrite EL; reflexivity|].
    split; [exact Hcr'|].
    exact (conj Hp0 (conj Hpm Hpn)).
Qed.
End RtcaMalloc.
