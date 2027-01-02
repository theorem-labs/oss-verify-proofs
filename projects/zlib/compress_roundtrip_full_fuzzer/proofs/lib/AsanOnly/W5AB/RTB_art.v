(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* g-residue (                 ,           s3: art_facts at the product runtime RTB, Part 3).  NEW.
   af_frame_release at RTB (the first busy class-5 frame: its flag byte is the one write; the runtime after it is the
   product with that flag cleared), the record rtb_art_facts : art_facts RTB, and       's L2 ask (      ): the slot
   placement in envAX's conjunct-19 / 21 form, with RTA_SEGTOP <= f in the low arm. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.SysStep ubsan_halts.Lib.Frame
  ubsan_halts.Lib.Exec Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_thread.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_fs_ok.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_tlsgetaddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_facts0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_facts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_sep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_trans.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_release.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_stackmalloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_artfacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTB_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTB_facts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTB_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA AsanOnly.ZL2W.RtEnvA0
  AsanOnly.ZL2W.RtEnvA5 AsanOnly.ZL2W.RtEnvAX AsanOnly.ZL2W.RtM2FsA.
Local Notation asegs := RtImageA.rta_psegs.
Local Notation mem := (word -> option byte).
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac csz := repeat match goal with
  | |- context [Z.of_nat (cells_size ?cs)] =>
      let v := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with v
  end.

(** ** af_frame_release
    r2 (g-residue                  , for AF at       's RTBA): the release state keeps the A runtime, [fst B' = fst B]
    (so the layout, and RTBA's layout link); [rtb_frame_release] is the field's form, below.
    r3 (      ,       's                 s2): the flag byte's place, above the image and off the low shadow's
    [SHB + 0x2b00, SHB + 0x4000) (so a flag write misses DrvKeepA's drv footprint, by drv_fp_range) *)
Theorem rtb_frame_release_fst : forall (B : rts RTB) (m : mem) f k fr, ART RTB B m -> rt_frames RTB B = (f, k) :: fr ->
    exists (B' : rts RTB) (fl : Z), fst B' = fst B
      /\ SEGTOP_A <= fl /\ (fl + 1 <= SHB + 0x2b00 \/ SHB + 0x4000 <= fl)
      /\ rw_cells asegs m fl [C1 (Z_to_bv 8 1)]
      /\ ~ aclient (rt_live RTB B) (rt_frames RTB B) USTACK_TOP fl
      /\ 0 < fl /\ fl + 1 <= rt_sp0 RTB B - STACK_WIN
      /\ ro_cells asegs m (f + fs_size k - 8) [C8 (Z_to_bv 64 fl)]
      /\ forall m', munch [(fl, fl + 1)] m m' -> wmono asegs m m' -> rw_cells asegs m' fl [C1 (Z_to_bv 8 0)] ->
           ART RTB B' m' /\ rt_frames RTB B' = fr /\ rt_live RTB B' = rt_live RTB B /\ rt_sp0 RTB B' = rt_sp0 RTB B
           /\ rt_vsh RTB B' = rt_vsh RTB B
           /\ rt_credit RTB B' = rt_credit RTB B /\ rt_allow RTB B' = rt_allow RTB B
           /\ (forall mo, ARTM RTB B mo -> ARTM RTB B' mo).
Proof.
  intros [S g] m f k fr H E.
  change (ART_B (S, g) m) in H. change (frames_B (S, g) = (f, k) :: fr) in E.
  pose proof H as (HA & FRS & HI & FL & FF0 & OK & HH & BR).
  pose proof (geoB (S, g) m H) as (GL & G0 & G2 & G3 & G4 & G5).
  unfold FSB_B, sp0_B in GL, G0, G2, G3, G4, G5. cbn [fst] in GL, G0, G2, G3, G4, G5.
  pose proof OK as (OKL & OK01). change (NF 5) with 512 in OKL. cbn [snd] in OKL, OK01.
  unfold frames_B, FSB_B in E. cbn [fst snd] in E.
  destruct (busy_from (fss_flags g) 0) as [|p r] eqn:EB; cbn [map] in E; [discriminate|].
  injection E as <- <- <-.
  unfold fs5_busy_rep, fs_hintv, fs_flags, FSB_B in BR, HI, FL, FF0. cbn [fst snd] in BR, HI, FL, FF0.
  rewrite EB in BR. apply Forall_cons_iff in BR as [(BWf & BWs & BP) BRt].
  assert (Hpin : In p (busy_from (fss_flags g) 0)) by (rewrite EB; left; reflexivity).
  pose proof (busy_lt512 (S, g) m p H Hpin) as P5.
  assert (Hpl : (p < length (fss_flags g))%nat) by lia.
  assert (Hb : nth p (fss_flags g) 0 = 1).
  { assert (E01 : nth p (fss_flags g) 0 = nth p (fss_flags g) 1) by (apply nth_indep; exact Hpl).
    rewrite E01.
    assert (Hin1 : In (nth p (fss_flags g) 1) (fss_flags g)) by (apply nth_In; exact Hpl).
    rewrite Forall_forall in OK01. destruct (OK01 _ Hin1) as [X|X]; [| exact X].
    exfalso. exact (busy_from_nth0 _ _ Hpin X). }
  assert (EFL : fl_base (l_FSB (lay S)) 5 = l_FSB (lay S) + 35840) by (unfold fl_base, flags_off; cbn; lia).
  assert (FLB : rw_cells asegs m (fl_base (l_FSB (lay S)) 5 + Z.of_nat p) [C1 (Z_to_bv 8 1)]).
  { assert (Hn : nth_error (map b8 (fss_flags g)) p = Some (Z_to_bv 8 1)).
    { rewrite nth_error_map, (nth_error_nth' _ 0 Hpl), Hb. reflexivity. }
    exact (u8arr_byte m _ _ _ _ FL Hn). }
  assert (EF8 : l_FSB (lay S) = 8 * (l_FSB (lay S) / 8)) by (clear - G5; Z.div_mod_to_equations; lia).
  exists (S, mkFs (fss_hint g) (upd (fss_flags g) p 0)), (fl_base (l_FSB (lay S)) 5 + Z.of_nat p).
  split; [reflexivity|].
  split; [rewrite EFL; unfold SEGTOP_A; lia|].
  split; [rewrite EFL; unfold SHB; lia|].
  split; [exact FLB|].
  split.
  { change (~ aclient (live S) (frames_B (S, g)) USTACK_TOP (fl_base (l_FSB (lay S)) 5 + Z.of_nat p)).
    rewrite EFL. intros [A|[A|[A|[A|A]]]].
    - lia.
    - apply (client_static_cover _ A). apply (disjoint_outside CS_W (l_FSB (lay S) + 35840 + Z.of_nat p) 1).
      + apply dsj_CS_out. right. unfold SEGTOP_A. lia.
      + lia.
    - destruct A as (p0 & n0 & Hin & Hx).
      destruct (live_in_grant S m p0 n0 HA Hin) as (b & gn & _ & A & B1 & B2 & _). unfold apart in A. lia.
    - destruct A as (f0 & k0 & Hin & Hx). destruct (frames_B_in (S, g) m f0 k0 H Hin) as (-> & p0 & _ & _ & ->).
      rewrite fs5, fa5 in Hx. unfold FSB_B in Hx. cbn [fst] in Hx. lia.
    - destruct A as (f0 & k0 & Hin & Hx). destruct (frames_B_in (S, g) m f0 k0 H Hin) as (-> & p0 & _ & Hp0 & ->).
      rewrite fs5 in Hx. unfold FSB_B in Hx. cbn [fst] in Hx.
      replace (frame_addr (l_FSB (lay S)) 5 (Z.of_nat p0) + 2048)
        with (frame_addr (l_FSB (lay S)) 5 (Z.of_nat p0) + 8 * 256) in Hx by lia.
      rewrite shad_add8, sh5 in Hx by lia. unfold SHB in Hx.
      set (F8 := l_FSB (lay S) / 8) in *. clearbody F8. lia. }
  split; [rewrite EFL; lia|].
  split; [change (fl_base (l_FSB (lay S)) 5 + Z.of_nat p + 1 <= l_sp0 (lay S) - STACK_WIN); rewrite EFL; lia|].
  split.
  { rewrite fs5. replace (frame_addr (l_FSB (lay S)) 5 (Z.of_nat p) + 2048 - 8)
      with (frame_addr (l_FSB (lay S)) 5 (Z.of_nat p) + 2040) by lia. exact (ro_of_rw m _ _ BP). }
  intros m' MU WM FLZ.
  assert (MB : munch (W5box (S, g)) m m').
  { refine (munch_weaken _ _ m m' _ MU). intros x Hx. unfold W5box, FSB_B in Hx. cbn [fst outside] in Hx.
    destruct Hx as (O1 & _). cbn [outside]. rewrite EFL. split; [lia| exact I]. }
  assert (MF : munch [(l_FSB (lay S), l_FSB (lay S) + 0xb09000)] m m').
  { refine (munch_weaken _ _ m m' _ MU). intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (O1 & _).
    rewrite EFL. split; [lia| exact I]. }
  assert (HA' : ART_A S m').
  { apply (ART_of_but_fs S m' (ART_wf S m HA)).
    - exact (ART_transport_but_fs _ S m m' HA MF WM (fsb_avoid S m HA)).
    - exact (fs_rep_transport _ S m m' (ART_fs S m HA) MB WM (fs_avoid_box S g m H)). }
  split.
  { change (ART_B (S, mkFs (fss_hint g) (upd (fss_flags g) p 0)) m').
    unfold ART_B, FSB_B, fs5_busy_rep. cbn [fst snd fss_hint fss_flags].
    split; [exact HA'|]. split; [exact FRS|].
    split.
    { unfold fs_hintv. apply (rw_cells_transport asegs _ m m' _ _ HI MU WM). csz. cbn [disjoint_from]. rewrite EFL.
      split; [lia| exact I]. }
    split.
    { unfold fs_flags. rewrite map_b8_upd. change (b8 0) with (Z_to_bv 8 0).
      eapply (u8arr_set_byte_W [] m m' _ _ _ _ FL); [rewrite length_map; lia | exact MU | exact WM | exact I | exact FLZ]. }
    split.
    { intros q Hq Hq0. change (NF 5) with 512 in Hq. destruct (Z.eq_dec q (Z.of_nat p)) as [->|Hne].
      - split.
        + pose proof (wr_at_wmono m m' _ _ BWf WM) as W1.
          pose proof (wr_at_stk m' _ _ W1 ltac:(lia)) as St.
          destruct (stk_bytes asegs m' _ _ St ltac:(lia)) as (bs & Hl & Hbs). exists bs. split; [split|].
          * cbn [cells_wf cell_wf]. split; [| exact I]. rewrite Hl.
            replace (frame_addr (l_FSB (lay S)) 5 (Z.of_nat p) + 2048 - frame_addr (l_FSB (lay S)) 5 (Z.of_nat p))
              with 2048 by lia.
            reflexivity.
          * cbn [cells_bytes cbytes]. rewrite app_nil_r. exact Hbs.
          * cbn [cells_size csize]. exact W1.
        + pose proof (wr_at_wmono m m' _ _ BWs WM) as W2.
          pose proof (wr_at_stk m' _ _ W2 ltac:(lia)) as St.
          destruct (stk_bytes asegs m' _ _ St ltac:(lia)) as (bs & Hl & Hbs). exists bs. split; [split|].
          * cbn [cells_wf cell_wf]. split; [| exact I]. rewrite Hl.
            replace (shad (frame_addr (l_FSB (lay S)) 5 (Z.of_nat p)) + 256
                     - shad (frame_addr (l_FSB (lay S)) 5 (Z.of_nat p))) with 256 by lia.
            reflexivity.
          * cbn [cells_bytes cbytes]. rewrite app_nil_r. exact Hbs.
          * cbn [cells_size csize]. exact W2.
      - assert (Hne' : Z.to_nat q <> p) by (intro E; apply Hne; rewrite <- E; lia).
        rewrite nth_upd_other in Hq0 by (intro E; apply Hne'; symmetry; exact E).
        destruct (FF0 q Hq Hq0) as [[j1 J1] [j2 J2]].
        split; [exists j1 | exists j2]; (eapply rw_cells_transport; [eassumption | exact MU | exact WM |]); csz;
          cbn [disjoint_from]; rewrite EFL.
        + rewrite fa5. split; [lia| exact I].
        + rewrite sh5 by lia. unfold SHB. set (F8 := l_FSB (lay S) / 8) in *. clearbody F8. split; [lia| exact I]. }
    split; [split; [rewrite upd_length; exact OKL| exact (Forall01_upd0 _ _ OK01)]|].
    split; [exact HH|].
    rewrite (busy_from_upd0 _ p r EB). rewrite Forall_forall in BRt |- *. intros q Hq.
    destruct (BRt q Hq) as (W1 & W2 & W3).
    split; [exact (wr_at_wmono m m' _ _ W1 WM)|]. split; [exact (wr_at_wmono m m' _ _ W2 WM)|].
    apply (rw_cells_transport asegs _ m m' _ _ W3 MU WM). csz. cbn [disjoint_from]. rewrite EFL, fa5.
    split; [lia| exact I]. }
  split.
  { transitivity (map (fun p0 => (frame_addr (l_FSB (lay S)) 5 (Z.of_nat p0), 5%nat))
                      (busy_from (upd (fss_flags g) p 0) 0)); [reflexivity|].
    rewrite (busy_from_upd0 _ p r EB). reflexivity. }
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  intros mo X. exact X.
Qed.

Theorem rtb_frame_release : forall (B : rts RTB) (m : mem) f k fr, ART RTB B m -> rt_frames RTB B = (f, k) :: fr ->
    exists (B' : rts RTB) (fl : Z), rw_cells asegs m fl [C1 (Z_to_bv 8 1)]
      /\ ~ aclient (rt_live RTB B) (rt_frames RTB B) USTACK_TOP fl
      /\ 0 < fl /\ fl + 1 <= rt_sp0 RTB B - STACK_WIN
      /\ ro_cells asegs m (f + fs_size k - 8) [C8 (Z_to_bv 64 fl)]
      /\ forall m', munch [(fl, fl + 1)] m m' -> wmono asegs m m' -> rw_cells asegs m' fl [C1 (Z_to_bv 8 0)] ->
           ART RTB B' m' /\ rt_frames RTB B' = fr /\ rt_live RTB B' = rt_live RTB B /\ rt_sp0 RTB B' = rt_sp0 RTB B
           /\ rt_vsh RTB B' = rt_vsh RTB B
           /\ rt_credit RTB B' = rt_credit RTB B /\ rt_allow RTB B' = rt_allow RTB B
           /\ (forall mo, ARTM RTB B mo -> ARTM RTB B' mo).
Proof.
  intros B m f k fr H E. destruct (rtb_frame_release_fst B m f k fr H E) as (B' & fl & _ & _ & _ & R).
  exists B', fl. exact R.
Qed.

(** ** the record *)
Theorem rtb_art_facts : art_facts RTB.
Proof.
  apply mkAF.
  - exact rtb_client_consts.
  - exact rtb_frame.
  - exact rtb_with_fds.
  - exact rtb_mat_stable.
  - exact rtb_acc_live.
  - exact rtb_live_slack.
  - exact rtb_acc_stack.
  - exact rtb_acc_static.
  - exact rtb_live_range.
  - exact rtb_live_disj.
  - exact rtb_frames_range.
  - exact rtb_sp0_range.
  - exact rtb_sp0_win.
  - exact rtb_frame_release.
  - exact rtb_frames_align.
  - exact rtb_frames_disj.
  - exact rtb_fshadow_apart.
  - exact rtb_got_lib.
  - exact rtb_acc_lits.
  - exact rtb_frames_hi.
  - exact rtb_frames_wr.
  - exact rtb_vsh_bytes.
Qed.

(** **       's L2 (       ask): envAX conjuncts 19 / 21 as they read, at RTB *)
Theorem ART_slot_place_RTB_c : forall (B : rts RTB) (m : mem) f, ART RTB B m -> slot5_B B f ->
  ((RtEnvA0.RTA_SEGTOP <= f /\ f + RtEnvAX.rta_ff_cls <= shad 0) \/ RtEnvA5.SHTOP <= f)
  /\ f + RtEnvAX.rta_ff_cls <= rt_sp0 RTB B - RtEnvAX.STACK_WIN_X
  /\ (shad f + RtM2FsA.rta_ff_sh <= f \/ f + RtEnvAX.rta_ff_cls <= shad f).
Proof.
  intros B m0 f H SL. destruct (ART_slot_place_RTB B m0 f H SL) as (P1 & P2 & P3).
  pose proof (geoB B m0 H) as (_ & G0 & _).
  assert (F0 : 0x5fc000 <= f) by (destruct SL as (p & Hp & ->); rewrite fa5; lia).
  unfold RtEnvA0.RTA_SEGTOP, RtEnvAX.rta_ff_cls, RtEnvA5.SHTOP, RtM2FsA.rta_ff_sh.
  split; [destruct P1 as [P1|P1]; [left; split; lia| right; exact P1]|].
  split; [exact P2|]. destruct P3 as [P3|P3]; [left; lia| right; exact P3].
Qed.

(** ** the census *)
Print Assumptions rtb_art_facts.
Print Assumptions ART_slot_place_RTB_c.
