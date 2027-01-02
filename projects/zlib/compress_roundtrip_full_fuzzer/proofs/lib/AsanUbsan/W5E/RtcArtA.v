(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): W5E/RtcArtA.v from live W5D/RtcArtA.v, md5                                  *)
(** * W5E.RtcArtA — unit-d            (           art_facts RTC part 2;                 art_facts RTCA is the one
    open premise of                's RtcaLiftV / RtcaRCV).  NEW.
    art_facts at       's RTCA (W5D/RtcArA: ART_CA := ART_C /\ lay_link /\ drv_consts) from W5AB/RTC_art.rtc_art_facts:
    - every field that only reads ART goes through ART_CA's first conjunct;
    - af_frame: ART_C by rtc_frame; lay_link is about B alone; drv_consts by DrvKeepA.drv_consts_agree, since no address
      of the driver's footprint is aclient at an RTC state ([drv_fp_not_aclient_C], DrvKeepA's RTBA proof with the A
      frames added: every RTC frame lies in the fake stack, above SEGTOP_A and off the low shadow);
    - af_frame_release: RTC_art.rtc_frame_release_x, whose release state keeps the layout (lay_link, by
      RtbArA.lay_link_lay) and whose one write, the flag byte, lies above SEGTOP_A and off the low shadow's
      [SHB + 0x2b00, SHB + 0x4000), so DrvKeepA.drv_munch keeps drv_consts. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Exec Asan.Lib.ImageA Asan.Lib.RzCPS ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTC_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTC_art.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtEnvB0
  AsanUbsan.ZL2W.RtEnvB5 AsanUbsan.ZL2W.RtEnvBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.DrvKeepA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.RtcArA.
Import ListNotations.
Open Scope Z_scope.
Local Notation asegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).

(** ** no driver-footprint address is aclient at an RTC state (DrvKeepA.drv_fp_not_aclient, with the A frames) *)
Lemma drv_fp_not_aclient_C : forall (B : rts RTC) (m : mem) (sp x : Z), ART RTC B m ->
  rt_sp0 RTC B - STACK_WIN <= sp -> in_drv_fp x -> ~ aclient (rt_live RTC B) (rt_frames RTC B) sp x.
Proof.
  intros B m sp x H HS HX.
  pose proof (drv_fp_range x HX) as RX.
  pose proof rtc_art_facts as F.
  pose proof (rtc_sp0_win B m H) as SP0.
  unfold STACK_WIN in *.
  intros [Hs|[Hc|[Hl|[Hf|Hfs]]]].
  - unfold SHB, SEGTOP_A in RX. lia.
  - destruct Hc as ((lo & hi & Hin & Hr) & _). unfold CLIENT_STATIC in Hin. cbn in Hin.
    destruct Hin as [E|[E|[E|[E|[]]]]]; injection E as <- <-;
      (* r-cmp at B (       ): in_drv_fp gained the two bcmp cell ranges *)
      destruct HX as [H1|[H1|[H1|[(i & Hi & ->)|[(i & Hi & ->)|[H1|H1]]]]]];
      unfold shad, SHB, S_SHORT, S_OVER in *; try lia; Z.div_mod_to_equations; lia.
  - destruct Hl as (p & n & Hin & Hr). destruct B as [S g].
    destruct (live_place_A S m p n (proj1 H) Hin) as (P1 & _ & P3).
    unfold shad, SHB, UTOP, SEGTOP_A in *. change (0 / 8) with 0 in P3. change (0x800000000000 / 8) with 17592186044416 in P3.
    destruct RX as [RX|RX]; [lia|]. destruct P3 as [P3|P3]; lia.
  - destruct Hf as (f & k & Hin & Hr).
    pose proof (af_frames_range RTC F B m f k H Hin) as (F0 & _ & F2 & _).
    pose proof (af_frames_hi RTC F B m f k H Hin) as FH.
    unfold SHB, SEGTOP_A in *. lia.
  - destruct Hfs as (f & k & Hin & Hr).
    pose proof (af_frames_range RTC F B m f k H Hin) as (F0 & _ & F2 & _).
    unfold shad, SHB, SEGTOP_A in *. Z.div_mod_to_equations. lia.
Qed.

Section RTCAart.
Context {CE__ : Ceiling} {AR__ : RtMSpecA.AsanRes}.
Context {LAY : layoutA}.
Local Notation RTCA := (@RTCA CE__ AR__ LAY).

Theorem rtca_frame : forall (B : rts RTCA) (m m' : mem) (sp : Z), ART RTCA B m -> rt_sp0 RTCA B - STACK_WIN <= sp ->
  (forall a : word, ~ aclient (rt_live RTCA B) (rt_frames RTCA B) sp (bv_unsigned a) -> m' a = m a) ->
  wmono asegs m m' -> ART RTCA B m'.
Proof.
  intros B m m' sp (HC & LL & DC) Hsp Hm WM.
  split; [exact (rtc_frame B m m' sp HC Hsp Hm WM)|]. split; [exact LL|].
  apply (drv_consts_agree m m' DC). intros a Ha. apply Hm. exact (drv_fp_not_aclient_C B m sp (bv_unsigned a) HC Hsp Ha).
Qed.

Theorem rtca_frame_release : forall (B : rts RTCA) (m : mem) f k fr, ART RTCA B m -> rt_frames RTCA B = (f, k) :: fr ->
    exists (B' : rts RTCA) (fl : Z), rw_cells asegs m fl [C1 (Z_to_bv 8 1)]
      /\ ~ aclient (rt_live RTCA B) (rt_frames RTCA B) USTACK_TOP fl
      /\ 0 < fl /\ fl + 1 <= rt_sp0 RTCA B - STACK_WIN
      /\ ro_cells asegs m (f + fs_size k - 8) [C8 (Z_to_bv 64 fl)]
      /\ forall m', munch [(fl, fl + 1)] m m' -> wmono asegs m m' -> rw_cells asegs m' fl [C1 (Z_to_bv 8 0)] ->
           ART RTCA B' m' /\ rt_frames RTCA B' = fr /\ rt_live RTCA B' = rt_live RTCA B /\ rt_sp0 RTCA B' = rt_sp0 RTCA B
           /\ rt_vsh RTCA B' = rt_vsh RTCA B
           /\ rt_credit RTCA B' = rt_credit RTCA B /\ rt_allow RTCA B' = rt_allow RTCA B
           /\ (forall mo, ARTM RTCA B mo -> ARTM RTCA B' mo).
Proof.
  intros B m f k fr (HC & LL & DC) E.
  destruct (rtc_frame_release_x B m f k fr HC E) as (B' & fl & SG & SH & FLB & NAC & POS & FLT & RO & POST).
  exists B', fl. split; [exact FLB|]. split; [exact NAC|]. split; [exact POS|]. split; [exact FLT|]. split; [exact RO|].
  intros m' MU WM FLZ. destruct (POST m' MU WM FLZ) as (A' & FR' & LV' & SP' & VS' & CR' & AL' & AM' & LY').
  split.
  { split; [exact A'|]. split; [exact (@lay_link_lay CE__ AR__ LAY B B' LY' LL)|].
    apply (drv_munch [(fl, fl + 1)] m m' DC MU). intros x Hx.
    destruct (drv_fp_range x Hx) as [R|R]; cbn [outside]; (split; [| exact I]); unfold SEGTOP_A, SHB in *; lia. }
  split; [exact FR'|]. split; [exact LV'|]. split; [exact SP'|]. split; [exact VS'|]. split; [exact CR'|].
  split; [exact AL'| exact AM'].
Qed.

Theorem rtca_art_facts : art_facts RTCA.
Proof.
  apply mkAF.
  - intros B m H. exact (rtc_client_consts B m (proj1 H)).
  - exact rtca_frame.
  - exact rtc_with_fds.
  - exact rtc_mat_stable.
  - intros B m p n H Hin. exact (rtc_acc_live B m p n (proj1 H) Hin).
  - intros B m p n H Hin. exact (rtc_live_slack B m p n (proj1 H) Hin).
  - intros B m a n H H1 H2. exact (rtc_acc_stack B m a n (proj1 H) H1 H2).
  - intros B m a n H H0 H1. exact (rtc_acc_static B m a n (proj1 H) H0 H1).
  - intros B m p n H Hin. exact (rtc_live_range B m p n (proj1 H) Hin).
  - intros B m p1 n1 p2 n2 l1 l2 H E Hin. exact (rtc_live_disj B m p1 n1 p2 n2 l1 l2 (proj1 H) E Hin).
  - intros B m f k H Hin. exact (rtc_frames_range B m f k (proj1 H) Hin).
  - intros B m H. exact (rtc_sp0_range B m (proj1 H)).
  - intros B m H. exact (rtc_sp0_win B m (proj1 H)).
  - exact rtca_frame_release.
  - intros B m f k H Hin. exact (rtc_frames_align B m f k (proj1 H) Hin).
  - intros B m f1 k1 f2 k2 l1 l2 H E Hin. exact (rtc_frames_disj B m f1 k1 f2 k2 l1 l2 (proj1 H) E Hin).
  - intros B m f k H Hin. exact (rtc_fshadow_apart B m f k (proj1 H) Hin).
  - intros B m H. exact (rtc_got_lib B m (proj1 H)).
  - intros B m H. exact (rtc_acc_lits B m (proj1 H)).
  - intros B m f k H Hin. exact (rtc_frames_hi B m f k (proj1 H) Hin).
  - intros B m f k H Hin. exact (rtc_frames_wr B m f k (proj1 H) Hin).
  - intros B m H. exact (rtc_vsh_bytes B m (proj1 H)).
Qed.

End RTCAart.
