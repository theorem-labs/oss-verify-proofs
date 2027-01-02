(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): W5BB/RTB_carry.v from W5AB/RTB_carry.v, stage md5                                  *)
(*             ,                   (          /         one RTB bridge shared by the MALLOC and FREE lifts).  NEW.
   r4         the footprint condition is the BOX form (RT_fsbmiss r4).
   The class-5 state of the product runtime RTB (g-residue's RT_B / RTB_rec) is read from the class-5 BOX: the hint word
   at FSB + 40, the flags at FSB + 35840, the frames at FSB +          (free and busy) and their shadow at
   shad FSB +         (g-residue's W5box plus the hint).  A run of the A runtime that
   - ends in ART_A S' with no A frame out and the same layout, and
   - writes only a set W that misses the box ([fsb_miss]), and unmaps only a set G that misses it ([wmono_off G]),
   keeps ART_B with the same class-5 state ([rtb_carry]; the keep form [rtb_carry_k]), and its client preservation at
   RTA (live S, frames S = []) gives RTB's (live_B, frames_B: the busy class-5 frames and their shadows) ([rtb_pres],
   [rtb_pres_k]). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fsbmiss.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fsbgeo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_facts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac csz := repeat match goal with
  | |- context [Z.of_nat (cells_size ?cs)] =>
      let v := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with v
  end.

(** ** 1. the class-5 frames and their shadows, inside the box *)

Lemma c5_frame_in : forall FSB p, 0 <= p < 512 ->
  FSB + 0x509000 <= frame_addr FSB 5 p /\ frame_addr FSB 5 p + 2048 <= FSB + 0x509000 + 0x100000.
Proof.
  intros FSB p Hp. unfold frame_addr, fsz. change (2 ^ 20) with 1048576. change (2 ^ 5) with 32. lia.
Qed.

Lemma c5_shad_in : forall FSB p, FSB mod 4096 = 0 -> 0 <= p < 512 ->
  shad FSB + 0xa1200 <= shad (frame_addr FSB 5 p) /\ shad (frame_addr FSB 5 p) + 256 <= shad FSB + 0xa1200 + 0x20000.
Proof. intros FSB p HF Hp. rewrite sh5 by lia. unfold shad. lia. Qed.

(** ** 2. the carry *)

(** free's release unmaps, so the run keeps writability only outside a gone set G ([wmono_off G], free's wmono_out
    by conversion), and G misses the box too. Malloc passes G = [] ([rtb_carry_w]). *)
Theorem rtb_carry : forall (S S' : rtsA) (g : fsst) (m m' : mem) (W G : list ivl),
  ART_B (S, g) m -> ART_A S' m' -> frames S' = [] -> lay S' = lay S ->
  munch W m m' -> wmono_off G m m' -> fsb_box (lay S) W -> fsb_box (lay S) G ->
  ART_B (S', g) m'.
Proof.
  intros S S' g m m' W G H HA' FR' EL MU WO (A & B & C & D) (A' & B' & C' & D').
  pose proof (geoB (S, g) m H) as (_ & _ & _ & _ & _ & G5).
  pose proof H as (HA & FRS & HI & FL & FF0 & OK & HH & BR).
  unfold FSB_B in G5, HI, FL, FF0. unfold fs5_busy_rep, FSB_B in BR. cbn [fst snd] in G5, HI, FL, FF0, OK, HH, BR.
  unfold ART_B, fs5_busy_rep, FSB_B. cbn [fst snd]. rewrite EL.
  pose proof OK as (OKL & _). change (NF 5) with 512 in OKL.
  split; [exact HA'|]. split; [exact FR'|].
  split.
  { unfold fs_hintv in *. apply (rw_cells_transport_off G W m m' _ _ HI MU WO); csz;
      [apply (dsj_sub W _ _ _ _ A) | apply (dsj_sub G _ _ _ _ A')]; lia. }
  split.
  { unfold fs_flags in *. apply (u8arr_transport_off G W m m' _ _ FL MU WO); rewrite length_map, OKL;
      [apply (dsj_sub W _ _ _ _ B) | apply (dsj_sub G _ _ _ _ B')];
      unfold fl_base, flags_off; change (32768 - 2 ^ (15 - 5)) with 31744; lia. }
  split.
  { intros p Hp Hz. change (NF 5) with 512 in Hp. destruct (FF0 p ltac:(change (NF 5) with 512; exact Hp) Hz) as
      ((j1 & J1) & (j2 & J2)).
    change (fsz 5) with 2048 in *. change (2048 / 8) with 256 in *.
    pose proof (c5_frame_in (l_FSB (lay S)) p Hp) as (X1 & X2).
    pose proof (c5_shad_in (l_FSB (lay S)) p G5 Hp) as (Y1 & Y2).
    split; [exists j1 | exists j2]; (eapply rw_cells_transport_off; [eassumption | exact MU | exact WO | |]); csz;
      [apply (dsj_sub W _ _ _ _ C) | apply (dsj_sub G _ _ _ _ C') | apply (dsj_sub W _ _ _ _ D) | apply (dsj_sub G _ _ _ _ D')];
      lia. }
  split; [exact OK|]. split; [exact HH|].
  rewrite Forall_forall in BR |- *. intros p Hp. destruct (BR p Hp) as (B1 & B2 & B3).
  pose proof (busy_lt512 (S, g) m p H Hp) as P512.
  pose proof (c5_frame_in (l_FSB (lay S)) (Z.of_nat p) ltac:(lia)) as (X1 & X2).
  pose proof (c5_shad_in (l_FSB (lay S)) (Z.of_nat p) G5 ltac:(lia)) as (Y1 & Y2).
  split; [apply (wr_at_transport_off G m m' _ _ B1 WO); apply (dsj_sub G _ _ _ _ C'); lia|].
  split; [apply (wr_at_transport_off G m m' _ _ B2 WO); apply (dsj_sub G _ _ _ _ D'); lia|].
  apply (rw_cells_transport_off G W m m' _ _ B3 MU WO); csz; [apply (dsj_sub W _ _ _ _ C) | apply (dsj_sub G _ _ _ _ C')]; lia.
Qed.

(** malloc's form: nothing unmapped *)
Corollary rtb_carry_w : forall (S S' : rtsA) (g : fsst) (m m' : mem) (W : list ivl),
  ART_B (S, g) m -> ART_A S' m' -> frames S' = [] -> lay S' = lay S ->
  munch W m m' -> wmono asegs m m' -> fsb_miss (lay S) W -> ART_B (S', g) m'.
Proof.
  intros S S' g m m' W H HA' FR' EL MU WM FM.
  exact (rtb_carry S S' g m m' W [] H HA' FR' EL MU (wmono_off_nil m m' WM) (fsb_miss_box _ _ FM) (fsb_box_nil (lay S))).
Qed.

(** the keep form (            's drain): the box's cells unchanged, via keep_to_munch *)
Lemma artb_layout : forall S g (m : mem), ART_B (S, g) m -> layout_ok (lay S).
Proof.
  intros S g m (HA & _). pose proof (ART_wf S m HA) as HW. apply rt_wf_split in HW as [(LO & _) _]. exact LO.
Qed.

Theorem rtb_carry_k : forall (S S' : rtsA) (g : fsst) (m m' : mem) (G : list ivl),
  ART_B (S, g) m -> ART_A S' m' -> frames S' = [] -> lay S' = lay S ->
  fsb_keep (lay S) m m' -> wmono_off G m m' -> fsb_box (lay S) G -> ART_B (S', g) m'.
Proof.
  intros S S' g m m' G H HA' FR' EL KP WO FG.
  destruct (keep_to_munch (lay S) (artb_layout S g m H) m m' KP) as (W & MU & FM).
  exact (rtb_carry S S' g m m' W G H HA' FR' EL MU WO FM FG).
Qed.

(** ** 3. client preservation at RTB *)

Theorem rtb_pres : forall (S : rtsA) (g : fsst) (m m' : mem) (W : list ivl) (sp : Z),
  ART_B (S, g) m -> munch W m m' -> fsb_box (lay S) W ->
  rt_pres (live S) (frames S) sp m m' -> rt_pres (live_B (S, g)) (frames_B (S, g)) sp m m'.
Proof.
  intros S g m m' W sp H MU (A & B & C & D) PR a Ha.
  pose proof (geoB (S, g) m H) as (_ & _ & _ & _ & _ & G5). unfold FSB_B in G5. cbn [fst] in G5.
  unfold live_B in Ha. cbn [fst] in Ha.
  destruct Ha as [Ha|[Ha|[Ha|[Ha|Ha]]]].
  - apply PR. left. exact Ha.
  - apply PR. right. left. exact Ha.
  - apply PR. right. right. left. exact Ha.
  - destruct Ha as (f & k & Hin & Hx). destruct (frames_B_in (S, g) m f k H Hin) as (-> & p & _ & Hp & ->).
    unfold FSB_B in Hx. cbn [fst] in Hx. change (fs_size 5) with 2048 in Hx.
    pose proof (c5_frame_in (l_FSB (lay S)) (Z.of_nat p) ltac:(lia)) as (X1 & X2).
    apply MU. apply (disjoint_outside W (l_FSB (lay S) + 0x509000) 0x100000); [exact C| lia].
  - destruct Ha as (f & k & Hin & Hx). destruct (frames_B_in (S, g) m f k H Hin) as (-> & p & _ & Hp & ->).
    unfold FSB_B in Hx. cbn [fst] in Hx. change (fs_size 5) with (8 * 256) in Hx. rewrite shad_add8 in Hx.
    pose proof (c5_shad_in (l_FSB (lay S)) (Z.of_nat p) G5 ltac:(lia)) as (Y1 & Y2).
    apply MU. apply (disjoint_outside W (shad (l_FSB (lay S)) + 0xa1200) 0x20000); [exact D| lia].
Qed.

Theorem rtb_pres_k : forall (S : rtsA) (g : fsst) (m m' : mem) (sp : Z),
  ART_B (S, g) m -> fsb_keep (lay S) m m' ->
  rt_pres (live S) (frames S) sp m m' -> rt_pres (live_B (S, g)) (frames_B (S, g)) sp m m'.
Proof.
  intros S g m m' sp H KP PR.
  destruct (keep_to_munch (lay S) (artb_layout S g m H) m m' KP) as (W & MU & FM).
  exact (rtb_pres S g m m' W sp H MU FM PR).
Qed.

(** ** 4. (           ,           ;             's        asks) RTB with a layout-only guard, and the RTB fields that
    read only the layout and the class-5 state; MOVED here from RTB_malloc so FREE's lift (RTB_free) needs no
    RT_malloc text *)
Definition RTB_L (L : layoutA -> Prop) : rt_sig :=
  mkRTS rtsB (fun B m => ART_B B m /\ L (lay (fst B))) (fun B mo => ARTM_A (fst B) mo) live_B frames_B
    (fun B => rtA_allow (fst B)) sp0_B (fun B => rtA_credit (fst B)) (fun B => l_vsh (lay (fst B))).

Lemma rtb_lay_fields : forall (S S' : rtsA) (g : fsst), lay S' = lay S ->
  frames_B (S', g) = frames_B (S, g) /\ sp0_B (S', g) = sp0_B (S, g)
  /\ l_vsh (lay (fst (S', g))) = l_vsh (lay (fst (S, g))).
Proof.
  intros S S' g EL. unfold frames_B, FSB_B, sp0_B. cbn [fst snd]. rewrite EL. split; [reflexivity|]. split; reflexivity.
Qed.

(**             's rtb_pres_k2 (W5AB/RTB_free l.55-77 in its fr9,         ), word for word *)
(**             's rtb_pres_k, with the post's live list *)
Theorem rtb_pres_k2 : forall (S S' : rtsA) (g : fsst) (m m' : mem) (sp : Z),
  ART_B (S, g) m -> fsb_keep (lay S) m m' ->
  rt_pres (live S') (frames S) sp m m' -> rt_pres (live_B (S', g)) (frames_B (S, g)) sp m m'.
Proof.
  intros S S' g m m' sp H KP PR.
  destruct (keep_to_munch (lay S) (artb_layout S g m H) m m' KP) as (W & MU & (A & B & C & D)).
  intros a Ha.
  pose proof (geoB (S, g) m H) as (_ & _ & _ & _ & _ & G5). unfold FSB_B in G5. cbn [fst] in G5.
  unfold live_B in Ha. cbn [fst] in Ha.
  destruct Ha as [Ha|[Ha|[Ha|[Ha|Ha]]]].
  - apply PR. left. exact Ha.
  - apply PR. right. left. exact Ha.
  - apply PR. right. right. left. exact Ha.
  - destruct Ha as (f & k & Hin & Hx). destruct (frames_B_in (S, g) m f k H Hin) as (-> & p & _ & Hp & ->).
    unfold FSB_B in Hx. cbn [fst] in Hx. change (fs_size 5) with 2048 in Hx.
    pose proof (c5_frame_in (l_FSB (lay S)) (Z.of_nat p) ltac:(lia)) as (X1 & X2).
    apply MU. apply (disjoint_outside W (l_FSB (lay S) + 0x509000) 0x100000); [exact C| lia].
  - destruct Ha as (f & k & Hin & Hx). destruct (frames_B_in (S, g) m f k H Hin) as (-> & p & _ & Hp & ->).
    unfold FSB_B in Hx. cbn [fst] in Hx. change (fs_size 5) with (8 * 256) in Hx. rewrite shad_add8 in Hx.
    pose proof (c5_shad_in (l_FSB (lay S)) (Z.of_nat p) G5 ltac:(lia)) as (Y1 & Y2).
    apply MU. apply (disjoint_outside W (shad (l_FSB (lay S)) + 0xa1200) 0x20000); [exact D| lia].
Qed.

(** r6 (           ; AF_DRV route (a),       's afdrv RTBA: ART_BA := ART_B /\ lay_link /\ drv_consts m): RTB with a
    layout-only guard AND the driver constants.       's RTBA is RTB_LD of lay_link's two equations, by conversion. *)
Definition RTB_LD (L : layoutA -> Prop) : rt_sig :=
  mkRTS rtsB (fun B m => ART_B B m /\ L (lay (fst B)) /\ drv_consts m) (fun B mo => ARTM_A (fst B) mo) live_B frames_B
    (fun B => rtA_allow (fst B)) sp0_B (fun B => rtA_credit (fst B)) (fun B => l_vsh (lay (fst B))).
