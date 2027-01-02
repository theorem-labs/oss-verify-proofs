(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5bb-carry (          , pkg-both-p3-r5,             ): W5BB/RTB_frame.v, RT-both, from W5AB/RTB_frame.v md5                                  by                     (counted rules; comments below may name RT-ASan addresses) *)
(* g-residue (                 ,           s3: art_facts at the product runtime RTB, Part 2).  NEW.
   The fields that read the class-5 frames as a footprint: af_frames_disj, af_fshadow_apart, af_frame (a client write
   keeps ART_B) and af_frame_release (clearing a busy frame's flag gives the runtime without it); then the record.
   af_frame's footprint: the client set of the A world (no A frame is out under ART_B) plus the busy class-5 frames and
   their shadows (W5t).  The A runtime is carried as in             's B_fsfree_run: the non-fs reps by the FSB region
   and its shadow (fsb_avoid / fshad_avoid), the fs reps (classes 0-2) by a box that holds the class-5 flags, frames
   and frame shadows (W5box, apart from every class 0-2 cell).  The class-5 cells themselves move by the tight set. *)

From Stdlib Require Import ZArith NArith List Lia Bool FinFun.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.SysStep ubsan_halts.Lib.Frame
  ubsan_halts.Lib.Exec Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_thread.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_ok.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_tlsgetaddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_facts0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_facts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_trans.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_release.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_stackmalloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_artfacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_facts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation asegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac w5d := cbn [disjoint_from]; repeat split; lia.
Local Ltac csz := repeat match goal with
  | |- context [Z.of_nat (cells_size ?cs)] =>
      let v := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with v
  end.

(** ** arithmetic of the class-5 slots *)

Lemma fs5 : fs_size 5 = 2048. Proof. reflexivity. Qed.

Lemma fa5 : forall FSB p, frame_addr FSB 5 p = FSB + 0x509000 + p * 2048.
Proof. intros FSB p. unfold frame_addr, fsz. change (64 * 2 ^ 5) with 2048. change (5 * 2 ^ 20) with 5242880. lia. Qed.

Lemma sh5 : forall FSB p, FSB mod 4096 = 0 -> 0 <= p -> shad (frame_addr FSB 5 p) = SHB + FSB / 8 + 0xa1200 + p * 256.
Proof.
  intros FSB p HF Hp. rewrite shad_frame by lia. unfold fsz.
  change (64 * 2 ^ 5 / 8) with 256. change (5 * 2 ^ 17) with 655360. lia.
Qed.

Lemma shad_add8 : forall a k, shad (a + 8 * k) = shad a + k.
Proof. intros a k. unfold shad. rewrite (Z.mul_comm 8 k), Z.div_add by lia. lia. Qed.

Lemma busy_lt512 : forall B m p, ART_B B m -> In p (busy_from (fss_flags (snd B)) 0) -> (p < 512)%nat.
Proof.
  intros B m0 p H Hp. pose proof H as (_ & _ & _ & _ & _ & (FL & _) & _). unfold NF in FL.
  change (2 ^ (14 - 5)) with 512 in FL. pose proof (busy_from_lt _ _ _ Hp). lia.
Qed.

Lemma busy_from_nth : forall fl k p, In p (busy_from fl k) -> (k <= p)%nat /\ nth (p - k) fl 1 <> 0.
Proof.
  induction fl as [|z r IH]; intros k p H; cbn [busy_from] in H; [destruct H|].
  destruct (Z.eqb z 0) eqn:Ez.
  - destruct (IH (S k) p H) as (L & N). split; [lia|].
    replace (p - k)%nat with (S (p - S k)) by lia. exact N.
  - destruct H as [<-|H].
    + split; [lia|]. rewrite Nat.sub_diag. cbn [nth]. apply Z.eqb_neq. exact Ez.
    + destruct (IH (S k) p H) as (L & N). split; [lia|].
      replace (p - k)%nat with (S (p - S k)) by lia. exact N.
Qed.

Lemma busy_from_nth0 : forall fl p, In p (busy_from fl 0) -> nth p fl 1 <> 0.
Proof. intros fl p H. destruct (busy_from_nth fl 0 p H) as (_ & N). rewrite Nat.sub_0_r in N. exact N. Qed.

Lemma busy_from_nodup : forall fl k, List.NoDup (busy_from fl k).
Proof.
  induction fl as [|z r IH]; intros k; cbn [busy_from]; [constructor|].
  destruct (Z.eqb z 0); [apply IH|]. constructor; [| apply IH].
  intro Hin. pose proof (busy_from_lt _ _ _ Hin). lia.
Qed.

Lemma busy_from_upd_head : forall fl k p r, busy_from fl k = p :: r -> busy_from (upd fl (p - k) 0) k = r.
Proof.
  induction fl as [|z rest IH]; intros k p r H; cbn [busy_from] in H; [discriminate|].
  destruct (Z.eqb z 0) eqn:Ez.
  - assert (Hin : In p (busy_from rest (S k))) by (rewrite H; left; reflexivity).
    destruct (busy_from_lt _ _ _ Hin) as (L & _).
    replace (p - k)%nat with (S (p - S k)) by lia. cbn [upd busy_from]. rewrite Ez. exact (IH (S k) p r H).
  - injection H as <- H. rewrite Nat.sub_diag. cbn [upd busy_from]. cbn [Z.eqb]. exact H.
Qed.

Lemma busy_from_upd0 : forall fl p r, busy_from fl 0 = p :: r -> busy_from (upd fl p 0) 0 = r.
Proof. intros fl p r H. pose proof (busy_from_upd_head fl 0 p r H) as X. rewrite Nat.sub_0_r in X. exact X. Qed.

(** the placement of the fake stack, in the product runtime's terms *)
Lemma geoB : forall B m, ART_B B m ->
  (FSB_B B + 0xb09000 <= 0x7fff7000 \/ 0x10007fff8000 <= FSB_B B) /\ 0x5ff000 <= FSB_B B
  /\ FSB_B B + 0xb09000 <= sp0_B B - STACK_WIN /\ sp0_B B <= 0x800000000000 /\ 0x7fff80000000 <= sp0_B B
  /\ FSB_B B mod 4096 = 0.
Proof.
  intros [S g] m0 H. pose proof H as (HA & _).
  destruct (sm_pre S m0 0 (rtA_sp0 S - STACK_WIN) HA ltac:(left; reflexivity) (Z.le_refl _)) as
    (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FSOK & _).
  pose proof (fsb_grant S m0 HA) as (_ & _ & G2 & _). unfold l_ACEIL in G2.
  pose proof (rtb_sp0_range (S, g) m0 H) as (_ & R2). pose proof (rtb_sp0_win (S, g) m0 H) as R3.
  cbn [rt_sp0 RTB] in R2, R3. unfold FSB_B, sp0_B in *. cbn [fst] in *.
  unfold FSB_ok2, kFakeStackSize, kHighShadowEnd, USTACK_TOP in *. destruct FSOK as (F1 & F2 & F3 & F4).
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia| exact F4].
Qed.

Lemma shad5_box : forall (B : rts RTB) m f, ART RTB B m -> slot5_B B f -> shad 0 <= shad f /\ shad (f + 2048) <= shad UTOP.
Proof.
  intros B m0 f H SL. destruct (ART_slot_place_RTB B m0 f H SL) as (_ & SP & _).
  pose proof (rtb_sp0_range B m0 H) as (_ & S2). pose proof (geoB B m0 H) as (_ & G0 & _).
  destruct SL as (p & Hp & ->). rewrite fa5 in *.
  unfold STACK_WIN, USTACK_TOP, UTOP in *. unfold shad.
  split; apply Z.add_le_mono_r; apply Z.div_le_mono; lia.
Qed.

(** ** af_frames_disj, af_fshadow_apart *)

Lemma rtb_frames_disj : forall (B : rts RTB) m f1 k1 f2 k2 l1 l2, ART RTB B m ->
  rt_frames RTB B = l1 ++ (f1, k1) :: l2 -> In (f2, k2) (l1 ++ l2) -> f1 + fs_size k1 <= f2 \/ f2 + fs_size k2 <= f1.
Proof.
  intros B m0 f1 k1 f2 k2 l1 l2 H E Hin.
  assert (ND : List.NoDup (frames_B B)).
  { unfold frames_B. apply Injective_map_NoDup; [| apply busy_from_nodup].
    intros x y Exy. cbv beta in Exy. injection Exy as Exy. rewrite !fa5 in Exy. lia. }
  change (frames_B B = l1 ++ (f1, k1) :: l2) in E.
  assert (H1 : In (f1, k1) (frames_B B)) by (rewrite E; apply in_or_app; right; left; reflexivity).
  assert (H2 : In (f2, k2) (frames_B B)).
  { rewrite E. apply in_or_app. apply in_app_or in Hin. destruct Hin as [X|X]; [left; exact X| right; right; exact X]. }
  rewrite E in ND. apply NoDup_remove_2 in ND.
  destruct (frames_B_in B m0 f1 k1 H H1) as (-> & p1 & _ & _ & ->).
  destruct (frames_B_in B m0 f2 k2 H H2) as (-> & p2 & _ & _ & ->).
  destruct (Nat.eq_dec p1 p2) as [<-|NE]; [exfalso; exact (ND Hin)|].
  rewrite fs5, !fa5. lia.
Qed.

Lemma rtb_fshadow_apart : forall (B : rts RTB) m f k, ART RTB B m -> In (f, k) (rt_frames RTB B) ->
    (forall p n, In (p, n) (rt_live RTB B) -> p + n <= shad f \/ shad (f + fs_size k) <= p)
    /\ (forall f' k', In (f', k') (rt_frames RTB B) -> f' + fs_size k' <= shad f \/ shad (f + fs_size k) <= f').
Proof.
  intros B m0 f k H Hin. destruct (frames_B_slot B m0 f k H Hin) as (-> & SL).
  destruct (shad5_box B m0 f H SL) as (X0 & X1). rewrite fs5. split.
  - intros p n Hpn. destruct (live_place_B B m0 p n H Hpn) as (_ & _ & [L|L]); [left| right]; lia.
  - intros f' k' Hf'. destruct (frames_B_slot B m0 f' k' H Hf') as (-> & SL').
    destruct (ART_slot_place_RTB B m0 f' H SL') as ([L|L] & _); rewrite fs5; [left| right]; lia.
Qed.

(** ** footprints *)

Definition W5t (B : rtsB) : list ivl := map frame_iv (frames_B B) ++ map fshad_iv (frames_B B).
Definition W5box (B : rtsB) : list ivl :=
  [(FSB_B B + 35840, FSB_B B + 36352); (FSB_B B + 0x509000, FSB_B B + 0x609000);
   (SHB + FSB_B B / 8 + 0xa1200, SHB + FSB_B B / 8 + 0xc1200)].

Lemma outside_map_intro : forall {X} (f : X -> ivl) l x, (forall e, In e l -> ~ (fst (f e) <= x < snd (f e))) ->
  outside (map f l) x.
Proof.
  intros X f l x H. induction l as [|e l IH]; cbn [map outside]; [exact I|].
  destruct (f e) as [lo hi] eqn:E. split.
  - intro Hx. apply (H e (or_introl eq_refl)). rewrite E. exact Hx.
  - apply IH. intros e' He'. apply H. right. exact He'.
Qed.

Lemma sub_t_box : forall B m, ART_B B m -> sub_fp (W5t B) (W5box B).
Proof.
  intros B m0 H x Hx. pose proof (geoB B m0 H) as (_ & _ & _ & _ & _ & M4).
  unfold W5box in Hx. cbn [outside] in Hx. destruct Hx as (_ & O2 & O3 & _).
  unfold W5t. apply outside_app; apply outside_map_intro; intros [f k] Hin Hf;
    destruct (frames_B_in B m0 f k H Hin) as (-> & p & _ & Hp & ->); cbn [frame_iv fshad_iv fst snd] in Hf;
    rewrite fs5 in Hf.
  - rewrite fa5 in Hf. apply O2. lia.
  - replace (frame_addr (FSB_B B) 5 (Z.of_nat p) + 2048) with (frame_addr (FSB_B B) 5 (Z.of_nat p) + 8 * 256) in Hf
      by lia.
    rewrite shad_add8, sh5 in Hf by lia. apply O3. lia.
Qed.

Lemma sub_box_F : forall S g m, ART_B (S, g) m ->
  sub_fp (W5box (S, g)) ([(l_FSB (lay S), l_FSB (lay S) + 0xb09000)] ++ [(shad (l_FSB (lay S)), shad (l_FSB (lay S) + 0xb09000))]).
Proof.
  intros S g m0 H x Hx. rewrite shad_fsb_end in Hx. unfold shad in Hx. cbn [app outside] in Hx.
  destruct Hx as (O1 & O2 & _).
  unfold W5box, FSB_B. cbn [fst outside].
  split; [lia|]. split; [lia|]. split; [lia| exact I].
Qed.

Lemma fs_cls_avoid_app : forall W1 W2 FSB c f, fs_cls_avoid W1 FSB c f -> fs_cls_avoid W2 FSB c f ->
  fs_cls_avoid (W1 ++ W2) FSB c f.
Proof.
  intros W1 W2 FSB c f (A1 & B1 & C1) (A2 & B2 & C2).
  split; [apply dsj_app; assumption|]. split; [apply dsj_app; assumption|].
  intros p Hp Hz. destruct (C1 p Hp Hz) as (D1 & E1). destruct (C2 p Hp Hz) as (D2 & E2).
  split; apply dsj_app; assumption.
Qed.

Lemma fs_avoid_app : forall W1 W2 S, fs_avoid W1 S -> fs_avoid W2 S -> fs_avoid (W1 ++ W2) S.
Proof.
  intros W1 W2 S X1 X2. unfold fs_avoid in *. cbv zeta in *.
  destruct X1 as (A1 & B1 & C1 & D1 & E1 & F1 & G1 & I1).
  destruct X2 as (A2 & B2 & C2 & D2 & E2 & F2 & G2 & I2).
  split; [apply dsj_app; assumption|]. split; [apply fs_cls_avoid_app; assumption|].
  split; [apply fs_cls_avoid_app; assumption|]. split; [apply fs_cls_avoid_app; assumption|].
  split; [apply dsjl_app; assumption|]. split; [apply dsj_app; assumption|]. split; [apply dsj_app; assumption|].
  rewrite Forall_forall in I1, I2 |- *. intros e He. apply dsj_app; [apply I1| apply I2]; exact He.
Qed.

(** the class-5 box misses every fs cell of classes 0-2 (B_fsfree_run's fs_avoid, for the box) *)
Lemma fs_avoid_box : forall S g m, ART_B (S, g) m -> fs_avoid (W5box (S, g)) S.
Proof.
  intros S g m0 H. pose proof H as (HA & FRS & _).
  destruct (sm_pre S m0 0 (rtA_sp0 S - STACK_WIN) HA ltac:(left; reflexivity) (Z.le_refl _)) as
    (_ & _ & _ & (OK0 & _) & _ & _ & _ & _ & _ & _ & _ & _ & FSOK & HLO & FSL & _).
  destruct (sm_pre S m0 2 (rtA_sp0 S - STACK_WIN) HA ltac:(right; left; reflexivity) (Z.le_refl _))
    as (_ & _ & _ & (OK2 & _) & _).
  destruct (sm_pre S m0 1 (rtA_sp0 S - STACK_WIN) HA ltac:(right; right; reflexivity) (Z.le_refl _))
    as (_ & _ & _ & (OK1 & _) & _).
  change (Z.of_nat (length (fss_flags (fs0 S))) = 16384) in OK0.
  change (Z.of_nat (length (fss_flags (fs2 S))) = 4096) in OK2.
  change (Z.of_nat (length (fss_flags (fs4 S))) = 8192) in OK1.
  pose proof FSOK as (FS1 & FS0 & FS2 & FS3). unfold kHighShadowEnd, kFakeStackSize in *.
  pose proof (ART_wf S m0 HA) as WFS. pose proof WFS as (LO & _).
  assert (GT : grant_ok (lay S) (l_T (lay S)) 4096) by (unfold layout_ok in LO; tauto).
  assert (GD : grant_ok (lay S) (l_DTV (lay S)) 4096) by (unfold layout_ok in LO; tauto).
  assert (ATF : apart (l_T (lay S)) 4096 (l_FSB (lay S)) 0xb09000) by (unfold layout_ok in LO; tauto).
  assert (ADF : apart (l_DTV (lay S)) 4096 (l_FSB (lay S)) 0xb09000).
  { pose proof (geo_apart S m0 HA 4 5 _ _ ltac:(lia) eq_refl eq_refl) as X. exact X. }
  unfold grant_ok, apart, l_ACEIL, STACK_WIN, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SEGTOP_A in GT, GD, ATF, ADF.
  assert (EF8 : l_FSB (lay S) = 8 * (l_FSB (lay S) / 8)) by (clear - FS3; Z.div_mod_to_equations; lia).
  set (F8 := l_FSB (lay S) / 8) in *.
  assert (EQ8 : l_FSB (lay S) / 8 = F8) by reflexivity.
  clearbody F8.
  unfold W5box, FSB_B. cbn [fst]. rewrite EQ8. unfold SHB in *. change (2 ^ 47) with 140737488355328 in FS2.
  unfold fs_avoid, fs_cls_avoid. cbv zeta. rewrite FRS. unfold fl_base.
  change (flags_off 0) with 0. change (flags_off 2) with 24576. change (flags_off 1) with 16384.
  rewrite OK0, OK1, OK2.
  split; [w5d|].
  split.
  { split; [w5d|]. split; [w5d|].
    intros q Hq _. change (NF 0) with 16384 in Hq.
    destruct (frame_cls_eq (l_FSB (lay S)) q) as (E0 & _ & _).
    destruct (shad_cls_eq (l_FSB (lay S)) q FS3 ltac:(lia)) as (S0 & _ & _).
    rewrite S0, E0, fsz_0, EQ8. unfold SHB. change (64 / 8) with 8. split; w5d. }
  split.
  { split; [w5d|]. split; [w5d|].
    intros q Hq _. change (NF 2) with 4096 in Hq.
    destruct (frame_cls_eq (l_FSB (lay S)) q) as (_ & E2 & _).
    destruct (shad_cls_eq (l_FSB (lay S)) q FS3 ltac:(lia)) as (_ & S2 & _).
    rewrite S2, E2, fsz_2, EQ8. unfold SHB. change (256 / 8) with 32. split; w5d. }
  split.
  { split; [w5d|]. split; [w5d|].
    intros q Hq _. change (NF 1) with 8192 in Hq.
    destruct (frame_cls_eq (l_FSB (lay S)) q) as (_ & _ & E1).
    destruct (shad_cls_eq (l_FSB (lay S)) q FS3 ltac:(lia)) as (_ & _ & S1).
    rewrite S1, E1, fsz_4, EQ8. unfold SHB. change (128 / 8) with 16. split; w5d. }
  split.
  { unfold dsjl, fs_lits.
    unfold tpA, g_real_tls_get_addr, g_dtv_ptr, g_dtv1, g_got_common_flags, g_intercept_tls_get_addr,
      g_got_verbosity, g_current_verbosity, g_tls_index, g_got_dtls_off, g_tls_dtls.
    repeat (apply Forall_cons; [cbn [fst snd]; w5d|]). apply Forall_nil. }
  split; [w5d|]. split; [w5d|]. apply Forall_nil.
Qed.

(** the client set of the A world misses the fake-stack region and its shadow *)
Lemma fb_Wc_fsb : forall S g m sp a n, ART_B (S, g) m -> l_sp0 (lay S) - STACK_WIN <= sp ->
  l_FSB (lay S) <= a -> a + n <= l_FSB (lay S) + 0xb09000 -> disjoint_from (W_client S sp) a n.
Proof.
  intros S g m0 sp a n H Hsp H1 H2. pose proof H as (HA & FRS & _).
  pose proof (geoB (S, g) m0 H) as (_ & G0 & G2 & _). unfold FSB_B, sp0_B in G0, G2. cbn [fst] in G0, G2.
  unfold W_client. rewrite FRS. cbn [map]. rewrite !app_nil_r.
  apply dsj_app; [cbn [disjoint_from]; split; [left; lia| exact I]|].
  apply dsj_app; [apply dsj_CS_out; right; unfold SEGTOP_A; lia|].
  apply dsj_map. rewrite Forall_forall. intros [p q] Hpq.
  destruct (live_in_grant S m0 p q HA Hpq) as (b & gn & _ & A & B1 & B2 & _). unfold apart in A.
  cbn [live_iv fst snd]. lia.
Qed.

Lemma fb_Wc_fshad : forall S g m sp a n, ART_B (S, g) m -> l_sp0 (lay S) - STACK_WIN <= sp ->
  SHB + l_FSB (lay S) / 8 <= a -> a + n <= SHB + l_FSB (lay S) / 8 + (symaddr
    (Symbols.AsanUbsan.s__ZN11__sanitizerL9useCountsE + 0x51c0)) -> disjoint_from (W_client S sp) a n.
Proof.
  intros S g m0 sp a n H Hsp H1 H2. pose proof H as (HA & FRS & _).
  pose proof (geoB (S, g) m0 H) as (_ & G0 & G2 & G3 & G4 & G5). unfold FSB_B, sp0_B in *. cbn [fst] in *.
  assert (EF8 : l_FSB (lay S) = 8 * (l_FSB (lay S) / 8)) by (clear - G5; Z.div_mod_to_equations; lia).
  set (F8 := l_FSB (lay S) / 8) in *. clearbody F8.
  unfold SHB in *. unfold STACK_WIN in *.
  unfold W_client. rewrite FRS. cbn [map]. rewrite !app_nil_r.
  apply dsj_app; [cbn [disjoint_from]; split; [left; lia| exact I]|].
  apply dsj_app; [apply dsj_CS_out; right; unfold SEGTOP_A; lia|].
  apply dsj_map. rewrite Forall_forall. intros [p q] Hpq.
  destruct (live_place_B (S, g) m0 p q H Hpq) as (_ & _ & L3). unfold shad, UTOP, SHB in L3.
  change (0 / 8) with 0 in L3. change (0x800000000000 / 8) with 17592186044416 in L3.
  cbn [live_iv fst snd]. lia.
Qed.

(** the tight class-5 set, through the busy slots *)
Lemma dsj_W5t : forall B m a n, ART_B B m ->
  (forall p, In p (busy_from (fss_flags (snd B)) 0) ->
     (a + n <= frame_addr (FSB_B B) 5 (Z.of_nat p) \/ frame_addr (FSB_B B) 5 (Z.of_nat p) + 2040 <= a)
     /\ (a + n <= shad (frame_addr (FSB_B B) 5 (Z.of_nat p)) \/ shad (frame_addr (FSB_B B) 5 (Z.of_nat p)) + 256 <= a)) ->
  disjoint_from (W5t B) a n.
Proof.
  intros B m0 a n H X. unfold W5t. apply dsj_app; apply dsj_map; rewrite Forall_forall; intros e He;
    unfold frames_B in He; apply in_map_iff in He; destruct He as (p & <- & Hp); destruct (X p Hp) as (X1 & X2);
    cbn [frame_iv fshad_iv fst snd]; rewrite fs5.
  - lia.
  - replace (frame_addr (FSB_B B) 5 (Z.of_nat p) + 2048) with (frame_addr (FSB_B B) 5 (Z.of_nat p) + 8 * 256) by lia.
    rewrite shad_add8. exact X2.
Qed.

Lemma W5t_app : forall S g m a n, ART_B (S, g) m -> l_FSB (lay S) <= a -> a + n <= l_FSB (lay S) + 0xb09000 ->
  (forall p, In p (busy_from (fss_flags g) 0) ->
     a + n <= frame_addr (l_FSB (lay S)) 5 (Z.of_nat p) \/ frame_addr (l_FSB (lay S)) 5 (Z.of_nat p) + 2040 <= a) ->
  disjoint_from (W5t (S, g)) a n.
Proof.
  intros S g m0 a n H H1 H2 X. apply (dsj_W5t (S, g) m0 a n H). intros p Hp. split; [exact (X p Hp)|].
  pose proof (busy_lt512 (S, g) m0 p H Hp) as P5.
  pose proof (geoB (S, g) m0 H) as (GL & G0 & G2 & G3 & G4 & G5). unfold FSB_B, sp0_B in *. cbn [fst snd] in *.
  rewrite sh5 by lia. unfold SHB, STACK_WIN in *.
  assert (EF8 : l_FSB (lay S) = 8 * (l_FSB (lay S) / 8)) by (clear - G5; Z.div_mod_to_equations; lia).
  set (F8 := l_FSB (lay S) / 8) in *. clearbody F8. lia.
Qed.

Lemma W5t_shad : forall S g m a n, ART_B (S, g) m -> SHB + l_FSB (lay S) / 8 <= a ->
  a + n <= SHB + l_FSB (lay S) / 8 + (symaddr (Symbols.AsanUbsan.s__ZN11__sanitizerL9useCountsE + 0x51c0)) ->
  (forall p, In p (busy_from (fss_flags g) 0) ->
     a + n <= SHB + l_FSB (lay S) / 8 + 0xa1200 + Z.of_nat p * 256
     \/ SHB + l_FSB (lay S) / 8 + 0xa1200 + Z.of_nat p * 256 + 256 <= a) ->
  disjoint_from (W5t (S, g)) a n.
Proof.
  intros S g m0 a n H H1 H2 X. apply (dsj_W5t (S, g) m0 a n H). intros p Hp.
  pose proof (busy_lt512 (S, g) m0 p H Hp) as P5.
  pose proof (geoB (S, g) m0 H) as (GL & G0 & G2 & G3 & G4 & G5). unfold FSB_B, sp0_B in *. cbn [fst snd] in *.
  rewrite sh5 by lia. split; [| exact (X p Hp)]. rewrite fa5. unfold SHB, STACK_WIN in *.
  assert (EF8 : l_FSB (lay S) = 8 * (l_FSB (lay S) / 8)) by (clear - G5; Z.div_mod_to_equations; lia).
  set (F8 := l_FSB (lay S) / 8) in *. clearbody F8. lia.
Qed.

(** the client write *)
Lemma fb_munch : forall S g m m' sp, ART_B (S, g) m ->
  (forall a : word, ~ aclient (live S) (frames_B (S, g)) sp (bv_unsigned a) -> m' a = m a) ->
  munch (W_client S sp ++ W5t (S, g)) m m'.
Proof.
  intros S g m0 m1 sp H Hm x Hx. apply Hm. pose proof H as (_ & FRS & _).
  destruct (outside_app_inv _ _ _ Hx) as (O1 & O2). unfold W5t in O2.
  destruct (outside_app_inv _ _ _ O2) as (O3 & O4).
  intros [A|[A|[A|[A|A]]]].
  - apply (W_client_cover S sp (bv_unsigned x)); [left; exact A| exact O1].
  - apply (W_client_cover S sp (bv_unsigned x)); [right; left; exact A| exact O1].
  - apply (W_client_cover S sp (bv_unsigned x)); [right; right; left; exact A| exact O1].
  - destruct A as (f & k & Hin & Hx'). exact (outside_map_in frame_iv _ (f, k) _ Hin Hx' O3).
  - destruct A as (f & k & Hin & Hx'). exact (outside_map_in fshad_iv _ (f, k) _ Hin Hx' O4).
Qed.

Theorem rtb_frame : forall (B : rts RTB) (m m' : mem) (sp : Z), ART RTB B m -> rt_sp0 RTB B - STACK_WIN <= sp ->
  (forall a : word, ~ aclient (rt_live RTB B) (rt_frames RTB B) sp (bv_unsigned a) -> m' a = m a) ->
  wmono asegs m m' -> ART RTB B m'.
Proof.
  intros [S g] m m' sp H Hsp Hm WM.
  change (ART_B (S, g) m) in H. change (l_sp0 (lay S) - STACK_WIN <= sp) in Hsp.
  change (forall a : word, ~ aclient (live S) (frames_B (S, g)) sp (bv_unsigned a) -> m' a = m a) in Hm.
  change (ART_B (S, g) m').
  pose proof H as (HA & FRS & HI & FL & FF0 & OK & HH & BR).
  pose proof (fb_munch S g m m' sp H Hm) as MU.
  pose proof (sub_t_box (S, g) m H) as SB1. pose proof (sub_box_F S g m H) as SB2.
  assert (MB : munch (W_client S sp ++ W5box (S, g)) m m').
  { refine (munch_weaken _ _ m m' _ MU). intros x Hx. destruct (outside_app_inv _ _ _ Hx) as (O1 & O2).
    apply outside_app; [exact O1| exact (SB1 x O2)]. }
  assert (MF : munch (W_client S sp ++ ([(l_FSB (lay S), l_FSB (lay S) + 0xb09000)]
                                        ++ [(shad (l_FSB (lay S)), shad (l_FSB (lay S) + 0xb09000))])) m m').
  { refine (munch_weaken _ _ m m' _ MB). intros x Hx. destruct (outside_app_inv _ _ _ Hx) as (O1 & O2).
    apply outside_app; [exact O1| exact (SB2 x O2)]. }
  pose proof (art_avoid_client S m sp HA Hsp) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10).
  assert (HA' : ART_A S m').
  { assert (BF : ART_but_fs S m').
    { apply (ART_transport_but_fs _ S m m' HA MF WM). apply art_avoid_but_fs_app.
      - exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj A7 (conj A9 A10)))))))).
      - exact (art_avoid_but_fs_app _ _ S (fsb_avoid S m HA) (fshad_avoid S m HA)). }
    assert (FS' : fs_rep S m').
    { apply (fs_rep_transport _ S m m' (ART_fs S m HA) MB WM). apply fs_avoid_app; [exact A8|].
      exact (fs_avoid_box S g m H). }
    exact (ART_of_but_fs S m' (ART_wf S m HA) BF FS'). }
  pose proof (geoB (S, g) m H) as (GL & G0 & G2 & G3 & G4 & G5).
  unfold FSB_B, sp0_B in GL, G0, G2, G3, G4, G5. cbn [fst] in GL, G0, G2, G3, G4, G5.
  pose proof OK as (OKL & OK01). change (NF 5) with 512 in OKL.
  unfold fs_hintv, fs_flags, fs5_busy_rep, FSB_B in HI, FL, FF0, BR. cbn [fst snd] in HI, FL, FF0, BR.
  unfold ART_B, FSB_B, fs5_busy_rep. cbn [fst snd].
  split; [exact HA'|]. split; [exact FRS|].
  split.
  { unfold fs_hintv. apply (rw_cells_transport asegs _ m m' _ _ HI MU WM). csz. apply dsj_app.
    - apply (fb_Wc_fsb S g m sp); [exact H| exact Hsp| lia| lia].
    - apply (W5t_app S g m); [exact H| lia| lia|]. intros p Hp. rewrite fa5. left. lia. }
  split.
  { unfold fs_flags. apply (u8arr_transport asegs _ m m' _ _ FL MU WM). rewrite length_map, OKL.
    unfold fl_base, flags_off. change (32768 - 2 ^ (15 - 5)) with 31744. apply dsj_app.
    - apply (fb_Wc_fsb S g m sp); [exact H| exact Hsp| lia| lia].
    - apply (W5t_app S g m); [exact H| lia| lia|]. intros p Hp. rewrite fa5. left. lia. }
  split.
  { intros q Hq Hq0. destruct (FF0 q Hq Hq0) as [[j1 J1] [j2 J2]]. change (NF 5) with 512 in Hq.
    assert (NQ : forall p, In p (busy_from (fss_flags g) 0) -> q <> Z.of_nat p).
    { intros p Hp E. apply (busy_from_nth0 _ _ Hp). rewrite E, Nat2Z.id in Hq0. exact Hq0. }
    split; [exists j1 | exists j2]; (eapply rw_cells_transport; [eassumption | exact MU | exact WM |]); csz;
      apply dsj_app.
    - apply (fb_Wc_fsb S g m sp); [exact H| exact Hsp| rewrite fa5; lia| rewrite fa5; lia].
    - apply (W5t_app S g m); [exact H| rewrite fa5; lia| rewrite fa5; lia|].
      intros p Hp. pose proof (NQ p Hp). rewrite !fa5. lia.
    - rewrite sh5 by lia. apply (fb_Wc_fshad S g m sp); [exact H| exact Hsp| lia| lia].
    - rewrite sh5 by lia. apply (W5t_shad S g m); [exact H| lia| lia|].
      intros p Hp. pose proof (NQ p Hp). lia. }
  split; [exact OK|]. split; [exact HH|].
  rewrite Forall_forall in BR |- *. intros p Hp. destruct (BR p Hp) as (W1 & W2 & W3).
  pose proof (busy_lt512 (S, g) m p H Hp) as P5.
  split; [exact (wr_at_wmono m m' _ _ W1 WM)|]. split; [exact (wr_at_wmono m m' _ _ W2 WM)|].
  apply (rw_cells_transport asegs _ m m' _ _ W3 MU WM). csz. apply dsj_app.
  - apply (fb_Wc_fsb S g m sp); [exact H| exact Hsp| rewrite fa5; lia| rewrite fa5; lia].
  - apply (W5t_app S g m); [exact H| rewrite fa5; lia| rewrite fa5; lia|].
    intros p' Hp'. rewrite !fa5. lia.
Qed.
