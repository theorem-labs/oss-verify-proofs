(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                                     the B twin of                (md5         ), merged 3-way over the B text                (md5         ) with base                (md5         ), by the               rename. *)
(* w5bb-carry (          , the RTC carry, W5AB half): W5BB/RTC_art.v, RT-both, from W5AB/RTC_art.v md5                                  by                     (counted rules; comments below may name RT-ASan addresses) *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(** * W5AB.RTC_art —                   (           art_facts at RTC).  NEW.
    art_facts RTC, field by field, in the style of g-residue's RTB_facts / RTB_frame / RTB_art:
    - the A-world fields read only fst B and reduce to RT_artfacts.rta_art_facts through ART_C's first conjunct;
    - the frame fields range over frames_C B = frames (fst B) ++ frames_B B: the A part from rta_art_facts at fst B,
      the class-5 part re-proved from ART_C's class-5 conjuncts (RTB's lemmas assume the A-frames empty, so they are
      restated here at ART_A + the class-5 part), and the cross cases by the fake stack's class layout.
    Part 1 (this cut): the A-world fields, the class-5 basics at ART_C, the placement of a class-5 slot. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.SysStep ubsan_halts.Lib.Frame
  ubsan_halts.Lib.Exec Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_release.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_artfacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_facts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTC_rec.
(* part 2 (unit-d): the separation kit, RTB's frame / release machinery, and unit-d's class-5 kit *)
From Stdlib Require Import FinFun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_thread.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_ok.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_tlsgetaddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_facts0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_facts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_trans.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_stackmalloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_art.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTC_smV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation asegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** ** 1. The A-world fields *)
Lemma rtc_client_consts : forall (B : rts RTC) m, ART RTC B m -> client_consts m.
Proof. intros B m H. exact (af_client_consts RTA rta_art_facts (fst B) m (proj1 H)). Qed.

Lemma rtc_with_fds : forall (B : rts RTC) mo fds, ARTM RTC B mo -> ARTM RTC B (with_fds fds mo).
Proof. intros B mo fds H. exact (af_with_fds RTA rta_art_facts (fst B) mo fds H). Qed.

Lemma rtc_mat_stable : forall (B : rts RTC), mat_stable (ARTM RTC B).
Proof. intros B. exact (af_mat_stable RTA rta_art_facts (fst B)). Qed.

Lemma rtc_acc_live : forall (B : rts RTC) m p n, ART RTC B m -> In (p, n) (rt_live RTC B) ->
  wr_at asegs m p n /\ acc asegs m p n.
Proof. intros B m p n H Hin. exact (af_acc_live RTA rta_art_facts (fst B) m p n (proj1 H) Hin). Qed.

Lemma rtc_live_slack : forall (B : rts RTC) m p n, ART RTC B m -> In (p, n) (rt_live RTC B) ->
  exists slack, bytes_at asegs m (p + n) slack /\ (- (p + n)) mod 8 <= Z.of_nat (length slack)
    /\ p + n + Z.of_nat (length slack) <= rt_sp0 RTC B - STACK_WIN.
Proof. intros B m p n H Hin. exact (af_live_slack RTA rta_art_facts (fst B) m p n (proj1 H) Hin). Qed.

Lemma rtc_acc_stack : forall (B : rts RTC) m a n, ART RTC B m -> rt_sp0 RTC B - STACK_WIN <= a ->
  a + n <= rt_ceil RTC B -> acc asegs m a n.
Proof. intros B m a n H H1 H2. exact (af_acc_stack RTA rta_art_facts (fst B) m a n (proj1 H) H1 H2). Qed.

Lemma rtc_acc_static : forall (B : rts RTC) m a n, ART RTC B m -> 0 <= a ->
  (forall i, 0 <= i < n -> client_static (a + i) /\ ~ (0xc5af0 <= a + i < 0xc6ab0)) -> acc asegs m a n.
Proof. intros B m a n H H0 H1. exact (af_acc_static RTA rta_art_facts (fst B) m a n (proj1 H) H0 H1). Qed.

Lemma rtc_live_range : forall (B : rts RTC) m p n, ART RTC B m -> In (p, n) (rt_live RTC B) ->
  0 < p /\ p + n <= rt_sp0 RTC B - STACK_WIN /\ (p + n <= 0x10000 \/ SEGTOP_A <= p).
Proof. intros B m p n H Hin. exact (af_live_range RTA rta_art_facts (fst B) m p n (proj1 H) Hin). Qed.

Lemma rtc_live_disj : forall (B : rts RTC) m p1 n1 p2 n2 l1 l2, ART RTC B m ->
  rt_live RTC B = l1 ++ (p1, n1) :: l2 -> In (p2, n2) (l1 ++ l2) -> p1 + n1 <= p2 \/ p2 + n2 <= p1.
Proof.
  intros B m p1 n1 p2 n2 l1 l2 H E Hin. exact (af_live_disj RTA rta_art_facts (fst B) m p1 n1 p2 n2 l1 l2 (proj1 H) E Hin).
Qed.

Lemma rtc_sp0_range : forall (B : rts RTC) m, ART RTC B m -> SEGTOP_A + STACK_WIN <= rt_sp0 RTC B <= USTACK_TOP.
Proof. intros B m H. exact (af_sp0_range RTA rta_art_facts (fst B) m (proj1 H)). Qed.

Lemma rtc_sp0_win : forall (B : rts RTC) m, ART RTC B m -> 0x7fff80000000 <= rt_sp0 RTC B.
Proof. intros B m H. exact (af_sp0_win RTA rta_art_facts (fst B) m (proj1 H)). Qed.

Lemma rtc_got_lib : forall (B : rts RTC) m, ART RTC B m ->
  (* 1.4 (                   , RT_iface full af_got_lib): only z_errmsg is still a GOT load, at        ;
     B twin (                 ,        's B RT_rep):         = [       ] *)
  ro_cells asegs m 0xc1ea8 [C8 (Z_to_bv 64 0xc0f60)]
  /\ ro_cells asegs m 0xc1ec0 [C8 (Z_to_bv 64 0x5fd1d8)].
Proof. intros B m H. exact (af_got_lib RTA rta_art_facts (fst B) m (proj1 H)). Qed.

Lemma rtc_acc_lits : forall (B : rts RTC) m, ART RTC B m -> Forall (fun r => acc asegs m (fst r) (snd r)) ACC_LITS.
Proof. intros B m H. exact (af_acc_lits RTA rta_art_facts (fst B) m (proj1 H)). Qed.

Lemma rtc_vsh_bytes : forall (B : rts RTC) m, ART RTC B m -> bytes_at asegs m (shad (rt_ceil RTC B)) (rt_vsh RTC B).
Proof. intros B m H. exact (af_vsh_bytes RTA rta_art_facts (fst B) m (proj1 H)). Qed.

(** ** 2. The class-5 basics at ART_C *)
Lemma frames_B_in_C : forall B m f k, ART_C B m -> In (f, k) (frames_B B) ->
  k = 5%nat /\ exists p, In p (busy_from (fss_flags (snd B)) 0) /\ (p < 512)%nat
                      /\ f = frame_addr (FSB_B B) 5 (Z.of_nat p).
Proof.
  intros B m f k H Hin. unfold frames_B in Hin. apply in_map_iff in Hin. destruct Hin as (p & E & Hp).
  injection E as <- <-. split; [reflexivity|]. exists p. split; [exact Hp|]. split; [| reflexivity].
  pose proof H as (_ & _ & _ & _ & (FL & _) & _). unfold NF in FL.
  pose proof (busy_from_lt _ _ _ Hp) as X. change (2 ^ (14 - 5)) with 512 in FL. lia.
Qed.

Lemma frames_B_slot_C : forall B m f k, ART_C B m -> In (f, k) (frames_B B) -> k = 5%nat /\ slot5_B B f.
Proof.
  intros B m f k H Hin. destruct (frames_B_in_C B m f k H Hin) as (-> & p & _ & Hp & ->). split; [reflexivity|].
  exists (Z.of_nat p). split; [lia| reflexivity].
Qed.

Lemma frames_C_in : forall B f k, In (f, k) (frames_C B) -> In (f, k) (frames (fst B)) \/ In (f, k) (frames_B B).
Proof. intros B f k H. unfold frames_C in H. apply in_app_or in H. exact H. Qed.

(** the placement of a class-5 slot, from the A part alone (RTB_rec.ART_slot_place_RTB's proof, at ART_A) *)
Lemma slot_place_A : forall (B : rtsB) (m : mem) f, ART_A (fst B) m -> slot5_B B f ->
  (f + 2048 <= shad 0 \/ shad UTOP <= f) /\ f + 2048 <= sp0_B B - STACK_WIN
  /\ (shad f + 256 <= f \/ f + 2048 <= shad f).
Proof.
  intros [S g] m f HA (p & Hp & ->). unfold sp0_B, FSB_B. cbn [fst].
  pose proof (fsb_grant S m HA) as G.
  unfold grant_ok, l_ACEIL, STACK_WIN, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SEGTOP_A in G.
  unfold STACK_WIN, frame_addr, fsz. change (64 * 2 ^ 5) with 2048. change (5 * 2 ^ 20) with 5242880.
  unfold shad, SHB, UTOP. change (0 / 8) with 0. change (0x800000000000 / 8) with 17592186044416.
  destruct G as (G0 & G1 & G2 & G3 & G4).
  split; [| split; [lia|]].
  - destruct G3 as [G3|G3]; [left; lia| right; lia].
  - destruct G3 as [G3|G3].
    + right. Z.div_mod_to_equations. lia.
    + left. Z.div_mod_to_equations. lia.
Qed.

(** ** 3. Part 2 (unit-d           ,          ): the frame fields, af_frame, af_frame_release and the record.
    Every RTC frame is a fake-stack slot frame_addr FSB c p with c in {0, 2, 1} (the A part, fs_wf) or c = 5 (the
    class-5 part); class c's slots fill [FSB + 0x9000 + c * 2^20, + 2^20) and their shadow
    [SHB + FSB/8 + 0x1200 + c * 2^17, + 2^17), so distinct slots are apart, and FSB_ok2's low / high split keeps every
    slot off every shadow.  af_frame is RTB_frame.rtb_frame with W_client now holding the A frames (Wc_cls5: it still
    misses every class-5 cell); af_frame_release pops either an A frame (RT_release.rta_frame_release_lay, the flag
    byte below FSB + 0x8000, off every class-5 cell) or, with no A frame, a class-5 frame (RTC is RTB there). *)

Local Ltac w5d := cbn [disjoint_from]; repeat split; lia.
Local Ltac csz := repeat match goal with
  | |- context [Z.of_nat (cells_size ?cs)] =>
      let v := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with v
  end.
Local Ltac cconst :=
  try change (Z.of_nat 0) with 0 in *; try change (Z.of_nat 1) with 1 in *;
  try change (Z.of_nat 2) with 2 in *; try change (Z.of_nat 5) with 5 in *;
  try change (NF 0) with 16384 in *; try change (NF 1) with 8192 in *;
  try change (NF 2) with 4096 in *; try change (NF 5) with 512 in *;
  try change (fsz 0) with 64 in *; try change (fsz 1) with 128 in *;
  try change (fsz 2) with 256 in *; try change (fsz 5) with 2048 in *;
  try change (64 / 8) with 8 in *; try change (128 / 8) with 16 in *;
  try change (256 / 8) with 32 in *; try change (2048 / 8) with 256 in *;
  try change (2 ^ 17) with 131072 in *.

(** *** geometry *)
Lemma fs_size_fsz : forall k, fs_size k = fsz (Z.of_nat k).
Proof. intros k. unfold fs_size, fsz. rewrite Z.shiftl_mul_pow2 by lia. ring. Qed.

Lemma fs_size_ge8 : forall k, 8 <= fs_size k.
Proof.
  intros k. rewrite fs_size_fsz. unfold fsz. pose proof (Z.pow_pos_nonneg 2 (Z.of_nat k) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma slot_eq : forall FSB c p, frame_addr FSB c p = FSB + 36864 + c * 1048576 + p * fsz c.
Proof. intros FSB c p. unfold frame_addr. change (2 ^ 20) with 1048576. lia. Qed.

Lemma slot_geo : forall FSB c p, FSB mod 4096 = 0 -> (c = 0 \/ c = 2 \/ c = 1 \/ c = 5) -> 0 <= p < NF c ->
  FSB + 36864 + c * 1048576 <= frame_addr FSB c p /\ frame_addr FSB c p + fsz c <= FSB + 36864 + (c + 1) * 1048576
  /\ SHB + FSB / 8 + 4608 + c * 131072 <= shad (frame_addr FSB c p)
  /\ shad (frame_addr FSB c p + fsz c) <= SHB + FSB / 8 + 4608 + (c + 1) * 131072.
Proof.
  intros FSB c p HF Hc Hp.
  assert (Es : shad (frame_addr FSB c p + fsz c) = shad (frame_addr FSB c p) + fsz c / 8).
  { replace (frame_addr FSB c p + fsz c) with (frame_addr FSB c p + 8 * (fsz c / 8)).
    - apply shad_add8.
    - destruct Hc as [->|[->|[->| ->]]]; reflexivity. }
  rewrite Es. rewrite shad_frame by lia. rewrite slot_eq.
  destruct Hc as [->|[->|[->| ->]]]; cconst; lia.
Qed.

Lemma A_frame_slot : forall S m f k, ART_A S m -> In (f, k) (frames S) ->
  (k = 0 \/ k = 2 \/ k = 1)%nat /\ exists p, 0 <= p < NF (Z.of_nat k) /\ f = frame_addr (l_FSB (lay S)) (Z.of_nat k) p.
Proof.
  intros S m f k H Hin. unfold ART_A in H. destruct H as (Hwf & _).
  unfold rt_wf in Hwf. destruct Hwf as (_ & _ & _ & _ & _ & Hfs & _).
  unfold fs_wf in Hfs. destruct Hfs as (_ & _ & _ & Hall & _).
  rewrite Forall_forall in Hall. destruct (Hall (f, k) Hin) as (Hk & p & Hp & Ef & _).
  split; [exact Hk|]. exists p. split; [exact Hp| exact Ef].
Qed.

Lemma geoA : forall S m, ART_A S m ->
  FSB_ok2 (l_FSB (lay S)) /\ l_FSB (lay S) + 0xb09000 <= l_sp0 (lay S) - STACK_WIN
  /\ l_sp0 (lay S) <= USTACK_TOP /\ 0x7fff80000000 <= l_sp0 (lay S).
Proof.
  intros S m HA.
  destruct (sm_pre S m 0 (rtA_sp0 S - STACK_WIN) HA ltac:(left; reflexivity) (Z.le_refl _)) as
    (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FSOK & HLO & FSL & _).
  pose proof (af_sp0_range RTA rta_art_facts S m HA) as (_ & R2).
  pose proof (af_sp0_win RTA rta_art_facts S m HA) as R3.
  cbn [rt_sp0 RTA] in R2, R3. unfold rtA_sp0, kFakeStackSize in *.
  split; [exact FSOK|]. split; [lia|]. split; lia.
Qed.

Lemma Aframe_geo : forall S m f k, ART_A S m -> In (f, k) (frames S) ->
  l_FSB (lay S) + 36864 <= f /\ f + fs_size k <= l_FSB (lay S) + 36864 + 3 * 1048576
  /\ SHB + l_FSB (lay S) / 8 + 4608 <= shad f /\ shad (f + fs_size k) <= SHB + l_FSB (lay S) / 8 + 4608 + 3 * 131072.
Proof.
  intros S m f k HA Hin. destruct (A_frame_slot S m f k HA Hin) as (Hk & p & Hp & ->).
  pose proof (geoA S m HA) as ((_ & _ & _ & F4) & _).
  rewrite fs_size_fsz.
  assert (Hc : Z.of_nat k = 0 \/ Z.of_nat k = 2 \/ Z.of_nat k = 1 \/ Z.of_nat k = 5) by lia.
  pose proof (slot_geo (l_FSB (lay S)) (Z.of_nat k) p F4 Hc Hp) as (S1 & S2 & S3 & S4).
  assert (Hc2 : 0 <= Z.of_nat k <= 2) by lia.
  split; [lia|]. split; [lia|]. split; lia.
Qed.

Lemma live_place_A : forall S m p n, ART_A S m -> In (p, n) (live S) ->
  0x5ff000 <= p /\ p + n <= l_sp0 (lay S) - 0x800000 /\ (p + n <= shad 0 \/ shad UTOP <= p).
Proof.
  intros S m p n HA H.
  destruct (live_in_grant S m p n HA H) as (b & gn & G & _ & B1 & B2 & Bn).
  pose proof (rta_live_range S m p n HA H) as (_ & R2 & _).
  unfold grant_ok in G. unfold rtA_sp0, STACK_WIN in R2.
  unfold shad, SHB, UTOP, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SEGTOP_A in *.
  change (0 / 8) with 0. change (0x800000000000 / 8) with 17592186044416.
  destruct G as (G0 & _ & G2 & G3 & G4).
  split; [lia|]. split; [lia|]. lia.
Qed.

Lemma live_ff_apart_A : forall S g m p n f, ART_A S m -> In (p, n) (live S) -> slot5_B (S, g) f ->
  p + n <= f \/ f + 2048 <= p.
Proof.
  intros S g m p n f HA H (q & Hq & ->). unfold FSB_B. cbn [fst].
  destruct (live_in_grant S m p n HA H) as (b & gn & _ & A & B1 & B2 & _).
  unfold apart, frame_addr, fsz in *. change (64 * 2 ^ 5) with 2048. change (5 * 2 ^ 20) with 5242880. lia.
Qed.

(** *** every RTC frame is a slot *)
Definition cslot (FSB : Z) (fk : Z * nat) : Prop :=
  (snd fk = 0 \/ snd fk = 2 \/ snd fk = 1 \/ snd fk = 5)%nat /\
  exists p, 0 <= p < NF (Z.of_nat (snd fk)) /\ fst fk = frame_addr FSB (Z.of_nat (snd fk)) p.

Lemma frames_C_cslot : forall B m fk, ART_C B m -> In fk (frames_C B) -> cslot (FSB_B B) fk.
Proof.
  intros [S g] m [f k] H Hin. apply frames_C_in in Hin. destruct Hin as [Hin|Hin].
  - destruct (A_frame_slot S m f k (proj1 H) Hin) as (Hk & p & Hp & Ef).
    split; [cbn [snd]; destruct Hk as [E|[E|E]]; [left| right; left| right; right; left]; exact E|].
    exists p. split; [exact Hp| exact Ef].
  - destruct (frames_B_in_C (S, g) m f k H Hin) as (-> & p & _ & Hp & Ef).
    split; [cbn [snd]; right; right; right; reflexivity|]. exists (Z.of_nat p). cbn [snd fst].
    change (NF (Z.of_nat 5)) with 512. split; [lia | exact Ef].
Qed.

Lemma cslot_geo : forall FSB fk, FSB mod 4096 = 0 -> cslot FSB fk ->
  FSB + 0x9000 <= fst fk /\ fst fk + fs_size (snd fk) <= FSB + 0x609000
  /\ SHB + FSB / 8 + 0x1200 <= shad (fst fk) /\ shad (fst fk + fs_size (snd fk)) <= SHB + FSB / 8 + (symaddr
    (Symbols.AsanUbsan.Sec.s_got + 0xa70)).
Proof.
  intros FSB [f k] HF (Hk & p & Hp & Ef). cbn [fst snd] in *. subst f. rewrite fs_size_fsz.
  assert (Hc : Z.of_nat k = 0 \/ Z.of_nat k = 2 \/ Z.of_nat k = 1 \/ Z.of_nat k = 5) by lia.
  pose proof (slot_geo FSB (Z.of_nat k) p HF Hc Hp) as (S1 & S2 & S3 & S4).
  assert (Hc2 : 0 <= Z.of_nat k <= 5) by lia.
  split; [lia|]. split; [lia|]. split; lia.
Qed.

Lemma cslot_apart : forall FSB fk1 fk2, cslot FSB fk1 -> cslot FSB fk2 -> fk1 <> fk2 ->
  fst fk1 + fs_size (snd fk1) <= fst fk2 \/ fst fk2 + fs_size (snd fk2) <= fst fk1.
Proof.
  intros FSB [f1 k1] [f2 k2] (Hk1 & p1 & Hp1 & E1) (Hk2 & p2 & Hp2 & E2) NE. cbn [fst snd] in *. subst f1 f2.
  assert (NE' : k1 <> k2 \/ p1 <> p2).
  { destruct (Nat.eq_dec k1 k2) as [<-|Hk]; [right | left; exact Hk]. intros <-. apply NE. reflexivity. }
  rewrite !fs_size_fsz, !slot_eq.
  destruct Hk1 as [->|[->|[->| ->]]]; destruct Hk2 as [->|[->|[->| ->]]]; cconst; lia.
Qed.

Lemma frames_C_nodup : forall B m, ART_C B m -> List.NoDup (frames_C B).
Proof.
  intros [S g] m H. unfold frames_C. cbn [fst].
  assert (NA : List.NoDup (frames S)).
  { pose proof (proj1 H) as HA. unfold ART_A in HA. destruct HA as (Hwf & _).
    unfold rt_wf in Hwf. destruct Hwf as (_ & _ & _ & _ & _ & Hfs & _).
    unfold fs_wf in Hfs. destruct Hfs as (_ & _ & _ & _ & ND & _). apply NoDup_ListNoDup. exact ND. }
  assert (NB : List.NoDup (frames_B (S, g))).
  { unfold frames_B. apply Injective_map_NoDup; [| apply busy_from_nodup].
    intros x y Exy. cbv beta in Exy. injection Exy as Exy. rewrite !fa5 in Exy. lia. }
  assert (DJ : forall x, In x (frames S) -> ~ In x (frames_B (S, g))).
  { intros [f k] H1 H2. destruct (A_frame_slot S m f k (proj1 H) H1) as (Hk & _).
    destruct (frames_B_in_C (S, g) m f k H H2) as (Ek & _). subst k. destruct Hk as [E|[E|E]]; discriminate. }
  clear H. induction NA as [|x l Hx NA IH]; cbn [app]; [exact NB|].
  constructor.
  - intros Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [exact (Hx Hin)| exact (DJ x (or_introl eq_refl) Hin)].
  - apply IH. intros y Hy. apply DJ. right. exact Hy.
Qed.

(** *** the frame fields *)
Lemma rtc_frames_hi : forall (B : rts RTC) m f k, ART RTC B m -> In (f, k) (rt_frames RTC B) ->
  f + fs_size k <= 0x7fff7000 \/ 0x10007fff8000 <= f.
Proof.
  intros [S g] m f k H Hin. apply frames_C_in in Hin. destruct Hin as [Hin|Hin].
  - exact (rta_frames_hi S m f k (proj1 H) Hin).
  - destruct (frames_B_slot_C (S, g) m f k H Hin) as (-> & (p & Hp & ->)).
    pose proof H as (HA & _). pose proof (fsb_grant S m HA) as G.
    unfold grant_ok, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi in G. unfold FSB_B, frame_addr, fsz, fs_size in *. cbn [fst] in *.
    change (Z.shiftl 64 (Z.of_nat 5)) with 2048. change (64 * 2 ^ 5) with 2048. change (5 * 2 ^ 20) with 5242880.
    destruct G as (G0 & G1 & G2 & G3 & G4). destruct G3 as [G3|G3]; [left| right]; lia.
Qed.

Lemma rtc_frames_align : forall (B : rts RTC) m f k, ART RTC B m -> In (f, k) (rt_frames RTC B) ->
  f mod 64 = 0 /\ SEGTOP_A <= f.
Proof.
  intros [S g] m f k H Hin. apply frames_C_in in Hin. destruct Hin as [Hin|Hin].
  - exact (af_frames_align RTA rta_art_facts S m f k (proj1 H) Hin).
  - destruct (frames_B_slot_C (S, g) m f k H Hin) as (-> & (p & Hp & ->)).
    pose proof H as (HA & _). pose proof (fsb_grant S m HA) as G.
    unfold grant_ok in G. unfold FSB_B, frame_addr, fsz in *. cbn [fst] in *.
    change (64 * 2 ^ 5) with 2048. change (5 * 2 ^ 20) with 5242880.
    destruct G as (G0 & G1 & G2 & G3 & G4). split.
    + Z.div_mod_to_equations. lia.
    + destruct G4 as [G4|G4]; [| lia]. exfalso. lia.
Qed.

Lemma rtc_frames_wr : forall (B : rts RTC) m f k, ART RTC B m -> In (f, k) (rt_frames RTC B) ->
  wr_at asegs m f (fs_size k - 8) /\ wr_at asegs m (shad f) (fs_size k / 8).
Proof.
  intros [S g] m f k H Hin. apply frames_C_in in Hin. destruct Hin as [Hin|Hin].
  - exact (rta_frames_wr S m f k (proj1 H) Hin).
  - destruct (frames_B_in_C (S, g) m f k H Hin) as (-> & p & Hp & _ & ->).
    pose proof H as (_ & _ & _ & _ & _ & _ & BR). unfold fs5_busy_rep in BR. rewrite Forall_forall in BR.
    destruct (BR p Hp) as ((W0 & W1 & W2) & W3 & _).
    unfold fs_size. change (Z.shiftl 64 (Z.of_nat 5)) with 2048. change (2048 / 8) with 256.
    split; [| exact W3]. split; [exact W0|]. split; [lia|]. intros i Hi. apply W2. lia.
Qed.

Lemma rtc_frames_range : forall (B : rts RTC) m f k, ART RTC B m -> In (f, k) (rt_frames RTC B) ->
  0 < f /\ f + fs_size k <= rt_sp0 RTC B - STACK_WIN /\ (f + fs_size k <= 0x10000 \/ SEGTOP_A <= f)
  /\ forall p n, In (p, n) (rt_live RTC B) -> f + fs_size k <= p \/ p + n <= f.
Proof.
  intros [S g] m f k H Hin. pose proof Hin as Hin0. apply frames_C_in in Hin. destruct Hin as [Hin|Hin].
  - exact (af_frames_range RTA rta_art_facts S m f k (proj1 H) Hin).
  - destruct (frames_B_slot_C (S, g) m f k H Hin) as (-> & SL).
    pose proof H as (HA & _).
    pose proof (rtc_frames_align (S, g) m f 5 H Hin0) as (_ & SG).
    destruct (slot_place_A (S, g) m f HA SL) as (_ & SP & _).
    change (rt_sp0 RTC (S, g)) with (l_sp0 (lay S)). change (rt_live RTC (S, g)) with (live S).
    unfold sp0_B in SP. cbn [fst] in SP.
    unfold fs_size. change (Z.shiftl 64 (Z.of_nat 5)) with 2048.
    unfold STACK_WIN in *. unfold SEGTOP_A in SG.
    split; [lia|]. split; [lia|]. split; [right; unfold SEGTOP_A; lia|].
    intros p n Hpn. destruct (live_ff_apart_A S g m p n f HA Hpn SL) as [X|X]; lia.
Qed.

Lemma rtc_frames_disj : forall (B : rts RTC) m f1 k1 f2 k2 l1 l2, ART RTC B m ->
  rt_frames RTC B = l1 ++ (f1, k1) :: l2 -> In (f2, k2) (l1 ++ l2) -> f1 + fs_size k1 <= f2 \/ f2 + fs_size k2 <= f1.
Proof.
  intros B m f1 k1 f2 k2 l1 l2 H E Hin.
  change (frames_C B = l1 ++ (f1, k1) :: l2) in E.
  pose proof (frames_C_nodup B m H) as ND. rewrite E in ND.
  assert (H1 : In (f1, k1) (frames_C B)) by (rewrite E; apply in_or_app; right; left; reflexivity).
  assert (H2 : In (f2, k2) (frames_C B)).
  { rewrite E. apply in_or_app. apply in_app_or in Hin. destruct Hin as [X|X]; [left; exact X| right; right; exact X]. }
  apply NoDup_remove_2 in ND.
  assert (NE : (f1, k1) <> (f2, k2)) by (intros Eq; apply ND; rewrite Eq; exact Hin).
  exact (cslot_apart (FSB_B B) (f1, k1) (f2, k2) (frames_C_cslot B m _ H H1) (frames_C_cslot B m _ H H2) NE).
Qed.

Lemma rtc_fshadow_apart : forall (B : rts RTC) m f k, ART RTC B m -> In (f, k) (rt_frames RTC B) ->
    (forall p n, In (p, n) (rt_live RTC B) -> p + n <= shad f \/ shad (f + fs_size k) <= p)
    /\ (forall f' k', In (f', k') (rt_frames RTC B) -> f' + fs_size k' <= shad f \/ shad (f + fs_size k) <= f').
Proof.
  intros [S g] m f k H Hin. pose proof (proj1 H) as HA.
  pose proof (geoA S m HA) as ((F1 & F2 & F3 & F4) & G1 & G2 & G3).
  pose proof (cslot_geo (l_FSB (lay S)) (f, k) F4 (frames_C_cslot (S, g) m _ H Hin)) as (C1 & C2 & C3 & C4).
  cbn [fst snd] in C1, C2, C3, C4.
  assert (EF8 : l_FSB (lay S) = 8 * (l_FSB (lay S) / 8)) by (clear - F4; Z.div_mod_to_equations; lia).
  unfold kFakeStackSize, kHighShadowEnd, SHB in *. change (2 ^ 47) with 140737488355328 in F3.
  split.
  - intros p n Hpn. destruct (live_place_A S m p n HA Hpn) as (_ & _ & L3).
    unfold shad, UTOP, SHB in L3. change (0 / 8) with 0 in L3. change (0x800000000000 / 8) with 17592186044416 in L3.
    set (F8 := l_FSB (lay S) / 8) in *. clearbody F8. lia.
  - intros f' k' Hin'.
    pose proof (cslot_geo (l_FSB (lay S)) (f', k') F4 (frames_C_cslot (S, g) m _ H Hin')) as (D1 & D2 & _ & _).
    cbn [fst snd] in D1, D2. set (F8 := l_FSB (lay S) / 8) in *. clearbody F8. lia.
Qed.

(** *** af_frame *)
(** W_client (which now holds the A frames) still misses every class-5 cell *)
Lemma Wc_cls5 : forall S m sp a n, ART_A S m -> l_sp0 (lay S) - STACK_WIN <= sp -> 0 <= n ->
  cls5_cell (l_FSB (lay S)) a n -> disjoint_from (W_client S sp) a n.
Proof.
  intros S m sp a n HA Hsp Hn HC.
  pose proof (geoA S m HA) as ((F1 & F2 & F3 & F4) & G1 & G2 & G3).
  assert (EF8 : l_FSB (lay S) = 8 * (l_FSB (lay S) / 8)) by (clear - F4; Z.div_mod_to_equations; lia).
  unfold cls5_cell, kFakeStackSize, kHighShadowEnd in *. change (2 ^ 47) with 140737488355328 in F3.
  unfold W_client.
  apply dsj_app.
  { cbn [disjoint_from]. split; [| exact I]. left. unfold SHB, STACK_WIN in *.
    set (F8 := l_FSB (lay S) / 8) in *. clearbody F8. lia. }
  apply dsj_app.
  { apply dsj_CS_out. right. unfold SEGTOP_A, SHB in *. set (F8 := l_FSB (lay S) / 8) in *. clearbody F8. lia. }
  apply dsj_app.
  { apply dsj_map. rewrite Forall_forall. intros [p q] Hpq. cbn [live_iv fst snd].
    destruct (live_in_grant S m p q HA Hpq) as (b & gn & _ & A & B1 & B2 & _). unfold apart in A.
    destruct (live_place_A S m p q HA Hpq) as (_ & _ & L3).
    unfold shad, UTOP, SHB in L3 |- *. change (0 / 8) with 0 in L3. change (0x800000000000 / 8) with 17592186044416 in L3.
    unfold SHB in HC. set (F8 := l_FSB (lay S) / 8) in *. clearbody F8. lia. }
  apply dsj_app.
  { apply dsj_map. rewrite Forall_forall. intros [f k] Hfk. cbn [frame_iv fst snd].
    destruct (Aframe_geo S m f k HA Hfk) as (A1 & A2 & _ & _).
    unfold SHB in *. set (F8 := l_FSB (lay S) / 8) in *. clearbody F8. lia. }
  { apply dsj_map. rewrite Forall_forall. intros [f k] Hfk. cbn [fshad_iv fst snd].
    destruct (Aframe_geo S m f k HA Hfk) as (_ & _ & A3 & A4).
    unfold SHB in *. set (F8 := l_FSB (lay S) / 8) in *. clearbody F8. lia. }
Qed.

(** RTB_frame.fb_munch with the A frames in the client set *)
Lemma munch_C : forall S g (m m' : mem) sp,
  (forall a : word, ~ aclient (live S) (frames S ++ frames_B (S, g)) sp (bv_unsigned a) -> m' a = m a) ->
  munch (W_client S sp ++ W5t (S, g)) m m'.
Proof.
  intros S g m0 m1 sp Hm x Hx. apply Hm.
  destruct (outside_app_inv _ _ _ Hx) as (O1 & O2). unfold W5t in O2.
  destruct (outside_app_inv _ _ _ O2) as (O3 & O4).
  intros [A|[A|[A|[A|A]]]].
  - apply (W_client_cover S sp (bv_unsigned x)); [left; exact A| exact O1].
  - apply (W_client_cover S sp (bv_unsigned x)); [right; left; exact A| exact O1].
  - apply (W_client_cover S sp (bv_unsigned x)); [right; right; left; exact A| exact O1].
  - destruct A as (f & k & Hin & Hx'). apply in_app_or in Hin. destruct Hin as [Hin|Hin].
    + apply (W_client_cover S sp (bv_unsigned x)); [| exact O1].
      right; right; right; left. exists f, k. split; [exact Hin| exact Hx'].
    + exact (outside_map_in frame_iv _ (f, k) _ Hin Hx' O3).
  - destruct A as (f & k & Hin & Hx'). apply in_app_or in Hin. destruct Hin as [Hin|Hin].
    + apply (W_client_cover S sp (bv_unsigned x)); [| exact O1].
      right; right; right; right. exists f, k. split; [exact Hin| exact Hx'].
    + exact (outside_map_in fshad_iv _ (f, k) _ Hin Hx' O4).
Qed.

Lemma sub_t_box_C : forall S g m, ART_C (S, g) m -> sub_fp (W5t (S, g)) (W5box (S, g)).
Proof.
  intros S g m0 H x Hx. pose proof (geoA S m0 (proj1 H)) as ((_ & _ & _ & F4) & _).
  unfold W5box, FSB_B in Hx. cbn [fst outside] in Hx. destruct Hx as (_ & O2 & O3 & _).
  unfold W5t. apply outside_app; apply outside_map_intro; intros [f k] Hin Hf;
    destruct (frames_B_in_C (S, g) m0 f k H Hin) as (-> & p & _ & Hp & ->); cbn [frame_iv fshad_iv fst snd] in Hf;
    unfold FSB_B in Hf; cbn [fst] in Hf; rewrite fs5 in Hf.
  - rewrite fa5 in Hf. apply O2. lia.
  - replace (frame_addr (l_FSB (lay S)) 5 (Z.of_nat p) + 2048)
      with (frame_addr (l_FSB (lay S)) 5 (Z.of_nat p) + 8 * 256) in Hf by lia.
    rewrite shad_add8, sh5 in Hf by lia. apply O3. lia.
Qed.

Lemma sub_box_F_C : forall S g,
  sub_fp (W5box (S, g)) ([(l_FSB (lay S), l_FSB (lay S) + 0xb09000)] ++ [(shad (l_FSB (lay S)), shad (l_FSB (lay S) + 0xb09000))]).
Proof.
  intros S g x Hx. rewrite shad_fsb_end in Hx. unfold shad in Hx. cbn [app outside] in Hx.
  destruct Hx as (O1 & O2 & _).
  unfold W5box, FSB_B. cbn [fst outside].
  split; [lia|]. split; [lia|]. split; [lia| exact I].
Qed.

Lemma dsj_W5t_C : forall B a n,
  (forall p, In p (busy_from (fss_flags (snd B)) 0) ->
     (a + n <= frame_addr (FSB_B B) 5 (Z.of_nat p) \/ frame_addr (FSB_B B) 5 (Z.of_nat p) + 2040 <= a)
     /\ (a + n <= shad (frame_addr (FSB_B B) 5 (Z.of_nat p)) \/ shad (frame_addr (FSB_B B) 5 (Z.of_nat p)) + 256 <= a)) ->
  disjoint_from (W5t B) a n.
Proof.
  intros B a n X. unfold W5t. apply dsj_app; apply dsj_map; rewrite Forall_forall; intros e He;
    unfold frames_B in He; apply in_map_iff in He; destruct He as (p & <- & Hp); destruct (X p Hp) as (X1 & X2);
    cbn [frame_iv fshad_iv fst snd]; rewrite fs5.
  - lia.
  - replace (frame_addr (FSB_B B) 5 (Z.of_nat p) + 2048) with (frame_addr (FSB_B B) 5 (Z.of_nat p) + 8 * 256) by lia.
    rewrite shad_add8. exact X2.
Qed.

Lemma W5t_app_C : forall S g m a n, ART_C (S, g) m -> l_FSB (lay S) <= a -> a + n <= l_FSB (lay S) + 0xb09000 ->
  (forall p, In p (busy_from (fss_flags g) 0) ->
     a + n <= frame_addr (l_FSB (lay S)) 5 (Z.of_nat p) \/ frame_addr (l_FSB (lay S)) 5 (Z.of_nat p) + 2040 <= a) ->
  disjoint_from (W5t (S, g)) a n.
Proof.
  intros S g m0 a n H H1 H2 X. apply (dsj_W5t_C (S, g) a n). intros p Hp. split; [exact (X p Hp)|].
  pose proof H as (HA & _ & _ & _ & (OKL & _) & _). change (NF 5) with 512 in OKL.
  pose proof (busy_from_lt _ _ _ Hp) as P5.
  pose proof (geoA S m0 HA) as ((F1 & F2 & F3 & F4) & G1 & G2 & G3). unfold FSB_B. cbn [fst snd] in *.
  rewrite sh5 by lia. unfold SHB, kFakeStackSize, kHighShadowEnd in *. change (2 ^ 47) with 140737488355328 in F3.
  assert (EF8 : l_FSB (lay S) = 8 * (l_FSB (lay S) / 8)) by (clear - F4; Z.div_mod_to_equations; lia).
  set (F8 := l_FSB (lay S) / 8) in *. clearbody F8. lia.
Qed.

Lemma W5t_shad_C : forall S g m a n, ART_C (S, g) m -> SHB + l_FSB (lay S) / 8 <= a ->
  a + n <= SHB + l_FSB (lay S) / 8 + (symaddr (Symbols.AsanUbsan.s__ZN11__sanitizerL9useCountsE + 0x51c0)) ->
  (forall p, In p (busy_from (fss_flags g) 0) ->
     a + n <= SHB + l_FSB (lay S) / 8 + 0xa1200 + Z.of_nat p * 256
     \/ SHB + l_FSB (lay S) / 8 + 0xa1200 + Z.of_nat p * 256 + 256 <= a) ->
  disjoint_from (W5t (S, g)) a n.
Proof.
  intros S g m0 a n H H1 H2 X. apply (dsj_W5t_C (S, g) a n). intros p Hp.
  pose proof H as (HA & _ & _ & _ & (OKL & _) & _). change (NF 5) with 512 in OKL.
  pose proof (busy_from_lt _ _ _ Hp) as P5.
  pose proof (geoA S m0 HA) as ((F1 & F2 & F3 & F4) & G1 & G2 & G3). unfold FSB_B. cbn [fst snd] in *.
  rewrite sh5 by lia. split; [| exact (X p Hp)]. rewrite fa5.
  unfold SHB, kFakeStackSize, kHighShadowEnd in *. change (2 ^ 47) with 140737488355328 in F3.
  assert (EF8 : l_FSB (lay S) = 8 * (l_FSB (lay S) / 8)) by (clear - F4; Z.div_mod_to_equations; lia).
  set (F8 := l_FSB (lay S) / 8) in *. clearbody F8. lia.
Qed.

(** RTB_frame.fs_avoid_box at ART_C: the class-5 box misses every fs cell of classes 0-2 and every A frame's last word *)
Lemma fs_avoid_box_C : forall S g m, ART_C (S, g) m -> fs_avoid (W5box (S, g)) S.
Proof.
  intros S g m0 H. pose proof H as (HA & _).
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
  assert (AFR : Forall (fun fk => l_FSB (lay S) + 36864 <= fst fk /\ fst fk + fs_size (snd fk) <= l_FSB (lay S) + 36864 + 3 * 1048576)
                       (frames S)).
  { rewrite Forall_forall. intros [f k] Hfk. destruct (Aframe_geo S m0 f k HA Hfk) as (A1 & A2 & _ & _).
    cbn [fst snd]. split; assumption. }
  assert (EF8 : l_FSB (lay S) = 8 * (l_FSB (lay S) / 8)) by (clear - FS3; Z.div_mod_to_equations; lia).
  set (F8 := l_FSB (lay S) / 8) in *.
  assert (EQ8 : l_FSB (lay S) / 8 = F8) by reflexivity.
  clearbody F8.
  unfold W5box, FSB_B. cbn [fst]. rewrite EQ8. unfold SHB in *. change (2 ^ 47) with 140737488355328 in FS2.
  unfold fs_avoid, fs_cls_avoid. cbv zeta. unfold fl_base.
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
  split; [w5d|]. split; [w5d|].
  rewrite Forall_forall in AFR |- *. intros [f k] Hfk. destruct (AFR (f, k) Hfk) as (A1 & A2). cbn [fst snd] in *.
  pose proof (fs_size_ge8 k) as A3.
  w5d.
Qed.

Theorem rtc_frame : forall (B : rts RTC) (m m' : mem) (sp : Z), ART RTC B m -> rt_sp0 RTC B - STACK_WIN <= sp ->
  (forall a : word, ~ aclient (rt_live RTC B) (rt_frames RTC B) sp (bv_unsigned a) -> m' a = m a) ->
  wmono asegs m m' -> ART RTC B m'.
Proof.
  intros [S g] m m' sp H Hsp Hm WM.
  change (ART_C (S, g) m) in H. change (l_sp0 (lay S) - STACK_WIN <= sp) in Hsp.
  change (forall a : word, ~ aclient (live S) (frames S ++ frames_B (S, g)) sp (bv_unsigned a) -> m' a = m a) in Hm.
  change (ART_C (S, g) m').
  pose proof H as (HA & HI & FL & FF0 & OK & HH & BR).
  pose proof (munch_C S g m m' sp Hm) as MU.
  pose proof (sub_t_box_C S g m H) as SB1. pose proof (sub_box_F_C S g) as SB2.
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
      exact (fs_avoid_box_C S g m H). }
    exact (ART_of_but_fs S m' (ART_wf S m HA) BF FS'). }
  pose proof (geoA S m HA) as ((F1 & F2 & F3 & F4) & G1 & G2 & G3).
  pose proof OK as (OKL & OK01). change (NF 5) with 512 in OKL. cbn [snd] in OKL, OK01.
  assert (WC : forall a n, 0 <= n -> cls5_cell (l_FSB (lay S)) a n -> disjoint_from (W_client S sp) a n)
    by (intros a n Hn HC; exact (Wc_cls5 S m sp a n HA Hsp Hn HC)).
  unfold fs_hintv, fs_flags, fs5_busy_rep, FSB_B in HI, FL, FF0, BR. cbn [fst snd] in HI, FL, FF0, BR.
  unfold ART_C, FSB_B, fs5_busy_rep. cbn [fst snd].
  split; [exact HA'|].
  split.
  { unfold fs_hintv. apply (rw_cells_transport asegs _ m m' _ _ HI MU WM). csz. apply dsj_app.
    - apply WC; [lia|]. unfold cls5_cell. left. lia.
    - apply (W5t_app_C S g m); [exact H| lia| lia|]. intros p Hp. rewrite fa5. left. lia. }
  split.
  { unfold fs_flags. apply (u8arr_transport asegs _ m m' _ _ FL MU WM). rewrite length_map, OKL.
    unfold fl_base, flags_off. change (32768 - 2 ^ (15 - 5)) with 31744. apply dsj_app.
    - apply WC; [lia|]. unfold cls5_cell. right; left. lia.
    - apply (W5t_app_C S g m); [exact H| lia| lia|]. intros p Hp. rewrite fa5. left. lia. }
  split.
  { intros q Hq Hq0. destruct (FF0 q Hq Hq0) as [[j1 J1] [j2 J2]]. change (NF 5) with 512 in Hq.
    assert (NQ : forall p, In p (busy_from (fss_flags g) 0) -> q <> Z.of_nat p).
    { intros p Hp E. apply (busy_from_nth0 _ _ Hp). rewrite E, Nat2Z.id in Hq0. exact Hq0. }
    split; [exists j1 | exists j2]; (eapply rw_cells_transport; [eassumption | exact MU | exact WM |]); csz;
      apply dsj_app.
    - apply WC; [lia|]. unfold cls5_cell. right; right; left. rewrite fa5. lia.
    - apply (W5t_app_C S g m); [exact H| rewrite fa5; lia| rewrite fa5; lia|].
      intros p Hp. pose proof (NQ p Hp). rewrite !fa5. lia.
    - apply WC; [lia|]. unfold cls5_cell. right; right; right. rewrite sh5 by lia. lia.
    - rewrite sh5 by lia. apply (W5t_shad_C S g m); [exact H| lia| lia|].
      intros p Hp. pose proof (NQ p Hp). lia. }
  split; [exact OK|]. split; [exact HH|].
  rewrite Forall_forall in BR |- *. intros p Hp. destruct (BR p Hp) as (W1 & W2 & W3).
  pose proof (busy_from_lt _ _ _ Hp) as P5.
  split; [exact (wr_at_wmono m m' _ _ W1 WM)|]. split; [exact (wr_at_wmono m m' _ _ W2 WM)|].
  apply (rw_cells_transport asegs _ m m' _ _ W3 MU WM). csz. apply dsj_app.
  - apply WC; [lia|]. unfold cls5_cell. right; right; left. rewrite fa5. lia.
  - apply (W5t_app_C S g m); [exact H| rewrite fa5; lia| rewrite fa5; lia|].
    intros p' Hp'. rewrite !fa5. lia.
Qed.

(** *** af_frame_release *)
Lemma c8_det_ro : forall (m : mem) a (v v' : word), ro_cells asegs m a [C8 v] -> rw_cells asegs m a [C8 v'] -> v = v'.
Proof.
  intros m a v v' H1 H2. apply rw_cells_bytes_at in H2. destruct H1 as (_ & H1).
  cbn [cells_bytes cbytes] in H1, H2. rewrite app_nil_r in H1, H2.
  pose proof (bytes_at_eqB m a _ _ H1 H2 ltac:(rewrite !length_le8; reflexivity)) as E.
  rewrite <- (le_bytes_to_word_le8 v), <- (le_bytes_to_word_le8 v'), E. reflexivity.
Qed.

(** the release with its extra facts: the flag byte sits above the image and off the low shadow's
    [SHB + 0x2b00, SHB + 0x4000) (so the write misses DrvKeepA's driver footprint), and the release state keeps the
    layout (RTCA's lay_link) *)
Theorem rtc_frame_release_x : forall (B : rts RTC) (m : mem) f k fr, ART RTC B m -> rt_frames RTC B = (f, k) :: fr ->
    exists (B' : rts RTC) (fl : Z), SEGTOP_A <= fl /\ (fl + 1 <= SHB + 0x2b00 \/ SHB + 0x4000 <= fl)
      /\ rw_cells asegs m fl [C1 (Z_to_bv 8 1)]
      /\ ~ aclient (rt_live RTC B) (rt_frames RTC B) USTACK_TOP fl
      /\ 0 < fl /\ fl + 1 <= rt_sp0 RTC B - STACK_WIN
      /\ ro_cells asegs m (f + fs_size k - 8) [C8 (Z_to_bv 64 fl)]
      /\ forall m', munch [(fl, fl + 1)] m m' -> wmono asegs m m' -> rw_cells asegs m' fl [C1 (Z_to_bv 8 0)] ->
           ART RTC B' m' /\ rt_frames RTC B' = fr /\ rt_live RTC B' = rt_live RTC B /\ rt_sp0 RTC B' = rt_sp0 RTC B
           /\ rt_vsh RTC B' = rt_vsh RTC B
           /\ rt_credit RTC B' = rt_credit RTC B /\ rt_allow RTC B' = rt_allow RTC B
           /\ (forall mo, ARTM RTC B mo -> ARTM RTC B' mo) /\ lay (fst B') = lay (fst B).
Proof.
  intros [S g] m f k fr H E.
  change (ART_C (S, g) m) in H. change (frames S ++ frames_B (S, g) = (f, k) :: fr) in E.
  pose proof H as (HA & HI & FL & FF0 & OK & HH & BR).
  pose proof (geoA S m HA) as (FSOK & G1 & G2 & G3). pose proof FSOK as (F1 & F2 & F3 & F4).
  destruct (frames S) as [|[fa ka] frsA] eqn:EF.
  - (* no A frame: RTC is RTB here *)
    cbn [app] in E.
    assert (HB : ART_B (S, g) m) by exact (ART_C_B (S, g) m H EF).
    destruct (rtb_frame_release_fst (S, g) m f k fr HB E) as (B' & fl & EB' & SG & SH & FLB & NAC & POS & FLT & RO & POST).
    exists B', fl. split; [exact SG|]. split; [exact SH|]. split; [exact FLB|].
    split.
    { change (~ aclient (live S) (frames S ++ frames_B (S, g)) USTACK_TOP fl). rewrite EF. exact NAC. }
    split; [exact POS|]. split; [exact FLT|]. split; [exact RO|].
    intros m' MU WM FLZ. destruct (POST m' MU WM FLZ) as (A' & FR' & LV' & SP' & VS' & CR' & AL' & AM').
    destruct B' as [S' g']. cbn [fst] in EB'. subst S'.
    split; [exact (ART_B_C (S, g') m' A')|].
    split.
    { change (frames S ++ frames_B (S, g') = fr). rewrite EF. exact FR'. }
    split; [exact LV'|]. split; [exact SP'|]. split; [exact VS'|]. split; [exact CR'|]. split; [exact AL'|].
    split; [exact AM'| reflexivity].
  - (* the head is an A frame: RT_release's release, the class-5 half untouched *)
    cbn [app] in E. injection E as E1 E2 E3. subst fa ka fr.
    destruct (rta_frame_release_lay S m f k frsA HA EF) as (S' & fl & FLB & NAC & POS & FLT & RO & POST).
    destruct (A_frame_slot S m f k HA ltac:(rewrite EF; left; reflexivity)) as (Hk & p & Hp & Ef).
    destruct (ART_fs S m HA) as (_ & _ & _ & _ & _ & _ & _ & FB).
    unfold fs_busy in FB. rewrite EF in FB. apply Forall_cons_iff in FB as [(pB & EfB & _ & _ & LW) _].
    cbn [fst snd] in EfB, LW.
    assert (EpB : p = pB).
    { apply (frame_addr_inj (l_FSB (lay S)) (Z.of_nat k) p pB); [lia|]. rewrite <- Ef. exact EfB. }
    subst pB.
    assert (FLR0 : l_FSB (lay S) + 4096 <= fl_base (l_FSB (lay S)) (Z.of_nat k) + p
                   /\ fl_base (l_FSB (lay S)) (Z.of_nat k) + p + 1 <= l_FSB (lay S) + 32768).
    { unfold fl_base. destruct Hk as [->|[->| ->]]; cconst;
        [change (flags_off 0) with 0 | change (flags_off 2) with 24576 | change (flags_off 1) with 16384]; lia. }
    assert (Efl : fl = fl_base (l_FSB (lay S)) (Z.of_nat k) + p).
    { pose proof (c8_det_ro m _ _ _ RO LW) as X.
      unfold rtA_sp0, USTACK_TOP, STACK_WIN, kFakeStackSize in *. change (2 ^ 47) with 140737488355328 in F3.
      apply z64_det in X; [exact X| change (2 ^ 64) with 18446744073709551616; lia | change (2 ^ 64) with 18446744073709551616; lia]. }
    assert (FLR : l_FSB (lay S) + 4096 <= fl /\ fl + 1 <= l_FSB (lay S) + 32768) by (rewrite Efl; exact FLR0).
    assert (EF8 : l_FSB (lay S) = 8 * (l_FSB (lay S) / 8)) by (clear - F4; Z.div_mod_to_equations; lia).
    assert (D : forall a n, 0 <= n -> cls5_cell (l_FSB (lay S)) a n -> disjoint_from [(fl, fl + 1)] a n).
    { intros a n Hn HC. unfold cls5_cell, SHB, kFakeStackSize, kHighShadowEnd in *.
      change (2 ^ 47) with 140737488355328 in F3. cbn [disjoint_from]. split; [| exact I].
      set (F8 := l_FSB (lay S) / 8) in *. clearbody F8. lia. }
    exists (S', g), fl.
    split; [unfold SEGTOP_A; lia|].
    split; [unfold SHB, kFakeStackSize, kHighShadowEnd in *; lia|].
    split; [exact FLB|].
    split.
    { change (~ aclient (live S) (frames S ++ frames_B (S, g)) USTACK_TOP fl).
      intros [A|[A|[A|[A|A]]]].
      - apply NAC. left. exact A.
      - apply NAC. right; left. exact A.
      - apply NAC. right; right; left. exact A.
      - destruct A as (f0 & k0 & Hin & Hx). apply in_app_or in Hin. destruct Hin as [Hin|Hin].
        + apply NAC. right; right; right; left. exists f0, k0. split; [exact Hin| exact Hx].
        + destruct (frames_B_in_C (S, g) m f0 k0 H Hin) as (-> & p0 & _ & Hp0 & ->).
          unfold FSB_B in Hx. cbn [fst] in Hx. rewrite fs5, fa5 in Hx. lia.
      - destruct A as (f0 & k0 & Hin & Hx). apply in_app_or in Hin. destruct Hin as [Hin|Hin].
        + apply NAC. right; right; right; right. exists f0, k0. split; [exact Hin| exact Hx].
        + destruct (frames_B_in_C (S, g) m f0 k0 H Hin) as (-> & p0 & _ & Hp0 & ->).
          unfold FSB_B in Hx. cbn [fst] in Hx. rewrite fs5 in Hx.
          replace (frame_addr (l_FSB (lay S)) 5 (Z.of_nat p0) + 2048)
            with (frame_addr (l_FSB (lay S)) 5 (Z.of_nat p0) + 8 * 256) in Hx by lia.
          rewrite shad_add8, sh5 in Hx by lia.
          unfold SHB, kFakeStackSize, kHighShadowEnd in *. change (2 ^ 47) with 140737488355328 in F3.
          set (F8 := l_FSB (lay S) / 8) in *. clearbody F8. lia. }
    split; [exact POS|]. split; [exact FLT|]. split; [exact RO|].
    intros m' MU WM FLZ.
    destruct (POST m' MU WM FLZ) as (A' & FR' & LV' & SP' & VS' & CR' & AL' & AM' & LY').
    destruct (cls5_keep S S' g m m' [(fl, fl + 1)] LY' FSOK D MU WM HI FL FF0 OK BR) as (HI' & FL' & FF' & BR').
    split; [exact (conj A' (conj HI' (conj FL' (conj FF' (conj OK (conj HH BR'))))))|].
    split.
    { change (frames S' ++ frames_B (S', g) = frsA ++ frames_B (S, g)). rewrite FR'.
      unfold frames_B, FSB_B. cbn [fst snd]. rewrite LY'. reflexivity. }
    split; [exact LV'|]. split; [exact SP'|]. split; [exact VS'|]. split; [exact CR'|]. split; [exact AL'|].
    split; [exact AM'| exact LY'].
Qed.

Theorem rtc_frame_release : forall (B : rts RTC) (m : mem) f k fr, ART RTC B m -> rt_frames RTC B = (f, k) :: fr ->
    exists (B' : rts RTC) (fl : Z), rw_cells asegs m fl [C1 (Z_to_bv 8 1)]
      /\ ~ aclient (rt_live RTC B) (rt_frames RTC B) USTACK_TOP fl
      /\ 0 < fl /\ fl + 1 <= rt_sp0 RTC B - STACK_WIN
      /\ ro_cells asegs m (f + fs_size k - 8) [C8 (Z_to_bv 64 fl)]
      /\ forall m', munch [(fl, fl + 1)] m m' -> wmono asegs m m' -> rw_cells asegs m' fl [C1 (Z_to_bv 8 0)] ->
           ART RTC B' m' /\ rt_frames RTC B' = fr /\ rt_live RTC B' = rt_live RTC B /\ rt_sp0 RTC B' = rt_sp0 RTC B
           /\ rt_vsh RTC B' = rt_vsh RTC B
           /\ rt_credit RTC B' = rt_credit RTC B /\ rt_allow RTC B' = rt_allow RTC B
           /\ (forall mo, ARTM RTC B mo -> ARTM RTC B' mo).
Proof.
  intros B m f k fr H E.
  destruct (rtc_frame_release_x B m f k fr H E) as (B' & fl & _ & _ & FLB & NAC & POS & FLT & RO & POST).
  exists B', fl. split; [exact FLB|]. split; [exact NAC|]. split; [exact POS|]. split; [exact FLT|]. split; [exact RO|].
  intros m' MU WM FLZ. destruct (POST m' MU WM FLZ) as (A' & FR' & LV' & SP' & VS' & CR' & AL' & AM' & _).
  split; [exact A'|]. split; [exact FR'|]. split; [exact LV'|]. split; [exact SP'|]. split; [exact VS'|].
  split; [exact CR'|]. split; [exact AL'| exact AM'].
Qed.

(** ** 4. The record *)
Theorem rtc_art_facts : art_facts RTC.
Proof.
  apply mkAF.
  - exact rtc_client_consts.
  - exact rtc_frame.
  - exact rtc_with_fds.
  - exact rtc_mat_stable.
  - exact rtc_acc_live.
  - exact rtc_live_slack.
  - exact rtc_acc_stack.
  - exact rtc_acc_static.
  - exact rtc_live_range.
  - exact rtc_live_disj.
  - exact rtc_frames_range.
  - exact rtc_sp0_range.
  - exact rtc_sp0_win.
  - exact rtc_frame_release.
  - exact rtc_frames_align.
  - exact rtc_frames_disj.
  - exact rtc_fshadow_apart.
  - exact rtc_got_lib.
  - exact rtc_acc_lits.
  - exact rtc_frames_hi.
  - exact rtc_frames_wr.
  - exact rtc_vsh_bytes.
Qed.
