(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                                     the B twin of                  (md5         ), merged 3-way over the B text                  (md5         ) with base                  (md5         ), by the               rename. *)
(* w5bb-carry (          , pkg-both-p3-r5,             ): W5BB/RTB_facts.v, RT-both, from W5AB/RTB_facts.v md5                                  by                     (counted rules; comments below may name RT-ASan addresses) *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* g-residue (          ,           s3 /        booking: art_facts at the product runtime record RTB,       's
   instance).  NEW.  Part 1: every field that reads only the A-world component reduces to
   RT_artfacts.rta_art_facts through ART_B's first conjunct (RTB's live / sp0 / vsh / ARTM are the first
   component's, definitionally); the frames fields over frames_B (the busy class-5 slots, read off the flags):
   range, align, hi, wr.  Part 2 (next): disj, fshadow_apart, frame_release, and af_frame (a footprint argument
   over RT_sep's art_avoid with the class-5 frames and their shadows added to the client set). *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** ** 1. The A-world fields *)

Lemma rtb_client_consts : forall (B : rts RTB) m, ART RTB B m -> client_consts m.
Proof. intros B m H. exact (af_client_consts RTA rta_art_facts (fst B) m (proj1 H)). Qed.

Lemma rtb_with_fds : forall (B : rts RTB) mo fds, ARTM RTB B mo -> ARTM RTB B (with_fds fds mo).
Proof. intros B mo fds H. exact (af_with_fds RTA rta_art_facts (fst B) mo fds H). Qed.

Lemma rtb_mat_stable : forall (B : rts RTB), mat_stable (ARTM RTB B).
Proof. intros B. exact (af_mat_stable RTA rta_art_facts (fst B)). Qed.

Lemma rtb_acc_live : forall (B : rts RTB) m p n, ART RTB B m -> In (p, n) (rt_live RTB B) ->
  wr_at asegs m p n /\ acc asegs m p n.
Proof. intros B m p n H Hin. exact (af_acc_live RTA rta_art_facts (fst B) m p n (proj1 H) Hin). Qed.

Lemma rtb_live_slack : forall (B : rts RTB) m p n, ART RTB B m -> In (p, n) (rt_live RTB B) ->
  exists slack, bytes_at asegs m (p + n) slack /\ (- (p + n)) mod 8 <= Z.of_nat (length slack)
    /\ p + n + Z.of_nat (length slack) <= rt_sp0 RTB B - STACK_WIN.
Proof. intros B m p n H Hin. exact (af_live_slack RTA rta_art_facts (fst B) m p n (proj1 H) Hin). Qed.

Lemma rtb_acc_stack : forall (B : rts RTB) m a n, ART RTB B m -> rt_sp0 RTB B - STACK_WIN <= a ->
  a + n <= rt_ceil RTB B -> acc asegs m a n.
Proof. intros B m a n H H1 H2. exact (af_acc_stack RTA rta_art_facts (fst B) m a n (proj1 H) H1 H2). Qed.

Lemma rtb_acc_static : forall (B : rts RTB) m a n, ART RTB B m -> 0 <= a ->
  (forall i, 0 <= i < n -> client_static (a + i) /\ ~ (0xc5af0 <= a + i < 0xc6ab0)) -> acc asegs m a n.
Proof. intros B m a n H H0 H1. exact (af_acc_static RTA rta_art_facts (fst B) m a n (proj1 H) H0 H1). Qed.

Lemma rtb_live_range : forall (B : rts RTB) m p n, ART RTB B m -> In (p, n) (rt_live RTB B) ->
  0 < p /\ p + n <= rt_sp0 RTB B - STACK_WIN /\ (p + n <= 0x10000 \/ SEGTOP_A <= p).
Proof. intros B m p n H Hin. exact (af_live_range RTA rta_art_facts (fst B) m p n (proj1 H) Hin). Qed.

Lemma rtb_live_disj : forall (B : rts RTB) m p1 n1 p2 n2 l1 l2, ART RTB B m ->
  rt_live RTB B = l1 ++ (p1, n1) :: l2 -> In (p2, n2) (l1 ++ l2) -> p1 + n1 <= p2 \/ p2 + n2 <= p1.
Proof.
  intros B m p1 n1 p2 n2 l1 l2 H E Hin. exact (af_live_disj RTA rta_art_facts (fst B) m p1 n1 p2 n2 l1 l2 (proj1 H) E Hin).
Qed.

Lemma rtb_sp0_range : forall (B : rts RTB) m, ART RTB B m -> SEGTOP_A + STACK_WIN <= rt_sp0 RTB B <= USTACK_TOP.
Proof. intros B m H. exact (af_sp0_range RTA rta_art_facts (fst B) m (proj1 H)). Qed.

Lemma rtb_sp0_win : forall (B : rts RTB) m, ART RTB B m -> 0x7fff80000000 <= rt_sp0 RTB B.
Proof. intros B m H. exact (af_sp0_win RTA rta_art_facts (fst B) m (proj1 H)). Qed.

Lemma rtb_got_lib : forall (B : rts RTB) m, ART RTB B m ->
  (* 1.4 (                   , RT_iface full af_got_lib): only z_errmsg is still a GOT load, at        ;
     B twin (                 ,        's B RT_rep):         = [       ] *)
  ro_cells asegs m 0xc1ea8 [C8 (Z_to_bv 64 0xc0f60)]
  /\ ro_cells asegs m 0xc1ec0 [C8 (Z_to_bv 64 0x5fd1d8)].
Proof. intros B m H. exact (af_got_lib RTA rta_art_facts (fst B) m (proj1 H)). Qed.

Lemma rtb_acc_lits : forall (B : rts RTB) m, ART RTB B m -> Forall (fun r => acc asegs m (fst r) (snd r)) ACC_LITS.
Proof. intros B m H. exact (af_acc_lits RTA rta_art_facts (fst B) m (proj1 H)). Qed.

Lemma rtb_vsh_bytes : forall (B : rts RTB) m, ART RTB B m -> bytes_at asegs m (shad (rt_ceil RTB B)) (rt_vsh RTB B).
Proof. intros B m H. exact (af_vsh_bytes RTA rta_art_facts (fst B) m (proj1 H)). Qed.

(** ** 2. The busy class-5 slots *)

Lemma busy_from_lt : forall fl q p, In p (busy_from fl q) -> (q <= p < q + length fl)%nat.
Proof.
  induction fl as [|z r IH]; intros q p H; cbn [busy_from] in H; [destruct H|].
  destruct (Z.eqb z 0); [| destruct H as [<-|H]; [cbn [length]; lia|]];
    pose proof (IH (S q) p H) as X; cbn [length]; lia.
Qed.

Lemma frames_B_in : forall B m f k, ART_B B m -> In (f, k) (frames_B B) ->
  k = 5%nat /\ exists p, In p (busy_from (fss_flags (snd B)) 0) /\ (p < 512)%nat
                      /\ f = frame_addr (FSB_B B) 5 (Z.of_nat p).
Proof.
  intros B m f k H Hin. unfold frames_B in Hin. apply in_map_iff in Hin. destruct Hin as (p & E & Hp).
  injection E as <- <-. split; [reflexivity|]. exists p. split; [exact Hp|]. split; [| reflexivity].
  pose proof H as (_ & _ & _ & _ & _ & (FL & _) & _). unfold NF in FL.
  pose proof (busy_from_lt _ _ _ Hp) as X. change (2 ^ (14 - 5)) with 512 in FL. lia.
Qed.

Lemma frames_B_slot : forall B m f k, ART_B B m -> In (f, k) (frames_B B) -> k = 5%nat /\ slot5_B B f.
Proof.
  intros B m f k H Hin. destruct (frames_B_in B m f k H Hin) as (-> & p & _ & Hp & ->). split; [reflexivity|].
  exists (Z.of_nat p). split; [lia| reflexivity].
Qed.

Lemma rtb_frames_hi : forall (B : rts RTB) m f k, ART RTB B m -> In (f, k) (rt_frames RTB B) ->
  f + fs_size k <= 0x7fff7000 \/ 0x10007fff8000 <= f.
Proof.
  intros [S g] m f k H Hin. destruct (frames_B_slot (S, g) m f k H Hin) as (-> & (p & Hp & ->)).
  pose proof H as (HA & _). pose proof (fsb_grant S m HA) as G.
  unfold grant_ok, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi in G. unfold FSB_B, frame_addr, fsz, fs_size in *. cbn [fst] in *.
  change (Z.shiftl 64 (Z.of_nat 5)) with 2048. change (64 * 2 ^ 5) with 2048. change (5 * 2 ^ 20) with 5242880.
  destruct G as (G0 & G1 & G2 & G3 & G4). destruct G3 as [G3|G3]; [left| right]; lia.
Qed.

Lemma rtb_frames_align : forall (B : rts RTB) m f k, ART RTB B m -> In (f, k) (rt_frames RTB B) ->
  f mod 64 = 0 /\ SEGTOP_A <= f.
Proof.
  intros [S g] m f k H Hin. destruct (frames_B_slot (S, g) m f k H Hin) as (-> & (p & Hp & ->)).
  pose proof H as (HA & _). pose proof (fsb_grant S m HA) as G.
  unfold grant_ok in G. unfold FSB_B, frame_addr, fsz in *. cbn [fst] in *.
  change (64 * 2 ^ 5) with 2048. change (5 * 2 ^ 20) with 5242880.
  destruct G as (G0 & G1 & G2 & G3 & G4). split.
  - Z.div_mod_to_equations. lia.
  - destruct G4 as [G4|G4]; [| lia]. exfalso. lia.
Qed.

Lemma rtb_frames_wr : forall (B : rts RTB) m f k, ART RTB B m -> In (f, k) (rt_frames RTB B) ->
  wr_at asegs m f (fs_size k - 8) /\ wr_at asegs m (shad f) (fs_size k / 8).
Proof.
  intros B m f k H Hin. destruct (frames_B_in B m f k H Hin) as (-> & p & Hp & _ & ->).
  pose proof H as (_ & _ & _ & _ & _ & _ & _ & BR). unfold fs5_busy_rep in BR. rewrite Forall_forall in BR.
  destruct (BR p Hp) as ((W0 & W1 & W2) & W3 & _).
  unfold fs_size. change (Z.shiftl 64 (Z.of_nat 5)) with 2048. change (2048 / 8) with 256.
  split; [| exact W3]. split; [exact W0|]. split; [lia|]. intros i Hi. apply W2. lia.
Qed.

Lemma rtb_frames_range : forall (B : rts RTB) m f k, ART RTB B m -> In (f, k) (rt_frames RTB B) ->
  0 < f /\ f + fs_size k <= rt_sp0 RTB B - STACK_WIN /\ (f + fs_size k <= 0x10000 \/ SEGTOP_A <= f)
  /\ forall p n, In (p, n) (rt_live RTB B) -> f + fs_size k <= p \/ p + n <= f.
Proof.
  intros B m f k H Hin. destruct (frames_B_slot B m f k H Hin) as (-> & SL).
  pose proof (rtb_frames_align B m f 5 H Hin) as (_ & SG).
  destruct (ART_slot_place_RTB B m f H SL) as (_ & SP & _).
  unfold fs_size. change (Z.shiftl 64 (Z.of_nat 5)) with 2048.
  unfold STACK_WIN in *. unfold SEGTOP_A in SG.
  split; [lia|]. split; [lia|]. split; [right; unfold SEGTOP_A; lia|].
  intros p n Hpn. destruct (ART_live_ff_apart_RTB B m p n f H Hpn SL) as [X|X]; lia.
Qed.
