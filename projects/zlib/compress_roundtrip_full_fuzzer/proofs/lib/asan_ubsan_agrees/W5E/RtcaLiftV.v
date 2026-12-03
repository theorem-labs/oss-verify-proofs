(*               (          ): W5E/RtcaLiftV.v from live W5D/RtcaLiftV.v, md5                                  *)
(** * W5E.RtcaLiftV — the ASan memset / memcpy V contracts at RT := RTCA (              ,           ;          
      RULING: RTC for the zlib call; my part: memset / memcpy at RTC by I_lift2V).  NEW.
    [rtca_asan_memsetV] / [rtca_asan_memcpyV] are I_lift2V's asan_memset_liftV / asan_memcpy_liftV at RT := RTCA
    (      's W5D/RtcArA), with:
    - AF: art_facts RTCA, a Section hypothesis here (      's; the AF_DRV frame line for drv_consts sits inside it,
      as AF_RTBA's does at RTBA: the lift takes ART' from RT_icfacts.icpt_after over AF);
    - RIP: R_isPoisoned.rip_proof;
    - AF_IC ([rtca_ic]): ART RTCA -> ART_C -> ART_A of the A part -> RT_iclifts.rta_ic;
    - AF_SHW ([rtca_shw]): the live / stack / image classes and the A-world frames (classes 0 / 2 / 1) are
      RT_iclifts.rta_shw at the A part; the class-5 frames (frames_B) are [rtc_shw_frame5], which is
      MemcpyEvtRtba.rtb_shw_frame5 word for word at ART_C (its RTB_facts helpers frames_B_in / _slot / rtb_frames_align
      / rtb_frames_wr re-proved at ART_C below; none of them reads ART_B's A-frames-empty conjunct).
    The lift needs no AF_SL for these two (Section discard). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep Mem Cells Frame Exec Ceiling.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_m2s.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_consts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_qck.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_memcpyw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_memsetw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_memchrw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_strnlenw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_fs_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_rep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_facts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_release.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_artfacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_icfacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iclifts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift2V.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_rec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_facts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTC_rec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.

(** ** 1. The class-5 frames at ART_C (RTB_facts word for word, ART_C has no A-frames-empty conjunct) *)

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

Lemma rtc_frames5_align : forall (B : rtsB) m f k, ART_C B m -> In (f, k) (frames_B B) ->
  f mod 64 = 0 /\ SEGTOP_A <= f.
Proof.
  intros [S g] m f k H Hin. destruct (frames_B_slot_C (S, g) m f k H Hin) as (-> & (p & Hp & ->)).
  pose proof H as (HA & _). pose proof (fsb_grant S m HA) as G.
  unfold grant_ok in G. unfold FSB_B, frame_addr, fsz in *. cbn [fst] in *.
  change (64 * 2 ^ 5) with 2048. change (5 * 2 ^ 20) with 5242880.
  destruct G as (G0 & G1 & G2 & G3 & G4). split.
  - Z.div_mod_to_equations. lia.
  - destruct G4 as [G4|G4]; [| lia]. exfalso. lia.
Qed.

Lemma rtc_frames5_wr : forall (B : rtsB) m f k, ART_C B m -> In (f, k) (frames_B B) ->
  wr_at asegs m f (fs_size k - 8) /\ wr_at asegs m (shad f) (fs_size k / 8).
Proof.
  intros B m f k H Hin. destruct (frames_B_in_C B m f k H Hin) as (-> & p & Hp & _ & ->).
  pose proof H as (_ & _ & _ & _ & _ & _ & BR). unfold fs5_busy_rep in BR. rewrite Forall_forall in BR.
  destruct (BR p Hp) as ((W0 & W1 & W2) & W3 & _).
  unfold fs_size. change (Z.shiftl 64 (Z.of_nat 5)) with 2048. change (2048 / 8) with 256.
  split; [| exact W3]. split; [exact W0|]. split; [lia|]. intros i Hi. apply W2. lia.
Qed.

(** the frame class at RTC's class-5 part: MemcpyEvtRtba.rtb_shw_frame5 at ART_C *)
Lemma rtc_shw_frame5 : forall (B : rtsB) (m : mem) f k s n, ART_C B m -> In (f, k) (frames_B B) ->
  f <= s -> s + n <= f + fs_size k - 8 -> 1 <= n -> qc_words m s n /\ region_in_mem s n.
Proof.
  intros [S g] m f k s n H Hin H1 H2 Hn.
  pose proof (rtc_frames5_align (S, g) m f k H Hin) as (AL & _).
  pose proof (rtc_frames5_wr (S, g) m f k H Hin) as (_ & WS).
  pose proof H as (HA & _). cbn [fst] in HA.
  destruct (frames_B_in_C (S, g) m f k H Hin) as (-> & p & _ & Hp & Ef).
  assert (FS : fs_size 5 = 2048) by reflexivity.
  rewrite FS in H2, WS. change (2048 / 8) with 256 in WS.
  pose proof (wr_at_stk m (shad f) 256 WS ltac:(lia)) as STK.
  assert (E : shad (f + 2048) = shad f + 256) by (unfold shad; Z.div_mod_to_equations; lia).
  rewrite <- E in STK.
  split.
  - apply (rta_qc_al64 m f (f + 2048) s n STK AL); [clear - AL; Z.div_mod_to_equations; lia| lia| lia| lia].
  - pose proof (fsb_grant S m HA) as G.
    destruct (ART_wf S m HA) as (LO & _).
    assert (W : l_sp0 (lay S) <= sp_window_hi) by (unfold layout_ok in LO; tauto).
    unfold FSB_B, frame_addr, fsz in Ef. cbn [fst] in Ef.
    change (64 * 2 ^ 5) with 2048 in Ef. change (5 * 2 ^ 20) with 5242880 in Ef.
    unfold grant_ok, l_ACEIL in G. destruct G as (G0 & G1 & G2 & G3 & G4).
    destruct G3 as [G3|G3].
    + apply (rta_rim_lo s n (l_FSB (lay S) + 0xb09000)); [lia| lia| exact G3].
    + apply (rta_rim_hi s n (l_FSB (lay S) + 0xb09000) (l_sp0 (lay S))); [lia| lia| lia| exact W].
Qed.

(** ** 2. The lift premises at RTCA *)
Section RtcaLift.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes}.
Context {LAY : layoutA}.
Local Notation RTCA := (@RTCA CE__ AR__ LAY).

Lemma rtca_ART_C : forall (B : rts RTCA) (m : mem), ART RTCA B m -> ART_C B m.
Proof. intros B m H. exact (proj1 H). Qed.

Lemma rtca_ART_A : forall (B : rts RTCA) (m : mem), ART RTCA B m -> ART_A (fst B) m.
Proof. intros B m H. exact (ART_C_A B m (rtca_ART_C B m H)). Qed.

Lemma rtca_ic : forall (B : rts RTCA) (m : mem), ART RTCA B m ->
  icells m /\ icells_ms m /\ icells_mc m /\ icells_sn m /\ m2s_cells m.
Proof. intros B m H. exact (rta_ic (fst B) m (rtca_ART_A B m H)). Qed.

Lemma rtca_shw : forall (B : rts RTCA) (m : mem) p n, ART RTCA B m -> 0 < n ->
  rng_class RTCA B p n -> qc_words m p n /\ region_in_mem p n.
Proof.
  intros B m p n H Hn RC.
  pose proof (rtca_ART_A B m H) as HA.
  destruct RC as [RC|[RC|RC]].
  - apply (rta_shw (fst B) m p n HA Hn). left. exact RC.
  - destruct RC as (f & k & Hin & H1 & H2).
    change (In (f, k) (frames (fst B) ++ frames_B B)) in Hin.
    apply in_app_or in Hin. destruct Hin as [Hin|Hin].
    + apply (rta_shw (fst B) m p n HA Hn). right. left. exists f, k. exact (conj Hin (conj H1 H2)).
    + exact (rtc_shw_frame5 B m f k p n (rtca_ART_C B m H) Hin H1 H2 ltac:(lia)).
  - apply (rta_shw (fst B) m p n HA Hn). right. right. exact RC.
Qed.

(** ** 3. The two V contracts, given       's art_facts RTCA *)
Section WithAF.
Hypothesis AF_CA : art_facts RTCA.

Theorem rtca_asan_memsetV : memset_icontractV RTCA e_asan_memset.
Proof. exact (asan_memset_liftV RTCA AF_CA rip_proof rtca_ic rtca_shw). Qed.

Theorem rtca_asan_memcpyV : memcpy_icontractV RTCA e_asan_memcpy.
Proof. exact (asan_memcpy_liftV RTCA AF_CA rip_proof rtca_ic rtca_shw). Qed.
End WithAF.
End RtcaLift.
