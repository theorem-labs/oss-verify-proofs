(*               (          ): W5E/MemcpyEvtRtba.v from W5D/MemcpyEvtRtba.v, stage md5                                  *)
(** * W5E.MemcpyEvtRtba — MCPY at RT := RTBA (       ,           ,          ).  NEW.
    [memcpy_evtA_RTBA : memcpy_evtA (@RTBA CE__ AR__ LAY)],       's A5InstA slot MCPY, by MemcpyEvtA.memcpy_evt_lift at
    RT := RTBA with its four premises:
    - AF: g-residue's RtbaSlotsA.AF_RTBA (over RtbArA with the drv conjunct: memcpy's ART' comes from af_frame, so
      the AF_DRV frame line is inside AF_RTBA);
    - RIP: R_isPoisoned.rip_proof;
    - AF_IC ([rtba_ic]): ART RTBA -> ART RTB (art_rtba_rtb) -> ART_A of the A part -> RT_iclifts.rta_ic;
    - AF_SHW ([rtba_shw]): the live / stack / image classes are RT_iclifts.rta_shw at the A part (the same
      disjunct, by conversion); the frame class is NEW ([rtb_shw_frame5]): RTBA's frames are the busy CLASS-5 frames
      (frames_B), whose shadow is writable (RTB_facts.rtb_frames_wr), so readable under ART_A (RT_facts.wr_at_stk),
      and 64-aligned (rtb_frames_align), so RT_icfacts.rta_qc_al64 gives qc_words; region_in_mem from the fake
      stack's grant (fsb_grant) and the layout's stack window. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_icfacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iclifts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_rec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_facts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvContractsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MemcpyEvtA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.

(** the frame class at RTB: a busy class-5 frame's checked range has readable shadow words and lies in memory *)
Lemma rtb_shw_frame5 : forall (B : rts RTB) (m : mem) f k s n, ART RTB B m -> In (f, k) (rt_frames RTB B) ->
  f <= s -> s + n <= f + fs_size k - 8 -> 1 <= n -> qc_words m s n /\ region_in_mem s n.
Proof.
  intros [S g] m f k s n H Hin H1 H2 Hn.
  pose proof (rtb_frames_align (S, g) m f k H Hin) as (AL & _).
  pose proof (rtb_frames_wr (S, g) m f k H Hin) as (_ & WS).
  pose proof H as (HA & _). cbn [fst] in HA.
  destruct (frames_B_in (S, g) m f k H Hin) as (-> & p & _ & Hp & Ef).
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

Section MRtba.
(*        TEST COPY (RtbArA r3, the MALLC ceiling link): RTBA is at a ceiling;        's text otherwise *)
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes}.
(*        TEST COPY r2 (RtbArA r4): and at the run's layout LAY *)
Context {LAY : layoutA}.

Lemma rtba_ART_A : forall (B : rts (@RTBA CE__ AR__ LAY)) (m : mem), ART (@RTBA CE__ AR__ LAY) B m -> ART_A (fst B) m.
Proof. intros B m H. pose proof (art_rtba_rtb B m H) as (HA & _). exact HA. Qed.

Lemma rtba_ic : forall (B : rts (@RTBA CE__ AR__ LAY)) (m : mem), ART (@RTBA CE__ AR__ LAY) B m ->
  icells m /\ icells_ms m /\ icells_mc m /\ icells_sn m /\ m2s_cells m.
Proof. intros B m H. exact (rta_ic (fst B) m (rtba_ART_A B m H)). Qed.

Lemma rtba_shw : forall (B : rts (@RTBA CE__ AR__ LAY)) (m : mem) p n, ART (@RTBA CE__ AR__ LAY) B m -> 0 < n ->
  rng_class (@RTBA CE__ AR__ LAY) B p n -> qc_words m p n /\ region_in_mem p n.
Proof.
  intros B m p n H Hn RC.
  pose proof (rtba_ART_A B m H) as HA.
  destruct RC as [RC|[RC|RC]].
  - apply (rta_shw (fst B) m p n HA Hn). left. exact RC.
  - destruct RC as (f & k & Hin & H1 & H2).
    exact (rtb_shw_frame5 B m f k p n (art_rtba_rtb B m H) Hin H1 H2 ltac:(lia)).
  - apply (rta_shw (fst B) m p n HA Hn). right. right. exact RC.
Qed.

Theorem memcpy_evtA_RTBA : memcpy_evtA (@RTBA CE__ AR__ LAY).
Proof.
  exact (memcpy_evt_lift (@RTBA CE__ AR__ LAY) (@AF_RTBA CE__ AR__ LAY) rip_proof rtba_ic rtba_shw).
Qed.

End MRtba.
