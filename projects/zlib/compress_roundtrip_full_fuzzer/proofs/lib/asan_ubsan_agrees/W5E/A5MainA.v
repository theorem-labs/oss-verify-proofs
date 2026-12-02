(*               (          ): W5E/A5MainA.v from W5D/A5MainA.v, stage md5                                  *)
(** * W5E.A5MainA — A5 (      ,           ): main's per-config step of the ASan top, the AsanRes PICKED PER CONFIG.  NEW.
           's start-up top (StartupRtA5.startup_rtAH_target_tidc5) asks, for every config main sees, a realizes of
    the hole's trace set from main's facts at RTA (STARTM, ASTA, fds0, fs, alloc_top, the frame, the tid, the counts,
    the limit and the class-5 fact).  AsmTopRtJ r7's main_realizesJ gives that realizes at RT := RTBA AR for ONE AR,
    [HTOP] here (its Section hypotheses discharged by their owners under {AR__}).  [a5_main] composes the two: at each
    config it picks AR := AR_main Σ HL (the runtime's own reservations, HL from STARTM's layout invariant) and lifts
    main's entry to RTBA there (RtbArA.startm_rtba, gh_rtba / RtbStartA.gh_rtb).
    The frame FR and the trace sets T stay abstract here, as in AsmTopRtJ.
    r4 (RtbArA r3, the MALLC ceiling link): RTBA is at the Section's ceiling CE__; a5_main derives
    l_ACEIL (lay Σ) <= alloc_ceiling from ASTA and its alloc_top = alloc_ceiling premise (RtbArA.aceil_of_asta) and
    passes it to startm_rtba.  Statement unchanged.
    r5 (RtbArA r4): HTOP quantifies LAY too, and a5_main picks LAY := lay Σ (startm_rtba gives the link there).
    a5_main's statement unchanged. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac ImageA Nodes RzCPS NodesA Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ITree FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Prelim Canon Stdio.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_rep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_rec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvMainA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbStartA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.InvMainGlueA.
Import ListNotations.
Open Scope Z_scope.
Module DMH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvMainA1.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Module IMG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.InvMainGlueA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
(* the ROUND-TRIP image (Lib/ImageA's asegs is the gzio one): as AsmTopRtJ / DrvMainA1 / StartupRtA5 *)
Local Notation asegs := RtImageB.rtb_psegs.

Section A5Main.
Context {CE__ : Ceiling}.
Variables (OUT_rep : stdout_st -> mem -> Prop) (ERR_rep : mem -> Prop) (XENV : mem -> Prop) (LIB : mem -> Prop).
Variable T : ProcInput -> word -> TSet.
Variable FR : config -> ProcInput -> Prop.

(** AsmTopRtJ r8's main_realizesJ at RT := RTBA AR, for every AR (r8: the input first, argv := in_argv inp) *)
Hypothesis HTOP : forall (AR : RMSA.AsanRes) (LAY : layoutA) (inp : ProcInput) (fs : Fs.Fs) (B : rtsB) (usp ap : Z)
    (ms : machine_state) (c : config),
  valid_argv (in_argv inp) -> DMH.STARTM (@RTBA CE__ AR LAY) OUT_rep ERR_rep XENV LIB (in_argv inp) B usp ap ms ->
  GH (@RTBA CE__ AR LAY) B ms c ->
  m_fds (cfg_model c) = fds0 -> m_fs (cfg_model c) = fs -> alloc_top (m_vmmaps (cfg_model c)) <= alloc_ceiling ->
  forall (t : word), FR c inp -> m_tid (cfg_model c) = Some t ->
  realizes asegs c (T inp t).

(** main's step: from main's facts at RTA and the class-5 fact, with AR picked from Σ *)
Theorem a5_main : forall (inp : ProcInput) (t : word) (Σ : rtsA) (usp ap : Z) (ms : machine_state) (c : config),
  valid_argv (in_argv inp) ->
  DMH.STARTM RTA OUT_rep ERR_rep XENV LIB (in_argv inp) Σ usp ap ms -> ASTA RTA Σ (fun _ => True) (eq ms) c ->
  m_fds (cfg_model c) = fds0 -> m_fs (cfg_model c) = in_fs inp ->
  alloc_top (m_vmmaps (cfg_model c)) = alloc_ceiling ->
  FR c inp -> m_tid (cfg_model c) = Some t -> C5_at Σ ms ->
  (* r3 (AF_DRV route (a)): the driver's constant cells at main (       's start-up witness) *)
  drv_consts (ms_mem ms) ->
  realizes asegs c (T inp t).
Proof using CE__ OUT_rep ERR_rep XENV LIB T FR HTOP.
  intros inp t Σ usp ap ms c VA HS HA HFD HFS HTOPEQ HFR HT HC5 HDRV.
  pose proof (startm_layout OUT_rep ERR_rep XENV LIB (in_argv inp) Σ usp ap ms HS) as HL.
  (* r4: the ceiling fact, from ARTM's init_sp equation and HTOPEQ (RtbArA r3's witness) *)
  assert (HAC : l_ACEIL (lay Σ) <= alloc_ceiling) by (apply (aceil_of_asta Σ _ _ c HA); lia).
  (* r5 (RtbArA r4): LAY := lay Σ, the run's own layout *)
  apply (HTOP (IMG.AR_main Σ HL) (lay Σ) inp (in_fs inp) (Σ, fs0_init 5) usp ap ms c VA
           (startm_rtba OUT_rep ERR_rep XENV LIB (in_argv inp) Σ usp ap ms HL HAC HS HC5 HDRV)
           (@gh_rtba _ _ (lay Σ) (Σ, fs0_init 5) ms c (gh_rtb Σ (fs0_init 5) ms c HA)) HFD HFS); [lia | exact HFR | exact HT].
Qed.
End A5Main.
