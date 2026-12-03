From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.World.Tgt_compress_roundtrip_full_fuzzer_asan.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Prelim Canon Stdio.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_iodefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.X_xdefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.PropExec.
Local Instance sah_fx : PropExec.FPState := PropExec.fx0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.SpinAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.AgentLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanAcctImages.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.AxSymExec3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.AxSymExec3Sound.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.AxSymRun3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanCore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlan.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanSound.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanSound2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanImages.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanInit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanTablesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanNodesIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanNodesMmA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanNodesMmB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.SumsAsanClose.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanNodesStartX.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanNodesStartXAsan.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanSmearA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanHeapSortA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanStartup.
(*                      the certificate is the CONFIG_RSEQ family of          's Dba2c-cert (the A twin of Db3c) (was StartupHSAsan /
   StartupPlanAsan / AsanStartupCert) *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanStartupCertRz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.HandoffKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.HandoffStart.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.HandoffImage.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.HandoffArgv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.HandoffCLX.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.HandoffA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_rep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_init.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_init_mem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.HandoffRT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.HandoffLIB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.TopA_start.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.StartupRtACert.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvMainA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.HandoffSTARTM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.StartupRtA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.StartupRtAM.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.TopLevel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.
(* kitfix4 alias stage: Module DMH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvMainA1 expanded *)

(*                    (          s1,              ): the COUNTS at main's entry, for INV (              's asan_nr)
   fields 11 and 13: eager charge, the total size and the number of the reservation / map entries, read off the
   start-up certificate's hole state (cs_ok's co_eager, co_totsz, co_res, co_maps) and checked against the four hole
   states by vm_compute.  [startup_rtAH_target_tidc] is StartupRtAH.startup_rtAH_target_tid with MAIN also given
   [entry_counts (cfg_model c)] and (             , the budget field) [vm_limit (m_vmmaps (cfg_model c)) =
   SanitizerBudgets.lim_target], the frame's vm_limit part ([APS.mstrip_vm_limit]) at the initial model's limit.  R's / PAB's place (INV fields 5-10) is not here: it is lay Σ's layout_ok, which MAIN
   already has through STARTM's ART (rt_wf). *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.StartupRtAH.

(** ** 1. The counts *)

Definition ENTRY_EAGER : Z := 16519168.
Definition ENTRY_TOTSZ : Z := 17729664598016.
Definition ENTRY_MAPS : nat := 18.

(*                     (lps         , the vDSO list form): the run's launch appends the vdso / vvar pair to the
   image's reservations (cs_ok's co_res: vm_reserved = segments_reserved SEGS ++ rx with length rx <= RESX_N and
   sum_sizes rx <= RESX_BYTES; co_totsz adds RESX_BYTES), so the size and count bounds of [entry_counts] carry
   RESX_BYTES / RESX_N (W5D/FrmA.FRm's literal bounds must follow).  [hs_asan_counts] (the per-state check of the old
   certificate) is REMOVED: [cs_ok_entry_counts] now takes the hole state's three counts as premises, and
   StartupRtA5's Section StartupCert takes them per hole state as a hypothesis until a certificate with its holes at
   main exists (the Dba2c-cert (the A twin of Db3c) holes are at RtSymsA.s_memset + 0).  Section StartupTC (MAINspTC, topGz_holes_spTC,
   asan_startup_PHTC_lim) and [startup_rtAH_target_tidc] are REMOVED (old launch; the 7706 form is StartupRtA5's). *)
Definition entry_counts (mo : Model) : Prop :=
  eager_used mo <= ENTRY_EAGER
  /\ sum_sizes (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) <= ENTRY_TOTSZ + RESX_BYTES
  /\ (length (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) <= n_res ASAN_A + RESX_N + ENTRY_MAPS)%nat.

Lemma cs_ok_entry_counts : forall (SINV : env -> (word -> option byte) -> Prop) (argH : env -> word -> bool)
                                  (fs : Fs.Fs) E ch R FULL model,
  a_eager ch <= ENTRY_EAGER -> a_totsz ch <= ENTRY_TOTSZ -> (length (a_maps ch) <= ENTRY_MAPS)%nat ->
  cs_ok ASEGS ASAN_A NX0 AsanInit.LIMIT SINV argH fs E ch R FULL model ->
  entry_counts model.
Proof.
  intros SINV argH fs E ch R FULL model C1 C2 C3 HC.
  split; [|split].
  - pose proof (co_eager _ _ _ _ _ _ _ _ _ _ _ _ HC). lia.
  - pose proof (co_totsz _ _ _ _ _ _ _ _ _ _ _ _ HC). lia.
  - destruct (co_res _ _ _ _ _ _ _ _ _ _ _ _ HC) as (rx & Hres & _ & Hrx & _).
    rewrite length_app, Hres, length_app.
    pose proof asan_res_len as RL. unfold res_len_ok in RL. rewrite RL.
    pose proof (maps_match_length E _ _ (co_maps _ _ _ _ _ _ _ _ _ _ _ _ HC)). lia.
Qed.
