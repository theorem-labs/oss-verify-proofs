(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): A/StartupRtAI.v, from W5A md5                                  *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  AsanUbsan.World.Tgt_compress_roundtrip_full_fuzzer_both.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.MState
  ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Exec Asan.Lib.ImageA Asan.Lib.RzCPS ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim Asan.Spec.Canon
  ubsan_halts.Spec.Stdio.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_iodefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_xdefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.PropExec.
Local Instance sah_fx : Core.PropExec.FPState := Core.PropExec.fx0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.SpinAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AgentLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanAcctImages.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AxSymExec3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AxSymExec3Sound.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AxSymRun3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanPlanCore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanPlan.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanPlanSound.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanPlanSound2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanPlanImages.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanInit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanTablesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanNodesIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanNodesMmA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanNodesMmB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.SumsAsanClose.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanNodesStartX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanNodesStartXAsan.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanSmearA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanHeapSortA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanStartup.
(*                      the certificate is the CONFIG_RSEQ family of          's Db3c (was StartupHSAsan /
   StartupPlanAsan / AsanStartupCert) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanStartupCertRz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.HandoffKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.HandoffStart.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.HandoffImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.HandoffArgv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.HandoffCLX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.HandoffA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_init_mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.HandoffRT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.HandoffLIB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.TopA_start.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.StartupRtACert.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.DrvMainA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.HandoffSTARTM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.StartupRtA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.StartupRtAM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.TopLevel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.

(*                    (          s1,              ): the COUNTS at main's entry, for INV (              's asan_nr)
   fields 11 and 13: eager charge, the total size and the number of the reservation / map entries, read off the
   start-up certificate's hole state (cs_ok's co_eager, co_totsz, co_res, co_maps) and checked against the four hole
   states by vm_compute.  [startup_rtAH_target_tidc] is StartupRtAH.startup_rtAH_target_tid with MAIN also given
   [entry_counts (cfg_model c)] and (             , the budget field) [vm_limit (m_vmmaps (cfg_model c)) =
   SanitizerBudgets.lim_target], the frame's vm_limit part ([APS.mstrip_vm_limit]) at the initial model's limit.  R's / PAB's place (INV fields 5-10) is not here: it is lay Σ's layout_ok, which MAIN
   already has through STARTM's ART (rt_wf). *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.StartupRtAH.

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
   main exists (the Db3c holes are at RtSymsB.s_memset + 0).  Section StartupTC (MAINspTC, topGz_holes_spTC,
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
