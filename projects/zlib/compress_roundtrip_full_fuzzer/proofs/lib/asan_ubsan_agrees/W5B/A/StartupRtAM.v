(* w5b-carry (          ): A/StartupRtAM.v, from W5A md5                                  *)
(*                    (          s1-2;               split, row "         the startup twin (startup_gzW's), the
   hole, HandoffSTARTM"; rider R2 hole side): the round trip's ASan start-up with main's entry in       's
   W5D/DrvMainA1.STARTM form, the form J r0 fixes (ImplJA s5: A5 at J ends in "realizes c ..", HandoffSTARTM's
   hole premise, per config).
   - [startup_rtAM] / [startup_rtAM_lim] / [startup_rtAM_target]: StartupRtA's top theorems with MAIN at
     HandoffSTARTM.hs_hole_startm's premise: every STARTM machine state, with the start-up's ASan accounting ASTA at
     PMfd fds0 fs relating it to its config, realizes T.  From StartupRtA by HandoffSTARTM.start_startm (START is
     STARTM's conjuncts plus that ASTA), and SpinAlg's srealizes_of_realizes.
   - R2, the hole side: [asta_pmfd_split]: ASTA at PMfd F0 fs0 is ASTA at True (ImplJA's ghost relation GH, with
     Pm := eq ms) plus PMfd F0 fs0 on the config's model.  Its left-to-right half is Lib/RzCPS.AST_conseq's
     weakening with the model facts kept, which A5 needs for MR at the initial model.
   - [startup_rtAM_target_gh]: [startup_rtAM_target] with MAIN in that split form (GH-shaped ASTA at True, and the
     config's fds / fs), the shape JM's consumer at A5 reads. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.World.Tgt_compress_roundtrip_full_fuzzer_both.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Prelim Canon Stdio.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_iodefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_xdefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.PropExec.
Local Instance srm_fx : PropExec.FPState := PropExec.fx0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.SpinAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanInit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_rep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_init.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_init_mem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffRT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.TopA_start.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvMainA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffSTARTM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.StartupRtA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Module DMM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvMainA1.

(** R2, the hole side: the start-up's ASTA at PMfd is ASTA at True plus the model facts. *)
Lemma asta_pmfd_split : forall (RT : rt_sig) (Σ : rts RT) (F0 : list (word * FdEntry)) (fs0 : Fs)
    (Pm : machine_state -> Prop) (c : config),
  ASTA RT Σ (PMfd F0 fs0) Pm c <-> ASTA RT Σ (fun _ => True) Pm c /\ PMfd F0 fs0 (cfg_model c).
Proof.
  intros RT Σ F0 fs0 Pm c. unfold ASTA, AST. split.
  - intros (H1 & H2 & (H3 & H4) & H5). split; [exact (conj H1 (conj H2 (conj (conj H3 I) H5)))| exact H4].
  - intros ((H1 & H2 & (H3 & _) & H5) & H4). exact (conj H1 (conj H2 (conj (conj H3 H4) H5))).
Qed.

(*                     (lps         ): the tops startup_rtAM, startup_rtAM_lim, startup_rtAM_target and
   startup_rtAM_target_gh are REMOVED: they were StartupRtA's removed old-launch tops with MAIN in the STARTM form
   (their only user was StartupRtAH's old tops, also removed).  [asta_pmfd_split] is kept as it was (StartupRtA5's top
   uses it).  The STARTM form over the run's list is HandoffSTARTM.hs_hole_startm_run. *)
