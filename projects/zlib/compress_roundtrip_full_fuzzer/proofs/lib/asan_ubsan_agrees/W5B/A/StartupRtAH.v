(* w5b-carry (          ): A/StartupRtAH.v, from W5A md5                                  *)
(*                    (                           main_realizesJ needs the HA bound at main's config): the round
   trip's ASan start-up with main's entry in       's STARTM form AND the address-space top at main's config:
   [alloc_top (m_vmmaps (cfg_model c)) = alloc_ceiling (ceiling_of_sp sp)] for the entry's sp, the equation
   TopLevel.mo0_alloc_top_ceiling states at the initial model.
   - The start-up never moves it: alloc_top is vm_init_sp - stack_max_size (lps State), and every certificate hole
     state has vm_init_sp = the entry sp (HandoffA.hsa_sp0, from cs_ok's co_isp and SINV0).
   - [hs_hole_startm_sp]: HandoffSTARTM.hs_hole_startm whose premise also gets vm_init_sp = sp at the hole config.
   - [asan_startup_PH] / [asan_startup_PH_lim]: StartupRtA's asan_startup_P / _lim, word for word except that MAIN is
     a premise after the entry (it is needed only at the entry's sp) and carries that fact.
   - [startup_rtAH_target]: the top, MAIN in startup_rtAM_target_gh's split form (STARTM, ASTA at True, the
     config's fds / fs) plus the alloc_top equation.
                      (          s1,                      s3), the start-up FRAME: [startup_rtAH_target_fr] also hands
   MAIN [mstrip (cfg_model c) = mstrip (TopLevel.mo0 ..)]: main's model has the initial model's fds state, I/O, file
   system state, limits and clock, and its process state once the tid is overwritten (APS.mstrip_parts). It comes
   from check_sound's frame (the certificate's nodes keep mstrip; holes_stmtF), via [hs_hole_startm_spm],
   [topGz_holes_spF] and [asan_startup_PHF_lim]; [startup_rtAH_target] and [asan_startup_PH_lim] now follow from them. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.World.Tgt_compress_roundtrip_full_fuzzer_both.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS Ceiling.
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
Local Instance sah_fx : PropExec.FPState := PropExec.fx0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.SpinAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AgentLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanAcctImages.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AxSymExec3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AxSymExec3Sound.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AxSymRun3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanPlanCore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanPlan.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanPlanSound.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanPlanSound2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanPlanImages.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanInit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanTablesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanNodesIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanNodesMmA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanNodesMmB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.SumsAsanClose.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanNodesStartX.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanNodesStartXAsan.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanSmearA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanHeapSortA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanStartup.
(*                      the certificate is the CONFIG_RSEQ family of          's Db3c (was StartupHSAsan /
   StartupPlanAsan / AsanStartupCert) *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanStartupCertRz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffStart.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffImage.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffArgv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffCLX.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_rep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_init.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_init_mem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffRT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffLIB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.TopA_start.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.StartupRtACert.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvMainA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffSTARTM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.StartupRtA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.StartupRtAM.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.TopLevel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.
Module DMH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvMainA1.


(*                     (lps         ): Section StartH (hs_hole_startm_sp, hs_hole_startm_spm), Section StartupH
   (MAINsp, topGz_holes_sp, MAINspF, MAINspF_of, topGz_holes_spF, asan_startup_PHF_lim, asan_startup_PH_lim), the
   old-launch part of Section StartupT (MAINspT, topGz_holes_spT, asan_startup_PHT_lim) and the tops
   startup_rtAH_target_fr, startup_rtAH_target, startup_rtAH_target_tid are REMOVED: stated on the old launch
   (SINV0 / argH0 over ph sp rdraw brk0 argv envp uid hw, Hfit, START without cwd, the start-up over the image list)
   and proved through lemmas lps          no longer has.  Their only users were StartupRtAI's old tops (removed).
   Kept as they were: [HOLEST] (StartupRtA5 uses it) and [mstrip_proc_eq].  The 7706 forms over the run's list are
   StartupRtA5's Sections StartH5 / StartupCert. *)

(** ** 2b. (                  ,           s2, tid (b)) The composition with a trace set PER TID: lps picks the tid at
    set_tid, so the run's set is the union, over the tids lps may pick ([tid_ok]), of main's set at that tid. *)

Section StartupT.
  Variable T : word -> TSet.
  Hypothesis T_NIL : forall t, T t [].

  (** the hole sets: at a set tid, main's set there; before set_tid, the union *)
  Definition HOLEST : nat -> env -> option word -> Fs.Fs -> TSet :=
    fun _ _ ot _ => match ot with
                    | Some t => t_or_nil (T t)
                    | None => fun tr => exists t, tid_ok t /\ t_or_nil (T t) tr
                    end.
End StartupT.

(** The frame with equal tids gives equal process states (for       's strip_eq: with [m_tid (cfg_model c) = Some t]
    and [m_tid (with_tid t mo0) = Some t], the frame's [mstrip] equation becomes every field equal). *)
Lemma mstrip_proc_eq : forall m m0, mstrip m = mstrip m0 -> m_tid m = m_tid m0 -> m_proc m = m_proc m0.
Proof.
  intros m m0 H Ht. destruct (mstrip_parts _ _ H) as (_ & _ & _ & _ & _ & Hp). specialize (Hp (Z_to_bv 64 0)).
  destruct m as [fd vm io fs p lim tm], m0 as [fd' vm' io' fs' p' lim' tm'].
  destruct p, p'. unfold m_tid in Ht. cbn in Ht |- *. cbv in Hp. inversion Hp. subst. reflexivity.
Qed.
