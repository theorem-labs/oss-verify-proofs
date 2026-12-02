(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ITreeAU2 TsafeQA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_j2pBase A_j2pHeap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require MainEntry.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokLogicSA MokPrimSA MokRulesSA MokRoomSA MokTopSA MokDrvSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top Require AsanTopDefsSA MokSA MokStartSA MokInvStartSA StartCertificateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require QuantitativeStart DriverWalk GzipPositions ModelOperations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require GzRunsKeepD.
Import ListNotations.
Local Open Scope Z_scope.

Section Entry.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : word -> option byte) (mo : Model).
  #[local] Abbreviation nm := MokRoomSA.NMAX_A.
  #[local] Abbreviation R0 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.MokStartSA.RNG0s en V mo).
  #[local] Abbreviation A0 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.MokStartSA.A0s en V).
  #[local] Abbreviation LL := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.AsanTopDefsSA.L_startSA en V).
  #[local] Abbreviation ranges := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pHeap.RESV_of LL).
  #[local] Abbreviation T0 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.AsanTopDefsSA.t_startSA en inp V).
  #[local] Abbreviation dm := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.AsanTopDefsSA.demat mo).
  Local Opaque MokRoomSA.NMAX_A.

  Lemma initial_walk :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pBase.j2at en inp w V m mo -> ATOP = bv_unsigned (en_sp en) - stack_max_size ->
    valid_input_either inp -> target_alloc_limit <= vm_limit (m_vmmaps mo) ->
    tsafeQ node NodesA.nstepA (MokGenSA.PhiA_SA nm) MokGenSA.fstepS2_SA MokGenSA.alw_stepA_SA
      (ITreeAU2.acct_ok nm) R0 A0 T0 dm
      (eQ (fun _ _ _ _ => exists n : Z, 0 <= n /\ True)).
  Proof.
    intros J AT HI B.
    eapply (DriverWalk.walk_positioned ranges OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_io (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.MokInvStartSA.B6s V) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.MokInvStartSA.L6s
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.MokInvStartSA.B8s V) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.MokInvStartSA.NL0s OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.MokStartSA.A0_PAGES (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.MokInvStartSA.N0s mo) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.MokInvStartSA.Y0s mo)
      GzRunsKeepD.RUN OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_read_stage _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.AsanTopDefsSA.s0SA LL) (fun _ _ _ _ _ _ => True)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.StartCertificateA.room en inp w V m mo J) GzRunsKeepD.RUN_mono GzipPositions.empty_positions (ModelOperations.all _ _ _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.StartCertificateA.room en inp w V m mo J))).
    split; [split; [reflexivity|split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.StartCertificateA.initial en inp w V m mo J AT HI B)|reflexivity]]|].
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pBase.j_mod _ _ _ _ _ _ J) as AM.
    apply QuantitativeStart.open_guard; [exact HI|exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainEntry.am_fds _ _ _ _ AM)|
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainEntry.am_fs _ _ _ _ AM)|exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainEntry.am_cwd _ _ _ _ AM)|exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainEntry.am_chan _ _ _ _ AM)].
  Qed.

  Theorem safe : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.MokSA.MOK_SA en inp w V m mo.
  Proof.
    intros J AT S A HI B SP VP L. exists R0,A0,nm. split.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.MokStartSA.mok_startA_ok; eassumption.
    - eapply MokTopSA.tsafeA2_of_walk; exact (initial_walk J AT HI B).
  Qed.

  Theorem room : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.MokSA.ROOM_SA en inp w V m mo.
  Proof.
    intros J AT S A HI B. exists nm. eapply MokTopSA.tglob_of_walk; exact (initial_walk J AT HI B).
  Qed.
End Entry.
