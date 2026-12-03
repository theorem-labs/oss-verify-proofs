(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import TopLevel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require NodesA ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Driver Prog ModelInv MSafeP RSim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA OwnA J3NstepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.J3 Require Import PhiPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DriverD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require Import AsmBindP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require J3CapSitesSA RunDSA MokGenSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require CanonicalTraces.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require StartModel SanitizedTraces SanitizedModel.
Import ListNotations.
Local Open Scope Z_scope.

Definition run {rc : runConstT} resv sc :=
  DslZlibDSA.runD_zlibSA resv (ZArmsModelSA.ZSTEPSA resv sc)
    (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv) SD SI SG SF.

Definition main {rc : runConstT} resv sc rs argv :=
  DriverD.main_modelD (Driver.io_S psa_so set_so_psa) (amallocD resv) afreeD rs (run resv sc) argv.

Definition program {rc : runConstT} resv sc rs inp :=
  SanitizedTraces.main_and_exit (main resv sc rs (argv_Z (in_argv inp))).

Lemma room_guard nmax n mo : MokGenSA.PhiA_SA nmax n mo -> PhiNR PhiPA n mo.
Proof.
  intros (Hm & Hh & Hs & Hnf & Hnr & _). split; [|exact Hnr].
  split; [exact (NodesA.minvA_minv _ Hm)|]. split; [exact Hh|]. split; [|exact Hnf].
  destruct n; exact (proj1 Hs).
Qed.

Theorem model_traces {rc : runConstT} resv sc rs sb pa img en inp mo nmax :
  valid_entry img en inp -> valid_input_either inp ->
  OWN_A resv J3CapSitesSA.PRIM_CAP_A RunDSA.ALLOC_CAP_A J3CapSitesSA.CNT_CAP_A []
    (StartModel.start_state sb pa) (StartModel.demat mo) ->
  m_fds mo = StartModel.start_fds -> m_fs mo = in_fs inp -> m_cwd mo = in_cwd inp ->
  tglob NodesA.nstepA (MokGenSA.PhiA_SA nmax) (program resv sc rs inp (StartModel.start_state sb pa)) (StartModel.demat mo) ->
  trace_equiv (CanonicalTraces.traces inp en)
    (ITreeAU2.ptraces NodesA.nstepA NodesA.nexitA (program resv sc rs inp (StartModel.start_state sb pa)) (StartModel.demat mo)) /\
  leaves_unreachable_m NodesA.nstepA (program resv sc rs inp (StartModel.start_state sb pa)) (StartModel.demat mo).
Proof.
  intros HE HI OWN FD FS CW ROOM.
  apply (SanitizedTraces.trace_equiv_from_main resv inp (CanonicalTraces.plain_entry en)
    (StartModel.start_state sb pa) (StartModel.demat mo) (main resv sc rs (argv_Z (in_argv inp)))).
  - exact (CanonicalTraces.valid_plain_entry _ _ _ HE).
  - exact HI.
  - apply (SanitizedModel.mains_agree resv sc); [apply argv_Z_short|apply argok_argv_Z]; exact (proj1 HI).
  - split; [exact OWN|]. split; [reflexivity|]. now apply StartModel.io_agreement.
  - eapply tglob_conseqS; [intros; eassumption|apply room_guard|exact ROOM].
Qed.
