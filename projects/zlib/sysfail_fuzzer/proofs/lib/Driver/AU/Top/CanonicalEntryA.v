(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import TopLevel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import CanonicalTraces.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require SysfailMainStmtAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ITreeAU2 TsafeQA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_j2pBase A_j2pHeap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require MainEntry.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top Require AsanTopDefsSA MokSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require StartAU StartRanges StartModel ModelProgram SanitizedTraces.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad Driver Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DriverD.
Import ListNotations.
Local Open Scope Z_scope.

Section Entry.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : word -> option byte) (mo : Model).
  #[local] Abbreviation LL := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.AsanTopDefsSA.L_startSA en V).
  #[local] Abbreviation ranges := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pHeap.RESV_of LL).
  #[local] Abbreviation T0 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.AsanTopDefsSA.t_startSA en inp V).
  #[local] Abbreviation dm := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.AsanTopDefsSA.demat mo).
  #[local] Abbreviation P0 := (ModelProgram.program ranges OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_io
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SysfailMainStmtAU.A_READ_STAGE inp
      (StartModel.start_state (StartRanges.space_beg V) (StartRanges.ptr_array V))).
  Local Opaque Monad.mbind DriverD.main_modelD Driver.exit_model.
  Lemma tree : T0 = P0.
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.AsanTopDefsSA.t_startSA, ModelProgram.program,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.AsanTopDefsSA.progSA, SanitizedTraces.main_and_exit,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SysfailMainStmtAU.amain_modelA, ModelProgram.main.
    reflexivity.
  Qed.
  Lemma owner_ranges : ranges = StartAU.ranges V.
  Proof. reflexivity. Qed.
  Theorem traces img : valid_entry img en inp -> valid_input_either inp ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pBase.j2at en inp w V m mo ->
    ATOP = bv_unsigned (en_sp en) - stack_max_size -> SECRET = entry_secret en ->
    target_alloc_limit <= vm_limit (m_vmmaps mo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.MokSA.ROOM_SA en inp w V m mo ->
    trace_equiv (CanonicalTraces.traces inp en) (ITreeAU2.ptraces NodesA.nstepA NodesA.nexitA T0 dm) /\
    leaves_unreachable_m NodesA.nstepA T0 dm.
  Proof.
    intros E I J A S B Room.
    destruct (Room J A S (proj1 I) I B) as [n R].
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pBase.j_mod _ _ _ _ _ _ J) as Entry.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pBase.j_pf _ _ _ _ _ _ J) as PF. apply Forall_app in PF as [PF _].
    pose proof (StartAU.owned en inp mo V (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pBase.j_V _ _ _ _ _ _ J) PF Entry A I) as O.
    rewrite tree in R |- *.
    eapply (ModelProgram.model_traces ranges OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_io
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SysfailMainStmtAU.A_READ_STAGE (StartRanges.space_beg V) (StartRanges.ptr_array V) img en inp mo n E I).
    - rewrite owner_ranges. exact O.
    - exact (MainEntry.am_fds _ _ _ _ Entry).
    - exact (MainEntry.am_fs _ _ _ _ Entry).
    - exact (MainEntry.am_cwd _ _ _ _ Entry).
    - exact R.
  Qed.
End Entry.
