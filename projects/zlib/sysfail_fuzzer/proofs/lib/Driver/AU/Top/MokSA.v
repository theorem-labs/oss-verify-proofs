(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem ITree Nodes RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require RSim AsanCtrl StepB.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import AcctCore ExecF ITreeAU2 MmXfer NodesA TsafeQA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_j2pBase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_j2pMain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokGenSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top Require AsanTopDefsSA.
Import ListNotations.
Open Scope Z_scope.

Section MokSA.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : word -> option byte) (mo : Model).
  #[local] Abbreviation usp := (bv_unsigned (en_sp en)).
  #[local] Abbreviation LL := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.AsanTopDefsSA.L_startSA en V).
  #[local] Abbreviation T0 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.AsanTopDefsSA.t_startSA en inp V).
  #[local] Abbreviation DM := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.AsanTopDefsSA.demat mo).

  Definition mok_startSA (RNG0 : footprint) (A0 : alw) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pMain.j2p_fp RNG0 usp LL (in_argv inp) (in_envp inp)
      (ed_top (en_draw en)) (in_execfn inp)
    /\ (forall p, In p (m_vm_materialized mo) -> A0 p)
    /\ minvA DM.

  Definition MOK_SA : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pBase.j2at en inp w V m mo ->
    ATOP = usp - stack_max_size -> SECRET = entry_secret en ->
    valid_argv (in_argv inp) ->
    valid_input_either inp ->
    target_alloc_limit <= vm_limit (m_vmmaps mo) ->
    valid_sp (en_sp en) -> valid_envp (in_envp inp) ->
    entry_launch_ok_va Sv48 (mkEntry (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en)) inp ->
    exists (RNG0 : footprint) (A0 : alw) (NMAX : nat),
      mok_startSA RNG0 A0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokGenSA.tsafeA2_SA NMAX RNG0 A0 T0 DM.

  Definition ROOM_SA : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pBase.j2at en inp w V m mo ->
    ATOP = usp - stack_max_size -> SECRET = entry_secret en ->
    valid_argv (in_argv inp) ->
    valid_input_either inp ->
    target_alloc_limit <= vm_limit (m_vmmaps mo) ->
    exists NMAX : nat, RSim.tglob nstepA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokGenSA.PhiA_SA NMAX) T0 DM.
End MokSA.
