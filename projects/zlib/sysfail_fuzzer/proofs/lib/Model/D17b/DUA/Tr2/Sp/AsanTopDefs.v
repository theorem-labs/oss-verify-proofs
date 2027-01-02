(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Driver.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A_mainStmt A_j2pBase A_j2pHeap A_j2pRep1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require ZArmsModel.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import ASpMachI3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZArmsD ZArmsGen DslZlibD DslZlibDA.
Import ListNotations.
Open Scope Z_scope.

 
Definition progA `{rc : runConstT} (RESV : list (Z * Z)) (argv : list (list Z)) : Monad.M PStateA Empty_set :=
  Monad.mbind
    (A_mainStmt.amain_modelA RESV (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa)
       (zkillD_def (amallocD RESV) afreeD) (zkillD_inf (amallocD RESV) afreeD)
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec.ZArmsModel.ZSD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec.ZArmsModel.ZSI
       argv)
    (fun code => Driver.exit_model (Driver.io_S psa_so set_so_psa) code).

 
Definition s0A (L : ABase.alayout) : PStateA := mkPSA (A_j2pRep1.jst L) Stdio.stdout_init.

 
Definition L_start (en : ExecEntry) (V : nat -> Z) : ABase.alayout :=
  A_j2pBase.jL (bv_unsigned (en_sp en)) V A_j2pHeap.A_J2P_U.

 
Definition t_start `{rc : runConstT} (en : ExecEntry) (inp : ProcInput) (V : nat -> Z)
    : itree node (ITree.Exc.exc (Empty_set * PStateA)) :=
  progA (A_j2pHeap.RESV_of (L_start en V)) (map (map bv_unsigned) (in_argv inp)) (s0A (L_start en V)).

 
Definition demat (mo : Model) : Model := with_vm_backing (m_vm_lazy mo) [] mo.
