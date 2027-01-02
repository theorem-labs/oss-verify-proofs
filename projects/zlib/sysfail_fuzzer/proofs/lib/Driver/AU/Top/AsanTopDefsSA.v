(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Driver.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require SysfailMainStmtAU A_j2pBase A_j2pHeap A_j2pRep1.
Import ListNotations.
Open Scope Z_scope.

Definition RUN_SA `{rc : runConstT} (RESV : list (Z * Z)) :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.runD_zlibSA RESV
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZSTEPSA RESV
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_io)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKDA RESV)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKIA RESV)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKGA RESV)
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerDI.zser_defS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerDI.zser_infS
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerS.ser_gzS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerS.ser_fdS.

Definition progSA `{rc : runConstT} (RESV : list (Z * Z)) (argv : list (list Z)) : Monad.M PStateA Empty_set :=
  Monad.mbind
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SysfailMainStmtAU.amain_modelA RESV (RUN_SA RESV) argv)
    (fun code => Driver.exit_model (Driver.io_S psa_so set_so_psa) code).

Definition s0SA (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) : PStateA :=
  mkPSA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pRep1.jst L) Stdio.stdout_init.

Definition L_startSA (en : ExecEntry) (V : nat -> Z) : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pBase.jL (bv_unsigned (en_sp en)) V
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pHeap.A_J2P_U.

Definition t_startSA `{rc : runConstT} (en : ExecEntry) (inp : ProcInput) (V : nat -> Z)
    : itree node (ITree.Exc.exc (Empty_set * PStateA)) :=
  progSA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pHeap.RESV_of (L_startSA en V))
    (map (map bv_unsigned) (in_argv inp)) (s0SA (L_startSA en V)).

Definition demat (mo : Model) : Model := with_vm_backing (m_vm_lazy mo) [] mo.
