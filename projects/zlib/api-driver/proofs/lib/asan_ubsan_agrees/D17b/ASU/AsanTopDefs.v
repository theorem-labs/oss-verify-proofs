From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Driver.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mainStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require A_j2pBase A_j2pHeap A_j2pRep1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen DslZlibD DslZlibDA.
Import ListNotations.
Open Scope Z_scope.

Definition progA `{rc : runConstT} (RESV : list (Z * Z)) (argv : list (list Z)) : Monad.M PStateA Empty_set :=
  Monad.mbind
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mainStmt.amain_modelA RESV (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa)
       (zkillD_def (amallocD RESV) afreeD) (zkillD_inf (amallocD RESV) afreeD)
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZArmsModel.ZSD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZArmsModel.ZSI
       argv)
    (fun code => Driver.exit_model (Driver.io_S psa_so set_so_psa) code).

Definition s0A (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) : PStateA := mkPSA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.A_j2pRep1.jst L) Stdio.stdout_init.

Definition L_start (en : ExecEntry) (V : nat -> Z) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.A_j2pBase.jL (bv_unsigned (en_sp en)) V OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.A_j2pHeap.A_J2P_U.

Definition t_start `{rc : runConstT} (en : ExecEntry) (inp : ProcInput) (V : nat -> Z)
    : itree node (ITree.Exc.exc (Empty_set * PStateA)) :=
  progA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.A_j2pHeap.RESV_of (L_start en V)) (map (map bv_unsigned) (in_argv inp)) (s0A (L_start en V)).

Definition demat (mo : Model) : Model := with_vm_backing (m_vm_lazy mo) [] mo.
