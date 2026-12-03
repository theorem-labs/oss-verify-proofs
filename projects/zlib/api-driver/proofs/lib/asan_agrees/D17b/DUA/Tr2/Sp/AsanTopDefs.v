(* The ASan side's program from main's entry, ONE START at a time. Definitions only, so the top theorems cite the same terms:
   - [progA RESV argv]: cli.c's main over the ASan program state (A_mainStmt.amain_modelA at the instance's actions, with the
     model's serializers ZArmsModel.ZSD / ZSI, the ones the arm statements use), then exit with its code (Driver.exit_model);
   - [s0A L]: the program state at main's entry: the allocator's initial state at the start-up layout L (A_j2pRep1.jst) and
     stdout untouched;
   - [t_start en inp V]: that program at the layout built from the start-up variables V (A_j2pBase.jL usp V A_J2P_U), with
     RESV := A_j2pHeap.RESV_of of it, as an itree;
   - [demat mo]: the kernel model with no page materialized (ITreeAU2.mrel's abstract side). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Driver.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mainStmt A_j2pBase A_j2pHeap A_j2pRep1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZArmsModel.   (* r2: progA's serializers (no Import) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpMachI3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ZArmsD ZArmsGen DslZlibD DslZlibDA.
Import ListNotations.
Open Scope Z_scope.

(** the whole program at side 2 from main's entry: cli.c's main, then exit with its code *)
Definition progA `{rc : runConstT} (RESV : list (Z * Z)) (argv : list (list Z)) : Monad.M PStateA Empty_set :=
  Monad.mbind
    (A_mainStmt.amain_modelA RESV (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa)
       (zkillD_def (amallocD RESV) afreeD) (zkillD_inf (amallocD RESV) afreeD)
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ZArmsModel.ZSD OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ZArmsModel.ZSI
       argv)
    (fun code => Driver.exit_model (Driver.io_S psa_so set_so_psa) code).

(** the model state at main's entry *)
Definition s0A (L : ABase.alayout) : PStateA := mkPSA (A_j2pRep1.jst L) Stdio.stdout_init.

(** the layout J2-P builds from the start-up variables V, and its reserved ranges *)
Definition L_start (en : ExecEntry) (V : nat -> Z) : ABase.alayout :=
  A_j2pBase.jL (bv_unsigned (en_sp en)) V A_j2pHeap.A_J2P_U.

(** ONE START's program, as the itree side 2 runs *)
Definition t_start `{rc : runConstT} (en : ExecEntry) (inp : ProcInput) (V : nat -> Z)
    : itree node (ITree.Exc.exc (Empty_set * PStateA)) :=
  progA (A_j2pHeap.RESV_of (L_start en V)) (map (map bv_unsigned) (in_argv inp)) (s0A (L_start en V)).

(** the kernel model with no page materialized *)
Definition demat (mo : Model) : Model := with_vm_backing (m_vm_lazy mo) [] mo.
