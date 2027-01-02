(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzCloseRunS GzCloseRunNoWfPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Pf.ArmI Require ZKillPendT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require PendingPrefix PendingEnd PendingGzip GrantTransport.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA ImplAKit.
Local Open Scope Z_scope.

Section Pending.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  Variable nb : list (N * (AsanCtrl.aptr * Z)).
  #[local] Abbreviation MDA := (DslMonad.MD PStateA AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).

  Lemma transport {A} (m : MDA A) d s RNG post ms :
    ZKillPendT.teq (m (PendingPrefix.addnb nb d) s)
      (mbind (m d) (fun r => mret (PendingPrefix.liftnb nb r)) s) ->
    implMDA RNG (m d) s (fun r st ranges ms' => post (PendingPrefix.liftnb nb r) st ranges ms') ms ->
    implMDA RNG (m (PendingPrefix.addnb nb d)) s post ms.
  Proof.
    intros Eq run. assert (append : implMDA RNG (mbind (m d) (fun r => mret (PendingPrefix.liftnb nb r))) s post ms).
    { eapply implMDA_bind; [exact run|]. intros. apply implMDA_ret, evtF_done. assumption. }
    unfold implMDA in append |- *. eapply GrantTransport.equivalent_execution;
      [eapply ZKillPendT.teq_sym; exact Eq|exact append].
  Qed.

  Lemma deflate z ds d s RNG post ms :
    Forall (fun b => ~ In b (map fst nb)) (LibRepA.def_blksA ds) ->
    let kill := ZArmsModelSA.ZKDA resv z ds in
    implMDA RNG (kill d) s (fun r st ranges ms' => post (PendingPrefix.liftnb nb r) st ranges ms') ms ->
    implMDA RNG (kill (PendingPrefix.addnb nb d)) s post ms.
  Proof. intros disjoint kill run. eapply transport; [|exact run]. exact (PendingEnd.zkillD_def_pend_okT (amallocD resv) afreeD nb z ds disjoint d s). Qed.

  Lemma inflate z iz d s RNG post ms :
    Forall (fun b => ~ In b (map fst nb)) (LibRepA.inf_blksA iz) ->
    let kill := ZArmsModelSA.ZKIA resv z iz in
    implMDA RNG (kill d) s (fun r st ranges ms' => post (PendingPrefix.liftnb nb r) st ranges ms') ms ->
    implMDA RNG (kill (PendingPrefix.addnb nb d)) s post ms.
  Proof. intros disjoint kill run. eapply transport; [|exact run]. exact (PendingEnd.zkillD_inf_pend_okT (amallocD resv) afreeD nb z iz disjoint d s). Qed.

  Lemma gzip g d s RNG post ms : GzCloseRunS.gzclose_ok g ->
    Forall (fun b => ~ In b (map fst nb)) (GzStateS.gz_blks g) -> PendingGzip.gzP nb d ->
    let kill := ZArmsModelSA.ZKGA resv g in
    implMDA RNG (kill d) s (fun r st ranges ms' => post (PendingPrefix.liftnb nb r) st ranges ms') ms ->
    implMDA RNG (kill (PendingPrefix.addnb nb d)) s post ms.
  Proof.
    intros ok disjoint bounds kill run. eapply transport; [|exact run].
    exact (PendingGzip.zkillD_gz_pend_okT_on (amallocD resv) afreeD nb GzCloseRunNoWfPf.gzclose_run_nowf_pf g ok disjoint d s bounds).
  Qed.
End Pending.
