(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState SysAbsentOk GzBoundS GzBoundS_proof GzGrowS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzGrowS_proof GzGrowW_proof GzqS GzqM GzCloseOI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzGrowArmsS GzGrowArmsS_proof GzGrowArmsW_proof GzGrowArmsPf_proof
     ArmsGzqS ArmsGz4951S GzCloseArmS GzPutArmsS GzWriteArmS GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzPrintfRunPf GzSeekM.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio PState KEv ModelInv
  LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ByteFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ZArmsGenS ZArmsGenS48 ZArmsModelS ZArmsModelSD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef LibInvD BudKeepD EaKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import GzEaOpsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require GzRunsKeepD GzRunsKeepRd.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require BudKeepC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require DriverWalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DriverGzipSlots.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section PositionTable.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation DS := (dstate aptr zt zobj).
  #[local] Abbreviation MDP := (DslMonad.MD PStateA aptr zt zobj).
  #[local] Abbreviation KHT := GzEaOpsD.KH.
  #[local] Abbreviation KH0 := BudKeepD.KH.
  #[local] Abbreviation KHQ := EaKeepD.KHQ.
  #[local] Abbreviation dm := (amallocD resv).
  #[local] Abbreviation KILLP := (z_killS (zkillD_def (St:=PStateA) dm afreeD) (zkillD_inf dm afreeD) (zkillD_gz dm afreeD)).
  #[local] Abbreviation runU := GzBoundS.gz_runU.
  #[local] Abbreviation RUN := GzRunsKeepD.RUN.
  #[local] Abbreviation QRU := GzRunsKeepD.QRU.
Lemma KHT_of_KH0 : forall (Hh : list (handle zobj) -> Prop) {A} (m : MDP A), KH0 m -> KHT Hh m.
Proof. exact (@DriverGzipSlots.KHT_of_KH0). Qed.

Section KillSites.
  Variable Hh : list (handle zobj) -> Prop.
  Variable G : GzStateS.gzst -> Prop.
  Hypothesis Hh_set : forall h i e, Hh h -> (forall g, h_p e = Some (ZO_gz g) -> G g) -> Hh (set_nthN i h e).

  Lemma KHg_hclear : forall slot, KHT Hh (dsl_hclear (St:=PStateA) KILLP slot).
  Proof. exact (DriverGzipSlots.KHg_hclear resv Hh G Hh_set). Qed.

  Lemma KHg_hput : forall (L : dsl_limits) kind p n, (forall g, p = Some (ZO_gz g) -> G g) ->
    KHT Hh (dsl_hput (St:=PStateA) L KILLP kind p n).
  Proof. exact (DriverGzipSlots.KHg_hput resv Hh G Hh_set). Qed.

  Lemma KHg_hdrop : forall (L : dsl_limits) kind, KHT Hh (dsl_hdrop (St:=PStateA) L KILLP kind).
  Proof. exact (DriverGzipSlots.KHg_hdrop resv Hh G Hh_set). Qed.
End KillSites.

Lemma KH_RUN_hclear : forall s slot, KHT (RUN s) (dsl_hclear (St:=PStateA) KILLP slot).
Proof. intros s. exact (KHg_hclear (RUN s) (runU s) (GzRunsKeepD.RUN_set s)). Qed.
Lemma KH_RUN_hput : forall s (L : dsl_limits) kind p n, (forall g, p = Some (ZO_gz g) -> runU s g) ->
  KHT (RUN s) (dsl_hput (St:=PStateA) L KILLP kind p n).
Proof. intros s. exact (KHg_hput (RUN s) (runU s) (GzRunsKeepD.RUN_set s)). Qed.
Lemma KH_RUN_hdrop : forall s (L : dsl_limits) kind, KHT (RUN s) (dsl_hdrop (St:=PStateA) L KILLP kind).
Proof. intros s. exact (KHg_hdrop (RUN s) (runU s) (GzRunsKeepD.RUN_set s)). Qed.
  Lemma low k s sc : (k<=34)%N -> KHT (RUN s) (DriverWalk.arm resv sc k).
  Proof. exact (DriverGzipSlots.low resv sc (runU s) k). Qed.
End PositionTable.
