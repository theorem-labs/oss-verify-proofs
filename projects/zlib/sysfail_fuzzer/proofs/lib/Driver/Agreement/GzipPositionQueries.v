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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require Import GzipPositionLogic GzipPositionTable.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require GzipPositionRange.
Section Queries.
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
Ltac ru_hget :=
  eapply dT_bind; [apply RU_hget|
    let w := fresh "w" in intros w; apply dT_pre_constR; let Fw := fresh "Fw" in intros Fw].
Ltac ru_end := cbv beta iota; apply RU_of_KHT; kh_tac.
Ltac ru_tail := apply RU_tail; kh_tac.

Lemma KRG_46 : forall s, 1 <= s <= GzipPositionRange.limit ->
  dT (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) (@GzPutArmsS.op_gz_putc PStateA aptr dm afreeD psa_so set_so_psa)
     (fun _ d => RUN s (d_h d)).
Proof.
  intros s Hs. unfold GzPutArmsS.op_gz_putc, GzPutArmsS.gz_of, znote, DslPrimD.ret. ru_hget.
  eapply dT_bind; [apply KQ_of_KHS, KHS_u16| intros c]. cbv zeta.
  destruct w as [[slot e]|]; [| ru_end].
  destruct (h_p e) as [o|] eqn:He; [destruct o|]; try solve [ru_end]. cbv beta iota.
  destruct (Fw slot e _ eq_refl He) as [Hg HO]. destruct (GzRunsKeepD.RU_entry _ HO) as [Hen Hwh].
  eapply dT_bind; [apply (RU_lift_grow resv s 1 g _ snd); [| exact (GzRunsKeepD.RU_step_small 1 ltac:(lia)) | lia | exact Hg]| intros [r g1]].
  { intros gh a gh' Hw E.
    exact (GzGrowW_proof.gzputc_grow g _ c gh a gh' Hen (GzipPositionRange.before s g Hs Hg) Hwh Hw E). }
  apply dT_pre_constR. intros E1. cbn [snd] in E1.
  eapply dT_bind; [unfold GzPutArmsS.gz_hstore, DslPrimD.modify; apply RU_set_gz; exact E1| intros ?].
  ru_tail.
Qed.

Lemma KRG_49 : forall s, 1 <= s <= GzipPositionRange.limit ->
  dT (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) (@ArmsGz4951S.op_gz_flush PStateA aptr dm afreeD psa_so set_so_psa)
     (fun _ d => RUN s (d_h d)).
Proof.
  intros s Hs. unfold ArmsGz4951S.op_gz_flush, znote, DslPrimD.ret. ru_hget.
  eapply dT_bind; [apply KQ_of_KHS, KHS_choice| intros c]. cbv zeta.
  destruct w as [[slot e]|]; [| ru_end]. cbv beta iota.
  destruct (h_p e) as [o|] eqn:He; [destruct o|]; try solve [ru_end]. cbv beta iota.
  destruct (Fw slot e _ eq_refl He) as [Hg HO]. destruct (GzRunsKeepD.RU_entry _ HO) as [Hen Hwh].
  eapply dT_bind; [apply (RU_lift_grow resv s 0 g _ snd); [| exact (GzRunsKeepD.RU_step_small 0 ltac:(lia)) | lia | exact Hg]| intros [r g1]].
  { intros gh a gh' Hw E.
    exact (GzGrowW_proof.gzflush_grow g _ gh a gh' Hen (GzipPositionRange.before s g Hs Hg) Hwh Hw E). }
  apply dT_pre_constR. intros E1. cbn [snd] in E1.
  eapply dT_bind; [apply RU_hstore; exact E1| intros ?].
  ru_tail.
Qed.

Lemma KRG_51 : forall s, 1 <= s <= GzipPositionRange.limit ->
  dT (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) (@ArmsGz4951S.op_gz_rewind PStateA aptr dm afreeD psa_so set_so_psa)
     (fun _ d => RUN s (d_h d)).
Proof.
  intros s Hs. unfold ArmsGz4951S.op_gz_rewind, znote, DslPrimD.ret. ru_hget. cbv zeta.
  destruct w as [[slot e]|]; [| ru_end]. cbv beta iota.
  destruct (h_p e) as [o|] eqn:He; [destruct o|]; try solve [ru_end]. cbv beta iota.
  destruct (Fw slot e _ eq_refl He) as [Hg HO]. destruct (GzRunsKeepD.RU_entry _ HO) as [Hen _].
  eapply dT_bind; [apply (RU_lift_grow resv s 0 g _ snd); [| exact (GzRunsKeepD.RU_step_small 0 ltac:(lia)) | lia | exact Hg]| intros [r g1]].
  { intros gh a gh' Hw E. exact (GzGrowS_proof.gzrewind_grow g gh a gh' Hen E). }
  apply dT_pre_constR. intros E1. cbn [snd] in E1.
  eapply dT_bind; [apply RU_hstore; exact E1| intros ?].
  ru_tail.
Qed.

Lemma KRG_52 : forall s, KHT (RUN (s - 1)) (@ArmsGzqS.op_gz_tell PStateA aptr psa_so set_so_psa).
Proof. intros s. unfold ArmsGzqS.op_gz_tell, ArmsGzqS.gzq_handle, znote, zreport, DslPrimD.ret. kh_tac. Qed.
Lemma KRG_54 : forall s, KHT (RUN (s - 1)) (@ArmsGzqS.op_gz_eof PStateA aptr psa_so set_so_psa).
Proof. intros s. unfold ArmsGzqS.op_gz_eof, ArmsGzqS.gzq_handle, znote, zreport, DslPrimD.ret. kh_tac. Qed.
Lemma KRG_57 : forall s, KHT (RUN (s - 1)) (@ArmsGzqS.op_gz_error PStateA aptr psa_so set_so_psa).
Proof. intros s. unfold ArmsGzqS.op_gz_error, ArmsGzqS.gzq_handle, znote, zreport, DslPrimD.ret. kh_tac. Qed.

Lemma KRG_53 : forall s, KHT (RUN (s - 1)) (@ArmsGzqS.op_gz_offset PStateA aptr dm afreeD psa_so set_so_psa).
Proof.
  intros s. unfold ArmsGzqS.op_gz_offset, znote, DslPrimD.ret.
  apply KH_bind; [unfold ArmsGzqS.gzq_handle, DslPrimD.ret; kh_tac| intros h].
  destruct h as [[[slot n] g]|]; [| apply KH_ret].
  apply KH_bind; [| intros r; kh_tac].
  destruct (GzqS.gz_valid g); [apply KHT_of_KH0, BudKeepD.KH_zliftS| apply KH_ret].
Qed.

Lemma KRG_55 : forall s, 1 <= s <= GzipPositionRange.limit ->
  dT (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) (@ArmsGzqS.op_gz_direct PStateA aptr dm afreeD psa_so set_so_psa)
     (fun _ d => RUN s (d_h d)).
Proof.
  intros s Hs. unfold ArmsGzqS.op_gz_direct, znote, DslPrimD.ret.
  eapply dT_bind; [apply RU_gzq_handle| intros h]. apply dT_pre_constR. intros Fh.
  destruct h as [[[slot n] g]|]; [| ru_end].
  destruct (Fh slot n g eq_refl) as [Hg HO]. destruct (GzRunsKeepD.RU_entry _ HO) as [Hen _].
  eapply dT_bind; [apply (RU_lift_grow resv s GzGrowS.GZ_B2 g _ snd);
                     [| exact GzGrowArmsW_proof.gz_direct_arm_cap | lia | exact Hg]
                  | intros [r g1]].
  { intros gh a gh' Hw E.
    exact (GzGrowS_proof.gzdirect_grow g gh a gh' Hen (GzipPositionRange.before s g Hs Hg) Hw E). }
  apply dT_pre_constR. intros E1. cbn [snd] in E1.
  eapply dT_bind; [apply RU_hstore; exact E1| intros ?].
  ru_tail.
Qed.

Lemma KRG_56 : forall s, 1 <= s <= GzipPositionRange.limit ->
  dT (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) (@ArmsGzqS.op_gz_clearerr PStateA aptr dm afreeD psa_so set_so_psa)
     (fun _ d => RUN s (d_h d)).
Proof.
  intros s Hs. unfold ArmsGzqS.op_gz_clearerr, znote, DslPrimD.ret.
  eapply dT_bind; [apply RU_gzq_handle| intros h]. apply dT_pre_constR. intros Fh.
  destruct h as [[[slot n] g]|]; [| ru_end].
  destruct (Fh slot n g eq_refl) as [Hg _].
  eapply dT_bind; [apply (RU_lift_grow resv s 0 g _ (fun g' => g')); [| exact (GzRunsKeepD.RU_step_small 0 ltac:(lia)) | lia | exact Hg]| intros g1].
  { intros gh a gh' Hw E. exact (GzRunsKeepD.gzclearerr_grow g gh a gh' E). }
  apply dT_pre_constR. intros E1. cbv beta in E1.
  eapply dT_bind; [apply RU_hstore; exact E1| intros ?].
  ru_tail.
Qed.

Lemma KRG_58 : forall s, KHT (RUN (s - 1)) (@GzCloseArmS.op_gz_close PStateA aptr dm afreeD psa_so set_so_psa).
Proof.
  intros s. unfold GzCloseArmS.op_gz_close, znote, DslPrimD.ret.
  apply KH_bind; [apply KH_of_KHS, KHS_hget| intros w]. apply KH_bind; [apply KH_of_KHS, KHS_choice| intros v]. cbv zeta.
  destruct w as [[slot e]|]; [| apply KH_ret]. cbv beta iota.
  destruct (h_p e) as [o|]; [destruct o|]; try apply KH_ret. cbv beta iota.
  apply KH_bind; [| intros r].
  { unfold GzCloseArmS.gzc_call, DslPrimD.ret.
    repeat first [apply KHT_of_KH0, BudKeepD.KH_zliftS | apply KH_ret | apply KH_if]. }
  apply KH_bind; [| intros _; kh_tac].
  apply KH_if; [| apply KH_ret].
  unfold DslZlibS.forget_slot, DslPrimD.modify. apply KH_modify. intros d H.
  apply RUN_sd_h_set. apply GzRunsKeepD.RUN_set_nongz; [exact H|]. intros g' Hg'. cbn in Hg'. discriminate Hg'.
Qed.

End Queries.
