(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate Uncompr InflateHead InflateApi2.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate Uncompr InflateHead InflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc StepB RSim RSimProg PTotal.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts DslLogic VmRep DslPrimDFacts DslRunDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD ArmSpec SpinePure RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import EquivD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsFactsR ZLiftKit ZLiftKitR ZArmsFacts12 ZArmsFacts12R ZWant ZWantI ZArmsInf2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsInf2S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsInf3R ZArmsR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import KillTblSA ZArmsKitkSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD ZArmsGen.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section RZk.
Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Hypothesis sub1 : forall n mo r mo' e, ~ nf_node n -> step1 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same1 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step1 n mo r mo e.
Hypothesis io1 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step1 n mo r mo' e.
Hypothesis sub2 : forall n mo r mo' e, ~ nf_node n -> step2 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same2 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step2 n mo r mo e.
Hypothesis io2 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step2 n mo r mo' e.
Variables (get1 : S1 -> stdout_st) (set1 : stdout_st -> S1 -> S1).
Variables (get2 : S2 -> stdout_st) (set2 : stdout_st -> S2 -> S2).
Variables (malloc1 : Z -> Monad.M S1 (option P1)) (malloc2 : Z -> Monad.M S2 (option P2)).
Variables (free1 : P1 -> Monad.M S1 unit) (free2 : P2 -> Monad.M S2 unit).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Hypothesis HXget : forall X s1 mo1 s2 mo2, RX X s1 mo1 s2 mo2 -> get1 s1 = get2 s2.
Hypothesis HXset : forall X s1 mo1 s2 mo2 v, RX X s1 mo1 s2 mo2 -> RX X (set1 v s1) mo1 (set2 v s2) mo2.
Hypothesis HXperm : forall X Y s1 mo1 s2 mo2, Permutation.Permutation X Y -> RX X s1 mo1 s2 mo2 -> RX Y s1 mo1 s2 mo2.
 
Hypothesis HXmodels : forall X s1 mo1 s2 mo2, RX X s1 mo1 s2 mo2 ->
  m_halted mo1 = None /\ m_halted mo2 = None /\ m_fds mo1 = m_fds mo2 /\ m_fs mo1 = m_fs mo2.
 
Context {RXcap : list (P1 * P2 * Z) -> Z -> Prop}.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
Context {LROOM : nat -> Z -> Prop}.
Hypothesis HM : forall X n, 0 <= n <= REQMAXD -> RXcap X n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX X) (malloc1 n) (malloc2 n) (QM RX X n).
Variable CL : CapLaws RXcap CAP LROOM.
Hypothesis HF : forall X p q n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX ((p, q, n) :: X)) (free1 p) (free2 q) (fun _ _ => RX X).

#[local] Abbreviation RSD := (RSimD.RSD (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation RSDr k := (RSimD.RSD (CAP:=CAPr (CAP:=CAP) (LROOM:=LROOM) k) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
Hypothesis HKgzCk : forall g, GzCloseRunS.gzclose_ok g -> RSD (zkillD_gz malloc1 free1 g) (zkillD_gz malloc2 free2 g).
Hypothesis HKgzRk : forall k, 0 <= k -> forall g, GzCloseRunS.gzclose_ok g -> RSDr k (zkillD_gz malloc1 free1 g) (zkillD_gz malloc2 free2 g).
#[local] Abbreviation RSDatZ := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation KILL1 := (z_killS (zkillD_def malloc1 free1) (zkillD_inf malloc1 free1) (zkillD_gz malloc1 free1)).
#[local] Abbreviation KILL2 := (z_killS (zkillD_def malloc2 free2) (zkillD_inf malloc2 free2) (zkillD_gz malloc2 free2)).
#[local] Abbreviation ARMT k := (forall E (w : dstate (P1 * P2) zt zobj), TBLk (d_h w) ->
  RSDatZ E w (z_stepD_all malloc1 free1 get1 set1 k) (z_stepD_all malloc2 free2 get2 set2 k)
    (fun w' a1 a2 => a1 = a2 /\ TBLk (d_h w'))).
#[local] Abbreviation ARMkT k K := (forall E (w : dstate (P1 * P2) zt zobj) kk, K <= kk -> LROOM (length (d_blocks w)) kk -> TBLk (d_h w) ->
  RSDatZ E w (z_stepD_all malloc1 free1 get1 set1 k) (z_stepD_all malloc2 free2 get2 set2 k)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (kk - K) /\ TBLk (d_h w'))).
#[local] Abbreviation ARMkOT k K := (forall E (w : dstate (P1 * P2) zt zobj) kk, K <= kk -> LROOM (length (d_blocks w)) kk ->
  OKH (d_h w) -> RSDatZ E w (z_stepD_all malloc1 free1 get1 set1 k) (z_stepD_all malloc2 free2 get2 set2 k)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (kk - K) /\ TBLk (d_h w'))).
Lemma killZ_RkT kind p n : Pk p -> RSD (KILL1 kind p n) (KILL2 kind p n).
Proof using HXperm CL HF HKgzCk.
  exact (killD_RGk step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm CL HF HKgzCk kind p n).
Qed.
Lemma killZ_RrkT k : 0 <= k -> forall kind p n, Pk p -> RSDr k (KILL1 kind p n) (KILL2 kind p n).
Proof using HXperm CL HF HKgzRk.
  intros Hk. exact (killD_RGk step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm (CL_r CL k Hk) HF (HKgzRk k Hk)).
Qed.


Local Ltac fsetupZkT kf :=
  let H0 := fresh "Hk0" in assert (H0 : 0 <= kf) by lia;
  pose proof (CL_r CL kf H0) as CLr; pose proof (killZ_RrkT kf H0) as HKk; clear H0.
Local Ltac atomZpkT0 :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => if ?b then _ else _)) _ _ => destruct b; atomZpkT0
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => deflateInit2_m hk _ _ _ _ _ _)) _ _ =>
      let kr := gproom_k in eapply (zliftZ_RkT step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF) with (K := 5) (k := kr); [apply deflateInit2_reqs| lia| eassumption| eassumption]
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => inflateInit2_m _ hk _ _)) _ _ =>
      let kr := gproom_k in eapply (zliftZ_RkT step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF) with (K := 1) (k := kr); [apply inflateInit2_reqs| lia| eassumption| eassumption]
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => inflateReset2_m hk _ _ _)) _ _ =>
      let kr := gproom_k in eapply (zliftZ_RkT step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF) with (K := 0) (k := kr); [apply inflateReset2_reqs| lia| eassumption| eassumption]
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => InflateSync.inflateResetH_m hk _ _)) _ _ =>
      let kr := gproom_k in eapply (zliftZ_RkT step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF) with (K := 0) (k := kr); [apply inflateResetH_reqs| lia| eassumption| eassumption]
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => InflateSync.V14.inflateSync_m _ hk _ _)) _ _ =>
      let kr := gproom_k in eapply (zliftZ_RkT step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF) with (K := 0) (k := kr); [apply inflateSync14_reqs| lia| eassumption| eassumption]
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => inflateSetDictionary_m hk ?st ?zc ?d)) _ _ =>
      let kr := gproom_k in
      lazymatch goal with HOI : WOK_inf (Some (_, _, _, st)) |- _ =>
        eapply (zliftZ_RkT step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF) with (K := 1) (k := kr); [apply (inflateSetDictionary_reqs st zc d HOI)| lia| eassumption| eassumption] end
  end.
Local Ltac atompRZkT :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ ?w (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget _ _) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget _ _) _ =>
      let kr := gproom_k in
      lazymatch goal with HO : OKH (d_h w) |- _ =>
        eapply dsl_hget_RkT with (k := kr) (P := fun e => match h_p e with Some o => OIdef.OI_D o | None => True end);
          [exact HO| exact I| eassumption| eassumption] end
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => deflateInit2_m hk ?zc ?l ?me ?wb ?ml ?st)) _ _ =>
      let kr := gproom_k in
      eapply (zliftZ_RkRT step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF 5 _ _ _ _ (deflateInit2_reqs zc l me wb ml st) (runN_R _ _ _ _ _ _ (deflateInit2_runN zc l me wb ml st)) _ _ kr);
        [lia| eassumption| eassumption]
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => inflateInit2_m _ hk ?zc ?wb)) _ _ =>
      let kr := gproom_k in
      eapply (zliftZ_RkRT step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF 1 _ _ _ _ (inflateInit2_reqs zc wb) (runN_R _ _ _ _ _ _ (inflateInit2_runN zc wb)) _ _ kr);
        [lia| eassumption| eassumption]
  end.
Lemma want_def_RkT : forall E (w : dstate (P1 * P2) zt zobj) k, 5 <= k -> LROOM (length (d_blocks w)) k -> TBLk (d_h w) ->
  RSDatZ E w (want_def malloc1 free1 get1 set1) (want_def malloc2 free2 get2 set2) (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - 5) /\ TBLk (d_h w')).
Proof.
  intros E w k Hk HR HT. pose proof RSimD.Lz_req as HLz. pose proof (killS_HKK step1 Phi1 malloc1 free1) as HKKk.
  unfold want_def. gpchainNZk atomZpkT0 fsetupZkT.
Qed.
Lemma want_inf_RkT : forall E (w : dstate (P1 * P2) zt zobj) k, 1 <= k -> LROOM (length (d_blocks w)) k -> TBLk (d_h w) ->
  RSDatZ E w (want_inf malloc1 free1 get1 set1) (want_inf malloc2 free2 get2 set2) (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - 1) /\ TBLk (d_h w')).
Proof.
  intros E w k Hk HR HT. pose proof RSimD.Lz_req as HLz. pose proof (killS_HKK step1 Phi1 malloc1 free1) as HKKk.
  unfold want_inf. gpchainNZk atomZpkT0 fsetupZkT.
Qed.
Lemma want_def_RkOT : forall E (w : dstate (P1 * P2) zt zobj) k, 5 <= k -> LROOM (length (d_blocks w)) k -> OKH (d_h w) -> TBLk (d_h w) ->
  RSDatZ E w (want_def malloc1 free1 get1 set1) (want_def malloc2 free2 get2 set2)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - 5) /\ WOK_def a1 /\ TBLk (d_h w')).
Proof.
  intros E w k Hk HR HO HT. pose proof RSimD.Lz_req as HLz. pose proof (killS_HKK step1 Phi1 malloc1 free1) as HKKk.
  unfold want_def. gpchainRZk atompRZkT atomZpkT0 fsetupZkT.
Qed.
Lemma want_inf_RkOT : forall E (w : dstate (P1 * P2) zt zobj) k, 1 <= k -> LROOM (length (d_blocks w)) k -> OKH (d_h w) -> TBLk (d_h w) ->
  RSDatZ E w (want_inf malloc1 free1 get1 set1) (want_inf malloc2 free2 get2 set2)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - 1) /\ WOK_inf a1 /\ TBLk (d_h w')).
Proof.
  intros E w k Hk HR HO HT. pose proof RSimD.Lz_req as HLz. pose proof (killS_HKK step1 Phi1 malloc1 free1) as HKKk.
  unfold want_inf. gpchainRZk atompRZkT atomZpkT0 fsetupZkT.
Qed.
 
Local Ltac atomZpkT :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (want_def _ _ _ _) (want_def _ _ _ _) _ =>
      let kr := gproom_k in eapply (want_def_RkT _ _ kr); [lia| eassumption| eassumption]
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (want_inf _ _ _ _) (want_inf _ _ _ _) _ =>
      let kr := gproom_k in eapply (want_inf_RkT _ _ kr); [lia| eassumption| eassumption]
  | |- _ => atomZpkT0
  end.
Local Ltac atompRWkT :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ ?w (want_def _ _ _ _) (want_def _ _ _ _) _ =>
      let kr := gproom_k in lazymatch goal with HO : OKH (d_h w) |- _ =>
        eapply (want_def_RkOT _ _ kr); [lia| eassumption| exact HO| eassumption] end
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ ?w (want_inf _ _ _ _) (want_inf _ _ _ _) _ =>
      let kr := gproom_k in lazymatch goal with HO : OKH (d_h w) |- _ =>
        eapply (want_inf_RkOT _ _ kr); [lia| eassumption| exact HO| eassumption] end
  end.
Local Ltac armZkT := intros ?E0 ?w0 ?kk ?Hkk ?HR0 ?HT0; pose proof RSimD.Lz_req as HLz;
  pose proof (killS_HKK step1 Phi1 malloc1 free1) as HKKk; cbn [z_stepD_all].
Theorem arm0_RgT : ARMT 0%N.
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset HXperm CL HF HKgzCk.
  intros E0 w0 HT0. pose proof RSimD.Lz_req as HLz. pose proof killZ_RkT as HKk. pose proof (killS_HKK step1 Phi1 malloc1 free1) as HKKk.
  cbn [z_stepD_all]. unfold op_info_r2. grchain_withKT fatomK.
Qed.
Theorem arm25_RgT : ARMT 25%N.
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset HXperm CL HF HKgzCk.
  intros E0 w0 HT0. pose proof RSimD.Lz_req as HLz. pose proof killZ_RkT as HKk. pose proof (killS_HKK step1 Phi1 malloc1 free1) as HKKk.
  cbn [z_stepD_all]. unfold op_end. grchain_withKT fatomK.
Qed.
Theorem arm7_RkT : ARMkT 7%N 5.
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset HXperm HM CL HF HKgzRk.
  armZkT. unfold op_def_getdict_r2. gpchainNZk atomZpkT fsetupZkT.
Qed.
Theorem arm11_RkT : ARMkT 11%N 5.
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset HXperm HM CL HF HKgzRk.
  armZkT. unfold op_def_query. gpchainNZk atomZpkT fsetupZkT.
Qed.
Theorem arm5_RkT : ARMkT 5%N 5.
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset HXperm HM CL HF HKgzRk.
  armZkT. unfold op_def_tune. gpchainNZk atomZpkT fsetupZkT.
Qed.
Theorem arm13_RkT : ARMkT 13%N 5.
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset HXperm HM CL HF HKgzRk.
  armZkT. unfold op_def_reset_r2. gpchainNZk atomZpkT fsetupZkT.
Qed.
Theorem arm4_RkT : ARMkT 4%N 5.
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset HXperm HM CL HF HKgzRk.
  armZkT. unfold op_def_params_r2, note_msg. gpchainNZk atomZpkT fsetupZkT.
Qed.
Theorem arm6_RkT : ARMkT 6%N 5.
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset HXperm HM CL HF HKgzRk.
  armZkT. unfold op_def_setdict. gpchainNZk atomZpkT fsetupZkT.
Qed.
Theorem arm10_RkT : ARMkT 10%N 5.
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset HXperm HM CL HF HKgzRk.
  armZkT. unfold op_def_push_r2, note_msg, note_counters. gpchainNZk atomZpkT fsetupZkT.
Qed.
Theorem arm8_RkT : ARMkT 8%N 5.
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset HXperm HM CL HF HKgzRk.
  armZkT. unfold op_def_header, hd_new.
   
  gpchainNfZk constr:(5%nat) atomZpkT fsetupZkT.
  all: gpleafNfZk constr:(5%nat) atomZpkT fsetupZkT.
  all: gpleafNfZk constr:(5%nat) atomZpkT fsetupZkT.
  all: gpleafNfZk constr:(5%nat) atomZpkT fsetupZkT.
  all: gpleafNfZk constr:(5%nat) atomZpkT fsetupZkT.
  all: gpleafNfZk constr:(5%nat) atomZpkT fsetupZkT.
  all: gpleafNfZk constr:(5%nat) atomZpkT fsetupZkT.
  all: gpleafNfZk constr:(5%nat) atomZpkT fsetupZkT.
  all: gpleafNfZk constr:(5%nat) atomZpkT fsetupZkT.
  all: gpleafNfZk constr:(5%nat) atomZpkT fsetupZkT.
  all: gpleafNfZk constr:(5%nat) atomZpkT fsetupZkT.
  all: gpleafNfZk constr:(5%nat) atomZpkT fsetupZkT.
  all: gpleafNfZk constr:(5%nat) atomZpkT fsetupZkT.
  all: gpleafNZk atomZpkT fsetupZkT.
Qed.
Theorem arm3_RkT : ARMkT 3%N 5.
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset HXperm HM CL HF HKgzRk.
  armZkT. unfold op_def_new, note_msg. gpchainNZk atomZpkT fsetupZkT.
Qed.
Theorem arm14_RkT : ARMkT 14%N 1.
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset HXperm HM CL HF HKgzRk.
  armZkT. unfold op_inf_new, note_msg. gpchainNZk atomZpkT fsetupZkT.
Qed.
Theorem arm15_RkT : ARMkT 15%N 1.
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset HXperm HM CL HF HKgzRk.
  armZkT. unfold op_inf_reset_r2. gpchainNZk atomZpkT fsetupZkT.
Qed.
Theorem arm16_RkOT : ARMkOT 16%N 2.
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset HXperm HM CL HF HKgzRk.
  intros E0 w0 kk Hkk HR0 HO0. pose proof (TBLk_of_OKH _ HO0) as HT0. pose proof RSimD.Lz_req as HLz. pose proof (killS_HKK step1 Phi1 malloc1 free1) as HKKk.
  cbn [z_stepD_all]. unfold op_inf_setdict, note_msg. gpchainRZk atompRWkT atomZpkT fsetupZkT.
Qed.
Theorem arm17_RkT : ARMkT 17%N 1.
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset HXperm HM CL HF HKgzRk.
  armZkT. unfold op_inf_getdict. gpchainNZk atomZpkT fsetupZkT.
Qed.
Theorem arm19_RkT : ARMkT 19%N 1.
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset HXperm HM CL HF HKgzRk.
  armZkT. unfold op_inf_prime. gpchainNZk atomZpkT fsetupZkT.
Qed.
Theorem arm21_RkT : ARMkT 21%N 1.
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset HXperm HM CL HF HKgzRk.
  armZkT. unfold op_inf_query_r2. gpchainNZk atomZpkT fsetupZkT.
Qed.
Theorem arm9_RkT : ARMkT 9%N 5.
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset HXperm HM CL HF HKgzRk.
  armZkT. unfold op_def_prime. gpchainNZk atomZpkT fsetupZkT.
Qed.
Theorem arm18_RkT : ARMkT 18%N 1.
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset HXperm HM CL HF HKgzRk.
  armZkT. unfold op_inf_header, hd_new, ib_put, hd_put.
   
  gpchainNfZk constr:(5%nat) atomZpkT fsetupZkT.
  all: gpleafNfZk constr:(5%nat) atomZpkT fsetupZkT.
  all: gpleafNfZk constr:(5%nat) atomZpkT fsetupZkT.
  all: gpleafNfZk constr:(5%nat) atomZpkT fsetupZkT.
  all: gpleafNfZk constr:(5%nat) atomZpkT fsetupZkT.
  all: gpleafNfZk constr:(5%nat) atomZpkT fsetupZkT.
  all: gpleafNfZk constr:(5%nat) atomZpkT fsetupZkT.
  all: gpleafNfZk constr:(5%nat) atomZpkT fsetupZkT.
  all: gpleafNfZk constr:(5%nat) atomZpkT fsetupZkT.
  all: gpleafNfZk constr:(5%nat) atomZpkT fsetupZkT.
  all: gpleafNfZk constr:(5%nat) atomZpkT fsetupZkT.
  all: gpleafNfZk constr:(5%nat) atomZpkT fsetupZkT.
  all: gpleafNfZk constr:(5%nat) atomZpkT fsetupZkT.
  all: gpleafNZk atomZpkT fsetupZkT.
Qed.
Theorem arm22_RkT : ARMkT 22%N 1.
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset HXperm HM CL HF HKgzRk.
  armZkT. unfold op_inf_sync_r2, note_msg. gpchainNZk atomZpkT fsetupZkT.
Qed.
End RZk.
