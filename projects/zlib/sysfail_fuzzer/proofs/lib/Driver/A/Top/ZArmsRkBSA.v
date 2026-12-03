(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate Uncompr InflateHead InflateApi2 DeflateApi2 InfBack.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate Uncompr InflateHead InflateApi2 DeflateApi2 InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc StepB RSim RSimProg PTotal.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import EquivD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsFactsR. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLiftKit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLiftKitR. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsFacts12. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsFacts12R. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZWant. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZWantI. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsInf2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsInf2S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsInf3R. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsDef4S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import EquivD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsFactsR. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLiftKit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLiftKitR. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsFacts12. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsFacts12R. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZWant. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZWantI. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsInf2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsInf2S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsInf3R. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsInf5S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader InflateLeave HarnessFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import EquivD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsFactsR. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLiftKit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLiftKitR. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsFacts12. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsFacts12R. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZWant. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZWantI. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsInf2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsInf2S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsInf3R. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsInf6S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate Uncompr InflateHead.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate Uncompr InflateHead.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import EquivD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsFactsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsFactsR. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLiftKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsFacts12 ZLiftKitR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import KillTblSA ZArmsKitkSA ZArmsRkSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsGen.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section RZk4.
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
 
Context {RXcap : list (P1 * P2 * Z) -> Z -> Prop}.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
Context {LROOM : nat -> Z -> Prop}.
Hypothesis HM : forall X n, 0 <= n <= REQMAXD -> RXcap X n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX X) (malloc1 n) (malloc2 n) (QM RX X n).
Variable CL : CapLaws RXcap CAP LROOM.
Hypothesis HF : forall X p q n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX ((p, q, n) :: X)) (free1 p) (free2 q) (fun _ _ => RX X).

#[local] Abbreviation RSDr k := (RSimD.RSD (CAP:=CAPr (CAP:=CAP) (LROOM:=LROOM) k) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
Hypothesis HKgzCk : forall g, GzCloseRunS.gzclose_ok g -> RSimD.RSD (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX (zkillD_gz malloc1 free1 g) (zkillD_gz malloc2 free2 g).
Hypothesis HKgzRk : forall k, 0 <= k -> forall g, GzCloseRunS.gzclose_ok g -> RSDr k (zkillD_gz malloc1 free1 g) (zkillD_gz malloc2 free2 g).
#[local] Abbreviation RSDatZ := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation KILL1 := (z_killS (zkillD_def malloc1 free1) (zkillD_inf malloc1 free1) (zkillD_gz malloc1 free1)).
#[local] Abbreviation KILL2 := (z_killS (zkillD_def malloc2 free2) (zkillD_inf malloc2 free2) (zkillD_gz malloc2 free2)).
#[local] Abbreviation ARMkOT k K := (forall E (w : dstate (P1 * P2) zt zobj) kk, K <= kk -> LROOM (length (d_blocks w)) kk ->
  OKH (d_h w) -> RSDatZ E w (z_stepD_all malloc1 free1 get1 set1 k) (z_stepD_all malloc2 free2 get2 set2 k)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (kk - K) /\ TBLk (d_h w'))).


Local Ltac fsetupZ4kT kf :=
  let H0 := fresh "Hk0" in assert (H0 : 0 <= kf) by lia;
  pose proof (CL_r CL kf H0) as CLr;
  assert (HKk : forall kind p n, Pk p -> RSDr kf (KILL1 kind p n) (KILL2 kind p n))
    by (intros ?kind ?p ?n ?Hp; eapply killZ_RrkT; first [exact H0| eassumption]);
  clear H0.
Local Ltac atompRW4kT :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ ?w (want_def _ _ _ _) (want_def _ _ _ _) _ =>
      let kr := gproom_k in lazymatch goal with HO : OKH (d_h w) |- _ =>
        eapply want_def_RkOT with (k := kr); first [exact HO| eassumption| lia] end
  end.
Local Ltac atomZp4kT :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => Api14.deflateCopy14_m hk ?ds)) _ _ =>
      let kr := gproom_k in
      lazymatch goal with HOI : WOK_def (Some (_, _, _, ds)) |- _ =>
        eapply (zliftZ_RkT step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF) with (K := 5) (k := kr);
          [apply (runN_reqsN _ _ _ _ _ _ (deflateCopy_runN ds (proj1 HOI) (proj2 HOI)))| lia| eassumption| eassumption] end
  end.
Theorem arm12_RkOT : ARMkOT 12%N 10.
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset HXperm HM CL HF HKgzRk.
  intros E0 w0 kk Hkk HR0 HO0. pose proof (TBLk_of_OKH _ HO0) as HT0. pose proof RSimD.Lz_req as HLz. pose proof (killS_HKK step1 Phi1 malloc1 free1) as HKKk.
  cbn [z_stepD_all]. unfold op_def_copy. gpchainRZk atompRW4kT atomZp4kT fsetupZ4kT.
Qed.
End RZk4.

Section RZk5.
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
 
Context {RXcap : list (P1 * P2 * Z) -> Z -> Prop}.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
Context {LROOM : nat -> Z -> Prop}.
Hypothesis HM : forall X n, 0 <= n <= REQMAXD -> RXcap X n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX X) (malloc1 n) (malloc2 n) (QM RX X n).
Variable CL : CapLaws RXcap CAP LROOM.
Hypothesis HF : forall X p q n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX ((p, q, n) :: X)) (free1 p) (free2 q) (fun _ _ => RX X).

#[local] Abbreviation RSD := (RSimD.RSD (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation RSDr k := (RSimD.RSD (CAP:=CAPr (CAP:=CAP) (LROOM:=LROOM) k) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
Hypothesis HKgzCk : forall g, GzCloseRunS.gzclose_ok g -> RSimD.RSD (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX (zkillD_gz malloc1 free1 g) (zkillD_gz malloc2 free2 g).
Hypothesis HKgzRk : forall k, 0 <= k -> forall g, GzCloseRunS.gzclose_ok g -> RSDr k (zkillD_gz malloc1 free1 g) (zkillD_gz malloc2 free2 g).
#[local] Abbreviation RSDatZ := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation KILL1 := (z_killS (zkillD_def malloc1 free1) (zkillD_inf malloc1 free1) (zkillD_gz malloc1 free1)).
#[local] Abbreviation KILL2 := (z_killS (zkillD_def malloc2 free2) (zkillD_inf malloc2 free2) (zkillD_gz malloc2 free2)).
#[local] Abbreviation ARMkT k K := (forall E (w : dstate (P1 * P2) zt zobj) kk, K <= kk -> LROOM (length (d_blocks w)) kk -> TBLk (d_h w) ->
  RSDatZ E w (z_stepD_all malloc1 free1 get1 set1 k) (z_stepD_all malloc2 free2 get2 set2 k)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (kk - K) /\ TBLk (d_h w'))).
#[local] Abbreviation ARMkOT k K := (forall E (w : dstate (P1 * P2) zt zobj) kk, K <= kk -> LROOM (length (d_blocks w)) kk ->
  OKH (d_h w) -> RSDatZ E w (z_stepD_all malloc1 free1 get1 set1 k) (z_stepD_all malloc2 free2 get2 set2 k)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (kk - K) /\ TBLk (d_h w'))).


Local Ltac fsetupZ5kT kf :=
  let H0 := fresh "Hk0" in assert (H0 : 0 <= kf) by lia;
  pose proof (CL_r CL kf H0) as CLr;
  assert (HKk : forall kind p n, Pk p -> RSDr kf (KILL1 kind p n) (KILL2 kind p n))
    by (intros ?kind ?p ?n ?Hp; eapply killZ_RrkT; first [exact H0| eassumption]);
  clear H0.
Local Ltac atompRW5kT :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ ?w (want_inf _ _ _ _) (want_inf _ _ _ _) _ =>
      let kr := gproom_k in lazymatch goal with HO : OKH (d_h w) |- _ =>
        eapply want_inf_RkOT with (k := kr); first [exact HO| eassumption| lia] end
  end.
Local Ltac atomZp5kT :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => if ?b then _ else _)) _ _ => destruct b; atomZp5kT
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => inflateInit2_m _ hk _ _)) _ _ =>
      let kr := gproom_k in eapply (zliftZ_RkT step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF) with (K := 1) (k := kr); [apply inflateInit2_reqs| lia| eassumption| eassumption]
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => inflateBackInit_m hk _ _ _)) _ _ =>
      let kr := gproom_k in eapply (zliftZ_RkT step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF) with (K := 1) (k := kr); [apply inflateBackInit_reqs| lia| eassumption| eassumption]
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => inflateBackEnd_m hk _ _)) _ _ =>
      let kr := gproom_k in eapply (zliftZ_RkT step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF) with (K := 0) (k := kr); [apply inflateBackEnd_reqs| lia| eassumption| eassumption]
  end.
Local Ltac atomZp5ckT :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => Api14.inflateCopy14_m hk ?st)) _ _ =>
      let kr := gproom_k in
      lazymatch goal with HOI : WOK_inf (Some (_, _, ?z, st)) |- _ =>
        eapply (zliftZ_RkT step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF) with (K := 2) (k := kr);
          [apply (runN_reqsN _ _ _ _ _ _ (inflateCopy_runN z st HOI))| lia| eassumption| eassumption] end
  | |- _ => atomZp5kT
  end.
Theorem arm23_RkOT : ARMkOT 23%N 3.
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset HXperm HM CL HF HKgzRk.
  intros E0 w0 kk Hkk HR0 HO0. pose proof (TBLk_of_OKH _ HO0) as HT0. pose proof RSimD.Lz_req as HLz. pose proof (killS_HKK step1 Phi1 malloc1 free1) as HKKk.
  cbn [z_stepD_all]. unfold op_inf_copy. gpchainRZk atompRW5kT atomZp5ckT fsetupZ5kT.
Qed.
Theorem arm24_RkT : ARMkT 24%N 1.
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset HXperm HM CL HF HKgzRk.
  intros E0 w0 kk Hkk HR0 HT0. pose proof RSimD.Lz_req as HLz. pose proof (killS_HKK step1 Phi1 malloc1 free1) as HKKk.
  cbn [z_stepD_all]. unfold op_inf_back.
  gpchainNfZk constr:(6%nat) atomZp5kT fsetupZ5kT.
  all: gpleafNfZk constr:(6%nat) atomZp5kT fsetupZ5kT.
  all: gpleafNZk atomZp5kT fsetupZ5kT.
Qed.
End RZk5.

Section RZk6.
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
Variables (malloc1 : Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M S1 (option P1)) (malloc2 : Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M S2 (option P2)).
Variables (free1 : P1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M S1 unit) (free2 : P2 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M S2 unit).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Hypothesis HXget : forall X s1 mo1 s2 mo2, RX X s1 mo1 s2 mo2 -> get1 s1 = get2 s2.
Hypothesis HXset : forall X s1 mo1 s2 mo2 v, RX X s1 mo1 s2 mo2 -> RX X (set1 v s1) mo1 (set2 v s2) mo2.
Hypothesis HXperm : forall X Y s1 mo1 s2 mo2, Permutation.Permutation X Y -> RX X s1 mo1 s2 mo2 -> RX Y s1 mo1 s2 mo2.
 
Context {RXcap : list (P1 * P2 * Z) -> Z -> Prop}.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
Context {LROOM : nat -> Z -> Prop}.
Hypothesis HM : forall X n, 0 <= n <= REQMAXD -> RXcap X n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX X) (malloc1 n) (malloc2 n) (QM RX X n).
Variable CL : CapLaws RXcap CAP LROOM.
Hypothesis HF : forall X p q n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX ((p, q, n) :: X)) (free1 p) (free2 q) (fun _ _ => RX X).

#[local] Abbreviation RSDr k := (RSimD.RSD (CAP:=CAPr (CAP:=CAP) (LROOM:=LROOM) k) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
Hypothesis HKgzCk : forall g, GzCloseRunS.gzclose_ok g -> RSimD.RSD (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX (zkillD_gz malloc1 free1 g) (zkillD_gz malloc2 free2 g).
Hypothesis HKgzRk : forall k, 0 <= k -> forall g, GzCloseRunS.gzclose_ok g -> RSDr k (zkillD_gz malloc1 free1 g) (zkillD_gz malloc2 free2 g).
#[local] Abbreviation RSDatZ := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation KILL1 := (z_killS (zkillD_def malloc1 free1) (zkillD_inf malloc1 free1) (zkillD_gz malloc1 free1)).
#[local] Abbreviation KILL2 := (z_killS (zkillD_def malloc2 free2) (zkillD_inf malloc2 free2) (zkillD_gz malloc2 free2)).
#[local] Abbreviation ARMkOT k K := (forall E (w : dstate (P1 * P2) zt zobj) kk, K <= kk -> LROOM (length (d_blocks w)) kk ->
  OKH (d_h w) -> RSDatZ E w (z_stepD_all malloc1 free1 get1 set1 k) (z_stepD_all malloc2 free2 get2 set2 k)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (kk - K) /\ TBLk (d_h w'))).
 
Local Ltac fsetupZ6kT kf :=
  let H0 := fresh "Hk0" in assert (H0 : 0 <= kf) by lia;
  pose proof (CL_r CL kf H0) as CLr;
  assert (HKk : forall kind p n, Pk p -> RSDr kf (KILL1 kind p n) (KILL2 kind p n))
    by (intros ?kind ?p ?n ?Hp; eapply killZ_RrkT; first [exact H0| eassumption]);
  clear H0.
Local Ltac atompRW6kT :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ ?w (want_inf _ _ _ _) (want_inf _ _ _ _) _ =>
      let kr := gproom_k in lazymatch goal with HO : OKH (d_h w) |- _ =>
        eapply want_inf_RkOT with (k := kr); first [exact HO| eassumption| lia] end
  end.
Local Ltac atomZp6kT :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => if ?b then _ else _)) _ _ => destruct b; atomZp6kT
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => inflate_hm _ hk ?st ?zc ?fl ?hd)) _ _ =>
      let kr := gproom_k in
      lazymatch goal with HOI : WOK_inf (Some (_, _, _, st)) |- _ =>
        eapply (zliftZ_RkT step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF) with (K := 1) (k := kr);
          [apply (runN_reqsN _ _ _ _ _ _ (inflate_hm_runN st zc fl hd HOI))| lia| eassumption| eassumption] end
  end.
Theorem arm20_RkOT : ARMkOT 20%N 2.
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset HXperm HM CL HF HKgzRk.
  intros E0 w0 kk Hkk HR0 HO0. pose proof (TBLk_of_OKH _ HO0) as HT0. pose proof RSimD.Lz_req as HLz. pose proof (killS_HKK step1 Phi1 malloc1 free1) as HKKk.
  cbn [z_stepD_all]. unfold op_inf_push, note_counters, note_msg, report_ihdr, hd_put_sync, hd_put.
  gpchainRZk atompRW6kT atomZp6kT fsetupZ6kT.
Qed.
End RZk6.

Section R12k.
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
Variables (malloc1 : Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M S1 (option P1)) (malloc2 : Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M S2 (option P2)).
Variables (free1 : P1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M S1 unit) (free2 : P2 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M S2 unit).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Hypothesis HXget : forall X s1 mo1 s2 mo2, RX X s1 mo1 s2 mo2 -> get1 s1 = get2 s2.
Hypothesis HXset : forall X s1 mo1 s2 mo2 v, RX X s1 mo1 s2 mo2 -> RX X (set1 v s1) mo1 (set2 v s2) mo2.
Hypothesis HXperm : forall X Y s1 mo1 s2 mo2, Permutation.Permutation X Y -> RX X s1 mo1 s2 mo2 -> RX Y s1 mo1 s2 mo2.
 
Context {RXcap : list (P1 * P2 * Z) -> Z -> Prop}.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
Context {LROOM : nat -> Z -> Prop}.
Hypothesis HM : forall X n, 0 <= n <= REQMAXD -> RXcap X n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX X) (malloc1 n) (malloc2 n) (QM RX X n).
Variable CL : CapLaws RXcap CAP LROOM.
Hypothesis HF : forall X p q n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX ((p, q, n) :: X)) (free1 p) (free2 q) (fun _ _ => RX X).
Hypothesis LOGC2 : LOGC2_stmt.
Hypothesis LOGU2 : LOGU2_stmt.

#[local] Abbreviation RSD := (RSimD.RSD (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
 
#[local] Abbreviation RSDr k := (RSimD.RSD (CAP:=CAPr (CAP:=CAP) (LROOM:=LROOM) k) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation KILL1 := (z_killS (zkillD_def malloc1 free1) (zkillD_inf malloc1 free1) (zkillD_gz malloc1 free1)).
#[local] Abbreviation KILL2 := (z_killS (zkillD_def malloc2 free2) (zkillD_inf malloc2 free2) (zkillD_gz malloc2 free2)).
Hypothesis HKgzCk : forall g, GzCloseRunS.gzclose_ok g -> RSD (zkillD_gz malloc1 free1 g) (zkillD_gz malloc2 free2 g).
Hypothesis HKgzRk : forall k, 0 <= k -> forall g, GzCloseRunS.gzclose_ok g -> RSDr k (zkillD_gz malloc1 free1 g) (zkillD_gz malloc2 free2 g).
Theorem zliftZC_RkT {A} (K : Z) (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) :
  log_reqsN K req garb m -> forall E (w : dstate (P1 * P2) zt zobj) k, 0 <= K <= k -> LROOM (length (d_blocks w)) k -> TBLk (d_h w) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat (CAP:=CAP) step1 step2 Phi1 Phi2 RX E w
    (@ZHooksS.zliftZC S1 P1 malloc1 free1 A req garb m) (@ZHooksS.zliftZC S2 P2 malloc2 free2 A req garb m)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - K) /\ TBLk (d_h w')).
Proof using HXperm HM CL HF.
  intros HL E w k Hk HR HT. eapply RSimD.RSDat_post.
  - apply (RSDat_hkeep step1 step2 Phi1 Phi2 RX); [hk_gen|].
    exact (zliftZC_Rk step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF K req garb m HL E w k Hk HR).
  - intros w' a1 a2 [[Ha HR'] Hh]. split; [exact Ha|]. split; [exact HR'|]. rewrite Hh. exact HT.
Qed.


Local Ltac fsetup12kT kf :=
  let H0 := fresh "Hk0" in assert (H0 : 0 <= kf) by lia;
  pose proof (CL_r CL kf H0) as CLr;
  assert (HKk : forall kind p n, Pk p -> RSDr kf (KILL1 kind p n) (KILL2 kind p n))
    by (intros ?kind ?p ?n ?Hp; eapply killZ_RrkT; first [exact H0| eassumption]);
  clear H0.
Local Ltac atom12pkT :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksS.zliftZC _ _ _ _ (fun hk => if ?b then _ else _)) _ _ => destruct b; atom12pkT
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksS.zliftZC _ _ _ _ _) (ZHooksS.zliftZC _ _ _ _ _) _ =>
      let kr := gproom_k in
      first [ eapply (zliftZC_RkT 5 _ _ _ (proj1 LOGC2 _ _ _) _ _ kr); [lia| eassumption| eassumption]
            | eapply (zliftZC_RkT 5 _ _ _ (proj1 (LOGC_of_C2 LOGC2) _ _) _ _ kr); [lia| eassumption| eassumption]
            | eapply (zliftZC_RkT 2 _ _ _ (proj1 LOGU2 _ _ _) _ _ kr); [lia| eassumption| eassumption] ]
  end.
Theorem compress_RkT : forall E (w : dstate (P1 * P2) zt zobj) k, 5 <= k -> LROOM (length (d_blocks w)) k -> TBLk (d_h w) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat (CAP:=CAP) step1 step2 Phi1 Phi2 RX E w (opD_compress malloc1 free1 get1 set1) (opD_compress malloc2 free2 get2 set2)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - 5) /\ TBLk (d_h w')).
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset HXperm HM CL HF LOGC2 HKgzRk.
  intros E w k Hk HR HT. pose proof RSimD.Lz_req as HLz. pose proof (killS_HKK step1 Phi1 malloc1 free1) as HKKk.
  unfold opD_compress. gpchainNZk atom12pkT fsetup12kT.
Qed.
Theorem uncompress_RkT : forall E (w : dstate (P1 * P2) zt zobj) k, 2 <= k -> LROOM (length (d_blocks w)) k -> TBLk (d_h w) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat (CAP:=CAP) step1 step2 Phi1 Phi2 RX E w (opD_uncompress malloc1 free1 get1 set1) (opD_uncompress malloc2 free2 get2 set2)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - 2) /\ TBLk (d_h w')).
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset HXperm HM CL HF LOGU2 HKgzRk.
  intros E w k Hk HR HT. pose proof RSimD.Lz_req as HLz. pose proof (killS_HKK step1 Phi1 malloc1 free1) as HKKk.
  unfold opD_uncompress. gpchainNZk atom12pkT fsetup12kT.
Qed.
End R12k.
