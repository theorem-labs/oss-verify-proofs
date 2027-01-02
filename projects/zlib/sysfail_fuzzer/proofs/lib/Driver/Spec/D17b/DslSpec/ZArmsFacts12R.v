(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate Uncompr InflateHead.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate Uncompr InflateHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc StepB RSim RSimProg PTotal.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import EquivD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsFactsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsFactsR. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLiftKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsFacts12 ZLiftKitR.

 
 
 
Section R12.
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


Hypothesis HKgzC : forall g, RSD (zkillD_gz malloc1 free1 g) (zkillD_gz malloc2 free2 g).
Hypothesis HKgzR : forall k, 0 <= k -> forall g, RSDr k (zkillD_gz malloc1 free1 g) (zkillD_gz malloc2 free2 g).

 
Lemma zliftD_reqRk {A} K (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) :
  log_reqsN K req garb m -> forall E (w : dstate (P1 * P2) zt zobj) k, 0 <= K <= k -> LROOM (length (d_blocks w)) k ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat (CAP:=CAP) step1 step2 Phi1 Phi2 RX E w (ZHooksD.zliftD malloc1 free1 req garb m) (ZHooksD.zliftD malloc2 free2 req garb m)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - K)).
Proof. exact (zliftD_Rk step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF K req garb m). Qed.



Theorem zliftZC_Rb {A} (K : Z) (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) :
  log_reqsN K req garb m ->
  forall E (w : dstate (P1 * P2) zt zobj) c, 0 <= c -> LROOM (length (d_blocks w)) (K + c) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat (CAP:=CAP) step1 step2 Phi1 Phi2 RX E w
    (@ZHooksS.zliftZC S1 P1 malloc1 free1 A req garb m) (@ZHooksS.zliftZC S2 P2 malloc2 free2 A req garb m)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) c).
Proof using HXperm HM CL HF.
  intros Hreq E w c Hc HR0. unfold ZHooksS.zliftZC. apply RSDat_getD_bind. autorewrite with rdmap.
  destruct (m (hooksD req garb) (mkG (d_alloc_n w) (d_sched32 w) (d_cfg w) [])) as [[a g]| | |] eqn:Hm; try apply RSDat_unr.
  destruct (Hreq _ _ _ _ _ Hm) as [Hok Hk].
  eapply RSDat_bind.
  { apply (replayD_Rb step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF (rev (zg_log g))
             ltac:(apply Forall_rev; exact Hok) E w c Hc).
    rewrite nZA_rev. eapply CL.(cl_LROOM_mono); [| exact HR0]. lia. }
  intros w' a1 a2 [_ HR1].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat.
  destruct (ZHooksS.has_deny (zg_log g)).
  - set (f := fun d : dstate (P1 * P2) zt zobj =>
                sd_t (sd_alloc_n d (zg_tick g)) (zt_set_errno (d_t (sd_alloc_n d (zg_tick g))) ENOMEM)).
    apply (rsim_extm _ _ _ _ _ _ (mret (a, dmap fst (f w'))) _ (mret (a, dmap snd (f w'))));
      [intros s; reflexivity| intros s; reflexivity|].
    apply rsim_ret. intros s1 mo1 s2 mo2 HR. exists (f w'). cbn [Datatypes.fst Datatypes.snd].
    splits; [reflexivity| exact HR1| reflexivity| reflexivity| exact HR].
  - set (f := fun d : dstate (P1 * P2) zt zobj => sd_alloc_n d (zg_tick g)).
    apply (rsim_extm _ _ _ _ _ _ (mret (a, dmap fst (f w'))) _ (mret (a, dmap snd (f w'))));
      [intros s; reflexivity| intros s; reflexivity|].
    apply rsim_ret. intros s1 mo1 s2 mo2 HR. exists (f w'). cbn [Datatypes.fst Datatypes.snd].
    splits; [reflexivity| exact HR1| reflexivity| reflexivity| exact HR].
Qed.
 
Theorem zliftZC_Rk {A} (K : Z) (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) :
  log_reqsN K req garb m -> forall E (w : dstate (P1 * P2) zt zobj) k, 0 <= K <= k -> LROOM (length (d_blocks w)) k ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat (CAP:=CAP) step1 step2 Phi1 Phi2 RX E w
    (@ZHooksS.zliftZC S1 P1 malloc1 free1 A req garb m) (@ZHooksS.zliftZC S2 P2 malloc2 free2 A req garb m)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - K)).
Proof using HXperm HM CL HF.
  intros Hq E w k Hk HR. apply (zliftZC_Rb K req garb m Hq E w (k - K)); [lia|].
  eapply CL.(cl_LROOM_mono); [| exact HR]. lia.
Qed.

 
Lemma killD_R kind p n : RSD (KILL1 kind p n) (KILL2 kind p n).
Proof. exact (killD_RG step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm CL HF HKgzC kind p n). Qed.
Lemma killD_Rr k : 0 <= k -> forall kind p n, RSDr k (KILL1 kind p n) (KILL2 kind p n).
Proof.
  intros Hk. exact (killD_RG step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm (CL_r CL k Hk) HF (HKgzR k Hk)).
Qed.

Ltac atom12 :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hput _ _ _ _ _) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hput _ _ _ _ _) _ => eapply dsl_hput_R; hyps
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (stageD _ _) (stageD _ _) _ => eapply stageD_R; hyps
  | |- _ => gratom_prim
  end.

Lemma keepD_R kind p : RSD (keepD malloc1 free1 kind p) (keepD malloc2 free2 kind p).
Proof.
  pose proof RSimD.Lz_req as HLz. pose proof killD_R as HK.
  unfold keepD. destruct p as [|b p']; [apply RSD_ret'|]. grsolve_with atom12.
Qed.
Lemma keepD_Rr k : 0 <= k -> forall kind p, RSDr k (keepD malloc1 free1 kind p) (keepD malloc2 free2 kind p).
Proof.
  intros Hk kind p. pose proof RSimD.Lz_req as HLz. pose proof (CL_r CL k Hk) as CLr. pose proof (killD_Rr k Hk) as HK.
  unfold keepD. destruct p as [|b p']; [apply RSD_ret'|]. grsolve_with atom12.
Qed.

Ltac atom12k :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (keepD _ _ _ _) (keepD _ _ _ _) _ => first [apply keepD_R| apply keepD_Rr; lia]
  | |- _ => atom12
  end.
 
Ltac atom12p :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksS.zliftZC _ _ _ _ (fun hk => if ?b then _ else _)) _ _ => destruct b; atom12p
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksS.zliftZC _ _ _ _ _) (ZHooksS.zliftZC _ _ _ _ _) _ =>
      let k := gproom_k in
      first [ eapply (zliftZC_Rk 5 _ _ _ (proj1 LOGC2 _ _ _) _ _ k); [lia| eassumption]
            | eapply (zliftZC_Rk 5 _ _ _ (proj1 (LOGC_of_C2 LOGC2) _ _) _ _ k); [lia| eassumption]
            | eapply (zliftZC_Rk 2 _ _ _ (proj1 LOGU2 _ _ _) _ _ k); [lia| eassumption] ]
  end.
Ltac fsetup12 k := pose proof (CL_r CL k ltac:(lia)) as CLr; pose proof (killD_Rr k ltac:(lia)) as HK.

 
Theorem compress_Rk : forall E (w : dstate (P1 * P2) zt zobj) k, 5 <= k -> LROOM (length (d_blocks w)) k ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat (CAP:=CAP) step1 step2 Phi1 Phi2 RX E w (opD_compress malloc1 free1 get1 set1) (opD_compress malloc2 free2 get2 set2)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - 5)).
Proof. intros E w k Hk HR. pose proof RSimD.Lz_req as HLz. unfold opD_compress. gpchain atom12p fsetup12 atom12k. Qed.
Theorem uncompress_Rk : forall E (w : dstate (P1 * P2) zt zobj) k, 2 <= k -> LROOM (length (d_blocks w)) k ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat (CAP:=CAP) step1 step2 Phi1 Phi2 RX E w (opD_uncompress malloc1 free1 get1 set1) (opD_uncompress malloc2 free2 get2 set2)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - 2)).
Proof. intros E w k Hk HR. pose proof RSimD.Lz_req as HLz. unfold opD_uncompress. gpchain atom12p fsetup12 atom12k. Qed.
End R12.
