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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import KillTblSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD ZArmsGen.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

 
Section KeepK.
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
#[local] Abbreviation RSDatZ := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation KILL1 := (z_killS (zkillD_def malloc1 free1) (zkillD_inf malloc1 free1) (zkillD_gz malloc1 free1)).
#[local] Abbreviation KILL2 := (z_killS (zkillD_def malloc2 free2) (zkillD_inf malloc2 free2) (zkillD_gz malloc2 free2)).
Hypothesis HKk : forall kind p n, Pk p ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSD (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX (KILL1 kind p n) (KILL2 kind p n).

 
Lemma killS_HKK kind p n : HKEEP1 step1 Phi1 (KILL1 kind p n).
Proof.
  unfold z_killS. destruct p as [o|]; [destruct o|];
    first [ apply HKEEP1_zkill_def | apply HKEEP1_zkill_inf | apply HKEEP1_zkill_gz
          | (try unfold DslPrimD.ret); apply HKEEP1_ret ].
Qed.

Lemma keepD_RT kind (p : list Z) : forall E w, TBLk (d_h w) ->
  RSDatZ E w (keepD malloc1 free1 kind p) (keepD malloc2 free2 kind p) (fun w' a1 a2 => a1 = a2 /\ TBLk (d_h w')).
Proof.
  intros E w HT. unfold keepD. cbv zeta. try unfold DslPrimD.bind, DslPrimD.ret. destruct p as [|b p].
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_retg. split; [reflexivity| exact HT].
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_bind.
    + apply (RSDat_hkeep step1 step2 Phi1 Phi2 RX); [hk_gen|]. eapply dsl_dup_R; hyps; first [exact RSimD.Lz_req| reflexivity].
    + intros w1 q1 q2 [Ha Hh]. destruct Ha. cbv beta. destruct q1 as [bs|].
      * eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_bind.
        -- eapply dsl_hput_Rk with (HK := HKk) (HKK := killS_HKK);
             [ unfold Pk, obj_of_kind;
               repeat (lazymatch goal with |- context [if ?b then _ else _] => destruct b end); exact I
             | rewrite Hh; exact HT ].
        -- intros w2 u1 u2 [_ HT2]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_retg.
           split; [reflexivity| exact HT2].
      * apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_retg. split; [reflexivity|]. rewrite Hh. exact HT.
Qed.
End KeepK.



Section LiftRk.
Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Variables (malloc1 : Z -> Monad.M S1 (option P1)) (malloc2 : Z -> Monad.M S2 (option P2)).
Variables (free1 : P1 -> Monad.M S1 unit) (free2 : P2 -> Monad.M S2 unit).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Hypothesis HXperm : forall X Y s1 mo1 s2 mo2, Permutation.Permutation X Y -> RX X s1 mo1 s2 mo2 -> RX Y s1 mo1 s2 mo2.
Context {RXcap : list (P1 * P2 * Z) -> Z -> Prop}.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
Context {LROOM : nat -> Z -> Prop}.
Variable CL : CapLaws RXcap CAP LROOM.
Hypothesis HF : forall X p q n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX ((p, q, n) :: X)) (free1 p) (free2 q) (fun _ _ => RX X).
#[local] Abbreviation RSDk := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSD (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
Hypothesis HKgzk : forall g, GzCloseRunS.gzclose_ok g -> RSDk (zkillD_gz malloc1 free1 g) (zkillD_gz malloc2 free2 g).

Lemma killD_RGk kind p n : Pk p ->
  RSDk (z_killS (zkillD_def malloc1 free1) (zkillD_inf malloc1 free1) (zkillD_gz malloc1 free1) kind p n)
       (z_killS (zkillD_def malloc2 free2) (zkillD_inf malloc2 free2) (zkillD_gz malloc2 free2) kind p n).
Proof using HXperm CL HF HKgzk.
  intros Hp. unfold z_killS. destruct p as [o|]; [destruct o|];
    first [ exact (zkillD_def_R step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm CL HF _ _)
          | exact (zkillD_inf_R step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm CL HF _ _)
          | exact (HKgzk _ Hp)
          | apply RSD_ret' ].
Qed.
End LiftRk.



Lemma killD_RGk_link {S1 S2 P1 P2 : Type} (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop)
    (Phi1 Phi2 : node -> Model -> Prop) (malloc1 : Z -> Monad.M S1 (option P1)) (malloc2 : Z -> Monad.M S2 (option P2))
    (free1 : P1 -> Monad.M S1 unit) (free2 : P2 -> Monad.M S2 unit) (RX : list (P1 * P2 * Z) -> rel S1 S2)
    (HXperm : forall X Y s1 mo1 s2 mo2, Permutation.Permutation X Y -> RX X s1 mo1 s2 mo2 -> RX Y s1 mo1 s2 mo2)
    {RXcap CAP LROOM} (CL : CapLaws RXcap CAP LROOM)
    (HF : forall X p q n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX ((p, q, n) :: X)) (free1 p) (free2 q) (fun _ _ => RX X))
    (HKgz : forall g, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSD (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX (zkillD_gz malloc1 free1 g) (zkillD_gz malloc2 free2 g))
    kind p n : Pk p ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSD (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX
    (z_killS (zkillD_def malloc1 free1) (zkillD_inf malloc1 free1) (zkillD_gz malloc1 free1) kind p n)
    (z_killS (zkillD_def malloc2 free2) (zkillD_inf malloc2 free2) (zkillD_gz malloc2 free2) kind p n).
Proof. exact (killD_RGk step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm CL HF (fun g _ => HKgz g) kind p n). Qed.

 
Section RoomRT.
Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
Context {LROOM : nat -> Z -> Prop}.
#[local] Abbreviation RSDatZ := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).

Lemma RSDat_bind_roomRT {A B1 B2} k (R : A -> Prop) E (w : dstate (P1 * P2) zt zobj) (m1 : MD S1 P1 zt zobj A)
    (m2 : MD S2 P2 zt zobj A) (f1 : A -> MD S1 P1 zt zobj B1) (f2 : A -> MD S2 P2 zt zobj B2) QB :
  RSDatZ E w m1 m2 (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) k /\ R a1 /\ TBLk (d_h w')) ->
  (forall w' a, LROOM (length (d_blocks w')) k -> R a -> TBLk (d_h w') -> RSDatZ E w' (f1 a) (f2 a) QB) ->
  RSDatZ E w (bindD m1 f1) (bindD m2 f2) QB.
Proof. intros Hm Hk. eapply RSimD.RSDat_bind; [exact Hm|]. intros w' a1 a2 (<- & HR & HRa & HT). exact (Hk w' a1 HR HRa HT). Qed.
Lemma RSDat_post_roomRT {A} k (R : A -> Prop) E (w : dstate (P1 * P2) zt zobj) (m1 : MD S1 P1 zt zobj A) (m2 : MD S2 P2 zt zobj A)
    (QB : dstate (P1 * P2) zt zobj -> A -> A -> Prop) :
  RSDatZ E w m1 m2 (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) k /\ R a1 /\ TBLk (d_h w')) ->
  (forall w' a, LROOM (length (d_blocks w')) k -> R a -> TBLk (d_h w') -> QB w' a a) -> RSDatZ E w m1 m2 QB.
Proof. intros Hm Hk. eapply RSimD.RSDat_post; [exact Hm|]. intros w' a1 a2 (<- & HR & HRa & HT). exact (Hk w' a1 HR HRa HT). Qed.

 
Lemma dsl_hget_RkT L kind k E (w : dstate (P1 * P2) zt zobj) (P : handle zobj -> Prop) :
  Forall P (d_h w) -> P h_empty -> LROOM (length (d_blocks w)) k -> TBLk (d_h w) ->
  RSDatZ E w (DslPrimD.dsl_hget (St:=S1) (ptr:=P1) L kind) (DslPrimD.dsl_hget (St:=S2) (ptr:=P2) L kind)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) k /\ (match a1 with Some (_, e) => P e | None => True end)
                     /\ TBLk (d_h w')).
Proof.
  intros HFa HP HR HT. eapply RSimD.RSDat_post.
  - apply (RSDat_hkeep step1 step2 Phi1 Phi2 RX); [hk_gen|].
    eapply (dsl_hget_Rk _ _ _ _ _ _ _ k _ _ P); [exact HFa| exact HP| exact HR].
  - intros w' a1 a2 [(Ha & HR' & HPa) Hh]. split; [exact Ha|]. split; [exact HR'|]. split; [exact HPa|]. rewrite Hh. exact HT.
Qed.
End RoomRT.

 
Section ZLiftK.
Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Variables (malloc1 : Z -> Monad.M S1 (option P1)) (malloc2 : Z -> Monad.M S2 (option P2)).
Variables (free1 : P1 -> Monad.M S1 unit) (free2 : P2 -> Monad.M S2 unit).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Hypothesis HXperm : forall X Y s1 mo1 s2 mo2, Permutation.Permutation X Y -> RX X s1 mo1 s2 mo2 -> RX Y s1 mo1 s2 mo2.
Context {RXcap : list (P1 * P2 * Z) -> Z -> Prop}.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
Context {LROOM : nat -> Z -> Prop}.
Hypothesis HM : forall X n, 0 <= n <= REQMAXD -> RXcap X n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX X) (malloc1 n) (malloc2 n) (QM RX X n).
Variable CL : CapLaws RXcap CAP LROOM.
Hypothesis HF : forall X p q n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX ((p, q, n) :: X)) (free1 p) (free2 q) (fun _ _ => RX X).
#[local] Abbreviation RSDatZ := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).

Lemma zliftZ_RkT {A} K (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) :
  log_reqsN K req garb m -> forall E (w : dstate (P1 * P2) zt zobj) k, 0 <= K <= k -> LROOM (length (d_blocks w)) k ->
  TBLk (d_h w) ->
  RSDatZ E w (ZHooksD.zliftD malloc1 free1 req garb m) (ZHooksD.zliftD malloc2 free2 req garb m)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - K) /\ TBLk (d_h w')).
Proof using HXperm HM CL HF.
  intros HL E w k Hk HR HT. eapply RSimD.RSDat_post.
  - apply (RSDat_hkeep step1 step2 Phi1 Phi2 RX); [apply HKEEP1_zliftD|].
    exact (zliftD_Rk step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF K req garb m HL E w k Hk HR).
  - intros w' a1 a2 [[Ha HR'] Hh]. split; [exact Ha|]. split; [exact HR'|]. rewrite Hh. exact HT.
Qed.

Lemma zliftZ_RkRT {A} K (R : A -> Prop) (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) :
  log_reqsN K req garb m -> (forall t sc cf a g', m (hooksD req garb) (mkG t sc cf []) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, g') -> R a) ->
  forall E (w : dstate (P1 * P2) zt zobj) k, 0 <= K <= k -> LROOM (length (d_blocks w)) k -> TBLk (d_h w) ->
  RSDatZ E w (ZHooksD.zliftD malloc1 free1 req garb m) (ZHooksD.zliftD malloc2 free2 req garb m)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - K) /\ R a1 /\ TBLk (d_h w')).
Proof using HXperm HM CL HF.
  intros HL HRf E w k Hk HR HT. eapply RSimD.RSDat_post.
  - apply (RSDat_hkeep step1 step2 Phi1 Phi2 RX); [apply HKEEP1_zliftD|].
    exact (zliftD_RkR step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF K R req garb m HL HRf E w k Hk HR).
  - intros w' a1 a2 [(Ha & HR' & HRa) Hh]. split; [exact Ha|]. split; [exact HR'|]. split; [exact HRa|]. rewrite Hh. exact HT.
Qed.
End ZLiftK.



Ltac rdmap_ifK := lazymatch goal with |- context [dmap _ _] => autorewrite with rdmap | |- _ => idtac end.
Ltac grchain_withK atom :=
  cbv beta; rdmap_ifK;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD getD _) (bindD getD _) _ => apply RSDat_getD_bind; grchain_withK atom
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind getD _) (bind getD _) _ => apply RSDat_getD_bind; grchain_withK atom
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD _ _) (bindD _ _) _ => eapply RSDat_bind_eq; [grchain_withK atom| intros ? ?; grchain_withK atom]
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind _ _) (bind _ _) _ => eapply RSDat_bind_eq; [grchain_withK atom| intros ? ?; grchain_withK atom]
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (if ?b then _ else _) (if ?b then _ else _) _ => destruct b; grchain_withK atom
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (match ?x with _ => _ end) (match ?x with _ => _ end) _ => destruct x; grchain_withK atom
  | |- _ => atom
  end.
 
Ltac fatomK :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (stageD _ _) (stageD _ _) _ => eapply stageD_R; hyps
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (hd_get _) (hd_get _) _ => unfold hd_get; grchain_withK fatomK
  | |- _ => gratom_prim
  end.
Ltac pk_tacK := unfold Pk, obj_of_kind; repeat (lazymatch goal with |- context [if ?b then _ else _] => destruct b end); exact I.
 
Ltac watomK :=
  idtac;
  lazymatch goal with
  | HKk : forall kind p n, Pk p -> _, HKKk : forall kind p n, HKEEP1 _ _ _ |- _ =>
      lazymatch goal with
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hput _ _ _ _ _) _ _ =>
          eapply dsl_hput_Rk with (HK := HKk) (HKK := HKKk); [pk_tacK| assumption]
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hdrop _ _ _) _ _ =>
          eapply dsl_hdrop_Rk with (HK := HKk) (HKK := HKKk); assumption
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hclear _ _) _ _ =>
          eapply dsl_hclear_Rk with (HK := HKk) (HKK := HKKk); assumption
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (hstore _ _ _ _) _ _ =>
          eapply hstore_Rk; [pk_tacK| assumption]
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (keepD _ _ _ _) _ _ =>
          eapply keepD_RT with (HKk := HKk); hyps
      end
  end.
Ltac gpframeZk fsetup :=
  lazymatch goal with
  | CLh : CapLaws _ _ ?L |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ ?w _ _ _ =>
      lazymatch goal with
      | HR : L (length (d_blocks w)) ?kr |- _ =>
          lazymatch goal with
          | HT : TBLk (d_h w) |- _ =>
              first [ (eapply RSDat_frame_tkw with (k := kr); [fsetup kr; watomK| exact HR])
                    | (eapply RSDat_frame_tk with (k := kr); [fsetup kr; grchain_withK fatomK| hk_gen| exact HR| exact HT]) ]
          end
      end
  end.
Ltac gpchainNZk atomp fsetup :=
  cbv beta; rdmap_ifK;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD getD _) (bindD getD _) _ => apply RSDat_getD_bind; gpchainNZk atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind getD _) (bind getD _) _ => apply RSDat_getD_bind; gpchainNZk atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD (bindD _ _) _) _ _ => apply RSDat_bind_cps; gpchainNZk atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD (bind _ _) _) _ _ => apply RSDat_bind_cps; gpchainNZk atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind (bindD _ _) _) _ _ => apply RSDat_bind_cps; gpchainNZk atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind (bind _ _) _) _ _ => apply RSDat_bind_cps; gpchainNZk atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD (if _ then _ else _) _) _ _ => apply RSDat_bind_cps; gpchainNZk atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind (if _ then _ else _) _) _ _ => apply RSDat_bind_cps; gpchainNZk atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD (match _ with _ => _ end) _) _ _ => apply RSDat_bind_cps; gpchainNZk atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind (match _ with _ => _ end) _) _ _ => apply RSDat_bind_cps; gpchainNZk atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD _ _) (bindD _ _) _ =>
      (eapply RSDat_bind_roomT; [gpatomNZk atomp fsetup| intros ?w ?a ?HR ?HT; gpchainNZk atomp fsetup])
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind _ _) (bind _ _) _ =>
      (eapply RSDat_bind_roomT; [gpatomNZk atomp fsetup| intros ?w ?a ?HR ?HT; gpchainNZk atomp fsetup])
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (if ?b then _ else _) (if ?b then _ else _) _ => gpdestr b; gpchainNZk atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (match ?x with _ => _ end) (match ?x with _ => _ end) _ => gpdestr x; gpchainNZk atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ret _) (ret _) _ => apply RSDat_retg; gpleafNZk atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (retD _) (retD _) _ => apply RSDat_retg; gpleafNZk atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ _ _ _ =>
      (eapply RSDat_post_roomT; [gpatomNZk atomp fsetup| intros ?w ?a ?HR ?HT; gpleafNZk atomp fsetup])
  end
with gpleafNZk atomp fsetup :=
  cbv beta;
  lazymatch goal with
  | CLh : CapLaws _ _ ?L |- _ = _ /\ (?L (length (d_blocks _)) _ /\ TBLk _) => split; [reflexivity| split; [gproom| assumption]]
  | CLh : CapLaws _ _ ?L |- _ = _ /\ ?L (length (d_blocks _)) _ => split; [reflexivity| gproom]
  | |- _ = _ /\ _ => split; [reflexivity| gpchainNZk atomp fsetup]
  | CLh : CapLaws _ _ ?L |- ?L (length (d_blocks _)) _ /\ TBLk _ => split; [gproom| assumption]
  | CLh : CapLaws _ _ ?L |- ?L (length (d_blocks _)) _ => gproom
  | |- TBLk _ => assumption
  | |- eqA _ _ _ => reflexivity
  | |- _ => gpchainNZk atomp fsetup
  end
with gpatomNZk atomp fsetup := first [atomp | gpframeZk fsetup].

 
Ltac gpchainRZk atompR atomp fsetup :=
  cbv beta; rdmap_ifK;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD getD _) (bindD getD _) _ => apply RSDat_getD_bind; gpchainRZk atompR atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind getD _) (bind getD _) _ => apply RSDat_getD_bind; gpchainRZk atompR atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD (bindD _ _) _) _ _ => apply RSDat_bind_cps; gpchainRZk atompR atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD (bind _ _) _) _ _ => apply RSDat_bind_cps; gpchainRZk atompR atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind (bindD _ _) _) _ _ => apply RSDat_bind_cps; gpchainRZk atompR atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind (bind _ _) _) _ _ => apply RSDat_bind_cps; gpchainRZk atompR atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD (if _ then _ else _) _) _ _ => apply RSDat_bind_cps; gpchainRZk atompR atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind (if _ then _ else _) _) _ _ => apply RSDat_bind_cps; gpchainRZk atompR atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD (match _ with _ => _ end) _) _ _ => apply RSDat_bind_cps; gpchainRZk atompR atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind (match _ with _ => _ end) _) _ _ => apply RSDat_bind_cps; gpchainRZk atompR atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD _ _) (bindD _ _) _ =>
      tryif (eapply RSDat_bind_roomRT; [atompR|])
      then (intros ?w ?a ?HR ?HRa ?HT; gpchainRZk atompR atomp fsetup)
      else (eapply RSDat_bind_roomT; [gpatomNZk atomp fsetup| intros ?w ?a ?HR ?HT; gpchainRZk atompR atomp fsetup])
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind _ _) (bind _ _) _ =>
      tryif (eapply RSDat_bind_roomRT; [atompR|])
      then (intros ?w ?a ?HR ?HRa ?HT; gpchainRZk atompR atomp fsetup)
      else (eapply RSDat_bind_roomT; [gpatomNZk atomp fsetup| intros ?w ?a ?HR ?HT; gpchainRZk atompR atomp fsetup])
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (if ?b then _ else _) (if ?b then _ else _) _ => gpdestr b; gpchainRZk atompR atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (match ?x with _ => _ end) (match ?x with _ => _ end) _ => gpdestr x; gpchainRZk atompR atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ret _) (ret _) _ => apply RSDat_retg; gpleafRZk atompR atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (retD _) (retD _) _ => apply RSDat_retg; gpleafRZk atompR atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ _ _ _ =>
      tryif (eapply RSDat_post_roomRT; [atompR|])
      then (intros ?w ?a ?HR ?HRa ?HT; gpleafRZk atompR atomp fsetup)
      else (eapply RSDat_post_roomT; [gpatomNZk atomp fsetup| intros ?w ?a ?HR ?HT; gpleafRZk atompR atomp fsetup])
  end
with gpleafRZk atompR atomp fsetup :=
  cbv beta;
  lazymatch goal with
  | CLh : CapLaws _ _ ?L |- _ = _ /\ (?L (length (d_blocks _)) _ /\ (_ /\ TBLk _)) =>
      split; [reflexivity| split; [gproom| split; [leafOI| assumption]]]
  | CLh : CapLaws _ _ ?L |- _ = _ /\ (?L (length (d_blocks _)) _ /\ TBLk _) => split; [reflexivity| split; [gproom| assumption]]
  | CLh : CapLaws _ _ ?L |- _ = _ /\ ?L (length (d_blocks _)) _ => split; [reflexivity| gproom]
  | |- _ = _ /\ _ => split; [reflexivity| gpchainRZk atompR atomp fsetup]
  | CLh : CapLaws _ _ ?L |- ?L (length (d_blocks _)) _ /\ TBLk _ => split; [gproom| assumption]
  | CLh : CapLaws _ _ ?L |- ?L (length (d_blocks _)) _ => gproom
  | |- TBLk _ => assumption
  | |- eqA _ _ _ => reflexivity
  | |- _ => gpchainRZk atompR atomp fsetup
  end.



Section RoomFreeT.
Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
#[local] Abbreviation RSDatZ := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).

Lemma RSDat_bind_eqT {A B1 B2} E (w : dstate (P1 * P2) zt zobj) (m1 : MD S1 P1 zt zobj A) (m2 : MD S2 P2 zt zobj A)
    (f1 : A -> MD S1 P1 zt zobj B1) (f2 : A -> MD S2 P2 zt zobj B2) QB :
  RSDatZ E w m1 m2 (fun w' a1 a2 => a1 = a2 /\ TBLk (d_h w')) ->
  (forall w' a, TBLk (d_h w') -> RSDatZ E w' (f1 a) (f2 a) QB) ->
  RSDatZ E w (bindD m1 f1) (bindD m2 f2) QB.
Proof. intros Hm Hk. eapply RSimD.RSDat_bind; [exact Hm|]. intros w' a1 a2 (<- & HT). exact (Hk w' a1 HT). Qed.

Lemma RSDat_keepT {A} E (w : dstate (P1 * P2) zt zobj) (m1 : MD S1 P1 zt zobj A) (m2 : MD S2 P2 zt zobj A) :
  HKEEP1 step1 Phi1 m1 -> RSDatZ E w m1 m2 RSimD.eqA -> TBLk (d_h w) ->
  RSDatZ E w m1 m2 (fun w' a1 a2 => a1 = a2 /\ TBLk (d_h w')).
Proof.
  intros HK Hm HT. eapply RSimD.RSDat_post; [apply (RSDat_hkeep step1 step2 Phi1 Phi2 RX); [exact HK| exact Hm]|].
  intros w' a1 a2 [Ha Hh]. split; [exact Ha|]. rewrite Hh. exact HT.
Qed.
End RoomFreeT.



Ltac grchain_withKT fatom :=
  cbv beta; rdmap_ifK;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD getD _) (bindD getD _) _ => apply RSDat_getD_bind; grchain_withKT fatom
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind getD _) (bind getD _) _ => apply RSDat_getD_bind; grchain_withKT fatom
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD _ _) (bindD _ _) _ =>
      eapply RSDat_bind_eqT; [grchain_withKT fatom| intros ?w ?a ?HT; grchain_withKT fatom]
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind _ _) (bind _ _) _ =>
      eapply RSDat_bind_eqT; [grchain_withKT fatom| intros ?w ?a ?HT; grchain_withKT fatom]
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (if ?b then _ else _) (if ?b then _ else _) _ => destruct b; grchain_withKT fatom
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (match ?x with _ => _ end) (match ?x with _ => _ end) _ => destruct x; grchain_withKT fatom
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ret _) (ret _) _ => apply RSDat_retg; cbv beta; split; [reflexivity| assumption]
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (retD _) (retD _) _ => apply RSDat_retg; cbv beta; split; [reflexivity| assumption]
  | |- _ => atomKT fatom
  end
with atomKT fatom :=
  first [ watomK | (eapply RSDat_keepT; [hk_gen| grchain_withK fatom| assumption]) ].



Ltac gpchainNfZk n atomp fsetup :=
  lazymatch n with
  | O => idtac
  | S ?m =>
  cbv beta; rdmap_ifK;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD getD _) (bindD getD _) _ => apply RSDat_getD_bind; gpchainNfZk m atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind getD _) (bind getD _) _ => apply RSDat_getD_bind; gpchainNfZk m atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD (bindD _ _) _) _ _ => apply RSDat_bind_cps; gpchainNfZk m atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD (bind _ _) _) _ _ => apply RSDat_bind_cps; gpchainNfZk m atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind (bindD _ _) _) _ _ => apply RSDat_bind_cps; gpchainNfZk m atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind (bind _ _) _) _ _ => apply RSDat_bind_cps; gpchainNfZk m atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD (if _ then _ else _) _) _ _ => apply RSDat_bind_cps; gpchainNfZk m atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind (if _ then _ else _) _) _ _ => apply RSDat_bind_cps; gpchainNfZk m atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD (match _ with _ => _ end) _) _ _ => apply RSDat_bind_cps; gpchainNfZk m atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind (match _ with _ => _ end) _) _ _ => apply RSDat_bind_cps; gpchainNfZk m atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD _ _) (bindD _ _) _ =>
      (eapply RSDat_bind_roomT; [gpatomNZk atomp fsetup| intros ?w ?a ?HR ?HT; gpchainNfZk m atomp fsetup])
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind _ _) (bind _ _) _ =>
      (eapply RSDat_bind_roomT; [gpatomNZk atomp fsetup| intros ?w ?a ?HR ?HT; gpchainNfZk m atomp fsetup])
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (if ?b then _ else _) (if ?b then _ else _) _ => gpdestr b; gpchainNfZk m atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (match ?x with _ => _ end) (match ?x with _ => _ end) _ => gpdestr x; gpchainNfZk m atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ret _) (ret _) _ => apply RSDat_retg; gpleafNfZk m atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (retD _) (retD _) _ => apply RSDat_retg; gpleafNfZk m atomp fsetup
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ _ _ _ =>
      (eapply RSDat_post_roomT; [gpatomNZk atomp fsetup| intros ?w ?a ?HR ?HT; gpleafNfZk m atomp fsetup])
  end
  end
with gpleafNfZk n atomp fsetup :=
  lazymatch n with
  | O => idtac
  | S ?m =>
  cbv beta;
  lazymatch goal with
  | CLh : CapLaws _ _ ?L |- _ = _ /\ (?L (length (d_blocks _)) _ /\ TBLk _) => split; [reflexivity| split; [gproom| assumption]]
  | CLh : CapLaws _ _ ?L |- _ = _ /\ ?L (length (d_blocks _)) _ => split; [reflexivity| gproom]
  | |- _ = _ /\ _ => split; [reflexivity| gpchainNfZk m atomp fsetup]
  | CLh : CapLaws _ _ ?L |- ?L (length (d_blocks _)) _ /\ TBLk _ => split; [gproom| assumption]
  | CLh : CapLaws _ _ ?L |- ?L (length (d_blocks _)) _ => gproom
  | |- TBLk _ => assumption
  | |- eqA _ _ _ => reflexivity
  | |- _ => gpchainNfZk m atomp fsetup
  end
  end.
