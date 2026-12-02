(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio StepB RSim RSimProg PState PTotal.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import EquivD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS GzCfgArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import KillTblSA ZArmsKitkSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section RSysk.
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
Hypothesis HXperm : forall X Y s1 mo1 s2 mo2, Permutation X Y -> RX X s1 mo1 s2 mo2 -> RX Y s1 mo1 s2 mo2.
Context {RXcap : list (P1 * P2 * Z) -> Z -> Prop}.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
Context {LROOM : nat -> Z -> Prop}.
Hypothesis HM : forall X n, 0 <= n <= REQMAXD -> RXcap X n -> rsim step1 step2 nexit nexit Phi1 Phi2 (RX X) (malloc1 n) (malloc2 n) (QM RX X n).
Variable CL : CapLaws RXcap CAP LROOM.
Hypothesis HF : forall X p q n, rsim step1 step2 nexit nexit Phi1 Phi2 (RX ((p, q, n) :: X)) (free1 p) (free2 q) (fun _ _ => RX X).

#[local] Abbreviation RSD := (RSimD.RSD (CAP:=CAP) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation KILL1 := (z_killS (zkillD_def malloc1 free1) (zkillD_inf malloc1 free1) (zkillD_gz malloc1 free1)).
#[local] Abbreviation KILL2 := (z_killS (zkillD_def malloc2 free2) (zkillD_inf malloc2 free2) (zkillD_gz malloc2 free2)).

 
Hypothesis HKILLk : forall kind p n, Pk p -> RSD (KILL1 kind p n) (KILL2 kind p n).

 
#[local] Abbreviation RSDT m1 m2 := (forall E (w : dstate (P1 * P2) zt zobj), TBLk (d_h w) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX E w m1 m2
    (fun w' a1 a2 => a1 = a2 /\ TBLk (d_h w'))).



Lemma keep_capD_RkT kind cap p : RSDT (keep_capD malloc1 free1 kind cap p) (keep_capD malloc2 free2 kind cap p).
Proof.
  intros E w HT. unfold keep_capD. cbv zeta. try unfold DslPrimD.bind, DslPrimD.ret. destruct p as [|b p].
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_retg. split; [reflexivity| exact HT].
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_bind.
    + apply (RSDat_hkeep step1 step2 Phi1 Phi2 RX); [hk_gen|]. eapply dsl_dup_R; hyps; first [exact RSimD.Lz_req| reflexivity].
    + intros w1 q1 q2 [Ha Hh]. destruct Ha. cbv beta. destruct q1 as [bs|].
      * eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_bind.
        -- eapply dsl_hput_Rk with (HK := HKILLk) (HKK := killS_HKK step1 Phi1 malloc1 free1);
             [ unfold Pk, obj_of_kind;
               repeat (lazymatch goal with |- context [if ?b then _ else _] => destruct b end); exact I
             | rewrite Hh; exact HT ].
        -- intros w2 u1 u2 [_ HT2]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_retg.
           split; [reflexivity| exact HT2].
      * apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_retg. split; [reflexivity|]. rewrite Hh. exact HT.
Qed.

 
Local Ltac grchainSysKT fatom :=
  cbv beta; rdmap_ifK;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (keep_capD _ _ _ _ _) (keep_capD _ _ _ _ _) _ =>
      eapply keep_capD_RkT; assumption
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD getD _) (bindD getD _) _ => apply RSDat_getD_bind; grchainSysKT fatom
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind getD _) (bind getD _) _ => apply RSDat_getD_bind; grchainSysKT fatom
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bindD _ _) (bindD _ _) _ =>
      eapply RSDat_bind_eqT; [grchainSysKT fatom| intros ?w ?a ?HT; grchainSysKT fatom]
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (bind _ _) (bind _ _) _ =>
      eapply RSDat_bind_eqT; [grchainSysKT fatom| intros ?w ?a ?HT; grchainSysKT fatom]
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (if ?b then _ else _) (if ?b then _ else _) _ => destruct b; grchainSysKT fatom
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (match ?x with _ => _ end) (match ?x with _ => _ end) _ => destruct x; grchainSysKT fatom
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ret _) (ret _) _ => apply RSDat_retg; cbv beta; split; [reflexivity| assumption]
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (retD _) (retD _) _ => apply RSDat_retg; cbv beta; split; [reflexivity| assumption]
  | |- _ => atomKT fatom
  end.

 
Theorem file_get_RkT :
  RSDT (SysArmsS.op_file_get (St:=S1) (ptr:=P1) malloc1 free1 get1 set1) (SysArmsS.op_file_get (St:=S2) (ptr:=P2) malloc2 free2 get2 set2).
Proof.
  intros E0 w0 HT0. pose proof RSimD.Lz_req as HLz. pose proof HKILLk as HKk. pose proof (killS_HKK step1 Phi1 malloc1 free1) as HKKk.
  unfold SysArmsS.op_file_get. cbv zeta. grchainSysKT fatomK.
Qed.

 
Theorem fd_open_RkT :
  RSDT (SysArmsS.op_fd_open (St:=S1) (ptr:=P1) malloc1 free1 get1 set1) (SysArmsS.op_fd_open (St:=S2) (ptr:=P2) malloc2 free2 get2 set2).
Proof.
  intros E0 w0 HT0. pose proof RSimD.Lz_req as HLz. pose proof HKILLk as HKk. pose proof (killS_HKK step1 Phi1 malloc1 free1) as HKKk.
  unfold SysArmsS.op_fd_open. cbv zeta. grchainSysKT fatomK.
Qed.
End RSysk.
