(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import USpVm. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import H_u16. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import H_bounded. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import H_take. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import H_fill. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import H_hget. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import H_stage.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require Import A_hsiteS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require Import A_hsiteA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require Import ArmKit25A.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.

 
Section A26D.
  Context {St : Type}.
  #[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.zobj).
  #[local] Abbreviation MDS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD St aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.zobj).
  Implicit Types (d : DS) (st : St).

  Ltac mrun := unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.bindD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.pureD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.retD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.mbind, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.mret; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.ITree.ebind OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.ITree.bind fst snd].
 
  Lemma dsl_u8_runAg : forall d st, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u8 : MDS Z) d st = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.mret (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d) st.
  Proof. intros. reflexivity. Qed.
 
  Lemma dsl_choice_runAg : forall n d st, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_choice n : MDS N) d st = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.mret (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA n d) st.
  Proof.
    intros. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_choice, choiceDA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u8. change (pureD _) with (pureD (T:=DslZlib.zt) (H:=DslZlib.zobj) (St:=St) u8DA).
    mrun. destruct (u8DA d) as [b d1]. reflexivity.
  Qed.

  Definition u16DA d : Z * DS := let '(a, d1) := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d in let '(b, d2) := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d1 in (a + 256 * b, d2).
  Lemma dsl_u16_runA : forall d st, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u16 : MDS Z) d st = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.mret (u16DA d) st.
  Proof.
    intros. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u16, u16DA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u8. change (pureD _) with (pureD (T:=DslZlib.zt) (H:=DslZlib.zobj) (St:=St) u8DA).
    mrun. destruct (u8DA d) as [a d1]. mrun. destruct (u8DA d1) as [b d2]. reflexivity.
  Qed.

  Definition boundedDA (cap : N) d : N * DS :=
    let '(x, d1) := u16DA d in
    let cap' := if (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.DSL_BUF_MAX OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz <? cap)%N then OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.DSL_BUF_MAX OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz else cap in ((Z.to_N x mod (cap' + 1))%N, d1).
  Lemma dsl_bounded_runA : forall cap d st, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_bounded OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz cap : MDS N) d st = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.mret (boundedDA cap d) st.
  Proof.
    intros. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_bounded, boundedDA. unfold bindD, retD, mbind. rewrite dsl_u16_runA. unfold mret. cbn [ITree.ebind OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.ITree.bind fst snd].
    destruct (u16DA d) as [x d1]. reflexivity.
  Qed.

  Definition takeDA (cap : N) d : list Z * DS :=
    let '(want, d1) := boundedDA cap d in
    let avail := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe d1 - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc d1 in
    let w := if avail <? Z.of_N want then avail else Z.of_N want in
    let w := if w <? 0 then 0 else w in
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.zslice (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc d1) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc d1 + w) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_prog d1), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_pc d1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc d1 + w)).
  Lemma dsl_take_runA : forall cap d st, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_take OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz cap : MDS (list Z)) d st = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.mret (takeDA cap d) st.
  Proof.
    intros. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_take, takeDA. unfold bindD, mbind. rewrite dsl_bounded_runA. unfold pureD, mret. cbn [ITree.ebind OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.ITree.bind fst snd].
    destruct (boundedDA cap d) as [want d1]. reflexivity.
  Qed.

  Definition fillDA (n : N) d : list Z * DS := let '(bs, x) := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.fill_bytes (N.to_nat n) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_rng d) [] in (bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_rng d x).
  Lemma dsl_fill_runA : forall n d st, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_fill n : MDS (list Z)) d st = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.mret (fillDA n d) st.
  Proof. intros. reflexivity. Qed.

  Definition hgetDA (kind : Z) d : option (N * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.handle OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.zobj) * DS :=
    let '(start, d1) := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.DSL_HANDLES OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz) d in
    (match OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.hscan OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz (N.to_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.DSL_HANDLES OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz)) 0 start kind (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d1) with
     | None => None
     | Some slot => Some (slot, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN slot (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d1) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty)
     end, d1).
  Lemma dsl_hget_runA : forall kind d st, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz kind : MDS _) d st = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.mret (hgetDA kind d) st.
  Proof.
    intros. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget, hgetDA. unfold bindD, mbind. rewrite dsl_choice_runAg. unfold pureD, mret. cbn [ITree.ebind OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.ITree.bind fst snd].
    destruct (choiceDA (DSL_HANDLES Lz) d) as [start d1]. destruct (hscan _ _ _ _ _ _); reflexivity.
  Qed.

   
  Definition stageDfA (cap : N) (kind : Z) d : list Z * DS :=
    let '(pick, d1) := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 3 d in
    let '(r, d2) :=
      (if ((pick =? 0)%N && negb (kind =? 0))%bool then
         let '(g, d2) := hgetDA kind d1 in
         (match g with
          | Some (_, e) => match OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e with
                           | Some o => let hn := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n e in let hn := if Z.of_N cap <? hn then Z.of_N cap else hn in Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zfirstn hn (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.zobj_bytes o))
                           | None => None
                           end
          | None => None
          end, d2)
       else (None, d1)) in
    match r with
    | Some bs => (bs, d2)
    | None => if (pick =? 1)%N then takeDA cap d2
              else let '(n, d3) := boundedDA cap d2 in if (n =? 0)%N then ([], d3) else fillDA n d3
    end.
  Lemma stageD_runA : forall cap kind d st, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZArmsD.stageD cap kind : MDS (list Z)) d st = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.mret (stageDfA cap kind d) st.
  Proof.
    intros. unfold stageD, stageDfA.
     
    assert (TAIL : forall (pick : N) (d2 : DS) st2,
      (if (pick =? 1)%N then OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_take Lz cap
       else bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_bounded Lz cap) (fun n => if (n =? 0)%N then retD [] else OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_fill n)) d2 st2
      = mret (if (pick =? 1)%N then takeDA cap d2 else let '(n, d3) := boundedDA cap d2 in if (n =? 0)%N then ([], d3) else fillDA n d3) st2).
    { intros pick d2 st2. destruct (pick =? 1)%N; [apply dsl_take_runA|].
      unfold bindD, mbind. rewrite dsl_bounded_runA. unfold mret. cbn [ITree.ebind OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.ITree.bind fst snd].
      destruct (boundedDA cap d2) as [n d3]. cbn [fst snd]. destruct (n =? 0)%N; [reflexivity| apply dsl_fill_runA]. }
    unfold bindD at 1. unfold mbind at 1. rewrite dsl_choice_runAg. unfold mret at 1. cbn [ITree.ebind OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.ITree.bind fst snd].
    destruct (choiceDA 3 d) as [pick d1]. cbn [fst snd].
    unfold bindD at 1. unfold mbind at 1.
    destruct ((pick =? 0)%N && negb (kind =? 0))%bool.
    - unfold bindD at 1. unfold mbind at 1. rewrite dsl_hget_runA. unfold mret at 1. cbn [ITree.ebind OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.ITree.bind fst snd].
      destruct (hgetDA kind d1) as [g d2]. cbn [fst snd].
      destruct g as [[slot e]|].
      + destruct (h_p e) as [o|]; unfold retD, mret at 1; cbn [ITree.ebind OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.ITree.bind fst snd]; [reflexivity| apply TAIL].
      + unfold retD, mret at 1; cbn [ITree.ebind OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.ITree.bind fst snd]. apply TAIL.
    - unfold retD, mret at 1; cbn [ITree.ebind OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.ITree.bind fst snd]. apply TAIL.
  Qed.
End A26D.
 
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.zobj).
Implicit Types (d : DS).
 
 
Definition pword (slot : N) (cs : list (Z * Z * Z)) : Z := snd (fst (nth (N.to_nat slot) cs (0, 0, 0))).

Section Sim.
  Variable hp : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.zobj -> Z -> Prop.
  Variables PAY CFG : Z.
  #[local] Notation REL := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_rel hp PAY CFG).

 

   
  Lemma u16_two_u8 : forall c P,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp.H_u16.u16_val c P = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp.U_u8.u8_val c P + 256 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp.U_u8.u8_val (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_pc c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp.U_u8.u8_pc c)) P /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp.H_u16.u16_pc c P = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp.U_u8.u8_pc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_pc c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp.U_u8.u8_pc c)).
  Proof.
    intros c P. unfold u16_val, u16_pc, u16_fun. rewrite !(u8_val_obyte _ P), !(u8_pc_obyte _ P). vmcbn.
    destruct (obyte (mv_frame_end c) P (mv_pc c)) as [a pc1]. cbn [fst snd].
    destruct (obyte (mv_frame_end c) P pc1) as [b pc2]. cbn [fst snd]. split; reflexivity.
  Qed.

  Lemma u16_sim : forall (d : DS) c, REL d c -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_wf d ->
    fst (u16DA d) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp.H_u16.u16_val c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_prog d)) /\ REL (snd (u16DA d)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_pc c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp.H_u16.u16_pc c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_prog d))))
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_wf (snd (u16DA d)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_hsiteA.dkeepA d (snd (u16DA d)).
  Proof.
    intros d c R WF. unfold u16DA.
    pose proof (u8_simA hp PAY CFG d c R WF) as (A1 & R1 & W1 & K1). destruct (u8DA d) as [a d1]. cbn [fst snd] in *.
    pose proof (u8_simA hp PAY CFG d1 _ R1 W1) as (A2 & R2 & W2 & K2). destruct (u8DA d1) as [b d2]. cbn [fst snd] in *.
    pose proof (u16_two_u8 c (to_bytes (d_prog d))) as [EV EP].
    assert (EPG : d_prog d1 = d_prog d) by (destruct K1 as [? _]; assumption).
    rewrite EPG in A2. subst a b.
    split; [rewrite EV; reflexivity|]. split; [| split; [exact W2| eapply dkeepA_trans; [exact K1| exact K2]]].
    rewrite EP. replace (set_pc c (u8_pc (set_pc c (u8_pc c)))) with (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c)))) by reflexivity.
    exact R2.
  Qed.

  Lemma bounded_sim : forall (cap : N) (d : DS) c, REL d c -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_wf d ->
    Z.of_N (fst (boundedDA cap d)) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp.H_bounded.bounded_val c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_prog d)) (Z.of_N cap)
    /\ REL (snd (boundedDA cap d)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_pc c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp.H_u16.u16_pc c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_prog d)))) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_wf (snd (boundedDA cap d)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_hsiteA.dkeepA d (snd (boundedDA cap d)).
  Proof.
    intros cap d c R WF. unfold boundedDA, bounded_val, cap_clamp.
    pose proof (u16_sim d c R WF) as (A & R1 & W1 & K1). destruct (u16DA d) as [x d1]. cbn [fst snd] in *. subst x.
    pose proof (vw_cur _ WF) as CUR. pose proof R as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (u16_bounds (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c) ltac:(rewrite E3, E5; lia)) as [B _]. fold (u16_val c (to_bytes (d_prog d))) in B.
    split; [| split; [exact R1| split; [exact W1| exact K1]]].
    unfold DSL_BUF_MAX. change (DslState.DSL_BUF_MAX Lz) with 65536%N.
    destruct (N.ltb_spec 65536 cap); [replace (65536 <? Z.of_N cap) with true by (symmetry; apply Z.ltb_lt; lia)
                                     | replace (65536 <? Z.of_N cap) with false by (symmetry; apply Z.ltb_ge; lia)];
      rewrite N2Z.inj_mod, Z2N.id, ?N2Z.inj_add by lia; cbn [Z.of_N]; reflexivity.
  Qed.

   
  Lemma fillpath_sim : forall (cap : N) (d : DS) c, REL d c -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_wf d -> (Z.of_N cap <= 65535) ->
    let r := (let '(n, d3) := boundedDA cap d in if (n =? 0)%N then ([], d3) else fillDA n d3) in
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes (fst r) = fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp.H_stage.fill_src c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_prog d)) (Z.of_N cap))
    /\ REL (snd r) (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp.H_stage.fill_src c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_prog d)) (Z.of_N cap))) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_wf (snd r) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_hsiteA.dkeepA d (snd r).
  Proof.
    intros cap d c R WF HC. cbv zeta.
    pose proof (bounded_sim cap d c R WF) as (A & R1 & W1 & K1). destruct (boundedDA cap d) as [n d3]. cbn [fst snd] in *.
    unfold fill_src. unfold bounded_val, cap_clamp, DSL_BUF_MAX in A.
    replace (65536 <? Z.of_N cap) with false in A by (symmetry; apply Z.ltb_ge; lia).
    rewrite <- A.
    destruct (N.eqb_spec n 0) as [->|NZ].
    - cbn [Z.of_N Z.eqb fst snd]. split; [reflexivity|]. split; [exact R1|]. split; [exact W1| exact K1].
    - replace (Z.of_N n =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [fst snd].
      unfold fillDA. rewrite fill_bytes_post. cbn [fst snd].
      pose proof R1 as ER. unfold vm_rel in ER. vmcbn_in ER.
      assert (ERNG : mv_rng c = d_rng d3) by (decompose [and] ER; congruence).
      replace (N.to_nat n) with (Z.to_nat (Z.of_N n)) by lia. vmcbn. rewrite ERNG.
      split; [reflexivity|]. split; [vm_rel_from R1|].
      split; [| eapply dkeepA_trans; [exact K1| repeat split; reflexivity]].
      destruct W1; constructor; dvcbn; try assumption. apply fb_last_range. assumption.
  Qed.

   
  Lemma take_sim : forall (cap : N) (d : DS) c, REL d c -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_wf d -> (Z.of_N cap <= 65535) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes (fst (takeDA cap d)) = fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp.H_stage.take_src c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_prog d)) (Z.of_N cap))
    /\ REL (snd (takeDA cap d)) (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp.H_stage.take_src c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_prog d)) (Z.of_N cap))) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_wf (snd (takeDA cap d)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_hsiteA.dkeepA d (snd (takeDA cap d)).
  Proof.
    intros cap d c R WF HC. unfold takeDA, take_src, take_vmc, take_w.
    pose proof (bounded_sim cap d c R WF) as (A & R1 & W1 & K1). destruct (boundedDA cap d) as [want d1]. cbn [fst snd] in *.
    unfold bounded_val, cap_clamp, DSL_BUF_MAX in A. replace (65536 <? Z.of_N cap) with false in A by (symmetry; apply Z.ltb_ge; lia).
    pose proof R1 as ER. unfold vm_rel in ER. vmcbn_in ER.
    assert (EPC : d_pc d1 = u16_pc c (to_bytes (d_prog d))) by (decompose [and] ER; congruence).
    assert (EFE : d_fe d1 = mv_frame_end c) by (decompose [and] ER; congruence).
    assert (EPG : d_prog d1 = d_prog d) by (destruct K1 as [? _]; assumption).
    pose proof (vw_cur _ W1) as CUR1.
    pose proof (Z.mod_pos_bound (u16_val c (to_bytes (d_prog d))) (Z.of_N cap + 1) ltac:(lia)) as MB.
    set (pc1 := u16_pc c (to_bytes (d_prog d))) in *. set (fe := mv_frame_end c) in *.
    set (w := if fe - pc1 <? Z.of_N want then fe - pc1 else Z.of_N want).
    assert (W0 : 0 <= w <= fe - pc1) by (subst w; destruct (Z.ltb_spec (fe - pc1) (Z.of_N want)); lia).
    rewrite EPC, EFE, EPG. fold w. replace (if w <? 0 then 0 else w) with w by (destruct (Z.ltb_spec w 0); lia).
    assert (TW : (if pc1 <? fe then Z.min (u16_val c (to_bytes (d_prog d)) mod (Z.of_N cap + 1)) (fe - pc1) else 0) = w).
    { rewrite <- A. subst w. destruct (Z.ltb_spec pc1 fe); destruct (Z.ltb_spec (fe - pc1) (Z.of_N want)); lia. }
    rewrite TW.
    split. { unfold zslice, to_bytes. rewrite <- firstn_map, <- skipn_map. replace (pc1 + w - pc1) with w by lia. reflexivity. }
    split; [vm_rel_from R1|]. split; [| eapply dkeepA_trans; [exact K1| repeat split; reflexivity]].
    destruct W1; constructor; dvcbn; try assumption. lia.
  Qed.

   
  Lemma hscan_sim : forall (k : nat) (i : N) (b kind : Z) (hs : list (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.handle OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.zobj)) (cs : list (Z * Z * Z)),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.hs_rel hp hs cs -> length hs = 16%nat -> 0 <= b ->
    match OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.hscan OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz k i (Z.to_N b mod 16)%N kind hs with
    | Some slot => exists p, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp.H_hget.hget_scan cs (b + Z.of_N i) k kind = Some (kind, p, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN slot hs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty))
                             /\ hp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN slot hs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty)) p /\ 0 <= p < 2^64 /\ (slot < 16)%N
                             /\ p = pword slot cs /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN slot hs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) = kind
    | None => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp.H_hget.hget_scan cs (b + Z.of_N i) k kind = None
    end.
  Proof.
    induction k as [|k IH]; intros i b kind hs cs HR LEN B0; cbn [hscan hget_scan]; [reflexivity|].
    change (DslState.DSL_HANDLES Lz) with 16%N.
    pose proof (hs_rel_length hp hs cs HR) as LC.
    set (slot := ((Z.to_N b mod 16 + i) mod 16)%N).
    assert (SLT : (slot < 16)%N) by (subst slot; apply N.mod_upper_bound; lia).
    assert (ES : Z.to_nat ((b + Z.of_N i) mod 16) = N.to_nat slot).
    { subst slot.
      replace (N.to_nat ((Z.to_N b mod 16 + i) mod 16)) with (Z.to_nat (Z.of_N ((Z.to_N b mod 16 + i) mod 16)%N)) by lia.
      f_equal. rewrite N2Z.inj_mod, N2Z.inj_add, N2Z.inj_mod, Z2N.id by lia. cbn [Z.of_N].
      rewrite Zplus_mod_idemp_l. reflexivity. }
    rewrite ES.
    destruct (nth_error cs (N.to_nat slot)) as [[[k0 p0] n0]|] eqn:E.
    2:{ exfalso. apply nth_error_None in E. lia. }
    pose proof (hs_rel_nth hp hs cs (N.to_nat slot) h_empty (0, 0, 0) HR ltac:(lia)) as HRn.
    rewrite (nth_error_nth _ _ _ E) in HRn. rewrite <- nthN_nth in HRn. destruct HRn as (Hk & Hp & Pr & Hn).
    subst k0 n0.
    destruct (Z.eqb_spec (h_kind (nthN slot hs h_empty)) kind) as [EK|NK].
    - rewrite EK. exists p0. split; [reflexivity|]. split; [exact Hp|]. split; [exact Pr|]. split; [exact SLT|].
      split; [| reflexivity]. unfold pword. rewrite (nth_error_nth _ _ _ E). reflexivity.
    - replace (b + Z.of_N i + 1) with (b + Z.of_N (N.succ i)) by lia. apply IH; assumption.
  Qed.

  Lemma hget_sim : forall (kind : Z) (d : DS) c, REL d c -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_wf d ->
    let '(g, d1) := hgetDA kind d in
    REL d1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_pc c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp.U_u8.u8_pc c)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_wf d1 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_hsiteA.dkeepA d d1
    /\ match g with
       | Some (slot, e) => e = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN slot (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty /\ (slot < 16)%N /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind e = kind /\
                          exists p, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp.H_hget.hget_res c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_prog d)) kind = Some (kind, p, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n e) /\ hp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e) p /\ 0 <= p < 2^64
                                    /\ p = pword slot (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_h c)
       | None => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp.H_hget.hget_res c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_prog d)) kind = None
       end.
  Proof.
    intros kind d c R WF. unfold hgetDA, choiceDA, hget_res.
    pose proof (u8_simA hp PAY CFG d c R WF) as (A & R1 & W1 & K1). destruct (u8DA d) as [b d1]. cbn [fst snd] in *.
    change (DslState.DSL_HANDLES Lz) with 16%N. change (N.to_nat 16) with 16%nat. cbn [N.eqb].
    assert (EH : d_h d1 = d_h d) by (destruct K1 as (_ & _ & _ & ? & _); assumption).
    rewrite EH.
    pose proof R as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSR & _).
    pose proof (u8_val_range c (to_bytes (d_prog d))) as BR. rewrite <- A in BR.
    pose proof (hscan_sim 16 0 b kind (d_h d) (mv_h c) HSR (vw_h_len _ WF) ltac:(lia)) as S. rewrite Z.add_0_r in S. rewrite <- A.
    split; [exact R1|]. split; [exact W1|]. split; [exact K1|].
    destruct (hscan Lz 16 0 (Z.to_N b mod 16) kind (d_h d)) as [slot|]; [| exact S].
    destruct S as (p & HS & Hp & Pr & SLT & PW & HK). split; [reflexivity|]. split; [exact SLT|]. split; [exact HK|].
    exists p. split; [exact HS|]. split; [exact Hp|]. split; [exact Pr| exact PW].
  Qed.

  

  Lemma stage_sim : forall (cap : N) (kind : Z) (d : DS) c (hsrc : list byte),
    REL d c -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_wf d -> Z.of_N cap <= 65535 -> kind <> 0 ->
    (forall pv, hp None pv -> pv = 0) ->
    (forall slot e o, fst (hgetDA kind (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 3 d))) = Some (slot, e) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e = Some o ->
        pword slot (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_h c) <> 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n e = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.zobj_bytes o) /\ hsrc = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.zobj_bytes o)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes (fst (stageDfA cap kind d)) = fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp.H_stage.stage_res c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_prog d)) (Z.of_N cap) kind hsrc)
    /\ REL (snd (stageDfA cap kind d)) (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp.H_stage.stage_res c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_prog d)) (Z.of_N cap) kind hsrc))
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_wf (snd (stageDfA cap kind d)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_hsiteA.dkeepA d (snd (stageDfA cap kind d)).
  Proof.
    intros cap kind d c hsrc R WF HC KNZ HPN HIT.
    unfold stageDfA, stage_res. unfold choiceDA in *.
    pose proof (u8_simA hp PAY CFG d c R WF) as (A & R1 & W1 & K1). destruct (u8DA d) as [b d1]. cbn [fst snd] in *.
    pose proof (u8_val_range c (to_bytes (d_prog d))) as BR. rewrite <- A in BR. rewrite <- A.
    assert (EPG : d_prog d1 = d_prog d) by (destruct K1 as [? _]; assumption).
    change (3 =? 0)%N with false. cbn [andb].
    replace (kind =? 0) with false by (symmetry; apply Z.eqb_neq; exact KNZ). cbn [negb andb].
    pose proof (Z.mod_pos_bound b 3 ltac:(lia)) as M3.
    assert (EM : (Z.to_N b mod 3)%N = Z.to_N (b mod 3)) by (rewrite Z2N.inj_mod by lia; reflexivity).
    rewrite EM in *.
    destruct (Z.eq_dec (b mod 3) 1) as [P1|N1].
    { rewrite P1 in *. cbn [Z.to_N N.eqb Pos.eqb Z.eqb].
      pose proof (take_sim cap d1 _ R1 W1 HC) as (T1 & T2 & T3 & T4). rewrite EPG in *.
      split; [exact T1|]. split; [exact T2|]. split; [exact T3| eapply dkeepA_trans; [exact K1| exact T4]]. }
    destruct (Z.eq_dec (b mod 3) 2) as [P2|N2].
    { rewrite P2 in *. cbn [Z.to_N N.eqb Pos.eqb Z.eqb].
      pose proof (fillpath_sim cap d1 _ R1 W1 HC) as (T1 & T2 & T3 & T4). cbv zeta in T1, T2, T3, T4. rewrite EPG in *.
      split; [exact T1|]. split; [exact T2|]. split; [exact T3| eapply dkeepA_trans; [exact K1| exact T4]]. }
    assert (P0 : b mod 3 = 0) by lia. rewrite P0 in *. cbn [Z.to_N N.eqb Z.eqb andb negb].
    pose proof (hget_sim kind d1 _ R1 W1) as HG. rewrite EPG in HG.
    destruct (hgetDA kind d1) as [g d2] eqn:EG. cbn [fst snd] in *. destruct HG as (R2 & W2 & K2 & HG).
    assert (EPG2 : d_prog d2 = d_prog d) by (destruct K2 as [? _]; congruence).
    destruct g as [[slot e]|].
    - destruct HG as (Ee & SLT & HK & p & HRES & Hp & Pr & PW). rewrite HRES.
      destruct (h_p e) as [o|] eqn:EO.
      + destruct (HIT slot e o eq_refl EO) as (PNZ & EN & EH). vmcbn_in PW. rewrite <- PW in PNZ.
        replace (p =? 0) with false by (symmetry; apply Z.eqb_neq; exact PNZ). cbn [fst snd].
        split. { rewrite EH, EN. unfold zfirstn, to_bytes. rewrite firstn_map. f_equal. f_equal. unfold zlength.
                 destruct (Z.ltb_spec (Z.of_N cap) (Z.of_nat (length (zobj_bytes o)))); lia. }
        split; [exact R2|]. split; [exact W2| eapply dkeepA_trans; [exact K1| exact K2]].
      + rewrite (HPN p Hp). cbn [Z.eqb fst snd].
        pose proof (fillpath_sim cap d2 _ R2 W2 HC) as (T1 & T2 & T3 & T4). cbv zeta in T1, T2, T3, T4. rewrite EPG2 in *.
        split; [exact T1|]. split; [exact T2|]. split; [exact T3| eapply dkeepA_trans; [exact K1| eapply dkeepA_trans; [exact K2| exact T4]]].
    - rewrite HG. cbn [fst snd].
      pose proof (fillpath_sim cap d2 _ R2 W2 HC) as (T1 & T2 & T3 & T4). cbv zeta in T1, T2, T3, T4. rewrite EPG2 in *.
      split; [exact T1|]. split; [exact T2|]. split; [exact T3| eapply dkeepA_trans; [exact K1| eapply dkeepA_trans; [exact K2| exact T4]]].
  Qed.
End Sim.
 
Lemma choiceD_prstep : forall n d, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.ArmKit25A.prstep d (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA n d)).
Proof. intros n d. unfold choiceDA. pose proof (u8D_prstep d). destruct (u8DA d); exact H. Qed.
Lemma u16D_prstep : forall d, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.ArmKit25A.prstep d (snd (u16DA d)).
Proof.
  intros d. unfold u16DA. pose proof (u8D_prstep d) as A. destruct (u8DA d) as [a d1]. cbn [snd] in A.
  pose proof (u8D_prstep d1) as B. destruct (u8DA d1) as [b d2]. cbn [snd] in B |- *. eapply prstep_trans; eauto.
Qed.
Lemma boundedD_prstep : forall cap d, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.ArmKit25A.prstep d (snd (boundedDA cap d)).
Proof. intros cap d. unfold boundedDA. pose proof (u16D_prstep d) as A. destruct (u16DA d) as [x d1]. exact A. Qed.
Lemma takeD_prstep : forall cap d, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.ArmKit25A.prstep d (snd (takeDA cap d)).
Proof.
  intros cap d. unfold takeDA. pose proof (boundedD_prstep cap d) as (p1 & r1 & E1 & B1 & R1). destruct (boundedDA cap d) as [want d1]. cbn [snd] in *.
  subst d1. rewrite ?upd_pr_pc, ?upd_pr_fe, ?upd_pr_prog, ?sd_pc_upd.
  match goal with |- prstep d (upd_pr _ (p1 + ?ww) _) => set (w := ww) end.
  assert (HW : 0 <= w /\ p1 + w <= Z.max p1 (d_fe d)).
  { subst w. destruct (Z.ltb_spec (d_fe d - p1) (Z.of_N want)); [destruct (Z.ltb_spec (d_fe d - p1) 0)| destruct (Z.ltb_spec (Z.of_N want) 0)]; lia. }
  exists (p1 + w), r1. split; [reflexivity|]. split; [lia| rewrite ?upd_pr_rng in R1; exact R1].
Qed.
Lemma fillD_prstep : forall n d, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.ArmKit25A.prstep d (snd (fillDA n d)).
Proof.
  intros n d. unfold fillDA. rewrite fill_bytes_post. cbn [snd].
  exists (d_pc d), (fb_last (N.to_nat n) (d_rng d)). split; [destruct d; reflexivity|]. split; [lia|]. intros R. apply fb_last_range. exact R.
Qed.
Lemma hgetD_prstep : forall kind d, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.ArmKit25A.prstep d (snd (hgetDA kind d)).
Proof.
  intros kind d. unfold hgetDA. pose proof (choiceD_prstep (DSL_HANDLES Lz) d) as A. destruct (choiceDA (DSL_HANDLES Lz) d) as [start d1].
  cbn [snd] in *. first [exact A| destruct (hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 start kind (d_h d1)); exact A].
Qed.
Lemma stageDf_prstep : forall cap kind d, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.ArmKit25A.prstep d (snd (stageDfA cap kind d)).
Proof.
  intros cap kind d. unfold stageDfA.
  pose proof (choiceD_prstep 3 d) as A. destruct (choiceDA 3 d) as [pick d1]. cbn [snd] in A.
  assert (TL : forall d2, prstep d d2 ->
    prstep d (snd (if (pick =? 1)%N then takeDA cap d2 else let '(n, d3) := boundedDA cap d2 in if (n =? 0)%N then ([], d3) else fillDA n d3))).
  { intros d2 B. destruct (pick =? 1)%N; [eapply prstep_trans; [exact B| apply takeD_prstep]|].
    pose proof (boundedD_prstep cap d2) as C. destruct (boundedDA cap d2) as [n d3]. cbn [snd] in C.
    destruct (n =? 0)%N; cbn [snd]; [eapply prstep_trans; [exact B| exact C]|].
    eapply prstep_trans; [exact B| eapply prstep_trans; [exact C| apply fillD_prstep]]. }
  destruct ((pick =? 0)%N && negb (kind =? 0))%bool.
  - pose proof (hgetD_prstep kind d1) as B. destruct (hgetDA kind d1) as [g d2]. cbn [snd] in B.
    assert (B' : prstep d d2) by (eapply prstep_trans; [exact A| exact B]).
    destruct g as [[slot e]|]; [destruct (h_p e) as [o|]; cbn [snd]; [exact B'| apply TL; exact B']| apply TL; exact B'].
  - cbn [snd]. apply TL. exact A.
Qed.
 
 
Lemma zslice_bytes : forall lo hi l, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok l -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.zslice lo hi l).
Proof. intros lo hi l H. unfold zslice. apply bytes_ok_firstn. apply bytes_ok_skipn. exact H. Qed.

Lemma takeD_bytes : forall cap d, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_prog d) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok (fst (takeDA cap d)).
Proof.
  intros cap d H. unfold takeDA. pose proof (boundedD_prstep cap d) as (p & r & E & _). destruct (boundedDA cap d) as [w d1]. cbn [fst snd] in *.
  subst d1. rewrite upd_pr_prog. apply zslice_bytes. exact H.
Qed.
Lemma fillD_bytes : forall n d, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok (fst (fillDA n d)).
Proof. intros n d. unfold fillDA. destruct (fill_bytes (N.to_nat n) (d_rng d) []) as [bs x] eqn:E. cbn [fst].
  pose proof (fill_bytes_ok (N.to_nat n) (d_rng d) [] bytes_ok_nil) as B. rewrite E in B. exact B. Qed.

Lemma stageDf_bytes : forall cap kind d, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ArmSpecA.dinv d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok (fst (stageDfA cap kind d)).
Proof.
  intros cap kind d DI. pose proof (vw_prog _ (di_wf _ DI)) as PB. pose proof (di_bytes _ DI) as HB. unfold stageDfA.
  pose proof (choiceD_prstep 3 d) as (p0 & r0 & E0 & _). destruct (choiceDA 3 d) as [pick d1]. cbn [snd] in E0. 
  assert (PB1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok (d_prog d1)) by (rewrite E0, upd_pr_prog; exact PB).
  assert (TL : forall d2, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok (d_prog d2) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok (fst (if (pick =? 1)%N then takeDA cap d2 else let '(n, d3) := boundedDA cap d2 in if (n =? 0)%N then ([], d3) else fillDA n d3))).
  { intros d2 PB2. destruct (pick =? 1)%N; [apply takeD_bytes; exact PB2|].
    destruct (boundedDA cap d2) as [n d3]. destruct (n =? 0)%N; cbn [fst]; [apply bytes_ok_nil| apply fillD_bytes]. }
  destruct ((pick =? 0)%N && negb (kind =? 0))%bool; [| apply TL; exact PB1].
  pose proof (hgetD_prstep kind d1) as (p2 & r2 & E2 & _).
  unfold hgetDA in E2 |- *. destruct (choiceDA (DSL_HANDLES Lz) d1) as [start d1'] eqn:EC. cbn [fst snd] in E2 |- *.
  pose proof (choiceD_prstep (DSL_HANDLES Lz) d1) as (p3 & r3 & E3 & _). rewrite EC in E3. cbn [snd] in E3.
  assert (EH : d_h d1' = d_h d) by (rewrite E3, upd_pr_h, E0, upd_pr_h; reflexivity).
  assert (PB1' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok (d_prog d1')) by (rewrite E3, upd_pr_prog; exact PB1).
  destruct (hscan Lz _ 0 start kind (d_h d1')) as [slot|]; cbn [fst snd]; [| apply TL; exact PB1'].
  destruct (h_p (nthN slot (d_h d1') h_empty)) as [o|] eqn:EO; cbn [fst]; [| apply TL; exact PB1'].
  unfold zfirstn. apply bytes_ok_firstn. rewrite EH in EO.
  rewrite nthN_nth in EO. destruct (nth_in_or_default (N.to_nat slot) (d_h d) h_empty) as [HIN|HE]; [| rewrite HE in EO; discriminate EO].
  pose proof (proj1 (Forall_forall _ _) HB _ HIN) as HO. unfold hbytes_ok in HO. rewrite EO in HO.
  destruct o; cbn [DslZlib.zobj_bytes]; try apply bytes_ok_nil; apply HO; [left| right]; reflexivity.
Qed.
 
Lemma vnote_d_pcfe : forall fold l d, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d fold l d) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d fold l d) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out_bytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d fold l d) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out_bytes d + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength l.
Proof.
  intros fold l d. unfold vnote_d. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; dvcbn; repeat split; reflexivity.
Qed.
