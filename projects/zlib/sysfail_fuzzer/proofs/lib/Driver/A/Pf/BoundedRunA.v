(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 H_u16 H_bounded.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS A_hsiteSA A_vop_libA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import BoundedSimA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA DslZlibS.zt DslZlibS.zobj).

 
Tactic Notation "showbd" string(tag) := idtac tag; match goal with |- ?G => idtac G end; fail 1.

 
Definition boundedDA (cap : N) (d : DS) : N * DS :=
  let '(x, d1) := VLA.u16DSA d in
  ((Z.to_N x mod ((if (DslState.DSL_BUF_MAX DslZlib.Lz <? cap)%N then DslState.DSL_BUF_MAX DslZlib.Lz else cap) + 1))%N, d1).

Lemma dsl_bounded_evalSA : forall (cap : N) (d : DS) (s : PStateA),
  (DslPrimD.dsl_bounded DslZlib.Lz cap : MDA N) d s = Monad.mret (boundedDA cap d) s.
Proof.
  assert (BE : forall (A B : Type) (m0 : MDA A) (f : A -> MDA B) (d0 : DS) s0 (x : A * DS),
      m0 d0 s0 = Monad.mret x s0 -> bindD m0 f d0 s0 = f (fst x) (snd x) s0)
    by (intros A B m0 f d0 s0 x E; unfold bindD, Monad.mbind; cbv beta; rewrite E; reflexivity).
  intros cap d s. unfold DslPrimD.dsl_bounded.
  first [ (rewrite (BE _ _ _ _ d s (VLA.u16DSA d) (VLA.dsl_u16_evalSA d s)); cbv beta;
           unfold boundedDA; destruct (VLA.u16DSA d) as [x d1]; cbn [fst snd]; reflexivity)
        | showbd "BOUNDED" ].
Qed.

Section BoundedRunA.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variables PAY CFG : Z.

  Lemma bounded_simA : forall (cap : N) (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
    Z.of_N (fst (boundedDA cap d)) = bounded_val c (to_bytes (d_prog d)) (Z.of_N cap)
    /\ vm_rel hp PAY CFG (snd (boundedDA cap d)) (set_pc c (u16_pc c (to_bytes (d_prog d))))
    /\ vm_wf (snd (boundedDA cap d)) /\ HSA.dkeepA d (snd (boundedDA cap d)).
  Proof using hp PAY CFG.
    intros cap d c R WF. unfold boundedDA, bounded_val, cap_clamp.
    pose proof (u16_simA hp PAY CFG d c R WF) as (A & R1 & W1 & K1).
    destruct (VLA.u16DSA d) as [x d1]. cbn [fst snd] in *. subst x.
    pose proof (vw_cur _ WF) as CUR. pose proof R as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (u16_bounds (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c) ltac:(rewrite E3, E5; lia)) as [B _].
    fold (u16_val c (to_bytes (d_prog d))) in B.
    split; [| split; [exact R1| split; [exact W1| exact K1]]].
    set (M := DSL_BUF_MAX) in *. assert (M0 : 0 <= M) by (subst M; unfold DSL_BUF_MAX; lia).
    change (DslState.DSL_BUF_MAX DslZlib.Lz) with (Z.to_N M).
    destruct (N.ltb_spec (Z.to_N M) cap) as [LT|GE].
    - replace (M <? Z.of_N cap) with true by (symmetry; apply Z.ltb_lt; lia).
      rewrite N2Z.inj_mod, N2Z.inj_add, !Z2N.id by lia. cbn [Z.of_N]. reflexivity.
    - replace (M <? Z.of_N cap) with false by (symmetry; apply Z.ltb_ge; lia).
      rewrite N2Z.inj_mod, N2Z.inj_add, Z2N.id by lia. cbn [Z.of_N]. reflexivity.
  Qed.
End BoundedRunA.
