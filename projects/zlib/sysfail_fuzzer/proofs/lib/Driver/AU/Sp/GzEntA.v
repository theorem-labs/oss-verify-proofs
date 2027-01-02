(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LawsGlueA.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
Local Notation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).

 
Lemma gz_entA_nthN_in {X : Type} : forall (l : list X) (n : N) (x0 : X), In (nthN n l x0) l \/ nthN n l x0 = x0.
Proof.
  induction l as [|x t IH]; intros n x0; cbn.
  - right; reflexivity.
  - destruct (n =? 0)%N.
    + left; left; reflexivity.
    + destruct (IH (N.pred n) x0) as [I|I]; [left; right; exact I | right; exact I].
Qed.

Section GzEntA.
  Variable librep : ArmStmtSAU.mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

   
  Hypothesis LR_KINDS : LawsGlueA.LR_KINDS_lawA librep hp.

  Lemma gz_entA : forall (m : ArmStmtSAU.mem) (d : DS) (ps : list Z) (LA LBL : list ablk3) (slot : N) e,
    librep m d ps LA LBL ->
    ArmSpecSA.dinv d -> (slot < 16)%N -> e = nthN slot (d_h d) h_empty -> h_kind e = K_GZ -> h_p e <> None ->
    (exists g : GzStateS.gzst, h_p e = Some (ZO_gz g)) /\ 0 <= h_n e < 2^64.
  Proof.
    intros m d ps LA LBL slot e LR DI SL EE HK HPN.
    assert (IN : In e (d_h d)).
    { destruct (gz_entA_nthN_in (d_h d) slot h_empty) as [I|I]; rewrite <- EE in I; [exact I|].
      exfalso. apply HPN. rewrite I. reflexivity. }
    split.
    - destruct (LR_KINDS m d ps LA LBL e LR IN) as (_ & _ & _ & _ & _ & _ & KG & _).
      exact (proj1 KG HK).
    - destruct DI as [WF _ _ _ _ _].
      first [ pose proof (@vw_h _ _ d WF) as VH | pose proof (vw_h d WF) as VH | pose proof (vw_h WF) as VH ].
      rewrite Forall_forall in VH. exact (proj2 (VH e IN)).
  Qed.
End GzEntA.
