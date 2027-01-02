(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_hsiteS A_hsiteSA ASegKitA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation aptrA := AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
Implicit Types d : DS.

Section Sim.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Lemma hdrop_sim : forall (k : nat) (i : N) (b kind : Z) (hs : list (handle DslZlibS.zobj)) (cs : list (Z * Z * Z)),
    hs_rel hp hs cs -> length hs = 16%nat -> 0 <= b ->
    match hscan DslZlib.Lz k i (Z.to_N b mod 16)%N kind hs with
    | Some slot => ASegKitA.hdrop_scanA cs (b + Z.of_N i) k kind = Some (Z.of_N slot) /\ (slot < 16)%N /\ h_kind (nthN slot hs h_empty) = kind
    | None => ASegKitA.hdrop_scanA cs (b + Z.of_N i) k kind = None
    end.
  Proof.
    induction k as [|k IH]; intros i b kind hs cs HR LEN B0; cbn [hscan ASegKitA.hdrop_scanA]; [reflexivity|].
    change (DslState.DSL_HANDLES DslZlib.Lz) with 16%N.
    pose proof (hs_rel_length hp hs cs HR) as LC.
    set (slot := ((Z.to_N b mod 16 + i) mod 16)%N).
    assert (SLT : (slot < 16)%N) by (subst slot; apply N.mod_upper_bound; lia).
    assert (ESZ : (b + Z.of_N i) mod 16 = Z.of_N slot).
    { subst slot. rewrite N2Z.inj_mod, N2Z.inj_add, N2Z.inj_mod, Z2N.id by lia. cbn [Z.of_N]. rewrite Zplus_mod_idemp_l. reflexivity. }
    rewrite ESZ. replace (Z.to_nat (Z.of_N slot)) with (N.to_nat slot) by lia.
    destruct (nth_error cs (N.to_nat slot)) as [[[k0 p0] n0]|] eqn:E.
    2:{ exfalso. apply nth_error_None in E. lia. }
    pose proof (hs_rel_nth hp hs cs (N.to_nat slot) h_empty (0, 0, 0) HR ltac:(lia)) as HRn.
    rewrite (nth_error_nth _ _ _ E) in HRn. rewrite <- nthN_nth in HRn. destruct HRn as (Hk & Hp & Pr & Hn).
    subst k0 n0.
    destruct (Z.eqb_spec (h_kind (nthN slot hs h_empty)) kind) as [EK|NK].
    - split; [reflexivity|]. split; [exact SLT| exact EK].
    - replace (b + Z.of_N i + 1) with (b + Z.of_N (N.succ i)) by lia. apply IH; assumption.
  Qed.
End Sim.
