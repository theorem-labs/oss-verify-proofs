(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState KitFacts VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LawsGlueA LibLawsFdSlotA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A34_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A34_icpt SA_A34_forget.
Import -(notations) DslBytes DslState DState VmCells DslZlibS.
Open Scope Z_scope.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation ablk3 := (AsanCtrl.aptr * Z * Z)%type.

Section Op34.
  Context {rc : runConstT}.
  Variable librep : ArmStmtSA.mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Hypothesis LR_KINDS : LawsGlueA.LR_KINDS_lawA librep hp.
  Hypothesis LR_FD34 : LibLawsFdSlotA.LR_FD_SLOT_lawA librep.

  Lemma sa34_fd_words m d c LA LBL i fd k p n :
    librep m d (ArmStmtSA.pws c) LA LBL -> (i < 16)%nat ->
    h_p (nth i (d_h d) h_empty) = Some (ZO_fd fd) ->
    nth_error (mv_h c) i = Some (k,p,n) ->
    p = fd+1 /\ h_n (nth i (d_h d) h_empty) = fd.
  Proof.
    intros LR IR HD HC.
    pose proof (LR_FD34 m d (ArmStmtSA.pws c) LA LBL (N.of_nat i) fd LR ltac:(lia)) as FD.
    rewrite !KitFacts.nthN_nth, !Nat2N.id in FD. destruct (FD HD) as [P H].
    assert (E : nth_error (ArmStmtSA.pws c) i = Some p).
    { unfold ArmStmtSA.pws. rewrite nth_error_map, HC. reflexivity. }
    rewrite (nth_error_nth _ _ 0 E) in P. exact (conj P H).
  Qed.

  Lemma sa34_fd_match m d c LA LBL fd i :
    librep m d (ArmStmtSA.pws c) LA LBL -> VmRepA.hs_rel hp (d_h d) (mv_h c) ->
    length (d_h d) = 16%nat -> (i < 16)%nat ->
    (S_A34_proof.ff_match K_FD (same_fd fd) (nth i (d_h d) h_empty) = true <->
     exists n, nth_error (mv_h c) i = Some (6,fd+1,n)).
  Proof.
    intros LR HR LEN IR. assert (IB : (i < length (d_h d))%nat) by lia.
    pose proof (VmRepA.hs_rel_length hp _ _ HR) as LC.
    pose proof (VmRepA.hs_rel_nth hp _ _ i h_empty hzero HR IB) as R.
    assert (IC : (i < length (mv_h c))%nat) by lia.
    pose proof (nth_error_nth' (mv_h c) hzero IC) as E.
    destruct (nth i (mv_h c) hzero) as [[k p] n] eqn:ROW.
    cbn in R. destruct R as (K & _ & _ & N).
    assert (IN : In (nth i (d_h d) h_empty) (d_h d)) by (apply nth_In; exact IB).
    pose proof (LR_KINDS m d (ArmStmtSA.pws c) LA LBL (nth i (d_h d) h_empty) LR IN) as (_ & _ & _ & _ & _ & _ & _ & KF).
    unfold S_A34_proof.ff_match. split.
    - intro M. apply andb_true_iff in M as [HK MF]. apply Z.eqb_eq in HK.
      destruct (proj1 KF HK) as [f HF]. rewrite HF in MF. cbn [same_fd] in MF. apply Z.eqb_eq in MF. subst f.
      destruct (sa34_fd_words _ _ _ _ _ _ _ _ _ _ LR IR HF E) as [P _]. exists n. rewrite E, K, HK, P. reflexivity.
    - intros [n' EQ]. rewrite E in EQ. injection EQ as KE PE NE. subst k p n'.
      assert (HK : h_kind (nth i (d_h d) h_empty) = K_FD) by (unfold K_FD; lia).
      destruct (proj1 KF HK) as [f HF]. destruct (sa34_fd_words _ _ _ _ _ _ _ _ _ _ LR IR HF E) as [P _].
      assert (f = fd) by lia. subst f. rewrite HK, HF. cbn [same_fd]. rewrite !Z.eqb_refl. reflexivity.
  Qed.

  Lemma sa34_forget_model m d c LA LBL fd i n :
    librep m d (ArmStmtSA.pws c) LA LBL -> VmRepA.hs_rel hp (d_h d) (mv_h c) ->
    length (d_h d) = 16%nat -> 0 <= i < 16 -> SA_A34_forget.forget34_prior c (fd+1) i ->
    nth_error (mv_h c) (Z.to_nat i) = Some (6,fd+1,n) ->
    forget_fd fd (d_h d) = forget_slot (N.of_nat (Z.to_nat i)) (d_h d).
  Proof.
    intros LR HR LEN IR PRIOR HIT. apply SA_A34_icpt.sa34_first_fd_row; [lia| |].
    - intros j J. destruct (S_A34_proof.ff_match K_FD (same_fd fd) (nth j (d_h d) h_empty)) eqn:M; [|reflexivity].
      destruct (proj1 (sa34_fd_match _ _ _ _ _ _ j LR HR LEN ltac:(lia)) M) as [w E].
      exfalso. apply (PRIOR (Z.of_nat j) w ltac:(lia)). rewrite Nat2Z.id. exact E.
    - apply (proj2 (sa34_fd_match m d c LA LBL fd (Z.to_nat i) LR HR LEN ltac:(lia))). now exists n.
  Qed.
End Op34.
