(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS DslZlibDS GzCloseOI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SysWfKeepD SysOkD RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require FrameKeep.
Section Repeat.
  Context {St ptr : Type}.
  #[local] Abbreviation md := (MD St ptr zt zobj).
  #[local] Abbreviation kw := (@KW St ptr sys_ok _).
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St) (free : ptr -> M St unit).
  Variable tgt : DslTargetD St ptr zt zobj.
  Hypothesis clear : forall i, kw (dsl_hclear (dtD_kill tgt) i).
  Hypothesis finish : kw (dtD_end tgt).
  Local Ltac atom :=
    lazymatch goal with
    | |- KHSa _ _ (bindD _ _) => apply KHSa_bind; [|intros ?]
    | |- KHSa _ _ (ret _) => apply KHSa_ret
    | |- KHSa _ _ getD => apply KHSa_get
    | |- KHSa _ _ unrD => apply KHSa_unr
    | |- KHSa _ _ (modify _) => apply KHSa_modify; intros; reflexivity
    | |- KHSa _ _ (if ?b then _ else _) => destruct b
    | |- KHSa _ _ (dsl_vnote _ _ _ _) => apply KHSa_of, KHS_vnote_v
    | |- KHSa _ _ frame_hdrD => apply KHSa_of, FrameKeep.frame_header
    | |- KHSa _ _ (liftP _) => apply KHSa_liftP
    end.
  Lemma unreach : @KHS St ptr _ (dsl_unreachedD get_so set_so tgt).
  Proof.
    assert (U : forall fuel n, @KHS St ptr _ (unreached_loopD fuel n)).
    { induction fuel as [|k IH]; intros n h S; cbn [unreached_loopD]; unfold unreached_stepD;
       repeat first [lazymatch goal with |- KHSa _ _ (unreached_loopD _ _) => apply IH end|atom]. }
    intros h S. unfold dsl_unreachedD. repeat first [lazymatch goal with |- KHSa _ _ (unreached_loopD _ _) => apply U end|atom].
  Qed.
  Lemma kw_sequence {A} n (f : N -> md A) : (forall i, kw (f i)) -> kw (mrep n f).
  Proof. intros F. unfold mrep. generalize 0%N as i. generalize (@nil A) as acc.
    induction (N.to_nat n); intros acc i; cbn [mrep_aux]; [apply KW_ret|apply KW_bind; [apply F|intros; apply IHn0]]. Qed.
  Lemma teardown : kw (teardownD tgt).
  Proof.
    assert (C : forall k, kw (clear_kindD tgt k)).
    { intros k. unfold clear_kindD. apply KW_bind; [apply kw_sequence|intros; apply KW_ret].
      intros i. apply KW_bind; [apply KW_of_KHS, KHS_handle_at|intros e; apply KW_if; [apply clear|apply KW_ret]]. }
    assert (D : forall k, kw (clear_kinds_descD tgt k)).
    { induction k; cbn [clear_kinds_descD]; [apply KW_ret|apply KW_bind; [apply C|intros; assumption]]. }
    unfold teardownD. apply KW_bind; [apply D|intros; apply KW_bind; [apply kw_sequence, clear|intros; apply KW_ret]].
  Qed.
  Lemma release : @KHS St ptr _ (arena_releaseD free).
  Proof. intros h S. unfold arena_releaseD. apply KHSa_bind; [apply KHSa_get|intros d].
    induction (d_arena d) as [|[p n] bs IH]; cbn [free_blocksD]; [apply KHSa_ret|apply KHSa_bind; [apply KHSa_liftP|intros; exact IH]]. Qed.
  Lemma summary rep : @KHS St ptr _ (summaryD get_so set_so tgt rep).
  Proof. intros h S. unfold summaryD, emit_raw, emitD. repeat atom. Qed.
  Lemma tail rep : kw (bindD (dsl_unreachedD get_so set_so tgt) (fun _ =>
    bindD (teardownD tgt) (fun _ => bindD (dtD_end tgt) (fun _ =>
    bindD (arena_releaseD free) (fun _ => bindD (summaryD get_so set_so tgt rep) (fun _ =>
    bindD getD (fun d => ret (d_failed d, d_saw_liberr d)))))))).
  Proof.
    apply KW_bind; [apply KW_of_KHS, unreach|intros; apply KW_bind; [apply teardown|]].
    intros. apply KW_bind; [apply finish|intros; apply KW_bind; [apply KW_of_KHS, release|]].
    intros. apply KW_bind; [apply KW_of_KHS, summary|intros; apply KW_bind; [apply KW_of_KHS; intros h S; apply KHSa_get|intros; apply KW_ret]].
  Qed.
  Lemma end_hook : kw (@z_endS St ptr).
  Proof.
    unfold z_endS, tget, tput. apply dT_bind with (R := fun t d => sys_ok (zt_sys t) /\ okg d).
    - apply dT_pure. intros d P. exact P.
    - intros t. apply dT_modify. intros d [W O]. exact (conj (spine_sysok_end t W) O).
  Qed.
End Repeat.

Lemma closable {ptr} (d : dstate ptr zt zobj) : OKH (d_h d) -> okg d.
Proof.
  intros C i g V. apply GzCloseOI.gzclose_ok_of_OI_D.
  revert i V. induction (d_h d) as [|e hs IH]; intros i V; cbn [nthN] in V; [discriminate|].
  inversion C as [|e' hs' He Hs]; subst. destruct (i =? 0)%N.
  - rewrite V in He. exact He.
  - exact (IH Hs _ V).
Qed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import TsafeQA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokLogicSA MokTickSA.
Lemma attach {rc : runConstT} nm {A} m P Q :
  MokLogicSA.dspecT nm P m Q -> @KW PStateA AsanCtrl.aptr sys_ok A m ->
  MokLogicSA.dspecT nm (fun d s mo R ar n => P d s mo R ar n /\ (sys_ok (zt_sys (d_t d)) /\ okg d)) m
    (fun a d s mo R ar n => Q a d s mo R ar n /\ sys_ok (zt_sys (d_t d))).
Proof.
  intros B W d s mo R ar n [H F]. eapply tsafeQ_epost_mono;
    [eapply MokTickSA.tsafeQ_tall; [exact (B d s mo R ar n H)|exact (W d s F)]|].
  intros [[x d'] s'] R' ar' mo' _ [(n' & L & H') [W' _]].
  exact (ex_intro _ n' (conj L (conj H' W'))).
Qed.
