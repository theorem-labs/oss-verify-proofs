(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

 
Lemma ztl_impl_bind_inv : forall segs atn {A B} (t : itree node A) (f : A -> itree node B) Q ms,
  impl segs atn (ITree.bind _ t f) Q ms -> impl segs atn t (fun r ms' => impl segs atn (f r) Q ms') ms.
Proof.
  intros segs atn A B t. induction t as [r | n k IH]; intros f Q ms H; cbn [ITree.bind] in H.
  - cbn [impl]. apply evt_done. exact H.
  - cbn [impl] in H |- *. eapply evt_mono; [exact H |]. intros ms1 [Hat Hk]. split; [exact Hat |].
    intros rsp. apply IH. exact (Hk rsp).
Qed.

Lemma ztl_implM_bind_inv : forall segs {St A B} (m : @M St A) (f : A -> @M St B) s Q ms,
  implM segs (mbind m f) s Q ms -> implM segs m s (fun a s' ms' => implM segs (f a) s' Q ms') ms.
Proof.
  intros segs St A B m f s Q ms H. unfold implM, mbind, ebind in *.
  apply ztl_impl_bind_inv in H. eapply impl_mono; [exact H |].
  intros [ | [a s'] ] ms' H'; cbn in *; [exact I | exact H'].
Qed.

 
Lemma ztl_impl_post_evt : forall segs atn {R} (t : itree node R) (Q1 Q : R -> machine_state -> Prop) ms,
  impl segs atn t Q1 ms -> (forall r ms', Q1 r ms' -> evt segs (Q r) ms') -> impl segs atn t Q ms.
Proof.
  intros segs atn R t. induction t as [r | n k IH]; intros Q1 Q ms H K; cbn [impl] in H |- *.
  - eapply evt_cut; [exact H |]. intros ms' Hq. exact (K r ms' Hq).
  - eapply evt_mono; [exact H |]. intros ms1 [Hat Hk]. split; [exact Hat |].
    intros rsp. eapply IH; [exact (Hk rsp) | exact K].
Qed.

Lemma ztl_implM_post_evt : forall segs {St A} (m : @M St A) s (Q1 Q : A -> St -> machine_state -> Prop) ms,
  implM segs m s Q1 ms -> (forall a s' ms', Q1 a s' ms' -> evt segs (Q a s') ms') -> implM segs m s Q ms.
Proof.
  intros segs St A m s Q1 Q ms H K. unfold implM in *.
  eapply ztl_impl_post_evt; [exact H |].
  intros [ | [a s'] ] ms' H'; cbn in H' |- *; [apply evt_done; exact I | exact (K a s' ms' H')].
Qed.

Section Tail.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.

   
  Lemma ztl_zliftS_sbind_ret : forall segs A B garb (m1 : gzhooks zgS -> ZIface.SM zgS A) (f : A -> B) d s Q ms,
    implM segs (zliftS dmalloc dfree garb m1 d) s (fun r s' ms' => Q (f (fst r), snd r) s' ms') ms ->
    implM segs (zliftS dmalloc dfree garb (fun hk => ZIface.sbind (m1 hk) (fun a => ZIface.sret (f a))) d) s Q ms.
  Proof using.
    intros segs A B garb m1 f d s Q ms H.
    pose proof (ZliftSKitP.zliftS_gs0 dmalloc dfree) as G0. unfold ZliftSKitP.zliftS_gs0_stmt in G0.
    rewrite G0 in H |- *. clear G0.
    unfold ZIface.sbind.
    destruct (m1 (hooksS garb) (gs0 d)) as [[a g] | bs k | c | k] eqn:E; cbn [Prog.mbind].
    - cbn [ZIface.sret fst snd].
      cbn [fst snd] in H.
      unfold bindD, retD in H |- *.
      apply ztl_implM_bind_inv in H.
      eapply implM_bind; [exact H |]. intros p s' ms' Hp. cbv beta in Hp.
      apply ztl_implM_bind_inv in Hp.
      eapply implM_bind; [exact Hp |]. intros p0 s'' ms'' Hp0. cbv beta in Hp0.
      exact Hp0.
    - apply implM_unr.
    - apply implM_unr.
    - apply implM_unr.
  Qed.

   
  Lemma ztl_zliftS_sbind_k : forall segs A B garb (m1 : gzhooks zgS -> ZIface.SM zgS A) (k : A -> ZIface.SM zgS B)
      (f : A -> B) d s Q ms,
    (forall a g0, k a g0 = ZIface.sret (f a) g0) ->
    implM segs (zliftS dmalloc dfree garb m1 d) s (fun r s' ms' => Q (f (fst r), snd r) s' ms') ms ->
    implM segs (zliftS dmalloc dfree garb (fun hk => ZIface.sbind (m1 hk) k) d) s Q ms.
  Proof using.
    intros segs A B garb m1 k f d s Q ms Hk H.
    pose proof (ZliftSKitP.zliftS_gs0 dmalloc dfree) as G0. unfold ZliftSKitP.zliftS_gs0_stmt in G0.
    rewrite G0 in H |- *. clear G0.
    unfold ZIface.sbind.
    destruct (m1 (hooksS garb) (gs0 d)) as [[a g] | bs k0 | c | k0] eqn:E; cbn [Prog.mbind].
    - cbn [fst snd]. rewrite Hk. cbn [ZIface.sret fst snd].
      cbn [fst snd] in H.
      unfold bindD, retD in H |- *.
      apply ztl_implM_bind_inv in H.
      eapply implM_bind; [exact H |]. intros p s' ms' Hp. cbv beta in Hp.
      apply ztl_implM_bind_inv in Hp.
      eapply implM_bind; [exact Hp |]. intros p0 s'' ms'' Hp0. cbv beta in Hp0.
      exact Hp0.
    - apply implM_unr.
    - apply implM_unr.
    - apply implM_unr.
  Qed.
End Tail.
