(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITree Exec.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).



Definition gz_stalled (d : DS) : Prop :=
  exists i g, h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g)
              /\ GzStateS.gz_mode g = GzStateS.GZ_READ /\ GzStateS.gz_again g <> 0.



Definition errno_rel (d1 d2 : DS) : Prop :=
  d2 = sd_t d1 (zt_set_errno (d_t d1) (zt_errno (d_t d2)))
  /\ (zt_errno (d_t d1) = zt_errno (d_t d2) \/ ~ gz_stalled d1).



Inductive teq {node R : Type} : ITree.itree node R -> ITree.itree node R -> Prop :=
| teq_ret : forall r : R, teq (ITree.Ret r) (ITree.Ret r)
| teq_vis : forall (n : node) (k k' : ITree.resp -> ITree.itree node R),
    (forall rsp, teq (k rsp) (k' rsp)) -> teq (ITree.Vis n k) (ITree.Vis n k').

Lemma teq_refl : forall {node R : Type} (t : ITree.itree node R), teq t t.
Proof. intros node R t. induction t as [r|n k IH]; constructor; auto. Qed.

Lemma teq_sym : forall {node R : Type} (t t' : ITree.itree node R), teq t t' -> teq t' t.
Proof. intros node R t t' H. induction H as [r|n k k' Hk IH]; constructor; auto. Qed.

 
Lemma teq_impl : forall {node : Type} segs at_node {R : Type} (t t' : ITree.itree node R) Q ms,
  teq t t' -> ITree.impl segs at_node t Q ms -> ITree.impl segs at_node t' Q ms.
Proof.
  intros node segs at_node R t t' Q ms H. revert ms. induction H as [r|n k k' Hk IH]; intros ms Hi; cbn in *.
  - exact Hi.
  - eapply Exec.evt_mono; [exact Hi|]. intros ms1 [Hat HK]. split; [exact Hat|]. intros rsp. apply IH. apply HK.
Qed.

Lemma teq_ttrace : forall {node : Type} nstep nexit {R : Type} (t t' : ITree.itree node R) mo tr,
  teq t t' -> ITree.ttrace nstep nexit t mo tr -> ITree.ttrace nstep nexit t' mo tr.
Proof.
  intros node nstep nexit R t t' mo tr H. revert mo tr. induction H as [r|n k k' Hk IH]; intros mo tr Ht; cbn in *.
  - exact Ht.
  - destruct Ht as [Hex|(rsp & mo' & evs & tr' & Hst & Hk' & E)]; [left; exact Hex|].
    right. exists rsp, mo', evs, tr'. split; [exact Hst|]. split; [apply IH; exact Hk'| exact E].
Qed.

Lemma teq_tsafe : forall {node : Type} nstep nsafe {R : Type} (t t' : ITree.itree node R) mo,
  teq t t' -> ITree.tsafe nstep nsafe t mo -> ITree.tsafe nstep nsafe t' mo.
Proof.
  intros node nstep nsafe R t t' mo H. revert mo. induction H as [r|n k k' Hk IH]; intros mo Hs; cbn in *.
  - exact Hs.
  - destruct Hs as [Hn HK]. split; [exact Hn|]. intros rsp mo' evs Hst. apply IH. exact (HK rsp mo' evs Hst).
Qed.

Lemma teq_tpath : forall {node : Type} nstep {R : Type} (t t' : ITree.itree node R) mo tr r mo',
  teq t t' -> ITree.tpath nstep t mo tr r mo' -> ITree.tpath nstep t' mo tr r mo'.
Proof.
  intros node nstep R t t' mo tr r mo' H. revert mo tr. induction H as [r0|n k k' Hk IH]; intros mo tr Hp; cbn in *.
  - exact Hp.
  - destruct Hp as (rsp & mo1 & evs & tr' & Hst & Hk' & E). exists rsp, mo1, evs, tr'.
    split; [exact Hst|]. split; [apply IH; exact Hk'| exact E].
Qed.

Lemma teq_texit : forall {node : Type} nstep nexit {R : Type} (t t' : ITree.itree node R) mo tr,
  teq t t' -> ITree.texit nstep nexit t mo tr -> ITree.texit nstep nexit t' mo tr.
Proof.
  intros node nstep nexit R t t' mo tr H. revert mo tr. induction H as [r|n k k' Hk IH]; intros mo tr Ht; cbn in *.
  - exact Ht.
  - destruct Ht as [Hex|(rsp & mo' & evs & tr' & Hst & Hk' & E)]; [left; exact Hex|].
    right. exists rsp, mo', evs, tr'. split; [exact Hst|]. split; [apply IH; exact Hk'| exact E].
Qed.



Definition runD_zlibS_errno_ni_stmt (zstep : N -> DslMonad.MD PState bptr zt zobj Z) : Prop :=
  forall (zser_def : zt -> Z -> zstrm -> deflate_state -> list Z) (zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z)
         (zser_gz : zt -> Z -> GzStateS.gzst -> list Z) (zser_fd : zt -> Z -> list Z),
  (forall t e n z ds, zser_def (zt_set_errno t e) n z ds = zser_def t n z ds) ->
  (forall t e n z st, zser_inf (zt_set_errno t e) n z st = zser_inf t n z st) ->
  (forall t e n g, zser_gz (zt_set_errno t e) n g = zser_gz t n g) ->
  (forall t e n, zser_fd (zt_set_errno t e) n = zser_fd t n) ->
  forall (e0 e0' bitmap : Z) (config payload : list Z) (s : PState),
    teq (runD_zlibSP_e zstep ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsD.zkillD_gzP zser_def zser_inf zser_gz zser_fd
                       e0 bitmap config payload s)
        (runD_zlibSP_e zstep ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsD.zkillD_gzP zser_def zser_inf zser_gz zser_fd
                       e0' bitmap config payload s).
