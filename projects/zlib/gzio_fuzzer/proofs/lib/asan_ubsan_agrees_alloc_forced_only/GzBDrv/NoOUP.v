(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import List ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzM.MOkP GzM.MOkPP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzADrv.NoOUG GzBDrv.NoOUR.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

Lemma noOUT_progf_agree : forall R1 R2, rel_agree R1 R2 -> forall {X} (t : itree node X), noOUT t ->
  forall mo, progf R1 t mo -> progf R2 t mo.
Proof.
  intros R1 R2 HA X t. induction t as [r0 | n k IH | k IH]; intros Hn mo H; cbn in Hn, H |- *.
  - exact I.
  - destruct Hn as [He Hk]. destruct H as [Hg Hall]. split; [exact Hg|].
    intros rsp mo' evs Hs. exact (IH rsp (Hk rsp) mo' (Hall rsp mo' evs (proj2 (HA n He mo rsp mo' evs) Hs))).
  - intros bs. exact (IH bs (Hn bs) mo (H bs)).
Qed.

Lemma ospecP_agree : forall R1 R2 {St A} (P : St -> Model -> Prop) (m : Monad.M St A) (Q : A -> St -> Model -> Prop),
  rel_agree R1 R2 -> noOUM m -> ospecP R1 P m Q -> ospecP R2 P m Q.
Proof.
  intros R1 R2 St A P m Q HA Hm [Ho Hp]. split.
  - intros s mo tr a s' mo' HP Hpath.
    exact (Ho s mo tr a s' mo' HP (noOUT_tpath_agree R2 R1 (rel_agree_sym R1 R2 HA) (m s) (Hm s) mo tr (Ok (a, s')) mo'
                                      Hpath)).
  - intros s mo HP. exact (noOUT_progf_agree R1 R2 HA (m s) (Hm s) mo (Hp s mo HP)).
Qed.
