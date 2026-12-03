(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZApiMisc.
Import ListNotations.
Open Scope Z_scope.

Lemma cb_zmsg : forall id, Forall (fun c => 0 < c < 256) (ZApiMisc.zmsg id).
Proof.
  intros id. unfold ZApiMisc.zmsg. destruct (id <? 0); [constructor|].
  assert (HB : forallb (fun s => forallb (fun c => (0 <? c) && (c <? 256)) (ZApiMisc.cbytes s)) ZApiMisc.zmsg_table = true)
    by (vm_compute; reflexivity).
  destruct (nth_in_or_default (Z.to_nat id) ZApiMisc.zmsg_table EmptyString) as [Hin|Heq].
  - rewrite forallb_forall in HB. specialize (HB _ Hin). rewrite forallb_forall in HB.
    apply Forall_forall. intros c Hc. specialize (HB c Hc). apply andb_prop in HB as [H1 H2].
    apply Z.ltb_lt in H1, H2. lia.
  - rewrite Heq. constructor.
Qed.
