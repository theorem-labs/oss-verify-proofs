(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Stream Require Window.
Open Scope Z_scope.

Section Input.
Context {Y : Type} (readable : heap -> word -> option Y).
Variables (m n : heap) (sp size src len dst cap : Z).
Variables (writes live : Z -> Prop).

Definition preserves (P : Z -> Prop) :=
  forall a, 0 <= a < 2^64 -> P a ->
    n (Z_to_bv 64 a) = m (Z_to_bv 64 a) /\
    (readable m (Z_to_bv 64 a) <> None -> readable n (Z_to_bv 64 a) <> None).

(* Inflate may change the stream and the destination. The saved registers,
   length cells and compressed input remain readable across the call. *)
Lemma freeze :
  (forall a, 0 <= a < 2^64 -> bv_unsigned (Z_to_bv 64 a) = a) ->
  0 <= size -> src + len <= sp -> dst + cap <= sp ->
  (dst + cap <= src \/ src + len <= dst) ->
  (forall a, writes a -> sp <= a < sp + size \/ dst <= a < dst + cap) ->
  (forall a, sp <= a -> ~ writes a -> live a) ->
  (forall a, src <= a < src + len -> ~ writes a -> live a) ->
  preserves live ->
  preserves (fun a => sp + size <= a \/ src <= a < src + len).
Proof.
  intros Unsigned S I D Disjoint Foot Stack Input Step.
  assert (Keep : forall a, sp + size <= a \/ src <= a < src + len -> live a).
  { intros a [T|T].
    - apply Stack; [lia|]. intros W. specialize (Foot a W). lia.
    - apply Input; [exact T|]. intros W. specialize (Foot a W). lia. }
  assert (Saved : holds (Window.saved (sp + size) src len m) n).
  { eapply local with (m := m).
    - intros w H. pose proof (bv_unsigned_in_range 64 w) as B.
      destruct (Step _ B (Keep _ H)) as [E _]. rewrite Z_to_bv_bv_unsigned in E. exact E.
    - split.
      + intros w. unfold Window.at_word, Window.caller, Window.prefix. simpl. lia.
      + split; intros w _; reflexivity. }
  intros a B P. split.
  - apply (Window.read _ _ _ m n Saved).
    unfold Window.at_word. rewrite Unsigned by exact B. exact P.
  - exact (proj2 (Step a B (Keep a P))).
Qed.
End Input.

(* Successive calls can replace the input buffer. Only bytes consumed
   from this buffer advance its pointer, even when total_in is larger. *)
Definition receive (header : Z -> Z -> Z -> Z -> Z -> Z -> Prop)
    (private : assertion) (m : heap)
    (src len ni ai tin dst produced ao tout : Z)
    (written : list Z -> Prop) (store : list Z -> Z -> list Z -> list Z)
    (old bytes : list Z) :=
  header ni ai tin (dst + produced) ao tout /\
  ni = src + (len - ai) /\ holds private m /\ written (store old 0 bytes).
