(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate P6AdlerIface to the zlib scripted driver library. *)
(* Modified by Theorem Labs, 2026-12: parameterize the Adler-32 machine statement by layout, input width and result and prove its frame rule. *)
(* Modified by Theorem Labs, 2026-12: use resource interpretations supplied by the runtime. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Framework Require Resource.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Checksum Require Access.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Checksum Require Import Spec.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

(* The three libraries give these operations different kernel names. Binding
   them here keeps clients of one build independent of the other two. *)
Record runtime := {
  register : bvmap 5 word -> bv 5 -> word;
  return_ok : word -> Prop;
  read_n : list Segment -> heap -> word -> nat -> option (list byte);
  slice : list Segment -> heap -> Z -> nat -> list Z;
  loaded : list Segment -> heap;
  pack_input : forall ss m p n, 0 <= p -> p + Z.of_nat n <= 2^64 ->
    (forall i, 0 <= i < Z.of_nat n -> exists b : byte, read_n ss m (Z_to_bv 64 (p+i)) 1 = Some [b]) ->
    holds (Resource.data (loaded ss) p (slice ss m p n)) m;
  unpack_input : forall ss m p bs, holds (Resource.data (loaded ss) p bs) m ->
    (forall i, 0 <= i < Z.of_nat (length bs) ->
      exists b : byte, read_n ss m (Z_to_bv 64 (p+i)) 1 = Some [b]) /\
    slice ss m p (length bs) = bs;
  preserved : bvmap 5 word -> bvmap 5 word -> Prop;
  footprint : heap -> heap -> list (word * Z) -> Prop;
  slice_length : forall ss m n a, length (slice ss m a n) = n;
  outside : forall m n base k, footprint m n [(base, k)] ->
    forall x, ~ (bv_unsigned base <= bv_unsigned x < bv_unsigned base + k) -> n x = m x
}.

Record layout := {
  semantics : runtime;
  segments : list Segment;
  entry : word;
  depth : Z;
  constants : heap -> Prop;
  execute : list Segment -> machine_state -> machine_state -> Prop;
  initial : bvmap 5 word -> word -> heap -> heap -> machine_state
}.
Record call := {
  regs : bvmap 5 word; ram : heap; rom : heap;
  ra : word; sp : Z; raw_length : Z
}.

Section Image.
Variable L : layout.
Local Abbreviation rt := (semantics L).
Local Abbreviation segs := (segments L).
Local Abbreviation k := (depth L).

Definition writes (s : call) : region :=
  fun x => sp s - k <= bv_unsigned x < sp s.

Variable w : width.
Variable below : bool.
Definition placement (p len top : Z) :=
  if below then p + len <= top-k else p + len <= top-k \/ top <= p.
Definition pre (s : call) (q : input) :=
  let len := Z.of_nat (length (contents q)) in
  register rt (regs s) 1 = ra s /\ return_ok rt (ra s) /\ register rt (regs s) 2 = Z_to_bv 64 (sp s) /\
  register rt (regs s) 10 = Z_to_bv 64 (seed q) /\ register rt (regs s) 11 = Z_to_bv 64 (pointer q) /\
  register rt (regs s) 12 = Z_to_bv 64 (raw_length s) /\ 0 <= raw_length s < 2^64 /\
  decode w (raw_length s) = len /\ 0 <= seed q < 2^64 /\ 1 <= pointer q /\
  pointer q + len < 2^64 /\ k <= sp s < 2^64 /\
  store_ok segs (ram s) (Z_to_bv 64 (sp s-k)) (Z.to_nat k) = true /\
  (1 <= len -> placement (pointer q) len (sp s)) /\
  constants L (ram s).

Definition returned (s : call) (value : Z) (n : heap) :=
  exists r, execute L segs (initial L (regs s) (entry L) (ram s) (rom s)) (initial L r (ra s) n (rom s)) /\
  register rt r 10 = Z_to_bv 64 value /\ preserved rt (regs s) r /\
  footprint rt (ram s) n [(Z_to_bv 64 (sp s-k), k)].

Definition reader := Access.Build_layout call ram writes pre
  (fun _ => Resource.direct (loaded rt segs)) returned.
Definition abi_for := Access.abi reader.

Variable digest : input -> Z.
Definition stack_frame top m n := footprint rt m n [(Z_to_bv 64 (top-k), k)].
Definition framed top m n :=
  stack_frame top m n /\ modifies (fun x => top-k <= bv_unsigned x < top) m n.

Definition native (effect : Z -> heap -> heap -> Prop) :=
  forall r m ro (ret : word) (top a p v len : Z),
  register rt r 1 = ret -> return_ok rt ret -> register rt r 2 = Z_to_bv 64 top ->
  register rt r 10 = Z_to_bv 64 a -> register rt r 11 = Z_to_bv 64 p -> register rt r 12 = Z_to_bv 64 v ->
  0 <= v < 2^64 -> decode w v = len -> 0 <= a < 2^64 ->
  1 <= p -> p + len < 2^64 -> k <= top < 2^64 ->
  store_ok segs m (Z_to_bv 64 (top-k)) (Z.to_nat k) = true ->
  (1 <= len -> placement p len top) -> constants L m ->
  (forall i, 0 <= i < len -> exists b : byte, read_n rt segs m (Z_to_bv 64 (p+i)) 1 = Some [b]) ->
  exists r' n, execute L segs (initial L r (entry L) m ro) (initial L r' ret n ro) /\
    register rt r' 10 = Z_to_bv 64 (digest (Build_input a p (slice rt segs m p (Z.to_nat len)))) /\
    preserved rt r r' /\ effect top m n.

Lemma lift_for : 0 <= k -> native stack_frame -> implements abi_for digest.
Proof.
  intros D H. apply (Access.lift reader).
  intros [r m ro ret top v] [a p bs].
  cbn [Access.setup reader]. unfold pre. cbn [regs ram rom ra sp raw_length seed pointer contents].
  intros (R1 & Ret & R2 & R10 & R11 & R12 & V & Len & A & P & Bound & Stack & Ok & Dis & Img) [Buf _].
  destruct (unpack_input rt segs m p bs Buf) as [Read Data].
  destruct (H r m ro ret top a p v _ R1 Ret R2 R10 R11 R12 V Len A P Bound Stack Ok Dis Img Read)
    as (r' & n & Run & Val & Keep & Mod).
  rewrite Nat2Z.id, Data in Val.
  exists n. split.
  - exists r'. exact (conj Run (conj Val (conj Keep Mod))).
  - intros x X. apply (outside rt _ _ _ _ Mod x).
    change (~ (top - k <= bv_unsigned x < top)) in X.
    rewrite Z_to_bv_unsigned, bv_wrap_small; [lia|].
    change (bv_modulus 64) with (2 ^ 64). lia.
Qed.

Lemma lower_for : implements abi_for digest -> native framed.
Proof.
  intros H r m ro ret top a p v len R1 Ret R2 R10 R11 R12 V Len A P Bound Stack Ok Dis Img Read.
  set (s := Build_call r m ro ret top v).
  set (q := Build_input a p (slice rt segs m p (Z.to_nat len))).
  assert (E : Z.of_nat (length (contents q)) = len).
  { unfold q. cbn [contents]. rewrite slice_length, Z2Nat.id; [reflexivity|].
    rewrite <- Len. destruct w; cbn [decode]; [apply Z.mod_pos_bound; lia|exact (proj1 V)]. }
  assert (Ready : pre s q).
  { unfold pre. rewrite E. unfold s, q. cbn [regs ram ra sp raw_length seed pointer contents].
    repeat first [assumption | reflexivity | split]. }
  assert (Sep : apart (writes s) (span q)).
  { apply separate_stack. rewrite E. intros N. specialize (Dis N). unfold placement in Dis. destruct below; auto. }
  assert (N : Z.of_nat (Z.to_nat len) = len).
  { unfold q in E. cbn [contents] in E. now rewrite slice_length in E. }
  destruct (Access.run reader digest H s q Ready) as (n & (r' & Run & Val & Keep & Mod) & W & _).
  - intros x X [Y|Y]; [exact (Sep x X Y)|contradiction].
  - split; [|exact I]. apply (pack_input rt); [lia| |].
    + lia.
    + rewrite N. exact Read.
  - exists r', n. exact (conj Run (conj Val (conj Keep (conj Mod W)))).
Qed.
End Image.

Section NarrowCalls.
Definition abi L := abi_for L Narrow false.
Definition lift L := lift_for L Narrow false.
Definition lower L := lower_for L Narrow false.
End NarrowCalls.
