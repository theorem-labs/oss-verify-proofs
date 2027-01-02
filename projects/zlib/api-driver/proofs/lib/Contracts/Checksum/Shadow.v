(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate CkAIface to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/CkA/CkAIface.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
(* Modified by Theorem Labs, 2026-12: abstract the checksum image, register layout and stack range and prove the frame rule. *)
(* Modified by Theorem Labs, 2026-12: use resource interpretations supplied by the runtime. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Framework Require Resource.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Checksum Require Access.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Checksum Require Import Spec.
Import ListNotations.
Open Scope Z_scope.

Definition footprint := Z -> nat -> Prop.

(* The native proofs have distinct register and execution definitions.
   Only the two links instantiate them. *)
Record runtime := {
  pack : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word), bvmap 5 word;
  return_pc : word -> word;
  rom : list Segment -> heap;
  memory : list Segment -> heap -> Prop;
  stack : list Segment -> heap -> Z -> Z -> Prop;
  monotone : list Segment -> heap -> heap -> Prop;
  range : footprint -> Z -> Z -> Prop;
  high_start : Z;
  monitor : footprint -> Z -> list Z -> assertion;
  below_stack : forall R p bs lo, high_start <= lo ->
    p + Z.of_nat (length bs) <= lo \/ p + Z.of_nat (length bs) <= 2^47 ->
    apart (fun x => lo <= bv_unsigned x) (support (monitor R p bs));
  execute : list Segment -> footprint -> machine_state -> machine_state -> Prop
}.

Record layout := {
  semantics : runtime;
  segments : list Segment;
  entry : Z;
  depth : Z;
  got : heap -> Prop;
  shadow_base : heap -> Prop;
  image_range : footprint -> Prop
}.

Record call := {
  access : footprint;
  ra : word; sp : word; gp : word; tp : word;
  t0 : word; t1 : word; t2 : word; s0 : word; s1 : word;
  a0 : word; a1 : word; a2 : word; a3 : word; a4 : word; a5 : word; a6 : word; a7 : word;
  s2 : word; s3 : word; s4 : word; s5 : word; s6 : word; s7 : word;
  s8 : word; s9 : word; s10 : word; s11 : word;
  t3 : word; t4 : word; t5 : word; t6 : word;
  fr : bvmap 5 word; fc : bv 32; ram : heap; lo : Z; raw_length : Z
}.

Section Image.
Variable L : layout.
Local Abbreviation rt := (semantics L).
Local Abbreviation segs := (segments L).
Local Abbreviation k := (depth L).
Definition writes (s : call) : region :=
  fun x => bv_unsigned (sp s) - k <= bv_unsigned x < bv_unsigned (sp s).

Variable w : width.
Definition pre (s : call) (q : input) :=
  let len := Z.of_nat (length (contents q)) in
  memory rt segs (ram s) /\ stack rt segs (ram s) (lo s) (bv_unsigned (sp s)) /\
  lo s <= bv_unsigned (sp s) - k /\ high_start rt <= lo s /\ got L (ram s) /\ shadow_base L (ram s) /\
  a0 s = Z_to_bv 64 (seed q) /\ 0 <= seed q < 2^64 /\
  a1 s = Z_to_bv 64 (pointer q) /\ 1 <= pointer q /\
  (pointer q + len <= lo s \/ (bv_unsigned (sp s) <= pointer q /\ pointer q + len <= 2^47)) /\
  a2 s = Z_to_bv 64 (raw_length s) /\ match w with Narrow => 0 <= raw_length s < 2^64 | Wide => True end /\
  decode w (raw_length s) = len /\
  image_range L (access s) /\ range rt (access s) (lo s) (bv_unsigned (sp s) - lo s).

Definition cpu (r f : bvmap 5 word) (pc : word) (status : bv 32) (m : heap) : machine_state :=
  {| ms_regs := r; ms_fregs := f; ms_pc_val := pc; ms_svc_pending := None;
     ms_resv := None; ms_fcsr := status; ms_mem := m; ms_rom := rom rt segs |}.

Definition start (s : call) :=
  cpu (pack rt (ra s) (sp s) (gp s) (tp s) (t0 s) (t1 s) (t2 s) (s0 s) (s1 s)
      (a0 s) (a1 s) (a2 s) (a3 s) (a4 s) (a5 s) (a6 s) (a7 s)
      (s2 s) (s3 s) (s4 s) (s5 s) (s6 s) (s7 s) (s8 s) (s9 s) (s10 s) (s11 s)
      (t3 s) (t4 s) (t5 s) (t6 s))
     (fr s) (Z_to_bv 64 (entry L)) (fc s) (ram s).

Definition post (s : call) (result : Z) (ms : machine_state) :=
  exists u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 n,
    ms = cpu (pack rt (ra s) (sp s) (gp s) (tp s) u0 u1 u2 (s0 s) (s1 s)
              (Z_to_bv 64 result) b1 b2 b3 b4 b5 b6 b7
              (s2 s) (s3 s) (s4 s) (s5 s) (s6 s) (s7 s) (s8 s) (s9 s) (s10 s) (s11 s)
              u3 u4 u5 u6) (fr s) (return_pc rt (ra s)) (fc s) n /\
    (* The native outside predicate ends its list of write ranges in True. *)
    (forall x, (~ writes s x /\ True) -> n x = ram s x) /\
    monotone rt segs (ram s) n /\ memory rt segs n /\ stack rt segs n (lo s) (bv_unsigned (sp s)).

Definition returned s result (n : heap) :=
  exists ms, execute rt segs (access s) (start s) ms /\ post s result ms /\ ms_mem ms = n.

Definition reader := Access.Build_layout call ram writes pre
  (fun s => Resource.Build_interpretation (rom rt segs) (monitor rt (access s))) returned.
Definition abi_for := Access.abi reader.

Definition live s q := holds (Resource.footprint (Access.block reader s q)) (ram s).

Variable digest : input -> Z.
Definition native := forall s q, pre s q -> live s q ->
  exists ms, execute rt segs (access s) (start s) ms /\ post s (digest q) ms.

Lemma lift_for : native -> implements abi_for digest.
Proof.
  intros H. apply (Access.lift reader). intros s q Ready Buffer.
  destruct (H s q Ready Buffer) as (ms & Run & Post).
  exists (ms_mem ms). split.
  - exists ms. exact (conj Run (conj Post eq_refl)).
  - destruct Post as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & n & -> & W & _).
    intros x X. apply W. split; [exact X|exact I].
Qed.

Lemma lower_for : implements abi_for digest -> native.
Proof.
  intros C s q Ready Buffer.
  destruct (Access.run reader digest C s q Ready) as (n & (ms & Run & Post & _) & _).
  - destruct Ready as (_ & _ & Bound & Floor & _ & _ & _ & _ & _ & _ & Dis & _).
    assert (Data : apart (writes s) (span q)).
    { apply separate_stack. intros _. lia. }
    assert (Top : pointer q + Z.of_nat (length (contents q)) <= lo s \/
                  pointer q + Z.of_nat (length (contents q)) <= 2^47) by lia.
    intros x W [X|X].
    + exact (Data x W X).
    + refine (below_stack rt (access s) (pointer q) (contents q) (lo s) Floor Top x _ X).
      change (writes s x) in W. unfold writes in W. lia.
  - exact Buffer.
  - exists ms. exact (conj Run Post).
Qed.
End Image.

Definition abi L := abi_for L Narrow.
Definition lift L := lift_for L Narrow.
Definition lower L := lower_for L Narrow.
