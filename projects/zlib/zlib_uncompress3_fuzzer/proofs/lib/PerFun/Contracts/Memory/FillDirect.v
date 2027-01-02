(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12: generalize the zero-fill statements over the entry and byte count. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/Contracts/Memory/FillDirect.v, SHA-256
   104ed8d5ab488f220b4468f84ed4fad47839f9d1331415870776f106b3190b79; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/Contracts/Memory/FillDirect.v, SHA-256
   f06361abe906200d9f6478a1b7c07c47f7b8b5e46b758e710a13dd46c09569c5; with the module paths of this target. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit Require PropExec StreamSimAnd8More.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit.PropExec StreamSimAnd8More.CatExec
  StreamSimAnd8More.SeqExec StreamSimAnd8More.StoreOk StreamSimAnd8More.Hoare StreamSimAnd8More.Frame.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require AsanTraceLemmas_Writes. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanTraceLemmas_Writes.CatSim.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Contracts.Framework Require ProtectedAnd6More.
Import ProtectedAnd6More.Spatial.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Contracts.Memory Require SpecAndFill.
Import SpecAndFill.Fill.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

Record image := { segs : list Segment; entry : word; amount : nat }.
Record args := {
  regs : bvmap 5 word; ram : heap; rom : heap; dst : word; ret : word
}.
Definition zero := Z_to_bv 8 0.
Definition clob (r : reg) := In r [11;12;13;14;15;16]%bv.

Section Link.
Context {fx : FPState} (L : image).
Let n := amount L.
Let ss := segs L.

Definition pre (s : args) (q : input) :=
  value q = zero /\ getr (regs s) 1 = ret s /\ ret_ok (ret s) /\
  getr (regs s) 10 = dst s /\ getr (regs s) 11 = Z_to_bv 64 0 /\
  getr (regs s) 12 = Z_to_bv 64 (Z.of_nat n) /\
  bv_unsigned (dst s) mod 8 = 0 /\ bv_unsigned (dst s) + Z.of_nat n < 2^64 /\
  store_ok ss (ram s) (dst s) n = true.
Definition post s bs out :=
  exists r, msteps ss (mkst (regs s) (entry L) (ram s) (rom s)) (mkst r (ret s) out (rom s))
      /\ out = wbytes (ram s) (dst s) bs /\ regs_agree clob (regs s) r.
Definition direct := Build_layout ss args ram dst (fun _ => n) (fun _ _ => False) pre post.

Definition native :=
  forall g (m r : heap) (d ra : word),
    getr g 1 = ra -> ret_ok ra ->
    getr g 10 = d -> getr g 11 = Z_to_bv 64 0 -> getr g 12 = Z_to_bv 64 (Z.of_nat n) ->
    bv_unsigned d mod 8 = 0 -> bv_unsigned d + Z.of_nat n < 2^64 ->
    store_ok ss m d n = true ->
    exists g' m', msteps ss (mkst g (entry L) m r) (mkst g' ra m' r)
      /\ m' = wbytes m d (repeat zero n)
      /\ regs_agree clob g g'.

Lemma lift : native -> contract direct.
Proof.
  intros H. apply provide.
  intros [g m r d ra] [v k] [Len [V [R1 [RA [D [Z [N [A [B W]]]]]]]]] _.
  change (n = k) in Len. change (v = zero) in V. subst k v.
  destruct (H g m r d ra R1 RA D Z N A B W) as (g' & out & Run & -> & Keep).
  change (bv_unsigned d + Z.of_nat n < 2^64) in B.
  exists (wbytes m d (repeat zero n)). split.
  - exists g'. exact (conj Run (conj eq_refl Keep)).
  - assert (E : bv_unsigned d + Z.of_nat (List.length (repeat zero n)) <= 2^64).
    { rewrite repeat_length. exact (Z.lt_le_incl _ _ B). }
    split.
    + split; [exact E|exact (rdn_wbytes_hit ss _ _ _ E)].
    + intros x X. apply wbytes_outside; [|exact E].
      rewrite repeat_length. intros Q. apply X. left. exact Q.
Qed.

Lemma lower : contract direct -> native.
Proof.
  intros C g m r d ra R1 RA D Z N A B W.
  destruct (SpecAndFill.Fill.invoke direct C (Build_args g m r d ra) (fill zero n))
    as (out & (g' & Run & E & Keep) & _).
  - split; [reflexivity|].
    exact (conj eq_refl (conj R1 (conj RA (conj D (conj Z (conj N (conj A (conj B W)))))))).
  - change (Z.of_nat n < 2^64).
    pose proof (bv_unsigned_in_range 64 d). lia.
  - exists g', out. exact (conj Run (conj E Keep)).
Qed.
End Link.

Ltac derive proof :=
  let ty := type of proof in
  lazymatch ty with
  | context [msteps ?ss (_ _ ?pc _ _) _] =>
    lazymatch ty with
    | context [store_ok _ _ _ ?amt] => exact (Build_image ss pc amt)
    end
  end.
