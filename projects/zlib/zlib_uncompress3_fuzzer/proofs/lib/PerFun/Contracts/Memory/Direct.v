(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12: factor the IGlue memcpy statement through the spatial copy contract. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/Contracts/Memory/Direct.v, SHA-256
   741704310d73cbbfbe520ff6bda1c3c66e1b04903ca128e51c9c3831595cf717; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/Contracts/Memory/Direct.v, SHA-256
   3c92b53311f1f54eaab5c608fe99176442ee8dac2a403c43d6dcd4b2f3cf5b2a; with the module paths of this target. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit Require PropExec StreamSimAnd8More
  RefMemcpyLib.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit.PropExec StreamSimAnd8More.CatExec
  StreamSimAnd8More.SeqExec StreamSimAnd8More.StoreOk StreamSimAnd8More.Hoare StreamSimAnd8More.Frame
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit.RefMemcpyLib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require AsanTraceLemmas_Writes. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanTraceLemmas_Writes.CatSim.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Contracts.Framework Require ProtectedAnd6More.
Import ProtectedAnd6More.Spatial.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Contracts.Memory Require SpecAndFill.
Import SpecAndFill.Spec.
Open Scope Z_scope.

Record args := {
  mem : heap; to_ptr : word; from_ptr : word; count : Z;
  rom : heap; regs : bvmap 5 word; ret : word
}.

Section Image.
Context {fx : FPState} (segs : list Segment) (pc : word).

Definition pre (s : args) (bs : list byte) :=
  let d := to_ptr s in let p := from_ptr s in let n := count s in
  store_ok segs (mem s) d (length bs) = true /\
  (bv_unsigned d + n <= bv_unsigned p \/ bv_unsigned p + n <= bv_unsigned d) /\
  bv_unsigned p + n < 2^64 /\ bv_unsigned d + n < 2^64 /\
  ret_ok (ret s) /\ getr (regs s) 1 = ret s /\
  getr (regs s) 10 = d /\ getr (regs s) 11 = p /\ getr (regs s) 12 = Z_to_bv 64 n.

Definition post (s : args) (bs : list byte) (out : heap) :=
  out = wbytes (mem s) (to_ptr s) bs /\
  exists r, msteps segs (mkst (regs s) pc (mem s) (rom s))
                         (mkst r (ret s) out (rom s)) /\ keeps (regs s) r.

Definition direct := Build_layout segs args mem to_ptr from_ptr count
  (fun _ _ => False) pre post.

Definition native : Prop :=
  forall mem0 (dst src : word) (n : Z) (bs : list byte) rom,
    0 <= n < 2 ^ 64 -> length bs = Z.to_nat n ->
    rdn segs mem0 src (length bs) = Some bs ->
    store_ok segs mem0 dst (length bs) = true ->
    (bv_unsigned dst + n <= bv_unsigned src \/ bv_unsigned src + n <= bv_unsigned dst) ->
    bv_unsigned src + n < 2 ^ 64 -> bv_unsigned dst + n < 2 ^ 64 ->
    forall regs (ret : word), ret_ok ret -> getr regs 1 = ret ->
    getr regs 10 = dst -> getr regs 11 = src -> getr regs 12 = Z_to_bv 64 n ->
    exists regs',
      msteps segs (mkst regs pc mem0 rom) (mkst regs' ret (wbytes mem0 dst bs) rom)
      /\ keeps regs regs'.

Lemma lift : native -> contract direct.
Proof.
  intros H. apply provide.
  intros [m d p n r g ra] bs ([Len [Store [Sep [S [D [Ret [R1 [R10 [R11 R12]]]]]]]]] & Fit & [_ Read] & _).
  change (n = Z.of_nat (length bs)) in Len. subst n.
  unfold fits in Fit.
  destruct (H m d p (Z.of_nat (length bs)) bs r (conj (Nat2Z.is_nonneg _) Fit)
    (eq_sym (Nat2Z.id _)) Read Store Sep S D g ra Ret R1 R10 R11 R12)
    as (g' & Run & Save).
  change (bv_unsigned d + Z.of_nat (length bs) < 2^64) in D.
  exists (wbytes m d bs). split.
  - split; [reflexivity|]. exists g'. exact (conj Run Save).
  - split.
    + split; [exact (Z.lt_le_incl _ _ D)|]. apply rdn_wbytes_hit. exact (Z.lt_le_incl _ _ D).
    + intros x X. apply wbytes_outside; [intros W; apply X; left; exact W | exact (Z.lt_le_incl _ _ D)].
Qed.

Lemma lower : contract direct -> native.
Proof.
  intros C m d p n bs r B Len Read Store Sep S D g ra Ret R1 R10 R11 R12.
  assert (N : n = Z.of_nat (length bs)) by lia.
  set (s := Build_args m d p n r g ra).
  assert (Ready : usable direct s bs).
  { split.
    - split; [exact N|]. exact (conj Store (conj Sep (conj S (conj D
        (conj Ret (conj R1 (conj R10 (conj R11 R12)))))))).
    - split; [unfold fits; lia|]. split.
      + split; [change (bv_unsigned p + Z.of_nat (length bs) <= 2^64); lia|exact Read].
      + intros x [W|W] X; [|contradiction].
        change (bv_unsigned d <= bv_unsigned x < bv_unsigned d + n) in W.
        change (bv_unsigned p <= bv_unsigned x < bv_unsigned p + n) in X. lia. }
  destruct (SpecAndFill.Spec.invoke direct C s bs Ready) as (out & [-> R] & _). exact R.
Qed.
End Image.

Ltac derive proof :=
  let goaltype := type of proof in
  lazymatch goaltype with
  | context [msteps ?ss (_ _ ?entry _ _) _] => exact (direct ss entry)
  end.

Ltac connect proof :=
  apply lift;
  intros m d p n bs r B Len Read Store Sep S D;
  apply (proof m d p n bs r); constructor; assumption.
