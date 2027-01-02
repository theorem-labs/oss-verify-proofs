(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate P6AdlerIface to the zlib scripted driver library. *)
(* Modified by Theorem Labs, 2026-12: parameterize the Adler-32 machine statement by layout, input width and result and prove its frame rule. *)
(* Modified by Theorem Labs, 2026-12: interpret input ownership and preserve the supplied bytes. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/Contracts/Checksum/Direct.v, SHA-256
   1176a271ed723fc13f83c5f06eec27646b2ff14cd97458a67eb384ee2e2c037f; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/Contracts/Checksum/Direct.v, SHA-256
   750881d5db8f1980b2e9a8f21c409020e6f996164be4aa857997e6c063004ff4; with the module paths of this target. *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit.Lib Require MemAnd2More.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit Require PropExec StreamSimAnd8More
  RefMemcpyLib FuzzMem.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit.PropExec StreamSimAnd8More.CatExec
  StreamSimAnd8More.SeqExec StreamSimAnd8More.StoreOk StreamSimAnd8More.Hoare StreamSimAnd8More.Frame
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit.RefMemcpyLib
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.plain_halts_any_exit.FuzzMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require AsanTraceLemmas_Writes. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanTraceLemmas_Writes.CatSim.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Contracts.Framework Require ProtectedAnd6More.
Import ProtectedAnd6More.Spatial.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Contracts.Checksum Require DirectBytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Contracts.Checksum Require AccessAndSpec.
Import AccessAndSpec.Spec.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

(* Plain and UBSan use the same execution relation. The linked image
   supplies the entry, stack extent and readable constants. *)
Record layout := {
  segments : list Segment;
  entry : word;
  depth : Z;
  constants : heap -> Prop
}.
Record call := {
  regs : bvmap 5 word; ram : heap; rom : heap;
  ra : word; sp : Z; raw_length : Z
}.

Section Image.
Context {fx : FPState} (L : layout).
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
  getr (regs s) 1 = ra s /\ ret_ok (ra s) /\ getr (regs s) 2 = Z_to_bv 64 (sp s) /\
  getr (regs s) 10 = Z_to_bv 64 (seed q) /\ getr (regs s) 11 = Z_to_bv 64 (pointer q) /\
  getr (regs s) 12 = Z_to_bv 64 (raw_length s) /\ 0 <= raw_length s < 2^64 /\
  decode w (raw_length s) = len /\ 0 <= seed q < 2^64 /\ 1 <= pointer q /\
  pointer q + len < 2^64 /\ k <= sp s < 2^64 /\
  store_ok segs (ram s) (Z_to_bv 64 (sp s-k)) (Z.to_nat k) = true /\
  (1 <= len -> placement (pointer q) len (sp s)) /\
  constants L (ram s).

Definition returned (s : call) (value : Z) (n : heap) :=
  exists r, msteps segs (mkst (regs s) (entry L) (ram s) (rom s)) (mkst r (ra s) n (rom s)) /\
  getr r 10 = Z_to_bv 64 value /\ keeps_cs (regs s) r /\
  frame_mod (ram s) n [(Z_to_bv 64 (sp s-k), k)].

Definition reader := AccessAndSpec.Access.Build_layout call ram writes pre
  (fun _ => ProtectedAnd6More.Resource.direct (seg_rom segs)) returned.
Definition abi_for := AccessAndSpec.Access.abi reader.

Variable digest : input -> Z.
Definition stack_frame top m n := frame_mod m n [(Z_to_bv 64 (top-k), k)].

Definition native (effect : Z -> heap -> heap -> Prop) :=
  forall r m ro (ret : word) (top a p v len : Z),
  getr r 1 = ret -> ret_ok ret -> getr r 2 = Z_to_bv 64 top ->
  getr r 10 = Z_to_bv 64 a -> getr r 11 = Z_to_bv 64 p -> getr r 12 = Z_to_bv 64 v ->
  0 <= v < 2^64 -> decode w v = len -> 0 <= a < 2^64 ->
  1 <= p -> p + len < 2^64 -> k <= top < 2^64 ->
  store_ok segs m (Z_to_bv 64 (top-k)) (Z.to_nat k) = true ->
  (1 <= len -> placement p len top) -> constants L m ->
  (forall i, 0 <= i < len -> exists b : byte, rdn segs m (Z_to_bv 64 (p+i)) 1 = Some [b]) ->
  exists r' n, msteps segs (mkst r (entry L) m ro) (mkst r' ret n ro) /\
    getr r' 10 = Z_to_bv 64 (digest (Build_input a p (bytes_at segs m p (Z.to_nat len)))) /\
    keeps_cs r r' /\ effect top m n.

Lemma lift_for : 0 <= k -> native stack_frame -> implements abi_for digest.
Proof.
  intros D H. apply (AccessAndSpec.Access.lift reader).
  intros [r m ro ret top v] [a p bs].
  cbn [AccessAndSpec.Access.setup reader]. unfold pre. cbn [regs ram rom ra sp raw_length seed pointer contents].
  intros (R1 & Ret & R2 & R10 & R11 & R12 & V & Len & A & P & Bound & Stack & Ok & Dis & Img) [Buffer _].
  destruct (DirectBytes.unpack segs m p bs Buffer) as [Read Data].
  destruct (H r m ro ret top a p v _ R1 Ret R2 R10 R11 R12 V Len A P Bound Stack Ok Dis Img Read)
    as (r' & n & Run & Val & Keep & Mod).
  rewrite Nat2Z.id, Data in Val.
  exists n. split.
  - exists r'. exact (conj Run (conj Val (conj Keep Mod))).
  - intros x X. apply (proj1 Mod). split; [|exact I]. unfold in_rng.
    change (~ (top - k <= bv_unsigned x < top)) in X.
    fold (MemAnd2More.Mem.wa (top-k)). rewrite MemAnd2More.Mem.wa_unsigned by lia. lia.
Qed.

Lemma lower_for : implements abi_for digest -> native stack_frame.
Proof.
  intros H r m ro ret top a p v len R1 Ret R2 R10 R11 R12 V Len A P Bound Stack Ok Dis Img Read.
  set (s := Build_call r m ro ret top v).
  set (q := Build_input a p (bytes_at segs m p (Z.to_nat len))).
  assert (E : Z.of_nat (length (contents q)) = len).
  { unfold q. cbn [contents]. rewrite bytes_at_length, Z2Nat.id; [reflexivity|].
    rewrite <- Len. destruct w; cbn [decode]; [apply Z.mod_pos_bound; lia|exact (proj1 V)]. }
  assert (Ready : pre s q).
  { unfold pre. rewrite E. unfold s, q. cbn [regs ram ra sp raw_length seed pointer contents].
    repeat first [assumption | reflexivity | split]. }
  assert (Sep : apart (writes s) (span q)).
  { apply separate_stack. rewrite E. intros N. specialize (Dis N). unfold placement in Dis. destruct below; auto. }
  assert (N : Z.of_nat (Z.to_nat len) = len).
  { unfold q in E. cbn [contents] in E. now rewrite bytes_at_length in E. }
  destruct (AccessAndSpec.Access.run reader digest H s q Ready) as (n & (r' & Run & Val & Keep & Mod) & _ & _).
  - intros x X [Y|Y]; [exact (Sep x X Y)|contradiction].
  - split; [|exact I]. apply DirectBytes.pack; [lia| |].
    + lia.
    + unfold DirectBytes.readable. rewrite N. exact Read.
  - exists r', n. exact (conj Run (conj Val (conj Keep Mod))).
Qed.
End Image.

(* Read the layout from the machine interface. The implementation and
   client conversions both check the selected address and stack extent. *)
Ltac derive_layout stmt img :=
  let ty := eval red in stmt in
  lazymatch ty with
  | context [msteps ?ss (_ _ ?pc _ _) _] =>
    lazymatch ty with
    | context [Z.sub _ ?k] => exact (Build_layout ss pc k img)
    end
  end.
