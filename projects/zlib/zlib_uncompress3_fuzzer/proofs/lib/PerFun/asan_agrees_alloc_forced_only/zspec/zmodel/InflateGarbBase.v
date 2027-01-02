(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/zspec/zmodel/InflateGarbBase.v,
   SHA-256 53c47a9a34ef4b6177fc37903872a80e8894cd067afc2460f62b8321cd6a7b4c and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/zspec/zmodel/ModelRel.v, SHA-256
   ae8336671780611f30f2898c15a3fac756f9a4500a2833124a5e85ef15225cf5; 2 files joined in one, each a module with its old
   name; only the library's path. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/zspec/zmodel/ModelRelAndInflateGarbBase.v,
   SHA-256 d4617dfb7a9e78b9cac14467ac48991be1879e7cc50ca7ec95d1c97ecd182241; one module of it, as a file of its own;
   lemmas, definitions and tactics that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/zspec/zmodel/InflateGarbBase.v,
   SHA-256 fd3eecd3c3744fa4f91215558cbe6907027da658f6514e5b7e0b9a52b63bb86e; with the module paths of this target. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require Prog
  ZIface
  InflateState Inftrees InflateFastAnd2More.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Prog ZIface
  InflateState
    OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateFastAnd2More.InflateFast InflateFastAnd2More.InflateArms.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


Lemma ic_outbuf_set : forall c ob, ic_outbuf (icset_outbuf c ob) = ob.
Proof. intros [] ob; reflexivity. Qed.
Lemma icset_outbuf_twice : forall c a b, icset_outbuf (icset_outbuf c a) b = icset_outbuf c b.
Proof. intros [] a b; reflexivity. Qed.
Lemma icset_outbuf_self : forall c, icset_outbuf c (ic_outbuf c) = c.
Proof. intros []; reflexivity. Qed.
Lemma ic_input_set : forall c ob, ic_input (icset_outbuf c ob) = ic_input c.
Proof. intros [] ob; reflexivity. Qed.
Lemma ic_next_in_set : forall c ob, ic_next_in (icset_outbuf c ob) = ic_next_in c.
Proof. intros [] ob; reflexivity. Qed.
Lemma ic_avail_in_set : forall c ob, ic_avail_in (icset_outbuf c ob) = ic_avail_in c.
Proof. intros [] ob; reflexivity. Qed.
Lemma ic_next_out_set : forall c ob, ic_next_out (icset_outbuf c ob) = ic_next_out c.
Proof. intros [] ob; reflexivity. Qed.
Lemma ic_avail_out_set : forall c ob, ic_avail_out (icset_outbuf c ob) = ic_avail_out c.
Proof. intros [] ob; reflexivity. Qed.
Lemma ic_total_in_set : forall c ob, ic_total_in (icset_outbuf c ob) = ic_total_in c.
Proof. intros [] ob; reflexivity. Qed.
Lemma ic_total_out_set : forall c ob, ic_total_out (icset_outbuf c ob) = ic_total_out c.
Proof. intros [] ob; reflexivity. Qed.
Lemma ic_adler_set : forall c ob, ic_adler (icset_outbuf c ob) = ic_adler c.
Proof. intros [] ob; reflexivity. Qed.
Lemma ic_data_type_set : forall c ob, ic_data_type (icset_outbuf c ob) = ic_data_type c.
Proof. intros [] ob; reflexivity. Qed.
Lemma ic_msg_set : forall c ob, ic_msg (icset_outbuf c ob) = ic_msg c.
Proof. intros [] ob; reflexivity. Qed.
Create HintDb icr discriminated.
#[export] Hint Rewrite ic_outbuf_set icset_outbuf_twice icset_outbuf_self ic_input_set ic_next_in_set ic_avail_in_set
  ic_next_out_set ic_avail_out_set ic_total_in_set ic_total_out_set ic_adler_set ic_data_type_set ic_msg_set : icr.


Definition zupto (n : Z) : list Z := map Z.of_nat (seq 0 (Z.to_nat n)).
Lemma zupto_spec : forall n i, In i (zupto n) <-> 0 <= i < n.
Proof.
  intros n i. unfold zupto. rewrite in_map_iff. split.
  - intros (k & <- & Hk). apply in_seq in Hk. lia.
  - intros Hi. exists (Z.to_nat i). split; [lia|]. apply in_seq. lia.
Qed.
Lemma forallb_zupto : forall f n, forallb f (zupto n) = true -> forall i, 0 <= i < n -> f i = true.
Proof. intros f n H i Hi. rewrite forallb_forall in H. apply H. apply zupto_spec. exact Hi. Qed.


