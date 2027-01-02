(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfAGlue.v, SHA-256
   147b3ff2043497299070f64551710fe95a941de92322d35621bca84490b15c3b and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfPure_w7f.v, SHA-256
   5300536eb22427b6a69213090c883a7452d089ce77801862e1c5d685e939c51b; 2 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfPure_w7fAndInfAGlue.v, SHA-256
   f47c6a464a7be4a0a2c00a7e1f9793c1984a95e58fbabc7db5c24a92cc669c11; one module of it, as a file of its own; one lemma
   that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfPure_w7f.v, SHA-256
   f42ffa010c5df66b42b5a9067aab8fdca9ba54611c4ffdd7a2e0e1c8a6c77f3a; with the module paths of this target. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState InflateInvTabAndInflateInv.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require
  InfPure_entryAnd3More.
Import InfPure_entryAnd3More.InfPure_w7d.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma term_lens : forall mb e, term_ok LENS mb e = true ->
  1 <= code_bits e <= mb /\
  ((code_op e = 0 /\ code_val e < 256)
   \/ (16 <= code_op e <= 21 /\ 3 <= code_val e /\ code_val e + 2 ^ (code_op e - 16) - 1 <= 258)
   \/ (Z.land (code_op e) 64 <> 0 /\ Z.land (code_op e) 16 = 0)).
Proof.
  intros mb e H. pose proof (term_ok_bits _ _ _ H) as HB. split; [exact HB|].
  unfold term_ok in H. apply andb_prop in H as [_ H]. apply orb_prop in H as [H|H]; [apply orb_prop in H as [H|H]|].
  - left. apply andb_prop in H as [H1 H2]. apply Z.eqb_eq in H1. apply Z.ltb_lt in H2. lia.
  - right. left. apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
    apply Z.leb_le in H1. apply Z.leb_le in H2. apply Z.leb_le in H3. apply Z.leb_le in H4.
    rewrite Z.shiftl_1_l in H4. lia.
  - right. right. apply andb_prop in H as [H1 H2]. apply negb_true_iff in H1. apply Z.eqb_neq in H1. apply Z.eqb_eq in H2. split; assumption.
Qed.

Lemma op_len_tests : forall op, 16 <= op <= 21 -> Z.land op 32 = 0 /\ Z.land op 64 = 0 /\ Z.land op 15 = op - 16.
Proof. intros op H. zcases op 16 21; repeat split; reflexivity. Qed.
Lemma op_m1_taken : forall op, 0 <= op < 256 -> 14 < (op + -1) mod 18446744073709551616 -> op = 0 \/ 16 <= op.
Proof. intros op R H. destruct (Z.eq_dec op 0) as [E|E]; [left; exact E|]. right. rewrite Z.mod_small in H by lia. lia. Qed.
Lemma op_m1_not : forall op, 0 <= op < 256 -> (op + -1) mod 18446744073709551616 <= 14 -> 1 <= op <= 15.
Proof.
  intros op R H. destruct (Z.eq_dec op 0) as [E|E].
  - subst op. exfalso. revert H. vm_compute. intros H. apply H. reflexivity.
  - rewrite Z.mod_small in H by lia. lia.
Qed.
