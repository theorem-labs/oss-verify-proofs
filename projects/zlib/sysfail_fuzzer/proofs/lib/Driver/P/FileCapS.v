(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate FileCapS to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/AD_diag.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
Import -(notations) DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.    
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_convs Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition FMT_file_capS : list Z :=
  s"file_cap size=%llu: %s skipped (past the %u bytes the in-memory file stores)" ++ [10; 0].

 
Notation DIR_lluS := {| d_fl := 0; d_w := 0; d_p := -1; d_xp := false; d_t := 117; d_ty := 12 |}.
Lemma conv_pieces_lluS : forall cnt u, 0 <= cnt -> cnt + 24 <= INT_MAX -> 0 <= u < 2^64 ->
  conv_pieces cnt DIR_lluS (PA_lu u) = Some (udec_pieces u, cnt + udec_len u).
Proof.
  intros cnt u Hc Hi Hu. unfold conv_pieces. cbn -[int_pieces dec_digits udec_pieces udec_len Z.add].
  rewrite Z.land_0_l. cbn [Z.eqb]. apply int_pieces_udec; [exact Hc| exact Hi| exact (proj1 Hu)].
Qed.

 
Lemma op_nameS_lenS : forall op : N, zlength (DslZlibDS.op_nameS op) <= 32.
Proof.
  intros op. unfold DslZlibDS.op_nameS.
  assert (A : Forall (fun s : list Z => zlength s <= 32) DslZlibDS.op_names) by (vm_compute; repeat constructor; discriminate).
  destruct (nth_in_or_default (N.to_nat op) DslZlibDS.op_names [63]) as [I|E].
  - rewrite Forall_forall in A. exact (A _ I).
  - rewrite E. vm_compute. discriminate.
Qed.

 
Lemma forallb_rangeS : forall l, forallb (fun c => (0 <=? c) && (c <? 256))%bool l = true -> Forall (fun c => 0 <= c < 256) l.
Proof.
  induction l as [|c l IH]; intros H; [apply Forall_nil|]. cbn [forallb] in H. apply andb_prop in H. destruct H as [H1 H2].
  apply andb_prop in H1. destruct H1 as [Ha Hb]. apply Z.leb_le in Ha. apply Z.ltb_lt in Hb. apply Forall_cons; [lia | apply IH; exact H2].
Qed.

Lemma op_nameS_bytesS : forall op : N, Forall (fun ch => 0 <= ch < 256) (DslZlibDS.op_nameS op).
Proof.
  intros op. unfold DslZlibDS.op_nameS.
  assert (B : forallb (fun s => forallb (fun c => (0 <=? c) && (c <? 256))%bool s) DslZlibDS.op_names = true)
    by (vm_compute; reflexivity).
  destruct (nth_in_or_default (N.to_nat op) DslZlibDS.op_names [63]) as [I|E].
  - rewrite forallb_forall in B. apply forallb_rangeS. exact (B _ I).
  - rewrite E. apply forallb_rangeS. reflexivity.
Qed.

 
Definition file_cap_lineS (sz : Z) (op : N) : list Z :=
  s"file_cap size=" ++ udecZ sz ++ s": " ++ DslZlibDS.op_nameS op ++ s" skipped (past the " ++ udecZ SysState.FILE_MAX
  ++ s" bytes the in-memory file stores)" ++ nl.

 
Lemma udigits_aux_lengthS : forall f v, (List.length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux List.length]; [lia|].
  destruct (v =? 0); cbn [List.length]; [lia|]. rewrite List.length_app. cbn [List.length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_lengthS : forall v, (1 <= List.length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [List.length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite List.length_app. cbn [List.length]. pose proof (udigits_aux_lengthS 23 (v / 10)). lia.
Qed.

Lemma file_cap_line_lenS : forall sz op, 1 <= zlength (file_cap_lineS sz op) <= 239.
Proof.
  intros sz op. pose proof (op_nameS_lenS op) as LN. unfold zlength in LN.
  unfold file_cap_lineS, zlength, nl.
  pose proof (udecZ_lengthS sz) as L1. pose proof (udecZ_lengthS SysState.FILE_MAX) as L2.
  generalize dependent (udecZ sz). generalize dependent (udecZ SysState.FILE_MAX).
  generalize dependent (DslZlibDS.op_nameS op). intros.
  repeat rewrite List.length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma file_cap_line_bytesS : forall sz op, Forall (fun ch => 0 <= ch < 256) (file_cap_lineS sz op).
Proof.
  intros sz op. pose proof (op_nameS_bytesS op) as BN. unfold file_cap_lineS, nl.
  repeat first [exact BN| apply KitFacts.bytes_ok_udecZ| apply KitFacts.bytes_ok_s| apply KitFacts.bytes_ok_nil
               | apply KitFacts.bytes_ok_app| apply KitFacts.bytes_ok_cons; [lia|]].
Qed.

Ltac pp_stepS := first [ pp_step | pp_conv conv_pieces_lluS ].

 
Lemma line_file_capS : forall (sz : Z) (op : N), 0 <= sz < 2^64 ->
  renders FMT_file_capS [PA_lu sz; PA_s (DslZlibDS.op_nameS op); PA_u SysState.FILE_MAX]
    (s"file_cap size=" ++ udecZ sz ++ s": " ++ DslZlibDS.op_nameS op ++ s" skipped (past the " ++ udecZ SysState.FILE_MAX
     ++ s" bytes the in-memory file stores)" ++ nl).
Proof.
  intros sz op Hsz. pose proof (op_nameS_lenS op) as HL. pose proof (zlength_nonneg' (DslZlibDS.op_nameS op)).
  unfold SysState.FILE_MAX. pp_bounds. eapply renders_intro.
  - pp_fuel. repeat pp_step.
    match goal with |- context [printf_pieces_loop (S ?f) (37 :: ?s2) (?a :: ?args) ?cnt] =>
      rewrite (ppl_conv f s2 _ _ a args cnt) by (vm_compute; reflexivity) end.
    rewrite (conv_pieces_lluS (0 + 14)) by (unfold INT_MAX in *; lia).
    repeat pp_stepS. reflexivity.
  - unfold nl. pp_concat.
Qed.
