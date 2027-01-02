(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate CallocTail6u to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/FMQ6/CallocTail6u.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU Require DUImg.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Frame Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import ZlibStmtBase ExSmallIface MallocDefs LibMaskBits.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.D6U Require Import Segs6u Callee6u Memset6u_run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.FMQ6 Require Import CallocLib6u.
Import ListNotations.
Local Open Scope Z_scope.
 
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Lemma find_segment_off6u : forall a k, 0 < k -> (a + k <= AddrU.img_lo \/ AddrU.img_hi <= a) -> find_segment s6u_segs a k = None.
Proof.
  intros a k Hk H. unfold s6u_segs. apply DUImg.ref_find_segment_none; lia.    
Qed.

Lemma mapped_of_store_ok6u : forall mem p n, 0 <= p -> 0 <= n -> p + n <= 2 ^ 64 ->
  (p + n <= AddrU.img_lo \/ AddrU.img_hi <= p) ->
  store_ok s6u_segs mem (zw p) (Z.to_nat n) = true ->
  forall x : word, p <= bv_unsigned x < p + n -> mem x <> None.
Proof.
  intros mem p n Hp Hn Hpn Hoff Hsok x Hx.
  destruct (Z.eq_dec n 0) as [->|Hn0]; [lia|].
  pose proof (store_ok_all s6u_segs mem (Z.to_nat n) (zw p) ltac:(rewrite u_zw_small, Z2Nat.id by lia; lia) Hsok x
                ltac:(rewrite u_zw_small, Z2Nat.id by lia; lia)) as W.
  unfold wview in W. destruct (mem x) as [b|]; [discriminate|].
  rewrite find_segment_off6u in W by lia. exact W.
Qed.
End FXG.
