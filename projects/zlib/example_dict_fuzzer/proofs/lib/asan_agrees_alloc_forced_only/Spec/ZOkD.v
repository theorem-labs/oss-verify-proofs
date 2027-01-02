(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim ZApi ZHarness ZApiD ZHarnessD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition bytesD (l : list Z) : Prop := Forall (fun b => 0 <= b < 256) l.

Record zapiD_ok (za : zapiD) : Type := mkZapiDOk {

  zo_setdictD : forall p dict, 0 <= p < 256 -> snd (dd_setdict za (dd_init za p) dict) = Z_OK;
  zo_boundD : forall x n, 0 <= n <= ZD_MAX -> 0 <= dd_bound za x n <= ZDB_MAX;
  zo_deflateD : forall p dict inp aout flush,
      0 <= p < 256 -> bytesD dict -> zlength dict < 256 -> bytesD inp -> zlength inp < 2 ^ 32 ->
      0 <= aout < 2 ^ 32 -> 0 <= flush < 16 ->
      let x := fst (dd_setdict za (dd_init za p) dict) in
      let '(x', consumed, bs, rc) := dd_deflate za inp x aout flush in
      0 <= consumed <= zlength inp /\ 0 <= zlength bs <= aout;
  zo_dendD : forall x, - 2 ^ 31 <= dd_end za x < 2 ^ 31;

  zo_JD : nat -> idst za -> Prop;
  zo_JD_init : forall comprc n, bytesD comprc -> zlength comprc < 2 ^ 32 -> 0 <= n < 2 ^ 32 ->
      zo_JD 2%nat (mkIDS (id_init za) comprc n []);
  zo_JD_step : forall k x dict dictId okw oks, zo_JD k x ->
      match idl_step za dict dictId okw oks x with
      | inl x' => exists k', k = S k' /\ zo_JD k' x'
      | inr IDstuck => False
      | inr (IDdone x') => id_end za (ids_is x') = Z_OK
      | inr (IDerr rc _) => - 2 ^ 31 <= rc < 2 ^ 31
      | inr (IDbaddict _) => True
      end
}.

Arguments zo_setdictD {za}.
Arguments zo_boundD {za}.
Arguments zo_deflateD {za}.
Arguments zo_dendD {za}.
Arguments zo_JD {za}.
Arguments zo_JD_init {za}.
Arguments zo_JD_step {za}.
