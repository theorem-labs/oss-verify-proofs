(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
From Stdlib Require Import ZArith List Bool Lia String.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim ZApi ZHarness ZApiD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Open Scope string_scope.
Definition N_deflateInitD : list Z := str "deflateInit".
Definition N_deflateSetDictionary : list Z := str "deflateSetDictionary".
Definition MSG_DEFL_END : list Z := str "deflate dict should report Z_STREAM_END" ++ [10].
Definition N_deflateEndD : list Z := str "deflateEnd".
Definition N_inflateInitD : list Z := str "inflateInit".
Definition MSG_UNEXPECTED_DICT : list Z := str "unexpected dictionary".
Definition N_inflate_dict : list Z := str "inflate with dict".
Definition N_inflateEndD : list Z := str "inflateEnd".
Definition MSG_BAD_INFLATE_DICT : list Z := str "bad inflate with dict" ++ [10].
Local Close Scope string_scope.

Section HarnessD.
Variable za : zapiD.

Inductive tdres : Type :=
| TDdone (msg : list Z) (comprc : list Z) (cl dictId : Z)

| TDstuck.

Definition pbyte (d8 : list Z) : Z := match d8 with [] => 0 | p :: _ => p end.
Definition dictD (d8 : list Z) : list Z := ztake (dictlen (pbyte d8) (zlength d8)) d8.

Definition ZDB_MAX : Z := 2 ^ 24.

Definition dend_msg (rc : Z) : list Z := if rc =? Z_OK then [] else msg_err N_deflateEndD rc.

Definition tdd_pure (d8 : list Z) : tdres :=
  let p := pbyte d8 in
  let ds0 := dd_init za p in
  let '(ds1, rc1) := dd_setdict za ds0 (dictD d8) in
  if negb (rc1 =? Z_OK) then TDstuck
  else
    let bound := dd_bound za ds1 (zlength d8) in
    if negb ((0 <=? bound) && (bound <=? ZDB_MAX)) then TDstuck
    else
      let cl := 100 + 2 * bound in
      let dictId := dd_adler za ds1 in
      let '(ds2, consumed, bs, rc) := dd_deflate za d8 ds1 cl Z_FINISH in
      if negb ((0 <=? consumed) && (consumed <=? zlength d8) && (zlength bs <=? cl)) then TDstuck
      else
        let comprc := bs ++ zrepeat 0 (cl - zlength bs) in
        if rc =? Z_STREAM_END then TDdone (dend_msg (dd_end za ds2)) comprc cl dictId
        else TDdone MSG_DEFL_END comprc cl dictId.

Record idst : Type := mkIDS { ids_is : ISD za; ids_inp : list Z; ids_ao : Z; ids_out : list Z }.

Inductive idres : Type :=
| IDdone (x : idst)
| IDbaddict (x : idst)
| IDerr (rc : Z) (x : idst)
| IDstuck.

Definition ZDI_FUEL : nat := 8%nat.

Definition i_out_okD (x : idst) (bs : list Z) : bool := zlength bs <=? ids_ao x.
Definition i_in_okD (x : idst) (consumed : Z) : bool := (0 <=? consumed) && (consumed <=? zlength (ids_inp x)).

Definition idl_step (dict : list Z) (dictId : Z) (okw oks : bool) (x : idst) : idst + idres :=
  let '(is', consumed, bs, rc) := id_inflate za (ids_inp x) (ids_is x) (ids_ao x) okw in
  if negb (i_out_okD x bs) then inr IDstuck
  else
    let xe := mkIDS is' (ids_inp x) (ids_ao x - zlength bs) (ids_out x ++ bs) in
    if rc =? Z_STREAM_END then inr (IDdone xe)
    else if (rc =? Z_NEED_DICT) || (rc =? Z_OK) then
      if negb (i_in_okD x consumed) then inr IDstuck
      else
        let x' := mkIDS is' (zdrop consumed (ids_inp x)) (ids_ao x - zlength bs) (ids_out x ++ bs) in
        if rc =? Z_OK then inl x'
        else if negb (id_adler za is' =? dictId) then inr (IDbaddict x')
        else
          let '(is2, rc2) := id_setdict za is' dict oks in
          let x2 := mkIDS is2 (ids_inp x') (ids_ao x') (ids_out x') in
          if rc2 =? Z_OK then inl x2 else inr (IDerr rc2 x2)
    else inr (IDerr rc xe).

Fixpoint idl_pure (fuel : nat) (dict : list Z) (dictId : Z) (x : idst) : idres :=
  match fuel with
  | O => IDstuck
  | S f => match idl_step dict dictId true true x with
           | inl x' => idl_pure f dict dictId x'
           | inr r => r
           end
  end.

Definition uncomprD (n : Z) (x : idst) : list Z := ids_out x ++ zrepeat 0 (n - zlength (ids_out x)).

Definition tdi_stderr (d8 comprc : list Z) (dictId : Z) : list Z :=
  let n := zlength d8 in
  match idl_pure ZDI_FUEL (dictD d8) dictId (mkIDS (id_init za) (norm8 comprc) n []) with
  | IDdone x => if id_end za (ids_is x) =? Z_OK then (if zlist_eqb (norm8 (uncomprD n x)) d8 then [] else MSG_BAD_INFLATE_DICT) else []
  | IDbaddict _ => MSG_UNEXPECTED_DICT
  | IDerr rc _ => msg_err N_inflate_dict rc
  | IDstuck => []
  end.

Definition harness_stderrD (d : list Z) : list Z :=
  let n := zlength d in
  if (n <? 1) || (ZD_MAX <? n) then []
  else
    let d8 := norm8 d in
    match tdd_pure d8 with
    | TDstuck => []
    | TDdone msg comprc cl dictId => msg ++ tdi_stderr d8 comprc dictId
    end.

End HarnessD.

Arguments mkIDS {za}.
Arguments ids_is {za}.
Arguments ids_inp {za}.
Arguments ids_ao {za}.
Arguments ids_out {za}.
Arguments IDdone {za}.
Arguments IDbaddict {za}.
Arguments IDerr {za}.
Arguments IDstuck {za}.
