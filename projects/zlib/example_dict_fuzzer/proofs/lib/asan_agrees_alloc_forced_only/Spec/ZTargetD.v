(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
From Stdlib Require Import String Ascii ZArith Bool List Lia.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim ZApi ZHarness ZTarget ZApiD ZHarnessD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section TargetD.
Context {M : Type -> Type} {ptr : Type}.
Variable ops : target_ops M ptr.
Variable za : zapiD.

Local Notation "x <- m ;; k" := (bind ops m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind ops m (fun _ => k)) (at level 61, right associativity).

Definition must_malloc (n : Z) : M ptr :=
  r <- lib_malloc ops n ;;
  match r with Some p => ret ops p | None => unreachable ops end.

Definition dblk5 : Type := (ptr * ptr * ptr * ptr * ptr)%type.

Definition deflate_init2D (p : Z) : M dblk5 :=
  sp <- must_malloc zd_dstate ;;
  wp <- must_malloc (zd_dwin p) ;;
  pp <- must_malloc (zd_dprev p) ;;
  hp <- must_malloc (zd_dhead p) ;;
  bp <- must_malloc (zd_dpend p) ;;
  ret ops (sp, wp, pp, hp, bp).

Definition deflate_endD (blk : dblk5) : M unit :=
  let '(sp, wp, pp, hp, bp) := blk in
  lib_free ops (Some bp) ;;; lib_free ops (Some hp) ;;; lib_free ops (Some pp) ;;; lib_free ops (Some wp) ;;;
  lib_free ops (Some sp).

Record tdd_out : Type := mkTDD { tdd_cp : ptr; tdd_cl : Z; tdd_comprc : list Z; tdd_dictId : Z }.

Definition test_dict_deflateD (d8 : list Z) : M tdd_out :=
  let p := pbyte d8 in
  blk <- deflate_init2D p ;;
  let ds0 := dd_init za p in
  let '(ds1, rc1) := dd_setdict za ds0 (dictD d8) in
  if negb (rc1 =? Z_OK) then unreachable ops
  else
    let bound := dd_bound za ds1 (zlength d8) in
    if negb ((0 <=? bound) && (bound <=? ZDB_MAX)) then unreachable ops
    else
      let cl := 100 + 2 * bound in
      cp <- must_malloc cl ;;
      let dictId := dd_adler za ds1 in
      let '(ds2, consumed, bs, rc) := dd_deflate za d8 ds1 cl Z_FINISH in
      if negb ((0 <=? consumed) && (consumed <=? zlength d8) && (zlength bs <=? cl)) then unreachable ops
      else
        let comprc := bs ++ zrepeat 0 (cl - zlength bs) in
        if rc =? Z_STREAM_END then
          deflate_endD blk ;;;
          (if dd_end za ds2 =? Z_OK then ret ops tt
           else out_stderr ops (msg_err N_deflateEndD (dd_end za ds2))) ;;;
          ret ops (mkTDD cp cl comprc dictId)
        else
          out_stderr_fw ops MSG_DEFL_END ;;;
          ret ops (mkTDD cp cl comprc dictId).

Inductive idlres : Type :=
| ILDdone (x : idst za) (w : option ptr)
| ILDbaddict (w : option ptr)
| ILDerr (rc : Z) (w : option ptr).

Fixpoint iloopD (fuel : nat) (dict : list Z) (dictId : Z) (x : idst za) (w : option ptr) : M idlres :=
  match fuel with
  | O => unreachable ops
  | S f =>

      let wants1 := id_wants_window za (ids_inp x) (ids_is x) (ids_ao x) && (match w with None => true | Some _ => false end) in
      r1 <- (if wants1 then lib_malloc ops zd_wsize else ret ops None) ;;
      let w1 := if wants1 then r1 else w in
      let okw := if wants1 then (match r1 with Some _ => true | None => false end) else true in

      let '(is', consumed, bs, rc) := id_inflate za (ids_inp x) (ids_is x) (ids_ao x) okw in
      let wants2 := (rc =? Z_NEED_DICT) && (id_adler za is' =? dictId) && id_setdict_asks za is' dict
                    && (match w1 with None => true | Some _ => false end) in
      r2 <- (if wants2 then lib_malloc ops zd_wsize else ret ops None) ;;
      let w2 := if wants2 then r2 else w1 in
      let oks := if wants2 then (match r2 with Some _ => true | None => false end) else true in
      match idl_step za dict dictId okw oks x with
      | inr IDstuck => unreachable ops
      | inr (IDdone x') => ret ops (ILDdone x' w2)
      | inr (IDbaddict _) => ret ops (ILDbaddict w2)
      | inr (IDerr rc' _) => ret ops (ILDerr rc' w2)
      | inl x' => iloopD f dict dictId x' w2
      end
  end.

Definition test_dict_inflateD (d8 : list Z) (t : tdd_out) : M unit :=
  sp <- must_malloc zd_isize ;;
  let n := zlength d8 in
  up <- must_malloc n ;;
  r <- iloopD ZDI_FUEL (dictD d8) (tdd_dictId t) (mkIDS (id_init za) (norm8 (tdd_comprc t)) n []) None ;;
  match r with
  | ILDbaddict w => out_stderr_fw ops MSG_UNEXPECTED_DICT
  | ILDerr rc w => out_stderr ops (msg_err N_inflate_dict rc)
  | ILDdone x w =>
      if id_end za (ids_is x) =? Z_OK then
        lib_free ops w ;;; lib_free ops (Some sp) ;;;
        (if zlist_eqb (norm8 (uncomprD za n x)) d8 then lib_free ops (Some up)
         else out_stderr_fw ops MSG_BAD_INFLATE_DICT)
      else unreachable ops
  end.

Definition fuzz_oneD (d : list Z) : M Z :=
  let n := zlength d in
  if (n <? 1) || (ZD_MAX <? n) then ret ops 0
  else
    let d8 := norm8 d in
    t <- test_dict_deflateD d8 ;;
    test_dict_inflateD d8 t ;;;
    lib_free ops (Some (tdd_cp t)) ;;;
    ret ops 0.

Fixpoint run_callsD (d : list Z) (n : nat) (rc : Z) : M Z :=
  match n with
  | O => ret ops rc
  | S n' =>
      rc' <- fuzz_oneD d ;;
      out_stdout ops (Zdecimal rc' ++ [10]) ;;;
      run_callsD d n' rc'
  end.

Definition target_runD (d : list Z) (cfg : list Z) : M Z :=
  let c := match cfg with [] => 0 | b :: _ => b end in
  let calls := Z.to_nat (Z.land c 3 + 1) in
  let plen := zlength d in

  a <- (if plen =? 0 then ret ops (Some None)
        else r <- lib_malloc ops plen ;;
             ret ops (match r with None => None | Some p => Some (Some p) end)) ;;
  match a with
  | None => ret ops 2
  | Some owned =>
      rc <- run_callsD d calls 0 ;;
      lib_free ops owned ;;;
      ret ops (if rc =? 0 then 0 else 1)
  end.

End TargetD.

Arguments mkTDD {ptr}.
Arguments ILDdone {ptr za}.
Arguments ILDbaddict {ptr za}.
Arguments ILDerr {ptr za}.

Module ZRunD.
Import ZRun.
Definition target_eventsD (za : zapiD) (cfg payload : list Z) (oracle : list bool) : list tevent :=
  let '(evs, r) := run_tree (target_runD tree_ops za payload cfg) oracle 0%nat [] in
  evs ++ match r with Some rc => [TReturn rc] | None => [] end.
End ZRunD.
