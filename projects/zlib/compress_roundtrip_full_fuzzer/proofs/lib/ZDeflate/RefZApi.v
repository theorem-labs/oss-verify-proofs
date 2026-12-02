(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module names for the proof library of zlib/compress_roundtrip_full_fuzzer; addresses of another zlib build, which no proof used, removed. *)
                                               

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From Stdlib Require Import String.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import MemRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import BvAux.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import ModelRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import DeflateSafe.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ListNotations.
Local Open Scope Z_scope.

Definition ZS_SIZE : Z := 112.
Definition bytes_ok (l : list Z) : Prop := Forall (fun b => 0 <= b < 256) l.

Definition zstrm_ok (z : zstrm) : Prop :=
  0 <= zs_total_in z < 2 ^ 64 /\ 0 <= zs_total_out z < 2 ^ 64 /\ 0 <= zs_adler z < 2 ^ 64
  /\ - 2 ^ 31 <= zs_data_type z < 2 ^ 31.

Definition zs_delta (zc : ZCall) (r : ZRet) : Prop :=
  zs_total_out (zr_strm r) = wrap64 (zs_total_out (zc_strm zc) + zlength (zr_output r))
  \/ (zr_rc r = Z_MEM_ERROR /\ zs_total_out (zr_strm r) = zs_total_out (zc_strm zc)).

Definition CH : Type := option (blk * (Z -> Z)).
Definition hooks_pure : zhooks CH :=
  mkHooks (fun _ _ => fun ch : CH => MRet (ch, ch)) (fun _ => fun ch : CH => MRet (tt, ch)).
Definition ipure {A} (m : SM CH A) (ch : CH) : option A :=
  match m ch with MRet p => Some (fst p) | _ => None end.

Section ZApi.

  Variable DS : Type.
Variable IS : Type.
Variable D : deflate_api DS.
Variable I : inflate_api IS.
  Variable garb : blk -> Z -> Z.
  Variable dblocks : DS -> list (blk * Z).
  Variable iblocks : IS -> list (blk * Z).
  Definition HOOK_DEPTH : Z := 65536.

  Definition Wstrm (strm : Z) : Z -> Prop := fun z => strm <= z < strm + ZS_SIZE.

  Definition Wstrm_out (strm pout n : Z) : Z -> Prop :=
    fun z => (strm <= z < strm + ZS_SIZE) \/ (pout <= z < pout + n).

  Definition Wc2 (pdl dest n : Z) : Z -> Prop :=
    fun z => (pdl <= z < pdl + 8) \/ (dest <= z < dest + n).
  Variable draw : DS -> list blk.
  Variable iraw : IS -> list blk.
  Variable DEQ : DS -> DS -> Prop.
  Variable IEQ : IS -> IS -> Prop.

  Definition deflate_deq_stmt : Prop :=
    forall ds1 ds2 zc f, DEQ ds1 ds2 ->
      snd (da_deflate D ds1 zc f) = snd (da_deflate D ds2 zc f)
      /\ DEQ (fst (da_deflate D ds1 zc f)) (fst (da_deflate D ds2 zc f)).

End ZApi.
