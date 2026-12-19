(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12. Share the DeflKit6, FlushPend and ReadBuf interfaces. *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec StoreOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2Tac MemRel DSLayout ZSLayout FillWinMem DeflM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface ZChkAdl DeflateState Trees TreeModel SendModel DeflateLz FillWinModel RefDeflStored3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Footprint.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Tree Require Result.
Local Open Scope Z_scope.

Abbreviation count X size :=
  (if size <? cs_avail_in (ds_strm X) then size%Z else cs_avail_in (ds_strm X)).
Abbreviation advance st len :=
  (cset_total_in (cset_next_in st (cs_next_in st + len)) (wrap64 (cs_total_in st + len))).
Abbreviation consume move st wrap n :=
  (let bytes := arr_slice (cs_input st) (cs_next_in st) n in
   let st1 := cset_avail_in st (cs_avail_in st - n) in
   move (if wrap =? 1 then cset_adler st1 (adler32_upd (cs_adler st1) bytes)
         else if wrap =? 2 then cset_adler st1 (crc32_upd (cs_adler st1) bytes) else st1) n%Z).

Local Definition next st n := advance st n.
Definition stream st wrap n := consume next st wrap n.

Lemma outputs st w n :
  cs_avail_out (stream st w n) = cs_avail_out st /\ cs_total_out (stream st w n) = cs_total_out st
  /\ cs_out_rev (stream st w n) = cs_out_rev st.
Proof.
  unfold stream, next. cbv zeta. destruct (w =? 1); [|destruct (w =? 2)]; repeat split.
Qed.

Lemma into_window X off size n :
  count X size = n ->
  read_buf X (RB_window off) size =
  (if n =? 0 then X
   else set_strm (set_window X (arr_upd (ds_window X) off
     (arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) n)))
     (stream (ds_strm X) (ds_wrap X) n), n).
Proof.
  intro E. unfold read_buf. cbv zeta. rewrite E.
  destruct (Z.eqb_spec n 0) as [->|]; reflexivity.
Qed.

Local Lemma replace_stream X a b : set_strm (set_strm X a) b = set_strm X b.
Proof. destruct X. reflexivity. Qed.

(* The stored-block path accounts for the output bytes after read_buf
   has consumed the input and updated the checksum. *)
Lemma stored s n : 0 < n <= cs_avail_in (ds_strm s) ->
  let X := set_strm s (stream (ds_strm s) (ds_wrap s) n) in
  rbpost s n = set_strm X (cset_total_out (cset_avail_out
    (cs_emit (ds_strm X) (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) n))
    (cs_avail_out (ds_strm X) - n)) (wrap64 (cs_total_out (ds_strm X) + n))).
Proof.
  intros Hn X. subst X. unfold rbpost, read_buf, stream, next. cbv zeta.
  replace (count s n) with n by (destruct (Z.ltb_spec n (cs_avail_in (ds_strm s))); lia).
  replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  destruct (ds_wrap s =? 1); [|destruct (ds_wrap s =? 2)];
    rewrite !replace_stream; first [reflexivity | f_equal; destruct (ds_strm s); reflexivity].
Qed.

Definition window (steps : bvmap 5 word -> heap -> Prop) (install : heap -> deflate_state -> Prop)
    X off size (guard : option (heap -> Prop)) (exit : bvmap 5 word -> heap -> Prop) :=
  let result := read_buf X (RB_window off) size in
  Tree.Result.post steps install (fst result)
    (fun R M =>
      let tail := getr R 10 = zw (snd result) /\ exit R M in
      match guard with None => tail | Some shadow => shadow M /\ tail end).

Abbreviation copied segs install areas transition X src addr m1 M n bytes M0 :=
  (install M0%function M%function (set_strm X (transition (ds_strm X) (ds_wrap X) n%Z))
   /\ agree_out (areas (cs_emit (ds_strm X) bytes)) m1 M0
   /\ cells segs M addr 1 1 n
      (fun i => bnth (fbytes (arr_get src) (cs_next_in (ds_strm X)) (Z.to_nat n)) (Z.to_nat i))).
