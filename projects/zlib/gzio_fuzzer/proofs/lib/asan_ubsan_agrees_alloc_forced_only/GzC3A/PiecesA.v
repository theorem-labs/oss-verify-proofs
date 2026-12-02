(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/Spec/PrintfModel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 44 of its 106 lines of code are new or changed and 281 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzC3A/PiecesA.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzOps.
Import ListNotations.
Local Open Scope Z_scope.

Section Pieces.
Variable FPP : Z -> Z -> Z -> Z -> Z -> option (list Z * Z).

Definition conv_pieces_f (cnt : Z) (d : dir) (a : parg) : option (list (list Z) * Z) :=
  let fl := if Z.land (d_fl d) LEFT_ADJ =? 0 then d_fl d else Z.land (d_fl d) (Z.lnot ZERO_PAD) in
  let w := d_w d in let p := d_p d in let xp := d_xp d in let t := d_t d in
  match a with
  | PA_s s =>
      if negb (d_ty d =? T_PTR) then None else
      if (p <? 0) && (INT_MAX <=? zlength s) then None else
      let n := if p <? 0 then zlength s else Z.min (zlength s) p in
      tail_pieces cnt (Z.land fl (Z.lnot ZERO_PAD)) w n [] (firstn (Z.to_nat n) s)
  | PA_sn =>
      if negb (d_ty d =? T_PTR) then None else
      let s := NULLSTR in
      if (p <? 0) && (INT_MAX <=? zlength s) then None else
      let n := if p <? 0 then zlength s else Z.min (zlength s) p in
      tail_pieces cnt (Z.land fl (Z.lnot ZERO_PAD)) w n [] (firstn (Z.to_nat n) s)
  | PA_i i =>
      if negb (d_ty d =? T_INT) then None else
      if t =? 99 then tail_pieces cnt (Z.land fl (Z.lnot ZERO_PAD)) w 1 [] [i mod 256] else
      let argi := i mod 2^64 in
      let '(argi, prefix) :=
        if INTMAX_MAX <? argi then ((- argi) mod 2^64, [45])
        else if negb (Z.land fl MARK_POS =? 0) then (argi, [43])
        else if negb (Z.land fl PAD_POS =? 0) then (argi, [32])
        else (argi, []) in
      int_pieces cnt fl w p xp argi prefix (dec_digits argi)
  | PA_u u =>
      if negb (d_ty d =? T_UINT) then None else
      if t =? 117 then int_pieces cnt fl w p xp u [] (dec_digits u)
      else
        let prefix := if negb (u =? 0) && negb (Z.land fl ALT_FORM =? 0)
                      then (if t =? 120 then [48; 120] else [48; 88]) else [] in
        int_pieces cnt fl w p xp u prefix (hex_digits (Z.land t 32) u)
  | PA_z u =>
      if negb (d_ty d =? T_SIZET) then None else
      if t =? 117 then int_pieces cnt fl w p xp u [] (dec_digits u) else None
  | PA_g dd =>
      if negb (d_ty d =? T_DBL) then None else
      if xp && (p <? 0) then None else
      if (1 <? w) || (2^20 <=? p) then None else
      let? (out, r) := FPP (SoftFloat.f128_of_d dd) w p fl t in
      if (r <? 0) || (INT_MAX - cnt <? r) then None else Some ([out], cnt + r)
  | PA_ll v =>
      if negb (d_ty d =? T_LLONG) then None else
      let argi := v mod 2^64 in
      let '(argi, prefix) :=
        if INTMAX_MAX <? argi then ((- argi) mod 2^64, [45])
        else if negb (Z.land fl MARK_POS =? 0) then (argi, [43])
        else if negb (Z.land fl PAD_POS =? 0) then (argi, [32])
        else (argi, []) in
      int_pieces cnt fl w p xp argi prefix (dec_digits argi)
  end.

Fixpoint printf_pieces_loop_f (fuel : nat) (s : list Z) (args : list parg) (cnt : Z) {struct fuel}
    : option (list (list Z) * Z) :=
  match fuel with
  | O => None
  | S fuel' =>
    match s with
    | [] => None
    | c :: _ =>
      if c =? 0 then Some ([], cnt) else
      let lit := lit_run s in
      let l := zlength lit in
      let s1 := skipn (Datatypes.length lit) s in
      match s1 with
      | [] => None
      | c1 :: s2 =>
        if (c1 =? 37) && match s2 with [] => true | c2 :: _ => c2 =? 37 end then None
        else if 0 <? l then
          (if INT_MAX - cnt <? l then None
           else let? (ps, r) := printf_pieces_loop_f fuel' s1 args (cnt + l) in Some (lit :: ps, r))
        else
          match parse_dir s2, args with
          | Some (d, s3), a :: args' =>
              let? (ps1, cnt') := conv_pieces_f cnt d a in
              let? (ps, r) := printf_pieces_loop_f fuel' s3 args' cnt' in
              Some ([] :: ps1 ++ ps, r)
          | _, _ => None
          end
      end
    end
  end.

Definition printf_pieces_f (fmt : list Z) (args : list parg) : option (list (list Z) * Z) :=
  printf_pieces_loop_f (Datatypes.length fmt) fmt args 0.
End Pieces.

(** libiec's fmt_fp from an empty output, as the pieces c3's printf model takes *)
Definition FPP_gz (y w p fl t : Z) : option (list Z * Z) := FmtFp.fmt_fp [] y w p fl t.

(** A gzprintf argument as printf's model takes it. *)
Definition gz_parg (a : gz_arg) : parg :=
  match a with
  | GaInt v => PA_i v
  | GaDouble b => PA_g b
  | GaStr s => PA_s s
  end.

(** The instance's [gvsnprintf]: the text of printf's pieces, for the format without its NUL. *)
Definition gvs_of (FPP : Z -> Z -> Z -> Z -> Z -> option (list Z * Z)) (fmt : list Z) (args : list gz_arg)
    : option (list Z) :=
  match printf_pieces_f FPP (fmt ++ [0]) (map gz_parg args) with
  | Some (ps, _) => Some (concat ps)
  | None => None
  end.
