(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState DeflateLz.
Local Open Scope Z_scope.

Definition mu_beta (s : deflate_state) : Z :=
  cs_avail_in (ds_strm s) + ds_lookahead s + ds_match_available s + ds_sym_next s / 3
  + (if ds_level s =? 0 then ds_strstart s - ds_block_start s else 0).

Definition mu_blocks (s : deflate_state) : Z := (mu_beta s + (ds_lit_bufsize s - 2)) / (ds_lit_bufsize s - 1).

Definition mu_run (s : deflate_state) : Z :=
  ds_pending s + (ds_bi_valid s + 7) / 8 + ds_lit_bufsize s * 4 * mu_blocks s.

Definition mu_fin (bs : block_state) (s : deflate_state) : Z :=
  match bs with finish_started | finish_done => ds_lit_bufsize s * 4 | _ => 0 end.

Definition run_mu_ok (run : deflate_state -> Z -> deflate_state * block_state) (s : deflate_state) (flush : Z) : Prop :=
  let '(s1, bs) := run s flush in
  cs_avail_out (ds_strm s) - cs_avail_out (ds_strm s1) + mu_run s1 <= mu_run s + mu_fin bs s.
