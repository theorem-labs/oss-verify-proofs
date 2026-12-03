(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/P/Zg_defl_blocks.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 41 of its 80 lines of code are new or changed and 217 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDA/DA_Arms4.v of this fuzz target, with its module paths changed. *)
(* reloc-zl14g5 75fbdb815fe011b4e65ca7d28d850f1c *)
                                                  
(** * GzDA.DA_Arms4: deflate()'s finish test and its avail_in == 0 block test for any flush 0..5
(* reloc_lits: moved to the unpatched link (inv3) *)

    - [defl_fin_ne4]: at 0x1a128 a flush other than Z_FINISH returns Z_OK at once;
    - [defl_fing4]: [GzW.DeflGzTrl.defl_fing3] (flush 0, 4, 5, both trailers) with flush 1, 2, 3
      added through [defl_fin_ne4];
    - [defl_blk98g4]: [P.Zg_defl_blocks.defl_blk98g] for any flush 0..5 (its proof, the premise widened). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_kit
  Z_defl_model Z_defl_kit Z_defl_arms Zg_defl_blocks.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW Require Import DeflGzTrl.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section ARMS4.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctx L inp rest0 lo r me.
Hypothesis HTFB : tr_flush_bits_stmt.

Lemma defl_fin_ne4 : forall (Q : machine_state -> Prop) (X : deflate_state),
  0 <= flush <= 5 -> flush <> 4 -> DKE L rest0 lo r F fc me Q (wz 0) X -> DK L flush rest0 lo r F fc me Q 0x1a50c X.
Proof.
  intros Q X HFL F4 KOK. unfold DK. intros until m'. intros DI.
  unfold deflR.
  zs. zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia; [exfalso; lia|].
  zs. zs. eapply KOK. exact DI.
Qed.

Lemma defl_fing4 : forall (Q : machine_state -> Prop) (X : deflate_state),
  0 <= flush <= 5 -> - 2 <= ds_wrap X <= 2 ->
  (flush = 4 -> 0 < ds_wrap X -> ds_wrap X <> 2 ->
   0 <= ds_pending X /\ ds_pending X + 4 <= 65536 /\ 0 <= cs_adler (ds_strm X) < 2^64 /\ ds_lit_bufsize X = 16384
   /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (put_adler X)
   /\ ds_wrap (flush_pending (put_adler X)) = ds_wrap X /\ 0 <= ds_pending (flush_pending (put_adler X)) < 2^64
   /\ Box (length (cs_out_rev (ds_strm (flush_pending (put_adler X)))) <= length rest0)%nat) ->
  (flush = 4 -> ds_wrap X = 2 ->
   0 <= ds_pending X /\ ds_pending X + 8 <= 65536 /\ 0 <= cs_adler (ds_strm X) < 2^64
   /\ 0 <= cs_total_in (ds_strm X) < 2^64 /\ ds_lit_bufsize X = 16384
   /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (put_gztrl X)
   /\ ds_wrap (flush_pending (put_gztrl X)) = 2 /\ 0 <= ds_pending (flush_pending (put_gztrl X)) < 2^64
   /\ Box (length (cs_out_rev (ds_strm (flush_pending (put_gztrl X)))) <= length rest0)%nat) ->
  (flush <> 4 -> DKE L rest0 lo r F fc me Q (wz 0) X) ->
  (flush = 4 -> ds_wrap X <= 0 -> DKE L rest0 lo r F fc me Q (wz 1) X) ->
  (flush = 4 -> 0 < ds_wrap X -> ds_wrap X <> 2 -> ds_pending (flush_pending (put_adler X)) = 0 ->
   DKE L rest0 lo r F fc me Q (wz 1) (set_wrap (flush_pending (put_adler X)) (- ds_wrap (flush_pending (put_adler X))))) ->
  (flush = 4 -> 0 < ds_wrap X -> ds_wrap X <> 2 -> ds_pending (flush_pending (put_adler X)) <> 0 ->
   DKE L rest0 lo r F fc me Q (wz 0) (set_wrap (flush_pending (put_adler X)) (- ds_wrap (flush_pending (put_adler X))))) ->
  (flush = 4 -> ds_wrap X = 2 -> ds_pending (flush_pending (put_gztrl X)) = 0 ->
   DKE L rest0 lo r F fc me Q (wz 1) (set_wrap (flush_pending (put_gztrl X)) (- ds_wrap (flush_pending (put_gztrl X))))) ->
  (flush = 4 -> ds_wrap X = 2 -> ds_pending (flush_pending (put_gztrl X)) <> 0 ->
   DKE L rest0 lo r F fc me Q (wz 0) (set_wrap (flush_pending (put_gztrl X)) (- ds_wrap (flush_pending (put_gztrl X))))) ->
  DK L flush rest0 lo r F fc me Q 0x1a50c X.
Proof.
  intros Q X HFL RW TRL1 TRL2 KOK KEND K11 K10 K21 K20.
  destruct (Z.eq_dec flush 4) as [F4|F4].
  - exact (defl_fing3 L flush inp rest0 lo r F fc me CTX HTFB Q X ltac:(lia) RW TRL1 TRL2 KOK KEND K11 K10 K21 K20).
  - exact (defl_fin_ne4 Q X HFL F4 (KOK F4)).
Qed.

Lemma defl_blk98g4 : forall (Q : machine_state -> Prop) (X : deflate_state),
  0 <= flush <= 5 -> cs_avail_in (ds_strm X) = 0 -> 0 <= ds_lookahead X < 2^31 -> 0 <= ds_status X < 1000 ->
  (negb (ds_lookahead X =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (ds_status X =? FINISH_STATE)) = true -> DK L flush rest0 lo r F fc me Q 0x1a394 X) ->
  (negb (ds_lookahead X =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (ds_status X =? FINISH_STATE)) = false -> flush = 0 -> DKE L rest0 lo r F fc me Q (wz 0) X) ->
  (negb (ds_lookahead X =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (ds_status X =? FINISH_STATE)) = false -> flush <> 0 -> DK L flush rest0 lo r F fc me Q 0x1a50c X) ->
  DK L flush rest0 lo r F fc me Q 0x1a38c X.
Proof.
  intros Q X HFL AI0 RLA RST KRUN KOK KFIN. unfold DK. intros until m'. intros DI.
  pose proof DI as DI0. destruct DI as (DR & _). destruct DR as [_ ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]. open_A GA.
  unfold deflR. unfold Z_NO_FLUSH, FINISH_STATE in *.
  zs. zstep. if_cases KLA; zify_cond KLA; rewrite ?unsigned_lit in KLA by lia.
  -
    replace (ds_lookahead X =? 0) with true in * by (symmetry; apply Z.eqb_eq; lia). cbn [negb orb] in *.
    zstep. if_cases KF0; zify_cond KF0; rewrite ?unsigned_lit in KF0 by lia.
    + assert (F0 : flush = 0) by lia. replace (flush =? 0) with true in * by (symmetry; apply Z.eqb_eq; lia). cbn [negb andb] in *.
      zs. zs. eapply (KOK eq_refl F0). exact DI0.
    + assert (F4 : flush <> 0) by lia. replace (flush =? 0) with false in * by (symmetry; apply Z.eqb_neq; lia). cbn [negb andb] in *.
      zs. zs. zstep. if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia.
      * replace (ds_status X =? 666) with false in * by (symmetry; apply Z.eqb_neq; lia). cbn [negb] in *.
        unfold DK, deflR in KRUN. eapply (KRUN eq_refl). exact DI0.
      * replace (ds_status X =? 666) with true in * by (symmetry; apply Z.eqb_eq; lia). cbn [negb] in *.
        zs. unfold DK, deflR in KFIN. eapply (KFIN eq_refl F4). exact DI0.
  - replace (ds_lookahead X =? 0) with false in * by (symmetry; apply Z.eqb_neq; lia). cbn [negb orb] in *.
    unfold DK, deflR in KRUN. eapply (KRUN eq_refl). exact DI0.
Qed.
End ARMS4.
