(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5W (pc-inflate           , the UBSan bridge,                s1): the U twin of                         md5                                  by                    (module paths to W5W / W5V / W5U, RtImageU, heap floor        , allocator words         /        ), then by hand where marked [U]. *)
(* W5N (                  , the iinit re-point,           s3): twin of unit-d's                         md5                                 ; 3-way merged with                        (headers only); module paths of W5N's files and twins moved W5R / W6 -> W5N (                     ). Edits marked [RG]. *)
(* [RG] base = unit-d's r6 W5R/P/Z_inflate_glue.v, ours = W5N/P/Z_inflate_glue.v (header-only changes), theirs = this file: the header conflict resolved to theirs. *)
(* unit-d            (          s1, the inflate totals lift): final_leave_facts (W5R/P/Z_inflate_glue.v) with the
   stream totals kept mod 2^64, as both models and the C keep them, so no bound on total + n is needed. NEW file. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_updwin_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_top_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.HarnessSmall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefZApi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateSafeTY2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZG.RefInflateEqS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflate_runA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZG.InflateFrameIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZG.ZTaintI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZG.RefInflateEqB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma final_leave_factsM : forall s c r TI0 TOT0 NO,
  REGS c r -> BK NO TOT0 (mkW s c r) -> ic_total_in c = TI0 -> ir_in r = arr_len (ic_input c) ->
  let c1 := snd (lv_pre (s_rest s r) (c_rest c r) r) in
  ic_next_in c1 = ir_next r /\ ic_avail_in c1 = ir_have r /\ ic_next_out c1 = ir_put r /\ ic_avail_out c1 = ir_left r
  /\ ic_total_in c1 = wrap64 (TI0 + ir_next r) /\ ic_total_out c1 = wrap64 (TOT0 + ir_put r)
  /\ ic_outbuf c1 = ic_outbuf c /\ ic_input c1 = ic_input c.
Proof.
  intros s c r TI0 TOT0 NO HR (B1 & _ & _ & BC) ETI EIN. cbv zeta.
  destruct HR as (Rn & Rh & Rnh & Rp & Rl & Rpl & _ & _ & Rli & Rlo).
  rewrite lv_pre_shape. cbv zeta. cbn [snd].
  assert (EI : wrap32 (ir_in r - ic_avail_in (c_rest c r)) = ir_next r).
  { unfold c_rest. cbn [ic_avail_in icset_avail_in]. rewrite EIN, <- Rnh. replace (ir_next r + ir_have r - ir_have r) with (ir_next r) by lia. apply wrap32_id. lia. }
  assert (EO : wrap64 (ic_total_out (c_rest c r) + wrap32 (ir_out r - ic_avail_out (c_rest c r))) = wrap64 (TOT0 + ir_put r)).
  { unfold c_rest. cbn [ic_total_out ic_avail_out icset_avail_in icset_next_in icset_avail_out icset_next_out].
    destruct BC as [(A1 & A2)|(A1 & A2 & _)]; cbn [w_c w_r] in A1, A2.
    - rewrite A1, A2, <- B1. cbn [w_c]. rewrite <- Rpl. replace (ir_put r + ir_left r - ir_left r) with (ir_put r) by lia.
      rewrite (wrap32_id (ir_put r)) by lia. reflexivity.
    - rewrite A1, A2, Z.sub_diag. change (wrap32 0) with 0. rewrite Z.add_0_r.
      apply wrap64_id. apply wrap64_range. }
  rewrite EI.
  destruct (negb (Z.land (is_wrap (s_rest s r)) 4 =? 0) && negb (wrap32 (ir_out r - ic_avail_out (c_rest c r)) =? 0));
    unfold c_rest in *; cbn [ic_next_in ic_avail_in ic_next_out ic_avail_out ic_total_in ic_total_out ic_outbuf ic_input
                              icset_data_type icset_adler icset_total_out icset_total_in icset_avail_in icset_next_in icset_avail_out icset_next_out] in *;
    rewrite ?EO, ETI; (repeat split; try reflexivity).
Qed.
