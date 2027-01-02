(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_inflate_mem.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 35 of its 75 lines of code are new or changed and 70 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Prog ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_infl_defs Z_infl_defs2 Z_inflate_mem Zg_inflate_mem Zg_infl_pure.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate ZApiInst.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow ZG_dview.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_defs D_kit Zlib_iface Z_iimgA Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_drep ZG_irep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma iin_of_comprGA : forall (m : mem) C (comprc : list Z) ti ain,
  u8arr bsegs m C (to_bytes comprc) -> Forall (fun c => 0 <= c < 256) comprc -> 0 <= ti -> 0 <= ain -> ti + ain <= zlength comprc ->
  u8ro bsegs m (C + ti) (av8 (arr_of_list (zfirstn ain (zskipn ti comprc))) (arr_len (arr_of_list (zfirstn ain (zskipn ti comprc)))))
  /\ zlength (zfirstn ain (zskipn ti comprc)) = ain.
Proof.
  intros m C comprc ti ain H HB Hti Hain Hle. unfold zlength in Hle.
  assert (LEN : zlength (zfirstn ain (zskipn ti comprc)) = ain).
  { unfold zlength, zfirstn, zskipn. rewrite length_firstn, length_skipn. lia. }
  split; [|exact LEN].
  pose proof (u8arr_sub_bytes bsegs m C _ (Z.to_nat ti) (Z.to_nat ain) H ltac:(unfold to_bytes; rewrite length_map; lia)) as HB'.
  replace (Z.of_nat (Z.to_nat ti)) with ti in HB' by lia.
  rewrite arr_len_of_list. rewrite Zg_inflate_mem.av8_of_list.
  unfold u8ro, to_bytes, Stdio.to_bytes, zfirstn, zskipn in *. rewrite <- firstn_map, <- skipn_map. exact HB'.
Qed.

Lemma uncompr_splitGA : forall (m : mem) U (uc : list Z) no aout,
  u8arr bsegs m U (to_bytes uc) -> 0 <= no -> 0 <= aout -> no + aout <= zlength uc ->
  let bs := to_bytes uc in
  let rest0 := firstn (Z.to_nat aout) (skipn (Z.to_nat no) bs) in
  length rest0 = Z.to_nat aout
  /\ u8arr bsegs m U (firstn (Z.to_nat no) bs)
  /\ u8arr bsegs m (U + no) rest0
  /\ u8arr bsegs m (U + no + aout) (skipn (Z.to_nat no + Z.to_nat aout) bs).
Proof.
  intros m U uc no aout H Hno Hao Hle. cbv zeta. unfold zlength in Hle.
  assert (LB : length (to_bytes uc) = length uc) by (unfold to_bytes; apply length_map).
  destruct (u8arr_split3 bsegs m U _ (Z.to_nat no) (Z.to_nat aout) H ltac:(lia)) as (H1 & H2 & H3).
  replace (Z.of_nat (Z.to_nat no)) with no in H2, H3 by lia. replace (Z.of_nat (Z.to_nat aout)) with aout in H3 by lia.
  split; [rewrite length_firstn, length_skipn; lia|]. split; [exact H1|]. split; [|exact H3].
  apply (u8arr_of_rw_cells bsegs m _ (Z.to_nat aout)). exact H2.
Qed.

#[local] Transparent Z_infl_defs.iout_bytes.

Lemma uncompr_joinGA : forall (m : mem) U (uc : list Z) no aout c put,
  0 <= no -> 0 <= put <= aout -> no + aout <= zlength uc -> put <= arr_len (ic_outbuf c) ->
  let bs := to_bytes uc in
  let rest0 := firstn (Z.to_nat aout) (skipn (Z.to_nat no) bs) in
  u8arr bsegs m U (firstn (Z.to_nat no) bs) ->
  u8arr bsegs m (U + no) (Z_infl_defs.iout_bytes rest0 c put) ->
  u8arr bsegs m (U + no + aout) (skipn (Z.to_nat no + Z.to_nat aout) bs) ->
  u8arr bsegs m U (to_bytes (zstore uc no (arr_slice (ic_outbuf c) 0 put))).
Proof.
  intros m U uc no aout c put Hno Hput Hle Hob. cbv zeta. intros H1 H2 H3. unfold zlength in Hle.
  assert (LB : length (to_bytes uc) = length uc) by (unfold to_bytes; apply length_map).
  assert (L1 : length (firstn (Z.to_nat no) (to_bytes uc)) = Z.to_nat no) by (rewrite length_firstn; lia).
  assert (LR : length (firstn (Z.to_nat aout) (skipn (Z.to_nat no) (to_bytes uc))) = Z.to_nat aout) by (rewrite length_firstn, length_skipn; lia).
  assert (LSL : length (arr_slice (ic_outbuf c) 0 put) = Z.to_nat put) by (unfold arr_slice; apply arr_slice_nat_length).
  pose proof (Z_infl_defs.iout_bytes_length _ c put ltac:(rewrite LR; lia)) as LO. rewrite LR in LO.
  apply rw_cells_of_u8arr in H2. rewrite LO in H2.
  pose proof (u8arr_join3k bsegs m U _ _ _ (Z.to_nat no) (Z.to_nat aout) L1 H1 ltac:(replace (Z.of_nat (Z.to_nat no)) with no by lia; exact H2)
                ltac:(replace (Z.of_nat (Z.to_nat no)) with no by lia; replace (Z.of_nat (Z.to_nat aout)) with aout by lia; exact H3)) as HJ.
  rewrite Zg_inflate_mem.zstore_at' by (rewrite ?LSL; lia).
  unfold to_bytes at 1. rewrite !map_app, <- firstn_map, <- !skipn_map. fold (to_bytes uc). rewrite LSL.
  match type of HJ with u8arr _ _ _ ?l => replace (firstn (Z.to_nat no) (to_bytes uc) ++ map (Z_to_bv 8) (arr_slice (ic_outbuf c) 0 put) ++ skipn (Z.to_nat put) (skipn (Z.to_nat no) (to_bytes uc))) with l; [exact HJ|] end.
  f_equal. unfold Z_infl_defs.iout_bytes. rewrite <- app_assoc. f_equal.
  - rewrite <- (Zg_infl_pure.av8_sub (ic_outbuf c) put 0 put) by lia. change (Z.to_nat 0) with 0%nat. cbn [skipn]. rewrite firstn_all2 by (rewrite av8_length; lia). reflexivity.
  - rewrite <- (firstn_skipn (Z.to_nat aout) (skipn (Z.to_nat no) (to_bytes uc))) at 2.
    rewrite skipn_app. rewrite length_firstn, length_skipn.
    replace (Z.to_nat put - Nat.min (Z.to_nat aout) (length (to_bytes uc) - Z.to_nat no))%nat with 0%nat by lia. rewrite skipn_O.
    rewrite skipn_skipn. f_equal. f_equal. lia.
Qed.
#[local] Opaque Z_infl_defs.iout_bytes.
