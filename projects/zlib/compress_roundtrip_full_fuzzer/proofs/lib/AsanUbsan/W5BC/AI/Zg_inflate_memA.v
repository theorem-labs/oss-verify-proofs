(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                           md5                                  *)
(* For each allocator (W5BC/ZAllocator.v). *)
(* w5b-carry P4 (          ):
  W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_memA.v from
  cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_memA.v, source md5
  *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_inflate_memA.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (7) *)
(* [w5n-merge]                        the live W5A edits ([N4a] / [N6a]) carried onto this W5B text by a 3-way merge (base c14 W5A, theirs live W5A, both renamed W5A -> W5B),                        +                            *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.ZApi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.ZHarness.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_inflate_mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_inflate_mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Notation bsegs := RtImageB.rtb_psegs.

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
