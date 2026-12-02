(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                           md5                                  *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                         md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inflate_memA.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inflate_memA.v, source md5                                  *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inflate_memA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (7) *)
(* [w5n-merge]                        the live W5A edits ([N4a] / [N6a]) carried onto this W5B text by a 3-way merge (base c14 W5A, theirs live W5A, both renamed W5A -> W5B),                        +                            *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Bytes.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prelim.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZApi.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZHarness.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZInst.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_inflate_mem.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_inflate_mem.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZProg ZIface InflateState InflateArms Inflate ZApiInst.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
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
