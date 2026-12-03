(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate ZiRepA to the zlib scripted driver library from projects/zlib/zlib_uncompress_fuzzer/proofs/lib/asan_halts_any_exit/zspec/zmodel/InflateInv.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateIeq.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiSeqR.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require AddrAUo.        
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.J6A Require MsgA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.

 
Definition IS_SIZE_A : Z := ISLayout.isl_SIZE.
Definition LENFIX_A : Z := AddrAU.d_lenfix.
Definition DISTFIX_A : Z := AddrAU.d_distfix.

 
Definition isk_blocksA (hdr : Z) (L : N -> option ablk3) (s : inflate_state) (S W : Z) : Prop :=
  ZRepA.grant_atA hdr L (is_self_blk s) S IS_SIZE_A
  /\ ZRepA.ogrant_atA hdr L (is_window_blk s) W (arr_len (is_window s)).

 
Definition isk_rangesA (s : inflate_state) : Prop :=
  HEAD <= is_mode s <= SYNC
  /\ -2^31 <= is_last s < 2^31 /\ -2^31 <= is_wrap s < 2^31 /\ -2^31 <= is_havedict s < 2^31
  /\ -2^31 <= is_flags s < 2^31 /\ 0 <= is_dmax s < 2^32 /\ 0 <= is_check s < 2^64 /\ 0 <= is_total s < 2^64
  /\ 0 <= is_wbits s < 2^32 /\ 0 <= is_wsize s < 2^32 /\ 0 <= is_whave s < 2^32 /\ 0 <= is_wnext s < 2^32
  /\ 0 <= is_hold s < 2^64 /\ 0 <= is_bits s < 2^32
  /\ 0 <= is_length s < 2^32 /\ 0 <= is_offset s < 2^32 /\ 0 <= is_extra s < 2^32
  /\ match is_lencode s with CDyn ofs => 0 <= ofs < 1444 | _ => True end
  /\ match is_distcode s with CDyn ofs => 0 <= ofs < 1444 | _ => True end
  /\ 0 <= is_lenbits s < 2^32 /\ 0 <= is_distbits s < 2^32
  /\ 0 <= is_ncode s < 2^32 /\ 0 <= is_nlen s < 2^32 /\ 0 <= is_ndist s < 2^32 /\ 0 <= is_have s < 2^32
  /\ 0 <= is_next s <= 1444
  /\ -2^31 <= is_sane s < 2^31 /\ -2^31 <= is_back s < 2^31 /\ 0 <= is_was s < 2^32
  /\ (forall i, 0 <= i < 320 -> 0 <= arr_get (is_lens s) i < 2^16)
  /\ (forall i, 0 <= i < 288 -> 0 <= arr_get (is_work s) i < 2^16)
  /\ (forall i, 0 <= i < 1444 -> 0 <= arr_get (is_codes s) i < 2^32)
  /\ (forall i, 0 <= i < arr_len (is_window s) -> 0 <= arr_get (is_window s) i < 256)
  /\ is_bits s < 64 /\ is_hold s < 2 ^ is_bits s.

 
Definition isk_wrA (m : mem) (s : inflate_state) (S W pv : Z) : Prop :=
  Mem.wr_at psegs m S IS_SIZE_A /\ (W <> 0 -> Mem.wr_at psegs m W (arr_len (is_window s))) /\ Mem.wr_at psegs m pv 112.
Definition isk_apartA (pv S W : Z) (s : inflate_state) : Prop :=
  (pv + 112 <= S \/ S + IS_SIZE_A <= pv)
  /\ (W <> 0 -> (pv + 112 <= W \/ W + arr_len (is_window s) <= pv) /\ (S + IS_SIZE_A <= W \/ W + arr_len (is_window s) <= S)).

 
Definition isk_invA (s : inflate_state) (S W pv : Z) : Prop :=
  S mod 16 = 0 /\ AddrAU.img_hi <= S /\ S + IS_SIZE_A <= 2^47 /\ amem_rng S IS_SIZE_A
  /\ AddrAU.img_hi <= pv /\ amem_rng pv 112
  /\ (W = 0 <-> is_window_blk s = None)
  /\ (W <> 0 -> 0 <= is_wbits s <= 23 /\ arr_len (is_window s) = 2 ^ is_wbits s
                /\ W mod 16 = 0 /\ AddrAU.img_hi <= W /\ W + arr_len (is_window s) <= 2^47
                /\ amem_rng W (arr_len (is_window s)))
  /\ (is_wsize s = 0 \/ (W <> 0 /\ is_wsize s = arr_len (is_window s)))
  /\ (is_wsize s <> 0 -> is_wnext s <= is_wsize s /\ is_whave s <= is_wsize s)
  /\ (is_wsize s <> 0 -> is_whave s < is_wsize s -> is_wnext s = is_whave s).

 
Definition isk_shA (m : mem) (s : inflate_state) (S W pv : Z) : Prop :=
  shz0 psegs m pv 112 /\ shz0 psegs m S IS_SIZE_A /\ (W <> 0 -> shz psegs m W (arr_len (is_window s))).

 
Definition zmsg_infA (msg p : Z) : Prop :=
  (msg = MSG_NULL /\ p = 0) \/ (10 <= msg <= 27 /\ In p (MsgA.msgA_addrs msg)).



Definition srep_infA_at_hz (za zf hdr : Z) (m : mem) (L : N -> option ablk3) (HA : Z -> option Z) (pv : Z) (z : zstrm)
    (s : inflate_state) (S W h : Z) : Prop :=
  ZRepA.zsrepA zmsg_infA za zf m pv S z
  /\ ZRepA.gzh_addrA HA (is_head s) h
  /\ ISLayout.isl_scalars Segs6a.s6a_segs LENFIX_A DISTFIX_A m S (ISLayout.ISP pv W) (iset_head s h)
  

  /\ MemRel.cells Segs6a.s6a_segs m (S + 168) 2 2 320 (arr_get (is_lens s))
  /\ MemRel.cells Segs6a.s6a_segs m (S + 808) 2 2 288 (arr_get (is_work s))
  /\ MemRel.cells Segs6a.s6a_segs m (S + 1384) 4 4 1444 (arr_get (is_codes s))
  /\ (W <> 0 -> MemRel.cells Segs6a.s6a_segs m W 1 1 (arr_len (is_window s)) (arr_get (is_window s)))
  /\ isk_rangesA s /\ isk_blocksA hdr L s S W /\ isk_wrA m s S W pv /\ isk_apartA pv S W s /\ isk_invA s S W pv
  /\ isk_shA m s S W pv.
Definition srep_infA_x_hz (za zf hdr : Z) (m : mem) (L : N -> option ablk3) (HA : Z -> option Z) (pv : Z) (z : zstrm)
    (s : inflate_state) : Prop :=
  exists (S W h : Z), srep_infA_at_hz za zf hdr m L HA pv z s S W h.


Definition srep_infA_hz (za zf hdr : Z) (m : mem) (L : N -> option ablk3) (HA : Z -> option Z) (pv : Z) (z : zstrm)
    (s : inflate_state) : Prop :=
  exists s' : inflate_state, ZiSeqR.SEQr s s' /\ srep_infA_x_hz za zf hdr m L HA pv z s'.
Definition srep_infA (m : mem) (L : N -> option ablk3) (HA : Z -> option Z) (pv : Z) (z : zstrm) (s : inflate_state) : Prop :=
  srep_infA_hz (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) (ZRepA.hka_hdr ZRepA.HKA_FA) m L HA pv z s.
