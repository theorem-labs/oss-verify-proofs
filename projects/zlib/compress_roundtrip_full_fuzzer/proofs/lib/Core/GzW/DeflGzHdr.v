(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 5b5703f251fd7db647c7b58b9033a4f4 *)
                                                  
(** * GzW.DeflGzHdr: deflate()'s GZIP_STATE arm on gzio_fuzzer's image (gzhead = Z_NULL)
(* reloc_lits: moved to the unpatched link (inv3) *)

    From deflate's status dispatch at         with status 57: strm->adler = crc32(0, Z_NULL, 0), the ten
    header bytes 1f 8b 08 00 00 00 00 00 xfl 03, status = BUSY_STATE, flush_pending, and then either the early
    return (pending <> 0) or the blocks (       ), as Deflate.deflate_gzip_header says.  The shape follows
    submission 5's zlib-header arm (P.Zg_defl_hdr.defl_hdrg). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Core.P.Z_dkit Core.P.Z_trees_iface Core.P.Z_defl_iface ubsan_halts.W5U.U.Z_slow_model
  Core.P.Z_slow_kit ubsan_halts.P.Z_defl_model Core.P.Z_defl_kit Core.P.Z_defl_arms Core.P.Z_flushpend.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzW.Crc32Null.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** the XFL header byte *)
Definition gz_xfl (s : deflate_state) : Z :=
  if ds_level s =? 9 then 2
  else if (Z_HUFFMAN_ONLY <=? ds_strategy s) || (ds_level s <? 2) then 4 else 0.

(** the state after the header bytes, before flush_pending, as the model computes it ... *)
Definition gzhdr_chain (s : deflate_state) : deflate_state :=
  let s := set_strm s (cset_adler (ds_strm s) crc32_init) in
  let s := put_byte s 31 in
  let s := put_byte s 139 in
  let s := put_byte s 8 in
  let s := put_byte s 0 in
  let s := put_byte s 0 in
  let s := put_byte s 0 in
  let s := put_byte s 0 in
  let s := put_byte s 0 in
  let s := put_byte s (gz_xfl s) in
  let s := put_byte s OS_CODE in
  set_status s BUSY_STATE.

(** ... and flat: four field updates.  (Reducing the chain's projections after unfolding put_byte copies each
    state three times, 3^10 in all; the flat form is what the machine proof works with.) *)
Definition gzhdr_pb (s : deflate_state) : arr :=
  arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (ds_pending_buf s)
    (ds_pending s) (wrap8 31))
    (ds_pending s + 1) (wrap8 139))
    (ds_pending s + 1 + 1) (wrap8 8))
    (ds_pending s + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 (gz_xfl s)))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 OS_CODE).

Definition gzhdr_st (s : deflate_state) : deflate_state :=
  set_status (set_pending (set_pending_buf (set_strm s (cset_adler (ds_strm s) crc32_init)) (gzhdr_pb s))
                          (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1))
             BUSY_STATE.

Lemma gzhdr_chain_st : forall s, gzhdr_chain s = gzhdr_st s.
Proof. intros s. destruct s. reflexivity. Qed.

Lemma gzip_header_eq : forall s,
  deflate_gzip_header s =
  (let s5 := flush_pending (gzhdr_st s) in
   if negb (ds_pending s5 =? 0) then (set_last_flush s5 (-1), Some Z_OK) else (s5, None)).
Proof.
  intros s. rewrite <- gzhdr_chain_st.
  unfold deflate_gzip_header, gzhdr_chain, gz_xfl. cbv zeta. reflexivity.
Qed.

(** deflate at the status dispatch's GZIP_STATE test (       ), a3 = status *)

(** the machine's XFL computation at level <> 9: ((level < 2) | (strategy >= 2)) << 2 *)
Lemma xfl_byte_ne9 : forall X, 0 <= ds_level X <= 9 -> ds_level X <> 9 -> 0 <= ds_strategy X <= 4 ->
  bv_unsigned (wz (Z.shiftl (Z.lor (Z.b2z (Z.lxor (ds_level X) 9223372036854775808 <? 9223372036854775810))
                               (Z.lxor (Z.b2z (Z.lxor (ds_strategy X) 9223372036854775808 <? 9223372036854775810)) 1))
                       2)) mod 2^8
  = wrap8 (gz_xfl X) mod 2^8.
Proof.
  intros X HL HN HS. unfold gz_xfl.
  remember (ds_level X) as lv eqn:Elv. remember (ds_strategy X) as st eqn:Est. clear Elv Est X.
  assert (Cl : lv = 0 \/ lv = 1 \/ lv = 2 \/ lv = 3 \/ lv = 4 \/ lv = 5 \/ lv = 6 \/ lv = 7 \/ lv = 8) by lia.
  assert (Cs : st = 0 \/ st = 1 \/ st = 2 \/ st = 3 \/ st = 4) by lia.
  destruct Cl as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]];
    destruct Cs as [->|[->|[->|[->| ->]]]]; vm_compute; reflexivity.
Qed.


Section GZHDR.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).

End GZHDR.
