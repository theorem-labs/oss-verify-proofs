(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 aa7b5a63e474e574c39ca101269efacb *)
                                                  
(** * GzW.DeflGzTrl: deflate()'s trailer at wrap 2 (the gzip trailer) on gzio_fuzzer's image
(* reloc_lits: moved to the unpatched link (inv3) *)

    At Z_FINISH after the last block (       ): with wrap 2, the four bytes of strm->adler (the crc32) and of
    strm->total_in, least significant first, then flush_pending, wrap = -wrap, and Z_STREAM_END when nothing is
    pending (Deflate.deflate_trailer).  [defl_fing3] joins this arm to submission 5's wrap <> 2 arm
    ([P.Zg_defl_fin.defl_fing]). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Core.P.Z_dkit Core.P.Z_trees_iface Core.P.Z_defl_iface ubsan_halts.W5U.U.Z_slow_model
  Core.P.Z_slow_kit ubsan_halts.P.Z_defl_model Core.P.Z_defl_kit Core.P.Z_defl_put4 Core.P.Z_flushpend
  Core.P.Zg_defl_fin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** the trailer bytes, flat (see GzW.DeflGzHdr on why) *)
Definition gztrl_pb (s : deflate_state) : arr :=
  let a := cs_adler (ds_strm s) in let t := cs_total_in (ds_strm s) in
  arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (ds_pending_buf s)
    (ds_pending s) (wrap8 (Z.land a 255)))
    (ds_pending s + 1) (wrap8 (Z.land (Z.shiftr a 8) 255)))
    (ds_pending s + 1 + 1) (wrap8 (Z.land (Z.shiftr a 16) 255)))
    (ds_pending s + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr a 24) 255)))
    (ds_pending s + 1 + 1 + 1 + 1) (wrap8 (Z.land t 255)))
    (ds_pending s + 1 + 1 + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr t 8) 255)))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr t 16) 255)))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr t 24) 255)).

Definition put_gztrl (s : deflate_state) : deflate_state :=
  set_pending (set_pending_buf s (gztrl_pb s)) (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1).

Lemma gztrl_chain : forall s,
  (let st := ds_strm s in
   let a := cs_adler st in let t := cs_total_in st in
   let s := put_byte s (Z.land a 255) in
   let s := put_byte s (Z.land (Z.shiftr a 8) 255) in
   let s := put_byte s (Z.land (Z.shiftr a 16) 255) in
   let s := put_byte s (Z.land (Z.shiftr a 24) 255) in
   let s := put_byte s (Z.land t 255) in
   let s := put_byte s (Z.land (Z.shiftr t 8) 255) in
   let s := put_byte s (Z.land (Z.shiftr t 16) 255) in
   put_byte s (Z.land (Z.shiftr t 24) 255)) = put_gztrl s.
Proof. intros s. destruct s. reflexivity. Qed.

Lemma gzip_trailer_eq : forall s, ds_wrap s = 2 ->
  deflate_trailer s =
  (let s1 := flush_pending (put_gztrl s) in
   let s2 := if 0 <? ds_wrap s1 then set_wrap s1 (- ds_wrap s1) else s1 in
   (s2, if negb (ds_pending s2 =? 0) then Z_OK else Z_STREAM_END)).
Proof.
  intros s W2. rewrite <- gztrl_chain. unfold deflate_trailer. rewrite W2. cbv zeta. reflexivity.
Qed.

(** a stored byte is the low byte of the register *)
Lemma byte_lo : forall x, x mod 2^8 = wrap8 (Z.land x 255) mod 2^8.
Proof.
  intros x. unfold wrap8. change 255 with (Z.ones 8). rewrite !Z.land_ones by lia. rewrite !Z.mod_mod by lia. reflexivity.
Qed.


Section TRL.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).


(** both trailers: submission 5's [P.Zg_defl_fin.defl_fing] at wrap <> 2, [defl_fing_gz] at wrap 2 *)
End TRL.
