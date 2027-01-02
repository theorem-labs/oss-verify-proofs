(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5R.P.Z_defl_put4G — geometry unit (mmap-port's template r2) of live W5R.P.Z_defl_put4 (md5                                 ), drafted by
                              (                       ), then by hand: the pending bound and buffer at 4 * LB /
    4 * ds_lit_bufsize X; [DINVG]'s dszG conjunct.  NEW; live Z_defl_put4 unchanged. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                     md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Z_defl_put4.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 9636430ea8b82931658426097ddb1d63 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_armsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_flushpendG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section PUT4.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctxG L WS HS LB inp rest0 lo r me.

Lemma defl_put4G : forall (Q : machine_state -> Prop) (X : deflate_state) (pc : Z)
    (y1 y5 y6 y7 y12 y13 y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31 : word) (m : mem),
  pc = 0x17ec4 \/ pc = 0x18b94 ->
  DINVG L WS HS LB rest0 lo r me X m ->
  0 <= ds_pending X -> ds_pending X + 4 <= 4 * LB -> 0 <= cs_adler (ds_strm X) < 2^64 ->
  (forall (z1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z18 z19 z21 z22 z28 z29 z30 z31 : word) (m' : mem),
     DINVG L WS HS LB rest0 lo r me (put_adler X) m' ->
     evt psegs Q (MS (deflR L flush r z1 z5 z6 z7 (wz (dl_S L)) z11 z12 z13 z14 z15 z16 z17 z18 z19 z21 z22 z28 z29 z30 z31)
                     F (wz (pc + 112)) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (deflR L flush r y1 y5 y6 y7 (wz (dl_S L)) (wz (cs_adler (ds_strm X))) y12 y13 y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31)
                  F (wz pc) fc None m (seg_rom psegs)).
Proof using L WS HS LB flush inp rest0 lo r F fc me CTX.
  intros until m. intros HPC (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI) RP0 RP4 RA HKG.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. apply box in SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO]. pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_zs ZS. open_A GA. open_pendG Gpend. pose proof (lng_pend _ LENS) as Lpend.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold deflR. unfold defl_frame in FR. unfold defl_WG in MU.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 4 * LB)] m) as MUf. pose proof (wmono_refl psegs m) as WMf.
  remember (cs_adler (ds_strm X)) as a eqn:Ea.
  assert (R3 : 0 <= Z.shiftr a 24 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (R2 : 0 <= Z.shiftr a 16 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (R1 : 0 <= Z.shiftr a 8 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  destruct HPC as [-> | ->].
  - do 6 zs.
    pb_store Gpend (ds_pending_buf X) (4 * ds_lit_bufsize X) (dl_Ab L) (ds_pending X) (wrap8 (Z.shiftr (wrap32 (Z.shiftr a 16)) 8)) ltac:(rewrite unsigned_lit by lia; exact (adler_b3 a RA)).
    do 6 zs.
    pb_store Gpend (arr_set (ds_pending_buf X) (ds_pending X) (wrap8 (Z.shiftr (wrap32 (Z.shiftr a 16)) 8))) (4 * ds_lit_bufsize X) (dl_Ab L) (ds_pending X + 1)
      (wrap8 (Z.land (wrap32 (Z.shiftr a 16)) 255)) ltac:(rewrite unsigned_lit by lia; exact (adler_b2 a RA)).
    do 7 zs.
    pb_store Gpend (arr_set (arr_set (ds_pending_buf X) (ds_pending X) (wrap8 (Z.shiftr (wrap32 (Z.shiftr a 16)) 8))) (ds_pending X + 1) (wrap8 (Z.land (wrap32 (Z.shiftr a 16)) 255)))
      (4 * ds_lit_bufsize X) (dl_Ab L) (ds_pending X + 1 + 1) (wrap8 (Z.shiftr (Z.land a 65535) 8)) ltac:(rewrite unsigned_lit by lia; exact (adler_b1 a RA)).
    do 5 zs.
    pb_store Gpend (arr_set (arr_set (arr_set (ds_pending_buf X) (ds_pending X) (wrap8 (Z.shiftr (wrap32 (Z.shiftr a 16)) 8))) (ds_pending X + 1) (wrap8 (Z.land (wrap32 (Z.shiftr a 16)) 255)))
                     (ds_pending X + 1 + 1) (wrap8 (Z.shiftr (Z.land a 65535) 8)))
      (4 * ds_lit_bufsize X) (dl_Ab L) (ds_pending X + 1 + 1 + 1) (wrap8 (Z.land (Z.land a 65535) 255)) ltac:(rewrite unsigned_lit by lia; exact (adler_b0 a RA)).
    name_mem mB. tr_groupsG MUf WMf.
    eapply HKG.
    split; [split|].
    + unfold put_adler, putShortMSB, put_byte. dsred. rewrite Ea in ZS. do 4 eexists. exact ZS.
    + unfold put_adler, putShortMSB, put_byte. rewrite <- Ea.
      constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| unfold dpendG; dsred; exact Gpend| close_lens_set LENS | exact LAY1| exact GEO].
    + split; [exact SZ|]. split; [unfold put_adler, putShortMSB, put_byte; dsred; apply (dout_munch _ m mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|].
      split; [unfold put_adler, putShortMSB, put_byte; dsred; exact ROOM|].
      split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
  - do 6 zs.
    pb_store Gpend (ds_pending_buf X) (4 * ds_lit_bufsize X) (dl_Ab L) (ds_pending X) (wrap8 (Z.shiftr (wrap32 (Z.shiftr a 16)) 8)) ltac:(rewrite unsigned_lit by lia; exact (adler_b3 a RA)).
    do 6 zs.
    pb_store Gpend (arr_set (ds_pending_buf X) (ds_pending X) (wrap8 (Z.shiftr (wrap32 (Z.shiftr a 16)) 8))) (4 * ds_lit_bufsize X) (dl_Ab L) (ds_pending X + 1)
      (wrap8 (Z.land (wrap32 (Z.shiftr a 16)) 255)) ltac:(rewrite unsigned_lit by lia; exact (adler_b2 a RA)).
    do 7 zs.
    pb_store Gpend (arr_set (arr_set (ds_pending_buf X) (ds_pending X) (wrap8 (Z.shiftr (wrap32 (Z.shiftr a 16)) 8))) (ds_pending X + 1) (wrap8 (Z.land (wrap32 (Z.shiftr a 16)) 255)))
      (4 * ds_lit_bufsize X) (dl_Ab L) (ds_pending X + 1 + 1) (wrap8 (Z.shiftr (Z.land a 65535) 8)) ltac:(rewrite unsigned_lit by lia; exact (adler_b1 a RA)).
    do 5 zs.
    pb_store Gpend (arr_set (arr_set (arr_set (ds_pending_buf X) (ds_pending X) (wrap8 (Z.shiftr (wrap32 (Z.shiftr a 16)) 8))) (ds_pending X + 1) (wrap8 (Z.land (wrap32 (Z.shiftr a 16)) 255)))
                     (ds_pending X + 1 + 1) (wrap8 (Z.shiftr (Z.land a 65535) 8)))
      (4 * ds_lit_bufsize X) (dl_Ab L) (ds_pending X + 1 + 1 + 1) (wrap8 (Z.land (Z.land a 65535) 255)) ltac:(rewrite unsigned_lit by lia; exact (adler_b0 a RA)).
    name_mem mB. tr_groupsG MUf WMf.
    eapply HKG.
    split; [split|].
    + unfold put_adler, putShortMSB, put_byte. dsred. rewrite Ea in ZS. do 4 eexists. exact ZS.
    + unfold put_adler, putShortMSB, put_byte. rewrite <- Ea.
      constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| unfold dpendG; dsred; exact Gpend| close_lens_set LENS | exact LAY1| exact GEO].
    + split; [exact SZ|]. split; [unfold put_adler, putShortMSB, put_byte; dsred; apply (dout_munch _ m mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|].
      split; [unfold put_adler, putShortMSB, put_byte; dsred; exact ROOM|].
      split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.
End PUT4.
