(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Rl_matchG — deflate_rle's match (a run of length >= 3, tallied at distance 1) at every deflateInit2
      geometry, on the UBSan round-trip image (                  , roots DRAFT; the U twin of plain                ).

    UBSan code         ..         (w5u/startup-dis/all.dis), entered with a1 = match_length ([RKMG]):
    _tr_tally_dist (s, 1, len - 3): three sym_buf bytes (1, 0, len - 3) at sym_buf + sym_next, each behind the UBSan
    pointer checks; dyn_ltree[_length_code[len - 3] + 257].Freq + 1 (the table address pc-relative at 1.4,        ; its
    index and the ltree index bound-checked: `not a4,a2; bltu a4,a1`, `bltu s9,a0`); dyn_dtree[_dist_code[0]].Freq + 1
    (the table pc-relative at 1.4,        ; `li a1,60; bltu a1,a0` and the dtree bound in the frame's [sp + 16]); then
    lookahead - match_length, strstart + match_length, match_length = 0, and sym_next = sym_end goes to the flush site
            with a0 = the new strstart, anything else back to the head        .
    The model is plain's pure ZL2D3/Rl_distm ([rdist1] / [rdist2]; it only Requires RtImage, never imports it).
    The statement is plain's over the U kit.  A FRESH walk (no U sibling has a distance-1 tally).  NEW.
    mmap-port           , 1.4: 1.3.1 read both table addresses from GOT cells (        /        , [got_tables_cells]);
    1.4 forms them with auipc / addi (and the _dist_code read is an auipc / lbu), so the walk reads no GOT. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast2
  ubsan_halts.Z.RefDeflFast3 ubsan_halts.Z.RefDeflFast6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.DA_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D3.Rl_distm.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Rl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Rl_litG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_tr_rod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Ltac ltuF := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
  lazymatch c with bv_ltu _ _ =>
  replace c with false by (symmetry; unfold bv_ltu; rewrite !unsigned_lit by lia; apply Z.ltb_ge; lia); cbv iota end end.

Ltac ld8roM TAB a n A idx v Ev RNG :=
  let RD := fresh "RD" in
  pose proof (u8ro_read usegs _ A (av8 a n) idx (Z_to_bv 8 (arr_get a idx)) (wa (A + idx)) TAB (av8_nth a n idx ltac:(lia)) ltac:(lia) eq_refl) as RD;
  let RV := fresh "R" v in
  assert (RV : 0 <= arr_get a idx < 256) by RNG;
  repeat (lazymatch goal with |- context[Z_to_bv 8 (arr_get a idx)] => fail | _ => first [ltuF | zs] end);
  remember (arr_get a idx) as v eqn:Ev;
  cbv beta; try rewrite (bv8_small v) by lia; clear RD.

Section RMATCH.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs)
  (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.

Lemma rle_matchG : forall (Q : machine_state -> Prop) (X : deflate_state),
  trip_inv X -> 3 <= ds_match_length X <= 258 -> ds_match_length X <= ds_lookahead X ->
  ds_strstart X + ds_match_length X <= 2 * WS ->
  (ds_sym_next X + 3 <> ds_sym_end X -> RKG L WS HS LB flush rest0 lo r fj F fc me Q Z_RLE_HEAD (rdist2 (rdist1 X))) ->
  (ds_sym_next X + 3 = ds_sym_end X -> RKAG L WS HS LB flush rest0 lo r fj F fc me Q (rdist2 (rdist1 X))) ->
  RKMG L WS HS LB flush rest0 lo r fj F fc me Q X.
Proof using All.
  intros Q X SV ML3 MLLA SSML K1 K2. unfold RKMG. intros until m'. intros (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI). rename m' into m.
  pose proof (slow_relroG L WS HS LB inp rest0 lo r me CTX) as SRG.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO]. pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_A GA. open_D GD. open_pendG Gpend. open_ct Glt. open_ct Gdt.
  pose proof (lng_pend _ LENS) as Lpend. pose proof (lng_ltf _ LENS) as Lltf. pose proof (lng_dtf _ LENS) as Ldtf.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold rleR. unfold rle_frame in FR. unfold slow_WG in MU. unfold Z_RLE_MATCH.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 212, dl_As L + 2504); (dl_As L + 2504, dl_As L + 2748);
                          (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 4 * LB)] mA) as MUf.
  pose proof (wmono_refl usegs mA) as WMf.
  repeat radv. rewrite ?Z.mod_small by lia.
  pb_store Gpend (ds_pending_buf X) (4 * ds_lit_bufsize X) (dl_Ab L) (ds_lit_bufsize X + ds_sym_next X) (wrap8 (wrap16 1)) ltac:(reflexivity).
  repeat radv.
  pb_store Gpend (arr_set (ds_pending_buf X) (ds_lit_bufsize X + ds_sym_next X) (wrap8 (wrap16 1))) (4 * ds_lit_bufsize X) (dl_Ab L) (ds_lit_bufsize X + ds_sym_next X + 1)
    (wrap8 (Z.shiftr (wrap16 1) 8)) ltac:(reflexivity).
  repeat radv.
  name_mem mB.
  repeat radv.
  replace (Z.land (ds_match_length X + -3) 255) with (wrap8 (ds_match_length X - 3)) in * by (unfold wrap8; f_equal; lia).
  assert (Rlc : 0 <= wrap8 (ds_match_length X - 3) < 256) by (apply wrap8_range).
  pb_store Gpend (arr_set (arr_set (ds_pending_buf X) (ds_lit_bufsize X + ds_sym_next X) (wrap8 (wrap16 1))) (ds_lit_bufsize X + ds_sym_next X + 1) (wrap8 (Z.shiftr (wrap16 1) 8)))
    (4 * ds_lit_bufsize X) (dl_Ab L) (ds_lit_bufsize X + ds_sym_next X + 2) (wrap8 (wrap8 (ds_match_length X - 3)))
    ltac:(rewrite unsigned_lit by lia; unfold wrap8; change 255 with (Z.ones 8); rewrite !Z.land_ones by lia; change (2^8) with 256; Z.div_mod_to_equations; lia).
  repeat radv.
  replace (bv_ltu (wz 18446744073709478775) (wz (wrap8 (ds_match_length X - 3)))) with false
    by (symmetry; unfold bv_ltu; rewrite !unsigned_lit by lia; apply Z.ltb_ge; lia).
  cbv iota.
  assert (MIB : mem_inv usegs _) by eassumption.
  pose proof (rod_length_code _ MIB) as TLC. unfold Z_LENGTH_CODE in TLC.
  ld8roM TLC length_code_a 256 (symaddr Symbols.Ubsan.s__length_code) (wrap8 (ds_match_length X - 3)) lcode Elcode ltac:(pose proof (length_code_range (wrap8 (ds_match_length X - 3)) Rlc); lia).
  clear TLC.
  pose proof (length_code_range (wrap8 (ds_match_length X - 3)) Rlc) as Rcode. rewrite <- Elcode in Rcode.
  repeat radv.
  replace (wz (dl_As L + 212 + (lcode + 257) ≪ 2)) with (wz (dl_As L + 212 + 4 * lcode + 1028))
    by (f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
  pose proof (u16arr_read usegs _ (dl_As L + 212) (avct (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573) (2 * (lcode + 257))
                (wz (arr_get (ds_dyn_ltree_fc X) (lcode + 257))) (wa (dl_As L + 212 + 4 * lcode + 1028)) Glt
                (avct_nth_fc _ _ 573 (lcode + 257) ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  zs. clear RD.
  repeat radv.
  name_mem mC.
  repeat radv.
  ct_store_fc Glt (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573 (dl_As L + 212) (lcode + 257) (wrap16 (arr_get (ds_dyn_ltree_fc X) (lcode + 257) + 1))
    ltac:(first [apply le2_swrap16_inc_mod | apply le2_swrap16_inc | apply le2_sx16_inc]; apply Rlfc; lia).
  repeat radv.
  ltuF.
  assert (MIC : mem_inv usegs _) by eassumption.
  pose proof (rod_dist_code _ MIC) as TDC. unfold Z_DIST_CODE in TDC.
  ld8roM TDC dist_code_a 512 (symaddr Symbols.Ubsan.s__dist_code) 0 dc Edc ltac:(pose proof (dist_code_range 0 ltac:(lia)); lia).
  clear TDC. pose proof (dist_code_range 0 ltac:(lia)) as Rdc30. rewrite <- Edc in Rdc30.
  repeat radv.
  assert (Edc0 : dc = 0) by (rewrite Edc; first [reflexivity | (unfold dist_code_a; reflexivity) | (vm_compute; reflexivity)]).
  subst dc.
  pose proof (u16arr_read usegs _ (dl_As L + 2504) (avct (ds_dyn_dtree_fc X) (ds_dyn_dtree_dl X) 61) (2 * 0)
                (wz (arr_get (ds_dyn_dtree_fc X) 0)) (wa (dl_As L + 2504)) Gdt
                (avct_nth_fc _ _ 61 0 ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  zs. clear RD.
  repeat radv.
  ct_store_fc Gdt (ds_dyn_dtree_fc X) (ds_dyn_dtree_dl X) 61 (dl_As L + 2504) 0 (wrap16 (arr_get (ds_dyn_dtree_fc X) 0 + 1))
    ltac:(first [apply le2_swrap16_inc_mod | apply le2_swrap16_inc | apply le2_sx16_inc]; apply Rdfc; lia).
  repeat radv.
  name_mem mB.
  tr_groupsG MUf WMf.
  assert (SI' : RINVG L WS HS LB flush rest0 lo r fj me (rdist2 (rdist1 X)) mB).
  { subst lcode. unfold rdist2, rdist1. cbv zeta.
    split; [split|].
    - exact ZS.
    - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| (unfold dpendG; dsred; exact Gpend)| close_lens_set LENS | exact LAY1| exact GEO].
    - split; [exact SZ|]. split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
      split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - unfold Z_RLE_HEAD, RKG, rleR in K1. eapply (K1 ltac:(lia)). exact SI'.
  - specialize (K2 ltac:(lia)). unfold Z_RLE_FBA, RKAG, rleR in K2.
    replace (ds_strstart (rdist2 (rdist1 X))) with (ds_strstart X + ds_match_length X) in K2 by reflexivity.
    zs. eapply K2. exact SI'.
Qed.
End RMATCH.
