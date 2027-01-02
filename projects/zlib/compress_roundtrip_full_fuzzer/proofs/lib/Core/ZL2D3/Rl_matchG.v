(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2D3.Rl_matchG — geometry unit (mmap-port's template r2) of live ZL2D3.Rl_match (md5                                 ), drafted by
                       (                       ,           s4); the window / hash / lit_bufsize sizes are
    the section's WS HS LB.  NEW; live Rl_match unchanged. *)
(*              D3 port (                     ) of live GzDA/Rl_match.v md5                                  onto rt292 *)
(** * GzDA.Rl_match: deflate_rle's match at distance 1 (        ..        )

    As the kit's [P.Zg_fast_dist1] and [P.Zg_fast_dist2], on deflate_rle's code, entered with a1 = sym_next
    and a2 = match_length ([RKMG]): the sym_buf bytes 1, 0, match_length - 3, the dyn_ltree count of
    _length_code[len] + 257 (the table's address read from the frame, [sp + 8]), the dyn_dtree count of
    _dist_code[0] ([sp], and dyn_dtree's address [sp + 16]), then lookahead - match_length, strstart +
    match_length and match_length = 0: the state is [rdist2 (rdist1 X)].  sym_next == sym_end goes to the flush
    site at         with a0 = the new strstart, anything else back to the head. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_tr_rod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast2
  ubsan_halts.Z.RefDeflFast3 ubsan_halts.Z.RefDeflFast6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D3.Rl_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D3.Rl_distm.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D3.Rl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section RMATCH.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.

Lemma rle_matchG : forall (Q : machine_state -> Prop) (X : deflate_state),
  trip_inv X -> 3 <= ds_match_length X <= 258 -> ds_match_length X <= ds_lookahead X ->
  ds_strstart X + ds_match_length X <= 2 * WS -> ds_w_size X = WS -> ds_lit_bufsize X = LB ->
  (ds_sym_next X + 3 <> ds_sym_end X -> RKG L WS HS LB flush rest0 lo r F fc me Q Z_RLE_HEAD (rdist2 (rdist1 X))) ->
  (ds_sym_next X + 3 = ds_sym_end X -> RKAG L WS HS LB flush rest0 lo r F fc me Q (rdist2 (rdist1 X))) ->
  RKMG L WS HS LB flush rest0 lo r F fc me Q X.
Proof using L WS HS LB flush inp rest0 lo r F fc me CTX.
  intros Q X SV ML3 MLLA SSML Ews LBS K1 K2. unfold RKMG. intros until m'. intros (DR & SZ & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI). rename m' into m.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  rewrite Ews in *.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO]. pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_A GA. open_D GD. open_pendG Gpend. open_ct Glt. open_ct Gdt.
  pose proof (lng_pend _ LENS) as Lpend. pose proof (lng_ltf _ LENS) as Lltf. pose proof (lng_dtf _ LENS) as Ldtf.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold rleRG. unfold rle_frameG in FR. unfold Z_DIST_CODE, Z_LENGTH_CODE in FR. unfold slow_WG in MU. unfold Z_RLE_MATCH.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 212, dl_As L + 2504); (dl_As L + 2504, dl_As L + 2748);
                          (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 4 * LB)] mA) as MUf.
  pose proof (wmono_refl psegs mA) as WMf.
  do 5 zs. rewrite ?Z.mod_small by lia.
  pb_store Gpend (ds_pending_buf X) (4 * ds_lit_bufsize X) (dl_Ab L) (ds_lit_bufsize X + ds_sym_next X) (wrap8 (wrap16 1)) ltac:(reflexivity).
  do 5 zs.
  pb_store Gpend (arr_set (ds_pending_buf X) (ds_lit_bufsize X + ds_sym_next X) (wrap8 (wrap16 1))) (4 * ds_lit_bufsize X) (dl_Ab L) (ds_lit_bufsize X + ds_sym_next X + 1)
    (wrap8 (Z.shiftr (wrap16 1) 8)) ltac:(reflexivity).
  do 4 zs.
  replace (Z.land (ds_match_length X + -3) 255) with (wrap8 (ds_match_length X - 3)) by (unfold wrap8; f_equal; lia).
  assert (Rlc : 0 <= wrap8 (ds_match_length X - 3) < 256) by (apply wrap8_range).
  do 5 zs.
  pb_store Gpend (arr_set (arr_set (ds_pending_buf X) (ds_lit_bufsize X + ds_sym_next X) (wrap8 (wrap16 1))) (ds_lit_bufsize X + ds_sym_next X + 1) (wrap8 (Z.shiftr (wrap16 1) 8)))
    (4 * ds_lit_bufsize X) (dl_Ab L) (ds_lit_bufsize X + ds_sym_next X + 2) (wrap8 (wrap8 (ds_match_length X - 3)))
    ltac:(rewrite unsigned_lit by lia; unfold wrap8; change 255 with (Z.ones 8); rewrite !Z.land_ones by lia; change (2^8) with 256; Z.div_mod_to_equations; lia).
  assert (MIB : mem_inv psegs _) by eassumption.
  pose proof (rod_length_code _ MIB) as TLC. unfold Z_LENGTH_CODE in TLC.
  (* port delta (rt292): _length_code at         =       (W5P Z_tr_rod), not the gzio image's         =       *)
  ld8ro TLC length_code_a 256 (symaddr Symbols.Plain.s__length_code) (wrap8 (ds_match_length X - 3)) lcode Elcode ltac:(pose proof (length_code_range (wrap8 (ds_match_length X - 3)) Rlc); lia).
  clear TLC.
  pose proof (length_code_range (wrap8 (ds_match_length X - 3)) Rlc) as Rcode. rewrite <- Elcode in Rcode.
  zs. zs.
  replace (wz (lcode ≪ 2 + (dl_As L + 212))) with (wz (dl_As L + 212 + 4 * lcode)) by (f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
  pose proof (u16arr_read psegs _ (dl_As L + 212) (avct (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573) (2 * (lcode + 257))
                (wz (arr_get (ds_dyn_ltree_fc X) (lcode + 257))) (wa (dl_As L + 212 + 4 * lcode + 1028)) Glt
                (avct_nth_fc _ _ 573 (lcode + 257) ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  zs. clear RD. zs.
  ct_store_fc Glt (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573 (dl_As L + 212) (lcode + 257) (wrap16 (arr_get (ds_dyn_ltree_fc X) (lcode + 257) + 1))
    ltac:(first [apply le2_swrap16_inc_mod | apply le2_swrap16_inc | apply le2_sx16_inc]; apply Rlfc; lia).
  (* 1.4 (       ): _dist_code[0] is read at once as 392(s11), s11 = Z_RLE_S11; no frame load of the table address first *)
  assert (MIC : mem_inv psegs _) by eassumption.
  pose proof (rod_dist_code _ MIC) as TDC. unfold Z_DIST_CODE in TDC.
  (* port delta (rt292): _dist_code at         =       (W5P Z_tr_rod), not the gzio image's         =       *)
  ld8ro TDC dist_code_a 512 (symaddr Symbols.Plain.s__dist_code) 0 dc Edc ltac:(pose proof (dist_code_range 0 ltac:(lia)); lia).
  clear TDC. pose proof (dist_code_range 0 ltac:(lia)) as Rdc30. rewrite <- Edc in Rdc30.
  zs. zs. zs.
  replace (wz (dl_As L + 2504 + dc ≪ 2)) with (wz (dl_As L + 2504 + 4 * dc)) by (f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
  pose proof (u16arr_read psegs _ (dl_As L + 2504) (avct (ds_dyn_dtree_fc X) (ds_dyn_dtree_dl X) 61) (2 * dc)
                (wz (arr_get (ds_dyn_dtree_fc X) dc)) (wa (dl_As L + 2504 + 4 * dc)) Gdt
                (avct_nth_fc _ _ 61 dc ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  zs. clear RD.
  zs. zs. zs. zs.
  ct_store_fc Gdt (ds_dyn_dtree_fc X) (ds_dyn_dtree_dl X) 61 (dl_As L + 2504) dc (wrap16 (arr_get (ds_dyn_dtree_fc X) dc + 1))
    ltac:(first [apply le2_swrap16_inc_mod | apply le2_swrap16_inc | apply le2_sx16_inc]; apply Rdfc; lia).
  do 7 zs.
  name_mem mB.
  tr_groupsG MUf WMf.
  assert (SI' : RINVG L WS HS LB rest0 lo r me (rdist2 (rdist1 X)) mB).
  { subst lcode dc. unfold rdist2, rdist1. cbv zeta.
    split; [split|].
    - exact ZS.
    - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| (unfold dpendG; dsred; exact Gpend)| close_lens_set LENS | exact LAY1| exact GEO].
    - split; [exact SZ|]. split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
      split; [exists j0; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - unfold Z_RLE_HEAD, RKG, rleRG in K1. eapply (K1 ltac:(lia)). exact SI'.
  - specialize (K2 ltac:(lia)). unfold Z_RLE_FBA, RKAG, rleRG in K2.
    replace (ds_strstart (rdist2 (rdist1 X))) with (ds_strstart X + ds_match_length X) in K2 by reflexivity.
    zs. eapply K2. exact SI'.
Qed.
End RMATCH.
