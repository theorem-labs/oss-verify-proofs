(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit; the faster step tactics of asan_agrees_alloc_forced_only/Lib/WalkStore.v are loaded. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.ZBridge
  asan_agrees_alloc_forced_only.Lib.Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Z_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Zp_drep Zp_dkit Zp_trees_iface Zp_defl_iface Zp_slow_model Zp_slow_kit Z_tr_rod Zp_ukit Zgp_fast_kit Zgp_defl_iface3 Zgp_huff_kit Zgp_rle_kit Zgp_rle_model Zgp_rle_fill Zgp_rle_run0 Zgp_rle_scan.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6 DeflateSafe.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.WalkStore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma dist_code_a_0 : arr_get dist_code_a 0 = 0.
Proof. reflexivity. Qed.

Section RDIST.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.

Ltac sym_step := zs; zs.
Ltac sym_guards := zstep; zstep; zs; gF; zstep; zstep; zstep; gX; gF.

Lemma rle_dist : forall (Q : machine_state -> Prop) (X : deflate_state),
  3 <= ds_match_length X -> ds_match_length X <= ds_lookahead X -> ds_match_length X <= 258 ->
  0 <= ds_strstart X -> ds_strstart X + ds_lookahead X <= 2 * dl_ws L ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * dl_lb L -> 0 <= ds_sym_end X < 2^32 ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc X) i < 65536) ->
  ds_w_size X = dl_ws L -> ds_lit_bufsize X = dl_lb L ->
  (ds_sym_next X + 3 <> ds_sym_end X -> RK L flush rest0 lo r fj F fc me Q Z_RLE_HEAD (rtd2 (rtd1 X))) ->
  (ds_sym_next X + 3 = ds_sym_end X -> RKa0 L flush rest0 lo r fj F fc me Q Z_RLE_FBA (rtd2 (rtd1 X))) ->
  RKdist L flush rest0 lo r fj F fc me Q X.
Proof using CTX inp.
  intros Q X ML3 MLLA ML258 Rstr Rsl Rsn0 Rsn3 Rse Rlfc Rdfc WS LBS K1 K2.
  unfold RKdist. intros until m'. intros (DR & DOUT & ROOM & FR & STK & MU & WM & MI). rename m' into m.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  rewrite ?WS in *.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA. open_D GD. open_pend Gpend. open_ct Glt. open_ct Gdt.
  pose proof (ln_pend _ _ LENS) as Lpend. pose proof (ln_ltf _ _ LENS) as Lltf. pose proof (ln_dtf _ _ LENS) as Ldtf.
  lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  pose proof (lo_b _ LAY) as BKb. unfold blk_ok in BKb. pose proof (lo_s _ LAY) as BKs. unfold blk_ok in BKs.
  unfold rleR, Z_RLE_DIST. unfold rle_frame in FR. unfold slow_W in MU.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 212, dl_As L + 2504); (dl_As L + 2504, dl_As L + 2748); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + dl_lb L * 4)] mA) as MUf.
  pose proof (wmono_refl usegs mA) as WMf.

  sym_step. sym_guards.
  pb_store Gpend (ds_pending_buf X) (dl_lb L * 4) (dl_Ab L) (ds_lit_bufsize X + ds_sym_next X) (wrap8 1) ltac:(reflexivity).

  sym_step. sym_guards.
  pb_store Gpend (arr_set (ds_pending_buf X) (ds_lit_bufsize X + ds_sym_next X) (wrap8 1)) (dl_lb L * 4) (dl_Ab L) (ds_lit_bufsize X + ds_sym_next X + 1) (wrap8 0) ltac:(reflexivity).

  sym_step. sym_guards.
  zstep. zstep. zstep. zstep.
  replace (Z.land (ds_match_length X + -3) 255) with (wrap8 (ds_match_length X - 3)) by (unfold wrap8; f_equal; lia).
  assert (Rlc : 0 <= wrap8 (ds_match_length X - 3) < 256) by (apply wrap8_range).
  zstep. try rewrite (zb_lxor_ones 72952) by lia.
  pb_store Gpend (arr_set (arr_set (ds_pending_buf X) (ds_lit_bufsize X + ds_sym_next X) (wrap8 1)) (ds_lit_bufsize X + ds_sym_next X + 1) (wrap8 0))
    (dl_lb L * 4) (dl_Ab L) (ds_lit_bufsize X + ds_sym_next X + 2) (wrap8 (wrap8 (ds_match_length X - 3)))
    ltac:(rewrite unsigned_lit by lia; unfold wrap8; change 255 with (Z.ones 8); rewrite !Z.land_ones by lia; change (2^8) with 256; Z.div_mod_to_equations; lia).

  gF. zstep.
  assert (MIB : mem_inv usegs _) by eassumption.
  pose proof (rod_length_code _ MIB) as TLC. unfold Z_LENGTH_CODE in TLC.
  ld8ro TLC length_code_a 256 72952 (wrap8 (ds_match_length X - 3)) lcode Elcode ltac:(pose proof (length_code_range (wrap8 (ds_match_length X - 3)) Rlc); lia).
  clear TLC.
  pose proof (length_code_range (wrap8 (ds_match_length X - 3)) Rlc) as Rcode. rewrite <- Elcode in Rcode.
  zstep. zstep. rewrite ?Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4. gF. zstep.
  pose proof (u16arr_read usegs _ (dl_As L + 212) (avct (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573) (2 * (lcode + 257))
                (wz (arr_get (ds_dyn_ltree_fc X) (lcode + 257))) (wa (dl_As L + 212 + (lcode + 257) * 4)) Glt
                (avct_nth_fc _ _ 573 (lcode + 257) ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  zs. clear RD.

  zstep.
  ct_store_fc Glt (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573 (dl_As L + 212) (lcode + 257) (wrap16 (arr_get (ds_dyn_ltree_fc X) (lcode + 257) + 1))
    ltac:(first [apply le2_swrap16_inc_mod | apply le2_swrap16_inc | apply le2_sx16_inc]; apply Rlfc; lia).

  assert (MIC : mem_inv usegs _) by eassumption.
  pose proof (rod_dist_code _ MIC) as TDC. unfold Z_DIST_CODE in TDC.
  zstep.
  ld8ro TDC dist_code_a 512 72440 0 dc Edc ltac:(rewrite dist_code_a_0; lia).
  clear TDC. rewrite dist_code_a_0 in Edc. subst dc.
  zstep. gF.
  zstep. zs. gF. zs. zstep.
  replace (wz (dl_As L + 2504 + 0 ≪ 2)) with (wz (dl_As L + 2504 + 4 * 0)) by (f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
  pose proof (u16arr_read usegs _ (dl_As L + 2504) (avct (ds_dyn_dtree_fc X) (ds_dyn_dtree_dl X) 61) (2 * 0)
                (wz (arr_get (ds_dyn_dtree_fc X) 0)) (wa (dl_As L + 2504 + 4 * 0)) Gdt
                (avct_nth_fc _ _ 61 0 ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  zs. clear RD.
  zs. zs. zs. zstep.
  ct_store_fc Gdt (ds_dyn_dtree_fc X) (ds_dyn_dtree_dl X) 61 (dl_As L + 2504) 0 (wrap16 (arr_get (ds_dyn_dtree_fc X) 0 + 1))
    ltac:(first [apply le2_swrap16_inc_mod | apply le2_swrap16_inc | apply le2_sx16_inc]; apply Rdfc; lia).

  zs. zs. zs. zstep. zs. zs. zs.
  name_mem mB.
  tr_groups MUf WMf.
  assert (SI' : RINV L flush rest0 lo r fj me (rtd2 (rtd1 X)) mB).
  { subst lcode. unfold rtd2, rtd1. cbv zeta.
    split; [split|].
    - exact ZS.
    - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens_set LENS | exact LAY1].
    - split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
      split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  destruct (Z_lt_le_dec (ds_sym_end X) (2^31)) as [SEs|SEb].
  - rewrite ?sx32_wz by lia.
    zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
    + unfold Z_RLE_HEAD, RK, rleR in K1. eapply (K1 ltac:(lia)). exact SI'.
    + zs. specialize (K2 ltac:(lia)). unfold Z_RLE_FBA, RKa0, rleR in K2.
      replace (ds_strstart (rtd2 (rtd1 X))) with (ds_strstart X + ds_match_length X) in K2 by reflexivity.
      eapply K2. exact SI'.
  -
    rewrite ?(sx32_wz_big (ds_sym_end X)) by lia.
    zstep. if_cases KB; [clear KB| kill_brh KB].
    unfold Z_RLE_HEAD, RK, rleR in K1. eapply (K1 ltac:(lia)). exact SI'.
Qed.
End RDIST.
