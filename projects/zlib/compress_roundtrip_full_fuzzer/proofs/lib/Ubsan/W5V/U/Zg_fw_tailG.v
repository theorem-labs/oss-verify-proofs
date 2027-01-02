(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                   (gfix14): the 1.4 fill_window frame (fj, sp-96, s9 = 1, fw_frame r fj), as Z_fw_highG gfix13 and
               's Z_fw_kitG          state it, and the 1.4 D group's 5 hidden lists.  (gfix19: the tail walk itself re-done at 1.4 from the W5U base, see the lemma's comment;
   over       's 1.4 Zg_fw_insertG.) *)
(** * W5V.U.Zg_fw_tailG — U G copy of                    at every deflateInit2 geometry (                  ,                     mmap-port's porter rules + the U kit map; statement pins dropped).  NEW. *)

(* gp-strip (                  ): live W5V/U/Zg_fw_tail.v md5                                 , record proofs -> DEV STUB (record-base) *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_fw_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_fw_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fw_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fast_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_fw_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fast_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fw_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_slow_frameG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_fw_highG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fw_insertG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateLz ubsan_halts.Z.FillWinModel ubsan_halts.Z.LmatchModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma fwg_lxorM : forall a, 0 <= a < 2^64 -> Z.lxor a 18446744073709551615 = 18446744073709551615 - a.
Proof.
  intros a Ha.
  pose proof (Z.add_lxor_2land a 18446744073709551615) as E.
  assert (H : Z.land a 18446744073709551615 = a).
  { replace 18446744073709551615 with (Z.ones 64) by (rewrite Z.ones_equiv; reflexivity). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  rewrite H in E. lia.
Qed.

Ltac ovfG K := if_cases K; [ zify_cond K; rewrite ?unsigned_lit in K by lia; exfalso; lia | ].

Section TAIL.
Variables (L : dlay) (WS HS LB : Z) (inp : list Z) (nout lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : fw_ctxG L WS HS LB inp nout lo r me.

(*                   (gfix19): fwg_tailG at 1.4, from the 1.4 base W5U/U/Zg_fw_tail (                   ) at the
   geometry.  The 1.4 UBSan register roles at the tail (            's note in the base): s7 = 261, s8 = w_size - 262
   (here WS - 262), s9 = 1; y23 stays a binder so positions do not move.  The frame is the 1.4 fill_window frame
   (fj, sp-96).  Walk = the base's; G state = DSTG / dszG / geoG, the window 2 * WS, prev WS, head HS. *)
Ltac brzG := let K := fresh "K" in zstep; if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; rewrite ?unsigned_lit_wrap in K; lia |].
Ltac brcG := let K := fresh "K" in zstep; if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia |].

Lemma fwg_tailG : forall (X : deflate_state) (n : Z)
    (y1 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y19 y23 y28 y29 y30 y31 : word) (m : mem),
  FWINVG L WS HS LB inp lo r fj me X m -> fw_wf WS HS X ->
  0 <= n -> ds_strstart X + ds_lookahead X + n <= (2 * WS) ->
  (ds_lookahead X + n <= 261 -> cs_avail_in (ds_strm X) = 0) ->
  evt usegs (fw_post_genG r F fc L WS HS LB (fill_window_high (fw_insert (set_lookahead X (ds_lookahead X + n)))) inp lo me)
    (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -96)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) y9 (wz n) y11 y12 y13 y14 y15 y16 y17
             (wz (dl_As L + 5932)) y19 (wz 3) (wz 32) (wz 2) (wz 261) (wz (WS - 262)) (wz 1) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
        F (wz Z_FW_TAIL) fc None m (seg_rom usegs)).
Proof using All.
  intros until m. intros (DR & SZ & DIN & FR & STK & MU & WM & MI) FW Hn SLN EXIT. unfold Z_FW_TAIL. unfold fw_WG in MU.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY0 BEL IO DIN0]. unfold Z_FILLWIN_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST]. lay_openG LAY0. pose proof BEL as BEL'. below_openG BEL'.
  pose proof FW as FW0. destruct FW as [Wws Wwsr Wwl Wwsz Wpl Wwm Whs Whsr Whl Whm Whsh Wins Wlook Wsl Wms Wih Whw Wni Wai Winl Wti Wwr Wad1 Wad2 Wwb Wpb Whb Wib].
  open_DSTG ST. clear LAY. open_A GA. open_D GD.
  pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  unfold dwinG in Gwin. rewrite Wws in Gwin. pose proof (av8_zlength (ds_window X) (2 * WS) ltac:(lia)) as LW.
  unfold dprevG, dheadG, u16arr in Gprev, Ghead. rewrite Wws in Gprev. rewrite Whs in Ghead.
  pose proof (av16_zlength (ds_prev X) WS ltac:(lia)) as L16p. pose proof (av16_zlength (ds_head X) HS ltac:(lia)) as L16h.
  destruct (lgo_S _ _ _ _ LAY0) as (_ & LSm & _).
  assert (LSa : Z.land (dl_S L) 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; lia).
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ap L, dl_Ap L + 2 * WS); (dl_Ah L, dl_Ah L + 2 * HS)] m) as MUf.
  pose proof (wmono_refl usegs m) as WMf.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUf1. pose proof (wmono_refl usegs m) as WMf1.
  assert (LAYR : dlayR L WS HS LB) by (split; [exact LAY0| lia]).

  assert (KEND : forall (X3 : deflate_state) (mA : mem) (v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 v28 v29 : word),
    dzs mA L (ds_strm X) -> DSTG mA L X3 -> dszG X3 WS HS LB -> ds_strm X3 = ds_strm X -> fw_wf WS HS X3 ->
    rw_cells usegs mA (bv_unsigned (r_sp r) + -96) (fw_frame r fj) -> stk usegs mA lo (bv_unsigned (r_sp r) + -96) ->
    munch [(lo, bv_unsigned (r_sp r)); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 5968); (dl_Aw L, dl_Aw L + 2 * WS);
           (dl_Ap L, dl_Ap L + 2 * WS); (dl_Ah L, dl_Ah L + 2 * HS)] me mA -> wmono usegs me mA -> mem_inv usegs mA ->
    evt usegs (fw_post_genG r F fc L WS HS LB (fill_window_high X3) inp lo me)
      (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -96)) (r_gp r) (r_tp r) v5 v6 v7 (wz (dl_As L)) y9 (wz (ds_lookahead X + n)) v11 v12 v13 v14 v15 v16 v17
               (wz (dl_As L + 5932)) y19 (wz 3) (wz 32) (wz 2) (wz 261) (wz (WS - 262)) (wz 1) (r_s10 r) (r_s11 r) v28 v29 y30 y31)
          F (wz Z_FW_LOOPT) fc None mA (seg_rom usegs))).
  { intros X3 mA v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 v28 v29 ZSA STA SZ3 ES3 FW3 FRA STKA MUA WMA MIA.
    destruct STA as [A3 B3 C3 D3 lt3 dt3 bt3 blc3 heap3 dep3 win3 prev3 head3 pend3 LENS3 LAY3 GEO3].
    destruct A3 as (g1 & g2 & g3 & g4 & g5 & A3). unfold dsA_cells in A3. destruct ZSA as (q1 & q2 & q3 & q4 & ZSA). unfold zs_call_cells, zs_priv_cells in ZSA. cbn [app] in ZSA.
    unfold Z_FW_LOOPT.
    zstep. if_cases K5; zify_cond K5; rewrite ?unsigned_lit in K5 by lia.
    - apply (fw_highG L WS HS LB inp nout lo r fj F fc me CTX X3). 2:{ exact FW3. }
      split; [split; [exists q1, q2, q3, q4; rewrite ES3; exact ZSA| ]|].
      + constructor; [exists g1, g2, g3, g4, g5; exact A3| exact B3| exact C3| exact D3| exact lt3| exact dt3| exact bt3| exact blc3| exact heap3| exact dep3
                     | exact win3| exact prev3| exact head3| exact pend3| exact LENS3| exact LAY3| exact GEO3].
      + split; [exact SZ3|].
        split; [exact (fw_dinG L WS HS LB inp nout lo r me CTX mA MUA)|]. split; [exact FRA|]. split; [exact STKA|]. split; [exact MUA|]. split; [exact WMA| exact MIA].
    - zs. zstep. if_cases Kb1; zify_cond Kb1; rewrite ?unsigned_lit in Kb1 by lia.
      { exfalso; lia. }
      zs. zstep. if_cases Kb2; zify_cond Kb2; rewrite ?unsigned_lit in Kb2 by lia.
      { exfalso; apply Kb2. exact LSa. }
      zs. rewrite (EXIT ltac:(lia)). zstep. if_cases Kb3; zify_cond Kb3; rewrite ?unsigned_lit in Kb3 by lia.
      { exfalso; lia. }
      apply (fw_highG L WS HS LB inp nout lo r fj F fc me CTX X3). 2:{ exact FW3. }
      split; [split; [exists q1, q2, q3, q4; rewrite ES3; exact ZSA| ]|].
      + constructor; [exists g1, g2, g3, g4, g5; exact A3| exact B3| exact C3| exact D3| exact lt3| exact dt3| exact bt3| exact blc3| exact heap3| exact dep3
                     | exact win3| exact prev3| exact head3| exact pend3| exact LENS3| exact LAY3| exact GEO3].
      + split; [exact SZ3|].
        split; [exact (fw_dinG L WS HS LB inp nout lo r me CTX mA MUA)|]. split; [exact FRA|]. split; [exact STKA|]. split; [exact MUA|]. split; [exact WMA| exact MIA]. }
  zs. zs. zs. zs. zs.
  zstep. if_cases K6; zify_cond K6; rewrite ?unsigned_lit in K6 by lia.
  -
    replace (fw_insert (set_lookahead X (ds_lookahead X + n))) with (set_lookahead X (ds_lookahead X + n))
      by (unfold fw_insert; dsred; replace (MIN_MATCH <=? ds_lookahead X + n + ds_insert X) with false by (symmetry; apply Z.leb_gt; unfold MIN_MATCH; lia); reflexivity).
    name_mem mA. clear MUf WMf. tr_groupsG MUf1 WMf1.
    apply KEND; [exact ZS| | exact SZ| reflexivity| | exact FR| exact STK| exact MU| exact WM| assumption].
    + constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
                   | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| unfold dwinG; dsred; rewrite Wws; exact Gwin
                   | unfold dprevG, u16arr; dsred; rewrite Wws; exact Gprev| unfold dheadG, u16arr; dsred; rewrite Whs; exact Ghead| exact Gpend
                   | close_lensG LENS| dsred; rewrite Wws, Whs, SZl; exact LAY0| exact GEO].
    + destruct FW0; constructor; dsred; first [assumption | lia].
  -
    clear MUf1 WMf1.
    zs. zs. zs. zs. zs. zs. rewrite ?Z.mod_small by lia.
    remember (ds_strstart X - ds_insert X) as str eqn:Estr.
    brcG.
    zs. zs. zs.
    zstep.
    replace (0 <? dl_Aw L) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (dl_Aw L + str <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
    cbn [Z.b2z Z.lxor]. if_false.
    brzG.
    ld8 Gwin (ds_window X) (2 * WS) (dl_Aw L) str ltac:(apply Wwb; lia).
    zs. zs.
    brcG.
    zs. zs. zs. zs.
    zstep.
    rewrite (zb_lxor_ones (dl_Aw L)) by lia.
    if_cases Kw; zify_cond Kw; rewrite ?unsigned_lit in Kw by lia.
    { exfalso; lia. }
    zs.
    ld8 Gwin (ds_window X) (2 * WS) (dl_Aw L) (str + 1) ltac:(apply Wwb; lia).
    zs. zs. zs. zs. zs.
    rewrite (Z.mod_small (arr_get (ds_window X) str) 18446744073709551616) by (pose proof (Wwb str ltac:(lia)); lia).
    rewrite (hash_mach X (arr_get (ds_window X) str) (arr_get (ds_window X) (str + 1))) by lia.
    pose proof (update_hash_range X (arr_get (ds_window X) str) (arr_get (ds_window X) (str + 1)) ltac:(lia)) as Rhv.
    try rewrite (Z.mod_small (arr_get (ds_window X) str) 18446744073709551616) in GA by (pose proof (Wwb str ltac:(lia)); lia).
    try rewrite (hash_mach X (arr_get (ds_window X) str) (arr_get (ds_window X) (str + 1))) in GA by lia.
    remember (update_hash X (arr_get (ds_window X) str) (arr_get (ds_window X) (str + 1))) as h eqn:Eh.
    name_mem m1.
    lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
      eapply evt_cut; [ eapply (fw_insloopG L WS HS LB r F fc hA1 hA2 hA3 hA4 hA5 hD0 hD1 hD2 hD3 hD4 _ _ _ _ _ _ _ _ _ _ _ _ LAYR (Z.to_nat (ds_insert X))
                                 (set_ins_h (set_ins_h (set_lookahead X (ds_lookahead X + n)) (arr_get (ds_window X) str)) h) str)
                      | clear GA GD Gprev Ghead; post_call segs mm ] end.
    + dsred. symmetry. apply Z2Nat.id. lia.
    + subst h. destruct FW0; constructor; dsred; first [assumption | lia | apply update_hash_range; lia].
    + lia.
    + dsred. lia.
    + dsred. lia.
    + unfold dsA_cells. dsred. try rewrite <- Eh. close_cells GA.
    + unfold dsD_cells. dsred. close_cells GD.
    + dsred. exact Gwin.
    + dsred. exact Gprev.
    + dsred. exact Ghead.
    + assumption.
    + name_mem m2. rename PC into GA2. rename PC0 into GD2. rename PC1 into P2. rename POST into H2.
      change (ds_insert (set_ins_h (set_ins_h (set_lookahead X (ds_lookahead X + n)) (arr_get (ds_window X) str)) h)) with (ds_insert X) in *.
      change (ds_lookahead (set_ins_h (set_ins_h (set_lookahead X (ds_lookahead X + n)) (arr_get (ds_window X) str)) h)) with (ds_lookahead X + n) in *.
      assert (FW2 : fw_wf WS HS (set_ins_h (set_ins_h (set_lookahead X (ds_lookahead X + n)) (arr_get (ds_window X) str)) h)).
      { subst h. destruct FW0; constructor; dsred; first [assumption | lia | apply update_hash_range; lia]. }
      destruct (fill_window_insert_wf (Z.to_nat (ds_insert X)) WS HS (set_ins_h (set_ins_h (set_lookahead X (ds_lookahead X + n)) (arr_get (ds_window X) str)) h) str
                  ltac:(dsred; lia) FW2 ltac:(lia) ltac:(dsred; lia) ltac:(dsred; lia)) as (FW3 & FC3 & L3 & S3 & A3).
      change (ds_insert (set_ins_h (set_ins_h (set_lookahead X (ds_lookahead X + n)) (arr_get (ds_window X) str)) h)) with (ds_insert X) in FW3.
      replace (fw_insert (set_lookahead X (ds_lookahead X + n)))
        with (fill_window_insert (Z.to_nat (ds_insert X)) (set_ins_h (set_ins_h (set_lookahead X (ds_lookahead X + n)) (arr_get (ds_window X) str)) h) str).
      2:{ unfold fw_insert. dsred. replace (MIN_MATCH <=? ds_lookahead X + n + ds_insert X) with true by (symmetry; apply Z.leb_le; unfold MIN_MATCH; lia).
          subst str h. reflexivity. }
      destruct (fill_window_insert_shapeG (Z.to_nat (ds_insert X)) (set_ins_h (set_ins_h (set_lookahead X (ds_lookahead X + n)) (arr_get (ds_window X) str)) h) str)
        as (pv & hd & ih & ins & ES & Lp & Lh).
      rewrite ES in GA2, GD2, P2, H2, FW3 |- *.
      tr_groupsG MUf WMf.
      apply KEND; [exact ZS| | first [exact SZ | (unfold dszG; dsred; exact SZ)] | reflexivity| exact FW3| exact FR| exact STK| exact MU| exact WM| assumption].
      constructor; [exists hA1, hA2, hA3, hA4, hA5; exact GA2| exact GB| exact GC| exists hD0, hD1, hD2, hD3, hD4; exact GD2
                   | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| unfold dwinG; dsred; rewrite Wws; exact Gwin
                   | unfold dprevG, u16arr; dsred; rewrite Wws; exact P2| unfold dheadG, u16arr; dsred; rewrite Whs; exact H2| exact Gpend| idtac
                   | dsred; rewrite Wws, Whs, SZl; exact LAY0| exact GEO].
      revert Lp Lh. dsred. intros Lp Lh.
      destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13].
      constructor; dsred.
      all: first [assumption | (rewrite Lp; assumption) | (rewrite Lh; assumption)].
Qed.
End TAIL.
