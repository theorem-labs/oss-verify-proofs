(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2D6.Rl_fillG — geometry unit (mmap-port's template r2) of live ZL2D6.Rl_fill (md5                                 ), drafted by
                       (                       ,           s4); the window / hash / lit_bufsize sizes are
    the section's WS HS LB.  NEW; live Rl_fill unchanged. *)
(* D6 wrap-any carry (                       ,                ) of rtw/ZL2D3/Rl_fill.v md5                                   my carried D3 / D4 modules -> ZL2D6, the patched kit cone -> W5G; wrap premises dropped by hand where marked *)
(*              D3 port (                     ) of live GzDA/Rl_fill.v md5                                  onto rt292 *)
(** * GzDA.Rl_fill: deflate_rle's loop head (        ..        ,        ,        )
(* reloc_lits: moved to the unpatched link (inv3) *)

    As [Hf_fill], on deflate_rle's code: lookahead >= 259 skips the fill; otherwise fill_window (at sp - 128), then
    need_more if flush == Z_NO_FLUSH and lookahead < 259 (       , a0 = 0 to the epilogue), the tail if lookahead
    == 0.  Then match_length = 0 ([sw zero,160(s0)]) and the run scan's guard: lookahead >= 3 and strstart != 0 go
    to the scan at        , anything else to the literal (        reloads a1 = sym_next, then [RKLG]).  The model
    is [DA_Model.rl_fill] and the first step of [rl_scan]. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Stream.ReturnFrame.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast6
  ubsan_halts.Z.RefDeflSafeW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.DA_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D3.Rl_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Rl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_armsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_flushpendG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D3.Rl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Z_defl_ifaceGw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_slow_frameG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Rl_modelG.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section RFILL.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HFW : fill_window_stmtgG.

(** match_length = 0, then the scan guard (the code after the fill call,        , and without it,        ) *)
Lemma rle_mlzG : forall (Q : machine_state -> Prop) (X1 : deflate_state) (after : bool)
    (y1 y5 y6 y7 y10 y12 y13 y14 y15 y16 y17 y18 y19 y26 y28 y29 y30 y31 : word) (m : mem),
  RINVG L WS HS LB rest0 lo r me X1 m -> 1 <= ds_lookahead X1 < 2^31 ->
  trip_inv X1 -> ds_w_size X1 = WS -> ds_lit_bufsize X1 = LB ->
  (after = false -> 259 <= ds_lookahead X1) ->
  ((ds_lookahead X1 < MIN_MATCH \/ ds_strstart X1 = 0) -> RKLG L WS HS LB flush rest0 lo r F fc me Q (set_match_length X1 0)) ->
  (MIN_MATCH <= ds_lookahead X1 -> 0 < ds_strstart X1 -> RKSG L WS HS LB flush rest0 lo r F fc me Q (set_match_length X1 0)) ->
  evt psegs Q (MS (rleRG L flush r y1 y5 y6 y7 y10 (wz (ds_lookahead X1)) y12 y13 y14 y15 y16 y17 y18 y19 y26 y28 y29 y30 y31)
                  F (wz (if after then (symaddr (Symbols.Plain.s_deflate_rle + 0xb0)%Z) else (symaddr (Symbols.Plain.s_deflate_rle + 0xc4)%Z))) fc None m (seg_rom psegs)).
Proof.
  intros Q X1 after. intros until m. intros (DR & SZ & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI) RLA TI EWS LBS AFT KL KS.
  pose proof (ti_str _ TI) as RSS0. pose proof (ti_sl _ TI) as RSL. pose proof (ti_sn _ TI) as RSN.
  rewrite EWS in RSL. rewrite LBS in RSN. clear TI.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO]. pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_A GA. open_D GD.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold rleRG. unfold rle_frameG in FR. unfold slow_WG in MU.
  unfold RKLG, RKSG, rleRG, Z_RLE_LIT, Z_RLE_SCAN in KL, KS.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl psegs mA) as WMf.
  (* the two copies of the code (after the fill, and without it) differ only in the guard *)
  destruct after; cbn iota.
  - zs. zs. name_mem mB.
    assert (SI : RINVG L WS HS LB rest0 lo r me (set_match_length X1 0) mB).
    { tr_groupsG MUf WMf.
      split; [split|].
      - exact ZS.
      - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| do 5 eexists; exact GD
          | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
          | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens_set LENS | exact LAY1| exact GEO].
      - split; [exact SZ|]. split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
        split; [exists j0; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
    + zs. eapply (KL ltac:(unfold MIN_MATCH; lia)). exact SI.
    + zstep. if_cases KZ; zify_cond KZ; rewrite ?unsigned_lit in KZ by lia.
      * eapply (KS ltac:(unfold MIN_MATCH; lia) ltac:(lia)). exact SI.
      * zs. zs. eapply (KL ltac:(lia)). exact SI.
  - zs. zs. name_mem mB.
    assert (SI : RINVG L WS HS LB rest0 lo r me (set_match_length X1 0) mB).
    { tr_groupsG MUf WMf.
      split; [split|].
      - exact ZS.
      - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| do 5 eexists; exact GD
          | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
          | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens_set LENS | exact LAY1| exact GEO].
      - split; [exact SZ|]. split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
        split; [exists j0; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    zstep. if_cases KZ; zify_cond KZ; rewrite ?unsigned_lit in KZ by lia.
    + zs. eapply (KL ltac:(lia)). exact SI.
    + eapply (KS ltac:(specialize (AFT eq_refl); unfold MIN_MATCH; lia) ltac:(lia)). exact SI.
Qed.

Lemma rle_fillG : forall (Q : machine_state -> Prop) (X : deflate_state),
  SCFGgG inp WS HS LB X -> rle_trip_ok WS HS X flush -> 0 <= flush <= 5 ->
  cs_avail_in (ds_strm X) < 2^31 -> din_tie inp X ->
  (forall X1, rl_fill X flush = (X1, Some (LRet need_more)) -> RKretG L WS HS LB rest0 lo r F fc me Q 0 X1) ->
  (forall X1, rl_fill X flush = (X1, Some LBreak) -> RKG L WS HS LB flush rest0 lo r F fc me Q Z_RLE_TAIL X1) ->
  (forall X1, rl_fill X flush = (X1, None) -> (ds_lookahead X1 < MIN_MATCH \/ ds_strstart X1 = 0) ->
     RKLG L WS HS LB flush rest0 lo r F fc me Q (set_match_length X1 0)) ->
  (forall X1, rl_fill X flush = (X1, None) -> MIN_MATCH <= ds_lookahead X1 -> 0 < ds_strstart X1 ->
     RKSG L WS HS LB flush rest0 lo r F fc me Q (set_match_length X1 0)) ->
  RKG L WS HS LB flush rest0 lo r F fc me Q Z_RLE_HEAD X.
Proof using L WS HS LB flush inp rest0 lo r F fc me CTX HFW.
  intros Q X C (RLA & FWOK & RLA1 & HOK) HFL AIN TIE KRET KTAIL KLIT KSCAN.
  assert (SSB : forall X1, rl_fill X flush = (X1, None) -> trip_inv X1 /\ ds_w_size X1 = WS /\ ds_lit_bufsize X1 = LB).
  { intros X1 E. destruct (rl_fill_framegG inp WS HS LB X flush C FWOK) as [CF _]. rewrite E in CF. cbn [fst] in CF.
    rewrite E in HOK. cbn [fst snd] in HOK. specialize (HOK eq_refl). cbv zeta in HOK.
    destruct HOK as (TI & _). split; [exact TI|]. split; [exact (gg_ws _ _ _ _ _ CF)| exact (gg_lbs _ _ _ _ _ CF)]. }
  clear HOK.
  unfold RKG. intros until m'. intros SI0. pose proof SI0 as (DR & SZ & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI). rename m' into m.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. apply box in SP16.
  pose proof DR as DR0. destruct DR as [ZS ST]. open_DSTG ST. open_A GA. lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  unfold rleRG, Z_RLE_HEAD. unfold rle_frameG in FR. unfold slow_WG in MU.
  zs. zstep.
  if_cases KLA; zify_cond KLA; rewrite ?unsigned_lit in KLA by lia.
  -
    assert (EF : rl_fill X flush = (X, None)).
    { unfold rl_fill, MAX_MATCH. replace (ds_lookahead X <=? 258) with false by (symmetry; apply Z.leb_gt; lia). reflexivity. }
    pose proof (rle_mlzG Q X false) as ML. unfold rleRG in ML. cbn iota in ML.
    destruct (SSB X EF) as (TI1 & WS1 & LB1).
    eapply ML; [exact SI0| lia| exact TI1| exact WS1| exact LB1| intros _; lia| |].
    + intros HC. exact (KLIT X EF HC).
    + intros HC1 HC2. exact (KSCAN X EF HC1 HC2).
  -
    assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -128)) = bv_unsigned (r_sp r) + -128) by (apply unsigned_lit; lia).
    pose proof (fill_window_keep X) as KEEP. unfold fw_keep in KEEP.
    assert (EO : cs_out_rev (ds_strm (fill_window X)) = cs_out_rev (ds_strm X)) by (decompose [and] KEEP; assumption).
    clear KEEP.
    pose proof (unbox _ ROOM) as OL0.
    unfold dout in DOUT. pose proof (outv_length rest0 (ds_strm X) OL0) as OL.
    clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
    zs. zs.
    call (HFW L WS HS LB X inp (Z.of_nat (length rest0)) lo).
    1:{ exact DR0. } 1:{ exact SZ. } 1:{ apply (slow_dinG L WS HS LB inp rest0 lo r me CTX). unfold slow_WG. exact MU. } 1:{ exact TIE. } 1:{ exact MI. }
    1:{ rewrite ESP. exact STK. } 1:{ unfold Z_FILLWIN_STACKG. lia. } 1:{ rewrite ESP. pose proof (unbox _ SP16). Z.div_mod_to_equations. lia. }
    1:{ unfold dlay_belowG. lia. } 1:{ exact IO. } 1:{ apply FWOK. unfold MAX_MATCH. lia. }
    (* D6 (wrap any): D3's g_wrap goal is gone, W5G's fill_window takes every wrap *)
    1:{ exact AIN. } 1:{ reflexivity. }
    name_mem mA.
    lazymatch goal with H : stk psegs mA _ _ |- _ => rename H into STKA end. rewrite ESP in STKA.
    lazymatch goal with H : ReturnFrame.window _ (Some _) (fill_window X) |- _ =>
      destruct H as [DR1 [SZ1 ?]] end.
    assert (SI1 : RINVG L WS HS LB rest0 lo r me (fill_window X) mA).
    { split; [exact DR1|]. split; [exact SZ1|]. split; [unfold dout, outv; rewrite EO; exact DOUT|]. split; [rewrite EO; exact ROOM|].
      split; [exists j0; exact FR|]. split; [exact STKA|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    remember (fill_window X) as X1 eqn:EX1.
    assert (EFm : rl_fill X flush = (if (ds_lookahead X1 <=? MAX_MATCH) && (flush =? Z_NO_FLUSH) then (X1, Some (LRet need_more))
                                     else if ds_lookahead X1 =? 0 then (X1, Some LBreak) else (X1, None))).
    { unfold rl_fill, MAX_MATCH. replace (ds_lookahead X <=? 258) with true by (symmetry; apply Z.leb_le; lia). cbv zeta.
      rewrite <- EX1. reflexivity. }
    assert (EF1 : fst (rl_fill X flush) = X1) by (rewrite EFm; destruct (_ && _); [|destruct (_ =? 0)]; reflexivity).
    rewrite EF1 in RLA1.
    destruct DR1 as [ZS ST]. open_DSTG ST. open_A GA.
    pose proof SZ1 as (SZ1w & SZ1h & SZ1l).
    clear DR0 DOUT OL OL0 EO.
    zs. zstep.
    unfold Z_NO_FLUSH, MAX_MATCH in EFm.
    if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
    +
      zstep. if_cases KZ; zify_cond KZ; rewrite ?unsigned_lit in KZ by lia.
      * replace (flush =? 0) with false in EFm by (symmetry; apply Z.eqb_neq; lia). rewrite andb_false_r in EFm. cbv beta iota in EFm.
        replace (ds_lookahead X1 =? 0) with true in EFm by (symmetry; apply Z.eqb_eq; lia). cbv beta iota in EFm.
        unfold RKG, rleRG, Z_RLE_TAIL in KTAIL. eapply (KTAIL X1 EFm). exact SI1.
      * replace (flush =? 0) with false in EFm by (symmetry; apply Z.eqb_neq; lia). rewrite andb_false_r in EFm. cbv beta iota in EFm.
        replace (ds_lookahead X1 =? 0) with false in EFm by (symmetry; apply Z.eqb_neq; lia). cbv beta iota in EFm.
        pose proof (rle_mlzG Q X1 true) as ML. unfold rleRG in ML. cbn iota in ML.
        destruct (SSB X1 EFm) as (TI1 & WS1 & LB1).
        eapply ML; [exact SI1| lia| exact TI1| exact WS1| exact LB1| intros E; discriminate E| |].
        -- intros HC. exact (KLIT X1 EFm HC).
        -- intros HC1 HC2. exact (KSCAN X1 EFm HC1 HC2).
    +
      replace (flush =? 0) with true in EFm by (symmetry; apply Z.eqb_eq; lia). rewrite andb_true_r in EFm.
      zstep. if_cases KN; zify_cond KN; rewrite ?unsigned_lit in KN by lia.
      * replace (ds_lookahead X1 <=? 258) with true in EFm by (symmetry; apply Z.leb_le; lia). cbv beta iota in EFm.
        zs. zs. unfold RKretG, Z_RLE_EPI in KRET. eapply (KRET X1 EFm). exact SI1.
      * replace (ds_lookahead X1 <=? 258) with false in EFm by (symmetry; apply Z.leb_gt; lia).
        replace (ds_lookahead X1 =? 0) with false in EFm by (symmetry; apply Z.eqb_neq; lia). cbv beta iota in EFm.
        zstep. if_cases KZ; zify_cond KZ; rewrite ?unsigned_lit in KZ by lia.
        -- exfalso. lia.
        -- pose proof (rle_mlzG Q X1 true) as ML. unfold rleRG in ML. cbn iota in ML.
           destruct (SSB X1 EFm) as (TI1 & WS1 & LB1).
           eapply ML; [exact SI1| lia| exact TI1| exact WS1| exact LB1| intros E; discriminate E| |].
           ++ intros HC. exact (KLIT X1 EFm HC).
           ++ intros HC1 HC2. exact (KSCAN X1 EFm HC1 HC2).
Qed.
End RFILL.
