
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
(* reloc_lits: moved to the unpatched link (take-Pgziou14) *)
(** * GzUW.UW_Rl_fill — deflate_rle's loop head on gzio_fuzzer's patched UBSan link (0x2187c .. 0x218bc, 0x21c84)
    (U-B2 row 15,               , 2026-10-22)

    The U twin of the plain lineage's GzDA.Rl_fill, on the same code shape (no UBSan guard in this stretch):
    lookahead >= 259 skips the fill (0x218b0); otherwise fill_window (at sp - 128, [UW_defl_iface.fill_window_stmtgW],
    the wrap-2 form), then need_more if flush == Z_NO_FLUSH and lookahead < 259 (0x21c84, a0 = 0 to the epilogue),
    the tail (0x21c8c) if lookahead == 0.  Then match_length = 0 ([sw zero,160(s0)]) and the run scan's guard:
    lookahead >= 3 and strstart != 0 go to the scan at 0x218bc (a0 = lookahead, a1 = strstart), anything else to the
    literal (0x21af8).  The model is [DA_Model.rl_fill] and the first step of [rl_scan].  fill_window's statement asks
    block_start in [-2^62, 2^62): the premise [BSX]. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.Contracts.Stream Require ReturnFrame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_model
  Z_slow_kit Zg_defl_iface Zg_slow_frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel
  RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSafeW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import DA_Model.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UW_defl_iface UW_Rl_defs UW_Rl_kit UW_Rl_model.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section RFILL.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte)
  (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.
Hypothesis HFW : fill_window_stmtgW.

(** match_length = 0, then the scan guard (the code after the fill call, 0x2189c, and without it, 0x218b0) *)
Lemma rleU_mlz : forall (Q : machine_state -> Prop) (X1 : deflate_state) (after : bool)
    (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m : mem),
  RINVU L rest0 lo r fj me X1 m -> 1 <= ds_lookahead X1 < 2^31 ->
  trip_inv X1 -> ds_w_size X1 = 32768 -> ds_lit_bufsize X1 = 16384 ->
  (after = false -> 259 <= ds_lookahead X1) ->
  ((ds_lookahead X1 < MIN_MATCH \/ ds_strstart X1 = 0) -> RKU L flush rest0 lo r fj F fc me Q UR_LIT (set_match_length X1 0)) ->
  (MIN_MATCH <= ds_lookahead X1 -> 0 < ds_strstart X1 -> RKSU L flush rest0 lo r fj F fc me Q (set_match_length X1 0)) ->
  evt usegs Q (MS (rleRU L flush r y1 y5 y6 y7 (wz (ds_lookahead X1)) y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31)
                  F (wz (if after then (symaddr (Symbols.Ubsan.s_deflate_rle + 0xac)%Z) else UR_NOFILL)) fc None m (seg_rom usegs)).
Proof using CTX inp.
  intros Q X1 after. intros until m. intros (DR & DOUT & ROOM & FR & STK & MU & WM & MI) RLA TI WS LBS AFT KL KS.
  pose proof (ti_str _ TI) as RSS0. pose proof (ti_sl _ TI) as RSL. pose proof (ti_sn _ TI) as RSN.
  rewrite WS in RSL. rewrite LBS in RSN. clear TI.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA. open_D GD.
  lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  unfold rleRU. unfold rleU_frame in FR. unfold slow_W in MU.
  unfold RKU, RKSU, rleRU, UR_LIT, UR_SCAN in KL, KS. unfold UR_NOFILL.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  destruct after; cbn iota.
  - zs. name_mem mB.
    assert (SI : RINVU L rest0 lo r fj me (set_match_length X1 0) mB).
    { tr_groups MUf WMf.
      split; [split|].
      - exact ZS.
      - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| do 5 eexists; exact GD
          | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
          | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens_set LENS | exact LAY1].
      - split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
        split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
    + eapply (KL ltac:(unfold MIN_MATCH; lia)). exact SI.
    + zs. zstep. if_cases KZ; zify_cond KZ; rewrite ?unsigned_lit in KZ by lia.
      * eapply (KS ltac:(unfold MIN_MATCH; lia) ltac:(lia)). exact SI.
      * zs. eapply (KL ltac:(lia)). exact SI.
  - zs. zs. name_mem mB.
    assert (SI : RINVU L rest0 lo r fj me (set_match_length X1 0) mB).
    { tr_groups MUf WMf.
      split; [split|].
      - exact ZS.
      - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| do 5 eexists; exact GD
          | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
          | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens_set LENS | exact LAY1].
      - split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
        split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    zstep. if_cases KZ; zify_cond KZ; rewrite ?unsigned_lit in KZ by lia.
    + eapply (KL ltac:(lia)). exact SI.
    + eapply (KS ltac:(specialize (AFT eq_refl); unfold MIN_MATCH; lia) ltac:(lia)). exact SI.
Qed.

Lemma rleU_fill : forall (Q : machine_state -> Prop) (X : deflate_state),
  SCFGg inp X -> rle_trip_ok 32768 32768 X flush -> 0 <= flush <= 5 ->
  cs_avail_in (ds_strm X) < 2^31 -> din_tie inp X ->
  - 2 ^ 62 <= ds_block_start X < 2 ^ 62 ->
  (forall X1, rl_fill X flush = (X1, Some (LRet need_more)) -> RKretU L rest0 lo r fj F fc me Q 0 X1) ->
  (forall X1, rl_fill X flush = (X1, Some LBreak) -> RKU L flush rest0 lo r fj F fc me Q UR_TAIL X1) ->
  (forall X1, rl_fill X flush = (X1, None) -> (ds_lookahead X1 < MIN_MATCH \/ ds_strstart X1 = 0) ->
     RKU L flush rest0 lo r fj F fc me Q UR_LIT (set_match_length X1 0)) ->
  (forall X1, rl_fill X flush = (X1, None) -> MIN_MATCH <= ds_lookahead X1 -> 0 < ds_strstart X1 ->
     RKSU L flush rest0 lo r fj F fc me Q (set_match_length X1 0)) ->
  RKU L flush rest0 lo r fj F fc me Q UR_HEAD X.
Proof using HFW CTX.
  intros Q X C (RLA & FWOK & RLA1 & HOK) HFL AIN TIE BSX KRET KTAIL KLIT KSCAN.
  assert (SSB : forall X1, rl_fill X flush = (X1, None) -> trip_inv X1 /\ ds_w_size X1 = 32768 /\ ds_lit_bufsize X1 = 16384).
  { intros X1 E. destruct (rl_fill_frameg inp X flush C FWOK) as [CF _]. rewrite E in CF. cbn [fst] in CF.
    rewrite E in HOK. cbn [fst snd] in HOK. specialize (HOK eq_refl). cbv zeta in HOK.
    destruct HOK as (TI & _). split; [exact TI|]. split; [exact (g_ws _ _ CF)| exact (g_lbs _ _ CF)]. }
  clear HOK.
  unfold RKU. intros until m'. intros SI0. pose proof SI0 as (DR & DOUT & ROOM & FR & STK & MU & WM & MI). rename m' into m.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. apply box in SP16.
  pose proof DR as DR0. destruct DR as [ZS ST]. open_DST ST. open_A GA. lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  unfold rleRU, UR_HEAD. unfold rleU_frame in FR. unfold slow_W in MU.
  zs. zstep.
  if_cases KLA; zify_cond KLA; rewrite ?unsigned_lit in KLA by lia.
  -
    assert (EF : rl_fill X flush = (X, None)).
    { unfold rl_fill, MAX_MATCH. replace (ds_lookahead X <=? 258) with false by (symmetry; apply Z.leb_gt; lia). reflexivity. }
    pose proof (rleU_mlz Q X false) as ML. unfold rleRU, UR_NOFILL in ML. cbn iota in ML.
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
    call (HFW L X inp (Z.of_nat (length rest0)) lo).
    1:{ exact DR0. } 1:{ apply (slow_din L inp rest0 lo r me CTX). unfold slow_W. exact MU. } 1:{ exact TIE. } 1:{ exact MI. }
    1:{ rewrite ESP. exact STK. } 1:{ unfold Z_FILLWIN_STACKG, Z_FILLWIN_STACK. lia. } 1:{ rewrite ESP. pose proof (unbox _ SP16). Z.div_mod_to_equations. lia. }
    1:{ rewrite ESP. eapply dlay_below_mono; [exact (sc_bel _ _ _ _ _ _ CTX)| lia]. } 1:{ exact IO. } 1:{ apply FWOK. unfold MAX_MATCH. lia. } 1:{ exact AIN. } 1:{ exact BSX. } 1:{ reflexivity. }
    name_mem mA. rewrite ESP in PC.
    lazymatch goal with H : ReturnFrame.window _ (Some _) (fill_window X) |- _ => destruct H as [DR1 ?] end.
    assert (SI1 : RINVU L rest0 lo r fj me (fill_window X) mA).
    { split; [exact DR1|]. split; [unfold dout, outv; rewrite EO; exact DOUT|]. split; [rewrite EO; exact ROOM|].
      split; [exact FR|]. split; [exact PC|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    remember (fill_window X) as X1 eqn:EX1.
    assert (EFm : rl_fill X flush = (if (ds_lookahead X1 <=? MAX_MATCH) && (flush =? Z_NO_FLUSH) then (X1, Some (LRet need_more))
                                     else if ds_lookahead X1 =? 0 then (X1, Some LBreak) else (X1, None))).
    { unfold rl_fill, MAX_MATCH. replace (ds_lookahead X <=? 258) with true by (symmetry; apply Z.leb_le; lia). cbv zeta.
      rewrite <- EX1. reflexivity. }
    assert (EF1 : fst (rl_fill X flush) = X1) by (rewrite EFm; destruct (_ && _); [|destruct (_ =? 0)]; reflexivity).
    rewrite EF1 in RLA1.
    destruct DR1 as [ZS ST]. open_DST ST. open_A GA.
    clear DR0 DOUT OL OL0 EO.
    zs. zstep.
    unfold Z_NO_FLUSH, MAX_MATCH in EFm.
    if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
    +
      zstep. if_cases KZ; zify_cond KZ; rewrite ?unsigned_lit in KZ by lia.
      * replace (flush =? 0) with false in EFm by (symmetry; apply Z.eqb_neq; lia). rewrite andb_false_r in EFm. cbv beta iota in EFm.
        replace (ds_lookahead X1 =? 0) with true in EFm by (symmetry; apply Z.eqb_eq; lia). cbv beta iota in EFm.
        unfold RKU, rleRU, UR_TAIL in KTAIL. eapply (KTAIL X1 EFm). exact SI1.
      * replace (flush =? 0) with false in EFm by (symmetry; apply Z.eqb_neq; lia). rewrite andb_false_r in EFm. cbv beta iota in EFm.
        replace (ds_lookahead X1 =? 0) with false in EFm by (symmetry; apply Z.eqb_neq; lia). cbv beta iota in EFm.
        pose proof (rleU_mlz Q X1 true) as ML. unfold rleRU in ML. cbn iota in ML.
        destruct (SSB X1 EFm) as (TI1 & WS1 & LB1).
        eapply ML; [exact SI1| lia| exact TI1| exact WS1| exact LB1| intros E; discriminate E| |].
        -- intros HC. exact (KLIT X1 EFm HC).
        -- intros HC1 HC2. exact (KSCAN X1 EFm HC1 HC2).
    +
      replace (flush =? 0) with true in EFm by (symmetry; apply Z.eqb_eq; lia). rewrite andb_true_r in EFm.
      zstep. if_cases KN; zify_cond KN; rewrite ?unsigned_lit in KN by lia.
      * replace (ds_lookahead X1 <=? 258) with true in EFm by (symmetry; apply Z.leb_le; lia). cbv beta iota in EFm.
        zs. zs. unfold RKretU, UR_EPI in KRET. eapply (KRET X1 EFm). exact SI1.
      * replace (ds_lookahead X1 <=? 258) with false in EFm by (symmetry; apply Z.leb_gt; lia).
        replace (ds_lookahead X1 =? 0) with false in EFm by (symmetry; apply Z.eqb_neq; lia). cbv beta iota in EFm.
        zstep. if_cases KZ; zify_cond KZ; rewrite ?unsigned_lit in KZ by lia.
        -- exfalso. lia.
        -- pose proof (rleU_mlz Q X1 true) as ML. unfold rleRU in ML. cbn iota in ML.
           destruct (SSB X1 EFm) as (TI1 & WS1 & LB1).
           eapply ML; [exact SI1| lia| exact TI1| exact WS1| exact LB1| intros E; discriminate E| |].
           ++ intros HC. exact (KLIT X1 EFm HC).
           ++ intros HC1 HC2. exact (KSCAN X1 EFm HC1 HC2).
Qed.
End RFILL.
