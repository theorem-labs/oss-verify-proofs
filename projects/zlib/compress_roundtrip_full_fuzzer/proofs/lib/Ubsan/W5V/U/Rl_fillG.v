(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Rl_fillG — deflate_rle's head (lookahead test, fill_window call, the need_more / tail exits and the
      literal / scan split) at every deflateInit2 geometry and wrap, on the UBSan round-trip image (       
                , roots hand batch 2; the U twin of plain               , proof after               , itself a port
      of        's ACCEPTED U Zg_fast_fillG).

    UBSan code         ..         (w5u/startup-dis/all.dis):
      [lw a0,180(s0)]; lookahead >= 259 goes to        : match_length = 0, strstart = 0 -> LIT        , else SCAN;
      else fill_window (       , at sp - 128), then lookahead < 259 with flush = 0 -> NEEDMORE         (return 0),
      lookahead = 0 -> TAIL        , else match_length = 0, lookahead < 3 -> LIT, strstart = 0 -> LIT, else SCAN.
    The model is plain's [GzDA.DA_Model.rl_fill].  The statement is plain's over the U kit, plus the U-only premise
    [- 2^62 <= ds_block_start X < 2^62] that the UBSan fill_window's contract asks (as Hf_fillG).  NEW. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Stream.ReturnFrame.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast6
  ubsan_halts.Z.RefDeflSafeW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.DA_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_slow_frameG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Z_defl_ifaceGw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Zg_slow_frameG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Rl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section RFILL.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs)
  (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HFW : fill_window_stmtgG.

Local Notation RKq := (RKG L WS HS LB flush rest0 lo r fj F fc me).

Lemma rle_fillG : forall (Q : machine_state -> Prop) (X : deflate_state),
  SCFGgG inp WS HS LB X -> rle_trip_ok WS HS X flush -> 0 <= flush <= 5 ->
  cs_avail_in (ds_strm X) < 2^31 -> din_tie inp X ->
  (* U only: the UBSan fill_window's contract asks block_start's range (as U Zg_fast_fillG / Hf_fillG) *)
  - 2 ^ 62 <= ds_block_start X < 2 ^ 62 ->
  (forall X1, rl_fill X flush = (X1, Some (LRet need_more)) -> RKretG L WS HS LB flush rest0 lo r fj F fc me Q 0 X1) ->
  (forall X1, rl_fill X flush = (X1, Some LBreak) -> RKq Q Z_RLE_TAIL X1) ->
  (forall X1, rl_fill X flush = (X1, None) -> (ds_lookahead X1 < MIN_MATCH \/ ds_strstart X1 = 0) ->
     RKq Q Z_RLE_LIT (set_match_length X1 0)) ->
  (forall X1, rl_fill X flush = (X1, None) -> MIN_MATCH <= ds_lookahead X1 -> 0 < ds_strstart X1 ->
     RKSG L WS HS LB flush rest0 lo r fj F fc me Q (set_match_length X1 0)) ->
  RKq Q Z_RLE_HEAD X.
Proof using All.
  intros Q X CFG (RLA & FWOK & RLA1 & RLN) HFL AIN TIE BSR KNM KBRK KLIT KSCAN.
  unfold RKG. intros until m'. intros SI0. pose proof SI0 as (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI).
  rename m' into m.
  pose proof CTX as CTX0. destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp.
  pose proof DR as DR0. destruct DR as [ZS ST].
  destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO].
  pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_A GA. lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold rleR, Z_RLE_HEAD. unfold rle_frame in FR. unfold slow_WG in MU.
  unfold RKretG, RKG, RKSG, rleR, Z_RLE_EPI, Z_RLE_TAIL, Z_RLE_LIT, Z_RLE_SCAN in KNM, KBRK, KLIT, KSCAN.
  change MAX_MATCH with 258 in *. change MIN_MATCH with 3 in *.
  zs. zstep.
  if_cases KLA; zify_cond KLA; rewrite ?unsigned_lit in KLA by lia; rewrite ?sx32_wz in KLA by lia.
  - (* lookahead >= 259: no fill; match_length = 0; strstart = 0 -> LIT, else SCAN *)
    assert (EF : rl_fill X flush = (X, None)).
    { unfold rl_fill. change MAX_MATCH with 258.
      replace (ds_lookahead X <=? 258) with false by (first [symmetry; apply Z.leb_gt; lia | apply Z.leb_gt; lia]).
      reflexivity. }
    pose proof (RLN ltac:(rewrite EF; reflexivity)) as RL1. rewrite EF in RL1. cbn [fst] in RL1. cbv zeta in RL1.
    destruct RL1 as (TI1 & LA1 & _). pose proof TI1 as TI1c.
    destruct TI1c as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
    name_mem mA.
    pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
    zs. name_mem mB.
    assert (SI' : RINVG L WS HS LB flush rest0 lo r fj me (set_match_length X 0) mB).
    { tr_groupsG MUf WMf.
      split; [split|].
      - exact ZS.
      - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC
          | first [exact GD | do 5 eexists; unfold dsD_cells; dsred; close_cells GD]
          | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
          | exact Gwin| exact Gprev| exact Ghead| exact Gpend| first [close_lens_set LENS | close_lensG LENS | exact LENS]
          | exact LAY1 | exact GEO].
      - split; [exact SZ|]. split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|].
        split; [exact ROOM|].
        split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    zs. zstep.
    if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia.
    + eapply (KLIT X EF); [right; lia | exact SI'].
    + eapply (KSCAN X EF); [lia | lia | exact SI'].
  - (* lookahead < 259: fill_window *)
    assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -128)) = bv_unsigned (r_sp r) + -128) by (apply unsigned_lit; lia).
    pose proof (fill_window_keep X) as KEEP. unfold fw_keep in KEEP.
    assert (EO : cs_out_rev (ds_strm (fill_window X)) = cs_out_rev (ds_strm X)) by (decompose [and] KEEP; assumption).
    clear KEEP.
    pose proof (unbox _ ROOM) as OL0.
    unfold dout in DOUT. pose proof (outv_length rest0 (ds_strm X) OL0) as OL.
    clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
    zs. zs.
    call (HFW L WS HS LB X inp (Z.of_nat (length rest0)) lo).
    1:{ exact DR0. } 1:{ exact SZ. } 1:{ apply (slow_dinG L WS HS LB inp rest0 lo r me CTX0). unfold slow_WG. exact MU. }
    1:{ exact TIE. } 1:{ exact MI. }
    1:{ rewrite ESP. exact STK. } 1:{ unfold Z_FILLWIN_STACKG, Z_FILLWIN_STACK. rewrite ESP. lia. }
    1:{ rewrite ESP. Z.div_mod_to_equations. lia. }
    1:{ unfold dlay_belowG. lia. } 1:{ exact IO. } 1:{ apply FWOK. lia. } 1:{ exact AIN. } 1:{ exact BSR. } 1:{ reflexivity. }
    name_mem mA. rewrite ESP in PC.
    lazymatch goal with H : ReturnFrame.window _ (Some _) (fill_window X) |- _ =>
      destruct H as [DR1 [SZ1 ?]] end.
    assert (SI1 : RINVG L WS HS LB flush rest0 lo r fj me (fill_window X) mA).
    { split; [exact DR1|]. split; [exact SZ1|]. split; [unfold dout, outv; rewrite EO; exact DOUT|].
      split; [rewrite EO; exact ROOM|].
      split; [exact FR|]. split; [exact PC|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    remember (fill_window X) as X1 eqn:EX1.
    assert (EFm : rl_fill X flush = (X1, if (ds_lookahead X1 <=? 258) && (flush =? Z_NO_FLUSH) then Some (LRet need_more)
                                        else if ds_lookahead X1 =? 0 then Some LBreak else None)).
    { unfold rl_fill. change MAX_MATCH with 258.
      replace (ds_lookahead X <=? 258) with true by (first [symmetry; apply Z.leb_le; lia | apply Z.leb_le; lia]).
      cbv zeta. rewrite <- EX1. destruct (_ && _); [reflexivity|]. destruct (_ =? 0); reflexivity. }
    rewrite EFm in RLA1. cbn [fst] in RLA1.
    clear DR0 DOUT OL OL0 EO.
    pose proof SI1 as (DR2 & SZ2 & DOUT2 & ROOM2 & FR2 & STK2 & MU2 & WM2 & MI2).
    destruct DR2 as [ZS ST].
    clear LENS LAY1 GEO MU. unfold slow_WG in MU2. pose proof SZ2 as (SZ2w & SZ2h & SZ2l).
    destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY2 GEO2].
    open_A GA.
    unfold Z_NO_FLUSH in EFm.
    (* the common code at        : lookahead = 0 -> TAIL; match_length = 0; lookahead < 3 -> LIT; strstart = 0 -> LIT; else SCAN *)
    assert (CONT : (ds_lookahead X1 <=? 258) && (flush =? 0) = false ->
      forall a1 a5 a6 a7 a11 a12 a13 a14 a15 a16 a17 a28 a29 a30 a31,
      evt usegs Q (MS (rleR L flush r a1 a5 a6 a7 (wz (ds_lookahead X1)) a11 a12 a13 a14 a15 a16 a17 a28 a29 a30 a31)
          F (wz (symaddr (Symbols.Ubsan.s_deflate_rle + 0xa8)%Z)) fc None mA (seg_rom usegs))).
    { intros EC. intros. unfold rleR. rewrite EC in EFm.
      zstep. if_cases KZ; zify_cond KZ; rewrite ?unsigned_lit in KZ by lia; rewrite ?sx32_wz in KZ by lia.
      - replace (ds_lookahead X1 =? 0) with true in EFm by (first [symmetry; apply Z.eqb_eq; lia | apply Z.eqb_eq; lia]).
        eapply (KBRK X1 EFm). exact SI1.
      - replace (ds_lookahead X1 =? 0) with false in EFm by (first [symmetry; apply Z.eqb_neq; lia | apply Z.eqb_neq; lia]).
        pose proof (RLN ltac:(rewrite EFm; reflexivity)) as RL1. rewrite EFm in RL1. cbn [fst] in RL1. cbv zeta in RL1.
        destruct RL1 as (TI1 & LA1 & _). pose proof TI1 as TI1c.
        destruct TI1c as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
        pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
        zs. name_mem mB.
        assert (SI' : RINVG L WS HS LB flush rest0 lo r fj me (set_match_length X1 0) mB).
        { tr_groupsG MUf WMf.
          split; [split|].
          - exact ZS.
          - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC
              | first [exact GD | do 5 eexists; unfold dsD_cells; dsred; close_cells GD]
              | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
              | exact Gwin| exact Gprev| exact Ghead| exact Gpend| first [close_lens_set LENS | close_lensG LENS | exact LENS]
              | exact LAY2 | exact GEO2].
          - split; [exact SZ2|]. split; [apply (dout_munch _ mA mB L rest0 _ DOUT2 ROOM2 MUf WMf); cbn [disjoint_from]; slia|].
            split; [exact ROOM2|].
            split; [exact FR2|]. split; [exact STK2|]. split; [exact MU2|]. split; [exact WM2| eassumption]. }
        zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia; rewrite ?sx32_wz in K3 by lia.
        + eapply (KLIT X1 EFm); [left; lia | exact SI'].
        + zs. zstep. if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia.
          * eapply (KSCAN X1 EFm); [lia | lia | exact SI'].
          * zs. eapply (KLIT X1 EFm); [right; lia | exact SI']. }
    zs. zstep.
    if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
    + eapply CONT. replace (flush =? 0) with false by (first [symmetry; apply Z.eqb_neq; lia | apply Z.eqb_neq; lia]).
      apply andb_false_r.
    + zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia; rewrite ?sx32_wz in K2 by lia.
      * replace (flush =? 0) with true in EFm by (first [symmetry; apply Z.eqb_eq; lia | apply Z.eqb_eq; lia]).
        replace (ds_lookahead X1 <=? 258) with true in EFm by (first [symmetry; apply Z.leb_le; lia | apply Z.leb_le; lia]).
        zs. zs. eapply (KNM X1 EFm). exact SI1.
      * eapply CONT. replace (ds_lookahead X1 <=? 258) with false by (first [symmetry; apply Z.leb_gt; lia | apply Z.leb_gt; lia]).
        reflexivity.
Qed.
End RFILL.
