(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.DA_BstateG - the U twin (UBSan round-trip image RtImageU) of plain live                    (md5 of record in the unit table),
    drafted by                           r2            (          s3   , step 2): imports to the U kits; the
    deflate() register file is the s3-free [deflR3] (W5V/U/Z_defl_kitG3; s2, s5 .. s8 fixed as in W5V);
    image proofs stubbed; addresses and U-only premises by hand from the GzUW donor (w5u/guw1, RT
    addresses).  NEW. *)

(** * ZL2D6.DA_BstateG — geometry unit (mmap-port's template r2) of live ZL2D6.DA_Bstate (md5                                 ), drafted by
                       (                       ,           s4); the window / hash / lit_bufsize sizes are
    the section's WS HS LB.  NEW; live DA_Bstate unchanged. *)
(* D6 wrap-any carry (                       ,                ) of rtw/ZL2D3/DA_Bstate.v md5                                   my carried D3 / D4 modules -> ZL2D6, the patched kit cone -> W5G; wrap premises dropped by hand where marked *)
(*              D3 port (                     ) of live GzDA/DA_Bstate.v md5                                  onto rt292 *)
(** * GzDA.DA_Bstate: deflate()'s block-state arms at         for any flush (rows 1-3)

    [P.Zg_defl_blocks.defl_bstate] takes flush 0, 4 or 5, and its block_done arm Z_BLOCK only.  At the other
    flushes deflate() runs, before its flush_pending at         ([DA_Model.bd_st]):
    - Z_PARTIAL_FLUSH (1): _tr_align at         ([Fl_stmt.tr_align_stmt]);
    - flush 0, 2, 3, 4: _tr_stored_block(s, NULL, 0, 0) at         (the kit's [Z_tr_stored.tr_stored_block_spec]),
      and at Z_FULL_FLUSH (3) then CLEAR_HASH and the lookahead == 0 reset ([DA_BdFull.bd_full]).
    Every arm ends in [DA_BdTail.bd_tail].  The other block states are [defl_bstate]'s, unchanged. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_flushpend.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_arms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_stored.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_defl_blocks.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.FlushBlockModel
  ubsan_halts.Z.RefDeflStored8 ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.DA_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_defl_kitG3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_defl_armsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_flushpendG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_storedG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Fl_stmtG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Dp6_pathG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.DA_BdTailG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.DA_BdFullG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma ta_strmG : forall s, ds_strm (tr_align s) = ds_strm s.
Proof.
  intros s. unfold tr_align, send_code.
  rewrite (k_bi_flush _ _ _ keeps_strm eq_refl), !(k_send_bits _ _ _ keeps_strm eq_refl). reflexivity.
Qed.

Lemma keeps_lookaheadG : keeps ds_lookahead true true.
Proof.
  constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end;
  match goal with ss : deflate_state |- _ => destruct ss; reflexivity end.
Qed.

Lemma tsb_lookG : forall s, ds_lookahead (tr_stored_block s None 0 0) = ds_lookahead s.
Proof. intros s. exact (k_tr_stored_block _ _ _ keeps_lookaheadG eq_refl s None 0 0). Qed.

(** D6 G: _tr_align keeps the three sizes, so [dszG] carries over it *)
Lemma keeps_wsG : keeps ds_w_size true true.
Proof.
  constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end;
  match goal with ss : deflate_state |- _ => destruct ss; reflexivity end.
Qed.

Lemma keeps_hsG : keeps ds_hash_size true true.
Proof.
  constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end;
  match goal with ss : deflate_state |- _ => destruct ss; reflexivity end.
Qed.

Lemma keeps_lbG : keeps ds_lit_bufsize true true.
Proof.
  constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end;
  match goal with ss : deflate_state |- _ => destruct ss; reflexivity end.
Qed.

Lemma ta_dszG : forall s WS HS LB, dszG s WS HS LB -> dszG (tr_align s) WS HS LB.
Proof.
  intros s WS HS LB SZ. unfold dszG in *. destruct SZ as (A & B & C). unfold tr_align, send_code.
  rewrite (k_bi_flush _ _ _ keeps_wsG eq_refl), !(k_send_bits _ _ _ keeps_wsG eq_refl).
  rewrite (k_bi_flush _ _ _ keeps_hsG eq_refl), !(k_send_bits _ _ _ keeps_hsG eq_refl).
  rewrite (k_bi_flush _ _ _ keeps_lbG eq_refl), !(k_send_bits _ _ _ keeps_lbG eq_refl).
  split; [exact A|]. split; [exact B| exact C].
Qed.

Section BSTATE4.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HTFB : tr_flush_bits_stmtG.
Hypothesis HTAL : tr_align_stmtG.

(** rows 1-3: [Zg_defl_blocks.defl_bstate] for any flush 0..5: the block_done arm is [bd_st] then flush_pending *)
Lemma defl_bstate4G : forall (Q : machine_state -> Prop) (X1 : deflate_state) (b : block_state)
    (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y19 y28 y29 y30 y31 : word) (m : mem),
  DINVG L WS HS LB rest0 lo r me X1 m -> 0 <= cs_avail_out (ds_strm X1) < 2^31 -> 0 <= flush <= 5 ->
  (b = need_more -> cs_avail_out (ds_strm X1) = 0 -> DKLG3 L WS HS LB flush rest0 lo r F fc me Q X1) ->
  (b = need_more -> cs_avail_out (ds_strm X1) <> 0 -> DKEG3 L WS HS LB rest0 lo r F fc me Q (wz 0) X1) ->
  (b = finish_started -> cs_avail_out (ds_strm X1) = 0 -> DKLG3 L WS HS LB flush rest0 lo r F fc me Q (set_status X1 FINISH_STATE)) ->
  (b = finish_started -> cs_avail_out (ds_strm X1) <> 0 -> DKEG3 L WS HS LB rest0 lo r F fc me Q (wz 0) (set_status X1 FINISH_STATE)) ->
  (b = finish_done -> DKSG3 L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) (set_status X1 FINISH_STATE)) ->
  (b = block_done ->
     let X2 := bd_st X1 flush in
     bd_okG LB HS X1 flush /\ fp_ok X2 /\ ds_lit_bufsize X2 = LB
     /\ Box (length (cs_out_rev (ds_strm (flush_pending X2))) <= length rest0)%nat
     /\ 0 <= cs_avail_out (ds_strm (flush_pending X2)) < 2^31
     /\ (cs_avail_out (ds_strm (flush_pending X2)) = 0 -> DKEG3 L WS HS LB rest0 lo r F fc me Q (wz 0) (set_last_flush (flush_pending X2) (-1)))
     /\ (cs_avail_out (ds_strm (flush_pending X2)) <> 0 -> DKSG3 L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) (flush_pending X2))) ->
  evt usegs Q (MS (deflR3 L flush r y1 y5 y6 y7 (wz (bs_code b)) y11 y12 y13 y14 y15 y16 y17 y19 y28 y29 y30 y31)
                  F (wz (symaddr (Symbols.Ubsan.s_deflate + 0xec8)%Z)) fc None m (seg_rom usegs)).
Proof using All.
  intros until m. intros DI RAO HFL KNM0 KNM1 KFS0 KFS1 KFD KBD.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp.
  pose proof DI as (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI).
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO]. pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl). open_A GA.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold deflR3. unfold defl_frame in FR. unfold defl_WG in MU.

  assert (C900 : forall (s2 : deflate_state) (z1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z19  z28 z29 z30 z31 : word) (mm : mem),
    DINVG L WS HS LB rest0 lo r me s2 mm -> 0 <= cs_avail_out (ds_strm s2) < 2^31 ->
    (cs_avail_out (ds_strm s2) = 0 -> DKLG3 L WS HS LB flush rest0 lo r F fc me Q s2) ->
    (cs_avail_out (ds_strm s2) <> 0 -> DKEG3 L WS HS LB rest0 lo r F fc me Q (wz 0) s2) ->
    evt usegs Q (MS (deflR3 L flush r z1 z5 z6 z7 (wz (dl_S L)) z11 z12 z13 z14 z15 z16 z17 z19  z28 z29 z30 z31)
                    F (wz (symaddr (Symbols.Ubsan.s_deflate + 0xf14)%Z)) fc None mm (seg_rom usegs))).
  { intros s2 z1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z19  z28 z29 z30 z31 mm DI2 RA2 K0 K1.
    pose proof DI2 as DI0. destruct DI2 as (DR2 & _). destruct DR2 as [ZS2 _]. open_zs ZS2.
    unfold deflR3. zs. zstep. if_cases KA0; zify_cond KA0; rewrite ?unsigned_lit in KA0 by lia.
    - zs. zs. eapply (K1 ltac:(lia)). exact DI0.
    - unfold DKLG, deflR3 in K0. eapply (K0 ltac:(lia)). exact DI0. }

  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUf. pose proof (wmono_refl usegs m) as WMf.
  destruct b; cbn [bs_code].
  -
    do 4 zs. zstep. closed_br. zs. zstep. closed_br.
    eapply (C900 X1); [exact DI| exact RAO| apply KNM0; reflexivity| apply KNM1; reflexivity].
  -
    destruct (KBD eq_refl) as (BOK & FPOK & LBS & ROOMF & RAOF & KB0 & KB1). destruct BOK as (BO1 & BO2 & BO3).
    assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
    do 4 zs. zstep. closed_br. zs. zstep. closed_br. zs. zs. zstep. closed_br. zs.
    zstep. if_cases K5; zify_cond K5; rewrite ?unsigned_lit in K5 by lia.
    + (* Z_BLOCK: straight to flush_pending *)
      assert (F5 : flush = 5) by lia.
      assert (E : bd_st X1 flush = X1) by (unfold bd_st; rewrite F5; reflexivity).
      rewrite E in FPOK, LBS, ROOMF, RAOF, KB0, KB1.
      pose proof (bd_tailG L WS HS LB flush inp rest0 lo r F fc me CTX HTFB Q X1) as T. unfold deflR3 in T.
      eapply T; [exact DI| exact RAO| exact FPOK| exact LBS| exact ROOMF| exact RAOF| exact KB0| exact KB1].
    + zs. zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
      * (* the empty stored block: flush 0, 2, 3, 4 *)
        destruct (BO2 ltac:(unfold Z_PARTIAL_FLUSH; lia) ltac:(unfold Z_BLOCK; lia)) as [BI2 RP2].
        open_zs ZS. unfold dout in DOUT. pose proof (outv_length rest0 (ds_strm X1) (unbox _ ROOM)) as OL.
        clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend MUf WMf.
        zs. zs. zs. zs. zstep.
        pose proof (proj2 (stk_split usegs _ _ (bv_unsigned (r_sp r) + -64) _ STK ltac:(lia))) as STKB1. (* mmap-port 1.4: deflate()'s stack ends at sp - 56; the call takes lo .. sp - 64 *)
        call (tr_stored_block_specG L WS HS LB X1 None 0 0 lo).
        1:{ exact (proj2 (proj1 DI)). } 1:{ exact SZ. } 1:{ exact MI. } 1:{ rewrite ESP. exact (proj1 (stk_split usegs _ _ (bv_unsigned (r_sp r) + -64) _ STK ltac:(lia))). } 1:{ rewrite ESP. lia. } 1:{ rewrite ESP. unfold dlay_belowG. lia. }
        1:{ exact BI2. } 1:{ exact RP2. } 1:{ intros C; exfalso; apply C; reflexivity. } 1:{ exact I. } 1:{ lia. } 1:{ lia. }
        1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. }
        name_mem m1.
        lazymatch goal with H : stk usegs m1 lo _ |- _ => rename H into STK1 end. rewrite ESP in STK1.
        lazymatch goal with H : DSTG m1 L _ |- _ => rename H into ST1 end.
        lazymatch goal with H : dszG (tr_stored_block _ _ _ _) _ _ _ |- _ => rename H into SZ1 end.
        pose proof (sb_keep X1 None 0 0) as KK. cbv zeta in KK. destruct KK as (K1s & K1w & K1ws & K1hs & K1lbs & K1bs & K1str).
        assert (DI1 : DINVG L WS HS LB rest0 lo r me (tr_stored_block X1 None 0 0) m1).
        { split; [split|].
          - rewrite K1s. exists zp1, zp2, zp3, zresv. exact ZS.
          - exact ST1.
          - split; [exact SZ1|]. split; [unfold dout; rewrite K1s; exact DOUT|]. split; [rewrite K1s; exact ROOM|].
            split; [exact FR|]. split; [first [exact STK1 | exact (stk_merge usegs _ lo (bv_unsigned (r_sp r) + -64) (bv_unsigned (r_sp r) + -56) STK1 STKB1 ltac:(lia))]|]. split; [exact MU|]. split; [exact WM| eassumption]. }
        zs. zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
        -- (* flush 0, 2, 4 *)
          assert (E : bd_st X1 flush = tr_stored_block X1 None 0 0).
          { unfold bd_st. replace (flush =? Z_PARTIAL_FLUSH) with false by (symmetry; apply Z.eqb_neq; unfold Z_PARTIAL_FLUSH; lia).
            replace (flush =? Z_BLOCK) with false by (symmetry; apply Z.eqb_neq; unfold Z_BLOCK; lia).
            replace (flush =? Z_FULL_FLUSH) with false by (symmetry; apply Z.eqb_neq; unfold Z_FULL_FLUSH; lia). reflexivity. }
          rewrite E in FPOK, LBS, ROOMF, RAOF, KB0, KB1.
          pose proof (bd_tailG L WS HS LB flush inp rest0 lo r F fc me CTX HTFB Q (tr_stored_block X1 None 0 0)) as T. unfold deflR3 in T.
          eapply T; [exact DI1| rewrite K1s; exact RAO| exact FPOK| exact LBS| exact ROOMF| exact RAOF| exact KB0| exact KB1].
        -- (* Z_FULL_FLUSH *)
          assert (F3 : flush = 3) by lia.
          destruct (BO3 F3) as [HS3 RLA3].
          assert (E : bd_st X1 flush = bd_reset (clear_hash (tr_stored_block X1 None 0 0))) by (unfold bd_st; rewrite F3; reflexivity).
          rewrite E in FPOK, LBS, ROOMF, RAOF, KB0, KB1.
          pose proof (bd_fullG L WS HS LB flush inp rest0 lo r F fc me CTX HTFB Q (tr_stored_block X1 None 0 0)) as T. unfold deflR3 in T.
          eapply T; [exact DI1| rewrite tsb_lookG; exact RLA3| rewrite K1s; exact RAO
                    | exact FPOK| exact LBS| exact ROOMF| exact RAOF| exact KB0| exact KB1].
      * (* Z_PARTIAL_FLUSH: _tr_align *)
        assert (F1 : flush = 1) by lia.
        assert (E : bd_st X1 flush = tr_align X1) by (unfold bd_st; rewrite F1; reflexivity).
        rewrite E in FPOK, LBS, ROOMF, RAOF, KB0, KB1.
        destruct (BO1 F1) as [BI1 RP1].
        open_zs ZS. unfold dout in DOUT. pose proof (outv_length rest0 (ds_strm X1) (unbox _ ROOM)) as OL.
        clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend MUf WMf.
        zs. zstep. call (HTAL L WS HS LB X1).
        1:{ exact (proj2 (proj1 DI)). } 1:{ exact SZ. } 1:{ exact MI. } 1:{ exact BI1. } 1:{ exact RP1. } 1:{ reflexivity. }
        name_mem m1.
        pose proof (ta_strmG X1) as ES.
        assert (DI1 : DINVG L WS HS LB rest0 lo r me (tr_align X1) m1).
        { split; [split|].
          - rewrite ES. exists zp1, zp2, zp3, zresv. exact ZS.
          - exact POST.
          - split; [exact (ta_dszG X1 WS HS LB SZ)|]. split; [unfold dout; rewrite ES; exact DOUT|]. split; [rewrite ES; exact ROOM|].
            split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
        zstep.
        pose proof (bd_tailG L WS HS LB flush inp rest0 lo r F fc me CTX HTFB Q (tr_align X1)) as T. unfold deflR3 in T.
        eapply T; [exact DI1| rewrite ES; exact RAO| exact FPOK| exact LBS| exact ROOMF| exact RAOF| exact KB0| exact KB1].
  -
    do 4 zs. zstep. closed_br. zs. zs. name_mem mB.
    tr_groupsG MUf WMf.
    assert (DIB : DINVG L WS HS LB rest0 lo r me (set_status X1 FINISH_STATE) mB).
    { split; [split|].
      - exact ZS.
      - constructor; [do 5 eexists; unfold dsA_cells, FINISH_STATE; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS | exact LAY1| exact GEO].
      - split; [exact SZ|]. split; [dsred; apply (dout_munch _ m mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|].
        split; [exact ROOM|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    zs. zstep. closed_br.
    eapply (C900 (set_status X1 FINISH_STATE)); [exact DIB| exact RAO| apply KFS0; reflexivity| apply KFS1; reflexivity].
  -
    do 4 zs. zstep. closed_br. zs. zs. name_mem mB.
    tr_groupsG MUf WMf.
    assert (DIB : DINVG L WS HS LB rest0 lo r me (set_status X1 FINISH_STATE) mB).
    { split; [split|].
      - exact ZS.
      - constructor; [do 5 eexists; unfold dsA_cells, FINISH_STATE; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS | exact LAY1| exact GEO].
      - split; [exact SZ|]. split; [dsred; apply (dout_munch _ m mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|].
        split; [exact ROOM|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    zs. zstep. closed_br. zs. zs. zstep. closed_br.
    unfold DKSG3, deflR3 in KFD. eapply (KFD eq_refl). exact DIB.
Qed.
End BSTATE4.
