(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import InitMem Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_model Z_slow_kit Z_defl_model Z_defl_kit
     Z_flushpend Z_defl_arms Z_adler32 Zg_adler32_iface Zg_defl_iface Zg_defl_iface2 Z_defl_path Zg_defl_path Zg_defl_path2 Zg_defl_blocks
     Zg_defl_blocks2 Zg_defl_path3 Zg_defl_ff.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel RefDeflFast6 RefDeflSlow6 RefDeflSafeS DeflateSafe.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(* the block_done arm's tail facts at the machine level, after the arm's own state change X2 (P/Zg_defl_path3.bd_tail
   with the two exits as continuations) *)
Definition bdk (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (X2 : deflate_state) : Prop :=
  fp_ok X2 /\ ds_lit_bufsize X2 = 16384
  /\ Box (length (cs_out_rev (ds_strm (flush_pending X2))) <= length rest0)%nat
  /\ 0 <= cs_avail_out (ds_strm (flush_pending X2)) < 2^31
  /\ (cs_avail_out (ds_strm (flush_pending X2)) = 0 -> DKE L rest0 lo r F fc me Q (wz 0) (set_last_flush (flush_pending X2) (-1)))
  /\ (cs_avail_out (ds_strm (flush_pending X2)) <> 0 -> DK L flush rest0 lo r F fc me Q 0x17acc (flush_pending X2)).

Section BLOCKSG3.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctx L inp rest0 lo r me.
Hypothesis HTFB : tr_flush_bits_stmt.
Hypothesis HTSB : tr_stored_block_stmt.
Hypothesis HSTO : deflate_stored_stmt.
Hypothesis HFAST : deflate_fast_stmtg.
Hypothesis HSLOW : deflate_slow_stmtg.

(* 0x17ab4: mv a0,s1; jal flush_pending; then the avail_out test (0x17abc .. 0x17ac8) *)
Lemma defl_fptail : forall (Q : machine_state -> Prop) (X2 : deflate_state),
  0 <= cs_avail_out (ds_strm X2) < 2^31 -> bdk L flush rest0 lo r F fc me Q X2 ->
  DKA L flush rest0 lo r F fc me Q 0x17ab4 X2.
Proof.
  intros Q X2 RAO (FPOK & LBS & ROOMF & RAOF & KB0 & KB1). unfold DKA. intros until m'. intros DI. rename m' into m.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp.
  pose proof DI as (DR & DOUT & ROOM & FR & STK & MU & WM & MI).
  lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  unfold deflR. unfold defl_frame in FR. unfold defl_W in MU.
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
  zs.
  zstep. call (flush_pending_spec HTFB L X2 rest0 (zlength inp) lo).
  1:{ exact (proj1 DI). } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. lia. } 1:{ rewrite ESP. unfold dlay_below. lia. }
  1:{ exact IO. } 1:{ exact FPOK. } 1:{ rewrite LBS. reflexivity. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. }
  name_mem mD.
  lazymatch goal with H : stk psegs mD _ _ |- _ => rename H into STKF end. rewrite ESP in STKF.
  lazymatch goal with H : DREP mD L _ |- _ => rename H into DRF end.
  lazymatch goal with H : dout mD L _ _ |- _ => rename H into DOF end.
  assert (DIF : DINV L rest0 lo r me (flush_pending X2) mD).
  { split; [exact DRF|]. split; [exact DOF|]. split; [exact ROOMF|]. split; [exact FR|]. split; [exact STKF|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  pose proof DRF as [ZSF _]. open_zs ZSF.
  zs. zs. zs. zstep. if_cases KA1; zify_cond KA1; rewrite ?unsigned_lit in KA1 by lia.
  +
    rewrite KA1. eapply (defl_lf0 L flush inp rest0 lo r F fc me CTX Q (flush_pending X2)); [exact DIF| exact (KB0 KA1)].
  + unfold DK, deflR in KB1. eapply (KB1 ltac:(lia)). exact DIF.
Qed.

Lemma defl_bstate3 : forall (Q : machine_state -> Prop) (X1 : deflate_state) (b : block_state)
    (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31 : word) (m : mem),
  DINV L rest0 lo r me X1 m -> 0 <= cs_avail_out (ds_strm X1) < 2^31 -> (flush = 0 \/ flush = 4 \/ flush = 5 \/ flush = 3) ->
  (b = need_more -> cs_avail_out (ds_strm X1) = 0 -> DKL L flush rest0 lo r F fc me Q X1) ->
  (b = need_more -> cs_avail_out (ds_strm X1) <> 0 -> DKE L rest0 lo r F fc me Q (wz 0) X1) ->
  (b = finish_started -> cs_avail_out (ds_strm X1) = 0 -> DKL L flush rest0 lo r F fc me Q (set_status X1 FINISH_STATE)) ->
  (b = finish_started -> cs_avail_out (ds_strm X1) <> 0 -> DKE L rest0 lo r F fc me Q (wz 0) (set_status X1 FINISH_STATE)) ->
  (b = finish_done -> DK L flush rest0 lo r F fc me Q 0x17acc (set_status X1 FINISH_STATE)) ->
  (b = block_done ->
     (flush = 5 /\ bdk L flush rest0 lo r F fc me Q X1)
     \/ (flush = 3 /\ ff_pre X1 /\ bdk L flush rest0 lo r F fc me Q (ff_st X1))) ->
  evt psegs Q (MS (deflR L flush r y1 y5 y6 y7 (wz (bs_code b)) y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31)
                  F (wz 0x179c4) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros DI RAO HFL KNM0 KNM1 KFS0 KFS1 KFD KBD.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp.
  pose proof DI as (DR & DOUT & ROOM & FR & STK & MU & WM & MI).
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1]. open_A GA.
  lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  unfold deflR. unfold defl_frame in FR. unfold defl_W in MU.

  assert (C900 : forall (s2 : deflate_state) (z1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z18 z19 z21 z22 z28 z29 z30 z31 : word) (mm : mem),
    DINV L rest0 lo r me s2 mm -> 0 <= cs_avail_out (ds_strm s2) < 2^31 ->
    (cs_avail_out (ds_strm s2) = 0 -> DKL L flush rest0 lo r F fc me Q s2) ->
    (cs_avail_out (ds_strm s2) <> 0 -> DKE L rest0 lo r F fc me Q (wz 0) s2) ->
    evt psegs Q (MS (deflR L flush r z1 z5 z6 z7 (wz (dl_S L)) z11 z12 z13 z14 z15 z16 z17 z18 z19 z21 z22 z28 z29 z30 z31)
                    F (wz 0x17a10) fc None mm (seg_rom psegs))).
  { intros s2 z1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z18 z19 z21 z22 z28 z29 z30 z31 mm DI2 RA2 K0 K1.
    pose proof DI2 as DI0. destruct DI2 as (DR2 & _). destruct DR2 as [ZS2 _]. open_zs ZS2.
    unfold deflR. zs. zstep. if_cases KA0; zify_cond KA0; rewrite ?unsigned_lit in KA0 by lia.
    - zs. zs. eapply (K1 ltac:(lia)). exact DI0.
    - unfold DKL, deflR in K0. eapply (K0 ltac:(lia)). exact DI0. }

  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUf. pose proof (wmono_refl psegs m) as WMf.
  destruct b; cbn [bs_code].
  -
    do 4 zs. zstep. closed_br. zs. zstep. closed_br.
    eapply (C900 X1); [exact DI| exact RAO| apply KNM0; reflexivity| apply KNM1; reflexivity].
  -
    do 4 zs. zstep. closed_br. zs. zstep. closed_br. zs. zs. zstep. closed_br. zs.
    zstep. if_cases K5; zify_cond K5; rewrite ?unsigned_lit in K5 by lia.
    + (* flush = 5: 0x17ab4, the Z_BLOCK arm *)
      destruct (KBD eq_refl) as [(F5 & BT)|(F3 & _)]; [| exfalso; lia].
      pose proof (defl_fptail Q X1 RAO BT) as KA. unfold DKA, deflR in KA. eapply KA. exact DI.
    + (* flush <> 5: li a0,1; bne s6,a0,0x17a50; the Z_FULL_FLUSH arm *)
      destruct (KBD eq_refl) as [(F5 & _)|(F3 & FPRE & BT)]; [exfalso; lia|].
      zs. zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia; [| exfalso; lia].
      assert (RAOff : 0 <= cs_avail_out (ds_strm (ff_st X1)) < 2^31) by (rewrite ff_st_strm; exact RAO).
      pose proof (defl_ffg L flush inp rest0 lo r F fc me CTX HTSB Q X1 F3 FPRE (defl_fptail Q (ff_st X1) RAOff BT)) as KA.
      unfold DKA, deflR in KA. eapply KA. exact DI.
  -
    do 4 zs. zstep. closed_br. zs. zs. name_mem mB.
    tr_groups MUf WMf.
    assert (DIB : DINV L rest0 lo r me (set_status X1 FINISH_STATE) mB).
    { split; [split|].
      - exact ZS.
      - constructor; [do 5 eexists; unfold dsA_cells, FINISH_STATE; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY1].
      - split; [dsred; apply (dout_munch _ m mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|].
        split; [exact ROOM|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    zs. zstep. closed_br.
    eapply (C900 (set_status X1 FINISH_STATE)); [exact DIB| exact RAO| apply KFS0; reflexivity| apply KFS1; reflexivity].
  -
    do 4 zs. zstep. closed_br. zs. zs. name_mem mB.
    tr_groups MUf WMf.
    assert (DIB : DINV L rest0 lo r me (set_status X1 FINISH_STATE) mB).
    { split; [split|].
      - exact ZS.
      - constructor; [do 5 eexists; unfold dsA_cells, FINISH_STATE; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY1].
      - split; [dsred; apply (dout_munch _ m mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|].
        split; [exact ROOM|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    zs. zstep. closed_br. zs. zs. zstep. closed_br.
    unfold DK, deflR in KFD. eapply (KFD eq_refl). exact DIB.
Qed.

Lemma defl_blk98g3 : forall (Q : machine_state -> Prop) (X : deflate_state),
  (flush = 0 \/ flush = 4 \/ flush = 5 \/ flush = 3) -> cs_avail_in (ds_strm X) = 0 -> 0 <= ds_lookahead X < 2^31 -> 0 <= ds_status X < 1000 ->
  (negb (ds_lookahead X =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (ds_status X =? FINISH_STATE)) = true -> DK L flush rest0 lo r F fc me Q 0x17954 X) ->
  (negb (ds_lookahead X =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (ds_status X =? FINISH_STATE)) = false -> flush = 0 -> DKE L rest0 lo r F fc me Q (wz 0) X) ->
  (negb (ds_lookahead X =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (ds_status X =? FINISH_STATE)) = false -> flush <> 0 -> DK L flush rest0 lo r F fc me Q 0x17acc X) ->
  DK L flush rest0 lo r F fc me Q 0x1794c X.
Proof.
  intros Q X HFL AI0 RLA RST KRUN KOK KFIN. unfold DK. intros until m'. intros DI.
  pose proof DI as DI0. destruct DI as (DR & _). destruct DR as [_ ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]. open_A GA.
  unfold deflR. unfold Z_NO_FLUSH, FINISH_STATE in *.
  zs. zstep. if_cases KLA; zify_cond KLA; rewrite ?unsigned_lit in KLA by lia.
  -
    replace (ds_lookahead X =? 0) with true in * by (symmetry; apply Z.eqb_eq; lia). cbn [negb orb] in *.
    zstep. if_cases KF0; zify_cond KF0; rewrite ?unsigned_lit in KF0 by lia.
    + assert (F0 : flush = 0) by lia. replace (flush =? 0) with true in * by (symmetry; apply Z.eqb_eq; lia). cbn [negb andb] in *.
      zs. zs. eapply (KOK eq_refl F0). exact DI0.
    + assert (F4 : flush <> 0) by lia. replace (flush =? 0) with false in * by (symmetry; apply Z.eqb_neq; lia). cbn [negb andb] in *.
      zs. zs. zstep. if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia.
      * replace (ds_status X =? 666) with false in * by (symmetry; apply Z.eqb_neq; lia). cbn [negb] in *.
        unfold DK, deflR in KRUN. eapply (KRUN eq_refl). exact DI0.
      * replace (ds_status X =? 666) with true in * by (symmetry; apply Z.eqb_eq; lia). cbn [negb] in *.
        zs. unfold DK, deflR in KFIN. eapply (KFIN eq_refl F4). exact DI0.
  - replace (ds_lookahead X =? 0) with false in * by (symmetry; apply Z.eqb_neq; lia). cbn [negb orb] in *.
    unfold DK, deflR in KRUN. eapply (KRUN eq_refl). exact DI0.
Qed.

Lemma defl_rung3 : forall (Q : machine_state -> Prop) (X : deflate_state),
  (flush = 0 \/ flush = 4 \/ flush = 5 \/ flush = 3) -> 0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 1 ->
  din_tie inp X -> ds_w_size X = 32768 -> ds_hash_size X = 32768 -> ds_lit_bufsize X = 16384 -> ds_wrap X <> 2 -> ds_wrap X <> 0 -> - 2 <= ds_wrap X <= 2 ->
  cs_avail_in (ds_strm X) < 2^31 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (ds_level X = 0 -> st_entry X /\ ds_pending_buf_size X = 65536) ->
  (1 <= ds_level X <= 3 -> fast_safe X flush) ->
  (4 <= ds_level X -> slow_safe X flush) ->
  Box (length (cs_out_rev (ds_strm (fst (dblk2 X flush)))) <= length rest0)%nat ->
  0 <= cs_avail_out (ds_strm (fst (dblk2 X flush))) < 2^31 ->
  (snd (dblk2 X flush) = need_more -> cs_avail_out (ds_strm (fst (dblk2 X flush))) = 0 -> DKL L flush rest0 lo r F fc me Q (fst (dblk2 X flush))) ->
  (snd (dblk2 X flush) = need_more -> cs_avail_out (ds_strm (fst (dblk2 X flush))) <> 0 -> DKE L rest0 lo r F fc me Q (wz 0) (fst (dblk2 X flush))) ->
  (snd (dblk2 X flush) = finish_started -> cs_avail_out (ds_strm (fst (dblk2 X flush))) = 0 -> DKL L flush rest0 lo r F fc me Q (set_status (fst (dblk2 X flush)) FINISH_STATE)) ->
  (snd (dblk2 X flush) = finish_started -> cs_avail_out (ds_strm (fst (dblk2 X flush))) <> 0 -> DKE L rest0 lo r F fc me Q (wz 0) (set_status (fst (dblk2 X flush)) FINISH_STATE)) ->
  (snd (dblk2 X flush) = finish_done -> DK L flush rest0 lo r F fc me Q 0x17acc (set_status (fst (dblk2 X flush)) FINISH_STATE)) ->
  (snd (dblk2 X flush) = block_done ->
     (flush = 5 /\ bdk L flush rest0 lo r F fc me Q (fst (dblk2 X flush)))
     \/ (flush = 3 /\ ff_pre (fst (dblk2 X flush)) /\ bdk L flush rest0 lo r F fc me Q (ff_st (fst (dblk2 X flush))))) ->
  DK L flush rest0 lo r F fc me Q 0x17954 X.
Proof.
  intros Q X HFL LV SG TIE WS HS LBS WR W0 WRG RAI RAO SE SAFEF SAFES ROOMF RAO2 KNM0 KNM1 KFS0 KFS1 KFD KBD.
  unfold DK. intros until m'. intros DI. pose proof DI as (DR & DOUT & ROOM & FR & STK & MU & WM & MI). rename m' into m.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp.
  assert (RL : relro_clean m) by (apply (defl_relro L inp rest0 lo r me CTX); exact MU).
  assert (DINm : din m L inp) by (apply (defl_din L inp rest0 lo r me CTX); exact MU).
  pose proof DR as DR0. destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA. lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  unfold deflR. unfold defl_frame in FR. unfold defl_W in MU.
  assert (RLV : - 2^31 <= ds_level X < 2^31) by lia. assert (RSG : - 2^31 <= ds_strategy X < 2^31) by lia.
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
  assert (F05 : 0 <= flush <= 5) by lia.

  assert (AFTER : forall (mA : mem) (y1' y5' y6' y7' y11' y12' y13' y14' y15' y16' y17' y28' y29' y30' y31' : word),
    DINV L rest0 lo r me (fst (dblk2 X flush)) mA ->
    evt psegs Q (MS (deflR L flush r y1' y5' y6' y7' (wz (bs_code (snd (dblk2 X flush)))) y11' y12' y13' y14' y15' y16' y17' y18 y19 y21 y22 y28' y29' y30' y31')
                    F (wz 0x179c4) fc None mA (seg_rom psegs))).
  { intros. eapply defl_bstate3; eassumption. }
  zs. zstep. if_cases KL; zify_cond KL; rewrite ?signed_wz in KL by lia.
  -
    destruct (SE ltac:(lia)) as [SEN PBS].
    rewrite (dblk2_stored X flush ltac:(lia)) in *.
    clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
    zs. zstep. call (HSTO L X flush inp rest0 lo).
    1:{ exact DR0. } 1:{ exact DINm. } 1:{ exact TIE. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ rewrite ESP. exact STK. }
    1:{ rewrite ESP. unfold Z_STORED_STACK. lia. } 1:{ rewrite ESP. Z.div_mod_to_equations. lia. } 1:{ rewrite ESP. unfold dlay_below. lia. }
    1:{ exact IO. } 1:{ exact SEN. } 1:{ exact F05. } 1:{ exact WS. } 1:{ exact LBS. } 1:{ exact PBS. } 1:{ exact WR. }
    1:{ exact RAI. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. } 1:{ reflexivity. }
    name_mem mA.
    lazymatch goal with H : stk psegs mA _ _ |- _ => rename H into STKA end. rewrite ESP in STKA.
    lazymatch goal with H : DREP mA L _ |- _ => rename H into DRA end.
    lazymatch goal with H : dout mA L _ _ |- _ => rename H into DOA end.
    zstep. apply AFTER.
    split; [exact DRA|]. split; [exact DOA|]. split; [exact ROOMF|]. split; [exact FR|]. split; [exact STKA|]. split; [exact MU|]. split; [exact WM| eassumption].
  -
    zs. zs. zstep. if_cases KS3; zify_cond KS3; rewrite ?signed_wz in KS3 by lia; [exfalso; lia|].
    zs. zstep. if_cases KS2; zify_cond KS2; rewrite ?signed_wz in KS2 by lia; [| exfalso; lia].
    zs. zs. zs. zs.
    rewrite (Z.shiftl_mul_pow2 (ds_level X) 4) by lia. change (2^4) with 16.
    destruct (Z_lt_le_dec (ds_level X) 4) as [LF|LS].
    +
      specialize (SAFEF ltac:(lia)).
      rewrite (dblk2_fast X flush ltac:(lia)) in *.
      pose proof (cfg_cell_fast m (ds_level X) RL ltac:(lia)) as CFG. unfold Z_CFG_TABLE, Z_DEFLATE_FAST in CFG.
      replace (168432 + 16 * ds_level X + 8) with (168432 + ds_level X * 16 + 8) in CFG by lia.
      zs. zs.
      clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend CFG.
      zstep. call (HFAST L X flush inp rest0 lo).
      1:{ exact DR0. } 1:{ exact DINm. } 1:{ exact TIE. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. }
      1:{ rewrite ESP. unfold Z_FAST_STACK. lia. } 1:{ rewrite ESP. Z.div_mod_to_equations. lia. } 1:{ rewrite ESP. unfold dlay_below. lia. }
      1:{ exact IO. } 1:{ exact SAFEF. } 1:{ exact F05. } 1:{ exact WS. } 1:{ exact HS. } 1:{ exact LBS. } 1:{ exact WR. } 1:{ exact W0. } 1:{ exact WRG. }
      1:{ exact RAI. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. } 1:{ reflexivity. }
      name_mem mA.
      lazymatch goal with H : stk psegs mA _ _ |- _ => rename H into STKA end. rewrite ESP in STKA.
      lazymatch goal with H : DREP mA L _ |- _ => rename H into DRA end.
      lazymatch goal with H : dout mA L _ _ |- _ => rename H into DOA end.
      apply AFTER.
      split; [exact DRA|]. split; [exact DOA|]. split; [exact ROOMF|]. split; [exact FR|]. split; [exact STKA|]. split; [exact MU|]. split; [exact WM| eassumption].
    +
      specialize (SAFES ltac:(lia)).
      rewrite (dblk2_slow X flush ltac:(lia)) in *.
      pose proof (cfg_cell m (ds_level X) RL ltac:(lia)) as CFG. unfold Z_CFG_TABLE, Z_DEFLATE_SLOW in CFG.
      replace (168432 + 16 * ds_level X + 8) with (168432 + ds_level X * 16 + 8) in CFG by lia.
      zs. zs.
      clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend CFG.
      zstep. call (HSLOW L X flush inp rest0 lo).
      1:{ exact DR0. } 1:{ exact DINm. } 1:{ exact TIE. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. }
      1:{ rewrite ESP. unfold Z_SLOW_STACK. lia. } 1:{ rewrite ESP. Z.div_mod_to_equations. lia. } 1:{ rewrite ESP. unfold dlay_below. lia. }
      1:{ exact IO. } 1:{ exact SAFES. } 1:{ exact F05. } 1:{ exact WS. } 1:{ exact HS. } 1:{ exact LBS. } 1:{ exact WR. } 1:{ exact W0. } 1:{ exact WRG. }
      1:{ exact RAI. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. } 1:{ reflexivity. }
      name_mem mA.
      lazymatch goal with H : stk psegs mA _ _ |- _ => rename H into STKA end. rewrite ESP in STKA.
      lazymatch goal with H : DREP mA L _ |- _ => rename H into DRA end.
      lazymatch goal with H : dout mA L _ _ |- _ => rename H into DOA end.
      apply AFTER.
      split; [exact DRA|]. split; [exact DOA|]. split; [exact ROOMF|]. split; [exact FR|]. split; [exact STKA|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.
End BLOCKSG3.
