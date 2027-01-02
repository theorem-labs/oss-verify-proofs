
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
(* reloc_lits: moved to the unpatched link (take-Pgziou14) *)
(** * GzUW.UW_Rl_fbA — deflate_rle's in-loop FLUSH_BLOCK(s, 0) on gzio_fuzzer's patched UBSan link
    (0x21bec .. 0x21c68, then the avail_out test 0x21c68 .. 0x21c80) (U-B2 row 15,               , 2026-10-22)

    The U twin of the plain lineage's GzDA.Rl_fbA.  The macro compiles here as it does in U's deflate_slow (whose
    site, submission 4's text U/Z_slow_fbA, this walk follows step for step): the window from block_start (masked
    with s2), UBSan's pointer and signed-difference checks ([sub_guard], [gF] / [gT], [gX]), _tr_flush_block (at
    sp - 128), block_start = strstart, then flush_pending as a CALL (the plain code inlines it;
    [U.Z_flushpend.flush_pending_spec]).  [rleU_fbA] ends after that call (0x21c68); [rleU_aout] is the avail_out
    test after it: s->strm's null and alignment checks, then avail_out != 0 back to the head, avail_out == 0 to the
    epilogue with a0 = 0 (need_more).  UBSan's signed-difference check needs block_start >= -2^62 ([BS]). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import InitMem Z_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_model
  Z_slow_kit Z_flushpend Z_ukit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk DeflateOverlay SendModel
  FillWinModel RefFlushBlk13 RefDeflFast1 RefDeflFastM RefDeflFast6 ZCorollaries DeflateSafe RefDeflSafeLF RefDeflSafeFB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UW_Rl_defs UW_Rl_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** FLUSH_BLOCK_ONLY is flush_pending after the block and block_start's update *)
Lemma fbo_fpR : forall X last, flush_block_only X last = flush_pending (fbo2 X last).
Proof. intros X last. unfold flush_block_only, fbo2, fbo1, fb_buf, fb_len. reflexivity. Qed.

Lemma fbo2_factsR : forall X last, flush_ok X last -> ds_lit_bufsize X = 16384 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  fp_ok (fbo2 X last) /\ ds_lit_bufsize (fbo2 X last) * 4 = 65536 /\ 0 <= cs_avail_out (ds_strm (fbo2 X last)) < 2^31
  /\ ds_strm (fbo2 X last) = ds_strm (fbo1 X last) /\ ds_strstart (fbo1 X last) = ds_strstart X
  /\ cs_out_rev (ds_strm (fbo1 X last)) = cs_out_rev (ds_strm X).
Proof.
  intros X last FOK LBS RAO.
  destruct (flush_ok_fbo X last FOK LBS) as (_ & _ & _ & _ & _ & _ & _ & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  destruct (tfb_keep X last) as (E1 & _ & EO & EAO).
  pose proof (PF_fields _ _ (PF_tfb X (fb_buf X) (fb_len X) last)) as (_ & _ & (_ & Elb & _) & _).
  assert (ELB2 : ds_lit_bufsize (fbo2 X last) = 16384) by (unfold fbo2, fbo1; dsred; rewrite Elb; exact LBS).
  assert (ES2 : ds_strm (fbo2 X last) = ds_strm (fbo1 X last)) by (unfold fbo2; dsred; reflexivity).
  split; [|split; [lia| split; [rewrite ES2, EAO; exact RAO| split; [exact ES2| split; [exact E1| exact EO]]]]].
  unfold fp_ok. rewrite ELB2. change (16384 * 4) with 65536. cbv zeta. fold (fbo3 X last).
  split; [exact BI9|]. split; [exact RP10|]. split; [exact PB10|]. split; [exact RPO10|]. split; [exact RPOL| exact RTO].
Qed.

Section RFBA.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte)
  (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.
Hypothesis HTFBLK : tr_flush_block_stmtE.
Hypothesis HTFB : tr_flush_bits_stmt.

Lemma rleU_fbA : forall (Q : machine_state -> Prop) (X : deflate_state),
  flush_ok X 0 -> fb_entry X 0 -> ds_lit_bufsize X = 16384 -> ds_w_size X = 32768 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_block_only X 0))) <= length rest0)%nat ->
  - 2 ^ 62 <= ds_block_start X ->
  RKU L flush rest0 lo r fj F fc me Q UR_FPA_RA (flush_block_only X 0) ->
  RKAU L flush rest0 lo r fj F fc me Q X.
Proof using HTFB HTFBLK CTX inp.
  intros Q X FOK FE LBS WSX RAO ROOM BS HK. unfold RKAU. intros until m'. intros (DR & DOUT & _ & FR & STK & MU & WM & MI).
  rename m' into m.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp.
  assert (OL0 : (length (cs_out_rev (ds_strm X)) <= length rest0)%nat) by (pose proof (fbo_out_mono X 0); lia).
  pose proof (outv_length rest0 (ds_strm X) OL0) as OL. clear OL0.
  apply box in ROOM.
  destruct (fbo_buf_ok X 0 FOK WSX) as (BOK & ELEN & EBP & EBN).
  destruct (flush_ok_fbo X 0 FOK LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & _).
  destruct (fbo2_factsR X 0 FOK LBS RAO) as (FP2 & LB2 & RAO2 & ES2 & E1 & EO).
  rewrite WSX in Rss, Rla.
  pose proof DR as DR0. destruct DR as [ZS ST]. open_DST ST. open_A GA. lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  unfold rleRU. unfold rleU_frame in FR. unfold slow_W in MU. unfold UR_FBA.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  assert (RBS : - 2^63 <= ds_block_start X < 2^63) by lia.
  (* the block's window pointer and length, with UBSan's checks: on to 0x21c4c *)
  zs. zstep.
  eapply (evt_cut usegs (fun ms' => exists v10 v13 v14, ms' = MS (rleRU L flush r y1 y5 y6 y7 v10
             (wz (match fb_buf X with Some off => dl_Aw L + off | None => 0 end)) (wz (fb_len X))
             v13 v14 y15 y16 y17 y28 y29 y30 y31) F (wz (symaddr (Symbols.Ubsan.s_deflate_rle + 0x458)%Z)) fc None m (seg_rom usegs))).
  { if_cases KB; zify_cond KB.
    - assert (NEG : ds_block_start X < 0) by (change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia).
      zstep. zstep. zstep. rewrite ?Z.mod_small by lia. zstep. zstep. zstep.
      rewrite (sub_guard (ds_strstart X) (ds_block_start X)) by lia. gF.
      apply evt_done. do 3 eexists. unfold rleRU. rewrite (EBN NEG).
      replace (wz (ds_strstart X - ds_block_start X mod 18446744073709551616)) with (wz (fb_len X))
        by (apply Z_to_bv_eqm; rewrite ELEN; Z.div_mod_to_equations; lia).
      reflexivity.
    - assert (POS : 0 <= ds_block_start X) by (change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia).
      zs. zs. zstep. rewrite ?Z.mod_small by lia.
      replace (Z.land (ds_block_start X) 4294967295) with (ds_block_start X)
        by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
      uwalk (symaddr (Symbols.Ubsan.s_deflate_rle + 0x420)%Z) UR_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_rle + 0x420)%Z).
      zstep. zstep. rewrite ?Z.mod_small by lia. zstep. zstep. zstep.
      first [rewrite (sub_guard_pos (ds_strstart X) (ds_block_start X)) by lia | rewrite (sub_guard (ds_strstart X) (ds_block_start X)) by lia]. gT.
      apply evt_done. do 3 eexists. unfold rleRU. rewrite (EBP POS).
      replace (wz (ds_strstart X - ds_block_start X)) with (wz (fb_len X)) by (f_equal; rewrite ELEN; reflexivity).
      reflexivity. }
  intros ms' (v10 & v13 & v14 & ->). unfold rleRU.
  assert (RL : relro_clean m) by (apply (slow_relro L inp rest0 lo r me CTX); exact MU).
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -128)) = bv_unsigned (r_sp r) + -128) by (apply unsigned_lit; lia).
  clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
  unfold dout in DOUT.
  zstep. zstep. zstep.
  call (HTFBLK L X (fb_buf X) (fb_len X) 0 lo).
  1:{ exact DR0. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. } 1:{ unfold Z_TRFB_STACK in *. rewrite ESP. lia. }
  1:{ rewrite ESP. clear - SP16 RSP LOsp. Z.div_mod_to_equations. lia. }
  1:{ rewrite ESP. eapply dlay_below_mono; [exact (sc_bel _ _ _ _ _ _ CTX)| lia]. }
  1:{ exact BI. } 1:{ exact FBS. } 1:{ exact FE. } 1:{ exact BOK. } 1:{ unfold fb_len. apply wrap64_range. } 1:{ lia. }
  1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. }
  name_mem mA. rewrite ESP in PC.
  change (tr_flush_block X (fb_buf X) (fb_len X) 0) with (fbo1 X 0) in POST.
  remember (fbo1 X 0) as X1 eqn:EX1.
  assert (DOUT1 : u8arr usegs mA (dl_NO L) (outv rest0 (ds_strm X1))) by (unfold outv; rewrite EO; exact DOUT).
  assert (OL1 : length (outv rest0 (ds_strm X1)) = length rest0) by (unfold outv; rewrite EO; exact OL).
  clear DOUT OL.
  destruct POST as [ZS ST]. open_zs ZS.
  destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS1 LAY1]. open_A GA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  zs. rewrite ?Z.mod_small by lia. zs. zs. name_mem mB.
  tr_groups MUf WMf.
  remember (set_block_start X1 (ds_strstart X1)) as X2 eqn:EX2.
  assert (EF2 : fbo2 X 0 = X2) by (rewrite EX2, EX1; reflexivity). rewrite EF2 in FP2, LB2, RAO2, ES2.
  assert (DR2 : DREP mB L X2).
  { split.
    - rewrite ES2. do 4 eexists. exact ZS.
    - rewrite EX2. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS1 | exact LAY1]. }
  assert (DOUT2 : dout mB L rest0 (ds_strm X2)) by (unfold dout; rewrite ES2; exact DOUT1).
  assert (RM2 : (length (cs_out_rev (ds_strm (flush_pending X2))) <= length rest0)%nat) by (rewrite <- EF2, <- fbo_fpR; exact (unbox _ ROOM)).
  clear MUf WMf GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend ZS DOUT1.
  zstep.
  call (flush_pending_spec HTFB L X2 rest0 (zlength inp) lo).
  1:{ exact DR2. } 1:{ exact DOUT2. } 1:{ exact MI0. } 1:{ rewrite ESP. exact PC. } 1:{ rewrite ESP. lia. }
  1:{ rewrite ESP. eapply dlay_below_mono; [exact (sc_bel _ _ _ _ _ _ CTX)| lia]. } 1:{ exact IO. }
  1:{ exact FP2. } 1:{ exact LB2. } 1:{ exact RAO2. } 1:{ exact RM2. } 1:{ reflexivity. }
  name_mem mC.
  lazymatch goal with H : stk usegs mC lo _ |- _ => rewrite ?ESP in H; rename H into STKF end.
  lazymatch goal with H : DREP mC L _ |- _ => rewrite <- EF2, <- fbo_fpR in H; rename H into DRF end.
  lazymatch goal with H : dout mC L rest0 _ |- _ => rewrite <- EF2, <- fbo_fpR in H; rename H into DOUTF end.
  lazymatch goal with H : mem_inv usegs mC |- _ => rename H into MIF end.
  unfold RKU, rleRU, UR_FPA_RA in HK. eapply HK.
  split; [exact DRF|]. split; [exact DOUTF|]. split; [exact ROOM|]. split; [exact FR|]. split; [exact STKF|]. split; [exact MU|]. split; [exact WM| exact MIF].
Qed.

(** the avail_out test after flush_pending (0x21c68 .. 0x21c80) *)
Lemma rleU_aout : forall (Q : machine_state -> Prop) (Y : deflate_state),
  0 <= cs_avail_out (ds_strm Y) < 2^31 ->
  (cs_avail_out (ds_strm Y) <> 0 -> RKU L flush rest0 lo r fj F fc me Q UR_HEAD Y) ->
  (cs_avail_out (ds_strm Y) = 0 -> RKretU L rest0 lo r fj F fc me Q 0 Y) ->
  RKU L flush rest0 lo r fj F fc me Q UR_FPA_RA Y.
Proof using CTX inp.
  intros Q Y RAO K1 K0. unfold RKU. intros until m'. intros SI. pose proof SI as (DR & DOUT & ROOM & FR & STK & MU & WM & MI).
  rename m' into m.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN].
  pose proof DR as DR0. destruct DR as [ZS ST]. open_zs ZS. open_DST ST. open_A GA. lay_open LAY.
  pose proof (lo_S _ (sc_lay _ _ _ _ _ _ CTX)) as LS.
  unfold rleRU, UR_FPA_RA.
  uwalk (symaddr (Symbols.Ubsan.s_deflate_rle + 0x484)%Z) UR_TRAP. at_pc (symaddr (Symbols.Ubsan.s_deflate_rle + 0x484)%Z). zs. zstep.
  if_cases KA; zify_cond KA; rewrite ?unsigned_lit in KA by lia.
  - unfold RKU, rleRU, UR_HEAD in K1. eapply (K1 ltac:(lia)). exact SI.
  - zs. unfold RKretU, UR_EPI in K0.
    replace (wz (cs_avail_out (ds_strm Y))) with (wz 0) by (f_equal; lia).
    eapply (K0 ltac:(lia)). exact SI.
Qed.
End RFBA.
