(** * GzUW.UW_Hf_fill — deflate_huff's lookahead test and fill_window call on gzio_fuzzer's patched UBSan link
    (0x214dc .. 0x214f0; U-B2 row 15, port-design, 2026-10-22)

    The U twin of the plain lineage's GzDA.Hf_fill: lookahead != 0 goes on to the literal at 0x214f4; lookahead == 0
    calls fill_window (at sp - 64), then lookahead == 0 goes to the tail at 0x21684 and anything else to the literal.
    The model is [DA_Model.hu_fill].  fill_window is the section hypothesis [HFW] in its any-wrap form
    ([GzUW.UW_defl_iface.fill_window_stmtgW]: gzio's stream is wrap 2), which adds the block-start bound to the
    plain call's premises. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.Contracts.Stream Require ReturnFrame.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import InitMem Z_kit Z_dkit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_kit
  Zg_defl_iface Z_ukit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel
  RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSafeW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import DA_Model.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UW_defl_iface UW_Hf_defs UW_Hf_kit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section HFILL.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte)
  (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.
Hypothesis HFW : fill_window_stmtgW.

Lemma huffU_fill : forall (Q : machine_state -> Prop) (X : deflate_state),
  huff_trip_ok 32768 32768 X flush -> 0 <= flush <= 5 ->
  cs_avail_in (ds_strm X) < 2^31 -> din_tie inp X -> - 2 ^ 62 <= ds_block_start X < 2 ^ 62 ->
  (forall X1 o, hu_fill X flush = (X1, Some o) -> HKU L flush rest0 lo r fj F fc me Q UH_TAIL X1) ->
  (forall X1, hu_fill X flush = (X1, None) -> HKU L flush rest0 lo r fj F fc me Q UH_LIT X1) ->
  HKU L flush rest0 lo r fj F fc me Q UH_HEAD X.
Proof using HFW CTX.
  intros Q X (RLA & FWOK & RLA1 & _) HFL AIN TIE BSB KTAIL KLIT.
  unfold HKU. intros until m'. intros (DR & DOUT & ROOM & FR & STK & MU & WM & MI). rename m' into m.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. apply box in SP16.
  pose proof DR as DR0. destruct DR as [ZS ST]. open_DST ST. open_A GA. lay_open LAY. below_open BEL. pose proof IO as I0.
  io_open I0.
  unfold hufRU, UH_HEAD. unfold huffU_frame in FR. unfold slow_W in MU.
  unfold HKU, hufRU, UH_TAIL, UH_LIT in KTAIL, KLIT.
  zs. zstep.
  if_cases KLA; zify_cond KLA; rewrite ?unsigned_lit in KLA by lia.
  -
    assert (EF : hu_fill X flush = (X, None)).
    { unfold hu_fill. replace (ds_lookahead X =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
    eapply (KLIT X EF).
    split; [exact DR0|]. split; [exact DOUT|]. split; [exact ROOM|]. split; [exact FR|]. split; [exact STK|].
    split; [exact MU|]. split; [exact WM| exact MI].
  -
    assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
    pose proof (fill_window_keep X) as KEEP. unfold fw_keep in KEEP.
    assert (EO : cs_out_rev (ds_strm (fill_window X)) = cs_out_rev (ds_strm X)) by (decompose [and] KEEP; assumption).
    clear KEEP.
    pose proof (unbox _ ROOM) as OL0.
    unfold dout in DOUT. pose proof (outv_length rest0 (ds_strm X) OL0) as OL.
    clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
    zs. zs.
    call (HFW L X inp (Z.of_nat (length rest0)) lo).
    1:{ exact DR0. } 1:{ apply (slow_din L inp rest0 lo r me CTX). unfold slow_W. exact MU. } 1:{ exact TIE. }
    1:{ exact MI. } 1:{ rewrite ESP. exact STK. }
    1:{ rewrite ESP. unfold Z_FILLWIN_STACKG, Z_FILLWIN_STACK. lia. }
    1:{ rewrite ESP. pose proof (unbox _ SP16). Z.div_mod_to_equations. lia. }
    1:{ rewrite ESP. below_close. } 1:{ exact IO. } 1:{ apply FWOK. lia. } 1:{ exact AIN. } 1:{ exact BSB. } 1:{ reflexivity. }
    name_mem mA. rewrite ESP in PC.
    lazymatch goal with H : ReturnFrame.window _ (Some _) (fill_window X) |- _ => destruct H as [DR1 ?] end.
    assert (SI1 : HINVU L rest0 lo r fj me (fill_window X) mA).
    { split; [exact DR1|]. split; [unfold dout, outv; rewrite EO; exact DOUT|]. split; [rewrite EO; exact ROOM|].
      split; [exact FR|]. split; [exact PC|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    remember (fill_window X) as X1 eqn:EX1.
    assert (EFm : hu_fill X flush = (X1, if ds_lookahead X1 =? 0 then (if flush =? Z_NO_FLUSH then Some (LRet need_more)
                                        else Some LBreak) else None)).
    { unfold hu_fill. replace (ds_lookahead X =? 0) with true by (symmetry; apply Z.eqb_eq; lia). cbv zeta.
      rewrite <- EX1. destruct (ds_lookahead X1 =? 0); [destruct (flush =? Z_NO_FLUSH)|]; reflexivity. }
    rewrite EFm in RLA1. cbn [fst] in RLA1.
    destruct DR1 as [ZS ST]. open_DST ST. open_A GA.
    clear DR0 DOUT OL OL0 EO.
    zs. zstep.
    if_cases KZ; zify_cond KZ; rewrite ?unsigned_lit in KZ by lia.
    +
      replace (ds_lookahead X1 =? 0) with true in EFm by (symmetry; apply Z.eqb_eq; lia).
      destruct (flush =? Z_NO_FLUSH); eapply (KTAIL X1 _ EFm); exact SI1.
    + replace (ds_lookahead X1 =? 0) with false in EFm by (symmetry; apply Z.eqb_neq; lia).
      eapply (KLIT X1 EFm). exact SI1.
Qed.
End HFILL.
