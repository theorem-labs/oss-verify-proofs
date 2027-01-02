(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Hf_fillG — deflate_huff's lookahead test and fill_window call at every deflateInit2 geometry and wrap,
      on the UBSan round-trip image (                  , roots follow-on DRAFT; the U twin of plain               ).

    UBSan code         ..        : [lw a0,180(s0)] (lookahead); non-zero goes to the literal at        ; zero calls
    fill_window (        [mv a0,s0];         [           ], at sp - 64), then lookahead == 0 goes to the tail at
            and anything else to the literal.  The model is plain's [GzDA.DA_Model.hu_fill] (pure).  The callee is
    [fill_window_stmtgG] (W5H/U/Z_defl_ifaceGw, every wrap).  The statement is plain's [huff_fillG] over the U kit,
    plus ONE premise plain has not: [- 2^62 <= ds_block_start X < 2^62], which the UBSan fill_window's contract asks
    (U Zg_fast_fillG carries the same).  NEW. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Stream.ReturnFrame.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Z_defl_ifaceGw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Hf_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Hf_kit2G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section HFILL.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs)
  (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HFW : fill_window_stmtgG.

Lemma huff_fillG : forall (Q : machine_state -> Prop) (X : deflate_state),
  huff_trip_ok WS HS X flush -> 0 <= flush <= 5 ->
  cs_avail_in (ds_strm X) < 2^31 -> din_tie inp X ->
  (* U only: the UBSan fill_window's contract asks block_start's range (as U Zg_fast_fillG's statement) *)
  - 2 ^ 62 <= ds_block_start X < 2 ^ 62 ->
  (forall X1 o, hu_fill X flush = (X1, Some o) -> HKG L WS HS LB flush rest0 lo r fj F fc me Q Z_HUFF_TAIL X1) ->
  (forall X1, hu_fill X flush = (X1, None) -> HKG L WS HS LB flush rest0 lo r fj F fc me Q Z_HUFF_LIT X1) ->
  HKG L WS HS LB flush rest0 lo r fj F fc me Q Z_HUFF_HEAD X.
Proof using All.
  intros Q X (RLA & FWOK & RLA1 & _) HFL AIN TIE BSR KTAIL KLIT.
  unfold HKG. intros until m'. intros (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI). rename m' into m.
  pose proof CTX as CTX0. destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp.
  pose proof DR as DR0. destruct DR as [ZS ST]. open_DSTG ST. pose proof SZ as (SZw & SZh & SZl).
  pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl). open_A GA. lay_openG LAY. below_openG BEL.
  pose proof IO as I0. io_openG I0.
  unfold hufR, Z_HUFF_HEAD. unfold huff_frame in FR. unfold slow_WG in MU.
  unfold HKG, hufR, Z_HUFF_TAIL, Z_HUFF_LIT in KTAIL, KLIT.
  zs. zstep.
  if_cases KLA; zify_cond KLA; rewrite ?unsigned_lit in KLA by lia; rewrite ?sx32_wz in KLA by lia.
  - assert (EF : hu_fill X flush = (X, None)).
    { unfold hu_fill. replace (ds_lookahead X =? 0) with false by (first [symmetry; apply Z.eqb_neq; lia | apply Z.eqb_neq; lia]).
      reflexivity. }
    eapply (KLIT X EF).
    split; [exact DR0|]. split; [exact SZ|]. split; [exact DOUT|]. split; [exact ROOM|]. split; [exact FR|].
    split; [exact STK|]. split; [exact MU|]. split; [exact WM| exact MI].
  - assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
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
    assert (SI1 : HINVG L WS HS LB flush rest0 lo r fj me (fill_window X) mA).
    { split; [exact DR1|]. split; [exact SZ1|]. split; [unfold dout, outv; rewrite EO; exact DOUT|].
      split; [rewrite EO; exact ROOM|].
      split; [exact FR|]. split; [exact PC|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    remember (fill_window X) as X1 eqn:EX1.
    assert (EFm : hu_fill X flush = (X1, if ds_lookahead X1 =? 0 then (if flush =? Z_NO_FLUSH then Some (LRet need_more)
                                        else Some LBreak) else None)).
    { unfold hu_fill. replace (ds_lookahead X =? 0) with true by (first [symmetry; apply Z.eqb_eq; lia | apply Z.eqb_eq; lia]).
      cbv zeta. rewrite <- EX1. destruct (ds_lookahead X1 =? 0); [destruct (flush =? Z_NO_FLUSH)|]; reflexivity. }
    rewrite EFm in RLA1. cbn [fst] in RLA1.
    destruct DR1 as [ZS ST]. open_DSTG ST. open_A GA.
    clear DR0 DOUT OL OL0 EO.
    zs. zstep.
    if_cases KZ; zify_cond KZ; rewrite ?unsigned_lit in KZ by lia; rewrite ?sx32_wz in KZ by lia.
    + replace (ds_lookahead X1 =? 0) with true in EFm by (first [symmetry; apply Z.eqb_eq; lia | apply Z.eqb_eq; lia]).
      destruct (flush =? Z_NO_FLUSH); eapply (KTAIL X1 _ EFm); exact SI1.
    + replace (ds_lookahead X1 =? 0) with false in EFm by (first [symmetry; apply Z.eqb_neq; lia | apply Z.eqb_neq; lia]).
      eapply (KLIT X1 EFm). exact SI1.
Qed.
End HFILL.
