(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5H.U.Zg_fast_fillG — the wrap-2 (W5G) twin of W5V.U.Zg_fast_fillG on the UBSan round-trip image: only the items W5G's change reaches (               ); statements = the W5G merge onto the U base, proofs DEV STUB units (                  ,          ).  NEW. *)

(** * W5V.U.Zg_fast_fillG — U G copy of                      at every deflateInit2 geometry (                  ,                     mmap-port's porter rules + the U kit map; statement pins dropped).  NEW. *)
(* gp-strip (                  ): live W5V/U/Zg_fast_fill.v md5                                 , record proofs -> DEV STUB (record-base) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Stream.ReturnFrame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fast_kit.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast6
  ubsan_halts.Z.RefDeflSafeW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_fast_fillG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Zg_defl_iface2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Zg_fast_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Zg_fast_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Zg_fw_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Zg_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Zg_slow_frameG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Z_defl_ifaceGw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section FFILL.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HFW : fill_window_stmtgG.
Lemma fast_fillG : forall (Q : machine_state -> Prop) (X : deflate_state),
  trip_ok WS HS X flush -> 0 <= flush <= 5 ->
  cs_avail_in (ds_strm X) < 2^31 -> din_tie inp X -> - 2 ^ 62 <= ds_block_start X < 2 ^ 62 ->
  (forall X1, st_fill X flush = (X1, Some (LRet need_more)) -> FKretG L WS HS LB flush rest0 lo r fj F fc me Q 0 X1) ->
  (forall X1, st_fill X flush = (X1, Some LBreak) -> FKG L WS HS LB flush rest0 lo r fj F fc me Q Z_FAST_TAIL X1) ->
  (forall X1, st_fill X flush = (X1, None) -> 3 <= ds_lookahead X1 -> FKG L WS HS LB flush rest0 lo r fj F fc me Q Z_FAST_HASH X1) ->
  (forall X1, st_fill X flush = (X1, None) -> ds_lookahead X1 < 3 -> FKG L WS HS LB flush rest0 lo r fj F fc me Q Z_FAST_MTEST X1) ->
  FKG L WS HS LB flush rest0 lo r fj F fc me Q Z_FAST_HEAD X.
Proof using All.
  intros Q X (RLA & FWOK & RLA1 & _) HFL AIN TIE BS KRET KBRK KHASH KLO.
  unfold FKG. intros until m'. intros (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI). rename m' into m.
  pose proof CTX as CTX0. destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp.
  pose proof DR as DR0. destruct DR as [ZS ST]. open_DSTG ST. pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl). open_A GA. lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold fastR, Z_FAST_HEAD. unfold fast_frame in FR. unfold slow_WG in MU.
  change MIN_LOOKAHEAD with 262 in *.
  unfold FKretG, FKG, fastR, Z_FAST_EPI, Z_FAST_TAIL, Z_FAST_HASH, Z_FAST_MTEST in KRET, KBRK, KHASH, KLO.
  zs. zstep.
  if_cases KLA; zify_cond KLA; rewrite ?unsigned_lit in KLA by lia; rewrite ?sx32_wz in KLA by lia.
  -
    assert (EF : st_fill X flush = (X, None)).
    { unfold st_fill. change MIN_LOOKAHEAD with 262. replace (ds_lookahead X <? 262) with false by (first [symmetry; apply Z.ltb_ge; lia | apply Z.ltb_ge; lia]). reflexivity. }
    eapply (KHASH X EF ltac:(lia)).
    split; [exact DR0|]. split; [exact SZ|]. split; [exact DOUT|]. split; [exact ROOM|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| exact MI].
  -
    assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -112)) = bv_unsigned (r_sp r) + -112) by (apply unsigned_lit; lia).
    pose proof (fill_window_keep X) as KEEP. unfold fw_keep in KEEP.
    assert (EO : cs_out_rev (ds_strm (fill_window X)) = cs_out_rev (ds_strm X)) by (decompose [and] KEEP; assumption).
    clear KEEP.
    pose proof (unbox _ ROOM) as OL0.
    unfold dout in DOUT. pose proof (outv_length rest0 (ds_strm X) OL0) as OL.
    clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
    zs. zs.
    call (HFW L WS HS LB X inp (Z.of_nat (length rest0)) lo).
    1:{ exact DR0. } 1:{ exact SZ. } 1:{ apply (slow_dinG L WS HS LB inp rest0 lo r me CTX0). unfold slow_WG. exact MU. } 1:{ exact TIE. } 1:{ exact MI. }
    1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. unfold Z_FILLWIN_STACKG, Z_FILLWIN_STACK. lia. } 1:{ rewrite ESP. Z.div_mod_to_equations. lia. }
    1:{ unfold dlay_belowG. lia. } 1:{ exact IO. } 1:{ apply FWOK. lia. } 1:{ exact AIN. } 1:{ exact BS. }
    1:{ reflexivity. }
    name_mem mA. rewrite ESP in PC.
    lazymatch goal with H : ReturnFrame.window _ (Some _) (fill_window X) |- _ =>
      destruct H as [DR1 [SZ1 ?]] end.
    assert (SI1 : FINVG L WS HS LB flush rest0 lo r fj me (fill_window X) mA).
    { split; [exact DR1|]. split; [exact SZ1|]. split; [unfold dout, outv; rewrite EO; exact DOUT|]. split; [rewrite EO; exact ROOM|].
      split; [exact FR|]. split; [exact PC|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    remember (fill_window X) as X1 eqn:EX1.
    assert (EFm : st_fill X flush = (X1, if (ds_lookahead X1 <? 262) && (flush =? Z_NO_FLUSH) then Some (LRet need_more)
                                        else if ds_lookahead X1 =? 0 then Some LBreak else None)).
    { unfold st_fill. change MIN_LOOKAHEAD with 262. replace (ds_lookahead X <? 262) with true by (first [symmetry; apply Z.ltb_lt; lia | apply Z.ltb_lt; lia]).
      rewrite <- EX1. destruct (_ && _); [reflexivity|]. destruct (_ =? 0); reflexivity. }
    rewrite EFm, fst_prf in RLA1.
    destruct DR1 as [ZS ST]. open_DSTG ST. open_A GA.
    clear DR0 DOUT OL OL0 EO.
    zs. zs.
    unfold Z_NO_FLUSH, Z_FINISH in *.

    assert (CONT : (ds_lookahead X1 <? 262) && (flush =? 0) = false ->
      forall a1 a5 a6 a7 a11 a12 a13 a14 a15 a16 a17 a28 a29 a30 a31,
      evt RtImageU.rtu_psegs Q (MS (fastR L flush r a1 a5 a6 a7 (wz (ds_lookahead X1)) a11 a12 a13 a14 a15 a16 a17 a28 a29 a30 a31)
          F (wz (symaddr (Symbols.Ubsan.s_deflate_fast + 0xa0)%Z)) fc None mA (seg_rom RtImageU.rtu_psegs))).
    { intros EC. intros. unfold fastR. rewrite EC in EFm.
      zstep. if_cases KZ; zify_cond KZ; rewrite ?unsigned_lit in KZ by lia; rewrite ?sx32_wz in KZ by lia.
      -
        replace (ds_lookahead X1 =? 0) with true in EFm by (first [symmetry; apply Z.eqb_eq; lia | apply Z.eqb_eq; lia]).
        eapply (KBRK X1 EFm). exact SI1.
      - replace (ds_lookahead X1 =? 0) with false in EFm by (first [symmetry; apply Z.eqb_neq; lia | apply Z.eqb_neq; lia]).
        zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia; rewrite ?sx32_wz in K3 by lia.
        +
          eapply (KLO X1 EFm ltac:(lia)). exact SI1.
        + eapply (KHASH X1 EFm ltac:(lia)). exact SI1. }
    if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia; rewrite ?sx32_wz in KF by lia.
    +
      eapply CONT. replace (flush =? 0) with false by (first [symmetry; apply Z.eqb_neq; lia | apply Z.eqb_neq; lia]). apply andb_false_r.
    + zs. zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia; rewrite ?sx32_wz in K2 by lia.
      *
        replace (flush =? 0) with true in EFm by (first [symmetry; apply Z.eqb_eq; lia | apply Z.eqb_eq; lia]).
        replace (ds_lookahead X1 <? 262) with true in EFm by (first [symmetry; apply Z.ltb_lt; lia | apply Z.ltb_lt; lia]).
        zs. zs. eapply (KRET X1 EFm). exact SI1.
      * eapply CONT. replace (ds_lookahead X1 <? 262) with false by (first [symmetry; apply Z.ltb_ge; lia | apply Z.ltb_ge; lia]). reflexivity.
Qed.

End FFILL.
