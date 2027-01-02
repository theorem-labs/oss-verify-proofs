(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5G at G (                       , D6 at every geometry): from rtws1 W5R/P/Zg_slow_fillG.v md5                                 ; wrap-2 edits merged from live W5G/P/Zg_slow_fill.v md5                                  (base W5R/P/Zg_slow_fill.v md5                                 ); module paths of live W5G's and this set's modules moved to W5G (                  ) *)
(*         geometry unit g-Zg_slow_fillG: prove each frozen W5R/P/ZGS_slow.v statement below (mmap-port template r2; the old
   script of W5R/P/Zg_slow_fill.v is in in/guide/). Keep every Lemma name and type exactly as here. *)
(* W5G at zlib 1.4 (                       ,        1.4 round 5): the 1.4 text of W5R/P/Zg_slow_fill.v (md5                                 ) with the 1.3.1 W5G wrap-2 edits merged from live W5G/P/Zg_slow_fill.v md5                                  (base W5R/P/Zg_slow_fill.v md5                                 ); the W5G modules' paths moved to W5G (                   ) *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                      md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Zg_slow_fill.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt a13b74c6167e37ae435f6c67f3e2b928 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_slow_frameG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Z_defl_ifaceGw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefFlushBlk13
  ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.RefDeflSlow2
  ubsan_halts.Z.RefDeflSlow3 ubsan_halts.Z.RefDeflSlow5 ubsan_halts.Z.RefDeflSlow6 ubsan_halts.Z.RefDeflSafeW
  ubsan_halts.Z.LmatchModel ubsan_halts.Z.ZCorollaries.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.ZGS_slow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.ZGS_slowW.

Lemma slow_fillgG : slow_fillg_stmtG.
Proof.
  unfold slow_fillg_stmtG.
  intros L WS HS LB flush inp rest0 lo r F fc me CTX HFW.
  intros until m. intros (DR & SZ & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI) (RLA & FWOK & RLA1 & HOK) HFL AIN TIE KRET KBRK KHASH KLO.
  pose proof CTX as CTX1. destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. apply box in SP16.
  pose proof DR as DR0. destruct DR as [ZS ST]. open_DSTG ST. open_A GA.
  pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold slowR, Z_SLOW_HEAD. unfold slow_frame in FR. unfold slow_WG in MU.
  change MIN_LOOKAHEAD with 262 in *.
  zs. zs.
  if_cases KLA; zify_cond KLA; try rewrite (sx32_wz (ds_lookahead X)) in KLA by lia; rewrite ?unsigned_lit in KLA by lia.
  -
    assert (EF : st_fill X flush = (X, None)).
    { unfold st_fill. change MIN_LOOKAHEAD with 262. lazymatch goal with |- context [if ?c then _ else _] => destruct c eqn:EL end; [rewrite Z.ltb_lt in EL; elim (Z.lt_irrefl (ds_lookahead X)); lia | reflexivity]. }
    rewrite EF in HOK. cbn [fst snd] in HOK. destruct (HOK eq_refl) as (SI1 & _).
    pose proof (si_ml _ SI1) as Rml. pose proof (si_ms _ SI1) as Rms.
    zs. zstep.
    eapply (KHASH X EF ltac:(lia)); [| apply le4_sx32_wz; exact Rms].
    split; [exact DR0|]. split; [exact SZ|]. split; [exact DOUT|]. split; [exact ROOM|]. split; [exists j0; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| exact MI].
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
    1:{ exact DR0. } 1:{ exact SZ. } 1:{ apply (slow_dinG L WS HS LB inp rest0 lo r me CTX1). unfold slow_WG. exact MU. } 1:{ exact TIE. } 1:{ exact MI. }
    1:{ rewrite ESP. exact STK. } 1:{ unfold Z_FILLWIN_STACKG. lia. } 1:{ rewrite ESP. pose proof (unbox _ SP16). Z.div_mod_to_equations. lia. }
    1:{ unfold dlay_belowG. repeat split; lia. } 1:{ exact IO. } 1:{ apply FWOK. lia. } 1:{ exact AIN. } 1:{ reflexivity. }
    name_mem mA. rewrite ESP in PC.
    lazymatch goal with H : ReturnFrame.window _ (Some _) (fill_window X) |- _ =>
      destruct H as [DR1 [SZ1 ?]] end.
    assert (SI1 : SINVG L WS HS LB flush rest0 lo r me (fill_window X) mA).
    { split; [exact DR1|]. split; [exact SZ1|]. split; [unfold dout, outv; rewrite EO; exact DOUT|]. split; [rewrite EO; exact ROOM|].
      split; [exists j0; exact FR|]. split; [exact PC|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    remember (fill_window X) as X1 eqn:EX1.
    assert (EFm : st_fill X flush = (X1, if (ds_lookahead X1 <? 262) && (flush =? Z_NO_FLUSH) then Some (LRet need_more)
                                        else if ds_lookahead X1 =? 0 then Some LBreak else None)).
    { unfold st_fill. change MIN_LOOKAHEAD with 262. replace (ds_lookahead X <? 262) with true by (first [(symmetry; apply Z.ltb_lt; lia) | (apply Z.ltb_lt; lia) | (symmetry; rewrite Z.ltb_lt; lia) | (rewrite Z.ltb_lt; lia)]).
      rewrite <- EX1. destruct (_ && _); [reflexivity|]. destruct (_ =? 0); reflexivity. }
    rewrite EFm in RLA1. cbn [fst] in RLA1.
    destruct DR1 as [ZS ST]. open_DSTG ST. open_A GA.
    clear DR0 DOUT OL OL0 EO.
    (* 1.4: flush lives in s1 (no ld a1,16(sp) reload); the lw of lookahead, then bnez s1 *)
    zs.
    unfold Z_NO_FLUSH, Z_FINISH in *.
    assert (CONT : (ds_lookahead X1 <? 262) && (flush =? 0) = false ->
      forall a1 a5 a6 a7 a11 a12 a13 a14 a15 a16 a17 a18 a19 a25 a28 a29 a30 a31,
      evt psegs Q (MS (slowR L r a1 a5 a6 a7 (wz flush) (wz (ds_lookahead X1)) a11 a12 a13 a14 a15 a16 a17 a18 a19 a25 a28 a29 a30 a31)
          F (wz (symaddr (Symbols.Plain.s_deflate_slow + 0xc4)%Z)) fc None mA (seg_rom psegs))).
    { intros EC. intros. unfold slowR. rewrite EC in EFm.
      zstep. if_cases KZ; zify_cond KZ; rewrite ?unsigned_lit in KZ by lia.
      -
        replace (ds_lookahead X1 =? 0) with true in EFm by (first [(symmetry; apply Z.eqb_eq; lia) | (apply Z.eqb_eq; lia) | (symmetry; rewrite Z.eqb_eq; lia) | (rewrite Z.eqb_eq; lia)]).
        eapply (KBRK X1 EFm). exact SI1.
      - replace (ds_lookahead X1 =? 0) with false in EFm by (first [(symmetry; apply Z.eqb_neq; lia) | (apply Z.eqb_neq; lia) | (symmetry; rewrite Z.eqb_neq; lia) | (rewrite Z.eqb_neq; lia)]).
        rewrite EFm in HOK. cbn [fst snd] in HOK. destruct (HOK eq_refl) as (SV1 & _).
        pose proof (si_ml _ SV1) as Rml. pose proof (si_ms _ SV1) as Rms.
        zs. zstep. zs. zstep.
        if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
        +
          eapply (KHASH X1 EFm ltac:(lia)); [exact SI1| apply le4_sx32_wz; exact Rms].
        +
          pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl psegs mA) as WMf.
          destruct SI1 as (_ & _ & DOUT1 & ROOM1 & _).
          do 5 zs. name_mem mB.
          unfold dszG in SZ1. destruct SZ1 as (SZ1w & SZ1h & SZ1l).
          tr_groupsG MUf WMf.
          eapply (KLO X1 EFm ltac:(lia)).
          split; [split|].
          * exact ZS.
          * unfold prev_st. constructor; [do 5 eexists; unfold dsA_cells; dsred; eapply rw_cells_sim; [exact GA| cells_sim_tac; apply le4_sx32_wz; exact Rms]
                 | exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS0 | exact LAY1 | exact GEO0].

          * split; [unfold dszG, prev_st; cbn; repeat split; first [assumption | lia] |]. split; [apply (dout_munch _ mA mB L rest0 _ DOUT1 ROOM1 MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM1|]. split; [exists j0; exact FR|]. split; [exact PC|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
    +
      eapply CONT. replace (flush =? 0) with false by (first [(symmetry; apply Z.eqb_neq; lia) | (apply Z.eqb_neq; lia) | (symmetry; rewrite Z.eqb_neq; lia) | (rewrite Z.eqb_neq; lia)]). apply andb_false_r.
    + zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
      *
        replace (flush =? 0) with true in EFm by (first [(symmetry; apply Z.eqb_eq; lia) | (apply Z.eqb_eq; lia) | (symmetry; rewrite Z.eqb_eq; lia) | (rewrite Z.eqb_eq; lia)]).
        replace (ds_lookahead X1 <? 262) with true in EFm by (first [(symmetry; apply Z.ltb_lt; lia) | (apply Z.ltb_lt; lia) | (symmetry; rewrite Z.ltb_lt; lia) | (rewrite Z.ltb_lt; lia)]).
        zs. zs. eapply (KRET X1 EFm). exact SI1.
      * eapply CONT. replace (ds_lookahead X1 <? 262) with false by (first [(symmetry; apply Z.ltb_ge; lia) | (apply Z.ltb_ge; lia) | (symmetry; rewrite Z.ltb_ge; lia) | (rewrite Z.ltb_ge; lia)]). reflexivity.
Qed.
