(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*         geometry unit g-Z_slow_miscG: prove each frozen W5R/P/ZGS_slow.v statement below (mmap-port template r2: the old
   script of W5R/P/Z_slow_misc.v is in in/guide/). Keep every Lemma name and type exactly as here. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                     md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Z_slow_misc.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt c5c339cdeed2ea4378cf54537a793c4b *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_slow_frameG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_ifaceG.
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

Lemma slow_availG : slow_avail_stmtG.
Proof.
  unfold slow_avail_stmtG. intros L WS HS LB flush inp rest0 lo r F fc me CTX Q X Rss Rla HK.
  unfold SKG. intros until m'. intros (DR & SZ & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO].
  pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_A GA.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold slowR. unfold slow_frame in FR. unfold slow_WG in MU.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl psegs mA) as WMf.
  do 9 zs. name_mem mB.
  tr_groupsG MUf WMf.
  eapply HK.
  split; [split|].
  - exact ZS.
  - unfold avail0_st. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
      | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
      | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS | exact LAY1 | exact GEO].
  - split; [exact SZ|].
    split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
    split; [exists j0; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma slow_ltailG : slow_ltail_stmtG.
Proof.
  unfold slow_ltail_stmtG. intros L WS HS LB flush inp rest0 lo r F fc me CTX Q Y Rss Rla Rao KR KH0.
  unfold SKG. intros until m'. intros (DR & SZ & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO].
  open_zs ZS. open_A GA.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold slowR, Z_SLOW_LTAIL. unfold slow_frame in FR. unfold slow_WG in MU.
  pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl psegs mA) as WMf.
  do 8 zs. name_mem mB.
  tr_groupsG MUf WMf.
  assert (SI' : SINVG L WS HS LB flush rest0 lo r me (ltail_st Y) mB).
  { split; [split|].
    - do 4 eexists. exact ZS.
    - unfold ltail_st. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS | exact LAY1 | exact GEO].
    - split; [exact SZ|].
      split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
      split; [exists j0; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - unfold SKretG in KR. unfold Z_SLOW_EPI in KR.
    replace (wz (cs_avail_out (ds_strm Y))) with (wz 0) by (f_equal; lia).
    eapply (KR KB). exact SI'.
  - unfold Z_SLOW_HEAD in KH0. eapply (KH0 KB). exact SI'.
Qed.

Lemma slow_aexitG : slow_aexit_stmtG.
Proof.
  unfold slow_aexit_stmtG. intros L WS HS LB flush inp rest0 lo r F fc me CTX Q Z0 Rao KR KH0.
  unfold SKG. intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [ZS ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ LAY1 GEO].
  open_zs ZS. open_A GA. unfold slowR.
  zs. zs. zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - unfold Z_SLOW_HEAD in KH0. eapply (KH0 KB). exact SI.
  - zs. unfold SKretG in KR. unfold Z_SLOW_EPI in KR.
    replace (wz (cs_avail_out (ds_strm Z0))) with (wz 0) by (f_equal; lia).
    eapply (KR KB). exact SI.
Qed.

Lemma slow_finG : slow_fin_stmtG.
Proof.
  unfold slow_fin_stmtG. intros L WS HS LB flush inp rest0 lo r F fc me CTX Q Z0 Rao W0 Rw KR.
  unfold SKxG. intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [ZS ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ LAY1 _].
  open_zs ZS. open_A GA.
  unfold SKretG in KR. unfold Z_SLOW_EPI in KR.
  zs. zs. zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - (* avail_out = 0: pending, then wrap *)
    replace (cs_avail_out (ds_strm Z0) =? 0) with true in KR by (symmetry; apply Z.eqb_eq; lia).
    zs. zs. zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
    + (* pending <> 0: finish_started *) eapply KR. exact SI.
    + zs. zstep. if_cases K3; zify_cond K3.
      * (* wrap <> 0: finish_started *) eapply KR. exact SI.
      * exfalso. apply W0. Z.div_mod_to_equations. lia.
  - (* avail_out <> 0 *)
    replace (cs_avail_out (ds_strm Z0) =? 0) with false in KR by (symmetry; apply Z.eqb_neq; lia).
    zs. zstep. eapply KR. exact SI.
Qed.

(* mmap-port fb14: the 1.4-model arm (            's rle_finB14G walk): pending and wrap decided over the bnez words;
   the wrap = 0 branch steps on to finish_done. *)
Lemma slow_fin14G : slow_fin14_stmtG.
Proof.
  unfold slow_fin14_stmtG. intros L WS HS LB flush inp rest0 lo r F fc me CTX Q Z0 Rao Rp Rw KR.
  unfold SKxG. intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [ZS ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ LAY1 _].
  open_zs ZS. open_A GA.
  unfold SKretG in KR. unfold Z_SLOW_EPI in KR.
  zs. zs. zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - replace (cs_avail_out (ds_strm Z0) =? 0) with true in KR by (symmetry; apply Z.eqb_eq; lia).
    zs. zs. zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
    + replace (ds_pending Z0 =? 0) with false in KR by (symmetry; apply Z.eqb_neq; Z.div_mod_to_equations; lia).
      eapply KR. exact SI.
    + replace (ds_pending Z0 =? 0) with true in KR by (symmetry; apply Z.eqb_eq; Z.div_mod_to_equations; lia).
      zs. zstep. if_cases K3; zify_cond K3.
      * replace (ds_wrap Z0 =? 0) with false in KR by (symmetry; apply Z.eqb_neq; Z.div_mod_to_equations; lia).
        eapply KR. exact SI.
      * replace (ds_wrap Z0 =? 0) with true in KR by (symmetry; apply Z.eqb_eq; Z.div_mod_to_equations; lia).
        zs. zs. zstep. eapply KR. exact SI.
  - replace (cs_avail_out (ds_strm Z0) =? 0) with false in KR by (symmetry; apply Z.eqb_neq; lia).
    zs. zstep. eapply KR. exact SI.
Qed.

Lemma slow_decideG : slow_decide_stmtG.
Proof.
  unfold slow_decide_stmtG. intros L WS HS LB flush inp rest0 lo r F fc me CTX Q X Rpl Rml Rma KDI KLI KAV.
  unfold KDG. intros until m'. intros SI. unfold slowR, Z_SLOW_DECIDE.
  assert (C70C : dist_cond X = false ->
    forall (a1 a5 a6 a7 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a25 a28 a29 a30 a31 : word),
    evt psegs Q (MS (slowR L r a1 a5 a6 a7 (wz flush) a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a25 a28 a29 a30 a31) F (wz (symaddr (Symbols.Plain.s_deflate_slow + 0x368)%Z)) fc None m' (seg_rom psegs))).
  { intros DC. intros. pose proof SI as (DR & _). destruct DR as [_ ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]. open_A GA.
    unfold slowR. zs. zstep. if_cases KM; zify_cond KM; rewrite ?unsigned_lit in KM by lia.
    - eapply (KAV DC KM). exact SI.
    - eapply (KLI DC KM). exact SI. }
  zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  - eapply C70C. unfold dist_cond. replace (3 <=? ds_prev_length X) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
  - zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
    + eapply C70C. unfold dist_cond. replace (ds_match_length X <=? ds_prev_length X) with false by (symmetry; apply Z.leb_gt; lia). apply andb_false_r.
    + eapply KDI; [|exact SI]. unfold dist_cond. apply andb_true_intro. split; apply Z.leb_le; lia.
Qed.
