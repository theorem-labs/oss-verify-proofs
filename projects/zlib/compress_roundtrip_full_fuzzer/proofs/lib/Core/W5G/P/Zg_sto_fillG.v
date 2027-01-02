(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5G at G (                       , D6 at every geometry): from rtws1 W5R/P/Zg_sto_fillG.v md5                                 ; module paths of live W5G's and this set's modules moved to W5G (                  ) *)
(** * W5R.P.Zg_sto_fillG — deflate_stored's last-flag test and the window slide before the final read at every
      deflateInit2 geometry (mmap-port,           ; geometry pin, the stored family by hand; beside Zg_sto_fill, which is
      unchanged)

    Zg_sto_fill's walk over [sto_ctxG] / [STOINVG] / [TK10G] / [TK11G] / [KFILLG] / [KRD2G]: the window is
    [2 * ds_w_size] bytes (old: 65536).  [or4_eq], [lor4_range], [win_set_block_start] are Zg_sto_fill's.  NEW. *)
(* W5G at zlib 1.4 (                       ,        1.4 round 5): the 1.4 text of W5R/P/Zg_sto_fill.v (md5                                 ) with the 1.3.1 W5G wrap-2 edits merged from live W5G/P/Zg_sto_fill.v md5                                  (base W5R/P/Zg_sto_fill.v md5                                 ); the W5G modules' paths moved to W5G (                   ) *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                     md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Zg_sto_fill.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 26af922ba422fdd050a696b9339c3c79 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_tr_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_fw_slide.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Zg_sto_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_sto_ole.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_used.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_fill.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflStored1 ubsan_halts.Z.RefDeflStored2
  ubsan_halts.Z.RefDeflStored4 ubsan_halts.Z.RefDeflStored5 ubsan_halts.Z.RefDeflStored6 ubsan_halts.Z.RefDeflStored7
  ubsan_halts.Z.RefDeflStored8 ubsan_halts.Z.RefDeflStored9 ubsan_halts.Z.RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section FILLG.
Variables (L : dlay) (WS HS LB flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
  (fc : bv 32) (me : mem).
Hypothesis CTX : sto_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HFL : 0 <= flush <= 5.

Definition KFILLG (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y10 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y27 y28 y29 y30 y31 : word) (m' : mem),
    STOINVG L WS HS LB flush ai0 1 rest0 lo r me X m' ->
    evt psegs Q (MS (stoR L r y1 y5 y6 y7 y9 y10 (wz (ds_strstart X)) y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y27 y28 y29 y30 y31)
                    F (wz Z_STO_FILL) fc None m' (seg_rom psegs)).

Definition KRD2G (Q : machine_state -> Prop) (X : deflate_state) (have : Z) : Prop :=
  forall (y1 y5 y6 y7 y9 y10 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y27 y28 y29 y30 y31 : word) (m' : mem),
    STOINVG L WS HS LB flush ai0 1 rest0 lo r me X m' ->
    evt psegs Q (MS (stoR L r y1 y5 y6 y7 y9 y10 (wz (ds_strstart X)) y12 y13 y14 y15 y16 y17 (wz have) y19 y20 y21 y22 y27 y28 y29 y30 y31)
                    F (wz Z_STO_RD2) fc None m' (seg_rom psegs)).

Lemma sto_lasttG : forall (Q : machine_state -> Prop) (lz last : Z) (X2 : deflate_state),
  lz = 1 - last -> 0 <= last <= 1 ->
  0 <= ds_strstart X2 < 2^32 -> 0 <= cs_avail_in (ds_strm X2) < 2^31 -> 0 <= ds_block_start X2 < 2^63 ->
  (last = 1 -> TK10G L WS HS LB flush ai0 lz rest0 lo r F fc me Q Z_STO_EPIBU 3 X2) ->
  (last = 0 -> flush <> Z_NO_FLUSH -> flush <> Z_FINISH -> cs_avail_in (ds_strm X2) = 0 -> ds_strstart X2 = ds_block_start X2 ->
     TK10G L WS HS LB flush ai0 lz rest0 lo r F fc me Q Z_STO_EPI 1 X2) ->
  (last = 0 -> (negb (flush =? Z_NO_FLUSH) && negb (flush =? Z_FINISH) && (cs_avail_in (ds_strm X2) =? 0) && (ds_strstart X2 =? ds_block_start X2)) = false ->
     KFILLG Q X2) ->
  TK11G L WS HS LB flush ai0 lz rest0 lo r F fc me Q Z_STO_LASTT X2.
Proof using HFL CTX inp.
  intros Q lz last X2 Elz RL RSTR RAI RBS KFD KBD KF. unfold TK11G. intros until m'. intros INV.
  pose proof INV as (DR & SZ & DOUT & RM & (j0 & FR) & STK & MU & WM & MI). unfold sto_frameG in FR. unfold Z_STO_LASTT, stoR, stoR7.
  pose proof (tcg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  sto_geo DR SZ.
  destruct DR as [ZS ST]. pose proof (tcg_lay _ _ _ _ _ _ _ _ _ CTX) as LAY0. lay_openG LAY0.
  open_DSTG ST. clear LAY. open_A GA. open_zs ZS. subst lz.
  zstep. zstep. br_cases K0.
  {   zstep. zstep. unfold TK10G in KFD. eapply (KFD ltac:(lia)). exact INV. }
  assert (Hl0 : last = 0) by lia. rewrite Hl0 in INV. change (1 - 0) with 1 in INV.
  zstep. zstep. zstep.
  destruct (or4_eq flush HFL) as [OR1 OR2]. pose proof (lor4_range flush HFL) as RLOR.
  br_cases K1; rewrite ?unsigned_lit in K1 by lia.
  {
    unfold KFILLG in KF. eapply KF; [exact Hl0| |exact INV].
    destruct (OR1 K1) as [E|E]; rewrite E; reflexivity. }
  assert (NF : flush <> Z_NO_FLUSH /\ flush <> Z_FINISH).
  { split; intros E; apply K1; apply OR2; [left|right]; exact E. }
  zstep. zs. zstep. br_cases K2.
  {
    unfold KFILLG in KF. eapply KF; [exact Hl0| |exact INV].
    replace (cs_avail_in (ds_strm X2) =? 0) with false by (symmetry; apply Z.eqb_neq; lia). rewrite Bool.andb_false_r. reflexivity. }
  zstep. zstep. br_cases K3.
  {
    unfold KFILLG in KF. eapply KF; [exact Hl0| |exact INV].
    replace (ds_strstart X2 =? ds_block_start X2) with false by (symmetry; apply Z.eqb_neq; lia). rewrite Bool.andb_false_r. reflexivity. }

  zstep. zstep. unfold TK10G in KBD. destruct NF as [NF1 NF2]. eapply (KBD Hl0 NF1 NF2 ltac:(lia) ltac:(lia)). rewrite Hl0. change (1 - 0) with 1. exact INV.
Qed.

Variables (Q : machine_state -> Prop) (X2 : deflate_state).
Let have := ds_window_size X2 - ds_strstart X2.
Hypothesis HV2 : so_inv X2.
Hypothesis WS2 : ds_w_size X2 = WS.
Hypothesis RAI : 0 <= cs_avail_in (ds_strm X2) < 2^31.
Hypothesis K : KRD2G Q (fst (st_slide3 X2 have)) (snd (st_slide3 X2 have)).

Lemma sto_slide2G : KFILLG Q X2.
Proof using K RAI WS WS2 HV2 have CTX inp.
  unfold KFILLG. intros until m'. intros INV.
  pose proof INV as (DR & SZ & DOUT & RM & (j0 & FR) & STK & MU & WM & MI). unfold sto_frameG in FR. unfold Z_STO_FILL, stoR, stoR7.
  pose proof (tcg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  sto_geo DR SZ.
  destruct DR as [ZS ST]. pose proof (tcg_lay _ _ _ _ _ _ _ _ _ CTX) as LAY0. lay_openG LAY0.
  pose proof (tcg_bel _ _ _ _ _ _ _ _ _ CTX) as BEL. pose proof BEL as BEL'. below_openG BEL'.
  pose proof (tcg_io _ _ _ _ _ _ _ _ _ CTX) as IO. pose proof IO as IO'. io_openG IO'.
  pose proof (vi_str _ HV2) as Vstr. pose proof (vi_bs _ HV2) as Vbs. pose proof (vi_wsz _ HV2) as Vwsz. pose proof (vi_ins _ HV2) as Vins.
  pose proof (vi_mat _ HV2) as Vmat. rewrite WS2 in Vstr, Vwsz, Vins.
  pose proof ST as ST0. open_DSTG ST. clear LAY. open_A GA. open_D GD. open_zs ZS. unfold slow_WG in MU. unfold KRD2G in K.
  pose proof (munch_refl [(dl_Aw L, dl_Aw L + 2 * WS); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] m') as MUf.
  pose proof (wmono_refl psegs m') as WMf.
  zstep. rd_lo4 GA 104%nat. zs. zs. zs. fold have. zstep. br_cases K1.
  {
    rewrite (st_slide3_false X2 have) in K by (apply Bool.andb_false_iff; left; apply Z.ltb_ge; exact K1). rewrite fst_pr, snd_pr in K.
    eapply K. exact INV. }
  zstep. zs. zstep. br_cases K2.
  {
    rewrite (st_slide3_false X2 have) in K by (apply Bool.andb_false_iff; right; apply Z.leb_gt; exact K2). rewrite fst_pr, snd_pr in K.
    eapply K. exact INV. }

  assert (EC : (have <? cs_avail_in (ds_strm X2)) && (ds_w_size X2 <=? ds_block_start X2) = true).
  { apply Bool.andb_true_iff. split; [apply Z.ltb_lt; exact K1| apply Z.leb_le; exact K2]. }
  rewrite (st_slide3_true X2 have EC) in K. cbv zeta in K. rewrite fst_pr, snd_pr, ?win_set_block_start, ?win_set_strstart in K.
  rewrite (wrap32_mod (have + ds_w_size X2)), (Z.mod_small (have + ds_w_size X2)) in K by lia.
  match type of K with context [sl_fix ?x] => assert (HX : exists X, X = x) by (eexists; reflexivity) end.
  destruct HX as [X EX]. rewrite <- EX in K.
  pose proof (sl_fix_facts X) as (E1 & E2 & E3 & E4 & E5 & E6 & E7). pose proof (hw_sl_fix X) as E8.
  assert (EM2 : ds_matches X = ds_matches X2) by (rewrite EX; reflexivity).
  assert (ES2 : ds_strstart X = ds_strstart X2 - ds_w_size X2) by (rewrite EX; reflexivity).
  assert (EI2 : ds_insert X = ds_insert X2) by (rewrite EX; reflexivity).
  open_winG Gwin. rd_lo4 GA 152%nat.
  zstep. zs. zstep. zs. zs. zstep. zstep. zstep. rewrite (Z.mod_small (ds_strstart X2 - ds_w_size X2)) by lia.

  pose proof (u8arr_sub_bytes _ (dl_Aw L) _ (Z.to_nat (ds_w_size X2)) (Z.to_nat (ds_strstart X2 - ds_w_size X2)) Gwin ltac:(rewrite av8_length; lia)) as SRC.
  rewrite av8_slice in SRC by lia. rewrite Z2Nat.id in SRC by lia.
  assert (LSRC : length (map (Z_to_bv 8) (arr_slice (ds_window X2) (ds_w_size X2) (ds_strstart X2 - ds_w_size X2))) = Z.to_nat (ds_strstart X2 - ds_w_size X2))
    by (rewrite length_map; apply arr_slice_length').
  destruct (u8arr_split3 _ (dl_Aw L) _ (Z.to_nat 0) (Z.to_nat (ds_strstart X2 - ds_w_size X2)) Gwin ltac:(rewrite av8_length; lia)) as (O1 & O2 & O3). clear Gwin.
  rewrite !Z2Nat.id in O2 by lia. rewrite !Z2Nat.id in O3 by lia.
  replace (dl_Aw L + 0) with (dl_Aw L) in O2 by lia. replace (dl_Aw L + 0 + (ds_strstart X2 - ds_w_size X2)) with (dl_Aw L + (ds_strstart X2 - ds_w_size X2)) in O3 by lia.
  zstep. call (memcpy_Z (dl_Aw L) (dl_Aw L + ds_w_size X2) (ds_strstart X2 - ds_w_size X2)).
  1:{ exact SRC. } 1:{ exact LSRC. } 1:{ exact O2. } 1:{ lia. } 1:{ eassumption. } 1:{ lia. } 1:{ lia. } 1:{ lia. }
  pose proof (u8arr_join2z _ (dl_Aw L) _ _ (ds_strstart X2 - ds_w_size X2) ltac:(rewrite LSRC; lia) PC O3) as WIN.
  pose proof (av8_blit' (ds_window X2) (ds_window X2) (2 * ds_w_size X2) 0 (ds_w_size X2) (ds_strstart X2 - ds_w_size X2) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(pose proof (lng_win _ LENS); lia)) as EBL.
  cbn [Z.to_nat firstn app Nat.add] in EBL. rewrite <- LSRC, length_map, arr_slice_length' in WIN.
  match type of EBL with ?a = _ => match type of WIN with u8arr _ _ _ ?b => replace b with a in WIN by reflexivity end end.
  rewrite EBL, arr_blit_upd in WIN. clear EBL.
  pose proof (arr_len_blit (ds_window X2) 0 (ds_window X2) (ds_w_size X2) (ds_strstart X2 - ds_w_size X2)) as LNW.
  rewrite arr_blit_upd, (lng_win _ LENS) in LNW.
  pose proof (av8_zlength (arr_upd (ds_window X2) 0 (arr_slice (ds_window X2) (ds_w_size X2) (ds_strstart X2 - ds_w_size X2))) (2 * ds_w_size X2) ltac:(lia)) as LWF.
  try clear O1. clear O3 PC POST SRC LSRC.

  let leaf := fun mv iv => (
    assert (EWd : set_insert (set_matches X mv) iv = sl_fix X)
      by (rewrite (sl_fix_dec X), EM2, ES2, EI2;
          repeat (match goal with |- context [if ?c then _ else _] =>
                    first [replace c with true by (symmetry; apply Z.ltb_lt; lia) | replace c with false by (symmetry; apply Z.ltb_ge; lia)]; cbv iota end);
          reflexivity);
    replace (wz (ds_strstart X2 - ds_w_size X2)) with (wz (ds_strstart (sl_fix X))) by (rewrite E1, ES2; reflexivity);
    replace (wz (ds_w_size X2 + have)) with (wz (have + ds_w_size X2)) by (f_equal; lia);
    eapply K; rewrite <- EWd, EX;
    split; [split; [eexists _, _, _, _; exact ZS|]|];
    [ constructor; [eexists _, _, _, _, _; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| eexists _, _, _, _, _; unfold dsD_cells; dsred; close_cells GD
                   | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | unfold dwinG; dsred; exact WIN| exact Gprev| exact Ghead| exact Gpend| | exact (stg_lay _ _ _ _ ST0)| exact GEO];
      destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13];
      constructor; dsred; [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| exact LNW| exact l11| exact l12| exact l13]
    | split; [exact SZ|];
      split; [eapply (dout_munch _ m' mB); [exact DOUT| exact RM| exact MUf| exact WMf| cbn [disjoint_from]; slia]|];
      split; [exact RM|]; split; [eexists; unfold sto_frameG; exact FR|]; split; [exact STK|]; split; [exact MU|]; split; [exact WM| assumption] ]) in
  zs; zstep; zstep; br_cases Km;
  [ | zs; zs ];
  (zs; zs; zs; zs; zstep; br_cases Ki; [ | zs ]); name_mem mB; tr_groupsG MUf WMf;
  [ leaf (ds_matches X2) (ds_insert X2)
  | leaf (ds_matches X2) (ds_strstart X2 - ds_w_size X2)
  | leaf (ds_matches X2 + 1) (ds_insert X2)
  | leaf (ds_matches X2 + 1) (ds_strstart X2 - ds_w_size X2) ].
Qed.
End FILLG.
