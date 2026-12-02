(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/X_close.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 352 of its 371 lines of code are new or changed and 242 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/Zg_stoA_tripF.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit Z_dkit Z_tr_kit Z_fw_slide Zg_sto_head Zg_sto_emit Zg_sto_model Zg_sto_rdo Zg_sto_ole Zg_sto_used Zg_sto_fill.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk SendModel FillWinModel DeflateSafe RefDeflFast1 RefDeflFastM RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8 RefDeflStored9 RefDeflStored1 RefDeflSafeS BitsModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_defl_iface D_rlkit Z_flushpendA2 Z_fwA Z_slowA_pass
     Zg_defl_ifaceA Zg_stoA_defs Zg_stoA_kit Zg_stoA_kit2 Zg_stoA_head Zg_stoA_emit Zg_stoA_emit2 Zg_stoA_copy Zg_stoA_rdo Zg_stoA_trip Zg_stoA_trip2 Zg_stoA_trip3 Zg_stoA_trip4 Zg_stoA_used Zg_stoA_fill Zg_stoA_fill2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Lemma st_fillw_out : forall s n, 0 < n <= cs_avail_in (ds_strm s) -> cs_out_rev (ds_strm (st_fillw s n)) = cs_out_rev (ds_strm s).
Proof.
  intros s n Hn. rewrite (st_fillw_eq s s n eq_refl Hn). unfold st_rbw, rbw_mid. cbv zeta.
  destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; dsred; reflexivity.
Qed.

Section TRF.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MCPY : memcpy_icontract RT e_asan_memcpy.
Hypothesis ADL : adler32_specA.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush used0 : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis LO : lo + ZA_STO_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp_.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).
Hypothesis HFL : 0 <= flush <= 5.

Local Notation SI := (SINVS RT Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation TP := (wz TP_A).
Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.
Local Ltac sinv_open SINV :=
  pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN);
  pose proof (de_live _ _ _ _ _ _ ENV) as LV; pose proof (de_low _ _ _ _ _ _ ENV) as LOW;
  pose proof (SINVS_AM RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH ONO _ _ _ _ _ _ _ _ _ _ _ _ _ SINV) as AM;
  pose proof (WINVS_refl RT Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me _ _ _ _ _ _ _ _ _ _ _ _ _ SINV) as W0.

Definition KFILL (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x19 x20 x22 x24 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (j176 j208 j216 j224 j232 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m j176 j208 j216 j224 j232 zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR x1 (wz (sp_ + -320)) gp TP x5 x6 x7 x8 (wz (dl_As L + 96)) x10 (wz (ds_strstart X)) x12 x13 x14 x15 x16 x17 (wz (gsh (dl_As L + 5952))) x19 x20 (wz (dl_As L + 5952))
                                x22 (wz (gsh (dl_As L))) x24 (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) x28 x29 x30 x31) F (wz STA_FILL) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

Definition KFILLJ (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) (h : Z) : Prop :=
  forall (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x22 x24 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (j176 j208 j216 j224 j232 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m j176 j208 j216 j224 j232 zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR x1 (wz (sp_ + -320)) gp TP x5 x6 x7 x8 (wz (dl_As L + 96)) x10 x11 x12 x13 x14 x15 x16 x17 (wz (gsh (dl_As L + 5952))) x19 (wz h) (wz (dl_As L + 5952))
                                x22 (wz (gsh (dl_As L))) x24 (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) x28 x29 x30 x31) F (wz STA_FILLJ) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

Definition KHW2 (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (j176 j208 j216 j224 j232 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m j176 j208 j216 j224 j232 zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR x1 (wz (sp_ + -320)) gp TP x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz (gsh (dl_As L + 5952))) x19 x20 (wz (dl_As L + 5952))
                                x22 (wz (gsh (dl_As L))) (wz (dl_As L)) (wz SHB) (wz (dl_As L + 5928)) x27 x28 x29 x30 x31) F (wz STA_HW2) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

Definition KFIN (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x8 x10 x11 x12 x13 x15 x17 x18 x19 x20 x21 x22 x24 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (j176 j208 j216 j224 j232 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m j176 j208 j216 j224 j232 zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR x1 (wz (sp_ + -320)) gp TP x5 x6 x7 x8 (wz (dl_As L)) x10 x11 x12 x13 (wz (ds_strstart X)) x15 (wz flush) x17 x18 x19 x20 x21
                                x22 (wz (gsh (dl_As L))) x24 (wz SHB) (wz (dl_As L + 5928)) x27 x28 x29 x30 x31) F (wz STA_FIN) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

Lemma glue_hw2 : forall (T : TSet) (Σc : rts RT) (k : Z) (Y : deflate_state),
  0 <= ds_high_water Y < 2^64 -> 0 <= ds_strstart Y < 2^32 ->
  KFIN T Σc k (hw_st Y) -> KHW2 T Σc k Y.
Proof using ONO IO BEL LAY SPH LOS LO MST AF.
  intros T Σc k Y RHW RSS HK. unfold KHW2. intros until c. intros SINV Hc. sinv_open SINV.
  pose proof LO as LO'. unfold ZA_STO_STACK, RT_STACK in LO'.
  pose proof (stoA_hw2 RT AF Σc L flush used0 inp rest0 lo sp_ gp TP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ltac:(lia) LOS SPH LAY BEL IO LV m Y
                x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 (wz (gsh (dl_As L))) (wz (dl_As L + 5928)) x27 x28 x29 x30 x31 F fc m j176 j208 j216 j224 j232 zp1 zp2 zp3 zresv AM W0 RHW RSS) as W.
  walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (m1 & y10 & y11 & -> & W1) & Hc1'). clear Hc1.
  pose proof (SINVS_of_WINVS RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W1) as SINV1.
  unfold KFIN in HK. replace (wz (ds_strstart Y)) with (wz (ds_strstart (hw_st Y))) in Hc1' by (destruct (hw_st_facts Y) as (E & _); rewrite E; reflexivity).
  eapply HK; [exact SINV1| exact Hc1'].
Qed.

Lemma glue_fill : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  let have := ds_window_size X - ds_strstart X in
  so_inv X -> ds_w_size X = 32768 -> cs_avail_in (ds_strm X) < 2^31 ->
  KFILLJ T Σc k (fst (st_slide3 X have)) (snd (st_slide3 X have)) ->
  KFILL T Σc k X.
Proof using ONO INO AL IO BEL LAY SPH LOS LO MST FDO MCPY AF.
  intros T Σc k X have HVX WS RAI HK. unfold KFILL. intros until c. intros SINV Hc. sinv_open SINV.
  pose proof LO as LO'. unfold ZA_STO_STACK, RT_STACK in LO'. pose proof BEL as BEL'. below_openA BEL'.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  assert (EU : bv_unsigned (wz (sp_ + -320)) = sp_ + -320) by (apply unsigned_lit; lia).
  pose proof (vi_str _ HVX) as Vstr. pose proof (vi_bs _ HVX) as Vbs. pose proof (vi_wsz _ HVX) as Vwsz. pose proof (vi_ins _ HVX) as Vins.
  pose proof (vi_mat _ HVX) as Vmat. pose proof (vi_ai _ HVX) as Vai. rewrite WS in Vstr, Vwsz, Vins.
  pose proof (stoA_fillA RT AF Σc L flush used0 inp rest0 lo sp_ gp TP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ltac:(lia) LOS SPH LAY BEL IO LV m X
                x1 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 (wz (gsh (dl_As L + 5952))) x19 x20 (wz (dl_As L + 5952)) x22 x24 x28 x29 x30 x31 F fc m j176 j208 j216 j224 j232 zp1 zp2 zp3 zresv AM W0
                WS ltac:(lia) Vbs ltac:(lia) ltac:(lia)) as W.
  cbv zeta in W. fold have in W.
  walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (m1 & CASES) & Hc1'). clear Hc1.
  destruct CASES as [(SC & W1 & y10 & y12 & y13 & ->)|(SC & W1 & y13 & ->)].
  -
    rewrite (st_slide3_false X have SC) in HK. cbn [fst snd] in HK.
    pose proof (SINVS_of_WINVS RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W1) as SINV1.
    unfold KFILLJ in HK. eapply HK; [exact SINV1| exact Hc1'].
  -
    rewrite (st_slide3_true X have SC) in HK. cbv zeta in HK. cbn [fst snd] in HK. rewrite WS in HK.
    rewrite (wrap32_mod (have + 32768)), (Z.mod_small (have + 32768)) in HK by lia.
    set (n1 := ds_strstart X - 32768) in *.
    set (X1 := set_block_start (set_strstart X n1) (ds_block_start X - 32768)) in *.
    assert (Rn1 : 0 <= n1 <= 32768) by (subst n1; apply Bool.andb_true_iff in SC; destruct SC as [_ SC2]; apply Z.leb_le in SC2; lia).
    pose proof (SINVS_of_WINVS RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W1) as SINV1.
    clear AM W0 SAME ENV PRES WMe FR ST ZS OUT ROOM DIN LV LOW W1.
    sinv_open SINV1.
    pose proof ENV as [ARTm MIm STKm _ TOP _ _ _ HOME ZSHm _ LIBm]. unfold USTACK_TOP in TOP.
    pose proof SAME as (EL & EF & _ & _).
    pose proof ST as STd. open_DST STd. open_win Gwin.
    assert (LW1 : arr_len (ds_window X1) = 65536) by (exact (ln_win _ LENS)).
    pose proof (u8arr_sub_bytes asegs m1 (dl_Aw L) _ (Z.to_nat 32768) (Z.to_nat n1) Gwin ltac:(rewrite av8_length; lia)) as SRC.
    replace (dl_Aw L + Z.of_nat (Z.to_nat 32768)) with (dl_Aw L + 32768) in SRC by lia.
    set (src := firstn (Z.to_nat n1) (skipn (Z.to_nat 32768) (av8 (ds_window X1) 65536))) in *.
    assert (LBZ : Z.of_nat (length src) = n1) by (subst src; rewrite length_firstn, length_skipn, av8_length; lia).
    clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY0.
    assert (INw : In (dl_Aw L, 65536) (rt_live RT Σc)) by (apply LV; do 3 right; left; reflexivity).
    apply (MCPY Σc PMc (wz STA_MC7_RA) (wz (sp_ + -320)) gp TP x5 x6 x7 x8 (wz (dl_As L + 96))
             (wz (dl_Aw L)) (wz (dl_Aw L + 32768)) (wz n1) y13 x14 x15 x16 x17 (wz (gsh (dl_As L + 5952))) x19 (wz have) (wz (dl_As L + 5952))
             x22 (wz (gsh (dl_As L))) x24 (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) x28 x29 x30 x31 F fc m1
             (dl_Aw L) (dl_Aw L + 32768) src lo FDO MST).
    + reflexivity.
    + reflexivity.
    + rewrite LBZ. reflexivity.
    + lia.
    + lia.
    + rewrite LBZ. lia.
    + exact SRC.
    + rewrite LBZ. exact (checked_src_live RT AF Σc m1 (wz (sp_ + -320)) lo (dl_Aw L) 65536 (dl_Aw L + 32768) n1 ARTm INw ltac:(lia) ltac:(lia) LOW).
    + rewrite LBZ. exact (checked_dst_live RT AF Σc m1 (wz (sp_ + -320)) (dl_Aw L) 65536 (dl_Aw L) n1 ARTm INw ltac:(lia) ltac:(lia) ltac:(lia)).
    + rewrite LBZ. lia.
    + exact ARTm.
    + exact MIm.
    + unfold call_ok. rewrite EU. split; [exact STKm|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      replace (sp_ + -320) with (sp_ + (-20) * 16) by lia. rewrite Z_mod_plus_full. exact AL.
    + unfold STA_MC7_RA, e_asan_memcpy in Hc1' |- *. exact Hc1'.
    + intros c3 Hc3. clear Hc1'.
      destruct (ASTA_unpack RT Σc _ _ c3 Hc3) as (ms3 & (m3 & RS3 & RA3 & PRES3 & BS3) & Hc3'). clear Hc3.
      destruct RS3 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F3 & ->).
      rewrite EU in RA3, PRES3. rewrite LBZ in PRES3. unfold STA_MC7_RA in Hc3'. rewrite (ret_pc_even 0x9307c) in Hc3' by lia.
      pose proof RA3 as (ART3 & MI3 & WM3 & STK3).
      assert (PRES3' : rt_pres_ex (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -320) (dl_Aw L + 0) n1 m1 m3) by (rewrite Z.add_0_r; exact PRES3).
      assert (BS3' : bytes_at asegs m3 (dl_Aw L + 0) src) by (rewrite Z.add_0_r; exact BS3).
      destruct (SINVS_icpt_win RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LO LOS SPH LAY BEL IO INO ONO
                  Σc k X1 m1 m3 _ _ _ _ _ zp1 zp2 zp3 zresv src 0 n1 SINV1 RA3 PRES3' BS3' LBZ ltac:(lia) ltac:(lia) ltac:(lia) LW1)
        as (ENV3 & PR3 & WMe3 & FR3 & ZS3 & OUT3 & DIN3 & AGs & AGp & AGh & AGb & WIN3 & AM3).
      change (Z.to_nat 0) with 0%nat in WIN3. cbn [firstn app Nat.add] in WIN3. subst src.
      rewrite <- (P.Z_fw_slide.av8_blit_down (ds_window X1) 65536 32768 n1) in WIN3 by lia.
      pose proof (DST_rewindow m1 m3 L X1 _ ST AGs AGp AGh AGb WIN3 ltac:(rewrite arr_len_blit; reflexivity)) as DST3.
      rewrite arr_blit_upd in DST3.
      set (X2 := set_window X1 (arr_upd (ds_window X1) 0 (arr_slice (ds_window X1) 32768 n1))) in *.
      pose proof (io_no _ _ _ _ _ _ IO) as NO0. pose proof (io_img _ _ _ _ _ _ IO) as IMG. pose proof (io_os _ _ _ _ _ _ IO) as SEPos. pose proof (io_ob _ _ _ _ _ _ IO) as SEPob. pose proof (io_oS _ _ _ _ _ _ IO) as SEPoS. pose proof (io_zo _ _ _ _ _ _ IO) as SEPzo. unfold apart in SEPos, SEPob, SEPoS. unfold sh_apart in SEPzo.
      pose proof (la_zs _ _ LAY) as Qzs. pose proof (la_zS _ _ LAY) as QzS. pose proof (la_Ss _ _ LAY) as QSs. unfold sh_apart, apart in Qzs, QzS, QSs.
      pose proof (la_sw _ _ LAY) as Qsw. unfold apart in Qsw.
      pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
      assert (AM3' : forall m', munch [(dl_As L + 5881, dl_As L + 5968)] m3 m' -> wmono asegs m3 m' -> ART RT Σc m').
      { intros m' MU WM. apply AM3; [| exact WM]. eapply munch_weaken; [| exact MU]. unfold sub_fp, slow_W. cbn [outside]. intros x Hx.
        destruct Hx as (_ & _ & H3 & _). refine (conj _ I). clear - H3. lia. }
      pose proof DST3 as D3. open_DST D3. destruct GA as (hA1 & hA2 & hA3 & hA4 & hA5 & GA). open_D GD.

      pose proof (stoA_slideB RT AF Σc L flush used0 lo sp_ gp TP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ltac:(lia) LOS SPH LAY BEL LV X2 have
                    u0 u1 u2 x8 (wz (dl_Aw L)) b1 b2 b3 b4 b5 b6 b7 (wz (gsh (dl_As L + 5952))) x19 (wz (dl_As L + 5952)) x22 x24 u3 u4 u5 u6 F3 fc m3 j176 j208 j216 j224 j232 hA1 hA2 hA3 hA4 hA5 hD0 hD1 hD2 hD3 hD4
                    ltac:(subst X2 X1; dsred; exact WS) ltac:(subst X2 X1 n1; dsred; lia) ltac:(subst X2 X1; dsred; lia) ltac:(subst X2 X1; dsred; lia) ltac:(subst have; lia)
                    MI3 AM3' FR3 GA GD) as W2.
      walk_cps W2 c3 Hc3' Σc MST. intros c4 Hc4. clear Hc3'.
      destruct (ASTA_unpack RT Σc _ _ c4 Hc4) as (ms4 & (m4 & y1 & y5 & y6 & y7 & w10 & w11 & w12 & w13 & w14 & w15 & w16 & w17 & y28 & y29 & y30 & y31 & ->
                                                   & MU4 & WM4 & MI4 & FR4 & GA4 & GD4) & Hc4'). clear Hc4.
      assert (SINV4 : SI Σc k (sl_fix X2) m4 j176 j208 j216 j224 j232 zp1 zp2 zp3 zresv).
      { rewrite (P.Zg_sto_used.sl_fix_dec X2).
        assert (STK4 : stk asegs m4 lo (sp_ + -320)) by (apply (stk_transport_disjoint asegs _ m3 m4 lo (sp_ + -320) STK3 MU4 WM4); cbn [disjoint_from]; lia).
        split; [exact SAME|]. split.
        { apply (denvA_ret RT AF Σc Σc m3 m4 L (sp_ + -320) lo 0 [(dl_As L + 5881, dl_As L + 5968)] ENV3 ltac:(lia)).
          - split; [exact (AM3' m4 MU4 WM4)| split; [exact MI4| split; [exact WM4| exact STK4]]].
          - split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity|]; lia]]].
          - intros a Ha Ho. apply MU4. exact Ho.
          - intros x Hx. cbn [outside]. clear - Hx Qzs SR. lia.
          - intros x Hx. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. clear Hx.
            pose proof (la_s _ _ LAY) as (_ & _ & _ & Is). cbn [di_top haI] in Is, RS. unfold ZA_SEGTOP in *. clear - Rx Is RS. cbn [outside]. lia. }
        split.
        { intros a Ha Ho. rewrite (MU4 a); [exact (PR3 a Ha Ho)|]. unfold slow_W in Ho. cbn [outside] in Ho |- *.
          destruct Ho as (_ & _ & HAs & _). refine (conj _ I). clear - HAs. lia. }
        split; [exact (wmono_trans _ _ _ _ WMe3 WM4)|].
        split; [exact FR4|].
        split.
        { pose proof (la_sw _ _ LAY) as Q1. pose proof (la_sp _ _ LAY) as Q2. pose proof (la_sh _ _ LAY) as Q3. pose proof (la_sb _ _ LAY) as Q4. unfold apart in Q1, Q2, Q3, Q4.
          clear - GB GC Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY0 MU4 GA4 GD4 Q1 Q2 Q3 Q4.
          tr_groupsA MU4.
          constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells in GA4 |- *; dsred; dsred_in GA4; exact GA4| exact GB| exact GC| exists hD0, hD1, hD2, hD3, hD4; exact GD4
                       | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| unfold dwin in Gwin |- *; dsred; dsred_in Gwin; exact Gwin| exact Gprev| exact Ghead| exact Gpend
                       | P.Z_slow_kit.close_lens_set LENS| exact LAY0]. }
        split.
        { dsred. apply (rw_cells_transport asegs _ m3 m4 _ _ ltac:(subst X2 X1; dsred_in ZS3; exact ZS3) MU4 WM4). unfold zs_call_cells, zs_priv_cells. cbn [disjoint_from cells_size csize Nat.add app length]. lia. }
        split.
        { unfold dout in OUT3 |- *. dsred. subst X2 X1. dsred_in OUT3. apply (u8arr_agree asegs m3 m4 _ _ OUT3). rewrite (outv_length rest0 (ds_strm X) ltac:(dsred_in ROOM; exact (unbox _ ROOM))).
          apply (agree_iv_of_munch _ m3 m4 _ _ MU4); [lia| lia| cbn [disjoint_from]; clear - NO0 SEPos LO' Bs; lia]. }
        split; [dsred; subst X2 X1; dsred_in ROOM; exact ROOM|].
        unfold din in DIN3 |- *. apply (bytes_at_agree asegs m3 m4 _ _ DIN3). rewrite zb8_length. fold (zlength inp).
        destruct INO as [E0|INn]; [rewrite E0; intros a Ha; unfold zlength in Ha; cbn in Ha; lia|].
        destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
        pose proof (io_is _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as SEPis. pose proof (io_ni _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as NI0. unfold apart in SEPis.
        eapply agree_iv_munch; [exact MU4| lia| lia|]. cbn [disjoint_from]. clear - SEPis NI0. unfold io_low in NI0. lia. }
      unfold KFILLJ in HK.
      eapply HK; [exact SINV4| exact Hc4'].
Qed.

Lemma glue_fillj : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) (h : Z),
  let n := fmin h (cs_avail_in (ds_strm X)) in
  P.Z_defl_iface.din_tie inp X -> so_inv X -> ds_w_size X = 32768 -> cs_avail_in (ds_strm X) < 2^31 ->
  cs_next_in (ds_strm X) + cs_avail_in (ds_strm X) <= zlength inp ->
  0 <= h -> ds_strstart X + h <= 65536 ->
  KHW2 T Σc k (st_fillw X n) ->
  KFILLJ T Σc k X h.
Proof using ONO INO AL IO BEL LAY SPH LOS LO MST FDO ADL MCPY AF.
  intros T Σc k X h n TIE HVX WS RAI RINL RH RHS HK. unfold KFILLJ. intros until c. intros SINV Hc. sinv_open SINV.
  pose proof LO as LO'. unfold ZA_STO_STACK, RT_STACK in LO'. pose proof BEL as BEL'. below_openA BEL'.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  assert (EU : bv_unsigned (wz (sp_ + -320)) = sp_ + -320) by (apply unsigned_lit; lia).
  pose proof (vi_str _ HVX) as Vstr. pose proof (vi_bs _ HVX) as Vbs. pose proof (vi_ins _ HVX) as Vins. pose proof (vi_hw _ HVX) as Vhw.
  pose proof (vi_ni _ HVX) as Vni. pose proof (vi_ai _ HVX) as Vai. pose proof (vi_mat _ HVX) as Vmat. rewrite WS in Vstr, Vins.
  assert (RN : 0 <= n <= h /\ n <= cs_avail_in (ds_strm X)) by (subst n; apply fmin_range; lia).
  pose proof (stoA_fillj RT AF Σc L flush used0 inp rest0 lo sp_ gp TP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ltac:(lia) LOS SPH LAY BEL IO LV m X h
                x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x22 x24 x28 x29 x30 x31 F fc m j176 j208 j216 j224 j232 zp1 zp2 zp3 zresv AM W0
                RH RHS ltac:(lia) ltac:(lia) Vni) as W.
  cbv zeta in W. fold n in W.
  walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (m1 & CASES) & Hc1'). clear Hc1.
  destruct CASES as [(N0 & W1 & y10 & y11 & y12 & ->)|(NP & W1 & y13 & ->)].
  -
    rewrite N0, st_fillw_0 in HK.
    pose proof (SINVS_of_WINVS RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W1) as SINV1.
    unfold KHW2 in HK. eapply HK; [exact SINV1| exact Hc1'].
  -
    set (Xa := set_strm X (cset_avail_in (ds_strm X) (cs_avail_in (ds_strm X) - n))) in *.
    set (l := arr_slice (arr_of_list inp) (cs_next_in (ds_strm X)) n).
    pose proof (SINVS_of_WINVS RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W1) as SINV1.
    clear AM W0 SAME ENV PRES WMe FR ST ZS OUT ROOM DIN LV LOW W1.
    sinv_open SINV1.
    pose proof ENV as [ARTm MIm STKm _ TOP _ _ _ HOME ZSHm _ LIBm]. unfold USTACK_TOP in TOP.
    pose proof SAME as (EL & EF & _ & _).
    assert (Ll : length l = Z.to_nat n) by (subst l; apply P.Z_dkit.arr_slice_length').
    assert (LBZ : Z.of_nat (length (zb8 l)) = n) by (rewrite zb8_length, Ll; lia).
    pose proof (din_bytesA m1 L inp (cs_next_in (ds_strm X)) n DIN ltac:(lia) ltac:(lia) ltac:(lia)) as SRC. fold l in SRC.
    assert (NEI : inp <> []) by (intros E; rewrite E in RINL; unfold zlength in RINL; cbn in RINL; lia).
    (* gzio: the input is a live chunk, or on the client's stack at or above sp (the deflate input widening) *)
    assert (CHK : checked_src RT Σc m1 (wz (sp_ + -320)) lo (dl_NI L + cs_next_in (ds_strm X)) n).
    { pose proof SAME as (_ & _ & ESp & EVs & _).
      destruct INO as [E|[(pi & ki & INi & Q1 & Q2)|(K1 & K2 & K3)]]; [exact (False_ind _ (NEI E))| |].
      - rewrite <- EL in INi.
        exact (checked_src_live RT AF Σc m1 (wz (sp_ + -320)) lo pi ki (dl_NI L + cs_next_in (ds_strm X)) n ARTm INi ltac:(lia)
                 ltac:(unfold zlength in *; lia) LOW).
      - apply checked_src_stk; [lia| unfold zlength in *; lia| rewrite EU; lia|].
        apply (acc_sub asegs m1 (dl_NI L) (zlength inp) _ n (K3 Σc m1 ARTm EVs ESp)); unfold zlength in *; lia. }
    assert (INw : In (dl_Aw L, 65536) (rt_live RT Σc)) by (apply LV; do 3 right; left; reflexivity).
    pose proof ST as STd. open_DST STd. assert (LW1 : arr_len (ds_window Xa) = 65536) by (exact (ln_win _ LENS)).
    pose proof Gwin as Gwin1. clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY0.
    apply (MCPY Σc PMc (wz STA_MC8_RA) (wz (sp_ + -320)) gp TP x5 x6 x7 (wz (dl_Aw L + ds_strstart X)) (wz (gsh (dl_S L)))
             (wz (dl_Aw L + ds_strstart X)) (wz (dl_NI L + cs_next_in (ds_strm X))) (wz n) y13 x14 x15 x16 x17 (wz (gsh (dl_As L + 5952))) x19 (wz n) (wz (dl_As L + 5952)) (wz n)
             (wz (gsh (dl_As L))) (wz (dl_As L)) (wz SHB) (wz (dl_As L + 5928)) (wz (dl_S L)) x28 x29 x30 x31 F fc m1
             (dl_Aw L + ds_strstart X) (dl_NI L + cs_next_in (ds_strm X)) (zb8 l) lo FDO MST).
    + reflexivity.
    + reflexivity.
    + rewrite LBZ. reflexivity.
    + lia.
    + pose proof (io_ni0 _ _ _ _ _ _ IO). lia.
    + lia.
    + exact SRC.
    + rewrite LBZ. exact CHK.
    + rewrite LBZ. exact (checked_dst_live RT AF Σc m1 (wz (sp_ + -320)) (dl_Aw L) 65536 (dl_Aw L + ds_strstart X) n ARTm INw ltac:(lia) ltac:(lia) ltac:(lia)).
    + rewrite LBZ. pose proof (io_iw0 _ _ _ _ _ _ IO) as SEPiw. unfold apart in SEPiw. unfold zlength in SEPiw, RINL. clear - SEPiw RINL RN NP Vni RHS Vbs. lia.
    + exact ARTm.
    + exact MIm.
    + unfold call_ok. rewrite EU. split; [exact STKm|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      replace (sp_ + -320) with (sp_ + (-20) * 16) by lia. rewrite Z_mod_plus_full. exact AL.
    + unfold STA_MC8_RA, e_asan_memcpy in Hc1' |- *. exact Hc1'.
    + intros c3 Hc3. clear Hc1'.
      destruct (ASTA_unpack RT Σc _ _ c3 Hc3) as (ms3 & (m3 & RS3 & RA3 & PRES3 & BS3) & Hc3'). clear Hc3.
      destruct RS3 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F3 & ->).
      rewrite EU in RA3, PRES3. rewrite LBZ in PRES3. unfold STA_MC8_RA in Hc3'. rewrite (ret_pc_even 0x93190) in Hc3' by lia.
      pose proof RA3 as (ART3 & MI3 & WM3 & STK3).
      destruct (SINVS_icpt_win RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LO LOS SPH LAY BEL IO
                  INO ONO
                  Σc k Xa m1 m3 _ _ _ _ _ zp1 zp2 zp3 zresv (zb8 l) (ds_strstart X) n SINV1 RA3 PRES3 BS3 LBZ ltac:(lia) ltac:(lia) ltac:(lia) LW1)
        as (ENV3 & PR3 & WMe3 & FR3 & ZS3 & OUT3 & DIN3 & AGs & AGp & AGh & AGb & WIN3 & AM3).

      unfold zb8 in WIN3. unfold l in WIN3.
      rewrite (P.Z_tr_kit.av8_blit' (ds_window Xa) (arr_of_list inp) 65536 (ds_strstart X) (cs_next_in (ds_strm X)) n) in WIN3 by lia.
      pose proof (DST_rewindow m1 m3 L Xa _ ST AGs AGp AGh AGb WIN3 ltac:(rewrite arr_len_blit; reflexivity)) as DST3.
      rewrite arr_blit_upd in DST3. fold l in DST3.
      pose proof (io_no _ _ _ _ _ _ IO) as NO0. pose proof (io_img _ _ _ _ _ _ IO) as IMG. pose proof (io_os _ _ _ _ _ _ IO) as SEPos. pose proof (io_ob _ _ _ _ _ _ IO) as SEPob. pose proof (io_oS _ _ _ _ _ _ IO) as SEPoS. pose proof (io_zo _ _ _ _ _ _ IO) as SEPzo. unfold apart in SEPos, SEPob, SEPoS. unfold sh_apart in SEPzo.
      pose proof (la_zs _ _ LAY) as Qzs. pose proof (la_zS _ _ LAY) as QzS. pose proof (la_Ss _ _ LAY) as QSs. unfold sh_apart, apart in Qzs, QzS, QSs.
      pose proof (la_sw _ _ LAY) as Qsw. pose proof (la_Sw _ _ LAY) as QSw. unfold apart in Qsw, QSw.
      pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
      assert (AM3' : forall m', munch [(lo, sp_ + -320); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] m3 m' -> wmono asegs m3 m' -> ART RT Σc m').
      { intros m' MU WM. apply AM3; [| exact WM]. eapply munch_weaken; [| exact MU]. unfold sub_fp, slow_W. cbn [outside]. intros x Hx.
        destruct Hx as (H1 & H2 & H3 & _). refine (conj _ (conj H2 (conj _ (conj _ I)))); clear - H1 H3; lia. }
      pose proof DST3 as D3. open_DST D3. destruct GA as (hA1 & hA2 & hA3 & hA4 & hA5 & GA). open_D GD.
      change (dsA_cells L (set_window Xa (arr_upd (ds_window Xa) (ds_strstart X) l)) hA1 hA2 hA3 hA4 hA5) with (dsA_cells L X hA1 hA2 hA3 hA4 hA5) in GA.
      change (dsD_cells L (set_window Xa (arr_upd (ds_window Xa) (ds_strstart X) l)) hD0 hD1 hD2 hD3 hD4) with (dsD_cells L X hD0 hD1 hD2 hD3 hD4) in GD.
      pose proof (de_zsh _ _ _ _ _ _ ENV3) as ZSH3.
      destruct (af_acc_live RT AF Σc m3 (dl_Aw L) 65536 ART3 INw) as [_ ACCw].
      pose proof (acc_sub asegs m3 (dl_Aw L) 65536 (dl_Aw L + ds_strstart X) n ACCw ltac:(lia) ltac:(lia)) as ACC.

      pose proof (stoA_read2B RT AF ADL Σc L flush used0 inp rest0 lo sp_ gp TP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ltac:(lia) LOS SPH LAY BEL IO LV LOW X n TIE HVX WS ltac:(lia) ltac:(lia) ltac:(lia)
                    u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 x19 u3 u4 u5 u6 F3 fc m3 j176 j208 j216 j224 j232 zp1 zp2 zp3 zresv hA1 hA2 hA3 hA4 hA5 hD0 hD1 hD2 hD3 hD4
                    MI3 STK3 AM3' FR3 ZS3 ZSH3 GA GD BS3 ACC) as W2.
      fold l in W2.
      walk_cps W2 c3 Hc3' Σc MST. intros c4 Hc4. clear Hc3'.
      destruct (ASTA_unpack RT Σc _ _ c4 Hc4) as (ms4 & (m4 & F4 & fc4 & y1 & y5 & y6 & y7 & y8 & y9 & w10 & w11 & w12 & w13 & w14 & w15 & w16 & w17 & w19 & w20 & w22 & y28 & y29 & y30 & y31 & ->
                                                   & MU4 & WM4 & MI4 & STK4 & FR4 & ZS4 & ZSH4 & (k1 & k2 & k3 & k4 & k5 & GA4) & (e0 & e1 & e2 & ee3 & ee4 & GD4)) & Hc4'). clear Hc4.
      assert (RNp : 0 < n <= cs_avail_in (ds_strm X)) by lia.
      assert (SINV4 : SI Σc k (st_fillw X n) m4 j176 j208 j216 j224 j232 zp1 zp2 zp3 zresv).
      { split; [exact SAME|]. split.
        { apply (denvA_ret RT AF Σc Σc m3 m4 L (sp_ + -320) lo 0 [(lo, sp_ + -320); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] ENV3 ltac:(lia)).
          - split; [exact (AM3' m4 MU4 WM4)| split; [exact MI4| split; [exact WM4| exact STK4]]].
          - split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity|]; lia]]].
          - intros a Ha Ho. apply MU4. exact Ho.
          - intros x Hx. cbn [outside]. clear - Hx Qzs QzS SR LOS LO'. lia.
          - intros x Hx. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. clear Hx.
            pose proof (la_s _ _ LAY) as (_ & _ & _ & Is). cbn [di_top haI] in Is, RS. unfold ZA_SEGTOP in *. clear - Rx Is RS LOS. cbn [outside]. lia. }
        split.
        { intros a Ha Ho. rewrite (MU4 a); [exact (PR3 a Ha Ho)|]. unfold slow_W in Ho. cbn [outside] in Ho |- *.
          destruct Ho as (H1 & H2 & H3 & _). refine (conj _ (conj H2 (conj _ (conj _ I)))); clear - H1 H3; lia. }
        split; [exact (wmono_trans _ _ _ _ WMe3 WM4)|].
        split; [exact FR4|].
        split.
        { pose proof (la_sw _ _ LAY) as Q5. pose proof (la_sp _ _ LAY) as Q6. pose proof (la_sh _ _ LAY) as Q7. pose proof (la_sb _ _ LAY) as Q8. unfold apart in Q5, Q6, Q7, Q8.
          pose proof BEL as B9. unfold dlay_below in B9.
          clear - GB GC Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY0 MU4 GA4 GD4 Q5 Q6 Q7 Q8 B9 RNp TIE.
          tr_groupsA MU4.
          rewrite (st_fillw_eq X X n eq_refl RNp) in GA4, GD4 |- *. unfold st_rbw, rbw_mid in GA4, GD4 |- *. cbv zeta in GA4, GD4 |- *.
          destruct TIE as [TIE1 _]. rewrite TIE1 in GA4, GD4 |- *. fold l in GA4, GD4 |- *.
          destruct (ds_wrap X =? 1); [| destruct (ds_wrap X =? 2)];
          (constructor; [exists k1, k2, k3, k4, k5; exact GA4| exact GB| exact GC| exists e0, e1, e2, ee3, ee4; exact GD4
                       | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| unfold dwin in Gwin |- *; dsred; dsred_in Gwin; exact Gwin| exact Gprev| exact Ghead| exact Gpend
                       | P.Z_slow_kit.close_lens_set LENS| exact LAY0]). }
        split; [exact ZS4|].
        split.
        { unfold dout in OUT3 |- *.
          assert (EO1 : outv rest0 (ds_strm (st_fillw X n)) = outv rest0 (ds_strm X)) by (unfold outv; rewrite (st_fillw_out X n RNp); reflexivity).
          assert (EO2 : outv rest0 (ds_strm Xa) = outv rest0 (ds_strm X)) by (subst Xa; unfold outv; dsred; reflexivity).
          rewrite EO1. rewrite EO2 in OUT3. pose proof (unbox _ ROOM) as RM. subst Xa. dsred_in RM.
          apply (u8arr_agree asegs m3 m4 _ _ OUT3). rewrite (outv_length rest0 (ds_strm X) RM).
          apply (agree_iv_of_munch _ m3 m4 _ _ MU4); [lia| lia| cbn [disjoint_from]; clear - NO0 SEPos SEPoS LO' Bs RM; lia]. }
        split; [rewrite (st_fillw_out X n RNp); subst Xa; dsred_in ROOM; exact ROOM|].
        unfold din in DIN3 |- *. apply (bytes_at_agree asegs m3 m4 _ _ DIN3). rewrite zb8_length. fold (zlength inp).
        destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
        pose proof (io_is _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as SEPis. pose proof (io_iS _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as SEPiS. pose proof (io_ni _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as NI0. pose proof (io_io _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as SEPio. unfold apart in SEPis, SEPiS, SEPio.
        eapply agree_iv_munch; [exact MU4| lia| lia|]. cbn [disjoint_from]. clear - SEPis SEPiS NI0 SEPio LO' Blh BS. unfold io_low in NI0. unfold zlength in *. lia. }
      unfold KHW2 in HK.
      eapply HK; [exact SINV4| exact Hc4'].
Qed.
End TRF.
