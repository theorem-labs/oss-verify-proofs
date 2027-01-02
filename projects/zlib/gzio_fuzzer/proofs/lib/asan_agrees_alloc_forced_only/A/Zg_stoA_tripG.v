(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/X_close.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 260 of its 277 lines of code are new or changed and 244 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/Zg_stoA_tripG.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit Z_dkit Z_tr_kit Z_fw_slide Zg_sto_head Zg_sto_emit Zg_sto_model Zg_sto_rdo Zg_sto_ole Zg_sto_used Zg_sto_fill Zg_sto_fin.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk SendModel FillWinModel DeflateSafe RefDeflFast1 RefDeflFastM RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8 RefDeflStored9 RefDeflStored1 RefDeflSafeS BitsModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_defl_iface D_rlkit Z_flushpendA2 Z_fwA Z_slowA_pass
     Zg_defl_ifaceA Zg_stoA_defs Zg_stoA_kit Zg_stoA_kit2 Zg_stoA_head Zg_stoA_emit Zg_stoA_emit2 Zg_stoA_copy Zg_stoA_rdo Zg_stoA_trip Zg_stoA_trip2 Zg_stoA_trip3 Zg_stoA_trip4 Zg_stoA_used Zg_stoA_fill Zg_stoA_fill2 Zg_stoA_tripF Zg_stoA_fin Zg_stoA_fin2 Zg_stoA_epi.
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
Section TRG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TSB : tr_stored_block_cpsAg RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
Hypothesis MCPY : memcpy_icontract RT e_asan_memcpy.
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
Local Notation SKSret' := (SKSret RT Σ0 PMc L flush used0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation KFIN' := (KFIN RT Σ0 PMc L flush used0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation TP := (wz TP_A).
Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.
Local Ltac sinv_open SINV :=
  pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN);
  pose proof (de_live _ _ _ _ _ _ ENV) as LV; pose proof (de_low _ _ _ _ _ _ ENV) as LOW;
  pose proof (SINVS_AM RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH ONO _ _ _ _ _ _ _ _ _ _ _ _ _ SINV) as AM;
  pose proof (WINVS_refl RT Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me _ _ _ _ _ _ _ _ _ _ _ _ _ SINV) as W0.

Definition KTSB2 (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) (len last left : Z) : Prop :=
  forall (y5 y6 y7 y14 y15 y16 y17 x18 x19 x20 x21 x24 x27 y28 y29 y30 y31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (j176 j208 j216 j224 j232 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m j176 j208 j216 j224 j232 zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR (wz STA_TSB2_RA) (wz (sp_ + -320)) gp TP y5 y6 y7 (wz len) (wz (dl_As L)) (wz (dl_As L)) (wz (dl_Aw L + ds_block_start X)) (wz len) (wz last) y14 y15 y16 y17
                                x18 x19 x20 x21 (wz last) (wz (gsh (dl_As L))) x24 (wz SHB) (wz (dl_As L + 5928)) x27 y28 y29 y30 y31)
                           F (wz ZA_TR_STORED_BLOCK_G) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

Definition KTSBR (T : TSet) (Σc : rts RT) (k : Z) (X1 : deflate_state) (len last : Z) : Prop :=
  forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (j176 j208 j216 j224 j232 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X1 m j176 j208 j216 j224 j232 zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR (wz STA_TSB2_RA) (wz (sp_ + -320)) gp TP x5 x6 x7 (wz len) (wz (dl_As L)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz last)
                                (wz (gsh (dl_As L))) x24 (wz SHB) (wz (dl_As L + 5928)) x27 x28 x29 x30 x31) F (wz STA_TSB2_RA) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

Lemma glue_finA : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  so_inv X -> ds_w_size X = 32768 -> ds_pending_buf_size X = 65536 -> cs_avail_in (ds_strm X) < 2^31 ->
  (fin_cond X flush = false -> SKSret' T Σc k 0 X) ->
  (fin_cond X flush = true -> KTSB2 T Σc k X (fin_len X) (fin_last X flush) (ds_strstart X - ds_block_start X)) ->
  KFIN' T Σc k X.
Proof using HFL ONO BEL LAY SPH LOS LO MST AF.
  intros T Σc k X HV WS PBS RAI HKN HKT. unfold KFIN. intros until c. intros SINV Hc. sinv_open SINV.
  pose proof LO as LO'. unfold ZA_STO_STACK, RT_STACK in LO'.
  pose proof (stoA_finA RT AF Σc L flush used0 rest0 lo sp_ gp TP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ltac:(lia) LOS SPH LAY BEL LV HFL m X HV WS PBS RAI
                x1 x5 x6 x7 x8 x10 x11 x12 x13 x15 x17 x18 x19 x20 x21 x22 x24 (wz (dl_As L + 5928)) x27 x28 x29 x30 x31 F fc m j176 j208 j216 j224 j232 zp1 zp2 zp3 zresv AM W0) as W.
  walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & CASES & Hc1'). clear Hc1.
  destruct CASES as [(FC & y1 & y5 & y6 & y7 & y8 & y9 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y19 & y20 & y21 & y22 & y23 & y24 & y25 & y26 & y27 & y28 & y29 & y30 & y31 & ->)
                    |(FC & y5 & y6 & y7 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & ->)].
  - specialize (HKN FC). unfold SKSret in HKN. eapply HKN; [exact SINV| exact Hc1'].
  - specialize (HKT FC). unfold KTSB2 in HKT. eapply HKT; [exact SINV| exact Hc1'].
Qed.

Lemma cut_tsb2 : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) (len last left : Z),
  BINV 65536 X -> ds_pending (tr_stored_block X (Some (ds_block_start X)) len last) <= 65536 ->
  0 <= ds_block_start X -> ds_block_start X + len <= 65536 -> 0 <= len <= 65535 -> 0 <= last <= 1 ->
  (forall Σ', KTSBR T Σ' (k + 0) (tr_stored_block X (Some (ds_block_start X)) len last) len last) ->
  KTSB2 T Σc k X len last left.
Proof using ONO INO AL IO BEL LAY SPH LOS LO MST FDO TSB AF.
  intros T Σc k X len last left BI RP1 RB0 RB1 RLEN RL HK. unfold KTSB2. intros until c. intros SINV Hc. sinv_open SINV.
  pose proof LO as LO'. unfold ZA_STO_STACK, RT_STACK in LO'. pose proof BEL as BEL'. below_openA BEL'.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  assert (EU : bv_unsigned (wz (sp_ + -320)) = sp_ + -320) by (apply unsigned_lit; lia).
  apply (TSB Σc PMc (wz STA_TSB2_RA) (wz (sp_ + -320)) gp TP y5 y6 y7 (wz len) (wz (dl_As L)) (wz (dl_As L)) (wz (dl_Aw L + ds_block_start X)) (wz len) (wz last) y14 y15 y16 y17
             x18 x19 x20 x21 (wz last) (wz (gsh (dl_As L))) x24 (wz SHB) (wz (dl_As L + 5928)) x27 y28 y29 y30 y31 F fc m L X (Some (ds_block_start X)) len last lo FDO MST eq_refl eq_refl).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact ST.
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZA_TSB_STACK_G, RT_STACK. lia.
  - exact BI.
  - exact RP1.
  - intros _ C. discriminate C.
  - cbn [fb_buf_ok]. lia.
  - lia.
  - exact RL.
  - exact Hc.
  - intros c2 (Σ' & Hc2 & SAME'). clear Hc.
    destruct (ASTA_unpack RT Σ' _ _ c2 Hc2) as (ms2 & (v & m1 & RST & RA & PRESc & ST1) & Hc2'). clear Hc2.
    destruct RST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F1 & fc1 & ->).
    rewrite EU in RA, PRESc. unfold STA_TSB2_RA in Hc2'. rewrite (ret_pc_even 0x93448) in Hc2' by lia.
    pose proof (sb_keep X (Some (ds_block_start X)) len last) as KK. cbv zeta in KK. destruct KK as (K1s & _).
    pose proof ENV as [_ _ _ _ TOP _ _ _ HOME _ _ _]. unfold USTACK_TOP in TOP.
    assert (ZS1 : rw_cells asegs m1 (dl_S L) (zs_call_cells haI L (ds_strm (tr_stored_block X (Some (ds_block_start X)) len last)) zp1 zp2 zp3 zresv)).
    { rewrite K1s. apply (rw_cells_agree asegs m m1 _ _ ZS).
      apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -320) x /\ outside [(lo, sp_ + -320); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + DS_PEND)] x) m m1);
        [intros a [Ha Ho]; exact (PRESc a Ha Ho)| lia| |].
      - unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app length]. lia.
      - intros x Hx. unfold zs_call_cells, zs_priv_cells in Hx. cbn [cells_size csize Nat.add app length] in Hx.
        pose proof (la_Ss _ _ LAY) as Q1. pose proof (la_Sb _ _ LAY) as Q2. unfold apart in Q1, Q2.
        split; [home_ac| cbn [outside]; lia]. }
    pose proof (SINVS_call RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO INO ONO Σc Σ' k 0 X _ m m1
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV RA SAME' PRESc
                  ltac:(intros x Hx; unfold slow_W in Hx; cbn [outside] in Hx |- *; destruct Hx as (H1 & H2 & H3 & _ & _ & _ & H7 & _);
                        refine (conj _ (conj H3 (conj H7 I))); clear - H1; lia)
                  ltac:(intros x Hx; cbn [outside]; clear - Hx LO' Bs Bb BS; repeat split; lia)
                  ltac:(intros x Hx; cbn [outside]; pose proof (io_no _ _ _ _ _ _ IO) as NO0; pose proof (io_os _ _ _ _ _ _ IO) as SEPos; pose proof (io_ob _ _ _ _ _ _ IO) as SEPob;
                        unfold apart in SEPos, SEPob; clear - Hx NO0 LO' SEPos SEPob; repeat split; lia)
                  ST1 ZS1 ltac:(rewrite K1s; reflexivity)) as SINV1.
    unfold KTSBR in HK.
    eapply (HK Σ'); [exact SINV1| exact Hc2'].
Qed.

Lemma glue_finB : forall (T : TSet) (Σc : rts RT) (k : Z) (X1 : deflate_state) (len last : Z),
  let X2 := set_block_start X1 (ds_block_start X1 + len) in let X3 := tr_flush_bits X2 in
  let X4 := (if fp_len X3 =? 0 then X3 else fp_tail X3 (fp_len X3)) in
  0 <= len <= 65535 -> 0 <= ds_block_start X1 /\ ds_block_start X1 + len <= 65536 -> 0 <= last <= 1 ->
  BINV 65536 X2 -> ds_pending X3 <= 65536 -> 0 <= ds_pending X3 /\ ds_pending X3 + 1 < 2^31 -> 0 <= ds_pending_out X3 /\ ds_pending_out X3 + fp_len X3 <= 65536 ->
  0 <= cs_avail_out (ds_strm X1) < 2^31 ->
  (length (cs_out_rev (ds_strm X4)) <= length rest0)%nat ->
  SKSret' T Σc k (last * 2) X4 ->
  KTSBR T Σc k X1 len last.
Proof using ONO INO AL IO BEL LAY SPH LOS LO MST FDO MCPY TRFB AF.
  intros T Σc k X1 len last X2 X3 X4 RLEN RBS1 RL BI2 RPB3 RP3 RPO3 RAO RM4 HK.
  unfold KTSBR. intros until c. intros SINV Hc. sinv_open SINV.
  pose proof LO as LO'. unfold ZA_STO_STACK, RT_STACK in LO'. pose proof BEL as BEL'. below_openA BEL'.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  assert (EU : bv_unsigned (wz (sp_ + -320)) = sp_ + -320) by (apply unsigned_lit; lia).
  pose proof (bits_keep X2) as KK3. cbv zeta in KK3. fold X3 in KK3. destruct KK3 as (K3s & _).
  assert (ES : ds_strm X3 = ds_strm X1) by (rewrite K3s; reflexivity).
  assert (RAO3 : 0 <= cs_avail_out (ds_strm X3) < 2^31) by (rewrite ES; exact RAO).

  pose proof (stoA_finB RT AF TRFB Σc L flush used0 inp rest0 lo sp_ gp TP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ltac:(lia) LOS SPH LAY BEL IO LV LOW m X1 len last RL BI2 RPB3 RP3 RPO3 RAO
                x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x27 x28 x29 x30 x31 F fc m j176 j208 j216 j224 j232 zp1 zp2 zp3 zresv AM W0) as W.
  walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (m1 & W1 & CASES) & Hc1'). clear Hc1.
  fold X2 X3 in W1.
  pose proof (SINVS_of_WINVS RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W1) as SINV1.
  clear AM W0 SAME ENV PRES WMe FR ST ZS OUT ROOM DIN LV LOW W1.
  fold X2 X3 in CASES.
  destruct CASES as [(F0 & z1 & z5 & z6 & z7 & z8 & z9 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z18 & z19 & z20 & z21 & z22 & z23 & z24 & z25 & z26 & z27 & z28 & z29 & z30 & z31 & ->)
                    |(FP & z5 & z6 & z7 & z13 & z14 & z15 & z16 & z17 & z27 & z28 & z29 & z30 & z31 & ->)].
  {
    subst X4. rewrite F0 in HK. change (0 =? 0) with true in HK. cbv iota in HK. unfold SKSret in HK.
    eapply HK; [exact SINV1| exact Hc1']. }

  subst X4. replace (fp_len X3 =? 0) with false in HK, RM4 by (symmetry; apply Z.eqb_neq; lia).
  set (flen := fp_len X3) in *.
  sinv_open SINV1.
  pose proof ENV as [ART2 MI2 STK2 LOW2 TOP2 _ _ LV2 HOME ZSH2 _ LIB2]. unfold USTACK_TOP in TOP2.
  pose proof SAME as (EL2 & EF2 & _ & _).
  assert (FL : 0 <= flen <= cs_avail_out (ds_strm X3) /\ flen <= ds_pending X3).
  { subst flen. unfold fp_len. rewrite wrap32_id by lia. destruct (Z.ltb_spec (cs_avail_out (ds_strm X3)) (ds_pending X3)); lia. }
  set (kk := length (cs_out_rev (ds_strm X3))) in *.
  set (sl := arr_slice (ds_pending_buf X3) (ds_pending_out X3) flen).
  pose proof ST as STd. open_DST STd. open_pend Gpend.
  pose proof (u8arr_sub_bytes asegs m1 (dl_Ab L) _ (Z.to_nat (ds_pending_out X3)) (Z.to_nat flen) Gpend ltac:(rewrite av8_length; lia)) as SRC.
  rewrite av8_slice in SRC by lia. rewrite Z2Nat.id in SRC by lia. fold sl in SRC. fold (zb8 sl) in SRC.
  assert (LBSl : length (zb8 sl) = Z.to_nat flen) by (unfold zb8; rewrite length_map; subst sl; apply P.Z_dkit.arr_slice_length').
  assert (LBZ : Z.of_nat (length (zb8 sl)) = flen) by (rewrite LBSl; lia).
  assert (KL : (kk + Z.to_nat flen <= length rest0)%nat).
  { pose proof RM4 as RM. unfold fp_tail in RM. cbv zeta in RM.
    destruct (ds_pending X3 - flen =? 0); dsred in RM; unfold cs_emit in RM; dsred in RM; rewrite rev_append_rev, length_app, length_rev, P.Z_dkit.arr_slice_length' in RM; lia. }
  assert (NE : rest0 <> []) by (intros E; rewrite E in KL; cbn in KL; lia).
  destruct ONO as [E|(p & pk & INp & P1 & P2)]; [exact (False_ind _ (NE E))|].
  pose proof INp as INp0. rewrite <- EL2 in INp.
  assert (INb : In (dl_Ab L, 65536) (rt_live RT Σc)) by (apply LV2; left; reflexivity).
  clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY0.
  apply (MCPY Σc PMc (wz STA_MC9_RA) (wz (sp_ + -320)) gp TP z5 z6 z7 (wz (dl_S L + 32)) (wz (dl_As L))
           (wz (dl_NO L + Z.of_nat kk)) (wz (dl_Ab L + ds_pending_out X3)) (wz flen) z13 z14 z15 z16 z17 (wz (dl_As L + 40)) (wz flen) (wz (gsh (dl_As L + 40))) (wz (dl_As L + 32))
           (wz last) (wz (dl_S L)) (wz (gsh (dl_S L + 32))) (wz (gsh (dl_As L + 32))) (wz SHB) z27 z28 z29 z30 z31 F fc m1
           (dl_NO L + Z.of_nat kk) (dl_Ab L + ds_pending_out X3) (zb8 sl) lo FDO MST).
  - reflexivity.
  - reflexivity.
  - rewrite LBZ. reflexivity.
  - pose proof (io_no _ _ _ _ _ _ IO). lia.
  - lia.
  - lia.
  - exact SRC.
  - rewrite LBZ. exact (checked_src_live RT AF Σc m1 (wz (sp_ + -320)) lo (dl_Ab L) 65536 (dl_Ab L + ds_pending_out X3) flen ART2 INb ltac:(lia) ltac:(lia) LOW2).
  - rewrite LBZ. exact (checked_dst_live RT AF Σc m1 (wz (sp_ + -320)) p pk (dl_NO L + Z.of_nat kk) flen ART2 INp ltac:(lia) ltac:(lia) ltac:(lia)).
  - rewrite LBZ. pose proof (io_ob _ _ _ _ _ _ IO) as SEPob. unfold apart in SEPob. lia.
  - exact ART2.
  - exact MI2.
  - unfold call_ok. rewrite EU. split; [exact STK2|]. split; [exact LOW2|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
    replace (sp_ + -320) with (sp_ + (-20) * 16) by lia. rewrite Z_mod_plus_full. exact AL.
  - unfold STA_MC9_RA, e_asan_memcpy in Hc1' |- *. exact Hc1'.
  - intros c3 Hc3. clear Hc1'.
    destruct (ASTA_unpack RT Σc _ _ c3 Hc3) as (ms3 & (m3 & RS3 & RA3 & PRES3 & BS3) & Hc3'). clear Hc3.
    destruct RS3 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F3 & ->).
    rewrite EU in RA3, PRES3. rewrite LBZ in PRES3. unfold STA_MC9_RA in Hc3'. rewrite (ret_pc_even 0x93504) in Hc3' by lia.
    pose proof RA3 as (ART3 & MI3 & WM3 & STK3).
    destruct (SINVS_icpt_out RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LO LOS SPH LAY BEL IO INO (or_intror (ex_intro _ p (ex_intro _ pk (conj INp0 (conj P1 P2)))))
                Σc k X3 m1 m3 _ _ _ _ _ zp1 zp2 zp3 zresv (zb8 sl) flen SINV1 RA3 PRES3 BS3 LBZ FP KL)
      as (ENV3 & PR3 & WMe3 & FR3 & DST3 & ZS3 & OUT3 & DIN3 & AM3).
    pose proof (io_no _ _ _ _ _ _ IO) as NO0. pose proof (io_img _ _ _ _ _ _ IO) as IMG. pose proof (io_os _ _ _ _ _ _ IO) as SEPos. pose proof (io_ob _ _ _ _ _ _ IO) as SEPob. pose proof (io_oS _ _ _ _ _ _ IO) as SEPoS. pose proof (io_zo _ _ _ _ _ _ IO) as SEPzo. unfold apart in SEPos, SEPob, SEPoS. unfold sh_apart in SEPzo.
    pose proof (la_zs _ _ LAY) as Qzs. pose proof (la_zS _ _ LAY) as QzS. pose proof (la_Ss _ _ LAY) as QSs. unfold sh_apart, apart in Qzs, QzS, QSs.
    pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
    assert (AM3' : forall m', munch [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] m3 m' -> wmono asegs m3 m' -> ART RT Σc m').
    { intros m' MU WM. apply AM3; [| exact WM]. eapply munch_weaken; [| exact MU]. unfold sub_fp, slow_W. cbn [outside]. intros x Hx.
      destruct Hx as (_ & H2 & H3 & _). refine (conj H2 (conj _ I)). clear - H3. lia. }
    pose proof DST3 as D3. open_DST D3.
    destruct GA as (hA1 & hA2 & hA3 & hA4 & hA5 & GA).
    pose proof (de_zsh _ _ _ _ _ _ ENV3) as ZSH3.

    pose proof (stoA_finC RT AF Σc L flush used0 inp rest0 lo sp_ gp TP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ltac:(lia) LOS SPH LAY BEL IO LV2 X1 len last RL RPB3 RP3 RPO3 RAO flen
                  u0 u1 u2 (wz (dl_NO L + Z.of_nat kk)) b1 b2 b3 b4 b5 b6 b7 z27 u3 u4 u5 u6 F3 fc m3 j176 j208 j216 j224 j232 zp1 zp2 zp3 zresv hA1 hA2 hA3 hA4 hA5
                  eq_refl FP MI3 AM3' FR3 ZS3 ZSH3 GA) as W.
    fold X2 X3 in W.
    walk_cps W c3 Hc3' Σc MST. intros c4 Hc4. clear Hc3'.
    destruct (ASTA_unpack RT Σc _ _ c4 Hc4) as (ms4 & (m4 & w1 & w5 & w6 & w7 & w8 & w9 & w10 & w11 & w12 & w13 & w14 & w15 & w16 & w17 & w18 & w19 & w20 & w21 & w23 & w24 & w25 & w27 & w28 & w29 & w30 & w31 & ->
                                                 & MU4 & WM4 & MI4 & FR4 & ZS4 & ZSH4 & (k1 & k2 & k3 & k4 & k5 & GA4)) & Hc4'). clear Hc4.
    assert (SINV4 : SI Σc k (fp_tail X3 flen) m4 j176 j208 j216 j224 j232 zp1 zp2 zp3 zresv).
    { assert (STK4 : stk asegs m4 lo (sp_ + -320)) by (apply (stk_transport_disjoint asegs _ m3 m4 lo (sp_ + -320) STK3 MU4 WM4); cbn [disjoint_from]; lia).
      split; [exact SAME|]. split.
      { apply (denvA_ret RT AF Σc Σc m3 m4 L (sp_ + -320) lo 0 [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] ENV3 ltac:(lia)).
        - split; [exact (AM3' m4 MU4 WM4)| split; [exact MI4| split; [exact WM4| exact STK4]]].
        - split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity|]; lia]]].
        - intros a Ha Ho. apply MU4. exact Ho.
        - intros x Hx. cbn [outside]. clear - Hx Qzs QzS SR. lia.
        - intros x Hx. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. clear Hx.
          pose proof (la_s _ _ LAY) as (_ & _ & _ & Is). cbn [di_top haI] in Is, RS. unfold ZA_SEGTOP in *. clear - Rx Is RS. cbn [outside]. lia. }
      split.
      { intros a Ha Ho. rewrite (MU4 a); [exact (PR3 a Ha Ho)|]. unfold slow_W in Ho. cbn [outside] in Ho |- *.
        destruct Ho as (_ & HS & HAs & _). refine (conj HS (conj _ I)). clear - HAs. lia. }
      split; [exact (wmono_trans _ _ _ _ WMe3 WM4)|].
      split; [exact FR4|].
      split; [exact (fp_tail_DST m3 m4 L X3 flen k1 k2 k3 k4 k5 DST3 MU4 GA4)|].
      split; [exact ZS4|].
      split.
      { assert (OUT3' : u8arr asegs m3 (dl_NO L) (outv rest0 (cs_emit (ds_strm X3) sl))).
        { rewrite outv_emit by (subst sl kk; rewrite P.Z_dkit.arr_slice_length'; exact KL). fold kk.
          replace (length sl) with (Z.to_nat flen) by (subst sl; symmetry; apply P.Z_dkit.arr_slice_length'). exact OUT3. }
        assert (OUT4 : u8arr asegs m4 (dl_NO L) (outv rest0 (cs_emit (ds_strm X3) sl))).
        { apply (u8arr_agree asegs m3 m4 _ _ OUT3'). rewrite outv_length by (rewrite P.Z_dkit.cs_emit_out_len; subst sl kk; rewrite P.Z_dkit.arr_slice_length'; exact KL).
          apply (agree_iv_of_munch _ m3 m4 _ _ MU4); [lia| lia| cbn [disjoint_from]; clear - NO0 SEPos SEPoS; lia]. }
        unfold dout, fp_tail. cbv zeta. destruct (ds_pending X3 - flen =? 0); dsred; exact OUT4. }
      split; [apply P.Z_slow_kit.box; exact RM4|].
      unfold din in DIN3. unfold din. apply (bytes_at_agree asegs m3 m4 _ _ DIN3). rewrite zb8_length. fold (zlength inp).
      destruct INO as [E0|INn]; [rewrite E0; intros a Ha; unfold zlength in Ha; cbn in Ha; lia|].
      destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
      pose proof (io_is _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as SEPis. pose proof (io_iS _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as SEPiS. pose proof (io_ni _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as NI0. unfold apart in SEPis, SEPiS.
      eapply agree_iv_munch; [exact MU4| lia| lia|]. cbn [disjoint_from]. clear - SEPis SEPiS NI0. unfold io_low in NI0. lia. }
    (* 1.4: finC stops at 0x935f4 (return last ? finish_done : block_done, with s->bi_used = 8): stoA_retL *)
    pose proof (SINVS_AM RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH (or_intror (ex_intro _ p (ex_intro _ pk (conj INp0 (conj P1 P2)))))
                  _ _ _ _ _ _ _ _ _ _ _ _ _ SINV4) as AM4.
    pose proof (WINVS_refl RT Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me _ _ _ _ _ _ _ _ _ _ _ _ _ SINV4) as W4.
    pose proof (stoA_retL RT AF Σc L flush used0 inp rest0 lo sp_ gp TP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ltac:(lia) LOS SPH LAY BEL IO LV2 m4 last RL (fp_tail X3 flen)
                  w1 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w23 w24 w25 w27 w28 w29 w30 w31 F3 fc m4 j176 j208 j216 j224 j232 zp1 zp2 zp3 zresv AM4 W4) as WR.
    walk_cps WR c4 Hc4' Σc MST. intros c5 Hc5. clear Hc4'.
    destruct (ASTA_unpack RT Σc _ _ c5 Hc5) as (ms5 & (m5 & W5 & v1 & v5 & v6 & v7 & v8 & v9 & v11 & v12 & v13 & v14 & v15 & v16 & v17 & v18 & v19 & v20 & v21 & v22 & v23 & v24 & v25 & v26 & v27 & v28 & v29 & v30 & v31 & ->) & Hc5'). clear Hc5.
    pose proof (SINVS_of_WINVS RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO (or_intror (ex_intro _ p (ex_intro _ pk (conj INp0 (conj P1 P2)))))
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV4 W5) as SINV5.
    unfold SKSret in HK.
    eapply HK; [exact SINV5| exact Hc5'].
Qed.
End TRG.
