(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Zg_slow_fill.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 125 of its 140 lines of code are new or changed and 97 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzDAB/DAB_HfFill.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit Z_fw_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz DeflateBlk FillWinModel RefDeflSafeW RefDeflFast1 RefDeflFast6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit ZA_env Z_dimgA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_defl_iface Zg_defl_ifaceA Z_slowA_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAA Require Import DAA_Model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_Iface DAB_HfDefs DAB_HfKit DAB_HfFillw.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section FILL.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HFW : fill_window_cpsG RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis LO : lo + ZA_HR_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp_.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).
Hypothesis HFL : 0 <= flush <= 5.

Local Notation HI := (HINVB RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation HKB' := (HKB RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation HKBret' := (HKBret RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Lemma hufB_fill : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  0 <= ds_lookahead X <= 65536 -> (ds_lookahead X = 0 -> fw_wf 32768 32768 X) -> 0 <= ds_lookahead (fst (hu_fill X flush)) <= 65536 ->
  cs_avail_in (ds_strm X) < 2^31 -> P.Z_defl_iface.din_tie inp X -> 0 <= rt_credit RT Σc ->
  - 2 ^ 62 <= ds_block_start X < 2 ^ 62 ->
  (forall Σ' X1, hu_fill X flush = (X1, Some (LRet need_more)) -> HKBret' T Σ' k 0 X1) ->
  (forall Σ' X1, hu_fill X flush = (X1, Some LBreak) -> HKBk RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me T Σ' k X1) ->
  (forall Σ' X1, hu_fill X flush = (X1, None) -> HKB' T Σ' k HB_LIT X1) ->
  HKB' T Σc k HB_HEAD X.
Proof using HFL ONO INO AL IO BEL LAY SPH LOS LO MST FDO HFW AF.
  intros T Σc k X RLA FWOK RLA1 AIN TIE CR0 RBS KRET KBRK KLIT.
  unfold HKB. intros until c. intros SINV Hc. pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN).
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  unfold ZA_HR_STACK, RT_STACK in LO.
  assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof (de_live _ _ _ _ _ _ ENV) as LV. pose proof (de_mi _ _ _ _ _ _ ENV) as MI. pose proof (de_stk _ _ _ _ _ _ ENV) as STK.
  pose proof (de_art _ _ _ _ _ _ ENV) as ART1.
  unfold FRHB in FR.
  destruct (Z.eq_dec (ds_lookahead X) 0) as [KLA|KLA].
  -
    assert (EU' : bv_unsigned (wz (sp_ + -208)) = sp_ + -208) by (apply unsigned_lit; lia).
    pose proof (hufB_head_lo RT AF Σc L X flush lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL LV
                  x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 F fc m ART1 ST FR KLA) as W.
    walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
    apply (HFW Σc PMc (wz HB_FILL_RA) (wz (sp_ + -208)) gp (wz TP_A) x5 x6 x7 (wz (dl_As L)) (wz (dl_As L + 172))
             (wz (dl_As L)) x11 x12 x13 x14 x15 x16 x17
             (wz SHB) (wz (gshB (dl_As L + 5888))) (wz (gshB (dl_As L + 5900))) (wz (dl_As L + 5900)) (wz (dl_As L + 180))
             (wz (gshB (dl_As L + 180))) (wz (dl_As L + 5888)) (wz (dl_As L + 5904)) x26 (wz (gshB (dl_As L + 172))) x28 x29 x30 x31
             F fc m L X inp (Z.of_nat (length rest0)) lo FDO MST eq_refl eq_refl).
    + split; [exists zp1, zp2, zp3, zresv; exact ZS| exact ST].
    + exact DIN.
    + exact TIE.
    + rewrite EU'. exact ENV.
    + rewrite EU'. unfold ZA_FW_STACK, RT_STACK. lia.
    + pose proof SAME as (_ & _ & _ & _ & CR). unfold ZA_FW_COST. lia.
    + rewrite EU'. unfold dlay_below in *. lia.
    + eapply dio_sep_lower; [| exact IO]. first [rewrite EU'; lia| rewrite EU; lia].
    + eapply ino_same; [exact SAME| | exact INO]. first [rewrite EU'; lia| rewrite EU; lia].
    + apply FWOK. exact KLA.
    + exact AIN.
    + exact RBS.
    + exact (fc_ok fc).
    + exact Hc1.
    + intros c2 (Σ' & Hc2 & SAME'). clear Hc1.
      destruct (ASTA_unpack RT Σ' _ _ c2 Hc2) as (ms2 & (v & m2 & RST & RA & PRESc & [ZS2 ST2]) & Hc2'). clear Hc2.
      destruct RST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F2 & fc2 & ->).
      rewrite EU' in RA, PRESc. unfold HB_FILL_RA in Hc2'. rewrite (ret_pc_even 0xa354c) in Hc2' by lia.
      destruct ZS2 as (zq1 & zq2 & zq3 & zqv & ZS2).
      pose proof (fill_window_keep X) as KEEP. unfold fw_keep in KEEP.
      assert (EO : cs_out_rev (ds_strm (fill_window X)) = cs_out_rev (ds_strm X)) by (decompose [and] KEEP; assumption). clear KEEP.
      pose proof (HINVB_call RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO INO ONO Σc Σ' k 0 X (fill_window X) m m2
                    _ _ _ _ _ _ _ _ (fw_W L lo (sp_ + -208)) SINV RA ltac:(unfold ZA_FW_COST in SAME'; exact SAME') PRESc
                    ltac:(intros x Hx; unfold slow_W in Hx; unfold fw_W; cbn [outside] in Hx |- *; lia)
                    ltac:(intros x Hx; unfold fw_W; cbn [outside]; lia)
                    ltac:(intros x Hx; pose proof (io_no _ _ _ _ _ _ IO) as NO0; pose proof (io_os _ _ _ _ _ _ IO) as SEPos; pose proof (io_ow _ _ _ _ _ _ IO) as SEPow; pose proof (io_op _ _ _ _ _ _ IO) as SEPop; pose proof (io_oh _ _ _ _ _ _ IO) as SEPoh; pose proof (io_oS _ _ _ _ _ _ IO) as SEPoS;
                          unfold apart in SEPos, SEPow, SEPop, SEPoh, SEPoS; unfold fw_W; cbn [outside]; lia)
                    ST2 ZS2 EO) as SINV2.
      rewrite Z.add_0_r in SINV2. pose proof RA as (ART2 & MI2 & WM2 & STK2).
      pose proof (proj1 SAME') as EL'. pose proof SAME as (EL & _). rewrite EL in EL'.
      assert (LV' : forall cc, In cc (dchunks L) -> In cc (rt_live RT Σ')) by (intros cc Hcc; rewrite EL'; rewrite <- EL; exact (LV cc Hcc)).
      remember (fill_window X) as X1 eqn:EX1.
      assert (EFm : hu_fill X flush = (X1, if ds_lookahead X1 =? 0 then (if flush =? Z_NO_FLUSH then Some (LRet need_more) else Some LBreak) else None)).
      { unfold hu_fill. replace (ds_lookahead X =? 0) with true by (symmetry; apply Z.eqb_eq; exact KLA). rewrite <- EX1. cbv zeta.
        destruct (ds_lookahead X1 =? 0); [destruct (flush =? Z_NO_FLUSH)|]; reflexivity. }
      rewrite EFm in RLA1. cbn [fst] in RLA1.
      pose proof SINV2 as (_ & _ & _ & _ & FR2 & _). unfold FRHB in FR2.
      destruct (Z.eq_dec (ds_lookahead X1) 0) as [L0|L0].
      * replace (ds_lookahead X1 =? 0) with true in EFm by (symmetry; apply Z.eqb_eq; exact L0).
        destruct (Z.eq_dec flush 0) as [F0|F0].
        --
           replace (flush =? Z_NO_FLUSH) with true in EFm by (symmetry; apply Z.eqb_eq; unfold Z_NO_FLUSH; exact F0).
           pose proof (hufB_f2ret RT AF Σ' L X1 flush lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL LV'
                         (wz 0xa354c) t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 x26 t3 t4 t5 t6 F2 fc2 m2 ART2 ST2 FR2 L0 F0) as W.
           walk_cps W c2 Hc2' Σ' MST. intros c3 Hc3. clear Hc2'.
           destruct (ASTA_unpack RT Σ' _ _ c3 Hc3) as (ms3 & (y1 & y5 & y6 & y7 & y8 & y9 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y19 & y20 & y21 & y22 & y23 & y24 & y25 & y26 & y27 & y28 & y29 & y30 & y31 & ->) & Hc3'). clear Hc3.
           exact (KRET Σ' X1 EFm y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 F2 fc2 m2 _ _ _ _ c3
                     SINV2 Hc3').
        --
           replace (flush =? Z_NO_FLUSH) with false in EFm by (symmetry; apply Z.eqb_neq; unfold Z_NO_FLUSH; exact F0).
           pose proof (hufB_f2brk RT AF Σ' L X1 flush lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL LV'
                         (wz 0xa354c) t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 x26 t3 t4 t5 t6 F2 fc2 m2 ART2 ST2 FR2 L0 F0 ltac:(lia)) as W.
           walk_cps W c2 Hc2' Σ' MST. intros c3 Hc3. clear Hc2'.
           exact (KBRK Σ' X1 EFm (wz 0xa354c) t0 t1 t2 (wz 0) a1 a2 a4 a5 a6 a7 x26 t3 t4 t5 t6 F2 fc2 m2 _ _ _ _ c3 SINV2 Hc3).
      * replace (ds_lookahead X1 =? 0) with false in EFm by (symmetry; apply Z.eqb_neq; exact L0).
        pose proof (hufB_f2lit RT AF Σ' L X1 flush lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL LV'
                      (wz 0xa354c) t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 x26 t3 t4 t5 t6 F2 fc2 m2 ART2 ST2 FR2 ltac:(lia)) as W.
        walk_cps W c2 Hc2' Σ' MST. intros c3 Hc3. clear Hc2'.
        exact (KLIT Σ' X1 EFm (wz 0xa354c) t0 t1 t2 (wz (ds_lookahead X1)) a1 a2 a3 a4 a5 a6 a7 x26 t3 t4 t5 t6 F2 fc2 m2 _ _ _ _ c3 SINV2 Hc3).
  -
    assert (EF : hu_fill X flush = (X, None)).
    { unfold hu_fill. replace (ds_lookahead X =? 0) with false by (symmetry; apply Z.eqb_neq; exact KLA). reflexivity. }
    pose proof (hufB_head_hi RT AF Σc L X flush lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL LV
                  x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 F fc m ART1 ST FR ltac:(lia)) as W.
    walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
    exact (KLIT Σc X EF x1 x5 x6 x7 (wz (ds_lookahead X)) x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 F fc m _ _ _ _ c1 SINV Hc1).
Qed.
End FILL.
