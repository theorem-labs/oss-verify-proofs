(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_slow.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 149 of its 165 lines of code are new or changed and 1063 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/Zg_slowA_fill.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit Z_fw_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz DeflateBlk FillWinModel RefDeflSafeW RefDeflFast1 RefDeflFast6 RefDeflSlow2 RefDeflSlow6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit Zlib_iface Zh_kit ZG_dview ZG_drep ZA_kit ZA_env Z_dimgA ZG_dkit Z_defl_iface Zg_defl_ifaceA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Z_slowA_defs Z_slowA_kit Z_slowA_fillw.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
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
Hypothesis LO : lo + ZA_SLOW_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp_.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).
Hypothesis HFL : 0 <= flush <= 5.

Local Notation SI := (SINVA RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation CARGS := (RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me) (only parsing).
Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Lemma slowA_fillg : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  strip_ok 32768 32768 X flush -> cs_avail_in (ds_strm X) < 2^31 -> P.Z_defl_iface.din_tie inp X ->
  0 <= rt_credit RT Σc ->
  (forall Σ' X1, st_fill X flush = (X1, Some (LRet need_more)) -> SKAret RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me T Σ' k 0 X1) ->
  (forall Σ' X1, st_fill X flush = (X1, Some LBreak) -> KTL RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me T Σ' k X1) ->
  (forall Σ' X1, st_fill X flush = (X1, None) -> 3 <= ds_lookahead X1 -> KHQ RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me T Σ' k X1) ->
  (forall Σ' X1, st_fill X flush = (X1, None) -> ds_lookahead X1 < 3 -> 3 <= ds_match_length X1 ->
                 KD2 RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me T Σ' k (prev_st X1)) ->
  (forall Σ' X1, st_fill X flush = (X1, None) -> ds_lookahead X1 < 3 -> ds_match_length X1 < 3 ->
                 KLQ RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me T Σ' k (prev_st X1)) ->
  SKA RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me T Σc k SL_HEAD X.
Proof using HFL ONO INO AL IO BEL LAY SPH LOS LO MST FDO HFW AF.
  intros T Σc k X (RLA & FWOK & RLA1 & HOK) AIN TIE CR0 KRET KBRK KHASH KD KL.
  unfold SKA. intros until c. intros SINV Hc. pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN).
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  unfold ZA_SLOW_STACK, RT_STACK in LO.
  assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof (de_live _ _ _ _ _ _ ENV) as LV. pose proof (de_mi _ _ _ _ _ _ ENV) as MI. pose proof (de_stk _ _ _ _ _ _ ENV) as STK.
  pose proof (SINVA_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH ONO _ _ _ _ _ _ _ _ _ _ _ _ SINV) as AM.
  change MIN_LOOKAHEAD with 262 in *.
  destruct (Z.lt_ge_cases (ds_lookahead X) 262) as [KLA|KLA].
  -
    assert (EU' : bv_unsigned (wz (sp_ + -368)) = sp_ + -368) by (apply unsigned_lit; lia).
    pose proof (slowA_head_lo RT AF Σc L X flush rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL LV
                  x6 x7 x10 x11 x12 x13 x14 x15 x19 x20 x21 x22 x24 x25 x27 x28 F fc m j16 j24 j32 j248 AM ST FR MI KLA ltac:(lia)) as W.
    walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
    destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (m1 & -> & MU1 & WM1 & FR1 & MUf1 & MI1) & Hc1'). clear Hc1.
    pose proof (SINVA_slots RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LO LOS SPH LAY BEL IO ONO Σc k X m m1 _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  SINV MUf1 ltac:(lia) ltac:(lia) MU1 WM1 MI1 FR1) as SINV1.
    pose proof SINV1 as (_ & ENV1 & _ & _ & _ & ST1 & ZS1 & OUT1 & _ & DIN1).

    apply (HFW Σc PMc (wz SL_FILL_RA) (wz (sp_ + -368)) gp (wz TP_A) (wz (dl_As L + 164)) (wz (Z.shiftr (dl_As L + 172) 3)) (wz (Z.shiftr (dl_As L + 160) 3))
             (wz (Z.shiftr (dl_As L + 160) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (dl_As L)) (wz 261) x12 x13 x14 x15 (wz (dl_As L + 176)) (wz (dl_As L + 160))
             (wz (dl_As L + 180)) (wz (dl_As L + 168)) (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz SHB)
             (wz (Z.shiftr (dl_As L + 172) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 140) 3)) x28
             (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)) F fc m1 L X inp (Z.of_nat (length rest0)) lo FDO MST eq_refl eq_refl).
    + split; [exists zp1, zp2, zp3, zresv; exact ZS1| exact ST1].
    + exact DIN1.
    + exact TIE.
    + rewrite EU'. exact ENV1.
    + rewrite EU'. unfold ZA_FW_STACK, RT_STACK. lia.
    + pose proof SAME as (_ & _ & _ & CR). unfold ZA_FW_COST. lia.
    + rewrite EU'. unfold dlay_below in *. lia.
    + eapply dio_sep_lower; [| exact IO]. first [rewrite EU'; lia| rewrite EU; lia].
    + eapply ino_same; [exact SAME| | exact INO]. first [rewrite EU'; lia| rewrite EU; lia].
    + apply FWOK. lia.
    + exact AIN.
    + exact Hc1'.
    + intros c2 (Σ' & Hc2 & SAME'). clear Hc1'.
      destruct (ASTA_unpack RT Σ' _ _ c2 Hc2) as (ms2 & (v & m2 & RST & RA & PRESc & [ZS2 ST2]) & Hc2'). clear Hc2.
      destruct RST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F2 & fc2 & ->).
      rewrite EU' in RA, PRESc. unfold SL_FILL_RA in Hc2'. rewrite (ret_pc_even 0x973f8) in Hc2' by lia.
      destruct ZS2 as (zq1 & zq2 & zq3 & zqv & ZS2).
      pose proof (fill_window_keep X) as KEEP. unfold fw_keep in KEEP.
      assert (EO : cs_out_rev (ds_strm (fill_window X)) = cs_out_rev (ds_strm X)) by (decompose [and] KEEP; assumption). clear KEEP.
      pose proof (SINVA_call RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO INO ONO Σc Σ' k 0 X (fill_window X) m1 m2
                    _ _ _ _ _ _ _ _ _ _ _ _ (fw_W L lo (sp_ + -368)) SINV1 RA ltac:(unfold ZA_FW_COST in SAME'; exact SAME') PRESc
                    ltac:(intros x Hx; unfold slow_W in Hx; unfold fw_W; cbn [outside] in Hx |- *; lia)
                    ltac:(intros x Hx; unfold fw_W; cbn [outside]; lia)
                    ltac:(intros x Hx; pose proof (io_no _ _ _ _ _ _ IO) as NO0; pose proof (io_os _ _ _ _ _ _ IO) as SEPos; pose proof (io_ow _ _ _ _ _ _ IO) as SEPow; pose proof (io_op _ _ _ _ _ _ IO) as SEPop; pose proof (io_oh _ _ _ _ _ _ IO) as SEPoh; pose proof (io_oS _ _ _ _ _ _ IO) as SEPoS;
                          unfold apart in SEPos, SEPow, SEPop, SEPoh, SEPoS; unfold fw_W; cbn [outside]; lia)
                    ST2 ZS2 EO) as SINV2.
      rewrite Z.add_0_r in SINV2. pose proof RA as (ART2 & MI2 & WM2 & STK2).
      pose proof (SINVA_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH ONO _ _ _ _ _ _ _ _ _ _ _ _ SINV2) as AM2.
      pose proof (proj1 SAME') as EL'. pose proof SAME as (EL & _). rewrite EL in EL'.
      assert (LV' : forall cc, In cc (dchunks L) -> In cc (rt_live RT Σ')) by (intros cc Hcc; rewrite EL'; rewrite <- EL; exact (LV cc Hcc)).
      remember (fill_window X) as X1 eqn:EX1.
      assert (EFm : st_fill X flush = (X1, if (ds_lookahead X1 <? 262) && (flush =? Z_NO_FLUSH) then Some (LRet need_more)
                                          else if ds_lookahead X1 =? 0 then Some LBreak else None)).
      { unfold st_fill. change MIN_LOOKAHEAD with 262. replace (ds_lookahead X <? 262) with true by (symmetry; apply Z.ltb_lt; lia).
        rewrite <- EX1. destruct (_ && _); [reflexivity|]. destruct (_ =? 0); reflexivity. }
      rewrite EFm in RLA1. cbn [fst] in RLA1.
      unfold Z_NO_FLUSH, Z_FINISH in *.
      pose proof SINV2 as (_ & _ & _ & _ & FR2 & _).
      destruct (Sumbool.sumbool_of_bool ((ds_lookahead X1 <? 262) && (flush =? 0))) as [EC|EC]; rewrite EC in EFm.
      *
        apply andb_prop in EC. destruct EC as [EC1 EC2]. apply Z.ltb_lt in EC1. apply Z.eqb_eq in EC2.
        pose proof (slowA_f2ret RT AF Σ' L X1 flush lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL LV'
                      t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F2 fc2 m2 j16 j24 j32 _ ART2 ST2 FR2 ltac:(lia) EC2) as W.
        walk_cps W c2 Hc2' Σ' MST. intros c3 Hc3. clear Hc2'.
        destruct (ASTA_unpack RT Σ' _ _ c3 Hc3) as (ms3 & (y1 & y5 & y6 & y7 & y8 & y9 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y19 & y20 & y21 & y22 & y23 & y24 & y25 & y26 & y27 & y28 & y29 & y30 & y31 & ->) & Hc3'). clear Hc3.
        exact (KRET Σ' X1 EFm y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 F2 fc2 m2 _ _ _ _ _ _ _ _ c3 SINV2 Hc3').
      * assert (FNZ : flush <> 0 \/ 262 <= ds_lookahead X1).
        { apply andb_false_iff in EC. destruct EC as [EC|EC]; [right; apply Z.ltb_ge in EC; lia| left; apply Z.eqb_neq in EC; exact EC]. }
        destruct (Z.eq_dec (ds_lookahead X1) 0) as [L0|L0].
        --
           replace (ds_lookahead X1 =? 0) with true in EFm by (symmetry; apply Z.eqb_eq; lia).
           assert (F1 : flush <> 0) by lia.
           pose proof (slowA_f2tail RT AF Σ' L X1 flush lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL LV'
                         t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F2 fc2 m2 j16 j24 j32 _ ART2 ST2 FR2 L0 F1 ltac:(lia)) as W.
           walk_cps W c2 Hc2' Σ' MST. intros c3 Hc3. clear Hc2'.
           destruct (ASTA_unpack RT Σ' _ _ c3 Hc3) as (ms3 & (y11 & ->) & Hc3'). clear Hc3.
           exact (KBRK Σ' X1 EFm t0 t1 t2 y11 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F2 fc2 m2 _ _ _ _ _ _ _ c3 SINV2 Hc3').
        -- replace (ds_lookahead X1 =? 0) with false in EFm by (symmetry; apply Z.eqb_neq; lia).

           assert (Hsnd : snd (st_fill X flush) = None) by (rewrite EFm; reflexivity).
           pose proof (proj1 (HOK Hsnd)) as SV1. rewrite EFm in SV1. cbn [fst] in SV1. clear Hsnd.
           pose proof (si_ml _ SV1) as Rml. pose proof (si_ms _ SV1) as Rms.
           destruct (Z.lt_ge_cases (ds_lookahead X1) 3) as [K3|K3].
           ++
              assert (F1 : flush <> 0) by lia.
              pose proof (slowA_f2lo RT AF Σ' L X1 flush rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL LV'
                            t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F2 fc2 m2 j16 j24 j32 _ AM2 MI2 STK2 ST2 FR2 ltac:(lia) F1 ltac:(lia) Rml Rms) as W.
              walk_cps W c2 Hc2' Σ' MST. intros c3 Hc3. clear Hc2'.
              destruct (ASTA_unpack RT Σ' _ _ c3 Hc3) as (ms3 & (m3 & y12 & -> & MU3 & WM3 & MI3 & STK3 & ST3 & FR3 & MUf3) & Hc3'). clear Hc3.
              pose proof (SINVA_stchunk RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LO LOS SPH LAY BEL IO AL ONO Σ' k X1 (prev_st X1) m2 m3
                            _ _ _ _ _ _ _ _ _ _ SINV2 MUf3 ltac:(lia) ltac:(lia) MU3 WM3 MI3 ST3 eq_refl) as SINV3.
              destruct (Z.le_gt_cases 3 (ds_match_length X1)) as [M3|M3].
              ** replace (3 <=? ds_match_length X1) with true in Hc3' by (symmetry; apply Z.leb_le; lia).
                 exact (KD Σ' X1 EFm K3 M3 (wz 3) (wz 2) y12 a4 a5 (wz (Z.shiftr (dl_As L + 172) 3)) t3 F2 fc2 m3 j16 j24 j32 _ _ _ _ c3 SINV3 Hc3').
              ** replace (3 <=? ds_match_length X1) with false in Hc3' by (symmetry; apply Z.leb_gt; lia).
                 exact (KL Σ' X1 EFm K3 M3 (wz 3) (wz 2) y12 (wz (ds_match_length X1)) a4 a5 (wz (Z.shiftr (dl_As L + 172) 3)) t3 F2 fc2 m3 j16 j24 j32 _ _ _ _ c3 SINV3 Hc3').
           ++
              pose proof (slowA_f2hash RT AF Σ' L X1 flush lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL LV'
                            t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F2 fc2 m2 j16 j24 j32 _ ART2 ST2 FR2 K3 ltac:(lia) FNZ ltac:(lia)) as W.
              walk_cps W c2 Hc2' Σ' MST. intros c3 Hc3. clear Hc2'.
              exact (KHASH Σ' X1 EFm K3 (wz (ds_lookahead X1)) (wz 2) a2 a3 a4 a5 (wz (Z.shiftr (dl_As L + 172) 3)) t3 F2 fc2 m2 j16 j24 j32 _ _ _ _ c3 SINV2 Hc3).
  -
    assert (EF : st_fill X flush = (X, None)).
    { unfold st_fill. change MIN_LOOKAHEAD with 262. replace (ds_lookahead X <? 262) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. }
    pose proof (slowA_head_hi RT AF Σc L X flush rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL LV
                  x6 x7 x10 x11 x12 x13 x14 x15 x19 x20 x21 x22 x24 x25 x27 x28 F fc m j16 j24 j32 j248 AM ST FR MI KLA ltac:(lia)) as W.
    walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
    destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (m1 & -> & MU1 & WM1 & FR1 & MUf1 & MI1) & Hc1'). clear Hc1.
    pose proof (SINVA_slots RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LO LOS SPH LAY BEL IO ONO Σc k X m m1 _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  SINV MUf1 ltac:(lia) ltac:(lia) MU1 WM1 MI1 FR1) as SINV1.
    exact (KHASH Σc X EF ltac:(lia) (wz (ds_lookahead X)) (wz 261) x12 x13 x14 x15 x24 x28 F fc m1 j16 j24 j32 _ _ _ _ c1 SINV1 Hc1').
Qed.
End FILL.
