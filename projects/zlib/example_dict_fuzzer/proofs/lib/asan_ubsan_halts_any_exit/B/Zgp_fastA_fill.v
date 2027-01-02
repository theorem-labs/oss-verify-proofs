(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Zp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Zp_defl_iface Zp_slow_kit Zp_fw_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState DeflateLz DeflateBlk FillWinModel RefDeflSafeW RefDeflFast1 RefDeflFast6.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow ZG_dview.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_defs D_kit Zlib_iface Zh_kit ZA_kit ZAp_env Zp_dimgA Zp_defl_iface Zgp_defl_ifaceA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZGp_drep ZGp_dkit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Zp_slowA_defs Zgp_defl_iface2A Zgp_fastA_defs Zgp_fastA_kit Zgp_fastA_fillw.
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
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 : word) (me : mem).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis LO : lo + ZA_FAST_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp_.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).
Hypothesis HFL : 0 <= flush <= 5.

Local Notation FI := (FINVA RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation WI := (WINVF L flush rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0).
Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Lemma fastA_fill_ret_k : forall (T : TSet) (Σ' : rts RT) (k : Z) (X X1 : deflate_state) (t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F2 : bvmap 5 word) (fc2 : bv 32) (m2 : mem) (j32 : word) (zq1 zq2 zq3 : list byte) (zqv : word) (c2 : config),
  (forall cc, In cc (dchunks L) -> In cc (rt_live RT Σ')) -> ART RT Σ' m2 -> FI Σ' k X1 m2 j32 (SH96r L) (SH172r L) zq1 zq2 zq3 zqv ->
  0 <= ds_lookahead X1 <= 2 * dl_ws L -> ds_lookahead X1 < 262 -> flush = 0 -> st_fill X flush = (X1, Some (LRet need_more)) ->
  ASTA RT Σ' PMc (eq (MS (mkR (wz 588716) (wz (sp_ + -320)) gp (wz TP_A) t0 t1 t2 (SH112r L) (wz (dl_As L + 172)) v a1 a2 a3 a4 a5 a6 a7 (wz (dl_As L + 88)) (wz SHB) (SH160r L) (SH88r L)
                          (wz (dl_As L + 128)) (SH120r L) (SH140r L) (wz (dl_As L + 160)) (wz (dl_As L + 140)) (SH128r L) t3 t4 t5 t6)
                    F2 (wz 588716) fc2 None m2 (seg_rom bsegs))) c2 ->
  (forall Σ' X1, st_fill X flush = (X1, Some (LRet need_more)) -> FKAret RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me T Σ' k 0 X1) ->
  rz bsegs c2 T.
Proof.
  intros until c2. intros LV' ART2 SINV2 RLA1 EC1 EC2 EFm Hc2' KRET.
  unfold ZA_FAST_STACK, RT_STACK in LO. assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof SINV2 as (_ & _ & _ & _ & FR2 & ST2 & _).
  pose proof (fastA_f2ret RT AF Σ' L X1 flush lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL LV'
                (wz 0x8fbac) t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F2 fc2 m2 j32 ART2 ST2 FR2 ltac:(clear - RLA1 EC1; lia) EC2) as W.
  walk_cps W c2 Hc2' Σ' MST. intros c3 Hc3. clear Hc2'.
  destruct (ASTA_unpack RT Σ' _ _ c3 Hc3) as (ms3 & (y1 & y5 & y6 & y7 & y8 & y9 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y19 & y20 & y21 & y22 & y23 & y24 & y25 & y26 & y27 & y28 & y29 & y30 & y31 & ->) & Hc3'). clear Hc3.
  exact (KRET Σ' X1 EFm y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 F2 fc2 m2 _ _ _ _ _ _ _ c3 SINV2 Hc3').
Qed.

Lemma fastA_fill_hash_k : forall (T : TSet) (Σ' : rts RT) (k : Z) (X X1 : deflate_state) (t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F2 : bvmap 5 word) (fc2 : bv 32) (m2 : mem) (j32 : word) (zq1 zq2 zq3 : list byte) (zqv : word) (c2 : config),
  (forall cc, In cc (dchunks L) -> In cc (rt_live RT Σ')) -> ART RT Σ' m2 -> FI Σ' k X1 m2 j32 (SH96r L) (SH172r L) zq1 zq2 zq3 zqv ->
  0 <= ds_lookahead X1 <= 2 * dl_ws L -> ds_lookahead X1 <> 0 -> (flush <> 0 \/ 262 <= ds_lookahead X1) -> st_fill X flush = (X1, None) ->
  ASTA RT Σ' PMc (eq (MS (mkR (wz 588716) (wz (sp_ + -320)) gp (wz TP_A) t0 t1 t2 (SH112r L) (wz (dl_As L + 172)) v a1 a2 a3 a4 a5 a6 a7 (wz (dl_As L + 88)) (wz SHB) (SH160r L) (SH88r L)
                          (wz (dl_As L + 128)) (SH120r L) (SH140r L) (wz (dl_As L + 160)) (wz (dl_As L + 140)) (SH128r L) t3 t4 t5 t6)
                    F2 (wz 588716) fc2 None m2 (seg_rom bsegs))) c2 ->
  (forall Σ' X1, st_fill X flush = (X1, None) -> 3 <= ds_lookahead X1 -> FKHQ RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me T Σ' k X1) ->
  (forall Σ' X1, st_fill X flush = (X1, None) -> ds_lookahead X1 < 3 -> FKMT RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me T Σ' k X1) ->
  rz bsegs c2 T.
Proof.
  intros until c2. intros LV' ART2 SINV2 RLA1 L0 FNZ EFm Hc2' KHASH KMT.
  unfold ZA_FAST_STACK, RT_STACK in LO. assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof (dlayA_sizes haI L LAY) as (DLSZw & _ & _).
  pose proof SINV2 as (_ & _ & _ & _ & FR2 & ST2 & _).
  pose proof (fastA_f2hash RT AF Σ' L X1 flush lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL LV'
                (wz 0x8fbac) t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F2 fc2 m2 j32 ART2 ST2 FR2 ltac:(clear - RLA1 L0; lia) ltac:(clear - RLA1 DLSZw; lia) FNZ ltac:(clear - HFL; lia)) as W.
  walk_cps W c2 Hc2' Σ' MST. intros c3 Hc3. clear Hc2'.
  destruct (Z.lt_ge_cases (ds_lookahead X1) 3) as [K3|K3].
  - replace (3 <=? ds_lookahead X1) with false in Hc3 by (symmetry; apply Z.leb_gt; exact K3).
    eapply (KMT Σ' X1 EFm K3); [exact SINV2| exact Hc3].
  - replace (3 <=? ds_lookahead X1) with true in Hc3 by (symmetry; apply Z.leb_le; exact K3).
    eapply (KHASH Σ' X1 EFm K3); [exact SINV2| exact Hc3].
Qed.

Lemma fastA_fill : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  trip_ok (dl_ws L) (dl_hs L) X flush -> ds_wrap X <> 2 -> cs_avail_in (ds_strm X) < 2^31 -> P.Zp_defl_iface.din_tie inp X ->
  - 2 ^ 62 <= ds_block_start X < 2 ^ 62 ->
  0 <= rt_credit RT Σc ->
  (forall Σ' X1, st_fill X flush = (X1, Some (LRet need_more)) -> FKAret RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me T Σ' k 0 X1) ->
  (forall Σ' X1, st_fill X flush = (X1, Some LBreak) -> FKTL RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me T Σ' k X1) ->
  (forall Σ' X1, st_fill X flush = (X1, None) -> 3 <= ds_lookahead X1 -> FKHQ RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me T Σ' k X1) ->
  (forall Σ' X1, st_fill X flush = (X1, None) -> ds_lookahead X1 < 3 -> FKMT RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me T Σ' k X1) ->
  FKA RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me T Σc k FA_HEAD X.
Proof.
  intros T Σc k X (RLA & FWOK & RLA1 & HOK) WRAP AIN TIE BS CR0 KRET KBRK KHASH KMT.
  unfold FKA. intros until c. intros SINV Hc. pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN).
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl). pose proof BEL as BEL'. below_openA BEL'.
  unfold ZA_FAST_STACK, RT_STACK in LO.
  assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof (de_live _ _ _ _ _ _ ENV) as LV. pose proof (de_mi _ _ _ _ _ _ ENV) as MI. pose proof (de_stk _ _ _ _ _ _ ENV) as STK.
  pose proof (de_art _ _ _ _ _ _ ENV) as ART1.
  pose proof (FINVA_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me SPH ONO _ _ _ _ _ _ _ _ _ _ _ SINV) as AM.
  pose proof (WINVF_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me _ _ _ _ _ _ _ _ _ _ _ SINV) as W0.
  change MIN_LOOKAHEAD with 262 in *.
  assert (LA31 : 0 <= ds_lookahead X < 2^31) by lia.
  destruct (Z.lt_ge_cases (ds_lookahead X) 262) as [KLA|KLA].
  -
    assert (EU' : bv_unsigned (wz (sp_ + -320)) = sp_ + -320) by (apply unsigned_lit; lia).
    pose proof (fastA_head RT AF Σc L X flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL IO LV
                  (fun ms => exists m', ms = head_lo_st L sp_ gp (wz TP_A) x5 x6 x12 x13 x14 x15 x16 x17 x29 x30 x31 F fc m' /\ WI m X m' j32 (SH96r L) (SH172r L) zp1 zp2 zp3 zresv)
                  m x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x23 x24 x28 x29 x30 x31 F fc m j32 j176 j192 zp1 zp2 zp3 zresv AM W0 LA31
                  ltac:(intros m' W' _; exists m'; split; [reflexivity| exact W'])
                  ltac:(intros m' _ H; exfalso; lia)) as W.
    walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
    destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (m1 & -> & W1) & Hc1'). clear Hc1.
    pose proof (FINVA_of_WINVF RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W1) as SINV1.
    pose proof SINV1 as (_ & ENV1 & _ & _ & FR1 & ST1 & ZS1 & OUT1 & ROOM1 & DIN1).
    unfold head_lo_st in Hc1'.

    apply (HFW Σc PMc (wz FA_FILL_RA) (wz (sp_ + -320)) gp (wz TP_A) x5 x6 (SH128r L) (SH112r L) (wz (dl_As L + 172)) (wz (dl_As L)) (wz 261) x12 x13 x14 x15 x16 x17
             (wz (dl_As L + 88)) (wz SHB) (SH160r L) (SH88r L) (wz (dl_As L + 128)) (SH120r L) (SH140r L) (wz (dl_As L + 160)) (wz (dl_As L + 140)) (SH128r L)
             (SH160r L) x29 x30 x31 F fc m1 L X inp (Z.of_nat (length rest0)) lo FDO MST eq_refl eq_refl).
    + split; [exists zp1, zp2, zp3, zresv; exact ZS1| exact ST1].
    + exact DIN1.
    + exact TIE.
    + rewrite EU'. exact ENV1.
    + rewrite EU'. unfold ZA_FW_STACK, RT_STACK. lia.
    + pose proof SAME as (_ & _ & _ & CR). unfold ZA_FW_COST. lia.
    + rewrite EU'. unfold dlay_below in *. lia.
    + exact IO.
    + pose proof SAME as (EL & _). rewrite EL. exact INO.
    + apply FWOK. lia.
    + exact WRAP.
    + exact AIN.
    + exact BS.
    + exact Hc1'.
    + intros c2 (Σ' & Hc2 & SAME'). clear Hc1'.
      destruct (ASTA_unpack RT Σ' _ _ c2 Hc2) as (ms2 & (v & m2 & RST & RA & PRESc & [ZS2 ST2]) & Hc2'). clear Hc2.
      destruct RST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F2 & fc2 & ->).
      rewrite EU' in RA, PRESc. unfold FA_FILL_RA in Hc2'. rewrite (ret_pc_even 0x8fbac) in Hc2' by lia.
      destruct ZS2 as (zq1 & zq2 & zq3 & zqv & ZS2).
      pose proof (fill_window_keep X) as KEEP. unfold fw_keep in KEEP.
      assert (EO : cs_out_rev (ds_strm (fill_window X)) = cs_out_rev (ds_strm X)) by (decompose [and] KEEP; assumption). clear KEEP.
      pose proof (FINVA_call RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me LOS SPH LAY BEL IO INO ONO Σc Σ' k 0 X (fill_window X) m1 m2
                    _ _ _ _ _ _ _ _ _ _ _ (fw_W L lo (sp_ + -320)) SINV1 RA ltac:(unfold ZA_FW_COST in SAME'; exact SAME') PRESc
                    ltac:(intros x Hx; unfold slow_W in Hx; unfold fw_W; cbn [outside] in Hx |- *; lia)
                    ltac:(intros x Hx; unfold fw_W; cbn [outside]; lia)
                    ltac:(intros x Hx; pose proof IO as IO'; destruct IO' as [_ NO0 _ _ _ _ _ _ _ _ SEPos SEPow SEPop SEPoh _ SEPoS _ _];
                          unfold apart in SEPos, SEPow, SEPop, SEPoh, SEPoS; unfold fw_W; cbn [outside];
                          clear - Hx NO0 SEPos SEPow SEPop SEPoh SEPoS;
                          split; [lia|]; split; [clear - Hx SEPoS; lia|]; split; [clear - Hx SEPos; lia|];
                          split; [clear - Hx SEPow; lia|]; split; [clear - Hx SEPop; lia|]; split; [clear - Hx SEPoh; lia| exact I])
                    ST2 ZS2 EO) as SINV2.
      rewrite Z.add_0_r in SINV2. pose proof RA as (ART2 & MI2 & WM2 & STK2).
      pose proof (proj1 SAME') as EL'. pose proof SAME as (EL & _). rewrite EL in EL'.
      assert (LV' : forall cc, In cc (dchunks L) -> In cc (rt_live RT Σ')) by (intros cc Hcc; rewrite EL'; rewrite <- EL; exact (LV cc Hcc)).
      remember (fill_window X) as X1 eqn:EX1.
      assert (EFm : st_fill X flush = (X1, if (ds_lookahead X1 <? 262) && (flush =? Z_NO_FLUSH) then Some (LRet need_more)
                                          else if ds_lookahead X1 =? 0 then Some LBreak else None)).
      { unfold st_fill. change MIN_LOOKAHEAD with 262. replace (ds_lookahead X <? 262) with true by (symmetry; apply Z.ltb_lt; clear - KLA; lia).
        rewrite <- EX1. destruct (_ && _); [reflexivity|]. destruct (_ =? 0); reflexivity. }
      assert (RLA1' : 0 <= ds_lookahead X1 <= 2 * dl_ws L) by (replace X1 with (fst (st_fill X flush)) by (rewrite EFm; reflexivity); exact RLA1).
      clear RLA1. rename RLA1' into RLA1.
      unfold Z_NO_FLUSH, Z_FINISH in *.
      pose proof SINV2 as (_ & _ & _ & _ & FR2 & _).
      destruct (Sumbool.sumbool_of_bool ((ds_lookahead X1 <? 262) && (flush =? 0))) as [EC|EC]; rewrite EC in EFm.
      *
        apply andb_prop in EC. destruct EC as [EC1 EC2]. apply Z.ltb_lt in EC1. apply Z.eqb_eq in EC2.
        exact (fastA_fill_ret_k T Σ' k X X1 t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F2 fc2 m2 j32 zq1 zq2 zq3 zqv c2 LV' ART2 SINV2 RLA1 EC1 EC2 EFm Hc2' KRET).
      * assert (FNZ : flush <> 0 \/ 262 <= ds_lookahead X1).
        { apply andb_false_iff in EC. destruct EC as [EC|EC]; [right; apply Z.ltb_ge in EC; clear - EC; lia| left; apply Z.eqb_neq in EC; exact EC]. }
        destruct (Z.eq_dec (ds_lookahead X1) 0) as [L0|L0].
        --
           replace (ds_lookahead X1 =? 0) with true in EFm by (symmetry; apply Z.eqb_eq; exact L0).
           assert (F1 : flush <> 0) by (clear - FNZ L0; lia).
           pose proof (fastA_f2tail RT AF Σ' L X1 flush lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL LV'
                         (wz 0x8fbac) t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F2 fc2 m2 j32 ART2 ST2 FR2 L0 F1 ltac:(clear - HFL; lia)) as W.
           walk_cps W c2 Hc2' Σ' MST. intros c3 Hc3. clear Hc2'.
           eapply (KBRK Σ' X1 EFm); [exact SINV2| exact Hc3].
        -- replace (ds_lookahead X1 =? 0) with false in EFm by (symmetry; apply Z.eqb_neq; exact L0).
           exact (fastA_fill_hash_k T Σ' k X X1 t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F2 fc2 m2 j32 zq1 zq2 zq3 zqv c2 LV' ART2 SINV2 RLA1 L0 FNZ EFm Hc2' KHASH KMT).
  -
    assert (EF : st_fill X flush = (X, None)).
    { unfold st_fill. change MIN_LOOKAHEAD with 262. replace (ds_lookahead X <? 262) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. }
    pose proof (fastA_head RT AF Σc L X flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL IO LV
                  (fun ms => exists m', ms = head_hi_st L X sp_ gp (wz TP_A) x1 x5 x6 x12 x13 x14 x15 x16 x17 x29 x30 x31 F fc m' /\ WI m X m' j32 (SH96r L) (SH172r L) zp1 zp2 zp3 zresv)
                  m x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x23 x24 x28 x29 x30 x31 F fc m j32 j176 j192 zp1 zp2 zp3 zresv AM W0 LA31
                  ltac:(intros m' _ H; exfalso; lia)
                  ltac:(intros m' W' _; exists m'; split; [reflexivity| exact W'])) as W.
    walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
    destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (m1 & -> & W1) & Hc1'). clear Hc1.
    pose proof (FINVA_of_WINVF RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W1) as SINV1.
    unfold head_hi_st in Hc1'.
    eapply (KHASH Σc X EF ltac:(lia)); [exact SINV1| exact Hc1'].
Qed.
End FILL.
