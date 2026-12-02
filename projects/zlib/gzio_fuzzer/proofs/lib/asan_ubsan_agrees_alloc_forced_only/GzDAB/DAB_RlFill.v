(* SPDX-License-Identifier: MIT *)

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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_Iface DAB_HfDefs DAB_RlDefs DAB_RlKit DAB_RlFillw.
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
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem) (j0 : list byte).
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

Local Notation RI := (RINVB RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0).
Local Notation RKB' := (RKB RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0).
Local Notation RKB9' := (RKB9 RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0).
Local Notation RKBret' := (RKBret RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0).
Local Notation RKS' := (RKS RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0).
Local Notation RKBk' := (RKBk RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0).
Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.
Local Notation ROW W SINV :=
  (RINVB_of_WINVRB RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0 LOS SPH LAY BEL IO ONO
     _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W) (only parsing).

(** the post "the continuation at this state" *)
Definition KQR (T : TSet) (Σc : rts RT) : machine_state -> Prop := fun ms => forall c, ASTA RT Σc PMc (eq ms) c -> rz bsegs c T.

Lemma KQR_close : forall T Σc ms0 c, evt bsegs (KQR T Σc) ms0 -> ASTA RT Σc PMc (eq ms0) c -> rz bsegs c T.
Proof.
  intros T Σc ms0 c W Hc. walk_cps W c Hc Σc MST.
  intros c1 Hc1. destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & HQ & Hc1'). exact (HQ c1 Hc1').
Qed.

Lemma rleB_fill : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  0 <= ds_lookahead X <= 65536 -> (ds_lookahead X <= MAX_MATCH -> fw_wf 32768 32768 X) -> 0 <= ds_lookahead (fst (rl_fill X flush)) <= 65536 ->
  cs_avail_in (ds_strm X) < 2^31 -> P.Z_defl_iface.din_tie inp X -> 0 <= rt_credit RT Σc ->
  - 2 ^ 62 <= ds_block_start X < 2 ^ 62 ->
  (forall Σ' X1, rl_fill X flush = (X1, Some (LRet need_more)) -> RKBret' T Σ' k 0 X1) ->
  (forall Σ' X1, rl_fill X flush = (X1, Some LBreak) -> RKBk' T Σ' k X1) ->
  (forall Σ' X1, rl_fill X flush = (X1, None) -> ds_lookahead X1 < 3 -> RKB9' T Σ' k RB_LIT (set_match_length X1 0)) ->
  (forall Σ' X1, rl_fill X flush = (X1, None) -> 3 <= ds_lookahead X1 -> RKS' T Σ' k (set_match_length X1 0)) ->
  RKB' T Σc k RB_HEAD X.
Proof using HFL ONO INO AL IO BEL LAY SPH LOS LO MST FDO HFW AF.
  intros T Σc k X RLA FWOK RLA1 AIN TIE CR0 RBS KRET KBRK KLIT KSCAN.
  unfold RKB. intros x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc.
  pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN).
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof LO as LO'. unfold ZA_HR_STACK, RT_STACK in LO'.
  assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof (de_live _ _ _ _ _ _ ENV) as LV. pose proof (de_low _ _ _ _ _ _ ENV) as LOW. pose proof (de_mi _ _ _ _ _ _ ENV) as MI. pose proof (de_stk _ _ _ _ _ _ ENV) as STK.
  pose proof (de_art _ _ _ _ _ _ ENV) as ART1.
  unfold FRRB in FR.
  destruct (Z_le_gt_dec (ds_lookahead X) 258) as [KLA|KLA].
  -
    assert (EU' : bv_unsigned (wz (sp_ + -208)) = sp_ + -208) by (apply unsigned_lit; lia).
    pose proof (rleB_head_lo RT AF Σc L flush lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL LV
                  X x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x29 x30 x31 F fc m ART1 ST FR ltac:(lia)) as W.
    walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
    apply (HFW Σc PMc (wz RB_FILL_RA) (wz (sp_ + -208)) gp (wz TP_A) x5 (wz (-1)) (wz (dl_As L + 5904)) (wz (dl_As L)) (wz (dl_As L + 172))
             (wz (dl_As L)) x11 (wz (ds_lookahead X)) x13 x14 x15 x16 x17
             (wz SHB) (wz (dl_As L + 96)) (wz (gshB (dl_As L + 180))) (wz (dl_As L + 160)) (wz (dl_As L + 180)) (wz (dl_As L + 5900))
             (wz (dl_As L + 5888)) (wz (Z.shiftr (dl_As L + 96) 3)) x26 (wz (gshB (dl_As L + 172))) (wz (gshB (dl_As L + 160))) x29 x30 x31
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
    + apply FWOK. unfold MAX_MATCH. lia.
    + exact AIN.
    + exact RBS.
    + exact (fc_ok fc).
    + exact Hc1.
    + intros c2 (Σ' & Hc2 & SAME'). clear Hc1.
      destruct (ASTA_unpack RT Σ' _ _ c2 Hc2) as (ms2 & (v & m2 & RST & RA & PRESc & [ZS2 ST2]) & Hc2'). clear Hc2.
      destruct RST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F2 & fc2 & ->).
      rewrite EU' in RA, PRESc. unfold RB_FILL_RA in Hc2'. rewrite (ret_pc_even 0xa3e5c) in Hc2' by lia.
      destruct ZS2 as (zq1 & zq2 & zq3 & zqv & ZS2).
      pose proof (fill_window_keep X) as KEEP. unfold fw_keep in KEEP.
      assert (EO : cs_out_rev (ds_strm (fill_window X)) = cs_out_rev (ds_strm X)) by (decompose [and] KEEP; assumption). clear KEEP.
      pose proof (RINVB_call RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0 LOS SPH LAY BEL IO INO ONO Σc Σ' k 0 X (fill_window X) m m2
                    _ _ _ _ _ _ _ _ (fw_W L lo (sp_ + -208)) SINV RA ltac:(unfold ZA_FW_COST in SAME'; exact SAME') PRESc
                    ltac:(intros x Hx; unfold slow_W in Hx; unfold fw_W; cbn [outside] in Hx |- *; lia)
                    ltac:(intros x Hx; unfold fw_W; cbn [outside]; lia)
                    ltac:(intros x Hx; pose proof (io_no _ _ _ _ _ _ IO) as NO0; pose proof (io_os _ _ _ _ _ _ IO) as SEPos; pose proof (io_ow _ _ _ _ _ _ IO) as SEPow; pose proof (io_op _ _ _ _ _ _ IO) as SEPop; pose proof (io_oh _ _ _ _ _ _ IO) as SEPoh; pose proof (io_oS _ _ _ _ _ _ IO) as SEPoS;
                          unfold apart in SEPos, SEPow, SEPop, SEPoh, SEPoS; unfold fw_W; cbn [outside]; lia)
                    ST2 ZS2 EO) as SINV2.
      rewrite Z.add_0_r in SINV2. pose proof RA as (ART2 & MI2 & WM2 & STK2).
      pose proof (proj1 SAME') as EL'. pose proof SAME as (EL & _). rewrite EL in EL'.
      assert (LV' : forall cc, In cc (dchunks L) -> In cc (rt_live RT Σ')) by (intros cc Hcc; rewrite EL'; rewrite <- EL; exact (LV cc Hcc)).
      assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (pose proof SINV2 as (_ & ENV2 & _); exact (de_low _ _ _ _ _ _ ENV2)).
      remember (fill_window X) as X1 eqn:EX1.
      assert (EFm : rl_fill X flush = (if (ds_lookahead X1 <=? MAX_MATCH) && (flush =? Z_NO_FLUSH) then (X1, Some (LRet need_more))
                                       else if ds_lookahead X1 =? 0 then (X1, Some LBreak) else (X1, None))).
      { unfold rl_fill, MAX_MATCH. replace (ds_lookahead X <=? 258) with true by (symmetry; apply Z.leb_le; lia). cbv zeta.
        rewrite <- EX1. reflexivity. }
      assert (EF1 : fst (rl_fill X flush) = X1) by (rewrite EFm; destruct (_ && _); [|destruct (_ =? 0)]; reflexivity).
      rewrite EF1 in RLA1.
      pose proof SINV2 as (_ & _ & _ & _ & FR2 & _). unfold FRRB in FR2.
      unfold Z_NO_FLUSH, MAX_MATCH in EFm.
      destruct (Z.eq_dec flush 0) as [F0|F0]; [destruct (Z_le_gt_dec (ds_lookahead X1) 258) as [LL|LL]|].
      * (* Z_NO_FLUSH, lookahead <= 258: need_more *)
        replace (ds_lookahead X1 <=? 258) with true in EFm by (symmetry; apply Z.leb_le; lia).
        replace (flush =? 0) with true in EFm by (symmetry; apply Z.eqb_eq; exact F0). cbv beta iota in EFm. cbn [andb] in EFm.
        pose proof (rleB_f2ret RT AF Σ' L flush lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL LV'
                      X1 (wz 0xa3e5c) t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 x26 t3 t4 t5 t6 F2 fc2 m2 ART2 ST2 FR2 ltac:(lia) F0) as W.
        walk_cps W c2 Hc2' Σ' MST. intros c3 Hc3. clear Hc2'.
        destruct (ASTA_unpack RT Σ' _ _ c3 Hc3) as (ms3 & (y1 & y5 & y6 & y7 & y8 & y9 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y19 & y20 & y21 & y22 & y23 & y24 & y25 & y26 & y27 & y28 & y29 & y30 & y31 & ->) & Hc3'). clear Hc3.
        exact (KRET Σ' X1 EFm y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 F2 fc2 m2 _ _ _ _ c3 SINV2 Hc3').
      * (* Z_NO_FLUSH, lookahead > 258 *)
        replace (ds_lookahead X1 <=? 258) with false in EFm by (symmetry; apply Z.leb_gt; lia).
        replace (ds_lookahead X1 =? 0) with false in EFm by (symmetry; apply Z.eqb_neq; lia). cbn [andb] in EFm. cbv beta iota in EFm.
        pose proof (WINVRB_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0 _ _ _ _ _ _ _ _ SINV2) as W2.
        pose proof (RINVB_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0 SPH ONO _ _ _ _ _ _ _ _ SINV2) as AM2.
        refine (KQR_close T Σ' _ c2 _ Hc2').
        apply (rleB_f2go RT AF Σ' L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL IO LV' LOW' HFL
                 (KQR T Σ') m2 X1 (wz 0xa3e5c) t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 x26 t3 t4 t5 t6 F2 fc2 m2 zq1 zq2 zq3 zqv AM2 W2 ltac:(lia) ltac:(lia)).
        -- intros L3. unfold ERSB. intros y1 y5 y10 y11 y13 y14 y15 y16 y17 y26 y29 y30 y31 F3 fc3 m3 zr1 zr2 zr3 zrv W3.
           apply evt_done. intros c3 Hc3.
           exact (KSCAN Σ' X1 EFm L3 y1 y5 y10 y11 y13 y14 y15 y16 y17 y26 y29 y30 y31 F3 fc3 m3 zr1 zr2 zr3 zrv c3 (ROW W3 SINV2) Hc3).
        -- intros L3. exfalso. lia.
      * (* another flush *)
        replace (flush =? 0) with false in EFm by (symmetry; apply Z.eqb_neq; exact F0). rewrite andb_false_r in EFm. cbv beta iota in EFm.
        destruct (Z.eq_dec (ds_lookahead X1) 0) as [L0|L0].
        -- replace (ds_lookahead X1 =? 0) with true in EFm by (symmetry; apply Z.eqb_eq; exact L0). cbv beta iota in EFm.
           pose proof (rleB_f2brk RT AF Σ' L flush lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL LV' HFL
                         X1 (wz 0xa3e5c) t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 x26 t3 t4 t5 t6 F2 fc2 m2 ART2 ST2 FR2 L0 F0) as W.
           walk_cps W c2 Hc2' Σ' MST. intros c3 Hc3. clear Hc2'.
           exact (KBRK Σ' X1 EFm (wz 0xa3e5c) t0 t1 t2 (wz flush) a1 (wz 0) a3 a4 a5 a6 a7 x26 t3 t4 t5 t6 F2 fc2 m2 _ _ _ _ c3 SINV2 Hc3).
        -- replace (ds_lookahead X1 =? 0) with false in EFm by (symmetry; apply Z.eqb_neq; exact L0). cbv beta iota in EFm.
           pose proof (WINVRB_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0 _ _ _ _ _ _ _ _ SINV2) as W2.
           pose proof (RINVB_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0 SPH ONO _ _ _ _ _ _ _ _ SINV2) as AM2.
           refine (KQR_close T Σ' _ c2 _ Hc2').
           apply (rleB_f2go RT AF Σ' L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL IO LV' LOW' HFL
                    (KQR T Σ') m2 X1 (wz 0xa3e5c) t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 x26 t3 t4 t5 t6 F2 fc2 m2 zq1 zq2 zq3 zqv AM2 W2 ltac:(lia) ltac:(lia)).
           ++ intros L3. unfold ERSB. intros y1 y5 y10 y11 y13 y14 y15 y16 y17 y26 y29 y30 y31 F3 fc3 m3 zr1 zr2 zr3 zrv W3.
              apply evt_done. intros c3 Hc3.
              exact (KSCAN Σ' X1 EFm L3 y1 y5 y10 y11 y13 y14 y15 y16 y17 y26 y29 y30 y31 F3 fc3 m3 zr1 zr2 zr3 zrv c3 (ROW W3 SINV2) Hc3).
           ++ intros L3. unfold ERB9. intros y1 y5 y10 y11 y12 y13 y14 y15 y16 y17 y26 y29 y30 y31 F3 fc3 m3 zr1 zr2 zr3 zrv W3.
              apply evt_done. intros c3 Hc3.
              exact (KLIT Σ' X1 EFm L3 y1 y5 y10 y11 y12 y13 y14 y15 y16 y17 y26 y29 y30 y31 F3 fc3 m3 zr1 zr2 zr3 zrv c3 (ROW W3 SINV2) Hc3).
  -
    assert (EF : rl_fill X flush = (X, None)).
    { unfold rl_fill, MAX_MATCH. replace (ds_lookahead X <=? 258) with false by (symmetry; apply Z.leb_gt; lia). reflexivity. }
    pose proof (WINVRB_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0 _ _ _ _ _ _ _ _ SINV) as W0.
    pose proof (RINVB_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0 SPH ONO _ _ _ _ _ _ _ _ SINV) as AM.
    refine (KQR_close T Σc _ c _ Hc).
    apply (rleB_head_hi RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL IO LV LOW
             (KQR T Σc) m X x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x29 x30 x31 F fc m zp1 zp2 zp3 zresv AM W0 ltac:(lia)).
    unfold ERSB. intros y1 y5 y10 y11 y13 y14 y15 y16 y17 y26 y29 y30 y31 F3 fc3 m3 zr1 zr2 zr3 zrv W3.
    apply evt_done. intros c3 Hc3.
    exact (KSCAN Σc X EF ltac:(lia) y1 y5 y10 y11 y13 y14 y15 y16 y17 y26 y29 y30 y31 F3 fc3 m3 zr1 zr2 zr3 zrv c3 (ROW W3 SINV) Hc3).
Qed.
End FILL.
