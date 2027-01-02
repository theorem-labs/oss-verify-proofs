(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Zg_slowA_fill.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Zg_slowA_fill.v from live:BOBB/Zg_slowA_fill.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 4a7c45e6f67b8f4d874c3783cb5cc6b8 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ZBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.P.Z_fw_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateBlk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflSafeW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflFast1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflFast6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflSlow2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflSlow6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_slowA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_slowA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_slowA_fillw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_slowA_hash.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_slowA_lm.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_slowA_kit2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_slowA_kit3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section FILL.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HFW : fill_window_cpsG RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis LO : lo + ZA_SLOW_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp_.
Hypothesis IO : dio_sepAG haG L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).
Hypothesis HFL : 0 <= flush <= 5.

Local Notation SI := (SINVA RT Σ0 L wsG hsG lbG flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation CARGS := (RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me) (only parsing).
Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

(* B 1.4 (                        DEV d1): the fill glue over the 1.4 fillw (d2): the fill_window call state is head_lo's 1.4 end state, the frame has 5 junk words, fillRA's free callee-saved register is s11 (x27), and fill_window returns to SL_FILL_RA        . *)
Lemma slowA_fillg : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  strip_ok wsG hsG X flush -> cs_avail_in (ds_strm X) < 2^31 -> P.Z_defl_iface.din_tie inp X ->
  - 2 ^ 62 <= ds_block_start X < 2 ^ 62 ->
  0 <= rt_credit RT Σc ->
  (forall Σ' X1, st_fill X flush = (X1, Some (LRet need_more)) -> SKAret RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me T Σ' k 0 X1) ->
  (forall Σ' X1, st_fill X flush = (X1, Some LBreak) -> KTL RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me T Σ' k X1) ->
  (forall Σ' X1, st_fill X flush = (X1, None) -> 3 <= ds_lookahead X1 -> KHQ RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me T Σ' k X1) ->
  (forall Σ' X1, st_fill X flush = (X1, None) -> ds_lookahead X1 < 3 -> 3 <= ds_match_length X1 ->
                 KD2 RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me T Σ' k (prev_st X1)) ->
  (forall Σ' X1, st_fill X flush = (X1, None) -> ds_lookahead X1 < 3 -> ds_match_length X1 < 3 ->
                 KLQ RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me T Σ' k (prev_st X1)) ->
  SKA RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me T Σc k SL_HEAD X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k X (RLA & FWOK & RLA1 & HOK) AIN TIE BS CR0 KRET KBRK KHASH KD KL.
  unfold SKA. intros until c. intros SINV Hc. pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN).
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  unfold ZA_SLOW_STACK, RT_STACK in LO.
  assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof (deg_live _ _ _ _ _ _ _ _ _ ENV) as LV. pose proof (deg_mi _ _ _ _ _ _ _ _ _ ENV) as MI. pose proof (deg_stk _ _ _ _ _ _ _ _ _ ENV) as STK.
  pose proof (SINVA_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH ONO _ _ _ _ _ _ _ _ _ _ _ _ _ SINV) as AM.
  change MIN_LOOKAHEAD with 262 in *.
  destruct (Z.lt_ge_cases (ds_lookahead X) 262) as [KLA|KLA].
  -
    assert (EU' : bv_unsigned (wz (sp_ + -368)) = sp_ + -368) by (apply unsigned_lit; lia).
    pose proof (slowA_head_lo (ALLOC := ALLOC) RT AF Σc L X flush rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7
      s8 s9 s10 s11 G_LO LOS SPH LAY BEL LV
                  x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x26 x27 F fc m j144 j152 j160 j192 j216 AM ST FR MI KLA ltac:(lia)) as W.
    walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
    destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (m1 & -> & MU1 & WM1 & FR1 & MUf1 & MI1) & Hc1'). clear Hc1.
    pose proof (SINVA_slots (ALLOC := ALLOC) RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      me LO LOS SPH LAY BEL IO ONO Σc k X m m1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  SINV MUf1 ltac:(lia) ltac:(lia) MU1 WM1 MI1 FR1) as SINV1.
    pose proof SINV1 as (_ & ENV1 & _ & _ & _ & ST1 & ZS1 & OUT1 & _ & DIN1).

    apply (HFW Σc PMc (wz SL_FILL_RA) (wz (sp_ + -368)) gp (wz TP_A) x5 x6 x7 (wz SHB) (wz (dl_As L + 172))
             (wz (dl_As L)) (wz 261) x12 x13 x14 x15 x16 x17 (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 144) 3)) (wz (Z.shiftr (dl_As L + 120) 3))
             (wz (Z.shiftr (dl_As L + 96) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (dl_As L + 128)) (wz (Z.shiftr (dl_As L + 172) 3)) x27
             (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)) (wz (dl_As L + 168)) F fc m1 L wsG hsG lbG X inp (Z.of_nat (length rest0)) lo FDO MST eq_refl eq_refl).
    + split; [exists zp1, zp2, zp3, zresv; exact ZS1| exact ST1].
    + exact DIN1.
    + exact TIE.
    + rewrite EU'. exact ENV1.
    + rewrite EU'. unfold ZA_FW_STACK, RT_STACK. lia.
    + pose proof SAME as (_ & _ & _ & CR). unfold ZA_FW_COST. lia.
    + rewrite EU'. unfold dlay_belowAG in *. lia.
    + eapply dio_sepAG_lower; [| exact IO]. first [rewrite EU'; lia| rewrite EU; lia].
    + eapply ino_same; [exact SAME| | exact INO]. first [rewrite EU'; lia| rewrite EU; lia].
    + apply FWOK. lia.
    + exact AIN.
    + exact BS.
    + exact Hc1'.
    + intros c2 (Σ' & Hc2 & SAME'). clear Hc1'.
      destruct (ASTA_unpack RT Σ' _ _ c2 Hc2) as (ms2 & (v & m2 & RST & RA & PRESc & [ZS2 ST2]) & Hc2'). clear Hc2.
      destruct RST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F2 & fc2 & ->).
      rewrite EU' in RA, PRESc. unfold SL_FILL_RA in Hc2'. rewrite (ret_pc_even 0x92bd4) in Hc2' by lia.
      destruct ZS2 as (zq1 & zq2 & zq3 & zqv & ZS2).
      pose proof (fill_window_keep X) as KEEP. unfold fw_keep in KEEP.
      assert (EO : cs_out_rev (ds_strm (fill_window X)) = cs_out_rev (ds_strm X)) by (decompose [and] KEEP; assumption). clear KEEP.
      pose proof (SINVA_call (ALLOC := ALLOC) RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        me LOS SPH LAY BEL IO INO ONO Σc Σ' k 0 X (fill_window X) m1 m2
                    _ _ _ _ _ _ _ _ _ _ _ _ _ (fw_W L wsG hsG lbG lo (sp_ + -368)) SINV1 RA ltac:(unfold ZA_FW_COST in SAME'; exact SAME') PRESc
                    ltac:(intros x Hx; unfold slow_W in Hx; unfold fw_W; cbn [outside] in Hx |- *; lia)
                    ltac:(intros x Hx; unfold fw_W; cbn [outside]; lia)
                    ltac:(intros x Hx; pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0; pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos; pose proof (iog_ow _ _ _ _ _ _ _ _ _ IO) as SEPow; pose proof (iog_op _ _ _ _ _ _ _ _ _ IO) as SEPop; pose proof (iog_oh _ _ _ _ _ _ _ _ _ IO) as SEPoh; pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as SEPoS;
                          unfold apart in SEPos, SEPow, SEPop, SEPoh, SEPoS; unfold fw_W; cbn [outside]; lia)
                    ST2 ZS2 EO) as SINV2.
      rewrite Z.add_0_r in SINV2. pose proof RA as (ART2 & MI2 & WM2 & STK2).
      pose proof (SINVA_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH ONO _ _ _ _ _ _ _ _ _ _ _ _ _ SINV2) as AM2.
      pose proof (proj1 SAME') as EL'. pose proof SAME as (EL & _). rewrite EL in EL'.
      assert (LV' : forall cc, In cc (dchunksAG L wsG hsG lbG) -> In cc (rt_live RT Σ')) by (intros cc Hcc; rewrite EL'; rewrite <- EL; exact (LV cc Hcc)).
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
        pose proof (slowA_f2ret (ALLOC := ALLOC) RT AF Σ' L X1 flush lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8
          s9 s10 s11 G_LO LOS SPH LAY BEL LV'
                      t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 x27 t3 t4 t5 t6 F2 fc2 m2 j144 j152 j160 j192 ART2 ST2 FR2 ltac:(lia) EC2) as W.
        walk_cps W c2 Hc2' Σ' MST. intros c3 Hc3. clear Hc2'.
        destruct (ASTA_unpack RT Σ' _ _ c3 Hc3) as (ms3 & (y1 & y5 & y6 & y7 & y8 & y9 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y19 & y20 & y21 & y22 & y23 & y24 & y25 & y26 & y27 & y28 & y29 & y30 & y31 & ->) & Hc3'). clear Hc3.
        eapply (KRET Σ' X1 EFm); [exact SINV2| exact Hc3'].
      * assert (FNZ : flush <> 0 \/ 262 <= ds_lookahead X1).
        { apply andb_false_iff in EC. destruct EC as [EC|EC]; [right; apply Z.ltb_ge in EC; lia| left; apply Z.eqb_neq in EC; exact EC]. }
        destruct (Z.eq_dec (ds_lookahead X1) 0) as [L0|L0].
        --
           replace (ds_lookahead X1 =? 0) with true in EFm by (symmetry; apply Z.eqb_eq; lia).
           assert (F1 : flush <> 0) by lia.
           pose proof (slowA_f2tail (ALLOC := ALLOC) RT AF Σ' L X1 flush lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7
             s8 s9 s10 s11 G_LO LOS SPH LAY BEL LV'
                         t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 x27 t3 t4 t5 t6 F2 fc2 m2 j144 j152 j160 j192 ART2 ST2 FR2 L0 F1 ltac:(lia)) as W.
           walk_cps W c2 Hc2' Σ' MST. intros c3 Hc3. clear Hc2'.
           destruct (ASTA_unpack RT Σ' _ _ c3 Hc3) as (ms3 & -> & Hc3'). clear Hc3.
           eapply (KBRK Σ' X1 EFm); [exact SINV2| exact Hc3'].
        -- replace (ds_lookahead X1 =? 0) with false in EFm by (symmetry; apply Z.eqb_neq; lia).

           assert (Hsnd : snd (st_fill X flush) = None) by (rewrite EFm; reflexivity).
           pose proof (proj1 (HOK Hsnd)) as SV1. rewrite EFm in SV1. cbn [fst] in SV1. clear Hsnd.
           pose proof (si_ml _ SV1) as Rml. pose proof (si_ms _ SV1) as Rms.
           destruct (Z.lt_ge_cases (ds_lookahead X1) 3) as [K3|K3].
           ++
              assert (F1 : flush <> 0) by lia.
              pose proof (slowA_f2lo (ALLOC := ALLOC) RT AF Σ' L X1 flush rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5
                s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL LV'
                            t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 x27 t3 t4 t5 t6 F2 fc2 m2 j144 j152 j160 j192 AM2 MI2 STK2 ST2 FR2 ltac:(lia) F1 ltac:(lia) Rml Rms) as W.
              walk_cps W c2 Hc2' Σ' MST. intros c3 Hc3. clear Hc2'.
              destruct (ASTA_unpack RT Σ' _ _ c3 Hc3) as (ms3 & (m3 & y10 & y12 & y13 & -> & MU3 & WM3 & MI3 & STK3 & ST3 & FR3 & MUf3) & Hc3'). clear Hc3.
              pose proof (SINVA_frst (ALLOC := ALLOC) RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 me LO LOS SPH LAY BEL IO AL ONO Σ' k X1 (prev_st X1) m2 m3
                            _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV2 MUf3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) MU3 WM3 MI3 STK3 FR3 ST3 eq_refl) as SINV3.
              destruct (Z.le_gt_cases 3 (ds_match_length X1)) as [M3|M3].
              ** replace (3 <=? ds_match_length X1) with true in Hc3' by (symmetry; apply Z.leb_le; lia).
                 eapply (KD Σ' X1 EFm K3 M3); [exact SINV3| exact Hc3'].
              ** replace (3 <=? ds_match_length X1) with false in Hc3' by (symmetry; apply Z.leb_gt; lia).
                 eapply (KL Σ' X1 EFm K3 M3); [exact SINV3| exact Hc3'].
           ++
              pose proof (slowA_f2hash (ALLOC := ALLOC) RT AF Σ' L X1 flush lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6
                s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL LV'
                            t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 x27 t3 t4 t5 t6 F2 fc2 m2 j144 j152 j160 j192 ART2 ST2 FR2 K3 ltac:(lia) FNZ ltac:(lia)) as W.
              walk_cps W c2 Hc2' Σ' MST. intros c3 Hc3. clear Hc2'.
              eapply (KHASH Σ' X1 EFm K3); [exact SINV2| exact Hc3].
  -
    assert (EF : st_fill X flush = (X, None)).
    { unfold st_fill. change MIN_LOOKAHEAD with 262. replace (ds_lookahead X <? 262) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. }
    pose proof (slowA_head_hi (ALLOC := ALLOC) RT AF Σc L X flush rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7
      s8 s9 s10 s11 G_LO LOS SPH LAY BEL LV
                  x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x26 x27 F fc m j144 j152 j160 j192 j216 AM ST FR MI KLA ltac:(lia)) as W.
    walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
    destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (m1 & -> & MU1 & WM1 & FR1 & MUf1 & MI1) & Hc1'). clear Hc1.
    pose proof (SINVA_slots (ALLOC := ALLOC) RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      me LO LOS SPH LAY BEL IO ONO Σc k X m m1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  SINV MUf1 ltac:(lia) ltac:(lia) MU1 WM1 MI1 FR1) as SINV1.
    eapply (KHASH Σc X EF ltac:(lia)); [exact SINV1| exact Hc1'].
Qed.
End FILL.
