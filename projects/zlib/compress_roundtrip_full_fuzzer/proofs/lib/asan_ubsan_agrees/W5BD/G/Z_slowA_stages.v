(* W5BD clone (                         ,                       ): W5BR/G/Z_slowA_stages.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_slowA_stages.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Z_slowA_stages.v from live:BOBb/Z_slowA_stages.v, source md5                                  *)
(* [comment removed for export] *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_defl_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_slow_kit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_slow_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateBlk.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSafeW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFast1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFast6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSlow2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSlow3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSlow6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.LmatchModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kitR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_kit2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_hash.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_lm.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_misc.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_lit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_dist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)

























(* w5b-carry P4: the RT text's asegs notation dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section STG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis LO : lo + ZA_SLOW_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp_.
Hypothesis IO : dio_sepAG haI L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).

Local Notation SI := (SINVA RT Σ0 L wsG hsG lbG flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation KHQ' := (KHQ RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation KD2' := (KD2 RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation KLQ' := (KLQ RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation KDI' := (KDI RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation KLT' := (KLT RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation SKA' := (SKA RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation SKAret' := (SKAret RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation KSA' := (KSA RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation KSB' := (KSB RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.
Local Notation SH96 := (Z_slowA_hash.SH96 L).
Local Notation SHML := (Z_slowA_hash.SHML L).

Local Ltac sinva_open SINV :=
  pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN);
  pose proof (deg_live _ _ _ _ _ _ _ _ _ ENV) as LV; pose proof (deg_low _ _ _ _ _ _ _ _ _ ENV) as LOW;
  pose proof (SINVA_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH ONO _ _ _ _ _ _ _ _ _ _ _ _ _ SINV) as AM;   (*                     the 1.4 SINVA's 13 binders, as          's          dist1 / tail1 *)
  pose proof (WINV_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me _ _ _ _ _ _ _ _ _ _ _ _ _ SINV) as W0.

Lemma stage_hash : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  strip_inv X -> 3 <= ds_lookahead X -> ds_w_size X = wsG -> ds_hash_size X = hsG ->
  (let s := hash_st X in let hh := hash_hh X in
   0 <= ds_prev_length s <= 258 /\ 0 <= ds_max_lazy_match s < 2^31 /\ ds_w_size s = wsG /\ 0 <= ds_strstart s <= 65536 /\
   ds_match_length s = 2 /\ 0 <= hh < 65536 /\ 0 <= ds_strategy s <= 4 /\ (sl_lm_cond s hh = true -> lm_ok s hh) /\ strip_inv (st_lm s hh)) ->
  (3 <= ds_prev_length (st_lm (hash_st X) (hash_hh X)) -> KD2' T Σc k (st_lm (hash_st X) (hash_hh X))) ->
  (ds_prev_length (st_lm (hash_st X) (hash_hh X)) < 3 -> KLQ' T Σc k (st_lm (hash_st X) (hash_hh X))) ->
  KHQ' T Σc k X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k X SV LA3 WS HS (Rpl & Rlazy & WS' & Rss & ML2 & Rhh & Rstrat & LMOK & SVF) KD KL.
  unfold KHQ. intros until c. intros SINV Hc. sinva_open SINV.
  pose proof BEL as BEL'. below_openAG BEL'. unfold ZA_SLOW_STACK, RT_STACK in LO.
  assert (G_LO : lo + 512 <= sp_) by lia. assert (G_LO2 : lo + 1024 <= sp_) by lia.
  set (s' := st_lm (hash_st X) (hash_hh X)) in *.
  pose proof (slowA_hash RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL IO LV
    (*                     the 1.4 post of slowA_lm (Z_slowA_lm.EDL): KD2's / KLQ's state, the 5-word frame *)
    (fun ms => exists (F' : bvmap 5 word) (fc' : fcsr0) (m' : mem) (y5 y6 y7 y11 y12 y13 y16 y17 y19 : word) (zq1 zq2 zq3 : list byte) (zqv : word),
       ms = MS (slowRA L sp_ gp (wz TP_A) y5 y6 y7 (wz 3) y11 y12 y13 (wz (ds_prev_length s'))
                      (wz (dl_As L + 160)) y16 y17 y19 (wz (Z.shiftr (dl_As L + 172) 3)) (wz (Z.shiftr (dl_As L + 164) 3 + SHB)) (wz (Z.shiftr (dl_As L + 112) 3))
                      (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (Z.shiftr (dl_As L + 96) 3)) (wz (Z.shiftr (dl_As L + 176) 3 + SHB)))
               F' (wz (if 3 <=? ds_prev_length s' then SL_DEC2 else SL_LITQ)) fc' None m' (seg_rom bosegs)
       /\ WINV L wsG hsG lbG flush rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m s' m' (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 128) 3))
            (wz (Z.shiftr (dl_As L + 144) 3)) SHML (wz (Z.shiftr (dl_As L + 140) 3)) zq1 zq2 zq3 zqv)
    m X x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 F fc m j144 j152 j160 j192 zp1 zp2 zp3 zresv AM W0 SV LA3 WS HS) as W.
  lazymatch type of W with ?E -> _ =>
    assert (HE : E); [| specialize (W HE)] end.
  { apply (slowA_lm RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO2 LOS SPH LAY BEL IO LV LOW _ m);
      [exact AM| exact Rpl| exact Rlazy| exact WS'| exact Rss| exact ML2| exact Rhh| exact Rstrat| exact LMOK| exact SVF|].
    unfold EDL. intros. apply evt_done. subst s'. exn_16. split; [reflexivity| eassumption]. }
  walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (F' & fc' & m1 & y5 & y6 & y7 & y11 & y12 & y13 & y16 & y17 & y19 & zq1 & zq2 & zq3 & zqv & -> & W1) & Hc1'). clear Hc1.
  pose proof (SINVA_of_WINV RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W1) as SINV1.
  destruct (Z.le_gt_cases 3 (ds_prev_length s')) as [P3|P3].
  - replace (3 <=? ds_prev_length s') with true in Hc1' by (symmetry; apply Z.leb_le; lia).
    eapply (KD P3); [exact SINV1| exact Hc1'].
  - replace (3 <=? ds_prev_length s') with false in Hc1' by (symmetry; apply Z.leb_gt; lia).
    eapply (KL P3); [exact SINV1| exact Hc1'].
Qed.

Lemma stage_dec2 : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  3 <= ds_prev_length X <= 258 -> 0 <= ds_match_length X <= 258 ->
  (dist_cond X = true -> KDI' T Σc k X) ->
  (dist_cond X = false -> KLQ' T Σc k X) ->
  KD2' T Σc k X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k X Rpl Rml KD KL.
  unfold KD2. intros until c. intros SINV Hc. sinva_open SINV.
  pose proof BEL as BEL'. below_openAG BEL'. unfold ZA_SLOW_STACK, RT_STACK in LO.
  assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof (slowA_dec2 RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL IO LV LOW
                m X x5 x6 x7 x10 x11 x12 x13 x16 x17 x19 F fc m zp1 zp2 zp3 zresv AM W0 Rml ltac:(lia)) as W.
  walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (Z.le_gt_cases (ds_match_length X) (ds_prev_length X)) as [C|C].
  - replace (ds_match_length X <=? ds_prev_length X) with true in Hc1 by (symmetry; apply Z.leb_le; lia).
    eapply KD; [| exact SINV| exact Hc1]. unfold dist_cond. replace (3 <=? ds_prev_length X) with true by (symmetry; apply Z.leb_le; lia). replace (ds_match_length X <=? ds_prev_length X) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
  - replace (ds_match_length X <=? ds_prev_length X) with false in Hc1 by (symmetry; apply Z.leb_gt; lia).
    eapply KL; [| exact SINV| exact Hc1]. unfold dist_cond. replace (ds_match_length X <=? ds_prev_length X) with false by (symmetry; apply Z.leb_gt; lia). apply andb_false_r.
Qed.

Lemma stage_litq : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  strip_inv X -> ds_w_size X = wsG -> ds_lit_bufsize X = lbG ->
  (ds_match_available X <> 0 -> 1 <= ds_strstart X) ->
  (ds_match_available X = 0 -> 0 <= ds_strstart X < 2^31 /\ 0 <= ds_lookahead X < 2^31) ->
  (ds_match_available X = 0 -> SKA' T Σc k SL_HEAD (avail0_st X)) ->
  (ds_match_available X <> 0 -> ds_sym_next X + 3 <> ds_sym_end X -> KLT' T Σc k (slit1 X)) ->
  (ds_match_available X <> 0 -> ds_sym_next X + 3 = ds_sym_end X -> KSB' T Σc k (slit1 X)) ->
  KLQ' T Σc k X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k X SV WS LBS SS1 RAV KAV KLT0 KSB0.
  pose proof SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rpl Rpm Rma Rstrat Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  unfold KLQ. intros until c. intros SINV Hc. sinva_open SINV.
  pose proof BEL as BEL'. below_openAG BEL'. unfold ZA_SLOW_STACK, RT_STACK in LO.
  assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof (slowA_litq RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL IO LV LOW
                m X x5 x6 x7 x10 x11 x12 x13 x14 x16 x17 x19 F fc m zp1 zp2 zp3 zresv AM W0 Rma) as W.
  walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (Z.eq_dec (ds_match_available X) 0) as [MA|MA].
  -
    replace (ds_match_available X =? 0) with true in Hc1 by (symmetry; apply Z.eqb_eq; lia). rewrite MA in Hc1.
    destruct (RAV MA) as [R1 R2].
    pose proof (slowA_avail RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL IO LV LOW
                  m X x5 x6 x7 x12 x13 x14 x16 x17 x19 F fc m zp1 zp2 zp3 zresv AM W0 R1 R2) as W2.
    walk_cps W2 c1 Hc1 Σc MST. intros c2 Hc2. clear Hc1.
    destruct (ASTA_unpack RT Σc _ _ c2 Hc2) as (ms2 & (m2 & y10 & -> & W2') & Hc2'). clear Hc2.
    pose proof (SINVA_of_WINV RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W2') as SINV2.
    eapply (KAV MA); [exact SINV2| exact Hc2'].
  -
    replace (ds_match_available X =? 0) with false in Hc1 by (symmetry; apply Z.eqb_neq; lia).
    pose proof (slowA_lit RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL IO LV LOW
                  m X x5 x6 x7 (wz (Z.shiftr (dl_As L + 168) 3 + SHB)) x12 x13 x14 x16 x17 x19 x10 F fc m zp1 zp2 zp3 zresv AM W0 SV (SS1 MA) ltac:(lia) WS LBS) as W2.
    walk_cps W2 c1 Hc1 Σc MST. intros c2 Hc2. clear Hc1.
    destruct (ASTA_unpack RT Σc _ _ c2 Hc2) as (ms2 & (m2 & y5 & y6 & y7 & y10 & y13 & y15 & y16 & y17 & -> & W2') & Hc2'). clear Hc2.
    pose proof (SINVA_of_WINV RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W2') as SINV2.
    unfold litXA in Hc2'.
    destruct (Z.eq_dec (ds_sym_next X + 3) (ds_sym_end X)) as [SB|SB].
    + replace (ds_sym_next X + 3 =? ds_sym_end X) with true in Hc2' by (symmetry; apply Z.eqb_eq; lia).
      eapply (KSB0 MA SB); [exact SINV2| exact Hc2'].
    + replace (ds_sym_next X + 3 =? ds_sym_end X) with false in Hc2' by (symmetry; apply Z.eqb_neq; lia).
      eapply (KLT0 MA SB); [exact SINV2| exact Hc2'].
Qed.

Lemma stage_dist : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  strip_inv X -> dist_cond X = true -> sdist_ok wsG X -> 1 <= ds_lookahead X <= 65536 ->
  ds_w_size X = wsG -> ds_hash_size X = hsG -> ds_lit_bufsize X = lbG ->
  (snd (st_sdist X) = false -> SKA' T Σc k SL_HEAD (fst (st_sdist X))) ->
  (snd (st_sdist X) = true -> KSA' T Σc k (fst (st_sdist X))) ->
  KDI' T Σc k X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k X SV DC DOK RLA WS HS LBS KH KA.
  unfold KDI. intros until c. intros SINV Hc. sinva_open SINV.
  pose proof BEL as BEL'. below_openAG BEL'. unfold ZA_SLOW_STACK, RT_STACK in LO.
  assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof (slowA_dist RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL IO LV LOW
                m X x5 x6 x7 x10 x11 x12 x13 x16 x17 x19 (wz (Z.shiftr (dl_As L + 176) 3 + SHB)) F fc m zp1 zp2 zp3 zresv AM W0 SV DC DOK RLA WS HS LBS) as W.
  walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (F' & fc' & m1 & y5 & y6 & y7 & y10 & y13 & y14 & y15 & y16 & y17 & zq1 & zq2 & zq3 & zqv & W1 & [[NB ->]|[BF ->]]) & Hc1'); clear Hc1;
    pose proof (SINVA_of_WINV RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W1) as SINV1.
  - eapply (KH NB); [exact SINV1| exact Hc1'].
  - eapply (KA BF); [exact SINV1| exact Hc1'].
Qed.

Lemma stage_ltail : forall (T : TSet) (Σc : rts RT) (k : Z) (Y : deflate_state),
  0 <= ds_strstart Y < 2^31 -> 0 <= ds_lookahead Y < 2^31 -> 0 <= cs_avail_out (ds_strm Y) < 2^31 ->
  (cs_avail_out (ds_strm Y) = 0 -> SKAret' T Σc k 0 (ltail_st Y)) ->
  (cs_avail_out (ds_strm Y) <> 0 -> SKA' T Σc k SL_HEAD (ltail_st Y)) ->
  KLT' T Σc k Y.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k Y Rss Rla Rao KR KH.
  unfold KLT. intros until c. intros SINV Hc. sinva_open SINV.
  pose proof BEL as BEL'. below_openAG BEL'. unfold ZA_SLOW_STACK, RT_STACK in LO.
  assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof (slowA_ltail RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL IO LV LOW
                m Y x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x26 x27 F fc m j144 j152 j160 j192 zp1 zp2 zp3 zresv AM W0 Rss Rla Rao) as W.
  walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (m1 & y11 & y12 & W1 & [[A0 ->]|[A0 ->]]) & Hc1'); clear Hc1;
    pose proof (SINVA_of_WINV RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W1) as SINV1.
  - eapply (KR A0); [exact SINV1| exact Hc1'].
  - eapply (KH A0); [exact SINV1| exact Hc1'].
Qed.
End STG.
