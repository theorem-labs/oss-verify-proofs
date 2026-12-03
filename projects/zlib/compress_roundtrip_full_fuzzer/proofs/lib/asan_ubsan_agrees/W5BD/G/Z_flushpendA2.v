(* W5BD clone (                         ,                       ): W5BR/G/Z_flushpendA2.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_flushpendA2.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Z_flushpendA2.v from live:BOBB/Z_flushpendA2.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 4767cbfd6eced9d077f99c99b1ea6d2e *)
(* [comment removed for export] *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_flushpend.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.SendModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFast1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFastM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateSafe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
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
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_rlkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_flushpendA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section FP2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Lemma fp_tail_DST : forall {wsG hsG lbG : Z} (m2 m3 : mem) L d1 flen k1 k2 k3 k4 k5,
  DSTAGs haI bosegs m2 L d1 wsG hsG lbG -> munch [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] m2 m3 ->
  rw_cells bosegs m3 (dl_As L) (dsA_cells L (fp_tail d1 flen) k1 k2 k3 k4 k5) -> DSTAGs haI bosegs m3 L (fp_tail d1 flen) wsG hsG lbG.
Proof.
  intros wsG hsG lbG m2 m3 L d1 flen k1 k2 k3 k4 k5 D2 MU3 GA3. open_DSTAGs D2. clear GA. tr_groupsAGs MU3.
  unfold fp_tail in GA3 |- *. cbv zeta in GA3 |- *.
  destruct (ds_pending d1 - flen =? 0);
    (constructor; [exists k1, k2, k3, k4, k5; exact GA3| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                  | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS| exact LAY| assumption| assumption]).
Qed.

Theorem flush_pending_proofA : flush_pending_cpsA RT.
Proof.
  unfold flush_pending_cpsA.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L wsG hsG lbG d rest0 nin lo.
  intros FDO MST -> -> [ZS ST] OUT ENV DEPTH CRED BEL IO INO FPOK PBL RAO ROOM. intros T c Hc Hk.
  pose proof (denvAG_geom RT AF Σ m L _ _ _ _ lo ENV) as (G_LOS & G_SLO & G_As & G_Aw & G_Ap & G_Ah & G_Ab & G_SPH).
  destruct ENV as [ART0 MI0 ST0 LOW TOP AL SP0 LV HOME ZSH FRM LIBm].
  unfold ZA_FP_STACK, RT_STACK in DEPTH.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (stg_lay _ _ _ _ _ _ _ _ _ ST) as LAY. pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  assert (G_LO : lo + 128 <= sp_) by lia.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (shome_range RT AF Σ m _ _ ART0 HOME) as (FR0 & FRr1).

  assert (WC : wclient (fp_W L wsG hsG lbG rest0 lo sp_) (rt_live RT Σ) (rt_frames RT Σ) lo).
  { unfold fp_W. apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia|].
    apply wclient_cons; [intros x Hx; home_ac|].
    apply wclient_cons; [intros x Hx; right; right; left; exists (dl_As L), 5968; split; [apply LV; do 4 right; left; reflexivity| lia]|].
    apply wclient_cons; [intros x Hx; right; right; left; exists (dl_Ab L), (4 * lbG); split; [apply LV; left; reflexivity| lia]|].
    apply wclient_cons; [| apply wclient_nil].
    intros x Hx. destruct INO as [E|(p & kk & INp & P1 & P2)]; [rewrite E in Hx; cbn in Hx; lia|].
    right; right; left. exists p, kk. split; [exact INp| lia]. }
  assert (AM : forall m', munch (fp_W L wsG hsG lbG rest0 lo sp_) m m' -> wmono bosegs m m' -> ART RT Σ m')
    by (intros m' MU WM; exact (ART_of_munch RT AF Σ m m' _ lo ART0 LOW MU WM WC)).
  destruct ZS as (zp1 & zp2 & zp3 & zresv & ZS).

  pose proof (fp_w1 RT AF TRFB Σ L d rest0 nin lo sp_ gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m
                G_LO G_LOS G_SPH LAY BEL IO LOW LV AM FPOK PBL RAO ROOM
                ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc zp1 zp2 zp3 zresv ST0 MI0 (af_client_consts RT AF Σ m ART0) ST ZS ZSH OUT) as W.
  rewrite <- ESP in W.
  walk_cps W c Hc Σ MST. intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m0' & j0 & x5 & x6 & x7 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x28 & x29 & x30 & x31 & F1 & fc1 & -> & MU0 & WM0 & MI0' & ST0' & FRM0 & ZS0 & ZSH0 & DST0 & OUT0) & Hc1'). clear Hc1.

  set (d1 := tr_flush_bits d) in *. set (flen := fp_len d1) in *.
  assert (EF : flush_pending d = if flen =? 0 then d1 else fp_tail d1 flen) by exact (flush_pending_eq d).
  pose proof (P.Z_flushpend.tr_flush_bits_strm d) as ES. fold d1 in ES.
  pose proof FPOK as [BI FPK]. rewrite PBL in BI, FPK. cbv zeta in FPK. fold d1 in FPK. fold flen in FPK. destruct FPK as (RP & RPB & RPO0 & RPO1 & RTO).
  assert (FL : 0 <= flen <= cs_avail_out (ds_strm d) /\ flen <= ds_pending d1).
  { subst flen. unfold fp_len. rewrite ES, wrap32_id by lia. destruct (Z.ltb_spec (cs_avail_out (ds_strm d)) (ds_pending d1)); lia. }
  assert (EU112 : bv_unsigned (wz (sp_ + -112)) = sp_ + -112) by (apply unsigned_lit; lia).
  destruct (Z.eq_dec flen 0) as [F0|F0].
  -
    pose proof (fp_w1r L d lo sp_ gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO G_LOS G_SPH
                  ra x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 F1 fc1 m0' j0 F0 MI0' FRM0 ST0') as W. unfold fpR in W.
    walk_cps W c1 Hc1' Σ MST. intros c2 Hc2. clear Hc1'.
    apply Hk. exists Σ. split; [| split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [unfold ZA_FP_COST; lia| exact (fun _ h => h)]]]]]].
    eapply ASTA_conseq; [exact Hc2|]. intros ms (u0 & u1 & u2 & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & F2 & fc2 & -> & STK2).
    exists v0, m0'. split; [rewrite ESP; unfold ret_stF; exn_16; reflexivity|].
    split; [split; [exact (AM m0' MU0 WM0)| split; [exact MI0'| split; [exact WM0| exact STK2]]]|].
    split; [intros a Ha Ho; apply MU0; exact Ho|].
    rewrite EF. replace (flen =? 0) with true by (symmetry; apply Z.eqb_eq; exact F0).
    split; [split; [exists zp1, zp2, zp3, zresv; rewrite ES; exact ZS0| exact DST0]| rewrite ES; exact OUT0].
  -
    assert (FP : 0 < flen) by lia.
    destruct (stg_A _ _ _ _ _ _ _ _ _ DST0) as (h1 & h2 & h3 & h4 & h5 & GA0).
    pose proof (fp_w1m RT AF Σ L d rest0 nin lo sp_ gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m G_LO G_LOS G_SPH LAY BEL IO LOW LV AM FPOK PBL RAO ROOM ra
                  x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 F1 fc1 m0' j0 zp1 zp2 zp3 zresv h1 h2 h3 h4 h5 FP MI0' MU0 WM0 ST0' FRM0 ZS0 ZSH0 GA0 DST0 OUT0) as W. unfold fpR in W.
    walk_cps W c1 Hc1' Σ MST. intros c2 Hc2. clear Hc1'.
    destruct (ASTA_unpack RT Σ _ _ c2 Hc2) as (ms2 & (m1 & y5 & y6 & y7 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & F2 & fc2 & -> & MU1 & WM1 & MI1 & ST1 & FR1 & ZS1 & ZSH1 & GA1 & DST1 & OUT1) & Hc2'). clear Hc2.
    unfold fpR in Hc2'.

    set (kk := length (cs_out_rev (ds_strm d))) in *.
    set (sl := arr_slice (ds_pending_buf d1) (ds_pending_out d1) flen).
    pose proof (stg_pend _ _ _ _ _ _ _ _ _ DST1) as Gpend. unfold dpendGs in Gpend.
    pose proof (u8arr_sub_bytes bosegs m1 (dl_Ab L) _ (Z.to_nat (ds_pending_out d1)) (Z.to_nat flen) Gpend ltac:(rewrite av8_length; lia)) as SRC.
    rewrite av8_slice in SRC by lia. rewrite Z2Nat.id in SRC by lia. fold sl in SRC. fold (zb8 sl) in SRC.
    assert (LBS : length (zb8 sl) = Z.to_nat flen) by (unfold zb8; rewrite length_map; subst sl; apply P.Z_dkit.arr_slice_length').
    assert (LBZ : Z.of_nat (length (zb8 sl)) = flen) by (rewrite LBS; lia).
    unfold dout in OUT1.
    assert (OL0 : (kk <= length rest0)%nat).
    { pose proof ROOM as RM. rewrite EF in RM. replace (flen =? 0) with false in RM by (symmetry; apply Z.eqb_neq; exact F0).
      unfold fp_tail in RM. cbv zeta in RM. rewrite ES in RM.
      destruct (ds_pending d1 - flen =? 0); dsred in RM; unfold cs_emit in RM; dsred in RM; rewrite rev_append_rev, length_app, length_rev in RM; lia. }
    assert (KL : (kk + Z.to_nat flen <= length rest0)%nat).
    { pose proof ROOM as RM. rewrite EF in RM. replace (flen =? 0) with false in RM by (symmetry; apply Z.eqb_neq; exact F0).
      unfold fp_tail in RM. cbv zeta in RM. rewrite ES in RM.
      destruct (ds_pending d1 - flen =? 0); dsred in RM; unfold cs_emit in RM; dsred in RM; rewrite rev_append_rev, length_app, length_rev, P.Z_dkit.arr_slice_length' in RM; lia. }
    pose proof (outv_length rest0 (ds_strm d) OL0) as OL.
    destruct (u8arr_split3 bosegs m1 (dl_NO L) _ kk (Z.to_nat flen) OUT1 ltac:(rewrite OL; exact KL)) as (O1 & _ & O3).
    pose proof (proj2 OUT1) as WR1. rewrite OL in WR1.
    assert (NE : rest0 <> []) by (intros E; rewrite E in KL; cbn in KL; lia).
    destruct INO as [E|(p & pk & INp & P1 & P2)]; [exact (False_ind _ (NE E))|].
    pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as (NO0 & _ & NOlo). pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEPob. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos.
    pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as SEPoS. pose proof (iog_zo _ _ _ _ _ _ _ _ _ IO) as SEPzo. unfold apart, sh_apart in SEPob, SEPos, SEPoS, SEPzo.
    assert (INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ)) by (apply LV; left; reflexivity).
    assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
    apply (MCPY Σ PMc (wz (symaddr (Symbols.AsanUbsan.s_flush_pending + 0xf4)%Z)) (wz (sp_ + -112)) gp (wz TP_A) y5 y6 y7 (wz (dl_As L)) (wz (dl_As L + 40))
             (wz (dl_NO L + Z.of_nat kk)) (wz (dl_Ab L + ds_pending_out d1)) (wz flen) x13 y14 y15 y16 y17
             (wz (dl_S L)) (wz (dl_S L + 32)) (wz flen) (wz (dl_As L + 32)) (wz (dl_S L + 24)) (wz SHB) (wz (Z.shiftr (dl_As L + 40) 3 + SHB))
             (wz (Z.shiftr (dl_S L + 32) 3 + SHB)) (wz (Z.shiftr (dl_As L + 32) 3 + SHB)) (wz (Z.shiftr (dl_S L + 24) 3 + SHB)) y28 y29 y30 y31 F2 fc2 m1
             (dl_NO L + Z.of_nat kk) (dl_Ab L + ds_pending_out d1) (zb8 sl) lo FDO MST).
    + reflexivity.
    + reflexivity.
    + rewrite LBZ. reflexivity.
    + lia.
    + lia.
    + lia.
    + exact SRC.
    + rewrite LBZ. exact (checked_src_live RT AF Σ m1 (wz (sp_ + -112)) lo (dl_Ab L) (4 * lbG) (dl_Ab L + ds_pending_out d1) flen (AM m1 MU1 WM1) INb ltac:(lia) ltac:(lia) LOW).
    + rewrite LBZ. exact (checked_dst_live RT AF Σ m1 (wz (sp_ + -112)) p pk (dl_NO L + Z.of_nat kk) flen (AM m1 MU1 WM1) INp ltac:(lia) ltac:(lia) ltac:(lia)).
    + rewrite LBZ. lia.
    + exact (AM m1 MU1 WM1).
    + exact MI1.
    + unfold call_ok. rewrite EU112. split; [exact ST1|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - AL G_LO. subst sp_. Z.div_mod_to_equations. lia.
    + exact Hc2'.
    + intros c3 Hc3. clear Hc2'.
      destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & (m2 & RS3 & (ART2 & MI2 & WM2 & ST2) & PRES2 & BS2) & Hc3'). clear Hc3.
      destruct RS3 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F3 & ->).
      rewrite EU112 in ST2, PRES2. rewrite LBZ in PRES2. rewrite (ret_pc_even (symaddr (Symbols.AsanUbsan.s_flush_pending + 0xf4)%Z)) in Hc3' by lia.

      set (dd := dl_NO L + Z.of_nat kk) in *.
      assert (PW : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -112) x /\ ~ (dd <= x < dd + flen)) (bv_unsigned a) -> m2 a = m1 a)
        by (intros a [H1 H2]; exact (PRES2 a H1 H2)).
      assert (FR2 : rw_cells bosegs m2 (sp_ + -112) (CB 8 j0 :: fpA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
      { apply (rw_cells_agree bosegs m1 m2 _ _ FR1). apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| |].
        - unfold fpA_saved. cbn [cells_size csize Nat.add]. lia.
        - intros x Hx. unfold fpA_saved in Hx. cbn [cells_size csize Nat.add] in Hx. split; [left; unfold USTACK_TOP in *; lia| lia]. }
      assert (ZS2 : rw_cells bosegs m2 (dl_S L) (zs_call_cells haI L (ds_strm d) zp1 zp2 zp3 zresv)).
      { apply (rw_cells_agree bosegs m1 m2 _ _ ZS1). apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| |].
        - unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app]. lia.
        - intros x Hx. unfold zs_call_cells, zs_priv_cells in Hx. cbn [cells_size csize Nat.add app] in Hx.
          split; [home_ac| lia]. }
      assert (ZSH2 : zsh bosegs m2 (dl_S L) 14).
      { eapply (shome_zsh_keep RT AF _ m1 m2 _ _ _ (dl_S L) HOME); [lia| exact ZSH1| eassumption| home_incl|]. intros a Ha Hfs.
        pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
        apply PRES2; unfold wa; rewrite unsigned_lit by lia.
        - right; right; right; right. exact Hfs.
        - lia. }
      assert (GA2 : rw_cells bosegs m2 (dl_As L) (dsA_cells L d1 h1 h2 h3 h4 h5)).
      { apply (rw_cells_agree bosegs m1 m2 _ _ GA1). apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| |].
        - unfold dsA_cells. cbn [cells_size csize Nat.add]. lia.
        - intros x Hx. unfold dsA_cells in Hx. cbn [cells_size csize Nat.add] in Hx.
          split; [right; right; left; exists (dl_As L), 5968; split; [exact INs| lia]| lia]. }
      assert (DST2 : DSTAGs haI bosegs m2 L d1 wsG hsG lbG).
      { apply (DSTAGs_agree haI bosegs m1 m2 L d1 DST1). apply (ag_blocksAGs_of_pw haI _ m1 m2 L LAY PW).
        intros x Hx. destruct (in_dchunksAG L wsG hsG lbG x Hx) as (q & qn & INq & Rq). split.
        - right; right; left. exists q, qn. split; [apply LV; exact INq| exact Rq].
        - pose proof (iog_ow _ _ _ _ _ _ _ _ _ IO) as S1. pose proof (iog_op _ _ _ _ _ _ _ _ _ IO) as S2. pose proof (iog_oh _ _ _ _ _ _ _ _ _ IO) as S3.
          unfold apart in S1, S2, S3. unfold in_dblocksAG in Hx. lia. }
      assert (O1' : u8arr bosegs m2 (dl_NO L) (firstn kk (outv rest0 (ds_strm d)))).
      { apply (u8arr_agree bosegs m1 m2 _ _ O1). rewrite length_firstn, OL, Nat.min_l by lia.
        apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| lia|]. intros x Hx. split; [right; right; left; exists p, pk; split; [exact INp| lia]| lia]. }
      assert (O3' : u8arr bosegs m2 (dd + flen) (skipn (kk + Z.to_nat flen) (outv rest0 (ds_strm d)))).
      { replace (dd + flen) with (dl_NO L + Z.of_nat kk + Z.of_nat (Z.to_nat flen)) by lia.
        apply (u8arr_agree bosegs m1 m2 _ _ O3). rewrite length_skipn, OL.
        apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| lia|]. intros x Hx. split; [right; right; left; exists p, pk; split; [exact INp| lia]| lia]. }
      assert (NEW : u8arr bosegs m2 dd (zb8 sl)).
      { split; [exact BS2|]. rewrite LBZ. apply (wr_at_transport bosegs m1 m2); [| exact WM2].
        apply (wr_at_sub m1 (dl_NO L) (Z.of_nat (length rest0))); [exact WR1| lia| lia| lia]. }
      assert (OUT2 : u8arr bosegs m2 (dl_NO L) (outv rest0 (cs_emit (ds_strm d) sl))).
      { rewrite outv_emit by (subst sl kk; rewrite P.Z_dkit.arr_slice_length'; exact KL).
        apply u8arr_app. split; [exact O1'|]. rewrite length_firstn, OL, Nat.min_l by lia.
        apply u8arr_app. split; [exact NEW|]. rewrite LBZ. subst sl. rewrite P.Z_dkit.arr_slice_length'. exact O3'. }
      clear O1 O3 O1' O3' NEW WR1 PW.

      assert (AM2 : forall m', munch [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] m2 m' -> wmono bosegs m2 m' -> ART RT Σ m').
      { intros m' MU WM. apply (ART_of_munch RT AF Σ m2 m' _ lo ART2 LOW MU WM).
        apply wclient_cons; [intros x Hx; home_ac|].
        apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (dl_As L), 5968. split; [exact INs| lia]. }
      pose proof (fp_w2 RT AF Σ L d rest0 nin lo sp_ gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO G_LOS G_SPH LAY BEL IO LOW LV FPOK PBL RAO ROOM
                    ra u0 u1 u2 (wz dd) b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F3 fc2 m2 j0 zp1 zp2 zp3 zresv h1 h2 h3 h4 h5 FP MI2 AM2 FR2 ST2 ZS2 ZSH2 GA2) as W.
      unfold fpR in W.
      walk_cps W c3 Hc3' Σ MST. intros c4 Hc4. clear Hc3'.
      apply Hk. exists Σ. split; [| split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [unfold ZA_FP_COST; lia| exact (fun _ h => h)]]]]]].
      eapply ASTA_conseq; [exact Hc4|].
      intros ms (m3 & (w0 & w1 & w2 & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & w3 & w4 & w5 & w6 & F4 & fc4 & -> & STK3) & MU3 & WM3 & MI3 & ZS3 & ZSH3 & (k1 & k2 & k3 & k4 & k5 & GA3)).
      exists v0, m3. split; [rewrite ESP; unfold ret_stF; exn_16; reflexivity|].
      split; [split; [exact (AM2 m3 MU3 WM3)| split; [exact MI3| split; [exact (wmono_trans _ _ _ _ WM1 (wmono_trans _ _ _ _ WM2 WM3))| exact STK3]]]|].
      split.
      { intros a Ha Ho. pose proof Ho as Ho'. unfold fp_W in Ho'. cbn [outside] in Ho'. destruct Ho' as (Ho1 & Ho2 & Ho3 & Ho4 & Ho5 & _).
        rewrite (MU3 a) by (cbn [outside]; split; [exact Ho2| split; [lia| exact I]]).
        rewrite (PRES2 a); [apply MU1; exact Ho| | lia].
        apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) sp_); [exact Ha| auto| auto| lia]. }
      rewrite EF. replace (flen =? 0) with false by (symmetry; apply Z.eqb_neq; exact F0).
      assert (OUT3 : u8arr bosegs m3 (dl_NO L) (outv rest0 (cs_emit (ds_strm d) sl))).
      { apply (u8arr_agree bosegs m2 m3 _ _ OUT2). rewrite outv_length by (rewrite P.Z_dkit.cs_emit_out_len; subst sl kk; rewrite P.Z_dkit.arr_slice_length'; exact KL).
        apply (agree_iv_of_munch _ m2 m3 _ _ MU3); [lia| lia| cbn [disjoint_from]; lia]. }
      split.
      { split; [exists zp1, zp2, zp3, zresv; exact ZS3|].
        change (tr_flush_bits d) with d1 in GA3. change (fp_len d1) with flen in GA3. exact (fp_tail_DST m2 m3 L d1 flen k1 k2 k3 k4 k5 DST2 MU3 GA3). }
      { unfold dout, fp_tail. cbv zeta. destruct (ds_pending d1 - flen =? 0); dsred; rewrite ES; dsred; exact OUT3. }
Qed.
End FP2.
