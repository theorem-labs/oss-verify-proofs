(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Zg_fwA.v md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* w5b-carry P4 (          ): W5B/A/Zg_fwA.v from live:BOBB/Zg_fwA.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 88b4d69d2e4dc337c926ee94946b9f82 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ZBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.P.Z_fw_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.P.Z_fw_slide.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.P.Z_fw_read.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_tr_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.P.Zg_fw_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.P.Zg_fw_insert.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZChecksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflStored1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zg_adler32_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_rlkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_fwA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_fwA_w0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_fwA_sloop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_fwA_slide.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_fwA_read.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_fwA_tail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_fwA_high.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_fwA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_readbufA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_fwA_w0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_fwA_high.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_fwA_slide.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_fwA_read.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_fwA_ins.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_fwA_tail.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.BOBB.Zg_crc32_ifaceB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Lemma fw_insert_strm : forall s, ds_strm (fw_insert s) = ds_strm s.
Proof.
  intros s. unfold fw_insert. destruct (_ <=? _); [| reflexivity]. cbv zeta.
  lazymatch goal with |- ds_strm (fill_window_insert ?n ?s2 ?str) = _ =>
    destruct (P.Zg_fw_insert.fill_window_insert_shape n s2 str) as (pv & hd & ih & ins & E & _ & _); rewrite E end.
  dsred. reflexivity.
Qed.

Section FWG.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.
Hypothesis MSET : memset_icontractV RT e_asan_memset.
Hypothesis ADL : adler32_specA.
Hypothesis CRC32 : Zg_crc32_ifaceB.crc32_specB RT.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Variables (Σ : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (d : deflate_state) (inp : list Z) (nout lo sp_ : Z).
Context `{SZR : szR d wsG hsG lbG}.
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (v8 v16 v24 : word) (c72 : cell) (me : mem) (T : TSet).
Hypothesis C72 : csize c72 = 8%nat.
Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis ENV : denvAG RT Σ me L wsG hsG lbG sp_ lo.
Hypothesis LO : lo + 512 <= sp_.
Hypothesis DEPTH : lo + ZA_FW_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp_.
Hypothesis IO : dio_sepAG haG L wsG hsG lbG (zlength inp) nout lo sp_.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ) (dl_NI L) (zlength inp) \/ in_stk RT Σ sp_ (dl_NI L) (zlength inp).
Hypothesis Hk : forall c', dpostA RT Σ PMc ra (wz sp_) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (fw_W L wsG hsG lbG lo sp_) ZA_FW_COST me
                             (fun _ m' => DREPAGs haG bosegs m' L (fill_window d) wsG hsG lbG) c' -> realizes bosegs c'
                               T.
Let S := dl_S L.
Let FRa := let s := dl_As L in
  [C8 v8; C8 v16; C8 v24; C8 (wz (s + 140)); C8 (wz (s + 144)); C8 (wz (s + 5960)); C8 (wz (s + 132)); C8 (wz (s + 176)); C8 (wz (s + 152)); c72].
Let FRb := let s := dl_As L in
  [C8 (wz (wsG - 262)); C8 (wz (Z.shiftr (s + 104) 3 + SHB)); C8 (wz (s + 104)); C8 (wz (s + 172)); C8 (wz wsG);
   C8 (wz (Z.shiftr (s + 80) 3 + SHB)); C8 (wz (s + 80)); C8 (wz (Z.shiftr s 3 + SHB)); C8 (wz (Z.shiftr (s + 96) 3 + SHB)); C8 (wz (s + 96)); C8 (wz s);
   C8 (wz (Z.shiftr (s + 180) 3 + SHB)); C8 (wz (Z.shiftr (s + 172) 3 + SHB))] ++ fwA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.
Let GI := GINV RT Σ L wsG hsG lbG lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 c72 me.
Lemma G_LO2 : lo + 1024 <= sp_. Proof. clear C72. unfold ZA_FW_STACK, RT_STACK in DEPTH. lia. Qed.

Lemma glue_highg : forall X m zp1 zp2 zp3 zresv (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31 : word) F (fc : fcsr0) c,
  GI X m zp1 zp2 zp3 zresv -> fw_wf wsG hsG X ->
  fill_window_high X = fill_window d -> ds_strm X = ds_strm (fill_window d) ->
  ASTA RT Σ PMc (eq (MS (fwR L sp_ gp (wz TP_A) (wz (dl_As L + 172)) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31)
                        F (wz FW_HIGH) fc None m (seg_rom bosegs))) c ->
  realizes bosegs c T.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until c. intros G FW EQF EQS Hc. pose proof G as (AM & PRES & WMe & MI & STK & [FR1 FR2] & ZSH & ST & ZS). unfold GI, GINV, S, FRa, FRb in *.
  pose proof FW as FW'. destruct FW' as [Wws _ Wwl Wwsz Wpl _ Whs _ Whl _ _ Wins Wlook Wsl Wms _ Whw Wni Wai Winl Wti _ _ _ _ Wpb Whb _].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  assert (EU' : bv_unsigned (wz (sp_ + -288)) = sp_ + -288) by (apply unsigned_lit; lia).
  pose proof (AM m (munch_refl _ m) (wmono_refl bosegs m)) as HA.
  pose proof DEPTH as DEPTH'. unfold ZA_FW_STACK, RT_STACK in DEPTH'.
  destruct (Z.le_gt_cases (ds_window_size X) (ds_high_water X)) as [C0|C0].
  { pose proof (fwA_h0g RT AF Σ L X lo sp_ gp (wz TP_A) v8 v16 v24 c72 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra C72 LO LOS SPH LAY BEL LV FW
                  x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31 F fc m m zp1 zp2 zp3 zresv
                  AM (munch_refl _ m) (wmono_refl bosegs m) MI STK ST FR1 FR2 ZS ZSH (or_introl C0)) as W.
    walk_cps W c Hc Σ MST. intros c1 Hc1. exact (G_fin RT Σ PMc L d lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 c72 me T C72 LO LOS SPH Hk X m zp1 zp2 zp3 zresv _ F fc c1 G EQF EQS Hc1). }
  destruct (Z.lt_ge_cases (ds_high_water X) (ds_strstart X + ds_lookahead X)) as [C1|C1].
  -
    set (curr := ds_lookahead X + ds_strstart X). set (init := P.Z_fw_model.fwh_init_a X).
    assert (RI : 0 <= init /\ curr + init <= (2 * wsG) /\ init <= 258).
    { subst init curr. unfold P.Z_fw_model.fwh_init_a, WIN_INIT, MAX_MATCH. cbv zeta.
      destruct (Z.ltb_spec 258 (ds_window_size X - (ds_strstart X + ds_lookahead X))); lia. }
    pose proof (fwA_hAg RT AF Σ L X lo sp_ gp (wz TP_A) v8 v16 v24 c72 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra C72 LO LOS SPH LAY BEL LV FW
                  x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31 F fc m HA ST FR1 FR2 C0 C1) as W. fold curr init in W.
    walk_cps W c Hc Σ MST. intros c1 Hc1. clear Hc.
    pose proof (stg_win _ _ _ _ _ _ _ _ _ ST) as Gwin. unfold dwinGs in Gwin.
    apply (MSET Σ PMc (wz FW_MSA_RA) (wz (sp_ + -288)) gp (wz TP_A) x5 x6 x7 (wz init) (wz curr) (wz (dl_Aw L + curr)) (wz 0) (wz init) (wz 0) x14 x15 x16 x17
             x18 (wz (dl_As L + 5952)) x20 x21 x22 (wz (Z.shiftr (dl_As L + 5952) 3 + SHB))
             (wz (dl_As L + 120)) (wz (dl_As L + 128)) (wz (dl_As L + 112)) (wz (dl_As L + 88)) x28 x29 x30 x31
             F fc m (dl_Aw L + curr) init z8 lo FDO MST).
    + reflexivity. + reflexivity. + reflexivity. + lia. + lia.
    + exact (checked_dst_live RT AF Σ m (wz (sp_ + -288)) (dl_Aw L) (2 * wsG) (dl_Aw L + curr) init HA (G_INw RT Σ L LV) ltac:(lia) ltac:(lia) ltac:(lia)).
    + exact HA. + exact MI.
    + unfold call_ok. rewrite EU'. split; [exact STK|]. split; [exact LOW|]. unfold ZA_FW_STACK, RT_STACK, USTACK_TOP in *. split; [lia|]. split; [lia|].
      clear - GRw GRh GRl GRwa GRha GRla AL LO. Z.div_mod_to_equations. lia.
    + exact Hc1.
    + intros c2 Hc2. clear Hc1.
      destruct (ASTA_unpack RT Σ _ _ c2 Hc2) as (ms2 & (m2 & RS2 & RA2 & PRES2 & ZB2) & Hc2'). clear Hc2.
      destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
      rewrite EU' in RA2, PRES2. unfold FW_MSA_RA in Hc2'. rewrite (ret_pc_even 0x89e10) in Hc2' by lia. pose proof RA2 as (ART2 & MI2 & WM2 & STK2).
      destruct (G_icpt (ALLOC := ALLOC) RT AF Σ L lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 c72 me C72
        ENV LO LOS LAY BEL LOW LV AL X m m2 zp1 zp2 zp3 zresv (sp_ + -288) (dl_Aw L + curr) init AM PRES WMe FR1 FR2 ZSH
        ST ZS RA2 PRES2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
        as (AM2 & PRESm2 & WMe2 & _ & _ & FR1' & FR2' & ZSH2 & ZS2 & AGs & AGp & AGh & AGb).

      pose proof (win_splice RT Σ m m2 L (av8 (ds_window X) (2 * wsG)) (sp_ + -288) curr init (repeat z8 (Z.to_nat init)) Gwin (av8_zlength (ds_window X) (2 * wsG) ltac:(lia))
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PRES2 (G_INw RT Σ L LV) ZB2 ltac:(rewrite repeat_length; lia) WM2) as WIN2.
      replace (Z.to_nat curr + Z.to_nat init)%nat with (Z.to_nat (curr + init)) in WIN2 by lia.
      change z8 with (Z_to_bv 8 0) in WIN2. rewrite <- (P.Z_fw_model.av8_fill0 (ds_window X) (2 * wsG) curr init) in WIN2 by lia.
      pose proof (DST_rewindow (ALLOC := ALLOC) m m2 L X _ ST AGs AGp AGh AGb WIN2 ltac:(rewrite arr_len_fill;
        reflexivity)) as DST2.
      assert (G2 : GI (set_window X (arr_fill (ds_window X) curr init 0)) m2 zp1 zp2 zp3 zresv).
      { split; [exact AM2|]. split; [exact PRESm2|]. split; [exact WMe2|]. split; [exact MI2|]. split; [exact STK2|]. split; [split; [exact FR1'| exact FR2']|]. split; [exact ZSH2|].
        split; [exact DST2| exact ZS2]. }
      pose proof (fwA_hA2g (ALLOC := ALLOC) RT AF Σ L X lo sp_ gp (wz TP_A) v8 v16 v24 c72 s11 s10 s9 s8 s7 s6 s5 s4 s3
        s2 s1 s0 ra C72 LO LOS SPH LAY BEL LV FW
                    u0 u1 u2 (wz (dl_Aw L + curr)) b1 b2 b3 b4 b5 b6 b7 x18 x20 x21 x22 u3 u4 u5 u6 F2 fc m2 m2 zp1 zp2 zp3 zresv
                    (set_window X (arr_fill (ds_window X) curr init 0)) init curr
                    AM2 (munch_refl _ m2) (wmono_refl bosegs m2) MI2 STK2 DST2 FR1' FR2' ZS2 ZSH2 ltac:(lia) ltac:(lia) ltac:(lia)) as W2.
      walk_cps W2 c2 Hc2' Σ MST. intros c3 Hc3.
      apply (G_fin RT Σ PMc L d lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 c72 me T C72 LO LOS SPH Hk (set_window X (arr_fill (ds_window X) curr init 0)) m2 zp1 zp2 zp3 zresv (set_high_water (set_window X (arr_fill (ds_window X) curr init 0)) (curr + init))
               F2 fc c3 G2); [| exact EQS| exact Hc3].
      rewrite <- EQF, (P.Z_fw_model.fwh_a X) by lia. subst curr init.
      rewrite (Z.add_comm (ds_strstart X) (ds_lookahead X)). reflexivity.
  - destruct (Z.lt_ge_cases (ds_high_water X) (ds_strstart X + ds_lookahead X + 258)) as [C2|C2].
    +
      set (hw := ds_high_water X). set (init := P.Z_fw_model.fwh_init_b X).
      assert (RI : 0 <= init /\ hw + init <= (2 * wsG) /\ init <= 258).
      { subst init hw. unfold P.Z_fw_model.fwh_init_b, WIN_INIT, MAX_MATCH. cbv zeta.
        destruct (Z.ltb_spec (ds_window_size X - ds_high_water X) (ds_strstart X + ds_lookahead X + 258 - ds_high_water X)); lia. }
      pose proof (fwA_hBg RT AF Σ L X lo sp_ gp (wz TP_A) v8 v16 v24 c72 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra C72 LO LOS SPH LAY BEL LV FW
                    x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31 F fc m HA ST FR1 FR2 C0 C1 C2) as W. fold hw init in W.
      walk_cps W c Hc Σ MST. intros c1 Hc1. clear Hc.
      pose proof (stg_win _ _ _ _ _ _ _ _ _ ST) as Gwin. unfold dwinGs in Gwin.
      apply (MSET Σ PMc (wz FW_MSB_RA) (wz (sp_ + -288)) gp (wz TP_A) x5 x6 x7 (wz init) (wz (ds_lookahead X + ds_strstart X)) (wz (dl_Aw L + hw)) (wz 0) (wz init)
               (wz 1) (wz 0) x15 x16 x17 x18 (wz (dl_As L + 5952)) x20 x21 x22 (wz (Z.shiftr (dl_As L + 5952) 3 + SHB))
               (wz (dl_As L + 120)) (wz (dl_As L + 128)) (wz (dl_As L + 112)) (wz (dl_As L + 88)) x28 x29 x30 x31
               F fc m (dl_Aw L + hw) init z8 lo FDO MST).
      * reflexivity. * reflexivity. * reflexivity. * lia. * lia.
      * exact (checked_dst_live RT AF Σ m (wz (sp_ + -288)) (dl_Aw L) (2 * wsG) (dl_Aw L + hw) init HA (G_INw RT Σ L LV) ltac:(lia) ltac:(lia) ltac:(lia)).
      * exact HA. * exact MI.
      * unfold call_ok. rewrite EU'. split; [exact STK|]. split; [exact LOW|]. unfold ZA_FW_STACK, RT_STACK, USTACK_TOP in *. split; [lia|]. split; [lia|].
        clear - GRw GRh GRl GRwa GRha GRla AL LO. Z.div_mod_to_equations. lia.
      * exact Hc1.
      * intros c2 Hc2. clear Hc1.
        destruct (ASTA_unpack RT Σ _ _ c2 Hc2) as (ms2 & (m2 & RS2 & RA2 & PRES2 & ZB2) & Hc2'). clear Hc2.
        destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
        rewrite EU' in RA2, PRES2. unfold FW_MSB_RA in Hc2'. rewrite (ret_pc_even 0x89e78) in Hc2' by lia. pose proof RA2 as (ART2 & MI2 & WM2 & STK2).
        destruct (G_icpt (ALLOC := ALLOC) RT AF Σ L lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 c72 me
          C72 ENV LO LOS LAY BEL LOW LV AL X m m2 zp1 zp2 zp3 zresv (sp_ + -288) (dl_Aw L + hw) init AM PRES WMe FR1 FR2
          ZSH ST ZS RA2 PRES2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
          as (AM2 & PRESm2 & WMe2 & _ & _ & FR1' & FR2' & ZSH2 & ZS2 & AGs & AGp & AGh & AGb).
        pose proof (win_splice RT Σ m m2 L (av8 (ds_window X) (2 * wsG)) (sp_ + -288) hw init (repeat z8 (Z.to_nat init)) Gwin (av8_zlength (ds_window X) (2 * wsG) ltac:(lia))
                      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PRES2 (G_INw RT Σ L LV) ZB2 ltac:(rewrite repeat_length; lia) WM2) as WIN2.
        replace (Z.to_nat hw + Z.to_nat init)%nat with (Z.to_nat (hw + init)) in WIN2 by lia.
        change z8 with (Z_to_bv 8 0) in WIN2. rewrite <- (P.Z_fw_model.av8_fill0 (ds_window X) (2 * wsG) hw init) in WIN2 by lia.
        pose proof (DST_rewindow (ALLOC := ALLOC) m m2 L X _ ST AGs AGp AGh AGb WIN2 ltac:(rewrite arr_len_fill;
          reflexivity)) as DST2.
        assert (G2 : GI (set_window X (arr_fill (ds_window X) hw init 0)) m2 zp1 zp2 zp3 zresv).
        { split; [exact AM2|]. split; [exact PRESm2|]. split; [exact WMe2|]. split; [exact MI2|]. split; [exact STK2|]. split; [split; [exact FR1'| exact FR2']|]. split; [exact ZSH2|].
          split; [exact DST2| exact ZS2]. }
        pose proof (fwA_hB2g (ALLOC := ALLOC) RT AF Σ L X lo sp_ gp (wz TP_A) v8 v16 v24 c72 s11 s10 s9 s8 s7 s6 s5 s4
          s3 s2 s1 s0 ra C72 LO LOS SPH LAY BEL LV FW
                      u0 u1 u2 (wz (ds_lookahead X + ds_strstart X)) (wz (dl_Aw L + hw)) b1 b2 b3 b4 b5 b6 b7 x18 x20 x21 x22 u3 u4 u5 u6 F2 fc m2 m2 zp1 zp2 zp3 zresv
                      (set_window X (arr_fill (ds_window X) hw init 0)) init
                      AM2 (munch_refl _ m2) (wmono_refl bosegs m2) MI2 STK2 DST2 FR1' FR2' ZS2 ZSH2 ltac:(lia) ltac:(cbn [ds_high_water set_window]; lia) ltac:(cbn [ds_high_water set_window]; lia)) as W2.
        walk_cps W2 c2 Hc2' Σ MST. intros c3 Hc3.
        apply (G_fin RT Σ PMc L d lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 c72 me T C72 LO LOS SPH Hk (set_window X (arr_fill (ds_window X) hw init 0)) m2 zp1 zp2 zp3 zresv
                 (set_high_water (set_window X (arr_fill (ds_window X) hw init 0)) (ds_high_water (set_window X (arr_fill (ds_window X) hw init 0)) + init))
                 F2 fc c3 G2); [| exact EQS| exact Hc3].
        rewrite <- EQF, (P.Z_fw_model.fwh_b X) by (unfold WIN_INIT, MAX_MATCH; lia). subst hw init. dsred. reflexivity.
    +
      pose proof (fwA_h0g RT AF Σ L X lo sp_ gp (wz TP_A) v8 v16 v24 c72 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra C72 LO LOS SPH LAY BEL LV FW
                    x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31 F fc m m zp1 zp2 zp3 zresv
                    AM (munch_refl _ m) (wmono_refl bosegs m) MI STK ST FR1 FR2 ZS ZSH (or_intror C2)) as W.
      walk_cps W c Hc Σ MST. intros c1 Hc1. exact (G_fin RT Σ PMc L d lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 c72 me T C72 LO LOS SPH Hk X m zp1 zp2 zp3 zresv _ F fc c1 G EQF EQS Hc1).
Qed.

Lemma glue_tailg : forall X m zp1 zp2 zp3 zresv n (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x21 x28 x29 x30 x31 : word) F (fc : fcsr0) c,
  GI X m zp1 zp2 zp3 zresv -> fw_wf wsG hsG X -> 0 <= n -> ds_strstart X + ds_lookahead X + n <= (2 * wsG) ->
  (ds_lookahead X + n <= 261 -> cs_avail_in (ds_strm X) = 0) ->
  fill_window_high (fw_insert (set_lookahead X (ds_lookahead X + n))) = fill_window d ->
  ASTA RT Σ PMc (eq (MS (fwR L sp_ gp (wz TP_A) (wz FW_READ_RA) x5 x6 x7 (wz n) x11 x12 x13 x14 x15 x16 x17 (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) x21
                            (wz (Z.shiftr (dl_As L + 5932) 3)) x28 x29 x30 x31)
                        F (wz FW_READ_RA) fc None m (seg_rom bosegs))) c ->
  realizes bosegs c T.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until c. intros G FW Hn SLN EXIT EQF Hc. pose proof G as (AM & PRES & WMe & MI & STK & [FR1 FR2] & ZSH & ST & ZS). unfold GI, GINV, S, FRa, FRb in *.
  pose proof (fwA_tailg RT AF Σ L X inp nout lo sp_ gp (wz TP_A) v8 v16 v24 c72 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra C72 LO LOS SPH LAY BEL IO LOW LV FW
                x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x21 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv n
                AM MI STK ST FR1 FR2 ZS ZSH Hn SLN EXIT) as W.
  walk_cps W c Hc Σ MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y20 & y21 & y22 & y28 & y29 & y30 & y31 & ->
                                              & MU1 & WM1 & MI1 & STK1 & ST1 & FR1' & FR2' & ZS1 & ZSH1) & Hc1'). clear Hc1.
  set (X3 := fw_insert (set_lookahead X (ds_lookahead X + n))) in *.
  assert (FWL : fw_wf wsG hsG (set_lookahead X (ds_lookahead X + n))) by (destruct FW; constructor; dsred; first [assumption | lia]).
  destruct (fw_insert_wf wsG hsG _ FWL) as (FW3 & _ & _ & _ & _). fold X3 in FW3.
  assert (E3 : ds_strm X3 = ds_strm X) by (subst X3; rewrite fw_insert_strm; reflexivity).
  rewrite <- E3 in ZS1.
  pose proof (GINV_walk RT Σ L lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 c72 me X X3 m m1 zp1 zp2 zp3 zresv zp1 zp2 zp3 zresv G MU1 WM1 MI1 STK1 FR1' FR2' ZSH1 ST1 ZS1) as G3.
  apply (glue_highg X3 m1 zp1 zp2 zp3 zresv y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y21 y22 y28 y29 y30 y31 F fc c1 G3 FW3 EQF); [| exact Hc1'].
  rewrite <- EQF, fwh_strm. reflexivity.
Qed.

Lemma glue_readg : forall X m zp1 zp2 zp3 zresv more (x5 x6 x7 x10 x11 x12 x13 x14 x16 x17 x21 x28 x29 x30 x31 : word) F (fc : fcsr0) c,
  GI X m zp1 zp2 zp3 zresv -> din bosegs m L inp -> fw_wf wsG hsG X -> cs_avail_in (ds_strm X) < 2^31 ->
  P.Z_defl_iface.din_tie inp X -> more = ds_window_size X - ds_lookahead X - ds_strstart X -> (more = 0 -> 262 < ds_lookahead X) ->
  (cs_avail_in (ds_strm X) <> 0 -> 262 <= ds_lookahead X + more) ->
  fill_window_high (P.Z_fw_model.fwB X more) = fill_window d ->
  ASTA RT Σ PMc (eq (MS (fwR L sp_ gp (wz TP_A) (wz (dl_As L + 172)) x5 x6 x7 x10 x11 x12 x13 x14 (wz more) x16 x17 (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) x21
                            (wz (Z.shiftr (dl_As L + 5932) 3)) x28 x29 x30 x31)
                        F (wz FW_READ) fc None m (seg_rom bosegs))) c ->
  realizes bosegs c T.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until c. intros G DIN FW AI31 TIE EM ZM FULL EQF Hc. pose proof G as (AM & PRES & WMe & MI & STK & [FR1 FR2] & ZSH & ST & ZS). unfold GI, GINV, S, FRa, FRb in *.
  pose proof FW as FW'. destruct FW' as [Wws _ Wwl Wwsz Wpl _ Whs _ Whl _ _ Wins Wlook Wsl Wms _ Whw Wni Wai Winl Wti Wwr Wad1 Wad2 _ Wpb Whb Wib].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof DEPTH as DEPTH'. unfold ZA_FW_STACK, RT_STACK in DEPTH'. pose proof G_LO2 as LO2.
  assert (EU368 : bv_unsigned (wz (sp_ + -368)) = sp_ + -368) by (apply unsigned_lit; lia).
  pose proof (AM m (munch_refl _ m) (wmono_refl bosegs m)) as HA.
  destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [A0|A1].
  {
    pose proof (fwA_r0 RT AF Σ L X lo sp_ gp (wz TP_A) v8 v16 v24 c72 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra C72 LO2 LOS SPH LAY BEL LV
                  x5 x6 x7 x10 x11 x12 x13 x14 (wz more) x16 x17 (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) x21 (wz (Z.shiftr (dl_As L + 5932) 3)) x28 x29 x30 x31
                  F fc m zp1 zp2 zp3 zresv HA ST FR1 FR2 ZS ZSH A0) as W.
    walk_cps W c Hc Σ MST. intros c1 Hc1. clear Hc.
    destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (y12 & ->) & Hc1'). clear Hc1.
    rewrite (P.Z_fw_model.fwB_0 X more A0) in EQF.
    apply (glue_highg X m zp1 zp2 zp3 zresv x5 x6 x7 (wz (dl_S L)) (wz 0) y12 x13 x14 (wz more) x16 x17 (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) x21 (wz (Z.shiftr (dl_As L + 5932) 3)) x28 x29 x30 x31
             F fc c1 G FW EQF); [rewrite <- EQF, fwh_strm; reflexivity| exact Hc1']. }
  assert (Rm : 0 <= more <= (2 * wsG)) by lia.
  assert (RAI : 0 <= cs_avail_in (ds_strm X) < 2^31) by lia.
  destruct TIE as [TIE1 TIE2].
  assert (INL : cs_next_in (ds_strm X) + cs_avail_in (ds_strm X) <= zlength inp) by (rewrite TIE1, arr_len_of_list in Winl; exact Winl).
  assert (RNI : 0 <= cs_next_in (ds_strm X)) by lia.
  assert (RTI : 0 <= cs_total_in (ds_strm X) < 2^64) by lia.
  assert (BEL288 : dlay_belowAG L wsG hsG lbG lo (sp_ + -288)) by (clear - GRw GRh GRl GRwa GRha GRla BEL LO2; unfold dlay_belowAG in *; lia).
  assert (LOr : lo + 256 <= sp_ + -288) by lia. assert (SPHr : sp_ + -288 + 16 <= 2^47) by lia.
  assert (RRA : 0 <= bv_unsigned (wz FW_READ_RA) < 2^64) by (unfold FW_READ_RA; rewrite unsigned_lit by lia; lia).

  pose proof (fwA_rcg (ALLOC := ALLOC) RT AF Σ L X lo sp_ gp (wz TP_A) v8 v16 v24 c72 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1
    s0 ra C72 LO2 LOS SPH LAY BEL LV FW
                x5 x6 x7 x10 x11 x12 x13 x14 x16 x17 (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) x21 (wz (Z.shiftr (dl_As L + 5932) 3)) x28 x29 x30 x31
                F fc m zp1 zp2 zp3 zresv more HA ST FR1 FR2 ZS ZSH A1 RAI ltac:(lia)) as W.
  walk_cps W c Hc Σ MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (y13 & ->) & Hc1'). clear Hc1. unfold fwR, FW_READBUF in Hc1'.
  set (dst := dl_Aw L + ds_strstart X + ds_lookahead X) in *.
  remember (P.Z_fw_model.rb_len X more) as n eqn:En.
  pose proof (P.Zg_fw_model.rb_len_range X more ltac:(lia) ltac:(lia)) as RN. rewrite <- En in RN. destruct RN as (RN1 & RN2 & RN3).
  assert (Rn : n = more \/ n = cs_avail_in (ds_strm X)) by (rewrite En; unfold P.Z_fw_model.rb_len; destruct (Z.ltb_spec more (cs_avail_in (ds_strm X))); lia).
  destruct (Z.eq_dec n 0) as [N0|NP].
  {
    assert (M0 : more = 0) by (subst n; unfold P.Z_fw_model.rb_len in N0; destruct (Z.ltb_spec more (cs_avail_in (ds_strm X))); lia).
    pose proof (rb_w1z (ALLOC := ALLOC) L X lo (sp_ + -288) gp (wz TP_A) (wz 3) (wz (dl_As L + 180)) (wz (Z.shiftr
      (dl_As L + 120) 3)) (wz (dl_As L + 5932)) (wz (Z.shiftr (dl_As L + 112) 3)) x21
                  (wz (Z.shiftr (dl_As L + 5932) 3)) (wz SHB) (wz (dl_As L + 120)) (wz (dl_As L + 128)) (wz (dl_As L + 112)) (wz (dl_As L + 88)) m
                  LOr LOS SPHr LAY BEL288 RAI
                  (wz FW_READ_RA) x5 x6 x7 y13 x14 (wz more) x16 x17 x28 x29 x30 x31 F fc zp1 zp2 zp3 zresv dst more
                  STK MI (af_client_consts RT AF Σ m HA) ZS ZSH ltac:(lia) ltac:(lia) ltac:(rewrite <- En; exact N0) RRA) as W.
    unfold ZB_READ_BUF in W.
    walk_cps W c1 Hc1' Σ MST. intros c2 Hc2. clear Hc1'.
    destruct (ASTA_unpack RT Σ _ _ c2 Hc2) as (ms2 & (m2 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F1 & fc1 & -> & MU2 & WM2 & MI2 & STK2) & Hc2'). clear Hc2.
    unfold FW_READ_RA in Hc2'. rewrite (ret_pc_even 0x8990c) in Hc2' by lia.
    pose proof (G_below RT Σ L lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 c72 me C72 LO LOS SPH LAY BEL X m m2 zp1 zp2 zp3 zresv G MU2 WM2 MI2 STK2) as G2.
    rewrite (P.Zg_fw_model.fwB_g0 X more A1 ltac:(rewrite <- En; exact N0)) in EQF.
    exact (glue_tailg X m2 zp1 zp2 zp3 zresv 0 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' x21 t3' t4' t5' t6' F1 fc1 c2 G2 FW ltac:(lia) ltac:(lia)
             ltac:(intros; exfalso; lia) EQF Hc2'). }

  pose proof (rb_w1m (ALLOC := ALLOC) L X inp nout lo (sp_ + -288) gp (wz TP_A) (wz 3) (wz (dl_As L + 180)) (wz
    (Z.shiftr (dl_As L + 120) 3)) (wz (dl_As L + 5932)) (wz (Z.shiftr (dl_As L + 112) 3)) x21
                (wz (Z.shiftr (dl_As L + 5932) 3)) (wz SHB) (wz (dl_As L + 120)) (wz (dl_As L + 128)) (wz (dl_As L + 112)) (wz (dl_As L + 88)) m
                LOr LOS SPHr LAY BEL288 (dio_sepAG_lower _ _ _ _ _ _ _ _ sp_ (sp_ + -288) ltac:(lia) IO) RAI RNI INL
                (wz FW_READ_RA) x5 x6 x7 y13 x14 (wz more) x16 x17 x28 x29 x30 x31 F fc zp1 zp2 zp3 zresv dst more n
                STK MI (af_client_consts RT AF Σ m HA) ZS ZSH ltac:(lia) ltac:(lia) En ltac:(lia)) as W.
  unfold ZB_READ_BUF in W.
  walk_cps W c1 Hc1' Σ MST. intros c2 Hc2. clear Hc1'.
  destruct (ASTA_unpack RT Σ _ _ c2 Hc2) as (ms2 & (m1 & j & y14 & -> & MU1 & WM1 & MI1 & STK1 & FRR & ZS1 & ZSH1) & Hc2'). clear Hc2.
  replace (sp_ + -288 + -80) with (sp_ + -368) in Hc2', STK1, FRR by lia.
  set (Xa := set_strm X (cset_avail_in (ds_strm X) (cs_avail_in (ds_strm X) - n))).
  assert (MU1w : munch (fw_W L wsG hsG lbG lo sp_) m m1) by (eapply munch_weaken; [| exact MU1]; unfold sub_fp, rbB_W1, fw_W; cbn [outside]; intros x Hx; lia).
  assert (AM1 : forall m', munch (fw_W L wsG hsG lbG lo sp_) m1 m' -> wmono bosegs m1 m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply AM; [exact (munch_trans _ _ _ _ MU1w MU')| exact (wmono_trans _ _ _ _ WM1 WM')]).
  assert (PRES1 : rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) sp_ (fw_W L wsG hsG lbG lo sp_) me m1) by (intros a Ha Ho; rewrite (MU1w a Ho); exact (PRES a Ha Ho)).
  pose proof (wmono_trans _ _ _ _ WMe WM1) as WMe1.
  pose proof (AM1 m1 (munch_refl _ m1) (wmono_refl bosegs m1)) as HA1.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (FRa1 : rw_cells bosegs m1 (sp_ + -288) [C8 v8; C8 v16; C8 v24; C8 (wz (dl_As L + 140)); C8 (wz (dl_As L + 144)); C8 (wz (dl_As L + 5960)); C8 (wz (dl_As L + 132)); C8 (wz (dl_As L + 176)); C8 (wz (dl_As L + 152)); c72]).
  { apply (rw_cells_agree bosegs m m1 _ _ FR1). eapply agree_iv_munch; [exact MU1| lia| cbn [cells_size csize Nat.add]; rewrite C72; lia| unfold rbB_W1; cbn [disjoint_from]; lia]. }
  assert (FRb1 : rw_cells bosegs m1 (sp_ + -208) ([C8 (wz (wsG - 262)); C8 (wz (Z.shiftr (dl_As L + 104) 3 + SHB)); C8 (wz (dl_As L + 104)); C8 (wz (dl_As L + 172)); C8 (wz wsG);
       C8 (wz (Z.shiftr (dl_As L + 80) 3 + SHB)); C8 (wz (dl_As L + 80)); C8 (wz (Z.shiftr (dl_As L) 3 + SHB)); C8 (wz (Z.shiftr (dl_As L + 96) 3 + SHB)); C8 (wz (dl_As L + 96)); C8 (wz (dl_As L));
       C8 (wz (Z.shiftr (dl_As L + 180) 3 + SHB)); C8 (wz (Z.shiftr (dl_As L + 172) 3 + SHB))] ++ fwA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree bosegs m m1 _ _ FR2). eapply agree_iv_munch; [exact MU1| lia| unfold fwA_saved; cbn [cells_size csize Nat.add app]; lia| unfold rbB_W1; cbn [disjoint_from]; lia]. }
  assert (DST1 : DSTAGs haG bosegs m1 L X wsG hsG lbG).
  { pose proof (lag_Ss _ _ _ _ _ LAY) as Q1. pose proof (lag_Sw _ _ _ _ _ LAY) as Q2. pose proof (lag_Sp _ _ _ _ _ LAY) as Q3. pose proof (lag_Sh _ _ _ _ _ LAY) as Q4. pose proof (lag_Sb _ _ _ _ _ LAY) as Q5.
    unfold apart in Q1, Q2, Q3, Q4, Q5.
    apply (DSTAGs_agree haG bosegs m m1 L X ST). eapply (ag_blocksAGs_munch haG); [exact LAY| exact MU1| ..]; unfold
      rbB_W1; cbn [disjoint_from]; lia. }

  set (l := arr_slice (arr_of_list inp) (cs_next_in (ds_strm X)) n).
  assert (Ll : length l = Z.to_nat n) by (subst l; apply P.Z_dkit.arr_slice_length').
  assert (LBZ : Z.of_nat (length (zb8 l)) = n) by (rewrite zb8_length, Ll; lia).
  assert (Bl : Forall (fun b => 0 <= b < 256) l) by (subst l; apply Forall_slice_list; [exact TIE2| lia| lia| lia]).
  pose proof (din_bytesB m1 L inp (cs_next_in (ds_strm X)) n (din_walk (ALLOC := ALLOC) L inp nout lo sp_ IO m m1 DIN
    MU1w) ltac:(lia) ltac:(lia) ltac:(lia)) as SRC. fold l in SRC.
  assert (NE : inp <> []) by (intros E; rewrite E in INL; unfold zlength in INL; cbn in INL; lia).
  assert (NPi : 0 < zlength inp) by (destruct inp as [|b inp']; [congruence|]; unfold zlength; cbn [length]; lia).
  pose proof (dio_fullAG_of _ _ _ _ _ _ _ _ _ IO NPi) as IO'. destruct IO' as [NI0 _ _ _ _ SEPiw _ _ _ _ _ _ _ _ _ _ _]. unfold apart in SEPiw.
  (* gzio: the input is a live chunk, or on the client's stack at or above sp_ (the deflate input widening) *)
  assert (CHK : checked_src RT Σ m1 (wz (sp_ + -368)) lo (dl_NI L + cs_next_in (ds_strm X)) n).
  { destruct INO as [E|[(p & pk & INp & P1 & P2)|(K1 & K2 & K3)]]; [exact (False_ind _ (NE E))| |].
    - exact (checked_src_live RT AF Σ m1 (wz (sp_ + -368)) lo p pk (dl_NI L + cs_next_in (ds_strm X)) n HA1 INp ltac:(lia)
               ltac:(unfold zlength in *; lia) LOW).
    - apply checked_src_stk; [lia| unfold zlength in *; lia| rewrite EU368; lia|].
      apply (acc_sub bosegs m1 (dl_NI L) (zlength inp) _ n (K3 Σ m1 HA1 eq_refl eq_refl)); unfold zlength in *; lia. }
  apply (MCPY Σ PMc (wz ZB_RB_MCPY_RA) (wz (sp_ + -368)) gp (wz TP_A) x5 x6 x7 (wz (dl_S L)) (wz n)
           (wz dst) (wz (dl_NI L + cs_next_in (ds_strm X))) (wz n) (wz (cs_avail_in (ds_strm X) - n)) y14 (wz more) x16 x17
           (wz dst) (wz n) (wz (Z.shiftr (dl_As L + 112) 3)) (wz SHB) (wz (Z.shiftr (dl_S L) 3 + SHB)) (wz SHB)
           (wz (dl_As L + 120)) (wz (dl_As L + 128)) (wz (dl_As L + 112)) (wz (dl_As L + 88)) x28 x29 x30 x31 F fc m1
           dst (dl_NI L + cs_next_in (ds_strm X)) (zb8 l) lo FDO MST).
  - reflexivity.
  - reflexivity.
  - rewrite LBZ. reflexivity.
  - subst dst. lia.
  - lia.
  - rewrite LBZ. lia.
  - exact SRC.
  - rewrite LBZ. exact CHK.
  - rewrite LBZ. exact (checked_dst_live RT AF Σ m1 (wz (sp_ + -368)) (dl_Aw L) (2 * wsG) dst n HA1 (G_INw RT Σ L LV) ltac:(lia) ltac:(lia) ltac:(lia)).
  - rewrite LBZ. subst dst. unfold zlength in *. lia.
  - exact HA1.
  - exact MI1.
  - unfold call_ok. rewrite EU368. split; [exact STK1|]. split; [exact LOW|]. unfold ZA_FW_STACK, RT_STACK, USTACK_TOP in *. split; [lia|]. split; [lia|].
    clear - GRw GRh GRl GRwa GRha GRla AL LO. Z.div_mod_to_equations. lia.
  - exact Hc2'.
  - intros c3 Hc3. clear Hc2'.
    destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & (m2 & RS2 & RA2 & PRES2 & BS2) & Hc3'). clear Hc3.
    destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
    rewrite EU368 in RA2, PRES2. rewrite LBZ in PRES2.
    pose proof RA2 as (ART2 & MI2 & WM2 & STK2).
    destruct (G_icpt (ALLOC := ALLOC) RT AF Σ L lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 c72 me C72
      ENV LO LOS LAY BEL LOW LV AL
                Xa m1 m2 zp1 zp2 zp3 zresv (sp_ + -368) dst n AM1 PRES1 WMe1 FRa1 FRb1 ZSH1 (DST_set_strmA (ALLOC :=
                  ALLOC) m1 L X _ DST1) ZS1 RA2 PRES2
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
      as (AM2 & PRESm2 & WMe2 & _ & _ & FRa2 & FRb2 & ZSH2 & ZS2 & AGs & AGp & AGh & AGb).
    pose proof (icpt_cells RT Σ L lo sp_ me ENV LO LOS AL m1 m2 (sp_ + -368) dst n _ _ PRES2 FRR ltac:(lia) ltac:(unfold rbB_saved; cbn [cells_size csize Nat.add]; lia)
                  ltac:(unfold rbB_saved; cbn [cells_size csize Nat.add]; lia)) as FRR2.

    pose proof (stg_win _ _ _ _ _ _ _ _ _ DST1) as Gwin. unfold dwinGs in Gwin.
    pose proof BS2 as BY.
    assert (PRES2' : rt_pres_ex (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -368) (dl_Aw L + (ds_strstart X + ds_lookahead X)) n m1 m2) by (subst dst; rewrite Z.add_assoc; exact PRES2).
    assert (BS2' : bytes_at bosegs m2 (dl_Aw L + (ds_strstart X + ds_lookahead X)) (zb8 l)) by (subst dst; rewrite Z.add_assoc; exact BS2).
    pose proof (win_splice RT Σ m1 m2 L (av8 (ds_window X) (2 * wsG)) (sp_ + -368) (ds_strstart X + ds_lookahead X) n (zb8 l) Gwin (av8_zlength (ds_window X) (2 * wsG) ltac:(lia))
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PRES2' (G_INw RT Σ L LV) BS2' LBZ WM2) as WIN2.
    unfold zb8 in WIN2. unfold l in WIN2.
    rewrite (P.Z_tr_kit.av8_blit' (ds_window X) (arr_of_list inp) (2 * wsG) (ds_strstart X + ds_lookahead X) (cs_next_in (ds_strm X)) n) in WIN2 by lia.
    pose proof (DST_rewindow (ALLOC := ALLOC) m1 m2 L X _ DST1 AGs AGp AGh AGb WIN2 ltac:(rewrite arr_len_blit;
      reflexivity)) as DST2.
    rewrite arr_blit_upd in DST2. fold l in DST2.
    set (w' := arr_upd (ds_window X) (ds_strstart X + ds_lookahead X) l) in *.
    destruct (af_acc_live RT AF Σ m2 (dl_Aw L) (2 * wsG) ART2 (G_INw RT Σ L LV)) as [_ ACCw].
    pose proof (acc_sub bosegs m2 (dl_Aw L) (2 * wsG) dst n ACCw ltac:(subst dst; lia) ltac:(subst dst; lia)) as ACC.

    assert (AM2r : forall m', munch (rbB_W2 L lo (sp_ + -288)) m2 m' -> wmono bosegs m2 m' -> ART RT Σ m').
    { intros m' MU' WM'. apply AM2; [| exact WM']. eapply munch_weaken; [| exact MU']. unfold sub_fp, rbB_W2, fw_W. cbn [outside]. intros x Hx. lia. }
    assert (STK2r : stk bosegs m2 lo (sp_ + -288 + -80)) by (replace (sp_ + -288 + -80) with (sp_ + -368) by lia; exact STK2).
    assert (FRR2r : rw_cells bosegs m2 (sp_ + -288 + -80) (CB 8 j :: rbB_saved (wz SHB) (wz (Z.shiftr (dl_As L + 5932) 3)) x21 (wz (Z.shiftr (dl_As L + 112) 3)) (wz (dl_As L + 5932)) (wz (Z.shiftr (dl_As L + 120) 3)) (wz (dl_As L + 180)) (wz 3) (wz FW_READ_RA)))
      by (replace (sp_ + -288 + -80) with (sp_ + -368) by lia; exact FRR2).
    pose proof (rb_w2 (ALLOC := ALLOC) RT AF ADL CRC32 Σ L X inp nout lo (sp_ + -288) gp (wz TP_A) (wz 3) (wz (dl_As L +
      180)) (wz (Z.shiftr (dl_As L + 120) 3)) (wz (dl_As L + 5932)) (wz (Z.shiftr (dl_As L + 112) 3)) x21
                  (wz (Z.shiftr (dl_As L + 5932) 3)) (wz SHB) (wz (dl_As L + 120)) (wz (dl_As L + 128)) (wz (dl_As L + 112)) (wz (dl_As L + 88))
                  LOr LOS SPHr LAY BEL288 (dio_sepAG_lower _ _ _ _ _ _ _ _ sp_ (sp_ + -288) ltac:(lia) IO) LOW LV RAI RNI RTI INL
                  (wz FW_READ_RA) (wz ZB_RB_MCPY_RA) u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F2 fc m2 j zp1 zp2 zp3 zresv (set_window X w') l dst n
                  AM2r MI2 STK2r DST2 eq_refl FRR2r ZS2 ZSH2 ltac:(lia) RRA Wwr Wad2 Wad1 ltac:(subst dst; lia) ltac:(subst dst; lia) Ll Bl BY ACC) as WK.
    unfold ZB_RB_MCPY_RA in WK, Hc3'. rewrite (ret_pc_even 0x910f4) in Hc3' by lia.
    replace (sp_ + -288 + -80) with (sp_ + -368) in WK by lia.
    walk_cps WK c3 Hc3' Σ MST. intros c4 Hc4. clear Hc3'.
    destruct (ASTA_unpack RT Σ _ _ c4 Hc4) as (ms4 & (m3 & v0 & v1 & v2 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & v3 & v4 & v5 & v6 & F3 & fc3 & ->
                                                & MU3 & WM3 & MI3 & STK3 & ZS3 & ZSH3 & DST3) & Hc4'). clear Hc4.
    unfold FW_READ_RA in Hc4'. rewrite (ret_pc_even 0x8990c) in Hc4' by lia.

    assert (MU3w : munch (fw_W L wsG hsG lbG lo sp_) m2 m3) by (eapply munch_weaken; [| exact MU3]; unfold sub_fp, rbB_W2, fw_W; cbn [outside]; intros x Hx; lia).
    assert (FRa3 : rw_cells bosegs m3 (sp_ + -288) [C8 v8; C8 v16; C8 v24; C8 (wz (dl_As L + 140)); C8 (wz (dl_As L + 144)); C8 (wz (dl_As L + 5960)); C8 (wz (dl_As L + 132)); C8 (wz (dl_As L + 176)); C8 (wz (dl_As L + 152)); c72]).
    { apply (rw_cells_agree bosegs m2 m3 _ _ FRa2). eapply agree_iv_munch; [exact MU3| lia| cbn [cells_size csize Nat.add]; rewrite C72; lia| unfold rbB_W2; cbn [disjoint_from]; lia]. }
    assert (FRb3 : rw_cells bosegs m3 (sp_ + -208) ([C8 (wz (wsG - 262)); C8 (wz (Z.shiftr (dl_As L + 104) 3 + SHB)); C8 (wz (dl_As L + 104)); C8 (wz (dl_As L + 172)); C8 (wz wsG);
         C8 (wz (Z.shiftr (dl_As L + 80) 3 + SHB)); C8 (wz (dl_As L + 80)); C8 (wz (Z.shiftr (dl_As L) 3 + SHB)); C8 (wz (Z.shiftr (dl_As L + 96) 3 + SHB)); C8 (wz (dl_As L + 96)); C8 (wz (dl_As L));
         C8 (wz (Z.shiftr (dl_As L + 180) 3 + SHB)); C8 (wz (Z.shiftr (dl_As L + 172) 3 + SHB))] ++ fwA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
    { apply (rw_cells_agree bosegs m2 m3 _ _ FRb2). eapply agree_iv_munch; [exact MU3| lia| unfold fwA_saved; cbn [cells_size csize Nat.add app]; lia| unfold rbB_W2; cbn [disjoint_from]; lia]. }
    rewrite <- (rbn_cellsB L X l n zp1 zp2 zp3 zresv) in ZS3.
    set (X2 := set_strm (set_window X w') (P.Zg_fw_model.rbn_strm X l n)).
    pose proof (GINV_mk RT Σ L lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 c72 me X2 m2 m3 zp1 zp2 zp3 zresv
                  AM2 PRESm2 WMe2 MU3w WM3 MI3 STK3 FRa3 FRb3 ZSH3 (DST_set_strmA m3 L _ _ DST3) ZS3) as G3.

    pose proof (read_buf_wf wsG hsG X (ds_strstart X + ds_lookahead X) more FW eq_refl ltac:(lia) ltac:(lia)) as RW.
    cbv zeta in RW. rewrite (P.Zg_fw_model.read_buf_eqn_any X _ more n En ltac:(lia)) in RW. cbn [fst snd] in RW.
    rewrite TIE1 in RW. fold l in RW. fold w' in RW. fold X2 in RW. destruct RW as (FW2 & _).
    rewrite (P.Zg_fw_model.fwB_gn_any X more n A1 En ltac:(lia)) in EQF. rewrite TIE1 in EQF. fold l in EQF. fold w' in EQF. fold X2 in EQF.
    apply (glue_tailg X2 m3 zp1 zp2 zp3 zresv n v0 v1 v2 w1 w2 w3 w4 w5 w6 w7 x21 v3 v4 v5 v6 F3 fc3 c4 G3 FW2);
      [lia| subst X2; dsred; lia| subst X2; dsred; rewrite ?P.Zg_fw_model.rbn_avail_in; intros; lia| exact EQF| exact Hc4'].
Qed.
End FWG.

Section THM.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.
Hypothesis MSET : memset_icontractV RT e_asan_memset.
Hypothesis ADL : adler32_specA.
Hypothesis CRC32 : Zg_crc32_ifaceB.crc32_specB RT.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Theorem fill_window_proofG : fill_window_cpsG RT.
Proof.
  unfold fill_window_cpsG.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L wsG hsG lbG d inp nout lo.
  intros FDO MST -> -> [ZS ST] DIN TIE ENV DEPTH CRED BEL IO INO FW AI31 BS. intros T c Hc Hk.
  pose proof (denvAG_geom RT AF Σ m L _ _ _ _ lo ENV) as (G_LOS & G_SLO & G_As & G_Aw & G_Ap & G_Ah & G_Ab & G_SPH).
  pose proof ENV as ENV'. destruct ENV' as [ART0 MI0 ST0 LOW TOP AL SP0 LV FRM0 ZSH NFR LIBm].
  pose proof DEPTH as DEPTH0. unfold ZA_FW_STACK, RT_STACK in DEPTH0.
  pose proof (bv_unsigned_in_range 64 sp) as RSP.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned). clearbody sp_. subst sp.
  pose proof (stg_lay _ _ _ _ _ _ _ _ _ ST) as LAY. pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh &
    Rb & RS).
  assert (G_LO : lo + 512 <= sp_) by lia.
  assert (EU' : bv_unsigned (wz (sp_ + -288)) = sp_ + -288) by (apply unsigned_lit; lia).
  destruct ZS as (zp1 & zp2 & zp3 & zresv & ZS).

  pose proof (fill_window_eqgG wsG hsG d FW) as EQ1. pose proof (fwA_factsgG wsG hsG d FW) as FA.
  pose proof (proj1 (fw_more_eqgG wsG hsG d FW)) as EMQ. pose proof (proj2 (fw_more_eqgG wsG hsG d FW)) as RMQ.
  pose proof FW as FW'. destruct FW' as [Wws _ Wwl Wwsz Wpl _ Whs _ Whl _ _ Wins Wlook Wsl Wms _ Whw Wni Wai Winl Wti _ _ _ _ Wpb Whb Wib].

  pose proof (fwA_w0g RT AF Σ L d inp nout lo sp_ gp (wz TP_A) m G_LO G_LOS G_SPH LAY BEL IO LOW LV FW
                ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc zp1 zp2 zp3 zresv
                ST0 MI0 (af_client_consts RT AF Σ m ART0) ART0 ST ZS ZSH) as W.
  walk_cps W c Hc Σ MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & j72 & v8 & v16 & v24 & -> & MU1 & WM1 & MI1 & STK1 & FR1 & ST1 & ZS1 & ZSH1) & Hc1'). clear Hc1.
  assert (WC1 : wclient [(lo, sp_)] (rt_live RT Σ) (rt_frames RT Σ) lo) by (apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  pose proof (G_WC RT Σ L lo sp_ m ENV LV) as WC.
  assert (AM1 : forall m', munch (fw_W L wsG hsG lbG lo sp_) m1 m' -> wmono bosegs m1 m' -> ART RT Σ m').
  { intros m' MU WM. apply (ART_of_munch RT AF Σ m m' (fw_W L wsG hsG lbG lo sp_) lo ART0 LOW); [| exact (wmono_trans _ _ _ _ WM1 WM)| exact WC].
    apply (munch_trans _ m m1 m'); [| exact MU]. eapply munch_weaken; [| exact MU1]. unfold sub_fp, fw_W. cbn [outside]. intros x Hx. lia. }
  assert (PRES1 : rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) sp_ (fw_W L wsG hsG lbG lo sp_) m m1) by (intros a Ha Ho; apply MU1; unfold fw_W in Ho; cbn [outside] in Ho |- *; lia).
  pose proof (din_walk (ALLOC := ALLOC) L inp nout lo sp_ IO m m1 DIN ltac:(eapply munch_weaken; [| exact MU1]; unfold
    sub_fp, fw_W; cbn [outside]; intros x Hx; lia)) as DIN1.
  unfold fwAG, moreAG in EQ1, FA. destruct (slide_condG wsG d) eqn:SC.
  -
    unfold slide_condG in SC. apply Z.leb_le in SC. rewrite EMQ in EQ1, FA.
    destruct FA as (FW1 & WR1 & ZS1' & _ & EM1 & _ & ZL1 & FULL1).
    set (more := P.Z_fw_model.fw_more0 d) in *. assert (Rm : 0 <= more <= 262) by (subst more; unfold P.Z_fw_model.fw_more0 in *; lia).
    pose proof FR1 as FRs. change (rw_cells bosegs m1 (sp_ + -288) ((fwA_slots L wsG hsG lbG v8 v16 v24 (CB 8 j72)) ++ fwA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)) in FRs.
    assert (AM1s : forall m', munch [(lo, sp_)] m1 m' -> wmono bosegs m1 m' -> ART RT Σ m').
    { intros m' MU WM. apply (ART_of_munch RT AF Σ m m' [(lo, sp_)] lo ART0 LOW); [exact (munch_trans _ _ _ _ MU1 MU)| exact (wmono_trans _ _ _ _ WM1 WM)| exact WC1]. }
    pose proof (fwA_wS1 RT AF Σ L d lo sp_ gp (wz TP_A) G_LO G_LOS G_SPH LAY BEL LV FW t1 t2 s5 t3 t4 t5 t6 F fc m1 j72 v8 v16 v24 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra
                  AM1s MI1 STK1 ST1 FRs SC) as W. fold more in W.
    walk_cps W c1 Hc1' Σ MST. intros c2 Hc2x. clear Hc1'.
    destruct (ASTA_unpack RT Σ _ _ c2 Hc2x) as (ms2 & (m1' & x13 & -> & MU1' & WM1' & MI1' & STK1' & ST1' & FR1') & Hc2). clear Hc2x.

    pose proof BEL as BEL'. below_openAG BEL'. pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
    assert (ZS1s : rw_cells bosegs m1' (dl_S L) (zs_call_cells haG L (ds_strm d) zp1 zp2 zp3 zresv)).
    { apply (rw_cells_agree bosegs m1 m1' _ _ ZS1). unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app].
      eapply agree_iv_munch; [exact MU1'| lia| lia| cbn [disjoint_from]; lia]. }
    assert (ZSH1s : zsh bosegs m1' (dl_S L) 14) by (apply (zsh_munch bosegs _ m1 m1' _ 14 ZSH1 MU1'); cbn [disjoint_from]; unfold shad, SHB; lia).
    assert (MU1w : munch (fw_W L wsG hsG lbG lo sp_) m1 m1') by (eapply munch_weaken; [| exact MU1']; unfold sub_fp, fw_W; cbn [outside]; intros x Hx; lia).
    assert (AM1' : forall m', munch (fw_W L wsG hsG lbG lo sp_) m1' m' -> wmono bosegs m1' m' -> ART RT Σ m')
      by (intros m' MU WM; apply AM1; [exact (munch_trans _ _ _ _ MU1w MU)| exact (wmono_trans _ _ _ _ WM1' WM)]).
    assert (PRES1' : rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) sp_ (fw_W L wsG hsG lbG lo sp_) m m1') by (intros a Ha Ho; rewrite (MU1w a Ho); exact (PRES1 a Ha Ho)).
    pose proof (wmono_trans _ _ _ _ WM1 WM1') as WMe1'.
    apply (proj1 (FR_split (hsG := hsG) (lbG := lbG) L sp_ v8 v16 v24 (C8 (wz more)) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra eq_refl m1')) in FR1' as [FRa1 FRb1].
    pose proof (AM1' m1' (munch_refl _ m1') (wmono_refl bosegs m1')) as HA1'.

    pose proof (stg_win _ _ _ _ _ _ _ _ _ ST1') as Gwin. unfold dwinGs in Gwin.
    pose proof (u8arr_sub_bytes bosegs m1' (dl_Aw L) _ (Z.to_nat wsG) (Z.to_nat (wsG - more)) Gwin ltac:(rewrite av8_length; lia)) as SRC.
    replace (dl_Aw L + Z.of_nat (Z.to_nat wsG)) with (dl_Aw L + wsG) in SRC by lia.
    set (src := firstn (Z.to_nat (wsG - more)) (skipn (Z.to_nat wsG) (av8 (ds_window d) (2 * wsG)))) in *.
    assert (LBZ : Z.of_nat (length src) = wsG - more) by (subst src; rewrite length_firstn, length_skipn, av8_length; first [lia | geo_facts; lia]).
    apply (MCPY Σ PMc (wz FW_SLIDE_RA) (wz (sp_ + -288)) gp (wz TP_A) (wz wsG) t1 t2 (wz 3) (wz wsG)
             (wz (dl_Aw L)) (wz (dl_Aw L + wsG)) (wz (wsG - more)) x13 (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz more) (wz (dl_As L + 96)) (wz (dl_As L))
             (wz (Z.shiftr (dl_As L + 120) 3)) (wz (dl_As L + 5932)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (dl_As L + 180)) (wz (Z.shiftr (dl_As L + 5932) 3)) (wz SHB)
             (wz (dl_As L + 120)) (wz (dl_As L + 128)) (wz (dl_As L + 112)) (wz (dl_As L + 88)) t3 t4 t5 t6 F fc m1'
             (dl_Aw L) (dl_Aw L + wsG) src lo FDO MST).
    + reflexivity. + reflexivity. + rewrite LBZ. reflexivity. + first [lia | geo_facts; lia]. + first [lia | geo_facts; lia]. + first [lia | geo_facts; lia].
    + exact SRC.
    + rewrite LBZ. exact (checked_src_live RT AF Σ m1' (wz (sp_ + -288)) lo (dl_Aw L) (2 * wsG) (dl_Aw L + wsG) (wsG - more) HA1' (G_INw RT Σ L LV) ltac:(lia) ltac:(lia) LOW).
    + rewrite LBZ. exact (checked_dst_live RT AF Σ m1' (wz (sp_ + -288)) (dl_Aw L) (2 * wsG) (dl_Aw L) (wsG - more) HA1' (G_INw RT Σ L LV) ltac:(lia) ltac:(lia) ltac:(lia)).
    + rewrite LBZ. lia.
    + exact HA1'.
    + exact MI1'.
    + unfold call_ok. rewrite EU'. split; [exact STK1'|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP in *. split; [lia|]. split; [lia|].
      clear - AL G_LO. Z.div_mod_to_equations. lia.
    + exact Hc2.
    + intros c3 Hc3. clear Hc2.
      destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & (m2 & RS2 & RA2 & PRES2 & BS2) & Hc3'). clear Hc3.
      destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
      rewrite EU' in RA2, PRES2. rewrite LBZ in PRES2. unfold FW_SLIDE_RA in Hc3'. rewrite (ret_pc_even 0x89664) in Hc3' by lia.
      pose proof RA2 as (ART2 & MI2 & WM2 & STK2).
      destruct (G_icpt (ALLOC := ALLOC) RT AF Σ L lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 (C8 (wz
        more)) m eq_refl ENV G_LO G_LOS LAY BEL LOW LV AL
                  d m1' m2 zp1 zp2 zp3 zresv (sp_ + -288) (dl_Aw L) (wsG - more) AM1' PRES1' WMe1' FRa1 FRb1 ZSH1s ST1' ZS1s RA2 PRES2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
        as (AM2 & PRESm2 & WMe2 & _ & _ & FRa2 & FRb2 & ZSH2 & ZS2 & AGs & AGp & AGh & AGb).
      pose proof (proj2 (FR_split (hsG := hsG) (lbG := lbG) L sp_ v8 v16 v24 (C8 (wz more)) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra eq_refl m2) (conj FRa2 FRb2)) as FR2.

      assert (PRES2' : rt_pres_ex (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -288) (dl_Aw L + 0) (wsG - more) m1' m2) by (rewrite Z.add_0_r; exact PRES2).
      assert (BS2' : bytes_at bosegs m2 (dl_Aw L + 0) src) by (rewrite Z.add_0_r; exact BS2).
      pose proof (win_splice RT Σ m1' m2 L (av8 (ds_window d) (2 * wsG)) (sp_ + -288) 0 (wsG - more) src Gwin (av8_zlength (ds_window d) (2 * wsG) ltac:(lia))
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PRES2' (G_INw RT Σ L LV) BS2' LBZ WM2) as WIN2.
      change (Z.to_nat 0) with 0%nat in WIN2. cbn [firstn app Nat.add] in WIN2. subst src.
      rewrite <- (P.Z_fw_slide.av8_blit_down (ds_window d) (2 * wsG) wsG (wsG - more)) in WIN2 by lia.
      pose proof (DST_rewindow (ALLOC := ALLOC) m1' m2 L d _ ST1' AGs AGp AGh AGb WIN2 ltac:(rewrite arr_len_blit;
        reflexivity)) as DST2.
      pose proof (fwA_wS2g RT AF Σ L d inp nout lo sp_ gp (wz TP_A) G_LO G_LOS G_SPH LAY BEL IO LOW LV FW BS
                    u0 u1 u2 (wz (dl_Aw L)) b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F2 fc m2 v8 v16 v24 zp1 zp2 zp3 zresv s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra
                    AM2 DST2 FR2 ZS2 ZSH2 MI2 STK2 SC) as W. fold more in W.
      walk_cps W c3 Hc3' Σ MST. intros c4 Hc4. clear Hc3'.
      destruct (ASTA_unpack RT Σ _ _ c4 Hc4) as (ms4 & (m3 & y5 & y6 & y7 & y11 & y12 & y13 & y14 & y16 & y17 & y28 & y29 & y30 & y31 & ->
                                                  & MU3 & WM3 & MI3 & STK3 & ST3 & FR3 & ZS3 & ZSH3) & Hc4'). clear Hc4.
      rewrite <- ZS1' in ZS3.
      apply (proj1 (FR_split (hsG := hsG) (lbG := lbG) L sp_ v8 v16 v24 (C8 (wz more)) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra eq_refl m3)) in FR3 as [FRa3 FRb3].
      pose proof (GINV_mk RT Σ L lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 (C8 (wz more)) m (fw_slide d wsG more) m2 m3 zp1 zp2 zp3 zresv
                    AM2 PRESm2 WMe2 MU3 WM3 MI3 STK3 FRa3 FRb3 ZSH3 ST3 ZS3) as G3.
      pose proof (din_walk L inp nout lo sp_ IO m2 m3 (din_icpt (ALLOC := ALLOC) RT Σ L inp nout lo sp_ G_LO G_LOS IO AL
        INO m1' m2 _ _ _ (din_walk (ALLOC := ALLOC) L inp nout lo sp_ IO m1 m1' DIN1 MU1w) PRES2 ltac:(lia) ltac:(lia)
        ltac:(lia)) MU3) as DIN3.
      apply (glue_readg RT AF MCPY MSET ADL CRC32 Σ PMc L d inp nout lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 (C8 (wz more)) m T eq_refl FDO MST ENV G_LO DEPTH G_LOS G_SPH LAY BEL IO LOW LV AL INO Hk
               (fw_slide d wsG more) m3 zp1 zp2 zp3 zresv (more + wsG) y5 y6 y7 (wz wsG) y11 y12 y13 y14 y16 y17 (wz (dl_As L + 180)) y28 y29 y30 y31 F2 fc c4
               G3 DIN3 FW1); [rewrite ZS1'; exact AI31| unfold P.Z_defl_iface.din_tie; rewrite ZS1'; exact TIE| subst more; lia| subst more; exact ZL1
              | subst more; exact FULL1| rewrite <- EQ1; reflexivity| exact Hc4'].
  -
    unfold slide_condG in SC. apply Z.leb_gt in SC.
    destruct FA as (_ & _ & _ & _ & EM0 & _ & ZL0 & FULL0).
    apply (proj1 (FR_split (hsG := hsG) (lbG := lbG) L sp_ v8 v16 v24 (CB 8 j72) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra eq_refl m1)) in FR1 as [FRa1 FRb1].
    pose proof (GINV_mk RT Σ L lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 (CB 8 j72) m d m1 m1 zp1 zp2 zp3 zresv
                  AM1 PRES1 WM1 (munch_refl _ m1) (wmono_refl bosegs m1) MI1 STK1 FRa1 FRb1 ZSH1 ST1 ZS1) as G1.
    apply (glue_readg RT AF MCPY MSET ADL CRC32 Σ PMc L d inp nout lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 (CB 8 j72) m T eq_refl FDO MST ENV G_LO DEPTH G_LOS G_SPH LAY BEL IO LOW LV AL INO Hk
             d m1 zp1 zp2 zp3 zresv (P.Z_fw_model.fw_more0 d) (wz wsG) t1 t2 (wz (wsG + -262 + wsG)) (wz (ds_lookahead d + ds_strstart d)) (wz (ds_strstart d)) (wz wsG)
             (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (dl_As L + 96)) (wz (dl_As L)) s5 t3 t4 t5 t6 F fc c1
             G1 DIN1 FW AI31 TIE EM0 ZL0 FULL0); [rewrite <- EQ1; reflexivity| exact Hc1'].
Qed.
End THM.
