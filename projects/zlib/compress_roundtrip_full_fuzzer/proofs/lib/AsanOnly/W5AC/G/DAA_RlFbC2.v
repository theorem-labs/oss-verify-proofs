(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/GzDAA/DAA_RlFbC2.v md5                                  *)
(* w5a-carry (            ): GzDAA/DAA_RlFbC2.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 59e70abaf3520d7a4c528d694c231bb3 *)
(** * GzDAA.DAA_RlFbC2: deflate_rle's FLUSH_BLOCK(s, 1) at Z_FINISH, composed, on gzio's ASan image (gzio P2a)

    [rleA_fbC]: from         ([DAA_RlKit2.RKU]) through [DAA_RlFbC] / [DAA_RlFbC1], _tr_flush_block and
    flush_pending's __asan_memcpy, to the epilogue with finish_started (2) or finish_done (3) on
    [flush_block_only X 1].  As [DAA_RlFbA2.rleA_fbA]. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Core.P.Z_slow_kit
  ubsan_halts.W5U.U.Z_slow_model Core.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM
  ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.RefDeflSlow6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateOverlay
  ubsan_halts.Z.RefFlushBlk13.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_rlkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_flushpendA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_slowA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_slowA_pass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_Iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_RlDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_RlKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_RlKit2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_RlFbC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_RlFbC1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_HfModelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_RlModelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section RFCG.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TRFBLK : tr_flush_block_cpsA RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis LO : lo + ZA_HR_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp_.
Hypothesis IO : dio_sepAG haG L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).

Local Notation RI := (RINVA RT Σ0 L wsG hsG lbG flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation RKAret' := (RKAret RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation RKU' := (RKU RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

(*         1.4: FLUSH_BLOCK(s, 1)'s answer with no room left is finish_started only if s->pending != 0 or s->wrap != 0
   (Z/DeflateBlk.flush_block); KRET states it in the form GzDAA.DAA_HfModel.hf_tail_finish_eq gives.  NEW premise:
   wrap's range (-2 .. 2), since the machine reads wrap's low 32 bits with `lw` (          s3: approved on the rle
   contract).  As        's 1.4 Z_slowA_fbC2.slowA_fbC. *)
Lemma rleA_fbC : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  flush_ok X 1 -> ds_lit_bufsize X = lbG -> ds_w_size X = wsG -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  - 2 <= ds_wrap X <= 2 ->
  (length (cs_out_rev (ds_strm (flush_block_only X 1))) <= length rest0)%nat ->
  ZA_TRFB_COST <= rt_credit RT Σc ->
  (forall Σ', RKAret' T Σ' (k + ZA_TRFB_COST)
                (bs_code (if cs_avail_out (ds_strm (flush_block_only X 1)) =? 0
                          then (if negb (ds_pending (flush_block_only X 1) =? 0) || negb (ds_wrap (flush_block_only X 1) =? 0)
                                then finish_started else finish_done)
                          else finish_done))
                (flush_block_only X 1)) ->
  RKU' T Σc k RA_FBC X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k X FOK LBS WSX RAO WRP ROOMF CRED KRET. unfold RKU. intros x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x29 x31 F fc m zp1 zp2 zp3 zresv j0 j120 c SINV Hc.
  assert (WRF : ds_wrap (flush_block_only X 1) = ds_wrap X).
  { destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.RefDeflSafeLF.PF_fields _ _
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Z_slow_frame.PF_fbo X 1))
      as (_ & (_ & _ & _ & _ & _ & _ & _ & EW) & _). exact EW. }
  pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN).
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof LO as G_LO'. unfold ZA_HR_STACK, RT_STACK in G_LO'. assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof (deg_live _ _ _ _ _ _ _ _ _ ENV) as LV. pose proof (deg_low _ _ _ _ _ _ _ _ _ ENV) as LOW. pose proof (deg_top _ _ _ _ _ _ _ _ _ ENV) as TOP. unfold USTACK_TOP in TOP.
  pose proof (RINVA_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH ONO _ _ _ _ _ _ _ _ _ _ SINV) as AM.
  pose proof (WINVR_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me _ _ _ _ _ _ _ _ _ _ SINV) as W0.
  assert (EU : bv_unsigned (wz (sp_ + -256)) = sp_ + -256) by (apply unsigned_lit; lia).

  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5AR.A.ZAr_modelG.fbo_buf_okG X 1 wsG FOK WSX
    ltac:(geo_facts; lia)) as (BOK & ELEN & EBP & EBN).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5AR.A.ZAr_modelG.flush_ok_fboG X 1 lbG FOK
    LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  rewrite WSX in Rss, Rla.
  destruct (ubsan_halts.W5U.U.Z_slow_model.tfb_keep X 1) as (E1 & E1' & EO & EAO). pose proof
    (ubsan_halts.W5U.U.Z_slow_model.fbo3_strm X 1) as ES. pose proof (ubsan_halts.W5U.U.Z_slow_model.fbo_eq X 1) as EFB.
  set (X1 := ubsan_halts.W5U.U.Z_slow_model.fbo1 X 1) in *. set (d1 := ubsan_halts.W5U.U.Z_slow_model.fbo3 X 1) in *.
    set (flen := fp_len d1) in *.
  assert (FL : 0 <= flen <= cs_avail_out (ds_strm X) /\ flen <= ds_pending d1).
  { subst flen. unfold fp_len. rewrite ES, EAO, wrap32_id by lia. destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending d1)); lia. }

  pose proof (rfbC_w1 RT AF TRFB Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL IO LV LOW X FOK LBS WSX RAO ROOMF
                m j0 j120 x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x29 x31 F fc m zp1 zp2 zp3 zresv AM W0) as W.
  walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (y18 & ->) & Hc1'). clear Hc1.
  unfold fbcR1 in Hc1'.

  apply (TRFBLK Σc PMc (wz RA_FBC_RA) (wz (sp_ + -256)) gp (wz TP_A) x5 x6 (wz SHB) (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (dl_As L + 160))
           (wz (dl_As L)) (wz (match DeflateOverlay.fb_buf X with Some off => dl_Aw L + off | None => 0 end)) (wz (DeflateOverlay.fb_len X)) (wz 1) x14 x15 x16 x17
           y18 (wz 3) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (dl_As L + 180)) (wz (dl_As L + 5900)) (wz (dl_As L + 172)) (wz (dl_As L + 96)) (wz (dl_As L + 152))
           (wz (dl_As L + 212)) (wz (dl_As L)) (wz (dl_As L + 5888)) x29 (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) x31
           F fc m L wsG hsG lbG X (DeflateOverlay.fb_buf X) (DeflateOverlay.fb_len X) 1 lo FDO MST eq_refl eq_refl).
  - destruct (DeflateOverlay.fb_buf X); reflexivity.
  - reflexivity.
  - reflexivity.
  - split; [exists zp1, zp2, zp3, zresv; exact ZS| exact ST].
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZA_TRFB_STACK, RT_STACK. lia.
  - exact CRED.
  - exact BI.
  - exact FBS.
  - exact BOK.
  - unfold DeflateOverlay.fb_len. apply wrap64_range.
  - lia.
  - exact Hc1'.
  - intros c2 (Σ' & Hc2 & SAME'). clear Hc1'.
    destruct (ASTA_unpack RT Σ' _ _ c2 Hc2) as (ms2 & (v & m1 & RST & RA & PRESc & DREP1) & Hc2'). clear Hc2.
    destruct RST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F1 & fc1 & ->).
    rewrite EU in RA, PRESc. unfold RA_FBC_RA in Hc2'. rewrite (ret_pc_even (symaddr (Symbols.Asan.s_deflate_rle + 0xb88)%Z)) in Hc2' by lia.
    change (tr_flush_block X (DeflateOverlay.fb_buf X) (DeflateOverlay.fb_len X) 1) with X1 in DREP1.
    destruct DREP1 as [(zq1 & zq2 & zq3 & zqv & ZS1) ST1].
    pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos. pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEPob. pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as SEPoS. pose proof (iog_zo _ _ _ _ _ _ _ _ _ IO) as SEPzo. unfold apart, sh_apart in SEPos, SEPob, SEPoS, SEPzo.
    pose proof (RINVA_call (ALLOC := ALLOC) RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      me LOS SPH LAY BEL IO INO ONO Σc Σ' k ZA_TRFB_COST X X1 m m1
                  _ _ _ _ _ _ _ _ j0 j120 _ SINV RA SAME' PRESc
                  ltac:(intros x Hx; unfold slow_W in Hx; cbn [outside] in Hx |- *; destruct Hx as (H1 & H2 & H3 & _ & _ & _ & H7 & _);
                        refine (conj _ (conj H2 (conj H3 (conj H7 I)))); clear - GRw GRh GRl GRwa GRha GRla H1; lia)
                  ltac:(intros x Hx; cbn [outside]; clear - GRw GRh GRl GRwa GRha GRla Hx G_LO' Bs Bb BS; repeat split; lia)
                  ltac:(intros x Hx; cbn [outside]; clear - GRw GRh GRl GRwa GRha GRla Hx NO0 G_LO' SEPos SEPob SEPoS; repeat split; lia)
                  ST1 ZS1 EO) as SINV1.
    pose proof RA as (ART1 & MI1 & WM1 & STK1).
    pose proof (RINVA_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH ONO _ _ _ _ _ _ _ _ _ _ SINV1) as AM1.
    pose proof (WINVR_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me _ _ _ _ _ _ _ _ _ _ SINV1) as W1.
    pose proof SAME' as (EL' & EF' & _ & _). pose proof SAME as (EL & EF & _ & _).
    assert (LV' : forall cc, In cc (dchunksAG L wsG hsG lbG) -> In cc (rt_live RT Σ')) by (intros cc Hcc; rewrite EL'; exact (LV cc Hcc)).
    assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by exact (deg_low _ _ _ _ _ _ _ _ _ (proj1 (proj2 SINV1))).

    pose proof (rfbC_w2 RT AF TRFB Σ' L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL IO LV' LOW' X FOK LBS WSX RAO ROOMF
                  m1 j0 j120 t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 y18 t3 t4 t5 t6 F1 fc1 m1 zq1 zq2 zq3 zqv AM1 W1) as W.
    unfold fbcR1r in W.
    walk_cps W c2 Hc2' Σ' MST. intros c3 Hc3. clear Hc2'.
    destruct (ASTA_unpack RT Σ' _ _ c3 Hc3) as (ms3 & (m2 & y5 & y6 & y7 & y11 & y12 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & F2 & fc2 & -> & W2) & Hc3'). clear Hc3.
    pose proof (RINVA_of_WINVR RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV1 W2) as SINV2.
    destruct (Z.eq_dec flen 0) as [F0|F0].
    +
      assert (EX : flush_block_only X 1 = d1) by (rewrite EFB; fold d1; fold flen; rewrite F0; reflexivity).
      pose proof (rfbC_w2z RT AF TRFB Σ' L inp rest0 lo sp_ gp (wz TP_A) G_LO LOS SPH LAY BEL IO LV' LOW' X FOK LBS WSX RAO ROOMF
                    y5 y6 y7 y11 y12 y14 y15 y16 y17 y28 y29 y30 y31 F2 fc2 m2 F0) as W.
      walk_cps W c3 Hc3' Σ' MST. intros c4 Hc4. clear Hc3'.
      destruct (ASTA_unpack RT Σ' _ _ c4 Hc4) as (ms4 & <- & Hc4'). clear Hc4.
      assert (RAO1 : 0 <= cs_avail_out (ds_strm d1) < 2^31) by (rewrite ES, EAO; exact RAO).
      assert (WR1 : - 2 <= ds_wrap d1 <= 2) by (rewrite <- EX, WRF; exact WRP).
      pose proof (RINVA_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH ONO _ _ _ _ _ _ _ _ _ _ SINV2) as AM2.
      pose proof (rfbC_wx RT AF Σ' L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL IO LV' LOW' X FOK LBS WSX RAO
                    m2 d1 j0 j120 (wz RA_BITC_RA) y5 y6 y7 (wz (Z.shiftr (dl_As L + 40) 3 + SHB)) (wz (dl_As L)) (wz (cs_avail_out (ds_strm X1))) y11 y12 y14 y15 y16 y17
                    (wz (dl_As L + 40)) (wz (dl_S L + 32)) (wz flen) (wz (dl_As L + 180)) (wz (dl_As L + 172)) (wz (dl_S L))
                    (wz (Z.shiftr (dl_S L + 32) 3 + SHB)) (wz (dl_As L + 212)) y28 y29 y30 y31
                    F2 fc2 m2 zq1 zq2 zq3 zqv AM2 (WINVR_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me _ _ _ _ _ _ _ _ _ _ SINV2) RAO1 RP10 WR1) as W.
      unfold fbcR2 in Hc4'.
      walk_cps W c4 Hc4' Σ' MST. intros c5 Hc5. clear Hc4'.
      destruct (ASTA_unpack RT Σ' _ _ c5 Hc5) as (ms5 & (z1 & z5 & z6 & z7 & z8 & z9 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z18 & z19 & z20 & z21 & z22 & z23 & z24 & z25 & z26 & z27 & z28 & z29 & z30 & z31 & ->) & Hc5'). clear Hc5.
      rewrite EX in KRET. specialize (KRET Σ'). unfold RKAret in KRET.
      eapply KRET; [exact SINV2| exact Hc5'].
    +
      assert (FP : 0 < flen) by lia.
      assert (EX : flush_block_only X 1 = fp_tail d1 flen).
      { rewrite EFB. fold d1. fold flen. replace (flen =? 0) with false by (symmetry; apply Z.eqb_neq; exact F0). reflexivity. }
      pose proof (rfbC_w2m RT AF TRFB Σ' L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL IO LV' LOW' X FOK LBS WSX RAO ROOMF
                    m1 j0 j120 y5 y6 y7 y11 y12 y14 y15 y16 y17 y28 y29 y30 y31 F2 fc2 m2 zq1 zq2 zq3 zqv FP AM1 W2) as W.
      unfold fbcR2 in W.
      walk_cps W c3 Hc3' Σ' MST. intros c4 Hc4. clear Hc3'.
      destruct (ASTA_unpack RT Σ' _ _ c4 Hc4) as (ms4 & <- & Hc4'). clear Hc4.

      pose proof SINV2 as (SAME2 & ENV2 & PRES2 & WMe2 & FR2 & ST2 & ZS2 & OUT2 & ROOM2 & DIN2).
      pose proof ENV2 as [ART2 MI2 STK2 _ _ _ _ _ HOME ZSH2 _ LIB2].
      pose proof (shome_range RT AF Σ' m2 _ _ ART2 HOME) as (FR0 & FRr1).
      pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
      destruct (stg_A _ _ _ _ _ _ _ _ _ ST2) as (h1 & h2 & h3 & h4 & h5 & GA2).
      rewrite ES in ZS2, OUT2, ROOM2.
      set (kk := length (cs_out_rev (ds_strm X1))) in *.
      set (sl := arr_slice (ds_pending_buf d1) (ds_pending_out d1) flen).
      pose proof (stg_pend _ _ _ _ _ _ _ _ _ ST2) as Gpend. unfold dpendGs in Gpend.
      pose proof (u8arr_sub_bytes asegs m2 (dl_Ab L) _ (Z.to_nat (ds_pending_out d1)) (Z.to_nat flen) Gpend ltac:(rewrite av8_length; lia)) as SRC.
      rewrite av8_slice in SRC by lia. rewrite Z2Nat.id in SRC by lia. fold sl in SRC. fold (zb8 sl) in SRC.
      assert (LBSl : length (zb8 sl) = Z.to_nat flen) by (unfold zb8; rewrite length_map; subst sl; apply P.Z_dkit.arr_slice_length').
      assert (LBZ : Z.of_nat (length (zb8 sl)) = flen) by (rewrite LBSl; lia).
      unfold dout in OUT2.
      assert (KL : (kk + Z.to_nat flen <= length rest0)%nat).
      { pose proof ROOMF as RM. rewrite EX in RM. unfold fp_tail in RM. cbv zeta in RM. rewrite ES in RM.
        destruct (ds_pending d1 - flen =? 0); dsred in RM; unfold cs_emit in RM; dsred in RM; rewrite rev_append_rev, length_app, length_rev, P.Z_dkit.arr_slice_length' in RM; lia. }
      assert (OL0 : (kk <= length rest0)%nat) by lia.
      pose proof (outv_length rest0 (ds_strm X1) OL0) as OL.
      destruct (u8arr_split3 asegs m2 (dl_NO L) _ kk (Z.to_nat flen) OUT2 ltac:(rewrite OL; exact KL)) as (O1 & _ & O3).
      pose proof (proj2 OUT2) as WR1. rewrite OL in WR1.
      assert (NE : rest0 <> []) by (intros E; rewrite E in KL; cbn in KL; lia).
      destruct ONO as [E|(p & pk & INp & P1 & P2)]; [exact (False_ind _ (NE E))|]. rewrite <- EL, <- EL' in INp.
      assert (INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ')) by (apply LV'; left; reflexivity).
      assert (INs : In (dl_As L, 5968) (rt_live RT Σ')) by (apply LV'; do 4 right; left; reflexivity).
      apply (MCPY Σ' PMc (wz RA_MCC_RA) (wz (sp_ + -256)) gp (wz TP_A) y5 y6 y7 (wz (Z.shiftr (dl_As L + 40) 3 + SHB)) (wz (dl_As L))
               (wz (dl_NO L + Z.of_nat kk)) (wz (dl_Ab L + ds_pending_out d1)) (wz flen) (wz SHB) y14 y15 y16 y17
               (wz (dl_As L + 40)) (wz (dl_S L + 32)) (wz flen) (wz SHB) (wz (Z.shiftr (dl_As L) 3 + SHB)) (wz (dl_As L + 32)) (wz (dl_S L))
               (wz (Z.shiftr (dl_S L + 32) 3 + SHB)) (wz (Z.shiftr (dl_As L + 32) 3 + SHB)) (wz (dl_As L))
               y28 y29 y30 y31 F2 fc2 m2
               (dl_NO L + Z.of_nat kk) (dl_Ab L + ds_pending_out d1) (zb8 sl) lo FDO MST).
      * reflexivity.
      * reflexivity.
      * rewrite LBZ. reflexivity.
      * lia.
      * lia.
      * lia.
      * exact SRC.
      * rewrite LBZ. exact (checked_src_live RT AF Σ' m2 (wz (sp_ + -256)) lo (dl_Ab L) (4 * lbG) (dl_Ab L + ds_pending_out d1) flen ART2 INb ltac:(lia) ltac:(lia) LOW').
      * rewrite LBZ. exact (checked_dst_live RT AF Σ' m2 (wz (sp_ + -256)) p pk (dl_NO L + Z.of_nat kk) flen ART2 INp ltac:(lia) ltac:(lia) ltac:(lia)).
      * rewrite LBZ. lia.
      * exact ART2.
      * exact MI2.
      * unfold call_ok. rewrite EU. split; [exact STK2|]. split; [exact LOW'|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
        replace (sp_ + -256) with (sp_ + (-16) * 16) by lia. rewrite Z_mod_plus_full. exact AL.
      * unfold fbcRM, RA_MCC_RA, e_asan_memcpy in Hc4' |- *. exact Hc4'.
      * intros c5 Hc5. clear Hc4'.
        destruct (ASTA_unpack RT Σ' _ _ c5 Hc5) as (ms5 & (m3 & RS3 & (ART3 & MI3 & WM3 & ST3) & PRES3 & BS3) & Hc5'). clear Hc5.
        destruct RS3 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F3 & ->).
        rewrite EU in ST3, PRES3. rewrite LBZ in PRES3. unfold RA_MCC_RA in Hc5'. rewrite (ret_pc_even (symaddr (Symbols.Asan.s_deflate_rle + 0xc58)%Z)) in Hc5' by lia.
        set (dd := dl_NO L + Z.of_nat kk) in *.
        assert (PW : forall a : word, (fun x => aclient (rt_live RT Σ') (rt_frames RT Σ') (sp_ + -256) x /\ ~ (dd <= x < dd + flen)) (bv_unsigned a) -> m3 a = m2 a)
          by (intros a [HX1 HX2]; exact (PRES3 a HX1 HX2)).
        assert (FR3 : rw_cells asegs m3 (sp_ + -256) (FRMR L flush j0 j120 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
        { apply (rw_cells_agree asegs m2 m3 _ _ FR2). apply (agree_iv_of_pw _ m2 m3 _ _ PW); [lia| |].
          - unfold FRR, FRMR, rleA_slots, slowA_saved. cbn [cells_size csize Nat.add app length]. lia.
          - intros x Hx. unfold FRR, FRMR, rleA_slots, slowA_saved in Hx. cbn [cells_size csize Nat.add app length] in Hx. split; [left; unfold USTACK_TOP; lia| lia]. }
        assert (ZS3 : rw_cells asegs m3 (dl_S L) (zs_call_cells haG L (ds_strm X1) zq1 zq2 zq3 zqv)).
        { apply (rw_cells_agree asegs m2 m3 _ _ ZS2). apply (agree_iv_of_pw _ m2 m3 _ _ PW); [lia| |].
          - unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app]. lia.
          - intros x Hx. unfold zs_call_cells, zs_priv_cells in Hx. cbn [cells_size csize Nat.add app] in Hx.
            split; [home_ac| lia]. }
        assert (GA3 : rw_cells asegs m3 (dl_As L) (dsA_cells L d1 h1 h2 h3 h4 h5)).
        { apply (rw_cells_agree asegs m2 m3 _ _ GA2). apply (agree_iv_of_pw _ m2 m3 _ _ PW); [lia| |].
          - unfold dsA_cells. cbn [cells_size csize Nat.add]. lia.
          - intros x Hx. unfold dsA_cells in Hx. cbn [cells_size csize Nat.add] in Hx. split; [right; right; left; exists (dl_As L), 5968; split; [exact INs| lia]| lia]. }
        assert (DST3 : DSTAGs haG asegs m3 L d1 wsG hsG lbG).
        { apply (DSTAGs_agree haG asegs m2 m3 L d1 ST2). apply (ag_blocksAGs_of_pw haG _ m2 m3 L LAY PW).
          intros x Hx. destruct (in_dchunksAG L wsG hsG lbG x Hx) as (q & qn & INq & Rq). split.
          - right; right; left. exists q, qn. split; [apply LV'; exact INq| exact Rq].
          - pose proof (iog_ow _ _ _ _ _ _ _ _ _ IO) as S1'. pose proof (iog_op _ _ _ _ _ _ _ _ _ IO) as S2'. pose proof (iog_oh _ _ _ _ _ _ _ _ _ IO) as S3'.
            unfold apart in S1', S2', S3'. unfold in_dblocksAG in Hx. lia. }
        assert (O1' : u8arr asegs m3 (dl_NO L) (firstn kk (outv rest0 (ds_strm X1)))).
        { apply (u8arr_agree asegs m2 m3 _ _ O1). rewrite length_firstn, OL, Nat.min_l by lia.
          apply (agree_iv_of_pw _ m2 m3 _ _ PW); [lia| lia|]. intros x Hx. split; [right; right; left; exists p, pk; split; [exact INp| lia]| lia]. }
        assert (O3' : u8arr asegs m3 (dd + flen) (skipn (kk + Z.to_nat flen) (outv rest0 (ds_strm X1)))).
        { replace (dd + flen) with (dl_NO L + Z.of_nat kk + Z.of_nat (Z.to_nat flen)) by lia.
          apply (u8arr_agree asegs m2 m3 _ _ O3). rewrite length_skipn, OL.
          apply (agree_iv_of_pw _ m2 m3 _ _ PW); [lia| lia|]. intros x Hx. split; [right; right; left; exists p, pk; split; [exact INp| lia]| lia]. }
        assert (NEW : u8arr asegs m3 dd (zb8 sl)).
        { split; [exact BS3|]. rewrite LBZ. apply (wr_at_transport asegs m2 m3); [| exact WM3].
          apply (wr_at_sub m2 (dl_NO L) (Z.of_nat (length rest0))); [exact WR1| lia| lia| lia]. }
        assert (OUT3 : u8arr asegs m3 (dl_NO L) (outv rest0 (cs_emit (ds_strm X1) sl))).
        { rewrite outv_emit by (subst sl kk; rewrite P.Z_dkit.arr_slice_length'; exact KL).
          apply u8arr_app. split; [exact O1'|]. rewrite length_firstn, OL, Nat.min_l by lia.
          apply u8arr_app. split; [exact NEW|]. rewrite LBZ. subst sl. rewrite P.Z_dkit.arr_slice_length'. exact O3'. }
        clear O1 O3 O1' O3' NEW WR1.
        assert (ENV3 : denvAG RT Σ' m3 L wsG hsG lbG (sp_ + -256) lo).
        { apply (denvAG_icpt RT AF Σ' m2 m3 L (sp_ + -256) lo dd flen ENV2 ltac:(lia) (conj ART3 (conj MI3 (conj WM3 ST3))) PRES3).
          - intros x Hx. clear - GRw GRh GRl GRwa GRha GRla Hx SEPzo KL FP SR. lia.
          - intros x Hx. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. pose proof (iog_img _ _ _ _ _ _ _
            _ _ IO) as IMG. cbn [di_top haG] in IMG. unfold ZA_SEGTOP in IMG.
            clear - GRw GRh GRl GRwa GRha GRla Rx IMG KL FP NO0. lia. }
        assert (PR3 : rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) sp_ (slow_W L wsG hsG lbG rest0 lo sp_) me m3).
        { intros a Ha Ho. rewrite (PRES3 a); [exact (PRES2 a Ha Ho)| |].
          - rewrite EL', EL, EF', EF. apply (aclient_mono (rt_live RT Σ0) (rt_frames RT Σ0) sp_); [exact Ha| auto| auto| lia].
          - unfold slow_W in Ho. cbn [outside] in Ho. destruct Ho as (_ & _ & _ & _ & _ & _ & _ & HNO & _). clear - GRw GRh GRl GRwa GRha GRla HNO KL FP. lia. }
        assert (DIN3 : din asegs m3 L inp).
        { unfold din in DIN2. unfold din. apply (bytes_at_agree asegs m2 m3 _ _ DIN2). rewrite zb8_length. fold (zlength inp).
          destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|]. pose proof (iog_io _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as SEPio. pose proof (iog_ni _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as NI0. unfold apart in SEPio.
          destruct INO as [E0|[(pi & ki & INi & Q1 & Q2)|(K1 & K2 & _)]]; [rewrite E0; intros a Ha; unfold zlength in Ha; cbn in Ha; lia| |];
            (apply (agree_iv_of_pw _ m2 m3 _ _ PW); [lia| lia| intros x Hx]).
          - split; [right; right; left; exists pi, ki; split; [rewrite EL', EL; exact INi| lia]| clear - GRw GRh GRl GRwa GRha GRla Hx SEPio KL FP; lia].
          - split; [left; lia| clear - GRw GRh GRl GRwa GRha GRla Hx SEPio KL FP; lia]. }

        assert (AM3 : forall m', munch [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] m3 m' -> wmono asegs m3 m' -> ART RT Σ' m').
        { intros m' MU WM. apply (ART_of_munch RT AF Σ' m3 m' _ lo ART3 LOW' MU WM).
          apply wclient_cons; [intros x Hx; home_ac|].
          apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (dl_As L), 5968. split; [exact INs| lia]. }

        pose proof (rfbC_w3 RT AF Σ' L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL IO LV' LOW' X FOK LBS WSX RAO
                      j0 j120 u0 u1 u2 (wz dd) b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F3 fc2 m3 zq1 zq2 zq3 zqv h1 h2 h3 h4 h5 FP MI3 AM3 FR3 ZS3 (deg_zsh _ _ _ _ _ _ _ _ _ ENV3) GA3) as W.
        unfold fbcRM in W, Hc5'.
        walk_cps W c5 Hc5' Σ' MST. intros c6 Hc6. clear Hc5'.
        destruct (ASTA_unpack RT Σ' _ _ c6 Hc6) as (ms6 & (m4 & z10 & z11 & -> & MU4 & WM4 & MI4 & FR4 & ZS4 & ZSH4 & (k1 & k2 & k3 & k4 & k5 & GA4)) & Hc6'). clear Hc6.

        assert (SINV4 : RI Σ' (k + ZA_TRFB_COST) (flush_block_only X 1) m4 zq1 zq2 zq3 zqv j0 j120).
        { rewrite EX.
          pose proof (lag_zs _ _ _ _ _ LAY) as Z1. pose proof (lag_zS _ _ _ _ _ LAY) as Z6. unfold sh_apart in Z1, Z6.
          assert (STK4 : stk asegs m4 lo (sp_ + -256)) by (apply (stk_transport_disjoint asegs _ m3 m4 lo (sp_ + -256) ST3 MU4 WM4); cbn [disjoint_from]; lia).
          split; [exact SAME2|]. split.
          { apply (denvAG_ret RT AF Σ' Σ' m3 m4 L (sp_ + -256) lo 0 [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] ENV3 ltac:(lia)).
            - split; [exact (AM3 m4 MU4 WM4)| split; [exact MI4| split; [exact WM4| exact STK4]]].
            - split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [lia| exact (fun _ h => h)]]]]].
            - intros a Ha Ho. apply MU4. exact Ho.
            - intros x Hx. cbn [outside]. clear - GRw GRh GRl GRwa GRha GRla Hx Z1 Z6 SR. lia.
            - intros x Hx. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. clear Hx.
              pose proof (lag_s _ _ _ _ _ LAY) as (_ & _ & _ & Is). cbn [di_top haG] in Is, RS. unfold ZA_SEGTOP in *.
                clear - GRw GRh GRl GRwa GRha GRla Rx Is RS. cbn [outside]. lia. }
          split.
          { intros a Ha Ho. rewrite (MU4 a); [exact (PR3 a Ha Ho)|]. unfold slow_W in Ho. cbn [outside] in Ho |- *.
            destruct Ho as (_ & HS & HAs & _). refine (conj HS (conj _ I)). clear - GRw GRh GRl GRwa GRha GRla HAs. lia. }
          split; [exact (wmono_trans _ _ _ _ WMe2 (wmono_trans _ _ _ _ WM3 WM4))|].
          split; [exact FR4|].
          split; [exact (fp_tail_DST m3 m4 L d1 flen k1 k2 k3 k4 k5 DST3 MU4 GA4)|].
          split; [exact ZS4|].
          split.
          { assert (OUT4 : u8arr asegs m4 (dl_NO L) (outv rest0 (cs_emit (ds_strm X1) sl))).
            { apply (u8arr_agree asegs m3 m4 _ _ OUT3). rewrite outv_length by (rewrite P.Z_dkit.cs_emit_out_len; subst sl kk; rewrite P.Z_dkit.arr_slice_length'; exact KL).
              apply (agree_iv_of_munch _ m3 m4 _ _ MU4); [lia| lia| cbn [disjoint_from]; clear - GRw GRh GRl GRwa GRha GRla NO0 SEPos SEPoS; lia]. }
            unfold dout, fp_tail. cbv zeta. destruct (ds_pending d1 - flen =? 0); dsred; rewrite ES; dsred; exact OUT4. }
          split; [apply P.Z_slow_kit.box; rewrite <- EX; exact ROOMF|].
          unfold din in DIN3. unfold din. apply (bytes_at_agree asegs m3 m4 _ _ DIN3). rewrite zb8_length. fold (zlength inp).
          destruct INO as [E0|INn]; [rewrite E0; intros a Ha; unfold zlength in Ha; cbn in Ha; lia|].
          destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|]. pose proof (iog_is _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as SEPis. pose proof (iog_iS _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as SEPiS. pose proof (iog_ni _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as NI0. unfold apart in SEPis, SEPiS.
          eapply agree_iv_munch; [exact MU4| lia| lia|]. cbn [disjoint_from]. clear - GRw GRh GRl GRwa GRha GRla SEPis SEPiS NI0. unfold io_low in NI0. lia. }

        rewrite EX in SINV4, KRET.
        assert (RAO4 : 0 <= cs_avail_out (ds_strm (fp_tail d1 flen)) < 2^31).
        { unfold fp_tail. cbv zeta. destruct (ds_pending d1 - flen =? 0); dsred; rewrite ES, EAO; lia. }
        pose proof (RINVA_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH ONO _ _ _ _ _ _ _ _ _ _ SINV4) as AM4.
        pose proof (WINVR_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me _ _ _ _ _ _ _ _ _ _ SINV4) as W4.
        assert (RP4 : 0 <= ds_pending (fp_tail d1 flen) < 2^31).
        { unfold fp_tail. cbv zeta. destruct (ds_pending d1 - flen =? 0); dsred; lia. }
        assert (WR4 : - 2 <= ds_wrap (fp_tail d1 flen) <= 2) by (rewrite <- EX, WRF; exact WRP).
        pose proof (rfbC_wx RT AF Σ' L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL IO LV' LOW' X FOK LBS WSX RAO
                      m4 (fp_tail d1 flen) j0 j120 (wz RA_MCC_RA) u0 u1 u2 (wz (Z.shiftr (dl_As L + 40) 3 + SHB)) (wz (dl_As L)) z10 z11 b2 b4 b5 b6 b7
                      (wz (dl_As L + 40)) (wz (dl_S L + 32)) (wz flen) (wz SHB) (wz (dl_As L + 32)) (wz (dl_S L)) (wz (Z.shiftr (dl_S L + 32) 3 + SHB))
                      (wz (Z.shiftr (dl_As L + 32) 3 + SHB)) u3 u4 u5 u6
                      F3 fc2 m4 zq1 zq2 zq3 zqv AM4 W4 RAO4 RP4 WR4) as W.
        walk_cps W c6 Hc6' Σ' MST. intros c7 Hc7. clear Hc6'.
        destruct (ASTA_unpack RT Σ' _ _ c7 Hc7) as (ms7 & (z1 & z5 & z6 & z7 & z8 & z9 & z11' & z12 & z13 & z14 & z15 & z16 & z17 & z18 & z19 & z20 & z21 & z22 & z23 & z24 & z25 & z26 & z27 & z28 & z29 & z30 & z31 & ->) & Hc7'). clear Hc7.
        specialize (KRET Σ'). unfold RKAret in KRET.
        eapply KRET; [exact SINV4| exact Hc7'].
Qed.
End RFCG.
