(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Zg_stoA_trip2.v md5                                  *)
(* w5a-carry (            ): A/Zg_stoA_trip2.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 7a12022f41554c3fdd78a8a4061244c9 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Core.P.Z_slow_kit
  Core.P.Z_dkit Asan.P.Zg_sto_head Asan.P.Zg_sto_emit ubsan_halts.P.Zg_sto_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe ubsan_halts.Z.RefDeflFast1
  ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflStored2 ubsan_halts.Z.RefDeflStored4 ubsan_halts.Z.RefDeflStored5
  ubsan_halts.Z.RefDeflStored6 ubsan_halts.Z.RefDeflStored7 ubsan_halts.Z.RefDeflStored8 ubsan_halts.Z.RefDeflSafeS
  ubsan_halts.Z.BitsModel.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_fwA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_slowA_pass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_kit2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_head.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_emit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_emit2.
(* mmap-port             copy / rdo are not Required here (nothing in this text uses them). *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_trip.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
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
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Section TR2.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TSB : tr_stored_block_cpsAg RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.
Hypothesis ADL : adler32_specA.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush used0 : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis LO : lo + ZA_STO_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp_.
Hypothesis IO : dio_sepAG haG L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).
Hypothesis HFL : 0 <= flush <= 5.

Local Notation SI := (SINVS RT Σ0 L wsG hsG lbG flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation KEA' := (KEA RT Σ0 PMc L wsG hsG lbG flush used0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation KDISP' := (KDISP RT Σ0 PMc L wsG hsG lbG flush used0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation TP := (wz TP_A).
Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.
Local Ltac sinv_open SINV :=
  pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN);
  pose proof (deg_live _ _ _ _ _ _ _ _ _ ENV) as LV; pose proof (deg_low _ _ _ _ _ _ _ _ _ ENV) as LOW;
  pose proof (SINVS_AM RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH ONO _ _ _ _ _ _ _ _ _ _ _ SINV) as AM;
  pose proof (WINVS_refl RT Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me _ _ _ _ _ _ _ _ _ _ _ SINV) as W0.

Lemma glue_emit : forall (T : TSet) (Σc : rts RT) (k : Z) (X1 : deflate_state) (len left bs ss last : Z),
  let X2 := sb_patch X1 len in let X3 := tr_flush_bits X2 in
  let X4 := (if fp_len X3 =? 0 then X3 else fp_tail X3 (fp_len X3)) in
  0 <= len <= 65535 -> 4 <= ds_pending X1 <= 4 * lbG -> BINV (4 * lbG) X2 -> ds_pending X3 <= 4 * lbG ->
  0 <= ds_pending X3 /\ ds_pending X3 + 1 < 2^31 -> 0 <= ds_pending_out X3 /\ ds_pending_out X3 + fp_len X3 <= 4 * lbG ->
  0 <= cs_avail_out (ds_strm X1) < 2^31 ->
  (length (cs_out_rev (ds_strm X4)) <= length rest0)%nat ->
  KDISP' T Σc k X4 len left bs ss last ->
  KEA' T Σc k X1 len left bs ss last.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros T Σc k X1 len left bs ss last X2 X3 X4 RLEN RP1 BI2 RPB3 RP3 RPO3 RAO RM4 HK.
  unfold KEA. intros until c. intros SINV Hc. sinv_open SINV.
  pose proof LO as LO'. unfold ZA_STO_STACK, RT_STACK in LO'. pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  assert (EU : bv_unsigned (wz (sp_ + -320)) = sp_ + -320) by (apply unsigned_lit; lia).
  pose proof (sb_patch_keep X1 len) as KK2. cbv zeta in KK2. fold X2 in KK2. destruct KK2 as (K2s & _).
  pose proof (bits_keep X2) as KK3. cbv zeta in KK3. fold X3 in KK3. destruct KK3 as (K3s & _).
  assert (ES : ds_strm X3 = ds_strm X1) by (rewrite K3s; exact K2s).
  assert (RAO3 : 0 <= cs_avail_out (ds_strm X3) < 2^31) by (rewrite ES; exact RAO).

  pose proof (stoA_emitA1 (ALLOC := ALLOC) RT AF TRFB Σc L flush used0 inp rest0 lo sp_ gp TP ra s0 s1 s2 s3 s4 s5 s6 s7
    s8 s9 s10 s11 ltac:(lia) LOS SPH LAY BEL IO LV LOW m X1 len left bs ss last RLEN RP1 BI2 RPB3
                x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 F fc m j168 j192 j200 zp1 zp2 zp3 zresv AM W0) as W.
  walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (m1 & F1 & fc1 & y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & -> & W1) & Hc1'). clear Hc1.
  fold X2 X3 in W1.
  pose proof (SINVS_of_WINVS RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W1) as SINV1.
  clear AM W0 SAME ENV PRES WMe FR ST ZS OUT ROOM DIN LV LOW W1.
  sinv_open SINV1.

  pose proof (stoA_emitA2 (ALLOC := ALLOC) RT AF Σc L flush used0 inp rest0 lo sp_ gp TP ra s0 s1 s2 s3 s4 s5 s6 s7 s8
    s9 s10 s11 ltac:(lia) LOS SPH LAY BEL IO LV m1 X3 len left bs ss last RP3 RAO3
                y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 F1 fc1 m1 zp1 zp2 zp3 zresv AM W0) as W.
  walk_cps W c1 Hc1' Σc MST. intros c2 Hc2. clear Hc1'.
  destruct (ASTA_unpack RT Σc _ _ c2 Hc2) as (ms2 & (m2 & W2 & CASES) & Hc2'). clear Hc2.
  pose proof (SINVS_of_WINVS RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV1 W2) as SINV2.
  clear AM W0 SAME ENV PRES WMe FR ST ZS OUT ROOM DIN LV LOW W2 SINV1.
  destruct CASES as [(F0 & z1 & z5 & z6 & z7 & z8 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z19 & z20 & z21 & z22 & z24 & z25 & z26 & z27 & z28 & z29 & z30 & z31 & ->)
                    |(FP & z5 & z6 & z7 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & ->)].
  {
    subst X4. rewrite F0 in HK. change (0 =? 0) with true in HK. cbv iota in HK. unfold KDISP in HK.
    exact (HK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F1 fc1 m2 _ _ _ _ c2 SINV2 Hc2'). }

  subst X4. replace (fp_len X3 =? 0) with false in HK, RM4 by (symmetry; apply Z.eqb_neq; lia).
  set (flen := fp_len X3) in *.
  pose proof SINV2 as (SAME2 & ENV2 & PRES2 & WMe2 & FR2 & ST2 & ZS2 & OUT2 & ROOM2 & DIN2).
  pose proof ENV2 as [ART2 MI2 STK2 LOW2 TOP2 _ _ LV2 HOME ZSH2 _ LIB2]. unfold USTACK_TOP in TOP2.
  pose proof SAME2 as (EL2 & EF2 & _ & _).
  assert (FL : 0 <= flen <= cs_avail_out (ds_strm X3) /\ flen <= ds_pending X3).
  { subst flen. unfold fp_len. rewrite wrap32_id by lia. destruct (Z.ltb_spec (cs_avail_out (ds_strm X3)) (ds_pending X3)); lia. }
  set (kk := length (cs_out_rev (ds_strm X3))) in *.
  set (sl := arr_slice (ds_pending_buf X3) (ds_pending_out X3) flen).
  pose proof ST2 as STd. open_DSTAGs STd. open_pendGs Gpend.
  pose proof (u8arr_sub_bytes asegs m2 (dl_Ab L) _ (Z.to_nat (ds_pending_out X3)) (Z.to_nat flen) Gpend ltac:(rewrite av8_length; lia)) as SRC.
  rewrite av8_slice in SRC by lia. rewrite Z2Nat.id in SRC by lia. fold sl in SRC. fold (zb8 sl) in SRC.
  assert (LBSl : length (zb8 sl) = Z.to_nat flen) by (unfold zb8; rewrite length_map; subst sl; apply P.Z_dkit.arr_slice_length').
  assert (LBZ : Z.of_nat (length (zb8 sl)) = flen) by (rewrite LBSl; lia).
  assert (KL : (kk + Z.to_nat flen <= length rest0)%nat).
  { pose proof RM4 as RM. unfold fp_tail in RM. cbv zeta in RM.
    destruct (ds_pending X3 - flen =? 0); dsred in RM; unfold cs_emit in RM; dsred in RM; rewrite rev_append_rev, length_app, length_rev, P.Z_dkit.arr_slice_length' in RM; lia. }
  assert (NE : rest0 <> []) by (intros E; rewrite E in KL; cbn in KL; lia).
  destruct ONO as [E|(p & pk & INp & P1 & P2)]; [exact (False_ind _ (NE E))|].
  pose proof INp as INp0. rewrite <- EL2 in INp.
  assert (INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σc)) by (apply LV2; left; reflexivity).
  assert (INs : In (dl_As L, 5968) (rt_live RT Σc)) by (apply LV2; do 4 right; left; reflexivity).
  clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY0.
  apply (MCPY Σc PMc (wz STA_MC1_RA) (wz (sp_ + -320)) gp TP z5 z6 z7 (wz (dl_S L + 32)) (wz SHB)
           (wz (dl_NO L + Z.of_nat kk)) (wz (dl_Ab L + ds_pending_out X3)) (wz flen) z13 z14 z15 z16 z17 (wz ss) (wz flen) (wz (gsh (dl_As L + 40))) (wz (dl_As L + 40))
           (wz (dl_As L)) (wz bs) (wz (dl_As L + 32)) (wz (gsh (dl_As L + 32))) (wz (gsh (dl_S L + 32))) (wz (dl_S L)) z28 z29 z30 z31 F1 fc1 m2
           (dl_NO L + Z.of_nat kk) (dl_Ab L + ds_pending_out X3) (zb8 sl) lo FDO MST).
  - reflexivity.
  - reflexivity.
  - rewrite LBZ. reflexivity.
  - pose proof (iog_no _ _ _ _ _ _ _ _ _ IO). lia.
  - lia.
  - lia.
  - exact SRC.
  - rewrite LBZ. exact (checked_src_live RT AF Σc m2 (wz (sp_ + -320)) lo (dl_Ab L) (4 * lbG) (dl_Ab L + ds_pending_out X3) flen ART2 INb ltac:(lia) ltac:(lia) LOW2).
  - rewrite LBZ. exact (checked_dst_live RT AF Σc m2 (wz (sp_ + -320)) p pk (dl_NO L + Z.of_nat kk) flen ART2 INp ltac:(lia) ltac:(lia) ltac:(lia)).
  - rewrite LBZ. pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEPob. unfold apart in SEPob. lia.
  - exact ART2.
  - exact MI2.
  - unfold call_ok. rewrite EU. split; [exact STK2|]. split; [exact LOW2|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
    replace (sp_ + -320) with (sp_ + (-20) * 16) by lia. rewrite Z_mod_plus_full. exact AL.
  - unfold STA_MC1_RA, e_asan_memcpy in Hc2' |- *. exact Hc2'.
  - intros c3 Hc3. clear Hc2'.
    destruct (ASTA_unpack RT Σc _ _ c3 Hc3) as (ms3 & (m3 & RS3 & RA3 & PRES3 & BS3) & Hc3'). clear Hc3.
    destruct RS3 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F3 & ->).
    rewrite EU in RA3, PRES3. rewrite LBZ in PRES3. unfold STA_MC1_RA in Hc3'. rewrite (ret_pc_even 0x8e444) in Hc3' by lia.
    pose proof RA3 as (ART3 & MI3 & WM3 & STK3).
    destruct (SINVS_icpt_out RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LO LOS SPH LAY BEL IO INO (or_intror (ex_intro _ p (ex_intro _ pk (conj INp0 (conj P1 P2)))))
                Σc k X3 m2 m3 _ _ _ zp1 zp2 zp3 zresv (zb8 sl) flen SINV2 RA3 PRES3 BS3 LBZ FP KL)
      as (ENV3 & PR3 & WMe3 & FR3 & DST3 & ZS3 & OUT3 & DIN3 & AM3).
    pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0. pose proof (iog_img _ _ _ _ _ _ _ _ _ IO) as IMG. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos. pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEPob. pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as SEPoS. pose proof (iog_zo _ _ _ _ _ _ _ _ _ IO) as SEPzo. unfold apart in SEPos, SEPob, SEPoS. unfold sh_apart in SEPzo.
    pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. pose proof (lag_zS _ _ _ _ _ LAY) as QzS. pose proof (lag_Ss _ _ _ _ _ LAY) as QSs. unfold sh_apart, apart in Qzs, QzS, QSs.
    pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
    assert (AM3' : forall m', munch [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] m3 m' -> wmono asegs m3 m' -> ART RT Σc m').
    { intros m' MU WM. apply AM3; [| exact WM]. eapply munch_weaken; [| exact MU]. unfold sub_fp, slow_W. cbn [outside]. intros x Hx.
      destruct Hx as (_ & H2 & H3 & _). refine (conj H2 (conj _ I)). clear - GRw GRh GRl GRwa GRha GRla H3. lia. }
    pose proof DST3 as D3. open_DSTAGs D3.
    destruct GA as (hA1 & hA2 & hA3 & hA4 & hA5 & GA).
    pose proof (deg_zsh _ _ _ _ _ _ _ _ _ ENV3) as ZSH3.

    pose proof (stoA_emitC (ALLOC := ALLOC) RT AF Σc L flush used0 inp rest0 lo sp_ gp TP ra s0 s1 s2 s3 s4 s5 s6 s7 s8
      s9 s10 s11 ltac:(lia) LOS SPH LAY BEL IO LV2 X3 bs ss RP3 RAO3 flen
                  u0 u1 u2 (wz (dl_NO L + Z.of_nat kk)) b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F3 fc1 m3 (wz left) (wz len) (wz last) zp1 zp2 zp3 zresv hA1 hA2 hA3 hA4 hA5
                  eq_refl FP MI3 AM3' FR3 ZS3 ZSH3 GA) as W.
    walk_cps W c3 Hc3' Σc MST. intros c4 Hc4. clear Hc3'.
    destruct (ASTA_unpack RT Σc _ _ c4 Hc4) as (ms4 & (m4 & w1 & w5 & w6 & w7 & w8 & w10 & w11 & w12 & w13 & w14 & w15 & w16 & w17 & w19 & w20 & w21 & w22 & w24 & w25 & w26 & w27 & w28 & w29 & w30 & w31 & ->
                                                 & MU4 & WM4 & MI4 & FR4 & ZS4 & ZSH4 & (k1 & k2 & k3 & k4 & k5 & GA4)) & Hc4'). clear Hc4.
    assert (SINV4 : SI Σc k (fp_tail X3 flen) m4 (wz left) (wz len) (wz last) zp1 zp2 zp3 zresv).
    { assert (STK4 : stk asegs m4 lo (sp_ + -320)) by (apply (stk_transport_disjoint asegs _ m3 m4 lo (sp_ + -320) STK3 MU4 WM4); cbn [disjoint_from]; lia).
      split; [exact SAME2|]. split.
      { apply (denvAG_ret RT AF Σc Σc m3 m4 L (sp_ + -320) lo 0 [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] ENV3 ltac:(lia)).
        - split; [exact (AM3' m4 MU4 WM4)| split; [exact MI4| split; [exact WM4| exact STK4]]].
        - split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity|]; split; [lia| exact (fun _ h => h)]]]].
        - intros a Ha Ho. apply MU4. exact Ho.
        - intros x Hx. cbn [outside]. clear - GRw GRh GRl GRwa GRha GRla Hx Qzs QzS SR. lia.
        - intros x Hx. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. clear Hx.
          pose proof (lag_s _ _ _ _ _ LAY) as (_ & _ & _ & Is). cbn [di_top haG] in Is, RS. unfold ZA_SEGTOP in *. clear
            - GRw GRh GRl GRwa GRha GRla Rx Is RS. cbn [outside]. lia. }
      split.
      { intros a Ha Ho. rewrite (MU4 a); [exact (PR3 a Ha Ho)|]. unfold slow_W in Ho. cbn [outside] in Ho |- *.
        destruct Ho as (_ & HS & HAs & _). refine (conj HS (conj _ I)). clear - GRw GRh GRl GRwa GRha GRla HAs. lia. }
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
          apply (agree_iv_of_munch _ m3 m4 _ _ MU4); [lia| lia| cbn [disjoint_from]; clear - GRw GRh GRl GRwa GRha GRla NO0 SEPos SEPoS; lia]. }
        unfold dout, fp_tail. cbv zeta. destruct (ds_pending X3 - flen =? 0); dsred; exact OUT4. }
      split; [apply P.Z_slow_kit.box; exact RM4|].
      unfold din in DIN3. unfold din. apply (bytes_at_agree asegs m3 m4 _ _ DIN3). rewrite zb8_length. fold (zlength inp).
      destruct INO as [E0|INn]; [rewrite E0; intros a Ha; unfold zlength in Ha; cbn in Ha; lia|].
      destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
      pose proof (iog_is _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as SEPis. pose proof (iog_iS _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as SEPiS. pose proof (iog_ni _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as NI0. unfold apart in SEPis, SEPiS.
      eapply agree_iv_munch; [exact MU4| lia| lia|]. cbn [disjoint_from]. clear - GRw GRh GRl GRwa GRha GRla SEPis SEPiS NI0. unfold io_low in NI0. lia. }
    unfold KDISP in HK.
    exact (HK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F3 fc1 m4 _ _ _ _ c4 SINV4 Hc4').
Qed.
End TR2.
