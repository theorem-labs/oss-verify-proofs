(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Zg_stoA_tripU.v md5                                  *)
(* w5a-carry (            ): A/Zg_stoA_tripU.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 6c3ee1e4a647f467fb79bd42b69020d5 *)
(* ASan 1.4 re-walk (mmap-port           ): the used-section glue over the 1.4 used / used2 / used3 statements (sp_ - 320,
   the kit's three slots, s0 = the break flag lz, MC4_RA        , MC5_RA        , MC6_RA        , the 5-list D group). *)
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
  Core.P.Z_dkit Core.P.Z_tr_kit Asan.P.Z_fw_slide Asan.P.Zg_sto_head Asan.P.Zg_sto_emit ubsan_halts.P.Zg_sto_model
  Asan.P.Zg_sto_rdo Asan.P.Zg_sto_ole Asan.P.Zg_sto_used Asan.P.Zg_sto_fill Asan.P.Zg_sto_fin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe ubsan_halts.Z.RefDeflFast1
  ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflStored2 ubsan_halts.Z.RefDeflStored4 ubsan_halts.Z.RefDeflStored5
  ubsan_halts.Z.RefDeflStored6 ubsan_halts.Z.RefDeflStored7 ubsan_halts.Z.RefDeflStored8 ubsan_halts.Z.RefDeflStored9
  ubsan_halts.Z.RefDeflStored1 ubsan_halts.Z.RefDeflSafeS ubsan_halts.Z.BitsModel.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_copy.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_rdo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_trip.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_trip2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_trip3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_trip4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_used.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_used2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_used3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_fill.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_fill2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_tripF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_fin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_fin2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_epi.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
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
Section TRU.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.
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
Local Notation SKSret' := (SKSret RT Σ0 PMc L wsG hsG lbG flush used0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation KFILL' := (KFILL RT Σ0 PMc L wsG hsG lbG flush used0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation TP := (wz TP_A).
Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.
Local Ltac sinv_open SINV :=
  pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN);
  pose proof (deg_live _ _ _ _ _ _ _ _ _ ENV) as LV; pose proof (deg_low _ _ _ _ _ _ _ _ _ ENV) as LOW;
  pose proof (SINVS_AM RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH ONO _ _ _ _ _ _ _ _ _ _ _ SINV) as AM;
  pose proof (WINVS_refl RT Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me _ _ _ _ _ _ _ _ _ _ _ SINV) as W0.

(* mmap-port           , ASan 1.4: the used-section continuations, frame sp_ - 320 and the kit's three slots.
   LASTT        : s0 = lz (the break flag), s1 = s + 96, s4 = flush, s7 = gsh s, s9 = SHB, s10 = s + 5928, s11 = s.
   APP        : s0 = lz, s1 = s6 = used, s8 = 65535. *)
Definition KLASTT (T : TSet) (Σc : rts RT) (k : Z) (lz : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x24 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m j168 j192 j200 zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR x1 (wz (sp_ + -320)) gp TP x5 x6 x7 (wz lz) (wz (dl_As L + 96)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz flush) x21 x22
                                (wz (gsh (dl_As L))) x24 (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) x28 x29 x30 x31)
                           F (wz STA_LASTT) fc None m (seg_rom asegs))) c ->
    realizes asegs c T.

Definition KAPP (T : TSet) (Σc : rts RT) (k : Z) (lz : Z) (W : deflate_state) (used : Z) : Prop :=
  forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k W m j168 j192 j200 zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR x1 (wz (sp_ + -320)) gp TP x5 x6 x7 (wz lz) (wz used) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz flush) x21 (wz used)
                                (wz (gsh (dl_As L))) (wz 65535) (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) x28 x29 x30 x31) F (wz STA_APP) fc None m (seg_rom asegs))) c ->
    realizes asegs c T.

Lemma glue_lastt : forall (T : TSet) (Σc : rts RT) (k : Z) (lz : Z) (X2 : deflate_state),
  0 <= lz <= 1 -> 0 <= ds_high_water X2 < 2^64 -> 0 <= ds_strstart X2 <= (2 * wsG) -> 0 <= cs_avail_in (ds_strm X2) < 2^31 -> 0 <= ds_block_start X2 <= ds_strstart X2 ->
  (lz = 0 -> SKSret' T Σc k 3 (hw_st X2)) ->
  (lz = 1 -> flush <> 0 /\ flush <> 4 /\ cs_avail_in (ds_strm X2) = 0 /\ ds_block_start X2 = ds_strstart X2 -> SKSret' T Σc k 1 (hw_st X2)) ->
  (lz = 1 -> ~ (flush <> 0 /\ flush <> 4 /\ cs_avail_in (ds_strm X2) = 0 /\ ds_block_start X2 = ds_strstart X2) -> KFILL' T Σc k (hw_st X2)) ->
  KLASTT T Σc k lz X2.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros T Σc k lz X2 RLZ RHW RSS RAI RBS HK3 HK1 HKF. unfold KLASTT. intros until c. intros SINV Hc. sinv_open SINV.
  pose proof LO as LO'. unfold ZA_STO_STACK, RT_STACK in LO'.
  pose proof (stoA_lastt (ALLOC := ALLOC) RT AF Σc L flush used0 inp rest0 lo sp_ gp TP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
    s10 s11 ltac:(lia) LOS SPH LAY BEL IO LV m X2 lz
                x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x24 x28 x29 x30 x31 F fc m j168 j192 j200 zp1 zp2 zp3 zresv AM W0 RLZ HFL RHW ltac:(clear - RSS GRw; lia) RAI RBS) as W.
  walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (m1 & W1 & CASES) & Hc1'). clear Hc1.
  pose proof (SINVS_of_WINVS RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W1) as SINV1.
  destruct CASES as [(L0 & y1 & y5 & y6 & y7 & y8 & y9 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y19 & y20 & y21 & y22 & y23 & y24 & y25 & y26 & y27 & y28 & y29 & y30 & y31 & ->)
                   |[(L1 & F0 & F4 & A0 & B0 & y1 & y5 & y6 & y7 & y8 & y9 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y19 & y20 & y21 & y22 & y23 & y24 & y25 & y26 & y27 & y28 & y29 & y30 & y31 & ->)
                    |(L1 & NB & y1 & y5 & y6 & y7 & y10 & y12 & y13 & y14 & y15 & y16 & y17 & y19 & y22 & y24 & y28 & y29 & y30 & y31 & ->)]].
  - specialize (HK3 L0). unfold SKSret in HK3. exact (HK3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m1 _ _ _ _ _ _ _ c1 SINV1 Hc1').
  - specialize (HK1 L1 (conj F0 (conj F4 (conj A0 B0)))). unfold SKSret in HK1. exact (HK1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m1 _ _ _ _ _ _ _ c1 SINV1 Hc1').
  - specialize (HKF L1 NB). unfold KFILL in HKF.
    replace (wz (ds_strstart X2)) with (wz (ds_strstart (hw_st X2))) in Hc1' by (destruct (hw_st_facts X2) as (E & _); rewrite E; reflexivity).
    exact (HKF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m1 _ _ _ _ _ _ _ c1 SINV1 Hc1').
Qed.

Lemma glue_app : forall (T : TSet) (Σc : rts RT) (k : Z) (lz : Z) (W : deflate_state) (used : Z),
  cs_input (ds_strm W) = arr_of_list inp -> ds_w_size W = wsG -> 0 <= ds_strstart W -> ds_strstart W + used <= (2 * wsG) -> 0 <= ds_insert W <= wsG ->
  0 < used < wsG -> used <= cs_next_in (ds_strm W) -> cs_next_in (ds_strm W) <= zlength inp ->
  KLASTT T Σc k lz (P.Zg_sto_used.app_st inp W used) ->
  KAPP T Σc k lz W used.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros T Σc k lz W used INP WS RSS RSU RINS RU RUNI RNIL HK. unfold KAPP. intros until c. intros SINV Hc. sinv_open SINV.
  pose proof LO as LO'. unfold ZA_STO_STACK, RT_STACK in LO'. pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  assert (EU : bv_unsigned (wz (sp_ + -320)) = sp_ + -320) by (apply unsigned_lit; lia).
  pose proof (stoA_appA (ALLOC := ALLOC) RT AF Σc L flush used0 rest0 lo sp_ gp TP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 ltac:(lia) LOS SPH LAY BEL LV m W used
                x1 x5 x6 x7 (wz lz) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x28 x29 x30 x31 F fc m j168 j192 j200 zp1 zp2 zp3 zresv AM W0
                ltac:(lia) ltac:(lia) RUNI) as Wa.
  walk_cps Wa c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & <- & Hc1'). clear Hc1.
  pose proof ENV as [ARTm MIm STKm _ TOP _ _ _ HOME ZSHm _ LIBm]. unfold USTACK_TOP in TOP.
  pose proof SAME as (EL & EF & _ & _).
  set (l := arr_slice (arr_of_list inp) (cs_next_in (ds_strm W) - used) used).
  assert (Ll : length l = Z.to_nat used) by (subst l; apply P.Z_dkit.arr_slice_length').
  assert (LBZ : Z.of_nat (length (zb8 l)) = used) by (rewrite zb8_length, Ll; lia).
  pose proof (din_bytesA m L inp (cs_next_in (ds_strm W) - used) used DIN ltac:(lia) ltac:(lia) ltac:(lia)) as SRC. fold l in SRC.
  assert (NEI : inp <> []) by (intros E; rewrite E in RNIL; unfold zlength in RNIL; cbn in RNIL; lia).
  (* gzio: the input is a live chunk, or on the client's stack at or above sp (the deflate input widening) *)
  assert (CHK : checked_src RT Σc m (wz (sp_ + -320)) lo (dl_NI L + (cs_next_in (ds_strm W) - used)) used).
  { pose proof SAME as (_ & _ & ESp & EVs & _).
    destruct INO as [E|[(pi & ki & INi & Q1 & Q2)|(K1 & K2 & K3)]]; [exact (False_ind _ (NEI E))| |].
    - rewrite <- EL in INi.
      exact (checked_src_live RT AF Σc m (wz (sp_ + -320)) lo pi ki (dl_NI L + (cs_next_in (ds_strm W) - used)) used ARTm INi
               ltac:(lia) ltac:(unfold zlength in *; lia) LOW).
    - apply checked_src_stk; [lia| unfold zlength in *; lia| rewrite EU; lia|].
      apply (acc_sub asegs m (dl_NI L) (zlength inp) _ used (K3 Σc m ARTm EVs ESp)); unfold zlength in *; lia. }
  assert (INw : In (dl_Aw L, 2 * wsG) (rt_live RT Σc)) by (apply LV; do 3 right; left; reflexivity).
  pose proof ST as STd. open_DSTAGs STd. assert (LW1 : arr_len (ds_window W) = 2 * ds_w_size W) by (exact (lnag_win _ LENS)).
  clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY0.
  apply (MCPY Σc PMc (wz STA_MC5_RA) (wz (sp_ + -320)) gp TP x5 x6 x7 (wz lz) (wz used)
           (wz (dl_Aw L + ds_strstart W)) (wz (dl_NI L + (cs_next_in (ds_strm W) - used))) (wz used) (wz (dl_NI L + cs_next_in (ds_strm W))) x14 x15 x16 x17 x18 x19 (wz flush) x21 (wz used)
           (wz (gsh (dl_As L))) (wz 65535) (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) x28 x29 x30 x31 F fc m
           (dl_Aw L + ds_strstart W) (dl_NI L + (cs_next_in (ds_strm W) - used)) (zb8 l) lo FDO MST).
  + reflexivity.
  + reflexivity.
  + rewrite LBZ. reflexivity.
  + lia.
  + pose proof (iog_ni0 _ _ _ _ _ _ _ _ _ IO). lia.
  + lia.
  + exact SRC.
  + rewrite LBZ. exact CHK.
  + rewrite LBZ. exact (checked_dst_live RT AF Σc m (wz (sp_ + -320)) (dl_Aw L) (2 * wsG) (dl_Aw L + ds_strstart W) used ARTm INw ltac:(lia) ltac:(lia) ltac:(lia)).
  + rewrite LBZ. pose proof (iog_iw0 _ _ _ _ _ _ _ _ _ IO) as SEPiw. unfold apart in SEPiw. unfold zlength in SEPiw, RNIL. clear - GRw GRh GRl GRwa GRha GRla SEPiw RNIL RU RUNI RSS RSU. lia.
  + exact ARTm.
  + exact MIm.
  + unfold call_ok. rewrite EU. split; [exact STKm|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
    replace (sp_ + -320) with (sp_ + (-20) * 16) by lia. rewrite Z_mod_plus_full. exact AL.
  + unfold STA_MC5_RA, e_asan_memcpy in Hc1' |- *. exact Hc1'.
  + intros c3 Hc3. clear Hc1'.
    destruct (ASTA_unpack RT Σc _ _ c3 Hc3) as (ms3 & (m3 & RS3 & RA3 & PRES3 & BS3) & Hc3'). clear Hc3.
    destruct RS3 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F3 & ->).
    rewrite EU in RA3, PRES3. rewrite LBZ in PRES3. unfold STA_MC5_RA in Hc3'. rewrite (ret_pc_even (symaddr (Symbols.Asan.s_deflate_stored + 0xac4)%Z)) in Hc3' by lia.
    pose proof RA3 as (ART3 & MI3 & WM3 & STK3).
    destruct (SINVS_icpt_win (ALLOC := ALLOC) RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
      s10 s11 me LO LOS SPH LAY BEL IO
                INO ONO
                Σc k W m m3 _ _ _ zp1 zp2 zp3 zresv (zb8 l) (ds_strstart W) used SINV RA3 PRES3 BS3 LBZ ltac:(lia) ltac:(lia) ltac:(lia) LW1)
      as (ENV3 & PR3 & WMe3 & FR3 & ZS3 & OUT3 & DIN3 & AGs & AGp & AGh & AGb & WIN3 & AM3).
    unfold zb8 in WIN3. unfold l in WIN3.
    rewrite (P.Z_tr_kit.av8_blit' (ds_window W) (arr_of_list inp) (2 * wsG) (ds_strstart W) (cs_next_in (ds_strm W) - used) used) in WIN3 by lia.
    pose proof (DST_rewindow (ALLOC := ALLOC) m m3 L W _ ST AGs AGp AGh AGb WIN3 ltac:(rewrite arr_len_blit;
      reflexivity)) as DST3.
    rewrite arr_blit_upd in DST3. fold l in DST3.
    set (W1 := set_window W (arr_upd (ds_window W) (ds_strstart W) l)) in *.
    pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0. pose proof (iog_img _ _ _ _ _ _ _ _ _ IO) as IMG. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos. pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEPob. pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as SEPoS. pose proof (iog_zo _ _ _ _ _ _ _ _ _ IO) as SEPzo. unfold apart in SEPos, SEPob, SEPoS. unfold sh_apart in SEPzo.
    pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. pose proof (lag_zS _ _ _ _ _ LAY) as QzS. pose proof (lag_Ss _ _ _ _ _ LAY) as QSs. unfold sh_apart, apart in Qzs, QzS, QSs.
    pose proof (lag_sw _ _ _ _ _ LAY) as Qsw. unfold apart in Qsw.
    pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
    assert (AM3' : forall m', munch [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] m3 m' -> wmono asegs m3 m' -> ART RT Σc m').
    { intros m' MU WM. apply AM3; [| exact WM]. eapply munch_weaken; [| exact MU]. unfold sub_fp, slow_W. cbn [outside]. intros x Hx.
      destruct Hx as (_ & _ & H3 & _). refine (conj _ (conj _ I)); clear - GRw GRh GRl GRwa GRha GRla H3; lia. }
    pose proof DST3 as D3. open_DSTAGs D3. destruct GA as (hA1 & hA2 & hA3 & hA4 & hA5 & GA). open_D GD.

    pose proof (stoA_appB (ALLOC := ALLOC) RT AF Σc L flush used0 lo sp_ gp TP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      ltac:(lia) LOS SPH LAY BEL LV W1 used
                  u0 u1 u2 (wz lz) (wz (dl_Aw L + ds_strstart W)) b1 b2 b3 b4 b5 b6 b7 x18 x19 x21 u3 u4 u5 u6 F3 fc m3 j168 j192 j200 hA1 hA2 hA3 hA4 hA5 hD0 hD1 hD2 hD3 hD4
                  ltac:(subst W1; dsred; exact WS) ltac:(subst W1; dsred; lia) ltac:(subst W1; dsred; lia) ltac:(subst W1; dsred; lia) RU MI3 AM3' FR3 GA GD) as W2.
    walk_cps W2 c3 Hc3' Σc MST. intros c4 Hc4. clear Hc3'.
    destruct (ASTA_unpack RT Σc _ _ c4 Hc4) as (ms4 & (m4 & y1 & y5 & y6 & y7 & w10 & w11 & w12 & w13 & w14 & w15 & w16 & w17 & w18 & w19 & w21 & w22 & w24 & y28 & y29 & y30 & y31 & ->
                                                 & MU4 & WM4 & MI4 & FR4 & (k1 & k2 & k3 & k4 & k5 & GA4) & (e0 & e1 & e2 & e3 & e4 & GD4)) & Hc4'). clear Hc4.
    assert (SINV4 : SI Σc k (P.Zg_sto_used.app_st inp W used) m4 j168 j192 j200 zp1 zp2 zp3 zresv).
    { unfold P.Zg_sto_used.app_st. fold l.
      assert (STK4 : stk asegs m4 lo (sp_ + -320)) by (apply (stk_transport_disjoint asegs _ m3 m4 lo (sp_ + -320) STK3 MU4 WM4); cbn [disjoint_from]; lia).
      split; [exact SAME|]. split.
      { apply (denvAG_ret RT AF Σc Σc m3 m4 L (sp_ + -320) lo 0 [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] ENV3 ltac:(lia)).
        - split; [exact (AM3' m4 MU4 WM4)| split; [exact MI4| split; [exact WM4| exact STK4]]].
        - split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity|]; split; [lia| exact (fun _ h => h)]]]].
        - intros a Ha Ho. apply MU4. exact Ho.
        - intros x Hx. cbn [outside]. clear - GRw GRh GRl GRwa GRha GRla Hx Qzs SR. lia.
        - intros x Hx. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. clear Hx.
          pose proof (lag_s _ _ _ _ _ LAY) as (_ & _ & _ & Is). cbn [di_top haG] in Is, RS. unfold ZA_SEGTOP in *. clear
            - GRw GRh GRl GRwa GRha GRla Rx Is RS. cbn [outside]. lia. }
      split.
      { intros a Ha Ho. rewrite (MU4 a); [exact (PR3 a Ha Ho)|]. unfold slow_W in Ho. cbn [outside] in Ho |- *.
        destruct Ho as (_ & _ & HAs & _). refine (conj _ (conj _ I)); clear - GRw GRh GRl GRwa GRha GRla HAs; lia. }
      split; [exact (wmono_trans _ _ _ _ WMe3 WM4)|].
      split; [exact FR4|].
      split.
      { pose proof (lag_sw _ _ _ _ _ LAY) as Q5. pose proof (lag_sp _ _ _ _ _ LAY) as Q6. pose proof (lag_sh _ _ _ _ _ LAY) as Q7. pose proof (lag_sb _ _ _ _ _ LAY) as Q8. unfold apart in Q5, Q6, Q7, Q8.
        repeat match goal with H : geoAG _ |- _ => revert H | H : dszAG _ _ _ _ |- _ => revert H end. clear - GRw GRh GRl GRwa GRha GRla GB GC Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY0 MU4 GA4 GD4 Q5 Q6 Q7 Q8. intros.
        tr_groupsAGs MU4. subst W1.
        constructor; [exists k1, k2, k3, k4, k5; unfold dsA_cells in GA4 |- *; dsred; dsred_in GA4; exact GA4| exact GB| exact GC
                     | exists e0, e1, e2, e3, e4; unfold dsD_cells in GD4 |- *; dsred; dsred_in GD4; exact GD4
                     | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| unfold dwinGs in Gwin |- *; dsred; dsred_in Gwin; exact Gwin| exact Gprev| exact Ghead| exact Gpend
                     | P.Z_slow_kit.close_lens_set LENS| exact LAY0| assumption| assumption]. }
      split.
      { dsred. apply (rw_cells_transport asegs _ m3 m4 _ _ ltac:(subst W1; dsred_in ZS3; exact ZS3) MU4 WM4). unfold zs_call_cells, zs_priv_cells. cbn [disjoint_from cells_size csize Nat.add app length]. lia. }
      split.
      { unfold dout in OUT3 |- *. dsred. subst W1. dsred_in OUT3. apply (u8arr_agree asegs m3 m4 _ _ OUT3). rewrite (outv_length rest0 (ds_strm W) ltac:(dsred_in ROOM; exact (unbox _ ROOM))).
        apply (agree_iv_of_munch _ m3 m4 _ _ MU4); [lia| lia| cbn [disjoint_from]; clear - GRw GRh GRl GRwa GRha GRla NO0 SEPos LO' Bs; lia]. }
      split; [dsred; subst W1; dsred_in ROOM; exact ROOM|].
      unfold din in DIN3 |- *. apply (bytes_at_agree asegs m3 m4 _ _ DIN3). rewrite zb8_length. fold (zlength inp).
      destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
      pose proof (iog_is _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as SEPis. pose proof (iog_iS _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as SEPiS. pose proof (iog_ni _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as NI0. unfold apart in SEPis, SEPiS.
      eapply agree_iv_munch; [exact MU4| lia| lia|]. cbn [disjoint_from]. clear - GRw GRh GRl GRwa GRha GRla SEPis SEPiS NI0. unfold io_low in NI0. lia. }
    unfold KLASTT in HK.
    exact (HK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F3 fc m4 _ _ _ _ _ _ _ c4 SINV4 Hc4').
Qed.

Local Notation KBRK' := (KBRK RT Σ0 PMc L wsG hsG lbG flush used0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).

Lemma glue_used : forall (T : TSet) (Σc : rts RT) (k : Z) (lz : Z) (XL : deflate_state),
  let used := used0 - cs_avail_in (ds_strm XL) in
  so_inv XL -> ds_w_size XL = wsG -> cs_input (ds_strm XL) = arr_of_list inp -> 0 <= used0 < 2^31 -> cs_avail_in (ds_strm XL) <= used0 ->
  used <= cs_next_in (ds_strm XL) -> cs_next_in (ds_strm XL) <= zlength inp ->
  KLASTT T Σc k lz (st_wupd XL used) ->
  KBRK' T Σc k lz XL.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros T Σc k lz XL used HV WS INP RU0 RAIL RUNI RNIL HK. unfold KBRK. intros until c. intros SINV Hc. sinv_open SINV.
  pose proof LO as LO'. unfold ZA_STO_STACK, RT_STACK in LO'. pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  assert (EU : bv_unsigned (wz (sp_ + -320)) = sp_ + -320) by (apply unsigned_lit; lia).
  pose proof (vi_str _ HV) as Vstr. pose proof (vi_bs _ HV) as Vbs. pose proof (vi_wsz _ HV) as Vwsz. pose proof (vi_ins _ HV) as Vins.
  pose proof (vi_mat _ HV) as Vmat. pose proof (vi_ai _ HV) as Vai. pose proof (vi_ni _ HV) as Vni. rewrite WS in Vstr, Vwsz, Vins.

  pose proof (stoA_brk (ALLOC := ALLOC) RT AF Σc L flush used0 rest0 lo sp_ gp TP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 ltac:(lia) LOS SPH LAY BEL LV m XL
                x1 x5 x6 x7 (wz lz) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x24 x28 x29 x30 x31 F fc m j168 j192 j200 zp1 zp2 zp3 zresv AM W0 ltac:(lia) ltac:(lia)) as W.
  walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (y12 & ->) & Hc1'). clear Hc1.
  destruct (Z.eqb_spec used0 (cs_avail_in (ds_strm XL))) as [E0|NE0].
  {
    replace used with 0 in HK by (subst used; lia). rewrite st_wupd_0 in HK. unfold KLASTT in HK. unfold stoRA in Hc1'.
    replace (used0 =? cs_avail_in (ds_strm XL)) with true in Hc1' by (symmetry; apply Z.eqb_eq; exact E0). cbv iota in Hc1'.
    exact (HK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m _ _ _ _ _ _ _ c1 SINV Hc1'). }
  replace (used0 =? cs_avail_in (ds_strm XL)) with false in Hc1' by (symmetry; apply Z.eqb_neq; exact NE0). cbv iota in Hc1'.

  pose proof (stoA_usedA (ALLOC := ALLOC) RT AF Σc L flush used0 inp rest0 lo sp_ gp TP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
    s10 s11 ltac:(lia) LOS SPH LAY BEL IO LV m XL
                x1 x5 x6 x7 (wz lz) y12 x13 x15 x16 x17 x18 x19 x21 x24 x28 x29 x30 x31 F fc m j168 j192 j200 zp1 zp2 zp3 zresv AM W0
                WS Vwsz ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) RUNI Vni) as W2.
  cbv zeta in W2. fold used in W2.
  walk_cps W2 c1 Hc1' Σc MST. intros c2 Hc2. clear Hc1'.
  destruct (ASTA_unpack RT Σc _ _ c2 Hc2) as (ms2 & (m1 & CASES) & Hc2'). clear Hc2.
  destruct CASES as [(KU & W1 & y13 & ->)|[(KU & KS & W1 & y13 & ->)|(KU & KS & W1 & y10 & y11 & y13 & ->)]].
  -
    assert (NU : used <> 0) by lia.
    rewrite (st_wupd_sup XL used NU ltac:(lia)) in HK. cbv zeta in HK. rewrite !P.Zg_sto_used.strm_set_matches, !P.Zg_sto_used.win_set_matches, INP in HK.
    set (Xs := set_matches XL 2) in *.
    pose proof (SINVS_of_WINVS RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W1) as SINV1.
    clear AM W0 SAME ENV PRES WMe FR ST ZS OUT ROOM DIN LV LOW W1.
    sinv_open SINV1.
    pose proof ENV as [ARTm MIm STKm _ TOP _ _ _ HOME ZSHm _ LIBm]. unfold USTACK_TOP in TOP.
    pose proof SAME as (EL & EF & _ & _).

    set (l := arr_slice (arr_of_list inp) (cs_next_in (ds_strm XL) - ds_w_size XL) (ds_w_size XL)) in *.
    assert (Ll : length l = Z.to_nat (ds_w_size XL)) by (subst l; apply P.Z_dkit.arr_slice_length').
    assert (LBZ : Z.of_nat (length (zb8 l)) = ds_w_size XL) by (rewrite zb8_length, Ll; lia).
    pose proof (din_bytesA m1 L inp (cs_next_in (ds_strm XL) - ds_w_size XL) (ds_w_size XL) DIN ltac:(lia) ltac:(lia) ltac:(lia)) as SRC. fold l in SRC.
    replace (dl_NI L + (cs_next_in (ds_strm XL) - ds_w_size XL)) with (dl_NI L + (cs_next_in (ds_strm XL) - wsG)) in SRC by lia.
    assert (NEI : inp <> []) by (intros E; rewrite E in RNIL; unfold zlength in RNIL; cbn in RNIL; lia).
    (* gzio: the input is a live chunk, or on the client's stack at or above sp (the deflate input widening) *)
    assert (CHK : checked_src RT Σc m1 (wz (sp_ + -320)) lo (dl_NI L + (cs_next_in (ds_strm XL) - wsG)) (ds_w_size XL)).
    { pose proof SAME as (_ & _ & ESp & EVs & _).
      destruct INO as [E|[(pi & ki & INi & Q1 & Q2)|(K1 & K2 & K3)]]; [exact (False_ind _ (NEI E))| |].
      - rewrite <- EL in INi.
        exact (checked_src_live RT AF Σc m1 (wz (sp_ + -320)) lo pi ki (dl_NI L + (cs_next_in (ds_strm XL) - wsG)) (ds_w_size XL)
                 ARTm INi ltac:(lia) ltac:(unfold zlength in *; lia) LOW).
      - apply checked_src_stk; [lia| unfold zlength in *; lia| rewrite EU; lia|].
        apply (acc_sub asegs m1 (dl_NI L) (zlength inp) _ (ds_w_size XL) (K3 Σc m1 ARTm EVs ESp)); unfold zlength in *; lia. }
    assert (INw : In (dl_Aw L, 2 * wsG) (rt_live RT Σc)) by (apply LV; do 3 right; left; reflexivity).
    pose proof ST as STd. open_DSTAGs STd. assert (LW1 : arr_len (ds_window Xs) = 2 * ds_w_size Xs) by (exact (lnag_win _ LENS)).
    clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY0.
    apply (MCPY Σc PMc (wz STA_MC6_RA) (wz (sp_ + -320)) gp TP x5 x6 x7 (wz lz) (wz (dl_As L + 96))
             (wz (dl_Aw L)) (wz (dl_NI L + (cs_next_in (ds_strm XL) - wsG))) (wz wsG) y13 (wz used0) x15 x16 x17 x18 x19 (wz flush) x21 x24
             (wz (gsh (dl_As L))) (wz 65535) (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) x28 x29 x30 x31 F fc m1
             (dl_Aw L) (dl_NI L + (cs_next_in (ds_strm XL) - wsG)) (zb8 l) lo FDO MST).
    + reflexivity.
    + reflexivity.
    + rewrite LBZ, WS. reflexivity.
    + lia.
    + pose proof (iog_ni0 _ _ _ _ _ _ _ _ _ IO). lia.
    + lia.
    + exact SRC.
    + rewrite LBZ. exact CHK.
    + rewrite LBZ. exact (checked_dst_live RT AF Σc m1 (wz (sp_ + -320)) (dl_Aw L) (2 * wsG) (dl_Aw L) (ds_w_size XL) ARTm INw ltac:(lia) ltac:(lia) ltac:(lia)).
    + rewrite LBZ. pose proof (iog_iw0 _ _ _ _ _ _ _ _ _ IO) as SEPiw. unfold apart in SEPiw. unfold zlength in SEPiw, RNIL. clear - GRw GRh GRl GRwa GRha GRla SEPiw RNIL RUNI KU Vni WS. lia.
    + exact ARTm.
    + exact MIm.
    + unfold call_ok. rewrite EU. split; [exact STKm|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      replace (sp_ + -320) with (sp_ + (-20) * 16) by lia. rewrite Z_mod_plus_full. exact AL.
    + unfold STA_MC6_RA, e_asan_memcpy in Hc2' |- *. exact Hc2'.
    + intros c3 Hc3. clear Hc2'.
      destruct (ASTA_unpack RT Σc _ _ c3 Hc3) as (ms3 & (m3 & RS3 & RA3 & PRES3 & BS3) & Hc3'). clear Hc3.
      destruct RS3 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F3 & ->).
      rewrite EU in RA3, PRES3. rewrite LBZ in PRES3. unfold STA_MC6_RA in Hc3'. rewrite (ret_pc_even (symaddr (Symbols.Asan.s_deflate_stored + 0xb6c)%Z)) in Hc3' by lia.
      pose proof RA3 as (ART3 & MI3 & WM3 & STK3).
      assert (PRES3' : rt_pres_ex (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -320) (dl_Aw L + 0) (ds_w_size XL) m1 m3) by (rewrite Z.add_0_r; exact PRES3).
      assert (BS3' : bytes_at asegs m3 (dl_Aw L + 0) (zb8 l)) by (rewrite Z.add_0_r; exact BS3).
      destruct (SINVS_icpt_win (ALLOC := ALLOC) RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
        s10 s11 me LO LOS SPH LAY BEL IO
                  INO ONO
                  Σc k Xs m1 m3 _ _ _ zp1 zp2 zp3 zresv (zb8 l) 0 (ds_w_size XL) SINV1 RA3 PRES3' BS3' LBZ ltac:(lia) ltac:(lia) ltac:(lia) LW1)
        as (ENV3 & PR3 & WMe3 & FR3 & ZS3 & OUT3 & DIN3 & AGs & AGp & AGh & AGb & WIN3 & AM3).
      unfold zb8 in WIN3. unfold l in WIN3.
      rewrite (P.Z_tr_kit.av8_blit' (ds_window Xs) (arr_of_list inp) (2 * wsG) 0 (cs_next_in (ds_strm XL) - ds_w_size XL) (ds_w_size XL)) in WIN3 by lia.
      pose proof (DST_rewindow (ALLOC := ALLOC) m1 m3 L Xs _ ST AGs AGp AGh AGb WIN3 ltac:(rewrite arr_len_blit;
        reflexivity)) as DST3.
      rewrite arr_blit_upd in DST3. fold l in DST3. change (ds_window Xs) with (ds_window XL) in DST3.
      clear SRC WIN3. clearbody l. rewrite WS in HK.
      set (Y := set_window Xs (arr_upd (ds_window XL) 0 l)) in *.
      pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0. pose proof (iog_img _ _ _ _ _ _ _ _ _ IO) as IMG. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos. pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEPob. pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as SEPoS. pose proof (iog_zo _ _ _ _ _ _ _ _ _ IO) as SEPzo. unfold apart in SEPos, SEPob, SEPoS. unfold sh_apart in SEPzo.
      pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. pose proof (lag_zS _ _ _ _ _ LAY) as QzS. pose proof (lag_Ss _ _ _ _ _ LAY) as QSs. unfold sh_apart, apart in Qzs, QzS, QSs.
      pose proof (lag_sw _ _ _ _ _ LAY) as Qsw. unfold apart in Qsw.
      pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
      assert (AM3' : forall m', munch [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] m3 m' -> wmono asegs m3 m' -> ART RT Σc m').
      { intros m' MU WM. apply AM3; [| exact WM]. eapply munch_weaken; [| exact MU]. unfold sub_fp, slow_W. cbn [outside]. intros x Hx.
        destruct Hx as (_ & _ & H3 & _). refine (conj _ (conj _ I)); clear - GRw GRh GRl GRwa GRha GRla H3; lia. }
      pose proof DST3 as D3. open_DSTAGs D3. destruct GA as (hA1 & hA2 & hA3 & hA4 & hA5 & GA). open_D GD.

      pose proof (stoA_suppB (ALLOC := ALLOC) RT AF Σc L flush used0 lo sp_ gp TP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
        s11 ltac:(lia) LOS SPH LAY BEL LV Y
                    u0 u1 u2 (wz lz) (wz (dl_Aw L)) b1 b2 b3 b4 b5 b6 b7 x18 x19 x21 x24 u3 u4 u5 u6 F3 fc m3 j168 j192 j200 hA1 hA2 hA3 hA4 hA5 hD0 hD1 hD2 hD3 hD4
                    ltac:(subst Y Xs; dsred; exact WS) MI3 AM3' FR3 GA GD) as W3.
      walk_cps W3 c3 Hc3' Σc MST. intros c4 Hc4. clear Hc3'.
      destruct (ASTA_unpack RT Σc _ _ c4 Hc4) as (ms4 & (m4 & y1 & y5 & y6 & y7 & w10 & w11 & w12 & w13 & w14 & w15 & w16 & w17 & w18 & w19 & w21 & w22 & w24 & y28 & y29 & y30 & y31 & ->
                                                   & MU4 & WM4 & MI4 & FR4 & (k1 & k2 & k3 & k4 & k5 & GA4) & (e0 & e1 & e2 & e3 & e4 & GD4)) & Hc4'). clear Hc4.
      assert (SINV4 : SI Σc k (set_block_start (set_insert (set_strstart Y wsG) wsG) wsG) m4 j168 j192 j200 zp1 zp2 zp3 zresv).
      { assert (STK4 : stk asegs m4 lo (sp_ + -320)) by (apply (stk_transport_disjoint asegs _ m3 m4 lo (sp_ + -320) STK3 MU4 WM4); cbn [disjoint_from]; lia).
        split; [exact SAME|]. split.
        { apply (denvAG_ret RT AF Σc Σc m3 m4 L (sp_ + -320) lo 0 [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] ENV3 ltac:(lia)).
          - split; [exact (AM3' m4 MU4 WM4)| split; [exact MI4| split; [exact WM4| exact STK4]]].
          - split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity|]; split; [lia| exact (fun _ h => h)]]]].
          - intros a Ha Ho. apply MU4. exact Ho.
          - intros x Hx. cbn [outside]. clear - GRw GRh GRl GRwa GRha GRla Hx Qzs SR. lia.
          - intros x Hx. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. clear Hx.
            pose proof (lag_s _ _ _ _ _ LAY) as (_ & _ & _ & Is). cbn [di_top haG] in Is, RS. unfold ZA_SEGTOP in *.
              clear - GRw GRh GRl GRwa GRha GRla Rx Is RS. cbn [outside]. lia. }
        split.
        { intros a Ha Ho. rewrite (MU4 a); [exact (PR3 a Ha Ho)|]. unfold slow_W in Ho. cbn [outside] in Ho |- *.
          destruct Ho as (_ & _ & HAs & _). refine (conj _ (conj _ I)); clear - GRw GRh GRl GRwa GRha GRla HAs; lia. }
        split; [exact (wmono_trans _ _ _ _ WMe3 WM4)|].
        split; [exact FR4|].
        split.
        { pose proof (lag_sw _ _ _ _ _ LAY) as Q5. pose proof (lag_sp _ _ _ _ _ LAY) as Q6. pose proof (lag_sh _ _ _ _ _ LAY) as Q7. pose proof (lag_sb _ _ _ _ _ LAY) as Q8. unfold apart in Q5, Q6, Q7, Q8.
          repeat match goal with H : geoAG _ |- _ => revert H | H : dszAG _ _ _ _ |- _ => revert H end. clear - GRw GRh GRl GRwa GRha GRla GB GC Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY0 MU4 GA4 GD4 Q5 Q6 Q7 Q8. intros.
          tr_groupsAGs MU4.
          constructor; [exists k1, k2, k3, k4, k5; exact GA4| exact GB| exact GC| exists e0, e1, e2, e3, e4; exact GD4
                       | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| unfold dwinGs in Gwin |- *; dsred; dsred_in Gwin; exact Gwin| exact Gprev| exact Ghead| exact Gpend
                       | P.Z_slow_kit.close_lens_set LENS| exact LAY0| assumption| assumption]. }
        split.
        { dsred. apply (rw_cells_transport asegs _ m3 m4 _ _ ltac:(subst Y Xs; dsred_in ZS3; exact ZS3) MU4 WM4). unfold zs_call_cells, zs_priv_cells. cbn [disjoint_from cells_size csize Nat.add app length]. lia. }
        split.
        { unfold dout in OUT3 |- *. dsred. subst Y Xs. dsred_in OUT3. apply (u8arr_agree asegs m3 m4 _ _ OUT3). rewrite (outv_length rest0 (ds_strm XL) ltac:(dsred_in ROOM; exact (unbox _ ROOM))).
          apply (agree_iv_of_munch _ m3 m4 _ _ MU4); [lia| lia| cbn [disjoint_from]; clear - GRw GRh GRl GRwa GRha GRla NO0 SEPos LO' Bs; lia]. }
        split; [dsred; subst Y Xs; dsred_in ROOM; exact ROOM|].
        unfold din in DIN3 |- *. apply (bytes_at_agree asegs m3 m4 _ _ DIN3). rewrite zb8_length. fold (zlength inp).
        destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
        pose proof (iog_is _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as SEPis. pose proof (iog_iS _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as SEPiS. pose proof (iog_ni _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as NI0. unfold apart in SEPis, SEPiS.
        eapply agree_iv_munch; [exact MU4| lia| lia|]. cbn [disjoint_from]. clear - GRw GRh GRl GRwa GRha GRla SEPis SEPiS NI0. unfold io_low in NI0. lia. }
      unfold KLASTT in HK. subst Y Xs.
      exact (HK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F3 fc m4 _ _ _ _ _ _ _ c4 SINV4 Hc4').
  -
    assert (NU : used <> 0) by lia.
    rewrite (st_wupd_sla XL used NU ltac:(lia) ltac:(lia)) in HK. cbv zeta in HK. rewrite ?P.Zg_sto_used.win_set_strstart, WS in HK.
    set (n1 := ds_strstart XL - wsG) in *.
    set (X1 := set_strstart XL n1) in *.
    assert (Rn1 : 0 <= n1 <= wsG) by lia.
    pose proof (SINVS_of_WINVS RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W1) as SINV1.
    clear AM W0 SAME ENV PRES WMe FR ST ZS OUT ROOM DIN LV LOW W1.
    sinv_open SINV1.
    pose proof ENV as [ARTm MIm STKm _ TOP _ _ _ HOME ZSHm _ LIBm]. unfold USTACK_TOP in TOP.
    pose proof SAME as (EL & EF & _ & _).
    pose proof ST as STd. open_DSTAGs STd. open_winGs Gwin.
    assert (LW1 : arr_len (ds_window X1) = 2 * ds_w_size X1) by (exact (lnag_win _ LENS)).
    pose proof (u8arr_sub_bytes asegs m1 (dl_Aw L) _ (Z.to_nat wsG) (Z.to_nat n1) Gwin ltac:(rewrite av8_length; lia)) as SRC.
    replace (dl_Aw L + Z.of_nat (Z.to_nat wsG)) with (dl_Aw L + wsG) in SRC by lia.
    set (src := firstn (Z.to_nat n1) (skipn (Z.to_nat wsG) (av8 (ds_window X1) (2 * wsG)))) in *.
    assert (LBZ : Z.of_nat (length src) = n1) by (subst src; rewrite length_firstn, length_skipn, av8_length; lia).
    clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY0.
    assert (INw : In (dl_Aw L, 2 * wsG) (rt_live RT Σc)) by (apply LV; do 3 right; left; reflexivity).
    apply (MCPY Σc PMc (wz STA_MC4_RA) (wz (sp_ + -320)) gp TP x5 x6 x7 (wz lz) (wz used)
             (wz (dl_Aw L)) (wz (dl_Aw L + wsG)) (wz n1) y13 (wz used0) x15 x16 x17 x18 x19 (wz flush) x21 (wz used)
             (wz (gsh (dl_As L))) (wz 65535) (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) x28 x29 x30 x31 F fc m1
             (dl_Aw L) (dl_Aw L + wsG) src lo FDO MST).
    + reflexivity.
    + reflexivity.
    + rewrite LBZ. reflexivity.
    + lia.
    + lia.
    + rewrite LBZ. lia.
    + exact SRC.
    + rewrite LBZ. exact (checked_src_live RT AF Σc m1 (wz (sp_ + -320)) lo (dl_Aw L) (2 * wsG) (dl_Aw L + wsG) n1 ARTm INw ltac:(lia) ltac:(lia) LOW).
    + rewrite LBZ. exact (checked_dst_live RT AF Σc m1 (wz (sp_ + -320)) (dl_Aw L) (2 * wsG) (dl_Aw L) n1 ARTm INw ltac:(lia) ltac:(lia) ltac:(lia)).
    + rewrite LBZ. lia.
    + exact ARTm.
    + exact MIm.
    + unfold call_ok. rewrite EU. split; [exact STKm|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      replace (sp_ + -320) with (sp_ + (-20) * 16) by lia. rewrite Z_mod_plus_full. exact AL.
    + unfold STA_MC4_RA, e_asan_memcpy in Hc2' |- *. exact Hc2'.
    + intros c3 Hc3. clear Hc2'.
      destruct (ASTA_unpack RT Σc _ _ c3 Hc3) as (ms3 & (m3 & RS3 & RA3 & PRES3 & BS3) & Hc3'). clear Hc3.
      destruct RS3 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F3 & ->).
      rewrite EU in RA3, PRES3. rewrite LBZ in PRES3. unfold STA_MC4_RA in Hc3'. rewrite (ret_pc_even (symaddr (Symbols.Asan.s_deflate_stored + 0xa04)%Z)) in Hc3' by lia.
      pose proof RA3 as (ART3 & MI3 & WM3 & STK3).
      assert (PRES3' : rt_pres_ex (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -320) (dl_Aw L + 0) n1 m1 m3) by (rewrite Z.add_0_r; exact PRES3).
      assert (BS3' : bytes_at asegs m3 (dl_Aw L + 0) src) by (rewrite Z.add_0_r; exact BS3).
      destruct (SINVS_icpt_win (ALLOC := ALLOC) RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
        s10 s11 me LO LOS SPH LAY BEL IO INO ONO
                  Σc k X1 m1 m3 _ _ _ zp1 zp2 zp3 zresv src 0 n1 SINV1 RA3 PRES3' BS3' LBZ ltac:(lia) ltac:(lia) ltac:(lia) LW1)
        as (ENV3 & PR3 & WMe3 & FR3 & ZS3 & OUT3 & DIN3 & AGs & AGp & AGh & AGb & WIN3 & AM3).
      change (Z.to_nat 0) with 0%nat in WIN3. cbn [firstn app Nat.add] in WIN3. subst src.
      rewrite <- (P.Z_fw_slide.av8_blit_down (ds_window X1) (2 * wsG) wsG n1) in WIN3 by lia.
      pose proof (DST_rewindow (ALLOC := ALLOC) m1 m3 L X1 _ ST AGs AGp AGh AGb WIN3 ltac:(rewrite arr_len_blit;
        reflexivity)) as DST3.
      rewrite arr_blit_upd in DST3.
      set (X2 := set_window X1 (arr_upd (ds_window X1) 0 (arr_slice (ds_window X1) wsG n1))) in *.
      pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0. pose proof (iog_img _ _ _ _ _ _ _ _ _ IO) as IMG. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos. pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEPob. pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as SEPoS. pose proof (iog_zo _ _ _ _ _ _ _ _ _ IO) as SEPzo. unfold apart in SEPos, SEPob, SEPoS. unfold sh_apart in SEPzo.
      pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. pose proof (lag_zS _ _ _ _ _ LAY) as QzS. pose proof (lag_Ss _ _ _ _ _ LAY) as QSs. unfold sh_apart, apart in Qzs, QzS, QSs.
      pose proof (lag_sw _ _ _ _ _ LAY) as Qsw. unfold apart in Qsw.
      pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
      assert (AM3' : forall m', munch [(dl_As L + 5881, dl_As L + 5968)] m3 m' -> wmono asegs m3 m' -> ART RT Σc m').
      { intros m' MU WM. apply AM3; [| exact WM]. eapply munch_weaken; [| exact MU]. unfold sub_fp, slow_W. cbn [outside]. intros x Hx.
        destruct Hx as (_ & _ & H3 & _). refine (conj _ I). clear - GRw GRh GRl GRwa GRha GRla H3. lia. }
      pose proof DST3 as D3. open_DSTAGs D3. destruct GA as (hA1 & hA2 & hA3 & hA4 & hA5 & GA). open_D GD.

      pose proof (stoA_slide1B (ALLOC := ALLOC) RT AF Σc L flush used0 lo sp_ gp TP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
        s11 ltac:(lia) LOS SPH LAY BEL LV X2 used
                    u0 u1 u2 (wz lz) (wz (dl_Aw L)) b1 b2 b3 b4 b5 b6 b7 x18 x19 x21 u3 u4 u5 u6 F3 fc m3 j168 j192 j200 hA1 hA2 hA3 hA4 hA5 hD0 hD1 hD2 hD3 hD4
                    ltac:(subst X2 X1; dsred; exact WS) ltac:(subst X2 X1 n1; dsred; lia) ltac:(subst X2 X1; dsred; lia) ltac:(subst X2 X1; dsred; lia)
                    MI3 AM3' FR3 GA GD) as W3.
      walk_cps W3 c3 Hc3' Σc MST. intros c4 Hc4. clear Hc3'.
      destruct (ASTA_unpack RT Σc _ _ c4 Hc4) as (ms4 & (m4 & y1 & y5 & y6 & y7 & w10 & w11 & w12 & w13 & w14 & w15 & w16 & w17 & y28 & y29 & y30 & y31 & ->
                                                   & MU4 & WM4 & MI4 & FR4 & GA4 & GD4) & Hc4'). clear Hc4.
      assert (SINV4 : SI Σc k (sl_fix X2) m4 j168 j192 j200 zp1 zp2 zp3 zresv).
      { rewrite (P.Zg_sto_used.sl_fix_dec X2).
        assert (STK4 : stk asegs m4 lo (sp_ + -320)) by (apply (stk_transport_disjoint asegs _ m3 m4 lo (sp_ + -320) STK3 MU4 WM4); cbn [disjoint_from]; lia).
        split; [exact SAME|]. split.
        { apply (denvAG_ret RT AF Σc Σc m3 m4 L (sp_ + -320) lo 0 [(dl_As L + 5881, dl_As L + 5968)] ENV3 ltac:(lia)).
          - split; [exact (AM3' m4 MU4 WM4)| split; [exact MI4| split; [exact WM4| exact STK4]]].
          - split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity|]; split; [lia| exact (fun _ h => h)]]]].
          - intros a Ha Ho. apply MU4. exact Ho.
          - intros x Hx. cbn [outside]. clear - GRw GRh GRl GRwa GRha GRla Hx Qzs SR. lia.
          - intros x Hx. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. clear Hx.
            pose proof (lag_s _ _ _ _ _ LAY) as (_ & _ & _ & Is). cbn [di_top haG] in Is, RS. unfold ZA_SEGTOP in *.
              clear - GRw GRh GRl GRwa GRha GRla Rx Is RS. cbn [outside]. lia. }
        split.
        { intros a Ha Ho. rewrite (MU4 a); [exact (PR3 a Ha Ho)|]. unfold slow_W in Ho. cbn [outside] in Ho |- *.
          destruct Ho as (_ & _ & HAs & _). refine (conj _ I). clear - GRw GRh GRl GRwa GRha GRla HAs. lia. }
        split; [exact (wmono_trans _ _ _ _ WMe3 WM4)|].
        split; [exact FR4|].
        split.
        { pose proof (lag_sw _ _ _ _ _ LAY) as Q5. pose proof (lag_sp _ _ _ _ _ LAY) as Q6. pose proof (lag_sh _ _ _ _ _ LAY) as Q7. pose proof (lag_sb _ _ _ _ _ LAY) as Q8. unfold apart in Q5, Q6, Q7, Q8.
          repeat match goal with H : geoAG _ |- _ => revert H | H : dszAG _ _ _ _ |- _ => revert H end. clear - GRw GRh GRl GRwa GRha GRla GB GC Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY0 MU4 GA4 GD4 Q5 Q6 Q7 Q8. intros.
          tr_groupsAGs MU4.
          constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells in GA4 |- *; dsred; dsred_in GA4; exact GA4| exact GB| exact GC| exists hD0, hD1, hD2, hD3, hD4; exact GD4
                       | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| unfold dwinGs in Gwin |- *; dsred; dsred_in Gwin; exact Gwin| exact Gprev| exact Ghead| exact Gpend
                       | P.Z_slow_kit.close_lens_set LENS| exact LAY0| assumption| assumption]. }
        split.
        { dsred. apply (rw_cells_transport asegs _ m3 m4 _ _ ltac:(subst X2 X1; dsred_in ZS3; exact ZS3) MU4 WM4). unfold zs_call_cells, zs_priv_cells. cbn [disjoint_from cells_size csize Nat.add app length]. lia. }
        split.
        { unfold dout in OUT3 |- *. dsred. subst X2 X1. dsred_in OUT3. apply (u8arr_agree asegs m3 m4 _ _ OUT3). rewrite (outv_length rest0 (ds_strm XL) ltac:(dsred_in ROOM; exact (unbox _ ROOM))).
          apply (agree_iv_of_munch _ m3 m4 _ _ MU4); [lia| lia| cbn [disjoint_from]; clear - GRw GRh GRl GRwa GRha GRla NO0 SEPos LO' Bs; lia]. }
        split; [dsred; subst X2 X1; dsred_in ROOM; exact ROOM|].
        unfold din in DIN3 |- *. apply (bytes_at_agree asegs m3 m4 _ _ DIN3). rewrite zb8_length. fold (zlength inp).
        destruct INO as [E0|INn]; [rewrite E0; intros a Ha; unfold zlength in Ha; cbn in Ha; lia|].
        destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
        pose proof (iog_is _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as SEPis. pose proof (iog_ni _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as NI0. unfold apart in SEPis.
        eapply agree_iv_munch; [exact MU4| lia| lia|]. cbn [disjoint_from]. clear - GRw GRh GRl GRwa GRha GRla SEPis NI0. unfold io_low in NI0. lia. }

      set (X3 := sl_fix X2) in *.
      pose proof (sl_fix_facts X2) as (E1 & E2 & E3 & E4 & E5 & E6 & E7). fold X3 in E1, E2, E3, E4, E5, E6, E7.
      assert (EIN2 : cs_input (ds_strm X2) = arr_of_list inp) by (subst X2 X1; dsred; exact INP).
      assert (EWS2 : ds_w_size X2 = wsG) by (subst X2 X1; dsred; exact WS).
      assert (ENI2 : cs_next_in (ds_strm X2) = cs_next_in (ds_strm XL)) by (subst X2 X1; reflexivity).
      assert (ES2 : ds_strstart X2 = n1) by (subst X2 X1; reflexivity).
      assert (EI2 : ds_insert X2 = ds_insert XL) by (subst X2 X1; reflexivity).
      assert (HK' : KLASTT T Σc k lz (P.Zg_sto_used.app_st inp X3 used)).
      { unfold P.Zg_sto_used.app_st. rewrite E3, E5, EWS2. rewrite E3, EIN2 in HK. exact HK. }
      assert (G1 : cs_input (ds_strm X3) = arr_of_list inp) by (rewrite E3; exact EIN2).
      assert (G2 : ds_w_size X3 = wsG) by (rewrite E5; exact EWS2).
      assert (G3 : 0 <= ds_strstart X3) by (rewrite E1, ES2; clear - GRw GRh GRl GRwa GRha GRla Rn1; lia).
      assert (G4 : ds_strstart X3 + used <= (2 * wsG)) by (rewrite E1, ES2; clear - GRw GRh GRl GRwa GRha GRla Rn1 KU; lia).
      assert (G5 : 0 <= ds_insert X3 <= wsG) by (rewrite E4, ES2, EI2; clear - GRw GRh GRl GRwa GRha GRla Rn1 Vins; destruct (Z.ltb_spec n1 (ds_insert XL)); lia).
      assert (G6 : 0 < used < wsG) by (clear - GRw GRh GRl GRwa GRha GRla KU NE0 RAIL; lia).
      assert (G7 : used <= cs_next_in (ds_strm X3)) by (rewrite E3, ENI2; exact RUNI).
      assert (G8 : cs_next_in (ds_strm X3) <= zlength inp) by (rewrite E3, ENI2; exact RNIL).
      pose proof (glue_app T Σc k lz X3 used G1 G2 G3 G4 G5 G6 G7 G8 HK') as KA.
      unfold KAPP in KA.
      exact (KA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F3 fc m4 _ _ _ _ _ _ _ c4 SINV4 Hc4').
  -
    assert (NU : used <> 0) by lia.
    rewrite (st_wupd_app XL used NU ltac:(lia) ltac:(lia)) in HK. cbv zeta in HK. rewrite ?P.Zg_sto_used.win_set_strstart, ?P.Zg_sto_used.strm_set_window, ?P.Zg_sto_used.strm_set_strstart, INP in HK.
    change (set_block_start (set_insert (set_strstart (set_window XL (arr_upd (ds_window XL) (ds_strstart XL) (arr_slice (arr_of_list inp) (cs_next_in (ds_strm XL) - used) used)))
              (ds_strstart XL + used)) (ins_add (ds_insert XL) used (ds_w_size XL))) (ds_strstart XL + used)) with (P.Zg_sto_used.app_st inp XL used) in HK.
    pose proof (SINVS_of_WINVS RT AF Σ0 L flush used0 inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W1) as SINV1.
    pose proof (glue_app T Σc k lz XL used INP WS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) RUNI RNIL HK) as KA.
    unfold KAPP in KA.
    exact (KA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m1 _ _ _ _ _ _ _ c2 SINV1 Hc2').
Qed.
End TRU.
Arguments KLASTT : clear implicits. Arguments KLASTT {ALLOC}.
Arguments KAPP : clear implicits. Arguments KAPP {ALLOC}.
