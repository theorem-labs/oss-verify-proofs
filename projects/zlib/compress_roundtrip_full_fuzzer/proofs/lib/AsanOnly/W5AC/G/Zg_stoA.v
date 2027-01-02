(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Zg_stoA.v md5                                  *)
(* w5a-carry (            ): A/Zg_stoA.v, source md5                                  *)
(* ASan 1.4 re-walk (mmap-port           ): the kit's three frame slots (j168 j192 j200) and stoRA's 1.4 register file
   (x20 = flush fixed by SKS) through stoA_pro; the glue texts keep their 1.3.1 interfaces. *)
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
  Asan.P.Zg_sto_rdo Asan.P.Zg_sto_ole Asan.P.Zg_sto_used Asan.P.Zg_sto_fill Asan.P.Zg_sto_fin Asan.P.Zg_sto.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_pro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_loop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_tripG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_tripU.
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
Local Notation OL s := (length (cs_out_rev (ds_strm s))).

(* r59 (mmap-port): P.Zg_sto.deflate_stored_tail at the given sizes.  P's lemma pins w_size 32768 and the pending
   buffer 65536, so its min_block is 32768; at every geometry min_block is mbG wsG lbG (ZAr_modelG, the value the
   stored family's loop already takes).  The proof is P's, with the pins read off the size facts. *)
Lemma deflate_stored_tailG : forall X flush (WSg LBg : Z), st_entry X -> ds_w_size X = WSg -> ds_pending_buf_size X = 4 * LBg ->
  512 <= WSg <= 32768 -> 128 <= LBg <= 32768 ->
  deflate_stored X flush
  = P.Zg_sto.sto_tail flush (cs_avail_in (ds_strm X))
      (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WSg LBg)))
      (snd (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WSg LBg))).
Proof.
  intros X flush WSg LBg SE WS PBS RW RL. pose proof SE as [HV Hp Hpo Hbb Hpbs Hao]. pose proof (vi_ai _ HV) as Vai. pose proof (vi_ni _ HV) as Vni.
  pose proof (mbG_range WSg LBg RW RL) as MBR.
  rewrite deflate_stored_eq. cbv zeta.
  replace (wrap32 (MIN (ds_pending_buf_size X - 5) (ds_w_size X))) with (mbG WSg LBg)
    by (unfold mbG; rewrite PBS, WS; replace (4 * LBg - 5) with (LBg * 4 - 5) by lia; reflexivity).
  destruct (loop_TI (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WSg LBg) SE ltac:(rewrite WS; lia) ltac:(lia)) as [_ R]. cbv zeta in R.
  revert R.
  generalize (snd (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WSg LBg))) as last.
  generalize (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WSg LBg))) as sL.
  intros sL last (HTL & SL & BSL & INL & ANL & AIL & AOL & OLL & Hlast & BVL).
  pose proof HTL as [HVL HpL HpoL HbbL HpbsL HaoL]. pose proof SL as (W1 & W2 & W3 & W4 & _). dsred_in W4.
  replace (wrap32 (cs_avail_in (ds_strm X) - cs_avail_in (ds_strm sL))) with (cs_avail_in (ds_strm X) - cs_avail_in (ds_strm sL))
    by (rewrite wrap32_mod; symmetry; apply Z.mod_small; lia).
  unfold P.Zg_sto.sto_tail, P.Zg_sto.sto_s2, P.Zg_sto.sto_cond, P.Zg_sto.sto_s4.
  destruct (wupd_so_inv sL (cs_avail_in (ds_strm X) - cs_avail_in (ds_strm sL)) HVL ltac:(rewrite W4; lia) ltac:(lia)) as (HV1 & B1 & ST1 & WS1).
  destruct (hw_st_so_inv (st_wupd sL (cs_avail_in (ds_strm X) - cs_avail_in (ds_strm sL))) HV1 ltac:(rewrite WS1, W4; lia))
    as (HV2 & B2 & ST2 & STR2 & BS2 & WSZ2 & WS2).
  revert HV2 WS2. generalize (hw_st (st_wupd sL (cs_avail_in (ds_strm X) - cs_avail_in (ds_strm sL)))). intros s2 HV2 WS2.
  pose proof (vi_str _ HV2) as Vstr2. pose proof (vi_bs _ HV2) as Vbs2. pose proof (vi_wsz _ HV2) as Vwsz2.
  replace (wrap32 (ds_window_size s2 - ds_strstart s2)) with (ds_window_size s2 - ds_strstart s2)
    by (rewrite wrap32_mod; symmetry; apply Z.mod_small; rewrite Vwsz2; rewrite WS2, WS1, W4, WS in *; lia).
  reflexivity.
Qed.

Section THM.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TSB : tr_stored_block_cpsAg RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.
Hypothesis ADL : adler32_specA.

Theorem deflate_stored_proofA' :
  forall {wsG hsG lbG : Z} (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (d : deflate_state) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z),
  vmgrow_stable PMc -> mat_stable PMc -> a0 = wz (dl_As L) -> a1 = wz flush -> tp = wz TP_A ->
  DREPAGs haG asegs m L d wsG hsG lbG -> din asegs m L inp -> din_tie inp d -> dout asegs m L rest0 (ds_strm d) ->
  denvAG RT Σ m L wsG hsG lbG (bv_unsigned sp) lo -> lo + ZA_STO_STACK <= bv_unsigned sp -> ZA_STO_COST <= rt_credit RT Σ ->
  dlay_belowAG L wsG hsG lbG lo (bv_unsigned sp) -> dio_sepAG haG L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0))
    lo (bv_unsigned sp) ->
  (inp = [] \/ in_chunk (rt_live RT Σ) (dl_NI L) (zlength inp) \/ in_stk RT Σ (bv_unsigned sp) (dl_NI L) (zlength inp)) -> (rest0 = [] \/ in_chunk (rt_live RT Σ) (dl_NO L) (Z.of_nat (length rest0))) ->
  st_entry d -> 0 <= flush <= 5 ->
  ds_w_size d = wsG -> ds_lit_bufsize d = lbG -> ds_pending_buf_size d = 4 * lbG ->
  cs_avail_in (ds_strm d) < 2^31 -> 0 <= cs_avail_out (ds_strm d) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_stored d flush)))) <= length rest0)%nat ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_DEFLATE_STORED m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (slow_W L wsG hsG lbG rest0 lo (bv_unsigned sp)) ZA_STO_COST m
            (fun v m' => v = wz (bs_code (snd (deflate_stored d flush)))
                         /\ DREPAGs haG asegs m' L (fst (deflate_stored d flush)) wsG hsG lbG /\ dout asegs m' L rest0
                           (ds_strm (fst (deflate_stored d flush))))).
Proof.
  intros until lo. intros FDO MST -> -> -> [ZS ST] DIN TIE DOUT ENV DEPTH CRED BEL IO INO ONO SE HFL WS LBS PBS AIN RAO ROOM.
  intros T c Hc Hk.
  pose proof (denvAG_geom RT AF Σ m L _ _ _ _ lo ENV) as (G_LOS & G_SLO & G_As & G_Aw & G_Ap & G_Ah & G_Ab & G_SPH).
  pose proof ENV as ENV'. destruct ENV' as [ART0 MI0 STK0 LOW TOP AL SP0 LV FRM0 ZSH FRS LIBm].
  pose proof DEPTH as DEPTH0. unfold ZA_STO_STACK, RT_STACK in DEPTH0.
  pose proof (bv_unsigned_in_range 64 sp) as RSP.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned). clearbody sp_. subst sp.
  pose proof (stg_lay _ _ _ _ _ _ _ _ _ ST) as LAY. pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh &
    Rb & RS).
  pose proof (geoR_of_s _ _ _ _ _ _ _ _ _ ST) as [GRw0 GRh0 GRl0 GRwa0 GRha0 GRla0].
  assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof BEL as BEL'. below_openAG BEL'.

  pose proof SE as [HV Hp Hpo Hbb Hpbs Hao]. pose proof (vi_ai _ HV) as Vai. pose proof (vi_ni _ HV) as Vni. pose proof (vi_inlen _ HV) as Vinl.
  pose proof TIE as [INP TIEB]. rewrite INP, arr_len_of_list in Vinl.
  rewrite (deflate_stored_tailG d flush wsG lbG SE WS PBS
             ltac:(clear - ST; pose proof (geoR_of_s _ _ _ _ _ _ _ _ _ ST) as [? ? ? ? ? ?]; lia)
             ltac:(clear - ST; pose proof (geoR_of_s _ _ _ _ _ _ _ _ _ ST) as [? ? ? ? ? ?]; lia)) in ROOM, Hk.
  assert (RMd : Box (OL d <= length rest0)%nat).
  { constructor. eapply Nat.le_trans; [| exact ROOM]. eapply Nat.le_trans. 2: apply P.Zg_sto.ole_tail. apply P.Zg_sto_ole.ole_loop. }
  assert (RM : (OL (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm d) + 1)) d flush (mbG wsG lbG))) <= length rest0)%nat).
  { eapply Nat.le_trans; [apply P.Zg_sto.ole_tail| exact ROOM]. }
  assert (TSX : TS inp d) by (constructor; [exact SE| exact WS| exact LBS| exact INP| exact AIN| clear - RAO GRw0 GRl0; lia| clear - Vinl; unfold zlength in *; lia]).

  destruct ZS as (zp1 & zp2 & zp3 & zresv & ZS).
  pose proof (stoA_pro (ALLOC := ALLOC) RT AF Σ L d flush lo sp_ gp (wz TP_A) m G_LO G_LOS G_SPH LAY BEL LOW LV WS PBS
    ltac:(clear - Vai AIN GRw0 GRl0; lia) HFL
                ra t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc zp1 zp2 zp3 zresv
                STK0 MI0 (af_client_consts RT AF Σ m ART0) ART0 ST ZS ZSH) as W.
  to_cps RT AF W c Hc Σ MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & j168 & j192 & j200 & y1 & y5 & y6 & y7 & y8 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y19 & y21 & y24 & y28 & y29 & y30 & y31 & ->
                                             & MU1 & WM1 & MI1 & STK1 & FR1 & ST1 & ZS1 & ZSH1) & Hc1'). clear Hc1.

  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 [(lo, sp_)] lo ART0 LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP in *. lia. }
  assert (SINV : SINVS RT Σ L wsG hsG lbG flush (cs_avail_in (ds_strm d)) inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m Σ 0 d m1 j168 j192 j200 zp1 zp2 zp3 zresv).
  { split; [split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity|]; split; [lia| exact (fun _ h => h)]]]]|]. split.
    { constructor.
      - exact ART1. - exact MI1. - exact STK1. - exact LOW. - unfold USTACK_TOP in *; lia. - clear - AL; Z.div_mod_to_equations; lia. - lia. - exact LV. - exact FRM0.
      - exact ZSH1.
      - exact FRS.
      - apply (LIB_A_of_munch m m1 [(lo, sp_)]); [exact LIBm| exact MU1|]. intros x Hx. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. cbn [outside]. lia. }
    split; [intros a Ha Ho; apply MU1; unfold slow_W in Ho; cbn [outside] in Ho |- *; lia|].
    split; [exact WM1|]. split; [unfold FRMS; exact FR1|]. split; [exact ST1|]. split; [exact ZS1|].
    split; [| split; [exact RMd|]].
    { eapply dout_agree; [exact DOUT| exact (unbox _ RMd)|]. eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; lia]. }
    unfold din in *. apply (bytes_at_agree asegs m m1 _ _ DIN). rewrite zb8_length. fold (zlength inp).
    destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
    pose proof (dio_fullAG_of _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as IO'.
    destruct IO' as [NI0 _ _ SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS _ _ _ _ _ _ _]. pose proof NI0 as NI0'.
    eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; unfold zlength, io_low in *; lia]. }

  refine (stoA_loop (ALLOC := ALLOC) RT AF TSB TRFB MCPY ADL Σ PMc L flush (cs_avail_in (ds_strm d)) inp rest0 lo sp_ gp
    ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m FDO MST DEPTH G_LOS G_SPH LAY BEL IO AL INO ONO HFL TIEB
            (Z.to_nat (cs_avail_out (ds_strm d) + 1)) T Σ 0 d TSX ltac:(clear - Hao GRw0 GRl0; lia) RM _
            y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y28 y29 y30 y31 F fc m1 j168 j192 j200 zp1 zp2 zp3 zresv c1 SINV _).
  2:{ unfold stoRA. first [exact Hc1'| rewrite (unsigned_lit sp_) in Hc1' by lia; exact Hc1'| rewrite (unsigned_lit sp_) by lia; exact Hc1']. }

  intros Σ' k' Hk'.
  pose proof (loop_TI (Z.to_nat (cs_avail_out (ds_strm d) + 1)) d flush (mbG wsG lbG) SE ltac:(rewrite WS; lia) ltac:(clear - Hao GRw0 GRl0; lia)) as [_ R]. cbv zeta in R.
  revert R ROOM Hk.
  generalize (snd (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm d) + 1)) d flush (mbG wsG lbG))) as last.
  generalize (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm d) + 1)) d flush (mbG wsG lbG))) as sL.
  intros sL last (HTL & SL & BSL & INL & ANL & AIL & AOL & OLL & Hlast & BVL) ROOM Hk.
  pose proof HTL as [HVL HpL HpoL HbbL HpbsL HaoL].
  pose proof SL as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10 & W11 & W12). dsred_in W2. dsred_in W3. dsred_in W4. dsred_in W11.
  pose proof (vi_ai _ HVL) as VaiL. pose proof (vi_ni _ HVL) as VniL. pose proof (vi_hw _ HVL) as VhwL.
  assert (WSL : ds_w_size sL = wsG) by (rewrite W4; exact WS).
  assert (INPL : cs_input (ds_strm sL) = arr_of_list inp) by (rewrite INL; exact INP).
  remember (cs_avail_in (ds_strm d)) as ai0 eqn:Eai.
  assert (RAI0 : 0 <= ai0 < 2^31) by (clear - Vai AIN Eai GRw0 GRl0; lia).
  assert (RUNI : ai0 - cs_avail_in (ds_strm sL) <= cs_next_in (ds_strm sL)) by (clear - ANL Vni Eai GRw0 GRl0; lia).
  assert (RNIL : cs_next_in (ds_strm sL) <= zlength inp) by (clear - ANL Vinl AIL Eai; unfold zlength in *; lia).
  apply (glue_used (ALLOC := ALLOC) RT AF MCPY Σ PMc L flush ai0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
    s10 s11 m FDO MST DEPTH G_LOS G_SPH LAY BEL IO AL INO ONO
           T Σ' k' (1 - last) sL HVL WSL INPL RAI0 ltac:(clear - AIL GRw0 GRl0; lia) RUNI RNIL).

  destruct (wupd_so_inv sL (ai0 - cs_avail_in (ds_strm sL)) HVL ltac:(rewrite WSL; lia) ltac:(clear - AIL RUNI GRw0 GRl0; lia)) as (HV1 & B1 & SST1 & WS1).
  pose proof (P.Zg_sto.wrap_st_wupd sL (ai0 - cs_avail_in (ds_strm sL))) as WR1.
  assert (HX1 : exists X1, X1 = st_wupd sL (ai0 - cs_avail_in (ds_strm sL))) by (eexists; reflexivity). destruct HX1 as [X1 EX1].
  rewrite <- EX1 in HV1, B1, SST1, WS1, WR1 |- *.
  pose proof (vi_str _ HV1) as Vstr1. pose proof (vi_bs _ HV1) as Vbs1. pose proof (vi_hw _ HV1) as Vhw1. pose proof (vi_ai _ HV1) as Vai1. rewrite WS1, WSL in Vstr1.
  apply (glue_lastt (ALLOC := ALLOC) RT AF Σ PMc L flush ai0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 m MST DEPTH G_LOS G_SPH LAY BEL IO ONO HFL T Σ' k' (1 - last) X1
           ltac:(clear - Hlast GRw0 GRl0; lia) Vhw1 ltac:(clear - Vstr1 Vbs1 GRw0 GRl0; lia) ltac:(rewrite SST1; clear - AIL RAI0 GRw0 GRl0; lia) Vbs1).
  -
    intros Hl1. rewrite (P.Zg_sto.tail_fd flush ai0 sL last ltac:(clear - Hl1 Hlast GRw0 GRl0; lia)) in Hk. rewrite P.Zg_sto_ole.fst_pr, P.Zg_sto_ole.snd_pr in Hk. unfold P.Zg_sto.sto_s2 in Hk. rewrite <- EX1 in Hk.
    apply (stoA_epi (ALLOC := ALLOC) RT AF Σ PMc L flush ai0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
      s11 m MST DEPTH G_LOS G_SPH T Σ' k' 3 (hw_st X1) ltac:(unfold ZA_STO_COST; exact Hk')).
    intros c' Hc'. apply Hk. change (bs_code finish_done) with 3. first [exact Hc'| rewrite (unsigned_lit sp_) by lia; exact Hc'| rewrite (unsigned_lit sp_) in Hc' by lia; exact Hc'].
  -
    intros Hl0 (NF1 & NF2 & HAI & HSB).
    rewrite (P.Zg_sto.tail_bd flush ai0 sL last (hw_st X1) ltac:(rewrite EX1; reflexivity) ltac:(clear - Hl0 Hlast GRw0 GRl0; lia) NF1 NF2
               ltac:(destruct (hw_st_facts X1) as (_ & _ & E & _); rewrite E; exact HAI)
               ltac:(destruct (hw_st_facts X1) as (E1 & E2 & _); rewrite E1, E2; symmetry; exact HSB)) in Hk. rewrite P.Zg_sto_ole.fst_pr, P.Zg_sto_ole.snd_pr in Hk.
    apply (stoA_epi (ALLOC := ALLOC) RT AF Σ PMc L flush ai0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
      s11 m MST DEPTH G_LOS G_SPH T Σ' k' 1 (hw_st X1) ltac:(unfold ZA_STO_COST; exact Hk')).
    intros c' Hc'. apply Hk. change (bs_code block_done) with 1. first [exact Hc'| rewrite (unsigned_lit sp_) by lia; exact Hc'| rewrite (unsigned_lit sp_) in Hc' by lia; exact Hc'].
  -
    intros Hl0 HC.
    assert (HC' : P.Zg_sto.sto_cond flush (hw_st X1) = false).
    { unfold P.Zg_sto.sto_cond. destruct (hw_st_facts X1) as (E1 & E2 & E3 & _). rewrite E1, E2, E3.
      destruct (Z.eqb_spec flush Z_NO_FLUSH) as [F0|F0]; [reflexivity|]. destruct (Z.eqb_spec flush Z_FINISH) as [F4|F4]; [reflexivity|]. cbn [negb andb].
      destruct (Z.eqb_spec (cs_avail_in (ds_strm X1)) 0) as [A0|A0]; [| reflexivity]. destruct (Z.eqb_spec (ds_strstart X1) (ds_block_start X1)) as [B0|B0]; [| reflexivity].
      exfalso. apply HC. unfold Z_NO_FLUSH, Z_FINISH in F0, F4. split; [exact F0|]. split; [exact F4|]. split; [exact A0| symmetry; exact B0]. }
    rewrite (P.Zg_sto.tail_fill flush ai0 sL last (hw_st X1) ltac:(rewrite EX1; reflexivity) ltac:(clear - Hl0 Hlast GRw0 GRl0; lia) HC') in Hk, ROOM.

    destruct (hw_st_so_inv X1 HV1 ltac:(rewrite WS1, WSL; lia)) as (HV2 & B2 & SST2 & STR2 & BS2 & WSZ2 & WS2).
    pose proof (P.Zg_sto.wrap_hw_st X1) as WR2.
    assert (HX2 : exists X2, X2 = hw_st X1) by (eexists; reflexivity). destruct HX2 as [X2 EX2].
    rewrite <- EX2 in HV2, B2, SST2, STR2, BS2, WSZ2, WS2, WR2, Hk, ROOM |- *.
    pose proof (vi_str _ HV2) as Vstr2. pose proof (vi_bs _ HV2) as Vbs2. pose proof (vi_wsz _ HV2) as Vwsz2. pose proof (vi_ai _ HV2) as Vai2.
    assert (WS2' : ds_w_size X2 = wsG) by (rewrite WS2, WS1; exact WSL).
    assert (SST2' : ds_strm X2 = ds_strm sL) by (rewrite SST2; exact SST1).
    assert (RAI2 : 0 <= cs_avail_in (ds_strm X2) < 2^31) by (rewrite SST2'; clear - AIL RAI0 GRw0 GRl0; lia).
    unfold P.Zg_sto.sto_s4 in Hk, ROOM.
    apply (glue_fill (ALLOC := ALLOC) RT AF MCPY Σ PMc L flush ai0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
      s10 s11 m FDO MST DEPTH G_LOS G_SPH LAY BEL IO AL INO ONO T Σ' k' X2 HV2 WS2' ltac:(clear - RAI2 GRw0 GRl0; lia)).

    destruct (slide3_so_inv X2 (ds_window_size X2 - ds_strstart X2) HV2 ltac:(rewrite WS2'; lia) ltac:(rewrite Vwsz2; reflexivity)) as (HV3 & B3 & SST3 & WS3 & Eh3 & Hh3).
    pose proof (P.Zg_sto.wrap_st_slide3 X2 (ds_window_size X2 - ds_strstart X2)) as WR3.
    assert (HX3 : exists X3, X3 = fst (st_slide3 X2 (ds_window_size X2 - ds_strstart X2))) by (eexists; reflexivity). destruct HX3 as [X3 EX3].
    assert (HXh : exists hv, hv = snd (st_slide3 X2 (ds_window_size X2 - ds_strstart X2))) by (eexists; reflexivity). destruct HXh as [hv EXh].
    rewrite <- EX3 in HV3, B3, SST3, WS3, Eh3, WR3, Hk, ROOM |- *. rewrite <- EXh in Eh3, Hh3, Hk, ROOM |- *.
    pose proof (vi_ai _ HV3) as Vai3.
    assert (WS3' : ds_w_size X3 = wsG) by (rewrite WS3; exact WS2').
    assert (TIE3 : P.Z_defl_iface.din_tie inp X3) by (split; [rewrite SST3, SST2'; exact INPL| exact TIEB]).
    assert (RAI3 : cs_avail_in (ds_strm X3) < 2^31) by (rewrite SST3; clear - RAI2 GRw0 GRl0; lia).
    assert (RINL3 : cs_next_in (ds_strm X3) + cs_avail_in (ds_strm X3) <= zlength inp) by (rewrite SST3, SST2'; clear - ANL AIL Vinl; unfold zlength in *; lia).
    apply (glue_fillj (ALLOC := ALLOC) RT AF MCPY ADL Σ PMc L flush ai0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7
      s8 s9 s10 s11 m FDO MST DEPTH G_LOS G_SPH LAY BEL IO AL INO ONO T Σ' k' X3 hv
             TIE3 HV3 WS3' RAI3 RINL3 ltac:(clear - Hh3 GRw0 GRl0; lia) ltac:(clear - Eh3 Hh3 WS3' GRw0 GRl0; lia)).

    assert (Hfm : 0 <= fmin hv (cs_avail_in (ds_strm X3)) <= hv /\ fmin hv (cs_avail_in (ds_strm X3)) <= cs_avail_in (ds_strm X3)).
    { unfold fmin. destruct (Z.ltb_spec (cs_avail_in (ds_strm X3)) hv); clear - Hh3 Vai3 H GRw0 GRl0; lia. }
    destruct (fillw_so_inv X3 (fmin hv (cs_avail_in (ds_strm X3))) HV3 ltac:(rewrite WS3'; lia) ltac:(clear - Hfm GRw0 GRl0; lia) ltac:(clear - Hfm Eh3 WS3 GRw0 GRl0; lia)) as (HV4 & B4 & WS4).
    pose proof (P.Zg_sto.ai_hw_fillw X3 (fmin hv (cs_avail_in (ds_strm X3))) ltac:(clear - Hfm GRw0 GRl0; lia)) as AI45.
    assert (HX4 : exists X4, X4 = st_fillw X3 (fmin hv (cs_avail_in (ds_strm X3)))) by (eexists; reflexivity). destruct HX4 as [X4 EX4].
    rewrite <- EX4 in HV4, B4, WS4, AI45, Hk, ROOM |- *.
    pose proof (vi_hw _ HV4) as Vhw4. pose proof (vi_str _ HV4) as Vstr4. pose proof (vi_bs _ HV4) as Vbs4. rewrite WS4, WS3' in Vstr4.
    apply (glue_hw2 (ALLOC := ALLOC) RT AF Σ PMc L flush ai0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
      s11 m MST DEPTH G_LOS G_SPH LAY BEL IO ONO T Σ' k' X4 Vhw4 ltac:(clear - Vstr4 Vbs4 GRw0 GRl0; lia)).
    destruct (hw_st_so_inv X4 HV4 ltac:(rewrite WS4, WS3'; lia)) as (HV5 & B5 & SST5 & _).
    assert (HX5 : exists X5, X5 = hw_st X4) by (eexists; reflexivity). destruct HX5 as [X5 EX5].
    rewrite <- EX5 in HV5, B5, SST5, AI45, Hk, ROOM |- *.
    destruct B1 as (P1 & PO1 & BV1 & BB1 & LB1 & PBS1 & _ & AO1 & _).
    destruct B2 as (P2 & PO2 & BV2 & BB2 & LB2 & PBS2 & _ & AO2 & _).
    destruct B3 as (P3 & PO3 & BV3 & BB3 & LB3 & PBS3 & _ & AO3 & _).
    destruct B4 as (P4 & PO4 & BV4 & BB4 & LB4 & PBS4 & _ & AO4 & _).
    destruct B5 as (P5 & PO5 & BV5 & BB5 & LB5 & PB5 & WZ5 & AO5 & _).
    assert (LBS5 : ds_lit_bufsize X5 = lbG) by (rewrite LB5, LB4, LB3, LB2, LB1, W2; exact LBS).
    assert (PBS5 : ds_pending_buf_size X5 = 4 * lbG) by (rewrite PB5, PBS4, PBS3, PBS2, PBS1, W3; exact PBS).
    assert (WS5 : ds_w_size X5 = wsG) by (rewrite WZ5, WS4; exact WS3').
    assert (AO5' : cs_avail_out (ds_strm X5) = cs_avail_out (ds_strm sL)) by (rewrite AO5, AO4, AO3, AO2, AO1; reflexivity).
    assert (RAO5 : 0 <= cs_avail_out (ds_strm X5) < 2^31) by (rewrite AO5'; clear - AOL RAO HaoL GRw0 GRl0; lia).
    assert (RAI5 : cs_avail_in (ds_strm X5) < 2^31) by (clear - RAI3 AI45 GRw0 GRl0; lia).
    assert (FOK5 : so_final_ok X5 flush).
    { apply final_ok_intro; [exact HV5| rewrite LBS5; lia| | | | |].
      - rewrite P5, P4, P3, P2, P1. exact HpL.
      - rewrite PO5, PO4, PO3, PO2, PO1. exact HpoL.
      - rewrite BB5, BB4, BB3, BB2, BB1. exact HbbL.
      - rewrite PBS5, LBS5. lia.
      - clear - RAO5 GRw0 GRl0; lia. }
    pose proof HV5 as HV5'. pose proof (vi_bv _ HV5) as Vbv5. pose proof (vi_bs _ HV5) as Vbs5. pose proof (vi_str _ HV5) as Vstr5. rewrite WS5 in Vstr5.
    apply (glue_finA RT AF Σ PMc L flush ai0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m MST DEPTH G_LOS G_SPH LAY BEL ONO HFL T Σ' k' X5 HV5 WS5 PBS5 RAI5).
    +
      intros FC. rewrite st_final_eq, FC in Hk. rewrite P.Zg_sto_ole.fst_pr, P.Zg_sto_ole.snd_pr in Hk.
      apply (stoA_epi (ALLOC := ALLOC) RT AF Σ PMc L flush ai0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
        s11 m MST DEPTH G_LOS G_SPH T Σ' k' 0 X5 ltac:(unfold ZA_STO_COST; exact Hk')).
      intros c' Hc'. apply Hk. change (bs_code need_more) with 0. first [exact Hc'| rewrite (unsigned_lit sp_) by lia; exact Hc'| rewrite (unsigned_lit sp_) in Hc' by lia; exact Hc'].
    +
      intros FC. rewrite st_final_eq, FC in Hk, ROOM. rewrite P.Zg_sto_ole.fst_pr, P.Zg_sto_ole.snd_pr in Hk. rewrite P.Zg_sto_ole.fst_pr in ROOM.
      destruct (FOK5 FC) as (BI0 & RP1 & FPOK). rewrite LBS5 in BI0, RP1, FPOK. try rewrite (Z.mul_comm lbG 4) in BI0. try rewrite (Z.mul_comm lbG 4) in RP1. try rewrite (Z.mul_comm lbG 4) in FPOK.
      destruct FPOK as [BI2 FPK]. cbv zeta in FPK. destruct FPK as (RP3 & RP3' & RPB3 & RPO3 & RPOL3 & RTO3).
      pose proof (fin_last_range X5 flush) as RL5.
      assert (ELEFT : wrap32 (ds_strstart X5 - ds_block_start X5) = ds_strstart X5 - ds_block_start X5) by (rewrite wrap32_mod; apply Z.mod_small; clear - Vbs5 Vstr5 GRw0 GRl0; lia).
      destruct (t_have_eq X5 Vbv5 ltac:(rewrite PBS5; lia)) as (_ & RTH & _).
      assert (RLEN : 0 <= fin_len X5 <= ds_strstart X5 - ds_block_start X5 /\ fin_len X5 <= t_have X5).
      { unfold fin_len, MIN. rewrite ELEFT. destruct (Z.ltb_spec (t_have X5) (ds_strstart X5 - ds_block_start X5)); clear - RTH Vbs5 H GRw0 GRl0; lia. }
      pose proof (sb_keep X5 (Some (ds_block_start X5)) (fin_len X5) (fin_last X5 flush)) as KK. cbv zeta in KK. destruct KK as (K1s & _ & _ & _ & _ & K1bs & _).
      apply (cut_tsb2 (ALLOC := ALLOC) RT AF TSB Σ PMc L flush ai0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
        s10 s11 m FDO MST DEPTH G_LOS G_SPH LAY BEL IO AL INO ONO T Σ' k' X5 _ _ _ BI0 RP1
               ltac:(clear - Vbs5 GRw0 GRl0; lia) ltac:(clear - RLEN Vstr5 Vbs5 GRw0 GRl0; lia) ltac:(clear - RLEN RTH GRw0 GRl0; lia) RL5).
      intros Σ1.
      apply (glue_finB (ALLOC := ALLOC) RT AF TRFB MCPY Σ PMc L flush ai0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7
        s8 s9 s10 s11 m FDO MST DEPTH G_LOS G_SPH LAY BEL IO AL INO ONO T Σ1 (k' + 0) _ (fin_len X5) (fin_last X5 flush)
               ltac:(clear - RLEN RTH GRw0 GRl0; lia) ltac:(rewrite K1bs; clear - RLEN Vstr5 Vbs5 GRw0 GRl0; lia) RL5 BI2 RPB3 (conj RP3 RP3') (conj RPO3 RPOL3) ltac:(rewrite K1s; exact RAO5)).
      { cbv zeta. lazymatch goal with |- (length (cs_out_rev (ds_strm ?X4)) <= _)%nat => replace X4 with (st_femit X5 flush) by (unfold st_femit; rewrite flush_pending_eq; reflexivity) end.
        exact ROOM. }
      cbv zeta. lazymatch goal with |- SKSret _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?X4 =>
        replace X4 with (st_femit X5 flush) by (unfold st_femit; rewrite flush_pending_eq; reflexivity) end.
      apply (stoA_epi (ALLOC := ALLOC) RT AF Σ PMc L flush ai0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
        s11 m MST DEPTH G_LOS G_SPH T Σ1 (k' + 0) (fin_last X5 flush * 2) (st_femit X5 flush)
               ltac:(unfold ZA_STO_COST; clear - Hk' GRw0 GRl0; lia)).
      intros c' Hc'. apply Hk.
      assert (ECODE : bs_code (if negb (fin_last X5 flush =? 0) then finish_started else need_more) = fin_last X5 flush * 2).
      { destruct (Z.eq_dec (fin_last X5 flush) 0) as [E|E]; [rewrite E; reflexivity|]. replace (fin_last X5 flush) with 1 by (clear - RL5 E GRw0 GRl0; lia). reflexivity. }
      rewrite ECODE. first [exact Hc'| rewrite (unsigned_lit sp_) by lia; exact Hc'| rewrite (unsigned_lit sp_) in Hc' by lia; exact Hc'].
Qed.

Theorem deflate_stored_proofA : deflate_stored_cpsA RT.
Proof.
  unfold deflate_stored_cpsA.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L wsG hsG lbG.
  exact (@deflate_stored_proofA' wsG hsG lbG Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           t3 t4 t5 t6 F fc m L).
Qed.
End THM.
