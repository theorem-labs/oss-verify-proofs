(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/GzWA/WA_GzTrl2.v md5                                  *)
(* w5a-carry (            ): GzWA/WA_GzTrl2.v, source md5                                  *)
(** * GzWA.WA_GzTrl2: deflate()'s trailer at wrap 2 (the gzip trailer) on gzio_fuzzer's ASan image, part 2 (gzio P2a)

    [defl_fin1GZ2]: from total_in's bytes (       , [WA_GzTrl.DKTZ2]) through its four bytes, least significant
    first (the last one in the trailers' shared code at        ), to the call of flush_pending ([DKFP2G]).
    [defl_fin1GZ]: the whole arm, WA_GzTrl's [defl_fin1GZ1] then this, at [put_gztrl].  [defl_fin2GZ]: from that
    call's return at wrap 2: wrap = -wrap, then Z_STREAM_END when nothing is pending, else Z_OK.  [defl_fin1G3] /
    [defl_fin2G3] join them to tier 1's wrap <> 2 arms (A.Zg_defl_finA's [defl_fin1G] / [defl_fin2G]). *)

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
  Core.P.Z_drep Core.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Core.P.Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflFast1
  ubsan_halts.Z.RefDeflFastM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_armsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_finA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.WA_GzTrl.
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
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | solve_load_shlit ].
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac closed_br := let K := fresh "K" in if_cases K; try (exfalso; revert K; vm_compute; intros K; discriminate K); clear K.
Local Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => is_var mm; rename mm into id end.
Local Ltac pbs ARR A idx v RNG := lazymatch type of ARR with u8arr _ _ _ (av8 ?a ?n) => pb_store ARR a n A idx v RNG end.

Section FINGZ2.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.

Lemma defl_fin1GZ2 : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  0 <= ds_pending X -> ds_pending X + 4 <= 4 * lbG -> 0 <= cs_total_in (ds_strm X) < 2^64 ->
  DKFP2G RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q (gzt8_st X) ->
  DKTZ2 RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X RP0 RP4 RTI KFP. unfold DKTZ2. intros F fc. intros until j152. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *. cbn [di_top haG] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  assert (EUB : bv_unsigned (wz (dl_Ab L)) = dl_Ab L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ)) by (apply LVf; left; reflexivity).
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haG] in ZS. unfold ZG_ZALLOC, ZG_ZFREE in ZS.
  pose proof (unbox _ ROOM) as RM0. unfold dout in DOUT. pose proof (outv_length rest0 (ds_strm X) RM0) as OL.
  unfold spF, deflA_saved in FR. cbn [app] in FR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. pose proof (lag_zb _ _ _ _ _ LAY) as SEPzb.
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPsb. pose proof (lag_Sb _ _ _ _ _ LAY) as SEPSb. unfold apart, sh_apart in SEPSs, SEPzs, SEPzb, SEPsb, SEPSb.
  pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos. pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEPob. unfold apart in SEPos, SEPob.
  pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 4 * lbG)] m) as MUf.
  pose proof ST as ST0. open_DSTAGs ST. open_A GA. open_pendGs Gpend. pose proof (lnag_pend _ LENS) as Lpend.
  remember (cs_total_in (ds_strm X)) as t eqn:Et.
  assert (Rt1 : 0 <= Z.shiftr t 8 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (Rt2 : 0 <= Z.shiftr t 16 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (Rt3 : 0 <= Z.shiftr t 24 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  unfold ZA_GZT_TI.
  zhide.
  (* total_in, least significant byte first; the last byte in the trailers' shared code (       ) *)
  zstep. zstep. ck3. slT.
  zstep. zstep. zstep. zstep. zstep. zs. ck3. zstep. sl.
  pbs Gpend (dl_Ab L) (ds_pending X) (wrap8 (Z.land t 255)) ltac:(rewrite unsigned_lit by lia; apply byte_lo).
  zstep. zstep. zstep. zstep. zstep. zs. ck3. zstep. sl. zstep.
  pbs Gpend (dl_Ab L) (ds_pending X + 1) (wrap8 (Z.land (Z.shiftr t 8) 255)) ltac:(rewrite unsigned_lit by lia; apply byte_lo).
  zstep. zstep. zstep. zstep. zstep. zs. ck3. zstep. sl. zstep.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1) (wrap8 (Z.land (Z.shiftr t 16) 255)) ltac:(rewrite unsigned_lit by lia; apply byte_lo).
  zstep. zstep. zstep.
  ck3. slT. zstep. zstep. slT.
  zstep. zstep. zstep. zstep. zstep. zs. ck3. sl.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr t 24) 255)) ltac:(rewrite unsigned_lit by lia; apply byte_lo).
  zstep. zstep. name_mem mB.
  (* the state is gzt8_st X: the trailers' call of flush_pending *)
  unfold DKFP2G in KFP. eapply KFP.
  apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m mB _ _ DI0 MU WM); [assumption| exact STK| assumption| | | |].
  + split.
    * exists zp1, zp2, zp3, zresv. unfold gzt8_st, zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_zcalloc di_zcfree
      haG].
      unfold ZG_ZALLOC, ZG_ZFREE. dsred. rewrite <- Et. exact ZS.
    * clear ST0. tr_groupsAGs MUf. unfold gzt8_st, gzt8_pb. cbv zeta. rewrite <- Et.
      constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt
                   | exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| unfold dpendGs; dsred; exact Gpend| close_lens_set LENS | exact LAY0| assumption| assumption].
  + unfold gzt8_st, dout. dsred. exact DOUT.
  + unfold gzt8_st. dsred. exact ROOM.
  + unfold spF, deflA_saved. cbn [app]. exact FR.
Qed.

(** the whole gzip trailer arm, from the finish test to the call of flush_pending at [put_gztrl] *)
Lemma defl_fin1GZ : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  ds_wrap X = 2 ->
  (flush = 4 -> 0 <= ds_pending X /\ ds_pending X + 8 <= 4 * lbG /\ 0 <= cs_adler (ds_strm X) < 2^64
                /\ 0 <= cs_total_in (ds_strm X) < 2^64) ->
  (flush <> 4 -> DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c Q (wz 0) X) ->
  (flush = 4 -> DKFP2G RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q (put_gztrl X)) ->
  DKF RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X W2 TRL KOK KFP.
  apply (defl_fin1GZ1 RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q X W2); [| exact KOK|].
  - intros F4. destruct (TRL F4) as (? & ? & ? & _). lia.
  - intros F4. destruct (TRL F4) as (RP0 & RP8 & RAD & RTI).
    apply (defl_fin1GZ2 Σ c Q (gzt4_st X)); [unfold gzt4_st; dsred; lia ..| rewrite gzt8_gzt4; exact (KFP F4)].
Qed.

(** flush_pending's return at wrap 2: A.Zg_defl_finA's [defl_fin2G] (wrap 1), the same code *)
Lemma defl_fin2GZ : forall Σ c (Q : machine_state -> Prop) (s2 : deflate_state),
  ds_wrap s2 = 2 -> 0 <= ds_pending s2 < 2^64 ->
  (ds_pending s2 = 0 -> DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c Q (wz 1) (set_wrap s2 (- ds_wrap s2))) ->
  (ds_pending s2 <> 0 -> DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c Q (wz 0) (set_wrap s2 (- ds_wrap s2))) ->
  DKFR2G RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q s2.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q s2 EW RPF KT1 KT0. unfold DKFR2G. intros F fc. intros until j152. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *. cbn [di_top haG] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzs.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c s2 _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUg.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haG] in ZS. unfold ZG_ZALLOC, ZG_ZFREE in ZS.
  pose proof (stg_A _ _ _ _ _ _ _ _ _ ST) as GA. open_A GA.
  pose proof (unbox _ ROOM) as RM0.
  assert (RW2 : - 2^31 <= ds_wrap s2 < 2^31) by lia.
  unfold spF, deflA_saved in FR. cbn [app] in FR.
  zhide.
  zstep. sl. zs. rewrite EW. zstep. closed_br. zstep. sl. zs. zs. name_mem mE.
  zstep. zstep. slT. zstep. zstep.
  assert (DIE : DI Σ c (set_wrap s2 (- ds_wrap s2)) (spF L flush j0 j128 j136 j152) mE).
  { apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c s2 _ m mE _ _ DI0 MU WM); [assumption| exact STK| assumption| | | dsred; exact ROOM| unfold spF, deflA_saved; cbn [app]; exact FR].
    - split; [exists zp1, zp2, zp3, zresv; dsred; exact ZS|].
      clear GA0 || idtac. open_DSTAGs ST. clear GA0. tr_groupsAGs MUg. rewrite EW.
      constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0| assumption| assumption].
    - dsred. apply (dout_agree asegs m mE L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m mE _ _ MUg); [lia| lia| cbn [disjoint_from]; slia]. }
  destruct (Z.eq_dec (ds_pending s2) 0) as [P0|PN].
  - rewrite P0. zstep. zstep. unfold DKE in KT1. eapply (KT1 P0) with (spc := spF L flush j0 j128 j136 j152); [exact DIE| reflexivity].
  - zstep. replace (ds_pending s2 <? 1) with false by (symmetry; apply Z.ltb_ge; lia). change (Z.b2z false) with 0.
    zstep. unfold DKE in KT0. eapply (KT0 PN) with (spc := spF L flush j0 j128 j136 j152); [exact DIE| reflexivity].
Qed.

(** the finish test at any wrap -2..2: tier 1's arm, or the gzip trailer at wrap 2 *)
Lemma defl_fin1G3 : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  - 2 <= ds_wrap X <= 2 ->
  (flush = 4 -> 0 < ds_wrap X -> ds_wrap X <> 2 -> 0 <= ds_pending X /\ ds_pending X + 4 <= 4 * lbG /\ 0 <= cs_adler (ds_strm X) < 2^64) ->
  (flush = 4 -> ds_wrap X = 2 -> 0 <= ds_pending X /\ ds_pending X + 8 <= 4 * lbG /\ 0 <= cs_adler (ds_strm X) < 2^64
                                 /\ 0 <= cs_total_in (ds_strm X) < 2^64) ->
  (flush <> 4 -> DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c Q (wz 0) X) ->
  (flush = 4 -> ds_wrap X <= 0 -> DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c Q (wz 1) X) ->
  (flush = 4 -> 0 < ds_wrap X -> ds_wrap X <> 2 -> DKFP2G RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q (put_adler X)) ->
  (flush = 4 -> ds_wrap X = 2 -> DKFP2G RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q (put_gztrl X)) ->
  DKF RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X RW TRL TRLZ KOK KEND KFP KFPZ.
  destruct (Z.eq_dec (ds_wrap X) 2) as [W2|W2].
  - apply defl_fin1GZ; [exact W2| intros F4; exact (TRLZ F4 W2)| exact KOK| intros F4; exact (KFPZ F4 W2)].
  - apply (defl_fin1G RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q X RW W2); [| exact KOK| exact KEND|].
    + intros F4 WP. exact (TRL F4 WP W2).
    + intros F4 WP. exact (KFP F4 WP W2).
Qed.

(** flush_pending's return at wrap 1 or 2 *)
Lemma defl_fin2G3 : forall Σ c (Q : machine_state -> Prop) (s2 : deflate_state),
  (ds_wrap s2 = 1 \/ ds_wrap s2 = 2) -> 0 <= ds_pending s2 < 2^64 ->
  (ds_pending s2 = 0 -> DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c Q (wz 1) (set_wrap s2 (- ds_wrap s2))) ->
  (ds_pending s2 <> 0 -> DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c Q (wz 0) (set_wrap s2 (- ds_wrap s2))) ->
  DKFR2G RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q s2.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q s2 [EW|EW] RPF KT1 KT0.
  - exact (defl_fin2G RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q s2 EW RPF KT1 KT0).
  - exact (defl_fin2GZ Σ c Q s2 EW RPF KT1 KT0).
Qed.

End FINGZ2.
