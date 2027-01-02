(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d            a14 deflate pending flush part 2 1.4: frame 336, the 1.4 roles (len in s1, SHB s2, As+32 / gsh in s3 / s4, As+76 in s5), the 3-instruction last_flush = -1 arm; source md5                                  *)
(* W5AR geo mover (mmap-port           ): W5A/A/Zg_defl_pend2A.v md5                                  *)
(* w5a-carry (            ): A/Zg_defl_pend2A.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta f0cbff16dcea2a764c8f19902f19e952 *)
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
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | solve_load_shlit ].
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Ltac closed_br := let K := fresh "K" in if_cases K; try (exfalso; revert K; vm_compute; intros K; discriminate K); clear K.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflFast1
  ubsan_halts.Z.RefDeflFastM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_flushpend
  ubsan_halts.W5U.U.Z_slow_model Core.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_rlkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_flushpendA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_flushpendA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section PEND2G.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.

Lemma defl_pend2G : forall Σ c (Q : machine_state -> Prop) (d d1 : deflate_state) (flen : Z) (sl : list Z) F (fc : fcsr0)
    (y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y23 y28 y29 y30 y31 : word) (j0 j120 j128 j136 j144 j152 j192 j200 j208 : list byte)
    (m2 : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (h1 h2 h3 h4 h5 : list byte),
  d1 = tr_flush_bits (set_last_flush d flush) -> flen = fp_len d1 -> 0 < flen -> sl = arr_slice (ds_pending_buf d1) (ds_pending_out d1) flen ->
  fp_ok (set_last_flush d flush) -> ds_lit_bufsize d = lbG -> 0 <= cs_avail_out (ds_strm d) < 2^31 ->
  mem_inv asegs m2 -> denvAG RT Σ m2 L wsG hsG lbG (bv_unsigned (r_sp r) + -336) lo ->
  rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (deflA_W L wsG hsG lbG rest0 lo r) me m2 -> wmono asegs me m2 -> za_same RT Σ0 Σ c ->
  rw_cells asegs m2 (bv_unsigned (r_sp r) + -336) (spP L flush j0 j120 j128 j136 j144 j152 j192 j200 j208 ++ deflA_saved r) ->
  rw_cells asegs m2 (dl_S L) (zs_call_cells haG L (ds_strm d) zp1 zp2 zp3 zresv) ->
  rw_cells asegs m2 (dl_As L) (dsA_cells L d1 h1 h2 h3 h4 h5) -> DSTAGs haG asegs m2 L d1 wsG hsG lbG ->
  dout asegs m2 L rest0 (cs_emit (ds_strm d) sl) -> Box (length (cs_out_rev (ds_strm (flush_pending (set_last_flush d flush)))) <= length rest0)%nat ->
  (cs_avail_out (ds_strm (flush_pending (set_last_flush d flush))) = 0 ->
   DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c Q (wz 0) (set_last_flush (flush_pending (set_last_flush d flush)) (-1))) ->
  (cs_avail_out (ds_strm (flush_pending (set_last_flush d flush))) <> 0 -> DKB RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q (flush_pending (set_last_flush d flush))) ->
  evt asegs Q (MS (mkR (wz (symaddr (Symbols.Asan.s_deflate + 0x314)%Z)) (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 (wz flen) y10 y11 y12 y13 y14 y15 y16 y17
                   (wz SHB) (wz (dl_As L + 32)) (wz (gsh (dl_As L + 32))) (wz (dl_As L + 76)) (wz (gsh (dl_As L + 40))) y23 (wz (dl_S L + 24)) (wz (dl_As L + 40))
                   (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31) F (wz (symaddr (Symbols.Asan.s_deflate + 0x314)%Z)) fc None m2 (seg_rom asegs)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until h5. intros Ed1 Eflen FP Esl FPOK LBS RAO MI ENV PR WM0 ZSM FR ZS GA ST2 OUT ROOMF KLF KB1.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof CTX as [_ SP16 _ _ _ _ _ DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP]. unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK in HFL.
  pose proof ENV as ENV0. destruct ENV as [HA MI2 STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *. cbn [di_top haG] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zS _ _ _ _ _ LAY) as SEPzS. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzS, SEPzs.
  pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as SEPoS. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos. unfold apart in SEPoS, SEPos.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m2) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl asegs m2) as WM.
  pose proof (denvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c m2 ENV0 ZSM) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (munch_refl [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] m2) as MUf.

  remember (set_last_flush d flush) as s1 eqn:Es1.
  assert (ESS : ds_strm s1 = ds_strm d) by (rewrite Es1; reflexivity).
  destruct FPOK as [BI FPK]. rewrite Es1 in BI, FPK. change (ds_lit_bufsize (set_last_flush d flush)) with (ds_lit_bufsize d) in BI, FPK. rewrite LBS in BI, FPK.
  try rewrite (Z.mul_comm lbG 4) in BI. try rewrite (Z.mul_comm lbG 4) in FPK. rewrite <- Es1 in BI, FPK. cbv zeta in FPK. rewrite <- Ed1 in FPK. rewrite <- Eflen in FPK.
  destruct FPK as (RP1 & RPB & RPO0 & RPO1 & RTO).
  pose proof (ubsan_halts.W5U.U.Z_slow_model.tr_flush_bits_strm' s1) as ES1. rewrite <- Ed1, ESS in ES1.
  pose proof (flush_pending_eq s1) as EF. cbv zeta in EF. rewrite <- Ed1, <- Eflen in EF.
  replace (flen =? 0) with false in EF by (symmetry; apply Z.eqb_neq; lia).
  assert (FL : 0 <= flen /\ flen <= cs_avail_out (ds_strm d) /\ flen <= ds_pending d1).
  { rewrite Eflen. unfold fp_len. rewrite ES1, wrap32_id by lia. destruct (Z.ltb_spec (cs_avail_out (ds_strm d)) (ds_pending d1)); lia. }
  rewrite EF in ROOMF, KLF, KB1.
  assert (LSL : length sl = Z.to_nat flen) by (rewrite Esl; apply P.Z_dkit.arr_slice_length').
  unfold dout in OUT.
  assert (OL : length (outv rest0 (cs_emit (ds_strm d) sl)) = length rest0).
  { apply outv_length. pose proof (unbox _ ROOMF) as RM. unfold fp_tail in RM. cbv zeta in RM.
    destruct (ds_pending d1 - flen =? 0); dsred in RM; rewrite ES1 in RM; rewrite <- Esl in RM; exact RM. }
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haG] in ZS. unfold ZG_ZALLOC,
    ZG_ZFREE in ZS. unfold dsA_cells in GA.
  unfold spP, deflA_saved in FR. cbn [app] in FR.
  zhide.
  zstep. zs. zs. zstep. zs. zstep. zstep. zs.
  ck3. slT. zs. zstep. zs.
  zstep. zstep. zstep. slT. zs. zs. zs.
  zstep. slT. zs. zs. zs.

  assert (C_69C : forall (X' : deflate_state) (a10 a12 a14 : word) (m3 : mem),
    X' = fp_tail d1 flen -> a10 = wz (cs_avail_out (ds_strm X')) -> 0 <= cs_avail_out (ds_strm X') < 2^31 ->
    DI Σ c X' (spP L flush j0 j120 j128 j136 j144 j152 j192 j200 j208) m3 ->
    evt asegs Q (MS (mkR (wz (symaddr (Symbols.Asan.s_deflate + 0x314)%Z)) (wz (sp + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 (wz flen) a10 (wz flush) a12 (wz (dl_S L)) a14 y15 y16 y17
                     (wz SHB) (wz (dl_As L + 32)) (wz (gsh (dl_As L + 32))) (wz (dl_As L + 76)) (wz (gsh (dl_As L + 40))) y23 (wz (dl_S L + 24)) (wz (dl_As L + 40))
                     (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31) F (wz (symaddr (Symbols.Asan.s_deflate + 0x3d0)%Z)) fc None m3 (seg_rom asegs))).
  { intros X' a10 a12 a14 m3 EX' -> RAO' DI3.
    pose proof DI3 as (DR3 & DOUT3 & ROOM3 & FR3 & ENV3 & PR3 & WM3 & _). destruct ENV3 as [HA3 MI3 STK3 _ _ _ _ _ _ ZSH3 _ LB3].
    unfold spP, deflA_saved in FR3. cbn [app] in FR3. fold sp in FR3. fold sp in STK3.
    zstep. rewrite ?swrap32_small by lia. zstep. if_cases KA'; zify_cond KA'; rewrite ?unsigned_lit in KA' by lia.
    - rewrite EX' in *. unfold DKB in KB1. eapply (KB1 ltac:(lia)). unfold spP, deflA_saved. cbn [app]. exact DI3.
    -
      pose proof DR3 as [ZS3 ST3]. pose proof (stg_A _ _ _ _ _ _ _ _ _ ST3) as GA3. open_A GA3.
      destruct ZS3 as (q1 & q2 & q3 & q4 & ZS3). unfold zs_call_cells, zs_priv_cells in ZS3. cbn [app msg_ptr di_zcalloc
        di_zcfree haG] in ZS3.
      pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m3) as MU3. unfold deflA_W, slow_W in MU3. fold sp in MU3. pose proof (wmono_refl asegs m3) as WM3'.
      pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X' _ m3 DI3) as AM3. unfold deflA_W, slow_W in AM3. fold sp in AM3.
      pose proof (munch_refl [(dl_As L, dl_As L + 212)] m3) as MUg.
      zstep. zstep. sl. zstep.
      zstep. zstep. zs. name_mem m4.
      rewrite EX' in *. unfold DKE in KLF. eapply (KLF ltac:(lia)) with (spc := spP L flush j0 j120 j128 j136 j144 j152 j192 j200 j208); [| reflexivity].
      apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c (fp_tail d1 flen) _ m3 m4 _ _ DI3 MU3 WM3'); [assumption| exact STK3| assumption| | | |].
      + split; [exists q1, q2, q3, q4; unfold zs_call_cells, zs_priv_cells; cbn [app msg_ptr di_zcalloc di_zcfree haG];
        dsred; exact ZS3|].
        clear GA. open_DSTAGs ST3. clear GA. tr_groupsAGs MUg.
        constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; close_cells GA3| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0| assumption| assumption].
      + dsred. apply (dout_agree asegs m3 m4 L rest0 _ DOUT3 (unbox _ ROOM3)). apply (agree_iv_of_munch _ m3 m4 _ _ MUg); [lia| lia| cbn [disjoint_from]; slia].
      + dsred. exact ROOM3.
      + unfold spP, deflA_saved. cbn [app]. exact FR3. }

  assert (FIN : forall m3 (b : bool), (ds_pending d1 - flen =? 0) = b ->
    munch (deflA_W L wsG hsG lbG rest0 lo r) m2 m3 -> munch [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] m2 m3 -> wmono asegs m2 m3 -> wmono asegs me m3 -> mem_inv asegs m3 ->
    stk asegs m3 lo (sp + -336) -> zsh asegs m3 (dl_S L) 14 ->
    rw_cells asegs m3 (sp + -336) (spP L flush j0 j120 j128 j136 j144 j152 j192 j200 j208 ++ deflA_saved r) ->
    rw_cells asegs m3 (dl_S L) (zs_call_cells haG L (ds_strm (fp_tail d1 flen)) zp1 zp2 zp3 zresv) ->
    rw_cells asegs m3 (dl_As L) (dsA_cells L (fp_tail d1 flen) h1 h2 h3 h4 h5) ->
    u8arr asegs m3 (dl_NO L) (outv rest0 (cs_emit (ds_strm d) sl)) ->
    DI Σ c (fp_tail d1 flen) (spP L flush j0 j120 j128 j136 j144 j152 j192 j200 j208) m3).
  { intros m3 b Eb MU' MUf' WM' WME MI' STK' ZSH' FR' ZS' GA' OUT'.
    split; [split; [exists zp1, zp2, zp3, zresv; exact ZS'| exact (fp_tail_DST m2 m3 L d1 flen h1 h2 h3 h4 h5 ST2 MUf' GA')]|].
    split; [unfold dout, fp_tail; cbv zeta; rewrite Eb; destruct b; dsred; rewrite ES1; dsred; rewrite <- Esl; exact OUT'|].
    split; [exact ROOMF|]. split; [exact FR'|].
    split; [exact (denvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c m2 m3 ENV0 ZSM MU' WM' MI' STK' ZSH')|].
    split; [intros a Ha Ho; rewrite (MU' a Ho); exact (PR a Ha Ho)|]. split; [exact WME| exact ZSM]. }
  zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  -
    assert (Eb : (ds_pending d1 - flen =? 0) = false) by (apply Z.eqb_neq; lia).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply (C_69C (fp_tail d1 flen) _ _ _ mm eq_refl); [unfold fp_tail; cbv zeta; rewrite Eb; dsred; rewrite ES1; reflexivity
        | unfold fp_tail; cbv zeta; rewrite Eb; dsred; rewrite ES1; lia|] end.
    eapply (FIN _ false Eb MU MUf WM WM0); [assumption| exact STK| assumption| unfold spP, deflA_saved; cbn [app]; exact FR| | | exact OUT].
    + unfold zs_call_cells, zs_priv_cells, fp_tail. cbn [app msg_ptr di_zcalloc di_zcfree haG]. unfold ZG_ZALLOC,
      ZG_ZFREE. cbv zeta. rewrite Eb. unfold cs_emit. dsred. rewrite ES1. dsred.
      rewrite ?rev_append_rev, ?length_app, ?length_rev, <- ?Esl, ?LSL. close_cells ZS.
    + unfold fp_tail. cbv zeta. rewrite Eb. unfold dsA_cells. dsred. close_cells GA.
  -
    assert (Eb : (ds_pending d1 - flen =? 0) = true) by (apply Z.eqb_eq; lia).
    zstep. ck3. slT. zstep. slT. zs. zs.
    zstep. zstep. slT. zs.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply (C_69C (fp_tail d1 flen) _ _ _ mm eq_refl); [unfold fp_tail; cbv zeta; rewrite Eb; dsred; rewrite ES1; reflexivity
        | unfold fp_tail; cbv zeta; rewrite Eb; dsred; rewrite ES1; lia|] end.
    eapply (FIN _ true Eb MU MUf WM WM0); [assumption| exact STK| assumption| unfold spP, deflA_saved; cbn [app]; exact FR| | | exact OUT].
    + unfold zs_call_cells, zs_priv_cells, fp_tail. cbn [app msg_ptr di_zcalloc di_zcfree haG]. unfold ZG_ZALLOC,
      ZG_ZFREE. cbv zeta. rewrite Eb. unfold cs_emit. dsred. rewrite ES1. dsred.
      rewrite ?rev_append_rev, ?length_app, ?length_rev, <- ?Esl, ?LSL. close_cells ZS.
    + unfold fp_tail. cbv zeta. rewrite Eb. unfold dsA_cells. dsred. close_cells GA.
Qed.
End PEND2G.
