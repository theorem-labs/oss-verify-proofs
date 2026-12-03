(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dinit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 141 of its 160 lines of code are new or changed and 1718 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/Zg_defl_pend2A.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_defl_iface Z_defl_kitA Zg_defl_kitA.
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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflFast1 RefDeflFastM.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_flushpend Z_slow_model Z_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import D_rlkit Z_flushpendA Z_flushpendA2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section PEND2G.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L rest0 lo r me.

Lemma defl_pend2G : forall Σ c (Q : machine_state -> Prop) (d d1 : deflate_state) (flen : Z) (sl : list Z) F (fc : fcsr0)
    (y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (j0 j120 j128 j192 j200 j208 : list byte)
    (m2 : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (h1 h2 h3 h4 h5 : list byte),
  d1 = tr_flush_bits (set_last_flush d flush) -> flen = fp_len d1 -> 0 < flen -> sl = arr_slice (ds_pending_buf d1) (ds_pending_out d1) flen ->
  fp_ok (set_last_flush d flush) -> ds_lit_bufsize d = 16384 -> 0 <= cs_avail_out (ds_strm d) < 2^31 ->
  mem_inv asegs m2 -> denvA RT Σ m2 L (bv_unsigned (r_sp r) + -336) lo ->
  rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (deflA_W L rest0 lo r) me m2 -> wmono asegs me m2 -> za_same RT Σ0 Σ c ->
  rw_cells asegs m2 (bv_unsigned (r_sp r) + -336) (spP L flush j0 j120 j128 j192 j200 j208 ++ deflA_saved r) ->
  rw_cells asegs m2 (dl_S L) (zs_call_cells haI L (ds_strm d) zp1 zp2 zp3 zresv) ->
  rw_cells asegs m2 (dl_As L) (dsA_cells L d1 h1 h2 h3 h4 h5) -> DST haI asegs m2 L d1 ->
  dout asegs m2 L rest0 (cs_emit (ds_strm d) sl) -> Box (length (cs_out_rev (ds_strm (flush_pending (set_last_flush d flush)))) <= length rest0)%nat ->
  (cs_avail_out (ds_strm (flush_pending (set_last_flush d flush))) = 0 ->
   DKE RT Σ0 L rest0 lo r me Σ c Q (wz 0) (set_last_flush (flush_pending (set_last_flush d flush)) (-1))) ->
  (cs_avail_out (ds_strm (flush_pending (set_last_flush d flush))) <> 0 -> DKB RT Σ0 L flush rest0 lo r me Σ c Q (flush_pending (set_last_flush d flush))) ->
  evt asegs Q (MS (mkR (wz 0x8e8cc) (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 (wz flen) y10 y11 y12 y13 y14 y15 y16 y17
                   (wz SHB) (wz (dl_As L + 32)) (wz (gsh (dl_As L + 32))) (wz (dl_As L + 76)) (wz (gsh (dl_As L + 40))) (wz (dl_S L + 56)) (wz (dl_S L + 24)) (wz (dl_As L + 40))
                   (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31) F (wz 0x8e8cc) fc None m2 (seg_rom asegs)).
Proof.
  intros until h5. intros Ed1 Eflen FP Esl FPOK LBS RAO MI ENV PR WM0 ZSM FR ZS GA ST2 OUT ROOMF KLF KB1.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof CTX as [_ SP16 _ _ _ _ _ DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP]. unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK in HFL.
  pose proof ENV as ENV0. destruct ENV as [HA MI2 STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zS _ _ LAY) as SEPzS. pose proof (la_zs _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzS, SEPzs.
  pose proof (io_oS _ _ _ _ _ _ IO) as SEPoS. pose proof (io_os _ _ _ _ _ _ IO) as SEPos. unfold apart in SEPoS, SEPos.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L rest0 lo r) m2) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl asegs m2) as WM.
  pose proof (denvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c m2 ENV0 ZSM) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (munch_refl [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] m2) as MUf.

  remember (set_last_flush d flush) as s1 eqn:Es1.
  assert (ESS : ds_strm s1 = ds_strm d) by (rewrite Es1; reflexivity).
  destruct FPOK as [BI FPK]. rewrite Es1 in BI, FPK. change (ds_lit_bufsize (set_last_flush d flush)) with (ds_lit_bufsize d) in BI, FPK. rewrite LBS in BI, FPK.
  change (16384 * 4) with 65536 in BI, FPK. rewrite <- Es1 in BI, FPK. cbv zeta in FPK. rewrite <- Ed1 in FPK. rewrite <- Eflen in FPK.
  destruct FPK as (RP1 & RPB & RPO0 & RPO1 & RTO).
  pose proof (P.Z_slow_model.tr_flush_bits_strm' s1) as ES1. rewrite <- Ed1, ESS in ES1.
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
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS. unfold dsA_cells in GA.
  unfold spP, deflA_saved in FR. cbn [app] in FR.
  zhide.
  zstep. zs. zs. zstep. zs. zstep. zstep. zs.
  ck3. slT. zs. zstep. zs.
  zstep. zstep. zstep. slT. zs. zs. zs.
  zstep. slT. zs. zs. zs.

  assert (C_69C : forall (X' : deflate_state) (a10 a12 a14 : word) (m3 : mem),
    X' = fp_tail d1 flen -> a10 = wz (cs_avail_out (ds_strm X')) -> 0 <= cs_avail_out (ds_strm X') < 2^31 ->
    DI Σ c X' (spP L flush j0 j120 j128 j192 j200 j208) m3 ->
    (* 1.4's state at 0x8e9e8 (`sext.w a0,a0`; 0x8dda0 was 1.3.1's): s1 = flen, s3 / s4 = s + 32 and its
       shadow, the 1.4 callee-saved set (defl_pend2G's), a1 = flush (from 160(sp)), a3 = strm (from 224(sp)) *)
    evt asegs Q (MS (mkR (wz 0x8e8cc) (wz (sp + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 (wz flen) a10 (wz flush) a12 (wz (dl_S L)) a14 y15 y16 y17
                     (wz SHB) (wz (dl_As L + 32)) (wz (gsh (dl_As L + 32))) (wz (dl_As L + 76)) (wz (gsh (dl_As L + 40))) (wz (dl_S L + 56)) (wz (dl_S L + 24))
                     (wz (dl_As L + 40)) (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31) F (wz 0x8e988) fc None m3 (seg_rom asegs))).
  { intros X' a10 a12 a14 m3 EX' -> RAO' DI3.
    pose proof DI3 as (DR3 & DOUT3 & ROOM3 & FR3 & ENV3 & PR3 & WM3 & _). destruct ENV3 as [HA3 MI3 STK3 _ _ _ _ _ _ ZSH3 _ LB3].
    unfold spP, deflA_saved in FR3. cbn [app] in FR3. fold sp in FR3. fold sp in STK3.
    zs. zstep. if_cases KA'; zify_cond KA'; rewrite ?signed_wz, ?unsigned_lit in KA' by lia.
    - (* 1.4: 0x8ea68 loads a0 := gsh(s + 8) from 176(sp), then compress_fuzzer's DKB at 0x8ea6c *)
      zstep. rewrite EX' in *. unfold DKB in KB1. eapply (KB1 ltac:(lia)). unfold spP, deflA_saved. cbn [app]. exact DI3.
    -
      pose proof DR3 as [ZS3 ST3]. pose proof (st_A _ _ _ _ _ _ ST3) as GA3. open_A GA3.
      destruct ZS3 as (q1 & q2 & q3 & q4 & ZS3). unfold zs_call_cells, zs_priv_cells in ZS3. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS3.
      pose proof (munch_refl (deflA_W L rest0 lo r) m3) as MU3. unfold deflA_W, slow_W in MU3. fold sp in MU3. pose proof (wmono_refl asegs m3) as WM3'.
      pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X' _ m3 DI3) as AM3. unfold deflA_W, slow_W in AM3. fold sp in AM3.
      pose proof (munch_refl [(dl_As L, dl_As L + 212)] m3) as MUg.
      zstep. zstep. sl. zstep.
      zstep. zstep. zs. name_mem m4.
      rewrite EX' in *. unfold DKE in KLF. eapply (KLF ltac:(lia)) with (spc := spP L flush j0 j120 j128 j192 j200 j208); [| reflexivity].
      apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c (fp_tail d1 flen) _ m3 m4 _ _ DI3 MU3 WM3'); [assumption| exact STK3| assumption| | | |].
      + split; [exists q1, q2, q3, q4; unfold zs_call_cells, zs_priv_cells; cbn [app msg_ptr di_zcalloc di_zcfree haI]; dsred; exact ZS3|].
        clear GA. open_DST ST3. clear GA. tr_groupsA MUg.
        constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; close_cells GA3| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0].
      + dsred. apply (dout_agree asegs m3 m4 L rest0 _ DOUT3 (unbox _ ROOM3)). apply (agree_iv_of_munch _ m3 m4 _ _ MUg); [lia| lia| cbn [disjoint_from]; slia].
      + dsred. exact ROOM3.
      + unfold spP, deflA_saved. cbn [app]. exact FR3. }

  assert (FIN : forall m3 (b : bool), (ds_pending d1 - flen =? 0) = b ->
    munch (deflA_W L rest0 lo r) m2 m3 -> munch [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] m2 m3 -> wmono asegs m2 m3 -> wmono asegs me m3 -> mem_inv asegs m3 ->
    stk asegs m3 lo (sp + -336) -> zsh asegs m3 (dl_S L) 14 ->
    rw_cells asegs m3 (sp + -336) (spP L flush j0 j120 j128 j192 j200 j208 ++ deflA_saved r) ->
    rw_cells asegs m3 (dl_S L) (zs_call_cells haI L (ds_strm (fp_tail d1 flen)) zp1 zp2 zp3 zresv) ->
    rw_cells asegs m3 (dl_As L) (dsA_cells L (fp_tail d1 flen) h1 h2 h3 h4 h5) ->
    u8arr asegs m3 (dl_NO L) (outv rest0 (cs_emit (ds_strm d) sl)) ->
    DI Σ c (fp_tail d1 flen) (spP L flush j0 j120 j128 j192 j200 j208) m3).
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
    + unfold zs_call_cells, zs_priv_cells, fp_tail. cbn [app msg_ptr di_zcalloc di_zcfree haI]. unfold ZA_ZCALLOC, ZA_ZCFREE. cbv zeta. rewrite Eb. unfold cs_emit. dsred. rewrite ES1. dsred.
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
    + unfold zs_call_cells, zs_priv_cells, fp_tail. cbn [app msg_ptr di_zcalloc di_zcfree haI]. unfold ZA_ZCALLOC, ZA_ZCFREE. cbv zeta. rewrite Eb. unfold cs_emit. dsred. rewrite ES1. dsred.
      rewrite ?rev_append_rev, ?length_app, ?length_rev, <- ?Esl, ?LSL. close_cells ZS.
    + unfold fp_tail. cbv zeta. rewrite Eb. unfold dsA_cells. dsred. close_cells GA.
Qed.
End PEND2G.
