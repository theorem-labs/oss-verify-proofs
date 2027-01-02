(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/BOBB/Zg_stoA_lastt.v md5                                  *)
(* w5b-carry P4 (          ): W5B/BOBB/Zg_stoA_lastt.v from live:BOBB/Zg_stoA_lastt.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 13b86909b0d2d0294590945c06424358 *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.P.Z_fw_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.P.Zg_fw_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.P.Zg_sto_head.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.P.Zg_sto_fill.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateBlk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.SendModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflStored2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflStored4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflStored5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflStored6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflStored7.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflStored8.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflStored9.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_readbufA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_stoA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BC.G.Z_fwA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (
  applier): winner W5BR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac pg := match goal with |- ?g => idtac g end.
Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into id end.
Ltac gU := zstep; gdecide_false.

Definition STB_LASTT2 : Z := 0x8ecd0.

Section LASTT.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush ai0 : Z) (j0 : list byte) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : sto_ctxB RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Let DI := SINV RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me.
Let fbw : word := wz (bv_unsigned (r_sp r) + -240).

Variables (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (Y : deflate_state) (lz last : Z).
Hypothesis Elz : lz = 1 - last.
Hypothesis RL : 0 <= last <= 1.
Hypothesis RSTR : 0 <= ds_strstart Y < 2^32.
Hypothesis RHW : 0 <= ds_high_water Y < 2^64.
Hypothesis RAI : 0 <= cs_avail_in (ds_strm Y) < 2^31.
Hypothesis RBS : 0 <= ds_block_start Y < 2^63.

Lemma HGEOM : lo + 0x10180 <= bv_unsigned (r_sp r) /\ bv_unsigned (r_sp r) + 16 <= 2^47 /\ 0x7fff7f800000 <= lo.
Proof. pose proof (ctx_geomB RT Σ0 L flush inp rest0 lo r me CTX) as (A1 & A2 & A3 & _). split; [exact A1| split; [exact A2| exact A3]]. Qed.
Lemma HFL : 0 <= flush <= 5. Proof. exact (sc_fl _ _ _ _ _ _ _ _ _ _ _ _ CTX). Qed.

Definition KFILL (X' : deflate_state) : Prop := forall x1 x10 x12 x13 x22 x25 x26 x27,
  KG RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me STB_FILL Σ c Q x1 x10 (wz (ds_strstart X')) x12 x13 (wz (gsh (dl_As L + 5952))) (wz lz) (wz (dl_As L + 5952)) x22 x25 x26 x27 X'.
(* 1.4: finish_done first stores bi_used = 8 through s2, so its epilogue state leaves s2 free (kit KEPI2) *)
Hypothesis KFD : last = 1 -> KEPI2 RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me Σ c Q (wz 3) (hw_st Y).
Hypothesis KBD : last = 0 -> flush <> Z_NO_FLUSH -> flush <> Z_FINISH -> cs_avail_in (ds_strm (hw_st Y)) = 0 -> ds_strstart (hw_st Y) = ds_block_start (hw_st Y) ->
  KEPI RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me Σ c Q (wz 1) (hw_st Y).
Hypothesis KF : last = 0 ->
  (negb (flush =? Z_NO_FLUSH) && negb (flush =? Z_FINISH) && (cs_avail_in (ds_strm (hw_st Y)) =? 0) && (ds_strstart (hw_st Y) =? ds_block_start (hw_st Y))) = false ->
  KFILL (hw_st Y).

(* 1.4: s5 still holds s + 5928 here (x27 position): the finish_done arm's bi_used address is s5 + 16 *)
Lemma stoB_lastt2 : forall (X2 : deflate_state) x1 x10 x12 x13 x22 x25 x26,
  X2 = hw_st Y ->
  KG RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me STB_LASTT2 Σ c Q x1 x10 (wz (ds_strstart X2)) x12 x13 (wz (gsh (dl_As L + 5952))) (wz lz) (wz (dl_As L + 5952)) x22 x25 x26 (wz (dl_As L + 5928)) X2.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros X2 x1 x10 x12 x13 x22 x25 x26 EX2. unfold KG. intros F fc. intros until m'. intros DI0.
  pose proof (hw_st_facts Y) as (Hs & Hb & Hst & Hws & Hw). rewrite <- EX2 in Hs, Hb, Hst, Hws, Hw.
  assert (RSTR2 : 0 <= ds_strstart X2 < 2^32) by (rewrite Hs; exact RSTR). assert (RAI2 : 0 <= cs_avail_in (ds_strm X2) < 2^31) by (rewrite Hst; exact RAI).
  assert (RBS2 : 0 <= ds_block_start X2 < 2^63) by (rewrite Hb; exact RBS).
  pose proof HGEOM as (LO & SPH & LOS).
  pose proof (ctx_geomB RT Σ0 L flush inp rest0 lo r me CTX) as (_ & _ & _ & LAY & BEL & IO).
  pose proof CTX as [_ SP16 _ _ _ _ _ DIN LOW SP0 LV FRM FRS INC OUC HFL0 CR TP].
  assert (EU : bv_unsigned (wz (bv_unsigned (r_sp r) + -240)) = bv_unsigned (r_sp r) + -240) by (apply unsigned_lit; lia).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM); unfold stoB_spills, deflA_saved in FR; cbv zeta in FR; cbn [app] in FR.
  pose proof ENV as ENV0; destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as ((Rs0 & Rs16 & Rs1) & (Rw0 & _ & Rw1) & (Rp0 & _ & Rp1) & (Rh0 & _ &
    Rh1) & (Rb0 & _ & Rb1) & (RS0 & RS8 & RS1 & RSt)); cbn [di_top haG] in RSt.
  pose proof BEL as BEL'; below_openAG BEL'; pose proof IO as IO'; io_openAG IO'; unfold zlength in *.
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia); assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR; pose proof (shad_range (dl_As L) ltac:(lia)) as SRA; unfold SHB, K_HIGH_SHADOW_hi in SR, SRA.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs; pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs; pose proof (lag_zS _ _ _ _ _ LAY) as SEPzS; unfold apart, sh_apart in SEPSs, SEPzs, SEPzS.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m') as MU; unfold deflA_W, slow_W in MU; pose proof (wmono_refl bosegs m') as WM.
  pose proof (sinv_AM RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c _ m' DI0) as AM; unfold deflA_W, slow_W in AM.
  pose proof DR as [ZS ST]; open_zs ZS; cbn [msg_ptr di_zcalloc di_zcfree haG] in ZS; unfold ZG_ZALLOC, ZG_ZFREE in ZS.
  pose proof ST as ST0; open_DSTAGs ST; open_A GA; open_D GD; clear LAY0 || idtac.
  unfold STB_LASTT2.
  zstep. br_cases K0.
  { (* 1.4                                (s + 5944, bi_used = the D group's junk word h3); srl / add / lb its shadow;
       beqz ->                              ; then EPI        . The state is unchanged. *)
    pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] m') as MUf1.
    unfold dout in DOUT. pose proof (P.Z_slow_kit.box _ DOUT) as BOUT. clear DOUT.
    zstep. zstep. zstep. zstep. zstep. slT. zstep. zs. name_mem mB.
    assert (DI2 : DI Σ c X2 mB).
    { apply (sinv_silent RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c X2 m' mB X2 DI0 MU WM); [assumption| exact STK| exact ZSH| | | | exact FR].
      + clear - GRw GRh GRl GRwa GRha GRla ZS ST0 GA GD MUf1 LAY SEPSs Rs0 Rs1 RS0 RS1. split.
        * exists zp1, zp2, zp3, zresv. unfold zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_zcalloc di_zcfree haG].
          unfold ZG_ZALLOC, ZG_ZFREE.
          first [exact ZS | eapply dzs_munch_cells; [exact ZS| exact MUf1| cbn [disjoint_from]; lia] | close_cells ZS].
        * destruct ST0 as [_ GB GC _ Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS _]. tr_groupsAGs MUf1.
          constructor; [exists hA1, hA2, hA3, hA4, hA5; first [exact GA | unfold dsA_cells; dsred; close_cells GA]| exact GB| exact GC
                       | exists hD0, hD1, hD2; eexists; exists hD4; unfold dsD_cells; dsred; eapply rw_cells_sim; [exact GD| cells_sim_tac]
                       | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                       | exact Gwin| exact Gprev| exact Ghead| exact Gpend| exact LENS| exact LAY| assumption| assumption].
      + pose proof (unbox _ BOUT) as DOUT. clear - GRw GRh GRl GRwa GRha GRla DOUT MUf1 IO LO SPH ROOM. pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as S1. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as S2. pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as S3. unfold apart in S1, S2.
        unfold dout. apply (u8arr_agree bosegs m' mB _ _ DOUT). rewrite (outv_length rest0 _ (unbox _ ROOM)).
        apply (agree_iv_of_munch _ m' mB _ _ MUf1); [lia| lia| cbn [disjoint_from]; lia].
      + exact ROOM. }
    unfold KEPI2 in KFD. subst X2. eapply (KFD ltac:(lia)). exact DI2. }
  assert (Hl0 : last = 0) by lia.
  destruct (P.Zg_sto_fill.or4_eq flush HFL) as [OR1 OR2]. pose proof (P.Zg_sto_fill.lor4_range flush HFL) as RLOR.
  zstep. zstep. zstep. zstep. br_cases K1; rewrite ?unsigned_lit in K1 by lia.
  {
    unfold KFILL, KG in KF. subst X2. eapply KF; [exact Hl0| |exact DI0].
    destruct (OR1 K1) as [E|E]; rewrite E; reflexivity. }
  assert (NF : flush <> Z_NO_FLUSH /\ flush <> Z_FINISH).
  { split; intros E; apply K1; apply OR2; [left|right]; exact E. }

  zstep. sl. zs. gF. zstep. al8 (dl_S L). gF.
  zstep. ck3. sl. zs. try rewrite (P.Z_dkit.bv_swrap32_id (cs_avail_in (ds_strm X2))) by lia.
  zstep. if_cases K2; zify_cond K2; rewrite ?P.Z_dkit.bv_swrap32_id, ?unsigned_lit in K2 by lia.
  {
    unfold KFILL, KG in KF. subst X2. eapply KF; [exact Hl0| |exact DI0].
    replace (cs_avail_in (ds_strm (hw_st Y)) =? 0) with false by (symmetry; apply Z.eqb_neq; lia). rewrite Bool.andb_false_r. reflexivity. }

  zstep. sl. zs. zstep. br_cases K3.
  {
    unfold KFILL, KG in KF. subst X2. eapply KF; [exact Hl0| |exact DI0].
    replace (ds_strstart (hw_st Y) =? ds_block_start (hw_st Y)) with false by (symmetry; apply Z.eqb_neq; lia). rewrite Bool.andb_false_r. reflexivity. }

  zstep. zstep. unfold KEPI, KG in KBD. destruct NF as [NF1 NF2]. subst X2.
  eapply (KBD Hl0 NF1 NF2 ltac:(lia) ltac:(lia)). exact DI0.
Qed.

Lemma stoB_lastt : forall x1 x10 x11 x12 x13 x18 x22 x25 x26 x27,
  KG RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me STB_LASTT Σ c Q x1 x10 x11 x12 x13 x18 (wz lz) x27 x22 x25 x26 (wz (dl_As L + 5928)) Y.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros. unfold KG. intros F fc. intros until m'. intros DI0.
  pose proof (hw_st_facts Y) as (Hs & Hb & Hst & Hws & Hw).
  pose proof HGEOM as (LO & SPH & LOS).
  pose proof (ctx_geomB RT Σ0 L flush inp rest0 lo r me CTX) as (_ & _ & _ & LAY & BEL & IO).
  pose proof CTX as [_ SP16 _ _ _ _ _ DIN LOW SP0 LV FRM FRS INC OUC HFL0 CR TP].
  assert (EU : bv_unsigned (wz (bv_unsigned (r_sp r) + -240)) = bv_unsigned (r_sp r) + -240) by (apply unsigned_lit; lia).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM); unfold stoB_spills, deflA_saved in FR; cbv zeta in FR; cbn [app] in FR.
  pose proof ENV as ENV0; destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as ((Rs0 & Rs16 & Rs1) & (Rw0 & _ & Rw1) & (Rp0 & _ & Rp1) & (Rh0 & _ &
    Rh1) & (Rb0 & _ & Rb1) & (RS0 & RS8 & RS1 & RSt)); cbn [di_top haG] in RSt.
  pose proof BEL as BEL'; below_openAG BEL'; pose proof IO as IO'; io_openAG IO'; unfold zlength in *.
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia); assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR; pose proof (shad_range (dl_As L) ltac:(lia)) as SRA; unfold SHB, K_HIGH_SHADOW_hi in SR, SRA.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs; pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs; pose proof (lag_zS _ _ _ _ _ LAY) as SEPzS; unfold apart, sh_apart in SEPSs, SEPzs, SEPzS.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m') as MU; unfold deflA_W, slow_W in MU; pose proof (wmono_refl bosegs m') as WM.
  pose proof (sinv_AM RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c _ m' DI0) as AM; unfold deflA_W, slow_W in AM.
  pose proof DR as [ZS ST]; open_zs ZS; cbn [msg_ptr di_zcalloc di_zcfree haG] in ZS; unfold ZG_ZALLOC, ZG_ZFREE in ZS.
  pose proof ST as ST0; open_DSTAGs ST; open_A GA; open_D GD; clear LAY0 || idtac.
  pose proof (munch_refl [(dl_As L + 5952, dl_As L + 5968)] m') as MUf.
  unfold dout in DOUT. pose proof (P.Z_slow_kit.box _ DOUT) as BOUT. clear DOUT.
  unfold STB_LASTT.

  zstep. replace (dl_As L + 5928 + 24) with (dl_As L + 5952) by lia.
  ck3. sl. zstep. zstep. zs. sl. zstep. zs. zstep. br_cases K1.
  -
    replace (wz (ds_strstart Y)) with (wz (ds_strstart (hw_st Y))) by (rewrite Hs; reflexivity).
    eapply (stoB_lastt2 (hw_st Y) _ _ _ _ _ _ _ eq_refl).
    unfold hw_st. replace (ds_high_water Y <? ds_strstart Y) with false by (symmetry; apply Z.ltb_ge; exact K1). exact DI0.
  -
    zstep. sl. zs. name_mem mB.
    replace (wz (ds_strstart Y)) with (wz (ds_strstart (hw_st Y))) by (rewrite Hs; reflexivity).
    eapply (stoB_lastt2 (hw_st Y) _ _ _ _ _ _ _ eq_refl).
    unfold hw_st. replace (ds_high_water Y <? ds_strstart Y) with true by (symmetry; apply Z.ltb_lt; exact K1).
    apply (sinv_silent RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c Y m' mB _ DI0 MU WM); [assumption| exact STK| exact ZSH| | | | exact FR].
    + clear - GRw GRh GRl GRwa GRha GRla ZS ST0 GA GD MUf LAY SEPSs Rs0 Rs1 RS0 RS1 RSTR RHW. split.
      * exists zp1, zp2, zp3, zresv. unfold zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_zcalloc di_zcfree haG].
        unfold ZG_ZALLOC, ZG_ZFREE. dsred.
        first [exact ZS | eapply dzs_munch_cells; [exact ZS| exact MUf| cbn [disjoint_from]; lia] | close_cells ZS].
      * destruct ST0 as [_ GB GC _ Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS _]. tr_groupsAGs MUf.
        constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC
                     | exists hD0, hD1, hD2, hD3, hD4; unfold dsD_cells; dsred; close_cells GD
                     | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | unfold dwinGs; dsred; exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS| exact LAY| assumption| assumption].
    + pose proof (unbox _ BOUT) as DOUT. clear - GRw GRh GRl GRwa GRha GRla DOUT MUf IO LO SPH ROOM. pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as S1. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as S2. pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as S3. unfold apart in S1, S2.
      unfold dout. dsred. apply (u8arr_agree bosegs m' mB _ _ DOUT). rewrite (outv_length rest0 _ (unbox _ ROOM)).
      apply (agree_iv_of_munch _ m' mB _ _ MUf); [lia| lia| cbn [disjoint_from]; lia].
    + clear - GRw GRh GRl GRwa GRha GRla ROOM. dsred. exact ROOM.
Qed.
End LASTT.
Arguments KFILL : clear implicits. Arguments KFILL {ALLOC}.
