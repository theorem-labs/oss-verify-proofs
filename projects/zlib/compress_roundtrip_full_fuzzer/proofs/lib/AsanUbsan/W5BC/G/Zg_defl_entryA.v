(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Zg_defl_entryA.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Zg_defl_entryA.v from live:BOBB/Zg_defl_entryA.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 96f462e2f4ddd30f59191562c8fc0ca2 *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBLib.ZZExN.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateBlk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.SendModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateSafe.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_kitA.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | solve_load_shlit ].
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Ltac closed_br := let K := fresh "K" in if_cases K; try (exfalso; revert K; vm_compute; intros K; discriminate K); clear K.

Ltac pg := match goal with |- ?g => idtac g end.
Section ENTRYG.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.

Lemma defl_entryG : forall (Q : machine_state -> Prop) (d : deflate_state) (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F (fc : fcsr0),
  DREPAGs haG bosegs me L d wsG hsG lbG -> dout bosegs me L rest0 (ds_strm d) -> Box (length (cs_out_rev (ds_strm d)) <=
    length rest0)%nat ->
  denvAG RT Σ0 me L wsG hsG lbG (bv_unsigned (r_sp r)) lo ->
  (ds_status d = 42 \/ ds_status d = 113 \/ ds_status d = 666) ->
  0 <= cs_avail_in (ds_strm d) < 2^31 -> 0 <= cs_next_in (ds_strm d) <= zlength inp ->
  (cs_avail_in (ds_strm d) <> 0 -> 0 < zlength inp) ->

  (ds_status d = 666 /\ flush <> 4 -> DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ0 0 Q (wz (-2)) (fst (err_return d Z_STREAM_ERROR))) ->

  (~ (ds_status d = 666 /\ flush <> 4) -> DK1 RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ0 0 Q d) ->
  evt bosegs Q (MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) (wz (dl_S L)) (wz flush) a2 a3 a4 a5 a6 a7
                   (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
               F (wz ZA_DEFLATE) fc None me (seg_rom bosegs)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until fc. intros DR DOUT ROOM ENV HST RAI RNI AVN KERR KOK.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof CTX as [_ SP16 _ _ _ _ _ DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP]. unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK in HFL.
  pose proof ENV as ENV0. destruct ENV as [HA0 MI STK LOW0 TOP0 AL0 SP00 LV0 FRM0 ZSH FRS0 LB0].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *.
  set (sp := bv_unsigned (r_sp r)) in *. assert (ESP : r_sp r = wz sp) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zS _ _ _ _ _ LAY) as SEPzS. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzS, SEPzs.
  pose proof (lag_s _ _ _ _ _ LAY) as (_ & AL16s & _). pose proof (lag_S _ _ _ _ _ LAY) as (_ & AL16S & _).
  cbn [di_top haG] in RS. unfold ZA_SEGTOP in RS.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ0)) by (apply LV; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) me) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl bosegs me) as WM.
  assert (AM : forall m', munch (deflA_W L wsG hsG lbG rest0 lo r) me m' -> wmono bosegs me m' -> ART RT Σ0 m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ0 me m' _ lo HA0 LOW MU' WM'). exact (deflG_W_client RT Σ0 L flush inp rest0 lo r me CTX Σ0 0 (za_same_refl0G RT Σ0)). }
  unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (munch_refl [(lo, sp)] me) as MUf.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haG] in ZS. unfold ZG_ZALLOC, ZG_ZFREE in ZS.
    pose proof al_zalloc_range. pose proof al_zfree_range.
  pose proof (stg_A _ _ _ _ _ _ _ _ _ ST) as GA. open_A GA.
  pose proof (af_client_consts RT AF Σ0 me HA0) as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  unfold ZA_DEFLATE.
  carve_frame 256%nat STK.
  apply (rw_cells_split_CB bosegs _ _ [] 256 _ [] [104;8;8;8;16;8; 8;8;8;8;8;8;8;8;8;8;8;8;8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.

  do 14 zstep.

  zstep. zstep. zstep. brT.
  zstep. al8 (dl_S L). zstep. if_true.

  zstep. zstep. clear G1. zstep.

  zstep. ck3. slT. zstep. zstep. brT.

  zstep. ck3. slT. zstep. zstep. brT.

  zstep. ck3. slT. zstep. zstep. brT.
  zstep. al8 (dl_As L). zstep. if_true.

  ck3. slT. zstep. zstep. brT.

  zstep. ck3. slT. zs. name_mem mP.

  assert (DRP : DREPAGs haG bosegs mP L d wsG hsG lbG).
  { apply (DREPAGs_agree haG bosegs me mP L d DR).
    - eapply (ag_blocksAGs_munch haG); [exact LAY| exact MUf| | | | |]; cbn [disjoint_from]; slia.
    - apply (agree_iv_of_munch _ me mP _ _ MUf); [lia| lia| cbn [disjoint_from]; slia]. }
  assert (DOUTP : dout bosegs mP L rest0 (ds_strm d)).
  { apply (dout_agree bosegs me mP L rest0 _ DOUT (unbox _ ROOM)). apply (agree_iv_of_munch _ me mP _ _ MUf); [lia| lia| cbn [disjoint_from]; slia]. }
  clear MUf. pose proof (munch_refl [(lo, sp)] mP) as MUg.

  assert (C_854 : forall a16 a17 : word,
    evt bosegs Q (MS (mkR (r_ra r) (wz (sp + -256)) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) (wz (-2)) (wz flush) (wz (dl_S L)) (wz (dl_S L + 56)) (wz (ds_status d)) (wz (gsh (dl_S L + 56))) a16 a17
                     (r_s2 r) (r_s3 r) (r_s4 r) (wz SHB) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6) F (wz 0x8a6b0) fc None mP (seg_rom bosegs))).
  { intros a16 a17. pose proof (unbox _ ROOM) as RM0.

    zstep. zstep. brT.
    zstep. slT.
    zstep. ck3. slT. zstep. zstep. zstep. brF.

    zstep. zstep. zstep. zstep. zstep. zstep. zstep. if_true.
    zstep. zs.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    eapply (evt_cut bosegs (fun ms' => exists b12 b14 : word, ms' =
      MS (mkR (r_ra r) (wz (sp + -256)) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) (wz (-2)) (wz flush) b12 (wz (cs_avail_in (ds_strm d))) b14 (wz (dl_S L + 8)) a16 a17
                       (r_s2 r) (wz (dl_As L)) (r_s4 r) (wz SHB) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6) F (wz 0x8a734) fc None mm (seg_rom bosegs))) end.
    { zstep. if_cases KAI; zify_cond KAI; rewrite ?unsigned_lit in KAI by lia.
      - apply evt_done. exn_2. reflexivity.
      - ck3. slT. zstep. zstep.
        (* avail_in <> 0 here, so the input side's 0 < next_in holds (io_in's input conjunct) *)
        pose proof (iog_ni _ _ _ _ _ _ _ _ _ IO (AVN ltac:(lia))) as IOi2.
        brF. apply evt_done. exn_2. reflexivity. }
    intros ms' (b12 & b14 & ->).

      zstep. zstep. brT. zstep. al8 (dl_As L). zstep. if_true.
      zstep. zstep. zstep. zstep. zstep. if_true.

      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (C_98C : forall c14 c15 : word, ~ (ds_status d = 666 /\ flush <> 4) ->
        evt bosegs Q (MS (mkR (r_ra r) (wz (sp + -256)) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) (wz (-2)) (wz flush) (wz (dl_S L)) (wz (cs_avail_in (ds_strm d))) c14 c15 a16 a17
                         (r_s2 r) (wz (dl_As L)) (r_s4 r) (wz SHB) (r_s6 r) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6) F (wz 0x8a7e8) fc None mm (seg_rom bosegs))) end.
      { intros c14 c15 NE.
        lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
          eapply (KOK NE); apply (dinvG_intro RT Σ0 L flush inp rest0 lo r me AF CTX mm d); [exact ENV0| exact MU| exact WM| assumption| exact STK| assumption| | | exact ROOM| ] end.
        - apply (DREPAGs_agree haG bosegs mP _ L d DRP).
          + eapply (ag_blocksAGs_munch haG); [exact LAY| exact MUg| | | | |]; cbn [disjoint_from]; slia.
          + apply (agree_iv_of_munch _ mP _ _ _ MUg); [lia| lia| cbn [disjoint_from]; slia].
        - apply (dout_agree bosegs mP _ L rest0 _ DOUTP (unbox _ ROOM)). apply (agree_iv_of_munch _ mP _ _ _ MUg); [lia| lia| cbn [disjoint_from]; slia].
        - unfold spE, deflA_saved. cbn [app]. exact FR. }
      zstep. zstep. zstep. zstep. if_cases KF4; zify_cond KF4; rewrite ?unsigned_lit in KF4 by lia.
      - apply C_98C. lia.
      - zs. zstep. zstep. if_cases KS6; zify_cond KS6; rewrite ?unsigned_lit in KS6 by lia.
        + apply C_98C. lia.
        +
          destruct (errmsgA_facts RT AF Σ0 _ (AM _ MU WM) (LIB_A_of_munch me _ _ LB0 MU (deflG_W_lib RT Σ0 L flush inp rest0 lo r me CTX))) as (GOTE & TABE & ZT).
          unfold LIBC_z_errmsg in TABE.
          lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
            assert (DRQ : DREPAGs haG bosegs mm L d wsG hsG lbG) by (apply (DREPAGs_agree haG bosegs mP mm L d DRP);
              [eapply (ag_blocksAGs_munch haG); [exact LAY| exact MUg| | | | |]; cbn [disjoint_from]; slia | apply
              (agree_iv_of_munch _ mP mm _ _ MUg); [lia| lia| cbn [disjoint_from]; slia]]);
            assert (DOUTQ : dout bosegs mm L rest0 (ds_strm d)) by (apply (dout_agree bosegs mP mm L rest0 _ DOUTP (unbox _ ROOM)); apply (agree_iv_of_munch _ mP mm _ _ MUg); [lia| lia| cbn [disjoint_from]; slia]);
            pose proof (munch_refl [(dl_S L, dl_S L + 112)] mm) as MUs; set (mQ := mm) in * end.
          clear MUg.
          zstep. zstep. zstep. zstep. closed_br.
          zstep. ck3. slT. zstep. zstep. ck3. slT. zstep. zs. name_mem mE. zstep.
          eapply (KERR ltac:(lia)).
          { lazymatch goal with |- DINVA _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?mm => apply (dinvG_intro RT Σ0 L flush inp rest0 lo r me AF CTX mm); [exact ENV0| exact MU| exact WM| assumption| exact STK| assumption| | | | ] end.
          * split.
            { unfold err_return, Z_STREAM_ERROR, MSG_ERR. cbn [fst]. cbn [Z.ltb Z.compare Pos.compare Pos.compare_cont orb Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double].
              exn_4. unfold zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_errmsg di_zcalloc di_zcfree haG nth
                Z.to_nat Pos.to_nat Pos.iter_op Nat.add Z.ltb].
              unfold ZG_ZALLOC, ZG_ZFREE. dsred. close_cells ZS. }
            { apply DSTAGs_set_strm; [intros HB; exact HB|].
              apply (DSTAGs_agree haG bosegs mQ mE L d (proj2 DRQ)). eapply (ag_blocksAGs_munch haG); [exact LAY| exact
                MUs| | | | |]; cbn [disjoint_from]; slia. }
          * unfold err_return. cbn [fst]. dsred. apply (dout_agree bosegs mQ mE L rest0 _ DOUTQ (unbox _ ROOM)).
            apply (agree_iv_of_munch _ mQ mE _ _ MUs); [lia| lia| cbn [disjoint_from]; slia].
          * unfold err_return. cbn [fst]. dsred. exact ROOM.
          * rewrite <- (firstn_skipn 6) in FR. cbn [firstn skipn] in FR. unfold deflA_saved. exact FR. }
          reflexivity. }
  clear KERR KOK.
  zstep. zstep. zstep.
  destruct HST as [E|[E|E]]; rewrite E in *.
  -
    closed_br. zstep. zstep. closed_br. zstep. zstep. closed_br. apply C_854.
  -
    closed_br. zstep. zstep. zstep. zstep. zstep. closed_br. apply C_854.
  -
    closed_br. zstep. zstep. closed_br. apply C_854.
Qed.
End ENTRYG.
