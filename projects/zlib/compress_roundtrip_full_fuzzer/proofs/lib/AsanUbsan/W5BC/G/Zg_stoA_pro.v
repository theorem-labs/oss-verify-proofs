(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover + HAND (                ) (mmap-port           , B dry run): W5B/A/Zg_stoA_pro.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Zg_stoA_pro.v from live:BOBB/Zg_stoA_pro.v, source md5                                  *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_stoA_kit.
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
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac pg := match goal with |- ?g => idtac g end.
Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into id end.

Lemma land7_plus : forall a k, a mod 8 = 0 -> 0 <= k -> Z.land (a + k) 7 = k mod 8.
Proof.
  intros a k Ha Hk. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8.
  rewrite <- Zplus_mod_idemp_l. rewrite Ha. reflexivity.
Qed.

Section PRO.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : sto_ctxB RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Let DI := SINV RT Σ0 L wsG hsG lbG flush.

Definition KBODY (ai0 : Z) (j0 : list byte) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall x1 x10 x11 x12 x13 x20 x21 x22 x27,
    KG RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me STB_BODY Σ c Q x1 x10 x11 x12 x13 (wz 65535) x20 x21 x22 (wz (dl_As L + 16)) (wz (dl_As L + 40)) x27 X.

Lemma stoB_pro : forall (Q : machine_state -> Prop) (d : deflate_state) (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F (fc : fcsr0),
  DREPAGs haG bosegs me L d wsG hsG lbG -> dout bosegs me L rest0 (ds_strm d) -> Box (length (cs_out_rev (ds_strm d)) <=
    length rest0)%nat ->
  denvAG RT Σ0 me L wsG hsG lbG (bv_unsigned (r_sp r)) lo ->
  0 <= cs_avail_in (ds_strm d) < 2^31 -> ds_w_size d = wsG -> ds_pending_buf_size d = 4 * lbG ->
  (forall j0, KBODY (cs_avail_in (ds_strm d)) j0 Σ0 0 Q d) ->
  evt bosegs Q (MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) (wz (dl_As L)) (wz flush) a2 a3 a4 a5 a6 a7
                   (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
               F (wz ZA_DEFLATE_STORED) fc None me (seg_rom bosegs)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros until fc. intros DR DOUT ROOM ENV RAI WS PBS K.
  pose proof (ctx_geomB RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof CTX as [_ SP16 _ _ _ _ _ DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  pose proof ENV as ENV0. destruct ENV as [HA0 MI STK LOW0 TOP0 AL0 SP00 LV0 FRM0 ZSH FRS0 LB0].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *.
  set (sp := bv_unsigned (r_sp r)) in *. assert (ESP : r_sp r = wz sp) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EU224 : bv_unsigned (wz (sp + -240)) = sp + -240) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zS _ _ _ _ _ LAY) as SEPzS. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzS, SEPzs.
  pose proof (lag_s _ _ _ _ _ LAY) as (_ & AL16s & _). pose proof (lag_S _ _ _ _ _ LAY) as (_ & AL16S & _).
  cbn [di_top haG] in RS. unfold ZA_SEGTOP in RS.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ0)) by (apply LV; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) me) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl bosegs me) as WM.
  assert (AM : forall m', munch (deflA_W L wsG hsG lbG rest0 lo r) me m' -> wmono bosegs me m' -> ART RT Σ0 m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ0 me m' _ lo HA0 LOW MU' WM'). exact (stoW_client RT Σ0 L flush inp rest0 lo r me CTX Σ0 0 (za_same_refl0B RT Σ0)). }
  unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (munch_refl [(lo, sp)] me) as MUf.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haG] in ZS. unfold ZG_ZALLOC, ZG_ZFREE in ZS.
  pose proof (stg_A _ _ _ _ _ _ _ _ _ ST) as GA. open_A GA. rewrite WS, PBS in GA.
  pose proof (af_client_consts RT AF Σ0 me HA0) as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  unfold ZA_DEFLATE_STORED.
  carve_frame 240%nat STK.
  apply (rw_cells_split_CB bosegs _ _ [] 240 _ [] [8;8;8;8;8;8;8;8;8;8;8;8;8;8;8;8;8; 8;8;8;8;8;8;8;8;8;8;8;8;8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.

  do 14 zstep. zs.

  gF. zstep. zstep. al8 (dl_As L). gF.

  zstep. zstep. clear G1. zstep.

  zstep. ck3. slT.

  (* 1.4: `sd a0,32(sp)` (s + 24) moved up before `ld a1,0(a0)` *)
  zstep. zs. zstep. zstep. zs. zstep. zs. zs. sl.
  zs. zstep. zstep.
  (* HAND B (mmap-port           ,                            ): min_block = MIN (pending_buf_size - 5) w_size,
     a bltu at         over `mv a1,a2`. P4 ran only the fall-through arm (65531 vs 32768); at every geometry
     both arms run, and each spills its min_block, [mbG wsG lbG] on both. *)
  if_cases KP; zify_cond KP; rewrite ?unsigned_lit in KP by lia; [| zstep].
  - (* taken: 4 * lbG - 5 < wsG, a1 = pending_buf_size - 5 *)
    zs. ck3. slT.

    zs. gF. zstep. al8 (dl_S L). gF.
    zstep. ck3. sl. zstep. zs. zs.

    (* 1.4         ..         *)
    zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
    zs. rewrite (land7_plus (dl_As L) 172) by lia. change (172 mod 8) with 4.
    zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
    zs. rewrite (land7_plus (dl_As L) 5940) by lia. change (5940 mod 8) with 4.
    zs. zs. zs. zs. zs. zs. zstep.
    name_mem mP.

    assert (DRP : DREPAGs haG bosegs mP L d wsG hsG lbG).
    { apply (DREPAGs_agree haG bosegs me mP L d DR).
      - eapply (ag_blocksAGs_munch haG); [exact LAY| exact MUf| ..]; cbn [disjoint_from]; slia.
      - apply (agree_iv_of_munch _ me mP _ _ MUf); [lia| lia| cbn [disjoint_from]; slia]. }
    assert (DOUTP : dout bosegs mP L rest0 (ds_strm d)).
    { apply (dout_agree bosegs me mP L rest0 _ DOUT (unbox _ ROOM)). apply (agree_iv_of_munch _ me mP _ _ MUf); [lia| lia| cbn [disjoint_from]; slia]. }
    (* 1.4: sp+0 is never stored; its bytes stay the carve's piece, the frame's CB 8 j0 cell *)
    lazymatch type of FR with context [CB 8 ?jj :: _] => pose (j0 := jj) end.
    assert (DI0 : DI (cs_avail_in (ds_strm d)) j0 rest0 lo r me Σ0 0 d mP).
    { apply (sinv_intro RT Σ0 L flush (cs_avail_in (ds_strm d)) j0 inp rest0 lo r me AF CTX mP d ENV0); [exact MU| exact WM| assumption| | exact ZSH| exact DRP| exact DOUTP| exact ROOM|].
      - fold sp. exact STK.
      - unfold stoB_spills, deflA_saved. cbv zeta. cbn [app]. fold sp.
        lazymatch type of FR with context [C8 (wz (dl_As L + 96)) :: C8 ?mbv :: _] =>
          replace (wz (mbG wsG lbG)) with mbv
            by (f_equal; destruct (mbG_cases wsG lbG GRw GRl) as [[CMB EMB]|[CMB EMB]]; rewrite EMB; lia)
        end.
        exact FR. }
    unfold KBODY, KG in K. eapply (K j0). exact DI0.
  - (* fall-through: wsG <= 4 * lbG - 5, a1 = w_size *)
    zs. ck3. slT.

    zs. gF. zstep. al8 (dl_S L). gF.
    zstep. ck3. sl. zstep. zs. zs.

    (* 1.4         ..         *)
    zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
    zs. rewrite (land7_plus (dl_As L) 172) by lia. change (172 mod 8) with 4.
    zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
    zs. rewrite (land7_plus (dl_As L) 5940) by lia. change (5940 mod 8) with 4.
    zs. zs. zs. zs. zs. zs. zstep.
    name_mem mP.

    assert (DRP : DREPAGs haG bosegs mP L d wsG hsG lbG).
    { apply (DREPAGs_agree haG bosegs me mP L d DR).
      - eapply (ag_blocksAGs_munch haG); [exact LAY| exact MUf| ..]; cbn [disjoint_from]; slia.
      - apply (agree_iv_of_munch _ me mP _ _ MUf); [lia| lia| cbn [disjoint_from]; slia]. }
    assert (DOUTP : dout bosegs mP L rest0 (ds_strm d)).
    { apply (dout_agree bosegs me mP L rest0 _ DOUT (unbox _ ROOM)). apply (agree_iv_of_munch _ me mP _ _ MUf); [lia| lia| cbn [disjoint_from]; slia]. }
    (* 1.4: sp+0 is never stored; its bytes stay the carve's piece, the frame's CB 8 j0 cell *)
    lazymatch type of FR with context [CB 8 ?jj :: _] => pose (j0 := jj) end.
    assert (DI0 : DI (cs_avail_in (ds_strm d)) j0 rest0 lo r me Σ0 0 d mP).
    { apply (sinv_intro RT Σ0 L flush (cs_avail_in (ds_strm d)) j0 inp rest0 lo r me AF CTX mP d ENV0); [exact MU| exact WM| assumption| | exact ZSH| exact DRP| exact DOUTP| exact ROOM|].
      - fold sp. exact STK.
      - unfold stoB_spills, deflA_saved. cbv zeta. cbn [app]. fold sp.
        lazymatch type of FR with context [C8 (wz (dl_As L + 96)) :: C8 ?mbv :: _] =>
          replace (wz (mbG wsG lbG)) with mbv
            by (f_equal; destruct (mbG_cases wsG lbG GRw GRl) as [[CMB EMB]|[CMB EMB]]; rewrite EMB; lia)
        end.
        exact FR. }
    unfold KBODY, KG in K. eapply (K j0). exact DI0.
Qed.
End PRO.
Arguments KBODY : clear implicits. Arguments KBODY {ALLOC}.
