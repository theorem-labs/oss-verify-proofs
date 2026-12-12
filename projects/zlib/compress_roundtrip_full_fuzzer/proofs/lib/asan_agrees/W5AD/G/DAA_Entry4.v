(* CLONE at zlib DEFAULT allocator words, haR -> haI in code only (pc-inflate                         ,                  (R)): from W5AR/G/DAA_Entry4.v md5                                 ; global table               (14 hits); per-file table -. Comments below are the source's, unchanged. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* unit-d            a14 deflate entry (gzio route) 1.4: the Zg_defl_entryA edits (frame 336, spill split 96 + 17 x 8, the 1.4 register roles); source md5                                  *)
(* W5AR geo mover (mmap-port           ): W5A/GzDAA/DAA_Entry4.v md5                                  *)
(* w5a-carry (            ): GzDAA/DAA_Entry4.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta a15e3b0853bb236a99a0119e1bbb189f *)
(** * GzDAA.DAA_Entry4: deflate()'s entry on gzio's ASan image at status GZIP_STATE too (gzio P2a)

    tier 1's [A.Zg_defl_entryA.defl_entryG] with status 57 added to its status premise.  deflateStateCheck tests
    status - 57 against a bit mask; 57 takes the same path as 113 (in the mask, the bit test falls through), so
    the proof is tier 1's with one more case. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep asan_agrees.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Z_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_defl_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_HfModelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_RlModelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (        applier): winner W5AR/A/ZG_dioG.v *)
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

Section ENTRYG4.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.

Lemma defl_entryG4 : forall (Q : machine_state -> Prop) (d : deflate_state) (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F (fc : fcsr0),
  DREPAGs haI asegs me L d wsG hsG lbG -> dout asegs me L rest0 (ds_strm d) -> Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat ->
  denvAG RT Σ0 me L wsG hsG lbG (bv_unsigned (r_sp r)) lo ->
  (ds_status d = 42 \/ ds_status d = 57 \/ ds_status d = 113 \/ ds_status d = 666) ->
  0 <= cs_avail_in (ds_strm d) < 2^31 -> 0 <= cs_next_in (ds_strm d) <= zlength inp ->
  (cs_avail_in (ds_strm d) <> 0 -> 0 < zlength inp) ->

  (ds_status d = 666 /\ flush <> 4 -> DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ0 0 Q (wz (-2)) (fst (err_return d Z_STREAM_ERROR))) ->

  (~ (ds_status d = 666 /\ flush <> 4) -> DK1 RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ0 0 Q d) ->
  evt asegs Q (MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) (wz (dl_S L)) (wz flush) a2 a3 a4 a5 a6 a7
                   (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
               F (wz ZA_DEFLATE) fc None me (seg_rom asegs)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until fc. intros DR DOUT ROOM ENV HST RAI RNI AVN KERR KOK.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof CTX as [_ SP16 _ _ _ _ _ DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP]. unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK in HFL.
  pose proof ENV as ENV0. destruct ENV as [HA0 MI STK LOW0 TOP0 AL0 SP00 LV0 FRM0 ZSH FRS0 LB0].
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *.
  set (sp := bv_unsigned (r_sp r)) in *. assert (ESP : r_sp r = wz sp) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zS _ _ _ _ _ LAY) as SEPzS. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzS, SEPzs.
  cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ0)) by (apply LV; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) me) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl asegs me) as WM.
  assert (AM : forall m', munch (deflA_W L wsG hsG lbG rest0 lo r) me m' -> wmono asegs me m' -> ART RT Σ0 m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ0 me m' _ lo HA0 LOW MU' WM'). exact (deflG_W_client RT Σ0 L flush inp rest0 lo r me CTX Σ0 0 (za_same_refl0G RT Σ0)). }
  unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (munch_refl [(lo, sp)] me) as MUf.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof (stg_A _ _ _ _ _ _ _ _ _ ST) as GA. open_A GA.
  pose proof (af_client_consts RT AF Σ0 me HA0) as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  unfold ZA_DEFLATE.
  carve_frame 336%nat STK.
  apply (rw_cells_split_CB asegs _ _ [] 336 _ [] [96;8;8;8;8;8;8;8;8;8;8;8;8;8;8;8;8;8; 8;8;8;8;8;8;8;8;8;8;8;8;8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.

  do 14 zstep.
  zstep. zstep. zstep. brT.

  zstep. zstep. clear G1. zstep.

  zstep. ck3. slT. zstep. zstep. brT.

  zstep. ck3. slT. zstep. zstep. brT.

  zstep. ck3. slT. zstep. zstep. brT.

  ck3. slT. zstep. zstep. brT.

  zstep. ck3. slT. zs. name_mem mP.

  assert (DRP : DREPAGs haI asegs mP L d wsG hsG lbG).
  { apply (DREPAGs_agree haI asegs me mP L d DR).
    - eapply (ag_blocksAGs_munch haI); [exact LAY| exact MUf| | | | |]; cbn [disjoint_from]; slia.
    - apply (agree_iv_of_munch _ me mP _ _ MUf); [lia| lia| cbn [disjoint_from]; slia]. }
  assert (DOUTP : dout asegs mP L rest0 (ds_strm d)).
  { apply (dout_agree asegs me mP L rest0 _ DOUT (unbox _ ROOM)). apply (agree_iv_of_munch _ me mP _ _ MUf); [lia| lia| cbn [disjoint_from]; slia]. }
  clear MUf.

  assert (C_3D4 : forall a13 a14 a15 : word,
    evt asegs Q (MS (mkR (r_ra r) (wz (sp + -336)) (r_gp r) (r_tp r) t0 t1 t2 (wz (gsh (dl_S L + 56))) (r_s1 r) (wz (-2)) (wz flush) (wz (dl_S L)) a13 a14 a15 a6 a7
                     (wz SHB) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (wz (dl_S L + 56)) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6) F (wz (symaddr (Symbols.Asan.s_deflate + 0x11c)%Z)) fc None mP (seg_rom asegs))).
  { intros a13 a14 a15. pose proof (unbox _ ROOM) as RM0.
    zstep. zstep. brT.
    zstep. slT.
    zstep. ck3. slT. zstep. zstep. brF.
    zstep. ck3. zstep. slT. zs.

    assert (C_44C : forall b13 : word,
      evt asegs Q (MS (mkR (r_ra r) (wz (sp + -336)) (r_gp r) (r_tp r) (wz (dl_S L + 8)) (wz (gsh (dl_S L + 8))) t2 (wz (gsh (dl_S L + 56))) (wz (gsh (dl_S L + 24))) (wz (-2)) (wz flush) (wz (dl_S L)) b13
                       (wz (cs_avail_in (ds_strm d))) a15 a6 a7 (wz SHB)
                       (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (wz (dl_S L + 56)) (wz (dl_S L + 24)) (r_s9 r) (r_s10 r) (wz (dl_As L)) t3 t4 t5 t6) F (wz (symaddr (Symbols.Asan.s_deflate + 0x194)%Z)) fc None mP (seg_rom asegs))).
    { intros b13.
      zstep. ck3. slT.

      assert (C_4D0 : forall c13 c15 : word, ~ (ds_status d = 666 /\ flush <> 4) ->
        evt asegs Q (MS (mkR (r_ra r) (wz (sp + -336)) (r_gp r) (r_tp r) (wz (dl_S L + 8)) (wz (gsh (dl_S L + 8))) t2 (wz (gsh (dl_S L + 56))) (wz (gsh (dl_S L + 24))) (wz (-2)) (wz flush) (wz (dl_S L)) c13
                         (wz (cs_avail_in (ds_strm d))) c15 (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) (wz SHB)
                         (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (wz (dl_S L + 56)) (wz (dl_S L + 24)) (r_s9 r) (r_s10 r) (wz (dl_As L)) t3 t4 t5 t6) F (wz (symaddr (Symbols.Asan.s_deflate + 0x218)%Z)) fc None mP (seg_rom asegs))).
      { intros c13 c15 NE.
        pose proof (munch_refl [(lo, sp)] mP) as MUg.
        zstep. zstep. zstep. zs. zstep. slT.
        lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
          eapply (KOK NE); apply (dinvG_intro RT Σ0 L flush inp rest0 lo r me AF CTX mm d); [exact ENV0| exact MU| exact WM| assumption| exact STK| assumption| | | exact ROOM| ] end.
        - apply (DREPAGs_agree haI asegs mP _ L d DRP).
          + eapply (ag_blocksAGs_munch haI); [exact LAY| exact MUg| | | | |]; cbn [disjoint_from]; slia.
          + apply (agree_iv_of_munch _ mP _ _ _ MUg); [lia| lia| cbn [disjoint_from]; slia].
        - apply (dout_agree asegs mP _ L rest0 _ DOUTP (unbox _ ROOM)). apply (agree_iv_of_munch _ mP _ _ _ MUg); [lia| lia| cbn [disjoint_from]; slia].
        - unfold spE, deflA_saved. cbn [app]. exact FR. }
      zstep. zstep. if_cases KF4; zify_cond KF4; rewrite ?unsigned_lit in KF4 by lia.
      - apply C_4D0. lia.
      - zs. zstep. zstep. if_cases KS6; zify_cond KS6; rewrite ?unsigned_lit in KS6 by lia.
        + apply C_4D0. lia.
        +
          destruct (errmsgA_facts RT AF Σ0 mP (AM mP MU WM) (LIB_A_of_munch me mP _ LB0 MU (deflG_W_lib RT Σ0 L flush inp rest0 lo r me CTX))) as (GOTE & TABE & ZT).
          unfold LIBC_z_errmsg in TABE. pose proof (munch_refl [(dl_S L, dl_S L + 112)] mP) as MUg.
          zstep. zstep. zstep. ck3. slT. zstep. ck3. slT. zstep. zs. name_mem mE. zstep.
          eapply (KERR ltac:(lia)).
          { lazymatch goal with |- DINVA _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?mm => apply (dinvG_intro RT Σ0 L flush inp rest0 lo r me AF CTX mm); [exact ENV0| exact MU| exact WM| assumption| exact STK| assumption| | | | ] end.
          * split.
            { unfold err_return, Z_STREAM_ERROR, MSG_ERR. cbn [fst]. cbn [Z.ltb Z.compare Pos.compare Pos.compare_cont orb Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double].
              do 4 eexists. unfold zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_errmsg di_zcalloc di_zcfree haI nth Z.to_nat Pos.to_nat Pos.iter_op Nat.add Z.ltb].
              unfold ZA_ZCALLOC, ZA_ZCFREE. dsred. close_cells ZS. }
            { apply DSTAGs_set_strm; [intros HB; exact HB|].
              apply (DSTAGs_agree haI asegs mP mE L d (proj2 DRP)). eapply (ag_blocksAGs_munch haI); [exact LAY| exact MUg| | | | |]; cbn [disjoint_from]; slia. }
          * unfold err_return. cbn [fst]. dsred. apply (dout_agree asegs mP mE L rest0 _ DOUTP (unbox _ ROOM)).
            apply (agree_iv_of_munch _ mP mE _ _ MUg); [lia| lia| cbn [disjoint_from]; slia].
          * unfold err_return. cbn [fst]. dsred. exact ROOM.
          * rewrite <- (firstn_skipn 18) in FR. cbn [firstn skipn] in FR. unfold deflA_saved. exact FR. }
          reflexivity. }
    zstep. if_cases KAI; zify_cond KAI; rewrite ?unsigned_lit in KAI by lia.
    - apply C_44C.
    - ck3. slT. zstep. zstep.
      (* avail_in <> 0 here, so the input side's 0 < next_in holds (io_in's input conjunct) *)
      pose proof (iog_ni _ _ _ _ _ _ _ _ _ IO (AVN ltac:(lia))) as IOi2.
      brF. apply C_44C. }
  clear KERR KOK.
  zstep. zstep. zstep.
  destruct HST as [E|[E|[E|E]]]; rewrite E in *.
  -
    closed_br. zstep. zstep. closed_br. zstep. zstep. closed_br. apply C_3D4.
  -
    closed_br. zstep. zstep. zstep. zstep. zstep. closed_br. apply C_3D4.
  -
    closed_br. zstep. zstep. zstep. zstep. zstep. closed_br. apply C_3D4.
  -
    closed_br. zstep. zstep. closed_br. apply C_3D4.
Qed.
End ENTRYG4.
