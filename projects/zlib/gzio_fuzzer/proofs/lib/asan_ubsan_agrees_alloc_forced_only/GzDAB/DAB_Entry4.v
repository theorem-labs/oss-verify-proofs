(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/R_qcbrec.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 148 of its 166 lines of code are new or changed and 642 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzDAB/DAB_Entry4.v of this fuzz target, with its module paths changed. *)

                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (both) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_defl_iface Z_bkit Z_defl_kitA Zg_defl_kitA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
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
Section ENTRYG4.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L rest0 lo r me.

Lemma defl_entryG4 : forall (Q : machine_state -> Prop) (d : deflate_state) (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F (fc : fcsr0),
  DREP haI bsegs me L d -> dout bsegs me L rest0 (ds_strm d) -> Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat ->
  denvA RT Σ0 me L (bv_unsigned (r_sp r)) lo ->
  (ds_status d = 42 \/ ds_status d = 57 \/ ds_status d = 113 \/ ds_status d = 666) ->
  0 <= cs_avail_in (ds_strm d) < 2^31 -> 0 <= cs_next_in (ds_strm d) <= zlength inp ->
  (cs_avail_in (ds_strm d) <> 0 -> 0 < zlength inp) ->

  (ds_status d = 666 /\ flush <> 4 -> DKE RT Σ0 L rest0 lo r me Σ0 0 Q (wz (-2)) (fst (err_return d Z_STREAM_ERROR))) ->

  (~ (ds_status d = 666 /\ flush <> 4) -> DK1 RT Σ0 L flush rest0 lo r me Σ0 0 Q d) ->
  evt bsegs Q (MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) (wz (dl_S L)) (wz flush) a2 a3 a4 a5 a6 a7
                   (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
               F (wz ZA_DEFLATE) fc None me (seg_rom bsegs)).
Proof.
  intros until fc. intros DR DOUT ROOM ENV HST RAI RNI AVN KERR KOK.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof CTX as [_ SP16 _ _ _ _ _ DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP]. unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK in HFL.
  pose proof ENV as ENV0. destruct ENV as [HA0 MI STK LOW0 TOP0 AL0 SP00 LV0 FRM0 ZSH FRS0 LB0].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold zlength in *.
  set (sp := bv_unsigned (r_sp r)) in *. assert (ESP : r_sp r = wz sp) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zS _ _ LAY) as SEPzS. pose proof (la_zs _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzS, SEPzs.
  pose proof (la_s _ _ LAY) as (_ & AL16s & _). pose proof (la_S _ _ LAY) as (_ & AL16S & _).
  cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ0)) by (apply LV; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L rest0 lo r) me) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl bsegs me) as WM.
  assert (AM : forall m', munch (deflA_W L rest0 lo r) me m' -> wmono bsegs me m' -> ART RT Σ0 m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ0 me m' _ lo HA0 LOW MU' WM'). exact (deflG_W_client RT Σ0 L flush inp rest0 lo r me CTX Σ0 0 (za_same_refl0G RT Σ0)). }
  unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (munch_refl [(lo, sp)] me) as MUf.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof (st_A _ _ _ _ _ _ ST) as GA. open_A GA.
  pose proof (af_client_consts RT AF Σ0 me HA0) as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  unfold ZA_DEFLATE.
  carve_frame 256%nat STK.
  apply (rw_cells_split_CB bsegs _ _ [] 256 _ [] [104;8;8;8;16;8; 8;8;8;8;8;8;8;8;8;8;8;8;8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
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

  assert (DRP : DREP haI bsegs mP L d).
  { apply (DREP_agree haI bsegs me mP L d DR).
    - eapply (ag_blocks_munch haI); [exact LAY| exact MUf| | | | |]; cbn [disjoint_from]; slia.
    - apply (agree_iv_of_munch _ me mP _ _ MUf); [lia| lia| cbn [disjoint_from]; slia]. }
  assert (DOUTP : dout bsegs mP L rest0 (ds_strm d)).
  { apply (dout_agree bsegs me mP L rest0 _ DOUT (unbox _ ROOM)). apply (agree_iv_of_munch _ me mP _ _ MUf); [lia| lia| cbn [disjoint_from]; slia]. }
  clear MUf. pose proof (munch_refl [(lo, sp)] mP) as MUg.

  assert (C_854 : forall a16 a17 : word,
    evt bsegs Q (MS (mkR (r_ra r) (wz (sp + -256)) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) (wz (-2)) (wz flush) (wz (dl_S L)) (wz (dl_S L + 56)) (wz (ds_status d)) (wz (gsh (dl_S L + 56))) a16 a17
                     (r_s2 r) (r_s3 r) (r_s4 r) (wz SHB) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6) F (wz 0x9e1d8) fc None mP (seg_rom bsegs))).
  { intros a16 a17. pose proof (unbox _ ROOM) as RM0.

    zstep. zstep. brT.
    zstep. slT.
    zstep. ck3. slT. zstep. zstep. zstep. brF.

    zstep. zstep. zstep. zstep. zstep. zstep. zstep. if_true.
    zstep. zs.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    eapply (evt_cut bsegs (fun ms' => exists b12 b14 : word, ms' =
      MS (mkR (r_ra r) (wz (sp + -256)) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) (wz (-2)) (wz flush) b12 (wz (cs_avail_in (ds_strm d))) b14 (wz (dl_S L + 8)) a16 a17
                       (r_s2 r) (wz (dl_As L)) (r_s4 r) (wz SHB) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6) F (wz 0x9e25c) fc None mm (seg_rom bsegs))) end.
    { zstep. if_cases KAI; zify_cond KAI; rewrite ?unsigned_lit in KAI by lia.
      - apply evt_done. do 2 eexists. reflexivity.
      - ck3. slT. zstep. zstep.
        (* avail_in <> 0 here, so the input side's 0 < next_in holds (io_in's input conjunct): as the gzio A twin *)
        pose proof (io_ni _ _ _ _ _ _ IO (AVN ltac:(lia))) as IOi2.
        brF. apply evt_done. do 2 eexists. reflexivity. }
    intros ms' (b12 & b14 & ->).

      zstep. zstep. brT. zstep. al8 (dl_As L). zstep. if_true.
      zstep. zstep. zstep. zstep. zstep. if_true.

      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (C_98C : forall c14 c15 : word, ~ (ds_status d = 666 /\ flush <> 4) ->
        evt bsegs Q (MS (mkR (r_ra r) (wz (sp + -256)) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) (wz (-2)) (wz flush) (wz (dl_S L)) (wz (cs_avail_in (ds_strm d))) c14 c15 a16 a17
                         (r_s2 r) (wz (dl_As L)) (r_s4 r) (wz SHB) (r_s6 r) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6) F (wz 0x9e310) fc None mm (seg_rom bsegs))) end.
      { intros c14 c15 NE.
        lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
          eapply (KOK NE); apply (dinvG_intro RT Σ0 L flush inp rest0 lo r me AF CTX mm d); [exact ENV0| exact MU| exact WM| assumption| exact STK| assumption| | | exact ROOM| ] end.
        - apply (DREP_agree haI bsegs mP _ L d DRP).
          + eapply (ag_blocks_munch haI); [exact LAY| exact MUg| | | | |]; cbn [disjoint_from]; slia.
          + apply (agree_iv_of_munch _ mP _ _ _ MUg); [lia| lia| cbn [disjoint_from]; slia].
        - apply (dout_agree bsegs mP _ L rest0 _ DOUTP (unbox _ ROOM)). apply (agree_iv_of_munch _ mP _ _ _ MUg); [lia| lia| cbn [disjoint_from]; slia].
        - unfold spE, deflA_saved. cbn [app]. exact FR. }
      zstep. zstep. zstep. zstep. if_cases KF4; zify_cond KF4; rewrite ?unsigned_lit in KF4 by lia.
      - apply C_98C. lia.
      - zs. zstep. zstep. if_cases KS6; zify_cond KS6; rewrite ?unsigned_lit in KS6 by lia.
        + apply C_98C. lia.
        +
          destruct (errmsgA_facts RT AF Σ0 _ (AM _ MU WM) (LIB_A_of_munch me _ _ LB0 MU (deflG_W_lib RT Σ0 L flush inp rest0 lo r me CTX))) as (GOTE & TABE & ZT).
          unfold LIBC_z_errmsg in TABE.
          lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
            assert (DRQ : DREP haI bsegs mm L d) by (apply (DREP_agree haI bsegs mP mm L d DRP); [eapply (ag_blocks_munch haI); [exact LAY| exact MUg| | | | |]; cbn [disjoint_from]; slia | apply (agree_iv_of_munch _ mP mm _ _ MUg); [lia| lia| cbn [disjoint_from]; slia]]);
            assert (DOUTQ : dout bsegs mm L rest0 (ds_strm d)) by (apply (dout_agree bsegs mP mm L rest0 _ DOUTP (unbox _ ROOM)); apply (agree_iv_of_munch _ mP mm _ _ MUg); [lia| lia| cbn [disjoint_from]; slia]);
            pose proof (munch_refl [(dl_S L, dl_S L + 112)] mm) as MUs; set (mQ := mm) in * end.
          clear MUg.
          zstep. zstep. zstep. zstep. closed_br.
          zstep. ck3. slT. zstep. zstep. ck3. slT. zstep. zs. name_mem mE. zstep.
          eapply (KERR ltac:(lia)).
          { lazymatch goal with |- DINVA _ _ _ _ _ _ _ _ _ _ _ ?mm => apply (dinvG_intro RT Σ0 L flush inp rest0 lo r me AF CTX mm); [exact ENV0| exact MU| exact WM| assumption| exact STK| assumption| | | | ] end.
          * split.
            { unfold err_return, Z_STREAM_ERROR, MSG_ERR. cbn [fst]. cbn [Z.ltb Z.compare Pos.compare Pos.compare_cont orb Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double].
              do 4 eexists. unfold zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_errmsg di_zcalloc di_zcfree haI nth Z.to_nat Pos.to_nat Pos.iter_op Nat.add Z.ltb].
              unfold ZA_ZCALLOC, ZA_ZCFREE. dsred. close_cells ZS. }
            { apply DST_set_strm; [intros HB; exact HB|].
              apply (DST_agree haI bsegs mQ mE L d (proj2 DRQ)). eapply (ag_blocks_munch haI); [exact LAY| exact MUs| | | | |]; cbn [disjoint_from]; slia. }
          * unfold err_return. cbn [fst]. dsred. apply (dout_agree bsegs mQ mE L rest0 _ DOUTQ (unbox _ ROOM)).
            apply (agree_iv_of_munch _ mQ mE _ _ MUs); [lia| lia| cbn [disjoint_from]; slia].
          * unfold err_return. cbn [fst]. dsred. exact ROOM.
          * rewrite <- (firstn_skipn 6) in FR. cbn [firstn skipn] in FR. unfold deflA_saved. exact FR. }
          reflexivity. }
  clear KERR KOK.
  zstep. zstep. zstep.
  destruct HST as [E|[E|[E|E]]]; rewrite E in *.
  -
    closed_br. zstep. zstep. closed_br. zstep. zstep. closed_br. apply C_854.
  - (* 57: the 113 path *)
    closed_br. zstep. zstep. zstep. zstep. zstep. closed_br. apply C_854.
  -
    closed_br. zstep. zstep. zstep. zstep. zstep. closed_br. apply C_854.
  -
    closed_br. zstep. zstep. closed_br. apply C_854.
Qed.
End ENTRYG4.
