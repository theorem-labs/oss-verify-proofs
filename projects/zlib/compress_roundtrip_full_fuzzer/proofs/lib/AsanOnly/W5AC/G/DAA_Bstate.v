(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d            a14 deflate block-state arms (gzio route) 1.4: frame 336, 1.4 posts, _tr_align return         (1.3.1         was left by the stage), avail_out check         (the stage's         was a mispair); source md5                                  *)
(* W5AR geo mover (mmap-port           ): W5A/GzDAA/DAA_Bstate.v md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* w5a-carry (            ): GzDAA/DAA_Bstate.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta ac2109ac5e2853f68aac7536e365681d *)
(** * GzDAA.DAA_Bstate: deflate()'s block-state arms on gzio's ASan image for any flush 0..5 (gzio P2a)

    Tier 1's [A.Zg_defl_blocksA.defl_run2G] takes the block_done arm at Z_BLOCK only.  At the other flushes
    deflate() runs, before its flush_pending at         ([Z.DeflateSafe.bdone_st]):
    - Z_PARTIAL_FLUSH (1): _tr_align at        , called from         ([DKTAG], its state at the call);
    - flush 0, 2, 3, 4: _tr_stored_block(s, NULL, 0, 0) at        , called from         ([DKTSBG]); at
      Z_FULL_FLUSH (3) then CLEAR_HASH and the lookahead == 0 reset.
    [defl_run2G4] is [defl_run2G] with the block_done arm at every flush; the other block states are its, unchanged.
    The plain twin is [GzDA.DA_Bstate.defl_bstate4]. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_armsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_blocksA.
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
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | solve_load_shlit ].
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac closed_br := let K := fresh "K" in if_cases K; try (exfalso; revert K; vm_compute; intros K; discriminate K); clear K.

(** _tr_align's entry (dict-halts-scope's [GzDAA.DAA_TrAlign.ZA_TR_ALIGN]) *)
Definition ZA_TR_ALIGN_D : Z := (symaddr Symbols.Asan.s__tr_align).

Section BSTATE4.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.

(** the state at the _tr_align call (       , back at        ) *)
Definition DKTAG (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y19 y20 y22 y23 y24 y25 y28 y29 y30 y31 : word)
         (j0 j128 j136 j152 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128 j136 j152) m ->
    evt asegs Q (MS (mkR (wz (symaddr (Symbols.Asan.s_deflate + 0x2288)%Z)) (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz (dl_As L))
                         y11 y12 y13 y14 y15 y16 y17 (wz SHB) y19 y20 (wz (dl_As L + 76))
                         y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz ZA_TR_ALIGN_D) fc None m (seg_rom asegs)).

(** the state at the empty stored block's call (       , back at        ): _tr_stored_block(s, NULL, 0, 0) *)
Definition DKTSBG (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y8 y9 y14 y15 y16 y17 y19 y20 y22 y23 y24 y25 y28 y29 y30 y31 : word)
         (j0 j128 j136 j152 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128 j136 j152) m ->
    evt asegs Q (MS (mkR (wz (symaddr (Symbols.Asan.s_deflate + 0x264c)%Z)) (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz (dl_As L))
                         (wz 0) (wz 0) (wz 0) y14 y15 y16 y17 (wz SHB) y19 y20 (wz (dl_As L + 76))
                         y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz ZA_TR_STORED_BLOCK_G) fc None m (seg_rom asegs)).

(** [defl_run2G] with the block_done arm at every flush: Z_BLOCK straight to flush_pending, Z_PARTIAL_FLUSH to
    _tr_align's call, the others to the empty stored block's call *)
Lemma defl_run2G4 : forall Σ c (Q : machine_state -> Prop) (X1 : deflate_state) (b : block_state),
  0 <= cs_avail_out (ds_strm X1) < 2^31 ->
  (b = need_more \/ b = finish_started -> cs_avail_out (ds_strm X1) = 0 -> DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c Q (wz 0) (set_last_flush (blk2G X1 b) (-1))) ->
  (b = need_more \/ b = finish_started -> cs_avail_out (ds_strm X1) <> 0 -> DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c Q (wz 0) (blk2G X1 b)) ->
  (b = finish_done -> DKF RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q (blk2G X1 b)) ->
  (b = block_done -> flush = 5 -> DKFP3G RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X1) ->
  (b = block_done -> flush = 1 -> DKTAG Σ c Q X1) ->
  (b = block_done -> flush <> 1 -> flush <> 5 -> DKTSBG Σ c Q X1) ->
  DKSRG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X1 b.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X1 b RAO KLF KOK KFD KB5 KB1 KBS. unfold DKSRG. intros F fc. intros until j152. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof CTX as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HFL _ _]. unfold Z_BLOCK in HFL.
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
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X1 _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUg.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haG] in ZS. unfold ZG_ZALLOC, ZG_ZFREE in ZS.
  pose proof (stg_A _ _ _ _ _ _ _ _ _ ST) as GA. open_A GA.
  pose proof (unbox _ ROOM) as RM0.
  unfold spF, deflA_saved in FR. cbn [app] in FR.

  assert (FIN : forall mB, munch (deflA_W L wsG hsG lbG rest0 lo r) m mB -> wmono asegs m mB -> mem_inv asegs mB -> stk asegs mB lo (sp + -336) -> zsh asegs mB (dl_S L) 14 ->
    munch [(dl_As L, dl_As L + 212)] m mB ->
    rw_cells asegs mB (sp + -336) (spF L flush j0 j128 j136 j152 ++ deflA_saved r) ->
    rw_cells asegs mB (dl_S L) (zs_call_cells haG L (ds_strm X1) zp1 zp2 zp3 zresv) ->
    rw_cells asegs mB (dl_As L) (dsA_cells L (blk2G X1 b) hA1 hA2 hA3 hA4 hA5) ->
    DI Σ c (blk2G X1 b) (spF L flush j0 j128 j136 j152) mB).
  { intros mB MU' WM' MI' STK' ZSH' MUg' FR' ZS' GA'.
    assert (ESB : ds_strm (blk2G X1 b) = ds_strm X1) by (unfold blk2G; destruct (_ || _); reflexivity).
    apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X1 _ m mB _ _ DI0 MU' WM' MI' STK' ZSH'); [| rewrite ESB| rewrite ESB; exact ROOM| exact FR'].
    - split; [exists zp1, zp2, zp3, zresv; rewrite ESB; exact ZS'|].
      clear GA. open_DSTAGs ST. clear GA. tr_groupsAGs MUg'. unfold blk2G in *. destruct (_ || _).
      + constructor; [exists hA1, hA2, hA3, hA4, hA5; exact GA'| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0| assumption| assumption].
      + constructor; [exists hA1, hA2, hA3, hA4, hA5; exact GA'| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0| assumption| assumption].
    - apply (dout_agree asegs m mB L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m mB _ _ MUg'); [lia| lia| cbn [disjoint_from]; slia]. }

  assert (C_4F0 : forall (a1 a12 a13 a14 a15 : word) (mB : mem), b = need_more \/ b = finish_started ->
    DI Σ c (blk2G X1 b) (spF L flush j0 j128 j136 j152) mB ->
    evt asegs Q (MS (mkR a1 (wz (sp + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz (bs_code b)) (wz flush) a12
                         a13 a14 a15 y16 y17 (wz SHB) y19 y20 (wz (dl_As L + 76)) y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                F (wz (symaddr (Symbols.Asan.s_deflate + 0x223c)%Z)) fc None mB (seg_rom asegs))).
  { intros a1 a12 a13 a14 a15 mB HB DIB.
    clear FR ZS GA MU WM AM MUg STK MI HA ZSH LB FIN.
    pose proof DIB as (DRB & DOUTB & ROOMB & FRB & ENVB & PRB & WMB & _). destruct ENVB as [HAB MIB STKB _ _ _ _ _ _ ZSHB _ LBB].
    pose proof DRB as [ZSB STB]. destruct ZSB as (q1 & q2 & q3 & q4 & ZSB). unfold zs_call_cells, zs_priv_cells in ZSB.
      cbn [app msg_ptr di_zcalloc di_zcfree haG] in ZSB.
    unfold ZG_ZALLOC, ZG_ZFREE in ZSB.
    assert (ESB : ds_strm (blk2G X1 b) = ds_strm X1) by (unfold blk2G; destruct (_ || _); reflexivity). rewrite ESB in ZSB.
    pose proof (stg_A _ _ _ _ _ _ _ _ _ STB) as GAB. open_A GAB.
    unfold spF, deflA_saved in FRB. cbn [app] in FRB. fold sp in FRB. fold sp in STKB.
    pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) mB) as MUB. unfold deflA_W, slow_W in MUB. fold sp in MUB. pose proof (wmono_refl asegs mB) as WMB'.
    pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c (blk2G X1 b) _ mB DIB) as AMB. unfold deflA_W, slow_W in AMB. fold sp in AMB.
    pose proof (munch_refl [(dl_As L, dl_As L + 212)] mB) as MUh.
    zstep. zstep. sl. zs. zstep. if_cases KA; zify_cond KA; rewrite ?unsigned_lit in KA by lia.
    -
      zstep. zstep. unfold DKE in KOK. eapply (KOK HB ltac:(lia)) with (spc := spF L flush j0 j128 j136 j152); [exact DIB| reflexivity].
    -
      zstep. zstep. slT. zstep. zstep. zs. name_mem m4.
      unfold DKE in KLF. eapply (KLF HB ltac:(lia)) with (spc := spF L flush j0 j128 j136 j152); [| reflexivity].
      apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c (blk2G X1 b) _ mB m4 _ _ DIB MUB WMB'); [assumption| exact STKB| assumption| | | |].
      + split; [exists q1, q2, q3, q4; dsred; rewrite ESB; exact ZSB|].
        open_DSTAGs STB. clear GA. tr_groupsAGs MUh.
        constructor; [exists hA0, hA6, hA7, hA8, hA9; unfold dsA_cells; dsred; close_cells GAB| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0| assumption| assumption].
      + dsred. apply (dout_agree asegs mB m4 L rest0 _ DOUTB (unbox _ ROOMB)). apply (agree_iv_of_munch _ mB m4 _ _ MUh); [lia| lia| cbn [disjoint_from]; slia].
      + dsred. exact ROOMB.
      + unfold spF, deflA_saved. cbn [app]. exact FRB. }
  zhide.
  destruct b; cbn [bs_code] in *.
  -
    zstep. zstep. zstep. zstep. zstep. closed_br. zstep. closed_br. zstep. zstep. closed_br. zstep. closed_br.
    apply C_4F0; [left; reflexivity|].
    apply (FIN m MU WM); [assumption| exact STK| assumption| exact MUg| exact FR| exact ZS| unfold blk2G, dsA_cells; cbn [block_state_eqb orb]; exact GA].
  -
    assert (DIX : DI Σ c X1 (spF L flush j0 j128 j136 j152) m).
    { apply (FIN m MU WM); [assumption| exact STK| assumption| exact MUg| exact FR| exact ZS| unfold blk2G, dsA_cells; cbn [block_state_eqb orb]; exact GA]. }
    zstep. zstep. zstep. zstep. zstep. closed_br. zstep. closed_br. zstep. zstep. closed_br.
    zstep. zstep. if_cases K5; zify_cond K5; rewrite ?unsigned_lit in K5 by lia.
    + (* Z_BLOCK: straight to flush_pending *)
      zstep. zstep. pose proof (KB5 eq_refl ltac:(lia)) as KFP3. unfold DKFP3G in KFP3. eapply KFP3. exact DIX.
    + zstep. zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
      * (* flush 0, 2, 3, 4: _tr_stored_block(s, NULL, 0, 0) *)
        zstep. zstep. zstep. zstep. zstep.
        pose proof (KBS eq_refl ltac:(lia) ltac:(lia)) as KS. unfold DKTSBG in KS. eapply KS. exact DIX.
      * (* Z_PARTIAL_FLUSH: _tr_align *)
        zstep. zstep.
        pose proof (KB1 eq_refl ltac:(lia)) as KT. unfold DKTAG in KT. eapply KT. exact DIX.
  -
    zstep. zstep. zstep. zstep. zstep. closed_br. zstep. zstep. sl. zstep. zstep. zs. name_mem mB. zstep. closed_br.
    apply C_4F0; [right; reflexivity|].
    apply (FIN mB MU WM); [assumption| exact STK| assumption| exact MUg| exact FR| exact ZS| unfold blk2G, dsA_cells, FINISH_STATE; cbn [block_state_eqb orb]; dsred; close_cells GA].
  -
    zstep. zstep. zstep. zstep. zstep. closed_br. zstep. zstep. sl. zstep. zstep. zs. name_mem mB. zstep. closed_br. zstep. zstep. closed_br. zstep. closed_br.
    unfold DKF, DKG in KFD. eapply (KFD eq_refl).
    apply (FIN mB MU WM); [assumption| exact STK| assumption| exact MUg| exact FR| exact ZS| unfold blk2G, dsA_cells, FINISH_STATE; cbn [block_state_eqb orb]; dsred; close_cells GA].
Qed.

End BSTATE4.
Arguments DKTAG : clear implicits. Arguments DKTAG {ALLOC}.
Arguments DKTSBG : clear implicits. Arguments DKTSBG {ALLOC}.
