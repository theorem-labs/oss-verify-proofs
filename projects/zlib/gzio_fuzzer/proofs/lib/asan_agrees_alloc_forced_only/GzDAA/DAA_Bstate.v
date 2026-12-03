(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dinit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 139 of its 158 lines of code are new or changed and 1718 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDAA/DAA_Bstate.v of this fuzz target, with its module paths changed. *)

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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dinit_kit Zg_defl_ifaceA Zg_defl_armsA Zg_defl_blocksA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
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

(** _tr_align's entry ([GzDAA.DAA_TrAlign.ZA_TR_ALIGN]) *)
Definition ZA_TR_ALIGN_D : Z := 0x9c724.

Section BSTATE4.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L rest0 lo r me.

(** the state at the _tr_align call (0x8fa8c, back at 0x8fa90) *)
Definition DKTAG (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (z9_ : word) (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y8 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y23 y24 y25 y28 y29 y30 y31 : word)
         (j0 j128 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128) m ->
    evt asegs Q (MS (mkR (wz 0x90840) (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 z9_ (wz (dl_As L))
                         y11 y12 y13 y14 y15 y16 y17 (wz SHB) y19 y20 (wz (dl_As L + 76))
                         (wz (Z.shiftr (dl_As L + 40) 3 + SHB)) (wz (dl_S L + 56)) (wz (dl_S L + 24)) (wz (dl_As L + 40)) (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz ZA_TR_ALIGN_D) fc None m (seg_rom asegs)).

(** the state at the empty stored block's call (0x8fe94, back at 0x8fe98): _tr_stored_block(s, NULL, 0, 0) *)
Definition DKTSBG (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (z9_ : word) (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y8 y14 y15 y16 y17 y18 y19 y20 y23 y24 y25 y28 y29 y30 y31 : word)
         (j0 j128 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128) m ->
    evt asegs Q (MS (mkR (wz 0x90c04) (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 z9_ (wz (dl_As L))
                         (wz 0) (wz 0) (wz 0) y14 y15 y16 y17 (wz SHB) y19 y20 (wz (dl_As L + 76))
                         (wz (Z.shiftr (dl_As L + 40) 3 + SHB)) (wz (dl_S L + 56)) (wz (dl_S L + 24)) (wz (dl_As L + 40)) (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz ZA_TR_STORED_BLOCK_G) fc None m (seg_rom asegs)).

(** [defl_run2G] with the block_done arm at every flush: Z_BLOCK straight to flush_pending, Z_PARTIAL_FLUSH to
    _tr_align's call, the others to the empty stored block's call *)
Lemma defl_run2G4 : forall Σ c (Q : machine_state -> Prop) (X1 : deflate_state) (b : block_state),
  0 <= cs_avail_out (ds_strm X1) < 2^31 ->
  (b = need_more \/ b = finish_started -> cs_avail_out (ds_strm X1) = 0 -> DKE RT Σ0 L rest0 lo r me Σ c Q (wz 0) (set_last_flush (blk2G X1 b) (-1))) ->
  (b = need_more \/ b = finish_started -> cs_avail_out (ds_strm X1) <> 0 -> DKE RT Σ0 L rest0 lo r me Σ c Q (wz 0) (blk2G X1 b)) ->
  (b = finish_done -> DKF RT Σ0 L flush rest0 lo r me Σ c Q (blk2G X1 b)) ->
  (b = block_done -> flush = 5 -> DKFP3G RT Σ0 L flush rest0 lo r me Σ c Q X1) ->
  (b = block_done -> flush = 1 -> DKTAG Σ c Q X1) ->
  (b = block_done -> flush <> 1 -> flush <> 5 -> DKTSBG Σ c Q X1) ->
  DKSRG RT Σ0 L flush rest0 lo r me Σ c Q X1 b.
Proof using CTX AF.
  intros Σ c Q X1 b RAO KLF KOK KFD KB5 KB1 KBS. unfold DKSRG. intros F fc. intros until j128. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof CTX as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HFL _ _]. unfold Z_BLOCK in HFL.
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU336 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zs _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzs.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X1 _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUg.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof (st_A _ _ _ _ _ _ ST) as GA. open_A GA.
  pose proof (unbox _ ROOM) as RM0.
  unfold spF, deflA_saved in FR. cbn [app] in FR.

  assert (FIN : forall mB, munch (deflA_W L rest0 lo r) m mB -> wmono asegs m mB -> mem_inv asegs mB -> stk asegs mB lo (sp + -336) -> zsh asegs mB (dl_S L) 14 ->
    munch [(dl_As L, dl_As L + 212)] m mB ->
    rw_cells asegs mB (sp + -336) (spF L flush j0 j128 ++ deflA_saved r) ->
    rw_cells asegs mB (dl_S L) (zs_call_cells haI L (ds_strm X1) zp1 zp2 zp3 zresv) ->
    rw_cells asegs mB (dl_As L) (dsA_cells L (blk2G X1 b) hA1 hA2 hA3 hA4 hA5) ->
    DI Σ c (blk2G X1 b) (spF L flush j0 j128) mB).
  { intros mB MU' WM' MI' STK' ZSH' MUg' FR' ZS' GA'.
    assert (ESB : ds_strm (blk2G X1 b) = ds_strm X1) by (unfold blk2G; destruct (_ || _); reflexivity).
    apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X1 _ m mB _ _ DI0 MU' WM' MI' STK' ZSH'); [| rewrite ESB| rewrite ESB; exact ROOM| exact FR'].
    - split; [exists zp1, zp2, zp3, zresv; rewrite ESB; exact ZS'|].
      clear GA. open_DST ST. clear GA. tr_groupsA MUg'. unfold blk2G in *. destruct (_ || _).
      + constructor; [exists hA1, hA2, hA3, hA4, hA5; exact GA'| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0].
      + constructor; [exists hA1, hA2, hA3, hA4, hA5; exact GA'| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0].
    - apply (dout_agree asegs m mB L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m mB _ _ MUg'); [lia| lia| cbn [disjoint_from]; slia]. }

  assert (C_4F0 : forall (a11 a12 a13 a14 a15 : word) (mB : mem), b = need_more \/ b = finish_started ->
    DI Σ c (blk2G X1 b) (spF L flush j0 j128) mB ->
    evt asegs Q (MS (mkR y1 (wz (sp + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz (bs_code b)) a11 a12
                         a13 a14 a15 y16 y17 (wz SHB) y19 y20 (wz (dl_As L + 76)) (wz (gsh (dl_As L + 40))) (wz (dl_S L + 56)) (wz (dl_S L + 24)) (wz (dl_As L + 40)) (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                F (wz 0x907f4) fc None mB (seg_rom asegs))).
  { intros a11 a12 a13 a14 a15 mB HB DIB.
    clear FR ZS GA MU WM AM MUg STK MI HA ZSH LB FIN.
    pose proof DIB as (DRB & DOUTB & ROOMB & FRB & ENVB & PRB & WMB & _). destruct ENVB as [HAB MIB STKB _ _ _ _ _ _ ZSHB _ LBB].
    pose proof DRB as [ZSB STB]. destruct ZSB as (q1 & q2 & q3 & q4 & ZSB). unfold zs_call_cells, zs_priv_cells in ZSB. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZSB.
    unfold ZA_ZCALLOC, ZA_ZCFREE in ZSB.
    assert (ESB : ds_strm (blk2G X1 b) = ds_strm X1) by (unfold blk2G; destruct (_ || _); reflexivity). rewrite ESB in ZSB.
    pose proof (st_A _ _ _ _ _ _ STB) as GAB. open_A GAB.
    unfold spF, deflA_saved in FRB. cbn [app] in FRB. fold sp in FRB. fold sp in STKB.
    pose proof (munch_refl (deflA_W L rest0 lo r) mB) as MUB. unfold deflA_W, slow_W in MUB. fold sp in MUB. pose proof (wmono_refl asegs mB) as WMB'.
    pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c (blk2G X1 b) _ mB DIB) as AMB. unfold deflA_W, slow_W in AMB. fold sp in AMB.
    pose proof (munch_refl [(dl_As L, dl_As L + 212)] mB) as MUh.
    zstep. zstep. sl. zs. zstep. if_cases KA; zify_cond KA; rewrite ?unsigned_lit in KA by lia.
    -
      zstep. zstep. unfold DKE in KOK. eapply (KOK HB ltac:(lia)) with (spc := spF L flush j0 j128); [exact DIB| reflexivity].
    -
      zstep. zstep. slT. zstep. zstep. zs. name_mem m4.
      unfold DKE in KLF. eapply (KLF HB ltac:(lia)) with (spc := spF L flush j0 j128); [| reflexivity].
      apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c (blk2G X1 b) _ mB m4 _ _ DIB MUB WMB'); [assumption| exact STKB| assumption| | | |].
      + split; [exists q1, q2, q3, q4; dsred; rewrite ESB; exact ZSB|].
        open_DST STB. clear GA. tr_groupsA MUh.
        constructor; [exists hA0, hA6, hA7, hA8, hA9; unfold dsA_cells; dsred; close_cells GAB| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0].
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
    assert (DIX : DI Σ c X1 (spF L flush j0 j128) m).
    { apply (FIN m MU WM); [assumption| exact STK| assumption| exact MUg| exact FR| exact ZS| unfold blk2G, dsA_cells; cbn [block_state_eqb orb]; exact GA]. }
    zstep. zstep. zstep. zstep. zstep. closed_br. zstep. closed_br. zstep. zstep. closed_br.
    zstep. zstep. if_cases K5; zify_cond K5; rewrite ?unsigned_lit in K5 by lia.
    + (* Z_BLOCK: straight to flush_pending *)
      zstep. zstep. pose proof (KB5 eq_refl ltac:(lia)) as KFP3. unfold DKFP3G in KFP3. eapply KFP3. exact DIX.
    + zstep. zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
      * (* flush 0, 2, 3, 4: _tr_stored_block(s, NULL, 0, 0) *)
        zstep. zstep. zstep. zstep. zstep.
        pose proof (KBS eq_refl ltac:(lia) ltac:(lia)) as KS. unfold DKTSBG in KS. eapply KS. all: try exact DIX. all: exact (wz 0).
      * (* Z_PARTIAL_FLUSH: _tr_align *)
        zstep. zstep.
        pose proof (KB1 eq_refl ltac:(lia)) as KT. unfold DKTAG in KT. eapply KT. all: try exact DIX. all: exact (wz 0).
  -
    zstep. zstep. zstep. zstep. zstep. closed_br. zstep. zstep. zstep. closed_br. zstep. zstep. zs. name_mem mB. zstep. closed_br.
    apply C_4F0; [right; reflexivity|].
    apply (FIN mB MU WM); [assumption| exact STK| assumption| exact MUg| exact FR| exact ZS| unfold blk2G, dsA_cells, FINISH_STATE; cbn [block_state_eqb orb]; dsred; close_cells GA].
  -
    zstep. zstep. zstep. zstep. zstep. closed_br. zstep. zstep. zstep. closed_br. zstep. zstep. zs. name_mem mB. zstep. closed_br. zstep. zstep. closed_br. zstep. closed_br.
    unfold DKF, DKG in KFD. eapply (KFD eq_refl).
    apply (FIN mB MU WM); [assumption| exact STK| assumption| exact MUg| exact FR| exact ZS| unfold blk2G, dsA_cells, FINISH_STATE; cbn [block_state_eqb orb]; dsred; close_cells GA].
Qed.

End BSTATE4.
