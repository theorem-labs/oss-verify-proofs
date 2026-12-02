(* reloc-zl14c b0eee95e7a0a60e31a11ab6018637fb1 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* reloc_lits: moved to the unpatched link (both) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_defl_iface Z_defl_kitA Zg_defl_kitA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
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
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflFast1 RefDeflFastM.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_flushpend Z_slow_model.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zg_defl_armsA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Ltac pg := match goal with |- ?g => idtac g end.
Section PENDG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L rest0 lo r me.

Definition DKP1G (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X1 : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : bv 32) (y5 y6 y7 y9 y12 y13 y14 y15 y16 y17 y18 y25 y26 y27 y28 y29 y30 y31 : word) (j0 j88 j128 : list byte) (m1 : mem),
    DI Σ c X1 (spP L flush j0 j88 j128) m1 ->
    evt bsegs Q (MS (mkR (wz 0x87ca4) (wz (bv_unsigned (r_sp r) + -256)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 (wz (dl_S L)) (wz flush) y12 y13 y14 y15 y16 y17 y18
                         (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31)
                    F (wz ZA_FLUSH_PENDING) fc None m1 (seg_rom bsegs)).

Lemma defl_pendG : forall Σ c (Q : machine_state -> Prop) (d : deflate_state),
  0 <= cs_avail_out (ds_strm d) < 2^31 -> 0 <= cs_avail_in (ds_strm d) < 2^31 -> - 2 <= ds_last_flush d <= 5 ->
  0 <= ds_pending d <= 65536 ->

  (cs_avail_out (ds_strm d) = 0 -> DKE RT Σ0 L rest0 lo r me Σ c Q (wz (-5)) (fst (err_return d Z_BUF_ERROR))) ->

  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d = 0 -> rank_err d flush ->
   DKE RT Σ0 L rest0 lo r me Σ c Q (wz (-5)) (fst (err_return (set_last_flush d flush) Z_BUF_ERROR))) ->
  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d = 0 -> ~ rank_err d flush -> DKB RT Σ0 L flush rest0 lo r me Σ c Q (set_last_flush d flush)) ->

  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d <> 0 -> DKP1G Σ c Q (set_last_flush d flush)) ->
  DK1 RT Σ0 L flush rest0 lo r me Σ c Q d.
Proof.
  intros Σ c Q d RAO RAI RLF RP KBUF KRK KB0 KP.
  unfold DK1. intros F fc. intros until j128. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof CTX as [_ SP16 _ _ _ _ _ DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP]. unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK in HFL.
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zS _ _ LAY) as SEPzS. pose proof (la_zs _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzS, SEPzs.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl bsegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c d _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 212)] m) as MUf1.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof ST as ST0. open_DST ST. open_A GA. clear LAY0 || idtac.
  pose proof (unbox _ ROOM) as RM0.
  unfold spE, deflA_saved in FR. cbn [app] in FR. unfold ZA_DEFL_P1.
  zhide.

  zstep. ck3. slT. zs.
  zstep. if_cases KAO; zify_cond KAO; rewrite ?unsigned_lit in KAO by lia.
  -
    eapply (defl_buferrG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q d 0x87cec F fc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              [CB 104 j0; C8 (wz (gsh (dl_S L + 8))); C8 (wz (dl_S L + 8)); C8 (wz flush); CB 16 j128]); [left; reflexivity| exact DI0| reflexivity| exact (KBUF ltac:(lia))].
  -
    zstep. zstep. zstep. zstep. zstep. zstep. slT.
    zs. zs.
    zstep. zstep. zstep. zstep. zstep. slT.
    zs. name_mem mB.
    tr_groupsA MUf1.
    remember (set_last_flush d flush) as s1 eqn:Es1.
    assert (ESS : ds_strm s1 = ds_strm d) by (rewrite Es1; reflexivity).
    assert (ST1 : DST haI bsegs mB L s1).
    { rewrite Es1. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY]. }
    assert (DOUT1 : dout bsegs mB L rest0 (ds_strm s1)).
    { rewrite ESS. apply (dout_agree bsegs m mB L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m mB _ _ MUf1); [lia| lia| cbn [disjoint_from]; slia]. }
    assert (DI1 : DI Σ c s1 (spP L flush (firstn 72 (firstn 80 j0)) (skipn 88 j0) (firstn 8 j128)) mB).
    { apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c d _ m mB _ _ DI0 MU WM); [assumption| exact STK| assumption| | exact DOUT1| rewrite ESS; exact ROOM|].
      - split; [exists zp1, zp2, zp3, zresv; rewrite ESS; exact ZS| exact ST1].
      - unfold spP, deflA_saved. cbn [app]. exact FR. }
    zstep. if_cases KPD; zify_cond KPD; rewrite ?unsigned_lit in KPD by lia.
    +
      assert (P0 : ds_pending d = 0) by lia.
      specialize (KRK ltac:(lia) P0). specialize (KB0 ltac:(lia) P0). clear KP KBUF.
      assert (C_DISP : forall (a10 a13 a14 : word), ~ rank_err d flush ->
        evt bsegs Q (MS (mkR y1 (wz (sp + -256)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 a10 (wz flush) (wz (dl_S L)) a13 a14 y15 y16 y17 y18
                         (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31)
                    F (wz ZA_DEFL_DISP) fc None mB (seg_rom bsegs))).
      { intros a10 a13 a14 NR. specialize (KB0 NR). unfold DKB in KB0. eapply KB0. exact DI1. }
      zstep. if_cases KAI; zify_cond KAI; rewrite ?unsigned_lit in KAI by lia.
      *
        assert (HLF : ds_last_flush d = -2 \/ ds_last_flush d = -1 \/ ds_last_flush d = 0 \/ ds_last_flush d = 1 \/ ds_last_flush d = 2
                      \/ ds_last_flush d = 3 \/ ds_last_flush d = 4 \/ ds_last_flush d = 5) by lia.
        destruct HFL as [F0|[F4|[F5|F3]]].
        -- rewrite F0 in C_DISP, DI1, Es1, FR, KRK |- *.
           destruct HLF as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E; do 2 zstep; zstep; closed_br; do 6 zstep; zstep; closed_br; zstep; zstep; closed_br; do 7 zstep; zstep; if_cases KR.

           1,3: clear KR; apply C_DISP; unfold rank_err, RANK; rewrite E; cbn; lia.
           1,2: exfalso; revert KR; vm_compute; intros KR; discriminate KR.
           1,3,5,7,9,11: exfalso; revert KR; vm_compute; intros KR; discriminate KR.
           all: clear KR; eapply (defl_buferrG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q s1 0x87edc F fc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                               [CB 72 (firstn 72 (firstn 80 j0)); C8 (wz (gsh (dl_As L + 76))); C8 (wz (dl_As L + 76)); CB 16 (skipn 88 j0); C8 (wz (gsh (dl_S L + 8))); C8 (wz (dl_S L + 8)); C8 (wz 0); CB 8 (firstn 8 j128); C8 (wz (gsh (dl_As L + 40)))]);
                [right; right; reflexivity| exact DI1| reflexivity| apply KRK; unfold rank_err, RANK, Z_FINISH; rewrite E; cbn; lia].
        -- rewrite F4 in C_DISP, DI1, Es1, FR, KRK |- *.
           destruct HLF as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E; do 2 zstep; zstep; closed_br; do 6 zstep; zstep; closed_br; zstep; zstep; closed_br.
           all: apply C_DISP; unfold rank_err, Z_FINISH; lia.
        --
           rewrite F5 in C_DISP, DI1, Es1, FR, KRK |- *.
           destruct HLF as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E; do 2 zstep; zstep; closed_br; do 6 zstep; zstep; closed_br; zstep; zstep; closed_br; do 7 zstep; zstep; if_cases KR.
           all: first [ exfalso; revert KR; vm_compute; intros KR; discriminate KR
                      | clear KR; apply C_DISP; unfold rank_err, RANK; rewrite E; cbn; lia
                      | clear KR; eapply (defl_buferrG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q s1 0x87edc F fc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                               [CB 72 (firstn 72 (firstn 80 j0)); C8 (wz (gsh (dl_As L + 76))); C8 (wz (dl_As L + 76)); CB 16 (skipn 88 j0); C8 (wz (gsh (dl_S L + 8))); C8 (wz (dl_S L + 8)); C8 (wz 5); CB 8 (firstn 8 j128); C8 (wz (gsh (dl_As L + 40)))]);
                          [right; right; reflexivity| exact DI1| reflexivity| apply KRK; unfold rank_err, RANK, Z_FINISH; rewrite E; cbn; lia] ].
        --
           rewrite F3 in C_DISP, DI1, Es1, FR, KRK |- *.
           destruct HLF as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E; do 2 zstep; zstep; closed_br; do 6 zstep; zstep; closed_br; zstep; zstep; closed_br; do 7 zstep; zstep; if_cases KR.
           all: first [ exfalso; revert KR; vm_compute; intros KR; discriminate KR
                      | clear KR; apply C_DISP; unfold rank_err, RANK; rewrite E; cbn; lia
                      | clear KR; eapply (defl_buferrG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q s1 0x87edc F fc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                               [CB 72 (firstn 72 (firstn 80 j0)); C8 (wz (gsh (dl_As L + 76))); C8 (wz (dl_As L + 76)); CB 16 (skipn 88 j0); C8 (wz (gsh (dl_S L + 8))); C8 (wz (dl_S L + 8)); C8 (wz 3); CB 8 (firstn 8 j128); C8 (wz (gsh (dl_As L + 40)))]);
                          [right; right; reflexivity| exact DI1| reflexivity| apply KRK; unfold rank_err, RANK, Z_FINISH; rewrite E; cbn; lia] ].
      * apply C_DISP. unfold rank_err. lia.
    +
      zstep. zstep.
      specialize (KP ltac:(lia) ltac:(lia)). unfold DKP1G in KP. eapply KP. exact DI1.
Qed.

Lemma defl_lfG : forall Σ c (Q : machine_state -> Prop) (X : deflate_state) F fc
    (y1 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word) (spc rest : list cell) (m : mem),
  DI Σ c X spc m -> cells_size spc = 152%nat ->
  rw_cells bsegs m (bv_unsigned (r_sp r) + -176) (C8 (wz (dl_As L + 76)) :: rest) ->
  DKE RT Σ0 L rest0 lo r me Σ c Q (wz 0) (set_last_flush X (-1)) ->
  evt bsegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -256)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21
                   y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F (wz ZA_DEFL_LF) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros DI0 SZ FR80 HK.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zs _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzs.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl bsegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUf1.
  pose proof DR as [ZS ST]. pose proof ST as ST0. open_DST ST. open_A GA. clear LAY0 || idtac.
  pose proof (unbox _ ROOM) as RM0.
  clear FR. unfold ZA_DEFL_LF. zhide.
  zstep. zstep. zstep. zs. name_mem mB.
  tr_groupsA MUf1.
  eapply HK; [| exact SZ].
  apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m mB _ _ DI0 MU WM); [assumption| exact STK| assumption| | | |].
  - split; [destruct ZS as (zp1 & zp2 & zp3 & zresv & ZS); exists zp1, zp2, zp3, zresv; exact ZS|].
    constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
               | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY].
  - apply (dout_agree bsegs m mB L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m mB _ _ MUf1); [lia| lia| cbn [disjoint_from]; slia].
  - exact ROOM.
  - destruct DI0 as (_ & _ & _ & FR & _). apply (rw_cells_agree bsegs m mB _ _ FR). pose proof (rw_cells_bound bsegs m _ _ FR) as B. rewrite cells_size_app, SZ in B |- *.
    change (cells_size (deflA_saved r)) with 104%nat in B |- *.
    apply (agree_iv_of_munch _ m mB _ _ MUf1); [lia| lia| cbn [disjoint_from]; lia].
Qed.

Lemma defl_pend2G : forall Σ c (Q : machine_state -> Prop) (X' : deflate_state) F fc
    (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y25 y26 y27 y28 y29 y30 y31 : word) (j0 j88 j128 : list byte) (m : mem),
  DI Σ c X' (spP L flush j0 j88 j128) m -> 0 <= cs_avail_out (ds_strm X') < 2^31 ->
  (cs_avail_out (ds_strm X') <> 0 -> DKB RT Σ0 L flush rest0 lo r me Σ c Q X') ->
  (cs_avail_out (ds_strm X') = 0 -> DKE RT Σ0 L rest0 lo r me Σ c Q (wz 0) (set_last_flush X' (-1))) ->
  evt bsegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -256)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 y10 y11 y12 y13 y14 y15 y16 y17 y18
                   (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31)
               F (wz 0x87ca4) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros DI0 RAO KB KLF.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zS _ _ LAY) as SEPzS. unfold apart, sh_apart in SEPSs, SEPzS.
  pose proof (munch_refl (deflA_W L rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl bsegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X' _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof (rw_cells_app_r' m _ [CB 72 j0; C8 (wz (gsh (dl_As L + 76)))] _ FR) as FR80. cbn [cells_size csize Nat.add app Z.of_nat Pos.of_succ_nat Pos.succ] in FR80.
  replace (bv_unsigned (r_sp r) + -256 + 80) with (sp + -176) in FR80 by lia.
  pose proof FR as FR0. unfold spP, deflA_saved in FR. cbn [app] in FR.
  zhide.
  zstep. slT. zs. zstep. zstep.
  zstep. if_cases KAO; zify_cond KAO; rewrite ?unsigned_lit in KAO by lia.
  - specialize (KB ltac:(lia)). unfold DKB in KB. eapply KB. exact DI0.
  -
    zstep. zstep. sl. zstep.
    eapply (defl_lfG Σ c Q X'); [exact DI0| reflexivity| exact FR80| exact (KLF ltac:(lia))].
Qed.
End PENDG.
