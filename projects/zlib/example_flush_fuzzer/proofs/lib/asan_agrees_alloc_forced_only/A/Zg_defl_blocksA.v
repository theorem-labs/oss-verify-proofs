(* reloc-zl14c 8908a89e523488a7747e0e103ab7fc0b *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* reloc_lits: moved to the unpatched link (asan) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_defl_iface Z_defl_kitA Zg_defl_kitA.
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
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dinit_kit Zg_defl_ifaceA Zg_defl_armsA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma rw_cells_C8_to_CB8 : forall (m : word -> option byte) A pre (w : word) post,
  rw_cells asegs m A (pre ++ C8 w :: post) -> rw_cells asegs m A (pre ++ CB 8 (le8 w) :: post).
Proof.
  intros m A pre w post H. apply (rw_cells_recastG asegs m A _ _ H).
  - destruct H as [[W _] _]. apply cells_wf_app in W as [W1 [_ W2]]. apply cells_wf_app. split; [exact W1|]. split; [reflexivity| exact W2].
  - rewrite !cells_bytes_app. reflexivity.
Qed.

Lemma rw_cells_merge_CB3 : forall (m : word -> option byte) A pre (a b : nat) (x y : list byte) (w : word) post,
  rw_cells asegs m A (pre ++ CB a x :: C8 w :: CB b y :: post) ->
  rw_cells asegs m A (pre ++ CB (a + 8 + b) (x ++ le8 w ++ y) :: post).
Proof.
  intros m A pre a b x y w post H. apply (rw_cells_recastG asegs m A _ _ H).
  - destruct H as [[W _] _]. apply cells_wf_app in W as [W1 W2]. apply cells_wf_app. split; [exact W1|].
    cbn [cells_wf cell_wf] in W2 |- *. destruct W2 as (Lx & _ & Ly & Wp). split; [| exact Wp].
    rewrite !length_app, length_le8, Lx, Ly. lia.
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. rewrite <- !app_assoc. reflexivity.
Qed.

Section BLOCKSG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L rest0 lo r me.

Lemma defl_chainG : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  ds_status X = 113 -> DK90 RT Σ0 L flush rest0 lo r me Σ c Q X -> DKC RT Σ0 L flush rest0 lo r me Σ c Q X.
Proof.
  intros Σ c Q X ST113 K90. unfold DKC, DKG. intros F fc. intros until j152. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (munch_refl [(lo, sp)] m) as MUf.
  pose proof DR as [ZS ST]. pose proof (st_A _ _ _ _ _ _ ST) as GA. open_A GA.
  pose proof (unbox _ ROOM) as RM0.
  assert (RST' : - 2^31 <= ds_status X < 2^31) by lia.
  unfold spF, deflA_saved in FR. cbn [app] in FR.
  zhide. rewrite ST113 in *.
  zstep. zstep. zs. zs. zstep. closed_br. zstep. zstep. closed_br.
  zstep. zstep. slT. zstep. zs. zstep. zstep. closed_br. zstep. zstep. closed_br. zstep. zstep. zstep. closed_br. name_mem mC.
  unfold DK90, DKG in K90. eapply (K90 _ F fc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j128 j136 (le8 (wz (dl_As L + 56)))).
  apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m mC _ _ DI0 MU WM); [assumption| exact STK| assumption| | | exact ROOM|].
  - apply (DREP_agree haI asegs m mC L X DR).
    + eapply (ag_blocks_munch haI); [exact LAY| exact MUf| | | | |]; cbn [disjoint_from]; slia.
    + apply (agree_iv_of_munch _ m mC _ _ MUf); [lia| lia| cbn [disjoint_from]; slia].
  - apply (dout_agree asegs m mC L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m mC _ _ MUf); [lia| lia| cbn [disjoint_from]; slia].
  - unfold spF, deflA_saved. cbn [app].
    apply (rw_cells_C8_to_CB8 mC _ [CB 96 _; C8 (wz (gsh (dl_S L + 8))); C8 (wz (dl_S L + 8)); C8 (wz (gsh (dl_As L + 76))); C8 (wz (dl_As L)); CB 8 j128; CB 8 j136;
                                     C8 (wz (dl_S L + 24))]). cbn [app].
    apply (rw_cells_merge_CB3 mC _ [] 32 56). cbn [app]. exact FR.
Qed.

Lemma defl_blk90G : forall Σ c (Q : machine_state -> Prop) (X : deflate_state) (x10 : word),
  0 <= cs_avail_in (ds_strm X) < 2^31 ->
  (cs_avail_in (ds_strm X) <> 0 -> forall y10, DKG RT Σ0 L flush rest0 lo r me 0x89888 Σ c Q y10 X) ->
  (cs_avail_in (ds_strm X) = 0 -> DK98 RT Σ0 L flush rest0 lo r me Σ c Q X) ->
  DKG RT Σ0 L flush rest0 lo r me ZA_DEFL_B90 Σ c Q x10 X.
Proof.
  intros Σ c Q X x10 RAI KRUN K98. unfold DKG. intros F fc. intros until j152. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS.
  unfold spF, deflA_saved in FR. cbn [app] in FR. unfold ZA_DEFL_B90.
  zhide.
  zstep. zstep. sl. zstep. zs. zstep. if_cases KAI; zify_cond KAI; rewrite ?unsigned_lit in KAI by lia.
  - unfold DKG in KRUN. eapply (KRUN ltac:(lia)). exact DI0.
  - unfold DK98, DKG in K98. eapply (K98 ltac:(lia)). exact DI0.
Qed.

Lemma defl_blk98G : forall Σ c (Q : machine_state -> Prop) (X : deflate_state) (x10 : word),
  cs_avail_in (ds_strm X) = 0 -> 0 <= ds_lookahead X < 2^31 -> 0 <= ds_status X < 1000 ->
  (negb (ds_lookahead X =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (ds_status X =? FINISH_STATE)) = true -> forall y10, DKG RT Σ0 L flush rest0 lo r me 0x89888 Σ c Q y10 X) ->
  (negb (ds_lookahead X =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (ds_status X =? FINISH_STATE)) = false -> flush = 0 -> DKE RT Σ0 L rest0 lo r me Σ c Q (wz 0) X) ->
  (negb (ds_lookahead X =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (ds_status X =? FINISH_STATE)) = false -> flush <> 0 -> DKF RT Σ0 L flush rest0 lo r me Σ c Q X) ->
  DKG RT Σ0 L flush rest0 lo r me ZA_DEFL_B98 Σ c Q x10 X.
Proof.
  intros Σ c Q X x10 AI0 RLA RST KRUN KOK KFIN. unfold DKG. intros F fc. intros until j152. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof CTX as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HFL _ _]. unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK in HFL.
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L rest0 lo r) m) as MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m DI0) as AM.
  pose proof DR as [ZS ST]. pose proof (st_A _ _ _ _ _ _ ST) as GA. open_A GA.
  assert (RST' : - 2^31 <= ds_status X < 2^31) by lia. assert (RLA' : - 2^31 <= ds_lookahead X < 2^31) by lia.
  unfold spF, deflA_saved in FR. cbn [app] in FR. unfold ZA_DEFL_B98, Z_NO_FLUSH, FINISH_STATE in *.
  zhide.
  zstep. ck3. sl. zs. zstep. if_cases KLA; zify_cond KLA; rewrite ?unsigned_lit in KLA by lia.
  -
    replace (ds_lookahead X =? 0) with true in * by (symmetry; apply Z.eqb_eq; lia). cbn [negb orb] in *.
    zstep. if_cases KF0; zify_cond KF0; rewrite ?unsigned_lit in KF0 by lia.
    + assert (F0 : flush = 0) by lia. replace (flush =? 0) with true in * by (symmetry; apply Z.eqb_eq; lia). cbn [negb andb] in *.
      zstep. zstep. unfold DKE in KOK. eapply (KOK eq_refl F0) with (spc := spF L flush j0 j128 j136 j152); [| reflexivity].
      exact DI0.
    + assert (F4 : flush <> 0) by lia. replace (flush =? 0) with false in * by (symmetry; apply Z.eqb_neq; lia). cbn [negb andb] in *.
      zstep. zstep. slT. zstep. zs. zstep. zstep. if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia.
      * replace (ds_status X =? 666) with false in * by (symmetry; apply Z.eqb_neq; lia). cbn [negb] in *.
        unfold DKG in KRUN. eapply (KRUN eq_refl). exact DI0.
      * replace (ds_status X =? 666) with true in * by (symmetry; apply Z.eqb_eq; lia). cbn [negb] in *.
        zstep. unfold DKF, DKG in KFIN. eapply (KFIN eq_refl F4). exact DI0.
  - replace (ds_lookahead X =? 0) with false in * by (symmetry; apply Z.eqb_neq; lia). cbn [negb orb] in *.
    unfold DKG in KRUN. eapply (KRUN eq_refl). exact DI0.
Qed.

Definition DKSLG (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : bv 32) (y5 y6 y7 y8 y9 y13 y14 y15 y16 y17 y19 y20 y22 y23 y24 y25 y28 y29 y30 y31 : word) (j0 j128 j136 j152 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128 j136 j152) m ->
    evt asegs Q (MS (mkR (wz 0x8994c) (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz (dl_As L)) (wz flush) (wz ZA_DEFLATE_SLOW)
                         y13 y14 y15 y16 y17 (wz SHB) y19 y20 (wz (dl_As L + 76)) y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz ZA_DEFLATE_SLOW) fc None m (seg_rom asegs)).

Definition DKSTG (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : bv 32) (y5 y6 y7 y8 y9 y12 y13 y14 y15 y16 y17 y19 y20 y22 y23 y24 y25 y28 y29 y30 y31 : word) (j0 j128 j136 j152 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128 j136 j152) m ->
    evt asegs Q (MS (mkR (wz 0x898e0) (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz (dl_As L)) (wz flush) y12
                         y13 y14 y15 y16 y17 (wz SHB) y19 y20 (wz (dl_As L + 76)) y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz ZA_DEFLATE_STORED) fc None m (seg_rom asegs)).

Definition DKSRG (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X1 : deflate_state) (b : block_state) : Prop :=
  forall (F : bvmap 5 word) (fc : bv 32) (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y19 y20 y22 y23 y24 y25 y28 y29 y30 y31 : word) (j0 j128 j136 j152 : list byte) (m : mem),
    DI Σ c X1 (spF L flush j0 j128 j136 j152) m ->
    evt asegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz (bs_code b)) y11 y12
                         y13 y14 y15 y16 y17 (wz SHB) y19 y20 (wz (dl_As L + 76)) y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz 0x8994c) fc None m (seg_rom asegs)).

Definition DKSTRG (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X1 : deflate_state) (b : block_state) : Prop :=
  forall (F : bvmap 5 word) (fc : bv 32) (y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y19 y20 y22 y23 y24 y25 y28 y29 y30 y31 : word) (j0 j128 j136 j152 : list byte) (m : mem),
    DI Σ c X1 (spF L flush j0 j128 j136 j152) m ->
    evt asegs Q (MS (mkR (wz 0x898e0) (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz (bs_code b)) y11 y12
                         y13 y14 y15 y16 y17 (wz SHB) y19 y20 (wz (dl_As L + 76)) y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz 0x898e0) fc None m (seg_rom asegs)).

Definition DKFP3G (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : bv 32) (y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y19 y20 y22 y23 y24 y25 y28 y29 y30 y31 : word) (j0 j128 j136 j152 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128 j136 j152) m ->
    evt asegs Q (MS (mkR (wz 0x89ed8) (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz (dl_S L)) y11 y12 y13 y14 y15 y16 y17 (wz SHB)
                         y19 y20 (wz (dl_As L + 76)) y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz ZA_FLUSH_PENDING) fc None m (seg_rom asegs)).

Definition DKFR3G (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : bv 32) (y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y22 y23 y24 y25 y28 y29 y30 y31 : word) (j0 j128 j136 j152 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128 j136 j152) m ->
    evt asegs Q (MS (mkR (wz 0x89ed8) (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 (wz SHB)
                         y19 y20 (wz (dl_As L + 76)) y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz 0x89ed8) fc None m (seg_rom asegs)).

Definition blk2G (X1 : deflate_state) (b : block_state) : deflate_state :=
  if block_state_eqb b finish_started || block_state_eqb b finish_done then set_status X1 FINISH_STATE else X1.

Lemma defl_storedretG : forall Σ c (Q : machine_state -> Prop) (X1 : deflate_state) (b : block_state), DKSRG Σ c Q X1 b -> DKSTRG Σ c Q X1 b.
Proof.
  intros Σ c Q X1 b K. unfold DKSTRG. intros F fc. intros until j152. intros m DI0.
  zstep. unfold DKSRG in K. eapply K. exact DI0.
Qed.

Lemma defl_run2G : forall Σ c (Q : machine_state -> Prop) (X1 : deflate_state) (b : block_state),
  0 <= cs_avail_out (ds_strm X1) < 2^31 ->
  (b = need_more \/ b = finish_started -> cs_avail_out (ds_strm X1) = 0 -> DKE RT Σ0 L rest0 lo r me Σ c Q (wz 0) (set_last_flush (blk2G X1 b) (-1))) ->
  (b = need_more \/ b = finish_started -> cs_avail_out (ds_strm X1) <> 0 -> DKE RT Σ0 L rest0 lo r me Σ c Q (wz 0) (blk2G X1 b)) ->
  (b = finish_done -> DKF RT Σ0 L flush rest0 lo r me Σ c Q (blk2G X1 b)) ->
  (b = block_done -> flush = 5 /\ DKFP3G Σ c Q X1) ->
  DKSRG Σ c Q X1 b.
Proof.
  intros Σ c Q X1 b RAO KLF KOK KFD KBD. unfold DKSRG. intros F fc. intros until j152. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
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
    rw_cells asegs mB (sp + -336) (spF L flush j0 j128 j136 j152 ++ deflA_saved r) ->
    rw_cells asegs mB (dl_S L) (zs_call_cells haI L (ds_strm X1) zp1 zp2 zp3 zresv) ->
    rw_cells asegs mB (dl_As L) (dsA_cells L (blk2G X1 b) hA1 hA2 hA3 hA4 hA5) ->
    DI Σ c (blk2G X1 b) (spF L flush j0 j128 j136 j152) mB).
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

  assert (C_4F0 : forall (a1 a12 a13 a14 a15 : word) (mB : mem), b = need_more \/ b = finish_started ->
    DI Σ c (blk2G X1 b) (spF L flush j0 j128 j136 j152) mB ->
    evt asegs Q (MS (mkR a1 (wz (sp + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz (bs_code b)) (wz flush) a12
                         a13 a14 a15 y16 y17 (wz SHB) y19 y20 (wz (dl_As L + 76)) y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                F (wz 0x89988) fc None mB (seg_rom asegs))).
  { intros a1 a12 a13 a14 a15 mB HB DIB.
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
      zstep. zstep. unfold DKE in KOK. eapply (KOK HB ltac:(lia)) with (spc := spF L flush j0 j128 j136 j152); [exact DIB| reflexivity].
    -
      zstep. zstep. slT. zstep. zstep. zs. name_mem m4.
      unfold DKE in KLF. eapply (KLF HB ltac:(lia)) with (spc := spF L flush j0 j128 j136 j152); [| reflexivity].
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
    destruct (KBD eq_refl) as [F5 KFP3].
    zstep. zstep. zstep. zstep. zstep. closed_br. zstep. closed_br. zstep. zstep. closed_br.
    zstep. zstep. brT. zstep. zstep.
    unfold DKFP3G in KFP3. eapply KFP3.
    apply (FIN m MU WM); [assumption| exact STK| assumption| exact MUg| exact FR| exact ZS| unfold blk2G, dsA_cells; cbn [block_state_eqb orb]; exact GA].
  -
    zstep. zstep. zstep. zstep. zstep. closed_br. zstep. zstep. sl. zstep. zstep. zs. name_mem mB. zstep. closed_br.
    apply C_4F0; [right; reflexivity|].
    apply (FIN mB MU WM); [assumption| exact STK| assumption| exact MUg| exact FR| exact ZS| unfold blk2G, dsA_cells, FINISH_STATE; cbn [block_state_eqb orb]; dsred; close_cells GA].
  -
    zstep. zstep. zstep. zstep. zstep. closed_br. zstep. zstep. sl. zstep. zstep. zs. name_mem mB. zstep. closed_br. zstep. zstep. closed_br. zstep. closed_br.
    unfold DKF, DKG in KFD. eapply (KFD eq_refl).
    apply (FIN mB MU WM); [assumption| exact STK| assumption| exact MUg| exact FR| exact ZS| unfold blk2G, dsA_cells, FINISH_STATE; cbn [block_state_eqb orb]; dsred; close_cells GA].
Qed.

Lemma defl_bdretG : forall Σ c (Q : machine_state -> Prop) (X2 : deflate_state),
  0 <= cs_avail_out (ds_strm X2) < 2^31 ->
  (cs_avail_out (ds_strm X2) = 0 -> DKE RT Σ0 L rest0 lo r me Σ c Q (wz 0) (set_last_flush X2 (-1))) ->
  (cs_avail_out (ds_strm X2) <> 0 -> DKF RT Σ0 L flush rest0 lo r me Σ c Q X2) ->
  DKFR3G Σ c Q X2.
Proof.
  intros Σ c Q X2 RAO KLF KF. unfold DKFR3G. intros F fc. intros until j152. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zs _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzs.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X2 _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUg.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof ST as ST0. open_DST ST. open_A GA.
  pose proof (unbox _ ROOM) as RM0.
  unfold spF, deflA_saved in FR. cbn [app] in FR.
  zhide.
  zstep. zstep. sl. zs. zstep. zstep. zstep. if_cases KA; zify_cond KA; rewrite ?unsigned_lit in KA by lia.
  -
    zstep. zstep. sl. zstep. zstep. zs. name_mem m4.
    unfold DKE in KLF. eapply (KLF ltac:(lia)) with (spc := spF L flush j0 j128 j136 j152); [| reflexivity].
    apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X2 _ m m4 _ _ DI0 MU WM); [assumption| exact STK| assumption| | | |].
    + split; [exists zp1, zp2, zp3, zresv; dsred; exact ZS|].
      tr_groupsA MUg.
      constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0].
    + dsred. apply (dout_agree asegs m m4 L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m m4 _ _ MUg); [lia| lia| cbn [disjoint_from]; slia].
    + dsred. exact ROOM.
    + unfold spF, deflA_saved. cbn [app]. exact FR.
  -
    unfold DKF, DKG in KF. eapply (KF ltac:(lia)). exact DI0.
Qed.

Definition DKFFG (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X1 : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : bv 32) (y1 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y22 y23 y24 y25 y28 y29 y30 y31 : word) (j0 j128 j136 j152 : list byte) (m : mem),
    DI Σ c X1 (spF L flush j0 j128 j136 j152) m ->
    evt asegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 y11 y12
                         y13 y14 y15 y16 y17 (wz SHB) y19 y20 (wz (dl_As L + 76)) y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz 0x89d84) fc None m (seg_rom asegs)).

Lemma defl_run2G3 : forall Σ c (Q : machine_state -> Prop) (X1 : deflate_state) (b : block_state),
  0 <= cs_avail_out (ds_strm X1) < 2^31 ->
  (b = need_more \/ b = finish_started -> cs_avail_out (ds_strm X1) = 0 -> DKE RT Σ0 L rest0 lo r me Σ c Q (wz 0) (set_last_flush (blk2G X1 b) (-1))) ->
  (b = need_more \/ b = finish_started -> cs_avail_out (ds_strm X1) <> 0 -> DKE RT Σ0 L rest0 lo r me Σ c Q (wz 0) (blk2G X1 b)) ->
  (b = finish_done -> DKF RT Σ0 L flush rest0 lo r me Σ c Q (blk2G X1 b)) ->
  (b = block_done -> (flush = 5 /\ DKFP3G Σ c Q X1) \/ (flush = 3 /\ DKFFG Σ c Q X1)) ->
  DKSRG Σ c Q X1 b.
Proof.
  intros Σ c Q X1 b RAO KLF KOK KFD KBD. unfold DKSRG. intros F fc. intros until j152. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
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
    rw_cells asegs mB (sp + -336) (spF L flush j0 j128 j136 j152 ++ deflA_saved r) ->
    rw_cells asegs mB (dl_S L) (zs_call_cells haI L (ds_strm X1) zp1 zp2 zp3 zresv) ->
    rw_cells asegs mB (dl_As L) (dsA_cells L (blk2G X1 b) hA1 hA2 hA3 hA4 hA5) ->
    DI Σ c (blk2G X1 b) (spF L flush j0 j128 j136 j152) mB).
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

  assert (C_4F0 : forall (a1 a12 a13 a14 a15 : word) (mB : mem), b = need_more \/ b = finish_started ->
    DI Σ c (blk2G X1 b) (spF L flush j0 j128 j136 j152) mB ->
    evt asegs Q (MS (mkR a1 (wz (sp + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz (bs_code b)) (wz flush) a12
                         a13 a14 a15 y16 y17 (wz SHB) y19 y20 (wz (dl_As L + 76)) y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                F (wz 0x89988) fc None mB (seg_rom asegs))).
  { intros a1 a12 a13 a14 a15 mB HB DIB.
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
      zstep. zstep. unfold DKE in KOK. eapply (KOK HB ltac:(lia)) with (spc := spF L flush j0 j128 j136 j152); [exact DIB| reflexivity].
    -
      zstep. zstep. slT. zstep. zstep. zs. name_mem m4.
      unfold DKE in KLF. eapply (KLF HB ltac:(lia)) with (spc := spF L flush j0 j128 j136 j152); [| reflexivity].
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
    destruct (KBD eq_refl) as [[F5 KFP3]|[F3 KFF]].
    2: { zstep. zstep. zstep. zstep. zstep. closed_br. zstep. closed_br. zstep. zstep. closed_br.
         zstep. zstep. brF. zstep. zstep. brT.
         unfold DKFFG in KFF. eapply KFF.
         apply (FIN m MU WM); [assumption| exact STK| assumption| exact MUg| exact FR| exact ZS| unfold blk2G, dsA_cells; cbn [block_state_eqb orb]; exact GA]. }
    zstep. zstep. zstep. zstep. zstep. closed_br. zstep. closed_br. zstep. zstep. closed_br.
    zstep. zstep. brT. zstep. zstep.
    unfold DKFP3G in KFP3. eapply KFP3.
    apply (FIN m MU WM); [assumption| exact STK| assumption| exact MUg| exact FR| exact ZS| unfold blk2G, dsA_cells; cbn [block_state_eqb orb]; exact GA].
  -
    zstep. zstep. zstep. zstep. zstep. closed_br. zstep. zstep. sl. zstep. zstep. zs. name_mem mB. zstep. closed_br.
    apply C_4F0; [right; reflexivity|].
    apply (FIN mB MU WM); [assumption| exact STK| assumption| exact MUg| exact FR| exact ZS| unfold blk2G, dsA_cells, FINISH_STATE; cbn [block_state_eqb orb]; dsred; close_cells GA].
  -
    zstep. zstep. zstep. zstep. zstep. closed_br. zstep. zstep. sl. zstep. zstep. zs. name_mem mB. zstep. closed_br. zstep. zstep. closed_br. zstep. closed_br.
    unfold DKF, DKG in KFD. eapply (KFD eq_refl).
    apply (FIN mB MU WM); [assumption| exact STK| assumption| exact MUg| exact FR| exact ZS| unfold blk2G, dsA_cells, FINISH_STATE; cbn [block_state_eqb orb]; dsred; close_cells GA].
Qed.

End BLOCKSG.
