(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dinit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 227 of its 245 lines of code are new or changed and 1719 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_ubsan_halts_any_exit/B/Zg_defl_kitA.v of this fuzz target, with its module paths changed; 1 of its 245 lines of code is new or changed and 1 line of the source is left out. *)
                                                  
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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_defl_iface Z_defl_kitA.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Lemma ro_cells_pick : forall (m : mem) A cs pre c post, ro_cells bsegs m A cs -> cs = pre ++ c :: post ->
  ro_cells bsegs m (A + Z.of_nat (cells_size pre)) [c].
Proof.
  intros m A cs pre c post H ->. unfold ro_cells, cells_at in H |- *.
  rewrite cells_wf_app, cells_bytes_app, bytes_at_app in H. destruct H as ((W1 & W2) & (B1 & B2)).
  rewrite (cells_bytes_length pre W1) in B2. change (c :: post) with ([c] ++ post) in W2, B2.
  rewrite cells_wf_app in W2. rewrite cells_bytes_app, bytes_at_app in B2. destruct W2 as [W2 _]. destruct B2 as [B2 _].
  split; [exact W2| exact B2].
Qed.

Definition ZA_CFG_TABLE : Z := 0xc8760.

Lemma cfgA_cell_lib : forall (m : mem) lv, LIB_A m -> 4 <= lv <= 9 -> ro_cells bsegs m (ZA_CFG_TABLE + lv * 16 + 8) [C8 (wz ZA_DEFLATE_SLOW)].
Proof.
  intros m lv LB H. pose proof (LIB_A_configuration_table m LB) as T. unfold ZA_CFG_TABLE, ZA_DEFLATE_SLOW.
  assert (C : lv = 4 \/ lv = 5 \/ lv = 6 \/ lv = 7 \/ lv = 8 \/ lv = 9) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> | ->]]]]].
  - exact (ro_cells_pick m 0xc8760 _ (firstn 24 LIBC_configuration_table) _ (skipn 25 LIBC_configuration_table) T eq_refl).
  - exact (ro_cells_pick m 0xc8760 _ (firstn 29 LIBC_configuration_table) _ (skipn 30 LIBC_configuration_table) T eq_refl).
  - exact (ro_cells_pick m 0xc8760 _ (firstn 34 LIBC_configuration_table) _ (skipn 35 LIBC_configuration_table) T eq_refl).
  - exact (ro_cells_pick m 0xc8760 _ (firstn 39 LIBC_configuration_table) _ (skipn 40 LIBC_configuration_table) T eq_refl).
  - exact (ro_cells_pick m 0xc8760 _ (firstn 44 LIBC_configuration_table) _ (skipn 45 LIBC_configuration_table) T eq_refl).
  - exact (ro_cells_pick m 0xc8760 _ (firstn 49 LIBC_configuration_table) _ (skipn 50 LIBC_configuration_table) T eq_refl).
Qed.

Section KITG.
Variable RT : rt_sig.

Record defl_ctxG (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) : Prop := mkDctxG {
  dg_lo : lo + ZA_DEFL_STACK <= bv_unsigned (r_sp r);
  dg_sp16 : bv_unsigned (r_sp r) mod 16 = 0;
  dg_top : bv_unsigned (r_sp r) + 16 <= USTACK_TOP;
  dg_los : 0x7fff7f800000 <= lo;
  dg_lay : dlay_okA haI L;
  dg_bel : dlay_below L lo (bv_unsigned (r_sp r));
  dg_io : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo (bv_unsigned (r_sp r));
  dg_din : din bsegs me L inp;
  dg_low : rt_sp0 RT Σ0 - STACK_WIN <= lo;
  dg_sp0 : bv_unsigned (r_sp r) <= rt_ceil RT Σ0;
  dg_live : forall c, In c (dchunks L) -> In c (rt_live RT Σ0);
  dg_frame : shome (rt_live RT Σ0) (rt_frames RT Σ0) (dchunks L) (dl_S L);
  dg_frames : (length (rt_frames RT Σ0) + ZA_FRAMES <= FRAMES_MAX)%nat;
  dg_inch : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 (bv_unsigned (r_sp r)) (dl_NI L) (zlength inp);
  dg_outch : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0));
  dg_fl : 0 <= flush <= Z_BLOCK;
  dg_credit : 0 <= rt_credit RT Σ0;
  dg_tp : r_tp r = wz TP_A }.

Section CTXG.
Variables (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : fcsr0) (me : mem).
Let fbw : word := wz (bv_unsigned (r_sp r) + -256).
Let DI := DINVA RT Σ0 L rest0 lo r me.
Hypothesis AF : art_facts RT.
Hypothesis CTX : defl_ctxG Σ0 L flush inp rest0 lo r me.

Lemma ctx_geomG :
  lo + 0x10800 <= bv_unsigned (r_sp r) /\ bv_unsigned (r_sp r) + 16 <= 2^47 /\ 0x7fff7f800000 <= lo
  /\ dlay_okA haI L /\ dlay_below L lo (bv_unsigned (r_sp r)) /\ dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo (bv_unsigned (r_sp r)).
Proof using CTX.
  destruct CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC FL CR TP]. unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [exact LAY|]. split; [exact BEL| exact IO].
Qed.

Lemma defl_dinG : forall m, rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (deflA_W L rest0 lo r) me m -> din bsegs m L inp.
Proof using CTX.
  intros m PR. destruct CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC FL CR TP].
  pose proof BEL as B0. below_openA B0. unfold USTACK_TOP in TOP.
  (* gzio (io_in): with no input the input's bytes are an empty interval *)
  destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ].
  { apply (din_agree bsegs me m L inp DIN). intros a Ha. unfold zlength in Z0. lia. }
  assert (Pn : 0 < zlength inp) by (unfold zlength in *; lia).
  pose proof (io_ni _ _ _ _ _ _ IO Pn) as IOi. pose proof (io_no _ _ _ _ _ _ IO) as IOo. unfold zlength in *.
  destruct INC as [E|[(p & k & INp & P1 & P2)|(K1 & K2 & _)]]; [exfalso; rewrite E in Pn; cbn in Pn; lia| |];
    (apply (din_agree bsegs me m L inp DIN); intros a Ha; unfold zlength in *; unfold wa; apply PR;
     [| rewrite unsigned_lit by lia; unfold deflA_W, slow_W; cbn [outside];
        pose proof (io_io _ _ _ _ _ _ IO Pn) as J0; pose proof (io_is _ _ _ _ _ _ IO Pn) as J1;
        pose proof (io_iw _ _ _ _ _ _ IO Pn) as J2; pose proof (io_ip _ _ _ _ _ _ IO Pn) as J3;
        pose proof (io_ih _ _ _ _ _ _ IO Pn) as J4; pose proof (io_ib _ _ _ _ _ _ IO Pn) as J5;
        pose proof (io_iS _ _ _ _ _ _ IO Pn) as J6; unfold apart, io_low in *; repeat split; lia]).
  - right; right; left. exists p, k. split; [exact INp|]. rewrite unsigned_lit by lia. lia.
  - left. rewrite unsigned_lit by lia. lia.
Qed.

Lemma deflG_W_client : forall Σ c, za_same RT Σ0 Σ c -> wclient (deflA_W L rest0 lo r) (rt_live RT Σ) (rt_frames RT Σ) lo.
Proof using CTX.
  intros Σ c (LVe & FRe & SPe & _). destruct CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV HOME FRS INC OUC FL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. pose proof BEL as B0. below_openA B0. pose proof IO as I0. io_openA I0. unfold zlength in *.
  unfold deflA_W, slow_W. rewrite LVe, FRe.
  apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia|].
  apply wclient_cons; [intros x Hx; home_ac|].
  apply wclient_cons; [intros x Hx; right; right; left; exists (dl_As L), 5968; split; [apply LV; do 4 right; left; reflexivity| lia]|].
  apply wclient_cons; [intros x Hx; right; right; left; exists (dl_Aw L), 65536; split; [apply LV; do 3 right; left; reflexivity| lia]|].
  apply wclient_cons; [intros x Hx; right; right; left; exists (dl_Ap L), 65536; split; [apply LV; do 2 right; left; reflexivity| lia]|].
  apply wclient_cons; [intros x Hx; right; right; left; exists (dl_Ah L), 65536; split; [apply LV; right; left; reflexivity| lia]|].
  apply wclient_cons; [intros x Hx; right; right; left; exists (dl_Ab L), 65536; split; [apply LV; left; reflexivity| lia]|].
  apply wclient_cons; [| apply wclient_nil].
  intros x Hx. destruct OUC as [E|(p & kk & INp & P1 & P2)]; [rewrite E in Hx; cbn in Hx; lia|].
  right; right; left. exists p, kk. split; [exact INp| lia].
Qed.

Lemma deflG_W_lib : forall x, in_ranges LIB_FP x -> outside (deflA_W L rest0 lo r) x.
Proof using CTX.
  intros x Hx. pose proof (LIB_FP_range x Hx) as R. destruct CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC FL CR TP].
  destruct (la_s _ _ LAY) as (_ & _ & _ & Hs). destruct (la_w _ _ LAY) as (_ & _ & _ & Hw). destruct (la_p _ _ LAY) as (_ & _ & _ & Hp).
  destruct (la_h _ _ LAY) as (_ & _ & _ & Hh). destruct (la_b _ _ LAY) as (_ & _ & _ & Hb). destruct (la_S _ _ LAY) as (_ & _ & _ & HS).
  pose proof (io_img _ _ _ _ _ _ IO) as Ho. cbn [di_top haI] in Hs, Hw, Hp, Hh, Hb, HS, Ho.
  unfold deflA_W, slow_W. cbn [outside]. unfold SEGTOP_A, ZA_SEGTOP in *. repeat split; lia.
Qed.

Lemma deflG_W_zsh : forall x, shad (dl_S L) <= x < shad (dl_S L) + 14 -> outside (deflA_W L rest0 lo r) x.
Proof using CTX.
  intros x Hx. destruct CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC FL CR TP].
  pose proof (la_zs _ _ LAY) as Z1. pose proof (la_zw _ _ LAY) as Z2. pose proof (la_zp _ _ LAY) as Z3. pose proof (la_zh _ _ LAY) as Z4.
  pose proof (la_zb _ _ LAY) as Z5. pose proof (la_zS _ _ LAY) as Z6. pose proof (io_zo _ _ _ _ _ _ IO) as Z7. unfold sh_apart in Z1, Z2, Z3, Z4, Z5, Z6, Z7.
  pose proof (dlayA_ranges haI L LAY) as (_ & _ & _ & _ & _ & RS).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold K_HIGH_SHADOW_hi in SR.
  unfold deflA_W, slow_W. cbn [outside]. unfold SHB in *. repeat split; lia.
Qed.

Lemma denvG_AM : forall Σ c (m : mem), denvA RT Σ m L (bv_unsigned (r_sp r) + -256) lo -> za_same RT Σ0 Σ c ->
  forall m', munch (deflA_W L rest0 lo r) m m' -> wmono bsegs m m' -> ART RT Σ m'.
Proof using AF CTX.
  intros Σ c m ENV ZS m' MU WM.
  apply (ART_of_munch RT AF Σ m m' _ lo (de_art _ _ _ _ _ _ ENV) (de_low _ _ _ _ _ _ ENV) MU WM). exact (deflG_W_client Σ c ZS).
Qed.

Lemma dinvG_AM : forall Σ c X spc m, DI Σ c X spc m ->
  forall m', munch (deflA_W L rest0 lo r) m m' -> wmono bsegs m m' -> ART RT Σ m'.
Proof using AF CTX.
  intros Σ c X spc m (_ & _ & _ & _ & ENV & _ & _ & ZS) m' MU WM. exact (denvG_AM Σ c m ENV ZS m' MU WM).
Qed.

Lemma denvG_silent : forall Σ c (m m' : mem), denvA RT Σ m L (bv_unsigned (r_sp r) + -256) lo -> za_same RT Σ0 Σ c ->
  munch (deflA_W L rest0 lo r) m m' -> wmono bsegs m m' -> mem_inv bsegs m' ->
  stk bsegs m' lo (bv_unsigned (r_sp r) + -256) -> zsh bsegs m' (dl_S L) 14 ->
  denvA RT Σ m' L (bv_unsigned (r_sp r) + -256) lo.
Proof using AF CTX.
  intros Σ c m m' ENV ZS MU WM MI STK ZSH. pose proof (denvG_AM Σ c m ENV ZS m' MU WM) as HA.
  destruct ENV as [HA0 MI0 ST0 LOW TOP AL SP0 LV FRM ZSH0 FRS LB]. constructor; try assumption.
  apply (LIB_A_of_munch m m' _ LB MU). exact deflG_W_lib.
Qed.

Lemma za_same_refl0G : za_same RT Σ0 Σ0 0.
Proof. unfold za_same. repeat split; lia. Qed.

Lemma dinvG_intro : forall m' X spc,
  denvA RT Σ0 me L (bv_unsigned (r_sp r)) lo ->
  munch (deflA_W L rest0 lo r) me m' -> wmono bsegs me m' -> mem_inv bsegs m' ->
  stk bsegs m' lo (bv_unsigned (r_sp r) + -256) -> zsh bsegs m' (dl_S L) 14 ->
  DREP haI bsegs m' L X -> dout bsegs m' L rest0 (ds_strm X) -> Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat ->
  rw_cells bsegs m' (bv_unsigned (r_sp r) + -256) (spc ++ deflA_saved r) ->
  DI Σ0 0 X spc m'.
Proof using AF CTX.
  intros m' X spc ENV MU WM MI STK ZSH DR DO RM FR. pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC FL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  destruct ENV as [HA0 MI0 ST0 LOW0 TOP0 AL0 SP00 LV0 FRM0 ZSH0 FRS0 LB0].
  split; [exact DR|]. split; [exact DO|]. split; [exact RM|]. split; [exact FR|]. split.
  - constructor; try assumption.
    + apply (ART_of_munch RT AF Σ0 me m' _ lo HA0 LOW MU WM). exact (deflG_W_client Σ0 0 za_same_refl0G).
    + unfold USTACK_TOP. lia.
    + replace (bv_unsigned (r_sp r) + -256) with (bv_unsigned (r_sp r) + (-16) * 16) by lia. rewrite Z_mod_plus_full. exact SP16.
    + lia.
    + apply (LIB_A_of_munch me m' _ LB0 MU). exact deflG_W_lib.
  - split; [intros a Ha Ho; exact (MU a Ho)|]. split; [exact WM| exact za_same_refl0G].
Qed.

Lemma dinvG_silent : forall Σ c X spc m m' X' spc',
  DI Σ c X spc m -> munch (deflA_W L rest0 lo r) m m' -> wmono bsegs m m' -> mem_inv bsegs m' ->
  stk bsegs m' lo (bv_unsigned (r_sp r) + -256) -> zsh bsegs m' (dl_S L) 14 ->
  DREP haI bsegs m' L X' -> dout bsegs m' L rest0 (ds_strm X') -> Box (length (cs_out_rev (ds_strm X')) <= length rest0)%nat ->
  rw_cells bsegs m' (bv_unsigned (r_sp r) + -256) (spc' ++ deflA_saved r) ->
  DI Σ c X' spc' m'.
Proof using AF CTX.
  intros Σ c X spc m m' X' spc' DI0 MU WM MI STK ZSH DR DO RM FR.
  destruct DI0 as (_ & _ & _ & _ & ENV & PR & WM0 & ZS).
  split; [exact DR|]. split; [exact DO|]. split; [exact RM|]. split; [exact FR|]. split.
  - exact (denvG_silent Σ c m m' ENV ZS MU WM MI STK ZSH).
  - split; [| split; [exact (wmono_trans _ _ _ _ WM0 WM)| exact ZS]].
    intros a Ha Ho. rewrite (MU a Ho). exact (PR a Ha Ho).
Qed.

Lemma dinvG_call : forall Σ Σ' c cost X spc m m' X' Wc,
  DI Σ c X spc m -> cells_size spc = 152%nat ->
  rt_after RT Σ' (bv_unsigned (r_sp r) + -256) lo m m' -> za_same RT Σ Σ' cost ->
  rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -256) Wc m m' ->
  (forall x, outside (deflA_W L rest0 lo r) x -> outside Wc x) ->
  (forall x, bv_unsigned (r_sp r) + -256 <= x < bv_unsigned (r_sp r) -> outside Wc x) ->
  DREP haI bsegs m' L X' -> dout bsegs m' L rest0 (ds_strm X') -> Box (length (cs_out_rev (ds_strm X')) <= length rest0)%nat ->
  DI Σ' (c + cost) X' spc m'.
Proof using AF CTX.
  intros Σ Σ' c cost X spc m m' X' Wc DI0 SZ RA ZS' PR' HWo HWf DR DO RM.
  destruct DI0 as (_ & _ & _ & FR & ENV & PR & WM0 & ZS). pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC FL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  assert (PW : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -256) x /\ outside Wc x) (bv_unsigned a) -> m' a = m a)
    by (intros a [H1 H2]; exact (PR' a H1 H2)).
  split; [exact DR|]. split; [exact DO|]. split; [exact RM|]. split.
  - apply (rw_cells_agree bsegs m m' _ _ FR). pose proof (rw_cells_bound bsegs m _ _ FR) as B.
    rewrite cells_size_app, SZ in B |- *. change (cells_size (deflA_saved r)) with 104%nat in B |- *.
    apply (agree_iv_of_pw _ m m' _ _ PW); [lia| lia|]. intros x Hx. split; [left; unfold USTACK_TOP; lia| apply HWf; lia].
  - split; [| split; [| split]].
    + apply (denvA_ret RT AF Σ Σ' m m' L _ lo cost Wc ENV); [destruct (la_S _ _ LAY) as (_ & H8 & _); exact H8| exact RA| exact ZS'| exact PR'| |].
      * intros x Hx. apply HWo. exact (deflG_W_zsh x Hx).
      * intros x Hx. apply HWo. exact (deflG_W_lib x Hx).
    + intros a Ha Ho. destruct ZS as (LVe & FRe & SPe & _). rewrite (PR' a); [exact (PR a Ha Ho)| | apply HWo; exact Ho].
      apply (aclient_mono (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r))); [exact Ha| rewrite LVe; auto| rewrite FRe; auto| lia].
    + destruct RA as (_ & _ & WM' & _). exact (wmono_trans _ _ _ _ WM0 WM').
    + exact (za_same_trans _ _ _ _ _ _ ZS ZS').
Qed.

Lemma cfgA_cell : forall Σ (m : mem) lv, ART RT Σ m -> LIB_A m -> 4 <= lv <= 9 ->
  ro_cells bsegs m (ZA_CFG_TABLE + lv * 16 + 8) [C8 (wz ZA_DEFLATE_SLOW)] /\ zsh bsegs m ZA_CFG_TABLE 20.
Proof using AF.
  intros Σ m lv HA LB H. split; [exact (cfgA_cell_lib m lv LB H)|]. unfold ZA_CFG_TABLE.
  apply (zsh_of_acc m 0xc8760 20); [reflexivity| lia| cbn; lia|]. change (8 * Z.of_nat 20) with 160.
  apply (af_acc_static RT AF Σ m 0xc8760 160 HA); [lia|]. intros i Hi. split; [apply client_static_intro; lia| lia].
Qed.

Lemma defl_epiG : forall Σ c (dF : deflate_state) (w : word), DKE RT Σ0 L rest0 lo r me Σ c (defl_retA RT Σ0 L inp rest0 lo r me Σ c dF w) w dF.
Proof using AF CTX.
  intros Σ c dF w. unfold DKE. cbv delta [fbw]. intros F0 fc0. intros until m'. intros DI0 SZ. unfold ZA_DEFL_EPI.
  pose proof ctx_geomG as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & _ & FR & ENV & PR & WM & ZS).
  destruct ENV as [HA MI STK LOW TOP AL SP0 LV FRM ZSH FRS LB].
  pose proof (rw_cells_app_r' m' _ spc _ FR) as FRS'. rewrite SZ in FRS'. change (Z.of_nat 152) with 152 in FRS'. unfold deflA_saved in FRS'.
  replace (bv_unsigned (r_sp r) + -256 + 152) with (bv_unsigned (r_sp r) + -104) in FRS' by lia.
  assert (EU : bv_unsigned (wz (bv_unsigned (r_sp r) + -256)) = bv_unsigned (r_sp r) + -256) by (apply unsigned_lit; lia).
  do 13 zstep.
  eapply stk_release in FR; [| exact STK| lia]. rewrite cells_size_app, SZ in FR. change (cells_size (deflA_saved r)) with 104%nat in FR.
  replace (bv_unsigned (r_sp r) + -256 + Z.of_nat (152 + 104)) with (bv_unsigned (r_sp r)) in FR by lia.
  zstep. zstep.
  apply evt_done. unfold defl_retA. do 16 eexists. exists m'.
  split; [reflexivity|]. split; [split; [exact HA| split; [exact MI| split; [exact WM| exact FR]]]|].
  split; [exact PR|]. split; [exact ZS|]. split; [exact DR|]. split; [exact (defl_dinG m' PR)| exact DOUT].
Qed.

End CTXG.
End KITG.
