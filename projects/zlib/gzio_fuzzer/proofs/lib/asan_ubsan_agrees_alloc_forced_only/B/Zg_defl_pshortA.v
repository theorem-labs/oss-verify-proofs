(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_defl.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 114 of its 150 lines of code are new or changed and 1160 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Zg_defl_pshortA.v of this fuzz target, with its module paths changed. *)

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

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_trkit ZG_dinit_kit Zg_defl_armsA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma srliw8_b : forall v b, v mod 2^32 = b -> 0 <= b < 2^32 ->
  bv_unsigned (wz (bv_swrap 32 (Z.shiftr (bv_wrap 32 (Z.land v 18446744073709551615)) 8))) mod 2^8 = wrap8 (Z.shiftr b 8) mod 2^8.
Proof.
  intros v b E Hb.
  assert (M : bv_wrap 32 (Z.land v 18446744073709551615) = b).
  { subst b. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. unfold bv_wrap. change (bv_modulus 32) with (2^32).
    Z.div_mod_to_equations. lia. }
  rewrite M.
  assert (R : 0 <= Z.shiftr b 8 < 2^24) by (rewrite Z.shiftr_div_pow2 by lia; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  rewrite bv_swrap32_id by lia. rewrite unsigned_lit by lia. rewrite wrap8_mod, Z.mod_mod by lia. reflexivity.
Qed.

Lemma rw_cells_read_lo2 : forall (m : mem) A cs k v a,
  rw_cells bsegs m A cs -> cell_at cs k = Some (C8 v) -> a = wa (A + Z.of_nat k) ->
  ov_read_bytes bsegs m a 2 = Some (le2 v).
Proof.
  intros m A cs k v a [[Hwf Hb] _] Hc ->.
  destruct (cell_at_split _ _ _ (C8 v) Hc) as (pre & post & E & Hsz & _). subst cs.
  apply cells_wf_app in Hwf. destruct Hwf as [Wpre _].
  rewrite cells_bytes_app in Hb. cbn [cells_bytes cbytes] in Hb.
  rewrite (bytes_at_ov_read bsegs m A _ k 2 Hb).
  2:{ rewrite !length_app, length_le8, (cells_bytes_length pre Wpre). lia. }
  rewrite skipn_app, skipn_all2 by (rewrite (cells_bytes_length pre Wpre); lia).
  rewrite (cells_bytes_length pre Wpre), Hsz, Nat.sub_diag. cbn [app]. rewrite skipn_O.
  rewrite firstn_app, length_le8. change (2 - 8)%nat with 0%nat. rewrite firstn_O, app_nil_r. reflexivity.
Qed.
Ltac rd_lo2 H kn :=
  lazymatch type of H with
  | rw_cells ?segs ?m ?A ?cs =>
      let c := eval cbv beta iota zeta delta [cell_at csize Nat.eqb Nat.ltb Nat.leb Nat.sub Nat.add] in (cell_at cs kn) in
      lazymatch c with
      | Some (C8 ?v) =>
          let k := eval vm_compute in (Z.of_nat kn) in
          let RD := fresh "RD" in
          pose proof (rw_cells_read_lo2 m A cs kn v (wa (A + k)) H ltac:(cells_cbv; reflexivity) ltac:(reflexivity)) as RD
      end
  end.

Lemma sb_lo_b : forall v b, v mod 2^32 = b -> bv_unsigned (wz v) mod 2^8 = wrap8 b mod 2^8.
Proof.
  intros v b E. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). rewrite wrap8_mod, <- E.
  Z.div_mod_to_equations. lia.
Qed.

Section PSHORTG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L rest0 lo r me.

Lemma defl_pshortG : forall Σ c (Q : machine_state -> Prop) (X : deflate_state) (v b ra : Z) (spc : list cell) F (fc : fcsr0)
    (x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (m : mem),
  DI Σ c X spc m -> cells_size spc = 152%nat ->
  v mod 2^32 = b -> 0 <= b < 2^32 -> 0 <= ds_pending X -> ds_pending X + 2 <= 65536 -> ds_lit_bufsize X = 16384 -> 0 <= ra < 2^47 -> ra mod 2 = 0 ->
  (forall (m' : mem) (y5 y6 y10 y11 y12 y13 y14 y15 y16 y17 : word),
     DI Σ c (putShortMSB X b) spc m' ->
     evt bsegs Q (MS (mkR (wz ra) (wz (bv_unsigned (r_sp r) + -256)) (r_gp r) (r_tp r) y5 y6 x7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17
                      x18 x19 x20 (wz SHB) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz ra) fc None m' (seg_rom bsegs))) ->
  evt bsegs Q (MS (mkR (wz ra) (wz (bv_unsigned (r_sp r) + -256)) (r_gp r) (r_tp r) x5 x6 x7 x8 x9 (wz (dl_As L)) (wz v) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 (wz SHB) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz ZA_PUTSHORT) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros DI0 SZ Evb Rb Rp0 Rp2 LBS Rra Era HK.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb' & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  assert (EU272 : bv_unsigned (wz (sp + -256 + -16)) = sp + -256 + -16) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_zs _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (la_sb _ _ LAY) as Qsb. pose proof (la_zb _ _ LAY) as Qzb. pose proof (la_Ss _ _ LAY) as QSs. pose proof (la_Sb _ _ LAY) as QSb.
  unfold apart, sh_apart in Qsb, Qzb, QSs, QSb.
  pose proof (la_s _ _ LAY) as (_ & AL16s & _).
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 65536) (rt_live RT Σ)) by (apply LVf; left; reflexivity).
  pose proof (munch_refl (deflA_W L rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl bsegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (munch_refl [(lo, sp + -256); (dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 65536)] m) as MUf.
  pose proof DR as [ZS ST]. pose proof ST as ST0. open_DST ST. open_A GA. open_pend Gpend. clear LAY0 || idtac.
  pose proof (ln_pend _ LENS) as Lpend. rewrite ?LBS in Lpend.
  pose proof (af_client_consts RT AF Σ m HA) as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  pose proof (unbox _ ROOM) as RM0.
  clear FR. unfold ZA_PUTSHORT. zhide.

  zstep.
  carve_frame 16%nat STK.
  apply (rw_cells_split_CB bsegs _ _ [] 16 _ [] [8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zstep. zstep. zstep. al8 (dl_As L). gF.
  zstep. zstep. clear G1. zstep.

  zstep. ck3. sl.
  zstep. ck3. sl.
  zs. zs. zstep. zstep. zs.
  gF. zstep. zstep. zstep. gX. gF. ck3. sl.
  zstep.
  pb_store Gpend (ds_pending_buf X) 65536 (dl_Ab L) (ds_pending X) (wrap8 (Z.shiftr b 8)) ltac:(exact (srliw8_b v b Evb Rb)).

  zstep. sl. zstep. sl.
  zs. zs. zstep. zstep. zs.
  gF. zstep. zstep. zstep. gX. gF. ck3. sl.
  pb_store Gpend (arr_set (ds_pending_buf X) (ds_pending X) (wrap8 (Z.shiftr b 8))) 65536 (dl_Ab L) (ds_pending X + 1) (wrap8 b)
    ltac:(exact (sb_lo_b v b Evb)).

  zstep.
  release_frame FR STK (sp + -256).
  zstep. zstep.
  rewrite (ret_pc_even ra) by lia.
  name_mem mE.
  tr_groupsA MUf.
  eapply HK.
  apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m mE _ _ DI0 MU WM); [assumption| exact STK| assumption| | | |].
  - split; [destruct ZS as (zp1 & zp2 & zp3 & zresv & ZS); exists zp1, zp2, zp3, zresv; unfold putShortMSB, put_byte; dsred; exact ZS|].
    unfold putShortMSB, put_byte. dsred. replace (ds_pending X + 1 + 1) with (ds_pending X + 2) by lia.
    replace (wrap8 (Z.land b 255)) with (wrap8 b) by (unfold wrap8; change 255 with (Z.ones 8); rewrite !Z.land_ones by lia; symmetry; apply Z.mod_mod; lia).
    constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
               | exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY].
  - unfold putShortMSB, put_byte, dout. dsred. apply (dout_agree bsegs m mE L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m mE _ _ MUf); [lia| lia| cbn [disjoint_from]; slia].
  - unfold putShortMSB, put_byte. dsred. exact ROOM.
  - destruct DI0 as (_ & _ & _ & FR0 & _). apply (rw_cells_agree bsegs m mE _ _ FR0). pose proof (rw_cells_bound bsegs m _ _ FR0) as B. rewrite cells_size_app, SZ in B |- *.
    change (cells_size (deflA_saved r)) with 104%nat in B |- *.
    apply (agree_iv_of_munch _ m mE _ _ MUf); [lia| lia| cbn [disjoint_from]; lia].
Qed.
End PSHORTG.
