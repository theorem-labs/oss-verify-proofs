(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/R_asan_malloc.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 136 of its 160 lines of code are new or changed and 606 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Zg_dresetGA.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (both) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx D_libiface L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_adler32 ZG_dinit_kit Z_bkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import D_rlkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_dresetA Z_dresetA2 Z_dresetA3 Z_dresetA4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RetF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateReset14.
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
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation wz := (Z_to_bv 64).

Lemma ro_cells_sub : forall (m : mem) A cs pre mid post, ro_cells bsegs m A cs -> cs = pre ++ mid ++ post ->
  ro_cells bsegs m (A + Z.of_nat (cells_size pre)) mid.
Proof.
  intros m A cs pre mid post H ->. unfold ro_cells, cells_at in H |- *.
  rewrite cells_wf_app, cells_bytes_app, bytes_at_app in H. destruct H as ((W1 & W2) & (B1 & B2)).
  rewrite (cells_bytes_length pre W1) in B2.
  rewrite cells_wf_app in W2. rewrite cells_bytes_app, bytes_at_app in B2. destruct W2 as [W2 _]. destruct B2 as [B2 _].
  split; [exact W2| exact B2].
Qed.

Lemma cfgA_row_tbl : forall (m : mem) l, ro_cells bsegs m 0xc8760 LIBC_configuration_table -> 0 <= l <= 9 ->
  ro_cells bsegs m (0xc8760 + l * 16) [C2 (wz (cfg_good l)); C2 (wz (cfg_lazy l)); C2 (wz (cfg_nice l)); C2 (wz (cfg_chain l))].
Proof.
  intros m l T H. unfold cfg_good, cfg_lazy, cfg_nice, cfg_chain.
  assert (C : l = 0 \/ l = 1 \/ l = 2 \/ l = 3 \/ l = 4 \/ l = 5 \/ l = 6 \/ l = 7 \/ l = 8 \/ l = 9) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> | ->]]]]]]]]]; cbn [configuration_table Z.mul Z.add Pos.mul Pos.add].
  - refine (ro_cells_sub m 0xc8760 _ (firstn 0 LIBC_configuration_table) _ (skipn 4 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_sub m 0xc8760 _ (firstn 5 LIBC_configuration_table) _ (skipn 9 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_sub m 0xc8760 _ (firstn 10 LIBC_configuration_table) _ (skipn 14 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_sub m 0xc8760 _ (firstn 15 LIBC_configuration_table) _ (skipn 19 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_sub m 0xc8760 _ (firstn 20 LIBC_configuration_table) _ (skipn 24 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_sub m 0xc8760 _ (firstn 25 LIBC_configuration_table) _ (skipn 29 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_sub m 0xc8760 _ (firstn 30 LIBC_configuration_table) _ (skipn 34 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_sub m 0xc8760 _ (firstn 35 LIBC_configuration_table) _ (skipn 39 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_sub m 0xc8760 _ (firstn 40 LIBC_configuration_table) _ (skipn 44 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_sub m 0xc8760 _ (firstn 45 LIBC_configuration_table) _ (skipn 49 LIBC_configuration_table) T _); reflexivity.
Qed.

Section DRG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AXF : art_xfacts RT.

Section W.
Variables (Σ : rts RT) (L : dlay) (X : deflate_state) (lo sp : Z).
Variables (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Let S := dl_S L.
Hypothesis LO : lo + 240 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).

Hypothesis DR_RLX : 0 <= ds_level X <= 9.
Hypothesis DR_EWX : ds_w_size X = 32768.
Hypothesis DR_EHX : ds_hash_size X = 32768.

Lemma DRG_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Definition drRg (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (sp + -48)) gp tp x5 x6 x7 x8 (wz SHB) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31.

Lemma dr_w3g : forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 ra : word) F fc (me3 : mem) (h1 h2 h3 h4 h5 hd0 hd1 hd2 hd3 hd4 : list byte),
  mem_inv bsegs me3 -> (forall m', munch [(dl_As L, dl_As L + 212); (dl_As L + 5928, dl_As L + 5936); (dl_As L + 5960, dl_As L + 5964)] me3 m' -> wmono bsegs me3 m' -> ART RT Σ m') ->
  rw_cells bsegs me3 (sp + -40) (drA_saved s3 s2 s1 s0 ra) -> stk bsegs me3 lo (sp + -48) ->
  stk bsegs me3 (sp + -48) (sp + -40) ->  (* 1.4: the frame's first 8 bytes, never written (Z_dresetA3's dr_w1) *)
  rw_cells bsegs me3 (dl_As L) (dsA_cells L (set_window_size X 65536) h1 h2 h3 h4 h5) ->
  rw_cells bsegs me3 (dl_As L + 5881) (dsD_cells L X hd0 hd1 hd2 hd3 hd4) ->
  ro_cells bsegs me3 0xc8760 LIBC_configuration_table -> zsh bsegs me3 0xc8760 20 ->
  evt bsegs (fun ms => exists (m4 : mem) (x11' x12' x13' x14' : word),
      ms = MS (mkR ra (wz sp) gp tp x5 x6 x7 s0 s1 (wz 0) x11' x12' x13' x14' x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F (ret_pc ra) fc None m4 (seg_rom bsegs)
      /\ munch [(dl_As L, dl_As L + 212); (dl_As L + 5928, dl_As L + 5936); (dl_As L + 5960, dl_As L + 5964)] me3 m4 /\ wmono bsegs me3 m4 /\ mem_inv bsegs m4 /\ stk bsegs m4 lo sp
      /\ (exists k1 k2 k3 k4 k5, rw_cells bsegs m4 (dl_As L) (dsA_cells L (set_matches (LM X) 0) k1 k2 k3 k4 k5))
      /\ (exists hd4', rw_cells bsegs m4 (dl_As L + 5881) (dsD_cells L (set_matches (LM X) 0) hd0 hd1 hd2 hd3 hd4')))
    (MS (drRg (wz 0x9c4e8) x5 x6 x7 (wz (dl_As L + 5928)) x10 x11 x12 x13 x14 x15 x16 x17 (wz (dl_As L)) (wz 0) x28 x29 x30 x31) F (wz 0x9c4e8) fc None me3 (seg_rom bsegs)).
Proof using AF AXF LO LOS SPH LAY BEL LV DR_RLX DR_EWX DR_EHX.
  intros until hd4. intros MI AM FR STK GAP GA GD CFG ZT. unfold drRg, drA_saved in *. subst S.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  destruct (la_s _ _ LAY) as (_ & _ & _ & HAs). cbn [di_top haI] in HAs. unfold ZA_SEGTOP in HAs.
  pose proof DRG_INs as INs.
  assert (EU48 : bv_unsigned (wz (sp + -48)) = sp + -48) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5928, dl_As L + 5936); (dl_As L + 5960, dl_As L + 5964)] me3) as MU. pose proof (wmono_refl bsegs me3) as WM.

  assert (SEPzt : dl_As L + 5968 <= shad 821088 \/ shad 821088 + 20 <= dl_As L).
  { pose proof (xf_live_hi RT AXF Σ me3 (dl_As L) 5968 (AM me3 MU WM) INs) as XH. unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi in XH. unfold shad, SHB. lia. }
  pose proof (cfgA_row_tbl me3 (ds_level X) CFG DR_RLX) as ROW.
  pose proof (cfg_ranges (ds_level X)) as RTB.
  unfold dsA_cells in GA. unfold dsD_cells in GD. cbn [ds_level ds_w_size ds_hash_size set_window_size] in GA. rewrite DR_EWX, DR_EHX in GA.
  zhide.
  (* 1.4 (0x864fc..): slid := 0 (s0 + 32 = s + 5960), matches := 0 (s0 = s + 5928); a0 := s3 (= 0) beside the level
     read; no mv after the table bound check *)
  zstep. ck3. sl. zs.
  ck3. sl. zs.
  zstep. ck3. zstep. sl. zs.

  zstep. gF.
  zstep. rewrite (Z.shiftl_mul_pow2 (ds_level X) 4) by lia. change (2^4) with 16. zstep. zstep. zstep. gF.
  zstep.

  zstep. ck3. sl. zstep. ck3. zstep. sl. rewrite ?zx16_small by lia. zs.
  ck3. sl. zstep. ck3.

  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (ro_cells_read_at bsegs mm (821088 + ds_level X * 16) [C2 (wz (cfg_good (ds_level X))); C2 (wz (cfg_lazy (ds_level X))); C2 (wz (cfg_nice (ds_level X))); C2 (wz (cfg_chain (ds_level X)))]
                  0%nat (C2 (wz (cfg_good (ds_level X)))) 2 (wz (821088 + ds_level X * 16)) ROW eq_refl eq_refl ltac:(unfold wa; f_equal; lia)) as HR0 end.
  zstep. clear HR0. sl. rewrite ?zx16_small by lia. zs.
  zstep. ck3. sl. zstep. ck3. zstep. sl. rewrite ?zx16_small by lia. zs.
  zstep. ck3. sl. zstep. ck3. zstep. sl. rewrite ?zx16_small by lia. zs.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zstep. zstep. zs. ck3. sl. zs.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  do 5 zstep. pose proof (stk_merge bsegs _ _ _ _ STK GAP ltac:(lia)) as STK2. clear STK GAP. release_frame FR STK2 sp. zstep. zstep.
  apply evt_done. eexists. do 4 eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact STK2|].
  split.
  - do 5 eexists. unfold dsA_cells, LM, clear_hash. dsred. rewrite DR_EWX, DR_EHX. unfold MIN_MATCH.
    close_cells GA.
  - eexists. unfold dsD_cells, LM, clear_hash. dsred. close_cells GD.
Qed.
End W.
End DRG.

Lemma set_gzhead_id : forall Y, ds_gzhead Y = 0 -> set_gzhead Y 0 = Y.
Proof. intros Y H. destruct Y. cbn in H. subst. reflexivity. Qed.

Lemma gzhead_LM_reset0 : forall s, ds_gzhead (LM (tr_init (RK0 s))) = ds_gzhead s.
Proof. intros s. cbv beta iota zeta delta -[arr_fill arr_set]. reflexivity. Qed.

(** GzW/DReset's [deflateReset_eq_any] at a wrap that is not negated *)
Lemma deflateReset_eq_w01 : forall s, deflateStateCheck s = false -> 0 <= ds_wrap s ->
  deflateReset s = (LM (tr_init (RK0 s)), Z_OK).
Proof.
  intros s Hc Hw. cbv beta zeta delta [deflateReset deflateResetKeep RK0]. rewrite Hc.
  replace (ds_wrap (set_pending_out (set_pending (set_strm s (cset_data_type (cset_msg (cset_total_out (cset_total_in (ds_strm s) 0) 0) MSG_NULL) Z_UNKNOWN)) 0) 0) <? 0)
    with false by (symmetry; apply Z.ltb_ge; destruct s; cbn; exact Hw).
  cbv beta iota. change (Z_OK =? 0) with true. cbv beta iota. rewrite lm_init_LM. reflexivity.
Qed.

Lemma dreset14_as_131c : forall s, deflateStateCheck s = false -> ds_gzhead s = 0 -> 0 <= ds_wrap s ->
  set_matches (LM (DeflateReset14.rk14 s)) 0 = LM (tr_init (RK0 s)).
Proof.
  intros s C G W.
  pose proof (DeflateReset14.deflateReset14_eq_any s C) as E1.
  rewrite DeflateReset14.deflateReset14_eq, (deflateReset_eq_w01 s C W) in E1.
  (* f_equal fst, not injection: injection unfolds both 65-field records *)
  apply (f_equal fst) in E1.
  cbv beta iota zeta delta [fst] in E1. rewrite Z.eqb_refl in E1. cbv beta iota delta [fst] in E1.
  replace (DeflateReset14.rk_wrap14 s) with s in E1
    by (unfold DeflateReset14.rk_wrap14; destruct (Z.ltb_spec (ds_wrap s) 0); [exfalso; lia| reflexivity]).
  rewrite <- E1. apply set_gzhead_id. rewrite gzhead_LM_reset0. exact G.
Qed.
