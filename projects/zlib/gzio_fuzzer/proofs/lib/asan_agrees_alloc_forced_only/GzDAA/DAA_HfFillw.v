(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/MallocP/RF_alloc_slot.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 110 of its 133 lines of code are new or changed and 10181 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDAA/DAA_HfFillw.v of this fuzz target, with its module paths changed. *)
(** * GzDAA.DAA_HfFillw: deflate_huff's loop head around its fill_window call, on gzio's ASan image

    0x92ea8 .. 0x92ed4: [hufA_head_lo] (lookahead == 0: on to fill_window's call, back at 0x92ec0),
    [hufA_head_hi] (lookahead != 0: on to the literal at 0x92ed8); after the call, [hufA_f2tail] (still 0: on to
    the flush test at 0x932f8) and [hufA_f2lit] (on to the literal).  The twins of compress_fuzzer's [A.Zg_fastA_fillw] walks. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_defl_iface ZG_dinit_kit Z_slowA_defs Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzDAA Require Import DAA_HfDefs.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].

Section FW.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (X : deflate_state) (flush : Z) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Variable jsp0 : list byte.   (* 1.4 deflate_huff never writes sp+0 (hufA_slots' junk cell) *)
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Lemma HF_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.

Lemma hufA_head_lo : forall (j128 : list byte) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x16 x17 x29 x30 x31 : word) F (fc : fcsr0) (m : mem),
  ART RT Σ m -> DST haI asegs m L X -> rw_cells asegs m (sp + -288) (FRMH L flush jsp0 j128 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0) ->
  ds_lookahead X = 0 ->
  evt asegs (eq (MS (hufRA L sp gp tp (wz HA_FILL_RA) x5 x6 x7 (wz (dl_As L)) x11 x12 x13 x14 x16 x17 x29 x30 x31)
                    F (wz ZA_FILL_WINDOW) fc None m (seg_rom asegs)))
    (MS (hufRA L sp gp tp x1 x5 x6 x7 x10 x11 x12 x13 x14 x16 x17 x29 x30 x31) F (wz HA_HEAD) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LV.
  intros until m. intros HA ST FRL LA. unfold FRMH, hufRA, hufA_slots, slowA_saved, HA_HEAD, HA_FILL_RA, ZA_FILL_WINDOW in *. cbn [app] in FRL |- *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof HF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DST ST. open_A GA.
  zstep. zstep. if_false. zs. rewrite LA.
  zstep. brF.
  zstep. zstep.
  apply evt_done. reflexivity.
Qed.

Lemma hufA_head_hi : forall (j128 : list byte) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x16 x17 x29 x30 x31 : word) F (fc : fcsr0) (m : mem),
  ART RT Σ m -> DST haI asegs m L X -> rw_cells asegs m (sp + -288) (FRMH L flush jsp0 j128 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0) ->
  1 <= ds_lookahead X < 2^31 ->
  evt asegs (eq (MS (hufRA L sp gp tp x1 x5 x6 x7 (wz (ds_lookahead X)) x11 x12 x13 x14 x16 x17 x29 x30 x31)
                    F (wz HA_LIT) fc None m (seg_rom asegs)))
    (MS (hufRA L sp gp tp x1 x5 x6 x7 x10 x11 x12 x13 x14 x16 x17 x29 x30 x31) F (wz HA_HEAD) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LV.
  intros until m. intros HA ST FRL LA. unfold FRMH, hufRA, hufA_slots, slowA_saved, HA_HEAD, HA_LIT in *. cbn [app] in FRL |- *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof HF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DST ST. open_A GA.
  zstep. zstep. if_false. zs.
  zstep. brT.
  apply evt_done. reflexivity.
Qed.

(** back from fill_window at 0x92ec0: the callee kept s0 .. s11 *)
Definition fillRH (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR x1 (wz (sp + -288)) gp tp x5 x6 x7 (wz (s + 212)) (wz (Z.shiftr (s + 96) 3 + SHB)) x10 x11 x12 x13 x14 x15 x16 x17
      (wz (Z.shiftr (s + 172) 3 + SHB)) (wz (s + 160)) (wz (s + 96)) (wz (s + 172)) (wz SHB) (wz (s + 152)) (wz (s + 5888)) (wz (s + 180))
      (wz (s + 5900)) (wz s) x28 x29 x30 x31.

(** lookahead still 0 and Z_NO_FLUSH: need_more, through the flush test at 0x932f8 to the epilogue *)
Lemma hufA_f2ret : forall (j128 : list byte) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem),
  ART RT Σ m -> DST haI asegs m L X -> rw_cells asegs m (sp + -288) (FRMH L flush jsp0 j128 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0) ->
  ds_lookahead X = 0 -> flush = 0 ->
  evt asegs (fun ms => exists (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
      ms = MS (mkR y1 (wz (sp + -288)) gp tp y5 y6 y7 y8 y9 (wz 0) y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
              F (wz HA_EPI) fc None m (seg_rom asegs))
    (MS (fillRH x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31) F (wz HA_FILL_RA) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LV.
  intros until m. intros HA ST FRL LA F0. unfold FRMH, fillRH, hufA_slots, slowA_saved, HA_FILL_RA, HA_EPI in *. cbn [app] in FRL |- *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof HF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DST ST. open_A GA.
  zstep. zstep. zstep. if_false. zs. rewrite LA. zstep.
  zstep. brT.
  zstep. rewrite F0. zstep. brT.
  apply evt_done. do 27 eexists. all: reflexivity.
Qed.

(** lookahead still 0 and another flush: the loop's break, on to the tail at 0x93300 *)
Lemma hufA_f2brk : forall (j128 : list byte) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem),
  ART RT Σ m -> DST haI asegs m L X -> rw_cells asegs m (sp + -288) (FRMH L flush jsp0 j128 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0) ->
  ds_lookahead X = 0 -> flush <> 0 -> 0 <= flush < 2^32 ->
  evt asegs (eq (MS (hufRA L sp gp tp x1 x5 x6 x7 (wz flush) x11 x12 x13 x14 x16 x17 x29 x30 x31)
                    F (wz HA_BRK) fc None m (seg_rom asegs)))
    (MS (fillRH x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31) F (wz HA_FILL_RA) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LV.
  intros until m. intros HA ST FRL LA F1 FR. unfold FRMH, fillRH, hufRA, hufA_slots, slowA_saved, HA_FILL_RA, HA_BRK in *. cbn [app] in FRL |- *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof HF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DST ST. open_A GA.
  zstep. zstep. zstep. if_false. zs. rewrite LA. zstep.
  zstep. brT.
  zstep. zstep. brF.
  apply evt_done. reflexivity.
Qed.

Lemma hufA_f2lit : forall (j128 : list byte) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem),
  ART RT Σ m -> DST haI asegs m L X -> rw_cells asegs m (sp + -288) (FRMH L flush jsp0 j128 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0) ->
  1 <= ds_lookahead X < 2^31 ->
  evt asegs (eq (MS (hufRA L sp gp tp x1 x5 x6 x7 (wz (ds_lookahead X)) x11 x12 x13 x14 x16 x17 x29 x30 x31)
                    F (wz HA_LIT) fc None m (seg_rom asegs)))
    (MS (fillRH x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31) F (wz HA_FILL_RA) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LV.
  intros until m. intros HA ST FRL LA. unfold FRMH, fillRH, hufRA, hufA_slots, slowA_saved, HA_FILL_RA, HA_LIT in *. cbn [app] in FRL |- *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof HF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DST ST. open_A GA.
  zstep. zstep. zstep. if_false. zs. zstep.
  zstep. brF.
  apply evt_done. reflexivity.
Qed.
End FW.
