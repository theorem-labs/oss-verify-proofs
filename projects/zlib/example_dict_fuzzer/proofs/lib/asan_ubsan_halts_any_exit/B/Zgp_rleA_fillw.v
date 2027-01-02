(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Zp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Zp_defl_iface Zp_slow_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState DeflateLz FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow ZG_dview ZGp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit ZAp_env Zp_dimgA Zp_bkit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZGp_dkit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Zp_defl_iface Zp_slowA_defs Zgp_defl_ifaceA Zgp_defl_iface2A Zgp_defl_iface3A Zgp_rleA_defs Zgp_huffA_kit.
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
Ltac shz_sc ::= first [ reflexivity | lia8 ].
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.

Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].

Ltac brA := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; try (exfalso; lia).
Ltac fin := apply evt_done; first [ reflexivity | eexists; reflexivity | do 27 eexists; reflexivity
                                  | match goal with H : ds_lookahead _ = 0 |- _ => rewrite ?H; reflexivity end ].
Ltac g1 := first [ solve [fin] | progress if_false | brA | zs | zstep ].
Section FW.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (X : deflate_state) (flush : Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (v0 : word).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Let FRM := FRMR L flush v0 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0.
Lemma RF_INs : In (dl_As L, 5968) (rt_live RT Σ).
Proof.
apply LV; repeat (first [left; reflexivity | right]). Qed.

Lemma rleA_head_hi : forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x28 x29 x30 x31 : word) F fc (m : mem),
  ART RT Σ m -> DST haI bsegs m L X -> rw_cells bsegs m (sp + -208) FRM -> 259 <= ds_lookahead X < 2^31 ->
  evt bsegs (eq (MS (rleRA L sp gp tp x1 x5 x6 x7 (wz 259) x11 (wz (ds_lookahead X)) x13 x14 x15 x16 x17 (RX25 L) x26 x28 x29 x30 x31) F (wz RA_RUN0) fc None m (seg_rom bsegs)))
    (MS (rleRA L sp gp tp x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x28 x29 x30 x31) F (wz RA_HEAD) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL LV.
intros until m. intros AR ST FR H0. unfold rleRA, RA_HEAD, RA_RUN0, RA_RUN, RA_FILL_RA, RA_EPI, RA_TAIL, RX25 in *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl).
  pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof RF_INs as INs.
  assert (EU : bv_unsigned (wz (sp + -208)) = sp + -208) by (apply unsigned_lit; lia).
  unfold FRM, FRMR, rleA_slots in FR. cbn [app] in FR.
  open_DST ST. open_A GA.
  repeat g1.
Qed.

Lemma rleA_head_lo : forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x28 x29 x30 x31 : word) F fc (m : mem),
  ART RT Σ m -> DST haI bsegs m L X -> rw_cells bsegs m (sp + -208) FRM -> 0 <= ds_lookahead X <= 258 ->
  evt bsegs (eq (MS (rleRA L sp gp tp (wz RA_FILL_RA) x5 x6 x7 (wz (dl_As L)) x11 (wz (ds_lookahead X)) x13 x14 x15 x16 x17 (RX25 L) x26 x28 x29 x30 x31) F (wz ZA_FILL_WINDOW) fc None m (seg_rom bsegs)))
    (MS (rleRA L sp gp tp x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x28 x29 x30 x31) F (wz RA_HEAD) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL LV.
intros until m. intros AR ST FR H0. unfold rleRA, RA_HEAD, RA_RUN0, RA_RUN, RA_FILL_RA, RA_EPI, RA_TAIL, RX25 in *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl).
  pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof RF_INs as INs.
  assert (EU : bv_unsigned (wz (sp + -208)) = sp + -208) by (apply unsigned_lit; lia).
  unfold FRM, FRMR, rleA_slots in FR. cbn [app] in FR.
  open_DST ST. open_A GA.
  repeat g1.
Qed.

Lemma rleA_f2run : forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) F fc (m : mem),
  ART RT Σ m -> DST haI bsegs m L X -> rw_cells bsegs m (sp + -208) FRM -> 1 <= ds_lookahead X < 2^31 -> 0 <= flush < 2^32 ->
  (flush <> 0 \/ 259 <= ds_lookahead X) ->
  evt bsegs (fun ms => exists y10 : word,
      ms = MS (rleRA L sp gp tp x1 x5 x6 x7 y10 x11 (wz (ds_lookahead X)) x13 x14 x15 x16 x17 (RX25 L) x26 x28 x29 x30 x31) F (wz RA_RUN) fc None m (seg_rom bsegs))
    (MS (rleRA L sp gp tp x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (RX25 L) x26 x28 x29 x30 x31) F (wz RA_FILL_RA) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL LV.
intros until m. intros AR ST FR H0 H1 H2. unfold rleRA, RA_HEAD, RA_RUN0, RA_RUN, RA_FILL_RA, RA_EPI, RA_TAIL, RX25 in *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl).
  pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof RF_INs as INs.
  assert (EU : bv_unsigned (wz (sp + -208)) = sp + -208) by (apply unsigned_lit; lia).
  unfold FRM, FRMR, rleA_slots in FR. cbn [app] in FR.
  open_DST ST. open_A GA.
  repeat g1.
Qed.

Lemma rleA_f2ret : forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) F fc (m : mem),
  ART RT Σ m -> DST haI bsegs m L X -> rw_cells bsegs m (sp + -208) FRM -> 0 <= ds_lookahead X <= 258 -> flush = 0 ->
  evt bsegs (fun ms => exists (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
      ms = MS (mkR y1 (wz (sp + -208)) gp tp y5 y6 y7 y8 y9 (wz 0) y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
              F (wz RA_EPI) fc None m (seg_rom bsegs))
    (MS (rleRA L sp gp tp x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (RX25 L) x26 x28 x29 x30 x31) F (wz RA_FILL_RA) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL LV.
intros until m. intros AR ST FR H0 H1. unfold rleRA, RA_HEAD, RA_RUN0, RA_RUN, RA_FILL_RA, RA_EPI, RA_TAIL, RX25 in *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl).
  pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof RF_INs as INs.
  assert (EU : bv_unsigned (wz (sp + -208)) = sp + -208) by (apply unsigned_lit; lia).
  unfold FRM, FRMR, rleA_slots in FR. cbn [app] in FR.
  open_DST ST. open_A GA.
  repeat g1.
Qed.

Lemma rleA_f2tail : forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) F fc (m : mem),
  ART RT Σ m -> DST haI bsegs m L X -> rw_cells bsegs m (sp + -208) FRM ->
  ds_lookahead X = 0 -> flush <> 0 -> 0 <= flush < 2^32 ->
  evt bsegs (eq (MS (rleRA L sp gp tp x1 x5 x6 x7 (wz flush) x11 (wz 0) x13 x14 x15 x16 x17 (RX25 L) x26 x28 x29 x30 x31) F (wz RA_TAIL) fc None m (seg_rom bsegs)))
    (MS (rleRA L sp gp tp x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (RX25 L) x26 x28 x29 x30 x31) F (wz RA_FILL_RA) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL LV.
intros until m. intros AR ST FR H0 H1 H2. unfold rleRA, RA_HEAD, RA_RUN0, RA_RUN, RA_FILL_RA, RA_EPI, RA_TAIL, RX25 in *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl).
  pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof RF_INs as INs.
  assert (EU : bv_unsigned (wz (sp + -208)) = sp + -208) by (apply unsigned_lit; lia).
  unfold FRM, FRMR, rleA_slots in FR. cbn [app] in FR.
  open_DST ST. open_A GA.
  repeat g1.
Qed.
End FW.
