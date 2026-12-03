(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dinit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 136 of its 156 lines of code are new or changed and 1717 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Zg_fastA_fillw.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_defl_iface ZG_dinit_kit Z_bkit Z_slowA_defs Zg_defl_ifaceA Zg_defl_iface2A Zg_fastA_defs Zg_fastA_kit.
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
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.

Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].

Section FW.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (X : deflate_state) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 : word).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Let FRM (j32 : word) := FRMF L flush j0 j32 (SH96r L) (SH172r L) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0.
Local Notation WI := (WINVF L flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0).
Lemma FF_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.

Definition head_lo_st (x5 x6 x12 x13 x14 x15 x16 x17 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m' : mem) : machine_state :=
  MS (mkR (wz FA_FILL_RA) (wz (sp + -320)) gp tp x5 x6 (SH128r L) (SH112r L) (wz (dl_As L + 172)) (wz (dl_As L)) (wz 261) x12 x13 x14 x15 x16 x17
           (wz (dl_As L + 88)) (wz SHB) (SH160r L) (SH88r L) (wz (dl_As L + 128)) (SH120r L) (SH140r L) (wz (dl_As L + 160)) (wz (dl_As L + 140)) (SH128r L) (SH160r L) x29 x30 x31)
     F (wz ZA_FILL_WINDOW) fc None m' (seg_rom bsegs).

Definition head_hi_st (x1 x5 x6 x12 x13 x14 x15 x16 x17 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m' : mem) : machine_state :=
  MS (fastRA L sp gp tp x1 x5 x6 (SH128r L) (SH112r L) (wz (ds_lookahead X)) (wz 261) x12 x13 x14 x15 x16 x17 (SH88r L) (SH120r L) (SH140r L) (SH160r L) x29 x30 x31)
     F (wz FA_HASH) fc None m' (seg_rom bsegs).

Lemma fastA_head : forall (Q : machine_state -> Prop) (mb : mem) (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x23 x24 x28 x29 x30 x31 : word) F fc (m : mem)
    (j32 j176 j192 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono bsegs mb m' -> ART RT Σ m') ->
  WI mb X m j32 j176 j192 zp1 zp2 zp3 zresv -> 0 <= ds_lookahead X < 2^31 ->
  (forall m', WI mb X m' j32 (SH96r L) (SH172r L) zp1 zp2 zp3 zresv -> ds_lookahead X < 262 -> Q (head_lo_st x5 x6 x12 x13 x14 x15 x16 x17 x29 x30 x31 F fc m')) ->
  (forall m', WI mb X m' j32 (SH96r L) (SH172r L) zp1 zp2 zp3 zresv -> 262 <= ds_lookahead X -> Q (head_hi_st x1 x5 x6 x12 x13 x14 x15 x16 x17 x29 x30 x31 F fc m')) ->
  evt bsegs Q (MS (fastRA L sp gp tp x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x23 x24 x28 x29 x30 x31) F (wz FA_HEAD) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL IO LV.
  intros until zresv. intros AM (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM) LA KLO KHI.
  unfold head_lo_st, head_hi_st in KLO, KHI.
  unfold WINVF, FRF, FRMF, fastRA, fastA_slots, slowA_saved, FA_HEAD, FA_FILL_RA, FA_HASH, ZA_FILL_WINDOW, SH96r, SH172r, SH160r, SH128r, SH112r, SH88r, SH120r, SH140r, wnot in *.
  cbn [app] in FRL |- *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof FF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS.
  pose proof IO as IO'. destruct IO' as [_ NO0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]. cbn [di_top haI] in NO0.
  pose proof ST as ST0. open_DST ST. open_A GA.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => pose proof (munch_refl [(sp + -144, sp + -120)] mm) as MUf end.

  zstep. zstep. zstep. if_false. zstep. zs.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. if_cases KC; zify_cond KC; rewrite ?unsigned_lit in KC by lia.
  -
    apply evt_done. apply KHI; [| lia].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [exact ZSH|]. split; [exact FRL|]. split.
    { apply (DST_agree haI bsegs m _ L X ST0). eapply (ag_blocks_munch haI); [exact LAY| exact MUf| ..]; cbn [disjoint_from]; lia. }
    split; [exact ZS|]. split; [| exact ROOM].
    unfold dout in *. apply (u8arr_agree bsegs m _ _ _ OUT). rewrite (outv_length rest0 (ds_strm X) (unbox _ ROOM)).
    eapply agree_iv_munch; [exact MUf| lia| lia| cbn [disjoint_from]; lia].
  -
    zstep. zstep. zstep. zstep.
    apply evt_done. apply KLO; [| lia].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [exact ZSH|]. split; [exact FRL|]. split.
    { apply (DST_agree haI bsegs m _ L X ST0). eapply (ag_blocks_munch haI); [exact LAY| exact MUf| ..]; cbn [disjoint_from]; lia. }
    split; [exact ZS|]. split; [| exact ROOM].
    unfold dout in *. apply (u8arr_agree bsegs m _ _ _ OUT). rewrite (outv_length rest0 (ds_strm X) (unbox _ ROOM)).
    eapply agree_iv_munch; [exact MUf| lia| lia| cbn [disjoint_from]; lia].
Qed.

Definition fillRF (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (sp + -320)) gp tp x5 x6 x7 (SH112r L) (wz (dl_As L + 172)) x10 x11 x12 x13 x14 x15 x16 x17
      (wz (dl_As L + 88)) (wz SHB) (SH160r L) (SH88r L) (wz (dl_As L + 128)) (SH120r L) (SH140r L) (wz (dl_As L + 160)) (wz (dl_As L + 140)) (SH128r L) x28 x29 x30 x31.

Lemma fastA_f2ret : forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F fc (m : mem) (j32 : word),
  ART RT Σ m -> DST haI bsegs m L X -> rw_cells bsegs m (sp + -320) (FRM j32) ->
  0 <= ds_lookahead X < 262 -> flush = 0 ->
  evt bsegs (fun ms => exists (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
      ms = MS (mkR y1 (wz (sp + -320)) gp tp y5 y6 y7 y8 y9 (wz 0) y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
              F (wz FA_EPI) fc None m (seg_rom bsegs))
    (MS (fillRF x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31) F (wz FA_FILL_RA) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL LV.
  intros until j32. intros HA ST FRL LA F0. unfold FRM, FRMF, fillRF, fastA_slots, slowA_saved, FA_FILL_RA, FA_EPI, FA_RET0, SH96r, SH172r, SH160r, SH128r, SH112r, SH88r, SH120r, SH140r, wnot in *. cbn [app] in FRL |- *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof FF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DST ST. open_A GA.
  zstep. zstep. zstep. if_false. zstep. zs. zstep. rewrite F0. zstep. zstep. try brF. zstep. zstep. brT. zstep. zstep.
  apply evt_done. do 27 eexists. all: reflexivity.
Qed.

Lemma fastA_f2tail : forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F fc (m : mem) (j32 : word),
  ART RT Σ m -> DST haI bsegs m L X -> rw_cells bsegs m (sp + -320) (FRM j32) ->
  ds_lookahead X = 0 -> flush <> 0 -> 0 <= flush < 2^32 ->
  evt bsegs (eq (MS (mkR x1 (wz (sp + -320)) gp tp x5 x6 x7 (SH112r L) (wz (dl_As L + 172)) (wz 0) (wz flush) x12 x13 (wz (dl_As L + 5888)) x15 x16 x17
                         (wz (dl_As L + 88)) (wz SHB) (SH160r L) (SH88r L) (wz (dl_As L + 128)) (SH120r L) (SH140r L) (wz (dl_As L + 160)) (wz (dl_As L + 140)) (SH128r L) x28 x29 x30 x31)
                    F (wz FA_TAIL) fc None m (seg_rom bsegs)))
    (MS (fillRF x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31) F (wz FA_FILL_RA) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL LV.
  intros until j32. intros HA ST FRL LA F1 FR. unfold FRM, FRMF, fillRF, fastA_slots, slowA_saved, FA_FILL_RA, FA_TAIL, SH96r, SH172r, SH160r, SH128r, SH112r, SH88r, SH120r, SH140r, wnot in *. cbn [app] in FRL |- *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof FF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DST ST. open_A GA.
  zstep. zstep. zstep. if_false. zstep. zs. rewrite LA. zstep. zstep. zstep. brT. zstep. brT.
  apply evt_done. reflexivity.
Qed.

Lemma fastA_f2hash : forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F fc (m : mem) (j32 : word),
  ART RT Σ m -> DST haI bsegs m L X -> rw_cells bsegs m (sp + -320) (FRM j32) ->
  1 <= ds_lookahead X -> ds_lookahead X < 2^31 -> (flush <> 0 \/ 262 <= ds_lookahead X) -> 0 <= flush < 2^32 ->
  evt bsegs (eq (MS (fastRA L sp gp tp x1 x5 x6 (SH128r L) (SH112r L) (wz (ds_lookahead X)) (wz 3) x12 x13 (wz (dl_As L + 5888)) x15 x16 x17 (SH88r L) (SH120r L) (SH140r L) (SH160r L) x29 x30 x31)
                    F (wz (if 3 <=? ds_lookahead X then FA_HASH else FA_MTEST)) fc None m (seg_rom bsegs)))
    (MS (fillRF x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31) F (wz FA_FILL_RA) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL LV.
  intros until j32. intros HA ST FRL L1 LB FL FR. unfold FRM, FRMF, fillRF, fastRA, fastA_slots, slowA_saved, FA_FILL_RA, FA_HASH, FA_MTEST, SH96r, SH172r, SH160r, SH128r, SH112r, SH88r, SH120r, SH140r, wnot in *. cbn [app] in FRL |- *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof FF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DST ST. open_A GA.
  zstep. zstep. zstep. if_false. zstep. zs. zstep. zstep.

  zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia; [| zstep; zstep; brF].
  all: zstep; brF.
  all: zstep; zstep; zstep; if_false; zstep; zs.
  all: zstep; zstep; zstep; zstep; zstep; zstep.
  all: if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
  all: first [ replace (3 <=? ds_lookahead X) with false by (symmetry; apply Z.leb_gt; lia) | replace (3 <=? ds_lookahead X) with true by (symmetry; apply Z.leb_le; lia) ].
  all: apply evt_done; reflexivity.
Qed.
End FW.
