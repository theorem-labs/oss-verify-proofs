(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/GzDAA/DAB_RlScan.v md5                                  *)
(*              (pc-inflate, RT-both DAB relocations): W5B/GzDAA/DAB_RlScan.v from live:BOBGzDAB/DAB_RlScan.v, source md5                                  *)
(** * GzDAB.DAB_RlScan: deflate_rle's run scan on gzio's both image (gzio 2b, B rle arm)

            ..         and         ..        : strstart > 0 (else        : match_length 0, the literal), scan =
    window + strstart, prev = scan[-1], three bytes against it (a mismatch goes to        ), then [rleB_inner]: rounds
    of eight compares (a5 = 8 * round, a6 = scan + a5; bytes a6 + 3 .. a6 + 10) up to strend = scan + 258; each exit
    computes match_length = p - strend + 258 (subw, addiw at        ) and clamps it to the lookahead (       ), then
    [rleB_send] stores it (       ) and goes to the match (       , a0 = 2, a3 = match_length).  Every byte is behind
    its shadow check (the window's chunk: all 0, the branch to the partial-check stub not taken) and every pointer
    step behind UBSan's wrap / null check (the branch to the trap         not taken: [ustep]).  The model is
    [GzDAA.DAA_RlModel]'s, unchanged; the walk is [GzDAA.DAA_RlScan]'s ASan side with [GzUW.UW_Rl_scan]'s UBSan side. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBLib.ZZExN.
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
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Core.P.Z_slow_kit
  ubsan_halts.W5U.U.Z_lmatch_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.FillWinModel
  ubsan_halts.Z.DeflateSafe ubsan_halts.Z.RefDeflFast6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZG_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_slowA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_slowA_pass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.GzDAA.DAA_Model
  Asan.GzDAA.DAA_RlModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_RlDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_RlKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_RlKit2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (
  applier): winner W5BR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.
(* GzBO.BOImage dropped: bosegs is RtImageB.rtb_psegs below *)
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
(** a shadow check of a fully addressable byte: address (srli, add), the shadow load (0), its branch not taken *)
Ltac shck := zstep; zstep; zstep; zstep; if_false.
(** one UBSan check (a branch to the trap), not taken *)
Ltac utr := ustep RB_TRAP.

(** ** The rounds *)

Section RSCAN.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (sp : Z) (gp tp : word).
Variables (X : deflate_state) (Q : machine_state -> Prop) (F : bvmap 5 word) (fc : fcsr0) (m : mem).
Context `{SZR : szR X wsG hsG lbG}.
Hypothesis HA : ART RT Σ m.
Hypothesis INw : In (dl_Aw L, 2 * wsG) (rt_live RT Σ).
Hypothesis Hwb : forall j, 0 <= j < 2 * wsG -> 0 <= arr_get (ds_window X) j < 256.
Hypothesis Hss : 1 <= ds_strstart X /\ ds_strstart X + 258 < 2 * wsG.
Hypothesis Hla : 3 <= ds_lookahead X <= 65536.
Hypothesis RAw : 0 < dl_Aw L /\ dl_Aw L mod 16 = 0 /\ dl_Aw L + 2 * wsG <= 2^47.
Hypothesis Gwin : u8arr bosegs m (dl_Aw L) (av8 (ds_window X) (2 * wsG)).

(** the scan's end (       ): a3 = the clamped length *)
Definition SENDB (v : Z) : Prop :=
  forall (x1 x5 x10 x11 x14 x15 x16 x17 x26 x29 x30 x31 : word),
    evt bosegs Q (MS (rleRB L sp gp tp x1 x5 x10 x11 (wz (ds_lookahead X)) (wz v) x14 x15 x16 x17 x26 x29 x30 x31) F (wz 0x90604) fc None m
                    (seg_rom bosegs)).

Local Notation prev := (arr_get (ds_window X) (ds_strstart X - 1)).
Local Notation LEN := (rl_len (ds_window X) (ds_strstart X) (arr_get (ds_window X) (ds_strstart X - 1))).

Ltac rl_cmp i k :=
  pose proof (Hwb (ds_strstart X + i + k) ltac:(lia));
  ld8 Gwin (ds_window X) (2 * wsG) (dl_Aw L) (ds_strstart X + i + k) ltac:(assumption).

(** a mismatch's exit at        , a1 = the mismatching byte's address: the length lenv (subw, addiw), then the clamp
    (bltu a3, a2: taken = lenv < lookahead) *)
Ltac rl_endB HE HL lenv :=
  zs; zs;
  try change 18446744073709551615 with (Z.ones 64); rewrite ?Z.land_ones by lia;
  rewrite ?ubsan_halts.W5U.U.Z_lmatch_model.swrap32_mod64 by lia;
  try change (Z.ones 64) with 18446744073709551615;
  first
  [ lazymatch goal with |- context [wz (?p + - (dl_Aw L + ds_strstart X + 258) + 258)] =>
      replace (wz (p + - (dl_Aw L + ds_strstart X + 258) + 258)) with (wz lenv) by (f_equal; lia) end
  | lazymatch goal with |- context [wz (?p - (dl_Aw L + ds_strstart X + 258) + 258)] =>
      replace (wz (p - (dl_Aw L + ds_strstart X + 258) + 258)) with (wz lenv) by (f_equal; lia) end ];
  rewrite HL in HE;
  let KB := fresh "KB" in
  zstep; if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia;
  [ rewrite (clamp_lt (ds_lookahead X) lenv ltac:(lia)) in HE; apply HE
  | zstep; rewrite (clamp_ge (ds_lookahead X) lenv ltac:(lia)) in HE; apply HE ].

(** an earlier byte t of the round (1 <= t < j) matched: its fact E<t> is in context *)
Ltac pick_E t :=
  try (destruct (Z.eq_dec t 1) as [->|?]; [assumption|]);
  try (destruct (Z.eq_dec t 2) as [->|?]; [assumption|]);
  try (destruct (Z.eq_dec t 3) as [->|?]; [assumption|]);
  try (destruct (Z.eq_dec t 4) as [->|?]; [assumption|]);
  try (destruct (Z.eq_dec t 5) as [->|?]; [assumption|]);
  try (destruct (Z.eq_dec t 6) as [->|?]; [assumption|]);
  try (destruct (Z.eq_dec t 7) as [->|?]; [assumption|]);
  lia.

(** the round's byte k (3 .. 9): its shadow, the byte, the compare (a mismatch exits), the wrap check of its address *)
Ltac rl_byte HE RES i k j KN :=
  zstep; shck; rl_cmp i k; zstep; if_cases KN; zify_cond KN; rewrite ?unsigned_lit in KN by lia;
  [ let HL := fresh "HL" in
    assert (HL : LEN = i + k)
      by (rewrite (rcmp_round_mis _ _ _ _ _ j) in RES;
          [ cbn [Z.of_nat Pos.of_succ_nat] in RES; lia | lia
          | intros t Ht; cbn [Z.of_nat Pos.of_succ_nat] in Ht; pick_E t
          | cbn [Z.of_nat Pos.of_succ_nat]; replace (ds_strstart X + 2 + i + (k - 2)) with (ds_strstart X + i + k) by lia; lia ]);
    rl_endB HE HL (i + k)
  | utr ].

Lemma rleB_inner :
  SENDB (rl_clamp (ds_lookahead X) LEN) ->
  forall (n : nat) (i : Z) (x1 x5 x11 x16 x17 x26 x29 x30 x31 : word), (1 <= n <= 32)%nat -> i = 8 * (32 - Z.of_nat n) ->
  rle_cmp_loop (S n) (ds_window X) prev (ds_strstart X + 2 + i) (ds_strstart X + 258) = LEN + ds_strstart X ->
  evt bosegs Q (MS (rleRB L sp gp tp x1 x5 (wz (dl_Aw L + ds_strstart X)) x11 (wz (ds_lookahead X)) (wz prev)
                         (wz (dl_Aw L + ds_strstart X + 258)) (wz i) x16 x17 x26 x29 x30 x31)
                  F (wz RB_SCAN_LOOP) fc None m (seg_rom bosegs)).
Proof using AF HA INw Hwb Hss Hla RAw Gwin GR SZR.
  intros HE. unfold SENDB, rleRB, rleRA in HE.
  pose proof (Hwb (ds_strstart X - 1) ltac:(lia)) as PV.
  pose proof (rl_len_bound (ds_window X) (ds_strstart X) prev) as LB.
  induction n as [|n IH]; intros i x1 x5 x11 x16 x17 x26 x29 x30 x31 Hn Hi RES; [lia|].
  unfold rleRB, rleRA, RB_SCAN_LOOP.
  (* a6 = scan + i, its wrap check against -3 *)
  zstep. zstep. utr.
  rl_byte HE RES i 3 1%nat K1.
  assert (E1 : arr_get (ds_window X) (ds_strstart X + 2 + i + 1) = prev)
    by (replace (ds_strstart X + 2 + i + 1) with (ds_strstart X + i + 3) by lia; lia).
  rl_byte HE RES i 4 2%nat K2.
  assert (E2 : arr_get (ds_window X) (ds_strstart X + 2 + i + 2) = prev)
    by (replace (ds_strstart X + 2 + i + 2) with (ds_strstart X + i + 4) by lia; lia).
  rl_byte HE RES i 5 3%nat K3.
  assert (E3 : arr_get (ds_window X) (ds_strstart X + 2 + i + 3) = prev)
    by (replace (ds_strstart X + 2 + i + 3) with (ds_strstart X + i + 5) by lia; lia).
  rl_byte HE RES i 6 4%nat K4.
  assert (E4 : arr_get (ds_window X) (ds_strstart X + 2 + i + 4) = prev)
    by (replace (ds_strstart X + 2 + i + 4) with (ds_strstart X + i + 6) by lia; lia).
  rl_byte HE RES i 7 5%nat K5.
  assert (E5 : arr_get (ds_window X) (ds_strstart X + 2 + i + 5) = prev)
    by (replace (ds_strstart X + 2 + i + 5) with (ds_strstart X + i + 7) by lia; lia).
  rl_byte HE RES i 8 6%nat K6.
  assert (E6 : arr_get (ds_window X) (ds_strstart X + 2 + i + 6) = prev)
    by (replace (ds_strstart X + 2 + i + 6) with (ds_strstart X + i + 8) by lia; lia).
  rl_byte HE RES i 9 7%nat K7.
  assert (E7 : arr_get (ds_window X) (ds_strstart X + 2 + i + 7) = prev)
    by (replace (ds_strstart X + 2 + i + 7) with (ds_strstart X + i + 9) by lia; lia).
  (* byte 10: its shadow through a1 = a6 + 10, the byte loaded at 10(a6), then a1 = i + 8 and the compare; a
     mismatch exits through         (a0 = scan + i + 8, a1 = a0 + 2) *)
  zstep. shck. rl_cmp i 10. zstep. zstep.
  if_cases K8; zify_cond K8; rewrite ?unsigned_lit in K8 by lia.
  { assert (HL : LEN = i + 10).
    { rewrite (rcmp_round_mis _ _ _ _ _ 8%nat) in RES; [change (Z.of_nat 8) with 8 in RES; lia| lia| change (Z.of_nat 8) with 8; intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/ t = 5 \/ t = 6 \/ t = 7) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 8) with 8. replace (ds_strstart X + 2 + i + 8) with (ds_strstart X + i + 10) by lia. lia. }
    zstep. zstep. rl_endB HE HL (i + 10). }
  assert (E8 : arr_get (ds_window X) (ds_strstart X + 2 + i + 8) = prev)
    by (replace (ds_strstart X + 2 + i + 8) with (ds_strstart X + i + 10) by lia; lia).
  rewrite rcmp_round_all in RES
    by (intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/ t = 5 \/ t = 6 \/ t = 7 \/ t = 8) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption).
  (* a6 = i + 2, a5 = i + 8, a7 = 250, bltu a6, a7: another round, or (i + 2 >= 250) all 258 matched *)
  zstep. zstep. zstep. zstep. if_cases KL; zify_cond KL; rewrite ?unsigned_lit in KL by lia.
  - replace (i + 10 <? 258) with true in RES by (symmetry; apply Z.ltb_lt; lia).
    apply (IH (i + 8)); [lia| lia| exact RES].
  - replace (i + 10 <? 258) with false in RES by (symmetry; apply Z.ltb_ge; lia).
    assert (HL : LEN = i + 10) by lia.
    zstep. zstep. zstep. rl_endB HE HL (i + 10).
Qed.
End RSCAN.

(** ** The scan, under the walk-side invariant *)

Section SC.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 : word).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp.
Hypothesis IO : dio_sepAG haG L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Local Notation WI := (WINVR L wsG hsG lbG flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0).
Local Notation ERB' := (ERB L wsG hsG lbG flush rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0).
Local Notation ERM' := (ERM L wsG hsG lbG flush rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0).
Lemma SC_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma SC_INw : In (dl_Aw L, 2 * wsG) (rt_live RT Σ). Proof. apply LV. do 3 right. left. reflexivity. Qed.

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRR, FRMR, rleB_slots, slowA_saved in FRL; cbn [app] in FRL.

(**        : the clamped length v stored as match_length (behind its shadow check), then the match at         *)
Lemma rleB_send : forall (Q : machine_state -> Prop) (mb : mem) (Y : deflate_state) (v : Z)
    (x1 x5 x10 x11 x14 x15 x16 x17 x26 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono bosegs mb m' -> ART RT Σ m') ->
  WI mb Y m zp1 zp2 zp3 zresv -> 3 <= v <= 258 ->
  ERM' Q mb (set_match_length Y v) ->
  evt bosegs Q (MS (rleRB L sp gp tp x1 x5 x10 x11 (wz (ds_lookahead Y)) (wz v) x14 x15 x16 x17 x26 x29 x30 x31) F (wz 0x90604) fc None m
                  (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W RV KM. winv_intro W.
  replace (ds_match_length (set_match_length Y v)) with v in KM by reflexivity.
  unfold ERM, rleRB, rleRA, RB_MATCH in KM. unfold rleRB, rleRA.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof SC_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUf.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. pose proof (lag_Ss _ _ _ _ _ LAY) as QSs. unfold apart, sh_apart in Qzs, QSs.
  open_DSTAGs ST. open_A GA.
  (* the shadow of match_length (t3), its branch not taken; sw a3, 0(s5) *)
  zstep. zstep. if_false. zs.
  tr_groupsAGs MUf.
  fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (W2 : WI mb (set_match_length Y v) mm zp1 zp2 zp3 zresv) end.
  { split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
    split; [unfold FRR, FRMR, rleB_slots, slowA_saved; cbn [app]; exact FRL|]. split.
    - constructor; [exn_5; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0| assumption| assumption].
    - split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM]. }
  (* a0 = 2, bltu a0, a3: taken (3 <= v) *)
  zstep. zstep. brT.
  eapply KM. exact W2.
Qed.

(**        : no run (match_length 0, behind its shadow check), a0 = 2, bgeu a0, a3: taken, on to the literal *)
Lemma rleB_norun : forall (Q : machine_state -> Prop) (mb : mem) (Y : deflate_state)
    (x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x26 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono bosegs mb m' -> ART RT Σ m') ->
  WI mb Y m zp1 zp2 zp3 zresv -> ds_match_length Y = 0 ->
  ERB' Q mb RB_LIT Y ->
  evt bosegs Q (MS (rleRB L sp gp tp x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x26 x29 x30 x31) F (wz RB_MLQ) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W ML0 KL. pose proof W as W0. winv_intro W.
  unfold ERB, rleRB, rleRA, RB_LIT in KL. unfold rleRB, rleRA, RB_MLQ.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof SC_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM.
  open_DSTAGs ST. open_A GA.
  zstep. zstep. if_false. zs.
  zstep. zstep. brT.
  eapply KL. exact W0.
Qed.

(** the scan from its entry         (match_length already 0) to the literal or the match, the state [rl_scan Y] *)
Lemma rleB_scan : forall (Q : machine_state -> Prop) (mb : mem) (Y : deflate_state)
    (x1 x5 x10 x11 x13 x14 x15 x16 x17 x26 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono bosegs mb m' -> ART RT Σ m') ->
  WI mb (set_match_length Y 0) m zp1 zp2 zp3 zresv ->
  trip_inv Y -> ds_w_size Y = wsG -> 3 <= ds_lookahead Y <= 65536 -> (0 < ds_strstart Y -> ds_strstart Y + 258 < 2 * wsG) ->
  (ds_match_length (rl_scan Y) < 3 -> ERB' Q mb RB_LIT (rl_scan Y)) ->
  (3 <= ds_match_length (rl_scan Y) -> ERM' Q mb (rl_scan Y)) ->
  evt bosegs Q (MS (rleRB L sp gp tp x1 x5 x10 x11 (wz (ds_lookahead Y)) x13 x14 x15 x16 x17 x26 x29 x30 x31) F (wz RB_SCAN) fc None m
                  (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W TI WS LA SSB KL KM. pose proof W as W0. winv_intro W.
  pose proof (ti_wb _ TI) as Hwb. pose proof (ti_str _ TI) as Rss. pose proof (ti_sl _ TI) as Rsl. rewrite WS in Hwb, Rsl.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof SC_INs as INs. pose proof SC_INw as INw.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM.
  assert (HA : ART RT Σ m) by exact (AM m MU WM).
  (* no run: through         to the literal with match_length 0 *)
  assert (NR : rl_scan Y = set_match_length Y 0 -> forall (y1 y5 y10 y11 y12 y13 y14 y15 y16 y17 y26 y29 y30 y31 : word),
            evt bosegs Q (MS (rleRB L sp gp tp y1 y5 y10 y11 y12 y13 y14 y15 y16 y17 y26 y29 y30 y31) F (wz RB_MLQ) fc None m (seg_rom bosegs))).
  { intros ES y1 y5 y10 y11 y12 y13 y14 y15 y16 y17 y26 y29 y30 y31.
    apply (rleB_norun Q mb (set_match_length Y 0) y1 y5 y10 y11 y12 y13 y14 y15 y16 y17 y26 y29 y30 y31 F fc m zp1 zp2 zp3 zresv AM W0 eq_refl).
    rewrite <- ES. apply KL. rewrite ES. change (0 < 3). lia. }
  open_DSTAGs ST. pose proof Gwin as Gwin0. open_A GA. open_winGs Gwin.
  rewrite ?ml_win in Gwin. rewrite ?ml_ss, ?ml_la in *.
  unfold rleRB, rleRA, RB_SCAN. unfold rleRB, rleRA, RB_MLQ in NR.
  (* the shadow of strstart (s11), its branch not taken; lwu a0 = strstart; beq a0, 0 *)
  zstep. zstep. if_false.
  zs. rewrite ?ml_ss.
  zstep. if_cases KS0; zify_cond KS0; rewrite ?unsigned_lit in KS0 by lia.
  { (* strstart = 0 *)
    apply NR. apply rl_scan_short. right; left. lia. }
  specialize (SSB ltac:(lia)).
  pose proof (Hwb (ds_strstart Y - 1) ltac:(lia)) as PV.
  (* the shadow of &window ((s + 96) >> 3 in s9), not taken; ld a1 = window; a0 = window + strstart; UBSan: a0 < a1,
     a1 = 0, a0 = 0, a0 = 1 *)
  zstep. zstep. zstep. if_false.
  zs.
  zstep. utr. utr. utr. zstep. utr.
  (* a1 = scan - 1, its shadow, not taken; its wrap check; the shadow of scan; prev = *a1; that shadow's branch *)
  zstep. shck. utr.
  zstep. zstep. zstep.
  ld8 Gwin (ds_window Y) (2 * wsG) (dl_Aw L) (ds_strstart Y - 1) ltac:(exact PV).
  zstep. if_false.
  pose proof (Hwb (ds_strstart Y) ltac:(lia)) as P0.
  ld8 Gwin (ds_window Y) (2 * wsG) (dl_Aw L) (ds_strstart Y) ltac:(exact P0).
  zstep. if_cases KP0; zify_cond KP0; rewrite ?unsigned_lit in KP0 by lia.
  { apply NR. apply rl_scan_short. right; right.
    rewrite (rcmpk_mis 3 _ _ _ 1%nat); [reflexivity| lia| |].
    - intros t Ht. change (Z.of_nat 1) with 1 in Ht. lia.
    - change (Z.of_nat 1) with 1. replace (ds_strstart Y - 1 + 1) with (ds_strstart Y) by lia. lia. }
  utr.
  pose proof (Hwb (ds_strstart Y + 1) ltac:(lia)) as P1.
  zstep. shck.
  ld8 Gwin (ds_window Y) (2 * wsG) (dl_Aw L) (ds_strstart Y + 1) ltac:(exact P1).
  zstep. if_cases KP1; zify_cond KP1; rewrite ?unsigned_lit in KP1 by lia.
  { apply NR. apply rl_scan_short. right; right.
    rewrite (rcmpk_mis 3 _ _ _ 2%nat); [reflexivity| lia| |].
    - intros t Ht. change (Z.of_nat 2) with 2 in Ht. assert (C : t = 1) by lia. subst t.
      replace (ds_strstart Y - 1 + 1) with (ds_strstart Y) by lia. lia.
    - change (Z.of_nat 2) with 2. replace (ds_strstart Y - 1 + 2) with (ds_strstart Y + 1) by lia. lia. }
  utr.
  pose proof (Hwb (ds_strstart Y + 2) ltac:(lia)) as P2.
  zstep. shck.
  ld8 Gwin (ds_window Y) (2 * wsG) (dl_Aw L) (ds_strstart Y + 2) ltac:(exact P2).
  zstep. if_cases KP2; zify_cond KP2; rewrite ?unsigned_lit in KP2 by lia.
  { apply NR. apply rl_scan_short. right; right.
    rewrite (rcmpk_mis 3 _ _ _ 3%nat); [reflexivity| lia| |].
    - intros t Ht. change (Z.of_nat 3) with 3 in Ht. assert (C : t = 1 \/ t = 2) by lia.
      destruct C as [C|C]; subst t; [replace (ds_strstart Y - 1 + 1) with (ds_strstart Y) by lia| replace (ds_strstart Y - 1 + 2) with (ds_strstart Y + 1) by lia]; lia.
    - change (Z.of_nat 3) with 3. replace (ds_strstart Y - 1 + 3) with (ds_strstart Y + 2) by lia. lia. }
  (* three matched: the scan's state, then the rounds *)
  assert (EOK : rle_cmpk 3 (ds_window Y) (arr_get (ds_window Y) (ds_strstart Y - 1)) (ds_strstart Y - 1) = (ds_strstart Y + 2, true)).
  { rewrite rcmpk_all; [f_equal; lia|]. intros t Ht. change (Z.of_nat 3) with 3 in Ht.
    assert (C : t = 1 \/ t = 2 \/ t = 3) by lia.
    destruct C as [C|[C|C]]; subst t;
      [replace (ds_strstart Y - 1 + 1) with (ds_strstart Y) by lia
      | replace (ds_strstart Y - 1 + 2) with (ds_strstart Y + 1) by lia
      | replace (ds_strstart Y - 1 + 3) with (ds_strstart Y + 2) by lia]; lia. }
  pose proof (rl_scan_ok Y ltac:(unfold MIN_MATCH; lia) ltac:(lia) EOK) as EQ.
  assert (Rv : 3 <= rl_clamp (ds_lookahead Y) (rl_len (ds_window Y) (ds_strstart Y) (arr_get (ds_window Y) (ds_strstart Y - 1))) <= 258).
  { pose proof (rl_len_bound (ds_window Y) (ds_strstart Y) (arr_get (ds_window Y) (ds_strstart Y - 1))). unfold rl_clamp.
    destruct (Z.ltb_spec (ds_lookahead Y) (rl_len (ds_window Y) (ds_strstart Y) (arr_get (ds_window Y) (ds_strstart Y - 1)))); lia. }
  rewrite EQ in KM. rewrite ml_ml in KM. specialize (KM ltac:(lia)).
  assert (SE : SENDB L sp gp tp Y Q F fc m (rl_clamp (ds_lookahead Y) (rl_len (ds_window Y) (ds_strstart Y) (arr_get (ds_window Y) (ds_strstart Y - 1))))).
  { unfold SENDB. intros y1 y5 y10 y11 y14 y15 y16 y17 y26 y29 y30 y31.
    apply (rleB_send Q mb (set_match_length Y 0) _ y1 y5 y10 y11 y14 y15 y16 y17 y26 y29 y30 y31 F fc m zp1 zp2 zp3 zresv AM W0 Rv).
    rewrite ml_ml2. exact KM. }
  (* the wrap check of strend (a1 = -259, bltu a1, a0: not taken), a5 = 0, a4 = scan + 258 *)
  zstep. utr. zstep. zstep.
  apply (rleB_inner (hsG := hsG) (lbG := lbG) (SZR := mkSzR Y wsG hsG lbG (proj1 SZ) (proj1 (proj2 SZ)) (proj2 (proj2 SZ))) RT AF Σ L sp gp tp Y Q F fc m HA INw Hwb ltac:(lia) ltac:(lia) ltac:(lia) Gwin SE 32 0).
  - lia.
  - reflexivity.
  - unfold rl_len. replace (ds_strstart Y + 2 + 0) with (ds_strstart Y + 2) by lia. lia.
Qed.
End SC.
