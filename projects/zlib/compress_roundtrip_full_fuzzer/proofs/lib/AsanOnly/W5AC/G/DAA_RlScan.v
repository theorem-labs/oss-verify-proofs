(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/GzDAA/DAA_RlScan.v md5                                  *)
(* w5a-carry (            ): GzDAA/DAA_RlScan.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta d95f88f2e4b4e43429a525247056681e *)
(** * GzDAA.DAA_RlScan: deflate_rle's run scan on gzio's ASan image (gzio P2a)

            ..        : strstart > 0, prev = window[strstart - 1], three bytes against it (a mismatch goes through
            to the literal with match_length 0), then [rleA_inner]: rounds of eight compares (a5 = 8 * round,
    a6 = the shadow address of the round's first byte) up to strend = window + strstart + 258; each exit computes
    match_length = scan - strend + 258 (subw, addw) and clamps it to the lookahead (       ), then [rleA_send]
    stores it (       ) and goes to the match.  Every byte behind its shadow check (the window's chunk: all 0).
    As the plain [GzDA.Rl_scan]. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_slowA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_slowA_pass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.GzDAA.DAA_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.GzDAA.DAA_RlModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_RlDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_RlKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_RlKit2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_HfModelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_RlModelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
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
Ltac pick_inside :=
  lazymatch goal with
  | |- _ \/ _ => first [ left; pick_inside | right; pick_inside ]
  | |- _ /\ _ => split; lia
  | |- False => fail
  end.
Local Ltac footprint_after_store_with segs m a bs n Hn Ha Hl ::=
  repeat match goal with
  | MU : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_write_n Wq mq m a bs n Hn Ha Hl) in MU; [ | cbn [inside]; pick_inside ]
            | fail 100 "store outside the declared footprint:" a ]
  | WMo : wmono segs ?mq m |- _ => apply (wmono_write segs mq m (wa a) bs) in WMo
  | STq : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_write_n segs m loq hiq a bs n Hn Ha Hl) in STq
            | fail 100 "cannot transport stk hypothesis" STq ]
  end.

Lemma shr3_succ : forall x, 0 <= x -> Z.shiftr x 3 + SHB + 1 = Z.shiftr (x + 8) 3 + SHB.
Proof.
  intros x Hx. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  replace (x + 8) with (x + 1 * 8) by lia. rewrite Z.div_add by lia. lia.
Qed.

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
Hypothesis Gwin : u8arr asegs m (dl_Aw L) (av8 (ds_window X) (2 * wsG)).

(** the scan's end (       ): a1 = the clamped length *)
Definition SENDR (v : Z) : Prop :=
  forall (x1 x5 x6 x10 x12 x13 x14 x15 x16 x17 x31 : word),
    evt asegs Q (MS (rleRB L sp gp tp x1 x5 x6 x10 (wz v) x12 x13 x14 x15 x16 x17 x31) F (wz 0x90a14) fc None m (seg_rom asegs)).

Local Notation prev := (arr_get (ds_window X) (ds_strstart X - 1)).
Local Notation LEN := (rl_len (ds_window X) (ds_strstart X) (arr_get (ds_window X) (ds_strstart X - 1))).

Ltac rl_cmp i k :=
  pose proof (Hwb (ds_strstart X + i + k) ltac:(lia));
  ld8 Gwin (ds_window X) (2 * wsG) (dl_Aw L) (ds_strstart X + i + k) ltac:(assumption).

(** a mismatch's exit at        , a1 = the mismatching byte's address: the length lenv, then the clamp *)
Ltac rl_endA HE HL lenv :=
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

Lemma rleA_inner :
  SENDR (rl_clamp (ds_lookahead X) LEN) ->
  forall (n : nat) (i : Z) (x1 x5 x6 x11 x17 x31 : word), (1 <= n <= 32)%nat -> i = 8 * (32 - Z.of_nat n) ->
  rle_cmp_loop (S n) (ds_window X) prev (ds_strstart X + 2 + i) (ds_strstart X + 258) = LEN + ds_strstart X ->
  evt asegs Q (MS (rleRB L sp gp tp x1 x5 x6 (wz (dl_Aw L + ds_strstart X)) x11 (wz (ds_lookahead X)) (wz prev) (wz (dl_Aw L + ds_strstart X + 258))
                         (wz i) (wz (Z.shiftr (dl_Aw L + ds_strstart X + (i + 3)) 3 + SHB)) x17 x31)
                  F (wz 0x90704) fc None m (seg_rom asegs)).
Proof using AF HA INw Hwb Hss Hla RAw Gwin GR SZR.
  intros HE. unfold SENDR, rleRB, rleRA in HE.
  pose proof (Hwb (ds_strstart X - 1) ltac:(lia)) as PV.
  pose proof (rl_len_bound (ds_window X) (ds_strstart X) prev) as LB.
  induction n as [|n IH]; intros i x1 x5 x6 x11 x17 x31 Hn Hi RES; [lia|].
  unfold rleRB, rleRA.
  (* byte 3 of the round: its shadow through a6 *)
  zstep. zstep. zstep. zstep. if_false.
  rl_cmp i 3. zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  { assert (HL : LEN = i + 3).
    { rewrite (rcmp_round_mis _ _ _ _ _ 1%nat) in RES; [change (Z.of_nat 1) with 1 in RES; lia| lia| change (Z.of_nat 1) with 1; intros t Ht; lia|].
      change (Z.of_nat 1) with 1. replace (ds_strstart X + 2 + i + 1) with (ds_strstart X + i + 3) by lia. lia. }
    rl_endA HE HL (i + 3). }
  assert (E1 : arr_get (ds_window X) (ds_strstart X + 2 + i + 1) = prev)
    by (replace (ds_strstart X + 2 + i + 1) with (ds_strstart X + i + 3) by lia; lia).
  zstep. zstep. zstep. zstep. zstep. if_false.
  rl_cmp i 4. zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
  { assert (HL : LEN = i + 4).
    { rewrite (rcmp_round_mis _ _ _ _ _ 2%nat) in RES; [change (Z.of_nat 2) with 2 in RES; lia| lia| change (Z.of_nat 2) with 2; intros t Ht; assert (C : t = 1) by lia; subst t; assumption|].
      change (Z.of_nat 2) with 2. replace (ds_strstart X + 2 + i + 2) with (ds_strstart X + i + 4) by lia. lia. }
    rl_endA HE HL (i + 4). }
  assert (E2 : arr_get (ds_window X) (ds_strstart X + 2 + i + 2) = prev)
    by (replace (ds_strstart X + 2 + i + 2) with (ds_strstart X + i + 4) by lia; lia).
  zstep. zstep. zstep. zstep. zstep. if_false.
  rl_cmp i 5. zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
  { assert (HL : LEN = i + 5).
    { rewrite (rcmp_round_mis _ _ _ _ _ 3%nat) in RES; [change (Z.of_nat 3) with 3 in RES; lia| lia| change (Z.of_nat 3) with 3; intros t Ht; assert (C : t = 1 \/ t = 2) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 3) with 3. replace (ds_strstart X + 2 + i + 3) with (ds_strstart X + i + 5) by lia. lia. }
    rl_endA HE HL (i + 5). }
  assert (E3 : arr_get (ds_window X) (ds_strstart X + 2 + i + 3) = prev)
    by (replace (ds_strstart X + 2 + i + 3) with (ds_strstart X + i + 5) by lia; lia).
  zstep. zstep. zstep. zstep. zstep. if_false.
  rl_cmp i 6. zstep. if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
  { assert (HL : LEN = i + 6).
    { rewrite (rcmp_round_mis _ _ _ _ _ 4%nat) in RES; [change (Z.of_nat 4) with 4 in RES; lia| lia| change (Z.of_nat 4) with 4; intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 4) with 4. replace (ds_strstart X + 2 + i + 4) with (ds_strstart X + i + 6) by lia. lia. }
    rl_endA HE HL (i + 6). }
  assert (E4 : arr_get (ds_window X) (ds_strstart X + 2 + i + 4) = prev)
    by (replace (ds_strstart X + 2 + i + 4) with (ds_strstart X + i + 6) by lia; lia).
  zstep. zstep. zstep. zstep. zstep. if_false.
  rl_cmp i 7. zstep. if_cases K5; zify_cond K5; rewrite ?unsigned_lit in K5 by lia.
  { assert (HL : LEN = i + 7).
    { rewrite (rcmp_round_mis _ _ _ _ _ 5%nat) in RES; [change (Z.of_nat 5) with 5 in RES; lia| lia| change (Z.of_nat 5) with 5; intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 5) with 5. replace (ds_strstart X + 2 + i + 5) with (ds_strstart X + i + 7) by lia. lia. }
    rl_endA HE HL (i + 7). }
  assert (E5 : arr_get (ds_window X) (ds_strstart X + 2 + i + 5) = prev)
    by (replace (ds_strstart X + 2 + i + 5) with (ds_strstart X + i + 7) by lia; lia).
  zstep. zstep. zstep. zstep. zstep. if_false.
  rl_cmp i 8. zstep. if_cases K6; zify_cond K6; rewrite ?unsigned_lit in K6 by lia.
  { assert (HL : LEN = i + 8).
    { rewrite (rcmp_round_mis _ _ _ _ _ 6%nat) in RES; [change (Z.of_nat 6) with 6 in RES; lia| lia| change (Z.of_nat 6) with 6; intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/ t = 5) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 6) with 6. replace (ds_strstart X + 2 + i + 6) with (ds_strstart X + i + 8) by lia. lia. }
    rl_endA HE HL (i + 8). }
  assert (E6 : arr_get (ds_window X) (ds_strstart X + 2 + i + 6) = prev)
    by (replace (ds_strstart X + 2 + i + 6) with (ds_strstart X + i + 8) by lia; lia).
  zstep. zstep. zstep. zstep. zstep. if_false.
  rl_cmp i 9. zstep. if_cases K7; zify_cond K7; rewrite ?unsigned_lit in K7 by lia.
  { assert (HL : LEN = i + 9).
    { rewrite (rcmp_round_mis _ _ _ _ _ 7%nat) in RES; [change (Z.of_nat 7) with 7 in RES; lia| lia| change (Z.of_nat 7) with 7; intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/ t = 5 \/ t = 6) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 7) with 7. replace (ds_strstart X + 2 + i + 7) with (ds_strstart X + i + 9) by lia. lia. }
    rl_endA HE HL (i + 9). }
  assert (E7 : arr_get (ds_window X) (ds_strstart X + 2 + i + 7) = prev)
    by (replace (ds_strstart X + 2 + i + 7) with (ds_strstart X + i + 9) by lia; lia).
  zstep. zstep. zstep. zstep. zstep. if_false.
  rl_cmp i 10. zstep. zstep. if_cases K8; zify_cond K8; rewrite ?unsigned_lit in K8 by lia.
  { assert (HL : LEN = i + 10).
    { rewrite (rcmp_round_mis _ _ _ _ _ 8%nat) in RES; [change (Z.of_nat 8) with 8 in RES; lia| lia| change (Z.of_nat 8) with 8; intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/ t = 5 \/ t = 6 \/ t = 7) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 8) with 8. replace (ds_strstart X + 2 + i + 8) with (ds_strstart X + i + 10) by lia. lia. }
    zstep. zstep. rl_endA HE HL (i + 10). }
  assert (E8 : arr_get (ds_window X) (ds_strstart X + 2 + i + 8) = prev)
    by (replace (ds_strstart X + 2 + i + 8) with (ds_strstart X + i + 10) by lia; lia).
  rewrite rcmp_round_all in RES
    by (intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/ t = 5 \/ t = 6 \/ t = 7 \/ t = 8) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption).
  zstep. zstep. zstep. zstep. zstep. if_cases KL; zify_cond KL; rewrite ?unsigned_lit in KL by lia.
  -
    replace (i + 10 <? 258) with true in RES by (symmetry; apply Z.ltb_lt; lia).
    rewrite (shr3_succ (dl_Aw L + ds_strstart X + (i + 3))) by lia.
    replace (dl_Aw L + ds_strstart X + (i + 3) + 8) with (dl_Aw L + ds_strstart X + (i + 8 + 3)) by lia.
    apply (IH (i + 8)); [lia| lia| exact RES].
  -
    replace (i + 10 <? 258) with false in RES by (symmetry; apply Z.ltb_ge; lia).
    assert (HL : LEN = i + 10) by lia.
    zstep. zstep. zstep. rl_endA HE HL (i + 10).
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
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp.
Hypothesis IO : dio_sepAG haG L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Local Notation WI := (WINVR L wsG hsG lbG flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Local Notation ERB' := (ERB L wsG hsG lbG flush rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Local Notation ERM' := (ERM L wsG hsG lbG flush rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Lemma SC_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma SC_INw : In (dl_Aw L, 2 * wsG) (rt_live RT Σ). Proof. apply LV. do 3 right. left. reflexivity. Qed.

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRR, FRMR, rleA_slots, slowA_saved in FRL; cbn [app] in FRL.

(**        : the clamped length v stored as match_length, then the match at         *)
Lemma rleA_send : forall (Q : machine_state -> Prop) (mb : mem) (Y : deflate_state) (v : Z) (j0 j120 : list byte)
    (x1 x5 x6 x10 x12 x13 x14 x15 x16 x17 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb Y m zp1 zp2 zp3 zresv j0 j120 -> 3 <= v <= 258 ->
  ERM' Q mb (set_match_length Y v) j0 j120 ->
  evt asegs Q (MS (rleRB L sp gp tp x1 x5 x6 x10 (wz v) x12 x13 x14 x15 x16 x17 x31) F (wz 0x90a14) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W RV KM. winv_intro W.
  replace (ds_match_length (set_match_length Y v)) with v in KM by reflexivity.
  unfold ERM, rleRB, rleRA, RA_MATCH in KM. unfold rleRB, rleRA.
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
  zstep. zstep. zstep. if_false. zs.
  tr_groupsAGs MUf.
  fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (W2 : WI mb (set_match_length Y v) mm zp1 zp2 zp3 zresv j0 j120) end.
  { split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
    split; [unfold FRR, FRMR, rleA_slots, slowA_saved; cbn [app]; exact FRL|]. split.
    - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0| assumption| assumption].
    - split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM]. }
  zstep. brT.
  eapply KM. exact W2.
Qed.

(**        : no run, match_length 0, on to the literal *)
Lemma rleA_norun : forall (Q : machine_state -> Prop) (mb : mem) (Y : deflate_state) (j0 j120 : list byte)
    (x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb Y m zp1 zp2 zp3 zresv j0 j120 -> ds_match_length Y = 0 ->
  ERB' Q mb RA_LIT Y j0 j120 ->
  evt asegs Q (MS (rleRB L sp gp tp x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x31) F (wz 0x9085c) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W ML0 KL. pose proof W as W0. winv_intro W.
  unfold ERB, rleRB, rleRA, RA_LIT in KL. unfold rleRB, rleRA.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof SC_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM.
  open_DSTAGs ST. open_A GA.
  zstep. zstep. zstep. if_false. zs.
  zstep. brT.
  eapply KL. exact W0.
Qed.

(** the scan from its entry         (match_length already 0) to the literal or the match, the state [rl_scan Y] *)
Lemma rleA_scan : forall (Q : machine_state -> Prop) (mb : mem) (Y : deflate_state) (j0 j120 : list byte)
    (x1 x5 x6 x10 x11 x13 x14 x15 x16 x17 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb (set_match_length Y 0) m zp1 zp2 zp3 zresv j0 j120 ->
  trip_inv Y -> ds_w_size Y = wsG -> 3 <= ds_lookahead Y <= 65536 -> (0 < ds_strstart Y -> ds_strstart Y + 258 < 2 * wsG) ->
  (ds_match_length (rl_scan Y) < 3 -> ERB' Q mb RA_LIT (rl_scan Y) j0 j120) ->
  (3 <= ds_match_length (rl_scan Y) -> ERM' Q mb (rl_scan Y) j0 j120) ->
  evt asegs Q (MS (rleRB L sp gp tp x1 x5 x6 x10 x11 (wz (ds_lookahead Y)) x13 x14 x15 x16 x17 x31) F (wz RA_SCAN) fc None m (seg_rom asegs)).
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
  assert (NR : rl_scan Y = set_match_length Y 0 -> forall (y1 y5 y6 y10 y11 y12 y13 y14 y15 y16 y17 y31 : word),
            evt asegs Q (MS (rleRB L sp gp tp y1 y5 y6 y10 y11 y12 y13 y14 y15 y16 y17 y31) F (wz 0x9085c) fc None m (seg_rom asegs))).
  { intros ES y1 y5 y6 y10 y11 y12 y13 y14 y15 y16 y17 y31.
    apply (rleA_norun Q mb (set_match_length Y 0) j0 j120 y1 y5 y6 y10 y11 y12 y13 y14 y15 y16 y17 y31 F fc m zp1 zp2 zp3 zresv AM W0 eq_refl).
    rewrite <- ES. apply KL. rewrite ES. change (0 < 3). lia. }
  open_DSTAGs ST. pose proof Gwin as Gwin0. open_A GA. open_winGs Gwin.
  rewrite ?ml_win in Gwin. rewrite ?ml_ss, ?ml_la in *.
  unfold rleRB, rleRA, RA_SCAN. unfold rleRB, rleRA in NR.
  zstep. zstep. if_false.
  zs. rewrite ?ml_ss.
  zstep. if_cases KS0; zify_cond KS0; rewrite ?unsigned_lit in KS0 by lia.
  { (* strstart = 0 *)
    apply NR. apply rl_scan_short. right; left. lia. }
  specialize (SSB ltac:(lia)).
  pose proof (Hwb (ds_strstart Y - 1) ltac:(lia)) as PV.
  zstep. zstep. zstep. if_false.
  zs.
  zstep. zstep.
  zstep. zstep. zstep. zstep. if_false.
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
  pose proof (Hwb (ds_strstart Y + 1) ltac:(lia)) as P1.
  zstep. zstep. zstep. zstep. zstep. if_false.
  ld8 Gwin (ds_window Y) (2 * wsG) (dl_Aw L) (ds_strstart Y + 1) ltac:(exact P1).
  zstep. if_cases KP1; zify_cond KP1; rewrite ?unsigned_lit in KP1 by lia.
  { apply NR. apply rl_scan_short. right; right.
    rewrite (rcmpk_mis 3 _ _ _ 2%nat); [reflexivity| lia| |].
    - intros t Ht. change (Z.of_nat 2) with 2 in Ht. assert (C : t = 1) by lia. subst t.
      replace (ds_strstart Y - 1 + 1) with (ds_strstart Y) by lia. lia.
    - change (Z.of_nat 2) with 2. replace (ds_strstart Y - 1 + 2) with (ds_strstart Y + 1) by lia. lia. }
  pose proof (Hwb (ds_strstart Y + 2) ltac:(lia)) as P2.
  zstep. zstep. zstep. zstep. zstep. if_false.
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
  assert (SE : SENDR L sp gp tp Q F fc m (rl_clamp (ds_lookahead Y) (rl_len (ds_window Y) (ds_strstart Y) (arr_get (ds_window Y) (ds_strstart Y - 1))))).
  { unfold SENDR. intros y1 y5 y6 y10 y12 y13 y14 y15 y16 y17 y31.
    apply (rleA_send Q mb (set_match_length Y 0) _ j0 j120 y1 y5 y6 y10 y12 y13 y14 y15 y16 y17 y31 F fc m zp1 zp2 zp3 zresv AM W0 Rv).
    rewrite ml_ml2. exact KM. }
  zstep. zstep. zstep. zstep. zstep.
  rewrite ?(Z.add_comm SHB (Z.shiftr (dl_Aw L + ds_strstart Y + 3) 3)).
  apply (rleA_inner (hsG := hsG) (lbG := lbG) (SZR := mkSzR Y wsG hsG lbG (proj1 SZ) (proj1 (proj2 SZ)) (proj2 (proj2 SZ))) RT AF Σ L sp gp tp Y Q F fc m HA INw Hwb ltac:(lia) ltac:(lia) ltac:(lia) Gwin SE 32 0).
  - lia.
  - reflexivity.
  - unfold rl_len. replace (ds_strstart Y + 2 + 0) with (ds_strstart Y + 2) by lia. lia.
Qed.
End SC.
