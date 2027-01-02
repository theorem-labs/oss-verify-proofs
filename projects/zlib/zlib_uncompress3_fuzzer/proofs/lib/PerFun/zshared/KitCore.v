(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: the names that the walks for any image use, with the section variable segs in
   place of the ASan image asegs, one module per source file, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AKit.v (lines 73-74, 77-96: land_ones_l,
   sel_mask_true, bytes_at_read8, bytes_at_agree), into the module ZAKit;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AKitQ.v (lines 29-42, 60-70, 90-115:
   rw_C1x4_to_C4, rw_C4_to_C1x4, stk_cb, stk_of_cb, u64arr_snoc, u64arr_nil, u64arr_one), into the module ZAKitQ;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/MonadF.v (lines 113-114, 119-120,
   127-128, 134-135, 171-177, 207-221, 249: M, implAM, implAM_ret, implAM_unr, implAM_evt, implAM_from_evt,
   implAM_sysk), into the module SymMonadF, with implAM renamed implAMg and segs as its first argument, at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; and copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AKit2.v (lines 34-36, 38-53 at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67: snapshot, xport and carry, which that file keeps), into the module
   WalkLtac, with the image read from the goal and from the type of the wmono hypothesis in place of asegs; lia's entry
   points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof
   using lines that clear unused section variables on 16 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 3 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/zshared/KitCore.v, SHA-256
   5ffc761c349b5ccad507241725e052fe252e2735e29d282d18901cffec37f5a5; the target's name and the library's path; names of
   files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/KitCore.v,
   SHA-256 4333dfa8edd7c58d2ce409ec4c39d78114ee03ec9572253de05c788a1188ea1d; with the module paths of this target. *)
(* KitCore.v: names of the ASan kit that the walks for any image use, stated for any image [segs] so that a walk loads
   them without the ASan image: the modules ZAKit, ZAKitQ and SymMonadF, which the walks Import.  The module WalkLtac
   holds the tactics snapshot, xport and carry for any image: they read the image from the goal and from the type of the
   wmono hypothesis (AlrgPShared.v, P3.v and the module PopPShared of ck/C78.v Import it). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require MemAnd3More
  Cells
  MachineStepsAndNumberGoals RegsEquivAnd2More.
Import MemAnd3More.Mem Cells MachineStepsAndNumberGoals.Step
  RegsEquivAnd2More.Frame.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Arr ITree
  Nodes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.ExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require ITreeA
  NodesAAndSysStepF.
Import ITreeA NodesAAndSysStepF.NodesA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require StdioAnd5More.
Import StdioAnd5More.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require KitCore.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require C8_1_general KitCore_general.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* From AsanW/AKit.v, for any image (that file keeps its own, for the ASan image asegs). *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Module ZAKit.
Import AsanW.KitCore.AImg AsanW.KitCore.ABase AsanW.KitCore.AKit.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section ZKIT.
Context {rc : runConstT} {segs : list Segment}.
Lemma land_ones_l : forall y, 0 <= y < 2^64 -> Z.land 18446744073709551615 y = y.
Proof using . ltac2:(PinC.pin_clear [@segs]). intros. rewrite Z.land_comm. change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia. apply
  Z.mod_small. lia. Qed.
Lemma sel_mask_true : forall (c : bool) x, c = true -> 0 <= x < 2^64 ->
  Z.land ((0 - Z.b2z c) mod 18446744073709551616) x = x.
Proof using . ltac2:(PinC.pin_clear [@segs]). intros c x -> Hx. cbn [Z.b2z]. replace ((0 - 1) mod 18446744073709551616)
  with 18446744073709551615 by
  reflexivity. apply land_ones_l. exact Hx. Qed.
Lemma bytes_at_read8 : forall m a (v : word),
  bytes_at segs m a (le8 v) -> ov_read_bytes segs m (wa a) 8 = Some (le8 v).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros m a v H.
  assert (L : length (le8 v) = 8%nat) by apply length_le8.
  pose proof (bytes_at_ov_read segs m a (le8 v) 0 8 H ltac:(rewrite L; lia)) as R.
  rewrite Z.add_0_r in R. rewrite R. f_equal.
Qed.
Lemma bytes_at_agree : forall m m' a bs,
  bytes_at segs m a bs -> (forall i, a <= i < a + Z.of_nat (length bs) -> m' (wa i) = m (wa i)) ->
  bytes_at segs m' a bs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros m m' a bs (H0 & H1 & HB) HM. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite <- (HB i Hi). unfold mrd. rewrite HM by lia. reflexivity.
Qed.
End ZKIT.
End ZAKit.

(* Cells of single bytes, stack cells and arrays of words, for any image. *)
Module ZAKitQ.
Import AsanW.KitCore.AImg AsanW.KitCore.ABase C8_1_general.AKitQ AsanW.KitCore.AKitQ.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section ZKIT.
Context {rc : runConstT} {segs : list Segment}.
Lemma rw_C1x4_to_C4 : forall m A (b0 b1 : Z), 0 <= b0 < 256 -> 0 <= b1 < 256 ->
  rw_cells segs m A [C1 (Z_to_bv 8 b0); C1 (Z_to_bv 8 b1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] ->
  rw_cells segs m A [C4 (Z_to_bv 64 (b0 + 256 * b1))].
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros m A b0 b1 H0 H1 H. eapply rw_cells_recast; [exact H| cbn; tauto| | reflexivity].
  cbn [cells_bytes cbytes app]. rewrite le4_two_bytes by lia. reflexivity.
Qed.
Lemma rw_C4_to_C1x4 : forall m A (b0 b1 : Z), 0 <= b0 < 256 -> 0 <= b1 < 256 ->
  rw_cells segs m A [C4 (Z_to_bv 64 (b0 + 256 * b1))] ->
  rw_cells segs m A [C1 (Z_to_bv 8 b0); C1 (Z_to_bv 8 b1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)].
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros m A b0 b1 H0 H1 H. eapply rw_cells_recast; [exact H| cbn; tauto| | reflexivity].
  cbn [cells_bytes cbytes app]. rewrite le4_two_bytes by lia. reflexivity.
Qed.
Lemma stk_cb : forall m lo hi, stk segs m lo hi -> lo <= hi ->
  exists bs, rw_cells segs m lo [CB (Z.to_nat (hi - lo)) bs].
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros m lo hi ST Hle. destruct (stk_carve segs m lo hi (Z.to_nat (hi - lo)) ST ltac:(lia)) as [_ [bs H]].
  exists bs. rewrite Z2Nat.id in H by lia. replace (hi - (hi - lo)) with lo in H by lia. exact H.
Qed.
Lemma stk_of_cb : forall m lo n bs, rw_cells segs m lo [CB (Z.to_nat n) bs] -> 0 <= n -> stk segs m lo (lo + n).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros m lo n bs H Hn. pose proof (stk_of_rw_cells segs m lo _ H) as S. cbn [cells_size csize] in S.
  rewrite Nat.add_0_r, Z2Nat.id in S by lia. exact S.
Qed.
Lemma u64arr_snoc : forall m A ws (w : word),
  u64arr segs m A ws -> rw_cells segs m (A + 8 * Z.of_nat (length ws)) [C8 w] ->
  u64arr segs m A (ws ++ [w]).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros m A ws w [HB HW] [[_ HB2] HW2]. cbn [cells_bytes cbytes app cells_size csize Nat.add] in HB2, HW2.
  rewrite app_nil_r in HB2. split.
  - rewrite u64s_app. cbn [u64s app]. rewrite app_nil_r. apply bytes_at_app. split; [exact HB|].
    rewrite u64s_length. replace (A + Z.of_nat (8 * length ws)) with (A + 8 * Z.of_nat (length ws)) by lia. exact HB2.
  - rewrite length_app. cbn [length]. destruct HW as (H0 & H1 & HW). destruct HW2 as (_ & H3 & HW2).
    split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z_lt_le_dec i (8 * Z.of_nat (length ws))); [apply HW; lia|].
    replace (A + i) with (A + 8 * Z.of_nat (length ws) + (i - 8 * Z.of_nat (length ws))) by lia. apply HW2. lia.
Qed.
Lemma u64arr_nil : forall m A, 0 <= A -> A <= 2^64 -> u64arr segs m A [].
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros m A H0 H1. split.
  - split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
Qed.
Lemma u64arr_one : forall m A (w : word), rw_cells segs m A [C8 w] -> u64arr segs m A [w].
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros m A w H. pose proof (rw_cells_bound segs m A _ H) as B. cbn [cells_size csize Nat.add] in B.
  change [w] with ([] ++ [w]). apply u64arr_snoc; [apply u64arr_nil; lia|]. cbn [length Z.of_nat Z.mul]. rewrite
    Z.add_0_r. exact H.
Qed.
End ZKIT.
End ZAKitQ.

(* From AsanW/MonadFAndAProto.v (module MonadF), for any image (that file keeps its own, for the ASan image asegs). *)
Module SymMonadF.
Import AsanW.KitCore.AImg AsanW.KitCore.AProto KitCore_general.MonadF AsanW.KitCore.MonadF.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Section Segs.
Variable segs : list Segment.
Section ImplAMG.
Context {St : Type}.
  Local Notation M := (StdioAnd5More.Monad.M St).
Local Open Scope mspec_scope.
  Definition implAMg {A} (RNG : footprint) (c : M A) (s : St) (Q : A -> St -> machine_state -> Prop) (ms :
    machine_state) : Prop :=
    implS segs RNG (c s) (epostF (postF RNG Q)) ms.
  Lemma implAM_ret : forall {A} RNG (a : A) s Q ms, evtF segs RNG (Q a s) ms -> implAMg RNG (mret a) s Q ms.
  Proof using segs St. ltac2:(PinC.pin_clear [@segs; @St]). intros A RNG a s Q ms H. unfold implAMg, mret. apply
    implF_ret_ok. cbn. eapply evtF_mono; [exact H|]. intros;
    split; auto. Qed.
  Lemma implAM_unr : forall {A} RNG s (Q : A -> St -> machine_state -> Prop) ms, implAMg RNG munr s Q ms.
  Proof using segs St. ltac2:(PinC.pin_clear [@segs; @St]). intros. unfold implAMg, munr. apply implF_ret_unr. Qed.
  Lemma implAM_evt : forall {A} RNG (c : M A) s Q P ms,
    evtF segs RNG P ms -> (forall ms', P ms' -> implAMg RNG c s Q ms') -> implAMg RNG c s Q ms.
  Proof using segs St. ltac2:(PinC.pin_clear [@segs; @St]). intros A RNG c s Q P ms H K. unfold implAMg in *. eapply
    implF_evtF; eauto. Qed.
  Lemma implAM_from_evt : forall {A} RNG (c : M A) s Q ms,
    evtF segs RNG (fun ms' => implAMg RNG c s Q ms') ms -> implAMg RNG c s Q ms.
  Proof using segs St. ltac2:(PinC.pin_clear [@segs; @St]). intros A RNG c s Q ms H. eapply implAM_evt; [exact H|].
    intros ms' H'; exact H'. Qed.
  Lemma implAM_sysk : forall {A B} RNG (n : node) (dec : resp -> option A) (k : A -> M B) (s : St) Q ms,
    match n with NMmap _ _ _ _ | NMunmap _ _ | NBrk _ | NMprotect _ _ _ => False | _ => True end ->
    evtF segs RNG (fun ms1 => at_nodeA segs n RNG ms1 /\
                            (forall rsp a, dec rsp = Some a -> implAMg RNG (k a) s Q (nret ms1 rsp))) ms ->
    implAMg RNG (mbind (msys n dec) k) s Q ms.
  Proof using segs St. ltac2:(PinC.pin_clear [@segs; @St]).
    intros A B RNG n dec k s Q ms Hn H. unfold implAMg, mbind, msys, ebind, enode in *. cbn [ITree.bind ITreeA.implF].
    eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
    intros rsp RNG' HF.
    assert (ER : RNG' = RNG).
    { destruct HF as [HF _]. destruct n; try destruct Hn; cbn in HF; exact HF. }
    subst RNG'. destruct (dec rsp) as [a|] eqn:E; cbn [ITree.bind fst snd].
    - exact (Hk rsp a E).
    - apply implF_ret_unr.
  Qed.
End ImplAMG.
End Segs.
End CANSEC1.
Arguments implAMg segs {St A} RNG c s Q ms.
End SymMonadF.

(* The tactics that carry cell facts over a store, for any image. *)
Module WalkLtac.
Import C8_1_general.AKit AsanW.KitCore.AKit.
Import MachineSteps_MStateAndPropExec.MState.
Ltac snapshot W MUx WMx :=
  lazymatch goal with |- evtF ?segs _ _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl W m) as MUx; pose proof (wmono_refl segs m) as WMx end.
Ltac xport H MUx WMx tac :=
  lazymatch type of WMx with wmono ?segs _ _ =>
  lazymatch type of MUx with munch ?W ?m0 ?m =>
  lazymatch type of H with
  | rw_cells _ m0 ?A ?cs =>
    apply (rw_cells_transport segs W m0 m A cs) in H;
    [ | exact MUx | exact WMx | cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ fst snd
      length]; tac ]
  | u64arr _ m0 ?A ?xs =>
    apply (u64arr_transport segs W m0 m A xs) in H;
    [ | exact MUx | exact WMx | cbn [disjoint_from fst snd]; rewrite ?upd_length; tac ]
  | u32arr _ m0 ?A ?xs =>
    apply (u32arr_transport segs W m0 m A xs) in H;
    [ | exact MUx | exact WMx | cbn [disjoint_from fst snd]; rewrite ?upd_length; tac ]
  | stk _ m0 ?lo ?hi =>
    apply (stk_transport_disjoint segs W m0 m lo hi) in H;
      [ | exact MUx | exact WMx | cbn [disjoint_from fst snd]; tac ]
  end end end.
Ltac carry H MUx WMx tac := unbox H; xport H MUx WMx tac.
End WalkLtac.
