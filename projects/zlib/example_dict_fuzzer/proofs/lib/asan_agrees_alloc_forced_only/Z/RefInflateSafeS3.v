(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: its proofs adapted for zlib/example_dict_fuzzer. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InflateArms.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ItProof.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefZApi.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefUpdWin1.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateInit1.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateInit_run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateRel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateCtx.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflate_runA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateSafeD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateSafeT.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateSafeH.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateSafeK.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateSafeA1.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateSafeS1.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateSafeS2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Ltac csplit := lazymatch goal with |- _ /\ _ => split; csplit | _ => idtac end.

Lemma init_u16_range : forall g base i, 0 <= init_u16 g base i < 65536.
Proof.
  intros g base i. unfold init_u16.
  pose proof (wrap8_range (g (base + 2 * i))). pose proof (wrap8_range (g (base + 2 * i + 1))). lia.
Qed.
Lemma init_u32_range : forall g base i, 0 <= init_u32 g base i < 2 ^ 32.
Proof.
  intros g base i. unfold init_u32.
  pose proof (init_u16_range g base (2 * i)). pose proof (init_u16_range g base (2 * i + 1)). lia.
Qed.

Lemma INV_fresh : forall init b wb, ir2_bad wb = false -> INV (ireset_s (s_pre init b wb)).
Proof.
  intros init b wb Hbad.
  pose proof (ir2_ranges wb Hbad) as (Rw & Rb & Rwb).
  assert (WZ : ir2_wb wb = 0 -> ir2_wrap wb <> 0).
  { unfold ir2_wb, ir2_wrap. destruct (Z.ltb_spec wb 0); [lia|]. intros _. rewrite Z.shiftr_div_pow2 by lia.
    assert (0 <= wb / 2 ^ 4) by (apply Z.div_pos; lia). lia. }
  unfold INV. unfold ireset_s, s_pre, is_of_oracle. sacc.
  split; [|split; [exact HB_0 | mred; sacc; split; [intros _; lia | intros X; exfalso; lia]]].
  unfold CORE. sacc. unfold iarr_u16_of, iarr_u32_of. rewrite ?arr_len_init.
  pose proof (init_u32_range (fun _ => 0) (lay_length lay_ref) 0) as LR.
  repeat match goal with |- _ /\ _ => split end;
    first [ reflexivity | lia | exact LR
          | intros X; exfalso; first [exact (X eq_refl) | lia]
          | intros X0; split; [reflexivity | apply WZ; exact X0]
          | intros; lia ].
Qed.

Theorem setdict_INV : forall s zc dict ch s' zr,
  INV s -> ipure (inflateSetDictionary_m hooks_pure s zc dict) ch = Some (s', zr) -> INV s'.
Proof.
  intros s zc dict ch s' zr HI E. pose proof HI as (HC & HBs & HM).
  pose proof HC as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & _).
  unfold ipure, inflateSetDictionary_m in E. rewrite (INV_check s HI) in E.
  destruct (negb (is_wrap s =? 0) && negb (is_mode s =? DICT)) eqn:G1.
  { unfold sret in E. cbn [fst] in E. assert (E2 : s = s') by (injection E; intros _ X; exact X). subst s'. exact HI. }
  match type of E with context [if ?c then sret (s, zret0 _ Z_DATA_ERROR) else _] => destruct c eqn:G2 end.
  { unfold sret in E. cbn [fst] in E. assert (E2 : s = s') by (injection E; intros _ X; exact X). subst s'. exact HI. }

  assert (WB : is_wbits s <> 0).
  { intros W. destruct (C9 W) as [_ WR]. rewrite (proj2 (Z.eqb_neq _ _) WR) in G1. cbn [negb andb] in G1.
    apply Bool.negb_false_iff in G1. apply Z.eqb_eq in G1. rewrite G1 in HM. revert HM. mred. intros [X _]. exact (X W). }
  unfold sbind in E. rewrite updatewindow_pure in E. cbn [mbind fst snd] in E. unfold uw_pure in E.
  pose proof (zlength_nonneg dict) as LD.
  assert (TAIL : forall base, CORE base -> is_window_blk base <> None ->
            MF (is_mode s) base (is_hold s) (is_bits s) -> is_hold base = is_hold s -> is_bits base = is_bits s -> is_mode base = is_mode s ->
            INV (iset_havedict (updw_core base (arr_of_list dict) (zlength dict) (zlength dict)) 1)).
  { intros base HCb HBb HMb Eh Eb Em.
    pose proof (updw_core_fields base (arr_of_list dict) (zlength dict) (zlength dict)) as F. cbv zeta in F. decompose [and] F.
    unfold INV. sacc.
    repeat match goal with H : ?f (updw_core ?ba ?x ?y ?y) = ?f ?ba |- context [?f (updw_core ?ba ?x ?y ?y)] => rewrite H end.
    rewrite Em, Eh, Eb.
    split; [|split; [exact HBs|]].
    - pose proof (CORE_updw base (arr_of_list dict) (zlength dict) (zlength dict) HCb HBb LD) as HC2.
      core_keep HC2. apply CORE_length. exact HC2.
    - apply (MF_ext _ base); first [ sacc; assumption | sacc; congruence | exact HMb ]. }
  Ltac getE E s' := apply (f_equal (fun o => match o with Some p => fst p | None => s' end)) in E; cbn [fst] in E; rewrite <- E.
  destruct (is_window_blk s) as [b|] eqn:EB.
  - cbn [sret fst] in E. getE E s'.
    apply TAIL; [exact HC | rewrite EB; intros X; discriminate X | exact HM | reflexivity | reflexivity | reflexivity].
  - destruct ch as [[b g]|].
    + cbn [sret fst] in E. getE E s'.
      apply (TAIL (iset_window (iset_window_blk s (Some b)) (iarr_u8_of g 0 (shl32 1 (is_wbits s))))).
      * apply CORE_fresh_window; [exact HC | exact EB | exact WB].
      * sacc. intros X; discriminate X.
      * apply (MF_ext _ s); first [sacc; reflexivity | exact HM].
      * reflexivity. * reflexivity. * reflexivity.
    + cbn [sret fst] in E. getE E s'.
      unfold INV. sacc. split; [core_keep HC; apply CORE_length; exact HC|]. split; [exact HBs|]. mred. split; reflexivity.
Qed.

