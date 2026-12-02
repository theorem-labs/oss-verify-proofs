(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Inflate.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.InflateArms.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateSafeD.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateSafeD.InftreesCoverage.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateSafeH.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.ItProof.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefZApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefUpdWin1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateRel.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateInit1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateUpdw_run.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateInit_run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateCtx.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflate_runA.
Module RefInflate_runA := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflate_runA.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflate_runA.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateSafeD.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateSafeH.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateSafeT.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateSafeH.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateSafeK.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateSafeF3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateSafeA1.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateSafeA2.
Module RefInflateSafeA2 := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateSafeA2.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateSafeA4.
Module RefInflateSafeA4 := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateSafeA4.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateSafeA5.
Module RefInflateSafeA5 := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateSafeA5.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require ItRep.
Module ItRep := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.ItRep.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateSafeR.
Module RefInflateSafeR := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateSafeR.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateSafeA6.
Module RefInflateSafeA6 := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateSafeA6.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateSafeS1.
Module RefInflateSafeS1 := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateSafeS1.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateSafeS1.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateSafeS2.
Module RefInflateSafeS2 := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateSafeS2.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateSafeS2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Ltac csplit := lazymatch goal with |- _ /\ _ => split; csplit | _ => idtac end.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Theorem inflate_INV : forall s zc flush ch s' zr,
  INV s -> zcall_wf zc -> ipure (inflate_m ivar_ref hooks_pure s zc flush) ch = Some (s', zr) -> INV s'.
Proof.
  intros s zc flush ch s' zr HI Hz E.
  unfold ipure in E. rewrite (inflate_m_W0 hooks_pure) in E by (apply INV_check; exact HI).
  destruct (WINV_entry s zc HI Hz) as [HW HP].
  pose proof (inf_loop_post flush (W0 s zc) HW HP) as L.
  destruct (inf_loop ivar_ref flush (W0 s zc)) as [stop w'].
  destruct stop as [|rc].
  - destruct L as [HW' _]. destruct w' as [s1 c1 r1].
    destruct (inf_leave hooks_pure flush (mkW s1 c1 r1) ch) as [p| | |] eqn:EL; try discriminate E.
    destruct p as [[s2 zr2] ch']. cbn [fst] in E.
    assert (E2 : s2 = s') by (injection E; intros _ X; exact X). subst s2.
    exact (inf_leave_INV flush s1 c1 r1 ch s' zr2 ch' HW' EL).
  - destruct L as [_ HI']. unfold sret in E. cbn [fst] in E.
    assert (E2 : w_s w' = s') by (injection E; intros _ X; exact X). rewrite <- E2. exact HI'.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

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

Theorem init_INV : forall zc wb ch s zr,
  ipure (inflateInit2_m ivar_ref hooks_pure zc wb) ch = Some (Some s, zr) -> INV s.
Proof.
  intros zc wb ch s zr E. unfold ipure in E. rewrite (inflateInit2_m_eq hooks_pure) in E.
  unfold sbind in E. cbn [zalloc hooks_pure mbind fst snd] in E.
  destruct ch as [[b init]|].
  - destruct (ir2_bad wb) eqn:Hbad.
    + unfold sbind in E. cbn [zfree hooks_pure mbind fst snd sret] in E. discriminate E.
    + unfold sret in E. cbn [fst] in E.
      assert (E2 : ireset_s (s_pre init b wb) = s) by (injection E; intros _ X; exact X).
      rewrite <- E2. apply INV_fresh. exact Hbad.
  - unfold sret in E. cbn [fst] in E. discriminate E.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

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
  (* [comment removed for export] *)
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

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Theorem ireach_INV : forall st, ireach st -> INV st.
Proof.
  intros st H. induction H.
  - eapply init_INV. eassumption.
  - eapply inflate_INV; eassumption.
  - eapply setdict_INV; eassumption.
Qed.

(* [comment removed for export] *)
Theorem ireach_WINV : forall st zc, ireach st -> zcall_wf zc ->
  WINV (W0 st zc) /\ PHI (W0 st zc) < 64 * (ic_avail_in (w_c (W0 st zc)) + ic_avail_out (w_c (W0 st zc)) + 64).
Proof. intros st zc HR Hz. exact (WINV_entry st zc (ireach_INV st HR) Hz). Qed.

(* [comment removed for export] *)
Theorem inflate_safe_gen : forall (arm_ok : Z -> iw -> bool) flush,
  (forall w, WINV w -> arm_ok flush w = true) ->
  forall st zc, ireach st -> zcall_wf zc -> loop_ok arm_ok flush (W0 st zc) = true.
Proof.
  intros arm_ok flush OK st zc HR Hz.
  destruct (ireach_WINV st zc HR Hz) as [HW HP].
  unfold loop_ok. change (okstep arm_ok flush) with (okstep' flush arm_ok).
  exact (iter_ok flush arm_ok OK _ _ HW HP).
Qed.
