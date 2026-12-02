(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/I_lift.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and numbers changed; 60 of its 158 lines of code are new or changed and 404 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzB/I_memmoveL.v of this fuzz target, with its module paths changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ITree Nodes Decode SysStep ImageA RzCPS NodesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_small R_m2s I_consts I_qck I_lkit RT_iface D_defs D_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import IcptGz R_imemmove I_amemmovew I_amemmove I_memmovew I_memmove I_readH.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.

Lemma range_side_h : forall d n lo usp, (forall i, 0 <= i < n -> usp <= d + i \/ d + i < lo) -> lo < usp -> 0 < n ->
  usp <= d \/ d + n <= lo.
Proof.
  intros d n lo usp H Hlu Hn. destruct (Z_le_gt_dec usp d) as [L|L]; [left; exact L| right].
  destruct (H 0 ltac:(lia)) as [E|E]; [lia|].
  destruct (Z_le_gt_dec (d + n) lo) as [L2|L2]; [exact L2|].
  destruct (H (lo - d) ltac:(lia)) as [E2|E2]; lia.
Qed.

Lemma outside_of_not_in_ranges_h : forall W x, ~ in_ranges W x -> outside W x.
Proof.
  induction W as [|[lo hi] W IH]; intros x H; [exact I|]. cbn [outside]. split.
  - intros Hx. apply H. exists lo, hi. split; [left; reflexivity| exact Hx].
  - apply IH. intros (l & h & Hin & Hx). apply H. exists l, h. split; [right; exact Hin| exact Hx].
Qed.

Section Lift.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis RIP : rip_stmt.
Hypothesis AF_MM : forall Σ m, ART RT Σ m -> amm_inited m /\ m2s_cells m.
Hypothesis AF_SHW : forall Σ m p n, ART RT Σ m -> 0 < n -> rng_class RT Σ p n -> qc_words m p n /\ region_in_mem p n.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, kHighShadowEnd in *; lia.

Lemma asta_evt_h : forall Σ PMc Pm Q, mat_stable PMc -> (forall ms, Pm ms -> evt bsegs Q ms) ->
  cps bsegs (ASTA RT Σ PMc Pm) (ASTA RT Σ PMc Q).
Proof using AF.
  intros Σ PMc Pm Q HM H. unfold ASTA.
  apply (ast_evt bsegs SEGTOP_A asegs_wx asegs_below); [apply mat_stable_and; [exact (af_mat_stable RT AF Σ)| exact HM]| exact H].
Qed.

Lemma chk_ok_of_h : forall Σ m p n, ART RT Σ m -> 0 <= n <= 2^40 -> (0 < n -> acc bsegs m p n /\ rng_class RT Σ p n) ->
  chk_ok m p n.
Proof using AF_SHW.
  intros Σ m p n ART0 Hn H. destruct (Z.eq_dec n 0) as [->|NZ].
  - split; [intros i Hi; lia| split; [intros Hc; lia| intros Hc; lia]].
  - destruct (H ltac:(lia)) as (AC & RC). destruct (AF_SHW Σ m p n ART0 ltac:(lia) RC) as (QW & RIM).
    split; [exact AC| split; [exact QW| intros _; split; [exact RIM| lia]]].
Qed.

Lemma icpt_after_h : forall Σ m m' usp lo (W : list (Z * Z)) d n,
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> lo <= usp -> usp <= USTACK_TOP ->
  munch W m m' -> wmono bsegs m m' ->
  (forall x, in_ranges W x -> (d <= x < d + n) \/ (lo <= x < usp)) ->
  (forall i, 0 <= i < n -> aclient (rt_live RT Σ) (rt_frames RT Σ) usp (d + i)) ->
  ART RT Σ m' /\ rt_pres_ex (rt_live RT Σ) (rt_frames RT Σ) usp d n m m'.
Proof using AF.
  intros Σ m m' usp lo W d n ART0 L1 L2 L3 MU WM HW HD. split.
  - apply (af_frame RT AF Σ m m' lo ART0 L1); [| exact WM].
    intros a Ha. apply MU. apply outside_of_not_in_ranges_h. intros Hin. destruct (HW _ Hin) as [Hd|Hs].
    + apply Ha. assert (E : bv_unsigned a = d + (bv_unsigned a - d)) by lia. rewrite E.
      specialize (HD (bv_unsigned a - d) ltac:(lia)).
      destruct HD as [H|[H|[H|[H|H]]]]; [left; lia| right; left; exact H| right; right; left; exact H
                                          | right; right; right; left; exact H| right; right; right; right; exact H].
    + apply Ha. left. ul.
  - intros a Ha Hout. apply MU. apply outside_of_not_in_ranges_h. intros Hin. destruct (HW _ Hin) as [Hd|Hs]; [exact (Hout Hd)|].
    destruct (aclient_split_h RT AF Σ m usp _ ART0 Ha); ul.
Qed.

Theorem asan_memmove_lift : memmove_icontract RT e_asan_memmove.
Proof using AF RIP AF_MM AF_SHW.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m d s bs lo
    FDO MST -> -> -> DS S47 NB BS CSRC CDST ART0 MI0 CALL.
  intros T c Hc Hk.
  set (n := Z.of_nat (length bs)) in *.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  destruct CALL as (ST & LOW & LOR & SPT & SPA).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  destruct (AF_MM Σ m ART0) as (IN & M2S).
  destruct CSRC as (CS & SEPS). destruct CDST as (CD & DCL & DWR).
  assert (CHS : chk_ok m s n) by (apply (chk_ok_of_h Σ m s n ART0); [lia| exact CS]).
  assert (CHD : chk_ok m d n) by (apply (chk_ok_of_h Σ m d n ART0); [lia| exact CD]).
  destruct (wr_at_rw_CB m d n DWR ltac:(lia)) as (junk & DST).
  unfold n in DST. rewrite Nat2Z.id in DST.
  assert (SEPD : n = 0 \/ d + n <= lo \/ usp <= d).
  { destruct (Z.eq_dec n 0) as [E|NE]; [left; exact E| right].
    destruct (range_side_h d n lo usp); [| ul| lia| right; lia| left; lia].
    intros i Hi. destruct (aclient_split_h RT AF Σ m usp (d + i) ART0 (DCL i Hi)); [left; lia| right; ul]. }
  assert (RS : n = 0 \/ s + n <= 2^47).
  { destruct (Z.eq_dec n 0) as [E|NE]; [left; exact E| right]. destruct CHS as (_ & _ & RO). destruct (RO ltac:(lia)) as (RIM & _).
    unfold region_in_mem, kLowMemEnd, kHighShadowEnd, kHighMemEnd in RIM. lia. }
  assert (SH : s + n <= 2^47) by (destruct RS; lia).
  assert (W1 : evt bsegs (amemmove_post ra (Z_to_bv 64 usp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc d bs lo m)
                 (entry_st ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 d) (Z_to_bv 64 s) (Z_to_bv 64 n) a3 a4 a5 a6 a7
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_asan_memmove m)).
  { unfold entry_st, e_asan_memmove. rewrite ESP.
    apply (amemmove_spec RIP) with (s := s) (junk := junk); try reflexivity; try assumption; rewrite ?(unsigned_lit usp) by ul; try ul;
      try assumption. }
  lazymatch type of W1 with evt bsegs _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W1) end.
  clear W1.
  apply (cps_realizes bsegs _ _ _ c (asta_evt_h Σ PMc _ _ MST W1') Hc). intros c1 Hc1. apply Hk.
  unfold icpt_post. eapply ASTA_conseq; [exact Hc1|]. intros ms PO.
  unfold amemmove_post in PO.
  destruct PO as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI & ST' & DB).
  rewrite (unsigned_lit usp) in MU, ST' by ul.
  destruct (icpt_after_h Σ m m' usp lo _ d n ART0 LOW ltac:(ul) ltac:(ul) MU WM) as (ART' & PRES).
  { intros x (l & h & Hin & Hx). cbn in Hin. destruct Hin as [E|[E|[]]]; injection E as <- <-; [left; lia| right; ul]. }
  { intros i Hi. apply DCL. exact Hi. }
  exists m'. split; [rewrite ESP; do 15 eexists; reflexivity|].
  split; [split; [exact ART'| split; [exact MI| split; [exact WM| exact ST']]]|].
  split; [exact PRES| exact DB].
Qed.

(* the memmove interceptor, entered through its trampoline __wrap_memmove (0x56c04: j 0x57948) *)
Theorem memmove_lift : memmove_icontract RT e_memmove.
Proof using AF RIP AF_MM AF_SHW.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m d s bs lo
    FDO MST -> -> -> DS S47 NB BS CSRC CDST ART0 MI0 CALL.
  intros T c Hc Hk.
  set (n := Z.of_nat (length bs)) in *.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  destruct CALL as (ST & LOW & LOR & SPT & SPA).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  destruct (AF_MM Σ m ART0) as (IN & M2S).
  destruct CSRC as (CS & SEPS). destruct CDST as (CD & DCL & DWR).
  assert (CHS : chk_ok m s n) by (apply (chk_ok_of_h Σ m s n ART0); [lia| exact CS]).
  assert (CHD : chk_ok m d n) by (apply (chk_ok_of_h Σ m d n ART0); [lia| exact CD]).
  destruct (wr_at_rw_CB m d n DWR ltac:(lia)) as (junk & DST).
  unfold n in DST. rewrite Nat2Z.id in DST.
  assert (SEPD : n = 0 \/ d + n <= lo \/ usp <= d).
  { destruct (Z.eq_dec n 0) as [E|NE]; [left; exact E| right].
    destruct (range_side_h d n lo usp); [| ul| lia| right; lia| left; lia].
    intros i Hi. destruct (aclient_split_h RT AF Σ m usp (d + i) ART0 (DCL i Hi)); [left; lia| right; ul]. }
  assert (RS : n = 0 \/ s + n <= 2^47).
  { destruct (Z.eq_dec n 0) as [E|NE]; [left; exact E| right]. destruct CHS as (_ & _ & RO). destruct (RO ltac:(lia)) as (RIM & _).
    unfold region_in_mem, kLowMemEnd, kHighShadowEnd, kHighMemEnd in RIM. lia. }
  assert (SH : s + n <= 2^47) by (destruct RS; lia).
  assert (W1 : evt bsegs (memmovei_post ra (Z_to_bv 64 usp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc d bs lo m)
                 (entry_st ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 d) (Z_to_bv 64 s) (Z_to_bv 64 n) a3 a4 a5 a6 a7
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_memmove m)).
  { unfold entry_st, e_memmove. rewrite ESP.
    pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
    step.
    apply (memmovei_spec RIP) with (s := s) (junk := junk); try reflexivity; try assumption; rewrite ?(unsigned_lit usp) by ul;
      try ul; try assumption. }
  lazymatch type of W1 with evt bsegs _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W1) end.
  clear W1.
  apply (cps_realizes bsegs _ _ _ c (asta_evt_h Σ PMc _ _ MST W1') Hc). intros c1 Hc1. apply Hk.
  unfold icpt_post. eapply ASTA_conseq; [exact Hc1|]. intros ms PO.
  unfold memmovei_post in PO.
  destruct PO as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI & ST' & DB).
  rewrite (unsigned_lit usp) in MU, ST' by ul.
  destruct (icpt_after_h Σ m m' usp lo _ d n ART0 LOW ltac:(ul) ltac:(ul) MU WM) as (ART' & PRES).
  { intros x (l & h & Hin & Hx). cbn in Hin. destruct Hin as [E|[E|[]]]; injection E as <- <-; [left; lia| right; ul]. }
  { intros i Hi. apply DCL. exact Hi. }
  exists m'. split; [rewrite ESP; do 15 eexists; reflexivity|].
  split; [split; [exact ART'| split; [exact MI| split; [exact WM| exact ST']]]|].
  split; [exact PRES| exact DB].
Qed.

End Lift.
