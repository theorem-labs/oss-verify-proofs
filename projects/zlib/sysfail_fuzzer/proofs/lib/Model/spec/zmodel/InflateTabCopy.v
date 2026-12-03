(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate InflateTabCopy to the zlib scripted driver library from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/ISLayout.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateTabSame.
Local Open Scope Z_scope.

 
Definition cpa (LF DF S : Z) (c : codeptr) : Z :=
  match c with CDyn ofs => S + 1384 + 4 * ofs | CLenfix => LF | CDistfix => DF end.

 
Definition in_codes (S p : Z) : bool := (S + 1384 <=? p) && (p <=? S + 7156).

 
Definition reb (S C p : Z) : Z := if (S + 1384 <=? p) && (p <=? S + 7156) then C + 1384 + (p - (S + 1384)) else p.



Definition reb_dc (S C lc dc : Z) : Z :=
  if (S + 1384 <=? lc) && (lc <=? S + 7156) then C + 1384 + (dc - (S + 1384)) else dc.



Definition cp_rng (c : codeptr) : Prop := match c with CDyn ofs => 0 <= ofs < 1444 | _ => True end.

 
Definition tabs_out (LF DF S : Z) : Prop := ~ (S + 1384 <= LF <= S + 7156) /\ ~ (S + 1384 <= DF <= S + 7156).

Lemma tabs_out_below : forall LF DF S, LF < S + 1384 -> DF < S + 1384 -> tabs_out LF DF S.
Proof. intros LF DF S H1 H2. split; lia. Qed.
Lemma tabs_out_above : forall LF DF S, S + 7156 < LF -> S + 7156 < DF -> tabs_out LF DF S.
Proof. intros LF DF S H1 H2. split; lia. Qed.

 
Lemma in_codes_cdyn : forall LF DF S c, cp_rng c -> tabs_out LF DF S ->
  in_codes S (cpa LF DF S c) = InflateTabSame.cdyn c.
Proof.
  intros LF DF S c R [OL OD]. unfold in_codes. destruct c as [o| |]; cbn [cpa InflateTabSame.cdyn cp_rng] in *.
  - apply andb_true_intro. split; apply Z.leb_le; lia.
  - destruct (Z.leb_spec (S + 1384) LF); destruct (Z.leb_spec LF (S + 7156)); cbn [andb]; try reflexivity.
    exfalso. apply OL. lia.
  - destruct (Z.leb_spec (S + 1384) DF); destruct (Z.leb_spec DF (S + 7156)); cbn [andb]; try reflexivity.
    exfalso. apply OD. lia.
Qed.

 
Theorem reb_cpa : forall LF DF S C c, cp_rng c -> tabs_out LF DF S -> reb S C (cpa LF DF S c) = cpa LF DF C c.
Proof.
  intros LF DF S C c R TO. pose proof (in_codes_cdyn LF DF S c R TO) as E. unfold in_codes in E. unfold reb. rewrite E.
  destruct c as [o| |]; cbn [InflateTabSame.cdyn cpa]; [lia| reflexivity| reflexivity].
Qed.



Theorem copy_cells_same : forall LF DF S C s, InflateTabSame.tab_same s ->
  cp_rng (is_lencode s) -> cp_rng (is_distcode s) -> tabs_out LF DF S ->
  reb S C (cpa LF DF S (is_lencode s)) = cpa LF DF C (is_lencode s)
  /\ reb_dc S C (cpa LF DF S (is_lencode s)) (cpa LF DF S (is_distcode s)) = cpa LF DF C (is_distcode s).
Proof.
  intros LF DF S C s T RL RD TO. split; [exact (reb_cpa LF DF S C _ RL TO)|].
  pose proof (in_codes_cdyn LF DF S _ RL TO) as EL. unfold in_codes in EL. unfold reb_dc. rewrite EL.
  unfold InflateTabSame.tab_same in T. rewrite T. clear EL T RL.
  destruct (is_distcode s) as [o| |]; cbn [InflateTabSame.cdyn cpa]; [lia| reflexivity| reflexivity].
Qed.

Theorem copy_cells_orig : forall LF DF S C s, InflateTabSame.TABS s ->
  cp_rng (is_lencode s) -> cp_rng (is_distcode s) -> tabs_out LF DF S ->
  reb S C (cpa LF DF S (is_lencode s)) = cpa LF DF C (is_lencode s)
  /\ reb_dc S C (cpa LF DF S (is_lencode s)) (cpa LF DF S (is_distcode s)) = cpa LF DF C (is_distcode s).
Proof. intros LF DF S C s T. exact (copy_cells_same LF DF S C s (proj1 T)). Qed.



Theorem copy_dc_guard : forall LF DF S s, InflateTabSame.TABS s ->
  cp_rng (is_lencode s) -> cp_rng (is_distcode s) -> tabs_out LF DF S ->
  in_codes S (cpa LF DF S (is_lencode s)) = true ->
  S + 1384 <= cpa LF DF S (is_distcode s) < S + 1384 + 4 * 1444.
Proof.
  intros LF DF S s T RL RD TO H. rewrite (in_codes_cdyn LF DF S _ RL TO) in H.
  rewrite (InflateTabSame.tabs_same s T) in H. clear T RL.
  destruct (is_distcode s) as [o| |]; cbn [InflateTabSame.cdyn cpa cp_rng] in *; [lia| discriminate H| discriminate H].
Qed.



Theorem copy_cells_differ : forall LF DF S C o, 0 <= o < 1444 -> tabs_out LF DF S -> C <> S ->
  reb_dc S C (cpa LF DF S (CDyn o)) (cpa LF DF S CDistfix) <> cpa LF DF C CDistfix.
Proof.
  intros LF DF S C o R TO NE. pose proof (in_codes_cdyn LF DF S (CDyn o) R TO) as E. unfold in_codes in E.
  unfold reb_dc. rewrite E. cbn [InflateTabSame.cdyn cpa]. lia.
Qed.

 
Lemma reb_alt : forall S C p,
  (if (S + 1384 <=? p) && (p <=? S + 1384 + 5772) then C + 1384 + (p - (S + 1384)) else p) = reb S C p.
Proof. intros S C p. unfold reb. replace (S + 1384 + 5772) with (S + 7156) by lia. reflexivity. Qed.
Lemma reb_dc_alt : forall S C lc dc,
  (if (S + 1384 <=? lc) && (lc <=? S + 1384 + 5772) then C + 1384 + (dc - (S + 1384)) else dc) = reb_dc S C lc dc.
Proof. intros S C lc dc. unfold reb_dc. replace (S + 1384 + 5772) with (S + 7156) by lia. reflexivity. Qed.
