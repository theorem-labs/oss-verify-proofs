(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate SA_A27_frame to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/F_printf_core_common.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma le8_of_bytes27A : forall bs : list byte, length bs = 8%nat -> le8 (le_bytes_to_word bs) = bs.
Proof.
  intros bs HL. unfold le8, word_to_le_bytes, le_bytes_to_word.
  pose proof (F_fmt_fp_lib.bytes_le_to_Z_range bs) as HR. rewrite HL in HR. change (2 ^ (8 * Z.of_nat 8))%Z with (2^64)%Z in HR.
  rewrite unsigned_lit by lia. rewrite <- HL. apply F_fmt_fp_lib.Z_to_le_bytes_to_Z.
Qed.

Lemma cb8_c8_27A : forall m A pre post bs,
  rw_cells psegsAS m A (pre ++ CB 8 bs :: post) -> rw_cells psegsAS m A (pre ++ C8 (le_bytes_to_word bs) :: post).
Proof.
  intros m A pre post bs [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [H2 H3]]. cbn in H2.
  split; [split|].
  - apply cells_wf_app. split; [exact H1|]. split; [exact I | exact H3].
  - rewrite !cells_bytes_app in *. cbn [cells_bytes cbytes] in Hb |- *. rewrite le8_of_bytes27A by exact H2. exact Hb.
  - rewrite !cells_size_app in *. cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

Lemma cb8_word27A : forall m A bs, rw_cells psegsAS m A [CB 8 bs] -> rw_cells psegsAS m A [C8 (le_bytes_to_word bs)].
Proof. intros m A bs H. exact (cb8_c8_27A m A [] [] bs H). Qed.

 
Local Ltac cut1 R R1 A' :=
  apply (proj1 (rw_cells_app psegsAS _ _ [_] _)) in R; destruct R as [R1 R];
  cbn [cells_size csize Nat.add] in R;
  lazymatch type of R with rw_cells _ _ ?X _ => replace X with A' in R by lia end.

Lemma band88_split27A : forall m S (lo : list byte), rw_cells psegsAS m S [CB 88 lo] ->
  exists (l0 : list byte) (w40 w48 w56 w64 w72 w80 : word),
    rw_cells psegsAS m S [CB 40 l0] /\ rw_cells psegsAS m (S + 40) [C8 w40] /\ rw_cells psegsAS m (S + 48) [C8 w48]
    /\ rw_cells psegsAS m (S + 56) [C8 w56] /\ rw_cells psegsAS m (S + 64) [C8 w64] /\ rw_cells psegsAS m (S + 72) [C8 w72]
    /\ rw_cells psegsAS m (S + 80) [C8 w80].
Proof.
  intros m S lo H.
  assert (L : length lo = 88%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  assert (R : rw_cells psegsAS m S [CB 40 (firstn 40 lo); CB 8 (firstn 8 (skipn 40 lo)); CB 8 (firstn 8 (skipn 48 lo));
                                     CB 8 (firstn 8 (skipn 56 lo)); CB 8 (firstn 8 (skipn 64 lo)); CB 8 (firstn 8 (skipn 72 lo));
                                     CB 8 (skipn 80 lo)]).
  { eapply rw_cells_recast; [exact H| | | reflexivity].
    - cbn. rewrite !length_firstn, !length_skipn. repeat split; lia.
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r.
      replace (skipn 80 lo) with (skipn 8 (skipn 72 lo)) by (rewrite skipn_skipn; reflexivity). rewrite firstn_skipn.
      replace (skipn 72 lo) with (skipn 8 (skipn 64 lo)) by (rewrite skipn_skipn; reflexivity). rewrite firstn_skipn.
      replace (skipn 64 lo) with (skipn 8 (skipn 56 lo)) by (rewrite skipn_skipn; reflexivity). rewrite firstn_skipn.
      replace (skipn 56 lo) with (skipn 8 (skipn 48 lo)) by (rewrite skipn_skipn; reflexivity). rewrite firstn_skipn.
      replace (skipn 48 lo) with (skipn 8 (skipn 40 lo)) by (rewrite skipn_skipn; reflexivity). rewrite firstn_skipn.
      rewrite firstn_skipn. reflexivity. }
  cut1 R R0 (S + 40). cut1 R R1 (S + 48). cut1 R R2 (S + 56). cut1 R R3 (S + 64). cut1 R R4 (S + 72). cut1 R R5 (S + 80).
  apply cb8_word27A in R1, R2, R3, R4, R5, R.
  do 7 eexists. split; [exact R0|]. split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
  split; [exact R5| exact R].
Qed.

Lemma band16_split27A : forall m S (mid : list byte), rw_cells psegsAS m S [CB 16 mid] ->
  exists w104 w112 : word, rw_cells psegsAS m S [C8 w104] /\ rw_cells psegsAS m (S + 8) [C8 w112].
Proof.
  intros m S mid H.
  assert (L : length mid = 16%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  assert (R : rw_cells psegsAS m S [CB 8 (firstn 8 mid); CB 8 (skipn 8 mid)]).
  { eapply rw_cells_recast; [exact H| | | reflexivity].
    - cbn. rewrite !length_firstn, !length_skipn. repeat split; lia.
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. rewrite firstn_skipn. reflexivity. }
  cut1 R R0 (S + 8). apply cb8_word27A in R0, R. do 2 eexists. split; [exact R0| exact R].
Qed.

 
Lemma dframe_split27A : forall m S (lo mid : list byte) (w88 w96 : word) (sv : list word),
  rw_cells psegsAS m S (CB 88 lo :: C8 w88 :: C8 w96 :: CB 16 mid :: map C8 sv) ->
  exists (l0 : list byte) (w40 w48 w56 w64 w72 w80 w104 w112 : word),
    rw_cells psegsAS m S [CB 40 l0] /\ rw_cells psegsAS m (S + 40) [C8 w40] /\ rw_cells psegsAS m (S + 48) [C8 w48]
    /\ rw_cells psegsAS m (S + 56) [C8 w56] /\ rw_cells psegsAS m (S + 64) [C8 w64] /\ rw_cells psegsAS m (S + 72) [C8 w72]
    /\ rw_cells psegsAS m (S + 80) [C8 w80] /\ rw_cells psegsAS m (S + 88) [C8 w88; C8 w96]
    /\ rw_cells psegsAS m (S + 104) [C8 w104] /\ rw_cells psegsAS m (S + 112) [C8 w112]
    /\ rw_cells psegsAS m (S + 120) (map C8 sv).
Proof.
  intros m S lo mid w88 w96 sv H.
  change (CB 88 lo :: C8 w88 :: C8 w96 :: CB 16 mid :: map C8 sv)
    with ([CB 88 lo] ++ [C8 w88; C8 w96] ++ [CB 16 mid] ++ map C8 sv) in H.
  apply (proj1 (rw_cells_app psegsAS _ _ _ _)) in H. destruct H as [HL H]. cbn [cells_size csize Nat.add] in H.
  apply (proj1 (rw_cells_app psegsAS _ _ _ _)) in H. destruct H as [HF H]. cbn [cells_size csize Nat.add] in H.
  apply (proj1 (rw_cells_app psegsAS _ _ _ _)) in H. destruct H as [HM HS]. cbn [cells_size csize Nat.add] in HS.
  replace (S + Z.of_nat 88) with (S + 88) in HF by lia.
  replace (S + Z.of_nat 88 + Z.of_nat 16) with (S + 104) in HM by lia.
  replace (S + Z.of_nat 88 + Z.of_nat 16 + Z.of_nat 16) with (S + 120) in HS by lia.
  destruct (band88_split27A m S lo HL) as (l0 & w40 & w48 & w56 & w64 & w72 & w80 & R0 & R1 & R2 & R3 & R4 & R5 & R6).
  destruct (band16_split27A m (S + 104) mid HM) as (w104 & w112 & M0 & M1).
  replace (S + 104 + 8) with (S + 112) in M1 by lia.
  exists l0, w40, w48, w56, w64, w72, w80, w104, w112.
  repeat (split; [eassumption|]). exact HS.
Qed.

 
Lemma dframe_merge27A : forall m S (l0 : list byte) (w40 w48 w56 w64 w72 w80 w88 w96 w104 w112 : word) (sv : list word),
    rw_cells psegsAS m S [CB 40 l0] -> rw_cells psegsAS m (S + 40) [C8 w40] -> rw_cells psegsAS m (S + 48) [C8 w48] ->
    rw_cells psegsAS m (S + 56) [C8 w56] -> rw_cells psegsAS m (S + 64) [C8 w64] -> rw_cells psegsAS m (S + 72) [C8 w72] ->
    rw_cells psegsAS m (S + 80) [C8 w80] -> rw_cells psegsAS m (S + 88) [C8 w88; C8 w96] ->
    rw_cells psegsAS m (S + 104) [C8 w104] -> rw_cells psegsAS m (S + 112) [C8 w112] ->
    rw_cells psegsAS m (S + 120) (map C8 sv) ->
  exists lo mid : list byte, rw_cells psegsAS m S (CB 88 lo :: C8 w88 :: C8 w96 :: CB 16 mid :: map C8 sv).
Proof.
  intros m S l0 w40 w48 w56 w64 w72 w80 w88 w96 w104 w112 sv R0 R1 R2 R3 R4 R5 R6 RF M0 M1 RS.
  assert (L0 : length l0 = 40%nat) by (destruct R0 as [[W _] _]; cbn in W; tauto).
  assert (H : rw_cells psegsAS m S ([CB 40 l0] ++ [C8 w40] ++ [C8 w48] ++ [C8 w56] ++ [C8 w64] ++ [C8 w72] ++ [C8 w80]
                                     ++ [C8 w88; C8 w96] ++ [C8 w104] ++ [C8 w112] ++ map C8 sv)).
  { apply (proj2 (rw_cells_app psegsAS _ _ _ _)). split; [exact R0|]. cbn [cells_size csize Nat.add].
    apply (proj2 (rw_cells_app psegsAS _ _ _ _)). split; [replace (S + Z.of_nat 40) with (S + 40) by lia; exact R1|].
    cbn [cells_size csize Nat.add].
    apply (proj2 (rw_cells_app psegsAS _ _ _ _)). split; [replace (S + Z.of_nat 40 + Z.of_nat 8) with (S + 48) by lia; exact R2|].
    cbn [cells_size csize Nat.add].
    apply (proj2 (rw_cells_app psegsAS _ _ _ _)).
    split; [replace (S + Z.of_nat 40 + Z.of_nat 8 + Z.of_nat 8) with (S + 56) by lia; exact R3|].
    cbn [cells_size csize Nat.add].
    apply (proj2 (rw_cells_app psegsAS _ _ _ _)).
    split; [replace (S + Z.of_nat 40 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8) with (S + 64) by lia; exact R4|].
    cbn [cells_size csize Nat.add].
    apply (proj2 (rw_cells_app psegsAS _ _ _ _)).
    split; [replace (S + Z.of_nat 40 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8) with (S + 72) by lia; exact R5|].
    cbn [cells_size csize Nat.add].
    apply (proj2 (rw_cells_app psegsAS _ _ _ _)).
    split; [replace (S + Z.of_nat 40 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8) with (S + 80) by lia; exact R6|].
    cbn [cells_size csize Nat.add].
    apply (proj2 (rw_cells_app psegsAS _ _ _ _)).
    split; [replace (S + Z.of_nat 40 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8)
              with (S + 88) by lia; exact RF|].
    cbn [cells_size csize Nat.add].
    apply (proj2 (rw_cells_app psegsAS _ _ _ _)).
    split; [replace (S + Z.of_nat 40 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 16)
              with (S + 104) by lia; exact M0|].
    cbn [cells_size csize Nat.add].
    apply (proj2 (rw_cells_app psegsAS _ _ _ _)).
    split; [replace (S + Z.of_nat 40 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 16
                     + Z.of_nat 8) with (S + 112) by lia; exact M1|].
    cbn [cells_size csize Nat.add].
    replace (S + Z.of_nat 40 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 16
             + Z.of_nat 8 + Z.of_nat 8) with (S + 120) by lia. exact RS. }
  exists (l0 ++ le8 w40 ++ le8 w48 ++ le8 w56 ++ le8 w64 ++ le8 w72 ++ le8 w80), (le8 w104 ++ le8 w112).
  eapply rw_cells_recast; [exact H| | |].
  - assert (WS : cells_wf (map C8 sv)) by (destruct RS as [[WS _] _]; exact WS).
    cbn [cells_wf cell_wf]. rewrite !length_app, !length_le8, L0.
    split; [reflexivity|]. split; [exact I|]. split; [exact I|]. split; [reflexivity| exact WS].
  - cbn [cells_bytes cbytes app]. rewrite <- !app_assoc. reflexivity.
  - rewrite !cells_size_app. cbn [cells_size csize]. lia.
Qed.
