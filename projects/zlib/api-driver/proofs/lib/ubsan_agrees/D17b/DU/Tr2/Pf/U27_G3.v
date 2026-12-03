(*                       arm 27 (mutate) on r2 UBSAN, glue part 3 (phase A of the op walk): frame-cell helpers. The pscratch
   bands of D17b/DU/Tr2/ArmStmtP (scratch [SPF,48) [SPF+64,32) [SPF+144,8), line [SPF+264,240), locals [SPF+1152,56)) re-cut
   around the words the arm writes (SPF+144 op index, SPF+88 sn, SPF+264 sn / the hget out word). Route:           src/A27_G1.v
   l.64-87 line_split1 / line_merge1 (plain r2), here over the DU image. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Mem Bytes InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** the line band: one word + 232 bytes *)
Lemma line_split1 : forall m A (hl : list byte), rw_cells psegs m A [CB 240 hl] ->
  exists (z0 : Z) (rest : list byte), rw_cells psegs m A [C8 (Z_to_bv 64 z0); CB 232 rest].
Proof.
  intros m A hl H.
  assert (L : length hl = 240%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  assert (R : rw_cells psegs m A ([] ++ CB (8 * 1) (firstn 8 hl) :: [CB 232 (skipn 8 hl)])).
  { eapply rw_cells_recast; [exact H| | | reflexivity].
    - cbn. rewrite length_firstn, length_skipn. repeat split; lia.
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. apply firstn_skipn. }
  apply rw_cells_cb_words in R. cbn [app] in R.
  pose proof (zjunks_length 1 (firstn 8 hl)) as LZ.
  destruct (zjunks 1 (firstn 8 hl)) as [|z0 [|z1 l]]; cbn in LZ; try lia.
  exists z0, (skipn 8 hl). exact R.
Qed.

Lemma line_merge1 : forall m A (w0 : word) (rest : list byte), rw_cells psegs m A [C8 w0; CB 232 rest] ->
  rw_cells psegs m A [CB 240 (le8 w0 ++ rest)].
Proof.
  intros m A w0 rest H.
  assert (L : length rest = 232%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  eapply rw_cells_recast; [exact H| | | reflexivity].
  - cbn [cells_wf cell_wf]. rewrite !length_app, !length_le8, L. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
Qed.

(** the same, as two separate facts (the walks take the word and the rest apart) *)
Lemma line_split2 : forall m A (hl : list byte), rw_cells psegs m A [CB 240 hl] ->
  exists (z0 : Z) (rest : list byte), rw_cells psegs m A [C8 (Z_to_bv 64 z0)] /\ rw_cells psegs m (A + 8) [CB 232 rest].
Proof.
  intros m A hl H. destruct (line_split1 m A hl H) as (z0 & rest & R).
  apply (proj1 (rw_cells_app psegs m A [C8 (Z_to_bv 64 z0)] [CB 232 rest])) in R. destruct R as [R1 R2].
  exists z0, rest. split; [exact R1| exact R2].
Qed.

Lemma line_merge2 : forall m A (w0 : word) (rest : list byte), rw_cells psegs m A [C8 w0] -> rw_cells psegs m (A + 8) [CB 232 rest] ->
  exists hl, rw_cells psegs m A [CB 240 hl].
Proof.
  intros m A w0 rest H1 H2. exists (le8 w0 ++ rest). apply line_merge1.
  apply (proj2 (rw_cells_app psegs m A [C8 w0] [CB 232 rest])). split; [exact H1| exact H2].
Qed.

(** an 8-byte scratch cell as a word and back *)
Lemma cb8_word : forall m A (bs : list byte), rw_cells psegs m A [CB 8 bs] -> exists z, rw_cells psegs m A [C8 (Z_to_bv 64 z)].
Proof.
  intros m A bs H.
  assert (R : rw_cells psegs m A ([] ++ CB (8 * 1) bs :: [])) by exact H.
  apply rw_cells_cb_words in R. cbn [app] in R.
  pose proof (zjunks_length 1 bs) as LZ.
  destruct (zjunks 1 bs) as [|z0 [|z1 l]]; cbn in LZ; try lia.
  exists z0. exact R.
Qed.

Lemma word_cb8 : forall m A (w : word), rw_cells psegs m A [C8 w] -> exists bs, rw_cells psegs m A [CB 8 bs].
Proof.
  intros m A w H. exists (le8 w). eapply rw_cells_recast; [exact H| | | reflexivity].
  - cbn [cells_wf cell_wf]. rewrite length_le8. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
Qed.

(** the scratch band [SPF+64, +32) cut at SPF+88: 24 bytes + one word *)
Lemma scr2_split : forall m A (bs : list byte), rw_cells psegs m A [CB 32 bs] ->
  exists (rest : list byte) (z : Z), rw_cells psegs m A [CB 24 rest] /\ rw_cells psegs m (A + 24) [C8 (Z_to_bv 64 z)].
Proof.
  intros m A bs H.
  assert (L : length bs = 32%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  assert (R : rw_cells psegs m A ([CB 24 (firstn 24 bs)] ++ CB (8 * 1) (skipn 24 bs) :: [])).
  { eapply rw_cells_recast; [exact H| | | reflexivity].
    - cbn. rewrite length_firstn, length_skipn. repeat split; lia.
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. apply firstn_skipn. }
  apply rw_cells_cb_words in R.
  pose proof (zjunks_length 1 (skipn 24 bs)) as LZ.
  destruct (zjunks 1 (skipn 24 bs)) as [|z0 [|z1 l]]; cbn in LZ; try lia. cbn [map app] in R.
  apply (proj1 (rw_cells_app psegs _ _ [_] _)) in R. destruct R as [R1 R2]. cbn [cells_size csize Nat.add] in R2.
  exists (firstn 24 bs), z0. split; [exact R1|]. replace (A + 24) with (A + Z.of_nat 24) by lia. exact R2.
Qed.

Lemma scr2_merge : forall m A (rest : list byte) (w : word), rw_cells psegs m A [CB 24 rest] -> rw_cells psegs m (A + 24) [C8 w] ->
  exists bs, rw_cells psegs m A [CB 32 bs].
Proof.
  intros m A rest w H1 H2.
  assert (L : length rest = 24%nat) by (destruct H1 as [[W _] _]; cbn in W; tauto).
  assert (H : rw_cells psegs m A ([CB 24 rest] ++ [C8 w])).
  { apply (proj2 (rw_cells_app psegs m A [CB 24 rest] [C8 w])). split; [exact H1|]. cbn [cells_size csize Nat.add]. exact H2. }
  exists (rest ++ le8 w). eapply rw_cells_recast; [exact H| | | reflexivity].
  - cbn [cells_wf cell_wf]. rewrite length_app, length_le8, L. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. reflexivity.
Qed.
