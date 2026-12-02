(* SPDX-License-Identifier: MIT *)
(** * GzU.UGzOpenKit — U4, on the UBSan image ([usegs]), ported from GzP.GzOpenKit — cell layouts for gz_open's fresh state block (c1)

    A fresh block is [CB n bs]; [mk_cells] cuts it into word cells (C4 / C8 of the bytes they hold) and
    byte runs, so that every later store hits one cell of its width; [rw_cells_recast] trades a cell list
    for another one with the same bytes. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU UTrap.
Import ListNotations.
Open Scope Z_scope.

Lemma le4_le_bytes_to_word : forall bs : list byte, length bs = 4%nat -> le4 (le_bytes_to_word bs) = bs.
Proof.
  intros bs L. unfold le4, le_bytes_to_word. rewrite Z_to_bv_unsigned.
  change (bv_wrap 64 (bytes_le_to_Z bs)) with ((bytes_le_to_Z bs) mod 2^64)%Z.
  rewrite (Z_to_le_bytes_mod 4 _ 64) by lia. rewrite <- L. apply Z_to_le_bytes_of_bytes.
Qed.

(** Byte lists compared through their values (the bit-vector proofs differ after computation). *)
Lemma bytes_eq_unsigned : forall l1 l2 : list byte, map bv_unsigned l1 = map bv_unsigned l2 -> l1 = l2.
Proof.
  induction l1 as [|a l1 IH]; intros [|b l2] H; cbn in H; try discriminate; [reflexivity|].
  injection H as Hab Hl. f_equal; [apply bv_eq; exact Hab| apply IH; exact Hl].
Qed.

Lemma rw_cells_recast : forall m A cs cs', rw_cells usegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells usegs m A cs'.
Proof.
  intros m A cs cs' [[Hwf Hb] Hw] Hwf' Hbs. split; [split; [exact Hwf'| rewrite Hbs; exact Hb]|].
  rewrite <- (cells_bytes_length cs' Hwf'), Hbs, (cells_bytes_length cs Hwf). exact Hw.
Qed.

(** A cell shape: a 4- or 8-byte word, or a run of [n] bytes. *)
Inductive shp : Type := S4 | S8 | SB (n : nat).

Definition shp_size (s : shp) : nat := match s with S4 => 4 | S8 => 8 | SB n => n end.

Fixpoint shp_total (sh : list shp) : nat := match sh with [] => 0 | s :: sh' => shp_size s + shp_total sh' end.

Fixpoint mk_cells (sh : list shp) (bs : list byte) : list cell :=
  match sh with
  | [] => []
  | s :: sh' =>
      (match s with
       | S4 => C4 (le_bytes_to_word (firstn 4 bs))
       | S8 => C8 (le_bytes_to_word (firstn 8 bs))
       | SB n => CB n (firstn n bs)
       end) :: mk_cells sh' (skipn (shp_size s) bs)
  end.

Lemma mk_cells_ok : forall sh bs, length bs = shp_total sh ->
  cells_wf (mk_cells sh bs) /\ cells_bytes (mk_cells sh bs) = bs.
Proof.
  induction sh as [|s sh IH]; intros bs L.
  - destruct bs; [split; [exact I| reflexivity]| cbn in L; lia].
  - cbn [shp_total] in L. destruct (IH (skipn (shp_size s) bs)) as [W B]; [rewrite length_skipn; lia|].
    cbn [mk_cells cells_wf cells_bytes]. split.
    + split; [| exact W]. destruct s; cbn [cell_wf]; [exact I| exact I|]. rewrite length_firstn. cbn in L. lia.
    + rewrite B. destruct s; cbn [cbytes shp_size].
      * rewrite le4_le_bytes_to_word by (rewrite length_firstn; cbn in L; lia). apply firstn_skipn.
      * rewrite le8_le_bytes_to_word by (rewrite length_firstn; cbn in L; lia). apply firstn_skipn.
      * apply firstn_skipn.
Qed.

Lemma rw_cells_shape : forall m A n bs sh, rw_cells usegs m A [CB n bs] -> shp_total sh = n ->
  rw_cells usegs m A (mk_cells sh bs).
Proof.
  intros m A n bs sh H Hn. pose proof H as [[[Hl _] _] _]. cbn [cell_wf] in Hl.
  destruct (mk_cells_ok sh bs ltac:(lia)) as [W B].
  apply (rw_cells_recast m A _ _ H W). rewrite B. cbn [cells_bytes cbytes]. rewrite app_nil_r. reflexivity.
Qed.

(** The bytes of a fresh gz_state that gz_open does not write before the loop, field by field. *)
Record go_junk : Type := mkGJ {
  gj0 : word; gj4 : list byte; gj8 : word; gj16 : word; gj28 : word; gj32 : word; gj48 : word; gj56 : word;
  gj68 : word; gj72 : word; gj80 : list byte; gj96 : word; gj100 : list byte; gj104 : word; gj112 : word;
  gj116 : word; gj128 : word; gj136 : word; gj140 : list byte; gj144 : word; gj152 : word; gj160 : word;
  gj164 : list byte; gj168 : word; gj176 : list byte }.

(** The state block cell by cell: the gz_state head (eof / past as one byte run), the z_stream's public
    part, its private 64 bytes; mode, direct, level and strategy given. *)
Definition go_full (md dir lvl strat : Z) (J : go_junk) : list cell :=
  [C4 (gj0 J); CB 4 (gj4 J); C8 (gj8 J); C8 (gj16 J); C4 (Z_to_bv 64 md); C4 (gj28 J); C8 (gj32 J);
   C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 8192); C8 (gj48 J); C8 (gj56 J); C4 (Z_to_bv 64 dir); C4 (gj68 J);
   C8 (gj72 J); CB 8 (gj80 J); C4 (Z_to_bv 64 lvl); C4 (Z_to_bv 64 strat); C4 (gj96 J); CB 4 (gj100 J);
   C8 (gj104 J); C4 (gj112 J); C4 (gj116 J); C8 (Z_to_bv 64 0); C8 (gj128 J); C4 (gj136 J); CB 4 (gj140 J);
   C8 (gj144 J); C8 (gj152 J); C4 (gj160 J); CB 4 (gj164 J); C8 (gj168 J); CB 64 (gj176 J)].

Definition go_j0 (J : go_junk) := cells_bytes [C4 (gj0 J); CB 4 (gj4 J); C8 (gj8 J); C8 (gj16 J)].
Definition go_j1 (J : go_junk) := cells_bytes [C4 (gj28 J); C8 (gj32 J)].
Definition go_j2 (J : go_junk) := cells_bytes [C8 (gj48 J); C8 (gj56 J)].
Definition go_j3 (J : go_junk) := cells_bytes [C4 (gj68 J); C8 (gj72 J); CB 8 (gj80 J)].
Definition go_j4 (J : go_junk) := cells_bytes [C4 (gj96 J); CB 4 (gj100 J); C8 (gj104 J); C4 (gj112 J); C4 (gj116 J)].
Definition go_j5 (J : go_junk) :=
  cells_bytes [C8 (gj128 J); C4 (gj136 J); CB 4 (gj140 J); C8 (gj144 J); C8 (gj152 J); C4 (gj160 J);
               CB 4 (gj164 J); C8 (gj168 J); CB 64 (gj176 J)].

(** The same block with the loop's runs merged. *)
Definition go_merged (md dir lvl strat : Z) (J : go_junk) : list cell :=
  [CB 24 (go_j0 J); C4 (Z_to_bv 64 md); CB 12 (go_j1 J); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 8192); CB 16 (go_j2 J);
   C4 (Z_to_bv 64 dir); CB 20 (go_j3 J); C4 (Z_to_bv 64 lvl); C4 (Z_to_bv 64 strat); CB 24 (go_j4 J);
   C8 (Z_to_bv 64 0); CB 112 (go_j5 J)].

Lemma go_merged_bytes : forall md dir lvl strat J,
  cells_bytes (go_merged md dir lvl strat J) = cells_bytes (go_full md dir lvl strat J).
Proof.
  intros. unfold go_merged, go_full, go_j0, go_j1, go_j2, go_j3, go_j4, go_j5. cbn [cells_bytes cbytes].
  rewrite <- !app_assoc. cbn [app]. reflexivity.
Qed.

Lemma go_merge : forall m A md dir lvl strat J, rw_cells usegs m A (go_full md dir lvl strat J) ->
  rw_cells usegs m A (go_merged md dir lvl strat J).
Proof.
  intros m A md dir lvl strat J H. pose proof H as [[Hwf _] _].
  apply (rw_cells_recast m A _ _ H); [| apply go_merged_bytes].
  unfold go_full in Hwf. cbn [cells_wf cell_wf] in Hwf.
  unfold go_merged, go_j0, go_j1, go_j2, go_j3, go_j4, go_j5. cbn [cells_wf cell_wf].
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat split; try exact I; rewrite cells_bytes_length by (cbn [cells_wf cell_wf]; tauto); cbn [cells_size csize];
    lia.
Qed.

Definition go_junk_wf (J : go_junk) : Prop :=
  length (gj4 J) = 4%nat /\ length (gj80 J) = 8%nat /\ length (gj100 J) = 4%nat /\ length (gj140 J) = 4%nat
  /\ length (gj164 J) = 4%nat /\ length (gj176 J) = 64%nat.

Lemma go_unmerge : forall m A md dir lvl strat J, go_junk_wf J -> rw_cells usegs m A (go_merged md dir lvl strat J) ->
  rw_cells usegs m A (go_full md dir lvl strat J).
Proof.
  intros m A md dir lvl strat J Hj H. pose proof H as [[Hwf _] _]. unfold go_junk_wf in Hj.
  apply (rw_cells_recast m A _ _ H); [| symmetry; apply go_merged_bytes].
  unfold go_merged, go_j0, go_j1, go_j2, go_j3, go_j4, go_j5 in Hwf. cbn [cells_wf cell_wf] in Hwf.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat match goal with H : length (cells_bytes _) = _ |- _ => cbn [cells_bytes cbytes] in H;
         rewrite ?length_app, ?length_le4, ?length_le8 in H; cbn [length] in H end.
  unfold go_full. cbn [cells_wf cell_wf]. repeat split; try exact I; lia.
Qed.

(** The [k]-th cell replaced by the cells [r]. *)
Fixpoint list_repl {T : Type} (l : list T) (k : nat) (r : list T) : list T :=
  match l, k with
  | [], _ => []
  | x :: l', O => r ++ l'
  | x :: l', S k' => x :: list_repl l' k' r
  end.

(** The [n] cells from the [k]-th merged into one run of their bytes. *)
Definition list_merge (cs : list cell) (k n : nat) : list cell :=
  firstn k cs ++ CB (cells_size (firstn n (skipn k cs))) (cells_bytes (firstn n (skipn k cs))) :: skipn n (skipn k cs).

Lemma rw_cells_merge_at : forall m A cs k n, rw_cells usegs m A cs -> rw_cells usegs m A (list_merge cs k n).
Proof.
  intros m A cs k n H. pose proof H as [[Hwf _] _]. apply (rw_cells_recast m A cs); [exact H| |].
  - unfold list_merge. rewrite <- (firstn_skipn k cs) in Hwf. apply cells_wf_app in Hwf. destruct Hwf as [W1 W2].
    rewrite <- (firstn_skipn n (skipn k cs)) in W2. apply cells_wf_app in W2. destruct W2 as [W21 W22].
    apply cells_wf_app. split; [exact W1|]. split; [cbn [cell_wf]; apply cells_bytes_length; exact W21| exact W22].
  - unfold list_merge. rewrite cells_bytes_app. cbn [cells_bytes cbytes].
    rewrite <- cells_bytes_app, firstn_skipn, <- cells_bytes_app, firstn_skipn. reflexivity.
Qed.

Lemma rw_cells_repl : forall m A cs k c r, nth_error cs k = Some c -> cells_wf r -> cells_bytes r = cbytes c ->
  rw_cells usegs m A cs -> rw_cells usegs m A (list_repl cs k r).
Proof.
  intros m A cs k c r Hk Hw Hb H. pose proof H as [[Hwf _] _]. apply (rw_cells_recast m A cs); [exact H| |].
  - clear H. revert k Hk Hwf. induction cs as [|x cs IH]; intros k Hk Hwf; [destruct k; discriminate|].
    destruct k as [|k]; cbn in Hk |- *; destruct Hwf as [Hx Hcs].
    + apply cells_wf_app. split; [exact Hw| exact Hcs].
    + split; [exact Hx| exact (IH k Hk Hcs)].
  - clear H Hwf. revert k Hk. induction cs as [|x cs IH]; intros k Hk; [destruct k; discriminate|].
    destruct k as [|k]; cbn in Hk |- *.
    + inversion Hk; subst x. rewrite cells_bytes_app, Hb. reflexivity.
    + rewrite (IH k Hk). reflexivity.
Qed.

Lemma cells_wf_nth : forall cs k c, cells_wf cs -> nth_error cs k = Some c -> cell_wf c.
Proof.
  induction cs as [|x cs IH]; intros k c Hw Hk; [destruct k; discriminate|].
  destruct Hw as [Hx Hcs]. destruct k as [|k]; cbn in Hk; [injection Hk as <-; exact Hx| exact (IH k c Hcs Hk)].
Qed.

(** The [k]-th cell, a byte run, cut along the shape [sh]. *)
Lemma go_shape_at : forall m A cs k n bs sh, nth_error cs k = Some (CB n bs) -> shp_total sh = n ->
  rw_cells usegs m A cs -> rw_cells usegs m A (list_repl cs k (mk_cells sh bs)).
Proof.
  intros m A cs k n bs sh Hk Hn H. pose proof H as [[Hwf _] _].
  pose proof (cells_wf_nth cs k _ Hwf Hk) as L. cbn [cell_wf] in L.
  destruct (mk_cells_ok sh bs ltac:(lia)) as [W B].
  apply (rw_cells_repl m A cs k (CB n bs)); [exact Hk| exact W| exact B| exact H].
Qed.

(** The block as the mode loop leaves it, cut back along the fields. *)
Lemma go_cells_full : forall m A md dir lvl strat j0 j1 j2 j3 j4 j5,
  rw_cells usegs m A [CB 24 j0; C4 (Z_to_bv 64 md); CB 12 j1; C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 8192); CB 16 j2;
                      C4 (Z_to_bv 64 dir); CB 20 j3; C4 (Z_to_bv 64 lvl); C4 (Z_to_bv 64 strat); CB 24 j4;
                      C8 (Z_to_bv 64 0); CB 112 j5] ->
  exists J, rw_cells usegs m A (go_full md dir lvl strat J).
Proof.
  intros m A md dir lvl strat j0 j1 j2 j3 j4 j5 H.
  apply (go_shape_at _ _ _ 12 112 j5 [S8; S4; SB 4; S8; S8; S4; SB 4; S8; SB 64]) in H; try reflexivity.
  apply (go_shape_at _ _ _ 10 24 j4 [S4; SB 4; S8; S4; S4]) in H; try reflexivity.
  apply (go_shape_at _ _ _ 7 20 j3 [S4; S8; SB 8]) in H; try reflexivity.
  apply (go_shape_at _ _ _ 5 16 j2 [S8; S8]) in H; try reflexivity.
  apply (go_shape_at _ _ _ 2 12 j1 [S4; S8]) in H; try reflexivity.
  apply (go_shape_at _ _ _ 0 24 j0 [S4; SB 4; S8; S8]) in H; try reflexivity.
  cbn [list_repl app mk_cells shp_size] in H.
  eapply (ex_intro _ (mkGJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)). unfold go_full. exact H.
Qed.
