(* SPDX-License-Identifier: MIT *)
(** * GzAS.PGz_openKit — cell layouts for gz_open's fresh state block on gzio's ASan image

    Plain GzP/GzOpenKit (c1) at the ASan image's segments [asegs], word for word: a fresh block is [CB n bs];
    [mk_cells] cuts it into word cells (C4 / C8 of the bytes they hold) and byte runs, so that every later store hits
    one cell of its width; [rw_cells_recast] trades a cell list for another one with the same bytes; [go_cells_full]
    cuts the mode loop's layout (GzAS/PGz_openAW1's [goA_cells], plain's [go_cells]) back along the fields. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import MState Mem Cells ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Rnd.
Import ListNotations.
Open Scope Z_scope.

Lemma goK_le4 : forall bs : list byte, length bs = 4%nat -> le4 (le_bytes_to_word bs) = bs.
Proof.
  intros bs L. unfold le4, le_bytes_to_word. rewrite Z_to_bv_unsigned.
  change (bv_wrap 64 (bytes_le_to_Z bs)) with ((bytes_le_to_Z bs) mod 2^64)%Z.
  rewrite (Z_to_le_bytes_mod 4 _ 64) by lia. rewrite <- L. apply Z_to_le_bytes_of_bytes.
Qed.

(** Byte lists compared through their values (the bit-vector proofs differ after computation). *)

Lemma goK_recast : forall m A cs cs', rw_cells asegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells asegs m A cs'.
Proof.
  intros m A cs cs' [[Hwf Hb] Hw] Hwf' Hbs. split; [split; [exact Hwf'| rewrite Hbs; exact Hb]|].
  rewrite <- (cells_bytes_length cs' Hwf'), Hbs, (cells_bytes_length cs Hwf). exact Hw.
Qed.

(** A cell shape: a 4- or 8-byte word, or a run of [n] bytes. *)
Inductive gshp : Type := G4 | G8 | GB (n : nat).

Definition gshp_size (s : gshp) : nat := match s with G4 => 4 | G8 => 8 | GB n => n end.

Fixpoint gshp_total (sh : list gshp) : nat := match sh with [] => 0 | s :: sh' => gshp_size s + gshp_total sh' end.

Fixpoint gmk_cells (sh : list gshp) (bs : list byte) : list cell :=
  match sh with
  | [] => []
  | s :: sh' =>
      (match s with
       | G4 => C4 (le_bytes_to_word (firstn 4 bs))
       | G8 => C8 (le_bytes_to_word (firstn 8 bs))
       | GB n => CB n (firstn n bs)
       end) :: gmk_cells sh' (skipn (gshp_size s) bs)
  end.

Lemma gmk_cells_ok : forall sh bs, length bs = gshp_total sh ->
  cells_wf (gmk_cells sh bs) /\ cells_bytes (gmk_cells sh bs) = bs.
Proof.
  induction sh as [|s sh IH]; intros bs L.
  - destruct bs; [split; [exact I| reflexivity]| cbn in L; lia].
  - cbn [gshp_total] in L. destruct (IH (skipn (gshp_size s) bs)) as [W B]; [rewrite length_skipn; lia|].
    cbn [gmk_cells cells_wf cells_bytes]. split.
    + split; [| exact W]. destruct s; cbn [cell_wf]; [exact I| exact I|]. rewrite length_firstn. cbn in L. lia.
    + rewrite B. destruct s; cbn [cbytes gshp_size].
      * rewrite goK_le4 by (rewrite length_firstn; cbn in L; lia). apply firstn_skipn.
      * rewrite le8_le_bytes_to_word by (rewrite length_firstn; cbn in L; lia). apply firstn_skipn.
      * apply firstn_skipn.
Qed.

(** The bytes of a fresh gz_state that gz_open does not write before the loop, field by field (zlib 1.4's 248-byte
    gz_state: junk 68, how 72, again 76, start 80, eof 88, past 92, reset 104, skip 112 (8 bytes), err 120, msg 128,
    the z_stream at 136). *)
Record goA_junk : Type := mkGA {
  ga0 : word; ga4 : list byte; ga8 : word; ga16 : word; ga28 : word; ga32 : word; ga48 : word; ga56 : word;
  ga68 : word; ga72 : word; ga76 : word; ga80 : word; ga88 : word; ga92 : word; ga104 : word; ga108 : list byte;
  ga112 : word; ga124 : list byte; ga136 : word; ga144 : word; ga148 : list byte; ga152 : word; ga160 : word;
  ga168 : word; ga172 : list byte; ga176 : word; ga184 : list byte }.

(** The state block cell by cell: the gz_state head (err 0 and msg NULL as gz_open set them), the z_stream's public
    part, its private 64 bytes; mode, direct, level and strategy given. *)
Definition goA_full (md dir lvl strat : Z) (J : goA_junk) : list cell :=
  [C4 (ga0 J); CB 4 (ga4 J); C8 (ga8 J); C8 (ga16 J); C4 (Z_to_bv 64 md); C4 (ga28 J); C8 (ga32 J);
   C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 8192); C8 (ga48 J); C8 (ga56 J); C4 (Z_to_bv 64 dir); C4 (ga68 J);
   C4 (ga72 J); C4 (ga76 J); C8 (ga80 J); C4 (ga88 J); C4 (ga92 J); C4 (Z_to_bv 64 lvl); C4 (Z_to_bv 64 strat);
   C4 (ga104 J); CB 4 (ga108 J); C8 (ga112 J); C4 (Z_to_bv 64 0); CB 4 (ga124 J); C8 (Z_to_bv 64 0); C8 (ga136 J);
   C4 (ga144 J); CB 4 (ga148 J); C8 (ga152 J); C8 (ga160 J); C4 (ga168 J); CB 4 (ga172 J); C8 (ga176 J);
   CB 64 (ga184 J)].

(** The [k]-th cell replaced by the cells [r]. *)
Fixpoint glist_repl {T : Type} (l : list T) (k : nat) (r : list T) : list T :=
  match l, k with
  | [], _ => []
  | x :: l', O => r ++ l'
  | x :: l', S k' => x :: glist_repl l' k' r
  end.

Lemma goK_repl : forall m A cs k c r, nth_error cs k = Some c -> cells_wf r -> cells_bytes r = cbytes c ->
  rw_cells asegs m A cs -> rw_cells asegs m A (glist_repl cs k r).
Proof.
  intros m A cs k c r Hk Hw Hb H. pose proof H as [[Hwf _] _]. apply (goK_recast m A cs); [exact H| |].
  - clear H. revert k Hk Hwf. induction cs as [|x cs IH]; intros k Hk Hwf; [destruct k; discriminate|].
    destruct k as [|k]; cbn in Hk |- *; destruct Hwf as [Hx Hcs].
    + apply cells_wf_app. split; [exact Hw| exact Hcs].
    + split; [exact Hx| exact (IH k Hk Hcs)].
  - clear H Hwf. revert k Hk. induction cs as [|x cs IH]; intros k Hk; [destruct k; discriminate|].
    destruct k as [|k]; cbn in Hk |- *.
    + inversion Hk; subst x. rewrite cells_bytes_app, Hb. reflexivity.
    + rewrite (IH k Hk). reflexivity.
Qed.

Lemma goK_wf_nth : forall cs k c, cells_wf cs -> nth_error cs k = Some c -> cell_wf c.
Proof.
  induction cs as [|x cs IH]; intros k c Hw Hk; [destruct k; discriminate|].
  destruct Hw as [Hx Hcs]. destruct k as [|k]; cbn in Hk; [injection Hk as <-; exact Hx| exact (IH k c Hcs Hk)].
Qed.

(** The [k]-th cell, a byte run, cut along the shape [sh]. *)
Lemma goK_shape_at : forall m A cs k n bs sh, nth_error cs k = Some (CB n bs) -> gshp_total sh = n ->
  rw_cells asegs m A cs -> rw_cells asegs m A (glist_repl cs k (gmk_cells sh bs)).
Proof.
  intros m A cs k n bs sh Hk Hn H. pose proof H as [[Hwf _] _].
  pose proof (goK_wf_nth cs k _ Hwf Hk) as L. cbn [cell_wf] in L.
  destruct (gmk_cells_ok sh bs ltac:(lia)) as [W B].
  apply (goK_repl m A cs k (CB n bs)); [exact Hk| exact W| exact B| exact H].
Qed.

(** The block as the mode loop leaves it, cut back along the fields. *)
Lemma goK_cells_full : forall m A md dir lvl strat j0 j1 j2 j3 j4 j4b j5,
  rw_cells asegs m A [CB 24 j0; C4 (Z_to_bv 64 md); CB 12 j1; C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 8192); CB 16 j2;
                      C4 (Z_to_bv 64 dir); CB 28 j3; C4 (Z_to_bv 64 lvl); C4 (Z_to_bv 64 strat); CB 16 j4;
                      C4 (Z_to_bv 64 0); CB 4 j4b; C8 (Z_to_bv 64 0); CB 112 j5] ->
  exists J, rw_cells asegs m A (goA_full md dir lvl strat J).
Proof.
  intros m A md dir lvl strat j0 j1 j2 j3 j4 j4b j5 H.
  apply (goK_shape_at _ _ _ 14 112 j5 [G8; G4; GB 4; G8; G8; G4; GB 4; G8; GB 64]) in H; try reflexivity.
  apply (goK_shape_at _ _ _ 10 16 j4 [G4; GB 4; G8]) in H; try reflexivity.
  apply (goK_shape_at _ _ _ 7 28 j3 [G4; G4; G4; G8; G4; G4]) in H; try reflexivity.
  apply (goK_shape_at _ _ _ 5 16 j2 [G8; G8]) in H; try reflexivity.
  apply (goK_shape_at _ _ _ 2 12 j1 [G4; G8]) in H; try reflexivity.
  apply (goK_shape_at _ _ _ 0 24 j0 [G4; GB 4; G8; G8]) in H; try reflexivity.
  cbn [glist_repl app gmk_cells gshp_size] in H.
  eapply (ex_intro _ (mkGA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)). unfold goA_full. exact H.
Qed.

(** ... and merged back into one run (the free of a rejected state, gz_open's epilogue). *)
