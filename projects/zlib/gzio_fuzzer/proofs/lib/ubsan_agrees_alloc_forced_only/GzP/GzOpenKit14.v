(* SPDX-License-Identifier: MIT *)
(** * GzP.GzOpenKit14 — gz_open's 1.4 state block, cut along its fields

    zlib 1.4's gz_state is 248 bytes: the head is 136 (pad0's four 4-byte runs at 4, 68 (junk), 76 (again) and 124),
    the z_stream's public part is at 136 and its 64 private bytes at 184.
    - [go_sh14]: the fresh block as gz_open's stores before the mode loop cut it (err at 120, msg at 128, mode at 24,
      size / want at 40 as one 8-byte store, direct at 64, level / strategy at 96 as one 8-byte store).
    - [go_full14]: the block after the loop, field by field; [go_junk14] holds the bytes gz_open has not written.
    - [go_cells_full14]: [GzOpenLoop.go_cells]' runs cut into [go_full14].
    - [pad0_14_4444]: [GzRel.pad0_14] on four 4-byte runs. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzOpenKit.
Import ListNotations.
Open Scope Z_scope.

Definition go_sh14 : list shp := [SB 24; S4; SB 12; S8; SB 16; S4; SB 28; S8; SB 16; S4; SB 4; S8; SB 112].

(** The bytes of a fresh 1.4 gz_state that gz_open has not written by the end of the mode loop. *)
Record go_junk14 : Type := mkGJ14 {
  hj0 : word; hj4 : list byte; hj8 : word; hj16 : word; hj28 : word; hj32 : word; hj48 : word; hj56 : word;
  hj68 : word; hj72 : word; hj76 : word; hj80 : word; hj88 : word; hj92 : word; hj104 : word; hj108 : list byte;
  hj112 : word; hj124 : list byte; hj136 : word; hj144 : word; hj148 : list byte; hj152 : word; hj160 : word;
  hj168 : word; hj172 : list byte; hj176 : word; hj184 : list byte }.

(** The block cell by cell (35 cells): the head (26), the z_stream's public part (8), its private 64 bytes;
    mode, direct, level and strategy given, size 0, want 8192, err 0, msg NULL. *)
Definition go_full14 (md dir lvl strat : Z) (J : go_junk14) : list cell :=
  [C4 (hj0 J); CB 4 (hj4 J); C8 (hj8 J); C8 (hj16 J); C4 (Z_to_bv 64 md); C4 (hj28 J); C8 (hj32 J);
   C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 8192); C8 (hj48 J); C8 (hj56 J); C4 (Z_to_bv 64 dir);
   C4 (hj68 J); C4 (hj72 J); C4 (hj76 J); C8 (hj80 J); C4 (hj88 J); C4 (hj92 J);
   C4 (Z_to_bv 64 lvl); C4 (Z_to_bv 64 strat); C4 (hj104 J); CB 4 (hj108 J); C8 (hj112 J);
   C4 (Z_to_bv 64 0); CB 4 (hj124 J); C8 (Z_to_bv 64 0);
   C8 (hj136 J); C4 (hj144 J); CB 4 (hj148 J); C8 (hj152 J); C8 (hj160 J); C4 (hj168 J); CB 4 (hj172 J);
   C8 (hj176 J); CB 64 (hj184 J)].

(** The block as the 1.4 mode loop leaves it ([GzOpenLoop.go_cells], unfolded), cut back along the fields. *)
Lemma go_cells_full14 : forall m A md dir lvl strat j0 j1 j2 j3 j4 j4b j5,
  rw_cells psegs m A [CB 24 j0; C4 (Z_to_bv 64 md); CB 12 j1; C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 8192); CB 16 j2;
                      C4 (Z_to_bv 64 dir); CB 28 j3; C4 (Z_to_bv 64 lvl); C4 (Z_to_bv 64 strat); CB 16 j4;
                      C4 (Z_to_bv 64 0); CB 4 j4b; C8 (Z_to_bv 64 0); CB 112 j5] ->
  exists J, rw_cells psegs m A (go_full14 md dir lvl strat J).
Proof.
  intros m A md dir lvl strat j0 j1 j2 j3 j4 j4b j5 H.
  apply (go_shape_at _ _ _ 14 112 j5 [S8; S4; SB 4; S8; S8; S4; SB 4; S8; SB 64]) in H; try reflexivity.
  apply (go_shape_at _ _ _ 10 16 j4 [S4; SB 4; S8]) in H; try reflexivity.
  apply (go_shape_at _ _ _ 7 28 j3 [S4; S4; S4; S8; S4; S4]) in H; try reflexivity.
  apply (go_shape_at _ _ _ 5 16 j2 [S8; S8]) in H; try reflexivity.
  apply (go_shape_at _ _ _ 2 12 j1 [S4; S8]) in H; try reflexivity.
  apply (go_shape_at _ _ _ 0 24 j0 [S4; SB 4; S8; S8]) in H; try reflexivity.
  cbn [list_repl app mk_cells shp_size] in H.
  eapply (ex_intro _ (mkGJ14 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)). unfold go_full14. exact H.
Qed.

(** [pad0_14] on four 4-byte runs: the first and last runs as given, the second the model's junk when reading (the
    run itself otherwise), the third the model's again. *)
Lemma pad0_14_4444 : forall {ptr DS IS : Type} (g : gzst ptr DS IS) (A B C D : list byte),
  length A = 4%nat -> length B = 4%nat -> length C = 4%nat -> length D = 4%nat ->
  firstn 4 (pad0_14 g (A ++ B ++ C ++ D)) = A
  /\ firstn 4 (skipn 4 (pad0_14 g (A ++ B ++ C ++ D)))
     = (if g_mode g =? GZ_READ then le4 (Z_to_bv 64 (g_junk g)) else B)
  /\ firstn 4 (skipn 8 (pad0_14 g (A ++ B ++ C ++ D))) = le4 (Z_to_bv 64 (g_again g))
  /\ firstn 4 (skipn 12 (pad0_14 g (A ++ B ++ C ++ D))) = D.
Proof.
  intros ptr DS IS g A B C D LA LB LC LD.
  destruct A as [|a0 [|a1 [|a2 [|a3 [|]]]]]; try discriminate LA.
  destruct B as [|b0 [|b1 [|b2 [|b3 [|]]]]]; try discriminate LB.
  destruct C as [|c0 [|c1 [|c2 [|c3 [|]]]]]; try discriminate LC.
  destruct D as [|d0 [|d1 [|d2 [|d3 [|]]]]]; try discriminate LD.
  unfold pad0_14. destruct (g_mode g =? GZ_READ); cbn; repeat split; reflexivity.
Qed.
