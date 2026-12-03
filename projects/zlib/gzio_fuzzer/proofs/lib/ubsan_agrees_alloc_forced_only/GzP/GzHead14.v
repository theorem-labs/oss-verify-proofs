(* SPDX-License-Identifier: MIT *)
(** * GzP.GzHead14 — the gz_state head's [again] word after a store

    1.4's head carries [again] in pad0's bytes [8,12) (offset 76; [GzRel.gz_head] lays pad0 in four 4-byte cells,
    and [GzRel.pad0_14] fills junk and again from the model).  gz_avail, gz_fetch, gz_read and gz_comp store 0
    there before each read / write loop.  A walk that stores a word [v] there ends with that cell as [C4 (wz v)];
    [head_again_set] gives the head back as [gz_head] with [pad0_ag v pad0], and [pad0_ag_14] says that is the head
    of the model state with [again] set, so a caller re-establishes [gz_rel] for [set_again v g]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(** pad0 with the word [v] in its bytes [8,12). *)
Definition pad0_ag (v : Z) (p : list byte) : list byte := firstn 8 p ++ le4 (wz v) ++ skipn 12 p.

Lemma le4_length14 : forall w : word, length (le4 w) = 4%nat.
Proof. intros w. reflexivity. Qed.

Lemma pad0_ag_parts : forall v p, (12 <= length p)%nat ->
  firstn 4 (pad0_ag v p) = firstn 4 p
  /\ firstn 4 (skipn 4 (pad0_ag v p)) = firstn 4 (skipn 4 p)
  /\ firstn 4 (skipn 8 (pad0_ag v p)) = le4 (wz v)
  /\ firstn 4 (skipn 12 (pad0_ag v p)) = firstn 4 (skipn 12 p).
Proof.
  intros v p L. unfold pad0_ag.
  assert (L8 : length (firstn 8 p) = 8%nat) by (rewrite length_firstn; lia).
  split; [| split; [| split]].
  - rewrite firstn_app, L8. replace (4 - 8)%nat with 0%nat by lia. rewrite firstn_O, app_nil_r.
    rewrite firstn_firstn. reflexivity.
  - rewrite skipn_app, L8. replace (4 - 8)%nat with 0%nat by lia. rewrite skipn_O.
    rewrite skipn_firstn_comm. replace (8 - 4)%nat with 4%nat by lia.
    rewrite firstn_app, length_firstn, length_skipn.
    replace (4 - Nat.min 4 (length p - 4))%nat with 0%nat by lia.
    rewrite firstn_O, app_nil_r, firstn_firstn. reflexivity.
  - rewrite skipn_app, L8. replace (8 - 8)%nat with 0%nat by lia. rewrite skipn_O.
    rewrite skipn_all2 by lia. cbn [app]. rewrite firstn_app, le4_length14. replace (4 - 4)%nat with 0%nat by lia.
    rewrite firstn_O, app_nil_r. apply firstn_all2. rewrite le4_length14. lia.
  - rewrite skipn_app, L8. rewrite skipn_all2 by lia. cbn [app].
    rewrite skipn_app, le4_length14. replace (12 - 8 - 4)%nat with 0%nat by lia. rewrite skipn_O.
    rewrite skipn_all2 by (rewrite le4_length14; lia). reflexivity.
Qed.

(** Four bytes known as a word are four unknown bytes. *)
Lemma rw_cells_c4_cb4 : forall segs m A pre (w : word) post,
  rw_cells segs m A (pre ++ C4 w :: post) -> rw_cells segs m A (pre ++ CB 4 (le4 w) :: post).
Proof.
  intros segs m A pre w post [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [_ H3]].
  split; [split|].
  - apply cells_wf_app. split; [exact H1| split; [reflexivity| exact H3]].
  - rewrite cells_bytes_app in *. cbn [cells_bytes cbytes] in *. exact Hb.
  - rewrite cells_size_app in *. cbn [cells_size csize] in *. exact Hw.
Qed.

(** The head's pad0 is at least 12 bytes (its [again] cell is well formed). *)
Lemma gz_head_pad0_len : forall segs m A have nxt pos mode fd path size want inp outp direct how start eof past level
                                strategy reset skip seek err msg pad0 pad1,
  rw_cells segs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                             reset skip seek err msg pad0 pad1) ->
  (12 <= length pad0)%nat.
Proof.
  intros until pad1. intros [[Hwf _] _]. unfold gz_head in Hwf. cbn [cells_wf cell_wf] in Hwf.
  destruct Hwf as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  rewrite length_firstn, length_skipn in H. lia.
Qed.

(** After a store of [v] into the [again] cell: the head with [pad0_ag v pad0]. *)
Lemma head_again_set : forall segs m A have nxt pos mode fd path size want inp outp direct how start eof past level
                              strategy reset skip seek err msg pad0 pad1 v,
  (12 <= length pad0)%nat ->
  rw_cells segs m A
    [C4 (wz have); CB 4 (firstn 4 pad0); C8 (wz nxt); C8 (wz pos);
     C4 (wz mode); C4 (wz fd); C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp);
     C4 (wz direct); CB 4 (firstn 4 (skipn 4 pad0)); C4 (wz how); C4 (wz v);
     C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy);
     C4 (wz reset); CB 4 pad1; C8 (wz skip); C4 (wz err); CB 4 (firstn 4 (skipn 12 pad0)); C8 (wz msg)] ->
  rw_cells segs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                             reset skip seek err msg (pad0_ag v pad0) pad1).
Proof.
  intros until v. intros L H.
  apply (rw_cells_c4_cb4 segs m A
           [C4 (wz have); CB 4 (firstn 4 pad0); C8 (wz nxt); C8 (wz pos);
            C4 (wz mode); C4 (wz fd); C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp);
            C4 (wz direct); CB 4 (firstn 4 (skipn 4 pad0)); C4 (wz how)]) in H.
  destruct (pad0_ag_parts v pad0 L) as (E1 & E2 & E3 & E4).
  unfold gz_head. rewrite E1, E2, E3, E4. exact H.
Qed.

Lemma firstn8_4444 : forall (A B C D : list byte), length A = 4%nat -> length B = 4%nat ->
  firstn 8 (A ++ B ++ C ++ D) = A ++ B.
Proof.
  intros A B C D LA LB. rewrite app_assoc. rewrite firstn_app, length_app, LA, LB.
  replace (8 - (4 + 4))%nat with 0%nat by lia. rewrite firstn_O, app_nil_r.
  apply firstn_all2. rewrite length_app, LA, LB. lia.
Qed.

Lemma skipn12_4444 : forall (A B C D : list byte), length A = 4%nat -> length B = 4%nat -> length C = 4%nat ->
  skipn 12 (A ++ B ++ C ++ D) = D.
Proof.
  intros A B C D LA LB LC. rewrite !app_assoc. rewrite skipn_app, !length_app, LA, LB, LC.
  replace (12 - (4 + 4 + 4))%nat with 0%nat by lia. rewrite skipn_O.
  rewrite skipn_all2 by (rewrite !length_app; lia). reflexivity.
Qed.

(** [pad0_ag v] on a model head's pad0 is the head's pad0 for the state with [again] = [v]. *)
Lemma pad0_ag_14 : forall {ptr DS IS : Type} (g : gzst ptr DS IS) p v,
  (16 <= length p)%nat -> pad0_ag v (pad0_14 g p) = pad0_14 (set_again v g) p.
Proof.
  intros ptr DS IS g p v L. unfold pad0_ag, pad0_14. cbn [set_again g_mode g_junk g_again].
  assert (L4 : length (firstn 4 p) = 4%nat) by (rewrite length_firstn; lia).
  destruct (g_mode g =? GZ_READ).
  - rewrite firstn8_4444, skipn12_4444 by (first [exact L4 | reflexivity]).
    rewrite <- app_assoc. reflexivity.
  - assert (LJ : length (firstn 4 (skipn 4 p)) = 4%nat) by (rewrite length_firstn, length_skipn; lia).
    rewrite firstn8_4444, skipn12_4444 by (first [exact L4 | exact LJ | reflexivity]).
    rewrite <- app_assoc. reflexivity.
Qed.

(** A model head's pad0 is at least 16 bytes (all four of its cells are well formed). *)
Lemma head_cells_pad0_len : forall segs m A have nxt pos mode fd path size want inp outp direct how start eof past
                                   level strategy reset skip seek err msg {ptr DS IS : Type} (g : gzst ptr DS IS) p pad1,
  rw_cells segs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                             reset skip seek err msg (pad0_14 g p) pad1) ->
  (16 <= length p)%nat.
Proof.
  intros until pad1. intros [[Hwf _] _]. unfold gz_head, pad0_14 in Hwf. cbn [cells_wf cell_wf] in Hwf.
  destruct Hwf as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H4 & _).
  destruct (g_mode g =? GZ_READ);
    repeat rewrite ?length_firstn, ?length_skipn, ?length_app, ?le4_length14 in H4; lia.
Qed.
