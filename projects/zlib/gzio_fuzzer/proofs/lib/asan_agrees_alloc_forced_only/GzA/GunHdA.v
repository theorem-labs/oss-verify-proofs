(* SPDX-License-Identifier: MIT *)
(** * GzA.GunHdA — PGzungetcA's word-form head and a read handle's model head on gzio's ASan image

    PGzungetcA's 1.4 walks state the head as [PGzungetcA.gunA_hd]: [GzRel.gz_head] with pad0's junk (68) and again
    (76) as word cells, the cells of GzR.RLook's [glk_hd].  [GzRel.gz_rel] states a read handle's head with
    [pad0_14 g p].  [gunA_hd_of] / [gunA_hd_to] convert, for PGzungetcOkA's composition: RLook's proofs, with
    [Zh_kit.rw_cells_recast] (asegs) for GzI.GiKit's [gi_cells_recast] (psegs), and its three pad0 lemmas restated
    here so that no plain-image file is required. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Mem Cells Step Frame ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require Import GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import PGzungetcA.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** pad0's model runs depend on its first 16 bytes only, cut in four (RLook's [glk_pad0_split]). *)
Lemma gunA_pad0_split : forall {ptr DS IS : Type} (g : gzst ptr DS IS) p, (16 <= length p)%nat ->
  pad0_14 g p = pad0_14 g (firstn 4 p ++ firstn 4 (skipn 4 p) ++ firstn 4 (skipn 8 p) ++ firstn 4 (skipn 12 p)).
Proof.
  intros ptr DS IS g p L.
  do 16 (destruct p as [|? p]; [cbn in L; lia|]).
  reflexivity.
Qed.

(** RLook's [glk_pad0_4444]. *)
Lemma gunA_pad0_4444 : forall {ptr DS IS : Type} (g : gzst ptr DS IS) (A B C D : list byte),
  length A = 4%nat -> length B = 4%nat -> length C = 4%nat -> length D = 4%nat ->
  firstn 4 (pad0_14 g (A ++ B ++ C ++ D)) = A
  /\ firstn 4 (skipn 4 (pad0_14 g (A ++ B ++ C ++ D)))
     = (if g_mode g =? GZ_READ then le4 (wz (g_junk g)) else B)
  /\ firstn 4 (skipn 8 (pad0_14 g (A ++ B ++ C ++ D))) = le4 (wz (g_again g))
  /\ firstn 4 (skipn 12 (pad0_14 g (A ++ B ++ C ++ D))) = D.
Proof.
  intros ptr DS IS g A B C D LA LB LC LD.
  destruct A as [|a0 [|a1 [|a2 [|a3 [|]]]]]; try discriminate LA.
  destruct B as [|b0 [|b1 [|b2 [|b3 [|]]]]]; try discriminate LB.
  destruct C as [|c0 [|c1 [|c2 [|c3 [|]]]]]; try discriminate LC.
  destruct D as [|d0 [|d1 [|d2 [|d3 [|]]]]]; try discriminate LD.
  unfold pad0_14. destruct (g_mode g =? GZ_READ); cbn; repeat split; reflexivity.
Qed.

(** RLook's [glk_runs_len]. *)
Lemma gunA_runs_len : forall p : list byte, (16 <= length p)%nat ->
  length (firstn 4 p) = 4%nat /\ length (firstn 4 (skipn 4 p)) = 4%nat
  /\ length (firstn 4 (skipn 8 p)) = 4%nat /\ length (firstn 4 (skipn 12 p)) = 4%nat.
Proof. intros p L. rewrite !length_firstn, !length_skipn. lia. Qed.

(** A read handle's model head as [gunA_hd] (RLook's [glk_hd_of]). *)
Lemma gunA_hd_of : forall {ptr DS IS : Type} (g : gzst ptr DS IS) m A have nxt pos mode fd path size want inp outp
                          direct how start eof past level strategy reset skip seek err msg p pad1,
  g_mode g = GZ_READ ->
  rw_cells asegs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                        reset skip seek err msg (pad0_14 g p) pad1) ->
  rw_cells asegs m A (gunA_hd have nxt pos mode fd path size want inp outp direct (g_junk g) how (g_again g) start eof
                        past level strategy reset skip err msg (firstn 4 p) (firstn 4 (skipn 12 p)) pad1).
Proof.
  intros ptr DS IS g m A have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset
         skip seek err msg p pad1 Hm H.
  assert (L : (16 <= length p)%nat) by (eapply head_cells_pad0_len; exact H).
  destruct (gunA_runs_len p L) as (L1 & L2 & L3 & L4).
  pose proof H as [[W _] _].
  rewrite (gunA_pad0_split g p L) in H, W.
  destruct (gunA_pad0_4444 g _ _ _ _ L1 L2 L3 L4) as (E1 & E2 & E3 & E4).
  unfold gz_head in H, W. rewrite E1, E2, E3, E4, Hm, Z.eqb_refl in H, W.
  eapply rw_cells_recast; [exact H| |].
  - unfold gunA_hd. cbn [cells_wf cell_wf] in W |- *. tauto.
  - unfold gunA_hd. cbn [cells_bytes cbytes]. reflexivity.
Qed.

(** Back: a [gunA_hd] whose junk / again words are a read handle's is that handle's model head (RLook's
    [glk_hd_to]). *)
Lemma gunA_hd_to : forall {ptr DS IS : Type} (g : gzst ptr DS IS) m A have nxt pos mode fd path size want inp outp
                          direct how start eof past level strategy reset skip seek err msg p pad1,
  g_mode g = GZ_READ -> (16 <= length p)%nat ->
  rw_cells asegs m A (gunA_hd have nxt pos mode fd path size want inp outp direct (g_junk g) how (g_again g) start eof
                        past level strategy reset skip err msg (firstn 4 p) (firstn 4 (skipn 12 p)) pad1) ->
  rw_cells asegs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                        reset skip seek err msg (pad0_14 g p) pad1).
Proof.
  intros ptr DS IS g m A have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset
         skip seek err msg p pad1 Hm L H.
  destruct (gunA_runs_len p L) as (L1 & L2 & L3 & L4).
  pose proof H as [[W _] _].
  rewrite (gunA_pad0_split g p L).
  destruct (gunA_pad0_4444 g _ _ _ _ L1 L2 L3 L4) as (E1 & E2 & E3 & E4).
  eapply rw_cells_recast; [exact H| |].
  - unfold gz_head. rewrite E1, E2, E3, E4, Hm, Z.eqb_refl. unfold gunA_hd in W. cbn [cells_wf cell_wf] in W |- *.
    rewrite le4_length14. tauto.
  - unfold gz_head, gunA_hd. rewrite E1, E2, E3, E4, Hm, Z.eqb_refl. cbn [cells_bytes cbytes]. reflexivity.
Qed.
