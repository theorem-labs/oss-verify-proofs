(** * MgH.MgGzLeaf — minigzip S2 (       ): facts about the gz model's results the harness walk needs.

    [gzread_leaf]: a result of gzread (a leaf of the model, Lib/ITreeLeaf's [tleaf]) is negative or the number of
    bytes read.  The harness passes gzread's count to fwrite as the length of the bytes it read; the walk takes this
    from the leaf through [implM_reach].

    MgU copy at zlib 1.4 (      , 2026-11-12): the plain 1.4 MgH/MgGzLeaf of union u6 with the MgU copy of its GzR
    import (as the 1.3.1 MgU copy: that one line). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree ITreeLeaf Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzLib.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import PFetchGM.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzModelsRS GzOpenMg GzOpsMg.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section Leaf.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).

Lemma gzread_leaf : forall f len (s s' : GSt) r,
  tleaf (gzread gops gfuel f len s) (Ok (r, s')) -> snd (fst r) < 0 \/ snd (fst r) = zlen (snd r).
Proof.
  intros f len s s' r H.
  unfold gzread, gr_opsMg, gzopsMg in H. cbn [gret gbind] in H.
  destruct f as [g|].
  - destruct (not_reading g).
    + cbn in H. injection H as <- <-. cbn. left. lia.
    + (* zlib 1.4 (s2, 2026-11-12): read_unstall first; a stall with no output is one more -1 arm *)
      unfold mbind in H. apply tleaf_ebind in H. destruct H as ([gu su] & _ & H). cbn [fst snd] in H.
      cbv beta iota in H.
      destruct (len >? INT_MAX); cbv beta iota in H.
      * apply tleaf_ebind in H. destruct H as ([g' s1] & _ & H2). cbn in H2.
        injection H2 as <- <-. cbn. left. lia.
      * apply tleaf_ebind in H. destruct H as ([[g1 got] s1] & _ & H2). cbn [fst snd] in H2.
        cbv beta iota zeta in H2.
        destruct ((zlen got =? 0) && negb ((g_err g1 =? Z_OK) || (g_err g1 =? Z_BUF_ERROR))); cbv beta iota in H2.
        -- cbn in H2. injection H2 as <- <-. cbn. left. lia.
        -- destruct ((zlen got =? 0) && negb (g_again g1 =? 0)); cbv beta iota in H2.
           ++ apply tleaf_ebind in H2. destruct H2 as ([g' s2] & _ & H3). cbn in H3.
              injection H3 as <- <-. cbn. left. lia.
           ++ cbn in H2. injection H2 as <- <-. cbn. right. reflexivity.
  - cbn in H. injection H as <- <-. cbn. left. lia.
Qed.

(** gz_error and gz_reset keep the mode. *)
Lemma gz_error_mode : forall g err msg (s s' : GSt) g',
  tleaf (gz_error gops g err msg s) (Ok (g', s')) -> g_mode g' = g_mode g.
Proof.
  intros g err msg s s' g' H.
  unfold gz_error, gr_opsMg, gzopsMg in H. cbn [gret gbind] in H. unfold mbind in H.
  apply tleaf_ebind in H. destruct H as ([g1 s1] & H1 & H).
  assert (E1 : g_mode g1 = g_mode g).
  { destruct (g_msg g) as [[p l]|].
    - apply tleaf_ebind in H1. destruct H1 as ([u s2] & _ & H1). cbn in H1. injection H1 as <- _. reflexivity.
    - cbn in H1. injection H1 as <- _. reflexivity. }
  destruct msg as [mm|].
  - destruct (err =? Z_MEM_ERROR).
    + cbn in H. injection H as <- _. cbn.
      (* zlib 1.4: gz_error has no x.have branch, so there is no [if] left *)
      first [exact E1 | (match goal with |- context [if ?c then _ else _] => destruct c end; exact E1)].
    + apply tleaf_ebind in H. destruct H as ([p s2] & _ & H).
      destruct p; cbn in H; injection H as <- _; cbn;
        first [exact E1 | (match goal with |- context [if ?c then _ else _] => destruct c end; exact E1)].
  - cbn in H. injection H as <- _. cbn.
    first [exact E1 | (match goal with |- context [if ?c then _ else _] => destruct c end; exact E1)].
Qed.

Lemma gz_reset_mode : forall g (s s' : GSt) g', tleaf (gz_reset gops g s) (Ok (g', s')) -> g_mode g' = g_mode g.
Proof.
  intros g s s' g' H.
  unfold gz_reset in H. unfold gr_opsMg, gzopsMg in H. cbn [gret gbind] in H. unfold mbind in H.
  apply tleaf_ebind in H. destruct H as ([g4 s1] & H1 & H).
  apply gz_error_mode in H1. cbn in H. injection H as <- _. cbn. rewrite H1. cbn.
  match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

(** [gzopen_leaf]: a handle gzopen returns has the mode its mode string parses to (append opens for writing).  The
    harness's gz_compress needs a write handle; its mode strings ("wb", a digit, maybe f / h / R) parse to
    GZ_WRITE. *)
Lemma gzopen_leaf : forall path mode (s s' : GSt) (g : G) pm,
  tleaf (gzopen gops path mode s) (Ok (Some g, s')) -> parse_mode mode mode0 = Some pm ->
  g_mode g = (if pm_mode pm =? GZ_APPEND then GZ_WRITE else pm_mode pm).
Proof.
  intros path mode s s' g pm H Hpm.
  unfold gzopen, gz_open, gr_opsMg, gzopsMg in H. cbn [gret gbind] in H.
  unfold mbind in H. apply tleaf_ebind in H. destruct H as ([sp s1] & _ & H). cbn [fst snd] in H.
  destruct sp as [p|]; cbn [fst snd] in H; [| cbn in H; congruence].
  rewrite Hpm in H. cbn [fst snd] in H.
  destruct (pm_mode pm =? GZ_NONE); cbn [fst snd] in H.
  { apply tleaf_ebind in H. destruct H as ([u s2] & _ & H). cbn in H. congruence. }
  (* zlib 1.4 (s2): two refused mode pairs (reading with 'T'; writing with 'G') *)
  destruct ((pm_mode pm =? GZ_READ) && (pm_direct pm =? 1)); cbn [fst snd] in H.
  { apply tleaf_ebind in H. destruct H as ([u s2] & _ & H). cbn in H. congruence. }
  destruct (negb (pm_mode pm =? GZ_READ) && (pm_direct pm =? -1)); cbn [fst snd] in H.
  { apply tleaf_ebind in H. destruct H as ([u s2] & _ & H). cbn in H. congruence. }
  apply tleaf_ebind in H. destruct H as ([pp s2] & _ & H). cbn [fst snd] in H.
  destruct pp as [q|]; cbn [fst snd] in H;
    [| apply tleaf_ebind in H; destruct H as ([u s3] & _ & H); cbn in H; congruence].
  apply tleaf_ebind in H. destruct H as ([rfd s3] & _ & H). cbn [fst snd] in H.
  destruct rfd as [fd'|e]; cbn [fst snd] in H.
  2: { apply tleaf_ebind in H. destruct H as ([u s4] & _ & H). apply tleaf_ebind in H.
       destruct H as ([u' s5] & _ & H). cbn in H. congruence. }
  apply tleaf_ebind in H. destruct H as ([g1 s4] & H1 & H). cbn [fst snd] in H.
  apply tleaf_ebind in H. destruct H as ([g2 s5] & H2 & H). cbn [fst snd] in H.
  apply tleaf_ebind in H. destruct H as ([g3 s6] & H3 & H).
  cbn in H. injection H as <- _.
  assert (E1 : g_mode g1 = (if pm_mode pm =? GZ_APPEND then GZ_WRITE else pm_mode pm)).
  { destruct (pm_mode pm =? GZ_APPEND); cbn [fst snd] in H1.
    - apply tleaf_ebind in H1. destruct H1 as ([u s7] & _ & H1). cbn in H1. injection H1 as <- _. reflexivity.
    - cbn in H1. injection H1 as <- _. reflexivity. }
  assert (E2 : g_mode g2 = g_mode g1).
  { destruct (g_mode g1 =? GZ_READ); cbn [fst snd] in H2.
    - apply tleaf_ebind in H2. destruct H2 as ([u s7] & _ & H2). cbn in H2. injection H2 as <- _. reflexivity.
    - cbn in H2. injection H2 as <- _. reflexivity. }
  apply gz_reset_mode in H3. rewrite H3, E2, E1. reflexivity.
Qed.

End Leaf.
