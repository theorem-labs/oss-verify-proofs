(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*        (zlib 1.4,           ; NEW): the byte facts of deflateCopy's 1.4 buffer copies for layer D (A_dcRepA).
   1.4 copies each buffer only as far as the source uses it, so the copy's buffer holds, index by index, either the
   source's byte at the same offset or the byte the allocator left there (A_dcCells.bblit). The model row
   Api14.deflateCopy14_m says the same with arr_blit over the fresh block's bytes (Deflate.blk_bytes / blk_ush of the
   grant's oracle). This text carries:
   - [bblit_nth_in] / [bblit_nth_out]: the bytes of a bblit;
   - [sel_cellsA]: E1 cells of a buffer whose entries are the source's (bytes equal at the same offset) or given;
   - [mrd_cbA]: a byte of a [CB k bs] cell list.
   No walk, no statement of another text. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd Require Import A_dcCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dcKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** ** the bytes of a bblit *)

Lemma bblit_nth_in : forall (X : list byte) o src i, (Z.to_nat o <= length X)%nat ->
  (Z.to_nat o <= i < Z.to_nat o + length src)%nat ->
  nth_error (bblit X o src) i = nth_error src (i - Z.to_nat o).
Proof.
  intros X o src i LE Hi. unfold bblit.
  assert (LF : length (firstn (Z.to_nat o) X) = Z.to_nat o) by (rewrite firstn_length; lia).
  rewrite nth_error_app2 by (rewrite LF; lia). rewrite LF.
  rewrite nth_error_app1 by lia. reflexivity.
Qed.

Lemma bblit_nth_out : forall (X : list byte) o src i, (Z.to_nat o + length src <= length X)%nat ->
  (i < Z.to_nat o \/ Z.to_nat o + length src <= i)%nat ->
  nth_error (bblit X o src) i = nth_error X i.
Proof.
  intros X o src i LE Hi. unfold bblit.
  assert (LF : length (firstn (Z.to_nat o) X) = Z.to_nat o) by (rewrite firstn_length; lia).
  destruct Hi as [Hi|Hi].
  - rewrite nth_error_app1 by (rewrite LF; lia).
    rewrite <- (firstn_skipn (Z.to_nat o) X) at 2. rewrite nth_error_app1 by (rewrite LF; lia). reflexivity.
  - rewrite nth_error_app2 by (rewrite LF; lia). rewrite LF.
    rewrite nth_error_app2 by lia.
    rewrite <- (firstn_skipn (Z.to_nat o + length src) X) at 2.
    assert (LG : length (firstn (Z.to_nat o + length src) X) = (Z.to_nat o + length src)%nat)
      by (rewrite firstn_length; lia).
    rewrite (nth_error_app2 (firstn (Z.to_nat o + length src) X)) by (rewrite LG; lia). rewrite LG.
    f_equal. lia.
Qed.

(** ** a byte of a byte run in memory *)

Lemma mrd_cbA : forall (m : mem) A (k : nat) bs i, rw_cells psegs m A [CB k bs] -> 0 <= i < Z.of_nat k ->
  0 <= A -> A + Z.of_nat k <= 2 ^ 64 ->
  mrd psegs m (wa (A + i)) = nth_error bs (Z.to_nat i).
Proof.
  intros m A k bs i H Hi A0 AH.
  pose proof (read_pieceA m A [CB k bs] 0%nat (CB k bs) (Z.to_nat i) H eq_refl ltac:(cbn [csize]; lia) A0
                ltac:(cbn [cells_size csize]; lia)) as R.
  cbn [cbytes] in R. change (Z.of_nat 0) with 0 in R. rewrite Z.add_0_r, Z2Nat.id in R by lia. exact R.
Qed.

(** ** E1 cells of a buffer whose entries are the source's or given ones *)

Lemma sel_cellsA : forall (m : mem) A As stride (w : nat) n (fs fg : Z -> Z) (sel : Z -> bool),
  MemRel.cells psegs m As stride w n fs ->
  (forall i, 0 <= i < n -> sel i = true ->
     forall j, 0 <= j < Z.of_nat w ->
       mrd psegs m (wa (A + stride * i + j)) = mrd psegs m (wa (As + stride * i + j))) ->
  (forall i, 0 <= i < n -> sel i = false -> MemRel.cell psegs m (A + stride * i) w (fg i)) ->
  0 <= A -> 0 <= As -> 0 <= stride -> Z.of_nat w <= stride ->
  A + stride * n <= 2 ^ 64 -> As + stride * n <= 2 ^ 64 ->
  MemRel.cells psegs m A stride w n (fun i => if sel i then fs i else fg i).
Proof.
  intros m A As stride w n fs fg sel CS EQ FG A0 As0 St Ws AH AsH i Hi. cbv beta.
  destruct (sel i) eqn:E.
  - eapply (cell_shiftA m m (As + stride * i) (A + stride * i) w (fs i)); [exact (CS i Hi) | | nia | nia | nia | nia].
    intros j Hj. exact (EQ i Hi E j Hj).
  - exact (FG i Hi E).
Qed.
