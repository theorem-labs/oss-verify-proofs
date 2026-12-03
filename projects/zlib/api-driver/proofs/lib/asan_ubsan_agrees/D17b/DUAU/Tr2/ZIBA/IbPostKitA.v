(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*            (ZIB_A, the post's kit,           ): the conversions the statement's post asks, on the dsl ASan image,
   from J6BP/IbPost6p (g-residue) and DP/Sp/PA_keepC: a known cell on writable memory as an rw cell, a writable range
   as some bytes, the window's byte cells as its bytes, one cell off / onto a cell list; inf_leave keeps the state and
   the in descriptor; a one-byte cell above the image as the memory's own byte. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Cells Mem Step Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).

(** inf_leave keeps the state and the in descriptor *)
Lemma back_leave_keepA : forall b : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst,
  w_s (b_w (back_leave ZArmsGen.ib_out b)) = w_s (b_w b) /\ b_i (back_leave ZArmsGen.ib_out b) = b_i b.
Proof.
  intros b. unfold back_leave. cbv zeta.
  destruct (_ <? _); [| split; reflexivity].
  destruct (ZArmsGen.ib_out _ _) as [o' stop]. split; reflexivity.
Qed.

(** a cell the walk knows, on writable memory, as the statement's cell *)
Lemma rw8_ofA : forall (m : mem) a v, MemRel.cell psegs m a 8 v -> wr_at psegs m a 8 -> rw_cells psegs m a [C8 (Z_to_bv 64 v)].
Proof.
  intros m a v C W. pose proof W as (W0 & W1 & _). split; [| exact W].
  apply CellBridge.cell_ro_cells_C8; [exact C | exact W0 | exact W1].
Qed.
Lemma rw4_ofA : forall (m : mem) a v, MemRel.cell psegs m a 4 v -> wr_at psegs m a 4 -> rw_cells psegs m a [C4 (Z_to_bv 64 v)].
Proof.
  intros m a v C W. pose proof W as (W0 & W1 & _). split; [| exact W].
  apply CellBridge.cell_ro_cells_C4; [exact C | exact W0 | exact W1].
Qed.
Lemma wr_subA : forall (m : mem) a n k l, wr_at psegs m a n -> 0 <= k -> 0 <= l -> k + l <= n -> wr_at psegs m (a + k) l.
Proof.
  intros m a n k l (W0 & W1 & W) K0 L0 KL. split; [lia|]. split; [lia|].
  intros i Hi. replace (a + k + i) with (a + (k + i)) by lia. apply W. lia.
Qed.

(** the window's byte cells read as bytes *)
Lemma arr_slice_nat_lengthA : forall (a : arr) ofs n, length (arr_slice_nat a ofs n) = n.
Proof. intros a ofs n. revert ofs. induction n as [|n IH]; intros ofs; cbn [arr_slice_nat length]; [reflexivity| rewrite IH; reflexivity]. Qed.
Lemma arr_slice_nat_nth_errorA : forall (a : arr) ofs n i, (i < n)%nat ->
  nth_error (arr_slice_nat a ofs n) i = Some (arr_get a (ofs + Z.of_nat i)).
Proof.
  intros a ofs n. revert ofs. induction n as [|n IH]; intros ofs i Hi; [lia|].
  destruct i as [|i]; cbn [arr_slice_nat nth_error].
  - rewrite Z.add_0_r. reflexivity.
  - rewrite IH by lia. f_equal. f_equal. lia.
Qed.
Lemma cells1_bytes_atA : forall (m : mem) A n (w : arr) l,
  MemRel.cells psegs m A 1 1 n (arr_get w) -> 0 <= A -> A + n <= 2^64 -> 0 <= l <= n ->
  bytes_at psegs m A (to_bytes (arr_slice w 0 l)).
Proof.
  intros m A n w l C A0 A1 L0. unfold to_bytes, arr_slice.
  split; [lia|]. rewrite length_map, arr_slice_nat_lengthA. split; [lia|].
  intros i Hi.
  rewrite nth_error_map, arr_slice_nat_nth_errorA by exact Hi. cbn [option_map].
  pose proof (C (0 + Z.of_nat i) ltac:(lia)) as Ci. apply (CellBridge.cell_ov psegs) in Ci.
  pose proof (CellBridge.ov_bytes_at psegs m (Z_to_le_bytes 1 (arr_get w (0 + Z.of_nat i))) (A + 1 * (0 + Z.of_nat i))
                ltac:(lia) ltac:(cbn; lia) Ci) as (_ & _ & B).
  specialize (B 0%nat ltac:(cbn; lia)). rewrite Z.add_0_r in B.
  replace (A + 1 * (0 + Z.of_nat i)) with (A + Z.of_nat i) in B by lia.
  rewrite B. reflexivity.
Qed.

(** one cell off the front of a list, and back on *)
Lemma rw_split1A : forall (m : mem) A c cs, rw_cells psegs m A (c :: cs) ->
  rw_cells psegs m A [c] /\ rw_cells psegs m (A + Z.of_nat (csize c)) cs.
Proof.
  intros m A c cs H. apply (proj1 (ABytes.rw_cells_app _ _ _ [c] cs)) in H.
  cbn [cells_size] in H. rewrite Nat.add_0_r in H. exact H.
Qed.
Lemma rw_join1A : forall (m : mem) A c cs, rw_cells psegs m A [c] -> rw_cells psegs m (A + Z.of_nat (csize c)) cs ->
  rw_cells psegs m A (c :: cs).
Proof.
  intros m A c cs H1 H2. apply (proj2 (ABytes.rw_cells_app _ _ _ [c] cs)).
  cbn [cells_size]. rewrite Nat.add_0_r. split; assumption.
Qed.
Lemma rw_atA : forall (m : mem) A A' cs, A = A' -> rw_cells psegs m A cs -> rw_cells psegs m A' cs.
Proof. intros m A A' cs E H. subst A'. exact H. Qed.

Lemma zlength_slice0A : forall (a : arr) n, 0 <= n -> zlength (arr_slice a 0 n) = n.
Proof. intros a n Hn. unfold zlength, arr_slice. rewrite arr_slice_nat_lengthA. lia. Qed.

(** a writable range off the image holds some bytes *)
Lemma rw_cb_of_wviewA : forall (m : mem) A (n : nat), 0 <= A -> A + Z.of_nat n <= 2^64 ->
  (A + Z.of_nat n <= AddrAU.img_lo \/ AddrAU.img_hi <= A) ->
  (forall a, A <= a < A + Z.of_nat n -> wview psegs m (wa a) <> None) -> exists bs, rw_cells psegs m A [CB n bs].
Proof.
  intros m A n H0 H1 HR W.
  assert (S : stk psegs m A (A + Z.of_nat n)).
  { split; [lia|]. split; [lia|]. intros a Ha. pose proof (W a Ha) as Wa. split; [exact Wa|].
    rewrite ref_wview_overlay in Wa by (rewrite wa_unsigned by lia; lia).
    rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia).
    destruct (m (wa a)) as [b|]; [exists b; reflexivity| contradiction]. }
  destruct (stk_carve psegs m A (A + Z.of_nat n) n S ltac:(lia)) as [_ (junk & RW)].
  replace (A + Z.of_nat n - Z.of_nat n) with A in RW by lia. exists junk. exact RW.
Qed.

(** a one-byte cell above the image is the memory's own byte *)
Lemma cell1_own : forall (m : mem) a v, MemRel.cell psegs m a 1 v -> AddrAU.img_hi <= a < 2 ^ 63 ->
  m (Z_to_bv 64 a) = Some (Z_to_bv 8 v).
Proof.
  intros m a v H Ha. apply (CellBridge.cell_ov psegs) in H.
  pose proof (CellBridge.ov_bytes_at psegs m (Z_to_le_bytes 1 v) a ltac:(lia) ltac:(cbn; lia) H) as (_ & _ & B).
  specialize (B 0%nat ltac:(cbn; lia)). rewrite Z.add_0_r in B.
  rewrite ref_mrd_overlay in B by (rewrite wa_unsigned by lia; lia).
  unfold wa in B. rewrite B. cbn. f_equal; try (apply bv_eq; rewrite !Z_to_bv_unsigned; unfold bv_wrap; cbn;
  rewrite Z.mod_mod by lia; reflexivity).
Qed.
