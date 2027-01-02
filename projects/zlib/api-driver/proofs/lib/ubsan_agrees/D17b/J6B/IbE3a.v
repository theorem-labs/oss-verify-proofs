(* E24b E3, IbE3a (       ): generic bridges for the entry bridge (IbE3S), from the DU premises (rw_cells / bytes_at /
   wr_at / stk over psegs) to E1's cells and mapped over s6u_segs; an array read out of a byte list; the image below
   a___init_ssp_1 clear; two ranges apart from a pointwise fact. rw_cells_cell8/4, bytes_cells1, mapped_of_* and
   rod6_of_DU restate env14 DU/Zd/ZdDeflRepU's (            ) so the E3 cone does not pull in deflate. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Cells Mem Step Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require CatExec RefMemcpyLib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU U2Kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RDriver_iface.   (*       PRELRO_LO / PRELRO_HI *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).

(** one 8- / 4-byte cell of an rw cell list, as E1's cell of the value it was stored from *)
Lemma rw_cells_cell8 : forall (m : mem) A cs k v, rw_cells psegs m A cs -> cell_at cs k = Some (C8 (Z_to_bv 64 v)) ->
  MemRel.cell Segs6u.s6u_segs m (A + Z.of_nat k) 8 v.
Proof.
  intros m A cs k v H Hc. apply CellBridge.cell_ov. unfold Segs6u.s6u_segs.
  pose proof (rw_cells_read psegs m A cs k _ H Hc) as R. cbn [csize cbytes] in R.
  rewrite CellBridge.le8_Z_to_bv in R. exact R.
Qed.

Lemma rw_cells_cell4 : forall (m : mem) A cs k v, rw_cells psegs m A cs -> cell_at cs k = Some (C4 (Z_to_bv 64 v)) ->
  MemRel.cell Segs6u.s6u_segs m (A + Z.of_nat k) 4 v.
Proof.
  intros m A cs k v H Hc. apply CellBridge.cell_ov. unfold Segs6u.s6u_segs.
  pose proof (rw_cells_read psegs m A cs k _ H Hc) as R. cbn [csize cbytes] in R.
  rewrite CellBridge.le4_Z_to_bv in R. exact R.
Qed.

Lemma rw_cells_bytes : forall (m : mem) A cs, rw_cells psegs m A cs -> bytes_at psegs m A (cells_bytes cs).
Proof. intros m A cs [[_ H] _]. exact H. Qed.

Lemma rw_cells_wr : forall (m : mem) A cs, rw_cells psegs m A cs -> wr_at psegs m A (Z.of_nat (cells_size cs)).
Proof. intros m A cs [_ H]. exact H. Qed.

(* one CB cell: its bytes and its writable range, with the size kept symbolic (a 32768-long unary nat overflows the
   8 MiB stack in the kernel) *)
Lemma rw_cells_bytes_CB : forall (m : mem) A n bs, rw_cells psegs m A [CB n bs] -> bytes_at psegs m A bs.
Proof. intros m A n bs H. pose proof (rw_cells_bytes m A _ H) as X. cbn [cells_bytes cbytes] in X. rewrite app_nil_r in X. exact X. Qed.

Lemma rw_cells_wr_CB : forall (m : mem) A n bs, rw_cells psegs m A [CB n bs] -> wr_at psegs m A (Z.of_nat n).
Proof. intros m A n bs H. pose proof (rw_cells_wr m A _ H) as X. cbn [cells_size csize] in X. rewrite Nat.add_0_r in X. exact X. Qed.

Lemma e3_arr_get_of_list : forall l i, 0 <= i < zlength l -> arr_get (arr_of_list l) i = nth (Z.to_nat i) l 0.
Proof.
  intros l i Hi. unfold arr_of_list, parr_of_list. rewrite (arr_get_upd l _ 0 i 0).
  unfold arr_inb. rewrite arr_len_make.
  replace (0 <=? i) with true by (symmetry; apply Z.leb_le; lia).
  replace (i <? 0 + zlength l) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (i <? zlength l) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb]. rewrite Z.sub_0_r. reflexivity.
Qed.

Lemma cells_ext : forall (m : mem) P st w n f g, MemRel.cells Segs6u.s6u_segs m P st w n f ->
  (forall i, 0 <= i < n -> f i = g i) -> MemRel.cells Segs6u.s6u_segs m P st w n g.
Proof. intros m P st w n f g H E i Hi. rewrite <- (E i Hi). exact (H i Hi). Qed.

(** a byte buffer as one-byte cells *)
Lemma bytes_cells1 : forall (m : mem) a (l : list Z), bytes_at psegs m a (Stdio.to_bytes l) ->
  MemRel.cells Segs6u.s6u_segs m a 1 1 (zlength l) (fun i => nth (Z.to_nat i) l 0).
Proof.
  intros m a l H i Hi. apply CellBridge.cell_ov. unfold Segs6u.s6u_segs. unfold zlength in Hi.
  assert (Hk : (Z.to_nat i + 1 <= length (Stdio.to_bytes l))%nat) by (unfold Stdio.to_bytes; rewrite length_map; lia).
  pose proof (bytes_at_ov_read psegs m a (Stdio.to_bytes l) (Z.to_nat i) 1 H Hk) as R.
  replace (Z_to_bv 64 (a + 1 * i)) with (wa (a + Z.of_nat (Z.to_nat i))) by (unfold wa; f_equal; lia).
  rewrite R. f_equal. unfold Stdio.to_bytes. rewrite skipn_map, firstn_map.
  rewrite (CatExec.skipn_nth l (Z.to_nat i) 0) by lia. reflexivity.
Qed.

Lemma bytes_cells_arr : forall (m : mem) a (l : list Z), bytes_at psegs m a (Stdio.to_bytes l) ->
  MemRel.cells Segs6u.s6u_segs m a 1 1 (zlength l) (arr_get (arr_of_list l)).
Proof.
  intros m a l H. eapply cells_ext; [exact (bytes_cells1 m a l H)|].
  intros i Hi. symmetry. apply e3_arr_get_of_list. exact Hi.
Qed.

(** an array's first [k] entries, as one-byte cells *)
Lemma bytes_cells_slice : forall (m : mem) a (x : arr) k, 0 <= k -> bytes_at psegs m a (Stdio.to_bytes (arr_slice x 0 k)) ->
  MemRel.cells Segs6u.s6u_segs m a 1 1 k (arr_get x).
Proof.
  intros m a x k Hk H. pose proof (bytes_cells1 m a _ H) as C. rewrite arr_slice_length in C.
  replace (Z.max 0 k) with k in C by lia.
  eapply cells_ext; [exact C|]. intros i Hi. unfold arr_slice. rewrite arr_slice_nat_nth by lia.
  f_equal. lia.
Qed.

(** an array read out of a byte list: entry [i] is the [w] bytes from [off + w * i], little-endian *)
Definition rd_arr (bs : list byte) (off : Z) (w : nat) (n : Z) : arr :=
  arr_of_list (map (fun i => bytes_le_to_Z (firstn w (skipn (Z.to_nat (off + Z.of_nat w * Z.of_nat i)) bs)))
                   (seq 0 (Z.to_nat n))).

Lemma rd_arr_len : forall bs off w n, 0 <= n -> arr_len (rd_arr bs off w n) = n.
Proof. intros bs off w n Hn. unfold rd_arr. rewrite arr_len_of_list. unfold zlength. rewrite length_map, length_seq. lia. Qed.

Lemma rd_arr_get : forall bs off w n i, 0 <= i < n ->
  arr_get (rd_arr bs off w n) i = bytes_le_to_Z (firstn w (skipn (Z.to_nat (off + Z.of_nat w * i)) bs)).
Proof.
  intros bs off w n i Hi. unfold rd_arr.
  rewrite e3_arr_get_of_list by (unfold zlength; rewrite length_map, length_seq; lia).
  set (f := fun i0 : nat => bytes_le_to_Z (firstn w (skipn (Z.to_nat (off + Z.of_nat w * Z.of_nat i0)) bs))).
  rewrite (nth_indep _ 0 (f 0%nat)) by (rewrite length_map, length_seq; lia).
  rewrite map_nth, seq_nth by lia. unfold f. replace (Z.of_nat (0 + Z.to_nat i)) with i by lia. reflexivity.
Qed.

Lemma rd_arr_bound : forall bs off w n i, 0 <= off -> 0 <= i < n -> off + Z.of_nat w * n <= Z.of_nat (length bs) ->
  0 <= arr_get (rd_arr bs off w n) i < 2 ^ (8 * Z.of_nat w).
Proof.
  intros bs off w n i Ho Hi Hl. rewrite rd_arr_get by exact Hi.
  assert (Hw : Z.of_nat w * i + Z.of_nat w <= Z.of_nat w * n) by nia.
  assert (Hw0 : 0 <= Z.of_nat w * i) by nia.
  apply RefMemcpyLib.lez_bound_len. rewrite firstn_length, skipn_length. lia.
Qed.

Lemma rd_arr_cells : forall (m : mem) A bs off w n, bytes_at psegs m A bs -> 0 <= off -> 0 <= n ->
  off + Z.of_nat w * n <= Z.of_nat (length bs) ->
  MemRel.cells Segs6u.s6u_segs m (A + off) (Z.of_nat w) w n (arr_get (rd_arr bs off w n)).
Proof.
  intros m A bs off w n H Ho Hn Hl i Hi. rewrite rd_arr_get by exact Hi.
  assert (Hw : Z.of_nat w * i + Z.of_nat w <= Z.of_nat w * n) by nia.
  assert (Hw0 : 0 <= Z.of_nat w * i) by nia.
  apply CellBridge.cell_ov. unfold Segs6u.s6u_segs.
  set (k := Z.to_nat (off + Z.of_nat w * i)).
  pose proof (bytes_at_ov_read psegs m A bs k w H ltac:(unfold k; lia)) as R.
  replace (Z_to_bv 64 (A + off + Z.of_nat w * i)) with (wa (A + Z.of_nat k)) by (unfold wa, k; f_equal; lia).
  rewrite R. f_equal.
  assert (Ll : length (firstn w (skipn k bs)) = w) by (rewrite firstn_length, skipn_length; unfold k; lia).
  pose proof (RefMemcpyLib.Z_to_le_bytes_lez (firstn w (skipn k bs))) as E. rewrite Ll in E. symmetry. exact E.
Qed.

(** writable bytes off the image are mapped in the overlay *)
Lemma mapped_of_wr_at : forall (m : mem) a n, wr_at psegs m a n -> (a + n <= AddrU.img_lo \/ AddrU.img_hi <= a) ->
  MemRel.mapped m a n.
Proof.
  intros m a n (Ha & Hn & H) Hout x Hx.
  pose proof (H (bv_unsigned x - a) ltac:(lia)) as W.
  replace (a + (bv_unsigned x - a)) with (bv_unsigned x) in W by lia.
  unfold wa in W. rewrite Z_to_bv_bv_unsigned in W. rewrite ref_wview_overlay in W by lia. exact W.
Qed.

Lemma mapped_of_stk : forall (m : mem) lo hi a n, stk psegs m lo hi -> lo <= a -> a + n <= hi -> AddrU.img_hi <= lo ->
  MemRel.mapped m a n.
Proof.
  intros m lo hi a n (H0 & H1 & H) Ha Hn Hlo x Hx.
  destruct (H (bv_unsigned x) ltac:(lia)) as [W _].
  unfold wa in W. rewrite Z_to_bv_bv_unsigned in W. rewrite ref_wview_overlay in W by lia. exact W.
Qed.

(** the image below __init_ssp's .got slot is clear in the overlay: the read-only segments (mem_inv) and
    .data.rel.ro (ArmStmtP.prelro_cells0) *)
Lemma rod6_of_DU : forall (m : mem), mem_inv psegs m -> ArmStmtP.prelro_cells0 m -> InflRod6.rod6_clear m.
Proof.
  intros m MI UR x Hx. unfold InflRod6.ROD6_LO, InflRod6.ROD6_HI in Hx. rewrite <- (Z_to_bv_bv_unsigned x).
  destruct (Z_lt_le_dec (bv_unsigned x) AddrU.seg2_lo) as [E|E].
  - apply (U2Kit.pristine_of_mem_inv m MI). lia.
  - unfold ArmStmtP.prelro_cells0, RDriver_iface.PRELRO_LO, RDriver_iface.PRELRO_HI in UR. apply UR. lia.
Qed.

(** two ranges apart from a pointwise fact; an empty first range keeps its base out of the second *)
Lemma apart_pw : forall a n X k (P : Z -> Prop), 0 <= n -> 0 < k -> (forall x, X <= x < X + k -> P x) ->
  (n = 0 -> ~ P a) -> (forall x, a <= x < a + n -> ~ P x) -> a + n <= X \/ X + k <= a.
Proof.
  intros a n X k P Hn Hk HP H0 H.
  destruct (Z_le_gt_dec (a + n) X) as [E|E]; [left; exact E|].
  destruct (Z_le_gt_dec (X + k) a) as [E'|E']; [right; exact E'|].
  exfalso. destruct (Z.eq_dec n 0) as [Z0|Z0].
  - apply (H0 Z0). apply HP. lia.
  - apply (H (Z.max a X)); [lia|]. apply HP. lia.
Qed.
