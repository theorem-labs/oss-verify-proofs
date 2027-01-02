(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*        (zlib 1.4,           ; NEW): deflateCopy's copy state at 1.4 and its four buffers as E1 cells, for layer D
   (A_dcRepA). No walk, no statement of another text.
   - [dcpy14A]: the state Api14.deflateCopy14_m returns on success, its let-chain word for word, with the five block
     ids and the three grants' oracles as arguments (head is copied whole, so its oracle does not appear);
   - its buffers' lengths ([dcpy14_wlenA] ..) and the count of prev entries ([prev_n_rangeA], and [adc_pn_eqA]: the
     walk's A_dcStmt.adc_pn is the model's Api14.dcopy14_prev_n when 0 <= insert <= strstart < 2^31);
   - [fresh8A] / [fresh16A]: a byte / a 16-bit entry the allocator left, as the cell of the grant's own bytes
     (ZiInitCellA.bor of the bytes the block held when it was granted);
   - [blit8_cellsA] (window), [blit16_cellsA] (prev), [blit8x2_cellsA] (pending_buf: the pending run, then the symbol
     run): the cells of the model's arr_blit over the fresh block, from the source's cells, the source run's bytes
     and the copy's bytes after the walk (A_dcCells.bblit);
   - [blit_rangeA] / [blk_bytes_rangeA]: the copy's window and pending_buf hold bytes. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiInitCellA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd Require Import A_dcCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dcKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dcBlitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcStmt.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation bor := ZiInitCellA.bor.

(* ===================================================================== *)
(** ** the copy state of Api14.deflateCopy14_m *)

Definition dcpy14A (ds : deflate_state) (b0 bw bp bh bb : N) (gw gp gb : Z -> Z) : deflate_state :=
  let d := set_self_blk ds b0 in
  let d := set_window_blk
             (set_window d (arr_blit (blk_bytes gw (2 * ds_w_size ds)) 0 (ds_window ds) 0 (ds_high_water ds)))
             (Some bw) in
  let d := set_prev_blk
             (set_prev d (arr_blit (blk_ush gp (ds_w_size ds)) 0 (ds_prev ds) 0 (Api14.dcopy14_prev_n ds)))
             (Some bp) in
  let d := set_head_blk d (Some bh) in
  let pb := arr_blit (blk_bytes gb (ds_lit_bufsize ds * 4)) (ds_pending_out ds) (ds_pending_buf ds)
              (ds_pending_out ds) (ds_pending ds) in
  let pb := arr_blit pb (ds_lit_bufsize ds) (ds_pending_buf ds) (ds_lit_bufsize ds) (ds_sym_next ds) in
  set_pending_buf_blk (set_pending_buf d pb) (Some bb).

Lemma dcpy14_windowA : forall ds b0 bw bp bh bb gw gp gb,
  ds_window (dcpy14A ds b0 bw bp bh bb gw gp gb)
  = arr_blit (blk_bytes gw (2 * ds_w_size ds)) 0 (ds_window ds) 0 (ds_high_water ds).
Proof. reflexivity. Qed.

Lemma dcpy14_prevA : forall ds b0 bw bp bh bb gw gp gb,
  ds_prev (dcpy14A ds b0 bw bp bh bb gw gp gb)
  = arr_blit (blk_ush gp (ds_w_size ds)) 0 (ds_prev ds) 0 (Api14.dcopy14_prev_n ds).
Proof. reflexivity. Qed.

Lemma dcpy14_headA : forall ds b0 bw bp bh bb gw gp gb, ds_head (dcpy14A ds b0 bw bp bh bb gw gp gb) = ds_head ds.
Proof. reflexivity. Qed.

Lemma dcpy14_pendA : forall ds b0 bw bp bh bb gw gp gb,
  ds_pending_buf (dcpy14A ds b0 bw bp bh bb gw gp gb)
  = arr_blit (arr_blit (blk_bytes gb (ds_lit_bufsize ds * 4)) (ds_pending_out ds) (ds_pending_buf ds)
                (ds_pending_out ds) (ds_pending ds))
             (ds_lit_bufsize ds) (ds_pending_buf ds) (ds_lit_bufsize ds) (ds_sym_next ds).
Proof. reflexivity. Qed.

Lemma dcpy14_wlenA : forall ds b0 bw bp bh bb gw gp gb,
  arr_len (ds_window (dcpy14A ds b0 bw bp bh bb gw gp gb)) = 2 * ds_w_size ds.
Proof. intros. rewrite dcpy14_windowA, arr_len_blit. unfold blk_bytes. apply arr_len_init. Qed.

Lemma dcpy14_plenA : forall ds b0 bw bp bh bb gw gp gb,
  arr_len (ds_prev (dcpy14A ds b0 bw bp bh bb gw gp gb)) = ds_w_size ds.
Proof. intros. rewrite dcpy14_prevA, arr_len_blit. unfold blk_ush. apply arr_len_init. Qed.

Lemma dcpy14_blenA : forall ds b0 bw bp bh bb gw gp gb,
  arr_len (ds_pending_buf (dcpy14A ds b0 bw bp bh bb gw gp gb)) = 4 * ds_lit_bufsize ds.
Proof.
  intros. rewrite dcpy14_pendA, !arr_len_blit. unfold blk_bytes. rewrite arr_len_init. apply Z.mul_comm.
Qed.

(** the number of prev entries the copy takes *)
Lemma prev_n_rangeA : forall ds, 0 <= ds_w_size ds -> 0 <= Api14.dcopy14_prev_n ds <= ds_w_size ds.
Proof.
  intros ds W. unfold Api14.dcopy14_prev_n. cbv zeta.
  assert (D0 : 0 <= wrap32 (ds_strstart ds - ds_insert ds)) by (unfold wrap32; apply Z.land_nonneg; right; lia).
  destruct (negb (wrap32 (ds_slid ds) =? 0) || (ds_w_size ds <? wrap32 (ds_strstart ds - ds_insert ds))) eqn:E; [lia|].
  apply orb_false_iff in E. destruct E as [_ E]. apply Z.ltb_ge in E. lia.
Qed.

(** the walk's count (A_dcStmt.adc_pn, over the struct's words) is the model's *)
Lemma adc_pn_eqA : forall ds p S b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15,
  0 <= ds_insert ds <= ds_strstart ds -> ds_strstart ds < 2^31 ->
  A_dcStmt.adc_pn (dc_src ds p S (ds_slid ds) b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15)
  = Api14.dcopy14_prev_n ds.
Proof.
  intros ds p S b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 I SS.
  unfold A_dcStmt.adc_pn, Api14.dcopy14_prev_n. cbn [c_sld c_ss c_ins c_ws dc_src].
  replace (wrap32 (ds_strstart ds - ds_insert ds)) with (ds_strstart ds - ds_insert ds)
    by (unfold wrap32; change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small;
        lia).
  replace (wrap32 (ds_slid ds)) with (ds_slid ds mod 2 ^ 32)
    by (unfold wrap32; change 4294967295 with (Z.ones 32); symmetry; apply Z.land_ones; lia).
  destruct (ds_slid ds mod 2 ^ 32 =? 0); cbn [negb orb andb]; [|reflexivity].
  replace (0 <=? ds_strstart ds - ds_insert ds) with true by (symmetry; apply Z.leb_le; lia). cbn [andb].
  destruct (Z.leb_spec (ds_strstart ds - ds_insert ds) (ds_w_size ds));
    destruct (Z.ltb_spec (ds_w_size ds) (ds_strstart ds - ds_insert ds)); first [reflexivity | lia].
Qed.

(* ===================================================================== *)
(** ** list facts *)

Lemma cb_lenA : forall (m : mem) A (k : nat) bs, rw_cells psegs m A [CB k bs] -> length bs = k.
Proof.
  intros m A k bs H. pose proof (rw_cells_wfA _ _ _ H) as W. destruct W as [Wc _]. exact Wc.
Qed.

(** a run as long as the buffer, written at 0, is the buffer *)
Lemma bblit_wholeA : forall (X src : list byte), length src = length X -> bblit X 0 src = src.
Proof.
  intros X src L. unfold bblit. change (Z.to_nat 0) with 0%nat. cbn [firstn Nat.add app].
  rewrite L, skipn_all. apply app_nil_r.
Qed.

Lemma nth_of_errA : forall (a b : list byte) n d, nth_error a n = nth_error b n -> nth n a d = nth n b d.
Proof. intros a b n d E. rewrite <- !nth_default_eq. unfold nth_default. rewrite E. reflexivity. Qed.

Lemma bor_eqA : forall (a b : list byte) i, length a = length b ->
  nth_error a (Z.to_nat i) = nth_error b (Z.to_nat i) -> bor a i = bor b i.
Proof. intros a b i L E. unfold ZiInitCellA.bor. rewrite L, (nth_of_errA a b _ _ E). reflexivity. Qed.

(* ===================================================================== *)
(** ** a byte / a 16-bit entry of the grant's own bytes *)

Lemma whole_slA : forall (m : mem) A (k : nat) X, rw_cells psegs m A [CB k X] -> length X = k ->
  rw_cells psegs m A [CB k (ZiInitCellA.sl X 0 k)].
Proof.
  intros m A k X H L. unfold ZiInitCellA.sl. change (skipn 0 X) with X.
  rewrite firstn_all2 by (rewrite L; apply le_n). exact H.
Qed.

(** memory holds X at A; X's byte at i is j's (j: the bytes the block held when granted) *)
Lemma fresh8A : forall (m : mem) A (k : nat) X j i, rw_cells psegs m A [CB k X] -> 0 <= i < Z.of_nat k ->
  length j = k -> nth_error X (Z.to_nat i) = nth_error j (Z.to_nat i) -> 0 <= A -> A + Z.of_nat k <= 2^64 ->
  MemRel.cell psegs m (A + i) 1 (init_u8 (bor j) 0 i).
Proof.
  intros m A k X j i H Hi LJ E A0 AH.
  pose proof (cb_lenA m A k X H) as LX.
  pose proof (ZiInitCellA.piece_u8 m A [CB k (ZiInitCellA.sl X 0 k)] 0%nat k X (Z.to_nat i) (whole_slA m A k X H LX)
                eq_refl ltac:(lia) ltac:(lia) ltac:(lia) A0 ltac:(lia)) as C.
  rewrite Z2Nat.id in C by lia.
  replace (init_u8 (bor j) 0 i) with (init_u8 (bor X) i 0); [exact C|].
  unfold init_u8. rewrite Z.add_0_r, Z.add_0_l. f_equal. apply bor_eqA; [lia | exact E].
Qed.

Lemma fresh16A : forall (m : mem) A (k : nat) X j i, rw_cells psegs m A [CB k X] -> 0 <= i ->
  2 * i + 2 <= Z.of_nat k -> length j = k ->
  nth_error X (Z.to_nat (2 * i)) = nth_error j (Z.to_nat (2 * i)) ->
  nth_error X (Z.to_nat (2 * i + 1)) = nth_error j (Z.to_nat (2 * i + 1)) -> 0 <= A -> A + Z.of_nat k <= 2^64 ->
  MemRel.cell psegs m (A + 2 * i) 2 (init_u16 (bor j) 0 i).
Proof.
  intros m A k X j i H I0 Hi LJ E1 E2 A0 AH.
  pose proof (cb_lenA m A k X H) as LX.
  pose proof (ZiInitCellA.piece_u16 m A [CB k (ZiInitCellA.sl X 0 k)] 0%nat k X (Z.to_nat (2 * i))
                (whole_slA m A k X H LX) eq_refl ltac:(lia) ltac:(lia) ltac:(lia) A0 ltac:(lia)) as C.
  rewrite Z2Nat.id in C by lia.
  replace (init_u16 (bor j) 0 i) with (init_u16 (bor X) (2 * i) 0); [exact C|].
  unfold init_u16. rewrite Z.mul_0_r, !Z.add_0_r, !Z.add_0_l.
  assert (LXJ : length X = length j) by lia.
  rewrite (bor_eqA X j (2 * i) LXJ E1), (bor_eqA X j (2 * i + 1) LXJ E2). reflexivity.
Qed.

(* ===================================================================== *)
(** ** the cells of the model's arr_blit over the fresh block *)

(** one run of bytes (the window: o = 0, r = high_water) *)
Lemma blit8_cellsA : forall (m : mem) A As (k : nat) n (a : arr) o r j src,
  MemRel.cells psegs m As 1 1 n (arr_get a) ->
  rw_cells psegs m (As + o) [CB (Z.to_nat r) src] ->
  rw_cells psegs m A [CB k (bblit j o src)] ->
  length j = k -> Z.of_nat k = n -> 0 <= o -> 0 <= r -> o + r <= n ->
  0 <= A -> A + n <= 2^64 -> 0 <= As -> As + n <= 2^64 ->
  MemRel.cells psegs m A 1 1 n (arr_get (arr_blit (blk_bytes (bor j) n) o a o r)).
Proof.
  intros m A As k n a o r j src CS RS RD LJ KN O0 R0 ORN A0 AH As0 AsH i Hi.
  pose proof (cb_lenA _ _ _ _ RS) as LS.
  assert (RDA : mrd psegs m (wa (A + i)) = nth_error (bblit j o src) (Z.to_nat i))
    by (apply (mrd_cbA m A k _ i RD); lia).
  pose proof (CS i Hi) as C. rewrite Z.mul_1_l in C.
  rewrite Z.mul_1_l. rewrite arr_get_blit.
  destruct ((o <=? i) && (i <? o + Z.max 0 r)) eqn:E.
  - apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2.
    replace (arr_inb (blk_bytes (bor j) n) i) with true
      by (symmetry; unfold arr_inb, blk_bytes; rewrite arr_len_init; apply andb_true_iff; split;
          [apply Z.leb_le | apply Z.ltb_lt]; lia).
    cbn [andb]. replace (o + (i - o)) with i by lia.
    eapply (cell_shiftA m m (As + i) (A + i) 1 _ C); [| lia | lia | lia | lia].
    intros jj Hjj. assert (jj = 0) by lia. subst jj. rewrite !Z.add_0_r. rewrite RDA.
    rewrite bblit_nth_in by lia.
    replace (As + i) with (As + o + (i - o)) by lia.
    rewrite (mrd_cbA m (As + o) (Z.to_nat r) src (i - o) RS) by lia.
    f_equal. lia.
  - cbn [andb].
    assert (OUT : i < o \/ o + r <= i).
    { apply andb_false_iff in E. destruct E as [E|E]; [apply Z.leb_gt in E | apply Z.ltb_ge in E]; lia. }
    unfold blk_bytes. rewrite arr_get_init. cbv beta.
    eapply (fresh8A m A k _ j i RD); [lia | exact LJ | apply bblit_nth_out; lia | exact A0 | lia].
Qed.

(** one run of 16-bit entries from 0 (prev: r = the model's dcopy14_prev_n) *)
Lemma blit16_cellsA : forall (m : mem) A As (k : nat) n (a : arr) r j src,
  MemRel.cells psegs m As 2 2 n (arr_get a) ->
  rw_cells psegs m As [CB (Z.to_nat (2 * r)) src] ->
  rw_cells psegs m A [CB k (bblit j 0 src)] ->
  length j = k -> Z.of_nat k = 2 * n -> 0 <= r -> r <= n ->
  0 <= A -> A + 2 * n <= 2^64 -> 0 <= As -> As + 2 * n <= 2^64 ->
  MemRel.cells psegs m A 2 2 n (arr_get (arr_blit (blk_ush (bor j) n) 0 a 0 r)).
Proof.
  intros m A As k n a r j src CS RS RD LJ KN R0 RN A0 AH As0 AsH i Hi.
  pose proof (cb_lenA _ _ _ _ RS) as LS.
  assert (RDA : forall x, 0 <= x < 2 * n -> mrd psegs m (wa (A + x)) = nth_error (bblit j 0 src) (Z.to_nat x))
    by (intros x Hx; apply (mrd_cbA m A k _ x RD); lia).
  pose proof (CS i Hi) as C.
  rewrite arr_get_blit.
  destruct ((0 <=? i) && (i <? 0 + Z.max 0 r)) eqn:E.
  - apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2.
    replace (arr_inb (blk_ush (bor j) n) i) with true
      by (symmetry; unfold arr_inb, blk_ush; rewrite arr_len_init; apply andb_true_iff; split;
          [apply Z.leb_le | apply Z.ltb_lt]; lia).
    cbn [andb]. replace (0 + (i - 0)) with i by lia.
    eapply (cell_shiftA m m (As + 2 * i) (A + 2 * i) 2 _ C); [| lia | lia | lia | lia].
    intros jj Hjj. rewrite <- !Z.add_assoc. rewrite RDA by lia.
    rewrite bblit_nth_in by lia.
    rewrite (mrd_cbA m As (Z.to_nat (2 * r)) src (2 * i + jj) RS) by lia.
    f_equal. lia.
  - cbn [andb].
    assert (OUT : r <= i).
    { apply andb_false_iff in E. destruct E as [E|E]; [apply Z.leb_gt in E | apply Z.ltb_ge in E]; lia. }
    unfold blk_ush. rewrite arr_get_init. cbv beta.
    eapply (fresh16A m A k _ j i RD);
      [lia | lia | exact LJ | apply bblit_nth_out; lia | apply bblit_nth_out; lia | exact A0 | lia].
Qed.

(** two runs of bytes, the second written over the first (pending_buf: the pending run at pending_out, then the
    symbols at lit_bufsize) *)
Lemma blit8x2_cellsA : forall (m : mem) A As (k : nat) n (a : arr) o1 r1 o2 r2 j s1 s2,
  MemRel.cells psegs m As 1 1 n (arr_get a) ->
  rw_cells psegs m (As + o1) [CB (Z.to_nat r1) s1] -> rw_cells psegs m (As + o2) [CB (Z.to_nat r2) s2] ->
  rw_cells psegs m A [CB k (bblit (bblit j o1 s1) o2 s2)] ->
  length j = k -> Z.of_nat k = n -> 0 <= o1 -> 0 <= r1 -> o1 + r1 <= n -> 0 <= o2 -> 0 <= r2 -> o2 + r2 <= n ->
  0 <= A -> A + n <= 2^64 -> 0 <= As -> As + n <= 2^64 ->
  MemRel.cells psegs m A 1 1 n (arr_get (arr_blit (arr_blit (blk_bytes (bor j) n) o1 a o1 r1) o2 a o2 r2)).
Proof.
  intros m A As k n a o1 r1 o2 r2 j s1 s2 CS R1 R2 RD LJ KN O1 P1 Q1 O2 P2 Q2 A0 AH As0 AsH i Hi.
  pose proof (cb_lenA _ _ _ _ R1) as L1. pose proof (cb_lenA _ _ _ _ R2) as L2.
  assert (LX1 : length (bblit j o1 s1) = k) by (rewrite bblit_len by lia; exact LJ).
  assert (RDA : mrd psegs m (wa (A + i)) = nth_error (bblit (bblit j o1 s1) o2 s2) (Z.to_nat i))
    by (apply (mrd_cbA m A k _ i RD); lia).
  pose proof (CS i Hi) as C. rewrite Z.mul_1_l in C.
  rewrite Z.mul_1_l. rewrite arr_get_blit.
  destruct ((o2 <=? i) && (i <? o2 + Z.max 0 r2)) eqn:E2.
  - apply andb_true_iff in E2. destruct E2 as [Ea Eb]. apply Z.leb_le in Ea. apply Z.ltb_lt in Eb.
    replace (arr_inb (arr_blit (blk_bytes (bor j) n) o1 a o1 r1) i) with true
      by (symmetry; unfold arr_inb, blk_bytes; rewrite arr_len_blit, arr_len_init; apply andb_true_iff; split;
          [apply Z.leb_le | apply Z.ltb_lt]; lia).
    cbn [andb]. replace (o2 + (i - o2)) with i by lia.
    eapply (cell_shiftA m m (As + i) (A + i) 1 _ C); [| lia | lia | lia | lia].
    intros jj Hjj. assert (jj = 0) by lia. subst jj. rewrite !Z.add_0_r. rewrite RDA.
    rewrite bblit_nth_in by lia.
    replace (As + i) with (As + o2 + (i - o2)) by lia.
    rewrite (mrd_cbA m (As + o2) (Z.to_nat r2) s2 (i - o2) R2) by lia.
    f_equal. lia.
  - cbn [andb].
    assert (OUT2 : i < o2 \/ o2 + r2 <= i).
    { apply andb_false_iff in E2. destruct E2 as [E|E]; [apply Z.leb_gt in E | apply Z.ltb_ge in E]; lia. }
    assert (RDB : mrd psegs m (wa (A + i)) = nth_error (bblit j o1 s1) (Z.to_nat i))
      by (rewrite RDA; apply bblit_nth_out; lia).
    rewrite arr_get_blit.
    destruct ((o1 <=? i) && (i <? o1 + Z.max 0 r1)) eqn:E1.
    + apply andb_true_iff in E1. destruct E1 as [Ea Eb]. apply Z.leb_le in Ea. apply Z.ltb_lt in Eb.
      replace (arr_inb (blk_bytes (bor j) n) i) with true
        by (symmetry; unfold arr_inb, blk_bytes; rewrite arr_len_init; apply andb_true_iff; split;
            [apply Z.leb_le | apply Z.ltb_lt]; lia).
      cbn [andb]. replace (o1 + (i - o1)) with i by lia.
      eapply (cell_shiftA m m (As + i) (A + i) 1 _ C); [| lia | lia | lia | lia].
      intros jj Hjj. assert (jj = 0) by lia. subst jj. rewrite !Z.add_0_r. rewrite RDB.
      rewrite bblit_nth_in by lia.
      replace (As + i) with (As + o1 + (i - o1)) by lia.
      rewrite (mrd_cbA m (As + o1) (Z.to_nat r1) s1 (i - o1) R1) by lia.
      f_equal. lia.
    + cbn [andb].
      assert (OUT1 : i < o1 \/ o1 + r1 <= i).
      { apply andb_false_iff in E1. destruct E1 as [E|E]; [apply Z.leb_gt in E | apply Z.ltb_ge in E]; lia. }
      unfold blk_bytes. rewrite arr_get_init. cbv beta.
      eapply (fresh8A m A k _ j i RD); [lia | exact LJ | | exact A0 | lia].
      rewrite bblit_nth_out by lia. apply bblit_nth_out; lia.
Qed.

(* ===================================================================== *)
(** ** the copy's window and pending_buf hold bytes *)

Lemma blit_rangeA : forall (Pr : Z -> Prop) (dst src : arr) o r,
  (forall i, 0 <= i < arr_len dst -> Pr (arr_get dst i)) -> (forall i, 0 <= i < arr_len src -> Pr (arr_get src i)) ->
  arr_len src = arr_len dst ->
  forall i, 0 <= i < arr_len (arr_blit dst o src o r) -> Pr (arr_get (arr_blit dst o src o r) i).
Proof.
  intros Pr dst src o r HD HS L i Hi. rewrite arr_len_blit in Hi. rewrite arr_get_blit.
  destruct ((o <=? i) && (i <? o + Z.max 0 r) && arr_inb dst i).
  - apply HS. lia.
  - apply HD. exact Hi.
Qed.

Lemma blk_bytes_rangeA : forall g n i, 0 <= arr_get (blk_bytes g n) i < 256.
Proof.
  intros g n i. unfold blk_bytes. rewrite arr_get_init. unfold init_u8, wrap8.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2 ^ 8) with 256. apply Z.mod_pos_bound. lia.
Qed.
