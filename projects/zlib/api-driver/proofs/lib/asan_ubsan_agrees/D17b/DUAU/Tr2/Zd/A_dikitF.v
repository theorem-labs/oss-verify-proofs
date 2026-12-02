(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*              (ASan deflate): the arithmetic and cell lemmas the walks of DUA/Zd/A_diStmt's deflateInit2_ pieces use:
   U's DU/Zd/ZdInitRawU lemmas restated without the U image (the walker's forms of sllw / negw / addw and of the
   hash_shift division, the struct's pieces), and the 22-slot split of deflateInit2_'s carved frame. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require InitMem.   (* rw_cells_recast *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_diStmt.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Lemma swrap_id32 : forall z, -2^31 <= z < 2^31 -> bv_swrap 32 z = z.
Proof.
  intros z Hz. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

(** [negw] of a small int, as the walker writes it *)
Lemma negw_small : forall x, -2^31 < x < 2^31 -> bv_swrap 32 (0 - x mod 18446744073709551616) = - x.
Proof.
  intros x Hx. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Lemma sllw_1 : forall w, 9 <= w <= 15 -> bv_swrap 32 (1 ≪ (w mod 32)) = Z.shiftl 1 w.
Proof.
  intros w Hw. assert (C : w = 9 \/ w = 10 \/ w = 11 \/ w = 12 \/ w = 13 \/ w = 14 \/ w = 15) by lia.
  destruct C as [->|[->|[->|[->|[->|[->| ->]]]]]]; reflexivity.
Qed.

Lemma sllw_128 : forall ml, 1 <= ml <= 9 -> bv_swrap 32 (128 ≪ (ml mod 32)) = Z.shiftl 1 (ml + 7).
Proof.
  intros ml H. assert (C : ml = 1 \/ ml = 2 \/ ml = 3 \/ ml = 4 \/ ml = 5 \/ ml = 6 \/ ml = 7 \/ ml = 8 \/ ml = 9) by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]; reflexivity.
Qed.

Lemma sllw_64 : forall ml, 1 <= ml <= 9 -> bv_swrap 32 (64 ≪ (ml mod 32)) = Z.shiftl 1 (ml + 6).
Proof.
  intros ml H. assert (C : ml = 1 \/ ml = 2 \/ ml = 3 \/ ml = 4 \/ ml = 5 \/ ml = 6 \/ ml = 7 \/ ml = 8 \/ ml = 9) by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]; reflexivity.
Qed.

Lemma hshift_val : forall ml, 1 <= ml <= 9 -> ((Z.land (ml + 9) 255 * 171) mod 18446744073709551616) ≫ 9 = (ml + 9) / 3.
Proof.
  intros ml H. assert (C : ml = 1 \/ ml = 2 \/ ml = 3 \/ ml = 4 \/ ml = 5 \/ ml = 6 \/ ml = 7 \/ ml = 8 \/ ml = 9) by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]; reflexivity.
Qed.

Lemma shl1_range : forall w, 0 <= w <= 30 -> -2^31 <= Z.shiftl 1 w < 2^31.
Proof.
  intros w H. rewrite Z.shiftl_1_l. split; [pose proof (Z.pow_nonneg 2 w ltac:(lia)); lia|].
  apply Z.pow_lt_mono_r; lia.
Qed.

(** a small nonnegative literal's signed value (pc-inflate's A_iinitF: the shadow slow path's signed compare) *)
Lemma signed_small64 : forall x, 0 <= x < 2 ^ 63 -> bv_signed (Z_to_bv 64 x) = x.
Proof.
  intros x H. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64)%Z with (2^64)%Z. change (2 ^ 64 `div` 2)%Z with (2^63)%Z.
  ZBridge.mlia.
Qed.

(** `andi a2,a3,-8` on a windowBits in 8 .. 15 *)
Lemma land_m8 : forall w, 8 <= w <= 15 -> Z.land w 18446744073709551608 = 8.
Proof.
  intros w H. assert (C : w = 8 \/ w = 9 \/ w = 10 \/ w = 11 \/ w = 12 \/ w = 13 \/ w = 14 \/ w = 15) by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; reflexivity.
Qed.

Lemma symend_val : forall x, Z.shiftl x 1 + x + -3 = (x - 1) * 3.
Proof. intros x. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2. lia. Qed.

Lemma lbs_range : forall ml, 1 <= ml <= 9 -> 128 <= Z.shiftl 1 (ml + 6) <= 2^15.
Proof.
  intros ml H. assert (C : ml = 1 \/ ml = 2 \/ ml = 3 \/ ml = 4 \/ ml = 5 \/ ml = 6 \/ ml = 7 \/ ml = 8 \/ ml = 9) by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]; cbv; split; discriminate.
Qed.

(** what Deflate.di_bad = false says about the arguments (U's di_ok_facts) *)
Lemma adi_ok_facts : forall level wb ml st0, Deflate.di_bad level 8 wb ml st0 = false ->
  1 <= ml <= 9 /\ 0 <= st0 <= 4 /\ 0 <= Deflate.di_level level <= 9 /\ 8 <= Deflate.di_wb wb <= 15 /\ -15 <= wb
  /\ (Deflate.di_wb wb = 8 -> Deflate.di_wrap wb = 1).
Proof.
  intros level wb ml st0 H. unfold Deflate.di_bad, Deflate.di_chk, ZIface.MAX_MEM_LEVEL, ZIface.Z_FIXED,
    ZIface.Z_DEFLATED in H.
  unfold Deflate.di_level, Deflate.di_wb, Deflate.di_wrap, ZIface.Z_DEFAULT_COMPRESSION in *.
  repeat (match goal with
          | H : context [?a <? ?b] |- _ => destruct (Z.ltb_spec a b)
          | H : context [?a =? ?b] |- _ => destruct (Z.eqb_spec a b)
          | |- context [?a <? ?b] => destruct (Z.ltb_spec a b)
          | |- context [?a =? ?b] => destruct (Z.eqb_spec a b)
          end; cbn [orb andb negb] in *; try discriminate); lia.
Qed.

Lemma sl_len : forall b o n, (o + n <= length b)%nat -> length (sl b o n) = n.
Proof. intros b o n H. unfold sl. rewrite length_firstn, length_skipn. lia. Qed.

Lemma firstn_add' : forall {A} n m (l : list A), firstn (n + m) l = firstn n l ++ firstn m (skipn n l).
Proof.
  induction n as [|n IH]; intros m l; [reflexivity|].
  destruct l as [|x l]; [destruct m; reflexivity|]. cbn. f_equal. apply IH.
Qed.

Lemma sl_cat : forall b o n o' k, o' = (o + n)%nat -> sl b o n ++ sl b o' k = sl b o (n + k).
Proof.
  intros b o n o' k ->. unfold sl. rewrite firstn_add'. f_equal. rewrite skipn_skipn.
  replace (n + o)%nat with (o + n)%nat by lia. reflexivity.
Qed.

(** the grant as the struct's pieces *)
Lemma adi_pieces_split : forall (m : mem) S body, length body = 5968%nat ->
  rw_cells psegs m S [CB 5968 body] -> rw_cells psegs m S (adi_pieces body).
Proof.
  intros m S body L H. eapply InitMem.rw_cells_recast; [exact H| | |].
  - unfold adi_pieces. cbn [cells_wf cell_wf].
    repeat (split; [apply sl_len; rewrite L; apply Nat.leb_le; reflexivity|]). exact I.
  - unfold adi_pieces. cbn [cells_bytes cbytes]. rewrite !app_nil_r.
    repeat (rewrite sl_cat by reflexivity).
    unfold sl. cbn [skipn]. apply firstn_all2. rewrite L. apply Nat.leb_le. reflexivity.
  - reflexivity.
Qed.

(** zlib 1.4 (                 ): deflateInit2_ clears the grant after its first 8 bytes with
    __asan_memset(S + 8, 0, 5960) (read in the 1.4 link at + 0x1d8 .. + 0x1ec). The lemmas below cut the grant for
    that call and put it back as the struct's pieces over A_diStmt.adi_zbody. *)
Lemma adi_zbody_len : forall b, length b = 5968%nat -> length (adi_zbody b) = 5968%nat.
Proof.
  intros b L. unfold adi_zbody. rewrite length_app, length_firstn, repeat_length, L. reflexivity.
Qed.

(** the grant before the memset: strm's 8 bytes and the 5960 bytes the memset clears *)
Lemma adi_grant_split : forall (m : mem) S body, length body = 5968%nat ->
  rw_cells psegs m S [CB 5968 body] ->
  rw_cells psegs m S [CB 8 (firstn 8 body)] /\ rw_cells psegs m (S + 8) [CB 5960 (skipn 8 body)].
Proof.
  intros m S body L H.
  assert (H2 : rw_cells psegs m S ([CB 8 (firstn 8 body)] ++ [CB 5960 (skipn 8 body)])).
  { eapply InitMem.rw_cells_recast; [exact H| | |].
    - cbn [app cells_wf cell_wf]. rewrite length_firstn, length_skipn, L.
      split; [reflexivity|]. split; [reflexivity| exact I].
    - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. apply firstn_skipn.
    - reflexivity. }
  apply Startup_kit.rw_cells_app in H2. exact H2.
Qed.

(** the struct's pieces with gzhead's (offset 56) read as the NULL pointer that its eight zero bytes are *)
Definition adi_pieces0 (b : list byte) : list cell :=
  [CB 8 (sl b 0 8); CB 4 (sl b 8 4); CB 4 (sl b 12 4); CB 8 (sl b 16 8); CB 8 (sl b 24 8); CB 16 (sl b 32 16);
   CB 4 (sl b 48 4); CB 4 (sl b 52 4); C8 (Z_to_bv 64 0); CB 8 (sl b 64 8); CB 1 (sl b 72 1); CB 7 (sl b 73 7);
   CB 4 (sl b 80 4); CB 4 (sl b 84 4); CB 4 (sl b 88 4); CB 4 (sl b 92 4); CB 8 (sl b 96 8); CB 8 (sl b 104 8);
   CB 8 (sl b 112 8); CB 8 (sl b 120 8); CB 4 (sl b 128 4); CB 4 (sl b 132 4); CB 4 (sl b 136 4); CB 4 (sl b 140 4);
   CB 4 (sl b 144 4); CB 48 (sl b 148 48); CB 4 (sl b 196 4); CB 4 (sl b 200 4);
   CB 2804 (sl b 204 2804); CB 2880 (sl b 3008 2880); CB 8 (sl b 5888 8); CB 4 (sl b 5896 4); CB 4 (sl b 5900 4);
   CB 4 (sl b 5904 4); CB 44 (sl b 5908 44); CB 8 (sl b 5952 8); CB 8 (sl b 5960 8)].

Lemma adi_zbody_gz : forall b, length b = 5968%nat -> cbytes (C8 (Z_to_bv 64 0)) = sl (adi_zbody b) 56 8.
Proof.
  intros b L. unfold sl, adi_zbody. rewrite skipn_app.
  rewrite (@skipn_all2 _ 56 (firstn 8 b)) by (rewrite length_firstn, L; apply Nat.leb_le; reflexivity).
  cbn [app]. rewrite length_firstn, L. vm_compute. reflexivity.
Qed.

(** the grant after the memset as the struct's pieces *)
Lemma adi_zpieces : forall (m : mem) S body, length body = 5968%nat ->
  rw_cells psegs m S [CB 8 (firstn 8 body)] -> rw_cells psegs m (S + 8) [CB 5960 (repeat (Z_to_bv 8 0) 5960)] ->
  rw_cells psegs m S (adi_pieces0 (adi_zbody body)).
Proof.
  intros m S body L H0 H1.
  pose proof (adi_zbody_len body L) as LZ.
  assert (J : rw_cells psegs m S ([CB 8 (firstn 8 body)] ++ [CB 5960 (repeat (Z_to_bv 8 0) 5960)])).
  { apply Startup_kit.rw_cells_app. split; [exact H0| exact H1]. }
  eapply InitMem.rw_cells_recast; [exact J| | |].
  - unfold adi_pieces0. cbn [cells_wf cell_wf].
    repeat (split; [first [exact I | apply sl_len; rewrite LZ; apply Nat.leb_le; reflexivity]|]). exact I.
  - unfold adi_pieces0. cbn [cells_bytes app]. rewrite (adi_zbody_gz body L). cbn [cbytes]. rewrite !app_nil_r.
    repeat (rewrite sl_cat by reflexivity).
    unfold sl. cbn [skipn].
    rewrite (@firstn_all2 _ _ (adi_zbody body)) by (rewrite LZ; apply Nat.leb_le; reflexivity). reflexivity.
  - reflexivity.
Qed.

(** deflateInit2_'s carved frame as its 22 eight-byte slots *)
Definition adi_slots (j : list byte) : list cell :=
  [CB 8 (sl j 0 8); CB 8 (sl j 8 8); CB 8 (sl j 16 8); CB 8 (sl j 24 8); CB 8 (sl j 32 8); CB 8 (sl j 40 8);
   CB 8 (sl j 48 8); CB 8 (sl j 56 8); CB 8 (sl j 64 8); CB 8 (sl j 72 8); CB 8 (sl j 80 8); CB 8 (sl j 88 8);
   CB 8 (sl j 96 8); CB 8 (sl j 104 8); CB 8 (sl j 112 8); CB 8 (sl j 120 8); CB 8 (sl j 128 8); CB 8 (sl j 136 8);
   CB 8 (sl j 144 8); CB 8 (sl j 152 8); CB 8 (sl j 160 8); CB 8 (sl j 168 8)].

Lemma adi_frame_split : forall (m : mem) A j,
  rw_cells psegs m A [CB 176 j] -> rw_cells psegs m A (adi_slots j).
Proof.
  intros m A j H.
  assert (L : length j = 176%nat) by (destruct H as [[WF _] _]; cbn [cells_wf cell_wf] in WF; tauto).
  eapply InitMem.rw_cells_recast; [exact H| | |].
  - unfold adi_slots. cbn [cells_wf cell_wf].
    repeat (split; [apply sl_len; rewrite L; apply Nat.leb_le; reflexivity|]). exact I.
  - unfold adi_slots. cbn [cells_bytes cbytes]. rewrite !app_nil_r.
    repeat (rewrite sl_cat by reflexivity).
    unfold sl. cbn [skipn]. apply firstn_all2. rewrite L. apply Nat.leb_le. reflexivity.
  - reflexivity.
Qed.
