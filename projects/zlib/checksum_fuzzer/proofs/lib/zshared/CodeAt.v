(* CodeAt.v (shared walk): the one code hypothesis of a shared walk, and its boolean check.
   [code_at segs a bs]: every 4-byte instruction fetch window at an even offset of [bs] reads [bs]'s bytes from an
   immutable executable segment of [segs], at base address [a].  A link proves it for one image by computing
   [code_atb], a boolean comparison of bytes (no machine state is involved). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require Import OffsetPair.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Definition b0 : byte := Z_to_bv 8 0.

Definition word4 (bs : list byte) (k : nat) : bv 32 :=
  le4 (nth (k + 3) bs b0) (nth (k + 2) bs b0) (nth (k + 1) bs b0) (nth k bs b0).

Definition code_at (segs : list Segment) (a : Z) (bs : list byte) : Prop :=
  0 <= a /\ a + Z.of_nat (length bs) < 2^64 /\ a mod 2 = 0 /\
  forall k : nat, Z.even (Z.of_nat k) = true -> (k + 4 <= length bs)%nat ->
    code_read segs (Z_to_bv 64 (a + Z.of_nat k)) 4 = Some (firstn 4 (skipn k bs)).

Fixpoint bytes_eqb (l1 l2 : list byte) : bool :=
  match l1, l2 with
  | [], [] => true
  | x :: r1, y :: r2 => Z.eqb (bv_unsigned x) (bv_unsigned y) && bytes_eqb r1 r2
  | _, _ => false
  end.

Lemma bytes_eqb_eq : forall l1 l2, bytes_eqb l1 l2 = true -> l1 = l2.
Proof.
  induction l1 as [|x r1 IH]; intros [|y r2] H; cbn in H; try discriminate; [reflexivity|].
  apply andb_true_iff in H as [H1 H2]. apply Z.eqb_eq in H1. apply bv_eq in H1. subst. f_equal. apply IH, H2.
Qed.

Definition opt_bytes_eqb (o : option (list byte)) (l : list byte) : bool :=
  match o with Some l' => bytes_eqb l' l | None => false end.

Definition code_atb (segs : list Segment) (a : Z) (bs : list byte) : bool :=
  (0 <=? a) && (a + Z.of_nat (length bs) <? 2^64) && (a mod 2 =? 0) &&
  forallb (fun k => opt_bytes_eqb (code_read segs (Z_to_bv 64 (a + Z.of_nat k)) 4) (firstn 4 (skipn k bs)))
          (List.filter (fun k => Z.even (Z.of_nat k)) (seq 0 (length bs - 3))).

Lemma code_atb_sound : forall segs a bs, code_atb segs a bs = true -> code_at segs a bs.
Proof.
  intros segs a bs H. unfold code_atb in H.
  apply andb_true_iff in H as [H H4]. apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.ltb_lt in H2. apply Z.eqb_eq in H3.
  split; [lia|]. split; [lia|]. split; [lia|].
  intros k Hk Hl. rewrite forallb_forall in H4.
  specialize (H4 k ltac:(apply filter_In; split; [apply in_seq; lia | exact Hk])).
  unfold opt_bytes_eqb in H4. destruct (code_read segs _ 4) as [l'|]; [|discriminate].
  f_equal. apply bytes_eqb_eq, H4.
Qed.

Lemma firstn4_skipn : forall (l : list byte) k, (k + 4 <= length l)%nat ->
  firstn 4 (skipn k l) = [nth k l b0; nth (k + 1) l b0; nth (k + 2) l b0; nth (k + 3) l b0].
Proof.
  induction l as [|x l IH]; intros k Hk; cbn [length] in Hk; [lia|].
  destruct k as [|k].
  - destruct l as [|x1 [|x2 [|x3 l]]]; cbn [length] in Hk; try lia. reflexivity.
  - cbn [skipn]. rewrite IH by lia. reflexivity.
Qed.

Lemma code_fetch : forall segs a bs k, code_at segs a bs ->
  0 <= k -> Z.even k = true -> k + 4 <= Z.of_nat (length bs) ->
  fetch_word segs (Z_to_bv 64 (a + k)) = Some (word4 bs (Z.to_nat k)).
Proof.
  intros segs a bs k (A0 & A1 & A2 & H) K0 KE KL.
  assert (E2 : (a + k) mod 2 = 0).
  { apply Z.even_spec in KE. destruct KE as [j Hj]. subst k.
    rewrite <- Z.add_mod_idemp_l by lia. rewrite A2, Z.add_0_l, Z.mul_comm. apply Z.mod_mul. lia. }
  assert (NE : Z.even (Z.of_nat (Z.to_nat k)) = true) by (rewrite Z2Nat.id by lia; exact KE).
  unfold fetch_word.
  rewrite Z_to_bv_unsigned, bv_wrap_small by (unfold bv_modulus; cbn; lia).
  rewrite E2. cbn [Z.eqb negb].
  replace (a + k) with (a + Z.of_nat (Z.to_nat k)) by lia.
  rewrite (H (Z.to_nat k) NE ltac:(lia)).
  rewrite firstn4_skipn by lia. reflexivity.
Qed.

(** * Code from masked words and symbol fields *)

(** One 4-byte instruction of a function: a word with no field ([IW]); a [jal rd, t] whose J field holds the
    offset to the symbol address [t] ([IJ]; masked word [jal_word rd 0]); the [auipc rd] of a pair that reaches [t]
    ([IA]; its U field holds the high part of the offset); or the pair's second instruction, the masked I-type word
    [wm] whose I field holds the low part of the offset from the [auipc] [back] bytes before it ([IL]). *)
Inductive item := IW (w : Z) | IJ (rd : Z) (t : Z) | IA (rd : Z) (t : Z) | IL (wm : Z) (t : Z) (back : Z).

Definition item_word (a k : Z) (x : item) : Z :=
  match x with
  | IW w => w
  | IJ rd t => jal_word rd (t - (a + k))
  | IA rd t => auipc_word rd (t - (a + k))
  | IL wm t back => ilo_word wm (t - (a + k - back))
  end.

(** The field of a filled [jal] holds its offset exactly: even and within 2^20. *)
Definition jal_fits (d : Z) : bool := (-2^20 <=? d) && (d <? 2^20) && Z.even d.

Definition item_okb (a k : Z) (x : item) : bool :=
  match x with
  | IW w => (0 <=? w) && (w <? 2^32)
  | IJ rd t => (0 <=? rd) && (rd <? 32) && jal_fits (t - (a + k))
  | IA rd t => (0 <=? rd) && (rd <? 32) && pair_fits (t - (a + k))
  | IL wm t back => (0 <=? wm) && (wm <? 2^20) && pair_fits (t - (a + k - back))
  end.

Fixpoint items_okb (a k : Z) (l : list item) : bool :=
  match l with [] => true | x :: r => item_okb a k x && items_okb a (k + 4) r end.

Definition word_bytes (w : Z) : list byte :=
  [Z_to_bv 8 w; Z_to_bv 8 (w / 2^8); Z_to_bv 8 (w / 2^16); Z_to_bv 8 (w / 2^24)].

Fixpoint fill_from (a k : Z) (l : list item) : list byte :=
  match l with
  | [] => []
  | x :: r => word_bytes (item_word a k x) ++ fill_from a (k + 4) r
  end.

(** The bytes of a function at base [a]: its masked words with each field filled from its symbol. *)
Definition fill (a : Z) (l : list item) : list byte := fill_from a 0 l.

Lemma le4_word_bytes : forall w, 0 <= w < 2^32 ->
  le4 (Z_to_bv 8 (w / 2^24)) (Z_to_bv 8 (w / 2^16)) (Z_to_bv 8 (w / 2^8)) (Z_to_bv 8 w) = Z_to_bv 32 w.
Proof.
  intros w Hw. apply bv_eq. unfold le4, le2. rewrite !concat_u by reflexivity. rewrite !Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N]. Z.div_mod_to_equations. lia.
Qed.

Lemma item_word_range : forall a k x, item_okb a k x = true -> 0 <= item_word a k x < 2^32.
Proof.
  intros a k [w|rd t|rd t|wm t back] H; cbn [item_okb item_word] in H |- *.
  - apply andb_true_iff in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
  - apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [H1 H2].
    apply jal_word_range. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
  - apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [H1 H2].
    apply auipc_word_range. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
  - apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [H1 H2].
    apply Z.leb_le in H1. apply Z.ltb_lt in H2. unfold ilo_word.
    pose proof (Z.mod_pos_bound (lo12 (t - (a + k - back))) (2^12) ltac:(lia)). lia.
Qed.

Lemma items_okb_nth : forall a l k i, items_okb a k l = true -> (i < length l)%nat ->
  item_okb a (k + 4 * Z.of_nat i) (nth i l (IW 0)) = true.
Proof.
  intros a l. induction l as [|x r IH]; intros k i Hok Hi; cbn [length] in Hi; [lia|].
  cbn [items_okb] in Hok. apply andb_true_iff in Hok as [Hx Hr].
  destruct i as [|i]; cbn [nth].
  - rewrite Z.add_0_r. exact Hx.
  - replace (k + 4 * Z.of_nat (S i)) with (k + 4 + 4 * Z.of_nat i) by lia. apply IH; [exact Hr | lia].
Qed.

Lemma fill_from_length : forall a k l, length (fill_from a k l) = (4 * length l)%nat.
Proof.
  intros a k l. revert k. induction l as [|x r IH]; intros k; [reflexivity|].
  cbn [fill_from]. rewrite length_app, IH. cbn [length word_bytes]. lia.
Qed.

Lemma word4_fill_from : forall a l k i, items_okb a k l = true -> (i < length l)%nat ->
  word4 (fill_from a k l) (4 * i) = Z_to_bv 32 (item_word a (k + 4 * Z.of_nat i) (nth i l (IW 0))).
Proof.
  intros a l. induction l as [|x r IH]; intros k i Hok Hi; cbn [length] in Hi; [lia|].
  cbn [items_okb] in Hok. apply andb_true_iff in Hok as [Hx Hr].
  destruct i as [|i].
  - cbn [fill_from nth]. unfold word4, word_bytes. cbn [nth app Nat.add].
    rewrite Z.add_0_r. apply le4_word_bytes. eapply item_word_range. exact Hx.
  - cbn [fill_from nth].
    replace (4 * S i)%nat with (4 + 4 * i)%nat by lia.
    unfold word4 at 1. unfold word_bytes. cbn [app].
    replace (4 + 4 * i + 3)%nat with (S (S (S (S (4 * i + 3)))))%nat by lia.
    replace (4 + 4 * i + 2)%nat with (S (S (S (S (4 * i + 2)))))%nat by lia.
    replace (4 + 4 * i + 1)%nat with (S (S (S (S (4 * i + 1)))))%nat by lia.
    replace (4 + 4 * i)%nat with (S (S (S (S (4 * i)))))%nat by lia.
    cbn [nth]. fold (word4 (fill_from a (k + 4) r) (4 * i)).
    rewrite IH by (assumption || lia). f_equal. f_equal. lia.
Qed.

(** The one code hypothesis of a walk: the image's bytes at [a] are the function's masked code with its fields filled
    from the symbol values in [l], and each filled field holds its offset exactly. *)
Definition code_ok (segs : list Segment) (a : Z) (l : list item) : Prop :=
  code_at segs a (fill a l) /\ items_okb a 0 l = true.

(** What a link computes. *)
Definition code_okb (segs : list Segment) (a : Z) (l : list item) : bool :=
  code_atb segs a (fill a l) && items_okb a 0 l.

Lemma code_okb_sound : forall segs a l, code_okb segs a l = true -> code_ok segs a l.
Proof.
  intros segs a l H. apply andb_true_iff in H as [H1 H2]. split; [apply code_atb_sound, H1 | exact H2].
Qed.

(** The fetch at offset [k] of a function whose code hypothesis holds: the word of its item [k / 4]. *)
Lemma fetch_item : forall segs a l k, code_at segs a (fill a l) -> items_okb a 0 l = true ->
  ((0 <=? k) && (k mod 4 =? 0) && (k / 4 <? Z.of_nat (length l)))%bool = true ->
  fetch_word segs (Z_to_bv 64 (a + k)) = Some (Z_to_bv 32 (item_word a k (nth (Z.to_nat (k / 4)) l (IW 0)))).
Proof.
  intros segs a l k C Hok Hk.
  apply andb_true_iff in Hk as [Hk H3]. apply andb_true_iff in Hk as [H1 H2].
  apply Z.leb_le in H1. apply Z.eqb_eq in H2. apply Z.ltb_lt in H3.
  assert (Ek : k = 4 * (k / 4)) by (Z.div_mod_to_equations; lia).
  rewrite (code_fetch segs a (fill a l) k C H1).
  - f_equal. unfold fill.
    replace (Z.to_nat k) with (4 * Z.to_nat (k / 4))%nat by lia.
    rewrite word4_fill_from by (assumption || lia). f_equal. f_equal. lia.
  - rewrite Ek. apply Z.even_spec. exists (2 * (k / 4)). lia.
  - unfold fill. rewrite fill_from_length. lia.
Qed.

Lemma item_ok_at : forall a l k, items_okb a 0 l = true ->
  ((0 <=? k) && (k mod 4 =? 0) && (k / 4 <? Z.of_nat (length l)))%bool = true ->
  item_okb a k (nth (Z.to_nat (k / 4)) l (IW 0)) = true.
Proof.
  intros a l k Hok Hk.
  apply andb_true_iff in Hk as [Hk H3]. apply andb_true_iff in Hk as [H1 H2].
  apply Z.leb_le in H1. apply Z.eqb_eq in H2. apply Z.ltb_lt in H3.
  replace k with (0 + 4 * Z.of_nat (Z.to_nat (k / 4))) at 1 by (Z.div_mod_to_equations; lia).
  apply items_okb_nth; [exact Hok | lia].
Qed.
