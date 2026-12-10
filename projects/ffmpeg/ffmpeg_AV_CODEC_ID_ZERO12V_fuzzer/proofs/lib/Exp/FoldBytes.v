(* Fold a byte-by-byte reassembly (SRL / SLL / OR / zero-extend tree over one
   atom) back to the atom.  Bit-level abstraction: each subterm is described by
   an atom x and a list of cells; cell i = Some j says bit i of the value is bit
   j of x, None says it is 0. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m.
Import ListNotations.
Open Scope Z_scope.

Fixpoint fb_iota (s n : nat) : list (option nat) :=
  match n with O => [] | S n' => Some s :: fb_iota (S s) n' end.

Definition fb_cell (a b : option nat) : option (option nat) :=
  match a, b with
  | None, c | c, None => Some c
  | Some p, Some q => if Nat.eqb p q then Some (Some p) else None
  end.

Fixpoint fb_merge (l1 l2 : list (option nat)) : option (list (option nat)) :=
  match l1, l2 with
  | [], l | l, [] => Some l
  | a :: r, b :: s =>
      match fb_cell a b, fb_merge r s with
      | Some c, Some t => Some (c :: t)
      | _, _ => None
      end
  end.

Definition fb_sh (k : Z) : nat := Z.to_nat (Z.land (zcanon k) 63).

Fixpoint fb_abs (v : sv) : sv * list (option nat) :=
  match v with
  | SAlu op a b =>
      match op, b with
      | ALU_SRL, SLit k => let (x, l) := fb_abs a in (x, skipn (fb_sh k) l)
      | ALU_SLL, SLit k =>
          let (x, l) := fb_abs a in (x, firstn 64 (repeat None (fb_sh k) ++ l))
      | ALU_ADD, SLit k => if Z.eqb (zcanon k) 0 then fb_abs a else (v, fb_iota 0 64)
      | ALU_OR, _ =>
          let (x, l1) := fb_abs a in
          let (y, l2) := fb_abs b in
          if sv_eqb x y then
            match fb_merge l1 l2 with Some l => (x, l) | None => (v, fb_iota 0 64) end
          else (v, fb_iota 0 64)
      | _, _ => (v, fb_iota 0 64)
      end
  | SExt false w a => let (x, l) := fb_abs a in (x, firstn (N.to_nat w) l)
  | _ => (v, fb_iota 0 64)
  end.

(* number of low bits that can be nonzero in x, from the range facts *)
Definition fb_bound (G : facts) (x : sv) : nat :=
  match sv_range G x with
  | Some (_, hi) => if hi <? 2 ^ 64 then Z.to_nat (Z.log2 hi + 1) else 64
  | None => 64
  end.

Definition fb_cell_ok (k i : nat) (c : option (option nat)) : bool :=
  match c with
  | Some (Some j) => Nat.eqb j i || (Nat.leb k i && Nat.leb k j)
  | _ => Nat.leb k i
  end.

Definition fb_check (k : nat) (l : list (option nat)) : bool :=
  forallb (fun i => fb_cell_ok k i (nth_error l i)) (seq 0 64).

Definition fold_bytes (G : facts) (v : sv) : sv :=
  let (x, l) := fb_abs v in if fb_check (fb_bound G x) l then x else v.

(* ---------- soundness ---------- *)

Definition fb_bit (X : Z) (l : list (option nat)) (i : nat) : bool :=
  match nth_error l i with Some (Some j) => Z.testbit X (Z.of_nat j) | _ => false end.

Definition fb_rep (X : Z) (l : list (option nat)) (w : word) : Prop :=
  forall i : nat, Z.testbit (bv_unsigned w) (Z.of_nat i) = fb_bit X l i.

Lemma fb_tb_hi : forall X i, 0 <= X < 2 ^ 64 -> 64 <= i -> Z.testbit X i = false.
Proof.
  intros X i HX Hi. rewrite <- (Z.mod_small X (2 ^ 64)) by lia.
  apply Z.mod_pow2_bits_high. lia.
Qed.

Lemma fb_tb_lt : forall X k i, 0 <= X < 2 ^ k -> 0 <= k <= i -> Z.testbit X i = false.
Proof.
  intros X k i HX Hi. rewrite <- (Z.mod_small X (2 ^ k)) by lia.
  apply Z.mod_pow2_bits_high. lia.
Qed.

Lemma fb_urange : forall w : word, 0 <= bv_unsigned w < 2 ^ 64.
Proof. intros w. pose proof (bv_unsigned_in_range 64 w) as H. exact H. Qed.

Lemma fb_tb_mod : forall y n i, 0 <= n -> 0 <= i ->
  Z.testbit (y mod 2 ^ n) i = (i <? n) && Z.testbit y i.
Proof.
  intros y n i Hn Hi. destruct (Z.ltb_spec i n).
  - apply Z.mod_pow2_bits_low. lia.
  - apply Z.mod_pow2_bits_high. lia.
Qed.

Lemma fb_wrap : forall y, bv_wrap 64 y = y mod 2 ^ 64.
Proof. reflexivity. Qed.

Lemma fb_nth_iota : forall n s i,
  nth_error (fb_iota s n) i = if Nat.ltb i n then Some (Some (s + i)%nat) else None.
Proof.
  induction n as [|n IH]; intros s i; [destruct i; reflexivity|].
  destruct i as [|i]; cbn [fb_iota nth_error]; [rewrite Nat.add_0_r; reflexivity|].
  change (S i <? S n)%nat with (i <? n)%nat.
  rewrite IH. destruct (Nat.ltb i n); [|reflexivity].
  rewrite Nat.add_succ_r. reflexivity.
Qed.

Lemma fb_nth_skipn : forall k (l : list (option nat)) i, nth_error (skipn k l) i = nth_error l (k + i).
Proof.
  induction k as [|k IH]; intros l i; [reflexivity|].
  destruct l as [|a l]; cbn; [destruct i; reflexivity|]. apply IH.
Qed.

Lemma fb_nth_firstn : forall n (l : list (option nat)) i,
  nth_error (firstn n l) i = if Nat.ltb i n then nth_error l i else None.
Proof.
  induction n as [|n IH]; intros l i; [destruct l, i; reflexivity|].
  destruct l as [|a l], i as [|i]; cbn [firstn nth_error]; try reflexivity;
    try (destruct (_ <? _)%nat; reflexivity).
  change (S i <? S n)%nat with (i <? n)%nat. apply IH.
Qed.

Lemma fb_nth_rep_app : forall k (l : list (option nat)) i,
  nth_error (repeat None k ++ l) i = if Nat.ltb i k then Some None else nth_error l (i - k).
Proof.
  induction k as [|k IH]; intros l i; cbn.
  - rewrite Nat.sub_0_r. reflexivity.
  - destruct i as [|i]; cbn; [reflexivity|]. apply IH.
Qed.

Lemma fb_cell_spec : forall a b c X,
  fb_cell a b = Some c ->
  (match c with Some j => Z.testbit X (Z.of_nat j) | None => false end) =
  (match a with Some j => Z.testbit X (Z.of_nat j) | None => false end)
  || (match b with Some j => Z.testbit X (Z.of_nat j) | None => false end).
Proof.
  intros [p|] [q|] c X H; cbn in H.
  - destruct (Nat.eqb_spec p q); [|discriminate]. subst. injection H as <-.
    rewrite orb_diag. reflexivity.
  - injection H as <-. rewrite orb_false_r. reflexivity.
  - injection H as <-. reflexivity.
  - injection H as <-. reflexivity.
Qed.

Lemma fb_merge_spec : forall l1 l2 l X i,
  fb_merge l1 l2 = Some l -> fb_bit X l i = fb_bit X l1 i || fb_bit X l2 i.
Proof.
  unfold fb_bit. induction l1 as [|a r IH]; intros l2 l X i H.
  - cbn in H. injection H as <-. destruct i; reflexivity.
  - destruct l2 as [|b s].
    + cbn in H. injection H as <-.
      assert (Hn : nth_error (@nil (option nat)) i = None) by (destruct i; reflexivity).
      rewrite Hn, orb_false_r. reflexivity.
    + cbn in H. destruct (fb_cell a b) as [c|] eqn:Hc; [|discriminate].
      destruct (fb_merge r s) as [t|] eqn:Ht; [|discriminate]. injection H as <-.
      destruct i as [|i]; cbn.
      * apply (fb_cell_spec a b c X Hc).
      * apply (IH s t X i Ht).
Qed.

Lemma fb_leaf_rep : forall w : word, fb_rep (bv_unsigned w) (fb_iota 0 64) w.
Proof.
  intros w i. unfold fb_bit. rewrite fb_nth_iota. destruct (Nat.ltb_spec i 64).
  - reflexivity.
  - apply fb_tb_hi; [apply fb_urange|lia].
Qed.

Lemma fb_rep_hi : forall X l w i, fb_rep X l w -> (64 <= i)%nat -> fb_bit X l i = false.
Proof. intros X l w i H Hi. rewrite <- H. apply fb_tb_hi; [apply fb_urange|lia]. Qed.

Lemma fb_srl_rep : forall X l (w : word) k,
  fb_rep X l w -> fb_rep X (skipn (fb_sh k) l) (alu64 ALU_SRL w (Z_to_bv 64 k)).
Proof.
  intros X l w k H i. rewrite alu64_unsigned. cbn [zalu_raw]. rewrite unsigned_lit.
  pose proof (Z_land_63_range (zcanon k)) as Hk.
  rewrite fb_wrap, Z.mod_small.
  2:{ apply Z_shiftr_range; [apply fb_urange|lia]. }
  rewrite Z.shiftr_spec by lia. unfold fb_bit. rewrite fb_nth_skipn.
  unfold fb_sh. rewrite <- (Z2Nat.id (Z.land (zcanon k) 63)) at 1 by lia.
  rewrite <- Nat2Z.inj_add, Nat.add_comm. apply H.
Qed.

Lemma fb_sll_rep : forall X l (w : word) k,
  fb_rep X l w -> fb_rep X (firstn 64 (repeat None (fb_sh k) ++ l)) (alu64 ALU_SLL w (Z_to_bv 64 k)).
Proof.
  intros X l w k H i. rewrite alu64_unsigned. cbn [zalu_raw]. rewrite unsigned_lit.
  pose proof (Z_land_63_range (zcanon k)) as Hk.
  rewrite fb_wrap, fb_tb_mod by lia. unfold fb_bit. rewrite fb_nth_firstn, fb_nth_rep_app.
  unfold fb_sh. set (s := Z.land (zcanon k) 63) in *.
  destruct (Nat.ltb_spec i 64), (Z.ltb_spec (Z.of_nat i) 64); try lia; cbn [andb]; try reflexivity.
  destruct (Nat.ltb_spec i (Z.to_nat s)).
  - apply Z.shiftl_spec_low. lia.
  - rewrite Z.shiftl_spec_high by lia. fold (fb_bit X l (i - Z.to_nat s)). rewrite <- H.
    f_equal. lia.
Qed.

Lemma fb_or_rep : forall X l1 l2 l (w1 w2 : word),
  fb_rep X l1 w1 -> fb_rep X l2 w2 -> fb_merge l1 l2 = Some l ->
  fb_rep X l (alu64 ALU_OR w1 w2).
Proof.
  intros X l1 l2 l w1 w2 H1 H2 Hm i. rewrite alu64_unsigned. cbn [zalu_raw].
  rewrite fb_wrap, fb_tb_mod, Z.lor_spec by lia. rewrite (fb_merge_spec _ _ _ X i Hm).
  rewrite <- H1, <- H2. destruct (Z.ltb_spec (Z.of_nat i) 64); [reflexivity|].
  rewrite !fb_tb_hi by (apply fb_urange || lia). reflexivity.
Qed.

Lemma fb_ext_rep : forall X l (w : word) n,
  fb_rep X l w -> fb_rep X (firstn (N.to_nat n) l) (zext 64 (bv_extract 0 n w)).
Proof.
  intros X l w n H i.
  pose proof (zext_low_sound false n (bv_unsigned w)) as Hs. cbn beta iota in Hs.
  rewrite lit_of_word in Hs. rewrite Hs, unsigned_lit. unfold zext_low.
  rewrite zcanon_unsigned. unfold zcanon, M64.
  rewrite !fb_tb_mod by lia. unfold fb_bit. rewrite fb_nth_firstn.
  destruct (Nat.ltb_spec i (N.to_nat n)), (Z.ltb_spec (Z.of_nat i) (Z.of_N n)); try lia;
    cbn [andb]; rewrite ?andb_false_r; try reflexivity.
  fold (fb_bit X l i). rewrite <- H.
  destruct (Z.ltb_spec (Z.of_nat i) 64); [reflexivity|].
  rewrite fb_tb_hi by (apply fb_urange || lia). reflexivity.
Qed.

Lemma fb_abs_sound : forall E v x l, fb_abs v = (x, l) ->
  fb_rep (bv_unsigned (sv_denot E x)) l (sv_denot E v).
Proof.
  intros E v. induction v; intros x l H;
    try (cbn in H; injection H as <- <-; apply fb_leaf_rep).
  - (* SAlu *)
    destruct op; cbn [fb_abs] in H;
      try (destruct v2; injection H as <- <-; apply fb_leaf_rep).
    + destruct v2; try (injection H as <- <-; apply fb_leaf_rep).
      destruct (Z.eqb_spec (zcanon z) 0) as [Hz|Hz]; [|injection H as <- <-; apply fb_leaf_rep].
      specialize (IHv1 x l H). intros i. rewrite <- IHv1.
      cbn [sv_denot]. rewrite alu64_unsigned. cbn [zalu_raw]. rewrite unsigned_lit, Hz, Z.add_0_r.
      change (bv_wrap 64 (bv_unsigned (sv_denot E v1))) with (zcanon (bv_unsigned (sv_denot E v1))).
      rewrite zcanon_unsigned. reflexivity.
    + destruct v2; try (injection H as <- <-; apply fb_leaf_rep).
      destruct (fb_abs v1) as [x1 l1] eqn:H1. injection H as <- <-.
      cbn [sv_denot]. apply fb_sll_rep. apply IHv1. reflexivity.
    + destruct v2; try (injection H as <- <-; apply fb_leaf_rep).
      destruct (fb_abs v1) as [x1 l1] eqn:H1. injection H as <- <-.
      cbn [sv_denot]. apply fb_srl_rep. apply IHv1. reflexivity.
    + destruct (fb_abs v1) as [x1 l1] eqn:H1. destruct (fb_abs v2) as [x2 l2] eqn:H2.
      destruct (sv_eqb x1 x2) eqn:He; [|injection H as <- <-; apply fb_leaf_rep].
      destruct (fb_merge l1 l2) as [m|] eqn:Hm; [|injection H as <- <-; apply fb_leaf_rep].
      injection H as <- <-. cbn [sv_denot].
      apply fb_or_rep with (l1 := l1) (l2 := l2); [apply IHv1; reflexivity| |exact Hm].
      rewrite (sv_eqb_denot E x1 x2 He). apply IHv2. reflexivity.
  - (* SExt *)
    destruct sg; cbn [fb_abs] in H; [injection H as <- <-; apply fb_leaf_rep|].
    destruct (fb_abs v) as [x1 l1] eqn:H1. injection H as <- <-.
    cbn [sv_denot]. apply fb_ext_rep. apply IHv. reflexivity.
Qed.

Lemma fb_bound_ok : forall E G x, facts_ok E G ->
  0 <= bv_unsigned (sv_denot E x) < 2 ^ Z.of_nat (fb_bound G x) /\ (fb_bound G x <= 64)%nat.
Proof.
  intros E G x HG. pose proof (fb_urange (sv_denot E x)) as Hu. unfold fb_bound.
  destruct (sv_range G x) as [[lo hi]|] eqn:Hr; [|split; [exact Hu|lia]].
  pose proof (sv_range_sound E G x lo hi HG Hr) as Hb.
  destruct (Z.ltb_spec hi (2 ^ 64)); [|split; [exact Hu|lia]].
  destruct (Z.le_gt_cases hi 0).
  - rewrite Z.log2_nonpos by lia. cbn. lia.
  - pose proof (Z.log2_spec hi ltac:(lia)) as [_ Hs].
    assert (Z.log2 hi < 64) by (apply Z.log2_lt_pow2; lia).
    pose proof (Z.log2_nonneg hi).
    rewrite Z2Nat.id by lia. split; [|lia].
    rewrite <- Z.add_1_r in Hs. lia.
Qed.

Theorem fold_bytes_sound : forall E G v, facts_ok E G ->
  sv_denot E (fold_bytes G v) = sv_denot E v.
Proof.
  intros E G v HG. unfold fold_bytes.
  destruct (fb_abs v) as [x l] eqn:Ha.
  destruct (fb_check (fb_bound G x) l) eqn:Hc; [|reflexivity].
  pose proof (fb_abs_sound E v x l Ha) as Hr.
  pose proof (fb_bound_ok E G x HG) as [HX Hk].
  set (k := fb_bound G x) in *. set (X := bv_unsigned (sv_denot E x)) in *.
  apply bv_eq. apply Z.bits_inj'. intros n Hn.
  rewrite <- (Z2Nat.id n Hn). set (i := Z.to_nat n).
  rewrite Hr. fold X.
  destruct (Nat.ltb_spec i 64).
  2:{ rewrite (fb_rep_hi X l _ i Hr) by lia. apply fb_tb_hi; [apply fb_urange|lia]. }
  unfold fb_check in Hc. rewrite forallb_forall in Hc.
  specialize (Hc i ltac:(apply in_seq; lia)).
  unfold fb_cell_ok in Hc. unfold fb_bit.
  destruct (nth_error l i) as [[j|]|].
  - destruct (Nat.eqb_spec j i) as [Hji|Hji]; [rewrite Hji; reflexivity|].
    cbn in Hc. apply andb_prop in Hc as [H1 H2].
    apply Nat.leb_le in H1, H2.
    rewrite !(fb_tb_lt X (Z.of_nat k)) by lia. reflexivity.
  - apply Nat.leb_le in Hc. apply (fb_tb_lt X (Z.of_nat k)); lia.
  - apply Nat.leb_le in Hc. apply (fb_tb_lt X (Z.of_nat k)); lia.
Qed.

Print Assumptions fold_bytes_sound.

(* ---------- tests: the av_freep argument from xr3.out, atoms 664 704 624 304 ---------- *)
Definition fb_freep_arg (a : nat) : sv :=
  SAlu Instr.ALU_ADD (SAlu Instr.ALU_OR (SAlu Instr.ALU_SLL (SAlu Instr.ALU_OR (SAlu Instr.ALU_OR (SAlu Instr.ALU_SLL (SAlu Instr.ALU_SRL (SOff a 0) (SLit 56)) (SLit 24)) (SAlu Instr.ALU_SLL (SAlu Instr.ALU_SRL (SOff a 0) (SLit 48)) (SLit 16))) (SAlu Instr.ALU_OR (SAlu Instr.ALU_SLL (SAlu Instr.ALU_SRL (SOff a 0) (SLit 40)) (SLit 8)) (SExt false 8 (SAlu Instr.ALU_SRL (SOff a 0) (SLit 32))))) (SLit 32)) (SAlu Instr.ALU_OR (SAlu Instr.ALU_OR (SAlu Instr.ALU_SLL (SExt false 8 (SAlu Instr.ALU_SRL (SOff a 0) (SLit 24))) (SLit 24)) (SAlu Instr.ALU_SLL (SExt false 8 (SAlu Instr.ALU_SRL (SOff a 0) (SLit 16))) (SLit 16))) (SAlu Instr.ALU_OR (SAlu Instr.ALU_SLL (SExt false 8 (SAlu Instr.ALU_SRL (SOff a 0) (SLit 8))) (SLit 8)) (SExt false 8 (SOff a 0))))) (SLit 0).

Definition G0 := mkFacts [] [] [].
Eval vm_compute in map (fun a => fold_bytes G0 (fb_freep_arg a)) [664%nat; 704%nat; 624%nat; 304%nat].

(* bytes 6,7 dropped and byte 5 masked: folds only under a range fact a < 2^47 *)
Definition fb_lo6 (a : nat) : sv :=
  SAlu Instr.ALU_OR (SAlu Instr.ALU_SLL (SAlu Instr.ALU_OR (SAlu Instr.ALU_SLL (SExt false 8 (SAlu Instr.ALU_SRL (SOff a 0) (SLit 40))) (SLit 8)) (SExt false 8 (SAlu Instr.ALU_SRL (SOff a 0) (SLit 32)))) (SLit 32)) (SAlu Instr.ALU_OR (SAlu Instr.ALU_OR (SAlu Instr.ALU_SLL (SExt false 8 (SAlu Instr.ALU_SRL (SOff a 0) (SLit 24))) (SLit 24)) (SAlu Instr.ALU_SLL (SExt false 8 (SAlu Instr.ALU_SRL (SOff a 0) (SLit 16))) (SLit 16))) (SAlu Instr.ALU_OR (SAlu Instr.ALU_SLL (SExt false 8 (SAlu Instr.ALU_SRL (SOff a 0) (SLit 8))) (SLit 8)) (SExt false 8 (SOff a 0)))).
Definition G47 := mkFacts [(664%nat, mkAF 4096 (2 ^ 47 - 1) 4)] [] [].
Eval vm_compute in (fold_bytes G47 (fb_lo6 664), fold_bytes G0 (fb_lo6 664)).
(* a non-reassembly is left alone *)
Eval vm_compute in fold_bytes G0 (SAlu Instr.ALU_OR (SAlu Instr.ALU_SRL (SOff 664 0) (SLit 8)) (SOff 664 0)).
