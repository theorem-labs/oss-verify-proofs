(* RELOCATED i22 -> r23 (image s0) by                                          (identifier pcs + literals through the evidence-based law; 0 instruction words verified against the r23 image). *)
(* [comment removed for export]


















 *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec StoreOk Frame RefMemcpyLib Hoare AgentLib.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section BYTES.
  Variable segs : list Segment.

  Definition byte_at (m : word -> option byte) (a : Z) : Z :=
    match rdn segs m (Z_to_bv 64 a) 1 with Some [b] => bv_unsigned b | _ => 0 end.

  Fixpoint bytes_at (m : word -> option byte) (a : Z) (n : nat) : list Z :=
    match n with
    | O => []
    | S n' => byte_at m a :: bytes_at m (a + 1) n'
    end.

  Lemma bytes_at_O : forall m a, bytes_at m a 0 = [].
  Proof. reflexivity. Qed.

  Lemma bytes_at_S : forall m a n, bytes_at m a (S n) = byte_at m a :: bytes_at m (a + 1) n.
  Proof. reflexivity. Qed.

  Lemma bytes_at_length : forall m n a, length (bytes_at m a n) = n.
  Proof. intros m n; induction n as [|n IH]; intros a; cbn; [reflexivity | now rewrite IH]. Qed.

  Lemma bytes_at_Zlen : forall m n a, Z.of_nat (length (bytes_at m a n)) = Z.of_nat n.
  Proof. intros. now rewrite bytes_at_length. Qed.

  Lemma bytes_at_app : forall m n1 n2 a,
    bytes_at m a (n1 + n2) = bytes_at m a n1 ++ bytes_at m (a + Z.of_nat n1) n2.
  Proof.
    intros m n1; induction n1 as [|n1 IH]; intros n2 a; cbn [bytes_at Nat.add app].
    - now rewrite Z.add_0_r.
    - rewrite IH. do 2 f_equal. f_equal. lia.
  Qed.

  (** the same with [Z.to_nat] lengths, the form the contracts use *)
  Lemma bytes_at_appZ : forall m a z1 z2, 0 <= z1 -> 0 <= z2 ->
    bytes_at m a (Z.to_nat (z1 + z2)) = bytes_at m a (Z.to_nat z1) ++ bytes_at m (a + z1) (Z.to_nat z2).
  Proof.
    intros m a z1 z2 H1 H2. rewrite Z2Nat.inj_add by lia. rewrite bytes_at_app. do 2 f_equal. lia.
  Qed.

  Lemma bytes_at_snoc : forall m n a,
    bytes_at m a (S n) = bytes_at m a n ++ [byte_at m (a + Z.of_nat n)].
  Proof. intros m n a. rewrite <- Nat.add_1_r, bytes_at_app. reflexivity. Qed.

  Lemma byte_at_range : forall m a, 0 <= byte_at m a < 256.
  Proof.
    intros m a. unfold byte_at.
    destruct (rdn segs m (Z_to_bv 64 a) 1) as [[|b [|]]|]; try lia.
    pose proof (u8_range b). lia.
  Qed.

  Lemma bytes_at_range : forall m n a, Forall (fun b => 0 <= b < 256) (bytes_at m a n).
  Proof.
    intros m n; induction n as [|n IH]; intros a; cbn; constructor; [apply byte_at_range | apply IH].
  Qed.

  Lemma bytes_at_nth : forall m n a i d, (i < n)%nat ->
    nth i (bytes_at m a n) d = byte_at m (a + Z.of_nat i).
  Proof.
    intros m n; induction n as [|n IH]; intros a i d Hi; [lia|].
    destruct i as [|i]; cbn [bytes_at nth].
    - now rewrite Z.add_0_r.
    - rewrite IH by lia. f_equal. lia.
  Qed.

  Lemma bytes_at_hd : forall m n a d, (0 < n)%nat -> hd d (bytes_at m a n) = byte_at m a.
  Proof. intros m [|n] a d Hn; [lia | reflexivity]. Qed.

  (** link with [rdn] *)
  Lemma byte_at_rdn : forall m a (b : byte),
    rdn segs m (Z_to_bv 64 a) 1 = Some [b] -> byte_at m a = bv_unsigned b.
  Proof. intros m a b H. unfold byte_at. now rewrite H. Qed.

  (** the form a walker uses at an [lbu]: the readable byte IS [byte_at] *)
  Lemma rdn_byte_at : forall m a,
    (exists b : byte, rdn segs m (Z_to_bv 64 a) 1 = Some [b]) ->
    exists b : byte, rdn segs m (Z_to_bv 64 a) 1 = Some [b] /\ bv_unsigned b = byte_at m a.
  Proof. intros m a [b Hb]. exists b. split; [exact Hb | symmetry; apply byte_at_rdn, Hb]. Qed.

  Lemma rdn_byte_at_v : forall m a (b : byte),
    rdn segs m (Z_to_bv 64 a) 1 = Some [b] -> Z_to_bv 64 (bv_unsigned b) = Z_to_bv 64 (byte_at m a).
  Proof. intros m a b H. now rewrite (byte_at_rdn m a b H). Qed.

  (** memory changes that do not touch the byte *)
  Lemma byte_at_ext : forall m m' a,
    m' (Z_to_bv 64 a) = m (Z_to_bv 64 a) -> byte_at m' a = byte_at m a.
  Proof. intros m m' a H. unfold byte_at. cbn [rdn]. now rewrite H. Qed.

  Lemma bytes_at_ext : forall m m' n a,
    (forall i, 0 <= i < Z.of_nat n -> m' (Z_to_bv 64 (a + i)) = m (Z_to_bv 64 (a + i))) ->
    bytes_at m' a n = bytes_at m a n.
  Proof.
    intros m m' n; induction n as [|n IH]; intros a H; [reflexivity|]. cbn [bytes_at]. f_equal.
    - apply byte_at_ext. rewrite <- (Z.add_0_r a). apply H. lia.
    - apply IH. intros i Hi. replace (a + 1 + i) with (a + (1 + i)) by lia. apply H. lia.
  Qed.

  (** ... under a [frame_mod] whose regions miss the read range *)
  Lemma bytes_at_frame : forall m m' rs n a,
    frame_mod m m' rs ->
    (forall i, 0 <= i < Z.of_nat n -> outside (Z_to_bv 64 (a + i)) rs) ->
    bytes_at m' a n = bytes_at m a n.
  Proof.
    intros m m' rs n a [Hout _] Hrs. apply bytes_at_ext. intros i Hi. apply Hout, Hrs, Hi.
  Qed.

  (** the common case: ONE region [lo, lo+k) (a stack frame) and the read
      range numerically below it *)
  Lemma bytes_at_frame1 : forall m m' n a lo k,
    frame_mod m m' [(Z_to_bv 64 lo, k)] ->
    0 <= a -> a + Z.of_nat n <= lo -> 0 <= lo < 2 ^ 64 ->
    bytes_at m' a n = bytes_at m a n.
  Proof.
    intros m m' n a lo k Hf Ha Hn Hlo. eapply bytes_at_frame; [exact Hf|].
    intros i Hi. cbn [outside]. split; [|exact I].
    unfold in_rng. rewrite !u64_lit by lia. lia.
  Qed.

  (** ... under one [wbytes] that misses the read range *)
  Lemma bytes_at_wbytes : forall m n a (wa : word) bs,
    0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
    bv_unsigned wa + Z.of_nat (length bs) <= 2 ^ 64 ->
    (a + Z.of_nat n <= bv_unsigned wa \/ bv_unsigned wa + Z.of_nat (length bs) <= a) ->
    bytes_at (wbytes m wa bs) a n = bytes_at m a n.
  Proof.
    intros m n a wa bs Ha Hn Hwa Hap. apply bytes_at_ext. intros i Hi.
    apply wbytes_outside; [|exact Hwa]. unfold in_rng. rewrite u64_lit by lia. lia.
  Qed.

  (** readability is kept when the overlay grows (e.g. by spills elsewhere) *)
  Lemma readable_grows : forall m m' a len,
    mem_grows m m' ->
    (forall i, 0 <= i < len -> exists b : byte, rdn segs m (Z_to_bv 64 (a + i)) 1 = Some [b]) ->
    (forall i, 0 <= i < len -> exists b : byte, rdn segs m' (Z_to_bv 64 (a + i)) 1 = Some [b]).
  Proof.
    intros m m' a len Hg H i Hi. destruct (H i Hi) as [b Hb].
    cbn [rdn] in *. destruct (m (Z_to_bv 64 (a + i))) as [b0|] eqn:Hm.
    - assert (Hm' : m' (Z_to_bv 64 (a + i)) <> None) by (apply Hg; congruence).
      destruct (m' (Z_to_bv 64 (a + i))) as [b1|]; [exists b1; reflexivity | congruence].
    - destruct (m' (Z_to_bv 64 (a + i))) as [b1|]; [exists b1; reflexivity|].
      destruct (seg_rom segs (Z_to_bv 64 (a + i))) as [b2|]; [exists b2; reflexivity | discriminate].
  Qed.

  Lemma readable_frame : forall m m' rs a len,
    frame_mod m m' rs ->
    (forall i, 0 <= i < len -> exists b : byte, rdn segs m (Z_to_bv 64 (a + i)) 1 = Some [b]) ->
    (forall i, 0 <= i < len -> exists b : byte, rdn segs m' (Z_to_bv 64 (a + i)) 1 = Some [b]).
  Proof. intros m m' rs a len [_ Hg]. apply readable_grows, Hg. Qed.

  (** a sub-range of a readable range is readable (re-based) *)
  Lemma readable_sub : forall m a len off k,
    (forall i, 0 <= i < len -> exists b : byte, rdn segs m (Z_to_bv 64 (a + i)) 1 = Some [b]) ->
    0 <= off -> off + k <= len ->
    (forall i, 0 <= i < k -> exists b : byte, rdn segs m (Z_to_bv 64 (a + off + i)) 1 = Some [b]).
  Proof.
    intros m a len off k H Hoff Hk i Hi. rewrite <- Z.add_assoc. apply H. lia.
  Qed.

  (** [n] readable bytes read as one [rdn] of length [n], and their values *)
  Lemma bv_succ_lit : forall a, 0 <= a -> a + 1 < 2 ^ 64 ->
    (Z_to_bv 64 a + 1)%bv = Z_to_bv 64 (a + 1).
  Proof.
    intros a H0 H1. rewrite word_succ_at. unfold at_. rewrite u64_lit by lia. reflexivity.
  Qed.

  Lemma rdn_bytes_at : forall m n a,
    0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
    (forall i, 0 <= i < Z.of_nat n -> exists b : byte, rdn segs m (Z_to_bv 64 (a + i)) 1 = Some [b]) ->
    exists bs, rdn segs m (Z_to_bv 64 a) n = Some bs /\ map (fun b : byte => bv_unsigned b) bs = bytes_at m a n.
  Proof.
    intros m n; induction n as [|n IH]; intros a Ha Hn H.
    - exists []. split; reflexivity.
    - destruct (H 0 ltac:(lia)) as [b Hb]. rewrite Z.add_0_r in Hb.
      pose proof (byte_at_rdn m a b Hb) as Eb.
      cbn [rdn] in Hb |- *.
      destruct (match m (Z_to_bv 64 a) with Some b0 => Some b0 | None => seg_rom segs (Z_to_bv 64 a) end)
        as [b0|]; [|discriminate]. injection Hb as ->.
      destruct n as [|n'].
      + exists [b]. split; [reflexivity | cbn; now rewrite Eb].
      + rewrite bv_succ_lit by lia.
        destruct (IH (a + 1) ltac:(lia) ltac:(lia)
                    ltac:(intros i Hi; replace (a + 1 + i) with (a + (1 + i)) by lia; apply H; lia))
          as (bs & Hbs & Hmap).
        rewrite Hbs. exists (b :: bs). split; [reflexivity | cbn [map bytes_at]; now rewrite Eb, Hmap].
  Qed.

  (** 4-byte little-endian word at [a] in terms of [byte_at]
      (= cmath's [wle (byte_at a) (byte_at (a+1)) (byte_at (a+2)) (byte_at (a+3))],
       cks/CkModel, by [reflexivity] after [unfold wle]) — the shape [step_lw] wants *)
  Lemma lor_shiftl8 : forall u x, 0 <= u < 256 -> 0 <= x -> Z.lor u (Z.shiftl x 8) = u + 2 ^ 8 * x.
  Proof.
    intros u x Hu Hx.
    assert (D : Z.land u (Z.shiftl x 8) = 0).
    { apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
      destruct (Z.lt_ge_cases n 8).
      - rewrite Z.shiftl_spec_low by lia. apply Bool.andb_false_r.
      - rewrite (Z_testbit_high 8 u n) by lia. reflexivity. }
    rewrite <- Z.lxor_lor by exact D. rewrite <- Z.add_nocarry_lxor by exact D.
    rewrite Z.shiftl_mul_pow2 by lia. lia.
  Qed.

  Lemma rd4_bytes_at : forall m a,
    0 <= a -> a + 4 <= 2 ^ 64 ->
    (forall i, 0 <= i < 4 -> exists b : byte, rdn segs m (Z_to_bv 64 (a + i)) 1 = Some [b]) ->
    exists bs, rdn segs m (Z_to_bv 64 a) 4 = Some bs
      /\ bytes_le_to_Z bs = byte_at m a + 2 ^ 8 * byte_at m (a + 1) + 2 ^ 16 * byte_at m (a + 2) + 2 ^ 24 * byte_at m (a + 3).
  Proof.
    intros m a Ha H4 R.
    destruct (rdn_bytes_at m 4 a Ha ltac:(lia) ltac:(intros i Hi; apply R; lia)) as (bs & Hbs & Hmap).
    exists bs. split; [exact Hbs|].
    destruct bs as [|b0 [|b1 [|b2 [|b3 [|]]]]]; try discriminate Hmap.
    cbn [map bytes_at] in Hmap. injection Hmap as E0 E1 E2 E3.
    replace (a + 1 + 1 + 1) with (a + 3) in E3 by lia. replace (a + 1 + 1) with (a + 2) in E2 by lia.
    rewrite <- E0, <- E1, <- E2, <- E3.
    pose proof (u8_range b0). pose proof (u8_range b1). pose proof (u8_range b2). pose proof (u8_range b3).
    cbn [bytes_le_to_Z]. rewrite Z.shiftl_0_l, Z.lor_0_r.
    rewrite (lor_shiftl8 (bv_unsigned b2)) by lia.
    rewrite (lor_shiftl8 (bv_unsigned b1)) by lia.
    rewrite (lor_shiftl8 (bv_unsigned b0)) by lia.
    lia.
  Qed.

  (** the register [lw] writes for that word, when the caller tracks [w] *)
  Lemma rd4_bytes_at_v : forall m a w,
    0 <= a -> a + 4 <= 2 ^ 64 ->
    (forall i, 0 <= i < 4 -> exists b : byte, rdn segs m (Z_to_bv 64 (a + i)) 1 = Some [b]) ->
    w = byte_at m a + 2 ^ 8 * byte_at m (a + 1) + 2 ^ 16 * byte_at m (a + 2) + 2 ^ 24 * byte_at m (a + 3) ->
    exists bs, rdn segs m (Z_to_bv 64 a) 4 = Some bs /\ bytes_le_to_Z bs = bv_unsigned (Z_to_bv 64 w).
  Proof.
    intros m a w Ha H4 R ->.
    destruct (rd4_bytes_at m a Ha H4 R) as (bs & Hbs & Hv). exists bs. split; [exact Hbs|].
    rewrite Hv. pose proof (byte_at_range m a). pose proof (byte_at_range m (a + 1)).
    pose proof (byte_at_range m (a + 2)). pose proof (byte_at_range m (a + 3)).
    rewrite u64_lit by lia. reflexivity.
  Qed.
End BYTES.

Arguments byte_at segs m a : simpl never.
