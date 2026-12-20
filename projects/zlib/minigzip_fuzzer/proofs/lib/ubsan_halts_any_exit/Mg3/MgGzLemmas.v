(** * Mg3.MgGzLemmas — list and handle lemmas for the gz write model's buffers (       , minigzip S3, 2026-11-03)

    [in_avail] after [in_advance]; [out]'s pending bytes after [out_put]; [lput]'s length; and [gcore], the handle's
    fields the write loops do not touch (each setter they use keeps it). NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgWLoop.
Import ListNotations.
Open Scope Z_scope.

Section L.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).

Definition src_off (g : G) : Z := match s_src (g_strm g) with SrcIn off => off | SrcUser _ off => off end.

Lemma skipn_lsub : forall l off n k, 0 <= off -> 0 <= k ->
  skipn (Z.to_nat k) (lsub l off n) = lsub l (off + k) (n - k).
Proof.
  intros l off n k H0 Hk. unfold lsub. rewrite skipn_firstn_comm, skipn_skipn.
  f_equal; [lia| f_equal; lia].
Qed.

Lemma in_avail_advance : forall (g : G) k, 0 <= src_off g -> 0 <= k ->
  in_avail (in_advance k g) = skipn (Z.to_nat k) (in_avail g).
Proof.
  intros g k Ho Hk. unfold in_avail, in_advance, src_off in *.
  destruct (s_src (g_strm g)) as [off|bs off]; cbn; rewrite skipn_lsub by lia; reflexivity.
Qed.

Lemma zlen_lput : forall l off bs, 0 <= off -> off + zlen bs <= zlen l -> zlen (lput l off bs) = zlen l.
Proof.
  intros l off bs H0 H1. unfold lput, zlen in *. rewrite !length_app, length_firstn, length_skipn. lia.
Qed.

Lemma lsub_lput_end : forall l off n bs, 0 <= off -> 0 <= n -> off + n + zlen bs <= zlen l ->
  lsub (lput l (off + n) bs) off (n + zlen bs) = lsub l off n ++ bs.
Proof.
  intros l off n bs H0 Hn Hl. unfold lsub, lput.
  assert (E1 : Z.to_nat (off + n) = (Z.to_nat off + Z.to_nat n)%nat) by lia.
  assert (E2 : Z.to_nat (n + zlen bs) = (Z.to_nat n + length bs)%nat) by (unfold zlen; lia).
  assert (Hlen : (Z.to_nat off + Z.to_nat n + length bs <= length l)%nat) by (unfold zlen in Hl; lia).
  rewrite E1, E2. clear E1 E2.
  set (a := Z.to_nat off) in *. set (b := Z.to_nat n) in *. set (c := length bs) in *.
  rewrite skipn_app. rewrite length_firstn. replace (a - Nat.min (a + b) (length l))%nat with 0%nat by lia.
  cbn [skipn]. rewrite skipn_firstn_comm. replace (a + b - a)%nat with b by lia.
  rewrite firstn_app. rewrite length_firstn, length_skipn.
  replace (Nat.min b (length l - a)) with b by lia. replace (b + c - b)%nat with c by lia.
  rewrite firstn_firstn. replace (Nat.min (b + c) b) with b by lia. f_equal.
  rewrite firstn_app. unfold c. rewrite firstn_all, Nat.sub_diag. cbn [firstn]. apply app_nil_r.
Qed.

Definition out_pend (g : G) : list Z :=
  lsub (b_data (g_out g)) (x_next (g_x g)) (s_nout (g_strm g) - x_next (g_x g)).

Lemma out_pend_put : forall (g : G) bs,
  0 <= x_next (g_x g) <= s_nout (g_strm g) -> s_nout (g_strm g) + zlen bs <= zlen (b_data (g_out g)) ->
  out_pend (out_put bs g) = out_pend g ++ bs.
Proof.
  intros g bs Hx Hn. unfold out_pend, out_put. cbn.
  replace (s_nout (g_strm g)) with (x_next (g_x g) + (s_nout (g_strm g) - x_next (g_x g))) at 1 by lia.
  replace (s_nout (g_strm g) + zlen bs - x_next (g_x g)) with ((s_nout (g_strm g) - x_next (g_x g)) + zlen bs)
    by lia.
  apply lsub_lput_end; lia.
Qed.

Lemma src_off_advance : forall (g : G) k, src_off (in_advance k g) = src_off g + k.
Proof. intros g k. unfold src_off, in_advance. destruct (s_src (g_strm g)); reflexivity. Qed.
Lemma src_off_put : forall (g : G) bs, src_off (out_put bs g) = src_off g. Proof. reflexivity. Qed.
Lemma src_off_z : forall (g : G) v, src_off (set_z v g) = src_off g. Proof. reflexivity. Qed.
Lemma in_avail_put : forall (g : G) bs, in_avail (out_put bs g) = in_avail g. Proof. reflexivity. Qed.
Lemma in_avail_z : forall (g : G) v, in_avail (set_z v g) = in_avail g. Proof. reflexivity. Qed.
Lemma out_pend_advance : forall (g : G) k, out_pend (in_advance k g) = out_pend g. Proof. reflexivity. Qed.
Lemma out_pend_z : forall (g : G) v, out_pend (set_z v g) = out_pend g. Proof. reflexivity. Qed.

(** The input source keeps its kind (and buffer) and its end ([next_in + avail_in]). *)
Definition srckeep (g g' : G) : Prop :=
  match s_src (g_strm g), s_src (g_strm g') with
  | SrcIn o, SrcIn o' => o' + s_ain (g_strm g') = o + s_ain (g_strm g)
  | SrcUser b o, SrcUser b' o' => b' = b /\ o' + s_ain (g_strm g') = o + s_ain (g_strm g)
  | _, _ => False
  end.

Lemma srckeep_refl : forall (g g' : G), s_src (g_strm g') = s_src (g_strm g) -> s_ain (g_strm g') = s_ain (g_strm g) ->
  srckeep g g'.
Proof. intros g g' E1 E2. unfold srckeep. rewrite E1, E2. destruct (s_src (g_strm g)); [lia| split; [reflexivity| lia]]. Qed.

Lemma srckeep_trans : forall (g1 g2 g3 : G), srckeep g1 g2 -> srckeep g2 g3 -> srckeep g1 g3.
Proof.
  intros g1 g2 g3. unfold srckeep.
  destruct (s_src (g_strm g1)), (s_src (g_strm g2)), (s_src (g_strm g3)); intros H1 H2; try contradiction; try lia.
  destruct H1 as [-> H1], H2 as [-> H2]. split; [reflexivity| lia].
Qed.

Lemma srckeep_advance : forall (g : G) k, srckeep g (in_advance k g).
Proof. intros g k. unfold srckeep, in_advance. destruct (s_src (g_strm g)); cbn; [lia| split; [reflexivity| lia]]. Qed.

Lemma srckeep_put : forall (g g' : G) bs, srckeep g g' -> srckeep g (out_put bs g'). Proof. intros. exact H. Qed.
Lemma srckeep_z : forall (g g' : G) v, srckeep g g' -> srckeep g (set_z v g'). Proof. intros. exact H. Qed.

(** The fields the write loops keep. *)
Definition gcore (g : G) :=
  (g_self g, g_mode g, g_fd g, g_path g, g_size g, g_want g, g_in g, b_ptr (g_out g), g_direct g, g_how g,
   g_start g, g_eof g, g_past g, g_level g, g_strategy g, g_reset g, g_skip g, g_seek g, g_err g, g_msg g,
   x_pos (g_x g), x_have (g_x g)).

Lemma gcore_xnext : forall (g : G) v, gcore (set_xnext v g) = gcore g. Proof. reflexivity. Qed.
Lemma gcore_nout : forall (g : G) v, gcore (set_nout v g) = gcore g. Proof. reflexivity. Qed.
Lemma gcore_aout : forall (g : G) v, gcore (set_aout v g) = gcore g. Proof. reflexivity. Qed.
Lemma gcore_z : forall (g : G) v, gcore (set_z v g) = gcore g. Proof. reflexivity. Qed.
Lemma gcore_advance : forall (g : G) k, gcore (in_advance k g) = gcore g. Proof. reflexivity. Qed.
Lemma gcore_put : forall (g : G) bs, gcore (out_put bs g) = gcore g. Proof. reflexivity. Qed.

End L.
