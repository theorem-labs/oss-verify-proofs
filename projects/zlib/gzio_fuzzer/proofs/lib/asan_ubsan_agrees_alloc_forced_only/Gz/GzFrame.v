(* SPDX-License-Identifier: MIT *)
(** * Gz.GzFrame — a write inside a gz_state's head leaves the rest of the handle alone

    Most gz functions only store into the 128 bytes before the z_stream (positions, flags, the error).
    [gz_rel_head] rebuilds [GzRel.gz_rel] after such writes: the new head cells for the new model state,
    everything else carried over, because every other allocation the handle owns (and a caller's
    pending input) lies outside the state block ([gz_rel]'s disjointness).  The stream internals are
    the instance's: they survive by the instance's frame property ([zrd_frame] / [zri_frame], as
    the source's [zr_d_frame] / [zr_i_frame]). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Mem Cells Step Arr Frame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel.
Import ListNotations.
Local Open Scope Z_scope.

Section Frame.
Variable segs : list Segment.
Context {ptr DS IS : Type}.
Variable addr : ptr -> Z.
Variable zrd : bool -> (word -> option byte) -> Z -> DS -> Prop.
Variable zri : (word -> option byte) -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Local Notation fp := (fp_of addr).
Local Notation gzfp := (gz_fp addr dblocks iblocks).
Local Notation owned := (gz_owned dblocks iblocks).

(** The stream internals survive a write that misses the stream's private bytes and allocations. *)
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono segs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono segs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp (iblocks i)) ->
  zri m' S i.

(** The head of the state block. *)
Definition head_iv (g : G) : list (Z * Z) := [(addr (g_self g), addr (g_self g) + GZ_OFF_STRM)].

Lemma disj_head : forall A iv,
  A + GZ_STATE_SIZE <= fst iv \/ snd iv <= A ->
  disjoint_from [(A, A + GZ_OFF_STRM)] (fst iv) (snd iv - fst iv).
Proof. intros A iv H. cbn. unfold GZ_STATE_SIZE, GZ_OFF_STRM in *. split; [lia|exact I]. Qed.

Lemma in_fp : forall l pn, In pn l -> In (addr (fst pn), addr (fst pn) + snd pn) (fp l).
Proof. intros l pn H. apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn))). exact H. Qed.

(** Every allocation the state block points to lies outside its head. *)
Lemma owned_sep : forall g iv,
  ivs_disjoint (gzfp g) -> In iv (fp (owned g)) ->
  disjoint_from (head_iv g) (fst iv) (snd iv - fst iv).
Proof.
  intros g iv H Hin. unfold gz_fp, gz_allocs, fp_of in H. cbn [map ivs_disjoint fst snd] in H.
  destruct H as [H _]. rewrite Forall_forall in H. specialize (H iv Hin). apply disj_head. lia.
Qed.

(** Writes inside the head stay inside the handle's footprint. *)
Lemma head_sub_fp : forall g, sub_fp (head_iv g) (gzfp g).
Proof.
  intros g x Hx. unfold gz_fp, gz_allocs, fp_of in Hx. cbn [map outside fst snd] in Hx.
  destruct Hx as [H1 _]. cbn. unfold GZ_STATE_SIZE, GZ_OFF_STRM in *. split; [lia|exact I].
Qed.

Lemma in_owned_in : forall g p, g_size g <> 0 -> b_ptr (g_in g) = Some p ->
  In (p, zlen (b_data (g_in g))) (owned g).
Proof.
  intros g p Hs E. unfold gz_owned. apply in_or_app. left.
  replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hs).
  apply in_or_app. left. unfold buf_allocs. rewrite E. left. reflexivity.
Qed.

Lemma in_owned_out : forall g p, g_size g <> 0 -> b_ptr (g_out g) = Some p ->
  In (p, zlen (b_data (g_out g))) (owned g).
Proof.
  intros g p Hs E. unfold gz_owned. apply in_or_app. left.
  replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hs).
  apply in_or_app. right. unfold buf_allocs. rewrite E. left. reflexivity.
Qed.

Lemma in_owned_path : forall g, In (fst (g_path g), zlen (snd (g_path g)) + 1) (owned g).
Proof. intros g. unfold gz_owned. apply in_or_app. right. left. reflexivity. Qed.

Lemma in_owned_msg : forall g p bs, g_msg g = Some (p, bs) -> In (p, zlen bs + 1) (owned g).
Proof.
  intros g p bs E. unfold gz_owned. apply in_or_app. right. right.
  apply in_or_app. left. rewrite E. left. reflexivity.
Qed.

Lemma in_owned_z : forall g pn, In pn (z_allocs dblocks iblocks g) -> In pn (owned g).
Proof.
  intros g pn H. unfold gz_owned. apply in_or_app. right. right.
  apply in_or_app. right. exact H.
Qed.

Lemma u8arr_owned : forall g m m' p n bs,
  ivs_disjoint (gzfp g) -> In (addr p, addr p + n) (fp (owned g)) -> n = Z.of_nat (length bs) ->
  munch (head_iv g) m m' -> wmono segs m m' ->
  u8arr segs m (addr p) (gz_bytes bs) -> u8arr segs m' (addr p) (gz_bytes bs).
Proof.
  intros g m m' p n bs Hd Hin En Hmu Hwm [Hb Hw]. pose proof (owned_sep g _ Hd Hin) as D. cbn [fst snd] in D.
  split.
  - eapply bytes_at_transport; [exact Hb| exact Hmu|]. unfold gz_bytes. rewrite length_map.
    replace (Z.of_nat (length bs)) with (addr p + n - addr p) by lia. exact D.
  - eapply wr_at_transport; [exact Hw| exact Hwm].
Qed.

Lemma zlen_app1 : forall (l : list Z), zlen (l ++ [0]) = zlen l + 1.
Proof. intros l. unfold zlen. rewrite length_app. cbn [length]. lia. Qed.

(** After writes inside the head, the handle is the model's [g'] if the new head cells are [g']'s and
    [g'] differs from [g] only in fields the head holds. *)
Lemma gz_rel_head : forall m m' g g' nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2,
  rw_cells segs m (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem segs addr dblocks iblocks m g inp outp ni ->
  gz_zstate segs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gzfp g) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gzfp g) ->
  munch (head_iv g) m m' -> wmono segs m m' ->
  rw_cells segs m' (addr (g_self g))
    (gz_head (x_have (g_x g')) nxt (x_pos (g_x g')) (g_mode g') (g_fd g') (addr (fst (g_path g')))
             (g_size g') (g_want g') inp outp (g_direct g') how start eof past
             (g_level g') (g_strategy g') rst skip (g_seek g') (g_err g') (msg_addr addr g')
             (pad0_14 g' pad0) pad1) ->
  gz_fields addr g' inp outp nxt start skip ni no how eof past rst ao ->
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g ->
  g_msg g' = g_msg g -> g_strm g' = g_strm g ->
  g_size g' = g_size g -> g_mode g' = g_mode g -> g_direct g' = g_direct g ->
  gz_rel segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g)) g'.
Proof.
  intros m m' g g' nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
         Hzs Hf Hmem Hz Hdisj Hrng Hmu Hwm Hhead' Hf' Eself Ein Eout Epath Emsg Estrm Esize Emode Edirect.
  assert (Efp : gzfp g' = gzfp g).
  { unfold gz_fp, gz_allocs, gz_owned, z_allocs. rewrite Eself, Ein, Eout, Epath, Emsg, Estrm, Esize. reflexivity. }
  assert (Eol : out_live g' -> out_live g).
  { unfold out_live. rewrite Esize, Emode, Edirect. tauto. }
  assert (El : gz_live g' = gz_live g) by (eapply gz_live_fields; [exact Hf| exact Hf'| exact Emode]).
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead'|].
  split.
  { rewrite Estrm. eapply rw_cells_transport; [exact Hzs| exact Hmu| exact Hwm|].
    unfold head_iv. cbn. unfold GZ_OFF_STRM. split; [lia|exact I]. }
  split; [exact Hf'|].
  split.
  { destruct Hmem as (Hin & Hout & Huser & Hpath & Hmsg). destruct Hf as (Hfi & Hfo & _).
    split; [|split; [|split; [|split]]].
    - intros Hs. rewrite Esize in Hs. rewrite Ein. destruct (Hfi Hs) as (p & Ep & ->).
      apply (u8arr_owned g m m' p (zlen (b_data (g_in g)))); try assumption.
      + apply (in_fp (owned g) (p, zlen (b_data (g_in g)))). apply in_owned_in; [exact Hs| exact Ep].
      + unfold zlen. reflexivity.
      + apply Hin. exact Hs.
    - intros Hol. apply Eol in Hol. rewrite Eout. destruct (Hfo Hol) as (p & Ep & ->).
      apply (u8arr_owned g m m' p (zlen (b_data (g_out g)))); try assumption.
      + apply (in_fp (owned g) (p, zlen (b_data (g_out g)))). apply in_owned_out; [destruct Hol as [Hs0 _]; exact Hs0| exact Ep].
      + unfold zlen. reflexivity.
      + apply Hout. exact Hol.
    - rewrite Estrm, Efp. intros Ha. specialize (Huser Ha).
      destruct (s_src (g_strm g)) as [off|bs off]; [rewrite Ein; exact Huser|].
      destruct Huser as (ua & Eni & Hb & Hsep & Hbnd). exists ua. split; [exact Eni|].
      split; [| split; [exact Hsep| exact Hbnd]].
      pose proof Hsep as Hs0. unfold gz_fp, gz_allocs, fp_of in Hs0. cbn [map] in Hs0.
      apply Forall_inv in Hs0. cbn [fst snd] in Hs0.
      eapply bytes_at_transport; [exact Hb| exact Hmu|]. unfold head_iv. cbn.
      unfold gz_bytes, zlen in *. rewrite length_map. unfold GZ_STATE_SIZE, GZ_OFF_STRM in *.
      split; [lia|exact I].
    - rewrite Epath. apply (u8arr_owned g m m' (fst (g_path g)) (zlen (snd (g_path g)) + 1)); try assumption.
      + apply (in_fp (owned g) (fst (g_path g), zlen (snd (g_path g)) + 1)). apply in_owned_path.
      + rewrite <- zlen_app1. reflexivity.
    - intros p bs Em. rewrite Emsg in Em. apply (u8arr_owned g m m' p (zlen bs + 1)); try assumption.
      + apply (in_fp (owned g) (p, zlen bs + 1)). apply (in_owned_msg g p bs Em).
      + rewrite <- zlen_app1. reflexivity.
      + apply (Hmsg p bs Em). }
  split.
  { unfold gz_zstate in Hz |- *. rewrite Estrm.
    assert (Hz_sep : forall l, (forall pn, In pn l -> In pn (z_allocs dblocks iblocks g)) ->
              Forall (fun iv => disjoint_from (head_iv g) (fst iv) (snd iv - fst iv)) (fp l)).
    { intros l Hl. apply Forall_forall. intros iv Hiv. apply (owned_sep g iv Hdisj).
      unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
      apply in_fp. apply in_owned_z. apply Hl. exact Hpn. }
    destruct (s_z (g_strm g)) as [|d|i] eqn:Ez.
    - destruct Hz as [j Hj]. exists j. eapply rw_cells_transport; [exact Hj| exact Hmu| exact Hwm|].
      unfold head_iv. cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB. split; [lia|exact I].
    - destruct Hz as (Hd & Eti & Eto). split; [|split; assumption]. rewrite El.
      eapply zrd_frame; [exact Hd| exact Hmu| exact Hwm| |].
      + unfold head_iv. cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE. split; [lia|exact I].
      + apply Hz_sep. intros pn Hpn. unfold z_allocs. rewrite Ez. exact Hpn.
    - destruct Hz as (Hi & Eti & Eto). split; [|split; assumption].
      eapply zri_frame; [exact Hi| exact Hmu| exact Hwm| |].
      + unfold head_iv. cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE. split; [lia|exact I].
      + apply Hz_sep. intros pn Hpn. unfold z_allocs. rewrite Ez. exact Hpn. }
  rewrite Efp. split; assumption.
Qed.

End Frame.
