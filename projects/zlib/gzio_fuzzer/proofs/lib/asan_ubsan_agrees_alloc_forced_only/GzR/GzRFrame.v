(* SPDX-License-Identifier: MIT *)
(** * GzR.GzRFrame — writes inside a gz_state's first 176 bytes (head and the z_stream's public part)

    [Gz.GzFrame.gz_rel_head] rebuilds [GzRel.gz_rel] after writes in the 128-byte head; the read side
    also writes the z_stream's public fields (gz_avail: [next_in], [avail_in]; gz_look: [next_in],
    [avail_in] before inflateInit2).  [gz_rel_hz] is the same rebuild for writes anywhere in the first
    176 bytes, with the new head and stream-head cells given, for a model state whose input is empty
    afterwards ([avail_in = 0]) and whose other parts are unchanged. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Mem Cells Step Arr Frame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel GzFrame GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
Import ListNotations.
Local Open Scope Z_scope.

Section RFrame.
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

Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono segs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono segs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp (iblocks i)) ->
  zri m' S i.

(** The head and the z_stream's public part. *)
Definition hz_iv (g : G) : list (Z * Z) := [(addr (g_self g), addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB)].

Lemma disj_hz : forall A iv,
  A + GZ_STATE_SIZE <= fst iv \/ snd iv <= A ->
  disjoint_from [(A, A + GZ_OFF_STRM + ZSTREAM_PUB)] (fst iv) (snd iv - fst iv).
Proof. intros A iv H. cbn. unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_PUB in *. split; [lia|exact I]. Qed.

Lemma owned_sep_hz : forall g iv,
  ivs_disjoint (gzfp g) -> In iv (fp (owned g)) ->
  disjoint_from (hz_iv g) (fst iv) (snd iv - fst iv).
Proof.
  intros g iv H Hin. unfold gz_fp, gz_allocs, fp_of in H. cbn [map ivs_disjoint fst snd] in H.
  destruct H as [H _]. rewrite Forall_forall in H. specialize (H iv Hin). apply disj_hz. lia.
Qed.

Lemma u8arr_owned_hz : forall g m m' p n bs,
  ivs_disjoint (gzfp g) -> In (addr p, addr p + n) (fp (owned g)) -> n = Z.of_nat (length bs) ->
  munch (hz_iv g) m m' -> wmono segs m m' ->
  u8arr segs m (addr p) (gz_bytes bs) -> u8arr segs m' (addr p) (gz_bytes bs).
Proof.
  intros g m m' p n bs Hd Hin En Hmu Hwm [Hb Hw]. pose proof (owned_sep_hz g _ Hd Hin) as D. cbn [fst snd] in D.
  split.
  - eapply bytes_at_transport; [exact Hb| exact Hmu|]. unfold gz_bytes. rewrite length_map.
    replace (Z.of_nat (length bs)) with (addr p + n - addr p) by lia. exact D.
  - eapply wr_at_transport; [exact Hw| exact Hwm].
Qed.

(** After writes inside the first 176 bytes, the handle is the model's [g'] if the new head and
    stream-head cells are [g']'s, its input is empty, and [g'] differs from [g] only in fields those
    cells hold (the old head's scalars, eof among them, are free). *)
Lemma gz_rel_hz : forall m m' g g' nxt inp outp start skip ni ni' no ti to how eof past rst ao pad0 pad1 p1 p2
                         nxt0 start0 skip0 no0 how0 eof0 past0 rst0 ao0,
  gz_fields addr g inp outp nxt0 start0 skip0 ni no0 how0 eof0 past0 rst0 ao0 ->
  gz_mem segs addr dblocks iblocks m g inp outp ni ->
  gz_zstate segs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gzfp g) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gzfp g) ->
  munch (hz_iv g) m m' -> wmono segs m m' ->
  rw_cells segs m' (addr (g_self g))
    (gz_head (x_have (g_x g')) nxt (x_pos (g_x g')) (g_mode g') (g_fd g') (addr (fst (g_path g')))
             (g_size g') (g_want g') inp outp (g_direct g') how start eof past
             (g_level g') (g_strategy g') rst skip (g_seek g') (g_err g') (msg_addr addr g')
             (pad0_14 g' pad0) pad1) ->
  rw_cells segs m' (addr (g_self g) + GZ_OFF_STRM) (zs_head ni' (s_ain (g_strm g')) ti no ao to p1 p2) ->
  gz_fields addr g' inp outp nxt start skip ni' no how eof past rst ao ->
  s_ain (g_strm g') = 0 ->
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g ->
  g_msg g' = g_msg g -> s_z (g_strm g') = s_z (g_strm g) ->
  g_size g' = g_size g -> g_mode g' = g_mode g -> g_direct g' = g_direct g ->
  gz_live g' = gz_live g ->
  gz_rel segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g)) g'.
Proof.
  intros m m' g g' nxt inp outp start skip ni ni' no ti to how eof past rst ao pad0 pad1 p1 p2
         nxt0 start0 skip0 no0 how0 eof0 past0 rst0 ao0
         Hf Hmem Hz Hdisj Hrng Hmu Hwm Hhead' Hzs' Hf' Ea Eself Ein Eout Epath Emsg Ez Esize Emode Edirect Elive.
  assert (Efp : gzfp g' = gzfp g).
  { unfold gz_fp, gz_allocs, gz_owned, z_allocs. rewrite Eself, Ein, Eout, Epath, Emsg, Ez, Esize. reflexivity. }
  assert (Eol : out_live g' -> out_live g).
  { unfold out_live. rewrite Esize, Emode, Edirect. tauto. }
  exists nxt, inp, outp, start, skip, ni', no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead'|].
  split; [exact Hzs'|].
  split; [exact Hf'|].
  split.
  { destruct Hmem as (Hin & Hout & Huser & Hpath & Hmsg). destruct Hf as (Hfi & Hfo & _).
    split; [|split; [|split; [|split]]].
    - intros Hs. rewrite Esize in Hs. rewrite Ein. destruct (Hfi Hs) as (p & Ep & ->).
      apply (u8arr_owned_hz g m m' p (zlen (b_data (g_in g)))); try assumption.
      + apply (in_fp addr (owned g) (p, zlen (b_data (g_in g)))). apply in_owned_in; [exact Hs| exact Ep].
      + unfold zlen. reflexivity.
      + apply Hin. exact Hs.
    - intros Hol. apply Eol in Hol. rewrite Eout. destruct (Hfo Hol) as (p & Ep & ->).
      apply (u8arr_owned_hz g m m' p (zlen (b_data (g_out g)))); try assumption.
      + apply (in_fp addr (owned g) (p, zlen (b_data (g_out g)))). apply in_owned_out; [exact (proj1 Hol)| exact Ep].
      + unfold zlen. reflexivity.
      + apply Hout. exact Hol.
    - rewrite Ea. intros Hc. exfalso. apply Hc. reflexivity.
    - rewrite Epath. apply (u8arr_owned_hz g m m' (fst (g_path g)) (zlen (snd (g_path g)) + 1)); try assumption.
      + apply (in_fp addr (owned g) (fst (g_path g), zlen (snd (g_path g)) + 1)). apply in_owned_path.
      + rewrite <- zlen_app1. reflexivity.
    - intros p bs Em. rewrite Emsg in Em. apply (u8arr_owned_hz g m m' p (zlen bs + 1)); try assumption.
      + apply (in_fp addr (owned g) (p, zlen bs + 1)). apply (in_owned_msg dblocks iblocks g p bs Em).
      + rewrite <- zlen_app1. reflexivity.
      + apply (Hmsg p bs Em). }
  split.
  { unfold gz_zstate in Hz |- *. rewrite Ez.
    assert (Hz_sep : forall l, (forall pn, In pn l -> In pn (z_allocs dblocks iblocks g)) ->
              Forall (fun iv => disjoint_from (hz_iv g) (fst iv) (snd iv - fst iv)) (fp l)).
    { intros l Hl. apply Forall_forall. intros iv Hiv. apply (owned_sep_hz g iv Hdisj).
      unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
      apply in_fp. apply in_owned_z. apply Hl. exact Hpn. }
    destruct (s_z (g_strm g)) as [|d|i] eqn:Ezz.
    - destruct Hz as [j Hj]. exists j. eapply rw_cells_transport; [exact Hj| exact Hmu| exact Hwm|].
      unfold hz_iv. cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB. split; [lia|exact I].
    - destruct Hz as (Hd & Eti & Eto). split; [|split; assumption]. rewrite Elive.
      eapply zrd_frame; [exact Hd| exact Hmu| exact Hwm| |].
      + unfold hz_iv. cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE. split; [lia|exact I].
      + apply Hz_sep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn.
    - destruct Hz as (Hi & Eti & Eto). split; [|split; assumption].
      eapply zri_frame; [exact Hi| exact Hmu| exact Hwm| |].
      + unfold hz_iv. cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE. split; [lia|exact I].
      + apply Hz_sep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn. }
  rewrite Efp. split; assumption.
Qed.

(** A sub-interval of an interval [W] misses is missed too. *)
Lemma disj_sub : forall W a n a' n', disjoint_from W a n -> a <= a' -> a' + n' <= a + n -> 0 <= n' -> disjoint_from W a' n'.
Proof.
  induction W as [|[lo hi] W IH]; cbn; intros a n a' n' H H1 H2 H3; [exact I|].
  destruct H as [H4 H5]. split; [lia| eapply IH; eassumption].
Qed.

Lemma in_gzfp_owned : forall g iv, In iv (fp (owned g)) -> In iv (gzfp g).
Proof. intros g iv H. unfold gz_fp, gz_allocs, fp_of. cbn [map]. right. exact H. Qed.

Lemma in_gzfp_self : forall g, In (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) (gzfp g).
Proof. intros g. unfold gz_fp, gz_allocs, fp_of. cbn [map fst snd]. left. reflexivity. Qed.

(** Writes that miss everything the handle owns leave it alone (no caller input pending: any input is in
    [in], GzContracts.src_ok). *)
Lemma gz_rel_away_src : forall m m' A g W,
  gz_rel segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m A g -> A = addr (g_self g) ->
  (s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) -> munch W m m' -> wmono segs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (gzfp g) ->
  gz_rel segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' A g.
Proof.
  intros m m' A g W Hrel EA Hsrc Hmu Hwm HW.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 & p1 & p2
                    & Hhead & Hzs & Hf & Hmem & Hz & Hdisj & Hrng).
  rewrite Forall_forall in HW.
  pose proof (HW _ (in_gzfp_self g)) as Hself. cbn [fst snd] in Hself. rewrite <- EA in Hself.
  replace (A + GZ_STATE_SIZE - A) with GZ_STATE_SIZE in Hself by lia. unfold GZ_STATE_SIZE in Hself.
  assert (Hown : forall p n bs, In (addr p, addr p + n) (fp (owned g)) -> n = Z.of_nat (length bs) ->
            u8arr segs m (addr p) (gz_bytes bs) -> u8arr segs m' (addr p) (gz_bytes bs)).
  { intros p n bs Hin En [Hb Hw]. pose proof (HW _ (in_gzfp_owned g _ Hin)) as D. cbn [fst snd] in D. split.
    - eapply bytes_at_transport; [exact Hb| exact Hmu|]. unfold gz_bytes. rewrite length_map.
      replace (Z.of_nat (length bs)) with (addr p + n - addr p) by lia. exact D.
    - eapply wr_at_transport; [exact Hw| exact Hwm]. }
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split. { eapply rw_cells_transport; [exact Hhead| exact Hmu| exact Hwm|]. rewrite gz_head_size.
           eapply disj_sub; [exact Hself| lia| lia| lia]. }
  split. { eapply rw_cells_transport; [exact Hzs| exact Hmu| exact Hwm|]. rewrite zs_head_size.
           unfold GZ_OFF_STRM, ZSTREAM_PUB. eapply disj_sub; [exact Hself| lia| cbn; lia| cbn; lia]. }
  split; [exact Hf|].
  split.
  { destruct Hmem as (Hin & Hout & Huser & Hpath & Hmsg). destruct Hf as (Hfi & Hfo & _).
    split; [|split; [|split; [|split]]].
    - intros Hs. destruct (Hfi Hs) as (p & Ep & ->).
      apply (Hown p (zlen (b_data (g_in g)))); [| unfold zlen; reflexivity| apply Hin; exact Hs].
      apply (in_fp addr (owned g) (p, zlen (b_data (g_in g)))). apply in_owned_in; [exact Hs| exact Ep].
    - intros Hol. destruct (Hfo Hol) as (p & Ep & ->).
      apply (Hown p (zlen (b_data (g_out g)))); [| unfold zlen; reflexivity| apply Hout; exact Hol].
      apply (in_fp addr (owned g) (p, zlen (b_data (g_out g)))). apply in_owned_out; [exact (proj1 Hol)| exact Ep].
    - intros Ha. destruct (Hsrc Ha) as [off Eoff]. specialize (Huser Ha). rewrite Eoff in Huser |- *. exact Huser.
    - apply (Hown (fst (g_path g)) (zlen (snd (g_path g)) + 1)); [| rewrite <- zlen_app1; reflexivity| exact Hpath].
      apply (in_fp addr (owned g) (fst (g_path g), zlen (snd (g_path g)) + 1)). apply in_owned_path.
    - intros p bs Em. apply (Hown p (zlen bs + 1)); [| rewrite <- zlen_app1; reflexivity| apply (Hmsg p bs Em)].
      apply (in_fp addr (owned g) (p, zlen bs + 1)). apply (in_owned_msg dblocks iblocks g p bs Em). }
  split.
  { unfold gz_zstate in Hz |- *.
    assert (Hz_sep : forall l, (forall pn, In pn l -> In pn (z_allocs dblocks iblocks g)) ->
              Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp l)).
    { intros l Hl. apply Forall_forall. intros iv Hiv. apply HW. apply in_gzfp_owned.
      unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
      apply in_fp. apply in_owned_z. apply Hl. exact Hpn. }
    destruct (s_z (g_strm g)) as [|d|i] eqn:Ezz.
    - destruct Hz as [j Hj]. exists j. eapply rw_cells_transport; [exact Hj| exact Hmu| exact Hwm|].
      cbn [cells_size csize]. unfold GZ_OFF_STRM, ZSTREAM_PUB. eapply disj_sub; [exact Hself| lia| cbn; lia| cbn; lia].
    - destruct Hz as (Hd & Eti & Eto). split; [|split; assumption].
      eapply zrd_frame; [exact Hd| exact Hmu| exact Hwm| |].
      + unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE. eapply disj_sub; [exact Hself| lia| lia| lia].
      + apply Hz_sep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn.
    - destruct Hz as (Hi & Eti & Eto). split; [|split; assumption].
      eapply zri_frame; [exact Hi| exact Hmu| exact Hwm| |].
      + unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE. eapply disj_sub; [exact Hself| lia| lia| lia].
      + apply Hz_sep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn. }
  split; assumption.
Qed.

Lemma gz_rel_away : forall m m' A g W,
  gz_rel segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m A g -> A = addr (g_self g) ->
  s_ain (g_strm g) = 0 -> munch W m m' -> wmono segs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (gzfp g) ->
  gz_rel segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' A g.
Proof.
  intros m m' A g W Hrel EA Ea. apply (gz_rel_away_src m m' A g W Hrel EA).
  intros Hc. exfalso. exact (Hc Ea).
Qed.

(* ------------------------------------------------------------------------- *)
(* The parts of [gz_rel], one by one, across writes that miss them or keep them *)
(* ------------------------------------------------------------------------- *)

Lemma gzm_away : forall m m' g inp outp nxt start skip ni no how eof past rst ao W,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem segs addr dblocks iblocks m g inp outp ni -> s_ain (g_strm g) = 0 ->
  munch W m m' -> wmono segs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (gzfp g) ->
  gz_mem segs addr dblocks iblocks m' g inp outp ni.
Proof.
  intros m m' g inp outp nxt start skip ni no how eof past rst ao W Hf Hmem Ea Hmu Hwm HW.
  rewrite Forall_forall in HW.
  assert (Hown : forall p n bs, In (addr p, addr p + n) (fp (owned g)) -> n = Z.of_nat (length bs) ->
            u8arr segs m (addr p) (gz_bytes bs) -> u8arr segs m' (addr p) (gz_bytes bs)).
  { intros p n bs Hin En [Hb Hw]. pose proof (HW _ (in_gzfp_owned g _ Hin)) as D. cbn [fst snd] in D. split.
    - eapply bytes_at_transport; [exact Hb| exact Hmu|]. unfold gz_bytes. rewrite length_map.
      replace (Z.of_nat (length bs)) with (addr p + n - addr p) by lia. exact D.
    - eapply wr_at_transport; [exact Hw| exact Hwm]. }
  destruct Hmem as (Hin & Hout & Huser & Hpath & Hmsg). destruct Hf as (Hfi & Hfo & _).
  split; [|split; [|split; [|split]]].
  - intros Hs. destruct (Hfi Hs) as (p & Ep & ->).
    apply (Hown p (zlen (b_data (g_in g)))); [| unfold zlen; reflexivity| apply Hin; exact Hs].
    apply (in_fp addr (owned g) (p, zlen (b_data (g_in g)))). apply in_owned_in; [exact Hs| exact Ep].
  - intros Hol. destruct (Hfo Hol) as (p & Ep & ->).
    apply (Hown p (zlen (b_data (g_out g)))); [| unfold zlen; reflexivity| apply Hout; exact Hol].
    apply (in_fp addr (owned g) (p, zlen (b_data (g_out g)))). apply in_owned_out; [exact (proj1 Hol)| exact Ep].
  - rewrite Ea. intros Hc. exfalso. apply Hc. reflexivity.
  - apply (Hown (fst (g_path g)) (zlen (snd (g_path g)) + 1)); [| rewrite <- zlen_app1; reflexivity| exact Hpath].
    apply (in_fp addr (owned g) (fst (g_path g), zlen (snd (g_path g)) + 1)). apply in_owned_path.
  - intros p bs Em. apply (Hown p (zlen bs + 1)); [| rewrite <- zlen_app1; reflexivity| apply (Hmsg p bs Em)].
    apply (in_fp addr (owned g) (p, zlen bs + 1)). apply (in_owned_msg dblocks iblocks g p bs Em).
Qed.

Lemma gzz_away : forall m m' g ti to W,
  gz_zstate segs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  munch W m m' -> wmono segs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (gzfp g) ->
  gz_zstate segs zrd zri d_tin d_tout i_tin i_tout m' (addr (g_self g) + GZ_OFF_STRM) g ti to.
Proof.
  intros m m' g ti to W Hz Hmu Hwm HW. rewrite Forall_forall in HW.
  pose proof (HW _ (in_gzfp_self g)) as Hself. cbn [fst snd] in Hself.
  replace (addr (g_self g) + GZ_STATE_SIZE - addr (g_self g)) with GZ_STATE_SIZE in Hself by lia. unfold GZ_STATE_SIZE in Hself.
  unfold gz_zstate in Hz |- *.
  assert (Hz_sep : forall l, (forall pn, In pn l -> In pn (z_allocs dblocks iblocks g)) ->
            Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp l)).
  { intros l Hl. apply Forall_forall. intros iv Hiv. apply HW. apply in_gzfp_owned.
    unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
    apply in_fp. apply in_owned_z. apply Hl. exact Hpn. }
  destruct (s_z (g_strm g)) as [|d|i] eqn:Ezz.
  - destruct Hz as [j Hj]. exists j. eapply rw_cells_transport; [exact Hj| exact Hmu| exact Hwm|].
    cbn [cells_size csize]. unfold GZ_OFF_STRM, ZSTREAM_PUB. eapply disj_sub; [exact Hself| lia| cbn; lia| cbn; lia].
  - destruct Hz as (Hd & Eti & Eto). split; [|split; assumption].
    eapply zrd_frame; [exact Hd| exact Hmu| exact Hwm| |].
    + unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE. eapply disj_sub; [exact Hself| lia| lia| lia].
    + apply Hz_sep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn.
  - destruct Hz as (Hi & Eti & Eto). split; [|split; assumption].
    eapply zri_frame; [exact Hi| exact Hmu| exact Hwm| |].
    + unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE. eapply disj_sub; [exact Hself| lia| lia| lia].
    + apply Hz_sep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn.
Qed.

(* ------------------------------------------------------------------------- *)
(* Across a call: what the callee keeps ([GzContracts.keeps]) of the handle   *)
(* ------------------------------------------------------------------------- *)

(** The stream internals survive where memory is kept (unchanged, still writable) over the stream's
    private bytes and allocations: [zrd_frame] / [zri_frame] for a callee, whose contract gives
    [keeps], not [munch]. *)
Hypothesis zrd_keeps : forall b m m' S d, zrd b m S d ->
  keeps segs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp (dblocks d)) m m' -> zrd b m' S d.
Hypothesis zri_keeps : forall m m' S i, zri m S i ->
  keeps segs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp (iblocks i)) m m' -> zri m' S i.

Lemma outside_in : forall W x a b, outside W x -> In (a, b) W -> ~ (a <= x < b).
Proof.
  induction W as [|[c d] W IH]; cbn; intros x a b Ho Hin; [contradiction|].
  destruct Ho as [H1 H2]. destruct Hin as [E|Hin]; [injection E as -> ->; exact H1| exact (IH _ _ _ H2 Hin)].
Qed.

Lemma outside_incl : forall W W' x, (forall iv, In iv W -> In iv W') -> outside W' x -> outside W x.
Proof.
  induction W as [|[a b] W IH]; cbn; intros W' x Hs Ho; [exact I|]. split.
  - exact (outside_in W' x a b Ho (Hs _ (or_introl eq_refl))).
  - apply (IH W'); [intros iv Hiv; apply Hs; right; exact Hiv| exact Ho].
Qed.

(** What a handle's stream owns, kept. *)
Lemma keeps_zpart : forall m m' g S l, keeps segs (gzfp g) m m' -> S = addr (g_self g) + GZ_OFF_STRM ->
  (forall pn, In pn l -> In pn (z_allocs dblocks iblocks g)) ->
  keeps segs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp l) m m'.
Proof.
  intros m m' g S l HK ES Hl. eapply keeps_sub; [exact HK|]. intros x Hx Ho. apply Hx. clear Hx.
  cbn [outside]. split.
  - pose proof (outside_in _ _ _ _ Ho (in_gzfp_self g)) as H. subst S.
    unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE in *. lia.
  - eapply outside_incl; [|exact Ho]. intros iv Hiv. apply in_gzfp_owned.
    unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
    apply in_fp. apply in_owned_z. apply Hl. exact Hpn.
Qed.

Lemma gzm_keeps : forall m m' g inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem segs addr dblocks iblocks m g inp outp ni -> s_ain (g_strm g) = 0 ->
  keeps segs (gzfp g) m m' ->
  gz_mem segs addr dblocks iblocks m' g inp outp ni.
Proof.
  intros m m' g inp outp nxt start skip ni no how eof past rst ao Hf Hmem Ea HK.
  assert (Hown : forall p n bs, In (addr p, addr p + n) (fp (owned g)) -> n = Z.of_nat (length bs) ->
            u8arr segs m (addr p) (gz_bytes bs) -> u8arr segs m' (addr p) (gz_bytes bs)).
  { intros p n bs Hin En Hu. eapply u8arr_agree; [exact Hu|].
    eapply keeps_agree_iv; [exact HK| apply in_gzfp_owned; exact Hin| lia|].
    unfold gz_bytes. rewrite length_map. lia. }
  destruct Hmem as (Hin & Hout & Huser & Hpath & Hmsg). destruct Hf as (Hfi & Hfo & _).
  split; [|split; [|split; [|split]]].
  - intros Hs. destruct (Hfi Hs) as (p & Ep & ->).
    apply (Hown p (zlen (b_data (g_in g)))); [| unfold zlen; reflexivity| apply Hin; exact Hs].
    apply (in_fp addr (owned g) (p, zlen (b_data (g_in g)))). apply in_owned_in; [exact Hs| exact Ep].
  - intros Hol. destruct (Hfo Hol) as (p & Ep & ->).
    apply (Hown p (zlen (b_data (g_out g)))); [| unfold zlen; reflexivity| apply Hout; exact Hol].
    apply (in_fp addr (owned g) (p, zlen (b_data (g_out g)))). apply in_owned_out; [exact (proj1 Hol)| exact Ep].
  - rewrite Ea. intros Hc. exfalso. apply Hc. reflexivity.
  - apply (Hown (fst (g_path g)) (zlen (snd (g_path g)) + 1)); [| rewrite <- zlen_app1; reflexivity| exact Hpath].
    apply (in_fp addr (owned g) (fst (g_path g), zlen (snd (g_path g)) + 1)). apply in_owned_path.
  - intros p bs Em. apply (Hown p (zlen bs + 1)); [| rewrite <- zlen_app1; reflexivity| apply (Hmsg p bs Em)].
    apply (in_fp addr (owned g) (p, zlen bs + 1)). apply (in_owned_msg dblocks iblocks g p bs Em).
Qed.

Lemma gzz_keeps : forall m m' g ti to,
  gz_zstate segs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  keeps segs (gzfp g) m m' ->
  gz_zstate segs zrd zri d_tin d_tout i_tin i_tout m' (addr (g_self g) + GZ_OFF_STRM) g ti to.
Proof.
  intros m m' g ti to Hz HK. unfold gz_zstate in Hz |- *.
  destruct (s_z (g_strm g)) as [|d|i] eqn:Ezz.
  - destruct Hz as [j Hj]. exists j. eapply rw_cells_agree; [exact Hj|].
    eapply keeps_agree_iv; [exact HK| apply in_gzfp_self| unfold GZ_OFF_STRM, ZSTREAM_PUB; lia|].
    cbn [cells_size csize]. unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_PUB. lia.
  - destruct Hz as (Hd & Eti & Eto). split; [|split; assumption].
    eapply zrd_keeps; [exact Hd|]. apply (keeps_zpart m m' g); [exact HK| reflexivity|].
    intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn.
  - destruct Hz as (Hi & Eti & Eto). split; [|split; assumption].
    eapply zri_keeps; [exact Hi|]. apply (keeps_zpart m m' g); [exact HK| reflexivity|].
    intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn.
Qed.

End RFrame.
