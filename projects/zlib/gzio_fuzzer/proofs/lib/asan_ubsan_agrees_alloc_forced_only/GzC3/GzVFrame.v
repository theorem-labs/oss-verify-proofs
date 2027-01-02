(* SPDX-License-Identifier: MIT *)
(** * GzC3.GzVFrame — writes in a gz_state's first 176 bytes and in its [in] buffer (c3, gzvprintf)

    gzvprintf writes the head ([seek], [x.pos]), the z_stream's public part ([next_in], [avail_in]) and the
    bytes of [in] (the printf text; memmove).  [gz_rel_hzin_c3] rebuilds [GzRel.gz_rel] after such writes,
    with the new head and stream-head cells and the new [in] bytes given: GzR.GzRFrame's [gz_rel_hz] with
    [in] written too and input possibly pending (in [in]). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Mem Cells Step Arr Frame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel GzFrame GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
Import ListNotations.
Local Open Scope Z_scope.

Lemma disj_app_c3 : forall W1 W2 a n, disjoint_from (W1 ++ W2) a n <-> disjoint_from W1 a n /\ disjoint_from W2 a n.
Proof.
  induction W1 as [|[lo hi] W1 IH]; intros W2 a n; cbn; [tauto|]. rewrite IH. tauto.
Qed.

Section VFrame.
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

Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono segs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono segs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp (iblocks i)) ->
  zri m' S i.

(** The handle's allocations after [in]: [out], the path, the message, the stream's. *)
Definition rest_allocs (g : G) : list (ptr * Z) :=
  buf_allocs (g_out g) ++ (fst (g_path g), zlen (snd (g_path g)) + 1)
  :: (match g_msg g with Some (p, bs) => [(p, zlen bs + 1)] | None => [] end) ++ z_allocs dblocks iblocks g.

Lemma owned_split_c3 : forall g p, g_size g <> 0 -> b_ptr (g_in g) = Some p ->
  gz_owned dblocks iblocks g = (p, zlen (b_data (g_in g))) :: rest_allocs g.
Proof.
  intros g p Hs Ep. unfold gz_owned, rest_allocs. replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hs).
  unfold buf_allocs at 1. rewrite Ep. reflexivity.
Qed.

(** Every allocation after [in] misses the first 176 bytes and [in]. *)
Lemma rest_sep_c3 : forall g p iv, g_size g <> 0 -> b_ptr (g_in g) = Some p ->
  ivs_disjoint (gzfp g) -> In iv (fp (rest_allocs g)) ->
  disjoint_from [(addr (g_self g), addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB);
                 (addr p, addr p + zlen (b_data (g_in g)))] (fst iv) (snd iv - fst iv).
Proof.
  intros g p iv Hs Ep Hd Hin. unfold gz_fp, gz_allocs, fp_of in Hd. rewrite (owned_split_c3 g p Hs Ep) in Hd.
  cbn [map ivs_disjoint fst snd] in Hd. destruct Hd as [H1 [H2 _]].
  rewrite Forall_forall in H1, H2.
  assert (Hin' : In iv (map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) ((p, zlen (b_data (g_in g))) :: rest_allocs g)))
    by (right; exact Hin).
  specialize (H1 iv Hin'). specialize (H2 iv Hin). cbn [fst snd] in H1, H2.
  cbn. unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_PUB in *. split; [lia|]. split; [lia|exact I].
Qed.

Lemma u8arr_rest_c3 : forall g p m m' q n bs,
  g_size g <> 0 -> b_ptr (g_in g) = Some p -> ivs_disjoint (gzfp g) ->
  In (q, n) (rest_allocs g) -> n = Z.of_nat (length bs) ->
  munch [(addr (g_self g), addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB); (addr p, addr p + zlen (b_data (g_in g)))] m m' ->
  wmono segs m m' -> u8arr segs m (addr q) (gz_bytes bs) -> u8arr segs m' (addr q) (gz_bytes bs).
Proof.
  intros g p m m' q n bs Hs Ep Hd Hin En Hmu Hwm Hu.
  pose proof (rest_sep_c3 g p _ Hs Ep Hd (in_fp addr _ _ Hin)) as D. cbn [fst snd] in D.
  eapply u8arr_transport; [exact Hu | exact Hmu | exact Hwm |]. unfold gz_bytes. rewrite length_map.
  replace (Z.of_nat (length bs)) with (addr q + n - addr q) by lia. exact D.
Qed.

(** After writes inside the first 176 bytes and inside [in] (allocated), the handle is the model's [g']
    if the new head and stream-head cells are [g']'s, [in] holds [g']'s bytes (as many as [g]'s), its
    pending input is in [in], and [g'] differs from [g] only in fields those cells hold and [in]'s bytes. *)
Lemma gz_rel_hzin_c3 : forall m m' g g' nxt inp outp start skip ni ni' no ti to how eof past rst ao pad0 pad1 p1 p2
                              nxt0 start0 skip0 no0 how0 eof0 past0 rst0 ao0,
  g_size g <> 0 ->
  gz_fields addr g inp outp nxt0 start0 skip0 ni no0 how0 eof0 past0 rst0 ao0 ->
  gz_mem segs addr dblocks iblocks m g inp outp ni ->
  gz_zstate segs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gzfp g) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gzfp g) ->
  munch [(addr (g_self g), addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB); (inp, inp + zlen (b_data (g_in g)))] m m' ->
  wmono segs m m' ->
  rw_cells segs m' (addr (g_self g))
    (gz_head (x_have (g_x g')) nxt (x_pos (g_x g')) (g_mode g') (g_fd g') (addr (fst (g_path g')))
             (g_size g') (g_want g') inp outp (g_direct g') how start eof past
             (g_level g') (g_strategy g') rst skip (g_seek g') (g_err g') (msg_addr addr g')
             (pad0_14 g' pad0) pad1) ->
  rw_cells segs m' (addr (g_self g) + GZ_OFF_STRM) (zs_head ni' (s_ain (g_strm g')) ti no ao to p1 p2) ->
  gz_fields addr g' inp outp nxt start skip ni' no how eof past rst ao ->
  u8arr segs m' inp (gz_bytes (b_data (g_in g'))) ->
  (s_ain (g_strm g') <> 0 -> exists off, s_src (g_strm g') = SrcIn off /\ 0 <= off /\ off + s_ain (g_strm g') <= zlen (b_data (g_in g'))) ->
  g_self g' = g_self g -> b_ptr (g_in g') = b_ptr (g_in g) -> zlen (b_data (g_in g')) = zlen (b_data (g_in g)) ->
  g_out g' = g_out g -> g_path g' = g_path g ->
  g_msg g' = g_msg g -> s_z (g_strm g') = s_z (g_strm g) ->
  g_size g' = g_size g -> g_mode g' = g_mode g -> g_direct g' = g_direct g -> gz_live g' = gz_live g ->
  gz_rel segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g)) g'.
Proof.
  intros m m' g g' nxt inp outp start skip ni ni' no ti to how eof past rst ao pad0 pad1 p1 p2
         nxt0 start0 skip0 no0 how0 eof0 past0 rst0 ao0
         Hs Hf Hmem Hz Hdisj Hrng Hmu Hwm Hhead' Hzs' Hf' Hin' Hsrc Eself Einp Einl Eout Epath Emsg Ez Esize Emode Edirect Elive.
  destruct Hf as (Hfi & Hfo & _). destruct (Hfi Hs) as (p & Ep & Einp0).
  rewrite Einp0 in Hmu. subst inp.
  assert (Erest : rest_allocs g' = rest_allocs g).
  { unfold rest_allocs, z_allocs. rewrite Eout, Epath, Emsg, Ez. reflexivity. }
  assert (Efp : gzfp g' = gzfp g).
  { unfold gz_fp, gz_allocs. rewrite Eself.
    rewrite (owned_split_c3 g p Hs Ep), (owned_split_c3 g' p ltac:(rewrite Esize; exact Hs) ltac:(rewrite Einp; exact Ep)).
    rewrite Einl, Erest. reflexivity. }
  assert (Eol : out_live g' -> out_live g).
  { unfold out_live. rewrite Esize, Emode, Edirect. tauto. }
  assert (Hrest : forall q n bs, In (q, n) (rest_allocs g) -> n = Z.of_nat (length bs) ->
                  u8arr segs m (addr q) (gz_bytes bs) -> u8arr segs m' (addr q) (gz_bytes bs))
    by (intros q n bs Hq En Hu; exact (u8arr_rest_c3 g p m m' q n bs Hs Ep Hdisj Hq En Hmu Hwm Hu)).
  exists nxt, (addr p), outp, start, skip, ni', no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead'|].
  split; [exact Hzs'|].
  split; [exact Hf'|].
  split.
  { destruct Hmem as (Hin & Hout & Huser & Hpath & Hmsg).
    split; [|split; [|split; [|split]]].
    - intros _. exact Hin'.
    - intros Hol. apply Eol in Hol. rewrite Eout. destruct (Hfo Hol) as (q & Eq & ->).
      apply (Hrest q (zlen (b_data (g_out g)))); [| unfold zlen; reflexivity | apply Hout; exact Hol].
      unfold rest_allocs. apply in_or_app. left. unfold buf_allocs. rewrite Eq. left. reflexivity.
    - intros Ha. destruct (Hsrc Ha) as (off & Eo & B1 & B2). rewrite Eo. split; assumption.
    - rewrite Epath. apply (Hrest (fst (g_path g)) (zlen (snd (g_path g)) + 1)); [| rewrite <- zlen_app1; reflexivity | exact Hpath].
      unfold rest_allocs. apply in_or_app. right. left. reflexivity.
    - intros q bs Em. rewrite Emsg in Em. apply (Hrest q (zlen bs + 1)); [| rewrite <- zlen_app1; reflexivity | apply (Hmsg q bs Em)].
      unfold rest_allocs. apply in_or_app. right. right. apply in_or_app. left. rewrite Em. left. reflexivity. }
  split.
  { unfold gz_zstate in Hz |- *. rewrite Ez.
    assert (Hz_sep : forall l, (forall pn, In pn l -> In pn (z_allocs dblocks iblocks g)) ->
              Forall (fun iv => disjoint_from [(addr (g_self g), addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB);
                                               (addr p, addr p + zlen (b_data (g_in g)))] (fst iv) (snd iv - fst iv)) (fp l)).
    { intros l Hl. apply Forall_forall. intros iv Hiv. apply (rest_sep_c3 g p iv Hs Ep Hdisj).
      unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
      apply in_fp. unfold rest_allocs. apply in_or_app. right. right. apply in_or_app. right. apply Hl. exact Hpn. }
    assert (Hpriv : disjoint_from [(addr (g_self g), addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB);
                                   (addr p, addr p + zlen (b_data (g_in g)))]
                      (addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB)).
    { unfold gz_fp, gz_allocs, fp_of in Hdisj. rewrite (owned_split_c3 g p Hs Ep) in Hdisj.
      cbn [map ivs_disjoint fst snd] in Hdisj. destruct Hdisj as [H1 _]. apply Forall_inv in H1. cbn [fst snd] in H1.
      cbn. unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE in *. split; [lia|]. split; [lia|exact I]. }
    destruct (s_z (g_strm g)) as [|d|i] eqn:Ezz.
    - destruct Hz as [j Hj]. exists j. eapply rw_cells_transport; [exact Hj| exact Hmu| exact Hwm|].
      cbn [cells_size csize Nat.add]. change (Z.of_nat 64) with (ZSTREAM_SIZE - ZSTREAM_PUB). exact Hpriv.
    - destruct Hz as (Hd & Eti & Eto). split; [|split; assumption].
      rewrite Elive. eapply zrd_frame; [exact Hd| exact Hmu| exact Hwm| exact Hpriv |].
      apply Hz_sep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn.
    - destruct Hz as (Hi & Eti & Eto). split; [|split; assumption].
      eapply zri_frame; [exact Hi| exact Hmu| exact Hwm| exact Hpriv |].
      apply Hz_sep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn. }
  rewrite Efp. split; assumption.
Qed.

(** The same across calls, whose contracts give [keeps], not [munch]: what the handle keeps besides the
    first 176 bytes and [in] (the stream's private bytes and the allocations after [in]). *)
Definition rest_ivs (g : G) : list (Z * Z) :=
  (addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_STATE_SIZE) :: fp (rest_allocs g).

Hypothesis zrd_keeps : forall b m m' S d, zrd b m S d ->
  keeps segs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp (dblocks d)) m m' -> zrd b m' S d.
Hypothesis zri_keeps : forall m m' S i, zri m S i ->
  keeps segs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp (iblocks i)) m m' -> zri m' S i.

(** Writes in the first 176 bytes and in [in] keep the rest. *)
Lemma hzin_keeps_c3 : forall g p m m', g_size g <> 0 -> b_ptr (g_in g) = Some p -> ivs_disjoint (gzfp g) ->
  munch [(addr (g_self g), addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB); (addr p, addr p + zlen (b_data (g_in g)))] m m' ->
  wmono segs m m' -> keeps segs (rest_ivs g) m m'.
Proof.
  intros g p m m' Hs Ep Hd Hmu Hwm. eapply disj_all_keeps; [exact Hmu | exact Hwm |].
  unfold disj_all, rest_ivs. apply Forall_cons.
  - unfold gz_fp, gz_allocs, fp_of in Hd. rewrite (owned_split_c3 g p Hs Ep) in Hd.
    cbn [map ivs_disjoint fst snd] in Hd. destruct Hd as [H1 _]. apply Forall_inv in H1. cbn [fst snd] in H1 |- *.
    unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_PUB in *. split; [lia|]. split; [lia|exact I].
  - apply Forall_forall. intros iv Hiv. exact (rest_sep_c3 g p iv Hs Ep Hd Hiv).
Qed.

Lemma gz_rel_hzin_keeps_c3 : forall m m' g g' nxt inp outp start skip ni ni' no ti to how eof past rst ao pad0 pad1 p1 p2
                                    nxt0 start0 skip0 no0 how0 eof0 past0 rst0 ao0,
  g_size g <> 0 ->
  gz_fields addr g inp outp nxt0 start0 skip0 ni no0 how0 eof0 past0 rst0 ao0 ->
  gz_mem segs addr dblocks iblocks m g inp outp ni ->
  gz_zstate segs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gzfp g) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gzfp g) ->
  keeps segs (rest_ivs g) m m' ->
  rw_cells segs m' (addr (g_self g))
    (gz_head (x_have (g_x g')) nxt (x_pos (g_x g')) (g_mode g') (g_fd g') (addr (fst (g_path g')))
             (g_size g') (g_want g') inp outp (g_direct g') how start eof past
             (g_level g') (g_strategy g') rst skip (g_seek g') (g_err g') (msg_addr addr g')
             (pad0_14 g' pad0) pad1) ->
  rw_cells segs m' (addr (g_self g) + GZ_OFF_STRM) (zs_head ni' (s_ain (g_strm g')) ti no ao to p1 p2) ->
  gz_fields addr g' inp outp nxt start skip ni' no how eof past rst ao ->
  u8arr segs m' inp (gz_bytes (b_data (g_in g'))) ->
  (s_ain (g_strm g') <> 0 -> exists off, s_src (g_strm g') = SrcIn off /\ 0 <= off /\ off + s_ain (g_strm g') <= zlen (b_data (g_in g'))) ->
  g_self g' = g_self g -> b_ptr (g_in g') = b_ptr (g_in g) -> zlen (b_data (g_in g')) = zlen (b_data (g_in g)) ->
  g_out g' = g_out g -> g_path g' = g_path g ->
  g_msg g' = g_msg g -> s_z (g_strm g') = s_z (g_strm g) ->
  g_size g' = g_size g -> g_mode g' = g_mode g -> g_direct g' = g_direct g -> gz_live g' = gz_live g ->
  gz_rel segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g)) g'.
Proof.
  intros m m' g g' nxt inp outp start skip ni ni' no ti to how eof past rst ao pad0 pad1 p1 p2
         nxt0 start0 skip0 no0 how0 eof0 past0 rst0 ao0
         Hs Hf Hmem Hz Hdisj Hrng Hk Hhead' Hzs' Hf' Hin' Hsrc Eself Einp Einl Eout Epath Emsg Ez Esize Emode Edirect Elive.
  destruct Hf as (Hfi & Hfo & _). destruct (Hfi Hs) as (p & Ep & Einp0). subst inp.
  assert (Erest : rest_allocs g' = rest_allocs g).
  { unfold rest_allocs, z_allocs. rewrite Eout, Epath, Emsg, Ez. reflexivity. }
  assert (Efp : gzfp g' = gzfp g).
  { unfold gz_fp, gz_allocs. rewrite Eself.
    rewrite (owned_split_c3 g p Hs Ep), (owned_split_c3 g' p ltac:(rewrite Esize; exact Hs) ltac:(rewrite Einp; exact Ep)).
    rewrite Einl, Erest. reflexivity. }
  assert (Eol : out_live g' -> out_live g).
  { unfold out_live. rewrite Esize, Emode, Edirect. tauto. }
  assert (Hrest : forall q n bs, In (q, n) (rest_allocs g) -> n = Z.of_nat (length bs) ->
                  u8arr segs m (addr q) (gz_bytes bs) -> u8arr segs m' (addr q) (gz_bytes bs)).
  { intros q n bs Hq En Hu. eapply u8arr_agree; [exact Hu|].
    eapply keeps_agree_iv; [exact Hk | right; exact (in_fp addr _ _ Hq) | cbn [fst snd]; lia |]. cbn [fst snd].
    unfold gz_bytes. rewrite length_map. lia. }
  exists nxt, (addr p), outp, start, skip, ni', no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead'|].
  split; [exact Hzs'|].
  split; [exact Hf'|].
  split.
  { destruct Hmem as (Hin & Hout & Huser & Hpath & Hmsg).
    split; [|split; [|split; [|split]]].
    - intros _. exact Hin'.
    - intros Hol. apply Eol in Hol. rewrite Eout. destruct (Hfo Hol) as (q & Eq & ->).
      apply (Hrest q (zlen (b_data (g_out g)))); [| unfold zlen; reflexivity | apply Hout; exact Hol].
      unfold rest_allocs. apply in_or_app. left. unfold buf_allocs. rewrite Eq. left. reflexivity.
    - intros Ha. destruct (Hsrc Ha) as (off & Eo & B1 & B2). rewrite Eo. split; assumption.
    - rewrite Epath. apply (Hrest (fst (g_path g)) (zlen (snd (g_path g)) + 1)); [| rewrite <- zlen_app1; reflexivity | exact Hpath].
      unfold rest_allocs. apply in_or_app. right. left. reflexivity.
    - intros q bs Em. rewrite Emsg in Em. apply (Hrest q (zlen bs + 1)); [| rewrite <- zlen_app1; reflexivity | apply (Hmsg q bs Em)].
      unfold rest_allocs. apply in_or_app. right. right. apply in_or_app. left. rewrite Em. left. reflexivity. }
  split.
  { unfold gz_zstate in Hz |- *. rewrite Ez.
    assert (Hkz : forall l, (forall pn, In pn l -> In pn (z_allocs dblocks iblocks g)) ->
              keeps segs ((addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE)
                          :: fp l) m m').
    { intros l Hl. eapply keeps_incl; [exact Hk|]. intros iv Hiv. destruct Hiv as [<-|Hiv].
      - unfold rest_ivs. left. f_equal. unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_SIZE. lia.
      - unfold rest_ivs. right. unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
        apply in_fp. unfold rest_allocs. apply in_or_app. right. right. apply in_or_app. right. apply Hl. exact Hpn. }
    destruct (s_z (g_strm g)) as [|d|i] eqn:Ezz.
    - destruct Hz as [j Hj]. exists j. eapply rw_cells_agree; [exact Hj|].
      eapply keeps_agree_iv; [exact Hk | left; reflexivity | unfold GZ_OFF_STRM, ZSTREAM_PUB; lia |].
      cbn [cells_size csize Nat.add]. unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_PUB. lia.
    - destruct Hz as (Hd & Eti & Eto). split; [|split; assumption].
      rewrite Elive. eapply zrd_keeps; [exact Hd|]. apply Hkz. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn.
    - destruct Hz as (Hi & Eti & Eto). split; [|split; assumption].
      eapply zri_keeps; [exact Hi|]. apply Hkz. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn. }
  rewrite Efp. split; assumption.
Qed.
End VFrame.
