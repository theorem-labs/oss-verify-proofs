(* SPDX-License-Identifier: MIT *)
(** * GzP.GzZFrame — a handle rebuilt after writes in its first 176 bytes and in its [in] buffer (c2, gz_zero)

    gz_zero memsets the start of [in] (a callee: its contract keeps the rest), then writes the head ([x.pos]) and
    the z_stream's public part ([next_in], [avail_in]): input pending in [in].  [gz_rel_zin] rebuilds
    [GzRel.gz_rel] from what the handle keeps besides those (the stream's private bytes and the allocations
    after [in]), with the new head and stream-head cells and the new [in] bytes given.  Adapted from
    the GzC3.GzVFrame ([gz_rel_hzin_keeps_c3]), under names of its own. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import Mem Cells Step Arr Frame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Gz Require Import GzDefs GzRel GzFrame GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzP Require Import GzCall.
Import ListNotations.
Local Open Scope Z_scope.

Section ZFrame.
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

Hypothesis zrd_keeps : forall b m m' S d, zrd b m S d ->
  keeps segs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp (dblocks d)) m m' -> zrd b m' S d.
Hypothesis zri_keeps : forall m m' S i, zri m S i ->
  keeps segs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp (iblocks i)) m m' -> zri m' S i.

(** The handle's allocations after [in]: [out], the path, the message, the stream's. *)
Definition zf_rest (g : G) : list (ptr * Z) :=
  buf_allocs (g_out g) ++ (fst (g_path g), zlen (snd (g_path g)) + 1)
  :: (match g_msg g with Some (p, bs) => [(p, zlen bs + 1)] | None => [] end) ++ z_allocs dblocks iblocks g.

Lemma zf_owned_split : forall g p, g_size g <> 0 -> b_ptr (g_in g) = Some p ->
  gz_owned dblocks iblocks g = (p, zlen (b_data (g_in g))) :: zf_rest g.
Proof.
  intros g p Hs Ep. unfold gz_owned, zf_rest. replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hs).
  unfold buf_allocs at 1. rewrite Ep. reflexivity.
Qed.

(** Every allocation after [in] misses the first 176 bytes and [in]. *)
Lemma zf_rest_sep : forall g p iv, g_size g <> 0 -> b_ptr (g_in g) = Some p ->
  ivs_disjoint (gzfp g) -> In iv (fp (zf_rest g)) ->
  disjoint_from [(addr (g_self g), addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB);
                 (addr p, addr p + zlen (b_data (g_in g)))] (fst iv) (snd iv - fst iv).
Proof.
  intros g p iv Hs Ep Hd Hin. unfold gz_fp, gz_allocs, fp_of in Hd. rewrite (zf_owned_split g p Hs Ep) in Hd.
  cbn [map ivs_disjoint fst snd] in Hd. destruct Hd as [H1 [H2 _]].
  rewrite Forall_forall in H1, H2.
  assert (Hin' : In iv (map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) ((p, zlen (b_data (g_in g))) :: zf_rest g)))
    by (right; exact Hin).
  specialize (H1 iv Hin'). specialize (H2 iv Hin). cbn [fst snd] in H1, H2.
  cbn. unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_PUB in *. split; [lia|]. split; [lia|exact I].
Qed.

(** What the handle keeps besides the first 176 bytes and [in]: the stream's private bytes and the allocations
    after [in]. *)
Definition zf_rest_ivs (g : G) : list (Z * Z) :=
  (addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_STATE_SIZE) :: fp (zf_rest g).

(** Writes in the first 176 bytes and in [in] keep the rest. *)
Lemma zf_hzin_keeps : forall g p m m', g_size g <> 0 -> b_ptr (g_in g) = Some p -> ivs_disjoint (gzfp g) ->
  munch [(addr (g_self g), addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB); (addr p, addr p + zlen (b_data (g_in g)))] m m' ->
  wmono segs m m' -> keeps segs (zf_rest_ivs g) m m'.
Proof.
  intros g p m m' Hs Ep Hd Hmu Hwm. eapply disj_all_keeps; [exact Hmu | exact Hwm |].
  unfold disj_all, zf_rest_ivs. apply Forall_cons.
  - unfold gz_fp, gz_allocs, fp_of in Hd. rewrite (zf_owned_split g p Hs Ep) in Hd.
    cbn [map ivs_disjoint fst snd] in Hd. destruct Hd as [H1 _]. apply Forall_inv in H1. cbn [fst snd] in H1 |- *.
    unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_PUB in *. split; [lia|]. split; [lia|exact I].
  - apply Forall_forall. intros iv Hiv. exact (zf_rest_sep g p iv Hs Ep Hd Hiv).
Qed.

(** After writes inside the first 176 bytes and inside [in] (allocated), the handle is the model's [g'] if the
    new head and stream-head cells are [g']'s, [in] holds [g']'s bytes (as many as [g]'s), its pending input is
    where [GzRel.gz_mem] wants it (in [in], or a caller's buffer), and [g'] differs from [g] only in fields those
    cells hold and [in]'s bytes. *)
Lemma gz_rel_zin2 : forall m m' g g' nxt inp outp start skip ni ni' no ti to how eof past rst ao pad0 pad1 p1 p2
                          nxt0 start0 skip0 no0 how0 eof0 past0 rst0 ao0,
  g_size g <> 0 ->
  gz_fields addr g inp outp nxt0 start0 skip0 ni no0 how0 eof0 past0 rst0 ao0 ->
  gz_mem segs addr dblocks iblocks m g inp outp ni ->
  gz_zstate segs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gzfp g) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gzfp g) ->
  keeps segs (zf_rest_ivs g) m m' ->
  rw_cells segs m' (addr (g_self g))
    (gz_head (x_have (g_x g')) nxt (x_pos (g_x g')) (g_mode g') (g_fd g') (addr (fst (g_path g')))
             (g_size g') (g_want g') inp outp (g_direct g') how start eof past
             (g_level g') (g_strategy g') rst skip (g_seek g') (g_err g') (msg_addr addr g')
             (pad0_14 g' pad0) pad1) ->
  rw_cells segs m' (addr (g_self g) + GZ_OFF_STRM) (zs_head ni' (s_ain (g_strm g')) ti no ao to p1 p2) ->
  gz_fields addr g' inp outp nxt start skip ni' no how eof past rst ao ->
  u8arr segs m' inp (gz_bytes (b_data (g_in g'))) ->
  (s_ain (g_strm g') <> 0 ->
     match s_src (g_strm g') with
     | SrcUser bs off =>
         exists ua, ni' = ua + off /\ bytes_at segs m' ua (gz_bytes bs)
                    /\ Forall (fun iv => ua + zlen bs <= fst iv \/ snd iv <= ua) (gzfp g')
                    /\ 0 < ua /\ ua + zlen bs < 2 ^ 63 /\ 0 <= off /\ off + s_ain (g_strm g') <= zlen bs
     | SrcIn off => 0 <= off /\ off + s_ain (g_strm g') <= zlen (b_data (g_in g'))
     end) ->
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
  assert (Erest : zf_rest g' = zf_rest g).
  { unfold zf_rest, z_allocs. rewrite Eout, Epath, Emsg, Ez. reflexivity. }
  assert (Efp : gzfp g' = gzfp g).
  { unfold gz_fp, gz_allocs. rewrite Eself.
    rewrite (zf_owned_split g p Hs Ep), (zf_owned_split g' p ltac:(rewrite Esize; exact Hs) ltac:(rewrite Einp; exact Ep)).
    rewrite Einl, Erest. reflexivity. }
  assert (Eol : out_live g' -> out_live g).
  { unfold out_live. rewrite Esize, Emode, Edirect. tauto. }
  assert (Hrest : forall q n bs, In (q, n) (zf_rest g) -> n = Z.of_nat (length bs) ->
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
      unfold zf_rest. apply in_or_app. left. unfold buf_allocs. rewrite Eq. left. reflexivity.
    - exact Hsrc.
    - rewrite Epath. apply (Hrest (fst (g_path g)) (zlen (snd (g_path g)) + 1)); [| rewrite <- zlen_app1; reflexivity | exact Hpath].
      unfold zf_rest. apply in_or_app. right. left. reflexivity.
    - intros q bs Em. rewrite Emsg in Em. apply (Hrest q (zlen bs + 1)); [| rewrite <- zlen_app1; reflexivity | apply (Hmsg q bs Em)].
      unfold zf_rest. apply in_or_app. right. right. apply in_or_app. left. rewrite Em. left. reflexivity. }
  split.
  { unfold gz_zstate in Hz |- *. rewrite Ez.
    assert (Hkz : forall l, (forall pn, In pn l -> In pn (z_allocs dblocks iblocks g)) ->
              keeps segs ((addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE)
                          :: fp l) m m').
    { intros l Hl. eapply keeps_incl; [exact Hk|]. intros iv Hiv. destruct Hiv as [<-|Hiv].
      - unfold zf_rest_ivs. left. f_equal. unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_SIZE. lia.
      - unfold zf_rest_ivs. right. unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
        apply in_fp. unfold zf_rest. apply in_or_app. right. right. apply in_or_app. right. apply Hl. exact Hpn. }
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

(** The same with the pending input in [in]. *)
Lemma gz_rel_zin : forall m m' g g' nxt inp outp start skip ni ni' no ti to how eof past rst ao pad0 pad1 p1 p2
                          nxt0 start0 skip0 no0 how0 eof0 past0 rst0 ao0,
  g_size g <> 0 ->
  gz_fields addr g inp outp nxt0 start0 skip0 ni no0 how0 eof0 past0 rst0 ao0 ->
  gz_mem segs addr dblocks iblocks m g inp outp ni ->
  gz_zstate segs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gzfp g) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gzfp g) ->
  keeps segs (zf_rest_ivs g) m m' ->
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
  apply (gz_rel_zin2 m m' g g' nxt inp outp start skip ni ni' no ti to how eof past rst ao pad0 pad1 p1 p2
           nxt0 start0 skip0 no0 how0 eof0 past0 rst0 ao0 Hs Hf Hmem Hz Hdisj Hrng Hk Hhead' Hzs' Hf' Hin');
    [| exact Eself| exact Einp| exact Einl| exact Eout| exact Epath| exact Emsg| exact Ez| exact Esize| exact Emode
     | exact Edirect| exact Elive].
  intros Ha. destruct (Hsrc Ha) as (off & Eo & B1 & B2). rewrite Eo. split; assumption.
Qed.
End ZFrame.
