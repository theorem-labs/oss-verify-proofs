(* SPDX-License-Identifier: MIT *)
(** * GzU.UGzKeep — U4, on the UBSan image ([usegs]), ported from GzP.GzKeep — a handle survives a call that keeps what it owns (c1)

    [gz_rel_keeps]: if a call keeps every allocation the handle owns ([GzRel.gz_allocs]), the handle is
    still the model's, provided a pending input, if any, is in [in] ([GzContracts.src_ok]: gz_mem's other case
    points into the caller's memory, which such a call need not keep).  The stream's private part
    survives by the instance laws [GzContracts.zrd_keep_law] / [zri_keep_law]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel GzFrame GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU UTrap.
Import ListNotations.
Open Scope Z_scope.

Section Keep.
Context {St ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Hypothesis Hzrd : zrd_keep_law usegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law usegs addr zri iblocks.

Local Notation gz_rel := (gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation allocs := (gz_allocs dblocks iblocks).

Lemma in_allocs_fp : forall g pn, In pn (gz_owned dblocks iblocks g) ->
  In (addr (fst pn), addr (fst pn) + snd pn) (fp_of addr (allocs g)).
Proof.
  intros g pn H. unfold gz_allocs, fp_of. right.
  apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn))). exact H.
Qed.

Lemma u8arr_keeps : forall K m m' P n bs, keeps usegs K m m' -> In (P, P + n) K -> Z.of_nat (length bs) <= n ->
  u8arr usegs m P bs -> u8arr usegs m' P bs.
Proof.
  intros K m m' P n bs Hk Hin Hl H. apply (u8arr_agree usegs m m' P bs H).
  eapply keeps_agree_iv; [exact Hk| exact Hin| lia| lia].
Qed.

Lemma rw_cells_keeps : forall K m m' A cs lo hi, keeps usegs K m m' -> In (lo, hi) K -> lo <= A ->
  A + Z.of_nat (cells_size cs) <= hi -> rw_cells usegs m A cs -> rw_cells usegs m' A cs.
Proof.
  intros K m m' A cs lo hi Hk Hin H1 H2 H. apply (rw_cells_agree usegs m m' A cs H).
  eapply keeps_agree_iv; [exact Hk| exact Hin| exact H1| exact H2].
Qed.

Lemma gz_bytes_len1 : forall l : list Z, Z.of_nat (length (gz_bytes (l ++ [0]))) = zlen l + 1.
Proof. intros l. unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. Qed.

Lemma gz_rel_keeps : forall m m' g, gz_rel m (addr (g_self g)) g -> src_ok g ->
  keeps usegs (fp_of addr (allocs g)) m m' -> gz_rel m' (addr (g_self g)) g.
Proof.
  intros m m' g Hrel Hsrc Hk.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hf & Hmem & Hz & Hdisj & Hrng).
  assert (HA : In (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) (fp_of addr (allocs g))) by (left; reflexivity).
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split.
  { eapply rw_cells_keeps; [exact Hk| exact HA| lia| | exact Hhead].
    rewrite gz_head_size. unfold GZ_STATE_SIZE. lia. }
  split.
  { eapply rw_cells_keeps; [exact Hk| exact HA| unfold GZ_OFF_STRM; lia| | exact Hzs].
    rewrite zs_head_size. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. cbn. lia. }
  split; [exact Hf|].
  split.
  { destruct Hmem as (Hin & Hout & Huser & Hpath & Hmsg). destruct Hf as (Hfi & Hfo & _).
    split; [|split; [|split; [|split]]].
    - intros Hs. destruct (Hfi Hs) as (p & Ep & ->).
      eapply u8arr_keeps; [exact Hk| exact (in_allocs_fp g _ (in_owned_in dblocks iblocks g p Hs Ep))| | exact (Hin Hs)].
      cbn [snd]. unfold gz_bytes, zlen. rewrite length_map. lia.
    - intros Hol. destruct (Hfo Hol) as (p & Ep & ->). pose proof Hol as [Hs _].
      eapply u8arr_keeps; [exact Hk| exact (in_allocs_fp g _ (in_owned_out dblocks iblocks g p Hs Ep))| | exact (Hout Hol)].
      cbn [snd]. unfold gz_bytes, zlen. rewrite length_map. lia.
    - intros Ha. specialize (Huser Ha). destruct (Hsrc Ha) as [off Eoff]. rewrite Eoff in Huser |- *. exact Huser.
    - eapply u8arr_keeps; [exact Hk| exact (in_allocs_fp g _ (in_owned_path dblocks iblocks g))| | exact Hpath].
      cbn [fst snd]. rewrite gz_bytes_len1. lia.
    - intros p bs Em.
      eapply u8arr_keeps; [exact Hk| exact (in_allocs_fp g _ (in_owned_msg dblocks iblocks g p bs Em))| |
                           exact (Hmsg p bs Em)].
      cbn [fst snd]. rewrite gz_bytes_len1. lia. }
  split.
  { unfold gz_zstate in Hz |- *.
    assert (Hz_in : forall l, (forall pn, In pn l -> In pn (z_allocs dblocks iblocks g)) ->
              Forall (fun iv => exists jv, In jv (fp_of addr (allocs g)) /\ fst jv <= fst iv /\ snd iv <= snd jv)
                     ((addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE)
                      :: fp_of addr l)).
    { intros l Hl. constructor.
      - exists (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE). split; [exact HA|].
        cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
      - apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
        unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
        apply in_allocs_fp. apply (in_owned_z dblocks iblocks g pn). apply Hl. exact Hpn. }
    destruct (s_z (g_strm g)) as [|d|i] eqn:Ez.
    - destruct Hz as [j Hj]. exists j. eapply rw_cells_keeps; [exact Hk| exact HA| | | exact Hj].
      + unfold GZ_OFF_STRM, ZSTREAM_PUB. lia.
      + cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    - destruct Hz as (Hd & Eti & Eto). split; [|split; assumption].
      apply (Hzrd _ m m' _ d Hd). eapply keeps_sub; [exact Hk|].
      apply (not_outside_sub _ _ (Hz_in (dblocks d) ltac:(intros pn Hpn; unfold z_allocs; rewrite Ez; exact Hpn))).
    - destruct Hz as (Hi & Eti & Eto). split; [|split; assumption].
      apply (Hzri m m' _ i Hi). eapply keeps_sub; [exact Hk|].
      apply (not_outside_sub _ _ (Hz_in (iblocks i) ltac:(intros pn Hpn; unfold z_allocs; rewrite Ez; exact Hpn))). }
  split; assumption.
Qed.

Lemma gzf_keeps : forall (s s' : St) m m' file g,
  gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file (Some g) -> src_ok g ->
  keeps usegs (fp_of addr (allocs g)) m m' ->
  gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s' m' file (Some g).
Proof.
  intros s s' m m' file g [[Hfile Hrel] Hok] Hsrc Hk. split; [|exact Hok].
  split; [exact Hfile|]. subst file. exact (gz_rel_keeps m m' g Hrel Hsrc Hk).
Qed.

(** Removing one interval keeps a list pairwise disjoint. *)
Lemma ivs_disjoint_remove : forall l1 x l2, ivs_disjoint (l1 ++ x :: l2) -> ivs_disjoint (l1 ++ l2).
Proof.
  induction l1 as [|a l1 IH]; intros x l2 H; cbn [app ivs_disjoint] in *.
  - exact (proj2 H).
  - destruct H as [Ha Hr]. split; [|exact (IH x l2 Hr)].
    apply Forall_app in Ha. destruct Ha as [Ha1 Ha2]. inversion Ha2; subst. apply Forall_app. split; assumption.
Qed.

(** A handle that differs from [g] at most by having dropped its message owns a part of [g]'s blocks. *)
Lemma fp_sub : forall g g' : G,
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g ->
  s_z (g_strm g') = s_z (g_strm g) -> g_size g' = g_size g -> (g_msg g' = None \/ g_msg g' = g_msg g) ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  ivs_disjoint (gz_fp addr dblocks iblocks g') /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g')
  /\ incl (fp_of addr (gz_owned dblocks iblocks g')) (fp_of addr (gz_owned dblocks iblocks g)).
Proof.
  intros g g' Eself Ein Eout Epath Ez Esize Emsg Hd Hr.
  unfold gz_fp, gz_allocs, gz_owned, z_allocs, buf_allocs, fp_of in *.
  rewrite Eself, Ein, Eout, Epath, Ez, Esize.
  destruct Emsg as [Em|Em]; [|rewrite Em; split; [exact Hd| split; [exact Hr| apply incl_refl]]].
  rewrite Em. destruct (g_msg g) as [[p bs]|] eqn:Eg; [|split; [exact Hd| split; [exact Hr| apply incl_refl]]].
  set (fpn := fun pn : ptr * Z => (addr (fst pn), addr (fst pn) + snd pn)) in *.
  set (B := (if g_size g =? 0 then [] else
              match b_ptr (g_in g) with Some p0 => [(p0, zlen (b_data (g_in g)))] | None => [] end
              ++ match b_ptr (g_out g) with Some p0 => [(p0, zlen (b_data (g_out g)))] | None => [] end)) in *.
  set (Zl := match s_z (g_strm g) with ZDef d => dblocks d | ZInf i => iblocks i | ZNone => [] end) in *.
  set (P := (fst (g_path g), zlen (snd (g_path g)) + 1)) in *.
  assert (E1 : map fpn ((g_self g, GZ_STATE_SIZE) :: B ++ P :: [(p, zlen bs + 1)] ++ Zl)
               = (fpn (g_self g, GZ_STATE_SIZE) :: map fpn (B ++ [P])) ++ fpn (p, zlen bs + 1) :: map fpn Zl).
  { cbn [map app]. f_equal. rewrite !map_app. cbn [map app]. rewrite <- app_assoc. reflexivity. }
  assert (E2 : map fpn ((g_self g, GZ_STATE_SIZE) :: B ++ P :: [] ++ Zl)
               = (fpn (g_self g, GZ_STATE_SIZE) :: map fpn (B ++ [P])) ++ map fpn Zl).
  { cbn [map app]. f_equal. rewrite !map_app. cbn [map app]. rewrite <- app_assoc. reflexivity. }
  rewrite E1 in Hd, Hr. rewrite E2.
  split; [exact (ivs_disjoint_remove _ _ _ Hd)|].
  split.
  { rewrite Forall_forall in Hr |- *. intros iv Hiv. apply Hr. apply in_app_or in Hiv. apply in_or_app.
    destruct Hiv as [Hiv|Hiv]; [left; exact Hiv| right; right; exact Hiv]. }
  intros iv Hiv. rewrite map_app in Hiv |- *. cbn [map app] in Hiv |- *. apply in_app_or in Hiv. apply in_or_app.
  destruct Hiv as [Hiv|Hiv]; [left; exact Hiv| right]. destruct Hiv as [Hiv|Hiv]; [left; exact Hiv| right; right; exact Hiv].
Qed.

(** What a call or store between two states of a handle must keep: the z_stream (public and private) and
    the blocks the new handle owns. *)
Definition tail_K (g : G) : list (Z * Z) :=
  (addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g).

(** The handle rebuilt after its head is rewritten and its message possibly dropped: the new head cells,
    everything else kept. *)
Lemma gz_rel_move : forall m m' (g g' : G) nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2,
  rw_cells usegs m (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  src_ok g ->
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g -> g_strm g' = g_strm g ->
  g_size g' = g_size g -> g_mode g' = g_mode g -> g_direct g' = g_direct g -> gz_live g' = gz_live g ->
  (g_msg g' = None \/ g_msg g' = g_msg g) ->
  keeps usegs (tail_K g') m m' ->
  rw_cells usegs m' (addr (g_self g)) (head_cells addr g' nxt inp outp start skip how eof past rst pad0 pad1) ->
  gz_fields addr g' inp outp nxt start skip ni no how eof past rst ao ->
  gz_rel m' (addr (g_self g)) g'.
Proof.
  intros m m' g g' nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
         Hzs Hmem Hz Hdisj Hrng Hsrc Eself Ein Eout Epath Estrm Esize Emode Edirect El Emsg Hk Hhead' Hf'.
  destruct (fp_sub g g' Eself Ein Eout Epath (f_equal s_z Estrm) Esize Emsg Hdisj Hrng) as (Hdisj' & Hrng' & _).
  assert (HT : In (addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE) (tail_K g'))
    by (left; rewrite Eself; reflexivity).
  assert (HinO : forall pn, In pn (gz_owned dblocks iblocks g') ->
                 In (addr (fst pn), addr (fst pn) + snd pn) (tail_K g')).
  { intros pn H. right. apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn))). exact H. }
  assert (Eol : out_live g' -> out_live g) by (unfold out_live; rewrite Esize, Emode, Edirect; tauto).
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead'|].
  split.
  { rewrite Estrm. eapply rw_cells_keeps; [exact Hk| exact HT| unfold GZ_OFF_STRM; lia| | exact Hzs].
    rewrite zs_head_size. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. cbn. lia. }
  split; [exact Hf'|].
  split.
  { destruct Hmem as (Hin & Hout & Huser & Hpath & Hmsg). destruct Hf' as (Hfi & Hfo & _).
    split; [|split; [|split; [|split]]].
    - intros Hs. destruct (Hfi Hs) as (p & Ep & ->). rewrite Ein in Ep |- *. rewrite Esize in Hs.
      eapply u8arr_keeps; [exact Hk| | | exact (Hin Hs)].
      + apply (HinO (p, zlen (b_data (g_in g)))). rewrite <- Ein. apply in_owned_in; [rewrite Esize; exact Hs|].
        rewrite Ein. exact Ep.
      + cbn [snd]. unfold gz_bytes, zlen. rewrite length_map. lia.
    - intros Hol. destruct (Hfo Hol) as (p & Ep & ->). rewrite Eout in Ep |- *. pose proof (Eol Hol) as Hol0.
      eapply u8arr_keeps; [exact Hk| | | exact (Hout Hol0)].
      + apply (HinO (p, zlen (b_data (g_out g)))). rewrite <- Eout. apply in_owned_out; [exact (proj1 Hol)|].
        rewrite Eout. exact Ep.
      + cbn [snd]. unfold gz_bytes, zlen. rewrite length_map. lia.
    - rewrite Estrm. intros Ha. destruct (Hsrc Ha) as [off Eoff]. specialize (Huser Ha).
      rewrite Eoff in Huser |- *. rewrite Ein. exact Huser.
    - rewrite Epath. eapply u8arr_keeps; [exact Hk| | | exact Hpath].
      + apply (HinO (fst (g_path g), zlen (snd (g_path g)) + 1)). rewrite <- Epath. apply in_owned_path.
      + cbn [snd]. rewrite gz_bytes_len1. lia.
    - intros p bs Em'. destruct Emsg as [E|E]; [rewrite E in Em'; discriminate Em'|].
      pose proof Em' as Em0. rewrite E in Em0.
      eapply u8arr_keeps; [exact Hk| | | exact (Hmsg p bs Em0)].
      + apply (HinO (p, zlen bs + 1)). apply (in_owned_msg dblocks iblocks g' p bs Em').
      + cbn [snd]. rewrite gz_bytes_len1. lia. }
  split.
  { unfold gz_zstate in Hz |- *. rewrite Estrm.
    assert (Hz_in : forall l, (forall pn, In pn l -> In pn (z_allocs dblocks iblocks g')) ->
              Forall (fun iv => exists jv, In jv (tail_K g') /\ fst jv <= fst iv /\ snd iv <= snd jv)
                     ((addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE)
                      :: fp_of addr l)).
    { intros l Hl. constructor.
      - exists (addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE). split; [exact HT|].
        cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
      - apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
        unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
        apply HinO. apply (in_owned_z dblocks iblocks g' pn). apply Hl. exact Hpn. }
    destruct (s_z (g_strm g)) as [|d|i] eqn:Ez.
    - destruct Hz as [j Hj]. exists j. eapply rw_cells_keeps; [exact Hk| exact HT| | | exact Hj].
      + unfold GZ_OFF_STRM, ZSTREAM_PUB. lia.
      + cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    - destruct Hz as (Hd & Eti & Eto). split; [|split; assumption]. rewrite El.
      apply (Hzrd _ m m' _ d Hd). eapply keeps_sub; [exact Hk|].
      apply (not_outside_sub _ _ (Hz_in (dblocks d)
               ltac:(intros pn Hpn; unfold z_allocs; rewrite Estrm, Ez; exact Hpn))).
    - destruct Hz as (Hi & Eti & Eto). split; [|split; assumption].
      apply (Hzri m m' _ i Hi). eapply keeps_sub; [exact Hk|].
      apply (not_outside_sub _ _ (Hz_in (iblocks i)
               ltac:(intros pn Hpn; unfold z_allocs; rewrite Estrm, Ez; exact Hpn))). }
  split; [exact Hdisj'| exact Hrng'].
Qed.

(** What must be kept when the z_stream's public part is rewritten too: its private part and the blocks. *)
Definition tail2_K (g : G) : list (Z * Z) :=
  (addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g).

(** [gz_rel_move] when avail_in is cleared as well (gz_reset): the z_stream's public cells are given
    anew; only its private part and the blocks are kept. *)
Lemma gz_rel_move2 : forall m m' (g g' : G) nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2,
  gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g ->
  s_z (g_strm g') = s_z (g_strm g) -> s_ain (g_strm g') = 0 ->
  g_size g' = g_size g -> g_mode g' = g_mode g -> g_direct g' = g_direct g -> gz_live g' = gz_live g ->
  (g_msg g' = None \/ g_msg g' = g_msg g) ->
  keeps usegs (tail2_K g') m m' ->
  rw_cells usegs m' (addr (g_self g)) (head_cells addr g' nxt inp outp start skip how eof past rst pad0 pad1) ->
  rw_cells usegs m' (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g')) ti no ao to p1 p2) ->
  gz_fields addr g' inp outp nxt start skip ni no how eof past rst ao ->
  gz_rel m' (addr (g_self g)) g'.
Proof.
  intros m m' g g' nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
         Hmem Hz Hdisj Hrng Eself Ein Eout Epath Ez Hain Esize Emode Edirect El Emsg Hk Hhead' Hzs' Hf'.
  destruct (fp_sub g g' Eself Ein Eout Epath Ez Esize Emsg Hdisj Hrng) as (Hdisj' & Hrng' & _).
  assert (HT : In (addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_STATE_SIZE) (tail2_K g'))
    by (left; rewrite Eself; reflexivity).
  assert (HinO : forall pn, In pn (gz_owned dblocks iblocks g') ->
                 In (addr (fst pn), addr (fst pn) + snd pn) (tail2_K g')).
  { intros pn H. right. apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn))). exact H. }
  assert (Eol : out_live g' -> out_live g) by (unfold out_live; rewrite Esize, Emode, Edirect; tauto).
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead'|]. split; [exact Hzs'|]. split; [exact Hf'|].
  split.
  { destruct Hmem as (Hin & Hout & Huser & Hpath & Hmsg). destruct Hf' as (Hfi & Hfo & _).
    split; [|split; [|split; [|split]]].
    - intros Hs. destruct (Hfi Hs) as (p & Ep & ->). rewrite Ein in Ep |- *. rewrite Esize in Hs.
      eapply u8arr_keeps; [exact Hk| | | exact (Hin Hs)].
      + apply (HinO (p, zlen (b_data (g_in g)))). rewrite <- Ein. apply in_owned_in; [rewrite Esize; exact Hs|].
        rewrite Ein. exact Ep.
      + cbn [snd]. unfold gz_bytes, zlen. rewrite length_map. lia.
    - intros Hol. destruct (Hfo Hol) as (p & Ep & ->). rewrite Eout in Ep |- *. pose proof (Eol Hol) as Hol0.
      eapply u8arr_keeps; [exact Hk| | | exact (Hout Hol0)].
      + apply (HinO (p, zlen (b_data (g_out g)))). rewrite <- Eout. apply in_owned_out; [exact (proj1 Hol)|].
        rewrite Eout. exact Ep.
      + cbn [snd]. unfold gz_bytes, zlen. rewrite length_map. lia.
    - intros Ha. exfalso. exact (Ha Hain).
    - rewrite Epath. eapply u8arr_keeps; [exact Hk| | | exact Hpath].
      + apply (HinO (fst (g_path g), zlen (snd (g_path g)) + 1)). rewrite <- Epath. apply in_owned_path.
      + cbn [snd]. rewrite gz_bytes_len1. lia.
    - intros p bs Em'. destruct Emsg as [E|E]; [rewrite E in Em'; discriminate Em'|].
      pose proof Em' as Em0. rewrite E in Em0.
      eapply u8arr_keeps; [exact Hk| | | exact (Hmsg p bs Em0)].
      + apply (HinO (p, zlen bs + 1)). apply (in_owned_msg dblocks iblocks g' p bs Em').
      + cbn [snd]. rewrite gz_bytes_len1. lia. }
  split.
  { unfold gz_zstate in Hz |- *. rewrite Ez.
    assert (Hz_in : forall l, (forall pn, In pn l -> In pn (z_allocs dblocks iblocks g')) ->
              Forall (fun iv => exists jv, In jv (tail2_K g') /\ fst jv <= fst iv /\ snd iv <= snd jv)
                     ((addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE)
                      :: fp_of addr l)).
    { intros l Hl. constructor.
      - exists (addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_STATE_SIZE). split; [exact HT|].
        cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
      - apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
        unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
        apply HinO. apply (in_owned_z dblocks iblocks g' pn). apply Hl. exact Hpn. }
    destruct (s_z (g_strm g)) as [|d|i] eqn:Ez0.
    - destruct Hz as [j Hj]. exists j. eapply rw_cells_keeps; [exact Hk| exact HT| lia| | exact Hj].
      cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    - destruct Hz as (Hd & Eti & Eto). split; [|split; assumption]. rewrite El.
      apply (Hzrd _ m m' _ d Hd). eapply keeps_sub; [exact Hk|].
      apply (not_outside_sub _ _ (Hz_in (dblocks d)
               ltac:(intros pn Hpn; unfold z_allocs; rewrite Ez; exact Hpn))).
    - destruct Hz as (Hi & Eti & Eto). split; [|split; assumption].
      apply (Hzri m m' _ i Hi). eapply keeps_sub; [exact Hk|].
      apply (not_outside_sub _ _ (Hz_in (iblocks i)
               ltac:(intros pn Hpn; unfold z_allocs; rewrite Ez; exact Hpn))). }
  split; [exact Hdisj'| exact Hrng'].
Qed.

End Keep.
