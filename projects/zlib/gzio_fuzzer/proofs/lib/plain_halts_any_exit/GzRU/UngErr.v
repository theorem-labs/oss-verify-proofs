(* SPDX-License-Identifier: MIT *)
(** * GzRU.UngErr: a live read handle after gz_error (gzungetc's "out of room to push characters")

    The read-side counterpart of [GzP.GzComp.rel_err_live]: a read handle whose buffers exist
    (size <> 0, the stream an inflate state, no input pending), after gz_error kept everything but the head
    words it wrote and the message.  [rerr_rest] is gz_error's [Orest] for it (the buffers, the path, the
    stream's allocations), [rerr_perm] reorders what the handle owns into gz_error's order, [rerr_ok] carries
    [gz_ok], [rerr_er] the empty-read invariant, and [rerr_rel] rebuilds [GzRel.gz_rel]. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import Mem Cells Step Arr Frame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzFrame GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzR Require Import GzReadContracts.
Import ListNotations.
Local Open Scope Z_scope.

Lemma rivs_disjoint_app : forall l1 l2,
  ivs_disjoint (l1 ++ l2) <->
  ivs_disjoint l1 /\ ivs_disjoint l2 /\ Forall (fun a => Forall (fun b => snd a <= fst b \/ snd b <= fst a) l2) l1.
Proof.
  induction l1 as [|a l1 IH]; intros l2; cbn [app ivs_disjoint].
  - split; [intros H; split; [exact I| split; [exact H| constructor]]| intros (_ & H & _); exact H].
  - split.
    + intros [Ha H]. apply Forall_app in Ha. destruct Ha as [Ha1 Ha2]. apply IH in H. destruct H as (H1 & H2 & H3).
      split; [split; assumption|]. split; [exact H2|]. constructor; assumption.
    + intros ((Ha1 & H1) & H2 & H3). apply Forall_cons_iff in H3. destruct H3 as [Ha2 H3].
      split; [apply Forall_app; split; assumption|]. apply IH. split; [exact H1| split; assumption].
Qed.

Section RErr.
Variable segs : list Segment.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Hypothesis Hzri_keep : zri_keep_law segs addr zri iblocks.

(** What gz_error keeps of a live read handle besides its state block. *)
Definition rerr_rest (g : G) (pi po : ptr) (i : IS) : list (ptr * Z) :=
  [(pi, zlen (b_data (g_in g))); (po, zlen (b_data (g_out g))); (fst (g_path g), zlen (snd (g_path g)) + 1)]
  ++ iblocks i.

Lemma rerr_perm : forall (g : G) pi po i, g_size g <> 0 -> b_ptr (g_in g) = Some pi ->
  b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZInf i ->
  Permutation (owned dblocks iblocks (Some g)) ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ rerr_rest g pi po i).
Proof.
  intros g pi po i Hs Hpi Hpo Ez. cbn [owned]. unfold gz_allocs, gz_owned, buf_allocs, z_allocs, rerr_rest, msg_allocs.
  rewrite (proj2 (Z.eqb_neq _ 0) Hs), Hpi, Hpo, Ez. apply perm_skip. cbn [app].
  destruct (g_msg g) as [[q cs]|]; cbn [app]; [| reflexivity].
  eapply perm_trans; [apply perm_skip, perm_skip, perm_swap|].
  eapply perm_trans; [apply perm_skip, perm_swap|].
  apply perm_swap.
Qed.

(** The same order after gz_error (which changes only the message). *)
Lemma rerr_perm' : forall (g : G) have' err' msg' pi po i, g_size g <> 0 -> b_ptr (g_in g) = Some pi ->
  b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZInf i ->
  let g' := set_msg msg' (set_err err' (set_have have' g)) in
  Permutation ((g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ rerr_rest g pi po i) (owned dblocks iblocks (Some g')).
Proof.
  intros g have' err' msg' pi po i Hs Hpi Hpo Ez g'. apply Permutation_sym. exact (rerr_perm g' pi po i Hs Hpi Hpo Ez).
Qed.

Lemma gz_fp_rlive : forall (g : G) pi po i, g_size g <> 0 -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po ->
  s_z (g_strm g) = ZInf i ->
  gz_fp addr dblocks iblocks g =
    (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: (addr pi, addr pi + zlen (b_data (g_in g)))
    :: (addr po, addr po + zlen (b_data (g_out g)))
    :: (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
    :: fp_of addr (msg_allocs g) ++ fp_of addr (iblocks i).
Proof.
  intros g pi po i Hs Hpi Hpo Ez. unfold gz_fp, gz_allocs, gz_owned, buf_allocs, z_allocs, msg_allocs.
  rewrite (proj2 (Z.eqb_neq _ 0) Hs), Hpi, Hpo, Ez. unfold fp_of. cbn [app map fst snd].
  destruct (g_msg g) as [[q cs]|]; cbn [app map fst snd]; reflexivity.
Qed.

Lemma rerr_ok : forall (g g' : G) err, gz_ok g -> err_result g err g' -> in_int err -> gz_ok g'.
Proof.
  intros g g' err Hok (h' & e' & mg' & -> & He & Hh) Herr.
  pose proof Hok as (Hhave & Hnext & Hpos & Hmd & Hfd & Hsz & Hwnt & Hdir & Hhw & Hst & Heo & Hpa & Hlv & Hstr &
                     Hrs & Hsk & Hsk2 & Her2 & Hai & Hno & Hao & Hil & Hol & Hpt & Hpl & ?Hag).
  unfold gz_ok, out_live in *.
  cbn [set_msg set_err set_have set_x g_self g_x g_mode g_fd g_path g_size g_want g_in g_out g_direct g_how
       g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg g_strm x_have x_next x_pos g_again].
  unfold in_int in *.
  destruct He as [He|He]; destruct Hh as [Hh|Hh]; subst e' h'; unfold Z_MEM_ERROR in *;
    repeat split; try lia; try assumption.
Qed.

(** gz_error(state, Z_DATA_ERROR, msg) keeps the empty-read invariant. *)
Lemma rerr_er : forall (g g' : G), gz_er (Some g) -> g_mode g = GZ_READ -> err_result g Z_DATA_ERROR g' -> msg_ok g' ->
  gz_er (Some g').
Proof.
  intros g g' H Hm (h' & e' & mg' & -> & He & Hh) Hmo g1 E _. injection E as <-.
  destruct (H g eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & _ & H16).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj _ (conj H6 (conj H7 (conj H8 (conj _ (conj H10 (conj H11
         (conj Hmo (conj H13 (conj H14 (conj _ _))))))))))))))).
  - cbn [set_msg set_err set_have set_x g_x x_have x_next g_size]. intros Hh'.
    destruct Hh as [Hh|Hh]; [exfalso; lia| subst h'; exact (H5 Hh')].
  - cbn [set_msg set_err set_have set_x g_err]. destruct He as [He|He]; subst e'; unfold Z_DATA_ERROR, Z_MEM_ERROR; lia.
  -
    cbn [set_msg set_err set_have set_x g_err]. intros E.
    destruct He as [He|He]; subst e'; unfold Z_DATA_ERROR, Z_MEM_ERROR, Z_BUF_ERROR in *; lia.
  - (* (R) slot 16: gz_error keeps again *)
    cbn [set_msg set_err set_have set_x g_again]. exact H16.
Qed.

(** After gz_error on a live read handle: the new head cells and message, everything else kept. *)
Lemma rerr_rel : forall m m' (g g' : G) err pi po i nxt inp outp start skip ni no ti to how eof past rst ao
                        pad0 pad1 p1 p2,
  let A := addr (g_self g) in
  g_size g <> 0 -> g_mode g = GZ_READ -> x_have (g_x g) <> 0 -> s_ain (g_strm g) = 0 ->
  b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZInf i ->
  rw_cells segs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem segs addr dblocks iblocks m g inp outp ni ->
  gz_zstate segs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  keeps segs ((A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr (rerr_rest g pi po i)) m m' ->
  err_result g err g' ->
  rw_cells segs m' A (head_cells addr g' nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall p bs, g_msg g' = Some (p, bs) ->
     u8arr segs m' (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
     /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
               ((A, A + GZ_STATE_SIZE) :: fp_of addr (rerr_rest g pi po i))) ->
  gz_rel segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' A g'.
Proof.
  intros m m' g g' err pi po i nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 A
         Hsz Hmr Hhv Eain Hpi Hpo Ez Hzs Hf Hmem Hz Hdisj Hrng Hk Her Hhead' Hmsg'.
  pose proof Hf as (Hfi & Hfo & _).
  destruct (Hfi Hsz) as (pi' & Epi & Einp). rewrite Hpi in Epi. inversion Epi; subst pi'.
  assert (Hol' : out_live g) by (split; [exact Hsz| left; exact Hmr]).
  destruct (Hfo Hol') as (po' & Epo & Eoutp). rewrite Hpo in Epo. inversion Epo; subst po'.
  subst inp outp.
  destruct Her as (h' & e' & mg' & -> & He & Hh).
  set (pre := [(A, A + GZ_STATE_SIZE); (addr pi, addr pi + zlen (b_data (g_in g)));
               (addr po, addr po + zlen (b_data (g_out g)));
               (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))]).
  assert (Efp : gz_fp addr dblocks iblocks g = pre ++ (fp_of addr (msg_allocs g) ++ fp_of addr (iblocks i)))
    by (rewrite (gz_fp_rlive g pi po i Hsz Hpi Hpo Ez); reflexivity).
  assert (Efp' : gz_fp addr dblocks iblocks (set_msg mg' (set_err e' (set_have h' g)))
                 = pre ++ (fp_of addr (msg_allocs (set_msg mg' (set_err e' (set_have h' g)))) ++ fp_of addr (iblocks i)))
    by (rewrite (gz_fp_rlive (set_msg mg' (set_err e' (set_have h' g))) pi po i Hsz Hpi Hpo Ez); reflexivity).
  pose proof Hdisj as Hdisj0. rewrite Efp in Hdisj0.
  apply rivs_disjoint_app in Hdisj0. destruct Hdisj0 as (Dpre & Drest & Dx).
  apply rivs_disjoint_app in Drest. destruct Drest as (_ & Dibl & _).
  pose proof Hrng as Hrng0. rewrite Efp in Hrng0.
  apply Forall_app in Hrng0. destruct Hrng0 as [Rpre Rrest]. apply Forall_app in Rrest. destruct Rrest as [_ Ribl].
  assert (Dxd : Forall (fun a => Forall (fun b => snd a <= fst b \/ snd b <= fst a) (fp_of addr (iblocks i))) pre).
  { eapply Forall_impl; [| exact Dx]. intros a Ha. apply Forall_app in Ha. exact (proj2 Ha). }
  assert (Hm' : forall q cs, mg' = Some (q, cs) ->
            Forall (fun iv => addr q + zlen cs + 1 <= fst iv \/ snd iv <= addr q) (pre ++ fp_of addr (iblocks i))
            /\ 0 < addr q /\ addr q + zlen cs + 1 < 2 ^ 63).
  { intros q cs Em. subst mg'. destruct (Hmsg' q cs eq_refl) as (_ & Hq1 & Hq2 & Hq3).
    split; [exact Hq3| split; assumption]. }
  exists nxt, (addr pi), (addr po), start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead'|].
  split.
  { apply (rw_cells_agree segs m m' _ _ Hzs). eapply keeps_agree_iv; [exact Hk| left; reflexivity| lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
  split.
  { destruct Hf as (Hf1 & Hf2 & Hf3 & Hf4 & Hf5 & Hf6 & Hf7 & Hf8).
    split; [exact Hf1|]. split; [exact Hf2|].
    split; [intros Hol _; apply Hf3; [exact Hol| intros _; exact Hhv]|].
    split; [exact Hf4|]. split; [exact Hf5|]. split; [exact Hf6|]. split; [exact Hf7| exact Hf8]. }
  split.
  { destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg).
    split.
    { intros _. apply (u8arr_agree segs m m' _ _ (Hin Hsz)).
      eapply keeps_agree_iv; [exact Hk| right; left; reflexivity| cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros _. apply (u8arr_agree segs m m' _ _ (Hou Hol')).
      eapply keeps_agree_iv; [exact Hk| right; right; left; reflexivity| cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { change (s_ain (g_strm (set_msg mg' (set_err e' (set_have h' g))))) with (s_ain (g_strm g)).
      rewrite Eain. intros Ha. exfalso. apply Ha. reflexivity. }
    split.
    { apply (u8arr_agree segs m m' _ _ Hpath).
      eapply keeps_agree_iv; [exact Hk| right; right; right; left; reflexivity| cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
    intros p bs Em. exact (proj1 (Hmsg' p bs Em)). }
  split.
  { unfold gz_zstate in Hz |- *. cbn [set_msg set_err set_have set_x g_strm]. rewrite Ez in Hz |- *.
    destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
    apply (Hzri_keep m m' _ i Hzr). eapply keeps_sub; [exact Hk|]. apply not_outside_sub.
    apply Forall_cons.
    - exists (A + GZ_OFF_STRM, A + GZ_STATE_SIZE). split; [left; reflexivity|]. cbn [fst snd].
      unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
    - apply Forall_forall. intros iv Hiv. exists iv. split; [| lia].
      right. unfold rerr_rest, fp_of. rewrite map_app. apply in_or_app. right. exact Hiv. }
  rewrite Efp'. unfold msg_allocs. cbn [set_msg set_err set_have set_x g_msg].
  split.
  - apply rivs_disjoint_app. split; [exact Dpre|]. split.
    + apply rivs_disjoint_app. split; [destruct mg' as [[q cs]|]; cbn; [split; [constructor| exact I]| exact I]|].
      split; [exact Dibl|].
      destruct mg' as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
      constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (Hs & _ & _).
      apply Forall_app in Hs. destruct Hs as [_ Hs]. eapply Forall_impl; [| exact Hs].
      intros b Hb. cbn [fst snd] in Hb |- *. lia.
    + rewrite Forall_forall. intros a Ha. apply Forall_app. split.
      * destruct mg' as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
        constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (Hs & _ & _).
        rewrite Forall_forall in Hs. specialize (Hs a ltac:(apply in_or_app; left; exact Ha)). cbn [fst snd]. lia.
      * rewrite Forall_forall in Dxd. exact (Dxd a Ha).
  - apply Forall_app. split; [exact Rpre|]. apply Forall_app. split; [| exact Ribl].
    destruct mg' as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
    constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (_ & Hq1 & Hq2). cbn [fst snd]. lia.
Qed.

End RErr.
