(** * GzC2W.C2WErr14 — zlib 1.4's entry gz_error(state, Z_OK, NULL) on a write handle (g-residue, 2026-11-07,
      gzio item E; NEW)

    zlib 1.4's write API (gzflush, gzvprintf, gzputc, gzputs, gzfwrite, gzsetparams) clears a non-serious error at
    entry: [gz_error(state, Z_OK, NULL)].  A walk takes the call through [GzContracts.gz_error_stmt2] with
    [Orest := own_nomsg g] (what the handle owns besides its state block and its message) and then needs the handle
    back as a [gzf] for the new state [g' = set_msg None (set_err e' (set_have h' g))]:
    - [owned_nomsg_perm]: the handle's [owned] list as gz_error_stmt2 wants it (state block, message, the rest);
    - [rel_err0_w]: [gz_rel] for [g'] from [g]'s pieces, the contract's [keeps] (the z_stream from its public part on,
      and [own_nomsg g]) and its new head cells; any write handle (fresh, direct or compressing), with no caller
      buffer pending ([src_ok]);
    - [gz_ok_err0]: the fields' C ranges for [g'];
    - [owned_err0]: [g'] owns exactly [own_nomsg g] besides its state block.
    The stream state crosses the call by the instance laws [zrd_keep_law] / [zri_keep_law].  Pure Gallina; no
    axiom.  After GzP/GzComp's [rel_err_live] (            ), widened from a live compressing handle to any. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep Mem Cells.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel GzFrame GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall GzHead14.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** The [again] word as a 4-byte cell (zlib 1.4's API entries load it: [lw 76]): the converse of
    [GzHead14.rw_cells_c4_cb4], and the head with that cell as a word. *)
Lemma rw_cells_cb4_c4 : forall segs m A pre (w : word) post,
  rw_cells segs m A (pre ++ CB 4 (le4 w) :: post) -> rw_cells segs m A (pre ++ C4 w :: post).
Proof.
  intros segs m A pre w post [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [_ H3]].
  split; [split|].
  - apply cells_wf_app. split; [exact H1| split; [first [exact I | reflexivity | trivial] | exact H3]].
  - rewrite cells_bytes_app in *. cbn [cells_bytes cbytes] in *. exact Hb.
  - rewrite cells_size_app in *. cbn [cells_size csize] in *. exact Hw.
Qed.

Lemma pad0_14_again : forall {ptr DS IS : Type} (g : gzst ptr DS IS) p, (16 <= length p)%nat ->
  firstn 4 (skipn 8 (pad0_14 g p)) = le4 (wz (g_again g)).
Proof.
  intros ptr DS IS g p L. unfold pad0_14.
  assert (L4 : length (firstn 4 p) = 4%nat) by (rewrite length_firstn; lia).
  assert (LJ : length (if g_mode g =? GZ_READ then le4 (wz (g_junk g)) else firstn 4 (skipn 4 p)) = 4%nat).
  { destruct (g_mode g =? GZ_READ); [apply le4_length14 | rewrite length_firstn, length_skipn; lia]. }
  rewrite app_assoc. rewrite skipn_app, length_app, L4, LJ. replace (8 - (4 + 4))%nat with 0%nat by lia.
  rewrite skipn_O. rewrite skipn_all2 by (rewrite length_app, L4, LJ; lia). cbn [app].
  rewrite firstn_app, le4_length14. replace (4 - 4)%nat with 0%nat by lia. rewrite firstn_O, app_nil_r.
  apply firstn_all2. rewrite le4_length14. lia.
Qed.

Lemma head_again_c4 : forall segs m A have nxt pos mode fd path size want inp outp direct how start eof past level
                             strategy reset skip seek err msg {ptr DS IS : Type} (g : gzst ptr DS IS) pad0 pad1,
  rw_cells segs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                             reset skip seek err msg (pad0_14 g pad0) pad1) ->
  rw_cells segs m A
    [C4 (wz have); CB 4 (firstn 4 (pad0_14 g pad0)); C8 (wz nxt); C8 (wz pos);
     C4 (wz mode); C4 (wz fd); C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp);
     C4 (wz direct); CB 4 (firstn 4 (skipn 4 (pad0_14 g pad0))); C4 (wz how); C4 (wz (g_again g));
     C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy);
     C4 (wz reset); CB 4 pad1; C8 (wz skip); C4 (wz err); CB 4 (firstn 4 (skipn 12 (pad0_14 g pad0)));
     C8 (wz msg)].
Proof.
  intros until pad1. intros H.
  assert (L : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact H).
  unfold gz_head in H. rewrite (pad0_14_again g pad0 L) in H.
  apply (rw_cells_cb4_c4 segs m A
           [C4 (wz have); CB 4 (firstn 4 (pad0_14 g pad0)); C8 (wz nxt); C8 (wz pos);
            C4 (wz mode); C4 (wz fd); C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp);
            C4 (wz direct); CB 4 (firstn 4 (skipn 4 (pad0_14 g pad0))); C4 (wz how)]) in H.
  exact H.
Qed.

(** A list permutation: a block moved in front of a prefix and one element. *)
Lemma perm_mid_c2we : forall {T : Type} (B M Z : list T) (P : T), Permutation (B ++ P :: M ++ Z) (M ++ B ++ P :: Z).
Proof.
  intros T B M Z P. change (P :: M ++ Z) with ([P] ++ M ++ Z). change (P :: Z) with ([P] ++ Z).
  rewrite (app_assoc B [P] (M ++ Z)). rewrite (app_assoc B [P] Z).
  apply Permutation_app_swap_app.
Qed.

(** Dropping a middle run keeps pairwise disjointness. *)
Lemma ivs_disjoint_drop_mid : forall l1 l2 l3 : list (Z * Z), ivs_disjoint (l1 ++ l2 ++ l3) -> ivs_disjoint (l1 ++ l3).
Proof.
  induction l1 as [|iv l1 IH]; intros l2 l3 H.
  - cbn [app] in *. induction l2 as [|jv l2 IH2]; [exact H|]. cbn [app ivs_disjoint] in H. exact (IH2 (proj2 H)).
  - cbn [app ivs_disjoint] in *. destruct H as [Hf Hd]. split; [| exact (IH l2 l3 Hd)].
    apply Forall_app in Hf. destruct Hf as [Hf1 Hf]. apply Forall_app in Hf. destruct Hf as [_ Hf3].
    apply Forall_app. split; assumption.
Qed.

Lemma Forall_drop_mid : forall {T : Type} (P : T -> Prop) (l1 l2 l3 : list T), Forall P (l1 ++ l2 ++ l3) ->
  Forall P (l1 ++ l3).
Proof.
  intros T P l1 l2 l3 H. apply Forall_app in H. destruct H as [H1 H]. apply Forall_app in H. destruct H as [_ H3].
  apply Forall_app. split; assumption.
Qed.

Section K.
Variable segs : list Segment.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Hypothesis Hzrd_keep : zrd_keep_law segs addr zrd dblocks.
Hypothesis Hzri_keep : zri_keep_law segs addr zri iblocks.

(** What a handle owns besides its state block and its message (gz_error_stmt2's [Orest]). *)
Definition own_nomsg (g : G) : list (ptr * Z) :=
  (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
  ++ (fst (g_path g), zlen (snd (g_path g)) + 1) :: z_allocs dblocks iblocks g.

Lemma owned_nomsg_perm : forall g : G,
  Permutation (owned dblocks iblocks (Some g)) ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ own_nomsg g).
Proof.
  intros g. cbn [owned]. unfold gz_allocs, gz_owned, own_nomsg, msg_allocs. apply perm_skip. apply perm_mid_c2we.
Qed.

Lemma path_in_nomsg : forall g : G, In (fst (g_path g), zlen (snd (g_path g)) + 1) (own_nomsg g).
Proof. intros g. unfold own_nomsg. apply in_or_app. right. left. reflexivity. Qed.

Lemma in_in_nomsg : forall (g : G) pi, g_size g <> 0 -> b_ptr (g_in g) = Some pi ->
  In (pi, zlen (b_data (g_in g))) (own_nomsg g).
Proof.
  intros g pi Hs Hp. unfold own_nomsg. rewrite (proj2 (Z.eqb_neq _ _) Hs).
  apply in_or_app. left. apply in_or_app. left. unfold buf_allocs. rewrite Hp. left. reflexivity.
Qed.

Lemma out_in_nomsg : forall (g : G) po, g_size g <> 0 -> b_ptr (g_out g) = Some po ->
  In (po, zlen (b_data (g_out g))) (own_nomsg g).
Proof.
  intros g po Hs Hp. unfold own_nomsg. rewrite (proj2 (Z.eqb_neq _ _) Hs).
  apply in_or_app. left. apply in_or_app. right. unfold buf_allocs. rewrite Hp. left. reflexivity.
Qed.

Lemma z_in_nomsg : forall (g : G) pn, In pn (z_allocs dblocks iblocks g) -> In pn (own_nomsg g).
Proof. intros g pn H. unfold own_nomsg. apply in_or_app. right. right. exact H. Qed.

Lemma fp_in_nomsg : forall (g : G) pn, In pn (own_nomsg g) ->
  In (addr (fst pn), addr (fst pn) + snd pn) (fp_of addr (own_nomsg g)).
Proof. intros g pn H. unfold fp_of. apply in_map_iff. exists pn. split; [reflexivity| exact H]. Qed.

(** The handle's footprint as its state block with [own_nomsg]'s head, the message, then the stream's blocks. *)
Lemma gz_fp_split : forall g : G,
  gz_fp addr dblocks iblocks g
  = fp_of addr ((g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
                ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
    ++ fp_of addr (msg_allocs g) ++ fp_of addr (z_allocs dblocks iblocks g).
Proof.
  intros g. unfold gz_fp.
  replace (gz_allocs dblocks iblocks g)
    with (((g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
           ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)]) ++ msg_allocs g ++ z_allocs dblocks iblocks g).
  2:{ unfold gz_allocs, gz_owned, msg_allocs. cbn [app]. rewrite <- app_assoc. reflexivity. }
  unfold fp_of. rewrite !map_app. reflexivity.
Qed.

Lemma owned_err0 : forall (g : G) h' e',
  owned dblocks iblocks (Some (set_msg None (set_err e' (set_have h' g))))
  = (g_self g, GZ_STATE_SIZE) :: own_nomsg g.
Proof. intros g h' e'. reflexivity. Qed.

Lemma gz_fp_err0 : forall (g : G) h' e',
  gz_fp addr dblocks iblocks (set_msg None (set_err e' (set_have h' g)))
  = fp_of addr ((g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
                ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
    ++ fp_of addr (z_allocs dblocks iblocks g).
Proof.
  intros g h' e'. unfold gz_fp.
  replace (gz_allocs dblocks iblocks (set_msg None (set_err e' (set_have h' g))))
    with (((g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
           ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)]) ++ z_allocs dblocks iblocks g).
  2:{ unfold gz_allocs, gz_owned. cbn [set_msg set_err set_have set_x g_msg g_self g_size g_in g_out g_path g_strm].
      cbn [app]. rewrite <- app_assoc. reflexivity. }
  unfold fp_of. rewrite !map_app. reflexivity.
Qed.

Lemma nomsg_incl : forall g : G, incl (own_nomsg g) (gz_owned dblocks iblocks g).
Proof.
  intros g pn H. unfold own_nomsg, gz_owned in *. apply in_app_or in H. apply in_or_app.
  destruct H as [H|H]; [left; exact H|]. right.
  destruct H as [H|H]; [left; exact H| right; apply in_or_app; right; exact H].
Qed.

Lemma Forall_fp_incl : forall (Q : Z * Z -> Prop) (l l' : list (ptr * Z)), incl l l' ->
  Forall Q (fp_of addr l') -> Forall Q (fp_of addr l).
Proof.
  intros Q l l' Hi H. apply Forall_forall. intros iv Hiv. rewrite Forall_forall in H. apply H.
  unfold fp_of in *. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
  apply in_map_iff. exists pn. split; [reflexivity| apply Hi; exact Hpn].
Qed.

(** gz_error_stmt2's [Orest] side condition: [own_nomsg] misses the state block. *)
Lemma nomsg_apart : forall g : G, ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => addr (g_self g) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self g))
         (fp_of addr (own_nomsg g)).
Proof.
  intros g H. unfold gz_fp, gz_allocs in H. cbn [fp_of map ivs_disjoint fst snd] in H. destruct H as [H _].
  apply (Forall_fp_incl _ _ _ (nomsg_incl g)). exact H.
Qed.

(** gz_error_stmt2's message-range side condition. *)
Lemma msg_rng : forall g : G, Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63.
Proof.
  intros g H p bs E. rewrite Forall_forall in H.
  assert (Hin : In (addr p, addr p + (zlen bs + 1)) (gz_fp addr dblocks iblocks g)).
  { unfold gz_fp, gz_allocs, gz_owned, fp_of. right. apply in_map_iff. exists (p, zlen bs + 1).
    split; [reflexivity|]. apply in_or_app. right. right. rewrite E. apply in_or_app. left. left. reflexivity. }
  pose proof (H _ Hin) as R. cbn [fst snd] in R. unfold zlen in R. lia.
Qed.

(** The API invariant after gz_error(state, err, NULL) on a write handle. *)
Lemma api_ok_err0 : forall (g : G) h' e', g_mode g = GZ_WRITE -> api_ok (Some g) ->
  api_ok (Some (set_msg None (set_err e' (set_have h' g)))).
Proof.
  intros g h' e' Hmw Hapi g0 E. injection E as <-. destruct (Hapi g eq_refl) as (Hs & Hw & _).
  split; [exact Hs|]. split.
  - intros _. destruct (Hw Hmw) as (H1 & H2 & H3 & _ & H5 & H6).
    split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
    (* minigzip (s2 2026-11-12): msg_ok carries msg_short, a second conjunct; no message is short *)
    split; [split; [intros _; reflexivity| intros p bs E; discriminate E]|].
    split; [exact H5| exact H6].
  - intros Hr. exfalso. cbn [set_msg set_err set_have set_x g_mode] in Hr. rewrite Hmw in Hr.
    unfold GZ_WRITE, GZ_READ in Hr. discriminate.
Qed.

(** The fields' C ranges after gz_error(state, err, NULL). *)
Lemma gz_ok_err0 : forall (g : G) err h' e', gz_ok g -> in_int err -> (e' = err \/ e' = Z_MEM_ERROR) ->
  (h' = 0 \/ h' = x_have (g_x g)) -> gz_ok (set_msg None (set_err e' (set_have h' g))).
Proof.
  intros g err h' e' Hok Herr He Hh.
  pose proof Hok as (Hhave & Hnext & Hpos & Hmd & Hfd & Hsz & Hwnt & Hdir & Hhw & Hst & Heo & Hpa & Hlv & Hstr &
                     Hrs & Hsk & Hsk2 & Her2 & Hai & Hno & Hao & Hil & Hol & Hpt & Hpl).
  (* gzok26: with gz_ok's 26th conjunct (in_int again) the last name holds two; with 25 this does nothing *)
  lazymatch type of Hpl with _ /\ _ => destruct Hpl as [Hpl Hag] | _ => idtac end.
  unfold gz_ok, out_live in *.
  cbn [set_msg set_err set_have set_x g_self g_x g_mode g_fd g_path g_size g_want g_in g_out g_direct g_how
       g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg g_strm x_have x_next x_pos g_again].
  unfold in_int in *.
  destruct He as [He|He]; destruct Hh as [Hh|Hh]; subst e' h'; unfold Z_MEM_ERROR in *;
    repeat split; try lia; try assumption.
Qed.

(** After gz_error(state, err, NULL) on a write handle with no caller buffer pending: the new head cells, no
    message, everything else kept. *)
Lemma rel_err0_w : forall (m m' : mem) (g : G) h' e' nxt inp outp start skip ni no ti to how eof past rst ao
                          pad0 pad1 p1 p2,
  let A := addr (g_self g) in
  g_mode g = GZ_WRITE -> src_ok g ->
  rw_cells segs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem segs addr dblocks iblocks m g inp outp ni ->
  gz_zstate segs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  keeps segs ((A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr (own_nomsg g)) m m' ->
  rw_cells segs m' A (head_cells addr (set_msg None (set_err e' (set_have h' g))) nxt inp outp start skip how eof past
                        rst pad0 pad1) ->
  gz_rel segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' A (set_msg None (set_err e' (set_have h' g))).
Proof.
  intros m m' g h' e' nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 A
         Hmw Hsrc Hzs Hf Hmem Hz Hdisj Hrng Hk Hhead'.
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead'|].
  split.
  { apply (rw_cells_agree segs m m' _ _ Hzs). eapply keeps_agree_iv; [exact Hk| left; reflexivity| lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
  split.
  { destruct Hf as (Hf1 & Hf2 & Hf3 & Hf4 & Hf5 & Hf6 & Hf7 & Hf8).
    split; [exact Hf1|]. split; [exact Hf2|].
    split; [intros Hol _; apply Hf3; [exact Hol| intros Hr; exfalso; rewrite Hmw in Hr; unfold GZ_WRITE, GZ_READ in Hr;
                                       discriminate]|].
    split; [exact Hf4|]. split; [exact Hf5|]. split; [exact Hf6|]. split; [exact Hf7| exact Hf8]. }
  split.
  { pose proof Hf as (Hfi & Hfo & _).
    destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg).
    split.
    { intros Hs. destruct (Hfi Hs) as (pi & Epi & Einp). subst inp.
      apply (u8arr_agree segs m m' _ _ (Hin Hs)).
      eapply keeps_agree_iv; [exact Hk| right; exact (fp_in_nomsg g _ (in_in_nomsg g pi Hs Epi))| cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros Hol. destruct (Hfo Hol) as (po & Epo & Eoutp). subst outp.
      apply (u8arr_agree segs m m' _ _ (Hou Hol)).
      eapply keeps_agree_iv;
        [exact Hk| right; exact (fp_in_nomsg g _ (out_in_nomsg g po (proj1 Hol) Epo))| cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros Ha. specialize (Huser Ha). destruct (Hsrc Ha) as (off & Eo).
      change (s_src (g_strm (set_msg None (set_err e' (set_have h' g))))) with (s_src (g_strm g)).
      rewrite Eo in Huser |- *. exact Huser. }
    split.
    { apply (u8arr_agree segs m m' _ _ Hpath).
      eapply keeps_agree_iv; [exact Hk| right; exact (fp_in_nomsg g _ (path_in_nomsg g))| cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
    intros p bs Em. cbn [set_msg set_err set_have set_x g_msg] in Em. discriminate Em. }
  split.
  { unfold gz_zstate in Hz |- *.
    change (s_z (g_strm (set_msg None (set_err e' (set_have h' g))))) with (s_z (g_strm g)).
    change (gz_live (set_msg None (set_err e' (set_have h' g)))) with (gz_live g).
    destruct (s_z (g_strm g)) as [|d|i] eqn:Ez.
    - destruct Hz as (j & Hj). exists j. apply (rw_cells_agree segs m m' _ _ Hj).
      eapply keeps_agree_iv; [exact Hk| left; reflexivity| unfold GZ_OFF_STRM, ZSTREAM_PUB; lia|].
      cbn [cells_size csize Nat.add Z.of_nat]. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
      apply (Hzrd_keep _ m m' _ d Hzr). eapply keeps_sub; [exact Hk|]. apply not_outside_sub.
      apply Forall_cons.
      + exists (A + GZ_OFF_STRM, A + GZ_STATE_SIZE). split; [left; reflexivity|]. cbn [fst snd].
        unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
      + apply Forall_forall. intros iv Hiv. exists iv. split; [| lia].
        right. unfold fp_of in Hiv |- *. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
        apply in_map_iff. exists pn. split; [reflexivity|]. apply z_in_nomsg. unfold z_allocs. rewrite Ez. exact Hpn.
    - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
      apply (Hzri_keep m m' _ i Hzr). eapply keeps_sub; [exact Hk|]. apply not_outside_sub.
      apply Forall_cons.
      + exists (A + GZ_OFF_STRM, A + GZ_STATE_SIZE). split; [left; reflexivity|]. cbn [fst snd].
        unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
      + apply Forall_forall. intros iv Hiv. exists iv. split; [| lia].
        right. unfold fp_of in Hiv |- *. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
        apply in_map_iff. exists pn. split; [reflexivity|]. apply z_in_nomsg. unfold z_allocs. rewrite Ez. exact Hpn. }
  rewrite gz_fp_err0. rewrite gz_fp_split in Hdisj, Hrng.
  split; [exact (ivs_disjoint_drop_mid _ _ _ Hdisj) | exact (Forall_drop_mid _ _ _ _ Hrng)].
Qed.

End K.
