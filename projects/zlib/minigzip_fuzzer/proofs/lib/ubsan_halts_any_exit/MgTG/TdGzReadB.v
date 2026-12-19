(** * MgTG.TdGzReadB —         (minigzip (b), 2026-11-03): the read side's allocations at [MOwn.own_g]

    - [td_gi_init2]: IRealS's inflateInit2 gives the caller the state block of a stream it returns;
    - [td_gi_inflate]: IRealS's inflate keeps the stream's blocks, plus the window when it allocates one;
    - [td_gz_error]: gz_error at minigzip's record, any error, any message: the message's block joins the handle's
      (GzMW/MWError's [mw_gz_error] at [gzopsMg], without [msg_ok]: a message an earlier Z_MEM_ERROR kept leaves the
      account), and the fd is kept.
    Each keeps any ghost-only fact (TdGzInit's MWFrame copies). NEW. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Prog KStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate HarnessFacts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzRel GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost GzStW GzModelsRS GzOpenMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MHandle MApi.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgTG Require Import TdGzInit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(** The window inflate asks for is a 32-bit size ([inf_leave_p]'s [mul32 (shl32 1 wbits) 1]). *)
Lemma inflate_p_asked_nn : forall ans s zc fl sz, snd (inflate_p ivar_ref ans s zc fl) = Some sz -> 0 <= sz.
Proof.
  intros ans s zc fl sz H. unfold inflate_p in H. cbv zeta in H.
  destruct (inflateStateCheck s); [discriminate H|].
  destruct (inf_loop ivar_ref fl _) as [stop w].
  destruct stop; cbn [snd] in H; try discriminate H.
  unfold inf_leave_p in H. cbv zeta in H.
  destruct (leave_need _ _ _ _); [| discriminate H].
  destruct (is_window_blk _); [discriminate H|].
  cbn [snd] in H. injection H as <-. unfold mul32, wrap32. apply Z.land_nonneg. right. lia.
Qed.

Section ReadB.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Local Notation gops := (gzopsMg GzStrerrorW.gm_strerrorW vsnprintf gr_d_init2 gr_d_deflate gr_d_reset gr_d_params
                          gr_d_end gr_i_init2 gr_i_inflate gr_i_reset gr_i_end).
Local Notation G := (gzst gptr GDS GISR).
Local Notation hb g := (MHandle.hblk gr_dblocks gr_iblocks (Some g)).

(** inflateInit2: the state block of a stream it returns. *)
Lemma td_gi_init2 : forall X (R : GSt -> Prop), ghost_only_b3 R ->
  mspec (fun s mo => own_g X s mo /\ R s) gr_i_init2
        (fun r s mo => (match r with inl i => own_g (iblk gr_iblocks i ++ X) s mo | inr _ => own_g X s mo end) /\ R s).
Proof.
  intros X R HR. unfold gr_i_init2, gi_init2_of.
  eapply mspec_bind with
    (Q1 := fun r s mo => (match r with inl p => own_g (fst p :: X) s mo | inr _ => own_g X s mo end) /\ R s).
  { eapply mspec_bind; [apply (g_malloc_spec_R_b3 X SIZEOF_inflate_state R HR); unfold SIZEOF_inflate_state; lia|].
    intros [p|]; apply mspec_ret; intros s mo [H Hr]; (split; [| exact Hr]); [exact (proj1 H)| exact H]. }
  intros [p|rc]; cbv beta iota.
  - eapply mspec_bind; [apply g_fresh_spec|]. intros j. destruct (init31 j) as [s z].
    apply mspec_ret. intros s0 mo [[H Hr] _]. split; [| exact Hr]. exact H.
  - apply mspec_ret. intros s mo H. exact H.
Qed.

(** inflate: the stream's blocks kept, plus a window it allocates. *)
Lemma td_gi_inflate : forall X (R : GSt -> Prop) (i : GISR) (inb : list Z) (ao : Z), ghost_only_b3 R ->
  mspec (fun s mo => own_g (iblk gr_iblocks i ++ X) s mo /\ R s) (gr_i_inflate i inb ao)
        (fun r s mo => own_g (iblk gr_iblocks (fst (fst (fst (fst r)))) ++ X) s mo /\ R s).
Proof.
  intros X R i inb ao HR. unfold gr_i_inflate, gi_inflate_of.
  destruct (negb (izc_ok inb ao)).
  { apply mspec_ret. intros s mo H. exact H. }
  cbv zeta.
  destruct (ii_w i) as [w|] eqn:Ew.
  { apply mspec_ret. intros s mo [H Hr]. split; [| exact Hr]. unfold ifin.
    match goal with |- context [fst (inflate_p ?a ?b ?c ?d ?e)] => destruct (fst (inflate_p a b c d e)) as [s' zr] end.
    cbn [fst]. unfold iblk, gr_iblocks, IRealS.iblocks in *. rewrite Ew in H. unfold ablk in H |- *. cbn [ii_s ii_w map fst] in H |- *.
    exact H. }
  match goal with |- context [snd (inflate_p ?a ?b ?c ?d ?e)] =>
    destruct (snd (inflate_p a b c d e)) as [nw|] eqn:En end.
  - eapply mspec_bind; [apply (g_malloc_spec_R_b3 (iblk gr_iblocks i ++ X) nw R HR (inflate_p_asked_nn _ _ _ _ nw En))|].
    intros [pw|]; cbv beta iota.
      * eapply mspec_bind; [apply g_fresh_spec|]. intros jw. apply mspec_ret. intros s mo [[[H _] Hr] _].
        split; [| exact Hr]. unfold ifin.
        match goal with |- context [fst (inflate_p ?a ?b ?c ?d ?e)] => destruct (fst (inflate_p a b c d e)) as [s' zr] end.
        cbn [fst]. unfold iblk, gr_iblocks, IRealS.iblocks in *. rewrite Ew in H. unfold ablk in H |- *. cbn [ii_s ii_w map fst app] in H |- *.
        eapply own_g_perm; [| exact H]. apply perm_swap.
      * apply mspec_ret. intros s mo [H Hr]. split; [| exact Hr]. unfold ifin.
        match goal with |- context [inflate_den ?a ?b ?c ?d] => destruct (inflate_den a b c d) as [s' zr] end.
        cbn [fst]. unfold iblk, gr_iblocks, IRealS.iblocks in *. rewrite Ew in H. unfold ablk in H |- *. cbn [ii_s ii_w map fst] in H |- *.
        exact H.
  - apply mspec_ret. intros s mo [H Hr]. split; [| exact Hr]. unfold ifin.
    match goal with |- context [fst (inflate_p ?a ?b ?c ?d ?e)] => destruct (fst (inflate_p a b c d e)) as [s' zr] end.
    cbn [fst]. unfold iblk, gr_iblocks, IRealS.iblocks in *. rewrite Ew in H. unfold ablk in H |- *. cbn [ii_s ii_w map fst] in H |- *.
    exact H.
Qed.

(** gz_error at any error and message (GzMW/MWError's [mw_gz_error] at [gzopsMg], without [msg_ok]). *)
Lemma td_gz_error : forall (Y : list bptr) (g : G) (err : Z) (msg : option (list Z)) (R : GSt -> Prop),
  ghost_only_b3 R ->
  mspec (fun s mo => own_g (hb g ++ Y) s mo /\ R s) (gz_error gops g err msg)
        (fun g' s mo => (own_g (hb g' ++ Y) s mo /\ R s) /\ g_fd g' = g_fd g).
Proof.
  intros Y g err msg R HR. unfold gz_error. cbn [gbind gret gzopsMg gfree gmalloc].
  set (g1 := match g_msg g with Some _ => set_msg None g | None => g end).
  eapply mspec_bind with (Q1 := fun g1' s mo => g1' = g1 /\ own_g (hb g1 ++ Y) s mo /\ R s).
  { unfold g1. destruct (g_msg g) as [[p bs]|] eqn:Em.
    - destruct (negb (g_err g =? Z_MEM_ERROR)); cbv iota.
      + eapply mspec_bind.
        { eapply mspec_pre; [apply (g_free_spec_R_b3 (hb (set_msg None g) ++ Y) p R HR)|].
          intros s mo [Ho Hr]. split; [eapply own_g_perm; [apply (hb_msg_perm g p bs Y Em) | exact Ho] | exact Hr]. }
        intros u. apply mspec_ret. intros s mo [Ho Hr]. split; [reflexivity | split; [exact Ho | exact Hr]].
      + eapply mspec_bind with (Q1 := fun _ s mo => own_g (hb g ++ Y) s mo /\ R s);
          [apply mspec_ret; intros s mo H; exact H|].
        intros u. apply mspec_ret. intros s mo [Ho Hr]. split; [reflexivity|]. split; [| exact Hr].
        apply (own_g_drop_hd_b3 (fst p)). eapply own_g_perm; [apply (hb_msg_perm g p bs Y Em) | exact Ho].
    - apply mspec_ret. intros s mo [Ho Hr]. split; [reflexivity | split; [exact Ho | exact Hr]]. }
  intros g1'. apply mspec_pointwise. intros s1 mo1 [-> [Ho1 Hr1]]. fold g1.
  set (g2 := g1).  (* 1.4: gz_error no longer clears x.have *)
  set (g3 := set_err err g2).
  assert (Hb3 : hb g3 = hb g1)
    by (unfold g3, g2; destruct ((err =? Z_OK) || (err =? Z_BUF_ERROR)); rewrite !hblk_eq; reflexivity).
  assert (Hf3 : g_fd g3 = g_fd g)
    by (unfold g3, g2, g1; destruct (g_msg g); destruct ((err =? Z_OK) || (err =? Z_BUF_ERROR)); reflexivity).
  destruct msg as [m|].
  2:{ apply mspec_ret. intros s mo [-> ->]. split; [split; [rewrite Hb3; exact Ho1| exact Hr1]| exact Hf3]. }
  destruct (err =? Z_MEM_ERROR) eqn:Em.
  { apply mspec_ret. intros s mo [-> ->]. split; [split; [rewrite Hb3; exact Ho1| exact Hr1]| exact Hf3]. }
  eapply mspec_bind.
  { eapply mspec_pre; [apply (g_malloc_spec_R_b3 (hb g3 ++ Y) (zlen (snd (g_path g3)) + zlen m + 3) R HR);
                       unfold zlen; lia|].
    intros s mo [-> ->]. rewrite Hb3. split; [exact Ho1 | exact Hr1]. }
  intros [q|]; apply mspec_ret.
  - intros s mo [[Ho _] Hr]. split; [split; [| exact Hr]| exact Hf3].
    eapply own_g_perm; [| exact Ho].
    assert (Eg3 : g_msg g3 = None).
    { unfold g3, g2, g1. destruct (g_msg g) eqn:E; destruct ((err =? Z_OK) || (err =? Z_BUF_ERROR)); cbn;
        first [reflexivity | exact E]. }
    rewrite !hblk_eq. cbn [g_msg set_msg g_self g_size g_in g_out g_path g_strm]. rewrite Eg3.
    cbn [option_map oblk app fst]. apply Permutation_sym, perm_mid_b3.
  - intros s mo [Ho Hr]. split; [split; [| exact Hr]| exact Hf3].
    assert (Em3 : hb (set_err Z_MEM_ERROR g3) = hb g3) by (rewrite !hblk_eq; reflexivity).
    rewrite Em3. exact Ho.
Qed.

End ReadB.
