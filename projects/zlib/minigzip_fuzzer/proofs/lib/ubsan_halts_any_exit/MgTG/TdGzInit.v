(** * MgTG.TdGzInit —         (minigzip (b), 2026-11-03): gz_init at minigzip's record, over [MOwn.own_g] of the
      handle's blocks

    [td_gz_init_m]: on a handle with no buffers yet ([size] = 0, not direct), gz_init reaches no [unr] and the caller
    then owns the result's blocks ([MHandle.hblk]) with any ghost-only fact kept.  It is GzMW/MWInit's [mw_gz_init]
    (gzio, port-design) at minigzip's record ([gzopsMg]), with three changes:
    - no [s_z = ZNone] premise: S3's [wfresh] does not state it, so the stream's old blocks (none in practice) are
      dropped from the account on success;
    - no [msg_ok] premise: S3's [wfresh_any] does not state it, so a message gz_error drops without freeing leaves
      the account;
    - no direct branch ([g_direct g = 0]: S3's [wmode]).
    Its pieces, each a copy at this record: MWFrame's allocator frame ([g_malloc_spec_R_b3], [g_free_spec_R_b3]),
    MWError's gz_error at Z_MEM_ERROR ([td_gz_error_mem]), MWInst's deflateInit2 allocation ([td_dinit], without the
    init facts S3 takes from        's [MgWFirst.gz_init_ok]), and TdInst's [own_g_app_l]. NEW. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import list.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import MState ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad MSafe Prog KStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzModelsRS GzOpenMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInstance.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MHandle.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(** A block in the middle of a handle's list, moved to the front (MWError's [mw_perm_mid]). *)
Lemma perm_mid_b3 : forall {A} (a s pth : A) (B Zs Y : list A),
  Permutation ((s :: B ++ pth :: a :: Zs) ++ Y) (a :: (s :: B ++ pth :: Zs) ++ Y).
Proof.
  intros A a s pth B Zs Y. cbn [app]. apply Permutation_sym.
  eapply perm_trans; [apply perm_swap|]. apply perm_skip. rewrite <- !app_assoc. cbn [app].
  change (pth :: a :: Zs ++ Y) with ([pth] ++ a :: Zs ++ Y). rewrite app_assoc.
  change (pth :: Zs ++ Y) with ([pth] ++ Zs ++ Y). rewrite app_assoc. apply Permutation_middle.
Qed.

(** MStream's [ms_perm5]. *)
Lemma perm5_b3 : forall {A} (a b c d e : A) X, Permutation (e :: d :: c :: b :: a :: X) (a :: b :: c :: d :: e :: X).
Proof.
  intros A a b c d e X.
  change (e :: d :: c :: b :: a :: X) with ([e; d; c; b; a] ++ X).
  change (a :: b :: c :: d :: e :: X) with ([a; b; c; d; e] ++ X).
  apply Permutation_app_tail. exact (Permutation_sym (Permutation_rev [a; b; c; d; e])).
Qed.

Section Init.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Local Notation gops := (gzopsMg GzStrerrorW.gm_strerrorW vsnprintf gr_d_init2 gr_d_deflate gr_d_reset gr_d_params
                          gr_d_end gr_i_init2 gr_i_inflate gr_i_reset gr_i_end).
Local Notation G := (gzst gptr GDS GISR).
Local Notation hb g := (MHandle.hblk gr_dblocks gr_iblocks (Some g)).

(** TdInst's [own_g_app_l]: the account may forget blocks. *)
Lemma own_g_app_l_b3 : forall (L Y : list bptr) (s : GSt) mo, own_g (L ++ Y) s mo -> own_g L s mo.
Proof.
  intros L Y s mo H. unfold own_g, KStep.OWN, incl in *. destruct H as [(Lv & Hc & HK & Hi) [Hnd HG]].
  split; [|split; [|exact HG]].
  - exists Lv. split; [exact Hc|]. split; [exact HK|]. intros c Hc'. apply Hi. rewrite map_app. apply in_or_app.
    left. exact Hc'.
  - rewrite map_app in Hnd. exact (List.NoDup_app_remove_r _ _ Hnd).
Qed.

Lemma own_g_drop_hd_b3 : forall (x : bptr) (L : list bptr) (s : GSt) mo, own_g (x :: L) s mo -> own_g L s mo.
Proof.
  intros x L s mo H. apply (own_g_app_l_b3 L [x]). eapply own_g_perm; [| exact H]. apply Permutation_cons_append.
Qed.

(** MWFrame's ghost-only facts and allocator frame. *)
Definition ghost_only_b3 (R : GSt -> Prop) : Prop := forall s p, R s -> R (set_p p s).

Lemma mspec_lift_frame_b3 : forall {A} (c : M PState A) (P : assn GSt) (Q : A -> assn GSt) (R : GSt -> Prop),
  ghost_only_b3 R -> mspec P (lift c) Q -> mspec (fun s mo => P s mo /\ R s) (lift c) (fun a s mo => Q a s mo /\ R s).
Proof.
  intros A c P Q R HR H s mo [HP Hr]. specialize (H s mo HP). clear HP. unfold etwf, lift, ebind in *.
  revert mo H. generalize (c (gs_p s)) as t.
  induction t as [r|n k IH|k IH]; intros mo H; cbn in *.
  - destruct r as [|[a p]]; cbn in *; [exact H|]. split; [exact H | apply HR; exact Hr].
  - destruct H as [Hs Hk]. split; [exact Hs|]. intros rsp mo' evs Hst. apply IH. exact (Hk rsp mo' evs Hst).
  - intros bs. apply IH. exact (H bs).
Qed.

Lemma g_malloc_spec_R_b3 : forall X n (R : GSt -> Prop), ghost_only_b3 R -> 0 <= n ->
  mspec (fun s mo => own_g X s mo /\ R s) (g_malloc n)
        (fun r s mo => (match r with Some p => own_g (fst p :: X) s mo /\ n < 2 ^ 63 | None => own_g X s mo end)
                       /\ R s).
Proof.
  intros X n R HR Hn. unfold g_malloc.
  eapply mspec_bind; [exact (mspec_lift_frame_b3 _ _ _ R HR (g_raw_malloc_spec X n Hn))|].
  intros [b|]; cbv beta iota.
  - unfold pick_z.
    eapply mspec_bind with (Q1 := fun _ s mo => (own_g (b :: X) s mo /\ n < 2 ^ 63) /\ R s).
    + eapply mspec_bind; [apply mspec_pick|]. intros bs. apply mspec_ret. intros s mo [H _]. exact H.
    + intros a. apply mspec_ret. intros s mo H. exact H.
  - apply mspec_ret. intros s mo H. exact H.
Qed.

Lemma g_free_spec_R_b3 : forall X p (R : GSt -> Prop), ghost_only_b3 R ->
  mspec (fun s mo => own_g (fst p :: X) s mo /\ R s) (g_free (Some p)) (fun _ s mo => own_g X s mo /\ R s).
Proof. intros X p R HR. unfold g_free. exact (mspec_lift_frame_b3 _ _ _ R HR (g_raw_free_spec X (fst p))). Qed.

(** MWInst's [g_malloc_spec_oR] / [ofree_spec_R] and MStream's [ms_ofresh_spec]. *)
Lemma g_malloc_spec_oR_b3 : forall X n (R : GSt -> Prop), ghost_only_b3 R -> 0 <= n ->
  mspec (fun s mo => own_g X s mo /\ R s) (g_malloc n) (fun r s mo => own_g (oblk r ++ X) s mo /\ R s).
Proof.
  intros X n R HR Hn. eapply mspec_post; [exact (g_malloc_spec_R_b3 X n R HR Hn)|].
  intros [p|] s mo [H Hr]; [exact (conj (proj1 H) Hr) | exact (conj H Hr)].
Qed.

Lemma ofree_spec_R_b3 : forall X r (R : GSt -> Prop), ghost_only_b3 R ->
  mspec (fun s mo => own_g (oblk r ++ X) s mo /\ R s) (ofree g_free r) (fun _ s mo => own_g X s mo /\ R s).
Proof.
  intros X [p|] R HR; unfold ofree.
  - exact (g_free_spec_R_b3 X p R HR).
  - apply mspec_ret. intros s mo H. exact H.
Qed.

Lemma ofresh_spec_b3 : forall (P : @assn GSt) r n, mspec P (DInstance.ofresh g_fresh r n) (fun _ => P).
Proof.
  intros P [p|] n; unfold DInstance.ofresh.
  - eapply mspec_post; [apply g_fresh_spec|]. intros a s mo H. exact (proj1 H).
  - apply mspec_ret. auto.
Qed.

(** deflateInit2_'s allocations: the caller owns the five blocks of a state it returns (MWInst's [mi_DINIT]). *)
Lemma td_dinit : forall X lv st (R : GSt -> Prop), ghost_only_b3 R ->
  mspec (fun s mo => own_g X s mo /\ R s) (gr_d_init2 lv st)
  (fun r s mo => (match r with
                  | inl d => own_g (dblk gr_dblocks d ++ X) s mo
                  | inr _ => own_g X s mo
                  end) /\ R s).
Proof.
  intros X lv st R HR. unfold gr_d_init2, gd_init2_of. cbv zeta.
  match goal with |- context [if lv =? ?c then 6 else lv] => generalize (if lv =? c then 6 else lv) as lv' end.
  intros lv'.
  apply mspec_if; intros Hc; [apply mspec_ret; intros s mo H; exact H|].
  eapply mspec_bind; [apply g_malloc_spec_oR_b3; [exact HR | lia]|]. intros [p0|]; cbn beta iota;
    [| apply mspec_ret; intros s mo H; exact H].
  eapply mspec_seq with (R := fun s mo => own_g (oblk (Some p0) ++ X) s mo /\ R s).
  { eapply mspec_post; [apply g_fresh_spec|]. intros a s mo H. exact (proj1 H). }
  intros j0.
  eapply mspec_bind; [apply g_malloc_spec_oR_b3; [exact HR | lia]|]. intros rw.
  eapply mspec_seq; [apply ofresh_spec_b3|]. intros jw.
  eapply mspec_bind; [apply g_malloc_spec_oR_b3; [exact HR | lia]|]. intros rp.
  eapply mspec_seq; [apply ofresh_spec_b3|]. intros jp.
  eapply mspec_bind; [apply g_malloc_spec_oR_b3; [exact HR | lia]|]. intros rh.
  eapply mspec_seq; [apply ofresh_spec_b3|]. intros jh.
  eapply mspec_bind; [apply g_malloc_spec_oR_b3; [exact HR | lia]|]. intros rb.
  eapply mspec_seq; [apply ofresh_spec_b3|]. intros jb.
  destruct rw as [pw|], rp as [pp|], rh as [ph|], rb as [pb|]; cbn beta iota.
  1: { apply mspec_ret. intros s mo [H Hr]. split; [| exact Hr].
       eapply own_g_perm; [| exact H]. unfold dblk, ablk, gr_dblocks, dblocks, oblk.
       cbn [map app fst dd_s dd_w dd_p dd_h dd_b]. apply perm5_b3. }
  all: eapply mspec_seq; [apply ofree_spec_R_b3; exact HR|]; intros _;
       eapply mspec_seq; [apply ofree_spec_R_b3; exact HR|]; intros _;
       eapply mspec_seq; [apply ofree_spec_R_b3; exact HR|]; intros _;
       eapply mspec_seq; [apply ofree_spec_R_b3; exact HR|]; intros _;
       eapply mspec_seq; [apply (g_free_spec_R_b3 X p0 R HR)|]; intros _;
       apply mspec_ret; intros s mo H; exact H.
Qed.

(** The message's block, moved to the front of the handle's (MWError's [hblk_msg_perm]). *)
Lemma hb_msg_perm : forall (g : G) (p : gptr) (bs : list Z) (Y : list bptr),
  g_msg g = Some (p, bs) -> Permutation (hb g ++ Y) (fst p :: hb (set_msg None g) ++ Y).
Proof.
  intros g p bs Y E. rewrite !hblk_eq. cbn [g_msg set_msg g_self g_size g_in g_out g_path g_strm].
  rewrite E. cbn [option_map oblk app]. apply perm_mid_b3.
Qed.

(** gz_error(Z_MEM_ERROR, msg) (MWError's [mw_gz_error] at that error: no message is allocated).  No [msg_ok]
    premise: a message gz_error drops without freeing (an earlier Z_MEM_ERROR) leaves the account. *)
Lemma td_gz_error_mem : forall (Y : list bptr) (g : G) (m : option (list Z)) (R : GSt -> Prop),
  ghost_only_b3 R ->
  mspec (fun s mo => own_g (hb g ++ Y) s mo /\ R s) (gz_error gops g Z_MEM_ERROR m)
        (fun g' s mo => (own_g (hb g' ++ Y) s mo /\ R s) /\ g_fd g' = g_fd g).
Proof.
  intros Y g m R HR. unfold gz_error. cbn [gbind gret gzopsMg gfree gmalloc].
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
  replace ((Z_MEM_ERROR =? Z_OK) || (Z_MEM_ERROR =? Z_BUF_ERROR)) with false by reflexivity.
  cbv iota.
  assert (Hb3 : hb (set_err Z_MEM_ERROR g1) = hb g1) by (rewrite !hblk_eq; reflexivity).
  assert (Hf3 : g_fd (set_err Z_MEM_ERROR g1) = g_fd g) by (unfold g1; destruct (g_msg g); reflexivity).
  destruct m as [m|].
  - replace (Z_MEM_ERROR =? Z_MEM_ERROR) with true by reflexivity. cbv iota.
    apply mspec_ret. intros s mo [-> ->]. rewrite Hb3. split; [split; [exact Ho1 | exact Hr1]| exact Hf3].
  - apply mspec_ret. intros s mo [-> ->]. rewrite Hb3. split; [split; [exact Ho1 | exact Hr1]| exact Hf3].
Qed.

(** With [size] = 0 the handle's blocks ignore the buffers (MWInit's). *)
Lemma hb_size0_in : forall (g : G) b, g_size g = 0 -> hb (set_in b g) = hb g.
Proof. intros g b E. rewrite !hblk_eq. cbn [set_in g_self g_size g_in g_out g_path g_msg g_strm]. rewrite E. reflexivity. Qed.

Lemma hb_size0_out : forall (g : G) b, g_size g = 0 -> hb (set_out b g) = hb g.
Proof. intros g b E. rewrite !hblk_eq. cbn [set_out g_self g_size g_in g_out g_path g_msg g_strm]. rewrite E. reflexivity. Qed.

(** gz_init on a handle with no buffers yet. *)
Lemma td_gz_init_m : forall (Y : list bptr) (g : G) (R : GSt -> Prop), ghost_only_b3 R ->
  g_size g = 0 -> g_direct g = 0 -> 8 <= g_want g ->
  mspec (fun s mo => own_g (hb g ++ Y) s mo /\ R s) (gz_init gops g)
        (fun r s mo => (own_g (hb (fst r) ++ Y) s mo /\ R s) /\ g_fd (fst r) = g_fd g).
Proof.
  intros Y g R HR Hs0 Hd0 Hw. unfold gz_init. cbn [gbind gret gzopsMg gmalloc gfresh gfree gd_init2].
  eapply mspec_bind; [apply (g_malloc_spec_R_b3 (hb g ++ Y) (g_want g * 2) R HR); lia|].
  intros [pi|]; cbv beta iota.
  2:{ (* no [in]: gz_error *)
    eapply mspec_bind; [apply (td_gz_error_mem Y g (Some msg_out_of_memory) R HR)|].
    intros g'. apply mspec_ret. intros s mo H. exact H. }
  eapply mspec_bind.
  { eapply mspec_pre; [apply (g_fresh_spec (fun s mo => (own_g (fst pi :: hb g ++ Y) s mo
                                                         /\ g_want g * 2 < 2 ^ 63) /\ R s) pi (g_want g * 2))|].
    intros s mo H. exact H. }
  intros inb. cbv beta zeta.
  apply mspec_pointwise. intros s0 mo0 (((Ho0 & _) & Hr0) & Hib & Hil).
  set (g1 := set_in (mkBuf (Some pi) inb) g).
  assert (Hb1 : hb g1 = hb g) by (apply hb_size0_in; exact Hs0).
  replace (g_direct g1 =? 0) with true by (symmetry; apply Z.eqb_eq; exact Hd0).
  cbv iota.
  eapply mspec_bind; [eapply mspec_pre; [apply (g_malloc_spec_R_b3 (fst pi :: hb g ++ Y) (g_want g1) R HR); cbn; lia
                                        | intros s mo [-> ->]; split; [exact Ho0 | exact Hr0]]|].
  intros [po|]; cbv beta iota.
  2:{ (* no [out]: free [in], gz_error *)
    eapply mspec_bind; [apply (g_free_spec_R_b3 (hb g ++ Y) pi R HR)|].
    intros u.
    eapply mspec_bind.
    { eapply mspec_pre; [apply (td_gz_error_mem Y g1 (Some msg_out_of_memory) R HR)|].
      intros s mo Ho. rewrite Hb1. exact Ho. }
    intros g'. apply mspec_ret. intros s mo H. exact H. }
  eapply mspec_bind.
  { eapply mspec_pre; [apply (g_fresh_spec (fun s mo => (own_g (fst po :: fst pi :: hb g ++ Y) s mo
                                                         /\ g_want g1 < 2 ^ 63) /\ R s) po (g_want g1))|].
    intros s mo H. exact H. }
  intros outb. cbv beta zeta.
  apply mspec_pointwise. intros s1 mo1 (((Ho1 & _) & Hr1) & Hob & Hol).
  set (g2 := set_out (mkBuf (Some po) outb) g1).
  assert (Hb2 : hb g2 = hb g) by (unfold g2; rewrite hb_size0_out by exact Hs0; exact Hb1).
  eapply mspec_bind.
  { eapply mspec_pre; [apply (td_dinit (fst po :: fst pi :: hb g ++ Y) (g_level g2) (g_strategy g2) R HR)|].
    intros s mo [-> ->]. split; [exact Ho1 | exact Hr1]. }
  intros [d|rc]; cbv beta iota.
  - (* the stream: success; the old stream's blocks (if any) leave the account *)
    apply mspec_ret. intros s mo [Ho Hr]. split; [split; [|exact Hr]| reflexivity].
    apply (own_g_app_l_b3 _ (MHandle.zblk gr_dblocks gr_iblocks (s_z (g_strm g)))).
    eapply own_g_perm; [| exact Ho]. unfold g2, g1 in *. cbn [fst snd].
    rewrite !hblk_eq. cbn [set_xnext set_nout set_aout set_size set_z GzDefs.set_strm set_out set_in set_x g_self
                          g_size g_in g_out g_path g_msg g_strm s_z b_ptr g_want].
    rewrite Hs0. replace (g_want g =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    change (0 =? 0) with true. cbn [oblk app zblk]. solve_Permutation.
  - (* no stream: free both, gz_error *)
    eapply mspec_bind.
    { eapply mspec_pre; [apply (g_free_spec_R_b3 (fst pi :: hb g ++ Y) po R HR)|]. intros s mo Ho. exact Ho. }
    intros u.
    eapply mspec_bind; [apply (g_free_spec_R_b3 (hb g ++ Y) pi R HR)|]. intros u'.
    eapply mspec_bind.
    { eapply mspec_pre; [apply (td_gz_error_mem Y g2 (Some msg_out_of_memory) R HR)|].
      intros s mo Ho. rewrite Hb2. exact Ho. }
    intros g'. apply mspec_ret. intros s mo H. exact H.
Qed.

End Init.
