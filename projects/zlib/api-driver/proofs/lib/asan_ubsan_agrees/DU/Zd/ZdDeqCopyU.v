(* unit-d (Part D, E17 row DEQ_deflateCopy,          ): the twin congruence of the model's deflateCopy under hooksD with two
   allocation oracles (         's ZGrel: the same ghost, the grants the same blocks), in DEQ_deflateInit2's orientation
   (ZdDeqInitU.dinit_rel): the g1 run is the walk's twin, the g2 run the model's (zliftD_G_srel's m1 / m2), and DEQs
   relates the model state to the twin. The copy is the source with the five granted blocks, the same on both sides, so
   twin sources give twin copies, with the same return code. NEW. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface DeflateState Deflate DeflateApi2 DeflateDeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ModelRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZHooksD ZGrel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU ZdDeqBaseU.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** the copy's block fields *)
Definition dcpy (s : deflate_state) (b0 bw bp bh bb : blk) : deflate_state :=
  set_pending_buf_blk (set_head_blk (set_prev_blk (set_window_blk (set_self_blk s b0) (Some bw)) (Some bp)) (Some bh)) (Some bb).

(** projections through the five block setters, lazily (cbn refolds a setter no projection reduces: no blow-up) *)
Local Ltac dcpy_cbn := cbn [ds_status ds_pending_buf ds_pending_buf_size ds_pending_out ds_pending ds_wrap ds_gzhead ds_gzindex
  ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask ds_window ds_window_size ds_prev ds_head ds_ins_h ds_hash_size ds_hash_bits
  ds_hash_mask ds_hash_shift ds_block_start ds_match_length ds_prev_match ds_match_available ds_strstart ds_match_start ds_lookahead
  ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level ds_strategy ds_good_match ds_nice_match ds_dyn_ltree_fc
  ds_dyn_ltree_dl ds_dyn_dtree_fc ds_dyn_dtree_dl ds_bl_tree_fc ds_bl_tree_dl ds_l_max_code ds_d_max_code ds_bl_max_code ds_bl_count
  ds_heap ds_heap_len ds_heap_max ds_depth ds_lit_bufsize ds_sym_next ds_sym_end ds_opt_len ds_static_len ds_matches ds_insert
  ds_bi_buf ds_bi_valid ds_high_water ds_self_blk ds_window_blk ds_prev_blk ds_head_blk ds_pending_buf_blk ds_strm
  set_self_blk set_window_blk set_prev_blk set_head_blk set_pending_buf_blk].

Lemma DREL_dcpy : forall s1 s2 b0 bw bp bh bb, DREL s1 s2 -> DREL (dcpy s1 b0 bw bp bh bb) (dcpy s2 b0 bw bp bh bb).
Proof.
  intros s1 s2 b0 bw bp bh bb (C & REST). unfold DREL, DRELh, dcoreq, dcpy in *. dcpy_cbn.
  (*                (      G12,     speed fix; statement unchanged): component by component instead of congruence over
     the 45 components of dcoreq (3.0 s u); the steps in separate sentences (one sentence was 1.93-2.12 s u at load
     250-300) *)
  split; [| exact REST].
  injection C; intros.
  repeat (match goal with |- (_, _) = (_, _) => apply (f_equal2 (@pair _ _)) end).
  all: first [reflexivity | assumption | (symmetry; assumption) | congruence].
Qed.

Lemma DEQs_dcpy : forall s1 s2 b0 bw bp bh bb, DEQs s1 s2 -> DEQs (dcpy s1 b0 bw bp bh bb) (dcpy s2 b0 bw bp bh bb).
Proof.
  intros s1 s2 b0 bw bp bh bb DQ.
  apply (DEQs_by s1 s2); [exact DQ| apply DREL_dcpy; exact (proj1 DQ)| reflexivity| reflexivity|].
  (* r16 (            ): DEQs' deq_gze; dcpy keeps the status and gzindex *)
  destruct DQ as (_ & _ & _ & _ & _ & _ & _ & GZ). intros E. destruct s1, s2; exact (GZ E).
Qed.

(** E17 DEQ_deflateCopy: the relation (dinit_rel's shape at deflateCopy's result type) *)
Definition dcopy_rel (r1 r2 : option deflate_state * Z) : Prop :=
  snd r2 = snd r1 /\ match fst r1, fst r2 with Some s1, Some s2 => DEQs s2 s1 | None, None => True | _, _ => False end.

Section Run.
  Variables (req g1 g2 : Z -> Z -> Z).

  Lemma try_free_srelC : forall b,
    ModelRel.srel eq (try_free (ZHooksD.hooksD req g1) b) (try_free (ZHooksD.hooksD req g2) b).
  Proof. intros [b|]; [apply ZGrel.srel_zfree_hooksD | apply ModelRel.srel_ret; reflexivity]. Qed.

  Theorem DEQ_deflateCopy : forall ds1 ds2, DEQs ds2 ds1 ->
    ModelRel.srel dcopy_rel (deflateCopy_m (ZHooksD.hooksD req g1) ds1) (deflateCopy_m (ZHooksD.hooksD req g2) ds2).
  Proof.
    intros ds1 ds2 DQ. unfold deflateCopy_m.
    pose proof (proj1 DQ) as DR. unfold DREL, DRELh, dcoreq in DR. destruct DR as (C & _).
    assert (Est : ds_status ds1 = ds_status ds2) by (injection C; intros; congruence).
    assert (Ews : ds_w_size ds1 = ds_w_size ds2) by (injection C; intros; congruence).
    assert (Ehs : ds_hash_size ds1 = ds_hash_size ds2) by (injection C; intros; congruence).
    assert (Elb : ds_lit_bufsize ds1 = ds_lit_bufsize ds2) by (injection C; intros; congruence).
    replace (deflateStateCheck ds1) with (deflateStateCheck ds2) by (unfold deflateStateCheck; rewrite Est; reflexivity).
    destruct (deflateStateCheck ds2); [apply ModelRel.srel_ret; split; [reflexivity| exact I]|].
    rewrite Ews, Ehs, Elb.
    eapply ZGrel.srel_bind; [apply ZGrel.srel_zalloc_hooksD|]. intros r0 r0' H0.
    destruct r0 as [[b0 x0]|], r0' as [[b0' x0']|]; cbn [ZGrel.AQD] in H0; try contradiction;
      [subst b0'| apply ModelRel.srel_ret; split; [reflexivity| exact I]].
    eapply ZGrel.srel_bind; [apply ZGrel.srel_zalloc_hooksD|]. intros rw rw' Hw.
    eapply ZGrel.srel_bind; [apply ZGrel.srel_zalloc_hooksD|]. intros rp rp' Hp.
    eapply ZGrel.srel_bind; [apply ZGrel.srel_zalloc_hooksD|]. intros rh rh' Hh.
    eapply ZGrel.srel_bind; [apply ZGrel.srel_zalloc_hooksD|]. intros rb rb' Hb.
    destruct rw as [[bw xw]|], rw' as [[bw' xw']|]; cbn [ZGrel.AQD] in Hw; try contradiction; try subst bw';
    destruct rp as [[bp xp]|], rp' as [[bp' xp']|]; cbn [ZGrel.AQD] in Hp; try contradiction; try subst bp';
    destruct rh as [[bh xh]|], rh' as [[bh' xh']|]; cbn [ZGrel.AQD] in Hh; try contradiction; try subst bh';
    destruct rb as [[bb xb]|], rb' as [[bb' xb']|]; cbn [ZGrel.AQD] in Hb; try contradiction; try subst bb';
    cbn [option_map fst].
    (* all four granted: the copies, twins *)
    1: { apply ModelRel.srel_ret. split; [reflexivity|]. cbn [fst]. exact (DEQs_dcpy ds2 ds1 b0 bw bp bh bb DQ). }
    (* a grant refused: the same frees on both sides, no copy *)
    all: do 4 (eapply ZGrel.srel_bind; [apply try_free_srelC| intros _ _ _]);
         eapply ZGrel.srel_bind; [apply ZGrel.srel_zfree_hooksD| intros _ _ _];
         apply ModelRel.srel_ret; split; [reflexivity| exact I].
  Qed.
End Run.
