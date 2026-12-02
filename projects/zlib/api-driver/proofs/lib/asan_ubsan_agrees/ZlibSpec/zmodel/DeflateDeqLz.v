(* [comment removed for export] *)
(* [comment removed for export] *)
(*                      (                    , via         ): the REPLAY-FREE edition of this text. Every lemma
   that was a replayed proof term (WAG_of_HWI, slide_hash_loop_cell / _agree / _prev_agree, fw_slide0_rel,
   agree_upd_max, read_buf_window_rel) is proved here from its statement by tactics, and the replay import and its
   Ltac are gone. Statements unchanged (About of every name identical to the       text         ); new helper lemmas
   wrap32_small_dq, fw_slide0_nf, blit_agree_dq and the Ltac dqcbn, before Section FW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqBits.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

#[global] Opaque arr_fill arr_blit arr_upd arr_slice arr_init arr_of_list.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition HWI (s : deflate_state) : Prop :=
  ds_strstart s + ds_lookahead s <= ds_high_water s
  /\ (ds_level s <> 0 -> MIN_LOOKAHEAD <= ds_lookahead s ->
      Z.min (ds_strstart s + ds_lookahead s + WIN_INIT) (ds_window_size s) <= ds_high_water s).

(* [comment removed for export] *)
Definition WAG (s1 s2 : deflate_state) : Prop :=
  agree 0 (Z.max (ds_high_water s1) (ds_strstart s1 + ds_lookahead s1)) (ds_window s1) (ds_window s2).

Lemma WAG_of_HWI : forall s1 s2, DREL s1 s2 -> ds_strstart s1 + ds_lookahead s1 <= ds_high_water s1 -> WAG s1 s2.
Proof.
  (*                      (             the replay-free edition): DREL's window clause, at its own bound *)
  intros s1 s2 D H. unfold DREL, DRELh in D. destruct D as (_ & _ & _ & _ & _ & W & _).
  unfold WAG. rewrite Z.max_l by exact H. exact W.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma slide_hash_loop_cell : forall f a n ws i,
  Z.of_nat f = n -> 0 <= n <= arr_len a ->
  arr_get (slide_hash_loop f a n ws) i
  = if (0 <=? i) && (i <? n) then wrap16 (if ws <=? arr_get a i then arr_get a i - ws else NIL) else arr_get a i.
Proof.
  (*                       FillWinModel's cell lemma with its shm unfolded *)
  intros f a n ws i Hf Hn. rewrite (FillWinModel.slide_hash_loop_get f a ws i n) by lia. reflexivity.
Qed.

Lemma slide_hash_loop_agree : forall f a b n ws K, Z.of_nat f = n -> 0 <= n <= arr_len a -> arr_len b = arr_len a ->
  agree 0 K a b -> agree 0 K (slide_hash_loop f a n ws) (slide_hash_loop f b n ws).
Proof.
  (*                       cell by cell (slide_hash_loop_cell), the two cells agreeing below K *)
  intros f a b n ws K Hf Hn Hl AG i Hi.
  rewrite (slide_hash_loop_cell f b n ws i) by lia. rewrite (slide_hash_loop_cell f a n ws i) by lia.
  rewrite (AG i Hi). reflexivity.
Qed.

Lemma slide_hash_loop_prev_agree : forall f p1 p2 ws Ins B,
  Z.of_nat f = ws -> 0 < ws -> arr_len p1 = ws -> arr_len p2 = ws ->
  prev_agree Ins B ws p1 p2 ->
  prev_agree (fun p => Ins (p + ws) /\ 0 < p) (B - ws) ws (slide_hash_loop f p1 ws ws) (slide_hash_loop f p2 ws ws).
Proof.
  (*                       the slid cell at p mod ws is the old cell at (p + ws) mod ws, where the old relation holds *)
  intros f p1 p2 ws Ins B Hf Hws L1 L2 PA p [Hp Hp0] Hlt.
  assert (M : 0 <= p mod ws < ws) by (apply Z.mod_pos_bound; lia).
  rewrite (slide_hash_loop_cell f p2 ws ws (p mod ws)) by lia.
  rewrite (slide_hash_loop_cell f p1 ws ws (p mod ws)) by lia.
  assert (E : arr_get p2 (p mod ws) = arr_get p1 (p mod ws)).
  { rewrite <- (Z_mod_plus_full p 1 ws). replace (p + 1 * ws) with (p + ws) by lia. apply PA; [exact Hp| lia]. }
  rewrite E. reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(*                         (the slid landing, m25: fw_slide_rel's Qed ran past 1200 s against the 1.4 fw_slide):
   DREL and WAG never read slid, so they survive zlib 1.4's slid store on both sides *)
Lemma DREL_set_slid : forall a b v w, DREL a b -> DREL (set_slid a v) (set_slid b w).
Proof. intros [] [] v w H. exact H. Qed.
Lemma WAG_set_slid : forall a b v w, WAG a b -> WAG (set_slid a v) (set_slid b w).
Proof. intros [] [] v w H. exact H. Qed.

(*                      (             the replay-free edition of this text): the facts fw_slide0_rel and
   read_buf_window_rel are proved from. fw_slide0 as ONE setter chain (its conditional insert store moved into the
   stored value), the window shift's agreement, and the projections through the setters. *)
Ltac dqcbn := cbn [ds_status ds_pending_buf ds_pending_buf_size ds_pending_out ds_pending ds_wrap
  ds_gzhead ds_gzindex ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask ds_window ds_window_size ds_prev ds_head
  ds_ins_h ds_hash_size ds_hash_bits ds_hash_mask ds_hash_shift ds_block_start ds_match_length ds_prev_match
  ds_match_available ds_strstart ds_match_start ds_lookahead ds_prev_length ds_max_chain_length ds_max_lazy_match
  ds_level ds_strategy ds_good_match ds_nice_match ds_dyn_ltree_fc ds_dyn_ltree_dl ds_dyn_dtree_fc ds_dyn_dtree_dl
  ds_bl_tree_fc ds_bl_tree_dl ds_l_max_code ds_d_max_code ds_bl_max_code ds_bl_count ds_heap ds_heap_len ds_heap_max
  ds_depth ds_lit_bufsize ds_sym_next ds_sym_end ds_opt_len ds_static_len ds_matches ds_insert ds_bi_buf ds_bi_valid
  ds_high_water ds_self_blk ds_window_blk ds_prev_blk ds_head_blk ds_pending_buf_blk ds_strm ds_slid
  set_window set_match_start set_strstart set_block_start set_insert set_head set_prev set_strm set_lookahead fst snd].

Lemma wrap32_small_dq : forall z, 0 <= z < 4294967296 -> wrap32 z = z.
Proof. intros z Hz. unfold wrap32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

Lemma fw_slide0_nf : forall s ws more, fw_slide0 s ws more =
  set_prev (set_head (set_insert (set_block_start (set_strstart (set_match_start
    (set_window s (arr_blit (ds_window s) 0 (ds_window s) ws (wrap32 (ws - more))))
    (wrap32 (ds_match_start s - ws))) (ds_strstart s - ws)) (ds_block_start s - ws))
    (if ds_strstart s - ws <? ds_insert s then ds_strstart s - ws else ds_insert s))
    (slide_hash_loop (Z.to_nat (ds_hash_size s)) (ds_head s) (ds_hash_size s) (ds_w_size s)))
    (slide_hash_loop (Z.to_nat (ds_w_size s)) (ds_prev s) (ds_w_size s) (ds_w_size s)).
Proof.
  intros [] ws more. unfold fw_slide0. cbn.
  match goal with |- context [?a <? ?b] => destruct (a <? b) end; reflexivity.
Qed.

(** the window shift (arr_blit w 0 w ws n) keeps an agreement: below n from the source's agreement above ws, above n
    from the old one *)
Lemma blit_agree_dq : forall (w1 w2 : arr) ws n H M, arr_len w2 = arr_len w1 -> 0 <= ws -> 0 <= n -> n <= arr_len w1 ->
  ws + n <= M -> agree 0 M w1 w2 -> agree 0 H w1 w2 -> agree 0 (Z.max H n) (arr_blit w1 0 w1 ws n) (arr_blit w2 0 w2 ws n).
Proof.
  intros w1 w2 ws n H M L Hws Hn HnL HM AM AH i Hi.
  rewrite (arr_get_blit w2 0 w2 ws n i), (arr_get_blit w1 0 w1 ws n i). unfold arr_inb. rewrite L.
  destruct (Z.leb_spec 0 i); destruct (Z.ltb_spec i (0 + Z.max 0 n)); destruct (Z.ltb_spec i (arr_len w1)); cbn [andb].
  all: first [ (apply AM; lia) | (apply AH; lia) ].
Qed.
Section FW.
  Variables (ws hs : Z).
  Hypothesis POW : exists k, 0 <= k /\ ws = 2 ^ k.

(* [comment removed for export] *)

  Lemma fw_slide0_rel : forall s1 s2 more,
    DREL s1 s2 -> WAG s1 s2 -> fw_wf ws hs s1 ->
    ws + (ws - 262) <= ds_strstart s1 -> more = 2 * ws - ds_lookahead s1 - ds_strstart s1 ->
    DREL (fw_slide0 s1 ws more) (fw_slide0 s2 ws more) /\ WAG (fw_slide0 s1 ws more) (fw_slide0 s2 ws more).
Proof.
(*                      (           ): proved from the statement (no replay): fw_slide0 as one setter chain
   (fw_slide0_nf), then DREL clause by clause: the core fields by C's field equations, the window by blit_agree_dq (the
   twin agreement WAG above ws, DREL's own below the high-water mark), head / prev by slide_hash_loop_agree /
   hc_inv_slide / slide_hash_loop_prev_agree, the rest unchanged *)
    intros s1 s2 more D Wg WF Hss Hmore.
    destruct WF as [Wws Wwsr Wwl Wwsz Wpl Wwm Whs Whsr Whl Whm Whsh Wins Wlook Wsl Wms Wih Whw Wni Wai Winl Wti Wwr
                    Wad1 Wad2 Wwb Wpb Whb Wib].
    unfold DREL, DRELh in D. destruct D as (C & MS & PM & LEN & HD & WIN & PB & SB & FL & FD & FB & PRV).
    destruct LEN as (Lw & Lp & Lh & Lb & Llf & Lld & Ldf & Ldd & Lbf & Lbd & Lbc & Lhp & Ldp).
    pose proof C as C0. unfold dcoreq in C0.
    assert (Ews2 : ds_w_size s2 = ds_w_size s1) by (injection C0; intros; congruence).
    assert (Ehs : ds_hash_size s2 = ds_hash_size s1) by (injection C0; intros; congruence).
    assert (Hn : wrap32 (ws - more) = ds_strstart s1 + ds_lookahead s1 - ws) by (rewrite wrap32_small_dq; lia).
    rewrite (fw_slide0_nf s1), (fw_slide0_nf s2).
    unfold DREL, DRELh, dcoreq, WAG. dqcbn. rewrite Hn.
    split; [split|].
    - (* the core fields: every field equation of C, then the two tuples are the same *)
      clear - C0. injection C0; intros.
      repeat match goal with H : _ = _ |- _ => rewrite H; clear H end.
      reflexivity.
    - split; [intros Hm; rewrite (MS Hm); reflexivity|].
      split; [exact PM|].
      split; [rewrite !arr_len_blit, !FillWinModel.slide_hash_loop_len; repeat split; assumption|].
      split; [rewrite Ehs, Ews2; apply slide_hash_loop_agree; [lia| lia| exact Lh| exact HD]|].
      split.
      { apply (agree_mono 0 (Z.max (ds_high_water s1) (ds_strstart s1 + ds_lookahead s1 - ws))); [| lia| apply Z.le_max_l].
        apply (blit_agree_dq _ _ ws _ _ (Z.max (ds_high_water s1) (ds_strstart s1 + ds_lookahead s1)));
          [exact Lw| lia| lia| lia| lia| exact Wg| exact WIN]. }
      split; [exact PB|]. split; [exact SB|]. split; [exact FL|]. split; [exact FD|]. split; [exact FB|].
      intros Hl. destruct (PRV Hl) as (Ins & HC & PA).
      rewrite Ews2. rewrite ?Z.add_0_r in HC, PA |- *. rewrite ?Wws in HC, PA |- *.
      exists (fun p => Ins (p + ws) /\ 0 < p). split.
      + apply hc_inv_slide; [exact HC| lia| lia| lia| lia| lia| intros j Hj; apply Whb; lia| intros j Hj; apply Wpb; lia].
      + apply slide_hash_loop_prev_agree; [lia| lia| lia| lia| exact PA].
    - replace (ds_strstart s1 - ws + ds_lookahead s1) with (ds_strstart s1 + ds_lookahead s1 - ws) by lia.
      apply (blit_agree_dq _ _ ws _ _ (Z.max (ds_high_water s1) (ds_strstart s1 + ds_lookahead s1)));
        [exact Lw| lia| lia| lia| lia| exact Wg| exact WIN].
Qed.

  (*                          the 1.4 slide (slide_hash ends with slid := 1) from the 1.3.1-body relation; the two
     results are generalized to variables first (an exact against the unfolded bodies hangs, as in FillWinModel) *)
  Lemma fw_slide_rel : forall s1 s2 more,
    DREL s1 s2 -> WAG s1 s2 -> fw_wf ws hs s1 ->
    ws + (ws - 262) <= ds_strstart s1 -> more = 2 * ws - ds_lookahead s1 - ds_strstart s1 ->
    DREL (fw_slide s1 ws more) (fw_slide s2 ws more) /\ WAG (fw_slide s1 ws more) (fw_slide s2 ws more).
  Proof.
    intros s1 s2 more H1 H2 H3 H4 H5. rewrite !fw_slide_eq.
    pose proof (fw_slide0_rel s1 s2 more H1 H2 H3 H4 H5) as F.
    generalize dependent (fw_slide0 s1 ws more). generalize dependent (fw_slide0 s2 ws more).
    intros X2 X1 [D W].
    exact (conj (DREL_set_slid X1 X2 1 1 D) (WAG_set_slid X1 X2 1 1 W)).
  Qed.
End FW.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma agree_upd_max : forall K (a b : arr) o l, agree 0 K a b -> arr_len b = arr_len a -> 0 <= o <= K ->
  o + zlength l <= arr_len a ->
  agree 0 (Z.max K (o + zlength l)) (arr_upd a o l) (arr_upd b o l).
Proof.
  (*                       cell by cell (arr_get_upd); outside the written run the cell is below K *)
  intros K a b o l AG HL Ho Hl i Hi.
  rewrite (arr_get_upd l a o i 0), (arr_get_upd l b o i 0). unfold arr_inb. rewrite HL.
  destruct (Z.leb_spec o i); destruct (Z.ltb_spec i (o + zlength l)); destruct (Z.leb_spec 0 i);
    destruct (Z.ltb_spec i (arr_len a)); cbn [andb]; try reflexivity; apply AG; lia.
Qed.

Lemma read_buf_window_rel : forall s1 s2 more,
  DREL s1 s2 -> WAG s1 s2 -> 0 <= more -> 0 <= ds_strstart s1 + ds_lookahead s1 ->
  ds_strstart s1 + ds_lookahead s1 + more <= arr_len (ds_window s1) -> 0 <= cs_avail_in (ds_strm s1) ->
  let r1 := read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more in
  let r2 := read_buf s2 (RB_window (ds_strstart s2 + ds_lookahead s2)) more in
  snd r2 = snd r1
  /\ DREL (set_lookahead (fst r1) (ds_lookahead (fst r1) + snd r1)) (set_lookahead (fst r2) (ds_lookahead (fst r2) + snd r2))
  /\ WAG (set_lookahead (fst r1) (ds_lookahead (fst r1) + snd r1)) (set_lookahead (fst r2) (ds_lookahead (fst r2) + snd r2))
  /\ 0 <= snd r1 <= more.
Proof.
(*                      (           ): proved from the statement (no replay): read_buf unfolded at RB_window, s2's stream
   rewritten to s1's (C), then the zero-length case and the copying case; the window by agree_upd_max (WAG below the
   written run's end) *)
  intros s1 s2 more D Wg Hm H0 Hlen Hai. cbv zeta.
  unfold DREL, DRELh in D. destruct D as (C & MS & PM & LEN & HD & WIN & PB & SB & FL & FD & FB & PRV).
  destruct LEN as (Lw & Lp & Lh & Lb & Llf & Lld & Ldf & Ldd & Lbf & Lbd & Lbc & Lhp & Ldp).
  pose proof C as C0. unfold dcoreq in C0.
  assert (Ess : ds_strstart s2 = ds_strstart s1) by (injection C0; intros; congruence).
  assert (Ela : ds_lookahead s2 = ds_lookahead s1) by (injection C0; intros; congruence).
  assert (Est : ds_strm s2 = ds_strm s1) by (injection C0; intros; congruence).
  unfold read_buf, DREL, DRELh, dcoreq, WAG. dqcbn.
  rewrite ?Est.
  remember (if more <? cs_avail_in (ds_strm s1) then more else cs_avail_in (ds_strm s1)) as len eqn:Elen.
  assert (LR : 0 <= len <= more) by (subst len; destruct (Z.ltb_spec more (cs_avail_in (ds_strm s1))); lia).
  destruct (Z.eqb_spec len 0) as [Z0|NZ]; dqcbn.
  - (* nothing read: the states are the inputs, lookahead + 0 *)
    split; [reflexivity|]. split; [|split; [|lia]].
    + split.
      * clear - C0. injection C0; intros.
        repeat match goal with H : _ = _ |- _ => rewrite H; clear H end.
        reflexivity.
      * split; [exact MS|]. split; [exact PM|]. split; [repeat split; assumption|]. split; [exact HD|].
        split; [exact WIN|]. split; [exact PB|]. split; [exact SB|]. split; [exact FL|]. split; [exact FD|].
        split; [exact FB| exact PRV].
    + rewrite Z.add_0_r. exact Wg.
  - (* len bytes copied into both windows at the same offset *)
    rewrite ?Ess, ?Ela.
    split; [reflexivity|]. split; [|split; [|exact LR]].
    + split.
      * clear - C0. injection C0; intros.
        repeat match goal with H : _ = _ |- _ => rewrite H; clear H end.
        reflexivity.
      * split; [exact MS|]. split; [exact PM|].
        split; [rewrite !arr_len_upd; repeat split; assumption|].
        split; [exact HD|].
        split.
        { match goal with |- agree 0 _ (arr_upd _ ?o ?l) _ =>
            assert (ZL : zlength l = len) by (rewrite arr_slice_length; lia);
            apply (agree_mono 0 (Z.max (Z.max (ds_high_water s1) (ds_strstart s1 + ds_lookahead s1)) (o + zlength l)));
              [apply agree_upd_max; [exact Wg| exact Lw| lia| rewrite ZL; lia] | lia | lia]
          end. }
        split; [exact PB|]. split; [exact SB|]. split; [exact FL|]. split; [exact FD|]. split; [exact FB| exact PRV].
    + match goal with |- agree 0 _ (arr_upd _ ?o ?l) _ =>
        assert (ZL : zlength l = len) by (rewrite arr_slice_length; lia);
        apply (agree_mono 0 (Z.max (Z.max (ds_high_water s1) (ds_strstart s1 + ds_lookahead s1)) (o + zlength l)));
          [apply agree_upd_max; [exact Wg| exact Lw| lia| rewrite ZL; lia] | lia | rewrite ZL; lia]
      end.
Qed.
