(*                   (zlib 1.4; the HZ restatement, STAGE 1, row 3, part 2): a deflate() call at level 0 keeps the
   new pair ZdHzNewU.HZ14. The twin of                     's piece (b) (HZK_bk .. HZK_core0, HZ_step) for the
   relation ZdHzDefl0U.HZK14, on the frames ZdHzKeep14U / ZdHzFront14U (which carry ds_insert). Model level.
   What differs from the old piece: the old clause was monotone in strstart + matches * w_size; the new one follows
   the stored path's moves themselves:
   - the slide (deflate_stored_slide, and the one inside deflate_stored_used): strstart - w_size, matches + 1, insert
     := strstart when strstart < insert: HZK14's second alternative from matches = 0, its last from matches >= 1;
   - a copy (deflate_stored_used, deflate_stored_mid): strstart + n, insert + MIN n (..): strstart - insert does
     not shrink because MIN n w <= n;
   - a whole window from the input: matches := 2; FULL_FLUSH's CLEAR_HASH: the head is zero.
   HZK14 needs `0 <= matches` to pick its alternative at a slide, so the lemmas are stated for
   [HZKp s t := 0 <= ds_matches s -> HZK14 s t /\ 0 <= ds_matches t].
   [HZ14_deflate0] is what deq_deflate_null0's HZ branch becomes when DEQs is turned to the pair.
   A LEAF; nothing that exists is edited. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateGz DeflateInvKeep DeflateInv
  RefDeflateRel DeflateDeq DeflateDeqLz DeflateDeqCore DeflateDeqApi DeflInvMain DeflateDeqHarness.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU ZdDeflGzU ZdLvKeepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHzKeep14U ZdHzFront14U ZdDeqEarlyU ZdDeqBaseU ZdDeqDeflate2U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdHzNewU ZdHzDefl0U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require RefDeflateHdr5.
Local Open Scope Z_scope.
#[local] Opaque arr_fill arr_blit arr_upd arr_slice arr_init arr_of_list.

(** the projection lemmas this piece needs: ZdDeqDeflate2U's base (local there) and ds_insert's *)
Create HintDb hzdb14 discriminated.
#[local] Hint Rewrite prev_set_strstart head_set_strstart w_size_set_strstart hash_size_set_strstart level_set_strstart strstart_set_strstart : hzdb14.
#[local] Hint Rewrite matches_set_strstart strm_set_strstart prev_set_window head_set_window w_size_set_window hash_size_set_window : hzdb14.
#[local] Hint Rewrite level_set_window strstart_set_window matches_set_window strm_set_window prev_set_matches head_set_matches : hzdb14.
#[local] Hint Rewrite w_size_set_matches hash_size_set_matches level_set_matches strstart_set_matches matches_set_matches strm_set_matches : hzdb14.
#[local] Hint Rewrite prev_set_insert head_set_insert w_size_set_insert hash_size_set_insert level_set_insert strstart_set_insert : hzdb14.
#[local] Hint Rewrite matches_set_insert strm_set_insert prev_set_block_start head_set_block_start w_size_set_block_start hash_size_set_block_start : hzdb14.
#[local] Hint Rewrite level_set_block_start strstart_set_block_start matches_set_block_start strm_set_block_start prev_set_high_water head_set_high_water : hzdb14.
#[local] Hint Rewrite w_size_set_high_water hash_size_set_high_water level_set_high_water strstart_set_high_water matches_set_high_water strm_set_high_water : hzdb14.
#[local] Hint Rewrite prev_set_strm head_set_strm w_size_set_strm hash_size_set_strm level_set_strm strstart_set_strm : hzdb14.
#[local] Hint Rewrite matches_set_strm strm_set_strm prev_set_pending_buf head_set_pending_buf w_size_set_pending_buf hash_size_set_pending_buf : hzdb14.
#[local] Hint Rewrite level_set_pending_buf strstart_set_pending_buf matches_set_pending_buf strm_set_pending_buf prev_set_pending head_set_pending : hzdb14.
#[local] Hint Rewrite w_size_set_pending hash_size_set_pending level_set_pending strstart_set_pending matches_set_pending strm_set_pending : hzdb14.
#[local] Hint Rewrite prev_set_head head_set_head w_size_set_head hash_size_set_head level_set_head strstart_set_head : hzdb14.
#[local] Hint Rewrite matches_set_head strm_set_head : hzdb14.
#[local] Hint Rewrite ZdDeqDeflate2U.prev_set_slid ZdDeqDeflate2U.head_set_slid ZdDeqDeflate2U.w_size_set_slid
  ZdDeqDeflate2U.hash_size_set_slid ZdDeqDeflate2U.level_set_slid ZdDeqDeflate2U.strstart_set_slid
  ZdDeqDeflate2U.matches_set_slid ZdDeqDeflate2U.strm_set_slid : hzdb14.
Lemma insert_set_slid : forall s v, ds_insert (set_slid s v) = ds_insert s. Proof. reflexivity. Qed.
#[local] Hint Rewrite insert_set_strstart insert_set_window insert_set_matches insert_set_insert insert_set_block_start
  insert_set_high_water insert_set_strm insert_set_pending_buf insert_set_pending insert_set_head insert_set_slid : hzdb14.

(*                   (the third bound): HZK14 also says lookahead is kept; the stored path does not write it *)
Lemma lookahead_set_slid : forall s v, ds_lookahead (set_slid s v) = ds_lookahead s. Proof. reflexivity. Qed.
#[local] Hint Rewrite lookahead_set_strstart lookahead_set_window lookahead_set_matches lookahead_set_insert
  lookahead_set_block_start lookahead_set_high_water lookahead_set_strm lookahead_set_pending_buf lookahead_set_pending
  lookahead_set_head lookahead_set_slid : hzdb14.

(*     (        ): the slide's two setters only (a subset of hzdb14), for the first clean-up of its zeta term *)
Create HintDb hzdb14_sl_r30 discriminated.
Create HintDb hzdb14_wc_r30 discriminated.   (* + set_matches / set_insert: HZKp_used's whole-window and copy cases *)
#[local] Hint Rewrite prev_set_strstart head_set_strstart w_size_set_strstart hash_size_set_strstart level_set_strstart strstart_set_strstart matches_set_strstart strm_set_strstart insert_set_strstart lookahead_set_strstart prev_set_window head_set_window w_size_set_window hash_size_set_window level_set_window strstart_set_window matches_set_window strm_set_window insert_set_window lookahead_set_window prev_set_matches head_set_matches w_size_set_matches hash_size_set_matches level_set_matches strstart_set_matches matches_set_matches strm_set_matches insert_set_matches lookahead_set_matches prev_set_insert head_set_insert w_size_set_insert hash_size_set_insert level_set_insert strstart_set_insert matches_set_insert strm_set_insert insert_set_insert lookahead_set_insert : hzdb14_wc_r30.
#[local] Hint Rewrite prev_set_strstart head_set_strstart w_size_set_strstart hash_size_set_strstart level_set_strstart strstart_set_strstart matches_set_strstart strm_set_strstart insert_set_strstart lookahead_set_strstart prev_set_window head_set_window w_size_set_window hash_size_set_window level_set_window strstart_set_window matches_set_window strm_set_window insert_set_window lookahead_set_window : hzdb14_sl_r30.

Lemma MIN_le_l : forall a b, MIN a b <= a.
Proof. intros a b. unfold MIN. destruct (Z.ltb_spec b a); lia. Qed.

(* ZdDeqDeflate2U's local tactic, word for word *)
Local Ltac ifs :=
  repeat match goal with
  | |- context [if ?b then _ else _] => lazymatch b with true => fail | false => fail | _ => destruct b end
  end.

(* ===================================================================== *)
(** ** the relation with the slide counter's sign carried along *)

Definition HZKp (s t : deflate_state) : Prop := 0 <= ds_matches s -> HZK14 s t /\ 0 <= ds_matches t.

Lemma HZKp_refl : forall s, HZKp s s.
Proof. intros s M. split; [apply HZK14_refl | exact M]. Qed.

Lemma HZKp_trans : forall s t u, HZKp s t -> HZKp t u -> HZKp s u.
Proof.
  intros s t u K1 K2 M. destruct (K1 M) as (A & Mt). destruct (K2 Mt) as (B & Mu).
  split; [exact (HZK14_trans _ _ _ A B) | exact Mu].
Qed.

Lemma HZKp_app : forall s t u, HZK14 s t -> 0 <= ds_matches t -> HZKp t u -> HZK14 s u /\ 0 <= ds_matches u.
Proof.
  intros s t u K Mt KU. destruct (KU Mt) as (B & Mu). split; [exact (HZK14_trans _ _ _ K B) | exact Mu].
Qed.

(*     (        ): HZKp through a let, so a let-chain is walked one step at a time (no zeta over the whole term) *)
Lemma HZKp_letZ_r30 : forall s (v : Z) (F : Z -> deflate_state), HZKp s (F v) -> HZKp s (let x := v in F x).
Proof. intros s v F H. exact H. Qed.
Lemma HZKp_let_r30 : forall s (t : deflate_state) (F : deflate_state -> deflate_state),
  HZKp s t -> (forall t', HZKp t' (F t')) -> HZKp s (let x := t in F x).
Proof. intros s t F K KF. exact (HZKp_trans s t (F t) K (KF t)). Qed.
(* the outermost let of the goal, matched syntactically (an `apply` would unify by zeta-reducing the whole term) *)
Local Ltac let_step_r30 :=
  lazymatch goal with
  | |- HZKp ?s (let x := ?v in @?F x) =>
      first [ refine (HZKp_let_r30 s v F _ _) | refine (HZKp_letZ_r30 s v F _) ]; cbv beta
  | |- HZKp _ ?T => lazymatch T with
                    | if _ then _ else _ => idtac "R30-LETSTEP: an if"
                    | _ => idtac "R30-LETSTEP: neither a let nor an if" end; fail
  end.

(** a step that keeps every field the pair reads *)
Lemma HZKp_bk : forall s t, ZdHzKeep14U.hzk14 t = ZdHzKeep14U.hzk14 s -> HZKp s t.
Proof.
  intros s t E M. unfold ZdHzKeep14U.hzk14 in E. injection E as Ep Eh Ew Ehs El Es Em Ei Ek.
  split; [| rewrite Em; exact M].
  unfold HZK14. rewrite Ep, Ew, Ehs, El, Eh, Es, Em, Ei, Ek. repeat split; try reflexivity. left. repeat split; lia.
Qed.

Lemma HZKp_hp : forall s t, ZdHzFront14U.hproj14 t = ZdHzFront14U.hproj14 s -> HZKp s t.
Proof.
  intros s t E M. unfold ZdHzFront14U.hproj14 in E. injection E as Ep Eh Ew Ehs El Es Em Ea Ei Ek.
  split; [| rewrite Em; exact M].
  unfold HZK14. rewrite Ep, Ew, Ehs, El, Eh, Es, Em, Ei, Ek. repeat split; try reflexivity. left. repeat split; lia.
Qed.

(* ===================================================================== *)
(** ** deflate_stored's window bookkeeping *)

(** the slide: strstart - w_size, the counter + 1 (below 2), insert cut to strstart *)
Lemma HZKp_slide_step : forall s, HZKp s
  (let s := set_strstart s (ds_strstart s - ds_w_size s) in
   let s := set_window s (arr_blit (ds_window s) 0 (ds_window s) (ds_w_size s) (ds_strstart s)) in
   let s := if Z.ltb (ds_matches s) 2 then set_matches s (ds_matches s + 1) else s in
   if Z.ltb (ds_strstart s) (ds_insert s) then set_insert s (ds_strstart s) else s).
Proof.
  intros s M. cbv zeta. autorewrite with hzdb14_sl_r30.   (*      the slide's setters first *)
  autorewrite with hzdb14.
  assert (D : ds_matches s = 0 \/ ds_matches s = 1 \/ 2 <= ds_matches s) by lia.
  destruct (Z.ltb_spec (ds_matches s) 2) as [M2 | M2].   (*      `; cbv iota; autorewrite` in sentences *)
  all: cbv iota.
  all: autorewrite with hzdb14_wc_r30.   (*      the setters' projections first *)
  all: autorewrite with hzdb14.
  - match goal with |- context [if Z.ltb ?a ?b then _ else _] => destruct (Z.ltb_spec a b) as [I | I] end; cbv iota.
    + split.
      * unfold HZK14. autorewrite with hzdb14. repeat split; try reflexivity.
        destruct D as [D | [D | D]]; [right; left; repeat split; lia | right; right; right; lia | right; right; right; lia].
      * autorewrite with hzdb14. lia.
    + split.
      * unfold HZK14. autorewrite with hzdb14. repeat split; try reflexivity.
        destruct D as [D | [D | D]]; [right; left; repeat split; lia | right; right; right; lia | right; right; right; lia].
      * autorewrite with hzdb14. lia.
  - match goal with |- context [if Z.ltb ?a ?b then _ else _] => destruct (Z.ltb_spec a b) as [I | I] end; cbv iota.
    + split.
      * unfold HZK14. autorewrite with hzdb14. repeat split; try reflexivity. right; right; right. lia.
      * autorewrite with hzdb14. lia.
    + split.
      * unfold HZK14. autorewrite with hzdb14. repeat split; try reflexivity. right; right; right. lia.
      * autorewrite with hzdb14. lia.
Qed.

Lemma HZKp_slide : forall s have, HZKp s (fst (deflate_stored_slide s have)).
Proof.
  (*     (        ): fst (deflate_stored_slide s have) is HZKp_slide_step's slide at the moved block start *)
  intros s have.
  apply (HZKp_trans s (set_block_start s (ds_block_start s - ds_w_size s))).
  - apply HZKp_bk. reflexivity.
  - exact (HZKp_slide_step (set_block_start s (ds_block_start s - ds_w_size s))).
Qed.

(** what the first loop took directly from the input, put into the window afterwards *)
Lemma HZKp_used : forall s used, HZKp s (deflate_stored_used s used).
Proof.
  (*     (        ): the lets one at a time (HZKp_letZ_r30 / HZKp_let_r30), no zeta over the whole term *)
  intros s used. cbv beta delta [deflate_stored_used].   (* `unfold` would zeta-reduce too *)
  pose proof (wrap32_range (used - cs_avail_in (ds_strm s))) as WR.
  set (u := wrap32 (used - cs_avail_in (ds_strm s))) in *. clearbody u.
  let_step_r30.
  (* the high-water step, last: it keeps every field the pair reads *)
  let_step_r30;
    [| intros t; cbv beta; destruct (ds_high_water t <? ds_strstart t); [apply HZKp_bk; reflexivity | apply HZKp_refl]].
  destruct (u =? 0); cbv beta iota delta [negb]; [apply HZKp_refl|].
  (* the block start, the same *)
  let_step_r30; [| intros t; cbv beta; apply HZKp_bk; reflexivity].
  destruct (Z.leb_spec (ds_w_size s) u) as [WU | WU]; cbv iota.
  - (* the whole window from the input: the counter saturates *)
    intros M. cbv zeta.
    split.   (* the old `split; [..|..]` chain in sentences (`all:` where `;` applied to several goals) *)
    + unfold HZK14.
      autorewrite with hzdb14_wc_r30.   (*      the four setters' projections first *)
      autorewrite with hzdb14.
      repeat split; try reflexivity.
      all: right; right; right; lia.
    + autorewrite with hzdb14. lia.
  - (* the slide (HZKp_slide_step) when the window is full, then the copy *)
    let_step_r30.
    + destruct (ds_window_size s - ds_strstart s <=? u); [apply HZKp_slide_step | apply HZKp_refl].
    + intros s1 M1. cbv beta zeta.
      split; [| autorewrite with hzdb14; exact M1].
      unfold HZK14.
      autorewrite with hzdb14_wc_r30.   (*      the four setters' projections first *)
      autorewrite with hzdb14.
      repeat split; try reflexivity.
      all: left; repeat split; try lia.
      all: match goal with |- context [MIN ?a ?b] => pose proof (MIN_le_l a b) end; lia.
Qed.

(** deflate_stored_mid: an optional slide, a copy of the input into the window (strstart moves up), then the fin *)
Lemma HZKp_mid : forall s flush, 0 <= ZdDeqDeflate2U.ain s -> HZKp s (fst (deflate_stored_mid s flush)).
Proof.
  intros s flush A. unfold deflate_stored_mid. cbv zeta.
  pose proof (wrap32_range (ds_window_size s - ds_strstart s)) as WR.
  set (h0 := wrap32 (ds_window_size s - ds_strstart s)) in *. clearbody h0.
  match goal with |- context [match ?p with pair _ _ => _ end] => destruct p as [s1 h1] eqn:E1 end.
  assert (K1 : HZKp s s1 /\ ZdDeqDeflate2U.ain s1 = ZdDeqDeflate2U.ain s /\ 0 <= h1).
  { revert E1. destruct (_ && _); intros E1.
    - pose proof (HZKp_slide s h0) as K. unfold deflate_stored_slide in E1. cbv zeta in E1.
      revert K. unfold deflate_stored_slide. cbv zeta. rewrite E1. cbn [fst]. intros K. injection E1 as <- <-.
      split; [exact K|].
      split; [unfold ZdDeqDeflate2U.ain; autorewrite with hzdb14; ifs; autorewrite with hzdb14; reflexivity|].
      apply (proj1 (wrap32_range _)).
    - injection E1 as <- <-. split; [apply HZKp_refl | split; [reflexivity | exact (proj1 WR)]]. }
  destruct K1 as (K1 & A1 & H1).
  set (h2 := if cs_avail_in (ds_strm s1) <? h1 then cs_avail_in (ds_strm s1) else h1).
  assert (H2 : 0 <= h2)
    by (unfold h2, ZdDeqDeflate2U.ain in *; destruct (Z.ltb_spec (cs_avail_in (ds_strm s1)) h1); lia).
  clearbody h2.
  set (s2 := if negb (h2 =? 0) then _ else s1).
  assert (K2 : HZKp s1 s2).
  { unfold s2. destruct (negb (h2 =? 0)); [| apply HZKp_refl].
    pose proof (ZdHzKeep14U.hzk14_read_buf s1 (RB_window (ds_strstart s1)) h2) as B.
    destruct (read_buf s1 (RB_window (ds_strstart s1)) h2) as [r n]. cbn [fst] in B.
    apply (HZKp_trans _ r); [apply HZKp_bk; exact B|].
    intros Mr. split; [| autorewrite with hzdb14; exact Mr].
    unfold HZK14. autorewrite with hzdb14. repeat split; try reflexivity. left. repeat split; try lia.
    match goal with |- context [MIN ?a ?b] => pose proof (MIN_le_l a b) end; lia. }
  clearbody s2. apply (HZKp_trans _ _ _ K1). apply (HZKp_trans _ _ _ K2).
  apply HZKp_bk. exact (ZdHzKeep14U.hzk14_deflate_stored_fin s2 flush).
Qed.

Lemma HZKp_stored : forall s flush, 0 <= ZdDeqDeflate2U.ain s -> HZKp s (fst (deflate_stored s flush)).
Proof.
  intros s flush A. unfold deflate_stored. cbv zeta.
  match goal with |- context [deflate_stored_loop ?n s flush ?mb] =>
    pose proof (ZdHzKeep14U.hzk14_deflate_stored_loop n s flush mb) as B;
    pose proof (ZdDeqDeflate2U.ain_loop n s flush mb A) as AL;
    destruct (deflate_stored_loop n s flush mb) as [s1 last] end.
  cbn [fst] in B, AL.
  pose proof (HZKp_trans _ _ _ (HZKp_bk _ _ B) (HZKp_used s1 (cs_avail_in (ds_strm s)))) as K.
  pose proof (ZdDeqDeflate2U.ain_used s1 (cs_avail_in (ds_strm s))) as AU.
  set (s2 := deflate_stored_used s1 (cs_avail_in (ds_strm s))) in *. clearbody s2.
  ifs; cbn [fst]; try exact K.
  apply (HZKp_trans _ _ _ K). apply HZKp_mid. rewrite AU. exact AL.
Qed.

(* ===================================================================== *)
(** ** the block-done bookkeeping, the front and the tail *)

(** FULL_FLUSH's CLEAR_HASH: the head is all zero below hash_size afterwards, whatever strstart and insert then do *)
Lemma HZKp_cleared : forall s t, arr_len (ds_head s) = ds_hash_size s -> ZdHzKeep14U.hzk14 t = ZdHzKeep14U.hzk14 s ->
  forall u, ZdHzKeep14U.hzk14 u = ZdHzKeep14U.hzk14 (clear_hash t) \/
            (exists v, ZdHzKeep14U.hzk14 u = ZdHzKeep14U.hzk14 v /\
                       v = set_insert (set_block_start (set_strstart (clear_hash t) 0) 0) 0) ->
  HZKp s u.
Proof.
  intros s t HL Bt u Hu M.
  unfold ZdHzKeep14U.hzk14 in Bt. injection Bt as Tp Th Tw Ths Tl Ts Tm Ti Tk.
  assert (Fu : ds_prev u = ds_prev t /\ ds_head u = ds_head (clear_hash t) /\ ds_w_size u = ds_w_size t
               /\ ds_hash_size u = ds_hash_size t /\ ds_level u = ds_level t /\ ds_matches u = ds_matches t
               /\ ds_lookahead u = ds_lookahead t).
  { unfold clear_hash in Hu |- *. cbv zeta in Hu |- *.
    destruct Hu as [B | (v & B & ->)]; unfold ZdHzKeep14U.hzk14 in B; injection B as Bp Bh Bw Bhs Bl Bs Bm Bi Bk;
      autorewrite with hzdb14 in *; repeat split; assumption. }
  destruct Fu as (Up & Uh & Uw & Uhs & Ul & Um & Uk).
  split; [| rewrite Um, Tm; exact M].
  unfold HZK14. rewrite Up, Uw, Uhs, Ul, Uk, Tp, Tw, Ths, Tl, Tk. repeat split; try reflexivity.
  - rewrite Uh. unfold clear_hash. cbv zeta. autorewrite with hzdb14. rewrite arr_len_fill, arr_len_set, Th. reflexivity.
  - right; right; left. intros h Hh. rewrite Uh. unfold clear_hash. cbv zeta. autorewrite with hzdb14.
    apply clear_cells; [rewrite Th, Ths; exact HL | lia].
Qed.

(** a syntactic reflexivity: never a conversion over the big model functions *)
Local Ltac synrefl := match goal with |- ?x = ?x => reflexivity end.

Lemma hzk14_slf : forall s v, ZdHzKeep14U.hzk14 (set_last_flush s v) = ZdHzKeep14U.hzk14 s. Proof. reflexivity. Qed.
Lemma hzk14_sst : forall s v, ZdHzKeep14U.hzk14 (set_status s v) = ZdHzKeep14U.hzk14 s. Proof. reflexivity. Qed.

(** blocks_body at level 0: deflate_stored, then the block-done bookkeeping *)
Lemma HZKp_blocks0 : forall s f, ds_level s = 0 -> 0 <= ZdDeqDeflate2U.ain s -> arr_len (ds_head s) = ds_hash_size s ->
  HZKp s (fst (RefDeflateHdr5.blocks_body s f)).
Proof.
  intros s f L0 A HL M. unfold RefDeflateHdr5.blocks_body, run_compress_func.
  rewrite (proj2 (Z.eqb_eq (ds_level s) 0) L0). cbv beta iota.
  pose proof (HZKp_stored s f A M) as K.
  destruct (deflate_stored s f) as [s1 bs]. cbn [fst] in K. destruct K as (K & M1).
  assert (HL1 : arr_len (ds_head s1) = ds_hash_size s1)
    by (destruct K as (_ & _ & Hhs & _ & Hlen & _); rewrite Hlen, Hhs; exact HL).
  apply (HZKp_app s s1 _ K M1). clear K. cbv zeta.
  destruct bs; cbn [block_state_eqb orb]; ifs; cbn [fst];
    first [ match goal with |- HZKp ?a ?a => apply HZKp_refl end
          | apply (HZKp_cleared s1 (tr_stored_block s1 None 0 0) HL1 (ZdHzKeep14U.hzk14_tr_stored_block s1 None 0 0));
            first [ left; rewrite ?hzk14_slf, ?hzk14_sst, ZdHzKeep14U.hzk14_flush_pending; synrefl
                  | right;
                    exists (set_insert (set_block_start (set_strstart (clear_hash (tr_stored_block s1 None 0 0)) 0) 0) 0);
                    split; [rewrite ?hzk14_slf, ?hzk14_sst, ZdHzKeep14U.hzk14_flush_pending; synrefl | synrefl] ]
          | apply HZKp_bk; rewrite ?hzk14_slf, ?hzk14_sst, ?ZdHzKeep14U.hzk14_flush_pending, ?ZdHzKeep14U.hzk14_tr_align,
              ?ZdHzKeep14U.hzk14_tr_stored_block; synrefl ].
Qed.

(** the whole call at level 0: front (kept), blocks_body, tail (kept) *)
Lemma HZKp_core0 : forall gzh s f, ds_level s = 0 -> 0 <= ZdDeqDeflate2U.ain s -> arr_len (ds_head s) = ds_hash_size s ->
  HZKp s (fst (deflate_core_g gzh s f)).
Proof.
  intros gzh s f L0 A HL. rewrite ZdDeqEarlyU.deflate_core_g_front.
  pose proof (ZdHzFront14U.hzf_front gzh s f) as F.
  destruct (ZdDeqEarlyU.front_spec_g gzh s f) as [a rc | a | a]; cbn [ZdHzFront14U.hz_fo_st] in F.
  - cbn [fst]. apply HZKp_hp. exact F.
  - assert (Fa : ds_level a = 0 /\ 0 <= ZdDeqDeflate2U.ain a /\ arr_len (ds_head a) = ds_hash_size a).
    { unfold ZdHzFront14U.hproj14 in F. injection F as Fp Fh Fw Fhs Fl Fs Fm Fa Fi Fk.
      unfold ZdDeqDeflate2U.ain. rewrite Fl, Fa, Fh, Fhs. split; [exact L0 | split; [exact A | exact HL]]. }
    destruct Fa as (La & Aa & Ha).
    apply (HZKp_trans _ a); [apply HZKp_hp; exact F|].
    pose proof (HZKp_blocks0 a f La Aa Ha) as KB.
    destruct (RefDeflateHdr5.blocks_body a f) as [s2 [rc|]]; cbn [fst] in KB |- *; [exact KB|].
    apply (HZKp_trans _ _ _ KB). apply HZKp_hp. exact (ZdHzFront14U.hzf_tail s2 f).
  - apply (HZKp_trans _ a); [apply HZKp_hp; exact F|]. apply HZKp_hp. exact (ZdHzFront14U.hzf_tail a f).
Qed.

(* ===================================================================== *)
(** ** the pair across a level-0 deflate() call (what deq_deflate_null0's HZ branch becomes) *)

Theorem HZ14_deflate0 : forall gzh ds1 ds2 zc f, HZ14 ds1 ds2 -> ds_level ds1 = 0 -> ds_level ds2 = 0 ->
  0 < ds_w_size ds1 -> 0 <= ds_matches ds1 -> 0 <= ds_matches ds2 ->
  arr_len (ds_head ds1) = ds_hash_size ds1 -> arr_len (ds_head ds2) = ds_hash_size ds2 ->
  HZ14 (fst (deflate_gm gzh ds1 zc f)) (fst (deflate_gm gzh ds2 zc f)).
Proof.
  intros gzh ds1 ds2 zc f H L1 L2 Hws M1 M2 HL1 HL2.
  assert (KZ : forall ds, ds_level ds = 0 -> arr_len (ds_head ds) = ds_hash_size ds ->
                 HZKp ds (fst (deflate_gm gzh ds zc f))).
  { intros ds Lz Hz. unfold deflate_gm. cbv zeta. set (st := cstrm_of_call zc).
    pose proof (HZKp_core0 gzh (set_strm ds st) f) as K.
    destruct (deflate_core_g gzh (set_strm ds st) f) as [r rc]. cbn [fst] in K |- *.
    apply (HZKp_trans _ (set_strm ds st)); [apply HZKp_bk; reflexivity|].
    apply K; [exact Lz | unfold ZdDeqDeflate2U.ain, st; cbn; apply zlength_nonneg | exact Hz]. }
  destruct (KZ ds1 L1 HL1 M1) as (K1 & _). destruct (KZ ds2 L2 HL2 M2) as (K2 & _).
  destruct K2 as (P2 & _).
  exact (HZ14_step0 ds1 ds2 _ _ H L1 Hws K1 P2).
Qed.
