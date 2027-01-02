(*              (RDI r3, the LZ0s frame, part e,           ): LZ0s through deflate_core_g and deflate_gm.
   [LZW] is r_lz0s without its lookahead-0 case on the slow class (which needs DI's di_slow of the result): every
   compress function keeps it (stored / huff / rle / fast write no lazy field but match_length, which stays below
   MIN_MATCH and never 1; slow keeps ZdRdiLz0dU.SI), the blocks' epilogue keeps it (the full-flush reset of strstart
   and block_start comes after a block_done, which leaves no pending match), and the front and the tail keep the
   eight fields (C''s ZdCpFrontU pf5, ZdRdiLz0aU pf4). [lz0s_core_g]: r_lz0s across deflate_core_g, given the
   input's block_start <= strstart and di_maslow, and the result's di_slow bound. Model level, image free. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSetters DeflateGz DeflateInvKeep
  RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr5 DeflateDeqCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqEarlyU ZdRdiLz0bU ZdRdiLz0cU ZdRdiLz0dU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU ZdRdiLz0aU ZdCpFrontU ZdHdrpApiU.
Import ListNotations.
Local Open Scope Z_scope.

Definition LZW (s : deflate_state) : Prop :=
  (ds_match_length s = 0 \/ 2 <= ds_match_length s)
  /\ (ds_prev_length s = 0 \/ 2 <= ds_prev_length s)
  /\ (~ ZdRdiDefU.r_slowlz s -> ds_match_length s < MIN_MATCH /\ ds_prev_length s < MIN_MATCH)
  /\ (ds_match_available s <> 0 -> ds_block_start s < ds_strstart s)
  /\ (MIN_MATCH <= ds_prev_length s -> ds_prev_length s < ds_match_length s).

Lemma lzw_keep : forall x y, LZW x -> pz y = pz x ->
  (ds_match_available x = 0 \/ ds_strstart y - ds_block_start y = ds_strstart x - ds_block_start x) -> LZW y.
Proof.
  intros x y (A1 & A2 & A3 & A4 & A5) P D. unfold pz in P. injection P as P1 P2 P3 P4 P5. unfold LZW.
  assert (SL : ZdRdiDefU.r_slowlz y <-> ZdRdiDefU.r_slowlz x)
    by (unfold ZdRdiDefU.r_slowlz, DeflateInv.lz_strat; rewrite P4, P5; reflexivity).
  rewrite P1, P2, P3.
  split; [exact A1|]. split; [exact A2|]. split; [intros N; apply A3; intros X; apply N, SL, X|].
  split; [intros H; destruct D as [D|D]; [exfalso; exact (H D) | specialize (A4 H); lia] | exact A5].
Qed.

(** the front's and the tail's transport: pf5 (strstart, block_start, lookahead, avail_in, level) and pf4
    (match_available, match_length, prev_length, strategy) kept *)
Lemma tr_45 : forall x y, ZdCpFrontU.pf5 y = ZdCpFrontU.pf5 x -> ZdRdiLz0aU.pf4 y = ZdRdiLz0aU.pf4 x ->
  pz y = pz x /\ ds_strstart y = ds_strstart x /\ ds_block_start y = ds_block_start x.
Proof.
  intros x y E5 E4. unfold ZdCpFrontU.pf5 in E5. unfold ZdRdiLz0aU.pf4 in E4.
  injection E5 as Q1 Q2 _ _ Q5. injection E4 as R1 R2 R3 R4. unfold pz. rewrite Q5, R1, R2, R3, R4.
  split; [reflexivity|]. split; assumption.
Qed.

Definition PRE (s : deflate_state) : Prop :=
  LZW s /\ ds_block_start s <= ds_strstart s /\ (ds_match_available s <> 0 -> ZdRdiDefU.r_slowlz s).

Lemma PRE_tr : forall x y, PRE x -> pz y = pz x -> ds_strstart y = ds_strstart x -> ds_block_start y = ds_block_start x ->
  PRE y.
Proof.
  intros x y (A & B & C) P E1 E2. split; [apply (lzw_keep x y A P); right; lia|]. split; [lia|].
  unfold pz in P. injection P as P1 _ _ P4 P5. unfold ZdRdiDefU.r_slowlz, DeflateInv.lz_strat in *.
  rewrite P1, P4, P5. exact C.
Qed.

(** * The compress functions *)
Theorem rcf_lzw : forall s f, PRE s ->
  LZW (fst (run_compress_func s f))
  /\ (snd (run_compress_func s f) <> need_more -> ds_match_available (fst (run_compress_func s f)) = 0).
Proof.
  intros s f (W & B & M).
  pose proof W as (A1 & A2 & A3 & A4 & A5).
  assert (MA0 : ~ ZdRdiDefU.r_slowlz s -> ds_match_available s = 0)
    by (intros N; destruct (Z.eq_dec (ds_match_available s) 0) as [E|E]; [exact E | exfalso; exact (N (M E))]).
  unfold run_compress_func.
  destruct (ds_level s =? 0) eqn:L0.
  { (* stored *)
    apply Z.eqb_eq in L0.
    assert (NS : ~ ZdRdiDefU.r_slowlz s) by (unfold ZdRdiDefU.r_slowlz; lia).
    pose proof (pz_deflate_stored s f) as P. specialize (MA0 NS).
    split; [apply (lzw_keep s _ W P); left; exact MA0 |].
    intros _. unfold pz in P. injection P as P1 _ _ _ _. congruence. }
  destruct (ds_strategy s =? Z_HUFFMAN_ONLY) eqn:SH.
  { apply Z.eqb_eq in SH.
    assert (NS : ~ ZdRdiDefU.r_slowlz s) by (unfold ZdRdiDefU.r_slowlz, DeflateInv.lz_strat; tauto).
    destruct (huff_res s f) as (P & ML). specialize (MA0 NS). specialize (A3 NS).
    unfold pm in P. injection P as P1 P2 P3 P4.
    assert (SL : ~ ZdRdiDefU.r_slowlz (fst (deflate_huff s f)))
      by (unfold ZdRdiDefU.r_slowlz, DeflateInv.lz_strat in *; rewrite P3, P4; exact NS).
    split; [| intros _; congruence].
    unfold LZW. rewrite P1, P2.
    split; [destruct ML as [E|E]; rewrite E; [left; reflexivity | exact A1] |].
    split; [exact A2 |]. split; [intros _; destruct ML as [E|E]; rewrite E; unfold MIN_MATCH in *; lia |].
    split; [intros H; exfalso; exact (H MA0) |]. intros H. destruct A3 as (_ & A3). lia. }
  destruct (ds_strategy s =? Z_RLE) eqn:SR.
  { apply Z.eqb_eq in SR.
    assert (NS : ~ ZdRdiDefU.r_slowlz s) by (unfold ZdRdiDefU.r_slowlz, DeflateInv.lz_strat; tauto).
    destruct (rle_res s f) as (P & ML). specialize (MA0 NS). specialize (A3 NS).
    unfold pm in P. injection P as P1 P2 P3 P4.
    split; [| intros _; congruence].
    unfold LZW. rewrite P1, P2.
    split; [destruct ML as [E|E]; rewrite E; [left; reflexivity | exact A1] |].
    split; [exact A2 |]. split; [intros _; destruct ML as [E|E]; rewrite E; unfold MIN_MATCH in *; lia |].
    split; [intros H; exfalso; exact (H MA0) |]. intros H. destruct A3 as (_ & A3). lia. }
  destruct (ds_level s <=? 3) eqn:L3.
  { apply Z.leb_le in L3.
    assert (NS : ~ ZdRdiDefU.r_slowlz s) by (unfold ZdRdiDefU.r_slowlz; lia).
    destruct (fast_res s f) as (P & ML). specialize (MA0 NS). specialize (A3 NS).
    unfold pm in P. injection P as P1 P2 P3 P4.
    split; [| intros _; congruence].
    unfold LZW. rewrite P1, P2.
    split; [destruct ML as [E|[E|E]]; rewrite E; [left; reflexivity | exact A1 | exact A2] |].
    split; [exact A2 |]. split; [intros _; destruct ML as [E|[E|E]]; rewrite E; unfold MIN_MATCH in *; lia |].
    split; [intros H; exfalso; exact (H MA0) |]. intros H. destruct A3 as (_ & A3). lia. }
  { (* slow *)
    apply Z.leb_gt in L3. apply Z.eqb_neq in SH, SR.
    assert (S0 : SI (ds_strategy s) (ds_level s) s) by (unfold SI; repeat split; assumption).
    destruct (slow_res (ds_strategy s) (ds_level s) s f S0) as ((C1 & C2 & C5 & C4 & _ & C6 & C7) & R).
    split; [| exact R].
    unfold LZW. split; [exact C1|]. split; [exact C2|].
    split; [intros N; exfalso; apply N; unfold ZdRdiDefU.r_slowlz, DeflateInv.lz_strat; rewrite C6, C7; lia|].
    split; [exact C4 | exact C5]. }
Qed.

(** * The blocks *)
Lemma lzw_kp : forall x y, LZW x -> kproj y = kproj x -> LZW y.
Proof.
  intros x y W K. apply (lzw_keep x y W).
  - unfold pz. rewrite (kp_match_available _ _ K), (kp_match_length _ _ K), (kp_prev_length _ _ K),
                       (kp_strategy _ _ K), (kp_level _ _ K). reflexivity.
  - right. rewrite (kp_strstart _ _ K), (kp_block_start _ _ K). reflexivity.
Qed.

Lemma lzw_fp : forall x, LZW x -> LZW (flush_pending x).
Proof.
  intros x W. destruct (tr_45 x (flush_pending x) (ZdCpFrontU.p5_fp x) (ZdRdiLz0aU.p4_fp x)) as (P & E1 & E2).
  apply (lzw_keep x _ W P). right. lia.
Qed.

Theorem blocks_lzw : forall s f, PRE s -> LZW (fst (blocks_body s f)).
Proof.
  intros s f H. unfold blocks_body.
  destruct (rcf_lzw s f H) as (W & R).
  destruct (run_compress_func s f) as [a bs]. cbn [fst snd] in W, R.
  destruct bs; cbn [block_state_eqb orb]; cbv beta match zeta.
  - (* need_more *)
    destruct (_ =? 0); cbn [fst]; [apply (lzw_keep a); [exact W | reflexivity | right; reflexivity] | exact W].
  - (* block_done *)
    specialize (R ltac:(discriminate)).
    pose proof (lzw_kp a _ W (kp_tr_align a)) as WA. revert WA. generalize (tr_align a). intros ya WA.
    pose proof (lzw_kp a _ W (kp_tr_stored_block a None 0 0)) as W1.
    pose proof (kp_match_available _ _ (kp_tr_stored_block a None 0 0)) as MA1.
    revert W1 MA1. generalize (tr_stored_block a None 0 0). intros y W1 MA1.
    assert (W2 : LZW (clear_hash y)) by exact (lzw_keep y (clear_hash y) W1 eq_refl (or_intror eq_refl)).
    assert (MA2 : ds_match_available (clear_hash y) = 0) by (change (ds_match_available y = 0); congruence).
    revert W2 MA2. generalize (clear_hash y). intros z W2 MA2.
    lazymatch goal with |- context [flush_pending ?x] =>
      assert (WX : LZW x);
      [ destruct (f =? Z_PARTIAL_FLUSH); cbv beta match zeta; [exact WA |];
        destruct (negb (f =? Z_BLOCK)); cbv beta match zeta; [| exact W];
        destruct (f =? Z_FULL_FLUSH); cbv beta match zeta; [| exact W1];
        destruct (ds_lookahead z =? 0); cbv beta match zeta; [| exact W2];
        apply (lzw_keep z); [exact W2 | reflexivity | left; exact MA2]
      | pose proof (lzw_fp x WX) as WF; revert WF; generalize (flush_pending x); intros yf WF;
        destruct (cs_avail_out (ds_strm yf) =? 0); cbn [fst]; [apply (lzw_keep yf); [exact WF | reflexivity | right; reflexivity] | exact WF] ]
    end.
  - (* finish_started *)
    destruct (_ =? 0); cbn [fst]; (apply (lzw_keep a); [exact W | reflexivity | right; reflexivity]).
  - (* finish_done *)
    cbn [fst]. apply (lzw_keep a); [exact W | reflexivity | right; reflexivity].
Qed.

(** * deflate_core_g: the front, the blocks or idle, the tail *)
Lemma PRE_45 : forall x y, PRE x -> ZdCpFrontU.pf5 y = ZdCpFrontU.pf5 x -> ZdRdiLz0aU.pf4 y = ZdRdiLz0aU.pf4 x -> PRE y.
Proof. intros x y H E5 E4. destruct (tr_45 x y E5 E4) as (P & E1 & E2). exact (PRE_tr x y H P E1 E2). Qed.

Lemma tail_lzw : forall t f, LZW t -> LZW (fst (core_tail t f)).
Proof.
  intros t f W. destruct (tr_45 t _ (ZdCpFrontU.p5_tail t f) (ZdRdiLz0aU.p4_tail t f)) as (P & E1 & E2).
  apply (lzw_keep t); [exact W | exact P | right; lia].
Qed.

Lemma boi_lzw : forall b f, PRE b ->
  LZW (fst (match blocks_or_idle b f with
            | FrontRet s' rc => (s', rc)
            | FrontBlocks s' => let '(s2, r) := blocks_body s' f in
                                match r with Some rc => (s2, rc) | None => core_tail s2 f end
            | FrontIdle s' => core_tail s' f
            end)).
Proof.
  intros b f H. unfold blocks_or_idle.
  destruct (blocks_cond b f); [| destruct (f =? Z_NO_FLUSH)]; cbv beta match.
  - pose proof (blocks_lzw b f H) as W. destruct (blocks_body b f) as [c [rc|]]; cbn [fst] in W |- *;
      [exact W | exact (tail_lzw c f W)].
  - cbn [fst]. exact (proj1 H).
  - exact (tail_lzw b f (proj1 H)).
Qed.

Theorem lzw_core_g : forall gzh s f, PRE s -> LZW (fst (deflate_core_g gzh s f)).
Proof.
  intros gzh s f H. rewrite deflate_core_g_front. unfold front_spec_g.
  destruct (f1_spec s f) as [[a c]|] eqn:F1; cbv beta match.
  - cbn [fst]. exact (proj1 (PRE_45 s a H (ZdCpFrontU.p5_f1 s f a c F1) (ZdRdiLz0aU.p4_f1 s f a c F1))).
  - pose proof (ZdCpFrontU.p5_f2 s f) as Q5. pose proof (ZdRdiLz0aU.p4_f2 s f) as Q4.
    destruct (f2_spec s f) as [a c | a | a]; cbn [ZdHdrpApiU.f2_st'] in Q5, Q4; cbv beta match.
    + cbn [fst]. exact (proj1 (PRE_45 s a H Q5 Q4)).
    + pose proof (PRE_45 s a H Q5 Q4) as HA.
      pose proof (ZdCpFrontU.p5_f3g gzh a) as R5. pose proof (ZdRdiLz0aU.p4_f3g gzh a) as R4.
      destruct (f3g_spec gzh a) as [b [rc|]]; cbn [fst] in R5, R4; cbv beta match.
      * cbn [fst]. exact (proj1 (PRE_45 a b HA R5 R4)).
      * exact (boi_lzw b f (PRE_45 a b HA R5 R4)).
    + exact (boi_lzw a f (PRE_45 s a H Q5 Q4)).
Qed.

Lemma classic_slowlz : forall r, ZdRdiDefU.r_slowlz r \/ ~ ZdRdiDefU.r_slowlz r.
Proof.
  intros r. unfold ZdRdiDefU.r_slowlz, DeflateInv.lz_strat.
  destruct (Z_le_dec 4 (ds_level r)); destruct (Z.eq_dec (ds_strategy r) Z_HUFFMAN_ONLY);
    destruct (Z.eq_dec (ds_strategy r) Z_RLE); tauto.
Qed.

(** * LZ0s: LZW plus the result's di_slow bound gives the lookahead-0 case on the slow class *)
Lemma lz0s_of_lzw : forall r, LZW r ->
  (ZdRdiDefU.r_slowlz r -> MIN_MATCH <= ds_match_length r -> ds_match_length r <= ds_lookahead r + 1) ->
  ZdRdiDefU.r_lz0s r.
Proof.
  intros r (A1 & A2 & A3 & A4 & A5) DS. unfold ZdRdiDefU.r_lz0s.
  split; [exact A1|]. split; [exact A2|].
  split; [| split; [exact A4 | exact A5]].
  intros [L0 | N]; [| exact (A3 N)].
  destruct (classic_slowlz r) as [SL | N]; [| exact (A3 N)].
  assert (ML : ds_match_length r < MIN_MATCH)
    by (destruct (Z_lt_le_dec (ds_match_length r) MIN_MATCH) as [Lt|Le]; [exact Lt | specialize (DS SL Le);
                                                                           unfold MIN_MATCH in *; lia]).
  split; [exact ML |]. destruct (Z_lt_le_dec (ds_prev_length r) MIN_MATCH) as [Lt|Le]; [exact Lt |].
  specialize (A5 Le). lia.
Qed.

Lemma lzw_of_lz0s : forall s, ZdRdiDefU.r_lz0s s -> LZW s.
Proof.
  intros s (A1 & A2 & A3 & A4 & A5). unfold LZW.
  split; [exact A1|]. split; [exact A2|]. split; [intros N; exact (A3 (or_intror N)) |]. split; [exact A4 | exact A5].
Qed.

Theorem lz0s_core_g : forall gzh s f,
  ZdRdiDefU.r_lz0s s -> ds_block_start s <= ds_strstart s ->
  (ds_match_available s <> 0 -> ZdRdiDefU.r_slowlz s) ->
  (ZdRdiDefU.r_slowlz (fst (deflate_core_g gzh s f)) -> MIN_MATCH <= ds_match_length (fst (deflate_core_g gzh s f)) ->
     ds_match_length (fst (deflate_core_g gzh s f)) <= ds_lookahead (fst (deflate_core_g gzh s f)) + 1) ->
  ZdRdiDefU.r_lz0s (fst (deflate_core_g gzh s f)).
Proof.
  intros gzh s f L B M DS. apply lz0s_of_lzw; [| exact DS].
  apply lzw_core_g. split; [exact (lzw_of_lz0s s L) |]. split; [exact B | exact M].
Qed.

Corollary lz0s_deflate_gm : forall gzh ds zc f,
  ZdRdiDefU.r_lz0s ds -> ds_block_start ds <= ds_strstart ds ->
  (ds_match_available ds <> 0 -> ZdRdiDefU.r_slowlz ds) ->
  (ZdRdiDefU.r_slowlz (fst (deflate_gm gzh ds zc f)) -> MIN_MATCH <= ds_match_length (fst (deflate_gm gzh ds zc f)) ->
     ds_match_length (fst (deflate_gm gzh ds zc f)) <= ds_lookahead (fst (deflate_gm gzh ds zc f)) + 1) ->
  ZdRdiDefU.r_lz0s (fst (deflate_gm gzh ds zc f)).
Proof.
  intros gzh ds zc f L B M DS.
  assert (E : fst (deflate_gm gzh ds zc f) = fst (deflate_core_g gzh (set_strm ds (cstrm_of_call zc)) f))
    by (unfold deflate_gm; cbv zeta; destruct (deflate_core_g gzh (set_strm ds (cstrm_of_call zc)) f); reflexivity).
  rewrite E in DS |- *. apply lz0s_core_g; [exact L | exact B | exact M | exact DS].
Qed.
