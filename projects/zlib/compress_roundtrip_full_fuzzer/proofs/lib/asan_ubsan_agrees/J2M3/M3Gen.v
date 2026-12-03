(** * J2M3.M3Gen — J2-M3's invariant-independent part (            ,           ), cut from M3Params.v         
      (env82, r1 against M1Session r0) by                  , for M3 at             's [m2_inv] (M2Inv         , on
             's M1Session d26beda0).  Nothing here names M1Session's states.

    1. The generic reduction (any session invariant [inv]): [params_case], [PK], [m3a_of], [params_not_end],
       [m3_keep_of], [m3_face_of].
    2. DsInv across [params_set]: [dsinv_params_nohash] (g-residue's re-frame), [dsinv_params_clear],
       [dsinv_params_slide_empty], [dsinv_params_empty], [dsinv_params_open].
    3. [dg_frame_trans].
    4. The park_view / lz_m0 / ins_view lemmas ([park_params], [park_params_v], [params_ins_view], [pend_ok_params]),
       for the level-0 classes.

    ASSUMPTIONS (                     , scope notes, not premises): (1) the session ops include no
    [deflateSetDictionary]; (2) RT models the non-ZLIB_DEBUG build (its tallies do not count [matches]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel
  Require Import Base Checksum Chunk ZBitsOut Trees Deflate DeflateParams CresChain.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtParamsInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1.M1Session.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require SwPend.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(* ========================================================================== *)
(** ** 1. The generic reduction                                                *)
(* ========================================================================== *)

(** The two ways deflateParams reaches [params_set]: no flush (the same strategy and compression function, or no
    deflate call yet), or after a Z_BLOCK flush that left no input and no open block. *)
Definition params_case (lv sg : Z) (t : DSt) : Prop :=
  ((sg = dg_strategy (d_cfg t) /\ dfn_eqb (cfg_func (dg_level (d_cfg t))) (cfg_func lv) = true)
   \/ d_lastflush t = -2)
  \/ (zs_in (d_strm t) = [] /\ ls_strstart (d_ls t) - ls_blockstart (d_ls t) + ls_lookahead (d_ls t) = 0).

(** M3's per-invariant obligation. *)
Definition PK (inv : Z -> DSt -> list Z -> Prop) : Prop :=
  forall wbits t fed lv sg, inv wbits t fed -> 0 <= lv <= 9 -> 0 <= sg <= Z_FIXED -> params_case lv sg t ->
    inv wbits (params_set lv sg t) fed.

Lemma m3a_of : forall inv, M2_block_keep inv -> PK inv -> M3a_params_keep inv.
Proof.
  intros inv HB HP _ wbits t fed lv0 sg c t' Hi H.
  unfold deflate_params in H. cbv zeta in H.
  set (lv := if Z.eqb lv0 (-1) then 6 else lv0) in *.
  destruct ((Z.ltb lv 0) || (Z.ltb 9 lv) || (Z.ltb sg 0) || (Z.ltb Z_FIXED sg)) eqn:Er.
  { injection H as <- <-. exact Hi. }
  assert (Rg : 0 <= lv <= 9 /\ 0 <= sg <= Z_FIXED).
  { repeat rewrite Bool.orb_false_iff in Er. destruct Er as [[[E1 E2] E3] E4].
    apply Z.ltb_ge in E1, E2, E3, E4. lia. }
  destruct ((negb (Z.eqb sg (dg_strategy (d_cfg t))) || negb (dfn_eqb (cfg_func (dg_level (d_cfg t))) (cfg_func lv)))
            && negb (Z.eqb (d_lastflush t) (-2))) eqn:Ef.
  - destruct (deflate Z_BLOCK t) as [err s1|] eqn:Ed; [|discriminate H].
    pose proof (HB wbits t fed err s1 Hi Ed) as Hi1.
    destruct (Z.eqb err Z_STREAM_ERROR) eqn:Ee.
    { injection H as <- <-. exact Hi1. }
    destruct (negb (Z.eqb (zlen (zs_in (d_strm s1))) 0)
              || negb (Z.eqb (ls_strstart (d_ls s1) - ls_blockstart (d_ls s1) + ls_lookahead (d_ls s1)) 0)) eqn:Eb.
    { injection H as <- <-. exact Hi1. }
    injection H as <- <-.
    apply (HP wbits s1 fed lv sg Hi1 (proj1 Rg) (proj2 Rg)). right.
    rewrite Bool.orb_false_iff in Eb. destruct Eb as [E1 E2]. apply negb_false_iff, Z.eqb_eq in E1, E2.
    split; [| exact E2].
    destruct (zs_in (d_strm s1)); [reflexivity | unfold zlen in E1; cbn [length] in E1; lia].
  - injection H as <- <-.
    apply (HP wbits t fed lv sg Hi (proj1 Rg) (proj2 Rg)). left.
    apply andb_false_iff in Ef. destruct Ef as [Ef|Ef].
    + left. apply Bool.orb_false_iff in Ef. destruct Ef as [E1 E2]. apply negb_false_iff in E1, E2.
      apply Z.eqb_eq in E1. split; [exact E1 | exact E2].
    + right. apply negb_false_iff, Z.eqb_eq in Ef. exact Ef.
Qed.

Lemma params_not_end : forall lv sg t c t', deflate_params lv sg t = DfRet c t' -> c <> Z_STREAM_END.
Proof.
  intros lv0 sg t c t' H. unfold deflate_params in H. cbv zeta in H.
  destruct (_ || _ || _ || _).
  { injection H as <- _. unfold Z_STREAM_ERROR, Z_STREAM_END. discriminate. }
  destruct (_ && _).
  - destruct (deflate Z_BLOCK t) as [err s1|]; [|discriminate H].
    destruct (Z.eqb_spec err Z_STREAM_ERROR) as [Ee|Ee].
    { injection H as <- _. rewrite Ee. unfold Z_STREAM_ERROR, Z_STREAM_END. discriminate. }
    destruct (_ || _); injection H as <- _; unfold Z_BUF_ERROR, Z_OK, Z_STREAM_END; discriminate.
  - injection H as <- _. unfold Z_OK, Z_STREAM_END. discriminate.
Qed.

Lemma m3_keep_of : forall inv ended,
  sess_keep m2_op inv ended -> M2_block_keep inv -> PK inv -> sess_keep m3_op inv ended.
Proof.
  intros inv ended HK HB HP wbits t fed o c t1 Hi Ho Hs.
  destruct Ho as [Ho | (lv & sg & ->)].
  - exact (HK wbits t fed o c t1 Hi Ho Hs).
  - cbn [rt_op_step] in Hs. cbn [op_fed]. rewrite app_nil_r.
    split; [exact (m3a_of inv HB HP HB wbits t fed lv sg c t1 Hi Hs)|].
    intros Ec. exfalso. exact (params_not_end lv sg t c t1 Hs Ec).
Qed.

(** M3 composed: M1's start and end lemmas (at the shared invariant), M2's keep and Z_BLOCK keep, and [PK]. *)
Theorem m3_face_of : forall inv ended,
  sess_start inv -> sess_keep m2_op inv ended -> M2_block_keep inv -> PK inv -> sess_end ended -> M3_face.
Proof.
  intros inv ended Hs HK HB HP He.
  exact (sess_face m3_op inv ended Hs (m3_keep_of inv ended HK HB HP) He).
Qed.

(* ========================================================================== *)
(** ** 2. DsInv across params_set                                              *)
(* ========================================================================== *)

(** No hash change (not the level-0 exit with [matches <> 0]): g-residue's re-frame. *)
Lemma dsinv_params_nohash : forall g wrap slid Ins toks s lv sg,
  DsInv g wrap slid Ins toks s ->
  ~ (dg_level g = 0 /\ dg_level g <> lv /\ ts_matches (d_ts s) <> 0) ->
  DsInv (d_cfg (params_set lv sg s)) wrap slid Ins toks (params_set lv sg s).
Proof.
  intros g wrap slid Ins toks s lv sg H Hn.
  pose proof (di_cfg _ _ _ _ _ _ H) as Hc.
  unfold params_set. rewrite Hc.
  destruct (Z.eqb_spec (dg_level g) lv) as [E|E]; cbn [negb].
  - cbn [d_cfg setD_cfg]. rewrite ?Hc. apply dsinv_set_strategy. exact H.
  - replace ((dg_level g =? 0) && negb (ts_matches (d_ts s) =? 0)) with false.
    + cbn [d_cfg setD_cfg]. rewrite ?Hc. apply dsinv_set_strategy. apply dsinv_set_level. exact H.
    + symmetry. apply andb_false_iff.
      destruct (Z.eqb_spec (dg_level g) 0) as [E0|E0]; [right | left; reflexivity].
      destruct (Z.eqb_spec (ts_matches (d_ts s)) 0) as [M0|M0]; [reflexivity|].
      exfalso. apply Hn. split; [exact E0|]. split; [exact E|exact M0].
Qed.

(** [clear_hash] empties the chain: every head is NIL, and nothing constrains prev. *)
Lemma chaincl_clear : forall g Ins l, ChainCl g Ins l -> ChainCl g (fun _ => False) (clear_hash g l).
Proof.
  intros g Ins l H. destruct H as [ci hi i0 sy].
  constructor.
  - constructor; try (intros p Hp; exact (False_ind _ Hp)).
    + intros h Hh. left. unfold clear_hash. cbn [ls_head setL_head].
      replace ((0 <=? h) && (h <? dg_hash_size g)) with true by (symmetry; apply andb_true_iff; split; lia).
      reflexivity.
    + intros h Hh Hgt. exfalso. revert Hgt. unfold clear_hash. cbn [ls_head ls_strstart setL_head].
      replace ((0 <=? h) && (h <? dg_hash_size g)) with true by (symmetry; apply andb_true_iff; split; lia).
      unfold NIL, flr. intros Hx. pose proof (Z.le_max_l 0 (ls_strstart l - dg_w_size g)). lia.
  - intros p Hp. destruct Hp.
  - unfold clear_hash. cbn [ls_insert setL_head]. exact i0.
  - unfold SyncOK in *. unfold clear_hash. cbn [ls_insert ls_lookahead ls_insh ls_window ls_strstart setL_head].
    exact sy.
Qed.

(** [slide_hash] keeps an EMPTY chain empty: every head is NIL, and a slid NIL is NIL. *)
Lemma chaincl_slide_empty : forall g l, 0 <= dg_w_size g ->
  ChainCl g (fun _ => False) l -> ChainCl g (fun _ => False) (slide_hash g l).
Proof.
  intros g l Hws H. destruct H as [ci hi i0 sy].
  assert (Hnil : forall h, 0 <= h < dg_hash_size g -> ls_head l h = NIL).
  { intros h Hh. pose proof ci as [_ _ _ Chi _ _ _].
    destruct (Chi h Hh) as [E|[F _]]; [exact E | destruct F]. }
  assert (Hs : forall h, 0 <= h < dg_hash_size g -> ls_head (slide_hash g l) h = NIL).
  { intros h Hh. unfold slide_hash. cbn [ls_head setL_prev setL_head]. unfold slide_range.
    replace ((0 <=? h) && (h <? dg_hash_size g)) with true by (symmetry; apply andb_true_iff; split; lia).
    rewrite (Hnil h Hh). unfold slide_one, NIL.
    destruct (Z.leb_spec (dg_w_size g) 0) as [L|L]; [replace (0 - dg_w_size g) with 0 by lia|]; reflexivity. }
  constructor.
  - constructor; try (intros p Hp; exact (False_ind _ Hp)).
    + intros h Hh. left. exact (Hs h Hh).
    + intros h Hh Hgt. exfalso. rewrite (Hs h Hh) in Hgt. revert Hgt.
      unfold slide_hash. cbn [ls_strstart setL_prev setL_head].
      unfold NIL, flr. intros Hx. pose proof (Z.le_max_l 0 (ls_strstart l - dg_w_size g)). lia.
  - intros p Hp. destruct Hp.
  - unfold slide_hash. cbn [ls_insert setL_prev setL_head]. exact i0.
  - unfold SyncOK in *. unfold slide_hash.
    cbn [ls_insert ls_lookahead ls_insh ls_window ls_strstart setL_prev setL_head]. exact sy.
Qed.

(** The repaired state at the old configuration keeps every other DsInv clause: the repair moves only head / prev
    and [matches], which no other clause reads. *)
Lemma dsinv_rehash : forall g wrap slid Ins Ins' toks s l,
  DsInv g wrap slid Ins toks s ->
  ChainCl g Ins' l ->
  WinInv g slid l (d_strm s) ->
  MatchCand g slid l (zs_done (d_strm s)) ->
  ls_blockstart l = ls_blockstart (d_ls s) -> ls_strstart l = ls_strstart (d_ls s) ->
  ls_matchavail l = ls_matchavail (d_ls s) -> ls_prevlen l = ls_prevlen (d_ls s) ->
  ls_matchlen l = ls_matchlen (d_ls s) ->
  DsInv g wrap slid Ins' toks (setD_ts (set_matches 0 (d_ts s)) (setD_ls l s)).
Proof.
  intros g wrap slid Ins Ins' toks s l H Hc Hw Hm Ebs Ess Ema Epl Eml.
  destruct H.
  constructor; cbn [d_cfg d_wrap d_ts d_ls d_strm setD_ts setD_ls]; try assumption;
    rewrite ?Ebs, ?Ess, ?Ema, ?Epl, ?Eml; assumption.
Qed.

Lemma wininv_hash : forall g slid l st h p, WinInv g slid l st -> WinInv g slid (setL_prev p (setL_head h l)) st.
Proof. intros g slid l st h p H. destruct H. constructor; assumption. Qed.

Lemma wininv_head : forall g slid l st h, WinInv g slid l st -> WinInv g slid (setL_head h l) st.
Proof. intros g slid l st h H. destruct H. constructor; assumption. Qed.

(** The level-0 exit, [matches >= 2]: [clear_hash], and the chain starts empty. *)
Lemma dsinv_params_clear : forall g wrap slid Ins toks s lv sg,
  DsInv g wrap slid Ins toks s -> dg_level g = 0 -> lv <> 0 ->
  ts_matches (d_ts s) <> 0 -> ts_matches (d_ts s) <> 1 ->
  DsInv (d_cfg (params_set lv sg s)) wrap slid (fun _ => False) toks (params_set lv sg s).
Proof.
  intros g wrap slid Ins toks s lv sg H E0 Elv M0 M1.
  pose proof (di_cfg _ _ _ _ _ _ H) as Hc.
  assert (H0 : DsInv g wrap slid (fun _ => False) toks
                 (setD_ts (set_matches 0 (d_ts s)) (setD_ls (clear_hash g (d_ls s)) s))).
  { apply (dsinv_rehash g wrap slid Ins _ toks s (clear_hash g (d_ls s)) H); try reflexivity.
    - exact (chaincl_clear g Ins (d_ls s) (di_chain _ _ _ _ _ _ H)).
    - unfold clear_hash. apply wininv_head. exact (di_win _ _ _ _ _ _ H).
    - exact (di_cand _ _ _ _ _ _ H). }
  unfold params_set. rewrite Hc.
  replace (dg_level g =? lv) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (dg_level g =? 0) with true by (symmetry; apply Z.eqb_eq; exact E0).
  replace (ts_matches (d_ts s) =? 0) with false by (symmetry; apply Z.eqb_neq; exact M0).
  replace (ts_matches (d_ts s) =? 1) with false by (symmetry; apply Z.eqb_neq; exact M1).
  cbn [negb andb].
  cbn [d_cfg setD_cfg setD_ts setD_ls]. rewrite ?Hc.
  apply dsinv_set_strategy. apply dsinv_set_level. exact H0.
Qed.

(** The level-0 exit, [matches = 1], at an EMPTY chain: [slide_hash] keeps it empty. *)
Lemma dsinv_params_slide_empty : forall g wrap slid toks s lv sg,
  DsInv g wrap slid (fun _ => False) toks s -> dg_level g = 0 -> lv <> 0 -> ts_matches (d_ts s) = 1 ->
  DsInv (d_cfg (params_set lv sg s)) wrap slid (fun _ => False) toks (params_set lv sg s).
Proof.
  intros g wrap slid toks s lv sg H E0 Elv M1.
  pose proof (di_cfg _ _ _ _ _ _ H) as Hc.
  pose proof (di_win _ _ _ _ _ _ H) as Hw.
  assert (Hws : 0 <= dg_w_size g).
  { pose proof (wi_ss _ _ _ _ Hw). pose proof (wi_la _ _ _ _ Hw). pose proof (wi_room _ _ _ _ Hw).
    pose proof (wi_wsize _ _ _ _ Hw). lia. }
  assert (H0 : DsInv g wrap slid (fun _ => False) toks
                 (setD_ts (set_matches 0 (d_ts s)) (setD_ls (slide_hash g (d_ls s)) s))).
  { apply (dsinv_rehash g wrap slid (fun _ => False) _ toks s (slide_hash g (d_ls s)) H); try reflexivity.
    - exact (chaincl_slide_empty g (d_ls s) Hws (di_chain _ _ _ _ _ _ H)).
    - unfold slide_hash. apply wininv_hash. exact Hw.
    - exact (di_cand _ _ _ _ _ _ H). }
  unfold params_set. rewrite Hc.
  replace (dg_level g =? lv) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (dg_level g =? 0) with true by (symmetry; apply Z.eqb_eq; exact E0).
  replace (ts_matches (d_ts s) =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (ts_matches (d_ts s) =? 1) with true by (symmetry; apply Z.eqb_eq; exact M1).
  cbn [negb andb].
  cbn [d_cfg setD_cfg setD_ts setD_ls]. rewrite ?Hc.
  apply dsinv_set_strategy. apply dsinv_set_level. exact H0.
Qed.

(** Every case at an empty chain (M1's [m1_init]). *)
Lemma dsinv_params_empty : forall g wrap slid toks s lv sg,
  DsInv g wrap slid (fun _ => False) toks s ->
  DsInv (d_cfg (params_set lv sg s)) wrap slid (fun _ => False) toks (params_set lv sg s).
Proof.
  intros g wrap slid toks s lv sg H.
  destruct (Z.eq_dec (dg_level g) 0) as [E0|E0];
    [destruct (Z.eq_dec lv 0) as [L0|L0]; [|destruct (Z.eq_dec (ts_matches (d_ts s)) 0) as [M0|M0]]|].
  - apply (dsinv_params_nohash g). exact H. intros (_ & A & _). lia.
  - apply (dsinv_params_nohash g). exact H. intros (_ & _ & A). exact (A M0).
  - destruct (Z.eq_dec (ts_matches (d_ts s)) 1) as [M1|M1].
    + exact (dsinv_params_slide_empty g wrap slid toks s lv sg H E0 L0 M1).
    + exact (dsinv_params_clear g wrap slid _ toks s lv sg H E0 L0 M0 M1).
  - apply (dsinv_params_nohash g). exact H. intros (A & _). exact (E0 A).
Qed.

(** Every case but the level-0 exit with [matches = 1] at any chain (M1's [m1_open]). *)
Lemma dsinv_params_open : forall g wrap slid Ins toks s lv sg,
  DsInv g wrap slid Ins toks s ->
  ~ (dg_level g = 0 /\ lv <> 0 /\ ts_matches (d_ts s) = 1) ->
  exists Ins', DsInv (d_cfg (params_set lv sg s)) wrap slid Ins' toks (params_set lv sg s).
Proof.
  intros g wrap slid Ins toks s lv sg H Hn.
  destruct (Z.eq_dec (dg_level g) 0) as [E0|E0];
    [destruct (Z.eq_dec lv 0) as [L0|L0]; [|destruct (Z.eq_dec (ts_matches (d_ts s)) 0) as [M0|M0]]|].
  - exists Ins. apply (dsinv_params_nohash g). exact H. intros (_ & A & _). lia.
  - exists Ins. apply (dsinv_params_nohash g). exact H. intros (_ & _ & A). exact (A M0).
  - destruct (Z.eq_dec (ts_matches (d_ts s)) 1) as [M1|M1].
    + exfalso. exact (Hn (conj E0 (conj L0 M1))).
    + exists (fun _ => False). exact (dsinv_params_clear g wrap slid Ins toks s lv sg H E0 L0 M0 M1).
  - exists Ins. apply (dsinv_params_nohash g). exact H. intros (A & _). exact (E0 A).
Qed.


Lemma dg_frame_trans : forall a b c, dg_frame a b -> dg_frame a c -> dg_frame b c.
Proof.
  unfold dg_frame. intros a b c (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15)
    (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14 & C15).
  repeat split; congruence.
Qed.


(** deflateParams' own repair of a stored-mode hash ([deflate.c:779-784]): [matches] slides undone. *)
Definition unpark (g : DeflGeom) (k : Z) (l : LSt) : LSt :=
  if Z.eqb k 0 then l else if Z.eqb k 1 then slide_hash g l else clear_hash g l.

(** The state DsInv is read at: in stored mode, the hash as deflateParams would repair it. *)
Definition park_view (t : DSt) : DSt :=
  if Z.eqb (dg_level (d_cfg t)) 0 then setD_ls (unpark (d_cfg t) (ts_matches (d_ts t)) (d_ls t)) t else t.

(** Off stored mode, [matches] is 0 (RT counts only stored slides: the lz tallies never touch it, init_block and
    deflateParams' exit reset it). *)
Definition lz_m0 (t : DSt) : Prop := dg_level (d_cfg t) <> 0 -> ts_matches (d_ts t) = 0.


Lemma setD_ls_eta : forall t, setD_ls (d_ls t) t = t.
Proof. intros []. reflexivity. Qed.

Lemma setD_ls_cfg : forall l c t, setD_ls l (setD_cfg c t) = setD_cfg c (setD_ls l t).
Proof. intros l c []. reflexivity. Qed.

(** DsInv never reads [matches]. *)
Lemma dsinv_matches : forall g wrap slid Ins toks u v,
  DsInv g wrap slid Ins toks u -> DsInv g wrap slid Ins toks (setD_ts (set_matches v (d_ts u)) u).
Proof.
  intros g wrap slid Ins toks u v H. destruct H.
  constructor; cbn [d_cfg d_wrap d_ts d_ls d_strm setD_ts]; assumption.
Qed.

Lemma ps_same : forall lv sg t, dg_level (d_cfg t) = lv ->
  params_set lv sg t = setD_cfg (dg_set_strategy sg (d_cfg t)) t.
Proof. intros lv sg t E. unfold params_set. rewrite E, Z.eqb_refl. reflexivity. Qed.

Lemma ps_level : forall lv sg t, dg_level (d_cfg t) <> lv ->
  (dg_level (d_cfg t) <> 0 \/ ts_matches (d_ts t) = 0) ->
  params_set lv sg t
  = setD_cfg (dg_set_strategy sg (dg_set_level lv (d_cfg t))) (setD_cfg (dg_set_level lv (d_cfg t)) t).
Proof.
  intros lv sg t E H. unfold params_set.
  replace (dg_level (d_cfg t) =? lv) with false by (symmetry; apply Z.eqb_neq; exact E).
  replace ((dg_level (d_cfg t) =? 0) && negb (ts_matches (d_ts t) =? 0)) with false.
  - reflexivity.
  - symmetry. apply andb_false_iff. destruct H as [H|H].
    + left. apply Z.eqb_neq. exact H.
    + right. rewrite H. reflexivity.
Qed.

Lemma ps_exit : forall lv sg t, dg_level (d_cfg t) = 0 -> lv <> 0 -> ts_matches (d_ts t) <> 0 ->
  params_set lv sg t
  = setD_cfg (dg_set_strategy sg (dg_set_level lv (d_cfg t)))
      (setD_cfg (dg_set_level lv (d_cfg t))
         (setD_ts (set_matches 0 (d_ts t)) (setD_ls (unpark (d_cfg t) (ts_matches (d_ts t)) (d_ls t)) t))).
Proof.
  intros lv sg t E0 Elv M0. unfold params_set, unpark.
  replace (dg_level (d_cfg t) =? lv) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (dg_level (d_cfg t) =? 0) with true by (symmetry; apply Z.eqb_eq; exact E0).
  replace (ts_matches (d_ts t) =? 0) with false by (symmetry; apply Z.eqb_neq; exact M0).
  reflexivity.
Qed.

(** The park clause across [params_set], every case. *)
Lemma park_params : forall wrap slid Ins toks t lv sg,
  DsInv (d_cfg t) wrap slid Ins toks (park_view t) -> lz_m0 t ->
  DsInv (d_cfg (params_set lv sg t)) wrap slid Ins toks (park_view (params_set lv sg t))
  /\ lz_m0 (params_set lv sg t).
Proof.
  intros wrap slid Ins toks t lv sg D Hm.
  set (g := d_cfg t) in *.
  destruct (Z.eq_dec (dg_level g) 0) as [E0|E0].
  - (* stored mode *)
    assert (Dv : DsInv g wrap slid Ins toks (setD_ls (unpark g (ts_matches (d_ts t)) (d_ls t)) t)).
    { unfold park_view in D. fold g in D. rewrite (proj2 (Z.eqb_eq _ _) E0) in D. exact D. }
    destruct (Z.eq_dec lv 0) as [L0|L0].
    + (* stays at level 0: the strategy only *)
      rewrite (ps_same lv sg t ltac:(fold g; lia)). fold g.
      unfold park_view. cbn [d_cfg d_ts d_ls setD_cfg].
      replace (dg_level (dg_set_strategy sg g) =? 0) with true by (symmetry; apply Z.eqb_eq; exact E0).
      split.
      * rewrite setD_ls_cfg. exact (dsinv_set_strategy _ _ _ _ _ _ sg Dv).
      * intros X. exfalso. exact (X E0).
    + destruct (Z.eq_dec (ts_matches (d_ts t)) 0) as [M0|M0].
      * (* no slide counted: nothing to repair *)
        rewrite (ps_level lv sg t ltac:(fold g; lia) (or_intror M0)). fold g.
        assert (Dt : DsInv g wrap slid Ins toks t).
        { unfold unpark in Dv. rewrite M0 in Dv. cbn [Z.eqb] in Dv. rewrite setD_ls_eta in Dv. exact Dv. }
        unfold park_view. cbn [d_cfg d_ts setD_cfg].
        replace (dg_level (dg_set_strategy sg (dg_set_level lv g)) =? 0) with false
          by (symmetry; apply Z.eqb_neq; exact L0).
        split.
        -- exact (dsinv_set_strategy _ _ _ _ _ _ sg (dsinv_set_level _ _ _ _ _ _ lv Dt)).
        -- intros _. exact M0.
      * (* the exit: deflateParams' repair is park_view's *)
        rewrite (ps_exit lv sg t E0 L0 M0). fold g.
        unfold park_view. cbn [d_cfg d_ts setD_cfg setD_ts].
        replace (dg_level (dg_set_strategy sg (dg_set_level lv g)) =? 0) with false
          by (symmetry; apply Z.eqb_neq; exact L0).
        split.
        -- apply dsinv_set_strategy. apply dsinv_set_level.
           exact (dsinv_matches _ _ _ _ _ _ 0 Dv).
        -- intros _. reflexivity.
  - (* an lz level: matches is 0, park_view is the state *)
    pose proof (Hm E0) as M0.
    assert (Dt : DsInv g wrap slid Ins toks t).
    { unfold park_view in D. fold g in D. rewrite (proj2 (Z.eqb_neq _ _) E0) in D. exact D. }
    destruct (Z.eq_dec (dg_level g) lv) as [El|El].
    + rewrite (ps_same lv sg t El). fold g.
      unfold park_view. cbn [d_cfg d_ts setD_cfg].
      replace (dg_level (dg_set_strategy sg g) =? 0) with false by (symmetry; apply Z.eqb_neq; exact E0).
      split; [exact (dsinv_set_strategy _ _ _ _ _ _ sg Dt) | intros _; exact M0].
    + rewrite (ps_level lv sg t El (or_introl E0)). fold g.
      pose proof (dsinv_set_strategy _ _ _ _ _ _ sg (dsinv_set_level _ _ _ _ _ _ lv Dt)) as Dt'.
      unfold park_view. cbn [d_cfg d_ts d_ls setD_cfg].
      destruct (Z.eqb_spec (dg_level (dg_set_strategy sg (dg_set_level lv g))) 0) as [L0|L0].
      * split; [|intros X; exfalso; exact (X L0)].
        rewrite M0. unfold unpark. cbn [Z.eqb].
        replace (setD_ls (d_ls t) (setD_cfg (dg_set_strategy sg (dg_set_level lv g))
                                    (setD_cfg (dg_set_level lv g) t)))
          with (setD_cfg (dg_set_strategy sg (dg_set_level lv g)) (setD_cfg (dg_set_level lv g) t))
          by (destruct t; reflexivity).
        exact Dt'.
      * split; [exact Dt' | intros _; exact M0].
Qed.


(** [ins_view] and [pend_ok] are SwPend's (the forms              chose). *)

Lemma unpark_ins : forall g k l, unpark g k (setL_insert 0 l) = setL_insert 0 (unpark g k l).
Proof.
  intros g k l. unfold unpark. destruct (Z.eqb k 0); [reflexivity|].
  destruct (Z.eqb k 1); [unfold slide_hash | unfold clear_hash]; reflexivity.
Qed.

Lemma park_ins_view : forall t, park_view (SwPend.ins_view t) = SwPend.ins_view (park_view t).
Proof.
  intros t. unfold park_view, SwPend.ins_view. cbn [d_cfg d_ts d_ls setD_ls].
  destruct (Z.eqb (dg_level (d_cfg t)) 0); [|reflexivity].
  rewrite unpark_ins. destruct t. reflexivity.
Qed.

Lemma params_ins_view : forall lv sg t,
  params_set lv sg (SwPend.ins_view t) = SwPend.ins_view (params_set lv sg t).
Proof.
  intros lv sg t. unfold params_set, SwPend.ins_view. cbn [d_cfg d_ts d_ls setD_ls].
  destruct (negb (Z.eqb (dg_level (d_cfg t)) lv)); [|destruct t; reflexivity].
  destruct ((Z.eqb (dg_level (d_cfg t)) 0) && negb (Z.eqb (ts_matches (d_ts t)) 0)); [|destruct t; reflexivity].
  destruct (Z.eqb (ts_matches (d_ts t)) 1); [unfold slide_hash | unfold clear_hash]; destruct t; reflexivity.
Qed.

Lemma park_params_v : forall wrap slid Ins toks t lv sg,
  DsInv (d_cfg t) wrap slid Ins toks (SwPend.ins_view (park_view t)) -> lz_m0 t ->
  DsInv (d_cfg (params_set lv sg t)) wrap slid Ins toks (SwPend.ins_view (park_view (params_set lv sg t)))
  /\ lz_m0 (params_set lv sg t).
Proof.
  intros wrap slid Ins toks t lv sg D Hm.
  rewrite <- park_ins_view in D.
  assert (Hm' : lz_m0 (SwPend.ins_view t)) by exact Hm.
  destruct (park_params wrap slid Ins toks (SwPend.ins_view t) lv sg D Hm') as [A B].
  rewrite params_ins_view, park_ins_view in A. rewrite params_ins_view in B.
  split; [exact A | exact B].
Qed.

Lemma pend_ok_params : forall Ins t lv sg, SwPend.pend_ok Ins t -> SwPend.pend_ok Ins (params_set lv sg t).
Proof.
  intros Ins t lv sg H.
  destruct (params_set_keeps lv sg t) as (_ & _ & _ & _ & _ & _ & K7 & _ & _ & K10 & _).
  unfold SwPend.pend_ok in *. rewrite K7, K10. exact H.
Qed.



