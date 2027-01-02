(** * J2M3.M3Sf0 — J2-M3 within class SF0, RT side (            , 2026-11-03), at             's [m2_inv]
      (J2M2/M2Inv.v bb0f4ea6, on        's M1Session d26beda0 and RtSession e49daa87)

    THE SUB-FACE.  Class SF0 (       's [m1_sf0_b]: a compressing level, the default strategy) is the slow and fast
    walks.  A deflateParams call can leave SF0 (to level 0, or to strategies 1-4); those calls are M3's cross-class
    part.  This file is the part that stays inside SF0: sessions that start in SF0 and whose deflateParams calls ask
    for an SF0 configuration ([m3_sf0_op]), [M3_face_SF0w].

    1. PROVED here (statement layer and composition):
       - [m3a_sf0]: deflateParams at an SF0 target keeps any invariant that M2's Z_BLOCK keep and [PK_SF0] keep;
       - [m2_block_of_keep]: [M2_block_keep] from M2's keep, given [0 <= avail_out] at the invariant's states (the
         Z_BLOCK call deflateParams makes is M2's [RtCall [] avail_out Z_BLOCK] when there is room, and a no-op
         Z_BUF_ERROR when there is none);
       - [m3_sf0_face_of]: M1's start and end, M2's keep and Z_BLOCK keep, and [PK_SF0 m3_inv] give
         [M3_face_SF0w].
    2. M3's invariant [m3_inv] = [m2_inv] plus TWO clauses of M3's own, so neither M1Session's nor M2Inv's text
       changes:
       - [lf_ok]: a BUSY state has seen a deflate call, so its [last_flush] is not -2.  deflateParams changes the
         function WITHOUT a flush when [last_flush = -2] ([params_case]'s second disjunct); at a BUSY state that
         would put a fast walk's open block under the slow walk's side invariant (TOO_FAR), which is not true.  Kept
         by M3Lf's [deflate_lf];
       - (r2) [rt_pl] (RtParamsFacts, F2, shared with M6): in deflate_slow [MIN_MATCH <= prevlen -> prevlen <
         matchlen], elsewhere [prevlen < 3].  Kept by RtParamsPl's [deflate_pl] / [params_pl]; it gives the
         [prevlen < 3] that leaving deflate_slow at a block boundary needs;
       - (r3) [ml_ok] (RtParamsMl: [MIN_MATCH <= matchlen -> matchlen <= lookahead + 1]) and [lf_fin] ([lf_ok] at a
         FINISH state).  With [rt_pl] they give [prevlen < 3] at a FINISH state's boundary ([f2_lt3]).
    3. OPEN (other files): [PK_SF0 m3_inv] (M3Sf0Pk, mine); M1_start / M1_end (       ); M2_keep and the
       [0 <= avail_out] fact or [M2_block_keep m2_inv] (            ).
    r2 (2026-11-03 03:5xZ): [rt_pl] added; [DeflateLf] is discharged here (M3Lf no longer imports this file).
    r3 (2026-11-03 07:1xZ): [ml_ok] and [lf_fin] added, for the slow -> fast case of [PK_SF0].

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel
  Require Import Base Chunk ZBitsOut Trees Deflate DeflateParams.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SwWin SwTally SwChain SwInv SwEv SwStep SwPend RtSession
  J2M1.M1Session.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M2 Require Import M2Ledger M2Pend M2Inv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M3 Require Import M3Gen M3Lf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import RtParamsFacts RtParamsPlW RtParamsPl RtParamsMl.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(* ========================================================================== *)
(** ** 1. The sub-face and M3's invariant                                      *)
(* ========================================================================== *)

(** M2's operations, and deflateParams calls that ask for an SF0 configuration. *)
Definition m3_sf0_op (o : rt_op) : Prop :=
  m2_op o \/ exists level strategy, o = RtParams level strategy /\ m1_sf0_b level strategy = true.

Definition M3_face_SF0w : Prop := rt_sess_face_cls m1_sf0_b true m3_sf0_op.

(** M3's own clause: a BUSY state has seen a deflate call. *)
Definition lf_ok (t : DSt) : Prop := d_status t = BUSY_STATE -> d_lastflush t <> -2.

(** r3: the same at a FINISH state (a FINISH state has seen a deflate call too). *)
Definition lf_fin (t : DSt) : Prop := d_status t = FINISH_STATE -> d_lastflush t <> -2.

(** r3: [ml_ok] (RtParamsMl) and [lf_fin] added: leaving deflate_slow at a FINISH state's boundary needs
    [prevlen < 3] there, which is [f2_lt3] (rt_pl, ml_ok, lookahead 0). *)
Definition m3_inv (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  m2_inv wbits t fed /\ lf_ok t /\ rt_pl t /\ ml_ok t /\ lf_fin t.

(** [PK] at the SF0 targets: level 1-9 (after deflateParams' -1 -> 6), (r3, M1Session r6) a strategy of
    [m1_strat_ok] (default, filtered, fixed). *)
Definition PK_SF0 (inv : Z -> DSt -> list Z -> Prop) : Prop :=
  forall wbits t fed lv sg, inv wbits t fed -> 1 <= lv <= 9 -> m1_strat_ok sg -> params_case lv sg t ->
    inv wbits (params_set lv sg t) fed.

Lemma strat_ok_of_b : forall sg, ((sg =? 0) || (sg =? Z_FILTERED) || (sg =? Z_FIXED)) = true -> m1_strat_ok sg.
Proof.
  intros sg H. unfold m1_strat_ok. repeat rewrite orb_true_iff in H.
  destruct H as [[H|H]|H]; apply Z.eqb_eq in H; [left | right; left | right; right]; exact H.
Qed.

(* ========================================================================== *)
(** ** 2. deflateParams at an SF0 target                                        *)
(* ========================================================================== *)

Lemma m3a_sf0 : forall inv, M2_block_keep inv -> PK_SF0 inv ->
  forall wbits t fed lv0 sg c t', m1_sf0_b lv0 sg = true -> inv wbits t fed ->
    deflate_params lv0 sg t = DfRet c t' -> inv wbits t' fed.
Proof.
  intros inv HB HP wbits t fed lv0 sg c t' Hc Hi H.
  unfold m1_sf0_b, zdefl_level in Hc. apply andb_true_iff in Hc. destruct Hc as [Hl Hs].
  apply Z.leb_le in Hl. apply strat_ok_of_b in Hs.
  unfold deflate_params in H. cbv zeta in H.
  set (lv := if Z.eqb lv0 (-1) then 6 else lv0) in *.
  destruct (_ || _ || _ || _) eqn:Er.
  { injection H as <- <-. exact Hi. }
  assert (Rg : 1 <= lv <= 9).
  { repeat rewrite Bool.orb_false_iff in Er. destruct Er as [[[E1 E2] E3] E4].
    apply Z.ltb_ge in E2. lia. }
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
    apply (HP wbits s1 fed lv sg Hi1 Rg Hs). right.
    rewrite Bool.orb_false_iff in Eb. destruct Eb as [E1 E2]. apply negb_false_iff, Z.eqb_eq in E1, E2.
    split; [| exact E2].
    destruct (zs_in (d_strm s1)); [reflexivity | unfold zlen in E1; cbn [length] in E1; lia].
  - injection H as <- <-.
    apply (HP wbits t fed lv sg Hi Rg Hs). left.
    apply andb_false_iff in Ef. destruct Ef as [Ef|Ef].
    + left. apply Bool.orb_false_iff in Ef. destruct Ef as [E1 E2]. apply negb_false_iff in E1, E2.
      apply Z.eqb_eq in E1. split; [exact E1 | exact E2].
    + right. apply negb_false_iff, Z.eqb_eq in Ef. exact Ef.
Qed.

(** deflateParams' Z_BLOCK call is M2's call with no new input and the room left, or a no-op. *)
Lemma m2_block_of_keep : forall inv ended, sess_keep m2_op inv ended ->
  (forall wbits t fed, inv wbits t fed -> 0 <= zs_availout (d_strm t)) -> M2_block_keep inv.
Proof.
  intros inv ended HK Hav wbits t fed c t' Hi Hd.
  destruct (Z.eq_dec (zs_availout (d_strm t)) 0) as [E0|E0].
  - unfold deflate in Hd.
    assert (X : (Z.ltb Z_BLOCK Z_BLOCK || Z.ltb Z_BLOCK 0) = false) by reflexivity.
    rewrite X in Hd. clear X.
    destruct ((Z.eqb (d_status t) FINISH_STATE) && negb (Z.eqb Z_BLOCK Z_FINISH)).
    + injection Hd as _ <-. exact Hi.
    + rewrite E0 in Hd. cbn [Z.eqb] in Hd. injection Hd as _ <-. exact Hi.
  - assert (Ht : next_call_rt t (zs_in (d_strm t) ++ []) (zs_availout (d_strm t)) = t).
    { rewrite app_nil_r. unfold next_call_rt. destruct t as [? ? ? ? ? ? []]. reflexivity. }
    assert (Ho : m2_op (RtCall [] (zs_availout (d_strm t)) Z_BLOCK)).
    { unfold m2_op, rt_call_ok. split; [constructor|]. split; [pose proof (Hav _ _ _ Hi); lia|].
      unfold m2_flush. right; right; right; right; right. reflexivity. }
    assert (Hs : rt_op_step (RtCall [] (zs_availout (d_strm t)) Z_BLOCK) t = DfRet c t').
    { cbn [rt_op_step]. rewrite Ht. exact Hd. }
    destruct (HK wbits t fed _ c t' Hi Ho Hs) as [Hi1 _]. cbn [op_fed] in Hi1. rewrite app_nil_r in Hi1. exact Hi1.
Qed.

(* ========================================================================== *)
(** ** 3. [lf_ok] across the operations                                         *)
(* ========================================================================== *)

Lemma m2_flush_not_m2 : forall f, m2_flush f -> f <> -2.
Proof.
  intros f Hf X. subst f. unfold m2_flush in Hf.
  destruct Hf as [X|[X|[X|[X|[X|X]]]]]; vm_compute in X; discriminate X.
Qed.

Lemma lf_keep_call : forall t extra ao flush c t1, lf_ok t -> m2_flush flush ->
  rt_op_step (RtCall extra ao flush) t = DfRet c t1 -> lf_ok t1.
Proof.
  intros t extra ao flush c t1 Hl Hf Hs. cbn [rt_op_step] in Hs.
  destruct (deflate_lf _ _ _ _ Hs) as [E | [E | E]]; intros Hb.
  - subst t1. unfold next_call_rt in Hb |- *. cbn [d_status d_lastflush setD_strm] in Hb |- *. exact (Hl Hb).
  - rewrite E. exact (m2_flush_not_m2 flush Hf).
  - rewrite E. lia.
Qed.

(** r2: [rt_pl] across a call (next_call_rt moves only the stream). *)
Lemma pl_keep_call : forall t extra ao flush c t1, rt_pl t ->
  rt_op_step (RtCall extra ao flush) t = DfRet c t1 -> rt_pl t1.
Proof.
  intros t extra ao flush c t1 Hp Hs. cbn [rt_op_step] in Hs.
  apply (deflate_pl _ _ _ _ Hs). exact Hp.
Qed.

Lemma lffin_keep_call : forall t extra ao flush c t1, lf_fin t -> m2_flush flush ->
  rt_op_step (RtCall extra ao flush) t = DfRet c t1 -> lf_fin t1.
Proof.
  intros t extra ao flush c t1 Hl Hf Hs. cbn [rt_op_step] in Hs.
  destruct (deflate_lf _ _ _ _ Hs) as [E | [E | E]]; intros Hb.
  - subst t1. unfold next_call_rt in Hb |- *. cbn [d_status d_lastflush setD_strm] in Hb |- *. exact (Hl Hb).
  - rewrite E. exact (m2_flush_not_m2 flush Hf).
  - rewrite E. lia.
Qed.

(** r3: [ml_ok] across a call. *)
Lemma ml_keep_call : forall t extra ao flush c t1, ml_ok t ->
  rt_op_step (RtCall extra ao flush) t = DfRet c t1 -> ml_ok t1.
Proof.
  intros t extra ao flush c t1 Hm Hs. cbn [rt_op_step] in Hs.
  apply (deflate_ml _ _ _ _ Hs). exact Hm.
Qed.

Lemma m3_block_keep : M2_block_keep m2_inv -> M2_block_keep m3_inv.
Proof.
  intros HB wbits t fed c t' (Hi & Hl & Hp & Hm & Hf) Hd. split; [exact (HB wbits t fed c t' Hi Hd)|].
  split; [|split; [exact (deflate_pl _ _ _ _ Hd Hp)|split; [exact (deflate_ml _ _ _ _ Hd Hm)|]]].
  - destruct (deflate_lf _ _ _ _ Hd) as [E | [E | E]]; intros Hb.
    + subst t'. exact (Hl Hb).
    + rewrite E. unfold Z_BLOCK. lia.
    + rewrite E. lia.
  - destruct (deflate_lf _ _ _ _ Hd) as [E | [E | E]]; intros Hb.
    + subst t'. exact (Hf Hb).
    + rewrite E. unfold Z_BLOCK. lia.
    + rewrite E. lia.
Qed.

(* ========================================================================== *)
(** ** 4. The composition                                                       *)
(* ========================================================================== *)

Lemma m3_start_of : M1_start -> sess_start_cls m3_inv m1_sf0_b true.
Proof.
  intros H level wbits strategy t0 Hc Hw Hnew. split; [|split; [|split; [|split]]].
  - exact (m2_start_of H level wbits strategy t0 Hc Hw Hnew).
  - intros Hb. exfalso. unfold defl_new in Hnew.
    destruct (defl_init2 level Z_DEFLATED wbits 8 strategy) as [g|]; [|discriminate Hnew].
    injection Hnew as <-. revert Hb. cbn [deflate_reset d_status].
    destruct (Z.eqb (dg_wrap g) 2); unfold GZIP_STATE, INIT_STATE, BUSY_STATE; discriminate.
  - (* r2: lm_init leaves prevlen = MIN_MATCH - 1 *)
    unfold defl_new in Hnew.
    destruct (defl_init2 level Z_DEFLATED wbits 8 strategy) as [g|]; [|discriminate Hnew].
    injection Hnew as <-.
    assert (Ep : ls_prevlen (d_ls (deflate_reset g (dg_wrap g))) = MIN_MATCH - 1) by reflexivity.
    unfold rt_pl, SPl. rewrite Ep. unfold MIN_MATCH. split; intros _; lia.
  - (* r3 *)
    unfold defl_new in Hnew.
    destruct (defl_init2 level Z_DEFLATED wbits 8 strategy) as [g|]; [|discriminate Hnew].
    injection Hnew as <-. apply ml_init.
  - intros Hb. exfalso. unfold defl_new in Hnew.
    destruct (defl_init2 level Z_DEFLATED wbits 8 strategy) as [g|]; [|discriminate Hnew].
    injection Hnew as <-. revert Hb. cbn [deflate_reset d_status].
    destruct (Z.eqb (dg_wrap g) 2); unfold GZIP_STATE, INIT_STATE, FINISH_STATE; discriminate.
Qed.

Lemma m3_keep_sf0 : M2_keep -> M2_block_keep m2_inv -> PK_SF0 m3_inv -> sess_keep m3_sf0_op m3_inv m1_ended.
Proof.
  intros HK HB HP wbits t fed o c t1 (Hi & Hl & Hp & Hm & Hlf) Ho Hs.
  destruct Ho as [Ho | (lv & sg & -> & Hc)].
  - destruct (HK wbits t fed o c t1 Hi Ho Hs) as [Hi1 He1].
    split; [split; [exact Hi1|] | exact He1].
    destruct o as [extra ao flush | lv sg]; unfold m2_op, rt_call_ok in Ho; [| destruct Ho].
    destruct Ho as (_ & _ & Hf).
    split; [exact (lf_keep_call t extra ao flush c t1 Hl Hf Hs)|].
    split; [exact (pl_keep_call t extra ao flush c t1 Hp Hs)|].
    split; [exact (ml_keep_call t extra ao flush c t1 Hm Hs)|].
    exact (lffin_keep_call t extra ao flush c t1 Hlf Hf Hs).
  - cbn [rt_op_step] in Hs. cbn [op_fed]. rewrite app_nil_r.
    split; [exact (m3a_sf0 m3_inv (m3_block_keep HB) HP wbits t fed lv sg c t1 Hc
                     (conj Hi (conj Hl (conj Hp (conj Hm Hlf)))) Hs)|].
    intros Ec. exfalso. exact (params_not_end lv sg t c t1 Hs Ec).
Qed.

(** M3 within SF0, composed: everything but [PK_SF0 m3_inv] (mine, M3Sf0Pk) is M1's or M2's. *)
Theorem m3_sf0_face_of : M1_start -> M2_keep -> M2_block_keep m2_inv -> M1_end -> PK_SF0 m3_inv -> M3_face_SF0w.
Proof.
  intros Hs HK HB He HP.
  exact (sess_face_cls m3_sf0_op m3_inv m1_ended m1_sf0_b true (m3_start_of Hs) (m3_keep_sf0 HK HB HP) He).
Qed.
