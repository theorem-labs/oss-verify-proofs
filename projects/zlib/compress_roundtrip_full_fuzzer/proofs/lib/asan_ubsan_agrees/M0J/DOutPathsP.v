(** * M0J.DOutPathsP — (c): the RT deflate PATH LEMMAS under OB_CALL, PROVED (            ,           ;          
      split:                filed the statements, M0J.DOutPaths f0abb8b9, and assembles OB_CALL;              proves
      them).

    - [ob_path_b1 : OB_PATH_B1]: with no credit, a marker-flush call is deflate()'s duplicate-flush Z_BUF_ERROR (only
      last_flush moves, to the same flush).
    - [ob_path_b2 : OB_PATH_B2], [ob_path_fcl : OB_PATH_FCL]: the r1 texts (DOutPaths b7f13742), which take
      [D4dDrain3.DR t0], the state fact g-residue's call_fill / call_keep run on (            's        ask: without it
      B2's unread-input case and FCL's level-0 finish are false).
    B2's proof: a credit left by unread input is D4dDrain3.call_fill (room filled or 6 bytes written); a credit left by
    last_flush or by pending bytes means no room: every exit of deflate() leaves last_flush at the call's flush unless
    it set -1 with no room, and pending bytes only with no room (flush_pending's drain, or, at a need_more with the
    work kept, D4dRank's RK: no bit written from an empty queue).  [run_b2], [body_b2], [call_lp].
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.SwWin plain_halts.SwFill plain_halts.SwEv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M1.M1Status.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_agrees.J2M2.M2L0Keep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.D4dRank plain_halts.ZL2.D4dTrip plain_halts.ZL2.D4dStored ubsan_agrees.ZL2.D4dCall ubsan_agrees.ZL2.D4dCall2 plain_halts.ZL2.D4dRoom ubsan_agrees.ZL2.D4dRoom2
  plain_halts.ZL2.D4dDrain ubsan_agrees.ZL2.D4dDrain2 ubsan_agrees.ZL2.D4dDrain3 ubsan_agrees.ZL2.D4dKeep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DOutStmt.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DOutPaths.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.DLfFrame.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. B1, as filed *)

Theorem ob_path_b1 : OB_PATH_B1.
Proof.
  intros fl t0 c t1 Hf Ha Hst Hcond E.
  unfold ob_cond in Hcond.
  apply orb_false_iff in Hcond. destruct Hcond as (Hc12 & Hpend).
  apply orb_false_iff in Hc12. destruct Hc12 as (Hrank & Hin).
  apply negb_false_iff, Z.eqb_eq in Hin. apply negb_false_iff, Z.eqb_eq in Hpend.
  apply Z.ltb_ge in Hrank.
  unfold deflate in E. cbv zeta in E.
  replace ((Z.ltb Z_BLOCK fl) || (Z.ltb fl 0)) with false in E
    by (symmetry; apply orb_false_iff; split; apply Z.ltb_ge; unfold Z_BLOCK; lia).
  replace ((Z.eqb (d_status t0) FINISH_STATE) && negb (Z.eqb fl Z_FINISH)) with false in E
    by (symmetry; apply andb_false_iff; left; apply Z.eqb_neq; exact Hst).
  replace (Z.eqb (zs_availout (d_strm t0)) 0) with false in E by (symmetry; apply Z.eqb_neq; lia).
  cbv iota in E.
  destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (setD_lastflush fl t0))))) 0)) eqn:Ep.
  { exfalso. apply negb_true_iff, Z.eqb_neq in Ep. exact (Ep Hpend). }
  match type of E with context [if ?c then DfRet Z_BUF_ERROR _ else _] => destruct c eqn:Eb end.
  2:{ exfalso. revert Eb.
      change (zlen (zs_in (d_strm (setD_lastflush fl t0)))) with (zlen (zs_in (d_strm t0))). rewrite Hin.
      replace (Z.leb (RANK fl) (RANK (d_lastflush t0))) with true by (symmetry; apply Z.leb_le; exact Hrank).
      replace (negb (Z.eqb fl Z_FINISH)) with true
        by (symmetry; apply negb_true_iff, Z.eqb_neq; unfold Z_FINISH; lia).
      intros X; discriminate X. }
  injection E as <- <-.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  unfold ob_cond. cbn [d_lastflush setD_lastflush d_strm d_ts].
  rewrite Z.ltb_irrefl, Hin, Hpend. reflexivity.
Qed.

(** ** 2. Small facts *)

Lemma gw_of_dr0 : forall s, DR s -> GW s.
Proof.
  intros s (I & (Gk & W1 & W2 & W3 & W4) & (G1 & G2) & V & A & M & Z0).
  unfold GW, SV. split; [exact V|]. split; [lia|]. split; [lia|]. split; [exact G2 | lia].
Qed.

Lemma fp_lf0 : forall s, d_lastflush (flush_pending s) = d_lastflush s.
Proof. intros s. unfold flush_pending. cbv zeta. destruct (Z.eqb _ 0); reflexivity. Qed.

Lemma hdr_lf0 : forall s, d_lastflush (zlib_header s) = d_lastflush s /\ d_lastflush (gzip_header s) = d_lastflush s.
Proof.
  intros s. split; [unfold zlib_header | unfold gzip_header]; cbv zeta;
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

Lemma hdr_st0 : forall s, d_status (zlib_header s) = BUSY_STATE /\ d_status (gzip_header s) = BUSY_STATE.
Proof.
  intros s. destruct (header_in s) as (_ & Zs & _ & Gs). split; [exact Zs | exact Gs].
Qed.

Lemma rkC_fp0 : forall s, rkC (flush_pending s) = rkC s.
Proof. intros s. destruct (fp_parts s) as (FL & FI & FS & _). unfold rkC. rewrite FL, FI, FS. reflexivity. Qed.

(** ** 3. B2: last_flush and the queue at every exit *)

Definition LPB2 (fl : Z) (t1 : DSt) : Prop :=
  (d_lastflush t1 = fl \/ zs_availout (d_strm t1) = 0)
  /\ (bw_out (ts_bw (d_ts t1)) <> [] -> zs_availout (d_strm t1) = 0).

Lemma run_b2 : forall fl s c t1, 1 <= fl <= 3 -> DR s -> bw_out (ts_bw (d_ts s)) = [] ->
  bw_valid (ts_bw (d_ts s)) <= 7 -> d_status s <> FINISH_STATE -> d_lastflush s = fl ->
  deflate_run fl s = DfRet c t1 -> rkC t1 = rkC s -> LPB2 fl t1.
Proof.
  intros fl s c t1 Hf Ds Qs V7 Sts Lfs E.
  pose proof Ds as (Is & Ls & Gs & Vs & As & Mc & Z0f).
  pose proof (gw_of_dr0 s Ds) as Gw.
  unfold deflate_run in E. cbv zeta in E.
  destruct (_ || _ || _) eqn:Ec.
  2:{ exfalso. apply orb_false_iff in Ec. destruct Ec as (_ & Ec3). apply andb_false_iff in Ec3.
      destruct Ec3 as [X|X]; apply negb_false_iff, Z.eqb_eq in X; [unfold Z_NO_FLUSH in X; lia | exact (Sts X)]. }
  destruct (dispatch fl s) as [bs sa] eqn:Ed.
  pose proof (dispatch_lf fl s bs sa Ed) as Lfa.
  destruct (dispatch_f fl s bs sa Ls Gs (dr_sq s Ds Qs) Mc Ed) as ((F1 & F2 & F3 & F4) & _).
  assert (Oa : OI s sa).
  { destruct Gs as (Gw' & Gp). apply (dispatch_oi fl s bs sa Is); [split; [exact Qs | lia] | lia | lia | exact Ed]. }
  pose proof Oa as ((m & Em) & _ & Ra). destruct (Ra As) as (Aa & _).
  destruct bs; cbv iota in E.
  - (* need_more *)
    injection E as <- <-.
    destruct (Z.eqb_spec (zs_availout (d_strm sa)) 0) as [Z0|Z0]; cbv iota; intros Hc.
    + split; [right; exact Z0 | intros _; exact Z0].
    + split; [left; rewrite Lfa; exact Lfs|].
      intros Hp. exfalso. apply Hp.
      destruct (dispatch_spec fl s NeedMore sa Is Gw Ed) as (Fs & _).
      destruct Fs as [(_ & R) | (Ff & _)]; [| unfold Z_FINISH in Ff; lia].
      destruct (R Is) as (Ia & Ca & [Lt | (Ta & Va)]); [exfalso; lia|].
      unfold rkT, bwT in Ta. rewrite Qs, Em, zlen_app_ in Ta.
      assert (Vsa : 0 <= bw_valid (ts_bw (d_ts sa))) by (destruct (Va ltac:(unfold rkV; lia)) as (V1 & _); exact V1).
      pose proof (zlen_nn m). pose proof (zlen_nn (bw_out (ts_bw (d_ts sa)))).
      apply zlen_nil'. change (zlen (@nil Z)) with 0 in Ta. lia.
  - (* block_done: the marker, the flush *)
    match type of E with context [flush_pending ?X] => set (sc := X) in E end.
    assert (Lsc : d_lastflush sc = d_lastflush sa /\ zs_availout (d_strm sc) = zs_availout (d_strm sa))
      by (unfold sc; repeat match goal with |- context [if ?c then _ else _] => destruct c end; split; reflexivity).
    destruct Lsc as (Lsc & Asc).
    destruct (Z.eqb_spec (zs_availout (d_strm (flush_pending sc))) 0) as [Z0|Z0].
    + injection E as <- <-. intros _. split; [right; exact Z0 | intros _; exact Z0].
    + destruct (negb (fl =? Z_FINISH)) eqn:Ef.
      2:{ exfalso. apply negb_false_iff, Z.eqb_eq in Ef. unfold Z_FINISH in Ef. lia. }
      injection E as <- <-. intros _.
      split; [left; rewrite fp_lf0, Lsc, Lfa; exact Lfs|].
      intros Hp. apply fp_full; [lia | exact Hp].
  - (* finish_started: only at Z_FINISH *)
    exfalso. destruct (F4 (or_introl eq_refl)) as (Ff & _). unfold Z_FINISH in Ff. lia.
  - (* finish_done: only at Z_FINISH *)
    exfalso. destruct (F4 (or_intror eq_refl)) as (Ff & _). unfold Z_FINISH in Ff. lia.
Qed.

Lemma body_b2 : forall fl s c t1, 1 <= fl <= 3 -> DR s -> bw_out (ts_bw (d_ts s)) = [] ->
  bw_valid (ts_bw (d_ts s)) <= 7 -> d_status s <> FINISH_STATE -> d_lastflush s = fl ->
  deflate_body fl s = DfRet c t1 -> rkC t1 = rkC s -> LPB2 fl t1.
Proof.
  intros fl s c t1 Hf Ds Qs V7 Sts Lfs E.
  unfold deflate_body in E. cbv zeta in E.
  replace ((Z.eqb (d_status s) FINISH_STATE) && negb (Z.eqb (zlen (zs_in (d_strm s))) 0)) with false in E
    by (symmetry; apply andb_false_iff; left; apply Z.eqb_neq; exact Sts).
  cbv iota in E.
  set (s0 := if (Z.eqb (d_status s) INIT_STATE) && (Z.eqb (d_wrap s) 0) then setD_status BUSY_STATE s else s) in E.
  assert (D0 : DR s0 /\ bw_out (ts_bw (d_ts s0)) = [] /\ bw_valid (ts_bw (d_ts s0)) <= 7
               /\ d_status s0 <> FINISH_STATE /\ d_lastflush s0 = fl /\ rkC s0 = rkC s).
  { unfold s0. destruct ((Z.eqb (d_status s) INIT_STATE) && (Z.eqb (d_wrap s) 0)).
    - split; [exact Ds|]. split; [exact Qs|]. split; [exact V7|].
      split; [cbn [d_status setD_status]; unfold BUSY_STATE, FINISH_STATE; lia|]. split; [exact Lfs | reflexivity].
    - split; [exact Ds|]. split; [exact Qs|]. split; [exact V7|]. split; [exact Sts|]. split; [exact Lfs | reflexivity]. }
  destruct D0 as (D0 & Q0 & V0 & S0 & L0 & C0).
  assert (Hh : forall h, (h = zlib_header \/ h = gzip_header) ->
            (if negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending (h s0)))))) 0)
             then DfRet Z_OK (setD_lastflush (-1) (flush_pending (h s0)))
             else deflate_run fl (flush_pending (h s0))) = DfRet c t1 -> rkC t1 = rkC s -> LPB2 fl t1).
  { intros h Hh E2.
    assert (HP : d_cfg (h s0) = d_cfg s0 /\ d_ls (h s0) = d_ls s0 /\ ts_symnext (d_ts (h s0)) = ts_symnext (d_ts s0)
                 /\ bw_valid (ts_bw (d_ts (h s0))) = bw_valid (ts_bw (d_ts s0))
                 /\ zs_availout (d_strm (h s0)) = zs_availout (d_strm s0))
      by (destruct Hh as [-> | ->]; [apply zlib_header_q | apply gzip_header_q]).
    destruct HP as (C1 & L1 & S1 & V1 & A1).
    assert (HQ : d_lastflush (h s0) = d_lastflush s0 /\ d_status (h s0) = BUSY_STATE /\ rkC (h s0) = rkC s0)
      by (destruct Hh as [-> | ->]; [split; [exact (proj1 (hdr_lf0 s0))| split; [exact (proj1 (hdr_st0 s0))| exact (proj1 (zlib_header_parts s0))]]
                                   | split; [exact (proj2 (hdr_lf0 s0))| split; [exact (proj2 (hdr_st0 s0))| exact (proj1 (gzip_header_parts s0))]]]).
    destruct HQ as (Lh & Sh & Ch).
    pose proof D0 as (_ & _ & _ & Vs0 & As0 & _).
    destruct (fp_parts (h s0)) as (FL & _ & FS & _).
    assert (Ah : 0 <= zs_availout (d_strm (h s0))) by lia.
    destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending (h s0)))))) 0)) eqn:Ep.
    - injection E2 as <- <-. intros _.
      assert (Z1 : zs_availout (d_strm (flush_pending (h s0))) = 0).
      { apply fp_full; [exact Ah|]. apply negb_true_iff, Z.eqb_neq in Ep. intros D. apply Ep. rewrite D. reflexivity. }
      split; [right; exact Z1 | intros _; exact Z1].
    - apply negb_false_iff, Z.eqb_eq in Ep. intros Hc.
      apply (run_b2 fl (flush_pending (h s0)) c t1 Hf); [| exact (zlen_nil' _ Ep) | | | | exact E2 |].
      + apply (dr_frame s0); [exact D0 | rewrite fp_cfg; exact C1 | rewrite FL; exact L1 | rewrite FS; exact S1 | |].
        * left. apply fp_v7. lia.
        * pose proof (fp_av (h s0) Ah). lia.
      + pose proof (fp_v7 (h s0) ltac:(lia)). lia.
      + rewrite fp_status2, Sh. unfold BUSY_STATE, FINISH_STATE. lia.
      + rewrite fp_lf0, Lh. exact L0.
      + rewrite rkC_fp0, Ch, C0. exact Hc. }
  destruct (Z.eqb (d_status s0) INIT_STATE); [exact (Hh zlib_header (or_introl eq_refl) E)|].
  destruct (Z.eqb (d_status s0) GZIP_STATE); [exact (Hh gzip_header (or_intror eq_refl) E)|].
  intros Hc. apply (run_b2 fl s0 c t1 Hf D0 Q0 V0 S0 L0 E). rewrite Hc, C0. reflexivity.
Qed.

Lemma call_lp : forall fl t0 c t1, 1 <= fl <= 3 -> 1 <= zs_availout (d_strm t0) -> DR t0 ->
  d_status t0 <> FINISH_STATE -> bw_valid (ts_bw (d_ts t0)) <= 7 ->
  deflate fl t0 = DfRet c t1 -> rkC t1 = rkC t0 -> LPB2 fl t1.
Proof.
  intros fl t0 c t1 Hf Ha D0 Ns0 V7 E.
  pose proof D0 as (Is & Ls & Gs & Vs & As & Mc & Z0f).
  unfold deflate in E. cbv zeta in E.
  replace ((Z.ltb Z_BLOCK fl) || (Z.ltb fl 0)) with false in E
    by (symmetry; apply orb_false_iff; split; apply Z.ltb_ge; unfold Z_BLOCK; lia).
  replace ((Z.eqb (d_status t0) FINISH_STATE) && negb (Z.eqb fl Z_FINISH)) with false in E
    by (symmetry; apply andb_false_iff; left; apply Z.eqb_neq; exact Ns0).
  replace (Z.eqb (zs_availout (d_strm t0)) 0) with false in E by (symmetry; apply Z.eqb_neq; lia).
  cbv iota in E.
  set (s0 := setD_lastflush fl t0) in E.
  assert (Ds0 : DR s0) by exact D0.
  assert (As0 : 0 <= zs_availout (d_strm s0)) by exact As.
  destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts s0)))) 0)) eqn:Ep.
  - destruct (Z.eqb_spec (zs_availout (d_strm (flush_pending s0))) 0) as [Z1|Z1].
    + injection E as <- <-. intros _. split; [right; exact Z1 | intros _; exact Z1].
    + destruct (fp_parts s0) as (FL & FI & FS & _).
      intros Hc.
      apply (body_b2 fl (flush_pending s0) c t1 Hf); [| | | | | exact E |].
      * apply (dr_frame s0); [exact Ds0 | apply fp_cfg | exact FL | exact FS | left; apply fp_v7; exact Vs |].
        pose proof (fp_av s0 As0). lia.
      * exact (M2L0Keep.fp_drained_any s0 As0 Z1).
      * pose proof (fp_v7 s0 Vs). lia.
      * rewrite fp_status2. exact Ns0.
      * rewrite fp_lf0. reflexivity.
      * rewrite rkC_fp0, Hc. reflexivity.
  - apply negb_false_iff, Z.eqb_eq in Ep.
    match type of E with context [if ?c then DfRet Z_BUF_ERROR s0 else _] => destruct c eqn:Eb end.
    + injection E as <- <-. intros _.
      split; [left; reflexivity | intros N; exfalso; apply N; exact (zlen_nil' _ Ep)].
    + intros Hc. apply (body_b2 fl s0 c t1 Hf Ds0 (zlen_nil' _ Ep) V7 Ns0 eq_refl E). rewrite Hc. reflexivity.
Qed.

(** OB_PATH_B2 as filed in r1 (DOutPaths b7f13742: [DR t0] after the flush range). *)
Theorem ob_path_b2 : OB_PATH_B2.
Proof.
  intros fl t0 c t1 Hf D0 Ha I0 G0 St0 Ns0 V7 E Hc Hp Hcond.
  destruct (call_fill fl t0 c t1 ltac:(lia) D0 (fun X => False_ind _ (Ns0 X)) E) as (FF1 & _).
  destruct (call_lp fl t0 c t1 Hf Ha D0 Ns0 V7 E Hc) as (LP1 & LP2).
  unfold ob_cond in Hcond. apply orb_true_iff in Hcond. destruct Hcond as [Hc12|Hpd].
  - apply orb_true_iff in Hc12. destruct Hc12 as [Hr|Hin].
    + destruct LP1 as [Lf|A0]; [rewrite Lf, Z.ltb_irrefl in Hr; discriminate Hr | left; exact A0].
    + apply negb_true_iff, Z.eqb_neq in Hin.
      destruct (FF1 ltac:(unfold Z_FINISH; lia) ltac:(intros N; apply Hin; rewrite N; reflexivity)) as [A|A];
        [left; exact A | right; left; exact A].
  - apply negb_true_iff, Z.eqb_neq in Hpd. left. apply LP2. intros N. apply Hpd. rewrite N. reflexivity.
Qed.

(** ** 4. FCL *)

Lemma body_fin_in : forall f s c t, d_status s = FINISH_STATE -> zs_in (d_strm s) <> [] ->
  deflate_body f s = DfRet c t -> t = s.
Proof.
  intros f s c t Es Ein E. unfold deflate_body in E.
  replace ((Z.eqb (d_status s) FINISH_STATE) && negb (Z.eqb (zlen (zs_in (d_strm s))) 0)) with true in E
    by (symmetry; apply andb_true_iff; split; [apply Z.eqb_eq; exact Es
                                              | apply negb_true_iff, Z.eqb_neq; intros N; apply Ein; exact (zlen_nil' _ N)]).
  injection E as _ E2. symmetry. exact E2.
Qed.

(** OB_PATH_FCL as filed in r1 (DOutPaths b7f13742: [DR t0] after the flush range). *)
Theorem ob_path_fcl : OB_PATH_FCL.
Proof.
  intros fl t0 c t1 Hf D0 Ha I0 G0 St0 V7 Hfin E Es1.
  destruct (Z.eq_dec (d_status t0) FINISH_STATE) as [Es0|Ns0].
  2:{ assert (F0 : FC fl t0) by (intros X; exfalso; exact (Ns0 X)).
      destruct (call_keep fl t0 c t1 Hf D0 St0 F0 E) as (_ & _ & _ & _ & _ & Kf & _).
      exact (proj2 (proj2 (Kf Es1))). }
  destruct (Hfin Es0) as (Ef & La0).
  destruct (zs_in (d_strm t0)) as [|b bs] eqn:Ein.
  { assert (F0 : FC fl t0) by (intros _; split; [exact Ef| split; [exact Ein| exact La0]]).
    destruct (call_keep fl t0 c t1 Hf D0 St0 F0 E) as (_ & _ & _ & _ & _ & Kf & _).
    exact (proj2 (proj2 (Kf Es1))). }
  (* input left at FINISH_STATE: Z_BUF_ERROR, or no room after the pending flush; the lookahead is untouched *)
  assert (Hne : zs_in (d_strm t0) <> []) by (rewrite Ein; discriminate).
  subst fl.
  unfold deflate in E. cbv zeta in E.
  replace ((Z.ltb Z_BLOCK Z_FINISH) || (Z.ltb Z_FINISH 0)) with false in E by reflexivity.
  rewrite Es0 in E.
  replace ((Z.eqb FINISH_STATE FINISH_STATE) && negb (Z.eqb Z_FINISH Z_FINISH)) with false in E by reflexivity.
  replace (Z.eqb (zs_availout (d_strm t0)) 0) with false in E by (symmetry; apply Z.eqb_neq; lia).
  cbv iota in E.
  set (s0 := setD_lastflush Z_FINISH t0) in E.
  assert (Ss0 : d_status s0 = FINISH_STATE) by exact Es0.
  assert (Is0 : zs_in (d_strm s0) <> []) by exact Hne.
  destruct (fp_parts s0) as (FL & FI & _).
  destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts s0)))) 0)).
  - destruct (Z.eqb (zs_availout (d_strm (flush_pending s0))) 0).
    + injection E as <- <-. cbn [d_ls setD_lastflush]. rewrite FL. exact La0.
    + assert (Et : t1 = flush_pending s0).
      { apply (body_fin_in Z_FINISH (flush_pending s0) c t1); [rewrite fp_status2; exact Ss0 | rewrite FI; exact Is0
                                                             | exact E]. }
      rewrite Et, FL. exact La0.
  - match type of E with context [if ?c then DfRet Z_BUF_ERROR s0 else _] => destruct c eqn:Eb end.
    + exfalso. apply andb_true_iff in Eb. destruct Eb as (_ & Eb). discriminate Eb.
    + assert (Et : t1 = s0) by exact (body_fin_in Z_FINISH s0 c t1 Ss0 Is0 E).
      rewrite Et. exact La0.
Qed.
