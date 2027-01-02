(* unit-d (Part D, FG, NH,           ): FG's non-header case. Defl6u_E8M.dsafe6uh at a run state with        's
   DIGc that is not a header case (Defl6x_T0.hcase):
   - BUSY or FINISH at any gzhead, including the overhang entry state (bytes pending, fewer than 8 bits held: hz,
     where dcore holds only on the bits-cleared copy). The front reads the state through hn; past the entry flush
     (G3) X3 has nothing pending, so hn X3 is the record-free copy and dcore holds there.
   - The block part at BUSY is the block entry's bsafe_f at X4g = X3 (a premise here;        's BSE gives it).
   - At FINISH there are no blocks (no input, no lookahead), and the trailer is F0b's trl_facts on the record-free copy.
   - GZIP_STATE with no record: DIGc is then dcore of the state itself, so F0b's dsafe6h_Y applies.
   NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvKeep DeflateInv
  RefDeflateEnd1 RefDeflateHdr4 RefDeflateHdr5 RefDeflateTrl1 SendModel DeflInvCore DeflateGzSw0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import Defl6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Defl6_1_free Defl6_5_free Defl6_6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6g_M Defl6h_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6x_G. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_T0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6u_E8M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflInst6x.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU ZdDeflInvG2U ZdDeflInvG7U ZdDeflInvG8U
  ZdDeflInvG11U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdSafe0aU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdSafe0bU.
Import ListNotations.
Local Open Scope Z_scope.

Unset Lia Cache.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Local Notation CS6x := (Defl6g_M.strat_safe DeflInst6x.STS6x DeflInst6x.FAS6x DeflInst6x.SLS6x DeflInst6x.HUS6x
                                            DeflInst6x.RLS6x).

(** the record pointer overwritten: the fields NH reads *)
Lemma gz_get : forall s g, ds_status (set_gzhead s g) = ds_status s /\ ds_pending (set_gzhead s g) = ds_pending s
  /\ ds_pending_out (set_gzhead s g) = ds_pending_out s /\ ds_strm (set_gzhead s g) = ds_strm s
  /\ ds_wrap (set_gzhead s g) = ds_wrap s /\ ds_lookahead (set_gzhead s g) = ds_lookahead s
  /\ ds_level (set_gzhead s g) = ds_level s /\ ds_strategy (set_gzhead s g) = ds_strategy s.
Proof. intros s g. destruct s; repeat split. Qed.

Lemma zb_gz : forall Y g, zb (set_gzhead Y g) = set_gzhead (zb Y) g.
Proof. intros Y g. destruct Y; reflexivity. Qed.

(** hn at a status that is not a header state: the record-free copy, the bits cleared in the overhang *)
Lemma hn_nh : forall s, hdr4 (ds_status s) = false -> hn s = (if hz s then zb (set_gzhead s 0) else set_gzhead s 0).
Proof.
  intros s H. unfold hn, ZdDeflInvGU.hs. rewrite (hst_other_of_hdr4 _ H). unfold sg.
  replace (set_status s (ds_status s)) with s by (destruct s; reflexivity). reflexivity.
Qed.

Lemma hn_get : forall s, hdr4 (ds_status s) = false ->
  ds_status (hn s) = ds_status s /\ ds_pending (hn s) = ds_pending s /\ ds_pending_out (hn s) = ds_pending_out s
  /\ ds_strm (hn s) = ds_strm s /\ ds_wrap (hn s) = ds_wrap s /\ ds_lookahead (hn s) = ds_lookahead s
  /\ ds_level (hn s) = ds_level s /\ ds_strategy (hn s) = ds_strategy s /\ ds_w_bits (hn s) = ds_w_bits s
  /\ ds_last_flush (hn s) = ds_last_flush s /\ ds_lit_bufsize (hn s) = ds_lit_bufsize s.
Proof. intros s H. rewrite (hn_nh s H). destruct (hz s); unfold zb; destruct s; repeat split. Qed.

(** fp_pre6 reads neither the record pointer nor, with fewer than 8 bits held, the bits *)
Lemma fp_pre6_gz : forall PBL Y g, fp_pre6 PBL (set_gzhead Y g) -> fp_pre6 PBL Y.
Proof.
  intros PBL Y g. unfold fp_pre6, BINV. cbv zeta. rewrite gzsw_tr_flush_bits. generalize (tr_flush_bits Y). intros T.
  destruct T, Y. cbn. tauto.
Qed.

Lemma fp_pre6_unzb : forall PBL Y, 0 <= ds_bi_valid Y < 8 -> 0 <= ds_bi_buf Y < 2 ^ 16 ->
  fp_pre6 PBL (zb Y) -> fp_pre6 PBL Y.
Proof.
  intros PBL Y B BB. unfold fp_pre6, BINV. cbv zeta. unfold tr_flush_bits.
  rewrite (bi_flush_small Y ltac:(lia)), (bi_flush_small (zb Y)) by (unfold zb; destruct Y; cbn; lia).
  unfold zb. destruct Y. cbn in *. intros ((_ & _ & P) & R). split; [split; [lia | split; [exact BB | exact P]] | exact R].
Qed.

(** the trailer reads neither *)
Lemma trl_stg_gz : forall X g, trl_stg (set_gzhead X g) = set_gzhead (trl_stg X) g.
Proof.
  intros X g. destruct X. unfold trl_stg. cbn -[tb_post Defl6_6_free.trl_st].
  destruct (_ =? 2); reflexivity.
Qed.

Section NH.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.
  Hypothesis HOCAP : OCAP < 2 ^ 31.
  Local Notation DIGc := (DIGc ws hs PBL ILEN OCAP tot0).
  Local Notation dc := (dcore ws hs PBL ILEN OCAP tot0).

  (** past the entry flush (G3), at a non-header status: dcore on X3's record-free copy, nothing pending *)
  Lemma X3_dc : forall s f, DIGc s -> -2 <= f <= 5 -> G3 s f -> hdr4 (ds_status s) = false ->
    dc (set_gzhead (X3 s f) 0) /\ ds_pending (X3 s f) = 0 /\ ds_pending_out (X3 s f) = 0.
  Proof.
    intros s f Hs F G H4.
    pose proof (DIGc_last_flush ws hs PBL ILEN OCAP tot0 s f F Hs) as H1.
    assert (Hx : DIGc (X3 s f) /\ ds_pending (X3 s f) = 0 /\ ds_pending_out (X3 s f) = 0).
    { unfold G3 in G. unfold X3, X2, X1 in G |- *.
      destruct (Z.eqb_spec (ds_pending s) 0) as [P0|P0]; cbv beta iota in G |- *.
      - assert (P1 : ds_pending (set_last_flush s f) = 0) by (destruct s; exact P0).
        split; [exact H1|]. split; [exact P1|]. exact (DIGc_po0 ws hs PBL ILEN OCAP tot0 _ H1 P1).
      - specialize (G P0).
        destruct (DIGc_flush ws hs PBL ILEN OCAP tot0 HPBL (set_last_flush s f) H1 ltac:(destruct s; exact P0))
          as (Hx & Hao & _ & _).
        destruct (Hao G) as (Px & Pox). split; [exact Hx|]. split; [exact Px | exact Pox]. }
    destruct Hx as ((D & _) & Px & Pox).
    pose proof (X3_keeps s f) as (Ks & _).
    rewrite (hn_gz0 (X3 s f) Px ltac:(rewrite Ks; exact H4)) in D.
    split; [exact D|]. split; [exact Px | exact Pox].
  Qed.

  (** NH for any block SAFE: the block entry's bsafe_f at BUSY is a premise (       's BSE at X3 gives it), and CS
      (the SAFE at a record-free BUSY state, F0b's csafe_of on U) serves GZIP_STATE with no record *)
  Theorem NH_core : forall (CSAFE : deflate_state -> Z -> Prop) s f, DIGc s -> 0 <= f <= 5 ->
    0 < cs_avail_out (ds_strm s) < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm s) < 2 ^ 31 -> cs_next_in (ds_strm s) = 0 ->
    (ds_status s <> FINISH_STATE -> ds_wrap s = 2) ->
    (ds_status s = FINISH_STATE -> f = Z_FINISH /\ cs_avail_in (ds_strm s) = 0) ->
    Defl6h_M.rank_err s f = false ->
    (forall X, ZB ws hs PBL ILEN OCAP tot0 X -> ds_status X = BUSY_STATE -> CSAFE X f) ->
    (ds_status s = BUSY_STATE -> G3 s f -> Defl6x_G.bsafe_f CSAFE s f (X3 s f)) ->
    ~ Defl6x_T0.hcase s -> Defl6u_E8M.dsafe6uh CSAFE s f.
  Proof.
    intros CSAFE s f Hs F AO AI NI W F666 RK CS BS NHC.
    pose proof Hs as (D & B & BB & HH & GZ).
    assert (H4 : hdr4 (ds_status s) = false).
    { destruct (hdr4 (ds_status s)) eqn:E; [|reflexivity]. exfalso. apply NHC.
      split; [| intros X; rewrite X in E; discriminate E].
      unfold hdr4 in E. unfold Defl6x_G.hstat.
      apply orb_true_iff in E as [E|E]; [apply orb_true_iff in E as [E|E]; [apply orb_true_iff in E as [E|E]|]|];
        apply Z.eqb_eq in E; tauto. }
    pose proof (hn_get s H4) as (Gs & Gp & Gpo & Gm & Gw & Glk & Glv & Gsg & Gwb & Glf & Glb).
    pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D)
      as (qWs & qPB & qPbs & qPba & qPp & qPo & qPop & qBv & qBb & qAi & qNi & qIL & qIL32 & qAo & qOut & qOc & qOl
          & qTi & qAd & qWr & qLf & qSs & qLk & qLv & qSt).
    rewrite Gp, Gpo, Gm, Gw, Glf, Glk, Glv, Gsg in *.
    pose proof (dcore_status_ok _ _ _ _ _ _ _ D) as SO. rewrite Gs in SO. unfold dstatus_ok in SO.
    pose proof (cf_wbits _ (co_cfg _ _ _ _ _ _ _ D)) as WB. rewrite Gwb in WB.
    pose proof (co_pbl _ _ _ _ _ _ _ D) as EPB. rewrite Glb in EPB.
    pose proof (dc_ilen _ _ _ _ (co_call _ _ _ _ _ _ _ D)) as IL. rewrite Gm in IL.
    pose proof (di_initw _ _ _ _ (co_inv _ _ _ _ _ _ _ D)) as IW. rewrite Gs, Gw in IW.
    assert (SO' : ds_status s = INIT_STATE \/ ds_status s = GZIP_STATE
                  \/ (ds_status s = BUSY_STATE \/ ds_status s = FINISH_STATE)).
    { destruct SO as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; try (rewrite E in H4; discriminate H4).
      - left. exact E.
      - right. left. exact E.
      - right. right. left. exact E.
      - right. right. right. exact E. }
    clear SO. destruct SO' as [E|[E|SB]].
    - (* INIT_STATE: wrap 2 against di_initw *)
      exfalso. assert (W2 : ds_wrap s = 2) by (apply W; rewrite E; discriminate). pose proof (IW E). lia.
    - (* GZIP_STATE: no record (else a header case), so DIGc is dcore of s itself *)
      assert (G0 : ds_gzhead s = 0).
      { destruct (Z.eq_dec (ds_gzhead s) 0) as [G0|G0]; [exact G0|]. exfalso. apply NHC.
        split; [left; exact E | intros _; exact G0]. }
      assert (Z0 : hz s = false).
      { unfold hz. rewrite H4, E. unfold INIT_STATE, GZIP_STATE. cbn [Z.eqb Pos.eqb orb negb].
        rewrite andb_false_r. reflexivity. }
      rewrite (hn_nh s H4), Z0 in D. replace (set_gzhead s 0) with s in D by (rewrite <- G0; destruct s; reflexivity).
      split; [| split; [lia | exact RK]].
      exact (ZdSafe0bU.dsafe6h_Y ws hs PBL ILEN OCAP tot0 HPBL HOCAP f F s D (proj1 AO) (proj2 AI) NI F666 CSAFE CS).
    - (* BUSY / FINISH, any record, the overhang included *)
      assert (N42 : ds_status s <> 42) by (unfold BUSY_STATE, FINISH_STATE in SB; lia).
      assert (N57 : ds_status s <> 57) by (unfold BUSY_STATE, FINISH_STATE in SB; lia).
      assert (EX4 : X4g s f = X3 s f)
        by (unfold X4g; rewrite (proj2 (Z.eqb_neq _ _) N42), (proj2 (Z.eqb_neq _ _) N57); reflexivity).
      pose proof (X3_keeps s f) as (K3s & K3w & _ & _ & K3lv & K3sg & _ & K3ad & K3ai).
      pose proof (X1_keeps s f) as (K1s & K1w & K1p & K1ss & K1wb & K1lv & K1sg & K1st).
      assert (X3F : G3 s f -> dc (set_gzhead (X3 s f) 0) /\ ds_pending (X3 s f) = 0 /\ ds_pending_out (X3 s f) = 0)
        by (intros G; exact (X3_dc s f Hs ltac:(lia) G H4)).
      (* at FINISH no blocks: no input, no lookahead *)
      assert (NB : ds_status s = FINISH_STATE -> G3 s f -> blocks_cond (X4g s f) f = false).
      { intros EF G. destruct (X3F G) as (D3 & _ & _).
        destruct (gz_get (X3 s f) 0) as (Xs & _ & _ & _ & _ & Xlk & _ & _).
        pose proof (proj1 (di_finlook _ _ _ _ (co_inv _ _ _ _ _ _ _ D3) ltac:(rewrite Xs, K3s; exact EF))) as LK.
        rewrite Xlk in LK. rewrite EX4. unfold blocks_cond.
        rewrite K3ai, (proj2 (F666 EF)), LK, K3s, EF, !Z.eqb_refl. cbn [negb orb]. rewrite andb_false_r. reflexivity. }
      (* bsafe_f at BUSY, with its PBL read as the call's *)
      assert (BSX : ds_status s = BUSY_STATE -> G3 s f ->
        let PBL' := PBL in Defl6x_G.bsafe_f CSAFE s f (X4g s f)).
      { intros EB G. rewrite EX4. exact (BS EB G). }
      split; [| split; [lia | exact RK]].
      unfold dsafe6h. cbv zeta. rewrite EPB.
      split.
      { (* dliveh *)
        unfold dliveh, dstat_liveh, Defl6_1_free.dstat_live.
        split; [lia|].
        split; [destruct SB as [EB|EF]; [rewrite EB; left; right; left | rewrite EF; left; right; right]; reflexivity|].
        split; [lia|]. split; [lia|].
        split; [intros X; exact (proj1 (F666 X))|]. split; [intros X; exact (proj2 (F666 X))|].
        split; [split; intros X; exfalso; lia|].
        split; [lia|]. split; [lia|]. split; [exact WB|]. split; [lia|]. split; [lia|]. split; [exact NI | lia]. }
      split.
      { (* the entry flush: fp_pre6 at X1 through hn, the bits cleared in the overhang *)
        intros P.
        pose proof (DIGc_last_flush ws hs PBL ILEN OCAP tot0 s f ltac:(lia) Hs) as H1.
        fold (X1 s f) in H1.
        assert (P1 : ds_pending (X1 s f) <> 0) by (rewrite K1p; exact P).
        assert (H41 : hdr4 (ds_status (X1 s f)) = false) by (rewrite K1s; exact H4).
        destruct (DIGc_flush ws hs PBL ILEN OCAP tot0 HPBL (X1 s f) H1 P1) as (H2 & _ & _ & S2 & A2 & O2).
        fold (X2 s f) in H2, S2, A2, O2.
        assert (FP : fp_pre6 PBL (X1 s f)).
        { pose proof H1 as (D1 & B1 & BB1 & _). rewrite (hn_nh _ H41) in D1.
          assert (FPh : forall Y, dc Y -> fp_pre6 PBL Y)
            by (intros Y DYc; exact (ZdSafe0aU.fp_pre6_of_ok PBL OCAP Y HOCAP ltac:(lia) (dcore_fp_ok _ _ _ _ _ _ HPBL Y DYc))).
          destruct (hz (X1 s f)) eqn:Z1.
          - pose proof (hz_bits ws hs PBL ILEN OCAP tot0 _ H1 Z1) as B8.
            apply (fp_pre6_unzb PBL (X1 s f) ltac:(lia) BB1).
            apply (fp_pre6_gz PBL (zb (X1 s f)) 0). rewrite <- zb_gz. exact (FPh _ D1).
          - exact (fp_pre6_gz PBL (X1 s f) 0 (FPh _ D1)). }
        pose proof H2 as (D2 & _).
        assert (H42 : hdr4 (ds_status (X2 s f)) = false) by (rewrite S2; exact H41).
        pose proof (hn_get (X2 s f) H42) as (_ & _ & _ & G2m & _).
        pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D2) as B2. rewrite G2m in B2.
        rewrite K1st in A2, O2. rewrite K1s in S2.
        split; [exact FP|]. split; [lia|].
        split; [rewrite S2; unfold BUSY_STATE, FINISH_STATE in SB; lia|]. split; [exact S2 | exact A2]. }
      split.
      { (* the header clauses: not at BUSY / FINISH *)
        split; intros _ X; exfalso; unfold BUSY_STATE, FINISH_STATE in SB; lia. }
      do 5 (split; [intros G; rewrite EX4; destruct (X3F G) as (D3 & P3 & Po3);
                    pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D3) as B3;
                    pose proof (dcore_status_range _ _ _ _ _ _ _ D3) as R3;
                    destruct (gz_get (X3 s f) 0) as (Xs & Xp & Xo & Xm & Xw & Xlk & Xlv & Xsg);
                    rewrite ?Xs, ?Xp, ?Xo, ?Xm, ?Xw, ?Xlk, ?Xlv, ?Xsg in B3, R3; lia|]).
      split; [intros X; rewrite K3ai; exact (proj2 (F666 X))|].
      split; [rewrite K3w; lia|]. split; [exact K3w|].
      split.
      { (* the block part *)
        intros HG4 Hb. pose proof (proj1 (proj1 HG4)) as HG3.
        destruct SB as [EB|EF].
        - pose proof (BSX EB HG3) as BSF. cbv zeta in BSF. unfold Defl6x_G.bsafe_f in BSF. cbv zeta in BSF.
          rewrite EPB in BSF. destruct BSF as (_ & _ & _ & _ & _ & _ & BBlk & _).
          (* (C) the conversion cure (                 ; the statement is untouched): the goal names the stages after
             the block test by Defl6g_M / Defl6h_M (X5g, BSg, X6dh, X6fh: Strategy expand), BBlk by Defl6x_G's twins
             on Y = X4g s f (X5f, BSf, X6df, X6ff: no Strategy). `exact (BBlk Hb)` alone made the kernel compare the
             f-form (inferred, left) with the unfolded g-form (the goal, right): on a tie it unfolds the RIGHT head,
             here fst / snd / blocks_cond over X4g s f, and evaluates the state. Each equation below is `eq_refl` of
             its LEFT side, so the twin stands on the right and is the one unfolded: one delta step, then equal
             arguments. The goal is then rewritten to BBlk's own words *)
          assert (E5 : X5g s f = Defl6x_G.X5f f (X4g s f)) by exact (eq_refl (X5g s f)).
          assert (EBS : BSg s f = Defl6x_G.BSf f (X4g s f)) by exact (eq_refl (BSg s f)).
          assert (E6d : X6dh s f = Defl6x_G.X6df f (X4g s f)) by exact (eq_refl (X6dh s f)).
          assert (E6f : X6fh s f = Defl6x_G.X6ff f (X4g s f)) by exact (eq_refl (X6fh s f)).
          rewrite E5, EBS, E6d, E6f. exact (BBlk Hb).
        - rewrite (NB EF HG3) in Hb. discriminate Hb. }
      split.
      { (* the trailer *)
        intros HG7. pose proof (proj1 (proj1 (proj1 HG7))) as HG3.
        destruct SB as [EB|EF].
        - pose proof (BSX EB HG3) as BSF. cbv zeta in BSF. unfold Defl6x_G.bsafe_f in BSF. cbv zeta in BSF.
          rewrite EPB in BSF. destruct BSF as (_ & _ & _ & _ & _ & _ & _ & BTl).
          (* (C) the same cure for the trailer's stages (X7g, X8h against Defl6x_G's X7f, X8f) and its guard *)
          assert (EX7 : X7g s f = Defl6x_G.X7f f (X4g s f)) by exact (eq_refl (X7g s f)).
          assert (EX8 : X8h s f = Defl6x_G.X8f f (X4g s f)) by exact (eq_refl (X8h s f)).
          assert (G7 : Defl6x_G.G7f f (X4g s f)) by exact (proj2 HG7).
          rewrite EX8, EX7. exact (BTl G7).
        - (* FINISH: no blocks, X7g = X3; F0b's trl_facts on the record-free copy *)
          pose proof (NB EF HG3) as Hbf.
          assert (E7 : X7g s f = X3 s f) by (unfold X7g; rewrite Hbf; exact EX4).
          destruct (X3F HG3) as (D3 & P3 & Po3).
          pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D3) as B3.
          destruct (gz_get (X3 s f) 0) as (Xs & Xp & Xo & Xm & Xw & Xlk & Xlv & Xsg).
          rewrite ?Xs, ?Xp, ?Xo, ?Xm, ?Xw, ?Xlk, ?Xlv, ?Xsg in B3.
          rewrite E7. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
          intros Ef Wp.
          assert (ZB0 : ZB ws hs PBL ILEN OCAP tot0 (set_gzhead (X3 s f) 0))
            by (split; [exact D3 | rewrite Xp, Xo; split; assumption]).
          destruct (ZdSafe0bU.trl_facts ws hs PBL ILEN OCAP tot0 HPBL HOCAP f F (set_gzhead (X3 s f) 0) ZB0
                      ltac:(rewrite Xs, K3s; exact EF) ltac:(rewrite Xw; exact Wp)) as (FP & W8 & P8).
          rewrite trl_stg_gz in FP, W8, P8. rewrite gzsw_flush_pending in W8, P8.
          destruct (gz_get (flush_pending (trl_stg (X3 s f))) 0) as (_ & Yp & _ & _ & Yw & _).
          rewrite Yw, Xw in W8. rewrite Yp in P8.
          split; [exact (fp_pre6_gz _ _ _ FP)|].
          split; [rewrite wrap_X8h, E7; reflexivity|].
          split; [unfold X8h; rewrite E7; exact P8|].
          split; [lia|]. intros _. split; lia. }
      lia.
  Qed.

  (** on U: the five strategies' SAFE (DeflInst6x), with F0b's csafe_of *)
  Corollary NH_coreU : forall s f, DIGc s -> 0 <= f <= 5 ->
    0 < cs_avail_out (ds_strm s) < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm s) < 2 ^ 31 -> cs_next_in (ds_strm s) = 0 ->
    (ds_status s <> FINISH_STATE -> ds_wrap s = 2) ->
    (ds_status s = FINISH_STATE -> f = Z_FINISH /\ cs_avail_in (ds_strm s) = 0) ->
    Defl6h_M.rank_err s f = false ->
    (ds_status s = BUSY_STATE -> G3 s f -> Defl6x_G.bsafe_f CS6x s f (X3 s f)) ->
    ~ Defl6x_T0.hcase s -> Defl6u_E8M.dsafe6uh CS6x s f.
  Proof.
    intros s f Hs F AO AI NI W F666 RK BS NHC.
    exact (NH_core CS6x s f Hs F AO AI NI W F666 RK (ZdSafe0bU.csafe_of ws hs PBL ILEN OCAP tot0 HPBL HOCAP f F) BS NHC).
  Qed.
End NH.
