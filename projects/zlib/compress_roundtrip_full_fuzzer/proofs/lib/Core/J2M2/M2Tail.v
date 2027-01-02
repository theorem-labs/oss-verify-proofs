(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * J2M2.M2Tail — RT's tail at a flush marker (J2-M2, RT side;             ,           )

    SwTail's [ds_tail_finish] is the tail at Z_FINISH.  At any other flush (the markers Z_PARTIAL_FLUSH,
    Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_BLOCK) the tail tallies the pending literal, parks [insert] for the next call, and
    flushes a NON-final block only when tokens are queued:
      [ds_tail flush true true s = marker_expr (sw_tail_s2 s)]   ([ds_tail_marker_eq]).

    PROVED ([ds_tail_marker]): from the walk invariant [DsInv] at the loop's break (no lookahead), the tail gives
    - no event (nothing queued: the block is empty) or ONE event with [fe_last = 0], whose          is
      [sw_tail_s2 s] — the same state SwTail's Z_FINISH event          ;
    - the output ledger ([EvChain]) and the input ledger ([EvTile], up to [slid + strstart]);
    - the between-call walk invariant [DsInvP] (M2Pend: [DsInv] up to the parked inserts), with no token, the block
      starting at [strstart], and no pending literal;
    - [NeedMore] only with [avail_out = 0], else [BlockDone].

    The proof is cut in two: [tail_s2_bundle] (the state the tail hands to [flush_block], for either value of
    [matchavail]) and [marker_from_s2] (the flush, for any state with that bundle).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.Trees Core.Spec.PngModel.CresChain Core.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwLit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwFill Core.SwTally
  Core.SwChain Core.SwLm Core.SwInv Core.SwEv Core.SwArmPre Core.SwArm2 Core.SwStep Core.SwTail Core.SwPend
  Core.ZRTreeState Core.DfArm.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.J2M2.M2Reset Core.J2M2.M2Pend.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Local Ltac lsimp :=
  cbn [ls_window ls_prev ls_head ls_insh ls_blockstart ls_matchlen
       ls_prevmatch ls_matchavail ls_strstart ls_matchstart ls_lookahead
       ls_prevlen ls_insert ls_highwater ls_windowsize
       setL_window setL_prev setL_head setL_insh setL_blockstart
       setL_matchlen setL_prevmatch setL_matchavail setL_strstart
       setL_matchstart setL_lookahead setL_prevlen setL_insert
       setL_highwater setL_windowsize
       d_cfg d_status d_lastflush d_wrap d_ts d_ls d_strm
       setD_cfg setD_status setD_lastflush setD_wrap setD_ts setD_ls
       setD_strm
       fst snd].

(** ** 1. Frames *)

Lemma chaincl_frame : forall g Ins l l',
  ls_window l' = ls_window l -> ls_prev l' = ls_prev l -> ls_head l' = ls_head l ->
  ls_strstart l' = ls_strstart l -> ls_lookahead l' = ls_lookahead l -> ls_insh l' = ls_insh l ->
  ls_insert l' = ls_insert l -> ChainCl g Ins l -> ChainCl g Ins l'.
Proof.
  intros g Ins l l' Ew Ep Eh Es El Ei En [Ci Chi C0 Cs].
  constructor.
  - rewrite Ew, Ep, Eh, Es, El. exact Ci.
  - rewrite Es. exact Chi.
  - rewrite En. exact C0.
  - unfold SyncOK in *. rewrite En, El, Ei, Ew, Es. exact Cs.
Qed.

Lemma wininv_frame : forall g slid l l' st,
  ls_window l' = ls_window l -> ls_strstart l' = ls_strstart l -> ls_lookahead l' = ls_lookahead l ->
  ls_windowsize l' = ls_windowsize l -> WinInv g slid l st -> WinInv g slid l' st.
Proof.
  intros g slid l l' st Ew Es El Ez [W1 W2 W3 W4 W5 W6 W7 W8 W9 W10].
  constructor; rewrite ?Ew, ?Es, ?El, ?Ez; assumption.
Qed.

Lemma fbo_status : forall last s, d_status (flush_block_only last s) = d_status s.
Proof.
  intros last s. unfold flush_block_only. cbv zeta.
  match goal with |- d_status (flush_pending ?X) = _ => destruct (flush_pending_frame X) as (_ & _ & _ & E & _) end.
  rewrite E. reflexivity.
Qed.

(** ** 2. The marker tail is a flush of SwTail's state *)

Definition marker_expr (s2 : DSt) : BlockState * DSt :=
  if negb (Z.eqb (ts_symnext (d_ts s2)) 0) then
    match flush_block 0 s2 with
    | (Some bs, s3) => (bs, s3)
    | (None, s3) => (BlockDone, s3)
    end
  else (BlockDone, s2).

Lemma ds_tail_marker_eq : forall flush s, flush <> Z_FINISH ->
  ds_tail flush true true s = marker_expr (sw_tail_s2 s).
Proof.
  intros flush s Hf. unfold ds_tail, marker_expr, sw_tail_s2. cbv zeta.
  replace (Z.eqb flush Z_FINISH) with false by (symmetry; apply Z.eqb_neq; exact Hf).
  reflexivity.
Qed.

(** ** 3. The state the tail flushes *)

Definition s2_bundle (g : DeflGeom) (wrap slid : Z) (Ins : Z -> Prop) (s s2 : DSt) (toks2 : list Tok) : Prop :=
  d_cfg s2 = g /\ d_wrap s2 = wrap /\ d_strm s2 = d_strm s /\ ts_bw (d_ts s2) = ts_bw (d_ts s)
  /\ d_status s2 = d_status s
  /\ WinInv g slid (d_ls s2) (d_strm s2)
  /\ CkInv wrap (d_strm s2)
  /\ ChainCl g Ins (setL_insert 0 (d_ls s2))
  /\ pend_ok Ins s2
  /\ BufToks (ts_symbuf (d_ts s2)) 0 (ts_symnext (d_ts s2)) toks2
  /\ FreqInv toks2 (d_ts s2) /\ cEnc toks2
  /\ ts_symnext (d_ts s2) <= dg_sym_end g
  /\ 0 <= slid + ls_blockstart (d_ls s2)
  /\ ls_blockstart (d_ls s2) <= ls_strstart (d_ls s2)
  /\ resolve (firstn (Z.to_nat (slid + ls_blockstart (d_ls s2))) (zs_done (d_strm s2))) toks2
     = Some (firstn (Z.to_nat (slid + ls_strstart (d_ls s2))) (zs_done (d_strm s2)))
  /\ ls_matchavail (d_ls s2) = 0
  /\ ls_lookahead (d_ls s2) = 0
  /\ ls_matchlen (d_ls s2) < MIN_MATCH
  /\ 0 <= ls_prevlen (d_ls s2) <= MAX_MATCH
  /\ 0 <= ls_matchlen (d_ls s2) <= MAX_MATCH
  /\ ls_blockstart (d_ls s2) = ls_blockstart (d_ls s)
  /\ ls_strstart (d_ls s2) = ls_strstart (d_ls s)
  (* the tree-state bundle the fold decodes events by (       's M1After.ev_dec_of reads it) *)
  /\ (DfSnap (d_ts s) -> DfSnap (d_ts s2))  /\ ls_prevlen (d_ls s2) = ls_prevlen (d_ls s) /\ ls_matchlen (d_ls s2) = ls_matchlen (d_ls s).

(** At the break, a deferred match candidate cannot be long: [MatchCand] bounds it by [lookahead + 1]. *)
Lemma matchlen_break : forall g wrap slid Ins toks s,
  DsInv g wrap slid Ins toks s -> ls_lookahead (d_ls s) = 0 -> ls_matchlen (d_ls s) < MIN_MATCH.
Proof.
  intros g wrap slid Ins toks s HI Hla.
  destruct (Z_lt_le_dec (ls_matchlen (d_ls s)) MIN_MATCH) as [Hl|Hge]; [exact Hl|].
  destruct (di_cand _ _ _ _ _ _ HI Hge) as (_ & _ & _ & _ & Hle & _).
  rewrite Hla in Hle. unfold MIN_MATCH in Hge. lia.
Qed.

(** D1b: the bundle's tokens keep D2's window clause (the tail appends at most one literal). *)
Lemma tail_s2_bundle_w : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits -> DsInv g wrap slid Ins toks s -> ls_lookahead (d_ls s) = 0 ->
  exists toks2, s2_bundle g wrap slid Ins s (sw_tail_s2 s) toks2
    /\ (Forall (WinOkTok (dg_max_dist g)) toks -> Forall (WinOkTok (dg_max_dist g)) toks2).
Proof.
  intros g wbits hbits wrap slid Ins toks s Hg HI Hla0.
  pose proof (di_win _ _ _ _ _ _ HI) as HW.
  pose proof (wi_ss _ _ _ _ HW) as Hss.
  pose proof (wi_slid _ _ _ _ HW) as Hslid.
  pose proof (wi_done _ _ _ _ HW) as Hdone.
  pose proof (di_cfg _ _ _ _ _ _ HI) as Ecfg.
  pose proof (di_wrap _ _ _ _ _ _ HI) as Ewrap.
  pose proof (di_chain _ _ _ _ _ _ HI) as Hch.
  pose proof (cc_ins0 _ _ _ Hch) as Hins0.
  destruct (cc_inv _ _ _ Hch) as [_ _ Hfill _ _ _ _].
  pose proof (buftoks_extent _ _ _ _ (di_buf _ _ _ _ _ _ HI)) as Hext.
  pose proof (di_sn _ _ _ _ _ _ HI) as Hsn.
  pose proof (g2_se_hi _ _ _ Hg) as Hsehi.
  pose proof (g2_se_lo _ _ _ Hg) as Hselo.
  pose proof (g2_se_mod _ _ _ Hg) as Hsemod.
  pose proof (Z_div_mod_eq_full (dg_sym_end g) 3) as Hse3.
  pose proof (matchlen_break _ _ _ _ _ _ HI Hla0) as Hml3.
  pose proof (di_pl _ _ _ _ _ _ HI) as Hpl.
  pose proof (di_ml _ _ _ _ _ _ HI) as Hml.
  pose proof (di_bb0 _ _ _ _ _ _ HI) as Hbb0.
  pose proof (di_bble _ _ _ _ _ _ HI) as Hbble.
  (* the parked-insert side condition, for any insert value at most min(strstart, 2) *)
  assert (Hpend : 0 <= (if Z.ltb (ls_strstart (d_ls s)) (MIN_MATCH - 1)
                        then ls_strstart (d_ls s) else MIN_MATCH - 1) <= ls_strstart (d_ls s)
            /\ (forall p, Ins p -> p < ls_strstart (d_ls s)
                                     - (if Z.ltb (ls_strstart (d_ls s)) (MIN_MATCH - 1)
                                        then ls_strstart (d_ls s) else MIN_MATCH - 1))).
  { unfold MIN_MATCH.
    destruct (Z.ltb_spec (ls_strstart (d_ls s)) (3 - 1)); split; try lia;
      intros p Hp; specialize (Hfill p Hp); rewrite Hla0 in Hfill; lia. }
  unfold sw_tail_s2. cbv zeta. rewrite Ecfg.
  destruct (Z.eqb (ls_matchavail (d_ls s)) 0) eqn:Ema0; cbn [andb negb]; cbv iota.
  - (* ---- no pending literal ---- *)
    apply Z.eqb_eq in Ema0.
    exists toks.
    split; [|intros Hw; exact Hw].
    unfold s2_bundle. lsimp.
    refine (conj Ecfg (conj Ewrap (conj eq_refl (conj eq_refl (conj eq_refl _))))).
    split.
    { apply (wininv_frame g slid (d_ls s)); lsimp; try reflexivity. exact HW. }
    split; [exact (di_ck _ _ _ _ _ _ HI)|].
    split.
    { apply (chaincl_frame g Ins (d_ls s)); lsimp; try reflexivity; [symmetry; exact Hins0 | exact Hch]. }
    split.
    { unfold pend_ok. lsimp. exact Hpend. }
    split; [exact (di_buf _ _ _ _ _ _ HI)|].
    split; [exact (di_freq _ _ _ _ _ _ HI)|].
    split; [exact (di_enc _ _ _ _ _ _ HI)|].
    split; [lia|].
    split; [exact Hbb0|].
    split; [rewrite Ema0 in Hbble; lia|].
    split.
    { pose proof (di_res _ _ _ _ _ _ HI) as Hres. rewrite Ema0, Z.sub_0_r in Hres. exact Hres. }
    split; [exact Ema0|].
    split; [exact Hla0|].
    split; [exact Hml3|].
    split; [exact Hpl|].
    split; [exact Hml|].
    split; [reflexivity|]. split; [reflexivity|].
    split; [intros H; exact H|]. split; reflexivity.
  - (* ---- a pending literal to tally ---- *)
    assert (Hma1 : ls_matchavail (d_ls s) = 1).
    { apply Z.eqb_neq in Ema0. destruct (di_ma _ _ _ _ _ _ HI); congruence. }
    pose proof (di_ma1 _ _ _ _ _ _ HI Hma1) as Hss1.
    assert (Hc : 0 <= ls_window (d_ls s) (ls_strstart (d_ls s) - 1) < 256).
    { apply (wininv_bytes g slid (d_ls s) (d_strm s) HW). lia. }
    assert (Hcval : ls_window (d_ls s) (ls_strstart (d_ls s) - 1)
                    = nth (Z.to_nat (slid + (ls_strstart (d_ls s) - 1))) (zs_done (d_strm s)) 0).
    { apply (wi_win _ _ _ _ HW). lia. }
    set (c := ls_window (d_ls s) (ls_strstart (d_ls s) - 1)) in *.
    destruct (tr_tally_lit_step c (dg_sym_end g) (d_ts s) toks
                ltac:(lia) ltac:(lia)
                (di_buf _ _ _ _ _ _ HI) (di_freq _ _ _ _ _ _ HI))
      as (Hbuf' & Hsn' & Hfreq' & Hflag & Hframe).
    destruct Hframe as (FtrBL & Fmax & Fblc & Fheap & Fhl & Fhm & Fdep & Fopt & Fstat & Fmat & Fbw).
    set (tt := tr_tally_lit c (dg_sym_end g) (d_ts s)) in *.
    assert (Etok : toks ++ [TLit (u8 c)] = toks ++ [TLit c]) by (rewrite u8_id by exact Hc; reflexivity).
    assert (Henc' : cEnc (toks ++ [TLit c])).
    { apply Forall_app. split; [exact (di_enc _ _ _ _ _ _ HI)|].
      constructor; [cbn; exact Hc | constructor]. }
    assert (Hres' : resolve (firstn (Z.to_nat (slid + ls_blockstart (d_ls s))) (zs_done (d_strm s)))
                      (toks ++ [TLit c])
                    = Some (firstn (Z.to_nat (slid + ls_strstart (d_ls s))) (zs_done (d_strm s)))).
    { rewrite resolve_app.
      pose proof (di_res _ _ _ _ _ _ HI) as Hres.
      rewrite Hma1 in Hres. rewrite Hres.
      cbn [resolve resolve_tok].
      rewrite u8_id by exact Hc.
      f_equal.
      assert (Hn : (Z.to_nat (slid + ls_strstart (d_ls s) - 1) < length (zs_done (d_strm s)))%nat)
        by (unfold zlen in Hdone; lia).
      replace (Z.to_nat (slid + ls_strstart (d_ls s))) with (S (Z.to_nat (slid + ls_strstart (d_ls s) - 1)))
        by lia.
      rewrite (firstn_snoc_nth _ _ Hn).
      f_equal. f_equal.
      rewrite Hcval.
      f_equal. f_equal. lia. }
    exists (toks ++ [TLit c]).
    split; [|intros Hw; apply Forall_app; split; [exact Hw | constructor; [exact I | constructor]]].
    unfold s2_bundle. lsimp.
    split; [exact Ecfg|]. split; [exact Ewrap|]. split; [reflexivity|].
    split; [first [exact Fbw | exact (eq_sym Fbw)]|]. split; [reflexivity|].
    split.
    { apply (wininv_frame g slid (d_ls s)); lsimp; try reflexivity. exact HW. }
    split; [exact (di_ck _ _ _ _ _ _ HI)|].
    split.
    { apply (chaincl_frame g Ins (d_ls s)); lsimp; try reflexivity; [symmetry; exact Hins0 | exact Hch]. }
    split.
    { unfold pend_ok. lsimp. exact Hpend. }
    split; [rewrite <- Etok; exact Hbuf'|].
    split; [rewrite <- Etok; exact Hfreq'|].
    split; [exact Henc'|].
    split; [rewrite Hsn'; lia|].
    split; [exact Hbb0|].
    split; [lia|].
    split; [exact Hres'|].
    split; [reflexivity|].
    split; [exact Hla0|].
    split; [exact Hml3|].
    split; [exact Hpl|].
    split; [exact Hml|].
    split; [reflexivity|]. split; [reflexivity|].
    split; [|split; reflexivity]. intros (HT & Ho & Hs).
    exact (conj (treeinv_tally_lit _ _ _ HT) (statzero_tally_lit _ _ _ (conj Ho Hs))).
Qed.

Lemma tail_s2_bundle : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits -> DsInv g wrap slid Ins toks s -> ls_lookahead (d_ls s) = 0 ->
  exists toks2, s2_bundle g wrap slid Ins s (sw_tail_s2 s) toks2.
Proof.
  intros g wbits hbits wrap slid Ins toks s Hg HI Hla.
  destruct (tail_s2_bundle_w g wbits hbits wrap slid Ins toks s Hg HI Hla) as (toks2 & HB & _).
  exists toks2. exact HB.
Qed.

(** ** 4. The flush, from the bundle *)

Lemma firstn_eq_len : forall (l : list Z) a b,
  firstn a l = firstn b l -> (a <= length l)%nat -> (b <= length l)%nat -> a = b.
Proof.
  intros l a b E Ha Hb.
  apply (f_equal (@length Z)) in E. rewrite !firstn_length in E. lia.
Qed.

(** D1b: the one event's tokens are the bundle's, so D2's window clause passes through. *)
Lemma marker_from_s2_w : forall g wbits hbits wrap slid Ins s s2 toks2,
  GeomOk2 g wbits hbits -> s2_bundle g wrap slid Ins s s2 toks2 -> 0 <= zs_availout (d_strm s2) ->
  exists evs bs s',
    marker_expr s2 = (bs, s')
    /\ (bs = BlockDone \/ (bs = NeedMore /\ zs_availout (d_strm s') = 0))
    /\ Forall (fun ev => EvOk g wrap (zs_done (d_strm s')) ev /\ fe_last ev = 0 /\ fe_s ev = s2) evs
    /\ EvChain evs (ts_bw (d_ts s2)) (zs_out (d_strm s2)) (zs_availout (d_strm s2))
                   (ts_bw (d_ts s')) (zs_out (d_strm s')) (zs_availout (d_strm s'))
    /\ EvTile evs (slid + ls_blockstart (d_ls s2)) (slid + ls_strstart (d_ls s2))
    /\ DsInvP g wrap slid Ins [] s'
    /\ ls_blockstart (d_ls s') = ls_strstart (d_ls s2)
    /\ ls_strstart (d_ls s') = ls_strstart (d_ls s2)
    /\ ls_lookahead (d_ls s') = 0 /\ ls_matchavail (d_ls s') = 0
    /\ zs_done (d_strm s') = zs_done (d_strm s2)
    /\ zs_in (d_strm s') = zs_in (d_strm s2)
    /\ zs_totalin (d_strm s') = zs_totalin (d_strm s2)
    /\ 0 <= zs_availout (d_strm s')
    /\ d_status s' = d_status s2
    /\ (0 < dg_level g -> DfSnap (d_ts s2) ->
        DfSnap (d_ts s') /\ Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs)
    /\ ls_prevlen (d_ls s') = ls_prevlen (d_ls s2) /\ ls_matchlen (d_ls s') = ls_matchlen (d_ls s2)
    /\ (Forall (WinOkTok (dg_max_dist g)) toks2 ->
        Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs).
Proof.
  intros g wbits hbits wrap slid Ins s s2 toks2 Hg HB Havo.
  unfold s2_bundle in HB.
  destruct HB as (Ecfg & Ewrap & Estrm & Ebw & Estat & HW & HK & Hch & Hpend & Hbuf & Hfreq & Henc & Hsn
                  & Hbb0 & Hbble & Hres & Hma & Hla & Hml3 & Hpl & Hml & Ebs & Ess & _).
  pose proof (g2_se_lo _ _ _ Hg) as Hselo.
  pose proof (wi_ss _ _ _ _ HW) as Hss.
  pose proof (wi_slid _ _ _ _ HW) as Hslid.
  pose proof (wi_done _ _ _ _ HW) as Hdone.
  unfold marker_expr.
  destruct (Z.eqb (ts_symnext (d_ts s2)) 0) eqn:Esn0; cbn [negb]; cbv iota.
  - (* ---- nothing queued: no block ---- *)
    apply Z.eqb_eq in Esn0.
    pose proof (buftoks_extent _ _ _ _ Hbuf) as Hext. rewrite Esn0 in Hext.
    destruct toks2 as [|t0 tr]; [|cbn [length] in Hext; lia].
    cbn [resolve] in Hres. injection Hres as Hres.
    assert (Hbs : ls_blockstart (d_ls s2) = ls_strstart (d_ls s2)).
    { unfold zlen in Hdone. rewrite Hla in Hdone.
      pose proof (firstn_eq_len _ _ _ Hres) as E.
      specialize (E ltac:(lia) ltac:(lia)). lia. }
    exists [], BlockDone, s2.
    split; [reflexivity|].
    split; [left; reflexivity|].
    split; [constructor|].
    split; [cbn [EvChain]; repeat split; reflexivity|].
    split; [cbn [EvTile]; rewrite Hbs; reflexivity|].
    split.
    { split; [|exact Hpend].
      constructor; unfold ins_view; lsimp.
      - exact Ecfg.
      - exact Ewrap.
      - apply (wininv_frame g slid (d_ls s2)); lsimp; try reflexivity. exact HW.
      - exact HK.
      - exact Hch.
      - exact Hbuf.
      - exact Hfreq.
      - exact Henc.
      - rewrite Hma, Z.sub_0_r, Hbs. reflexivity.
      - exact Hbb0.
      - lia.
      - left. exact Hma.
      - intros E. rewrite Hma in E. discriminate E.
      - unfold MatchCand. lsimp. intros Hm. exfalso. lia.
      - exact Hpl.
      - exact Hml.
      - lia. }
    split; [exact Hbs|].
    split; [reflexivity|].
    split; [exact Hla|]. split; [exact Hma|].
    split; [reflexivity|].
    split; [reflexivity|].
    split; [reflexivity|].
    split; [exact Havo|].
    split; [reflexivity|].
    split; [intros _ H; split; [exact H | constructor]|]. split; [reflexivity|]. split; [reflexivity|].
    intros _. constructor.
  - (* ---- tokens queued: one non-final block ---- *)
    destruct (flush_block_only_step g wbits hbits wrap slid toks2 s2 0 Hg Ecfg Ewrap HW HK Hbuf Hfreq Henc Hsn
                ltac:(lia) Hbb0 Hbble Hres)
      as (HEv & Fcfg & Fwrap & FW & FK & FBuf & FFreq & FSn & Fbs & Fss
          & Fla & Fma & Fml & Fpl & Fpm & Fms & Fwin & Fprev & Fhead
          & Finsh & Fins & Fws & Fdn & Fin & Fti & Favo).
    cbv zeta in HEv.
    set (s3 := flush_block_only 0 s2) in *.
    set (ev := {| fe_s := s2; fe_last := 0; fe_start := slid + ls_blockstart (d_ls s2);
                  fe_end := slid + ls_strstart (d_ls s2); fe_toks := toks2 |}) in *.
    assert (Havo3 : 0 <= zs_availout (d_strm s3)) by (apply flush_block_only_avo_nonneg; exact Havo).
    assert (Hinv3 : DsInvP g wrap slid Ins [] s3).
    { split.
      - constructor; unfold ins_view; lsimp.
        + exact Fcfg.
        + exact Fwrap.
        + apply (wininv_frame g slid (d_ls s3)); lsimp; try reflexivity. exact FW.
        + exact FK.
        + apply (chaincl_frame g Ins (setL_insert 0 (d_ls s2))); lsimp;
            [exact Fwin | exact Fprev | exact Fhead | exact Fss | exact Fla | exact Finsh | reflexivity | exact Hch].
        + exact FBuf.
        + exact FFreq.
        + constructor.
        + rewrite Fbs, Fss, Fma, Hma, Z.sub_0_r. reflexivity.
        + rewrite Fbs. lia.
        + rewrite Fbs, Fss, Fma, Hma. lia.
        + left. rewrite Fma. exact Hma.
        + intros E. rewrite Fma, Hma in E. discriminate E.
        + unfold MatchCand. lsimp. intros Hm. exfalso. rewrite Fml in Hm. lia.
        + rewrite Fpl. exact Hpl.
        + rewrite Fml. exact Hml.
        + rewrite FSn. lia.
      - unfold pend_ok in *. rewrite Fins, Fss. exact Hpend. }
    assert (Htail : forall bs, (bs = BlockDone \/ (bs = NeedMore /\ zs_availout (d_strm s3) = 0)) ->
              exists evs bs' s',
                (bs, s3) = (bs', s')
                /\ (bs' = BlockDone \/ (bs' = NeedMore /\ zs_availout (d_strm s') = 0))
                /\ Forall (fun ev => EvOk g wrap (zs_done (d_strm s')) ev /\ fe_last ev = 0 /\ fe_s ev = s2) evs
                /\ EvChain evs (ts_bw (d_ts s2)) (zs_out (d_strm s2)) (zs_availout (d_strm s2))
                               (ts_bw (d_ts s')) (zs_out (d_strm s')) (zs_availout (d_strm s'))
                /\ EvTile evs (slid + ls_blockstart (d_ls s2)) (slid + ls_strstart (d_ls s2))
                /\ DsInvP g wrap slid Ins [] s'
                /\ ls_blockstart (d_ls s') = ls_strstart (d_ls s2)
                /\ ls_strstart (d_ls s') = ls_strstart (d_ls s2)
                /\ ls_lookahead (d_ls s') = 0 /\ ls_matchavail (d_ls s') = 0
                /\ zs_done (d_strm s') = zs_done (d_strm s2)
                /\ zs_in (d_strm s') = zs_in (d_strm s2)
                /\ zs_totalin (d_strm s') = zs_totalin (d_strm s2)
                /\ 0 <= zs_availout (d_strm s')
                /\ d_status s' = d_status s2
                /\ (0 < dg_level g -> DfSnap (d_ts s2) ->
                    DfSnap (d_ts s') /\ Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs)
                /\ ls_prevlen (d_ls s') = ls_prevlen (d_ls s2) /\ ls_matchlen (d_ls s') = ls_matchlen (d_ls s2)
                /\ (Forall (WinOkTok (dg_max_dist g)) toks2 ->
                    Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs)).
    { intros bs Hbs. exists [ev], bs, s3.
      split; [reflexivity|].
      split; [exact Hbs|].
      split; [constructor; [split; [exact HEv | split; reflexivity] | constructor]|].
      split; [cbn [EvChain]; repeat split; reflexivity|].
      split; [cbn [EvTile]; split; reflexivity|].
      split; [exact Hinv3|].
      split; [exact Fbs|].
      split; [exact Fss|].
      split; [rewrite Fla; exact Hla|]. split; [rewrite Fma; exact Hma|].
      split; [exact Fdn|].
      split; [exact Fin|].
      split; [exact Fti|].
      split; [exact Havo3|].
      split; [apply fbo_status|].
      split; [|split; [exact Fpl | split; [exact Fml | intros Hw; constructor; [exact Hw | constructor]]]].
      intros Hlv (HT & Ho & Hs). split.
      - exact (conj (treeinv_flush 0 s2 ltac:(rewrite Ecfg; exact Hlv) HT) (statzero_flush 0 s2)).
      - constructor; [exact (conj HT (conj Ho Hs)) | constructor]. }
    assert (Efb : flush_block 0 s2
                  = (if Z.eqb (zs_availout (d_strm s3)) 0 then (Some NeedMore, s3) else (None, s3)))
      by reflexivity.
    rewrite Efb.
    destruct (Z.eqb (zs_availout (d_strm s3)) 0) eqn:Eavo0; cbv iota.
    + apply Z.eqb_eq in Eavo0. apply Htail. right. split; [reflexivity | exact Eavo0].
    + apply Htail. left. reflexivity.
Qed.

Lemma marker_from_s2 : forall g wbits hbits wrap slid Ins s s2 toks2,
  GeomOk2 g wbits hbits -> s2_bundle g wrap slid Ins s s2 toks2 -> 0 <= zs_availout (d_strm s2) ->
  exists evs bs s',
    marker_expr s2 = (bs, s')
    /\ (bs = BlockDone \/ (bs = NeedMore /\ zs_availout (d_strm s') = 0))
    /\ Forall (fun ev => EvOk g wrap (zs_done (d_strm s')) ev /\ fe_last ev = 0 /\ fe_s ev = s2) evs
    /\ EvChain evs (ts_bw (d_ts s2)) (zs_out (d_strm s2)) (zs_availout (d_strm s2))
                   (ts_bw (d_ts s')) (zs_out (d_strm s')) (zs_availout (d_strm s'))
    /\ EvTile evs (slid + ls_blockstart (d_ls s2)) (slid + ls_strstart (d_ls s2))
    /\ DsInvP g wrap slid Ins [] s'
    /\ ls_blockstart (d_ls s') = ls_strstart (d_ls s2)
    /\ ls_strstart (d_ls s') = ls_strstart (d_ls s2)
    /\ ls_lookahead (d_ls s') = 0 /\ ls_matchavail (d_ls s') = 0
    /\ zs_done (d_strm s') = zs_done (d_strm s2)
    /\ zs_in (d_strm s') = zs_in (d_strm s2)
    /\ zs_totalin (d_strm s') = zs_totalin (d_strm s2)
    /\ 0 <= zs_availout (d_strm s')
    /\ d_status s' = d_status s2
    /\ (0 < dg_level g -> DfSnap (d_ts s2) ->
        DfSnap (d_ts s') /\ Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs)
    /\ ls_prevlen (d_ls s') = ls_prevlen (d_ls s2) /\ ls_matchlen (d_ls s') = ls_matchlen (d_ls s2).
Proof.
  intros g wbits hbits wrap slid Ins s s2 toks2 Hg HB Havo.
  destruct (marker_from_s2_w g wbits hbits wrap slid Ins s s2 toks2 Hg HB Havo)
    as (evs & bs & s' & E & Hbs & Hevs & Hch & Htile & Hinv & Hbs' & Hss' & Hla' & Hma' & Hdn & Hin & Hti & Havo'
        & Hst & Hsnap & Epl & Eml & _).
  exists evs, bs, s'.
  exact (conj E (conj Hbs (conj Hevs (conj Hch (conj Htile (conj Hinv (conj Hbs' (conj Hss' (conj Hla'
          (conj Hma' (conj Hdn (conj Hin (conj Hti (conj Havo' (conj Hst (conj Hsnap (conj Epl Eml))))))))))))))))).
Qed.

(** ** 5. The marker tail *)

(** D1b: [ds_tail_marker] plus D2's window clause on the events, from the walk's tokens. *)
Theorem ds_tail_marker_w : forall g wbits hbits wrap slid Ins toks s flush,
  GeomOk2 g wbits hbits ->
  DsInv g wrap slid Ins toks s ->
  ls_lookahead (d_ls s) = 0 ->
  0 <= zs_availout (d_strm s) ->
  flush <> Z_FINISH ->
  exists evs bs s',
    ds_tail flush true true s = (bs, s')
    /\ (bs = BlockDone \/ (bs = NeedMore /\ zs_availout (d_strm s') = 0))
    /\ Forall (fun ev => EvOk g wrap (zs_done (d_strm s')) ev /\ fe_last ev = 0 /\ fe_s ev = sw_tail_s2 s) evs
    /\ EvChain evs (ts_bw (d_ts s)) (zs_out (d_strm s)) (zs_availout (d_strm s))
                   (ts_bw (d_ts s')) (zs_out (d_strm s')) (zs_availout (d_strm s'))
    /\ EvTile evs (slid + ls_blockstart (d_ls s)) (slid + ls_strstart (d_ls s))
    /\ DsInvP g wrap slid Ins [] s'
    /\ ls_blockstart (d_ls s') = ls_strstart (d_ls s)
    /\ ls_strstart (d_ls s') = ls_strstart (d_ls s)
    /\ ls_lookahead (d_ls s') = 0 /\ ls_matchavail (d_ls s') = 0
    /\ zs_done (d_strm s') = zs_done (d_strm s)
    /\ zs_in (d_strm s') = zs_in (d_strm s)
    /\ zs_totalin (d_strm s') = zs_totalin (d_strm s)
    /\ 0 <= zs_availout (d_strm s')
    /\ d_status s' = d_status s
    /\ (0 < dg_level g -> DfSnap (d_ts s) ->
        DfSnap (d_ts s') /\ Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs)
    /\ ls_prevlen (d_ls s') = ls_prevlen (d_ls s) /\ ls_matchlen (d_ls s') = ls_matchlen (d_ls s)
    /\ (Forall (WinOkTok (dg_max_dist g)) toks ->
        Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs).
Proof.
  intros g wbits hbits wrap slid Ins toks s flush Hg HI Hla Havo Hf.
  rewrite (ds_tail_marker_eq flush s Hf).
  destruct (tail_s2_bundle_w g wbits hbits wrap slid Ins toks s Hg HI Hla) as (toks2 & HB & HWt).
  pose proof HB as HB'. unfold s2_bundle in HB'.
  destruct HB' as (_ & _ & Estrm & Ebw & Estat & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                   & Ebs & Ess & Hsnap2 & Epl2 & Eml2).
  destruct (marker_from_s2_w g wbits hbits wrap slid Ins s (sw_tail_s2 s) toks2 Hg HB
              ltac:(rewrite Estrm; exact Havo))
    as (evs & bs & s' & E & Hbs & Hevs & Hch & Htile & Hinv & Hbs' & Hss' & Hla' & Hma' & Hdn & Hin & Hti & Havo'
        & Hst & Hsnap & Epl & Eml & HWe).
  exists evs, bs, s'.
  rewrite Ebw, Estrm, Ebs, Ess, Estat in *.
  refine (conj E (conj Hbs (conj Hevs (conj Hch (conj Htile (conj Hinv (conj Hbs' (conj Hss' (conj Hla'
          (conj Hma' (conj Hdn (conj Hin (conj Hti (conj Havo' (conj Hst _))))))))))))))).
  split; [intros Hlv H0; exact (Hsnap Hlv (Hsnap2 H0))|].
  split; [exact (eq_trans Epl Epl2)|]. split; [exact (eq_trans Eml Eml2)|].
  intros Hw. exact (HWe (HWt Hw)).
Qed.

Theorem ds_tail_marker : forall g wbits hbits wrap slid Ins toks s flush,
  GeomOk2 g wbits hbits ->
  DsInv g wrap slid Ins toks s ->
  ls_lookahead (d_ls s) = 0 ->
  0 <= zs_availout (d_strm s) ->
  flush <> Z_FINISH ->
  exists evs bs s',
    ds_tail flush true true s = (bs, s')
    /\ (bs = BlockDone \/ (bs = NeedMore /\ zs_availout (d_strm s') = 0))
    /\ Forall (fun ev => EvOk g wrap (zs_done (d_strm s')) ev /\ fe_last ev = 0 /\ fe_s ev = sw_tail_s2 s) evs
    /\ EvChain evs (ts_bw (d_ts s)) (zs_out (d_strm s)) (zs_availout (d_strm s))
                   (ts_bw (d_ts s')) (zs_out (d_strm s')) (zs_availout (d_strm s'))
    /\ EvTile evs (slid + ls_blockstart (d_ls s)) (slid + ls_strstart (d_ls s))
    /\ DsInvP g wrap slid Ins [] s'
    /\ ls_blockstart (d_ls s') = ls_strstart (d_ls s)
    /\ ls_strstart (d_ls s') = ls_strstart (d_ls s)
    /\ ls_lookahead (d_ls s') = 0 /\ ls_matchavail (d_ls s') = 0
    /\ zs_done (d_strm s') = zs_done (d_strm s)
    /\ zs_in (d_strm s') = zs_in (d_strm s)
    /\ zs_totalin (d_strm s') = zs_totalin (d_strm s)
    /\ 0 <= zs_availout (d_strm s')
    /\ d_status s' = d_status s
    /\ (0 < dg_level g -> DfSnap (d_ts s) ->
        DfSnap (d_ts s') /\ Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs)
    /\ ls_prevlen (d_ls s') = ls_prevlen (d_ls s) /\ ls_matchlen (d_ls s') = ls_matchlen (d_ls s).
Proof.
  intros g wbits hbits wrap slid Ins toks s flush Hg HI Hla Havo Hf.
  rewrite (ds_tail_marker_eq flush s Hf).
  destruct (tail_s2_bundle g wbits hbits wrap slid Ins toks s Hg HI Hla) as [toks2 HB].
  pose proof HB as HB'. unfold s2_bundle in HB'.
  destruct HB' as (_ & _ & Estrm & Ebw & Estat & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                   & Ebs & Ess & Hsnap2 & Epl2 & Eml2).
  destruct (marker_from_s2 g wbits hbits wrap slid Ins s (sw_tail_s2 s) toks2 Hg HB
              ltac:(rewrite Estrm; exact Havo))
    as (evs & bs & s' & E & Hbs & Hevs & Hch & Htile & Hinv & Hbs' & Hss' & Hla' & Hma' & Hdn & Hin & Hti & Havo'
        & Hst & Hsnap & Epl & Eml).
  exists evs, bs, s'.
  rewrite Ebw, Estrm, Ebs, Ess, Estat in *.
  refine (conj E (conj Hbs (conj Hevs (conj Hch (conj Htile (conj Hinv (conj Hbs' (conj Hss' (conj Hla'
          (conj Hma' (conj Hdn (conj Hin (conj Hti (conj Havo' (conj Hst _))))))))))))))).
  split; [intros Hlv H0; exact (Hsnap Hlv (Hsnap2 H0))|]. exact (conj (eq_trans Epl Epl2) (eq_trans Eml Eml2)).
Qed.

(** ** D3 (a) (mmap-port): a tail event's stored span.  The tail runs at the walk's break, right after a fill, so the
    state's strstart is below the window; the event's          keeps that strstart ([sw_tail_s2] moves only the
    pending literal and the insert count), and its span is strstart - block_start (EvOk). *)

Lemma sw_tail_s2_ss : forall s, ls_strstart (d_ls (sw_tail_s2 s)) = ls_strstart (d_ls s).
Proof.
  intros s. unfold sw_tail_s2. cbv zeta.
  destruct (negb (Z.eqb (ls_matchavail (d_ls s)) 0)); reflexivity.
Qed.

Lemma spanok_of_ss : forall g wrap done ev, EvOk g wrap done ev -> 2 * dg_w_size g <= 65536 ->
  ls_strstart (d_ls (fe_s ev)) < 2 * dg_w_size g -> SpanOk ev.
Proof.
  intros g wrap done ev HE Hu Hss Hb.
  destruct HE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hsp & _). lia.
Qed.

Lemma spanok_tail : forall g wrap done evs X,
  Forall (fun ev => EvOk g wrap done ev /\ fe_last ev = 0 /\ fe_s ev = X) evs ->
  2 * dg_w_size g <= 65536 -> ls_strstart (d_ls X) < 2 * dg_w_size g -> Forall SpanOk evs.
Proof.
  intros g wrap done evs X H Hu Hss. eapply Forall_impl; [|exact H].
  intros ev (HE & _ & Ef). apply (spanok_of_ss g wrap done ev HE Hu). rewrite Ef. exact Hss.
Qed.
