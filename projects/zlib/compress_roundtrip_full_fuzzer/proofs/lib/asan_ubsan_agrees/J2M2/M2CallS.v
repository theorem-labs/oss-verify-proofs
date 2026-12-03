(** * J2M2.M2CallS — a flush-marker call from M2's open state, slow walk (J2-M2, RT side;             ,           )

    The pieces after the walk:
    - [tail_open]: at the loop's break, RT's tail (M2Tail.[ds_tail_marker], run at the view: the tail overwrites
      [insert], [ds_tail_ins_view]) appends its event and leaves no token, no lookahead, no pending literal, the block
      starting at strstart;
    - [marker_writes_open]: deflate_run's BlockDone arm for the four markers (tr_align; the empty stored block; for
      Z_FULL_FLUSH also the history reset, which with no lookahead is M2Reset's [full_reset]; nothing for Z_BLOCK).
    [SlowWalkSpec] is the walk itself: M2KeepS.[m2_slow_walk] gives it when the first fill drains the parked inserts.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require Import SwLit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLoop OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTail OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwPend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREvSnap OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Fold M1Frame M1After.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import
  M2Ledger M2Reset M2Pend M2Bits M2Inv M2Frame M2Side M2Fill M2Open M2Tail M2Small.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** The four flush markers. *)
Definition mk_flush2 (f : Z) : Prop :=
  f = Z_PARTIAL_FLUSH \/ f = Z_SYNC_FLUSH \/ f = Z_FULL_FLUSH \/ f = Z_BLOCK.

(** ** 1. The tail reads no parked insert *)

Lemma ds_tail_ins_view : forall f e s, ds_tail f e true (ins_view s) = ds_tail f e true s.
Proof.
  intros f e [c st lf w ts l strm]. unfold ds_tail, ins_view. cbv zeta.
  cbn [d_cfg d_status d_lastflush d_wrap d_ts d_ls d_strm setD_ls setD_ts setD_strm
       ls_window ls_prev ls_head ls_insh ls_blockstart ls_matchlen ls_prevmatch ls_matchavail ls_strstart
       ls_matchstart ls_lookahead ls_prevlen ls_insert ls_highwater ls_windowsize
       setL_insert setL_matchavail].
  destruct (e && negb (Z.eqb (ls_matchavail l) 0)); reflexivity.
Qed.

(** ** 2. The side invariant after the tail *)

Lemma side_after_tail : forall g wrap slid Ins s,
  DsInv g wrap slid Ins [] (ins_view s) -> ls_lookahead (d_ls s) = 0 ->
  ls_blockstart (d_ls s) = ls_strstart (d_ls s) -> DfSnap (d_ts s) -> cfg_func (dg_level g) = DfSlow ->
  m1_side g [] (ins_view s).
Proof.
  intros g wrap slid Ins s HI Hla Hbs (HT & Ho & Hs) Hslow.
  pose proof (matchlen_break _ _ _ _ _ _ HI Hla) as Hml.
  pose proof (wi_ss _ _ _ _ (di_win _ _ _ _ _ _ HI)) as Hss.
  split; [|split; [|constructor]].
  - intros _. refine (conj HT (conj Ho (conj Hs (conj (Forall_nil _) (conj _ (conj _ (Forall_nil _))))))).
    + unfold FarPend. intros E. unfold MIN_MATCH in *. cbn [d_ls ins_view setD_ls ls_matchlen setL_insert] in *.
      lia.
    + unfold SldInv. intros Hb. cbn [d_ls ins_view setD_ls ls_blockstart ls_strstart setL_insert] in *. lia.
  - intros E. rewrite Hslow in E. discriminate E.
Qed.

(** ** 3. The tail at the break *)

Lemma tail_open : forall wbits s fed hdr its slid Ins toks f,
  m2_open_w wbits s fed hdr its slid Ins toks -> cfg_func (dg_level (d_cfg s)) = DfSlow ->
  ls_lookahead (d_ls s) = 0 -> ls_strstart (d_ls s) < 2 * dg_w_size (d_cfg s) -> f <> Z_FINISH ->
  exists evs bs s',
    ds_tail f true true s = (bs, s')
    /\ (bs = BlockDone \/ (bs = NeedMore /\ zs_availout (d_strm s') = 0))
    /\ m2_open_w wbits s' fed hdr (its ++ map SEv evs) slid Ins []
    /\ ls_lookahead (d_ls s') = 0 /\ ls_matchavail (d_ls s') = 0
    /\ ls_matchlen (d_ls s') < MIN_MATCH /\ ls_blockstart (d_ls s') = ls_strstart (d_ls s').
Proof.
  intros wbits s fed hdr its slid Ins toks f Hopen Hslow Hla Hssw Hf.
  pose proof Hopen as (Hh & Hst & Hw & Hev & H0 & HC & HT & [HIv HPv] & Hfed & Hcfg & Hside & Havo & Hsm).
  pose proof Hcfg as (Hg & Hlv & Hstrat & Hse).
  rewrite <- (ds_tail_ins_view f true s).
  destruct (ds_tail_marker_w (d_cfg s) _ _ (m1_wrap wbits) slid Ins toks (ins_view s) f Hg HIv Hla Havo Hf)
    as (evs & bs & s' & E & Hbs & Hevs & Hch & Htile & Hinv & Hbs' & Hss' & Hla' & Hma' & Hdn & Hin & Hti & Havo'
        & Hst' & Hsnap & Epl' & Eml' & HWe).
  assert (Hsnap0 : DfSnap (d_ts (ins_view s))).
  { destruct (proj1 Hside Hslow) as (HT0 & Ho0 & Hs0 & _). exact (conj HT0 (conj Ho0 Hs0)). }
  destruct (Hsnap ltac:(lia) Hsnap0) as (Hsnap' & Hsnaps).
  pose proof (di_cfg _ _ _ _ _ _ (proj1 Hinv)) as Ecfg'. pose proof (di_wrap _ _ _ _ _ _ (proj1 Hinv)) as Ewr'.
  pose proof (matchlen_break _ _ _ _ _ _ (proj1 Hinv) Hla') as Hml'.
  exists evs, bs, s'.
  split; [exact E|]. split; [exact Hbs|].
  split.
  - apply (m2_open_w_after wbits s fed hdr its slid Ins toks s' evs slid Ins [] Hopen Hinv).
    + eapply Forall_impl; [|exact Hevs]. intros ev (He & _). exact He.
    + eapply Forall_impl; [|exact Hevs]. intros ev (_ & Hl & _). exact Hl.
    + exact Hch.
    + exists []. rewrite app_nil_r. exact Hdn.
    + rewrite Hdn, Hin. reflexivity.
    + rewrite Hbs'. exact Htile.
    + exact Hsnaps.
    + exact (HWe (proj2 (proj2 Hside))).
    + apply (spanok_tail _ _ _ _ _ Hevs (g2_u16 _ _ _ Hg)). rewrite sw_tail_s2_ss. exact Hssw.
    + exact (side_after_tail _ _ _ _ s' (proj1 Hinv) Hla' ltac:(rewrite Hbs', Hss'; reflexivity) Hsnap' Hslow).
    + exact Hst'.
    + exact Ecfg'.
    + exact (eq_trans Ewr' (eq_sym Hw)).
    + exact Havo'.
    + pose proof (ds_tail_small f true (ins_view s) Hla) as Hts. rewrite E in Hts. left. exact Hts.
  - split; [exact Hla'|]. split; [exact Hma'|]. split; [exact Hml'|]. rewrite Hbs', Hss'. reflexivity.
Qed.

(** ** 4. The markers' own writes (deflate_run's BlockDone arm, verbatim) *)

Definition marker_sc (flush : Z) (sb : DSt) : DSt :=
  if Z.eqb flush Z_PARTIAL_FLUSH then setD_ts (tr_align (d_ts sb)) sb
  else if negb (Z.eqb flush Z_BLOCK) then
    let sd := setD_ts (tr_stored_block [] 0 0 (d_ts sb)) sb in
    if Z.eqb flush Z_FULL_FLUSH then
      let le := clear_hash (d_cfg sd) (d_ls sd) in
      setD_ls (if Z.eqb (ls_lookahead le) 0
               then setL_insert 0 (setL_blockstart 0 (setL_strstart 0 le))
               else le) sd
    else sd
  else sb.

Lemma marker_writes_open : forall wbits sb fed hdr its slid Ins f,
  m2_open_w wbits sb fed hdr its slid Ins [] ->
  ls_lookahead (d_ls sb) = 0 -> ls_matchavail (d_ls sb) = 0 -> ls_matchlen (d_ls sb) < MIN_MATCH ->
  ls_blockstart (d_ls sb) = ls_strstart (d_ls sb) -> mk_flush2 f ->
  m2_open wbits (marker_sc f sb) fed.
Proof.
  intros wbits sb fed hdr its slid Ins f Ho Hla Hma Hml Hbs Hf.
  unfold marker_sc. destruct Hf as [-> | [-> | [-> | ->]]]; cbn [Z.eqb negb].
  - exact (m2_open_of_w _ _ _ _ _ _ _ _ (m2_open_w_align _ _ _ _ _ _ _ _ Ho)).
  - exact (m2_open_of_w _ _ _ _ _ _ _ _ (m2_open_w_stored0 _ _ _ _ _ _ _ _ Ho)).
  - cbv zeta. cbn [d_ls d_cfg setD_ts].
    replace (Z.eqb (ls_lookahead (clear_hash (d_cfg sb) (d_ls sb))) 0) with true
      by (unfold clear_hash; cbn [ls_lookahead setL_head]; rewrite Hla; reflexivity).
    pose proof (m2_open_w_stored0 _ _ _ _ _ _ _ _ Ho) as Ho2.
    exact (m2_open_of_w _ _ _ _ _ _ _ _
             (m2_open_w_full_reset _ (setD_ts (tr_stored_block [] 0 0 (d_ts sb)) sb) _ _ _ _ _ Ho2 Hla Hma Hml Hbs)).
  - exact (m2_open_of_w _ _ _ _ _ _ _ _ Ho).
Qed.

(** ** 5. The walk, as a statement *)

Definition SlowWalkSpec : Prop :=
  forall wbits s fed hdr its slid Ins toks f,
    m2_open_w wbits s fed hdr its slid Ins toks ->
    cfg_func (dg_level (d_cfg s)) = DfSlow -> f <> Z_NO_FLUSH ->
    exists s' evs slid' Ins' toks' ob,
      ds_loop (ds_fuel s) f s = (ob, s')
      /\ m2_open_w wbits s' fed hdr (its ++ map SEv evs) slid' Ins' toks' /\ d_cfg s' = d_cfg s
      /\ ( (ob = None /\ ls_lookahead (d_ls s') = 0 /\ zs_in (d_strm s') = []
          (* D3 (a) (mmap-port): the break is right after a fill *)
          /\ ls_strstart (d_ls s') < 2 * dg_w_size (d_cfg s'))
         \/ (ob = Some NeedMore /\ zs_availout (d_strm s') = 0) ).
