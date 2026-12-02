(** * J2M2.M2L0Mark — J2-M2 at level 0: the four marker calls' own writes ([M2L0Marker], pc-inflate's M2L0Session
      r1 statement;             ,           ,           item 1)

    From level 0's open state at a block boundary with the input drained (what deflate_stored's BlockDone leaves),
    deflate_run's BlockDone arm at a marker flush ([m2_marker_post], Deflate.v's [sc] verbatim) and the drain keep
    the open state:
    - Z_PARTIAL_FLUSH: [tr_align] appends M2Ledger's [SAlign];
    - Z_SYNC_FLUSH: the empty stored block appends [SStored0];
    - Z_FULL_FLUSH: the empty stored block, then [CLEAR_HASH] and (lookahead 0 at level 0) strstart = block_start =
      insert = 0, which is M2Reset's [full_reset]: the slid count takes the old strstart, the inserted set empties;
      DsInv at the new [l0_view] comes from M2Reset's [dsinv_full_reset] at the old view, then M3Gen's
      [dsinv_rehash] onto the new view's hash (every head NIL: [chaincl_empty_of]);
    - Z_BLOCK: nothing but the drain.
    Each case ends with the drain ([open0_fp_of]): the writer keeps its bit stream and stays well formed (M1Fold's
    [flush_pending_bwo]); [matches] is untouched.  Stated against pc-inflate's M2L0Session r2 (f6bb44f7: [bw_wf],
    [0 <= matches <= 2]).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees StreamPos CresChain CbFold.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwPend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBody OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Fold M1Frame M1L0Session.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import M2Ledger M2Pend M2Bits M2Side M2Reset M2Inv M2Frame
  M2L0Session.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M3 Require Import M3Gen.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The drain *)

Lemma bw_flush_lt8 : forall b, bw_valid b <= 16 -> bw_valid (bw_flush b) < 8.
Proof.
  intros b H. unfold bw_flush.
  destruct (Z.eqb_spec (bw_valid b) 16) as [E|E]; cbn [bw_valid]; [lia|].
  destruct (Z.leb_spec 8 (bw_valid b)); cbn [bw_valid]; lia.
Qed.

Lemma fp_valid_lt8 : forall s, bw_valid (ts_bw (d_ts s)) <= 16 -> bw_valid (ts_bw (d_ts (flush_pending s))) < 8.
Proof.
  intros s H. unfold flush_pending, tr_flush_bits. cbv zeta.
  match goal with |- context [if ?c then _ else _] => destruct c end;
    cbn [d_ts setD_ts setD_strm ts_bw set_bw bw_valid]; apply bw_flush_lt8; exact H.
Qed.

Lemma dfsnap_bw0 : forall b ts, DfSnap ts -> DfSnap (set_bw b ts).
Proof. intros b ts H. exact H. Qed.

Lemma fp_snap0 : forall u, DfSnap (d_ts u) -> DfSnap (d_ts (flush_pending u)).
Proof.
  intros u H. unfold flush_pending, tr_flush_bits. cbv zeta.
  match goal with |- context [if ?c then _ else _] => destruct c end; exact H.
Qed.

(** DsInv reads, of the tree state, only the symbol buffer and the frequencies. *)
Lemma dsinv_eqv : forall g w slid Ins toks u u',
  d_cfg u' = d_cfg u -> d_wrap u' = d_wrap u -> d_ls u' = d_ls u -> d_strm u' = d_strm u ->
  ts_symbuf (d_ts u') = ts_symbuf (d_ts u) -> ts_symnext (d_ts u') = ts_symnext (d_ts u) ->
  (FreqInv toks (d_ts u) -> FreqInv toks (d_ts u')) ->
  DsInv g w slid Ins toks u -> DsInv g w slid Ins toks u'.
Proof.
  intros g w slid Ins toks u u' Ec Ew El Es Eb En Ef H.
  destruct H as [Hc Hw Hwin Hck Hch Hbuf Hfreq Henc Hres Hbb0 Hbble Hma Hma1 Hcand Hpl Hml Hsn].
  constructor; rewrite ?Ec, ?Ew, ?El, ?Es, ?Eb, ?En; try assumption. apply Ef. exact Hfreq.
Qed.

Lemma l0_view_parts : forall t,
  d_ts (l0_view t) = d_ts t /\ d_strm (l0_view t) = d_strm t /\ d_cfg (l0_view t) = d_cfg t
  /\ d_wrap (l0_view t) = d_wrap t.
Proof.
  intros t. unfold l0_view, park_view, ins_view.
  match goal with |- context [if ?c then _ else _] => destruct c end; repeat split; reflexivity.
Qed.

(** The view's window state reads only the configuration, the window state and [matches]. *)
Lemma l0_ls_dep : forall a b, d_cfg a = d_cfg b -> d_ls a = d_ls b -> ts_matches (d_ts a) = ts_matches (d_ts b) ->
  d_ls (l0_view a) = d_ls (l0_view b).
Proof.
  intros a b Ec El Em. unfold l0_view, park_view, ins_view.
  cbn [d_cfg d_ls d_ts setD_ls]. rewrite Ec, El, Em.
  destruct (Z.eqb (dg_level (d_cfg b)) 0); reflexivity.
Qed.

(** The drain's writer and stream read only the writer and the stream. *)
Lemma fp_dep : forall u u2, d_ts u = d_ts u2 -> d_strm u = d_strm u2 ->
  d_ts (flush_pending u) = d_ts (flush_pending u2) /\ d_strm (flush_pending u) = d_strm (flush_pending u2).
Proof.
  intros u u2 Et Es. unfold flush_pending, tr_flush_bits. cbv zeta. rewrite Et, Es.
  match goal with |- context [if ?c then _ else _] => destruct c end;
    cbn [d_ts d_strm setD_ts setD_strm]; rewrite ?Es; split; reflexivity.
Qed.

Lemma fp_matches : forall u, ts_matches (d_ts (flush_pending u)) = ts_matches (d_ts u).
Proof.
  intros u. unfold flush_pending, tr_flush_bits. cbv zeta.
  match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

Lemma dsinv_view_fp : forall g w slid Ins toks t, DsInv g w slid Ins toks (l0_view t) ->
  DsInv g w slid Ins toks (l0_view (flush_pending t)).
Proof.
  intros g w slid Ins toks t H.
  pose proof (dsinv_flush_pending _ _ _ _ _ _ H) as H1.
  destruct (l0_view_parts t) as (Et & Es & Ec & Ew).
  destruct (l0_view_parts (flush_pending t)) as (Et' & Es' & Ec' & Ew').
  destruct (flush_pending_frame t) as (Fls & Fcfg & Fwr & _).
  destruct (flush_pending_frame (l0_view t)) as (Gls & Gcfg & Gwr & _).
  destruct (fp_dep (l0_view t) t Et Es) as (Dt & Ds).
  apply (dsinv_eqv g w slid Ins toks (flush_pending (l0_view t)) (l0_view (flush_pending t)));
    [ | | | | | | | exact H1].
  - rewrite Ec', Fcfg, Gcfg, Ec. reflexivity.
  - rewrite Ew', Fwr, Gwr, Ew. reflexivity.
  - rewrite Gls. apply l0_ls_dep; [exact Fcfg | exact Fls | apply fp_matches].
  - rewrite Es', Ds. reflexivity.
  - rewrite Et', Dt. reflexivity.
  - rewrite Et', Dt. reflexivity.
  - rewrite Et', Dt. intros F; exact F.
Qed.

Lemma l0_view_setts : forall ts t, ts_matches ts = ts_matches (d_ts t) ->
  l0_view (setD_ts ts t) = setD_ts ts (l0_view t).
Proof.
  intros ts [c st lf w ts0 l strm] E. cbn [d_ts] in E. unfold l0_view, park_view, ins_view.
  cbn [d_cfg d_status d_lastflush d_wrap d_ts d_ls d_strm setD_ts setD_ls setD_strm]. rewrite E.
  destruct (Z.eqb (dg_level c) 0); reflexivity.
Qed.

(** The open state's fields at a state about to be drained, with the writer only well formed. *)
Lemma open0_fp_of : forall wbits t fed hdr its slid Ins,
  m1_hdr_ok wbits hdr -> d_status t = BUSY_STATE -> d_wrap t = m1_wrap wbits ->
  m1_evs_ok wbits (d_cfg t) (zs_done (d_strm t)) (item_evs its) ->
  Forall (fun ev => fe_last ev = 0) (item_evs its) ->
  EvChainI its (mkBW hdr 0 0) [] (ts_bw (d_ts t)) (zs_out (d_strm t)) ->
  ItTile (zs_done (d_strm t)) its 0 (slid + ls_blockstart (d_ls t)) ->
  DsInv (d_cfg t) (m1_wrap wbits) slid Ins [] (l0_view t) -> pend_ok Ins t ->
  0 <= ls_blockstart (d_ls t) <= ls_strstart (d_ls t) -> ls_lookahead (d_ls t) = 0 ->
  zs_done (d_strm t) ++ zs_in (d_strm t) = fed -> m1_cfg0 (d_cfg t) ->
  bw_wf (ts_bw (d_ts t)) -> DfSnap (d_ts t) -> 0 <= zs_availout (d_strm t) -> 0 <= ts_matches (d_ts t) <= 2 ->
  m2_open0 wbits (flush_pending t) fed.
Proof.
  intros wbits t fed hdr its slid Ins Hh Hst Hw Hev H0 HC HT HI HP Hbs Hla Hfed Hcfg Hwf Hsn Hao Hm.
  destruct (flush_pending_frame t) as (Els & Ecfg & Ewr & Estat & Ein & Edone & _).
  exists hdr, its, slid, Ins.
  split; [exact Hh|]. split; [rewrite Estat; exact Hst|]. split; [rewrite Ewr; exact Hw|].
  split; [rewrite Ecfg, Edone; exact Hev|]. split; [exact H0|].
  split; [exact (EvChainI_post _ _ _ _ _ _ _ HC (flush_pending_bwo t Hwf))|].
  split; [rewrite Edone, Els; exact HT|].
  split; [rewrite Ecfg; exact (dsinv_view_fp _ _ _ _ _ _ HI)|].
  split; [unfold pend_ok in *; rewrite Els; exact HP|].
  split; [rewrite Els; exact Hbs|]. split; [rewrite Els; exact Hla|].
  split; [rewrite Edone, Ein; exact Hfed|]. split; [rewrite Ecfg; exact Hcfg|].
  split; [destruct (flush_pending_bwo t Hwf) as (_ & W & _); exact (W Hwf)|].
  split; [exact (fp_snap0 t Hsn)|]. split; [exact (flush_pending_avo_nonneg _ Hao)|].
  split; [rewrite fp_matches; exact Hm|].
  (* D3 (b) (g-residue): the drain leaves the writer at most 7 bits *)
  left. pose proof Hwf as (Hr & _). change Buf_size with 16 in Hr. pose proof (fp_valid_lt8 t ltac:(lia)). lia.
Qed.

(** ** 2. Facts read off the open state *)

Lemma open0_wf : forall wbits t hdr its slid Ins,
  m1_evs_ok wbits (d_cfg t) (zs_done (d_strm t)) (item_evs its) ->
  Forall (fun ev => fe_last ev = 0) (item_evs its) ->
  EvChainI its (mkBW hdr 0 0) [] (ts_bw (d_ts t)) (zs_out (d_strm t)) ->
  DsInv (d_cfg t) (m1_wrap wbits) slid Ins [] (l0_view t) ->
  bw_wf (ts_bw (d_ts t)).
Proof.
  intros wbits t hdr its slid Ins Hev H0 HC HI.
  pose proof (wi_bytes _ _ _ _ (di_win _ _ _ _ _ _ HI)) as Hby.
  destruct (l0_view_parts t) as (_ & Estr & _ & _). rewrite Estr in Hby.
  exact (chain_wfI _ _ _ _ _ _ _ (m1_evs_dec _ _ _ _ Hev) H0 Hby HC (bw_wf_hdr hdr)).
Qed.

(** ** 3. A marker's writer step *)

Lemma open0_bw_step : forall wbits t fed hdr its slid Ins it b',
  m2_open0 wbits t fed -> m1_hdr_ok wbits hdr ->
  m1_evs_ok wbits (d_cfg t) (zs_done (d_strm t)) (item_evs its) ->
  Forall (fun ev => fe_last ev = 0) (item_evs its) ->
  EvChainI (its ++ [it]) (mkBW hdr 0 0) [] b' (zs_out (d_strm t)) ->
  item_evs [it] = [] ->
  ItTile (zs_done (d_strm t)) (its ++ [it]) 0 (slid + ls_blockstart (d_ls t)) ->
  DsInv (d_cfg t) (m1_wrap wbits) slid Ins [] (l0_view t) -> pend_ok Ins t ->
  bw_wf b' ->
  m2_open0 wbits (flush_pending (setD_ts (set_bw b' (d_ts t)) t)) fed.
Proof.
  intros wbits t fed hdr its slid Ins it b' Ho Hh Hev H0 HC Hie HT HI HP Hwf'.
  destruct Ho as (hdr0 & its0 & slid0 & Ins0 & Hh0 & Hst & Hw & _ & _ & _ & _ & _ & _ & Hbs & Hla & Hfed & Hcfg & _ & Hsn
                  & Hao & Hm & _).
  apply (open0_fp_of wbits _ fed hdr (its ++ [it]) slid Ins Hh).
  - exact Hst.
  - exact Hw.
  - cbn [d_cfg d_strm setD_ts]. rewrite item_evs_app, Hie, app_nil_r. exact Hev.
  - rewrite item_evs_app, Hie, app_nil_r. exact H0.
  - exact HC.
  - exact HT.
  - rewrite l0_view_setts by reflexivity.
    pose proof (dsinv_set_bw _ _ _ _ _ (l0_view t) b' HI) as H'.
    destruct (l0_view_parts t) as (Ets & _ & _ & _). rewrite Ets in H'. exact H'.
  - exact HP.
  - exact Hbs.
  - exact Hla.
  - exact Hfed.
  - exact Hcfg.
  - exact Hwf'.
  - exact (dfsnap_bw0 b' (d_ts t) Hsn).
  - exact Hao.
  - exact Hm.
Qed.

(** ** 4. Z_FULL_FLUSH at the park view *)

Lemma in_hash : forall g h, 0 <= h < dg_hash_size g -> (0 <=? h) && (h <? dg_hash_size g) = true.
Proof. intros g h Hh. apply andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; lia. Qed.

Lemma head_nil_full_reset : forall g l h, 0 <= h < dg_hash_size g -> ls_head (full_reset g l) h = NIL.
Proof.
  intros g l h Hh. unfold full_reset, clear_hash.
  cbn [ls_head setL_insert setL_blockstart setL_strstart setL_head]. rewrite (in_hash g h Hh). reflexivity.
Qed.

Lemma head_nil_unpark : forall g k l, 0 <= dg_w_size g -> (forall h, 0 <= h < dg_hash_size g -> ls_head l h = NIL) ->
  forall h, 0 <= h < dg_hash_size g -> ls_head (unpark g k l) h = NIL.
Proof.
  intros g k l Hws Hn h Hh. unfold unpark.
  destruct (Z.eqb k 0); [exact (Hn h Hh)|].
  destruct (Z.eqb k 1).
  - unfold slide_hash. cbn [ls_head setL_prev setL_head]. unfold slide_range.
    rewrite (in_hash g h Hh), (Hn h Hh). unfold slide_one, NIL.
    destruct (Z.leb_spec (dg_w_size g) 0) as [L|L]; [replace (0 - dg_w_size g) with 0 by lia|]; reflexivity.
  - unfold clear_hash. cbn [ls_head setL_head]. rewrite (in_hash g h Hh). reflexivity.
Qed.

Lemma unpark_fields : forall g k l,
  ls_window (unpark g k l) = ls_window l /\ ls_strstart (unpark g k l) = ls_strstart l
  /\ ls_lookahead (unpark g k l) = ls_lookahead l /\ ls_windowsize (unpark g k l) = ls_windowsize l
  /\ ls_blockstart (unpark g k l) = ls_blockstart l /\ ls_insert (unpark g k l) = ls_insert l
  /\ ls_matchlen (unpark g k l) = ls_matchlen l /\ ls_matchavail (unpark g k l) = ls_matchavail l
  /\ ls_matchstart (unpark g k l) = ls_matchstart l /\ ls_prevlen (unpark g k l) = ls_prevlen l.
Proof.
  intros g k l. unfold unpark.
  destruct (Z.eqb k 0); [repeat split; reflexivity|].
  destruct (Z.eqb k 1); unfold slide_hash, clear_hash; cbv zeta; repeat split; reflexivity.
Qed.

(** An empty chain needs only NIL heads, no parked insert and no lookahead. *)
Lemma chaincl_empty_of : forall g l,
  (forall h, 0 <= h < dg_hash_size g -> ls_head l h = NIL) -> ls_insert l = 0 -> ls_lookahead l = 0 ->
  ChainCl g (fun _ => False) l.
Proof.
  intros g l Hn Hi Hla. constructor.
  - constructor.
    + intros p [].
    + intros p [].
    + intros p [].
    + intros h Hh. left. exact (Hn h Hh).
    + intros h Hh Hlt. exfalso. rewrite (Hn h Hh) in Hlt. unfold flr, NIL in Hlt. lia.
    + intros p [].
    + intros p [].
  - intros p [].
  - exact Hi.
  - unfold SyncOK. intros _ Hm. rewrite Hla in Hm. unfold MIN_MATCH in Hm. lia.
Qed.

Lemma wininv_eqls : forall g slid l l' st, WinInv g slid l st ->
  ls_strstart l' = ls_strstart l -> ls_lookahead l' = ls_lookahead l -> ls_windowsize l' = ls_windowsize l ->
  ls_window l' = ls_window l -> WinInv g slid l' st.
Proof. intros g slid l l' st H E1 E2 E3 E4. destruct H. constructor; rewrite ?E1, ?E2, ?E3, ?E4; assumption. Qed.

Lemma matchcand_eqls : forall g slid l l' done, MatchCand g slid l done ->
  ls_matchlen l' = ls_matchlen l -> ls_matchavail l' = ls_matchavail l -> ls_matchstart l' = ls_matchstart l ->
  ls_strstart l' = ls_strstart l -> ls_lookahead l' = ls_lookahead l -> MatchCand g slid l' done.
Proof. intros g slid l l' done H E1 E2 E3 E4 E5. unfold MatchCand in *. rewrite E1, E2, E3, E4, E5. exact H. Qed.

Lemma park_view_l0 : forall t, dg_level (d_cfg t) = 0 ->
  park_view t = setD_ls (unpark (d_cfg t) (ts_matches (d_ts t)) (d_ls t)) t.
Proof. intros t H. unfold park_view. rewrite H. reflexivity. Qed.

Theorem dsinv_full_l0 : forall g wrap slid Ins t B,
  dg_level g = 0 -> 0 <= dg_w_size g -> d_cfg t = g ->
  DsInv g wrap slid Ins [] (l0_view t) ->
  ls_strstart (d_ls t) = ls_blockstart (d_ls t) -> ls_lookahead (d_ls t) = 0 ->
  DsInv g wrap (slid + ls_strstart (d_ls t)) (fun _ => False) []
    (l0_view (setD_ls (full_reset g (d_ls t)) (setD_ts (set_bw B (d_ts t)) t))).
Proof.
  intros g wrap slid Ins t B Hlv Hws Ecfg HI Hbnd Hla.
  rewrite (l0_view_bnd t Hbnd) in HI.
  rewrite (park_view_l0 t ltac:(rewrite Ecfg; exact Hlv)) in HI. rewrite Ecfg in HI.
  set (k := ts_matches (d_ts t)) in HI.
  set (v := ins_view (setD_ls (unpark g k (d_ls t)) t)) in HI.
  destruct (unpark_fields g k (d_ls t)) as (Uw & Uss & Ula & Uws & Ubs & Uins & Uml & Uma & Ums & Upl).
  assert (Hlav : ls_lookahead (d_ls v) = 0) by (unfold v; cbn [ins_view d_ls setD_ls ls_lookahead setL_insert]; rewrite Ula; exact Hla).
  assert (Hmav : ls_matchavail (d_ls v) = 0).
  { pose proof (di_bble _ _ _ _ _ _ HI) as Hb. pose proof (di_ma _ _ _ _ _ _ HI) as Hm.
    unfold v in Hb, Hm |- *. cbn [ins_view d_ls setD_ls ls_matchavail ls_blockstart ls_strstart setL_insert] in Hb, Hm |- *.
    rewrite Uma in Hb, Hm |- *. rewrite Ubs, Uss in Hb. lia. }
  pose proof (dsinv_full_reset g wrap slid Ins v HI Hlav Hmav) as H1.
  set (s1 := setD_ls (full_reset g (d_ls v)) v) in H1.
  assert (Ess : ls_strstart (d_ls v) = ls_strstart (d_ls t))
    by (unfold v; cbn [ins_view d_ls setD_ls ls_strstart setL_insert]; exact Uss).
  rewrite Ess in H1.
  (* the new state and its view *)
  set (t2 := setD_ls (full_reset g (d_ls t)) (setD_ts (set_bw B (d_ts t)) t)).
  assert (Hbnd2 : ls_strstart (d_ls t2) = ls_blockstart (d_ls t2)) by reflexivity.
  rewrite (l0_view_bnd t2 Hbnd2).
  rewrite (park_view_l0 t2 ltac:(unfold t2; cbn [d_cfg setD_ls setD_ts]; rewrite Ecfg; exact Hlv)).
  assert (Ek : ts_matches (d_ts t2) = k) by reflexivity.
  assert (Ec2 : d_cfg t2 = g) by (unfold t2; cbn [d_cfg setD_ls setD_ts]; exact Ecfg).
  rewrite Ek, Ec2.
  set (L := setL_insert 0 (unpark g k (full_reset g (d_ls t)))).
  destruct (unpark_fields g k (full_reset g (d_ls t))) as (Vw & Vss & Vla & Vws & Vbs & Vins & Vml & Vma & Vms & Vpl).
  assert (HCL : ChainCl g (fun _ => False) L).
  { apply chaincl_empty_of.
    - intros h Hh. unfold L. cbn [ls_head setL_insert].
      apply (head_nil_unpark g k (full_reset g (d_ls t)) Hws); [|exact Hh].
      intros h' Hh'. exact (head_nil_full_reset g (d_ls t) h' Hh').
    - reflexivity.
    - unfold L. cbn [ls_lookahead setL_insert]. rewrite Vla. unfold full_reset, clear_hash.
      cbn [ls_lookahead setL_insert setL_blockstart setL_strstart setL_head]. exact Hla. }
  (* the fields of L against the reset view's *)
  assert (EL : ls_window L = ls_window (d_ls s1) /\ ls_strstart L = ls_strstart (d_ls s1)
               /\ ls_lookahead L = ls_lookahead (d_ls s1) /\ ls_windowsize L = ls_windowsize (d_ls s1)
               /\ ls_blockstart L = ls_blockstart (d_ls s1) /\ ls_matchlen L = ls_matchlen (d_ls s1)
               /\ ls_matchavail L = ls_matchavail (d_ls s1) /\ ls_matchstart L = ls_matchstart (d_ls s1)
               /\ ls_prevlen L = ls_prevlen (d_ls s1)).
  { unfold L, s1, v. cbn [ins_view d_ls setD_ls setL_insert ls_window ls_strstart ls_lookahead ls_windowsize
                           ls_blockstart ls_matchlen ls_matchavail ls_matchstart ls_prevlen].
    rewrite Vw, Vss, Vla, Vws, Vbs, Vml, Vma, Vms, Vpl.
    unfold full_reset, clear_hash.
    cbn [setL_insert setL_blockstart setL_strstart setL_head ls_window ls_strstart ls_lookahead ls_windowsize
         ls_blockstart ls_matchlen ls_matchavail ls_matchstart ls_prevlen].
    rewrite Uw, Ula, Uws, Uml, Uma, Ums, Upl. repeat split; reflexivity. }
  destruct EL as (Ew & Es & Ela & Ews & Ebs & Eml & Ema & Ems & Epl).
  pose proof (dsinv_rehash g wrap (slid + ls_strstart (d_ls t)) (fun _ => False) (fun _ => False) [] s1 L H1 HCL
                (wininv_eqls _ _ _ _ _ (di_win _ _ _ _ _ _ H1) Es Ela Ews Ew)
                (matchcand_eqls _ _ _ _ _ (di_cand _ _ _ _ _ _ H1) Eml Ema Ems Es Ela)
                Ebs Es Ema Epl Eml) as H2.
  refine (dsinv_eqv _ _ _ _ _ _ _ _ _ _ _ _ _ _ H2);
    [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | intros F; exact F].
Qed.

(** ** 5. M2L0Marker *)

Theorem m2_l0_marker : M2L0Marker.
Proof.
  intros wbits s fed f Hw Ho Hmf Hin Hbnd.
  pose proof Ho as (hdr & its & slid & Ins & Hh & Hst & Hwr & Hev & H0 & HC & HT & HI & HP & Hbs & Hla & Hfed & Hcfg
                    & Hwf0 & Hsn & Hao & Hm & _).
  pose proof (open0_wf wbits s hdr its slid Ins Hev H0 HC HI) as Hwf.
  pose proof Hcfg as (_ & Hlv & _ & _ & _).
  unfold m2_marker_flush in Hmf. unfold m2_marker_post.
  destruct Hmf as [Ef | [Ef | [Ef | Ef]]]; subst f.
  - (* Z_PARTIAL_FLUSH: tr_align *)
    change (Z.eqb Z_PARTIAL_FLUSH Z_PARTIAL_FLUSH) with true. cbv iota.
    rewrite (tr_align_set_bw (d_ts s)).
    destruct (tr_align_stream (d_ts s) Hwf) as (_ & Hwfa).
    apply (open0_bw_step wbits s fed hdr its slid Ins SAlign _ Ho Hh Hev H0).
    + exact (chain_align its _ _ s HC).
    + reflexivity.
    + exact (ittile_align _ _ _ _ HT).
    + exact HI.
    + exact HP.
    + exact Hwfa.
  - (* Z_SYNC_FLUSH: the empty stored block *)
    change (Z.eqb Z_SYNC_FLUSH Z_PARTIAL_FLUSH) with false. change (negb (Z.eqb Z_SYNC_FLUSH Z_BLOCK)) with true.
    change (Z.eqb Z_SYNC_FLUSH Z_FULL_FLUSH) with false. cbv iota zeta.
    rewrite (tr_stored0_set_bw (d_ts s)).
    destruct (tr_stored_empty_stream (d_ts s) Hwf) as (_ & Hwfs & _).
    apply (open0_bw_step wbits s fed hdr its slid Ins SStored0 _ Ho Hh Hev H0).
    + exact (chain_stored0 its _ _ s HC).
    + reflexivity.
    + exact (ittile_stored0 _ _ _ _ HT).
    + exact HI.
    + exact HP.
    + exact Hwfs.
  - (* Z_FULL_FLUSH: the empty stored block, CLEAR_HASH, and (no lookahead) the reset *)
    change (Z.eqb Z_FULL_FLUSH Z_PARTIAL_FLUSH) with false. change (negb (Z.eqb Z_FULL_FLUSH Z_BLOCK)) with true.
    change (Z.eqb Z_FULL_FLUSH Z_FULL_FLUSH) with true. cbv iota zeta.
    rewrite (tr_stored0_set_bw (d_ts s)).
    set (B := ts_bw (tr_stored_block [] 0 0 (d_ts s))).
    replace (ls_lookahead (clear_hash (d_cfg (setD_ts (set_bw B (d_ts s)) s)) (d_ls (setD_ts (set_bw B (d_ts s)) s)))
             =? 0) with true
      by (unfold clear_hash; cbn [d_ls d_cfg setD_ts ls_lookahead setL_head]; rewrite Hla; reflexivity).
    cbv iota.
    change (setL_insert 0 (setL_blockstart 0 (setL_strstart 0
              (clear_hash (d_cfg (setD_ts (set_bw B (d_ts s)) s)) (d_ls (setD_ts (set_bw B (d_ts s)) s))))))
      with (full_reset (d_cfg s) (d_ls s)).
    destruct (tr_stored_empty_stream (d_ts s) Hwf) as (_ & Hwfs & _).
    apply (open0_fp_of wbits _ fed hdr (its ++ [SStored0]) (slid + ls_strstart (d_ls s)) (fun _ => False) Hh).
    + exact Hst.
    + exact Hwr.
    + cbn [d_cfg d_strm setD_ls setD_ts]. rewrite item_evs_app. cbn [item_evs]. rewrite app_nil_r. exact Hev.
    + rewrite item_evs_app. cbn [item_evs]. rewrite app_nil_r. exact H0.
    + exact (chain_stored0 its _ _ s HC).
    + cbn [d_strm d_ls setD_ls setD_ts]. unfold full_reset. cbn [ls_blockstart setL_insert setL_blockstart].
      rewrite Z.add_0_r, Hbnd. exact (ittile_stored0 _ _ _ _ HT).
    + assert (Hws : 0 <= dg_w_size (d_cfg s)).
      { pose proof (cfg0_ws_rng _ Hcfg). lia. }
      exact (dsinv_full_l0 (d_cfg s) (m1_wrap wbits) slid Ins s B Hlv Hws eq_refl HI Hbnd Hla).
    + unfold pend_ok. cbn [d_ls setD_ls]. unfold full_reset.
      cbn [ls_insert ls_strstart setL_insert setL_blockstart setL_strstart]. split; [lia | intros p []].
    + cbn [d_ls setD_ls]. unfold full_reset. cbn [ls_blockstart ls_strstart setL_insert setL_blockstart setL_strstart].
      lia.
    + cbn [d_ls setD_ls]. unfold full_reset, clear_hash.
      cbn [ls_lookahead setL_insert setL_blockstart setL_strstart setL_head]. exact Hla.
    + exact Hfed.
    + exact Hcfg.
    + exact Hwfs.
    + exact (dfsnap_bw0 B (d_ts s) Hsn).
    + exact Hao.
    + exact Hm.
  - (* Z_BLOCK: only the drain *)
    change (Z.eqb Z_BLOCK Z_PARTIAL_FLUSH) with false. change (negb (Z.eqb Z_BLOCK Z_BLOCK)) with false.
    cbv iota.
    exact (open0_fp_of wbits s fed hdr its slid Ins Hh Hst Hwr Hev H0 HC HT HI HP Hbs Hla Hfed Hcfg Hwf Hsn Hao Hm).
Qed.
