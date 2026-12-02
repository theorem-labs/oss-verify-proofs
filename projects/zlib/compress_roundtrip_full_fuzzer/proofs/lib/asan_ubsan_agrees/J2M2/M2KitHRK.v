(** * J2M2.M2KitHRK — M2's keep over the huff / rle class kit (       ,           )

    [m2_keep_x : M2_keep_x CSt X] for a class state [CSt] and a loop [lp] whose [dispatch] is
    [match lp (ds_fuel s) f s with (Some bs, s') => (bs, s') | (None, s') => ds_tail f false false s' end]
    (deflate_huff / deflate_rle).  The class's walks enter only as the hypotheses [H_loop] / [H_loop_nf] (M2HRCallH /
    M2HRWalkR prove them), and its state only through frame hypotheses.  The rest is             's M2 at class SF0
    (M2Open, M2Frame, M2CallS, M2RunS, M2NoFl, M2Fin, M2FinR, M2Keep), restated over [m2_open_x]:
    - the open state through a call's entry frame, a walk's run, and the markers' own writes;
    - the tail after a break (the markers: M2HRTail; Z_FINISH: SwTailS at [set_insert = false]);
    - deflate_run / deflate_body / deflate from the open state, at every flush gzio passes;
    - the init state's header call, and the FINISH_STATE states through        's M1Tail with M2Close's closing facts.
    [m2_start_x] is M1Kit's start (the reset state is M1's init state).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold DeflateParams.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require Import SwLit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwPend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTail OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTailS OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Event OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G5Body OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitShell OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBody OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBytes OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gap7Strict OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRStrictSupply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREvSnap OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfFast OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import
  M1Session M1Fold M1Frame M1Trail M1Close M1After M1Status M1Calls M1Run M1Entry M1Init M1Hdr M1Keep M1Keep3
  M1Start M1ClsHR M1Kit M1Tail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import
  M2Ledger M2Reset M2Pend M2Bits M2Inv M2Frame M2Side M2Small M2CallS M2Keep M2Close
  M2HRFill M2HRTail M2HRRun M2HRWalkH M2KitHR.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Section KitK.
Variable CSt : DeflGeom -> Z -> Z -> (Z -> Prop) -> list Tok -> DSt -> Prop.
Variable X : Z.
Variable lp : nat -> Z -> DSt -> option BlockState * DSt.

Hypothesis H_disp : forall flush s, m1_cfg_x X (d_cfg s) ->
  dispatch flush s = match lp (ds_fuel s) flush s with
                     | (Some bs, s') => (bs, s')
                     | (None, s') => ds_tail flush false false s'
                     end.
(* D3 (a) (mmap-port): the class configuration's level, and the break's strstart *)
Hypothesis H_loop : forall g wrap slid Ins toks s f, GeomOk2 g (dg_w_bits g) (dg_hash_bits g) -> 0 < dg_level g ->
  CSt g wrap slid Ins toks s ->
  f <> Z_NO_FLUSH ->
  exists ob s' evs slid' Ins' toks',
    lp (ds_fuel s) f s = (ob, s')
    /\ CSt g wrap slid' Ins' toks' s' /\ WRun g wrap slid s evs slid' s'
    /\ d_cfg s' = d_cfg s /\ d_wrap s' = d_wrap s /\ d_status s' = d_status s
    /\ ((ob = None /\ ls_lookahead (d_ls s') = 0 /\ zs_in (d_strm s') = []
         /\ ls_strstart (d_ls s') < 2 * dg_w_size g)
        \/ (ob = Some NeedMore /\ zs_availout (d_strm s') = 0)).
Hypothesis H_loop_nf : forall g wrap slid Ins toks s, GeomOk2 g (dg_w_bits g) (dg_hash_bits g) -> 0 < dg_level g ->
  CSt g wrap slid Ins toks s ->
  exists s' evs slid' Ins' toks',
    lp (ds_fuel s) Z_NO_FLUSH s = (Some NeedMore, s')
    /\ CSt g wrap slid' Ins' toks' s' /\ WRun g wrap slid s evs slid' s'
    /\ d_cfg s' = d_cfg s /\ d_wrap s' = d_wrap s /\ d_status s' = d_status s.
Hypothesis H_facts : forall g wrap slid Ins toks s, CSt g wrap slid Ins toks s ->
  d_cfg s = g /\ d_wrap s = wrap /\ WinInv g slid (d_ls s) (d_strm s) /\ DfSide (d_ls s) /\ BsFloor g s
  /\ 0 <= zs_availout (d_strm s).
Hypothesis H_brk : forall g wrap slid Ins toks s, CSt g wrap slid Ins toks s -> ls_lookahead (d_ls s) = 0 ->
  DsInv g wrap slid Ins toks (ins_view s).
(* D3 (a) (mmap-port): at the empty queue, its three uses (huff's class state carries its literals-only queue) *)
Hypothesis H_mk : forall g wrap slid Ins s, DsInvP g wrap slid Ins [] s -> ls_insert (d_ls s) = 0 ->
  BsFloor g s -> DfSide (d_ls s) -> 0 <= zs_availout (d_strm s) -> Forall (WinOkTok (dg_max_dist g)) [] ->
  CSt g wrap slid Ins [] s.
Hypothesis H_ncr : forall g wrap slid Ins toks t extra ao, CSt g wrap slid Ins toks t ->
  Forall (fun b => 0 <= b < 256) extra -> 0 <= ao ->
  CSt g wrap slid Ins toks (next_call_rt t (zs_in (d_strm t) ++ extra) ao).
Hypothesis H_lf : forall g wrap slid Ins toks t f, CSt g wrap slid Ins toks t ->
  CSt g wrap slid Ins toks (setD_lastflush f t).
Hypothesis H_fp : forall g wrap slid Ins toks t, CSt g wrap slid Ins toks t ->
  CSt g wrap slid Ins toks (flush_pending t).
Hypothesis H_bw : forall g wrap slid Ins toks t b, CSt g wrap slid Ins toks t ->
  CSt g wrap slid Ins toks (setD_ts (set_bw b (d_ts t)) t).
(* D1b (mmap-port): the class state carries D2's window clause on its pending tokens *)
Hypothesis H_win : forall g wrap slid Ins toks s, CSt g wrap slid Ins toks s ->
  Forall (WinOkTok (dg_max_dist g)) toks.

Local Notation opn := (m2_open_x CSt X).
Local Notation ivx := (m2_inv_x CSt X).

(** ** 1. The witness form *)

Definition ow (wbits : Z) (t : DSt) (fed hdr : list Z) (its : list SItem) (slid : Z) (Ins : Z -> Prop)
  (toks : list Tok) : Prop :=
    m1_hdr_ok wbits hdr
    /\ d_status t = BUSY_STATE /\ d_wrap t = m1_wrap wbits
    /\ m1_evs_ok wbits (d_cfg t) (zs_done (d_strm t)) (item_evs its)
    /\ Forall (fun ev => fe_last ev = 0) (item_evs its)
    /\ EvChainI its (mkBW hdr 0 0) [] (ts_bw (d_ts t)) (zs_out (d_strm t))
    /\ ItTile (zs_done (d_strm t)) its 0 (slid + ls_blockstart (d_ls t))
    /\ CSt (d_cfg t) (m1_wrap wbits) slid Ins toks t
    /\ zs_done (d_strm t) ++ zs_in (d_strm t) = fed
    /\ m1_cfg_x X (d_cfg t) /\ DfSnap (d_ts t).

Lemma opn_of_w : forall wbits t fed hdr its slid Ins toks, ow wbits t fed hdr its slid Ins toks -> opn wbits t fed.
Proof. intros wbits t fed hdr its slid Ins toks H. exists hdr, its, slid, Ins, toks. exact H. Qed.

Lemma w_of_opn : forall wbits t fed, opn wbits t fed -> exists hdr its slid Ins toks, ow wbits t fed hdr its slid Ins toks.
Proof. intros wbits t fed H. exact H. Qed.

(** ** 2. Through a call's entry frame *)

Lemma ow_wf : forall wbits t fed hdr its slid Ins toks, ow wbits t fed hdr its slid Ins toks ->
  bw_wf (ts_bw (d_ts t)).
Proof using CSt X H_facts.
  intros wbits t fed hdr its slid Ins toks (Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg & Hsn).
  destruct (H_facts _ _ _ _ _ _ HI) as (_ & _ & HW & _).
  exact (chain_wfI _ _ _ _ _ _ _ (m1_evs_dec _ _ _ _ Hev) H0 (wi_bytes _ _ _ _ HW) HC (bw_wf_hdr hdr)).
Qed.

Lemma opn_ncr : forall wbits t fed extra ao, opn wbits t fed -> Forall (fun b => 0 <= b < 256) extra -> 0 <= ao ->
  opn wbits (next_call_rt t (zs_in (d_strm t) ++ extra) ao) (fed ++ extra).
Proof.
  intros wbits t fed extra ao (hdr & its & slid & Ins & toks & Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg
                                & Hsn) Hex Hao.
  exists hdr, its, slid, Ins, toks.
  split; [exact Hh|]. split; [exact Hst|]. split; [exact Hw|]. split; [exact Hev|]. split; [exact H0|].
  split; [exact HC|]. split; [exact HT|]. split; [exact (H_ncr _ _ _ _ _ _ _ ao HI Hex Hao)|].
  split; [cbn [next_call_rt setD_strm setZ_availout setZ_in d_strm zs_in zs_done]; rewrite app_assoc, Hfed;
          reflexivity|].
  split; [exact Hcfg | exact Hsn].
Qed.

Lemma opn_lastflush : forall wbits t fed f, opn wbits t fed -> opn wbits (setD_lastflush f t) fed.
Proof.
  intros wbits t fed f (hdr & its & slid & Ins & toks & Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg & Hsn).
  exists hdr, its, slid, Ins, toks.
  split; [exact Hh|]. split; [exact Hst|]. split; [exact Hw|]. split; [exact Hev|]. split; [exact H0|].
  split; [exact HC|]. split; [exact HT|]. split; [exact (H_lf _ _ _ _ _ _ f HI)|].
  split; [exact Hfed|]. split; [exact Hcfg | exact Hsn].
Qed.

Lemma opn_flush_pending : forall wbits t fed, opn wbits t fed -> opn wbits (flush_pending t) fed.
Proof.
  intros wbits t fed Ho. destruct (w_of_opn _ _ _ Ho) as (hdr & its & slid & Ins & toks & Hwo).
  pose proof (ow_wf _ _ _ _ _ _ _ _ Hwo) as Hwf.
  destruct Hwo as (Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg & Hsn).
  destruct (flush_pending_frame t) as (Els & Ecfg & Ewr & Estat & Ein & Edone & _).
  exists hdr, its, slid, Ins, toks.
  split; [exact Hh|]. split; [rewrite Estat; exact Hst|]. split; [rewrite Ewr; exact Hw|].
  split; [rewrite Ecfg, Edone; exact Hev|]. split; [exact H0|].
  split; [exact (EvChainI_post _ _ _ _ _ _ _ HC (flush_pending_bwo t Hwf))|].
  split; [rewrite Els, Edone; exact HT|]. split; [rewrite Ecfg; exact (H_fp _ _ _ _ _ _ HI)|].
  split; [rewrite Edone, Ein; exact Hfed|].
  split; [rewrite Ecfg; exact Hcfg|].
  unfold flush_pending, tr_flush_bits. cbv zeta. destruct (Z.eqb _ 0); exact Hsn.
Qed.

(** ** 3. A walk's run appends its events *)

Lemma ow_after : forall wbits s fed hdr its slid Ins toks s' evs' slid' Ins' toks',
  ow wbits s fed hdr its slid Ins toks ->
  CSt (d_cfg s) (m1_wrap wbits) slid' Ins' toks' s' ->
  WRun (d_cfg s) (m1_wrap wbits) slid s evs' slid' s' ->
  d_status s' = d_status s -> d_cfg s' = d_cfg s -> d_wrap s' = d_wrap s ->
  ow wbits s' fed hdr (its ++ map SEv evs') slid' Ins' toks'.
Proof.
  intros wbits s fed hdr its slid Ins toks s' evs' slid' Ins' toks'
         (Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg & Hsn) HI'
         (HO' & H0' & HCh' & Hdnx & Hcons & HT' & HS' & HWe' & HSp')
         Hst' Ecfg' Ewr'.
  pose proof Hcfg as (_ & Hlv & _).
  destruct (HS' ltac:(lia) Hsn) as (Hsn' & HSe).
  destruct Hdnx as (nd & Ednx).
  split; [exact Hh|]. split; [rewrite Hst'; exact Hst|]. split; [rewrite Ewr'; exact Hw|].
  split.
  { rewrite Ecfg', item_evs_app, item_evs_map. apply m1_evs_app.
    - rewrite Ednx. exact (m1_evs_ok_append _ _ _ _ _ Hev).
    - exact (m1_evs_new_x X _ _ _ _ Hcfg (m1_evs_bound _ _ _ _ Hev) HO' HSe HWe' HSp'). }
  split; [rewrite item_evs_app, item_evs_map; apply Forall_app; split; assumption|].
  split; [exact (EvChainI_app _ _ _ _ _ _ _ _ HC (chainS_items _ _ _ _ _ (evchain_S _ _ _ _ _ _ _ HCh')))|].
  split; [rewrite Ednx; exact (ittile_app _ _ _ _ _ _ (ittile_ext _ _ _ _ _ HT) (ittile_map _ _ _ _ HT'))|].
  split; [rewrite Ecfg'; exact HI'|].
  split; [rewrite Hcons; exact Hfed|].
  split; [rewrite Ecfg'; exact Hcfg | exact Hsn'].
Qed.

(** ** 4. The markers' own writes *)

Lemma ow_align : forall wbits t fed hdr its slid Ins toks,
  ow wbits t fed hdr its slid Ins toks ->
  ow wbits (setD_ts (tr_align (d_ts t)) t) fed hdr (its ++ [SAlign]) slid Ins toks.
Proof using CSt X H_bw.
  intros wbits t fed hdr its slid Ins toks (Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg & Hsn).
  rewrite (tr_align_set_bw (d_ts t)).
  split; [exact Hh|]. split; [exact Hst|]. split; [exact Hw|].
  split; [rewrite item_evs_app; cbn [item_evs]; rewrite app_nil_r; exact Hev|].
  split; [rewrite item_evs_app; cbn [item_evs]; rewrite app_nil_r; exact H0|].
  split; [rewrite <- (tr_align_set_bw (d_ts t)); exact (chain_align _ _ _ _ HC)|].
  split; [exact (ittile_align _ _ _ _ HT)|].
  split; [exact (H_bw _ _ _ _ _ _ _ HI)|].
  split; [exact Hfed|]. split; [exact Hcfg|].
  destruct Hsn as (HT0 & Ho & Hs). exact (conj (treeinv_setbw _ _ HT0) (conj Ho Hs)).
Qed.

Lemma ow_stored0 : forall wbits t fed hdr its slid Ins toks,
  ow wbits t fed hdr its slid Ins toks ->
  ow wbits (setD_ts (tr_stored_block [] 0 0 (d_ts t)) t) fed hdr (its ++ [SStored0]) slid Ins toks.
Proof using CSt X H_bw.
  intros wbits t fed hdr its slid Ins toks (Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg & Hsn).
  rewrite (tr_stored0_set_bw (d_ts t)).
  split; [exact Hh|]. split; [exact Hst|]. split; [exact Hw|].
  split; [rewrite item_evs_app; cbn [item_evs]; rewrite app_nil_r; exact Hev|].
  split; [rewrite item_evs_app; cbn [item_evs]; rewrite app_nil_r; exact H0|].
  split; [rewrite <- (tr_stored0_set_bw (d_ts t)); exact (chain_stored0 _ _ _ _ HC)|].
  split; [exact (ittile_stored0 _ _ _ _ HT)|].
  split; [exact (H_bw _ _ _ _ _ _ _ HI)|].
  split; [exact Hfed|]. split; [exact Hcfg|].
  destruct Hsn as (HT0 & Ho & Hs). exact (conj (treeinv_setbw _ _ HT0) (conj Ho Hs)).
Qed.


Lemma ow_full_reset : forall wbits t fed hdr its slid Ins,
  ow wbits t fed hdr its slid Ins [] -> DsInvP (d_cfg t) (m1_wrap wbits) slid Ins [] t ->
  ls_lookahead (d_ls t) = 0 -> ls_matchavail (d_ls t) = 0 ->
  ls_blockstart (d_ls t) = ls_strstart (d_ls t) ->
  ow wbits (setD_ls (full_reset (d_cfg t) (d_ls t)) t) fed hdr its
     (slid + ls_strstart (d_ls t)) (fun _ => False) [].
Proof using CSt X H_facts H_mk.
  intros wbits t fed hdr its slid Ins (Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg & Hsn) HP Hla Hma Hbs.
  destruct (H_facts _ _ _ _ _ _ HI) as (_ & _ & _ & HD & HB & Ha).
  pose proof (pend_full_reset _ _ _ _ _ HP Hla Hma) as HI'.
  split; [exact Hh|]. split; [exact Hst|]. split; [exact Hw|]. split; [exact Hev|]. split; [exact H0|].
  split; [exact HC|].
  split.
  { cbn [d_ls setD_ls full_reset setL_insert setL_blockstart setL_strstart clear_hash setL_head ls_blockstart].
    rewrite Z.add_0_r, <- Hbs. exact HT. }
  split.
  { apply H_mk.
    - exact (pend_of_dsinv _ _ _ _ _ _ HI').
    - exact (full_reset_insert _ _).
    - unfold BsFloor. cbn [d_ls setD_ls full_reset setL_insert setL_blockstart setL_strstart clear_hash setL_head
                           ls_blockstart]. intros Hb. lia.
    - unfold DfSide in *. cbn [d_ls setD_ls full_reset setL_insert setL_blockstart setL_strstart clear_hash
                                setL_head ls_matchavail ls_prevlen ls_matchlen]. exact HD.
    - exact Ha.
    - constructor. }
  split; [exact Hfed|]. split; [exact Hcfg | exact Hsn].
Qed.

Lemma marker_writes_x : forall wbits sb fed hdr its slid Ins f,
  ow wbits sb fed hdr its slid Ins [] -> DsInvP (d_cfg sb) (m1_wrap wbits) slid Ins [] sb ->
  ls_lookahead (d_ls sb) = 0 -> ls_matchavail (d_ls sb) = 0 ->
  ls_blockstart (d_ls sb) = ls_strstart (d_ls sb) -> mk_flush2 f ->
  opn wbits (marker_sc f sb) fed.
Proof.
  intros wbits sb fed hdr its slid Ins f Ho HP Hla Hma Hbs Hf.
  unfold marker_sc. destruct Hf as [-> | [-> | [-> | ->]]]; cbn [Z.eqb negb].
  - exact (opn_of_w _ _ _ _ _ _ _ _ (ow_align _ _ _ _ _ _ _ _ Ho)).
  - exact (opn_of_w _ _ _ _ _ _ _ _ (ow_stored0 _ _ _ _ _ _ _ _ Ho)).
  - cbv zeta. cbn [d_ls d_cfg setD_ts].
    replace (Z.eqb (ls_lookahead (clear_hash (d_cfg sb) (d_ls sb))) 0) with true
      by (unfold clear_hash; cbn [ls_lookahead setL_head]; rewrite Hla; reflexivity).
    pose proof (ow_stored0 _ _ _ _ _ _ _ _ Ho) as Ho2.
    assert (HP2 : DsInvP (d_cfg sb) (m1_wrap wbits) slid Ins []
                    (setD_ts (tr_stored_block [] 0 0 (d_ts sb)) sb)).
    { rewrite (tr_stored0_set_bw (d_ts sb)). exact (dsinvP_set_bw _ _ _ _ _ _ _ HP). }
    exact (opn_of_w _ _ _ _ _ _ _ _
             (ow_full_reset _ (setD_ts (tr_stored_block [] 0 0 (d_ts sb)) sb) _ _ _ _ _ Ho2 HP2 Hla Hma Hbs)).
  - exact (opn_of_w _ _ _ _ _ _ _ _ Ho).
Qed.

(** ** 5. The tails at a break *)

Lemma tail_ow_mk : forall wbits s fed hdr its slid Ins toks f,
  ow wbits s fed hdr its slid Ins toks -> ls_lookahead (d_ls s) = 0 ->
  ls_strstart (d_ls s) < 2 * dg_w_size (d_cfg s) -> f <> Z_FINISH ->
  exists evs bs s'',
    ds_tail f false false s = (bs, s'')
    /\ (bs = BlockDone \/ (bs = NeedMore /\ zs_availout (d_strm s'') = 0))
    /\ ow wbits s'' fed hdr (its ++ map SEv evs) slid Ins []
    /\ DsInvP (d_cfg s'') (m1_wrap wbits) slid Ins [] s''
    /\ ls_lookahead (d_ls s'') = 0 /\ ls_matchavail (d_ls s'') = 0
    /\ ls_blockstart (d_ls s'') = ls_strstart (d_ls s'').
Proof using CSt X H_facts H_brk H_mk H_win.
  intros wbits s fed hdr its slid Ins toks f Hwo Hla Hssw Hf.
  pose proof Hwo as (Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg & Hsn).
  pose proof Hcfg as (Hg & Hlv & _).
  destruct (H_facts _ _ _ _ _ _ HI) as (Ecfg & Ewr & HW & HD & HB & Ha).
  pose proof (H_brk _ _ _ _ _ _ HI Hla) as HDv.
  pose proof HD as (Hma & HSrest).
  destruct (ds_tail_marker_ff_w (d_cfg s) _ _ (m1_wrap wbits) slid Ins toks s f Hg HDv Hla Hma Ha Hf)
    as (evs & bs & s'' & Etail & Hbs & Hevs & Hch & Htl & Hinv & Hbs' & Hss' & Hla' & Hma' & Hdn & Hin & Hti & Havo'
        & Hst' & Hsnap & Epl & Eml & HWe).
  pose proof (ds_tail_ins0 f false s) as E0. rewrite Etail in E0. cbn [snd] in E0.
  pose proof (di_cfg _ _ _ _ _ _ (proj1 Hinv)) as Ecfg''. pose proof (di_wrap _ _ _ _ _ _ (proj1 Hinv)) as Ewr''.
  unfold ins_view in Ecfg'', Ewr''. cbn [d_cfg d_wrap setD_ls] in Ecfg'', Ewr''.
  pose proof (wi_ss _ _ _ _ HW) as Hss.
  exists evs, bs, s''.
  split; [exact Etail|]. split; [exact Hbs|].
  split.
  { apply (ow_after wbits s fed hdr its slid Ins toks s'' evs slid Ins [] Hwo).
    - apply H_mk; [exact Hinv | exact E0 | | | exact Havo' | constructor].
      + unfold BsFloor. intros Hneg. rewrite Hbs' in Hneg. lia.
      + unfold DfSide. rewrite Epl, Eml. split; [exact Hma' | exact HSrest].
    - split; [eapply Forall_impl; [|exact Hevs]; intros ev (He & _); exact He|].
      split; [eapply Forall_impl; [|exact Hevs]; intros ev (_ & Hl & _); exact Hl|].
      split; [exact Hch|].
      split; [exists []; rewrite app_nil_r; exact Hdn|].
      split; [rewrite Hdn, Hin; reflexivity|].
      split; [rewrite Hbs'; exact Htl|]. split; [exact Hsnap|].
      split; [exact (HWe (H_win _ _ _ _ _ _ HI)) | exact (M2Tail.spanok_tail _ _ _ _ _ Hevs (g2_u16 _ _ _ Hg) Hssw)].
    - exact Hst'.
    - congruence.
    - congruence. }
  split; [rewrite Ecfg''; exact Hinv|]. split; [exact Hla'|]. split; [exact Hma'|]. rewrite Hbs', Hss'. reflexivity.
Qed.

Lemma closing_after_x : forall wbits s fed hdr its slid Ins toks s' evf,
  ow wbits s fed hdr its slid Ins toks ->
  EvOk (d_cfg s) (m1_wrap wbits) (zs_done (d_strm s')) evf -> fe_last evf = 1 ->
  EvChain [evf] (ts_bw (d_ts s)) (zs_out (d_strm s)) (zs_availout (d_strm s))
          (ts_bw (d_ts s')) (zs_out (d_strm s')) (zs_availout (d_strm s')) ->
  zs_done (d_strm s') = zs_done (d_strm s) -> zs_in (d_strm s') = [] -> zs_in (d_strm s) = [] ->
  ls_lookahead (d_ls s') = 0 -> d_wrap s' = d_wrap s -> d_cfg s' = d_cfg s ->
  EvTile [evf] (slid + ls_blockstart (d_ls s)) (zlen (zs_done (d_strm s'))) ->
  CkInv (m1_wrap wbits) (d_strm s') -> zs_totalin (d_strm s') = zlen (zs_done (d_strm s')) ->
  DfSnap (d_ts (fe_s evf)) ->
  Forall (WinOkTok (dg_max_dist (d_cfg s))) (fe_toks evf) ->
  SpanOk evf ->
  m2_closing wbits (setD_status FINISH_STATE s') fed.
Proof.
  intros wbits s fed hdr its slid Ins toks s' evf Hopen HEv Hl1 HCh Ednf Hin' Hin Hla' Ewr' Ecfg' HT' Hck' Hti' HSn
         HWv HSpv.
  destruct Hopen as (Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg & Hsn).
  destruct (H_facts _ _ _ _ _ _ HI) as (_ & _ & HW & _).
  assert (Hdone : zs_done (d_strm s') = fed) by (rewrite Ednf, <- Hfed, Hin, app_nil_r; reflexivity).
  pose proof (wi_bytes _ _ _ _ HW) as Hbd.
  pose proof (wi_inbytes _ _ _ _ HW) as Hbi.
  exists hdr, its, evf.
  change (d_strm (setD_status FINISH_STATE s')) with (d_strm s').
  change (d_ls (setD_status FINISH_STATE s')) with (d_ls s').
  change (d_ts (setD_status FINISH_STATE s')) with (d_ts s').
  change (d_cfg (setD_status FINISH_STATE s')) with (d_cfg s').
  change (d_wrap (setD_status FINISH_STATE s')) with (d_wrap s').
  change (d_status (setD_status FINISH_STATE s')) with FINISH_STATE.
  split; [exact Hh|]. split; [reflexivity|]. split; [rewrite Ewr'; exact Hw|].
  split; [exact Hla'|]. split; [exact Hin'|]. split; [exact Hdone|].
  split; [rewrite Hti', Hdone; reflexivity|]. split; [exact Hck'|].
  split.
  { rewrite Ecfg', <- Hdone. apply m1_evs_app.
    - rewrite Ednf. exact Hev.
    - exact (m1_evs_new_x X _ _ _ _ Hcfg (m1_evs_bound _ _ _ _ Hev)
               ltac:(constructor; [exact HEv | constructor])
               ltac:(constructor; [exact HSn | constructor]) ltac:(constructor; [exact HWv | constructor])
               ltac:(constructor; [exact HSpv | constructor])). }
  split; [exact H0|]. split; [exact Hl1|].
  split; [exact (EvChainI_app _ _ _ _ _ _ _ _ HC (chainS_items _ _ _ _ _ (evchain_S _ _ _ _ _ _ _ HCh)))|].
  split; [rewrite <- Hdone; refine (ittile_app _ _ _ _ _ _ _ (ittile_map _ [evf] _ _ HT')); rewrite Ednf; exact HT|].
  split.
  { destruct (evchain_snoc_last [] evf _ _ _ _ _ _ HCh) as (Ebw & _ & _). rewrite Ebw, Hl1.
    apply flush_block_only_last_valid. destruct HEv as (Ec & _). rewrite Ec. destruct Hcfg as (_ & Hlv & _). lia. }
  rewrite <- Hfed. apply Forall_app. split; [exact Hbd | exact Hbi].
Qed.

(** D3 (a) (mmap-port): the tail          keeps strstart (the pending literal and the insert count only). *)
Lemma sw_tail_s2_si_ss : forall si s, ls_strstart (d_ls (sw_tail_s2_si si s)) = ls_strstart (d_ls s).
Proof.
  intros si s. unfold sw_tail_s2_si. cbv zeta.
  destruct (negb (Z.eqb (ls_matchavail (d_ls s)) 0)); reflexivity.
Qed.

Lemma tail_fin_x : forall wbits s fed hdr its slid Ins toks,
  ow wbits s fed hdr its slid Ins toks -> ls_lookahead (d_ls s) = 0 -> zs_in (d_strm s) = [] ->
  ls_strstart (d_ls s) < 2 * dg_w_size (d_cfg s) ->
  exists bs s'',
    ds_tail Z_FINISH false false s = (bs, s'')
    /\ ( (bs = FinishStarted /\ zs_availout (d_strm s'') = 0)
         \/ (bs = FinishDone /\ 1 <= zs_availout (d_strm s'') /\ bw_out (ts_bw (d_ts s'')) = []) )
    /\ m2_closing wbits (setD_status FINISH_STATE s'') fed.
Proof.
  intros wbits s fed hdr its slid Ins toks Hopen Hla Hin Hssw.
  pose proof Hopen as (Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg & Hsn).
  pose proof Hcfg as (Hg & Hlv & _).
  destruct (H_facts _ _ _ _ _ _ HI) as (Ecfg & Ewr & HW & HD & HB & Ha).
  pose proof (H_brk _ _ _ _ _ _ HI Hla) as HDv.
  assert (Hlav : ls_lookahead (d_ls (ins_view s)) = 0) by (unfold ins_view; cbn [d_ls setD_ls ls_lookahead setL_insert]; exact Hla).
  assert (Hmav : ls_matchavail (d_ls (ins_view s)) = 0)
    by (unfold ins_view; cbn [d_ls setD_ls ls_matchavail setL_insert]; exact (proj1 HD)).
  rewrite <- (ds_tail_ff_view Z_FINISH s), (ds_tail_epl_irrelevant Z_FINISH false (ins_view s) Hmav).
  destruct (ds_tail_finish_si false (d_cfg s) _ _ (m1_wrap wbits) slid Ins toks (ins_view s) Hg HDv Hlav
              ltac:(unfold ins_view; cbn [d_strm setD_ls]; exact Ha))
    as (ev & bs & s' & Etail & Hbs & HEvf & Hlastf & HChf & HTlf & Hcompf & Ednf & Einf & Etif & Havof & FKf
        & FWf & FCf & _ & HSnapt & _ & Efs & HWf).
  exists bs, s'. split; [exact Etail|].
  split; [destruct Hbs as [Hb | (Hb1 & Hb2)];
          [left; exact Hb | right; exact (conj Hb1 (conj Hb2 (evchain_fin_drained [] ev _ _ _ _ _ _ HChf Ha Hb2)))]|].
  assert (HSn : DfSnap (d_ts (fe_s ev))).
  { assert (Hsv : DfSnap (d_ts (ins_view s))) by exact Hsn.
    exact (proj2 (HSnapt ltac:(lia) Hsv)). }
  pose proof (wi_totin _ _ _ _ HW) as Hti0.
  unfold ins_view in HChf, HTlf, Hcompf, Ednf, Einf, Etif, FWf, FCf.
  cbn [d_ts d_strm d_ls d_cfg d_wrap setD_ls ls_blockstart ls_strstart setL_insert] in HChf, HTlf, Hcompf, Ednf, Einf,
    Etif, FWf, FCf.
  apply (closing_after_x wbits s fed hdr its slid Ins toks s' ev Hopen HEvf Hlastf HChf Ednf
           ltac:(rewrite Einf; exact Hin) Hin ltac:(rewrite (ds_tail_fin_la _ _ _ _ _ Etail); exact Hlav)
           FWf FCf).
  - rewrite Ednf. replace (zlen (zs_done (d_strm s))) with (slid + ls_strstart (d_ls s)) by exact Hcompf.
    exact HTlf.
  - exact FKf.
  - rewrite Etif, Ednf. exact Hti0.
  - exact HSn.
  - exact (HWf (H_win _ _ _ _ _ _ HI)).
  - apply (M2Tail.spanok_of_ss _ _ _ _ HEvf (g2_u16 _ _ _ Hg)). rewrite Efs, sw_tail_s2_si_ss. exact Hssw.
Qed.

(** ** 6. deflate_run from the open state *)

Lemma ret_x : forall wbits sb fed c t1, opn wbits sb fed ->
  DfRet Z_OK (if Z.eqb (zs_availout (d_strm sb)) 0 then setD_lastflush (-1) sb else sb) = DfRet c t1 ->
  opn wbits t1 fed /\ c = Z_OK.
Proof.
  intros wbits sb fed c t1 Ho E. injection E as <- <-. split; [|reflexivity].
  destruct (Z.eqb _ 0); [apply opn_lastflush|]; exact Ho.
Qed.

Lemma blockdone_x : forall wbits sc fed f c t1, opn wbits sc fed -> f <> Z_FINISH ->
  (let se := flush_pending sc in
   if Z.eqb (zs_availout (d_strm se)) 0 then DfRet Z_OK (setD_lastflush (-1) se)
   else if negb (Z.eqb f Z_FINISH) then DfRet Z_OK se
   else if Z.leb (d_wrap se) 0 then DfRet Z_STREAM_END se
   else deflate_trailer se) = DfRet c t1 ->
  opn wbits t1 fed /\ c = Z_OK.
Proof.
  intros wbits sc fed f c t1 Ho Hf E. cbv zeta in E.
  pose proof (opn_flush_pending _ _ _ Ho) as Ho'.
  destruct (Z.eqb (zs_availout (d_strm (flush_pending sc))) 0).
  - injection E as <- <-. split; [exact (opn_lastflush _ _ _ _ Ho') | reflexivity].
  - replace (Z.eqb f Z_FINISH) with false in E by (symmetry; apply Z.eqb_neq; exact Hf). cbn [negb] in E.
    injection E as <- <-. split; [exact Ho' | reflexivity].
Qed.

Theorem run_x : forall wbits s fed flush c t1,
  m1_wb_ok wbits -> opn wbits s fed -> m2_flush flush -> deflate_run flush s = DfRet c t1 ->
  ivx wbits t1 fed /\ (c = Z_STREAM_END -> m1_ended wbits t1 fed).
Proof.
  intros wbits s fed flush c t1 Hwb Ho Hfl Hrun.
  destruct (w_of_opn _ _ _ Ho) as (hdr & its & slid & Ins & toks & Hwo).
  pose proof Hwo as (Hh & Hst & Hwr & _ & _ & _ & _ & HI & _ & Hcfg & _).
  pose proof Hcfg as (Hg & Hlv & _).
  destruct (H_facts _ _ _ _ _ _ HI) as (_ & _ & _ & _ & _ & Havo).
  unfold deflate_run in Hrun. cbv zeta in Hrun.
  rewrite Hst in Hrun. change (Z.eqb BUSY_STATE FINISH_STATE) with false in Hrun. cbn [negb andb] in Hrun.
  rewrite (H_disp flush s Hcfg) in Hrun.
  destruct (m2f_cases _ Hfl) as [-> | [-> | Hm]].
  - (* Z_NO_FLUSH *)
    change (Z.eqb Z_NO_FLUSH Z_NO_FLUSH) with true in Hrun. cbn [negb andb] in Hrun. rewrite orb_false_r in Hrun.
    destruct (H_loop_nf _ _ _ _ _ s Hg ltac:(lia) HI) as (s' & evs & slid' & Ins' & toks' & Eloop & HI' & HR & Ec' & Ew' & Es').
    assert (Hcnd : negb (Z.eqb (zlen (zs_in (d_strm s))) 0) || negb (Z.eqb (ls_lookahead (d_ls s)) 0) = true
                   \/ negb (Z.eqb (zlen (zs_in (d_strm s))) 0) || negb (Z.eqb (ls_lookahead (d_ls s)) 0) = false)
      by (destruct (_ || _); [left | right]; reflexivity).
    destruct Hcnd as [Ec | Ec]; rewrite Ec in Hrun; cbv iota in Hrun.
    + rewrite Eloop in Hrun. cbv beta iota in Hrun.
      pose proof (ow_after wbits s fed hdr its slid Ins toks s' evs slid' Ins' toks' Hwo
                    HI' HR Es' Ec' Ew') as Hwo'.
      destruct (ret_x wbits s' fed c t1 (opn_of_w _ _ _ _ _ _ _ _ Hwo') Hrun) as (Ho' & ->).
      split; [split; [exact Hwb | right; left; exact Ho'] | intros E; discriminate E].
    + change (Z.eqb Z_NO_FLUSH Z_FINISH) with false in Hrun. cbn [negb] in Hrun. cbv iota in Hrun.
      injection Hrun as <- <-.
      split; [split; [exact Hwb | right; left; exact Ho] | intros E; discriminate E].
  - (* Z_FINISH *)
    change (Z.eqb Z_FINISH Z_NO_FLUSH) with false in Hrun. cbn [negb andb] in Hrun.
    rewrite orb_true_r in Hrun. cbv iota in Hrun.
    destruct (H_loop _ _ _ _ _ s Z_FINISH Hg ltac:(lia) HI ltac:(discriminate))
      as (ob & s' & evs & slid' & Ins' & toks' & Eloop & HI' & HR & Ec' & Ew' & Es' & Hend).
    rewrite Eloop in Hrun.
    pose proof (ow_after wbits s fed hdr its slid Ins toks s' evs slid' Ins' toks' Hwo
                  HI' HR Es' Ec' Ew') as Hwo'.
    destruct Hend as [(-> & Hla' & Hin' & Hss') | (-> & Havo0)].
    + cbv beta iota in Hrun.
      destruct (tail_fin_x wbits s' fed hdr (its ++ map SEv evs) slid' Ins' toks' Hwo' Hla' Hin'
                 ltac:(rewrite Ec'; exact Hss'))
        as (bs & s'' & Etail & Hbs & Hcl).
      rewrite Etail in Hrun.
      destruct Hbs as [(-> & _) | (-> & _ & Hdr)]; cbv beta iota zeta in Hrun.
      * exact (run_finstarted_ioc (m1_init_k X) opn m2_closing m2_closing_lastflush wbits s'' fed c t1 Hwb Hcl Hrun).
      * exact (run_findone_ioc (m1_init_k X) opn m2_closing m2c_shape m2_trailer_fin m2_closing_raw_fin wbits s'' fed c
                 t1 Hwb Hcl (fun _ => Hdr) Hrun).
    + cbv beta iota zeta in Hrun.
      destruct (ret_x wbits s' fed c t1 (opn_of_w _ _ _ _ _ _ _ _ Hwo') Hrun) as (Ho' & ->).
      split; [split; [exact Hwb | right; left; exact Ho'] | intros E; discriminate E].
  - (* a marker *)
    assert (Hf0 : flush <> Z_NO_FLUSH) by (destruct Hm as [->|[->|[->| ->]]]; discriminate).
    assert (Hf4 : flush <> Z_FINISH) by (destruct Hm as [->|[->|[->| ->]]]; discriminate).
    replace (negb (Z.eqb flush Z_NO_FLUSH)) with true in Hrun
      by (replace (Z.eqb flush Z_NO_FLUSH) with false by (symmetry; apply Z.eqb_neq; exact Hf0); reflexivity).
    rewrite orb_true_r in Hrun. cbv iota in Hrun.
    destruct (H_loop _ _ _ _ _ s flush Hg ltac:(lia) HI Hf0)
      as (ob & s' & evs & slid' & Ins' & toks' & Eloop & HI' & HR & Ec' & Ew' & Es' & Hend).
    rewrite Eloop in Hrun.
    pose proof (ow_after wbits s fed hdr its slid Ins toks s' evs slid' Ins' toks' Hwo
                  HI' HR Es' Ec' Ew') as Hwo'.
    destruct Hend as [(-> & Hla' & Hin' & Hss') | (-> & Havo0)].
    + cbv beta iota in Hrun.
      destruct (tail_ow_mk wbits s' fed hdr (its ++ map SEv evs) slid' Ins' toks' flush Hwo' Hla'
                 ltac:(rewrite Ec'; exact Hss') Hf4)
        as (evs2 & bs & s'' & Etail & Hbs & Hwo'' & HP'' & Hla'' & Hma'' & Hbs'').
      rewrite Etail in Hrun.
      destruct Hbs as [-> | (-> & Havo'')].
      * destruct (blockdone_x wbits (marker_sc flush s'') fed flush c t1
                    (marker_writes_x _ _ _ _ _ _ _ flush Hwo'' HP'' Hla'' Hma'' Hbs'' Hm) Hf4 Hrun) as (Ho' & ->).
        split; [split; [exact Hwb | right; left; exact Ho'] | intros E; discriminate E].
      * destruct (ret_x wbits s'' fed c t1 (opn_of_w _ _ _ _ _ _ _ _ Hwo'') Hrun) as (Ho' & ->).
        split; [split; [exact Hwb | right; left; exact Ho'] | intros E; discriminate E].
    + cbv beta iota zeta in Hrun.
      destruct (ret_x wbits s' fed c t1 (opn_of_w _ _ _ _ _ _ _ _ Hwo') Hrun) as (Ho' & ->).
      split; [split; [exact Hwb | right; left; exact Ho'] | intros E; discriminate E].
Qed.

(** ** 7. deflate_body and deflate() from the open state *)

Theorem body_x : forall wbits s fed flush c t1,
  m1_wb_ok wbits -> opn wbits s fed -> m2_flush flush -> deflate_body flush s = DfRet c t1 ->
  ivx wbits t1 fed /\ (c = Z_STREAM_END -> m1_ended wbits t1 fed).
Proof.
  intros wbits s fed flush c t1 Hwb Ho Hfl Hb.
  pose proof Ho as (hdr & its & slid & Ins & toks & Hh & Hst & _).
  assert (Eb : deflate_body flush s = deflate_run flush s).
  { unfold deflate_body. cbv zeta. rewrite Hst.
    replace (Z.eqb BUSY_STATE FINISH_STATE) with false by reflexivity.
    replace (Z.eqb BUSY_STATE INIT_STATE) with false by reflexivity.
    cbn [andb]. cbv iota. rewrite Hst.
    replace (Z.eqb BUSY_STATE INIT_STATE) with false by reflexivity.
    replace (Z.eqb BUSY_STATE GZIP_STATE) with false by reflexivity.
    reflexivity. }
  rewrite Eb in Hb.
  exact (run_x wbits s fed flush c t1 Hwb Ho Hfl Hb).
Qed.

Theorem keep_open_x : forall wbits t fed extra ao flush c t1, m1_wb_ok wbits -> opn wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> m2_flush flush ->
  deflate flush (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  ivx wbits t1 (fed ++ extra) /\ (c = Z_STREAM_END -> m1_ended wbits t1 (fed ++ extra)).
Proof.
  intros wbits t fed extra ao flush c t1 Hwb Ho Hex Hao Hfl Hd.
  pose proof (opn_ncr _ _ _ _ ao Ho Hex ltac:(lia)) as Ho0.
  set (t0 := next_call_rt t (zs_in (d_strm t) ++ extra) ao) in *.
  pose proof Ho0 as (hdr & its & slid & Ins & toks & Hh & Hst & _).
  assert (Hav : zs_availout (d_strm t0) = ao) by reflexivity.
  unfold deflate in Hd.
  replace (Z.ltb Z_BLOCK flush || Z.ltb flush 0) with false in Hd
    by (destruct Hfl as [->|[->|[->|[->|[->| ->]]]]]; reflexivity).
  rewrite Hst in Hd. replace (Z.eqb BUSY_STATE FINISH_STATE) with false in Hd by reflexivity.
  cbn [andb] in Hd.
  rewrite Hav in Hd. replace (Z.eqb ao 0) with false in Hd by (symmetry; apply Z.eqb_neq; lia).
  cbv zeta iota in Hd.
  pose proof (opn_lastflush _ _ _ flush Ho0) as Ho1.
  destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (setD_lastflush flush t0))))) 0)); cbv iota in Hd.
  - pose proof (opn_flush_pending _ _ _ Ho1) as Ho2.
    destruct (Z.eqb (zs_availout (d_strm (flush_pending (setD_lastflush flush t0)))) 0); cbv iota in Hd.
    + injection Hd as <- <-.
      split; [split; [exact Hwb | right; left; exact (opn_lastflush _ _ _ _ Ho2)] | intros E; discriminate E].
    + exact (body_x wbits _ _ flush c t1 Hwb Ho2 Hfl Hd).
  - destruct ((Z.eqb (zlen (zs_in (d_strm (setD_lastflush flush t0)))) 0)
              && (Z.leb (RANK flush) (RANK (d_lastflush t0))) && negb (Z.eqb flush Z_FINISH)); cbv iota in Hd.
    + injection Hd as <- <-.
      split; [split; [exact Hwb | right; left; exact Ho1] | intros E; discriminate E].
    + exact (body_x wbits _ _ flush c t1 Hwb Ho1 Hfl Hd).
Qed.

(** ** 8. The init state's call: the header, then the open state *)

Lemma hdr_open_x : forall wbits s1 hdr,
  m1_hdr_ok wbits hdr -> d_status s1 = BUSY_STATE -> d_wrap s1 = m1_wrap wbits ->
  zs_out (d_strm s1) = [] -> ts_bw (d_ts s1) = mkBW hdr 0 0 -> zs_done (d_strm s1) = [] ->
  DsInv (d_cfg s1) (m1_wrap wbits) 0 (fun _ => False) [] s1 -> m1_cfg_x X (d_cfg s1) ->
  m1_side_x (d_cfg s1) s1 -> 0 <= zs_availout (d_strm s1) -> dg_max_dist (d_cfg s1) <= 2 ^ m1_w wbits ->
  opn wbits (flush_pending s1) (zs_in (d_strm s1)).
Proof using CSt X H_mk.
  intros wbits s1 hdr Hh Hst Hw Hout Hbw Hdn HI Hcfg Hside Hav Hbnd.
  destruct (flush_pending_frame s1) as (Els & Ecfg & Ewr & Estat & Ein & Edone & _).
  assert (Hv1 : bw_valid (ts_bw (d_ts s1)) = 0) by (rewrite Hbw; reflexivity).
  destruct (flush_pending_cat s1 Hv1) as (Ecat & Hv2).
  pose proof (fp_bw0 s1 Hv1) as Hb2. rewrite Hbw in Hb2. cbn [bw_buf] in Hb2.
  rewrite Hbw, Hout in Ecat. cbn [bw_out app] in Ecat.
  pose proof (wi_ss _ _ _ _ (di_win _ _ _ _ _ _ HI)) as Hss.
  pose proof (wi_la _ _ _ _ (di_win _ _ _ _ _ _ HI)) as Hla.
  pose proof (wi_done _ _ _ _ (di_win _ _ _ _ _ _ HI)) as Hd. rewrite Hdn in Hd. change (zlen (@nil Z)) with 0 in Hd.
  pose proof (di_bb0 _ _ _ _ _ _ HI) as Hbb0. pose proof (di_bble _ _ _ _ _ _ HI) as Hbble.
  pose proof (di_ma _ _ _ _ _ _ HI) as Hma.
  pose proof (dsinv_flush_pending _ _ _ _ _ _ HI) as HI2.
  pose proof (cc_ins0 _ _ _ (di_chain _ _ _ _ _ _ HI2)) as E0.
  destruct (side_x_fp _ _ Hside) as (HB2 & HD2 & HS2).
  exists hdr, [], 0, (fun _ => False), [].
  split; [exact Hh|]. split; [rewrite Estat; exact Hst|]. split; [rewrite Ewr; exact Hw|].
  split; [rewrite Ecfg; exact (m1_evs_nil _ _ _ Hbnd)|]. split; [constructor|].
  split.
  { cbn [EvChainI]. split.
    - unfold bw_stream. rewrite Hv2. cbn [bw_valid bw_buf bw_out]. rewrite !zwrite_0, !app_nil_r.
      rewrite <- bytes_bits_app, Ecat. reflexivity.
    - split.
      + intros _. unfold bw_wf. rewrite Hv2, Hb2. change Buf_size with 16. change (2 ^ 0) with 1. lia.
      + intros Hb. rewrite Ecat. exact Hb. }
  split; [cbn [ItTile]; rewrite Els; destruct Hma as [E|E]; lia|].
  split.
  { rewrite Ecfg. apply H_mk.
    - exact (pend_of_dsinv _ _ _ _ _ _ HI2).
    - exact E0.
    - exact HB2.
    - exact HD2.
    - exact (flush_pending_avo_nonneg _ Hav).
    - constructor. }
  split; [rewrite Edone, Ein, Hdn; reflexivity|].
  split; [rewrite Ecfg; exact Hcfg | exact HS2].
Qed.

Lemma after_header_x : forall wbits s1 extra flush c t1, m1_wb_ok wbits ->
  opn wbits (flush_pending s1) ([] ++ extra) -> m2_flush flush ->
  (if negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending s1))))) 0)
   then DfRet Z_OK (setD_lastflush (-1) (flush_pending s1))
   else deflate_run flush (flush_pending s1)) = DfRet c t1 ->
  ivx wbits t1 ([] ++ extra) /\ (c = Z_STREAM_END -> m1_ended wbits t1 ([] ++ extra)).
Proof.
  intros wbits s1 extra flush c t1 Hw Ho Hfl Hb.
  revert Hb. destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending s1))))) 0)); intros Hb.
  - injection Hb as <- <-.
    split; [split; [exact Hw | right; left; exact (opn_lastflush _ _ _ _ Ho)] | intros E; discriminate E].
  - exact (run_x wbits _ _ flush c t1 Hw Ho Hfl Hb).
Qed.

Lemma keep_init_x : forall wbits t fed extra ao flush c t1, m1_wb_ok wbits -> m1_init_k X wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> m2_flush flush ->
  deflate flush (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  ivx wbits t1 (fed ++ extra) /\ (c = Z_STREAM_END -> m1_ended wbits t1 (fed ++ extra)).
Proof.
  intros wbits t fed extra ao flush c t1 Hw Hi Hex Hao Hfl H.
  destruct Hi as (Hst & Hwr & -> & Hin & Hdn & Hout & Hbw & HI & Hcfg & Hwb & Hside).
  pose proof Hcfg as (Hgeo & Hlv & _ & Hse).
  pose proof (m1_win_geom _ _ _ Hgeo Hwb) as Hbnd.
  pose proof (init_ss _ _ _ _ _ HI Hdn) as Hss.
  pose proof (dsinv_ncr _ _ _ _ _ t extra ao HI Hex) as HI0.
  set (t0 := next_call_rt t (zs_in (d_strm t) ++ extra) ao) in H, HI0.
  assert (Hav0 : 0 < zs_availout (d_strm t0)) by exact Hao.
  assert (Hst0' : d_status t0 <> FINISH_STATE).
  { change (d_status t <> FINISH_STATE). rewrite Hst. destruct (15 <? wbits); intros E; discriminate E. }
  assert (Hbw0 : bw_out (ts_bw (d_ts t0)) = []) by (change (bw_out (ts_bw (d_ts t)) = []); rewrite Hbw; reflexivity).
  assert (Ein0 : zs_in (d_strm t0) = [] ++ extra)
    by (change (zs_in (d_strm t) ++ extra = [] ++ extra); rewrite Hin; reflexivity).
  pose proof (dsinv_lastflush _ _ _ _ _ _ flush HI0) as HI1.
  pose proof (side_x_lastflush _ _ flush (side_x_ncr _ _ (zs_in (d_strm t) ++ extra) ao Hside)) as Hside1.
  destruct (deflate_entry_m2 flush t0 c t1 Hfl Hst0' Hav0 H) as [(Hne & _) | (_ & [(Hin0 & -> & ->) | Hb])].
  - exfalso. exact (Hne Hbw0).
  - split; [| intros E; discriminate E].
    split; [exact Hw|]. left.
    rewrite Ein0 in Hin0. cbn [app] in Hin0. subst extra.
    split; [exact Hst|]. split; [exact Hwr|]. split; [reflexivity|].
    split; [change (zs_in (d_strm t) ++ [] = []); rewrite Hin; reflexivity|].
    split; [exact Hdn|]. split; [exact Hout|]. split; [exact Hbw|].
    split; [exact HI1|]. split; [exact Hcfg|]. split; [exact Hwb | exact Hside1].
  - pose proof Hw as Hw3. destruct Hw3 as [Hz3 | [Hr3 | Hg3]].
    + (* zlib *)
      assert (Ew1 : m1_wrap wbits = 1) by (apply m1_wrap_z; lia). rewrite Ew1 in Hwr, HI1.
      replace (15 <? wbits) with false in Hst by (symmetry; apply Z.ltb_ge; lia). cbv iota in Hst.
      rewrite (body_init_z flush (setD_lastflush flush t0) Hst Hwr) in Hb.
      set (s0 := setD_lastflush flush t0) in Hb, HI1, Hside1.
      assert (Eh : zlib_header s0
                   = setD_status BUSY_STATE (setD_strm (setZ_adler (adler32_z 0 true []) (d_strm s0))
                       (setD_ts (putShortMSB (zhw (dg_w_bits (d_cfg s0)) (dg_level (d_cfg s0)) (dg_strategy (d_cfg s0))) (d_ts s0)) s0)))
        by exact (zlib_header_eqw s0 Hss).
      assert (Ecfg1 : d_cfg (zlib_header s0) = d_cfg t) by (rewrite Eh; reflexivity).
      assert (Ho1 : opn wbits (flush_pending (zlib_header s0)) ([] ++ extra)).
      { rewrite <- Ein0.
        change (zs_in (d_strm t0)) with (zs_in (d_strm (zlib_header s0))).
        apply (hdr_open_x wbits (zlib_header s0) (hdrzw (dg_w_bits (d_cfg t)) (dg_level (d_cfg t)) (dg_strategy (d_cfg t)))).
        - rewrite Hwb. apply hdrzw_ok; [lia | exact Hw | exact Hlv].
        - rewrite Eh. reflexivity.
        - rewrite Eh, Ew1. exact Hwr.
        - rewrite Eh. exact Hout.
        - rewrite Eh. apply hdrzw_bw. exact Hbw.
        - rewrite Eh. exact Hdn.
        - rewrite Ecfg1, Ew1. exact (dsinv_zlib_headerw _ _ _ _ _ HI1 Hdn Hss).
        - rewrite Ecfg1. exact Hcfg.
        - rewrite Ecfg1. exact (side_x_zlib_headerw _ _ Hside1 Hss).
        - rewrite Eh. exact (Z.lt_le_incl _ _ Hao).
        - rewrite Ecfg1. exact Hbnd. }
      exact (after_header_x wbits (zlib_header s0) extra flush c t1 Hw Ho1 Hfl Hb).
    + (* raw (D1 r7): no header; INIT_STATE becomes BUSY_STATE *)
      assert (Ew1 : m1_wrap wbits = 0) by (apply m1_wrap_r; lia). rewrite Ew1 in Hwr, HI1.
      replace (15 <? wbits) with false in Hst by (symmetry; apply Z.ltb_ge; lia). cbv iota in Hst.
      rewrite (body_init_r flush (setD_lastflush flush t0) Hst Hwr) in Hb.
      set (s0 := setD_lastflush flush t0) in Hb, HI1, Hside1.
      assert (Enop : flush_pending (setD_status BUSY_STATE s0) = setD_status BUSY_STATE s0)
        by (apply flush_pending_nop; [exact Hbw | exact (Z.lt_le_incl _ _ Hav0)]).
      assert (Ho1 : opn wbits (flush_pending (setD_status BUSY_STATE s0)) ([] ++ extra)).
      { rewrite <- Ein0.
        change (zs_in (d_strm t0)) with (zs_in (d_strm (setD_status BUSY_STATE s0))).
        apply (hdr_open_x wbits (setD_status BUSY_STATE s0) []).
        - apply hdr_ok_raw. lia.
        - reflexivity.
        - rewrite Ew1. exact Hwr.
        - exact Hout.
        - exact Hbw.
        - exact Hdn.
        - rewrite Ew1. exact (dsinv_setstatus _ _ _ _ _ _ BUSY_STATE HI1).
        - exact Hcfg.
        - exact (side_x_setstatus _ _ BUSY_STATE Hside1).
        - exact (Z.lt_le_incl _ _ Hao).
        - exact Hbnd. }
      refine (after_header_x wbits (setD_status BUSY_STATE s0) extra flush c t1 Hw Ho1 Hfl _).
      rewrite Enop. change (bw_out (ts_bw (d_ts (setD_status BUSY_STATE s0)))) with (bw_out (ts_bw (d_ts t))).
      rewrite Hbw. exact Hb.
    + (* gzip *)
      assert (Ew1 : m1_wrap wbits = 2) by (apply m1_wrap_g; lia). rewrite Ew1 in Hwr, HI1.
      replace (15 <? wbits) with true in Hst by (symmetry; apply Z.ltb_lt; lia). cbv iota in Hst.
      rewrite (body_init_g flush (setD_lastflush flush t0) Hst Hwr) in Hb.
      set (s0 := setD_lastflush flush t0) in Hb, HI1, Hside1.
      assert (Eh : gzip_header s0
                   = setD_status BUSY_STATE (setD_ts (gzts (dg_level (d_cfg s0)) (dg_strategy (d_cfg s0)) (d_ts s0))
                       (setD_strm (setZ_adler (crc32_z 0 true 0 []) (d_strm s0)) s0)))
        by exact (gzip_header_eq s0).
      assert (Ecfg1 : d_cfg (gzip_header s0) = d_cfg t) by (rewrite Eh; reflexivity).
      assert (Ho1 : opn wbits (flush_pending (gzip_header s0)) ([] ++ extra)).
      { rewrite <- Ein0.
        change (zs_in (d_strm t0)) with (zs_in (d_strm (gzip_header s0))).
        apply (hdr_open_x wbits (gzip_header s0) (hdrg (dg_level (d_cfg t)) (dg_strategy (d_cfg t)))).
        - apply hdrg_okw. lia.
        - rewrite Eh. reflexivity.
        - rewrite Eh, Ew1. exact Hwr.
        - rewrite Eh. exact Hout.
        - rewrite Eh. apply hdrg_bw. exact Hbw.
        - rewrite Eh. exact Hdn.
        - rewrite Ecfg1, Ew1. exact (dsinv_gzip_header _ _ _ _ _ HI1 Hdn).
        - rewrite Ecfg1. exact Hcfg.
        - rewrite Ecfg1. exact (side_x_gzip_header _ _ Hside1).
        - rewrite Eh. exact (Z.lt_le_incl _ _ Hao).
        - rewrite Ecfg1. exact Hbnd. }
      exact (after_header_x wbits (gzip_header s0) extra flush c t1 Hw Ho1 Hfl Hb).
Qed.

(** ** 9. The keep *)

Theorem m2_keep_x : M2_keep_x CSt X.
Proof using CSt X lp H_disp H_loop H_loop_nf H_facts H_brk H_mk H_ncr H_lf H_fp H_bw H_win.
  intros wbits t fed o c t1 Hinv Hok Hstep.
  destruct o as [extra ao flush | lv st]; [| destruct Hok].
  destruct Hok as (Hex & Hao & Hfl). cbn [rt_op_step op_fed] in Hstep |- *.
  destruct Hinv as (Hw & [Hi | [Ho | [Hc | [Hf | Hd]]]]).
  - exact (keep_init_x wbits t fed extra ao flush c t1 Hw Hi Hex Hao Hfl Hstep).
  - exact (keep_open_x wbits t fed extra ao flush c t1 Hw Ho Hex Hao Hfl Hstep).
  - exact (keep_tail_ioc (m1_init_k X) opn m2_closing m2c_shape m2_closing_ncr m2_closing_lastflush m2_closing_fp
             m2_trailer_fin m2_closing_raw_fin wbits t fed extra ao flush c t1 Hw (or_introl Hc) Hex Hao Hfl Hstep).
  - exact (keep_tail_ioc (m1_init_k X) opn m2_closing m2c_shape m2_closing_ncr m2_closing_lastflush m2_closing_fp
             m2_trailer_fin m2_closing_raw_fin wbits t fed extra ao flush c t1 Hw (or_intror (or_introl Hf)) Hex Hao Hfl Hstep).
  - exact (keep_tail_ioc (m1_init_k X) opn m2_closing m2c_shape m2_closing_ncr m2_closing_lastflush m2_closing_fp
             m2_trailer_fin m2_closing_raw_fin wbits t fed extra ao flush c t1 Hw (or_intror (or_intror Hd)) Hex Hao Hfl Hstep).
Qed.

End KitK.

(** ** 10. The start: M1Kit's reset state is M1's init state, which M2's invariant keeps as it is *)

Theorem m2_start_x : forall CSt X, M2_start_x CSt X.
Proof.
  intros CSt X level wbits strategy t0 Hc Hw Hnew.
  destruct (m1_start_k (fun _ _ _ _ _ _ => False) X level wbits strategy t0 Hc Hw Hnew)
    as (Hw' & [Hi | [Ho | [Hcl | [Hf | Hd]]]]).
  - split; [exact Hw' | left; exact Hi].
  - destruct Ho as (hdr & evs & slid & Ins & toks & _ & _ & _ & _ & _ & _ & _ & HF & _). destruct HF.
  - split; [exact Hw' | right; right; left; exact (m2_closing_of_m1 _ _ _ Hcl)].
  - split; [exact Hw' | right; right; right; left; exact Hf].
  - split; [exact Hw' | right; right; right; right; exact Hd].
Qed.
