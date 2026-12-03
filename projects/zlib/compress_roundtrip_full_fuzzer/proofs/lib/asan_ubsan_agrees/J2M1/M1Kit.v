(*         (J2-M1 rest classes,           ): M1's start and keep for ONE class kit (M1ClsHR), proved once and
   instantiated for huff and rle (M1FaceHR). The kit is the walk's invariant [DI] (DsInv up to what the walk leaves
   stale), the strategy [X], the compression function [fn] dispatch runs at X, and the walk's facts as hypotheses:
   [DI]'s projections and frames, the call at Z_NO_FLUSH ([K_nf]) and at Z_FINISH ([K_fin]), and status ([K_status]).
   The proofs are M1's SF0 ones (M1Frame / M1After / M1Run / M1Run2 / M1Init / M1Keep / M1Keep2 / M1Keep3 /
   M1Start) at one function and the fast walk's side facts. The FINISH_STATE states' keeps are M1Tail's, stated once
   over any init / open / closing predicates (here closing is M1Session's [m1_closing]). *)
From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold DeflateParams.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Event OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G5Body OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitShell OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBody OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBytes OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gap7Strict OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRStrictSupply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREvSnap OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import
  M1Session M1Fold M1Frame M1Trail M1Close M1After M1Status M1Run M1Entry M1Init M1Hdr M1Keep M1Keep3 M1Start
  M1ClsHR M1Tail.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The fast walk's side facts through the frames and the headers *)

Lemma side_x_ncr : forall g t inp ao, m1_side_x g t -> m1_side_x g (next_call_rt t inp ao).
Proof. intros g t inp ao H. exact H. Qed.

Lemma side_x_lastflush : forall g t f, m1_side_x g t -> m1_side_x g (setD_lastflush f t).
Proof. intros g t f H. exact H. Qed.

Lemma side_x_fp : forall g t, m1_side_x g t -> m1_side_x g (flush_pending t).
Proof.
  intros g t (HB & HD & (HTI & Hol & Hsl)).
  destruct (flush_pending_frame t) as (Els & _).
  destruct (statzero_flush_pending t (conj Hol Hsl)) as (Hol' & Hsl').
  unfold m1_side_x, BsFloor, DfSide in *. rewrite Els.
  exact (conj HB (conj HD (conj (treeinv_flush_pending t HTI) (conj Hol' Hsl')))).
Qed.

Lemma side_x_zlib_header : forall g s, m1_side_x g s ->
  dg_w_bits (d_cfg s) = 15 -> ls_strstart (d_ls s) = 0 -> m1_side_x g (zlib_header s).
Proof.
  intros g s (HB & HD & (HTI & Hol & Hsl)) Hw Hss. rewrite (zlib_header_eq s Hw Hss).
  exact (conj HB (conj HD (conj (treeinv_setbw _ _ HTI) (conj Hol Hsl)))).
Qed.

(* D1 r7: at every window *)
Lemma side_x_zlib_headerw : forall g s, m1_side_x g s -> ls_strstart (d_ls s) = 0 -> m1_side_x g (zlib_header s).
Proof.
  intros g s (HB & HD & (HTI & Hol & Hsl)) Hss. rewrite (zlib_header_eqw s Hss).
  exact (conj HB (conj HD (conj (treeinv_setbw _ _ HTI) (conj Hol Hsl)))).
Qed.

Lemma side_x_setstatus : forall g s v, m1_side_x g s -> m1_side_x g (setD_status v s).
Proof. intros g s v H. exact H. Qed.

Lemma side_x_gzip_header : forall g s, m1_side_x g s -> m1_side_x g (gzip_header s).
Proof.
  intros g s (HB & HD & (HTI & Hol & Hsl)). rewrite (gzip_header_eq s).
  set (st := dg_strategy (d_cfg s)).
  assert (Etl : forall ts, ZRTreeInv ts -> ZRTreeInv (gzts (dg_level (d_cfg s)) st ts)).
  { intros ts H. unfold gzts, put_byte. repeat apply treeinv_setbw. exact H. }
  assert (Ezs : forall ts, ts_optlen ts = 0 /\ ts_statlen ts = 0 ->
                ts_optlen (gzts (dg_level (d_cfg s)) st ts) = 0
                /\ ts_statlen (gzts (dg_level (d_cfg s)) st ts) = 0).
  { intros ts H. unfold gzts, put_byte. repeat apply statzero_setbw. exact H. }
  exact (conj HB (conj HD (conj (Etl _ HTI) (Ezs _ (conj Hol Hsl))))).
Qed.

(** ** 2. The kit *)

Section Kit.
Variable DI : DeflGeom -> Z -> Z -> (Z -> Prop) -> list Tok -> DSt -> Prop.
Variable X : Z.
Variable fn : Z -> DSt -> BlockState * DSt.

Hypothesis K_disp : forall flush s, m1_cfg_x X (d_cfg s) -> dispatch flush s = fn flush s.
Hypothesis K_cfg : forall g wrap slid Ins toks s, DI g wrap slid Ins toks s -> d_cfg s = g.
Hypothesis K_wrap : forall g wrap slid Ins toks s, DI g wrap slid Ins toks s -> d_wrap s = wrap.
Hypothesis K_win : forall g wrap slid Ins toks s, DI g wrap slid Ins toks s -> WinInv g slid (d_ls s) (d_strm s).
(* D3 (a) (mmap-port): at the empty queue, its one use (the first open state) *)
Hypothesis K_of : forall g wrap slid Ins s, DsInv g wrap slid Ins [] s -> DI g wrap slid Ins [] s.
Hypothesis K_ncr : forall g wrap slid Ins toks t extra ao,
  DI g wrap slid Ins toks t -> Forall (fun b => 0 <= b < 256) extra ->
  DI g wrap slid Ins toks (next_call_rt t (zs_in (d_strm t) ++ extra) ao).
Hypothesis K_lf : forall g wrap slid Ins toks t f,
  DI g wrap slid Ins toks t -> DI g wrap slid Ins toks (setD_lastflush f t).
Hypothesis K_fp : forall g wrap slid Ins toks s,
  DI g wrap slid Ins toks s -> DI g wrap slid Ins toks (flush_pending s).
Hypothesis K_status : forall f s bs s', fn f s = (bs, s') -> d_status s' = d_status s.
Hypothesis K_nf : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DI g wrap slid Ins toks s ->
  BsFloor g s ->
  DfSide (d_ls s) ->
  0 <= zs_availout (d_strm s) ->
  exists s' evs slid' Ins' toks',
    fn Z_NO_FLUSH s = (NeedMore, s')
    /\ DI g wrap slid' Ins' toks' s' /\ DfSide (d_ls s') /\ BsFloor g s'
    /\ Forall (EvOk g wrap (zs_done (d_strm s'))) evs
    /\ Forall (fun ev => fe_last ev = 0) evs
    /\ EvChain evs (ts_bw (d_ts s)) (zs_out (d_strm s)) (zs_availout (d_strm s))
                   (ts_bw (d_ts s')) (zs_out (d_strm s')) (zs_availout (d_strm s'))
    /\ (exists nd, zs_done (d_strm s') = zs_done (d_strm s) ++ nd)
    /\ zs_done (d_strm s') ++ zs_in (d_strm s') = zs_done (d_strm s) ++ zs_in (d_strm s)
    /\ EvTile evs (slid + ls_blockstart (d_ls s)) (slid' + ls_blockstart (d_ls s'))
    /\ 0 <= zs_availout (d_strm s')
    /\ (0 < dg_level g -> DfSnap (d_ts s) -> DfSnap (d_ts s') /\ Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs)
    /\ (Forall (WinOkTok (dg_max_dist g)) toks ->
        Forall (WinOkTok (dg_max_dist g)) toks'
        /\ Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs)
    (* D3 (a) (mmap-port) *)
    /\ (0 < dg_level g -> Forall SpanOk evs).
Hypothesis K_fin : forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DI g wrap slid Ins toks s ->
  BsFloor g s ->
  DfSide (d_ls s) ->
  0 <= zs_availout (d_strm s) ->
  exists bs s' evs,
    fn Z_FINISH s = (bs, s')
    /\ Forall (EvOk g wrap (zs_done (d_strm s'))) evs
    /\ EvChain evs (ts_bw (d_ts s)) (zs_out (d_strm s)) (zs_availout (d_strm s))
                   (ts_bw (d_ts s')) (zs_out (d_strm s')) (zs_availout (d_strm s'))
    /\ zs_done (d_strm s') ++ zs_in (d_strm s') = zs_done (d_strm s) ++ zs_in (d_strm s)
    /\ (exists nd, zs_done (d_strm s') = zs_done (d_strm s) ++ nd)
    /\ d_wrap s' = d_wrap s /\ d_cfg s' = d_cfg s
    (* D3 (a) (mmap-port) *)
    /\ (0 < dg_level g -> Forall SpanOk evs)
    /\ ( (exists evs0 evf,
            evs = evs0 ++ [evf]
            /\ Forall (fun e => fe_last e = 0) evs0 /\ fe_last evf = 1
            /\ EvTile evs (slid + ls_blockstart (d_ls s)) (zlen (zs_done (d_strm s')))
            /\ zs_in (d_strm s') = [] /\ ls_lookahead (d_ls s') = 0
            /\ CkInv wrap (d_strm s') /\ zs_totalin (d_strm s') = zlen (zs_done (d_strm s'))
            /\ ( (bs = FinishStarted /\ zs_availout (d_strm s') = 0)
               \/ (bs = FinishDone /\ 1 <= zs_availout (d_strm s')) )
            /\ (0 < dg_level g -> DfSnap (d_ts s) -> Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs)
            /\ (Forall (WinOkTok (dg_max_dist g)) toks ->
                Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs))
       \/ (exists slid' Ins' toks',
            bs = NeedMore /\ zs_availout (d_strm s') = 0
            /\ Forall (fun e => fe_last e = 0) evs
            /\ DI g wrap slid' Ins' toks' s' /\ DfSide (d_ls s') /\ BsFloor g s'
            /\ EvTile evs (slid + ls_blockstart (d_ls s)) (slid' + ls_blockstart (d_ls s'))
            /\ (0 < dg_level g -> DfSnap (d_ts s) ->
                DfSnap (d_ts s') /\ Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs)
            /\ (Forall (WinOkTok (dg_max_dist g)) toks ->
                Forall (WinOkTok (dg_max_dist g)) toks'
                /\ Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs)) ).

Local Notation opn := (m1_open_k DI X).
Local Notation ini := (m1_init_k X).
Local Notation ivk := (m1_inv_k DI X).

(** the kit's invariant is M1Tail's at M1Session's closing state *)
Lemma inv_of_ioc : forall wbits t fed, inv_ioc ini opn m1_closing wbits t fed -> ivk wbits t fed.
Proof. intros wbits t fed H. exact H. Qed.

(** *** The opn state through the frames *)

Lemma open_k_wf : forall wbits t fed, opn wbits t fed -> bw_wf (ts_bw (d_ts t)).
Proof.
  intros wbits t fed (hdr & evs & slid & Ins & toks & Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg & Hside).
  pose proof (wi_bytes _ _ _ _ (K_win _ _ _ _ _ _ HI)) as Hby.
  destruct (chain_bitsS _ _ _ _ _ _ _ (m1_evs_dec _ _ _ _ Hev) H0 Hby HC (bw_wf_hdr hdr)) as (deltas & _ & Hwf).
  exact Hwf.
Qed.

Lemma open_k_ncr : forall wbits t fed extra ao, opn wbits t fed -> Forall (fun b => 0 <= b < 256) extra ->
  opn wbits (next_call_rt t (zs_in (d_strm t) ++ extra) ao) (fed ++ extra).
Proof.
  intros wbits t fed extra ao (hdr & evs & slid & Ins & toks & Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg
                                & Hside & Hwt) Hex.
  exists hdr, evs, slid, Ins, toks.
  split; [exact Hh|]. split; [exact Hst|]. split; [exact Hw|]. split; [exact Hev|]. split; [exact H0|].
  split; [exact HC|]. split; [exact HT|]. split; [exact (K_ncr _ _ _ _ _ _ _ ao HI Hex)|].
  split; [cbn [next_call_rt setD_strm setZ_availout setZ_in d_strm zs_in zs_done]; rewrite app_assoc, Hfed;
          reflexivity|].
  split; [exact Hcfg|]. split; [exact (side_x_ncr _ _ _ _ Hside) | exact Hwt].
Qed.

Lemma open_k_lastflush : forall wbits t fed f, opn wbits t fed -> opn wbits (setD_lastflush f t) fed.
Proof.
  intros wbits t fed f (hdr & evs & slid & Ins & toks & Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg
                        & Hside & Hwt).
  exists hdr, evs, slid, Ins, toks.
  split; [exact Hh|]. split; [exact Hst|]. split; [exact Hw|]. split; [exact Hev|]. split; [exact H0|].
  split; [exact HC|]. split; [exact HT|]. split; [exact (K_lf _ _ _ _ _ _ f HI)|].
  split; [exact Hfed|]. split; [exact Hcfg|]. split; [exact (side_x_lastflush _ _ _ Hside) | exact Hwt].
Qed.

Lemma open_k_flush_pending : forall wbits t fed, opn wbits t fed -> opn wbits (flush_pending t) fed.
Proof.
  intros wbits t fed Ho. pose proof (open_k_wf _ _ _ Ho) as Hwf.
  destruct Ho as (hdr & evs & slid & Ins & toks & Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg & Hside
                  & Hwt).
  destruct (flush_pending_frame t) as (Els & Ecfg & Ewr & Estat & Ein & Edone & _).
  exists hdr, evs, slid, Ins, toks.
  split; [exact Hh|]. split; [rewrite Estat; exact Hst|]. split; [rewrite Ewr; exact Hw|].
  split; [rewrite Ecfg, Edone; exact Hev|]. split; [exact H0|].
  split; [exact (evchainS_ext _ _ _ _ _ _ _ HC (flush_pending_bwo t Hwf))|].
  split; [rewrite Els; exact HT|]. split; [rewrite Ecfg; exact (K_fp _ _ _ _ _ _ HI)|].
  split; [rewrite Edone, Ein; exact Hfed|].
  split; [rewrite Ecfg; exact Hcfg|]. split; [rewrite Ecfg; exact (side_x_fp _ _ Hside) | rewrite Ecfg; exact Hwt].
Qed.

(** *** After a call *)

Lemma m1_evs_new_x : forall wbits g done evs, m1_cfg_x X g -> dg_max_dist g <= 2 ^ m1_w wbits ->
  Forall (EvOk g (m1_wrap wbits) done) evs -> Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs ->
  Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs ->
  (* D3 (a) (mmap-port) *)
  Forall SpanOk evs ->
  m1_evs_ok wbits g done evs.
Proof.
  intros wbits g done evs (Hgeo & Hlv & Hst & Hse) Hb HO HS HW HSpk.
  split; [exact Hb|].
  apply Forall_forall. intros ev Hin. cbv beta.
  pose proof (proj1 (Forall_forall _ _) HO ev Hin) as HE.
  pose proof (proj1 (Forall_forall _ _) HS ev Hin) as Hsn.
  pose proof (proj1 (Forall_forall _ _) HW ev Hin) as Hwn.
  pose proof HE as (Ecfg & _).
  pose proof (proj1 (Forall_forall _ _) HSpk ev Hin) as Hspn.
  destruct (ev_dec_of_sp g (m1_wrap wbits) done ev HE ltac:(lia) Hspn Hsn) as (HSp & HD).
  rewrite Ecfg. split; [exact HE|]. split; [apply dg_frame_refl|]. split; [lia|]. split; [exact HSp|].
  split; [exact HD | exact Hwn].
Qed.

Lemma open_k_after : forall wbits s fed hdr evs slid Ins toks s' evs' slid' Ins' toks',
  m1_hdr_ok wbits hdr -> d_status s = BUSY_STATE -> d_wrap s = m1_wrap wbits ->
  m1_evs_ok wbits (d_cfg s) (zs_done (d_strm s)) evs -> Forall (fun ev => fe_last ev = 0) evs ->
  EvChainS evs (mkBW hdr 0 0) [] (ts_bw (d_ts s)) (zs_out (d_strm s)) ->
  EvTile evs 0 (slid + ls_blockstart (d_ls s)) ->
  DI (d_cfg s) (m1_wrap wbits) slid Ins toks s ->
  zs_done (d_strm s) ++ zs_in (d_strm s) = fed ->
  m1_cfg_x X (d_cfg s) ->
  DI (d_cfg s) (m1_wrap wbits) slid' Ins' toks' s' ->
  Forall (EvOk (d_cfg s) (m1_wrap wbits) (zs_done (d_strm s'))) evs' ->
  Forall (fun ev => fe_last ev = 0) evs' ->
  EvChain evs' (ts_bw (d_ts s)) (zs_out (d_strm s)) (zs_availout (d_strm s))
               (ts_bw (d_ts s')) (zs_out (d_strm s')) (zs_availout (d_strm s')) ->
  (exists nd, zs_done (d_strm s') = zs_done (d_strm s) ++ nd) ->
  zs_done (d_strm s') ++ zs_in (d_strm s') = zs_done (d_strm s) ++ zs_in (d_strm s) ->
  EvTile evs' (slid + ls_blockstart (d_ls s)) (slid' + ls_blockstart (d_ls s')) ->
  Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs' ->
  Forall (fun ev => Forall (WinOkTok (dg_max_dist (d_cfg s))) (fe_toks ev)) evs' ->
  Forall SpanOk evs' ->
  m1_side_x (d_cfg s) s' ->
  Forall (WinOkTok (dg_max_dist (d_cfg s))) toks' ->
  d_status s' = d_status s ->
  opn wbits s' fed.
Proof.
  intros wbits s fed hdr evs slid Ins toks s' evs' slid' Ins' toks'
         Hh Hst Hw Hev H0 HC HT HI Hfed Hcfg HI' HO' H0' HCh' Hdnx Hcons HT' HS' HW' HSp' Hside' Hwt' Hst'.
  pose proof (K_cfg _ _ _ _ _ _ HI') as Ecfg'. pose proof (K_wrap _ _ _ _ _ _ HI') as Ewr'.
  destruct Hdnx as (nd & Ednx).
  exists hdr, (evs ++ evs'), slid', Ins', toks'.
  split; [exact Hh|]. split; [rewrite Hst'; exact Hst|]. split; [exact Ewr'|].
  split.
  { rewrite Ecfg'. apply m1_evs_app.
    - rewrite Ednx. exact (m1_evs_ok_append _ _ _ _ _ Hev).
    - exact (m1_evs_new_x _ _ _ _ Hcfg (m1_evs_bound _ _ _ _ Hev) HO' HS' HW' HSp'). }
  split; [apply Forall_app; split; assumption|].
  split; [exact (evchainS_app _ _ _ _ _ _ _ _ HC (evchain_S _ _ _ _ _ _ _ HCh'))|].
  split; [exact (evtile_app _ _ _ _ _ HT HT')|].
  split; [rewrite Ecfg'; exact HI'|].
  split; [rewrite Hcons; exact Hfed|].
  split; [rewrite Ecfg'; exact Hcfg|]. split; [rewrite Ecfg'; exact Hside' | rewrite Ecfg'; exact Hwt'].
Qed.

Lemma closing_k_after : forall wbits s fed hdr evs slid Ins toks s' evs0 evf,
  m1_hdr_ok wbits hdr -> d_wrap s = m1_wrap wbits ->
  m1_evs_ok wbits (d_cfg s) (zs_done (d_strm s)) evs -> Forall (fun ev => fe_last ev = 0) evs ->
  EvChainS evs (mkBW hdr 0 0) [] (ts_bw (d_ts s)) (zs_out (d_strm s)) ->
  EvTile evs 0 (slid + ls_blockstart (d_ls s)) ->
  DI (d_cfg s) (m1_wrap wbits) slid Ins toks s ->
  zs_done (d_strm s) ++ zs_in (d_strm s) = fed ->
  m1_cfg_x X (d_cfg s) ->
  Forall (EvOk (d_cfg s) (m1_wrap wbits) (zs_done (d_strm s'))) (evs0 ++ [evf]) ->
  EvChain (evs0 ++ [evf]) (ts_bw (d_ts s)) (zs_out (d_strm s)) (zs_availout (d_strm s))
          (ts_bw (d_ts s')) (zs_out (d_strm s')) (zs_availout (d_strm s')) ->
  zs_done (d_strm s') ++ zs_in (d_strm s') = zs_done (d_strm s) ++ zs_in (d_strm s) ->
  (exists nd, zs_done (d_strm s') = zs_done (d_strm s) ++ nd) ->
  d_wrap s' = d_wrap s -> d_cfg s' = d_cfg s ->
  Forall (fun e => fe_last e = 0) evs0 -> fe_last evf = 1 ->
  EvTile (evs0 ++ [evf]) (slid + ls_blockstart (d_ls s)) (zlen (zs_done (d_strm s'))) ->
  zs_in (d_strm s') = [] -> ls_lookahead (d_ls s') = 0 ->
  CkInv (m1_wrap wbits) (d_strm s') -> zs_totalin (d_strm s') = zlen (zs_done (d_strm s')) ->
  Forall (fun ev => DfSnap (d_ts (fe_s ev))) (evs0 ++ [evf]) ->
  Forall (fun ev => Forall (WinOkTok (dg_max_dist (d_cfg s))) (fe_toks ev)) (evs0 ++ [evf]) ->
  Forall SpanOk (evs0 ++ [evf]) ->
  m1_closing wbits (setD_status FINISH_STATE s') fed.
Proof.
  intros wbits s fed hdr evs slid Ins toks s' evs0 evf
         Hh Hw Hev H0 HC HT HI Hfed Hcfg HO' HCh' Hcons Hdnx Ewr' Ecfg' H0s Hl1 HT' Hin' Hla' Hck' Hti' HS' HW' HSp'.
  assert (Hdone : zs_done (d_strm s') = fed) by (rewrite <- Hfed, <- Hcons, Hin', app_nil_r; reflexivity).
  destruct Hdnx as (nd & Ednx).
  pose proof (wi_bytes _ _ _ _ (K_win _ _ _ _ _ _ HI)) as Hbd.
  pose proof (wi_inbytes _ _ _ _ (K_win _ _ _ _ _ _ HI)) as Hbi.
  exists hdr, (evs ++ evs0), evf.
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
  { rewrite Ecfg', <- Hdone, <- app_assoc. apply m1_evs_app.
    - rewrite Ednx. exact (m1_evs_ok_append _ _ _ _ _ Hev).
    - exact (m1_evs_new_x _ _ _ _ Hcfg (m1_evs_bound _ _ _ _ Hev) HO' HS' HW' HSp'). }
  split; [apply Forall_app; split; assumption|]. split; [exact Hl1|].
  split; [rewrite <- app_assoc; exact (evchainS_app _ _ _ _ _ _ _ _ HC (evchain_S _ _ _ _ _ _ _ HCh'))|].
  split; [rewrite <- app_assoc, <- Hdone; exact (evtile_app _ _ _ _ _ HT HT')|].
  split.
  { destruct (evchain_snoc_last _ _ _ _ _ _ _ _ HCh') as (Ebw & _ & _). rewrite Ebw, Hl1.
    apply flush_block_only_last_valid.
    pose proof (proj1 (Forall_forall _ _) HO' evf ltac:(apply in_or_app; right; left; reflexivity)) as (Ec & _).
    rewrite Ec. destruct Hcfg as (_ & Hlv & _). lia. }
  rewrite <- Hfed. apply Forall_app. split; assumption.
Qed.

(** *** The run from an opn state *)

Lemma run_needmore_k : forall wbits s' fed c t1, m1_wb_ok wbits -> opn wbits s' fed ->
  DfRet Z_OK (if Z.eqb (zs_availout (d_strm s')) 0 then setD_lastflush (-1) s' else s') = DfRet c t1 ->
  ivk wbits t1 fed /\ (c = Z_STREAM_END -> m1_ended wbits t1 fed).
Proof.
  intros wbits s' fed c t1 Hw Ho H. injection H as <- <-.
  split; [| intros E; exfalso; exact (ok_not_end E)].
  split; [exact Hw|]. right; left.
  destruct (Z.eqb (zs_availout (d_strm s')) 0); [apply open_k_lastflush|]; exact Ho.
Qed.

Theorem run_open_k : forall wbits s fed flush c t1,
  m1_wb_ok wbits -> opn wbits s fed -> 0 <= zs_availout (d_strm s) ->
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) -> deflate_run flush s = DfRet c t1 ->
  ivk wbits t1 fed /\ (c = Z_STREAM_END -> m1_ended wbits t1 fed).
Proof.
  intros wbits s fed flush c t1 Hw Ho Havo Hfl Hrun.
  pose proof Ho as Ho0.
  destruct Ho as (hdr & evs & slid & Ins & toks & Hh & Hst & Hwr & Hev & H0 & HC & HT & HI & Hfed & Hcfg & Hside
                  & Hwt).
  pose proof Hcfg as (Hgeo & Hlv & _ & Hse).
  destruct Hside as (HBsf & HDfS & HSn).
  assert (Hlv0 : 0 < dg_level (d_cfg s)) by lia.
  unfold deflate_run in Hrun. cbv zeta in Hrun.
  rewrite (K_disp flush s Hcfg) in Hrun.
  rewrite Hst in Hrun. change (Z.eqb BUSY_STATE FINISH_STATE) with false in Hrun.
  destruct Hfl as [-> | ->].
  - change (Z.eqb Z_NO_FLUSH Z_NO_FLUSH) with true in Hrun. cbn [negb andb] in Hrun.
    rewrite orb_false_r in Hrun. revert Hrun.
    destruct (negb (Z.eqb (zlen (zs_in (d_strm s))) 0) || negb (Z.eqb (ls_lookahead (d_ls s)) 0)) eqn:Ecnd;
      intros Hrun; cbv iota in Hrun.
    + destruct (K_nf (d_cfg s) _ _ (m1_wrap wbits) slid Ins toks s Hgeo HI HBsf HDfS Havo)
        as (s' & evs' & slid' & Ins' & toks' & Ef & HI' & HSide' & HBsf' & HO' & H0' & HCh' & Hdnx & Hcons & HT'
            & Havo' & HSn' & HWn' & HSpC).
      rewrite Ef in Hrun. cbv iota in Hrun.
      destruct (HSn' Hlv0 HSn) as (HSns' & HSevs).
      destruct (HWn' Hwt) as (Hwt' & HWevs).
      exact (run_needmore_k wbits s' fed c t1 Hw
               (open_k_after wbits s fed hdr evs slid Ins toks s' evs' slid' Ins' toks'
                  Hh Hst Hwr Hev H0 HC HT HI Hfed Hcfg HI' HO' H0' HCh' Hdnx Hcons HT' HSevs HWevs (HSpC Hlv0)
                  (conj HBsf' (conj HSide' HSns')) Hwt'
                  (K_status _ _ _ _ Ef))
               Hrun).
    + change (Z.eqb Z_NO_FLUSH Z_FINISH) with false in Hrun. cbn [negb] in Hrun. cbv iota in Hrun.
      injection Hrun as <- <-.
      split; [split; [exact Hw | right; left; exact Ho0] | intros E; exfalso; exact (ok_not_end E)].
  - change (Z.eqb Z_FINISH Z_NO_FLUSH) with false in Hrun. cbn [negb andb] in Hrun.
    rewrite orb_true_r in Hrun. cbv iota in Hrun.
    destruct (K_fin (d_cfg s) _ _ (m1_wrap wbits) slid Ins toks s Hgeo HI HBsf HDfS Havo)
      as (bs & s' & evs' & Ef & HO' & HCh' & Hcons & Hdnx & Ewr' & Ecfg' & HSpC & Hout).
    rewrite Ef in Hrun.
    destruct Hout as [(evs0 & evf & Ee & H0s & Hl1 & HT' & Hin' & Hla' & Hck' & Hti' & Hbs & HSnF & HWF)
                     | (slid' & Ins' & toks' & Ebs & Eav0 & H0' & HI' & HSide' & HBsf' & HT' & HSnN & HWN)].
    + subst evs'.
      pose proof (closing_k_after wbits s fed hdr evs slid Ins toks s' evs0 evf Hh Hwr Hev H0 HC HT HI Hfed Hcfg
                    HO' HCh' Hcons Hdnx Ewr' Ecfg' H0s Hl1 HT' Hin' Hla' Hck' Hti' (HSnF Hlv0 HSn) (HWF Hwt) (HSpC Hlv0)) as Hcl.
      destruct Hbs as [(-> & _) | (-> & Hav1)]; cbv iota in Hrun.
      * exact (run_finstarted_ioc ini opn m1_closing m1_closing_lastflush wbits s' fed c t1 Hw Hcl Hrun).
      * assert (Hdr : wbits < 0 -> bw_out (ts_bw (d_ts s')) = []).
        { intros _. exact (evchain_fin_drained evs0 evf _ _ _ _ _ _ HCh' Havo Hav1). }
        exact (run_findone_ioc ini opn m1_closing m1c_shape m1_trailer_fin m1_closing_raw_fin wbits s' fed c t1 Hw
                 Hcl Hdr Hrun).
    + subst bs. cbv iota in Hrun.
      destruct (HSnN Hlv0 HSn) as (HSns' & HSevs).
      destruct (HWN Hwt) as (Hwt' & HWevs).
      exact (run_needmore_k wbits s' fed c t1 Hw
               (open_k_after wbits s fed hdr evs slid Ins toks s' evs' slid' Ins' toks'
                  Hh Hst Hwr Hev H0 HC HT HI Hfed Hcfg HI' HO' H0' HCh' Hdnx Hcons HT' HSevs HWevs (HSpC Hlv0)
                  (conj HBsf' (conj HSide' HSns')) Hwt'
                  (K_status _ _ _ _ Ef))
               Hrun).
Qed.

(** *** The keep of an opn state *)

Lemma keep_open_k : forall wbits t fed extra ao flush c t1, m1_wb_ok wbits -> opn wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  deflate flush (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  ivk wbits t1 (fed ++ extra) /\ (c = Z_STREAM_END -> m1_ended wbits t1 (fed ++ extra)).
Proof.
  intros wbits t fed extra ao flush c t1 Hw Ho Hex Hao Hfl H.
  pose proof (open_k_ncr wbits t fed extra ao Ho Hex) as Ho0.
  set (t0 := next_call_rt t (zs_in (d_strm t) ++ extra) ao) in Ho0, H.
  pose proof Ho0 as (hdr & evs & slid & Ins & toks & _ & Hst0 & _).
  assert (Hst0' : d_status t0 <> FINISH_STATE) by (rewrite Hst0; intros E; discriminate E).
  assert (Hav0 : 0 < zs_availout (d_strm t0)) by exact Hao.
  destruct (deflate_entry_nf flush t0 c t1 Hfl Hst0' Hav0 H)
    as [(Hne & [(Ea & -> & ->) | (Ea & Hb)]) | (Hbw & [(Hin & -> & ->) | Hb])].
  - split; [| intros E; exfalso; exact (ok_not_end E)].
    split; [exact Hw|]. right; left.
    exact (open_k_lastflush _ _ _ _ (open_k_flush_pending _ _ _ (open_k_lastflush _ _ _ _ Ho0))).
  - pose proof (open_k_flush_pending _ _ _ (open_k_lastflush _ _ _ flush Ho0)) as Ho1.
    assert (Hst1 : d_status (flush_pending (setD_lastflush flush t0)) = BUSY_STATE)
      by (rewrite fp_status; exact Hst0).
    rewrite (body_busy flush _ Hst1) in Hb.
    exact (run_open_k wbits _ (fed ++ extra) flush c t1 Hw Ho1
             (flush_pending_avo_nonneg (setD_lastflush flush t0) (Z.lt_le_incl _ _ Hav0)) Hfl Hb).
  - split; [| intros E; exfalso; exact (berr_not_end E)].
    split; [exact Hw|]. right; left. exact (open_k_lastflush _ _ _ _ Ho0).
  - rewrite (body_busy flush (setD_lastflush flush t0) Hst0) in Hb.
    exact (run_open_k wbits _ (fed ++ extra) flush c t1 Hw (open_k_lastflush _ _ _ flush Ho0)
             (Z.lt_le_incl _ _ Hav0) Hfl Hb).
Qed.

(** *** The first call: the header, then the run *)

Lemma hdr_open_k : forall wbits s1 hdr,
  m1_hdr_ok wbits hdr -> d_status s1 = BUSY_STATE -> d_wrap s1 = m1_wrap wbits ->
  zs_out (d_strm s1) = [] -> ts_bw (d_ts s1) = mkBW hdr 0 0 -> zs_done (d_strm s1) = [] ->
  DsInv (d_cfg s1) (m1_wrap wbits) 0 (fun _ => False) [] s1 -> m1_cfg_x X (d_cfg s1) ->
  m1_side_x (d_cfg s1) s1 -> dg_max_dist (d_cfg s1) <= 2 ^ m1_w wbits ->
  opn wbits (flush_pending s1) (zs_in (d_strm s1)).
Proof.
  intros wbits s1 hdr Hh Hst Hw Hout Hbw Hdn HI Hcfg Hside Hbnd.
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
  exists hdr, [], 0, (fun _ => False), [].
  split; [exact Hh|]. split; [rewrite Estat; exact Hst|]. split; [rewrite Ewr; exact Hw|].
  split; [rewrite Ecfg; exact (m1_evs_nil _ _ _ Hbnd)|]. split; [constructor|].
  split.
  { cbn [EvChainS]. split.
    - unfold bw_stream. rewrite Hv2. cbn [bw_valid bw_buf bw_out]. rewrite !zwrite_0, !app_nil_r.
      rewrite <- bytes_bits_app, Ecat. reflexivity.
    - split.
      + intros _. unfold bw_wf. rewrite Hv2, Hb2. change Buf_size with 16. change (2 ^ 0) with 1. lia.
      + intros Hb. rewrite Ecat. exact Hb. }
  split; [cbn [EvTile]; rewrite Els; destruct Hma as [E|E]; lia|].
  split; [rewrite Ecfg; exact (K_of _ _ _ _ _ (dsinv_flush_pending _ _ _ _ _ _ HI))|].
  split; [rewrite Edone, Ein, Hdn; reflexivity|].
  split; [rewrite Ecfg; exact Hcfg|]. split; [rewrite Ecfg; exact (side_x_fp _ _ Hside) | constructor].
Qed.

Lemma after_header_k : forall wbits s1 extra flush c t1, m1_wb_ok wbits ->
  opn wbits (flush_pending s1) ([] ++ extra) -> 0 <= zs_availout (d_strm s1) ->
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  (if negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending s1))))) 0)
   then DfRet Z_OK (setD_lastflush (-1) (flush_pending s1))
   else deflate_run flush (flush_pending s1)) = DfRet c t1 ->
  ivk wbits t1 ([] ++ extra) /\ (c = Z_STREAM_END -> m1_ended wbits t1 ([] ++ extra)).
Proof.
  intros wbits s1 extra flush c t1 Hw Ho Hav Hfl Hb.
  revert Hb. destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending s1))))) 0)); intros Hb.
  - injection Hb as <- <-.
    split; [| intros E; exfalso; exact (ok_not_end E)].
    split; [exact Hw|]. right; left. exact (open_k_lastflush _ _ _ _ Ho).
  - exact (run_open_k wbits _ _ flush c t1 Hw Ho (flush_pending_avo_nonneg s1 Hav) Hfl Hb).
Qed.

Lemma keep_init_k : forall wbits t fed extra ao flush c t1, m1_wb_ok wbits -> ini wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  deflate flush (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  ivk wbits t1 (fed ++ extra) /\ (c = Z_STREAM_END -> m1_ended wbits t1 (fed ++ extra)).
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
  destruct (deflate_entry_nf flush t0 c t1 Hfl Hst0' Hav0 H) as [(Hne & _) | (_ & [(Hin0 & -> & ->) | Hb])].
  - exfalso. exact (Hne Hbw0).
  - (* the Z_BUF_ERROR corner: no bytes yet *)
    split; [| intros E; exfalso; exact (berr_not_end E)].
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
        apply (hdr_open_k wbits (zlib_header s0) (hdrzw (dg_w_bits (d_cfg t)) (dg_level (d_cfg t)) (dg_strategy (d_cfg t)))).
        - rewrite Hwb. apply hdrzw_ok; [lia | exact Hw | exact Hlv].
        - rewrite Eh. reflexivity.
        - rewrite Eh, Ew1. exact Hwr.
        - rewrite Eh. exact Hout.
        - rewrite Eh. apply hdrzw_bw. exact Hbw.
        - rewrite Eh. exact Hdn.
        - rewrite Ecfg1, Ew1. exact (dsinv_zlib_headerw _ _ _ _ _ HI1 Hdn Hss).
        - rewrite Ecfg1. exact Hcfg.
        - rewrite Ecfg1. exact (side_x_zlib_headerw _ _ Hside1 Hss).
        - rewrite Ecfg1. exact Hbnd. }
      exact (after_header_k wbits (zlib_header s0) extra flush c t1 Hw Ho1
               (Z.lt_le_incl _ _ Hao) Hfl Hb).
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
        apply (hdr_open_k wbits (setD_status BUSY_STATE s0) []).
        - apply hdr_ok_raw. lia.
        - reflexivity.
        - rewrite Ew1. exact Hwr.
        - exact Hout.
        - exact Hbw.
        - exact Hdn.
        - rewrite Ew1. exact (dsinv_setstatus _ _ _ _ _ _ BUSY_STATE HI1).
        - exact Hcfg.
        - exact (side_x_setstatus _ _ BUSY_STATE Hside1).
        - exact Hbnd. }
      refine (after_header_k wbits (setD_status BUSY_STATE s0) extra flush c t1 Hw Ho1
               (Z.lt_le_incl _ _ Hao) Hfl _).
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
        apply (hdr_open_k wbits (gzip_header s0) (hdrg (dg_level (d_cfg t)) (dg_strategy (d_cfg t)))).
        - apply hdrg_okw. lia.
        - rewrite Eh. reflexivity.
        - rewrite Eh, Ew1. exact Hwr.
        - rewrite Eh. exact Hout.
        - rewrite Eh. apply hdrg_bw. exact Hbw.
        - rewrite Eh. exact Hdn.
        - rewrite Ecfg1, Ew1. exact (dsinv_gzip_header _ _ _ _ _ HI1 Hdn).
        - rewrite Ecfg1. exact Hcfg.
        - rewrite Ecfg1. exact (side_x_gzip_header _ _ Hside1).
        - rewrite Ecfg1. exact Hbnd. }
      exact (after_header_k wbits (gzip_header s0) extra flush c t1 Hw Ho1
               (Z.lt_le_incl _ _ Hao) Hfl Hb).
Qed.

(** *** The keep *)

Theorem m1_keep_k : M1_keep_k DI X.
Proof using DI X fn K_disp K_cfg K_wrap K_win K_of K_ncr K_lf K_fp K_status K_nf K_fin.
  intros wbits t fed o c t1 Hinv Hok Hstep.
  destruct o as [extra ao flush | lv st]; [| destruct Hok].
  destruct Hok as (Hex & Hao & Hfl). cbn [rt_op_step op_fed] in Hstep |- *.
  destruct Hinv as (Hw & [Hi | [Ho | [Hc | [Hf | Hd]]]]).
  - exact (keep_init_k wbits t fed extra ao flush c t1 Hw Hi Hex Hao Hfl Hstep).
  - exact (keep_open_k wbits t fed extra ao flush c t1 Hw Ho Hex Hao Hfl Hstep).
  - exact (keep_tail_ioc ini opn m1_closing m1c_shape m1_closing_ncr m1_closing_lastflush m1_closing_fp m1_trailer_fin m1_closing_raw_fin
             wbits t fed extra ao flush c t1 Hw (or_introl Hc) Hex Hao (m1_flush_m2 _ Hfl) Hstep).
  - exact (keep_tail_ioc ini opn m1_closing m1c_shape m1_closing_ncr m1_closing_lastflush m1_closing_fp m1_trailer_fin m1_closing_raw_fin
             wbits t fed extra ao flush c t1 Hw (or_intror (or_introl Hf)) Hex Hao (m1_flush_m2 _ Hfl) Hstep).
  - exact (keep_tail_ioc ini opn m1_closing m1c_shape m1_closing_ncr m1_closing_lastflush m1_closing_fp m1_trailer_fin m1_closing_raw_fin
             wbits t fed extra ao flush c t1 Hw (or_intror (or_intror Hd)) Hex Hao (m1_flush_m2 _ Hfl) Hstep).
Qed.
End Kit.

(** ** 3. The start, for any strategy [X] and walk invariant [DI] (the reset state holds plain DsInv) *)

Theorem m1_start_k : forall DI X, M1_start_k DI X.
Proof.
  intros DI X level wbits strategy t0 Hcls Hw Hnew. unfold defl_new in Hnew.
  destruct (defl_init2 level Z_DEFLATED wbits 8 strategy) as [g|] eqn:Eg; [|discriminate Hnew].
  injection Hnew as <-.
  destruct (m1_init2 level wbits strategy g Hw Eg) as (-> & Hlv & Hst).
  unfold m1_x_b in Hcls. apply andb_prop in Hcls. destruct Hcls as [Hl1 Hs0].
  apply Z.leb_le in Hl1. apply Z.eqb_eq in Hs0.
  set (g := defl_geom_wrap (m1_wrap wbits) (zdefl_level level) 15 8 strategy).
  assert (Wg : dg_wrap g = m1_wrap wbits) by reflexivity.
  assert (Lg : dg_level g = zdefl_level level) by (unfold g; cbn [dg_level defl_geom_wrap]; apply m1_zdefl_idem).
  split; [exact (m1_wb_ok_1531 _ Hw)|]. left. unfold m1_init_k. rewrite Wg.
  split; [destruct Hw as [-> | ->]; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|].
  split.
  - apply (dsinv_init g (dg_w_bits g) (dg_hash_bits g) (m1_wrap wbits) []); try reflexivity.
    + apply m1_geom2.
    + destruct Hw as [-> | ->]; split; intros H; vm_compute in H; try discriminate H; vm_compute; reflexivity.
    + constructor.
  - split.
    { cbn [d_cfg deflate_reset]. split; [apply m1_geom2|].
      split; [rewrite Lg; lia|].
      (* D3 (a) (mmap-port): memLevel 8's 49149 is within memory level 9's bound *)
      split; [exact Hs0 | first [ (unfold g; vm_compute; discriminate) | (vm_compute; discriminate) | lia ]]. }
    split; [destruct Hw as [-> | ->]; reflexivity|].
    (* the fast walk's side facts at the reset state *)
    assert (HTI : ZRTreeInv (d_ts (deflate_reset g (m1_wrap wbits)))) by exact treeinv_init.
    assert (HSZ : ts_optlen (d_ts (deflate_reset g (m1_wrap wbits))) = 0
                  /\ ts_statlen (d_ts (deflate_reset g (m1_wrap wbits))) = 0) by exact statzero_init.
    assert (Eml : ls_matchlen (d_ls (deflate_reset g (m1_wrap wbits))) = 2) by reflexivity.
    assert (Epl : ls_prevlen (d_ls (deflate_reset g (m1_wrap wbits))) = 2) by reflexivity.
    assert (Ema : ls_matchavail (d_ls (deflate_reset g (m1_wrap wbits))) = 0) by reflexivity.
    assert (Ebs : ls_blockstart (d_ls (deflate_reset g (m1_wrap wbits))) = 0) by reflexivity.
    change (d_cfg (deflate_reset g (m1_wrap wbits))) with g.
    split; [unfold BsFloor; rewrite Ebs; intros H; lia|].
    split; [unfold DfSide; rewrite Ema, Epl, Eml; unfold MIN_MATCH; split; [reflexivity | split; lia]|].
    exact (conj HTI HSZ).
Qed.
