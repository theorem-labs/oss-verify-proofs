(*         (J2-M1,           ): the frame of a call, M1Session r3. What deflate() does around the compression
   function keeps each session state:
   - RtSession's [next_call_rt] (the caller puts the unread input back with the new bytes after it, and gives room);
   - [setD_lastflush] (deflate.c's [s->last_flush], which no invariant reads);
   - the entry drain [flush_pending] (a [bwo_eq] step, M1Fold.flush_pending_bwo).
   An open state's writer is well-formed ([m1_open_wf]: the event chain from the header keeps it so). *)
From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Event OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G5Body OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitShell OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBody OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBytes OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gap7Strict OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRStrictSupply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Fold.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. Events *)

Lemma m1_evs_dec : forall wbits g done evs, m1_evs_ok wbits g done evs -> Forall (m1_ev_dec (m1_wrap wbits) done) evs.
Proof.
  intros wbits g done evs (_ & H). eapply Forall_impl; [|exact H].
  intros ev (HE & _ & Hl & HS & HD & _). exact (conj HE (conj Hl (conj HS HD))).
Qed.

(* D1b (mmap-port): the events' window clause, per event at its own configuration *)
Lemma m1_evs_win : forall wbits g done evs, m1_evs_ok wbits g done evs ->
  Forall (fun ev => Forall (WinOkTok (dg_max_dist (d_cfg (fe_s ev)))) (fe_toks ev)) evs.
Proof.
  intros wbits g done evs (_ & H). eapply Forall_impl; [|exact H].
  intros ev (_ & _ & _ & _ & _ & Hw). exact Hw.
Qed.

Lemma m1_evs_ok_append : forall wbits g done nd evs, m1_evs_ok wbits g done evs -> m1_evs_ok wbits g (done ++ nd) evs.
Proof.
  intros wbits g done nd evs (Hb & H). split; [exact Hb|]. eapply Forall_impl; [|exact H].
  intros ev (HE & Hf & Hl & HS & HD & Hw). split; [apply evok_append; exact HE|]. auto.
Qed.

(* D1b (mmap-port): the window bound m1_evs_ok carries first *)
Lemma m1_evs_bound : forall wbits g done evs, m1_evs_ok wbits g done evs -> dg_max_dist g <= 2 ^ m1_w wbits.
Proof. intros wbits g done evs (Hb & _). exact Hb. Qed.

Lemma m1_evs_nil : forall wbits g done, dg_max_dist g <= 2 ^ m1_w wbits -> m1_evs_ok wbits g done [].
Proof. intros wbits g done Hb. split; [exact Hb | constructor]. Qed.

Lemma m1_evs_app : forall wbits g done evs1 evs2,
  m1_evs_ok wbits g done evs1 -> m1_evs_ok wbits g done evs2 -> m1_evs_ok wbits g done (evs1 ++ evs2).
Proof.
  intros wbits g done evs1 evs2 (Hb & H1) (_ & H2). split; [exact Hb|]. apply Forall_app. split; assumption.
Qed.

(** The bound from the window equation deflateInit2 leaves (M1Session.m1_init's [dg_w_bits = m1_w wbits]). *)
Lemma m1_win_geom : forall wbits g hb, GeomOk2 g (dg_w_bits g) hb -> dg_w_bits g = m1_w wbits ->
  dg_max_dist g <= 2 ^ m1_w wbits.
Proof.
  intros wbits g hb Hg Ew.
  pose proof (go_maxd _ (g2_geom _ _ _ Hg)) as Hm. pose proof (g2_ws _ _ _ Hg) as Hs.
  rewrite Hm, Hs, Ew. lia.
Qed.

Lemma evchainS_ext : forall evs a b c d e f, EvChainS evs a b c d -> bwo_eq c d e f -> EvChainS evs a b e f.
Proof.
  intros evs a b c d e f H1 H2. rewrite <- (app_nil_r evs). exact (evchainS_app evs [] a b c d e f H1 H2).
Qed.

Lemma bw_wf_hdr : forall hdr, bw_wf (mkBW hdr 0 0).
Proof. intros hdr. unfold bw_wf. cbn [bw_valid bw_buf]. change Buf_size with 16. change (2 ^ 0) with 1. lia. Qed.

Lemma m1_open_wf : forall wbits t fed, m1_open wbits t fed -> bw_wf (ts_bw (d_ts t)).
Proof.
  intros wbits t fed (hdr & evs & slid & Ins & toks & Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg & Hside).
  pose proof (wi_bytes _ _ _ _ (di_win _ _ _ _ _ _ HI)) as Hby.
  destruct (chain_bitsS _ _ _ _ _ _ _ (m1_evs_dec _ _ _ _ Hev) H0 Hby HC (bw_wf_hdr hdr)) as (deltas & _ & Hwf).
  exact Hwf.
Qed.

(** ** 2. DsInv through the three frame operations *)

Lemma dsinv_ncr : forall g wrap slid Ins toks t extra ao,
  DsInv g wrap slid Ins toks t -> Forall (fun b => 0 <= b < 256) extra ->
  DsInv g wrap slid Ins toks (next_call_rt t (zs_in (d_strm t) ++ extra) ao).
Proof.
  intros g wrap slid Ins toks t extra ao HI Hex.
  destruct HI as [Hc Hw Hwin Hck Hch Hbuf Hfreq Henc Hres Hbb0 Hbble Hma Hma1 Hcand Hpl Hml Hsn].
  destruct Hwin as [W1 W2 W3 W4 W5 W6 W7 W8 W9 W10].
  constructor; try assumption.
  constructor; try assumption.
  cbn [next_call_rt setD_strm setZ_availout setZ_in d_strm zs_in]. apply Forall_app. split; assumption.
Qed.

Lemma dsinv_lastflush : forall g wrap slid Ins toks t f,
  DsInv g wrap slid Ins toks t -> DsInv g wrap slid Ins toks (setD_lastflush f t).
Proof.
  intros g wrap slid Ins toks t f HI.
  destruct HI as [Hc Hw Hwin Hck Hch Hbuf Hfreq Henc Hres Hbb0 Hbble Hma Hma1 Hcand Hpl Hml Hsn].
  constructor; assumption.
Qed.

Lemma dsinv_flush_pending : forall g wrap slid Ins toks s,
  DsInv g wrap slid Ins toks s -> DsInv g wrap slid Ins toks (flush_pending s).
Proof.
  intros g wrap slid Ins toks s HI.
  destruct HI as [Hc Hw Hwin Hck Hch Hbuf Hfreq Henc Hres Hbb0 Hbble Hma Hma1 Hcand Hpl Hml Hsn].
  destruct Hwin as [W1 W2 W3 W4 W5 W6 W7 W8 W9 W10].
  unfold flush_pending, tr_flush_bits. cbv zeta.
  destruct (Z.eqb _ 0); constructor; try assumption; constructor; assumption.
Qed.

(** ** 3. The side invariants *)

Lemma side_ncr : forall g toks t inp ao, m1_side g toks t -> m1_side g toks (next_call_rt t inp ao).
Proof. intros g toks t inp ao H. exact H. Qed.

Lemma side_lastflush : forall g toks t f, m1_side g toks t -> m1_side g toks (setD_lastflush f t).
Proof. intros g toks t f H. exact H. Qed.

Lemma side_flush_pending : forall g toks t, m1_side g toks t -> m1_side g toks (flush_pending t).
Proof.
  intros g toks t (Hs & Hf & Hwt).
  destruct (flush_pending_frame t) as (Els & _).
  split; [|split; [|exact Hwt]].
  - intros E. destruct (Hs E) as (HTI & Hol & Hsl & Hfar & Hpend & Hsld & Hwok).
    destruct (statzero_flush_pending t (conj Hol Hsl)) as (Hol' & Hsl').
    refine (conj (treeinv_flush_pending t HTI) (conj Hol' (conj Hsl' (conj Hfar _)))).
    unfold FarPend, SldInv in *. rewrite Els. exact (conj Hpend (conj Hsld Hwok)).
  - intros E. destruct (Hf E) as (HB & HD & (HTI & Hol & Hsl)).
    destruct (statzero_flush_pending t (conj Hol Hsl)) as (Hol' & Hsl').
    unfold BsFloor, DfSide in *. rewrite Els.
    refine (conj HB (conj HD (conj (treeinv_flush_pending t HTI) (conj Hol' Hsl')))).
Qed.

(** ** 4. The open state *)

Lemma m1_open_ncr : forall wbits t fed extra ao, m1_open wbits t fed -> Forall (fun b => 0 <= b < 256) extra ->
  m1_open wbits (next_call_rt t (zs_in (d_strm t) ++ extra) ao) (fed ++ extra).
Proof.
  intros wbits t fed extra ao (hdr & evs & slid & Ins & toks & Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg
                                & Hside) Hex.
  exists hdr, evs, slid, Ins, toks.
  split; [exact Hh|]. split; [exact Hst|]. split; [exact Hw|]. split; [exact Hev|]. split; [exact H0|].
  split; [exact HC|]. split; [exact HT|]. split; [exact (dsinv_ncr _ _ _ _ _ _ _ ao HI Hex)|].
  split; [cbn [next_call_rt setD_strm setZ_availout setZ_in d_strm zs_in zs_done]; rewrite app_assoc, Hfed;
          reflexivity|].
  split; [exact Hcfg | exact Hside].
Qed.

Lemma m1_open_lastflush : forall wbits t fed f, m1_open wbits t fed -> m1_open wbits (setD_lastflush f t) fed.
Proof.
  intros wbits t fed f (hdr & evs & slid & Ins & toks & Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg
                        & Hside).
  exists hdr, evs, slid, Ins, toks.
  split; [exact Hh|]. split; [exact Hst|]. split; [exact Hw|]. split; [exact Hev|]. split; [exact H0|].
  split; [exact HC|]. split; [exact HT|]. split; [exact (dsinv_lastflush _ _ _ _ _ _ f HI)|].
  split; [exact Hfed|]. split; [exact Hcfg | exact Hside].
Qed.

Lemma m1_open_flush_pending : forall wbits t fed, m1_open wbits t fed -> m1_open wbits (flush_pending t) fed.
Proof.
  intros wbits t fed Ho. pose proof (m1_open_wf _ _ _ Ho) as Hwf.
  destruct Ho as (hdr & evs & slid & Ins & toks & Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg & Hside).
  destruct (flush_pending_frame t) as (Els & Ecfg & Ewr & Estat & Ein & Edone & _).
  exists hdr, evs, slid, Ins, toks.
  split; [exact Hh|]. split; [rewrite Estat; exact Hst|]. split; [rewrite Ewr; exact Hw|].
  split; [rewrite Ecfg, Edone; exact Hev|]. split; [exact H0|].
  split; [exact (evchainS_ext _ _ _ _ _ _ _ HC (flush_pending_bwo t Hwf))|].
  split; [rewrite Els; exact HT|]. split; [rewrite Ecfg; exact (dsinv_flush_pending _ _ _ _ _ _ HI)|].
  split; [rewrite Edone, Ein; exact Hfed|].
  split; [rewrite Ecfg; exact Hcfg | rewrite Ecfg; exact (side_flush_pending _ _ _ Hside)].
Qed.
