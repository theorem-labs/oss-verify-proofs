(** * J2M2.M2Frame — M2's open state through a call's entry frame (J2-M2, RT side;             ,           )

           's M1Frame carries [m1_open] through [next_call_rt], [setD_lastflush] and the entry drain
    [flush_pending].  Here the same for [m2_open]:
    - the writer stays well formed along the ITEM chain ([chain_wfI]: an event by M1Fold's [event_bits], a marker
      by M2Bits' [tr_align_stream] / [tr_stored_empty_stream]), so the drain is a [bwo_eq] step ([m2_open_wf]);
    - [DsInvP] through the three operations: each commutes with SwPend's [ins_view], and M1Frame's [dsinv_*] do the
      rest; [pend_ok] reads only [d_ls], which none of them writes.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwPend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBody OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Fold M1Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import M2Ledger M2Pend M2Bits M2Inv M2Small.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require G3Stored.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The writer along the item chain *)

Lemma bw_wf_align : forall b, bw_wf b -> bw_wf (bw_align b).
Proof.
  intros b W. destruct (tr_align_stream (set_bw b ts_new) W) as [_ W1].
  rewrite ts_bw_align in W1. exact W1.
Qed.

Lemma bw_wf_stored0 : forall b, bw_wf b -> bw_wf (bw_stored0 b).
Proof.
  intros b W. destruct (tr_stored_empty_stream (set_bw b ts_new) W) as (_ & W1 & _).
  rewrite ts_bw_stored0 in W1. exact W1.
Qed.

(** r3: the data-carrying stored block (G3Stored's emitter lemma at [last = 0]). *)
Lemma bw_wf_storedD : forall d b, bw_wf b -> zlen d < 65536 -> Forall (fun v => 0 <= v < 256) d ->
  bw_wf (bw_storedD d b).
Proof.
  intros d b W L B.
  assert (L0 : 0 <= zlen d < 65536) by (split; [unfold zlen; lia | exact L]).
  destruct (G3Stored.tr_stored_block_dec_blk d (zlen d) 0 (set_bw b ts_new) W (or_introl eq_refl) eq_refl L0 B)
    as (delta & _ & W1 & _).
  rewrite ts_bw_storedD in W1. exact W1.
Qed.

Lemma chain_wfI : forall wrap done its bw out bw' out',
  Forall (m1_ev_dec wrap done) (item_evs its) ->
  Forall (fun e => fe_last e = 0) (item_evs its) ->
  Forall (fun b => 0 <= b < 256) done ->
  EvChainI its bw out bw' out' -> bw_wf bw -> bw_wf bw'.
Proof.
  intros wrap done its; induction its as [|[ev| | |d] its IH]; intros bw out bw' out' HO H0 Hbytes HC Hwf;
    cbn [EvChainI item_evs] in *.
  - exact (bwo_eq_wf _ _ _ _ HC Hwf).
  - destruct HC as (Hb & HC).
    destruct (Forall_inv HO) as (HE & Hl & HS & HD).
    destruct (event_bits (d_cfg (fe_s ev)) wrap done ev Hl HE HS HD Hbytes (bwo_eq_wf _ _ _ _ Hb Hwf))
      as (delta & Hdst & Hwf' & _).
    exact (IH _ _ _ _ (Forall_inv_tail HO) (Forall_inv_tail H0) Hbytes HC Hwf').
  - destruct HC as (b0 & o0 & Hb & HC).
    exact (IH _ _ _ _ HO H0 Hbytes HC (bw_wf_align _ (bwo_eq_wf _ _ _ _ Hb Hwf))).
  - destruct HC as (b0 & o0 & Hb & HC).
    exact (IH _ _ _ _ HO H0 Hbytes HC (bw_wf_stored0 _ (bwo_eq_wf _ _ _ _ Hb Hwf))).
  - destruct HC as (L & B & b0 & o0 & Hb & HC).
    exact (IH _ _ _ _ HO H0 Hbytes HC (bw_wf_storedD _ _ (bwo_eq_wf _ _ _ _ Hb Hwf) L B)).
Qed.

Lemma m2_open_wf : forall wbits t fed, m2_open wbits t fed -> bw_wf (ts_bw (d_ts t)).
Proof.
  intros wbits t fed (hdr & its & slid & Ins & toks & Hh & Hst & Hw & Hev & H0 & HC & HT & [HI HP] & Hfed & Hcfg
                      & Hside & Ha & _).
  pose proof (wi_bytes _ _ _ _ (di_win _ _ _ _ _ _ HI)) as Hby.
  exact (chain_wfI _ _ _ _ _ _ _ (m1_evs_dec _ _ _ _ Hev) H0 Hby HC (bw_wf_hdr hdr)).
Qed.

(** ** 2. The view commutes with the three frame operations *)

Lemma ins_view_ncr : forall t inp ao, ins_view (next_call_rt t inp ao) = next_call_rt (ins_view t) inp ao.
Proof. intros [] inp ao. reflexivity. Qed.

Lemma ins_view_flush_pending : forall t, ins_view (flush_pending t) = flush_pending (ins_view t).
Proof.
  intros [c st lf w ts l strm]. unfold ins_view, flush_pending, tr_flush_bits. cbv zeta.
  cbn [d_cfg d_status d_lastflush d_wrap d_ts d_ls d_strm setD_ts setD_ls setD_strm].
  destruct (Z.eqb _ 0); reflexivity.
Qed.

(** ** 3. [DsInvP] through them *)

Lemma dsinvP_ncr : forall g wrap slid Ins toks t extra ao,
  DsInvP g wrap slid Ins toks t -> Forall (fun b => 0 <= b < 256) extra ->
  DsInvP g wrap slid Ins toks (next_call_rt t (zs_in (d_strm t) ++ extra) ao).
Proof.
  intros g wrap slid Ins toks t extra ao [HI HP] Hex. split; [|exact HP].
  rewrite ins_view_ncr. exact (dsinv_ncr _ _ _ _ _ (ins_view t) extra ao HI Hex).
Qed.

Lemma dsinvP_lastflush : forall g wrap slid Ins toks t f,
  DsInvP g wrap slid Ins toks t -> DsInvP g wrap slid Ins toks (setD_lastflush f t).
Proof.
  intros g wrap slid Ins toks t f [HI HP]. split; [|exact HP].
  rewrite ins_view_lastflush. exact (dsinv_lastflush _ _ _ _ _ _ f HI).
Qed.

Lemma dsinvP_flush_pending : forall g wrap slid Ins toks t,
  DsInvP g wrap slid Ins toks t -> DsInvP g wrap slid Ins toks (flush_pending t).
Proof.
  intros g wrap slid Ins toks t [HI HP]. split.
  - rewrite ins_view_flush_pending. exact (dsinv_flush_pending _ _ _ _ _ _ HI).
  - destruct (flush_pending_frame t) as (Els & _). unfold pend_ok in *. rewrite Els. exact HP.
Qed.

(** ** 4. The open state *)

Lemma m2_open_ncr : forall wbits t fed extra ao, m2_open wbits t fed -> Forall (fun b => 0 <= b < 256) extra ->
  0 <= ao -> m2_open wbits (next_call_rt t (zs_in (d_strm t) ++ extra) ao) (fed ++ extra).
Proof.
  intros wbits t fed extra ao (hdr & its & slid & Ins & toks & Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg
                                & Hside & Ha & Hsm) Hex Hao.
  exists hdr, its, slid, Ins, toks.
  split; [exact Hh|]. split; [exact Hst|]. split; [exact Hw|]. split; [exact Hev|]. split; [exact H0|].
  split; [exact HC|]. split; [exact HT|]. split; [exact (dsinvP_ncr _ _ _ _ _ _ _ ao HI Hex)|].
  split; [cbn [next_call_rt setD_strm setZ_availout setZ_in d_strm zs_in zs_done]; rewrite app_assoc, Hfed;
          reflexivity|].
  split; [exact Hcfg|]. split; [rewrite ins_view_ncr; exact (side_ncr _ _ _ _ _ Hside)|]. exact (conj Hao Hsm).
Qed.

Lemma m2_open_lastflush : forall wbits t fed f, m2_open wbits t fed -> m2_open wbits (setD_lastflush f t) fed.
Proof.
  intros wbits t fed f (hdr & its & slid & Ins & toks & Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg
                        & Hside & Ha & Hsm).
  exists hdr, its, slid, Ins, toks.
  split; [exact Hh|]. split; [exact Hst|]. split; [exact Hw|]. split; [exact Hev|]. split; [exact H0|].
  split; [exact HC|]. split; [exact HT|]. split; [exact (dsinvP_lastflush _ _ _ _ _ _ f HI)|].
  split; [exact Hfed|]. split; [exact Hcfg|]. split; [rewrite ins_view_lastflush; exact (side_lastflush _ _ _ f Hside)|]. exact (conj Ha Hsm).
Qed.

Lemma m2_open_flush_pending : forall wbits t fed, m2_open wbits t fed -> m2_open wbits (flush_pending t) fed.
Proof.
  intros wbits t fed Ho. pose proof (m2_open_wf _ _ _ Ho) as Hwf.
  destruct Ho as (hdr & its & slid & Ins & toks & Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg & Hside & Ha
                  & Hsm).
  destruct (flush_pending_frame t) as (Els & Ecfg & Ewr & Estat & Ein & Edone & _).
  exists hdr, its, slid, Ins, toks.
  split; [exact Hh|]. split; [rewrite Estat; exact Hst|]. split; [rewrite Ewr; exact Hw|].
  split; [rewrite Ecfg, Edone; exact Hev|]. split; [exact H0|].
  split; [exact (EvChainI_post _ _ _ _ _ _ _ HC (flush_pending_bwo t Hwf))|].
  split; [rewrite Els, Edone; exact HT|]. split; [rewrite Ecfg; exact (dsinvP_flush_pending _ _ _ _ _ _ HI)|].
  split; [rewrite Edone, Ein; exact Hfed|].
  split; [rewrite Ecfg; exact Hcfg|].
  split; [rewrite Ecfg, ins_view_flush_pending; exact (side_flush_pending _ _ _ Hside)|].
  split; [exact (flush_pending_avo_nonneg _ Ha)|]. unfold ins_ok, ins_ok_l, ins_small, ins_small_l in *. rewrite Els. exact Hsm.
Qed.
