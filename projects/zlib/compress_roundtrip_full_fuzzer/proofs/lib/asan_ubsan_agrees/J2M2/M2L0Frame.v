(** * J2M2.M2L0Frame — the level-0 open state through the moves that touch neither the window nor the input
      (pc-inflate,           , J2-M2 level 0)

    [open0_w_frame]: the open state survives a move that keeps the configuration, the status, the window state (up
    to high_water), the consumed and pending input and the checksum, the tree state (up to the writer and the
    counter's value), with the item chain re-read at the new writer.  Instances: [flush_pending] ([open0_fp]),
    [set_last_flush] ([open0_lastflush]), [dst_highwater] ([open0_highwater]), a new call's input and room
    ([open0_ncr]). *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees CresChain.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwPend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Fold M1Frame M1L0Session M1L0Frame M1L0Loop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M3 Require Import M3Gen.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import M2Ledger M2Frame M2L0Session M2L0View M2L0Hash M2L0Step
  M2L0Trip M2L0Loop.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Lemma setL_highwater_eta : forall l, setL_highwater (ls_highwater l) l = l.
Proof. intros []. reflexivity. Qed.

(** The chain clause at the view does not read high_water. *)
Lemma chain_view_hw : forall g Ins t t' h, dg_level (d_cfg t) = 0 -> d_cfg t' = d_cfg t ->
  d_ls t' = setL_highwater h (d_ls t) -> ts_matches (d_ts t') = ts_matches (d_ts t) ->
  ChainCl g Ins (d_ls (l0_view t)) -> ChainCl g Ins (d_ls (l0_view t')).
Proof.
  intros g Ins t t' h L0 Ec El Em H.
  assert (L0' : dg_level (d_cfg t') = 0) by (rewrite Ec; exact L0).
  rewrite (l0v_ls t L0) in H. rewrite (l0v_ls t' L0'), Ec, El, Em. cbn [ls_strstart setL_highwater].
  apply (chaincl_same g Ins (setL_insert 0 (unpark (d_cfg t) (ts_matches (d_ts t))
                               (setL_blockstart (ls_strstart (d_ls t)) (d_ls t))))); [| | | | | | | exact H].
  - cbn [ls_window setL_insert]. rewrite !unpark_window. reflexivity.
  - cbn [ls_prev setL_insert].
    exact (proj1 (unpark_ph (d_cfg t) (ts_matches (d_ts t)) (setL_blockstart (ls_strstart (d_ls t)) (d_ls t))
                    (setL_blockstart (ls_strstart (d_ls t)) (setL_highwater h (d_ls t))) eq_refl eq_refl)).
  - cbn [ls_head setL_insert].
    exact (proj2 (unpark_ph (d_cfg t) (ts_matches (d_ts t)) (setL_blockstart (ls_strstart (d_ls t)) (d_ls t))
                    (setL_blockstart (ls_strstart (d_ls t)) (setL_highwater h (d_ls t))) eq_refl eq_refl)).
  - cbn [ls_strstart setL_insert]. rewrite !unpark_strstart. reflexivity.
  - cbn [ls_lookahead setL_insert]. rewrite !unpark_lookahead. reflexivity.
  - reflexivity.
  - cbn [ls_insh setL_insert]. rewrite !unpark_insh. reflexivity.
Qed.

Lemma open0_w_frame : forall wbits t t' fed hdr its slid Ins h,
  m2_open0_w wbits t fed hdr its slid Ins ->
  d_cfg t' = d_cfg t -> d_status t' = d_status t -> d_wrap t' = d_wrap t -> d_ls t' = setL_highwater h (d_ls t) ->
  zs_done (d_strm t') = zs_done (d_strm t) -> zs_in (d_strm t') = zs_in (d_strm t) ->
  zs_totalin (d_strm t') = zs_totalin (d_strm t) -> zs_adler (d_strm t') = zs_adler (d_strm t) ->
  ts_same (d_ts t) (d_ts t') -> ts_matches (d_ts t') = ts_matches (d_ts t) ->
  EvChainI its (mkBW hdr 0 0) [] (ts_bw (d_ts t')) (zs_out (d_strm t')) ->
  bw_wf (ts_bw (d_ts t')) -> 0 <= zs_availout (d_strm t') ->
  (* D3 (b) (g-residue): the writer holds no more bits than before *)
  bw_valid (ts_bw (d_ts t')) <= bw_valid (ts_bw (d_ts t)) ->
  m2_open0_w wbits t' fed hdr its slid Ins.
Proof.
  intros wbits t t' fed hdr its slid Ins h Hw0 Ec Est Ewr El Edn Ein Eti Ead Ets Em HC' Hv' Hao' Hbv'.
  destruct Hw0 as (Hh & Hst & Hw & Hev & H0 & HC & HT & HD & HP & Hbs & Hla & Hfed & Hcfg & Hv & Hsnap & Hao & Hm
                   & Hbv).
  pose proof (cfg0_level _ Hcfg) as L0.
  destruct (dsv_parts _ _ _ _ _ L0 HD) as (_ & _ & Hwin & Hck & Hch & _).
  assert (Els : forall f, f = ls_blockstart \/ f = ls_strstart \/ f = ls_lookahead \/ f = ls_insert ->
                f (d_ls t') = f (d_ls t)) by (intros f [->|[->|[->| ->]]]; rewrite El; reflexivity).
  split; [exact Hh|]. split; [rewrite Est; exact Hst|]. split; [rewrite Ewr; exact Hw|].
  split; [rewrite Ec, Edn; exact Hev|]. split; [exact H0|]. split; [exact HC'|].
  split; [rewrite Edn, (Els ls_blockstart ltac:(auto)); exact HT|].
  split.
  { rewrite Ec. apply (dsv_rebuild (d_cfg t) (m1_wrap wbits) slid Ins slid Ins t t' L0 HD Ec).
    - rewrite Ewr. exact Hw.
    - apply (wininv_same _ _ (d_ls t)); [rewrite El; reflexivity | rewrite El; reflexivity | rewrite El; reflexivity
                                       | rewrite El; reflexivity |].
      exact (wininv_strm _ _ _ _ _ Hwin Edn Eti Ein).
    - exact (ckinv_strm _ _ _ Hck Ead Edn).
    - exact (chain_view_hw _ _ t t' h L0 Ec El Em Hch).
    - exact Ets.
    - rewrite El. reflexivity.
    - rewrite El. reflexivity.
    - rewrite El. reflexivity. }
  split; [unfold pend_ok in *; rewrite (Els ls_insert ltac:(auto)), (Els ls_strstart ltac:(auto)); exact HP|].
  split; [rewrite (Els ls_blockstart ltac:(auto)), (Els ls_strstart ltac:(auto)); exact Hbs|].
  split; [rewrite (Els ls_lookahead ltac:(auto)); exact Hla|].
  split; [rewrite Edn, Ein; exact Hfed|]. split; [rewrite Ec; exact Hcfg|]. split; [exact Hv'|].
  split; [exact (dfsnap_same _ _ Hsnap Ets)|]. split; [exact Hao'|]. split; [rewrite Em; exact Hm|].
  rewrite Ec. destruct Hbv as [Hbv | Hbv]; [left; lia | right; exact Hbv].
Qed.

(** D3 (b) (g-residue): the drain's writer is bw_flush's, which holds no more bits. *)
Lemma fp_valid : forall t, bw_valid (ts_bw (d_ts (flush_pending t))) = bw_valid (bw_flush (ts_bw (d_ts t))).
Proof. intros t. unfold flush_pending, tr_flush_bits. cbv zeta. destruct (Z.eqb _ 0); reflexivity. Qed.

Lemma bw_flush_valid_le : forall b, 0 <= bw_valid b -> bw_valid (bw_flush b) <= bw_valid b.
Proof.
  intros b H. unfold bw_flush.
  destruct (Z.eqb_spec (bw_valid b) 16); cbn [bw_valid]; [lia|].
  destruct (Z.leb_spec 8 (bw_valid b)); cbn [bw_valid]; lia.
Qed.

Lemma fp_valid_le : forall t, 0 <= bw_valid (ts_bw (d_ts t)) ->
  bw_valid (ts_bw (d_ts (flush_pending t))) <= bw_valid (ts_bw (d_ts t)).
Proof. intros t H. rewrite fp_valid. exact (bw_flush_valid_le _ H). Qed.

Lemma bw_flush_lt8 : forall b, bw_valid b < 8 -> bw_flush b = b.
Proof.
  intros b H. unfold bw_flush.
  destruct (Z.eqb_spec (bw_valid b) 16); [lia|]. destruct (Z.leb_spec 8 (bw_valid b)); [lia | reflexivity].
Qed.

Lemma fp_valid_lt8 : forall t, bw_valid (ts_bw (d_ts t)) < 8 -> bw_valid (ts_bw (d_ts (flush_pending t))) < 8.
Proof.
  intros t Hv. unfold flush_pending, tr_flush_bits. cbv zeta. rewrite (bw_flush_lt8 _ Hv).
  destruct (Z.eqb _ 0); cbn [d_ts setD_ts setD_strm ts_bw set_bw bw_valid]; exact Hv.
Qed.

Lemma open0_fp : forall wbits t fed, m2_open0 wbits t fed -> m2_open0 wbits (flush_pending t) fed.
Proof.
  intros wbits t fed Ho. apply m2_open0_w_iff in Ho. destruct Ho as (hdr & its & slid & Ins & Hw0).
  pose proof (open0_w_wf _ _ _ _ _ _ _ Hw0) as Hwf.
  apply m2_open0_w_iff. exists hdr, its, slid, Ins.
  destruct (flush_pending_frame t) as (Els & Ecfg & Ewr & Estat & Ein & Edone & Ead & Etin & _).
  destruct (ts_same_fp t) as (Ets & Em).
  pose proof Hw0 as (_ & _ & _ & _ & _ & HC & _ & _ & _ & _ & _ & _ & _ & Hv & _ & Hao & _).
  apply (open0_w_frame wbits t _ fed hdr its slid Ins (ls_highwater (d_ls t)) Hw0); try assumption.
  - rewrite Els. symmetry. apply setL_highwater_eta.
  - exact (EvChainI_post _ _ _ _ _ _ _ HC (flush_pending_bwo t Hwf)).
  - exact (bwo_eq_wf _ _ _ _ (flush_pending_bwo t Hwf) Hwf).
  - exact (flush_pending_avo_nonneg _ Hao).
  - apply fp_valid_le. pose proof (wf_range _ Hwf). lia.
Qed.

Lemma open0_lastflush : forall wbits t fed f, m2_open0 wbits t fed -> m2_open0 wbits (setD_lastflush f t) fed.
Proof.
  intros wbits t fed f Ho. apply m2_open0_w_iff in Ho. destruct Ho as (hdr & its & slid & Ins & Hw0).
  apply m2_open0_w_iff. exists hdr, its, slid, Ins.
  pose proof Hw0 as (_ & _ & _ & _ & _ & HC & _ & _ & _ & _ & _ & _ & _ & Hv & _ & Hao & _).
  apply (open0_w_frame wbits t _ fed hdr its slid Ins (ls_highwater (d_ls t)) Hw0); try reflexivity; try assumption;
    try apply Z.le_refl.
  - cbn [d_ls setD_lastflush]. symmetry. apply setL_highwater_eta.
  - apply ts_same_refl.
Qed.

Lemma open0_highwater : forall wbits t fed, m2_open0 wbits t fed -> m2_open0 wbits (dst_highwater t) fed.
Proof.
  intros wbits t fed Ho. apply m2_open0_w_iff in Ho. destruct Ho as (hdr & its & slid & Ins & Hw0).
  apply m2_open0_w_iff. exists hdr, its, slid, Ins.
  pose proof Hw0 as (_ & _ & _ & _ & _ & HC & _ & _ & _ & _ & _ & _ & _ & Hv & _ & Hao & _).
  destruct (hw_rest t) as (R1 & R2 & R3 & R4 & R5 & _).
  apply (open0_w_frame wbits t (dst_highwater t) fed hdr its slid Ins
           (if ls_highwater (d_ls t) <? ls_strstart (d_ls t) then ls_strstart (d_ls t) else ls_highwater (d_ls t))
           Hw0); rewrite ?R1, ?R2, ?R3, ?R4, ?R5; try reflexivity; try assumption; try apply Z.le_refl.
  - apply hw_ls.
  - apply ts_same_refl.
Qed.

Lemma wininv_ncr : forall g slid l st extra ao, WinInv g slid l st -> Forall (fun b => 0 <= b < 256) extra ->
  WinInv g slid l (setZ_availout ao (setZ_in (zs_in st ++ extra) st)).
Proof.
  intros g slid l st extra ao [A B C D E F G H I J] Hex. constructor; try assumption.
  cbn [zs_in setZ_availout setZ_in]. apply Forall_app. split; assumption.
Qed.

Lemma open0_ncr : forall wbits t fed extra ao, m2_open0 wbits t fed -> Forall (fun b => 0 <= b < 256) extra ->
  0 <= ao -> m2_open0 wbits (next_call_rt t (zs_in (d_strm t) ++ extra) ao) (fed ++ extra).
Proof.
  intros wbits t fed extra ao Ho Hex Hao'.
  destruct Ho as (hdr & its & slid & Ins & Hh & Hst & Hw & Hev & H0 & HC & HT & HD & HP & Hbs & Hla & Hfed & Hcfg & Hv
                  & Hsnap & Hao & Hm & Hbv).
  pose proof (cfg0_level _ Hcfg) as L0.
  destruct (dsv_parts _ _ _ _ _ L0 HD) as (_ & _ & Hwin & Hck & Hch & _).
  set (t' := next_call_rt t (zs_in (d_strm t) ++ extra) ao).
  assert (L0' : dg_level (d_cfg t') = 0) by exact L0.
  exists hdr, its, slid, Ins.
  split; [exact Hh|]. split; [exact Hst|]. split; [exact Hw|]. split; [exact Hev|]. split; [exact H0|].
  split; [exact HC|]. split; [exact HT|].
  split.
  { apply (dsv_rebuild (d_cfg t) (m1_wrap wbits) slid Ins slid Ins t t' L0 HD eq_refl).
    - exact Hw.
    - exact (wininv_ncr _ _ _ _ extra ao Hwin Hex).
    - exact Hck.
    - rewrite (l0v_ls t' L0'). rewrite (l0v_ls t L0) in Hch. exact Hch.
    - apply ts_same_refl.
    - reflexivity.
    - reflexivity.
    - reflexivity. }
  split; [exact HP|]. split; [exact Hbs|]. split; [exact Hla|].
  split; [cbn [t' next_call_rt setD_strm setZ_availout setZ_in d_strm zs_in zs_done]; rewrite app_assoc, Hfed;
          reflexivity|].
  split; [exact Hcfg|]. split; [exact Hv|]. split; [exact Hsnap|]. split; [exact Hao'|]. split; [exact Hm | exact Hbv].
Qed.
