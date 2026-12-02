(* mmap-port            (uncompress2's P loop): the PLAIN twin of unit-d's                 (CURI_HK), by hand. ZiLawsP's
   srep_inf_cur_frame_ok with the hook generalised: srep_inf_at_frame_gen and srep_inf_x_cur_frame restated over ZiRepP's
   `_hz` names (ZiLawsP's bodies, ZdLawsHkP.grant_in_hz / zsrep_hz_cur for the header and the hook entries). The same
   header premise as CURF_HK (`0 <= hk_hdr hk`). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateIeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ZRepLawsP.   (* the agreement lemmas, zs_curwP / cur_ivlP *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdLawsHkP.   (* grant_in_hz, zsrep_hz_cur *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdLawsP.   (* isk_wr r7 (pc-inflate): wr_at_strm_cur *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiLawsP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** srep_inf_at_hz across agreement on the two blocks, given the z_stream in the new memory (ZiLawsP.srep_inf_at_frame_gen) *)
Lemma srep_inf_at_hz_frame_gen : forall za zf hdr (m m' : mem) L HA pv z s S W h, 0 <= hdr ->
  srep_inf_at_hz za zf hdr m L HA pv z s S W h ->
  (forall a, LibRepP.fp_blks L (LibInvD.inf_blks s) a -> m' (wa a) = m (wa a)) ->
  zsrep_hz za zf m' pv S z -> wr_at psegs m' pv 112 ->   (* isk_wr r7 (pc-inflate): the new memory's z_stream *)
  srep_inf_at_hz za zf hdr m' L HA pv z s S W h.
Proof.
  intros za zf hdr m m' L HA pv z s S W h H0 SAt AG ZSm WZm.
  destruct SAt as (ZS & GZ & SC & AR & WN & RG & BLK & WRb & APt & IV).
  pose proof BLK as (GS & GW).
  pose proof IV as (S8 & SLO & SHI & WE & WP & _).
  unfold IS6P.is6_arrays, IS6P.is6_lensA, IS6P.is6_workA, IS6P.is6_codesA in AR.
  destruct AR as (LN & WK & CD).
  unfold IS_SIZE, ISLayout.isl_SIZE in SHI.
  assert (AGT : forall x, S <= x < S + 7176 -> m' (wa x) = m (wa x)).
  { intros x Hx. apply AG.
    apply (ZdLawsHkP.grant_in_hz hdr L (is_self_blk s) S IS_SIZE x); [exact H0| exact GS| apply ZiLawsP.in_inf_self| exact Hx]. }
  assert (AGW : W <> 0 -> forall x, W <= x < W + arr_len (is_window s) -> m' (wa x) = m (wa x)).
  { intros WNZ x Hx. apply AG. unfold ogrant_at_hz in GW. destruct (is_window_blk s) as [b|] eqn:EB.
    - apply (ZdLawsHkP.grant_in_hz hdr L b W (arr_len (is_window s)) x); [exact H0| exact GW| exact (ZiLawsP.in_inf_win s b EB)
      | exact Hx].
    - exfalso. exact (WNZ GW). }
  pose proof WRb as (WS & WW & _).
  unfold srep_inf_at_hz. repeat match goal with |- _ /\ _ => split end.
  - exact ZSm.
  - exact GZ.
  - unfold IS6P.is6_scalars in *.
    apply (ZRepLawsP.fields_agree_in m m' S _ _ 7176 SC); [exact IS6P.is6_layout_within | exact AGT | lia | lia].
  - unfold IS6P.is6_arrays, IS6P.is6_lensA, IS6P.is6_workA, IS6P.is6_codesA.
    split; [|split].
    + eapply ZRepLawsP.cells_agree_in; [exact LN | exact AGT | lia | lia | lia | lia | right; cbn; lia].
    + eapply ZRepLawsP.cells_agree_in; [exact WK | exact AGT | lia | lia | lia | lia | right; cbn; lia].
    + eapply ZRepLawsP.cells_agree_in; [exact CD | exact AGT | lia | lia | lia | lia | right; cbn; lia].
  - intros WNZ. destruct (WP WNZ) as (WB1 & WLEN & WLO & WHI).
    eapply ZRepLawsP.cells_agree_in; [exact (WN WNZ) | exact (AGW WNZ) | lia | lia | lia | lia |].
    destruct (Z_le_gt_dec (arr_len (is_window s)) 0); [left; lia| right; cbn; lia].
  - exact RG.
  - exact BLK.
  - split; [| split].
    + eapply ZRepLawsP.wr_at_agree; [exact WS | exact AGT].
    + intros WNZ. eapply ZRepLawsP.wr_at_agree; [exact (WW WNZ) | exact (AGW WNZ)].
    + exact WZm.
  - exact APt.
  - exact IV.
Qed.

(** the exact part's cursor-frame law (ZiLawsP.srep_inf_x_cur_frame) *)
Lemma srep_inf_x_hz_cur_frame : forall za zf hdr (m m' : mem) L HA pv z s, 0 <= hdr ->
  srep_inf_x_hz za zf hdr m L HA pv z s ->
  (forall a, (LibRepP.fp_strm pv a /\ ~ ZRepLawsP.cur_ivlP pv a) \/ LibRepP.fp_blks L (LibInvD.inf_blks s) a ->
             m' (wa a) = m (wa a)) ->
  (exists ni ai no ao : word, ZRepLawsP.zs_curwP m' pv ni ai no ao) ->
  srep_inf_x_hz za zf hdr m' L HA pv z s.
Proof.
  intros za zf hdr m m' L HA pv z s H0 (S & W & h & SAt) AG (ni & ai & no & ao & CUR). exists S, W, h.
  pose proof SAt as SA0. destruct SA0 as (_ & _ & _ & _ & _ & _ & _ & (_ & _ & WZ) & _).
  apply (srep_inf_at_hz_frame_gen za zf hdr m m' L HA pv z s S W h H0 SAt); [intros a Ha; apply AG; right; exact Ha| |].
  - destruct SAt as (ZS & _). apply (ZdLawsHkP.zsrep_hz_cur za zf m m' pv S z ni ai no ao ZS); [|exact CUR].
    intros x Hx Hc. apply AG. left. split; [|exact Hc]. unfold LibRepP.fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia.
  - apply (ZdLawsP.wr_at_strm_cur m m' pv ni ai no ao WZ); [| exact CUR].
    intros x Hx Hc. apply AG. left. split; [|exact Hc]. unfold LibRepP.fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia.
Qed.

(** the twin form's (ZiLawsP.srep_inf_cur_frame_ok) *)
Theorem srep_inf_hz_cur_frame_ok : forall za zf hdr (m m' : mem) L HA pv z s, 0 <= hdr ->
  srep_inf_hz za zf hdr m L HA pv z s ->
  (forall a, (LibRepP.fp_strm pv a /\ ~ ZRepLawsP.cur_ivlP pv a) \/ LibRepP.fp_blks L (LibInvD.inf_blks s) a ->
             m' (wa a) = m (wa a)) ->
  (exists ni ai no ao : word, ZRepLawsP.zs_curwP m' pv ni ai no ao) ->
  srep_inf_hz za zf hdr m' L HA pv z s.
Proof.
  intros za zf hdr m m' L HA pv z s H0 (s' & SQ & X) AG CUR. exists s'. split; [exact SQ|].
  destruct (ZiLawsP.seq_ids s s' (proj1 SQ)) as (IB & _). apply (srep_inf_x_hz_cur_frame za zf hdr m m' L HA pv z s' H0 X); [| exact CUR].
  rewrite IB. exact AG.
Qed.

(** CURI_HK on P *)
Theorem curi_hkP : forall (hk : hook_kind) (m m' : mem) L HA pv z s, 0 <= hk_hdr hk ->
  srep_inf_h hk m L HA pv z s ->
  (forall a, (LibRepP.fp_strm pv a /\ ~ ZRepLawsP.cur_ivlP pv a) \/ LibRepP.fp_blks L (LibInvD.inf_blks s) a ->
             m' (wa a) = m (wa a)) ->
  (exists ni ai no ao : word, ZRepLawsP.zs_curwP m' pv ni ai no ao) ->
  srep_inf_h hk m' L HA pv z s.
Proof. intros hk. exact (srep_inf_hz_cur_frame_ok (hk_za hk) (hk_zf hk) (hk_hdr hk)). Qed.
