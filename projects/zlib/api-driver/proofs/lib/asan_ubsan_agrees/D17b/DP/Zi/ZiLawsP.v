(* mmap-port            (the team     's        move): the P read laws of ZiRepP.srep_inf (the top's srep_infP), the P twin
   of pc-inflate's DU/Zi/ZiLawsU over DP/ZRepLawsP (the agreement lemmas, zsrep_agree / zsrep_cur, P_sync's cursor cells).
   One theorem per top premise (ledger rows):
   - SI_FRAME_P = srep_inf_frame_ok: memory that agrees on the z_stream and the two blocks keeps srep_inf;
   - SI_MAP_P   = srep_inf_map_ok: a block map that agrees on the stream's ids keeps it;
   - SI_HA_P    = srep_inf_HA_at_ok: a header-id map that agrees at the stream's own header id keeps it
                  (srep_inf_HA_ok: one that keeps every filed key);
   - SI_CUR_P   = srep_inf_cur_ok / SI_CURF_P = srep_inf_cur_frame_ok: the four cursor cells, and the frame law with the
                  cursor bytes carved out and new cursor cells given (P_sync's zs_curwP / cur_ivlP text);
   - SI_TIN_P   = srep_inf_tin_ok (total_in's cell) and SI_MSG_P = srep_inf_msg_ok (msg's cell), the two z_stream reads
                  of P_sync / P_setdict; srep_inf_zs_ok is U's SREP_INF_ZS (the whole z_stream).
   Each is proved for the exact part srep_inf_x first, then for srep_inf through the twin (SEQ keeps the block ids and the
   header id), as on U. NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ZRepLawsP.   (* the agreement lemmas, zsrep_agree / zsrep_cur, zs_curwP *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdLawsP.   (* isk_wr r7: wr_at_strm_cur *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiRepP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** the two ids are in inf_blks *)
Lemma in_inf_self : forall s, In (is_self_blk s) (LibInvD.inf_blks s).
Proof. intros s. unfold LibInvD.inf_blks. left. reflexivity. Qed.
Lemma in_inf_win : forall s b, is_window_blk s = Some b -> In b (LibInvD.inf_blks s).
Proof. intros s b E. unfold LibInvD.inf_blks. rewrite E. cbn [LibInvD.oblk]. right. left. reflexivity. Qed.

(** the twin keeps the block ids and the header id (they are in SEQ's core tuple) *)
Lemma seq_ids : forall s s', InflateIeq.SEQ s s' ->
  LibInvD.inf_blks s' = LibInvD.inf_blks s /\ is_head s' = is_head s.
Proof.
  intros s s' (E & _). unfold InflateIeq.icoreq in E. injection E. intros.
  unfold LibInvD.inf_blks. split; [congruence| assumption].
Qed.

(* ===================================================================== *)
(** ** the exact part *)

(** srep_inf_at across agreement on the two blocks, given the z_stream in the new memory *)
Lemma srep_inf_at_frame_gen : forall (m m' : mem) L HA pv z s S W h,
  srep_inf_at m L HA pv z s S W h ->
  (forall a, LibRepP.fp_blks L (LibInvD.inf_blks s) a -> m' (wa a) = m (wa a)) ->
  zsrep m' pv S z -> wr_at psegs m' pv 112 ->   (* r2 (isk_wr r7): the new memory's z_stream is writable *)
  srep_inf_at m' L HA pv z s S W h.
Proof.
  intros m m' L HA pv z s S W h SAt AG ZSm WZm.
  destruct SAt as (ZS & GZ & SC & AR & WN & RG & BLK & WRb & APt & IV).
  pose proof BLK as (GS & GW).
  pose proof IV as (S8 & SLO & SHI & WE & WP & _).
  unfold IS6P.is6_arrays, IS6P.is6_lensA, IS6P.is6_workA, IS6P.is6_codesA in AR.
  destruct AR as (LN & WK & CD).
  unfold IS_SIZE, ISLayout.isl_SIZE in SHI.
  assert (AGT : forall x, S <= x < S + 7176 -> m' (wa x) = m (wa x)).
  { intros x Hx. apply AG. apply (ZRepLawsP.grant_in L (is_self_blk s) S IS_SIZE x); [exact GS| apply in_inf_self| exact Hx]. }
  assert (AGW : W <> 0 -> forall x, W <= x < W + arr_len (is_window s) -> m' (wa x) = m (wa x)).
  { intros WNZ x Hx. apply AG. unfold ogrant_at, ogrant_at_hz in GW. destruct (is_window_blk s) as [b|] eqn:EB.
    - apply (ZRepLawsP.grant_in L b W (arr_len (is_window s)) x); [exact GW| exact (in_inf_win s b EB)| exact Hx].
    - exfalso. exact (WNZ GW). }
  pose proof WRb as (WS & WW & _).
  unfold srep_inf_at, srep_inf_at_hz. repeat match goal with |- _ /\ _ => split end.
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

Lemma srep_inf_x_frame : forall (m m' : mem) L HA pv z s,
  srep_inf_x m L HA pv z s ->
  (forall a, LibRepP.fp_strm pv a \/ LibRepP.fp_blks L (LibInvD.inf_blks s) a -> m' (wa a) = m (wa a)) ->
  srep_inf_x m' L HA pv z s.
Proof.
  intros m m' L HA pv z s (S & W & h & SAt) AG. exists S, W, h.
  pose proof SAt as SA0. destruct SA0 as (_ & _ & _ & _ & _ & _ & _ & (_ & _ & WZ) & _).
  apply (srep_inf_at_frame_gen m m' L HA pv z s S W h SAt); [intros a Ha; apply AG; right; exact Ha| |].
  - destruct SAt as (ZS & _). apply (ZRepLawsP.zsrep_agree m m' pv S z ZS). intros x Hx. apply AG. left.
    unfold LibRepP.fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia.
  - eapply ZRepLawsP.wr_at_agree; [exact WZ|]. intros x Hx. apply AG. left.
    unfold LibRepP.fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia.
Qed.

Lemma srep_inf_x_cur : forall (m : mem) L HA pv z s,
  srep_inf_x m L HA pv z s -> exists ni ai no ao : word, ZRepLawsP.zs_curwP m pv ni ai no ao.
Proof.
  intros m L HA pv z s (S & W & h & ZS & _). unfold zsrep, zsrep_hz in ZS.
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & D5) & _).
  exists ni, ai, no, ao. exact (conj D1 (conj D2 (conj D3 D4))).
Qed.

Lemma srep_inf_x_cur_frame : forall (m m' : mem) L HA pv z s,
  srep_inf_x m L HA pv z s ->
  (forall a, (LibRepP.fp_strm pv a /\ ~ ZRepLawsP.cur_ivlP pv a) \/ LibRepP.fp_blks L (LibInvD.inf_blks s) a ->
             m' (wa a) = m (wa a)) ->
  (exists ni ai no ao : word, ZRepLawsP.zs_curwP m' pv ni ai no ao) ->
  srep_inf_x m' L HA pv z s.
Proof.
  intros m m' L HA pv z s (S & W & h & SAt) AG (ni & ai & no & ao & CUR). exists S, W, h.
  pose proof SAt as SA0. destruct SA0 as (_ & _ & _ & _ & _ & _ & _ & (_ & _ & WZ) & _).
  apply (srep_inf_at_frame_gen m m' L HA pv z s S W h SAt); [intros a Ha; apply AG; right; exact Ha| |].
  - destruct SAt as (ZS & _). apply (ZRepLawsP.zsrep_cur m m' pv S z ni ai no ao ZS); [|exact CUR].
    intros x Hx Hc. apply AG. left. split; [|exact Hc]. unfold LibRepP.fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia.
  - apply (ZdLawsP.wr_at_strm_cur m m' pv ni ai no ao WZ); [| exact CUR].
    intros x Hx Hc. apply AG. left. split; [|exact Hc]. unfold LibRepP.fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia.
Qed.

Lemma srep_inf_x_map : forall (m : mem) L L' HA pv z s,
  srep_inf_x m L HA pv z s -> (forall b, In b (LibInvD.inf_blks s) -> L' b = L b) -> srep_inf_x m L' HA pv z s.
Proof.
  intros m L L' HA pv z s (S & W & h & SAt) EQ. exists S, W, h.
  destruct SAt as (ZS & GZ & SC & AR & WN & RG & BLK & WRb & APt & IV).
  destruct BLK as (GS & GW).
  assert (MV : forall b ptr n, In b (LibInvD.inf_blks s) -> grant_at L b ptr n -> grant_at L' b ptr n).
  { intros b ptr n Hin (blk' & LB' & E' & R'). exists blk'. rewrite (EQ b Hin). exact (conj LB' (conj E' R')). }
  unfold srep_inf_at, srep_inf_at_hz. repeat match goal with |- _ /\ _ => split end; try assumption.
  unfold isk_blocks, isk_blocks_hz. split.
  - apply MV; [apply in_inf_self| exact GS].
  - unfold ogrant_at, ogrant_at_hz in *. destruct (is_window_blk s) as [b|] eqn:EB; [apply MV; [exact (in_inf_win s b EB)| exact GW]| exact GW].
Qed.

(** srep_inf_x reads HA only through gzh_addr at the state's own header id *)
Lemma srep_inf_x_HA_at : forall (m : mem) L HA HA' pv z s,
  srep_inf_x m L HA pv z s -> HA' (is_head s) = HA (is_head s) -> srep_inf_x m L HA' pv z s.
Proof.
  intros m L HA HA' pv z s (S & W & h & SAt) EQ. exists S, W, h.
  destruct SAt as (ZS & GZ & REST). split; [exact ZS|]. split; [|exact REST].
  unfold gzh_addr in *. destruct (is_head s =? 0); [exact GZ|].
  destruct GZ as (P & E & R). rewrite EQ. exact (conj P (conj E R)).
Qed.

Lemma srep_inf_x_HA : forall (m : mem) L HA HA' pv z s,
  srep_inf_x m L HA pv z s -> (forall k, HA k <> None -> HA' k = HA k) -> srep_inf_x m L HA' pv z s.
Proof.
  intros m L HA HA' pv z s (S & W & h & SAt) EQ. exists S, W, h.
  destruct SAt as (ZS & GZ & REST). split; [exact ZS|]. split; [|exact REST].
  unfold gzh_addr in *. destruct (is_head s =? 0); [exact GZ|].
  destruct GZ as (P & E & R). split; [exact P|]. split; [|exact R]. rewrite EQ; [exact E| rewrite E; discriminate].
Qed.

(* ===================================================================== *)
(** ** srep_inf: the laws through the twin *)

(** SI_FRAME_P (LibRepP's srep_inf_frame) *)
Theorem srep_inf_frame_ok : forall (m m' : mem) L HA pv z s,
  srep_inf m L HA pv z s ->
  (forall a, LibRepP.fp_strm pv a \/ LibRepP.fp_blks L (LibInvD.inf_blks s) a -> m' (wa a) = m (wa a)) ->
  srep_inf m' L HA pv z s.
Proof.
  intros m m' L HA pv z s (s' & SQ & X) AG. exists s'. split; [exact SQ|].
  destruct (seq_ids s s' (proj1 SQ)) as (IB & _). apply (srep_inf_x_frame m m' L HA pv z s' X). rewrite IB. exact AG.
Qed.

(** SI_CUR_P: a live stream's four cursor cells *)
Theorem srep_inf_cur_ok : forall (m : mem) L HA pv z s,
  srep_inf m L HA pv z s -> exists ni ai no ao : word, ZRepLawsP.zs_curwP m pv ni ai no ao.
Proof. intros m L HA pv z s (s' & _ & X). exact (srep_inf_x_cur m L HA pv z s' X). Qed.

(** SI_CURF_P: agreement on the z_stream but its cursor bytes and on the two blocks, plus cursor cells in the new memory *)
Theorem srep_inf_cur_frame_ok : forall (m m' : mem) L HA pv z s,
  srep_inf m L HA pv z s ->
  (forall a, (LibRepP.fp_strm pv a /\ ~ ZRepLawsP.cur_ivlP pv a) \/ LibRepP.fp_blks L (LibInvD.inf_blks s) a ->
             m' (wa a) = m (wa a)) ->
  (exists ni ai no ao : word, ZRepLawsP.zs_curwP m' pv ni ai no ao) ->
  srep_inf m' L HA pv z s.
Proof.
  intros m m' L HA pv z s (s' & SQ & X) AG CUR. exists s'. split; [exact SQ|].
  destruct (seq_ids s s' (proj1 SQ)) as (IB & _). apply (srep_inf_x_cur_frame m m' L HA pv z s' X); [| exact CUR].
  rewrite IB. exact AG.
Qed.

(** SI_MAP_P: the id-map law *)
Theorem srep_inf_map_ok : forall (m : mem) L L' HA pv z s,
  srep_inf m L HA pv z s -> (forall b, In b (LibInvD.inf_blks s) -> L' b = L b) -> srep_inf m L' HA pv z s.
Proof.
  intros m L L' HA pv z s (s' & SQ & X) EQ. exists s'. split; [exact SQ|].
  destruct (seq_ids s s' (proj1 SQ)) as (IB & _). apply (srep_inf_x_map m L L' HA pv z s' X). rewrite IB. exact EQ.
Qed.

(** SI_HA_P: agreement at the stream's own header id (lu_new_head's shape); and "keeps every filed key" *)
Theorem srep_inf_HA_at_ok : forall (m : mem) L HA HA' pv z s,
  srep_inf m L HA pv z s -> HA' (is_head s) = HA (is_head s) -> srep_inf m L HA' pv z s.
Proof.
  intros m L HA HA' pv z s (s' & SQ & X) EQ. exists s'. split; [exact SQ|].
  destruct (seq_ids s s' (proj1 SQ)) as (_ & IH). apply (srep_inf_x_HA_at m L HA HA' pv z s' X). rewrite IH. exact EQ.
Qed.

Theorem srep_inf_HA_ok : forall (m : mem) L HA HA' pv z s,
  srep_inf m L HA pv z s -> (forall k, HA k <> None -> HA' k = HA k) -> srep_inf m L HA' pv z s.
Proof.
  intros m L HA HA' pv z s (s' & SQ & X) EQ. exists s'. split; [exact SQ|].
  exact (srep_inf_x_HA m L HA HA' pv z s' X EQ).
Qed.

(** the z_stream read law (U's SREP_INF_ZS) *)
Theorem srep_inf_zs_ok : forall (m : mem) L HA pv z s, srep_inf m L HA pv z s -> exists S, zsrep m pv S z.
Proof. intros m L HA pv z s (s' & _ & S & W & h & ZS & _). exists S. exact ZS. Qed.

(** SI_TIN_P: total_in's cell (P_sync's SREP_INF_TIN_P) *)
Theorem srep_inf_tin_ok : forall (m : mem) L HA pv z s, srep_inf m L HA pv z s ->
  rw_cells DPImg.psegs m (pv + AddrP.o_z_stream__total_in) [C8 (Z_to_bv 64 (zs_total_in z))] /\ 0 <= zs_total_in z < 2^64.
Proof.
  intros m L HA pv z s X. destruct (srep_inf_zs_ok m L HA pv z s X) as (S & ZS). unfold zsrep, zsrep_hz in ZS.
  destruct ZS as (_ & _ & _ & _ & C5 & _ & _ & _ & _ & _ & R & _). exact (conj C5 R).
Qed.

(** SI_MSG_P: msg's cell (P_setdict's / P_sync's SREP_INF_MSG_P; zmsgP is ZdStmtDP.zmsgP's text) *)
Theorem srep_inf_msg_ok : forall (m : mem) L HA pv z s, srep_inf m L HA pv z s ->
  exists ma, zmsgP (zs_msg z) = Some ma /\ rw_cells DPImg.psegs m (pv + AddrP.o_z_stream__msg) [C8 (Z_to_bv 64 ma)].
Proof.
  intros m L HA pv z s X. destruct (srep_inf_zs_ok m L HA pv z s X) as (S & ZS). unfold zsrep, zsrep_hz in ZS.
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & MS & _). exact MS.
Qed.
