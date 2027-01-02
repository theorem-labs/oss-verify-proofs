(* pc-inflate (Part D B-lib,           ): LibRepU's laws for the inflate representation ZiRepU.srep_inf, the inflate
   twins of             's ZdLawsU (whose agreement lemmas, z_stream lemmas and cursor cells it reuses):
   - srep_inf_frame (LibRepU's Hypothesis): memory that agrees on the z_stream and the two blocks keeps srep_inf;
   - srep_inf_map: a block map that agrees on the stream's ids keeps it;
   - srep_inf_cur / srep_inf_cur_frame (                   , unit-d's LibRepU revision): the four cursor cells, and the
     frame law with the cursor bytes carved out and new cursor cells given;
   - srep_inf_HA_at (              , arm 18's lu_new_head: a header-id map that agrees at the stream's own header id
     keeps it) and srep_inf_HA (                one that keeps every filed key keeps it);
   - srep_inf_zs (       , arm 16: SREP_INF_ZS, the inflate twin of        's SREP_DEF_ZS): the z_stream's cells.
   Each is proved for the exact part srep_inf_x first (every part of it reads memory inside the z_stream, the state
   struct's block or the window's), then for srep_inf by unpacking the twin: SEQ keeps the block ids and the header id. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateIeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require IS6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdLawsU.   (* the agreement lemmas, zsrep_agree / zsrep_cur, zs_cur *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require Import ZiRepU.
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
  unfold IS6.is6_arrays, IS6.is6_lensA, IS6.is6_workA, IS6.is6_codesA, Segs6u.s6u_segs in AR, WN.
  destruct AR as (LN & WK & CD).
  unfold IS_SIZE, ISLayout.isl_SIZE in SHI.
  assert (AGT : forall x, S <= x < S + 7176 -> m' (wa x) = m (wa x)).
  { intros x Hx. apply AG. apply (ZdLawsU.grant_in L (is_self_blk s) S IS_SIZE x); [exact GS| apply in_inf_self| exact Hx]. }
  assert (AGW : W <> 0 -> forall x, W <= x < W + arr_len (is_window s) -> m' (wa x) = m (wa x)).
  { intros WNZ x Hx. apply AG. unfold ogrant_at, ogrant_at_hz in GW. destruct (is_window_blk s) as [b|] eqn:EB.
    - apply (ZdLawsU.grant_in L b W (arr_len (is_window s)) x); [exact GW| exact (in_inf_win s b EB)| exact Hx].
    - exfalso. exact (WNZ GW). }
  pose proof WRb as (WS & WW & _).
  unfold srep_inf_at, srep_inf_at_hz. repeat match goal with |- _ /\ _ => split end.
  - exact ZSm.
  - exact GZ.
  - unfold IS6.is6_scalars, Segs6u.s6u_segs in *.
    apply (ZdLawsU.fields_agree_in m m' S _ _ 7176 SC); [exact IS6.is6_layout_within | exact AGT | lia | lia].
  - unfold IS6.is6_arrays, IS6.is6_lensA, IS6.is6_workA, IS6.is6_codesA, Segs6u.s6u_segs.
    split; [|split].
    + eapply ZdLawsU.cells_agree_in; [exact LN | exact AGT | lia | lia | lia | lia | right; cbn; lia].
    + eapply ZdLawsU.cells_agree_in; [exact WK | exact AGT | lia | lia | lia | lia | right; cbn; lia].
    + eapply ZdLawsU.cells_agree_in; [exact CD | exact AGT | lia | lia | lia | lia | right; cbn; lia].
  - unfold Segs6u.s6u_segs. intros WNZ. destruct (WP WNZ) as (WB1 & WLEN & WLO & WHI).
    eapply ZdLawsU.cells_agree_in; [exact (WN WNZ) | exact (AGW WNZ) | lia | lia | lia | lia |].
    destruct (Z_le_gt_dec (arr_len (is_window s)) 0); [left; lia| right; cbn; lia].
  - exact RG.
  - exact BLK.
  - split; [| split].
    + eapply ZdLawsU.wr_at_agree; [exact WS | exact AGT].
    + intros WNZ. eapply ZdLawsU.wr_at_agree; [exact (WW WNZ) | exact (AGW WNZ)].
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
  - destruct SAt as (ZS & _). apply (ZdLawsU.zsrep_agree m m' pv S z ZS). intros x Hx. apply AG. left.
    unfold LibRepP.fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia.
  - eapply ZdLawsU.wr_at_agree; [exact WZ|]. intros x Hx. apply AG. left.
    unfold LibRepP.fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia.
Qed.

Lemma srep_inf_x_cur : forall (m : mem) L HA pv z s,
  srep_inf_x m L HA pv z s -> exists ni ai no ao : word, ZdLawsU.zs_cur m pv ni ai no ao.
Proof.
  intros m L HA pv z s (S & W & h & ZS & _). unfold zsrep, zsrep_hz in ZS.
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & D5) & _).
  exists ni, ai, no, ao. exact (conj D1 (conj D2 (conj D3 D4))).
Qed.

Lemma srep_inf_x_cur_frame : forall (m m' : mem) L HA pv z s,
  srep_inf_x m L HA pv z s ->
  (forall a, (LibRepP.fp_strm pv a /\ ~ ZdLawsU.cur_ivl pv a) \/ LibRepP.fp_blks L (LibInvD.inf_blks s) a ->
             m' (wa a) = m (wa a)) ->
  (exists ni ai no ao : word, ZdLawsU.zs_cur m' pv ni ai no ao) ->
  srep_inf_x m' L HA pv z s.
Proof.
  intros m m' L HA pv z s (S & W & h & SAt) AG (ni & ai & no & ao & CUR). exists S, W, h.
  pose proof SAt as SA0. destruct SA0 as (_ & _ & _ & _ & _ & _ & _ & (_ & _ & WZ) & _).
  apply (srep_inf_at_frame_gen m m' L HA pv z s S W h SAt); [intros a Ha; apply AG; right; exact Ha| |].
  - destruct SAt as (ZS & _). apply (ZdLawsU.zsrep_cur m m' pv S z ni ai no ao ZS); [|exact CUR].
    intros x Hx Hc. apply AG. left. split; [|exact Hc]. unfold LibRepP.fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia.
  - apply (ZdLawsU.wr_at_strm_cur m m' pv ni ai no ao WZ); [| exact CUR].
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

(** LibRepU's srep_inf_frame *)
Theorem srep_inf_frame_ok : forall (m m' : mem) L HA pv z s,
  srep_inf m L HA pv z s ->
  (forall a, LibRepP.fp_strm pv a \/ LibRepP.fp_blks L (LibInvD.inf_blks s) a -> m' (wa a) = m (wa a)) ->
  srep_inf m' L HA pv z s.
Proof.
  intros m m' L HA pv z s (s' & SQ & X) AG. exists s'. split; [exact SQ|].
  destruct (seq_ids s s' (proj1 SQ)) as (IB & _). apply (srep_inf_x_frame m m' L HA pv z s' X). rewrite IB. exact AG.
Qed.

(** the cursor law (                   ): a live stream's four cursor cells *)
Theorem srep_inf_cur_ok : forall (m : mem) L HA pv z s,
  srep_inf m L HA pv z s -> exists ni ai no ao : word, ZdLawsU.zs_cur m pv ni ai no ao.
Proof. intros m L HA pv z s (s' & _ & X). exact (srep_inf_x_cur m L HA pv z s' X). Qed.

(** and its frame law: agreement on the z_stream but its cursor bytes and on the two blocks, plus cursor cells in the new
    memory *)
Theorem srep_inf_cur_frame_ok : forall (m m' : mem) L HA pv z s,
  srep_inf m L HA pv z s ->
  (forall a, (LibRepP.fp_strm pv a /\ ~ ZdLawsU.cur_ivl pv a) \/ LibRepP.fp_blks L (LibInvD.inf_blks s) a ->
             m' (wa a) = m (wa a)) ->
  (exists ni ai no ao : word, ZdLawsU.zs_cur m' pv ni ai no ao) ->
  srep_inf m' L HA pv z s.
Proof.
  intros m m' L HA pv z s (s' & SQ & X) AG CUR. exists s'. split; [exact SQ|].
  destruct (seq_ids s s' (proj1 SQ)) as (IB & _). apply (srep_inf_x_cur_frame m m' L HA pv z s' X); [| exact CUR].
  rewrite IB. exact AG.
Qed.

(** the id-map law *)
Theorem srep_inf_map_ok : forall (m : mem) L L' HA pv z s,
  srep_inf m L HA pv z s -> (forall b, In b (LibInvD.inf_blks s) -> L' b = L b) -> srep_inf m L' HA pv z s.
Proof.
  intros m L L' HA pv z s (s' & SQ & X) EQ. exists s'. split; [exact SQ|].
  destruct (seq_ids s s' (proj1 SQ)) as (IB & _). apply (srep_inf_x_map m L L' HA pv z s' X). rewrite IB. exact EQ.
Qed.

(** the header-id-map laws: agreement at the stream's own header id (lu_new_head's shape), and "keeps every filed key" *)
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

(** the z_stream read law (       , arm 16: SREP_INF_ZS, the inflate twin of        's SREP_DEF_ZS; note_msg reads the msg
    cell) *)
Theorem srep_inf_zs_ok : forall (m : mem) L HA pv z s, srep_inf m L HA pv z s -> exists S, zsrep m pv S z.
Proof. intros m L HA pv z s (s' & _ & S & W & h & ZS & _). exists S. exact ZS. Qed.
