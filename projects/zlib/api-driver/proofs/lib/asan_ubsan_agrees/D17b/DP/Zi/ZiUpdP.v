(*         (Part D,           ): writes into the inflate state struct on the set-16 PLAIN image, for ZI_P's writing calls
   (inflateUndermine, inflateValidate, inflatePrime, ...): the twin of pc-inflate's             , over IS6P / ZiRepP.
   Made by                               (token renames; every name here carries a Pu suffix). As U:
   - fupdPu / is6_fupdPu: the scalar list after a write [a, a + k), field by field;
   - srep_inf_at_updPu: srep_inf_at after a write inside the struct's scalar part, given the scalars at the new state;
   - seq_upd_*Pu: SEQ across the same core-field update on both sides;
   - struct_blkPu: the struct's block is one of LB's. NEW. *)
(*                      (         's G10 speed helper,      /     (2),     (3)): SPEED-ONLY SUPERSEDES of          's
   d4c8bc7c (                   row l.200, 2.054 s u). Statements unchanged; the only change: in srep_inf_at_updPu's window
   case, the side goals of `eapply ZRepLawsP.cells_agree_in` are each proved by lia over the window / update-range facts
   (clear -), not over the whole context. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateIeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Frame Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP ZRepLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require HookP.   (*      HookP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiLawsP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** ** cells of the struct (ZiKillU's helpers, here so that the zi_libDU calls do not need KILL_INF_U's files) *)
Lemma wr_at_subPu : forall (m : mem) A n A' n', wr_at psegs m A n -> A <= A' -> A' + n' <= A + n -> 0 <= n' -> wr_at psegs m A' n'.
Proof.
  intros m A n A' n' (H0 & H1 & H) L1 L2 L3. split; [lia|]. split; [lia|]. intros j Hj.
  replace (A' + j) with (A + (A' - A + j)) by lia. apply H. lia.
Qed.

(** an is6 cell inside the struct's writable range is an rw cell *)
Lemma cell_rw_C8Pu : forall (m : mem) a v A n, MemRel.cell psegs m a 8 v -> wr_at psegs m A n -> A <= a -> a + 8 <= A + n ->
  rw_cells psegs m a [C8 (Z_to_bv 64 v)].
Proof.
  intros m a v A n C W L1 L2. pose proof W as (W0 & W1 & _).
  split; [apply (CellBridge.cell_ro_cells_C8 psegs); [exact C| lia| lia]|]. cbn. eapply wr_at_subPu; [exact W| lia| lia| lia].
Qed.
Lemma cell_rw_C4Pu : forall (m : mem) a v A n, MemRel.cell psegs m a 4 v -> wr_at psegs m A n -> A <= a -> a + 4 <= A + n ->
  rw_cells psegs m a [C4 (Z_to_bv 64 v)].
Proof.
  intros m a v A n C W L1 L2. pose proof W as (W0 & W1 & _).
  split; [apply (CellBridge.cell_ro_cells_C4 psegs); [exact C| lia| lia]|]. cbn. eapply wr_at_subPu; [exact W| lia| lia| lia].
Qed.

(** SEQ's core tuple keeps the mode and the two block ids *)
Lemma seq_core3Pu : forall s s', InflateIeq.SEQ s s' ->
  is_mode s' = is_mode s /\ is_self_blk s' = is_self_blk s /\ is_window_blk s' = is_window_blk s.
Proof. intros s s' (E & _). unfold InflateIeq.icoreq in E. injection E. intros. repeat split; assumption. Qed.

(** the record's projections through its setters *)
Ltac ispPu := cbn [iset_sane iset_wrap iset_hold iset_bits iset_head
  is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
  is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
  is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk is_reqwrap is_reqbits].

(** ** a field list after one write [a, a + k) *)
Fixpoint fupdPu (a k : Z) (m' : mem) (A : Z) (L : list (Z * nat)) (vs vs' : list Z) : Prop :=
  match L, vs, vs' with
  | [], [], [] => True
  | (o, w) :: L', v :: t, v' :: t' =>
      ((v' = v /\ (A + o + Z.of_nat w <= a \/ a + k <= A + o)) \/ MemRel.cell psegs m' (A + o) w v') /\ fupdPu a k m' A L' t t'
  | _, _, _ => False
  end.

Lemma fields_fupdPu : forall (m m' : mem) a k A L vs vs' size,
  MemRel.fields psegs m A L vs -> MemRel.layout_within L size = true ->
  (forall x, 0 <= x < 2^64 -> x < a \/ a + k <= x -> m' (wa x) = m (wa x)) ->
  fupdPu a k m' A L vs vs' -> 0 <= A -> A + size <= 2^64 -> MemRel.fields psegs m' A L vs'.
Proof.
  intros m m' a k A L. induction L as [|[o w] L IH]; intros vs vs' size HF HL AG HU A0 A1.
  - destruct vs; [|destruct HF]. destruct vs'; [exact I| destruct HU].
  - destruct vs as [|v vs]; [destruct HF|]. destruct vs' as [|v' vs']; [destruct HU|].
    destruct HF as [C HF]. destruct HU as [HU1 HU].
    cbn [MemRel.layout_within] in HL. apply andb_prop in HL as [HL HL']. apply andb_prop in HL as [H0 H1].
    apply Z.leb_le in H0. apply Z.leb_le in H1.
    split; [| exact (IH vs vs' size HF HL' AG HU A0 A1)].
    destruct HU1 as [[-> D] | C']; [| exact C'].
    apply (ZRepLawsP.cell_agree m m' _ w _ C); [intros x Hx; apply AG; lia | lia | lia].
Qed.

Lemma is6_fupdPu : forall (m m' : mem) a k S p s s',
  IS6P.is6_scalars m S p s -> 0 <= S -> S + IS_SIZE <= 2^64 ->
  (forall x, 0 <= x < 2^64 -> x < a \/ a + k <= x -> m' (wa x) = m (wa x)) ->
  fupdPu a k m' S IS6P.is6_layout (IS6P.is6_vals s p S) (IS6P.is6_vals s' p S) ->
  IS6P.is6_scalars m' S p s'.
Proof.
  intros m m' a k S p s s' SC S0 S1 AG HU. unfold IS6P.is6_scalars in *.
  unfold IS_SIZE, ISLayout.isl_SIZE in S1.
  exact (fields_fupdPu m m' a k S _ _ _ 7176 SC IS6P.is6_layout_within AG HU S0 S1).
Qed.

(** discharge a computed [fupdPu]: the unchanged fields by disjointness, the written ones by the given cells *)
Ltac fupd_goPu Cs :=
  repeat match goal with
  | |- True => exact I
  | |- _ /\ _ => split
  | |- _ \/ _ => first [left; split; [reflexivity| cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia] | right; Cs]
  end.

(** the scalars after a store of the sane flag (+7144) / the wrap word (+16) *)
Lemma is6_set_sanePu : forall (m m' : mem) S p s h v,
  IS6P.is6_scalars m S p (iset_head s h) -> 0 <= S -> S + IS_SIZE <= 2^64 ->
  (forall x, 0 <= x < 2^64 -> x < S + 7160 \/ S + 7160 + 4 <= x -> m' (wa x) = m (wa x)) ->
  MemRel.cell psegs m' (S + 7160) 4 v ->
  IS6P.is6_scalars m' S p (iset_head (iset_sane s v) h).
Proof.
  intros m m' S p s h v SC S0 S1 AG C.
  eapply is6_fupdPu; [exact SC| exact S0| exact S1| exact AG|].
  unfold IS6P.is6_layout, IS6P.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals. cbn [fupdPu].
  fupd_goPu ltac:(exact C).
Qed.

Lemma is6_set_wrapPu : forall (m m' : mem) S p s h v,
  IS6P.is6_scalars m S p (iset_head s h) -> 0 <= S -> S + IS_SIZE <= 2^64 ->
  (forall x, 0 <= x < 2^64 -> x < S + 16 \/ S + 16 + 4 <= x -> m' (wa x) = m (wa x)) ->
  MemRel.cell psegs m' (S + 16) 4 v ->
  IS6P.is6_scalars m' S p (iset_head (iset_wrap s v) h).
Proof.
  intros m m' S p s h v SC S0 S1 AG C.
  eapply is6_fupdPu; [exact SC| exact S0| exact S1| exact AG|].
  unfold IS6P.is6_layout, IS6P.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals. cbn [fupdPu].
  fupd_goPu ltac:(exact C).
Qed.

(** the scalars after stores of hold (+80, 8 bytes) and bits (+88, 4 bytes): one write range [S + 96, S + 108) *)
Lemma is6_set_hold_bitsPu : forall (m m' : mem) S p s h vh vb,
  IS6P.is6_scalars m S p (iset_head s h) -> 0 <= S -> S + IS_SIZE <= 2^64 ->
  (forall x, 0 <= x < 2^64 -> x < S + 96 \/ S + 96 + 12 <= x -> m' (wa x) = m (wa x)) ->
  MemRel.cell psegs m' (S + 96) 8 vh -> MemRel.cell psegs m' (S + 104) 4 vb ->
  IS6P.is6_scalars m' S p (iset_head (iset_bits (iset_hold s vh) vb) h).
Proof.
  intros m m' S p s h vh vb SC S0 S1 AG CH CB.
  eapply is6_fupdPu; [exact SC| exact S0| exact S1| exact AG|].
  unfold IS6P.is6_layout, IS6P.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals. cbn [fupdPu].
  fupd_goPu ltac:(first [exact CH| exact CB]).
Qed.

(** zlib 1.4 (                 ; ZiUpdU's twins): the requested wrap's cell (S + 20; ISLayout's entry 32), and the
    scalars after stores of the wrap word and the requested wrap (inflateValidate at 1.4): one write range
    [S + 16, S + 24) *)
Lemma is6_reqwrap_cellPu : forall (m : mem) S p s, IS6P.is6_scalars m S p s -> MemRel.cell psegs m (S + 20) 4 (is_reqwrap s).
Proof. intros m S p s H. exact (MemRel.fields_nth psegs m S _ _ 32 20 4%nat _ H eq_refl eq_refl). Qed.

Lemma is6_set_wrap_reqwrapPu : forall (m m' : mem) S p s h v v2,
  IS6P.is6_scalars m S p (iset_head s h) -> 0 <= S -> S + IS_SIZE <= 2^64 ->
  (forall x, 0 <= x < 2^64 -> x < S + 16 \/ S + 16 + 8 <= x -> m' (wa x) = m (wa x)) ->
  MemRel.cell psegs m' (S + 16) 4 v -> MemRel.cell psegs m' (S + 20) 4 v2 ->
  IS6P.is6_scalars m' S p (iset_head (iset_reqwrap (iset_wrap s v) v2) h).
Proof.
  intros m m' S p s h v v2 SC S0 S1 AG C C2.
  eapply is6_fupdPu; [exact SC| exact S0| exact S1| exact AG|].
  unfold IS6P.is6_layout, IS6P.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals. cbn [fupdPu].
  fupd_goPu ltac:(first [exact C| exact C2]).
Qed.

(** the one-cell munch the stepper leaves, as pointwise agreement *)
Lemma munch_one_agPu : forall a k (m m' : mem), munch [(a, a + k)] m m' ->
  forall x, 0 <= x < 2^64 -> x < a \/ a + k <= x -> m' (wa x) = m (wa x).
Proof.
  intros a k m m' MU x Hx Ho. apply MU. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I].
Qed.

(** ** srep_inf_at after one write into the struct's scalars *)
Lemma srep_inf_at_updPu : forall (m m' : mem) L HA pv z s s2 S W h a k,
  srep_inf_at m L HA pv z s S W h ->
  (forall x, 0 <= x < 2^64 -> x < a \/ a + k <= x -> m' (wa x) = m (wa x)) -> wmono psegs m m' ->
  S <= a -> 0 <= k -> (a + k <= S + 168 \/ S + 7160 <= a) -> a + k <= S + IS_SIZE ->
  IS6P.is6_scalars m' S (ISLayout.ISP pv W) (iset_head s2 h) ->
  is_lens s2 = is_lens s -> is_work s2 = is_work s -> is_codes s2 = is_codes s -> is_window s2 = is_window s ->
  is_self_blk s2 = is_self_blk s -> is_window_blk s2 = is_window_blk s -> is_head s2 = is_head s ->
  isk_ranges s2 -> isk_inv s2 S W ->
  srep_inf_at m' L HA pv z s2 S W h.
Proof.
  intros m m' L HA pv z s s2 S W h a k SAt AG WM A0 K0 AR AE SC2 ELN EWK ECD EWN ESB EWB EHD RG2 IV2.
  destruct SAt as (ZS & GZ & SC & ARR & WN & RG & BLK & WRb & APt & IV).
  pose proof IV as (S8 & SLO & SHI & WE & WP & _).
  pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
  unfold IS6P.is6_arrays, IS6P.is6_lensA, IS6P.is6_workA, IS6P.is6_codesA in ARR, WN.
  destruct ARR as (LN & WK & CD).
  unfold isk_apart in APt. unfold IS_SIZE, ISLayout.isl_SIZE in *.
  assert (AGA : forall x, S + 168 <= x < S + 168 + 6992 -> m' (wa x) = m (wa x)) by (intros x Hx; apply AG; lia).
  pose proof WRb as (WS & WW & WZ).
  unfold srep_inf_at, srep_inf_at_hz. repeat match goal with |- _ /\ _ => split end.
  - apply (ZRepLawsP.zsrep_agree m m' pv S z ZS). intros x Hx. apply AG; lia.
  - rewrite EHD. exact GZ.
  - exact SC2.
  - unfold IS6P.is6_arrays, IS6P.is6_lensA, IS6P.is6_workA, IS6P.is6_codesA.
    rewrite ELN, EWK, ECD. split; [|split].
    + eapply ZRepLawsP.cells_agree_in; [exact LN | exact AGA | lia | lia | lia | lia | right; cbn; lia].
    + eapply ZRepLawsP.cells_agree_in; [exact WK | exact AGA | lia | lia | lia | lia | right; cbn; lia].
    + eapply ZRepLawsP.cells_agree_in; [exact CD | exact AGA | lia | lia | lia | lia | right; cbn; lia].
  - unfold DPImg.psegs. rewrite EWN. intros WNZ. destruct (WP WNZ) as (WB1 & WLEN & WLO & WHI).
    destruct (proj2 APt WNZ) as (AP1 & AP2).
    (*           speed fix (    (2)): each lia over the window / update-range facts only *)
    eapply ZRepLawsP.cells_agree_in with (lo := W) (len := arr_len (is_window s));
      [exact (WN WNZ) | intros x Hx; apply AG; clear - Hx WB1 WLEN WLO WHI AP1 AP2 A0 K0 AR AE S8 SLO SHI; lia
      | clear - WB1 WLEN WLO WHI S8 SLO SHI; lia | clear - WB1 WLEN WLO WHI S8 SLO SHI; lia
      | clear - WB1 WLEN WLO WHI S8 SLO SHI; lia | clear - WB1 WLEN WLO WHI S8 SLO SHI; lia |].
    destruct (Z_le_gt_dec (arr_len (is_window s)) 0); [left; lia| right; cbn; lia].
  - exact RG2.
  - unfold isk_blocks, isk_blocks_hz. rewrite ESB, EWB, EWN. exact BLK.
  - unfold isk_wr. rewrite EWN. split; [| split].
    + eapply wr_at_transport; [exact WS| exact WM].
    + intros WNZ. eapply wr_at_transport; [exact (WW WNZ)| exact WM].
    + eapply wr_at_transport; [exact WZ| exact WM].   (* isk_wr r7: the z_stream *)
  - unfold isk_apart. rewrite EWN. exact APt.
  - exact IV2.
Qed.

(** ** SEQ across the same update on both sides *)
Lemma seq_upd_sanePu : forall s1 s2, InflateIeq.SEQ s1 s2 -> InflateIeq.SEQ (iset_sane s1 1) (iset_sane s2 1).
Proof.
  intros s1 s2 SQ. unfold InflateIeq.SEQ, InflateIeq.SEQX in *.
  destruct SQ as (E & C & LL & LO & LW & LE & LB & LD & LY & A1 & A2 & A3 & A4 & LN & CL & CD & WD & WDW & HV).
  split; [unfold InflateIeq.icoreq in *; ispPu; injection E; intros; congruence|].
  split; [exact C|]. split; [exact LL|]. split; [exact LO|]. split; [exact LW|]. split; [exact LE|]. split; [exact LB|].
  split; [exact LD|]. split; [exact LY|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [exact A4|]. split; [exact LN|]. split; [exact CL|]. split; [exact CD|]. split; [exact WD|].
  split; [unfold InflateIeq.WDW in *; destruct WDW as (W1 & _ & W3); split; [exact W1|]; split; [reflexivity| exact W3]| exact HV].
Qed.

Lemma seq_upd_wrapPu : forall s1 s2 v, InflateIeq.SEQ s1 s2 ->
  (InflateIeq.live_check (iset_wrap s1 v) = true -> InflateIeq.live_check s1 = true) ->
  InflateIeq.SEQ (iset_wrap s1 v) (iset_wrap s2 v).
Proof.
  intros s1 s2 v SQ LC. unfold InflateIeq.SEQ in *.
  apply (InflateIeq.SEQX_mono (InflateIeq.live_check s1)); [exact LC|].
  unfold InflateIeq.SEQX in *.
  destruct SQ as (E & C & LL & LO & LW & LE & LB & LD & LY & A1 & A2 & A3 & A4 & LN & CL & CD & WD & WDW & HV).
  split; [unfold InflateIeq.icoreq in *; ispPu; injection E; intros; congruence|].
  split; [exact C|]. split; [exact LL|]. split; [exact LO|]. split; [exact LW|]. split; [exact LE|]. split; [exact LB|].
  split; [exact LD|]. split; [exact LY|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [exact A4|]. split; [exact LN|]. split; [exact CL|]. split; [exact CD|]. split; [exact WD|].
  split; [exact WDW| exact HV].
Qed.

Lemma seq_upd_hold_bitsPu : forall s1 s2 vh vb, InflateIeq.SEQ s1 s2 ->
  InflateIeq.SEQ (iset_bits (iset_hold s1 vh) vb) (iset_bits (iset_hold s2 vh) vb).
Proof.
  intros s1 s2 vh vb SQ. unfold InflateIeq.SEQ, InflateIeq.SEQX in *.
  destruct SQ as (E & C & LL & LO & LW & LE & LB & LD & LY & A1 & A2 & A3 & A4 & LN & CL & CD & WD & WDW & HV).
  split; [unfold InflateIeq.icoreq in *; ispPu; injection E; intros; congruence|].
  split; [exact C|]. split; [exact LL|]. split; [exact LO|]. split; [exact LW|]. split; [exact LE|]. split; [exact LB|].
  split; [exact LD|]. split; [exact LY|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [exact A4|]. split; [exact LN|]. split; [exact CL|]. split; [exact CD|]. split; [exact WD|].
  split; [exact WDW| exact HV].
Qed.

(** zlib 1.4: SEQ does not read the requested wrap, so the two sides may store different values *)
Lemma seq_upd_reqwrapPu : forall s1 s2 v v', InflateIeq.SEQ s1 s2 -> InflateIeq.SEQ (iset_reqwrap s1 v) (iset_reqwrap s2 v').
Proof.
  intros s1 s2 v v' SQ. unfold InflateIeq.SEQ, InflateIeq.SEQX in *.
  destruct SQ as (E & C & LL & LO & LW & LE & LB & LD & LY & A1 & A2 & A3 & A4 & LN & CL & CD & WD & WDW & HV).
  split; [unfold InflateIeq.icoreq in *; unfold iset_reqwrap; ispPu; injection E; intros; congruence|].
  split; [exact C|]. split; [exact LL|]. split; [exact LO|]. split; [exact LW|]. split; [exact LE|]. split; [exact LB|].
  split; [exact LD|]. split; [exact LY|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [exact A4|]. split; [exact LN|]. split; [exact CL|]. split; [exact CD|]. split; [exact WD|].
  split; [exact WDW| exact HV].
Qed.

(** ** isk_ranges / isk_inv across the two updates *)
(** walk a conjunction hypothesis and the goal's conjunction in step: each piece is the old one, or by lia *)
Ltac conj_mapPu H :=
  lazymatch type of H with
  | ?A /\ ?B => let H1 := fresh in let H2 := fresh in destruct H as [H1 H2]; split; [first [exact H1 | lia] | conj_mapPu H2]
  | _ => first [exact H | lia]
  end.

Lemma isk_ranges_sanePu : forall s, isk_ranges s -> isk_ranges (iset_sane s 1).
Proof.
  intros s RG. unfold isk_ranges in *. ispPu. conj_mapPu RG.
Qed.

Lemma isk_ranges_wrapPu : forall s v, isk_ranges s -> -2^31 <= v < 2^31 -> isk_ranges (iset_wrap s v).
Proof.
  intros s v RG V. unfold isk_ranges in *. ispPu. conj_mapPu RG.
Qed.

Lemma isk_ranges_hold_bitsPu : forall s vh vb, isk_ranges s -> 0 <= vh < 2^64 -> 0 <= vb < 64 -> vh < 2 ^ vb ->
  isk_ranges (iset_bits (iset_hold s vh) vb).
Proof. intros s vh vb RG H1 H2 H3. unfold isk_ranges in *. ispPu. conj_mapPu RG. Qed.

Lemma isk_inv_hold_bitsPu : forall s vh vb S W, isk_inv s S W -> isk_inv (iset_bits (iset_hold s vh) vb) S W.
Proof. intros s vh vb S W IV. exact IV. Qed.

(** zlib 1.4: neither isk_ranges nor isk_inv reads the requested wrap *)
Lemma isk_ranges_reqwrapPu : forall s v, isk_ranges s -> isk_ranges (iset_reqwrap s v).
Proof. intros s v RG. exact RG. Qed.
Lemma isk_inv_reqwrapPu : forall s v S W, isk_inv s S W -> isk_inv (iset_reqwrap s v) S W.
Proof. intros s v S W IV. exact IV. Qed.

Lemma isk_inv_sanePu : forall s S W, isk_inv s S W -> isk_inv (iset_sane s 1) S W.
Proof. intros s S W IV. exact IV. Qed.

Lemma isk_inv_wrapPu : forall s v S W, isk_inv s S W -> isk_inv (iset_wrap s v) S W.
Proof. intros s v S W IV. exact IV. Qed.

(** ** the stored int: a cell is its value mod 2^32; the values inflateValidate stores *)
Lemma cell_eqm32Pu : forall (m : mem) a v v', MemRel.cell psegs m a 4 v -> v mod 2^32 = v' mod 2^32 -> MemRel.cell psegs m a 4 v'.
Proof.
  intros m a v v' C E. unfold MemRel.cell in *. rewrite C. f_equal.
  rewrite <- (Z_to_le_bytes_mod 4 v 32) by (cbn; lia). rewrite <- (Z_to_le_bytes_mod 4 v' 32) by (cbn; lia).
  rewrite E. reflexivity.
Qed.

(** [lwu ; andi -5 ; sw] *)
Lemma and_path_valPu : forall w,
  bv_unsigned (Z_to_bv 64 (Z.land (bv_unsigned (zx32 (Z_to_bv 64 w))) 18446744073709551611)) mod 2^32
  = Z.land w (Z.lnot 4) mod 2^32.
Proof.
  intros w. unfold zx32. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  replace 18446744073709551611 with (Z.lnot 4 mod 2^64) by reflexivity.
  apply Z.bits_inj'. intros n Hn. destruct (Z.lt_ge_cases n 32) as [Lt|Ge].
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.land_spec. rewrite !Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

(** [ori 4 ; sw] on the sign-extended int *)
Lemma or_path_valPu : forall w,
  bv_unsigned (Z_to_bv 64 (Z.lor (Z.land w 18446744073709551615) 4)) mod 2^32 = Z.lor w 4 mod 2^32.
Proof.
  intros w. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  apply Z.bits_inj'. intros n Hn. destruct (Z.lt_ge_cases n 32) as [Lt|Ge].
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.lor_spec. rewrite !Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

(** an int masked or flagged below bit 31 stays an int *)
Lemma land_signed32Pu : forall w k, -2^31 <= w < 2^31 -> Z.shiftr k 31 = -1 -> -2^31 <= Z.land w k < 2^31.
Proof.
  intros w k Hw Hk.
  assert (E : Z.land w k / 2^31 = w / 2^31).
  { rewrite <- !Z.shiftr_div_pow2 by lia. rewrite Z.shiftr_land, Hk, Z.land_m1_r. reflexivity. }
  lia.
Qed.

Lemma lor_signed32Pu : forall w k, -2^31 <= w < 2^31 -> Z.shiftr k 31 = 0 -> -2^31 <= Z.lor w k < 2^31.
Proof.
  intros w k Hw Hk.
  assert (E : Z.lor w k / 2^31 = w / 2^31).
  { rewrite <- !Z.shiftr_div_pow2 by lia. rewrite Z.shiftr_lor, Hk, Z.lor_0_r. reflexivity. }
  lia.
Qed.

(** the live check across a wrap update that keeps a zero wrap zero *)
Lemma live_check_wrapPu : forall s v, (v <> 0 -> is_wrap s <> 0) ->
  InflateIeq.live_check (iset_wrap s v) = true -> InflateIeq.live_check s = true.
Proof.
  intros s v H LC. unfold InflateIeq.live_check in *. cbv zeta in *. cbn [iset_wrap is_mode is_wrap is_flags] in LC.
  (* SEQ respec: the wrap test now sits under the mode / flags test; the DICT / header part is the same on both sides *)
  destruct (Z.eqb_spec v 0) as [EV|NV].
  - cbn [negb] in LC. rewrite andb_false_r, orb_false_r in LC. rewrite LC. reflexivity.
  - rewrite (proj2 (Z.eqb_neq (is_wrap s) 0) (H NV)).
    cbn [negb] in LC |- *. rewrite andb_true_r in LC |- *. exact LC.
Qed.

(** ** the struct's block is one of LB's *)
Lemma struct_blkPu : forall (L : N -> option block) (LB : list block) s S,
  grant_at L (is_self_blk s) S IS_SIZE ->
  (forall b blk, In b (LibInvD.inf_blks s) -> L b = Some blk -> In blk LB) ->
  exists blk, In blk LB /\ blk_addr blk <= S /\ S + IS_SIZE <= blk_addr blk + blk_size blk.
Proof.
  intros L LB s S (blk & EL & ES & EH) IBL. exists blk.
  split; [apply (IBL (is_self_blk s)); [apply ZiLawsP.in_inf_self| exact EL]|].
  unfold HookP.HOOK_HDR, ZRepP.HOOK_HDR in ES. lia.
Qed.

(** ** the window's block is one of LB's *)
Lemma window_blkPu : forall (L : N -> option block) (LB : list block) s W n,
  ogrant_at L (is_window_blk s) W n -> W <> 0 ->
  (forall b blk, In b (LibInvD.inf_blks s) -> L b = Some blk -> In blk LB) ->
  exists blk, In blk LB /\ blk_addr blk <= W /\ W + n <= blk_addr blk + blk_size blk.
Proof.
  intros L LB s W n G WNZ IBL. unfold ogrant_at, ogrant_at_hz in G. destruct (is_window_blk s) as [b|] eqn:EB; [|exfalso; exact (WNZ G)].
  destruct G as (blk & EL & ES & EH). exists blk.
  split; [apply (IBL b); [exact (ZiLawsP.in_inf_win s b EB)| exact EL]|].
  unfold HookP.HOOK_HDR, ZRepP.HOOK_HDR in ES. lia.
Qed.
