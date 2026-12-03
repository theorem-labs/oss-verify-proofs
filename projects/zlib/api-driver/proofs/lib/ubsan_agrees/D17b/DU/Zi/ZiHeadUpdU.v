(* pc-inflate (Part D,           ): ZiUpdU's kit for a call that files a new header in the state (inflateGetHeader):
   - is6_set_head: the scalars after a store of the head pointer (+48, 8 bytes);
   - srep_inf_at_upd_head: srep_inf_at after a write inside the struct's scalar part that also changes the head (its id
     and the address HA files it under), as ZiUpdU.srep_inf_at_upd for a kept head;
   - seq_upd_head: SEQ across the same head update on both sides. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InflateIeq.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Frame Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require IS6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdLawsU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require Import ZiRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiUpdU.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                          speed (                step 1; proof only) *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Lemma is6_set_head : forall (m m' : mem) S p s h v,
  IS6.is6_scalars m S p (iset_head s h) -> 0 <= S -> S + IS_SIZE <= 2^64 ->
  (forall x, 0 <= x < 2^64 -> x < S + 56 \/ S + 56 + 8 <= x -> m' (wa x) = m (wa x)) ->
  MemRel.cell psegs m' (S + 56) 8 v ->
  IS6.is6_scalars m' S p (iset_head s v).
Proof.
  intros m m' S p s h v SC S0 S1 AG C.
  eapply ZiUpdU.is6_fupd; [exact SC| exact S0| exact S1| exact AG|].
  unfold IS6.is6_layout, IS6.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals. cbn [ZiUpdU.fupd].
  ZiUpdU.fupd_go ltac:(exact C).
Qed.

Lemma srep_inf_at_upd_head : forall (m m' : mem) L HA pv z s s2 S W h h2 a k,
  srep_inf_at m L HA pv z s S W h ->
  (forall x, 0 <= x < 2^64 -> x < a \/ a + k <= x -> m' (wa x) = m (wa x)) -> wmono psegs m m' ->
  S <= a -> 0 <= k -> (a + k <= S + 168 \/ S + 7160 <= a) -> a + k <= S + IS_SIZE ->
  IS6.is6_scalars m' S (ISLayout.ISP pv W) (iset_head s2 h2) ->
  is_lens s2 = is_lens s -> is_work s2 = is_work s -> is_codes s2 = is_codes s -> is_window s2 = is_window s ->
  is_self_blk s2 = is_self_blk s -> is_window_blk s2 = is_window_blk s -> gzh_addr HA (is_head s2) h2 ->
  isk_ranges s2 -> isk_inv s2 S W ->
  srep_inf_at m' L HA pv z s2 S W h2.
Proof.
  intros m m' L HA pv z s s2 S W h h2 a k SAt AG WM A0 K0 AR AE SC2 ELN EWK ECD EWN ESB EWB GZ2 RG2 IV2.
  destruct SAt as (ZS & GZ & SC & ARR & WN & RG & BLK & WRb & APt & IV).
  pose proof IV as (S8 & SLO & SHI & WE & WP & _).
  pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
  unfold IS6.is6_arrays, IS6.is6_lensA, IS6.is6_workA, IS6.is6_codesA, Segs6u.s6u_segs in ARR, WN.
  destruct ARR as (LN & WK & CD).
  unfold isk_apart in APt. unfold IS_SIZE, ISLayout.isl_SIZE in *.
  assert (AGA : forall x, S + 168 <= x < S + 168 + 6992 -> m' (wa x) = m (wa x)) by (intros x Hx; apply AG; lia).
  pose proof WRb as (WS & WW & WZ).
  unfold srep_inf_at, srep_inf_at_hz. repeat match goal with |- _ /\ _ => split end.
  - apply (ZdLawsU.zsrep_agree m m' pv S z ZS). intros x Hx. apply AG; lia.
  - exact GZ2.
  - exact SC2.
  - unfold IS6.is6_arrays, IS6.is6_lensA, IS6.is6_workA, IS6.is6_codesA, Segs6u.s6u_segs.
    rewrite ELN, EWK, ECD. split; [|split].
    + eapply ZdLawsU.cells_agree_in; [exact LN | exact AGA | lia | lia | lia | lia | right; cbn; lia].
    + eapply ZdLawsU.cells_agree_in; [exact WK | exact AGA | lia | lia | lia | lia | right; cbn; lia].
    + eapply ZdLawsU.cells_agree_in; [exact CD | exact AGA | lia | lia | lia | lia | right; cbn; lia].
  - unfold Segs6u.s6u_segs. rewrite EWN. intros WNZ. destruct (WP WNZ) as (WB1 & WLEN & WLO & WHI).
    destruct (proj2 APt WNZ) as (AP1 & AP2).
    eapply ZdLawsU.cells_agree_in with (lo := W) (len := arr_len (is_window s));
      [exact (WN WNZ) | intros x Hx; apply AG; lia | lia | lia | lia | lia |].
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

Lemma seq_upd_head : forall s1 s2 v, InflateIeq.SEQ s1 s2 -> InflateIeq.SEQ (iset_head s1 v) (iset_head s2 v).
Proof.
  intros s1 s2 v SQ. unfold InflateIeq.SEQ, InflateIeq.SEQX in *.
  destruct SQ as (E & R). split; [unfold InflateIeq.icoreq in *; ZiUpdU.isp; injection E; intros; congruence| exact R].
Qed.
