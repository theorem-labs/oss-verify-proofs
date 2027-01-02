(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateIeq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require IS6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiUpdU.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Lemma is6_set_head : forall (m m' : mem) S p s h v,
  IS6.is6_scalars m S p (iset_head s h) -> 0 <= S -> S + IS_SIZE <= 2^64 ->
  (forall x, 0 <= x < 2^64 -> x < S + 56 \/ S + 56 + 8 <= x -> m' (wa x) = m (wa x)) ->
  MemRel.cell psegsUS m' (S + 56) 8 v ->
  IS6.is6_scalars m' S p (iset_head s v).
Proof.
  intros m m' S p s h v SC S0 S1 AG C.
  eapply ZiUpdU.is6_fupd; [exact SC| exact S0| exact S1| exact AG|].
  unfold IS6.is6_layout, IS6.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals. cbn [ZiUpdU.fupd].
  ZiUpdU.fupd_go ltac:(exact C).
Qed.

Lemma srep_inf_at_upd_head : forall (m m' : mem) L HA pv z s s2 S W h h2 a k,
  srep_inf_at m L HA pv z s S W h ->
  (forall x, 0 <= x < 2^64 -> x < a \/ a + k <= x -> m' (wa x) = m (wa x)) -> wmono psegsUS m m' ->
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
      [exact (WN WNZ) | intros x Hx; apply AG; first [solve [clear - Hx WB1 WLEN WLO WHI AP1 AP2 A0 K0 AR AE S8 SLO SHI; lia] | lia] | first [solve [clear - WB1 WLEN WLO WHI S8 SLO SHI; lia] | lia] | first [solve [clear - WB1 WLEN WLO WHI S8 SLO SHI; lia] | lia] | first [solve [clear - WB1 WLEN WLO WHI S8 SLO SHI; lia] | lia] | first [solve [clear - WB1 WLEN WLO WHI S8 SLO SHI; lia] | lia] |].
    destruct (Z_le_gt_dec (arr_len (is_window s)) 0); [left; lia| right; cbn; lia].
  - exact RG2.
  - unfold isk_blocks, isk_blocks_hz. rewrite ESB, EWB, EWN. exact BLK.
  - unfold isk_wr. rewrite EWN. split; [| split].
    + eapply wr_at_transport; [exact WS| exact WM].
    + intros WNZ. eapply wr_at_transport; [exact (WW WNZ)| exact WM].
    + eapply wr_at_transport; [exact WZ| exact WM].    
  - unfold isk_apart. rewrite EWN. exact APt.
  - exact IV2.
Qed.

Lemma seq_upd_head : forall s1 s2 v, InflateIeq.SEQ s1 s2 -> InflateIeq.SEQ (iset_head s1 v) (iset_head s2 v).
Proof.
  intros s1 s2 v SQ. unfold InflateIeq.SEQ, InflateIeq.SEQX in *.
  destruct SQ as (E & R). split; [unfold InflateIeq.icoreq in *; ZiUpdU.isp; injection E; intros; congruence| exact R].
Qed.
