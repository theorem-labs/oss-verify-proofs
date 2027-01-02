(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SnapshotPrivateA SnapshotRaisedA CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_vnvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
Import ListNotations.
Open Scope Z_scope.
Module Raised := SnapshotRaisedA.
Section Keep.
Context {rc : runConstT}.
Definition nd (d : DS) (pc : option Z) := match pc with None => d | Some p => sd_pc d p end.
Definition nc (c : vmc) (pc : option Z) := match pc with None => c | Some p => set_pc c p end.
Lemma lower F R d st m c : MemInvAc LR HP AI (Raised.run_ctxSA F) R d st m c ->
  stk psegsAS m (ac_lo F) (ac_sp F) -> stk_shz0 psegsAS m (ac_sp F) ARM_STACK_A -> stk_shw psegsAS m (ac_sp F) ARM_STACK_A ->
  MemInvAc LR HP AI F R d st m c.
Proof.
  intros upper stk' sz sw. apply MemInvAc_iff in upper. destruct upper as (la & lbl & er & MO).
  apply MemInvAc_iff. exists la,lbl,er.
  destruct MO as (V & REL & WF & CH & SCR & HPm & LR' & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                    & SZ0 & SW0 & tail).
  exact (conj V (conj REL (conj WF (conj CH (conj SCR (conj HPm (conj LR' (conj AEF (conj SO (conj PAY (conj CFG (conj IB1
             (conj IB2 (conj IB3 (conj ERR (conj SPC (conj MEMI (conj stk' (conj AUX (conj RTC (conj sz (conj sw tail)))))))))))))))))))))).
Qed.
Lemma client F K SPE a : spctx_okSA F K SPE -> aclientA AI F (winFSA F SPE) a ->
  aclientA AI (Raised.run_ctxSA F) (winVA (Raised.run_ctxSA F)) a.
Proof.
  intros SP HC. close_ctxSA F K SPE SP. unfold SA_V_SIZE in VLO. assert (bound : ac_sp F+416<=SPE) by (destruct CS;lia).
  unfold aclientA in *. unfold Raised.run_ctxSA. cbn [ac_sp ac_lb ac_fk].
  destruct HC as [[H1 H2]|[H|[(b & Hb & Hr & NW)|[H|(a' & Ha' & NW & E)]]]].
  - left. unfold winFSA in H2. split; [lia|]. unfold winVA,V_A,SA_V_SIZE in *. cbn [ac_fr]. unfold ARM_STACK_A in ALS. lia.
  - right;left;exact H.
  - right;right;left. exists b;split;[exact Hb|]. split;[exact Hr|]. intros WV. exact (NW (winVA_winFSA F SPE a WV)).
  - right;right;right;left;exact H.
  - right;right;right;right;exists a'. split;[|split;[|exact E]].
    + destruct Ha' as [X|X];[left|right;exact X]. unfold winFSA in NW. lia.
    + intros WV. exact (NW (winVA_winFSA F SPE a' WV)).
Qed.
Lemma keep F K SPE R d st m m' c k s sv pc :
  spctx_okSA F K SPE -> MemInvAc LR HP AI F R d st m c -> sprivSA F SPE k s sv m ->
  munch (SnapshotPrivateA.writes F) m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
  VAT psegsAS m' (V_A F) (nc c pc) -> (match pc with None=>True | Some p=>d_pc d<=p<=d_fe d end) ->
  MemInvAc LR HP AI F R (nd d pc) st m' (nc c pc) /\ sprivSA F SPE k s sv m' /\ presFA AI F (winFSA F SPE) m m'.
Proof.
  intros SP MC PRIV MU WM MI VAT' range. pose proof (SnapshotPrivateA.cells F K SPE k s sv m m' SP PRIV MU WM) as PRIV'.
  set (up := Raised.run_ctxSA F). set (W := SnapshotPrivateA.writes F) in MU.
  pose proof (Raised.minvc_to_runSA LR HP AI F K SPE k s sv R d st m c SP PRIV MC) as UP. fold up in UP.
  pose proof (Raised.run_ctx_siteSA F K SPE SP) as site; fold up in site.
  apply MemInvAc_iff in UP,MC. destruct UP as (la & lbl & er & UO); destruct MC as (l0 & l1 & e0 & MO).
  pose proof UO as (V & REL & WF & CH & SCR & HEAP & LIB & Cnt & SO & PAY & CFG & I1 & I2 & I3 & ERR & SPC & M0 & STU & AUX & RT & SZU & SWU & SZV & GLOB & VH & ENV & EV & SYS & BUF & GZ & rem).
  pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST & _ & _ & SZ & SW & _).
  close_ctxSA F K SPE SP.
  assert (geom : win_vs up (ac_sp F-48) W).
  { unfold win_vs, W, SnapshotPrivateA.writes, up, Raised.run_ctxSA. cbn [ac_sp ac_fr V_A].
    constructor;[left;change (V_A F <= V_A F+16 /\ V_A F+24<=V_A F+SA_V_SIZE);unfold SA_V_SIZE;lia|].
    do 3 (constructor; [right;cbn [fst snd];lia|]);constructor. }
  assert (room : ac_lo up+4096<=ac_sp F-48) by (unfold up, Raised.run_ctxSA;cbn [ac_lo];unfold ARM_STACK_A;lia).
  pose proof (warmA_of_vsSA up _ _ geom room) as WA.
  assert (HA : win_amem W).
  { eapply win_vs_amem;[exact geom|exact RV| |].
    - unfold HIGHMEM_LO,ARM_STACK_A in *;lia.
    - unfold up, Raised.run_ctxSA;cbn [ac_sp];destruct CS;lia. }
  assert (DJ : forall a n,a+n<=V_A F -> disjoint_from W a n).
  { intros a n B. eapply disjoint_from_vs;[exact geom|left;exact B|left;unfold ARM_STACK_A,SA_V_SIZE in *;lia]. }
  assert (S0 : scr_ivsA la []) by (intros iv []).
  assert (ST' : stk psegsAS m' (ac_lo F) (ac_sp F)) by (eapply A_dkitF.stk_wmonoA;[exact ST|lia|exact WM]).
  assert (STU' : stk psegsAS m' (ac_lo up) (ac_sp up)).
  { eapply A_dkitF.stk_wmonoA;[exact STU|unfold up, Raised.run_ctxSA;cbn [ac_lo];unfold ARM_STACK_A in *;lia|exact WM]. }
  assert (SZ' : stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A).
  { unfold stk_shz0 in *. eapply shz0_munch_band;[exact SZ|exact MU|exact HA| | |];unfold ARM_STACK_A in *;lia. }
  assert (SZU' : stk_shz0 psegsAS m' (ac_sp up) ARM_STACK_A).
  { unfold stk_shz0 in *. eapply shz0_munch_band;[exact SZU|exact MU|exact HA| | |];unfold up, Raised.run_ctxSA;cbn [ac_sp];unfold ARM_STACK_A in *;destruct CS;lia. }
  assert (SW' : stk_shw psegsAS m' (ac_sp F) ARM_STACK_A) by (unfold stk_shw,shw in *;eapply wr_at_transport;eassumption).
  assert (REL' : vm_rel HP (ac_pay up) (ac_cfg up) (nd d pc) (nc c pc)).
  { destruct pc;cbn [nd nc];[vm_rel_fromA REL|exact REL]. }
  assert (WF' : vm_wf (nd d pc)).
  { destruct pc;cbn [nd];[destruct WF;constructor;dvcbnA;try assumption;lia|exact WF]. }
  split.
  - apply (lower F R (nd d pc) st m' (nc c pc)); try assumption.
    eapply (minvc_close_armA LR HP AI ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame)
      ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame) up R d (nd d pc) st st m m' W [] c (nc c pc) la lbl er UO site MU WM WA S0 MI STU');
      first [exact SZU'|exact VAT'|exact REL'|exact WF'|solve [destruct pc;reflexivity]|solve [destruct pc;exact GZ]|idtac].
    + eapply stdout_file_munchA;[exact SO|exact MU|apply DJ|apply DJ];unfold V_A,SA_V_OFF;lia.
    + eapply scratch_okA_munchD;[exact SCR|destruct pc;reflexivity|exact MU|apply DJ;unfold V_A,SA_V_OFF;lia..|].
      intros b HB. assert (HI : In b (ac_lb up ++ la ++ lbl)) by (apply in_or_app;right;apply in_or_app;left;exact HB).
      pose proof (V_apart_blk AI up 0 R st la lbl m HEAP site b HI) as H.
      pose proof (blkA_range AI (ac_L up) R (psa_m st) up la lbl m b HEAP HI) as (_ & _ & BR).
      eapply disjoint_from_vs;[exact geom|exact H|left;unfold up,Raised.run_ctxSA in BR;cbn [ac_lo ac_sp ac_L] in BR; unfold ARM_STACK_A in *;lia].
    + eapply sys_cells_imgSA;[destruct pc;exact SYS|exact MU|]. apply DJ;lia.
    + eapply sbufs_cellsA_img;[exact BUF|exact MU|]. apply DJ;lia.
  - split;[exact PRIV'|]. pose proof (presF_armA AI up R st la lbl m m' W [] HEAP site MU WM WA S0) as PR.
    intros a B C. apply PR;[exact B|exact (client F K SPE a SP C)].
Qed.
End Keep.
