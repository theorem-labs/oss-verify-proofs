(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require StreamSourceA DeflateResetCallA SA_A05_proof_3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA ASpPresSA ArmFrameKitSA A_hsiteS LibRepAP BlkFactsKA ShadowKitA ShzArithA ArmHsetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require deflateReset_siteSA deflateReset_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StreamFields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CoreCallsA ModelFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmReadKitSA LibLawsSlotA LibLawsSlotSetA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require minvc_reframe_hSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A13_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateResetResultA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Section Site.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
#[local] Abbreviation ctx13 := (B.ctx13 resv).
#[local] Abbreviation st13c := (B.st13c LR HP AI).
#[local] Abbreviation st13 := (B.st13 LR HP AI).
#[local] Abbreviation hs13 := B.hs13.
#[local] Abbreviation src13 := B.src13.
#[local] Abbreviation room13 := B.room13.
#[local] Abbreviation adl13 := B.adl13.
#[local] Abbreviation nt_post13 := (B.nt_post13 LR HP AI).
#[local] Abbreviation mNT13 := B.mNT13.
Theorem update : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw : word) (slot : N) (hnv : Z) (z : zstrm) (ds : deflate_state) (pv : Z),
    ctx13 F FB sv -> st13c F FB RNG (hs13 d slot z ds hnv) s m c sv hw ->
    src13 (hs13 d slot z ds hnv) c slot hnv z ds pv hw -> room13 d0 21 (hs13 d slot z ds hnv) ->
    exists islot : Z,
      VAT psegsAS m (V_A F) c /\ vmc_wf c /\ shz0 psegsAS m (V_A F) VSIZE /\ mem_inv psegsAS m
      /\ 0 <= V_A F /\ V_A F + 648 <= 2^47
      /\ hset_findA (mv_h c) 0 16 pv = Some islot
      /\ ((ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE) ->
          forall (n0 : Z) (m1 : mem),
           nth_error (mv_h c) (Z.to_nat islot) = Some (3, pv, n0) ->
           munch [(V_A F + 24 * islot + 208, V_A F + 24 * islot + 216)] m m1 -> wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
           VAT psegsAS m1 (V_A F) (vset_h c (kset_nth (Z.to_nat islot) (mv_h c) (3, pv, Z.land hnv (-257)))) ->
           (exists cx,st13c F FB RNG (hs13 d slot z ds (Z.land hnv (-257))) s m1 cx sv hw /\
             src13 (hs13 d slot z ds (Z.land hnv (-257))) cx slot (Z.land hnv (-257)) z ds pv (wz (Z.land hnv (-257))))
           /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1
           /\ room13 d0 21 (hs13 d slot z ds (Z.land hnv (-257)))
           /\ (forall ad : Z, adl13 RNG m pv ad -> adl13 RNG m1 pv ad)).
Proof.
  intros F FB R d0 d s m c sv hw slot n z ds pv (ok & top & bk & len & reserved)
    (fp & inv & ((lo & mid & df) & out) & fk) (pos & hw_eq & small & nr & at_slot & <-)
    (room & gz & mf & di).
  set (old:=hs13 d slot z ds n) in *. set (ptr:=nthN slot (pws c) 0) in *.
  pose proof (ArmFrameKitSA.arm_site_ofSA F FB ok bk) as (site & _).
  pose proof (ArmHsetSA.hset_openSA LR HP AI ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame)
    ltac:(apply LibLawsSlotA.LR_WORDS_APART_lawA_ok) (arm_ctxA F FB) R old s m c slot z ds n site fp inv small at_slot)
    as (vat & wf & vsh & mi & vpos & vu & va & vmem & vr & vsr & pr & hn & found & physical).
  exists (Z.of_N slot). split;[exact vat|]. split;[exact wf|]. split;[exact vsh|]. split;[exact mi|].
  split;[change (0<V_A F) in vpos;lia|]. split;[exact vu|]. split;[exact found|]. intros status n0 m1 at_old mu mono mi1 vat1.
  set (num:=Z.land n (-257)). set (c':=ArmHsetSA.hsc_HS slot ptr num c).
  set (next:=hs13 d slot z ds num).
  destruct (ArmHsetSA.hset_clear_closeSA LR HP AI ltac:(apply LibLawsSlotSetA.LR_DEF_HN_CLEAR_lawA_ok;exact LibRepFullA.rep_lawsA_full)
    ltac:(apply minvc_reframe_hSA_proof.minvc_reframe_hSA_ok;CoreCallsA.operation_frame)
    (arm_ctxA F FB) R old s m c slot z ds n m1 site inv small at_slot nr status mu mono mi1 vat1) as (inv' & pr').
  assert (sameSlot:ArmHsetSA.def_slot_setHS old slot z ds num=next).
  { unfold ArmHsetSA.def_slot_setHS,old,next,B.hs13. rewrite A_hinsPfA.d_h_sd_hA,A_hinsPfA.sd_h_sd_hA,A_hinsPfA.set_nthN_twiceA. reflexivity. }
  change (MemInvAc LR HP AI (arm_ctxA F FB) R (ArmHsetSA.def_slot_setHS old slot z ds num) s m1 c') in inv'.
  rewrite sameSlot in inv'.
  assert (apart:FB+1024<=V_A F \/ V_A F+SA_V_SIZE<=FB).
  { destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) inv) as (LA & LBL & er & opened).
    exact (proj2 (ArmFrameKitSA.arm_fb_apartSA LR HP AI F FB R old s m c LA LBL er ok opened)). }
  assert (lo0:0<=ac_s1 F).
  { pose proof ok as (_ & a & b & _). pose proof (@ATOP_lo rc). unfold SA_DS_FRAME,ARM_STACK_A in *;lia. }
  assert (same:forall a, ac_s1 F<=a<2^64 -> m1 (Mem.wa a)=m (Mem.wa a)).
  { intros a ha. apply mu. cbn [outside fst snd]. unfold Mem.wa. rewrite unsigned_lit by lia.
    pose proof (ArmReadKitSA.v_belowA (arm_ctxA F FB) site) as bound. change (V_A F+SA_V_SIZE<=ac_lo F) in bound.
    pose proof ok as (_ & _ & floor & _). unfold ARM_STACK_A,SA_DS_FRAME,SA_V_SIZE in *;split;[lia|exact I]. }
  destruct (SA_A05_proof_3.tune_frames05 AI F FB lo mid sv m m1 apart pr' same df fk) as (df' & fk').
  assert (out':rw_cells psegsAS m1 (ac_s1 F+112) [C8 hw]).
  { eapply A_hinsPfA.rw_cells_agreeA;[exact out|]. pose proof (rw_cells_bound _ _ _ _ out) as bound. intros a ha;apply same;lia. }
  assert (nextWF:vm_wf next).
  { destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) inv') as (LA & LB & er & _ & _ & wf' & _);exact wf'. }
  assert (slot':nthN slot (d_h next) h_empty={|h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def z ds);h_n:=num|}).
  { unfold next,B.hs13. rewrite A_hinsPfA.d_h_sd_hA. apply ArmHsetSA.nthN_setHS_same.
    pose proof (vw_h_len _ nextWF). unfold next,B.hs13 in H. rewrite A_hinsPfA.d_h_sd_hA,KitFacts.length_set_nthN in H;lia. }
  assert (pws':pws c'=pws c) by (unfold c';apply (ArmHsetSA.pws_hscHS c slot 3 ptr n num);exact physical).
  split.
  { exists c';split.
    - exact (conj fp (conj inv' (conj (conj (ex_intro _ lo (ex_intro _ mid df')) out') fk'))).
    - unfold src13. split;[exact pos|]. split;[reflexivity|]. split;[exact small|].
      split;[apply B.land_m257_range13;exact nr|]. split;[exact slot'|rewrite pws';reflexivity]. }
  split;[apply ArmHsetSA.presFA_winArmHS;exact pr'|].
  split.
  - split;[exact room|]. split;[exact gz|]. split.
    + rewrite <-sameSlot. apply SA_A05_proof_3.tune_mf_slot05;exact mf.
    + rewrite <-sameSlot. apply deflateReset_siteSA_proof.dinv_set_hDR;[exact di| | | |].
      * change (length (d_h (ArmHsetSA.def_slot_setHS old slot z ds num))=16%nat). now rewrite sameSlot;apply vw_h_len.
      * change (Forall (fun e=>0<=h_kind e<=64 /\ 0<=h_n e<2^64) (d_h (ArmHsetSA.def_slot_setHS old slot z ds num))). now rewrite sameSlot;apply vw_h.
      * rewrite KitFacts.set_nthN_set_nth. apply ArmHsetSA.Forall_set_nthHS;[exact (di_h0 _ di)|cbn [h_kind];discriminate].
      * rewrite KitFacts.set_nthN_set_nth. apply ArmHsetSA.Forall_set_nthHS;[exact (di_bytes _ di)|intros bs [e|e];discriminate].
  - intros ad (_ & _ & range & cell & _). pose proof (DeflateResetResultA.adler (arm_ctxA F FB) R old s m c slot n z ds inv small at_slot)
      as (_ & _ & range' & cell' & _). fold ptr in cell'. pose proof (A_hinsPfA.rw_cells_C8_eqHA _ _ _ _ cell cell') as eqw.
    apply (f_equal bv_unsigned) in eqw. rewrite !unsigned_lit in eqw by lia. subst ad.
    pose proof (DeflateResetResultA.adler (arm_ctxA F FB) R next s m1 c' slot num z ds inv' small slot') as after. now rewrite pws' in after.
Qed.
Theorem clear : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw : word) (slot : N) (hnv : Z) (z : zstrm) (ds : deflate_state) (pv : Z),
    ctx13 F FB sv -> st13c F FB RNG (hs13 d slot z ds hnv) s m c sv hw ->
    src13 (hs13 d slot z ds hnv) c slot hnv z ds pv hw -> room13 d0 21 (hs13 d slot z ds hnv) ->
    exists islot : Z,
      VAT psegsAS m (V_A F) c /\ vmc_wf c /\ shz0 psegsAS m (V_A F) VSIZE /\ mem_inv psegsAS m
      /\ 0 <= V_A F /\ V_A F + 648 <= 2^47
      /\ hset_findA (mv_h c) 0 16 pv = Some islot
      /\ ((ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE) ->
          forall (n0 : Z) (m1 : mem),
           nth_error (mv_h c) (Z.to_nat islot) = Some (3, pv, n0) ->
           munch [(V_A F + 24 * islot + 208, V_A F + 24 * islot + 216)] m m1 -> wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
           VAT psegsAS m1 (V_A F) (vset_h c (kset_nth (Z.to_nat islot) (mv_h c) (3, pv, Z.land hnv (-257)))) ->
           st13 F FB RNG (hs13 d slot z ds (Z.land hnv (-257))) s m1 sv hw
           /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1
           /\ room13 d0 21 (hs13 d slot z ds (Z.land hnv (-257)))
           /\ (forall ad : Z, adl13 RNG m pv ad -> adl13 RNG m1 pv ad)).
Proof.
 intros F FB R d0 d s m c sv hw slot hn z ds pv ctx closed source room.
 destruct (update F FB R d0 d s m c sv hw slot hn z ds pv ctx closed source room) as (i & vat & wf & sh & mi & low & high & found & store).
 exists i. split;[exact vat|]. split;[exact wf|]. split;[exact sh|]. split;[exact mi|]. split;[exact low|]. split;[exact high|]. split;[exact found|].
 intros ok n m1 nth mu mono valid updated. destruct (store ok n m1 nth mu mono valid updated) as ((c' & closed' & _) & rest).
 split;[now exists c'|exact rest].
Qed.
End Site.
