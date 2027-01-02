(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require MutateAllocationAU MutateFileEndAU MutateReportFrameAU MutatePrintSitesAU
    MutateOutputWalkAU DriverAstrRetainedPendingAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA ArmFrameKitSA DriverRuntimeKitA DriverCloseSiteA DriverDispatchA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require MutateModel.
From Stdlib Require String.
Import (notations) String.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Module Inv := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Frame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.MutateReportFrameAU.
Module Walk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.MutateOutputWalkAU.
Module RunKit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.
Local Notation label := (DslBytes.s "  out"%string).
Section Report.
Context {rc:runConstT} (resv:list (Z*Z)) (close:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv).
Definition tree bit bs := bindD (zreport psa_so set_so_psa label 0 bs) (fun _=>MutateFileEndAU.tree resv bit bs).
Theorem run F FB R0 R (d0 d:DS) s m0 m c sv lo mid la lb er bit q bs (mask link t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9 s10 s11 t3 t4 t5 t6:word) fr fc :
  MutateAllocationAU.base resv F FB sv R0 d0 m0 -> fpA F R -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
  Inv.MemInvAo (DriverAstrRetainedPendingAU.view bs q) HP AI (arm_ctxA F FB) R d s m c la lb er ->
  dinv d -> dframeA F FB lo mid sv m -> dfkA FB m ->
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m -> ArmKitPA.mfSA 1 d0 d ->
  rw_cells psegsAUS m (ac_s1 F+40) [C8 (wz q)] -> 0<zlength bs<=65536 -> Forall (fun b=>0<=b<256) bs -> frm0 fc ->
  implMDA R (tree bit bs d) s (MutateAllocationAU.final F FB R0 d0 m0 sv)
     (MS (arm_regsSAU F FB mask link (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
       (wz (MutateModel.kind bit)) (wz (V_A F)) (wz (zlength bs)) s9 s10 s11 t3 t4 t5 t6)
       fr (wz Walk.note_return) fc None m (seg_rom psegsAUS)).
Proof.
  intros (ctx & _ & room & _ & _ & runtime & _) fp prior inv di df fake kept budget slot amount bytes round.
  pose proof ctx as (ok & top & block & count & reserve).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok block) as (site & free0 & free3 & _).
  pose proof (Frame.payload (arm_ctxA F FB) R d s m c la lb er bs q inv (proj1 amount)) as (data & ptr & below & clean & read & sh).
  pose proof inv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & _).
  pose proof ok as (align & low & depth & ceiling & _ & _ & _ & arena & _).
  pose proof (MutateAllocationAU.C.hn_num23 resv F FB sv ctx) as (_ & endsp & _).
  assert (div:ac_s1 F mod 16=0) by (clear -align top;unfold SAU_DS_FRAME in top;Z.div_mod_to_equations;lia).
  pose proof (@ATOP_lo rc) as floor. pose proof (@ATOP_hi rc) as limit.
  assert (sp_range:HIGHMEM_LO<=ac_s1 F) by (clear -top low depth floor;unfold HIGHMEM_LO,ARM_STACK_A,SAU_DS_FRAME in *;lia).
  assert (rng:ExecF.rng R (ac_s1 F+40) 80).
  { eapply ExecF.rng_sub;[exact (proj1 fp)|unfold ARM_STACK_A,SAU_DS_FRAME in top,depth;lia|unfold SAU_DS_FRAME in top;lia]. }
  pose proof room as ((rm0 & alloc & out) & prog).
  pose proof (ArmKitPA.mf_out_bytesA _ _ _ budget) as ob.
  assert (space:d_out_bytes d+239<2^63) by (clear -out ob;unfold ARM_OUT_MAX,ARM_NOTES_MAX in out;lia).
  set (l:=firstn 239 (DslState.report_line label 0 bs)).
  assert (len:0<=zlength l<=239) by (unfold l,zlength;rewrite length_firstn;lia).
  apply MutateAllocationAU.C.implMDA_prefix23. unfold arm_regsSAU. eapply Walk.report;
    [exact mi|exact slot|exact sp_range|clear -endsp;lia|exact rng|]. apply ExecF.evtF_done.
  unfold tree. eapply MutateAllocationAU.C.implMDA_bindD23.
  - eapply (MutatePrintSitesAU.report resv close bs q ltac:(clear -ptr below limit amount;lia)
       (arm_ctxA F FB) R d s m c label bs AddrAUS.d___str__41 q 0 (ac_s1 F));
      first [exact site|exact fp|solve [exists la,lb,er;exact inv]|exact free0|exact free3|exact div|exact data|exact bytes|exact ptr|exact round|exact space|idtac].
    + change (ac_sp F-ARM_STACK_A+OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.NOTE_STACK_A<=ac_s1 F).
      unfold SAU_DS_FRAME in top. unfold ARM_STACK_A,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.NOTE_STACK_A;lia.
    + change (ac_s1 F<=ac_sp F-32);unfold SAU_DS_FRAME in top;lia.
    + vm_compute;reflexivity.
    + vm_compute;lia.
    + lia.
    + clear -below limit;lia.
    + clear -limit below;unfold ATOP_MAX in limit;lia.
    + left;change (q+zlength bs<=ac_lo F);lia.
    + intros _;exact read.
    + intros _;exact sh.
    + intros _;exact clean.
  - intros u dx sx rx ms (growth & raw).
    destruct (Frame.resume resv F FB sv R d m c lo mid bs q Walk.report_return (wz q) (wz (MutateModel.kind bit))
        (wz (V_A F)) (wz (zlength bs)) s9 s10 s11 l u dx sx rx ms ctx fp df fake slot di space len
        ltac:(apply bv_eq;vm_compute;reflexivity) growth raw)
      as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr' & fc' & mx & cx & -> & round' & fpx & (la' & lb' & er' & inv') & df' & fake' & pres & _ & frame & valid).
    cbn [snd] in inv',frame,valid.
    assert (total:ArmKitPA.mfSA 2 d0 dx) by (eapply (ArmKitPA.mf_transA 1 1);[exact budget|exact frame|lia|lia]).
    pose proof (MutateAllocationAU.C.presFA_trans23 AI _ _ _ _ _ kept pres) as pres0.
    pose proof inv' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & gs & _).
    eapply (MutateFileEndAU.run resv close F FB R0 rx d0 dx sx m0 mx cx sv lo mid la' lb' er' bit q bs);
      first [exact ok|exact top|exact block|exact count|exact fpx|exact inv'|exact valid|exact df'|exact fake'|exact pres0|exact total|exact bytes|exact reserve|exact round'|idtac].
    + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;[exact prior|exact growth].
    + now rewrite (ArmKitPA.mf_progA _ _ _ total).
    + clear -ptr below limit amount;lia.
    + clear -amount;lia.
    + exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep _ _ m0 mx runtime pres0 gs).
    + pose proof (ArmKitPA.mf_alloc_nA _ _ _ total) as spent;clear -alloc spent;unfold ARM_TICKS_MAX,GzCloseM.GZCLOSE_TICKS_S in *;lia.
Qed.
End Report.
