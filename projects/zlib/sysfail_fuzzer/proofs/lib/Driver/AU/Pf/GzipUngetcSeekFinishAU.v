(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchLayoutAU GzipFetchIndexedAU GzipSkipLayoutEntryAU.
 
From Stdlib Require Import List ZArith Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame MState Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzUngetcRunS ZHooksS GzipUngetcStoredModel GzipBufferedUngetc GzipGetsSkipResult
  GzReadM GzBoundS GzRunFacts GzRunS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRdOpsP GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU GzDpostMonoAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcStoreAU GzipUngetcStoredAU GzipReadRetryReportAU
  GzipFreadInertAU GzipGetcReadTraceAU GzipGetcIdleAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA RTlsA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU ZliftSKitA AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcSeekReturnAU GzipUngetcNativeFiledAU GzipUngetcSeekActionAU
  DriverAstrUngetcServiceSiteAU GzipGetsNativeSkipAU GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcTail GzipUngetcSeekModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcInvokeAU.
Import ListNotations. Local Open Scope Z_scope.
Module Seek := GzipUngetcSeekActionAU.
Module File := GzipUngetcNativeFiledAU.
Module Service := DriverAstrUngetcServiceSiteAU.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation go := (Service.link Service.Seek).
Local Notation ret := (wz SAU_A42_walk.SA42_RET_UNG).
Section Driver.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation raw := (fun F FB R d s m c (_:list word) (_:N) (_:DslState.handle zobj) g p ch s9 s10 =>
  File.returned F FB R d s m c p g ch s9 s10).
Lemma reaches : Seek.resumed_to resv raw.
Proof.
  intros F FB R d s m c sv idx e g p ch low s8 s9 s10 fc
    ok top block len fp memory frame fake inv cursor budget frm range src steps bounds file reserved kit
    absent active limit valid lower geo foot saved [code h] dx sx Rx last state.
  pose proof state as (la & lib & libx & fc0 & fcx & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 &
    t3 & t4 & t5 & t6 & fr & mm & gh & es & physical & execution & log & relation & events & costs & tick & fresh & survived & has_space & outcome & count & schedule & config & clock_tick &
    opened & parent & pin & low_h & high_h & hand & slots & outer & listed & _ & _ & rep).
  assert (cases:(0<=ch /\ code=0) \/ (ch<0 \/ code=(-1))).
  { destruct outcome as [->|[-> _]],(Z_lt_dec ch 0);intuition lia. }
  pose proof (proj1 outer) as (growth & checked & whole & _).
  assert (spword:bv_unsigned (wz(ac_s1 F))=ac_s1 F) by (apply unsigned_lit;lia).
  rewrite spword in whole.
  assert (below:stk image mm (ac_lo F) (ac_s1 F + -64)) by
    (apply (proj1 (stk_split image mm _ (ac_s1 F + -64) _ whole ltac:(pose proof (proj1 geo);lia)))).
  assert (foot1:GzRdOpsNrLeafPfAU.nrl_fpA Rx 64 (ac_s1 F)).
  { split;[eapply Zone.rng_fpk;[exact growth|exact (proj1 foot)|apply Zone.zapart_img;vm_compute;discriminate]
    |eapply Zone.rng_fpk;[exact growth|exact (proj2 foot)|apply Zone.zapart_atop;pose proof (proj1 geo);
      destruct (proj1 parent) as (_ & _ & _ & _ & _ & _ & _ & _ & floor & _);change (ATOP+4096<=ac_lo F) in floor;lia]]. }
  destruct cases as [[nonnegative returned]|reject].
  { pose proof (has_space returned) as space.
    subst code last. pose proof relation as (model_inv & order & self);cbn [snd] in order,self.
    pose proof (GzipGetsSkipResult.tick_bound g 0 h) as max_ticks. assert (counter:d_alloc_n d<=d_alloc_n dx<=d_alloc_n d+7) by lia.
    assert (members:forall b,In b (gz_blks h) -> In b (gz_blks g) \/ d_alloc_n d<=Z.of_N b).
    { intros b hit. pose proof (Permutation_in b order hit) as kept.
      destruct (GzRunFacts.gz_kept_incl es (gz_blks g) b kept) as [old|born];[now left|right].
      eapply GzLiftSeqP.gzl_granted_ge;[exact events|pose proof (vw_alloc_n _ (di_wf _ inv));lia|unfold ARM_TICKS_MAX in budget;lia|exact born]. }
    assert (with_io:GzipGetcIdleAU.native_post Seek.depth (wz(ac_s1 F)) (wz RATP_A) (ac_L F) R (ac_lb F++la) lib (ac_fk(arm_ctxA F FB))
      (fun a=>GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g a \/ GzReadP.in_buf AddrAUS.d_sc_io 0 a) (ac_lo F) m sx dx mm libx fcx (ac_ab F) Rx).
    { eapply GzDpostMonoAU.gz_call_post_monoA;[apply GzCallInstSAU.gzc_apres_monoA|exact outer|intros;now left]. }
    pose proof (proj1 (GzipReadRetryReportAU.next_budget resv Seek.depth GzRdOpsP.GZUNGETC_TICKS_W GzRdOpsP.GZUNGETC_TICKS_W (ac_L F) R Rx m
      mm s sx d dx (ac_lb F++la) lib libx (ac_fk(arm_ctxA F FB)) ret (wz(ac_s1 F)) fc0 fcx (ac_lo F) (ac_ab F) p g 0 ret eq_refl
      ltac:(unfold Seek.depth,ARM_STACK_A,SAU_DS_FRAME;lia) ltac:(lia) parent pin hand with_io schedule config (proj1 counter)
      ltac:(unfold ARM_TICKS_MAX,GzRdOpsP.GZUNGETC_TICKS_W in *;lia))) as before.
    assert (bounded:GzBoundS.gz_bndU h).
    { pose proof (proj1 (proj2 (proj1 hand)) (proj1 active)) as (prior & _). pose proof space as (mode & _ & room).
      pose proof model_inv as [[rh _] _]. eapply (GzipUngetcStoredModel.bounded (d_steps d) g h);try eassumption;[|lia].
      pose proof (di_wf _ inv) as vm;pose proof (vw_steps _ vm);pose proof (vw_budget _ vm);pose proof (vw_step_max _ vm);lia. }
    destruct (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) memory) as [plain _].
    destruct (GzipFreadInertAU.native_frame F FB R d s m c idx e g p ok top block fp plain inv src) as (_ & _ & _ & _ & _ & _ & apart & _).
    assert (heap_stack:ATOP<=ac_s1 F-64) by (pose proof ok as (_ & floor & deep & _ & _ & _ & _ & atop & _);unfold ARM_STACK_A,SAU_DS_FRAME in *;lia).
    destruct (File.access _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p h (proj1 (proj1 src)) outer rep) as (_ & handle_fp & _).
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD
      Rx _ ZHooksD.G0 (GzUngetcRunS.ug_tail ch (0,h)) (GzipBufferedUngetc.result ch h) dx sx _ _).
    { intros;apply GzipUngetcTail.outcome;assumption. }
    unfold GzipBufferedUngetc.result;rewrite (proj2 (Z.ltb_ge ch 0) nonnegative).
    eapply GzipUngetcSeekReturnAU.buffered;[lia|exact (proj1 foot1)|]. intros y1 y2.
    assert (conditions:GzipGetcInvokeAU.conditions h).
    { split;[|intros zero;pose proof (proj1 (proj2 space));lia].
      exact (GzipUngetcSeekModel.after_skip GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) g 0 h (ZHooksS.gs0 d) gh
        (proj1 (proj1 (proj2 active))) execution (proj1 space)). }
    eapply (GzipUngetcStoreAU.push resv Seek.depth F FB Rx dx sx mm la libx h p ch low);
      try solve [eassumption|exact (proj1 src)|lia|pose proof ok as (_ & _ & _ & _ & _ & _ & _ & floor & _);pose proof (proj1 geo);lia].
    intros final i0 i1 i2 b1 b2 b3 b4 b5 b6 b7 i3 i4 i5 i6 now put. set (out:=GzipBufferedUngetc.pushed ch h) in *.
    pose proof (GzipUngetcStoredModel.owned ch h) as [self_out blocks_out];fold out in self_out,blocks_out.
    destruct now as (outrep & rh_out & (wb_out & wq_out & ui_out) & copy_out).
    assert (out_heap:GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (d_blocks dx) libx) out libx).
    { unfold GzStateBlkA.gz_in_heapA;rewrite blocks_out;exact (proj2 rep). }
    pose proof (GzipGetcReadTraceAU.returned_handle dx libx final p [] out (conj (conj outrep rh_out) (conj wq_out (conj ui_out copy_out)))
      out_heap wb_out) as final_handle.
    pose proof (GzipUngetcStoredAU.join resv Seek.depth GzRdOpsP.GZUNGETC_TICKS_W GzRdOpsP.GZUNGETC_TICKS_W (ac_L F) R Rx m mm final s sx d dx
      (ac_lb F++la) lib libx (ac_fk(arm_ctxA F FB)) ret (wz(ac_s1 F)) (wz RATP_A) fc0 fcx (ac_lo F) (ac_ab F) p g h out
      ltac:(unfold Seek.depth,ARM_STACK_A,SAU_DS_FRAME;lia) parent hand before rep outer listed fresh survived self members (proj1 counter)
      self_out blocks_out put) as combined.
    exists la,lib,libx,final,fcx,fr,ret,i0,i1,i2,b1,b2,b3,b4,b5,b6,b7,s8,i3,i4,i5,i6.
    split;[replace (ret_pc ret) with ret by (apply bv_eq;vm_compute;reflexivity);reflexivity|]. split;[exact opened|]. split;[exact hand|].
    split;[lia|]. split;[rewrite (proj1 active);exact (proj1 rh_out)|]. exact (conj final_handle (conj listed combined)). }
  subst last.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD
    Rx _ ZHooksD.G0 (GzUngetcRunS.ug_tail ch (code,h)) (-1,h) dx sx _ _).
  { unfold GzUngetcRunS.ug_tail;cbn [fst snd];destruct reject as [neg| ->];
      [rewrite (proj2 (Z.ltb_lt _ _) neg);destruct (code=?-1);reflexivity|rewrite Z.eqb_refl;reflexivity]. }
  eapply GzipUngetcSeekReturnAU.reject;[exact range|exact reject|exact limit|exact checked|exact below|exact geo|exact foot1|exact slots|].
  intros b1 b2;apply ExecF.evtF_done. unfold File.returned.
  exists la,lib,libx,mm,fcx,fr,ret,t0,t1,t2,b1,b2,a3,a4,a5,a6,a7,s8,t3,t4,t5,t6.
  split;[replace (ret_pc ret) with ret by (apply bv_eq;vm_compute;reflexivity);reflexivity|].
  split;[exact opened|]. split;[exact hand|]. split;[lia|].
  split;[rewrite (proj1 active);exact (proj1 (proj1 (proj1 (proj1 relation))))|].
  exact (conj rep (conj listed outer)).
Qed.

Theorem call : GzipSkipLayoutEntryAU.indexed resv Seek.child -> Service.entry resv Service.Seek.
Proof.
  intros native F FB R d s m c sv idx e g p ch low t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 fr fc
    ok top block len fp memory frame fake inv cursor budget frm range src steps bounds file reserved kit absent active limit valid lower geo foot saved.
  eapply (File.run resv F FB R d s m c sv idx e g p ch s9 s10);try solve [eassumption|exact (proj1 active)].
  eapply (Seek.call_to resv raw native reaches F FB R d s m c sv idx e g p ch low
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 fr fc);eassumption.
Qed.
End Driver.
