(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchLayoutA GzipFetchIndexedA GzipUngetcLayoutInvokeA.
 
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame MState Mem ZBridge Cells Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzUngetcRunS ZHooksS GzipUngetcStoredModel GzipBufferedUngetc GzipUngetcOperation
  GzReadM GzBoundS GzGrowS_proof GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRdOpsP GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcStoreA GzipUngetcStoredA GzipReadRetryReportA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzRdOpsKSA GzDpostMonoA AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA RTlsA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA ZliftSKitA AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcSeekReturnA GzipUngetcNativeFiledA GzipUngetcSeekActionA
  GzipUngetcServiceSiteA GzipGetsNativeFetchA GzipUngetcLookCallA GzipGetcReadTraceA GzipSkipCallStateA GzipUngetcSkipInvokeA GzSkipWalkA GzipUngetcSkipSetupA SA_A42_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcTail.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcInvokeA.
Import ListNotations. Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallInstSA GzStackDepthsSA GzRepsCA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
Module Seek := GzipUngetcSeekActionA.
Module File := GzipUngetcNativeFiledA.
Module Service := GzipUngetcServiceSiteA.
Module C := GzCallInstSA.
Module U := GzipSkipCallStateA.
Module W := GzSkipWalkA.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAS.
Local Notation ret := (wz SA_A42_walk.SA42_RET_UNG).
Local Notation thread := (wz RATP_A).
Local Notation fp_of d lib p g := (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Section Driver.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation post := (U.post C.gzc_glob_shzA).
Local Notation raw := (fun F FB R d s m c sv (_:N) (_:DslState.handle zobj) g p ch s9 s10 s11 =>
  File.from_base F FB R d s m c sv p g ch s9 s10 s11).
Lemma reaches : Seek.resumed_to resv raw.
Proof.
  intros F FB R d s m c sv idx e g p ch low s8 s9 s10 s11 fc
    ok top block len fp memory frame fake inv cursor budget frm range src steps bounds file absent reserved kit
    active limit valid lower geo foot original spill [code h] dx sx Rx last state.
  pose proof state as (la & lib & start & memory1 & frame1 & fake1 & opened & edits & writes & kept & hand & parent & slots & pin & allocation & has_space &
    libx & ((inner & listed & maps & footprint & schedule & config & alloc) & rep & (ids & owned & unique) &
    invariant & lowpos & highpos & files & middle & gzblock & gzfoot & locale & ticks) & pc).
  assert (cases:(0<=ch /\ code=0) \/ (ch<0 \/ code=(-1))).
  { unfold GzipUngetcSkipInvokeA.pc_result in pc. destruct (code=?0) eqn:test.
    - apply Z.eqb_eq in test;destruct (Z_lt_dec ch 0);intuition lia.
    - right;right;exact (proj1 pc). }
  destruct invariant as (rh & (wb & wq & ui) & msg & copy & eof & stationary0 & _).
  assert (new:handle (ms_mem last) dx libx p h).
  { apply (GzipGetcReadTraceA.returned_handle dx libx (ms_mem last) p [] h);[exact (conj (conj rep rh) (conj wq (conj ui copy)))| |exact wb].
    split;[exact ids|]. split;[|exact unique]. intros b hit. destruct (owned b hit) as (k & mapped & _).
    exists k;split;[exact mapped|now apply LibBlkMapA.bmapA_In in mapped]. }
  assert (weak:post Seek.child (wz(ac_s1 F-192)) thread (ac_L F) R (ac_lb F++la) lib (ac_fk(arm_ctxA F FB))
      (fun a=>fp_of d lib p g a \/ False) (ac_lo F) start sx dx (ms_mem last) libx (ms_fcsr last) (ac_ab F) Rx).
  { rewrite Z.max_l in inner by (unfold Seek.child,Seek.depth,GzStackDepthsSA.GZERROR_STACK_SA,ARM_STACK_A,SA_DS_FRAME;lia).
    destruct inner as [(a & b & v & k & e0 & f & j & i & x & l & cap & rt & [glob newpin] & rest) meta].
    split;[|exact meta]. exact (conj a (conj b (conj v (conj k (conj e0 (conj f (conj j (conj i
      (conj x (conj l (conj cap (conj rt (conj glob rest))))))))))))). }
  assert (spword:bv_unsigned (wz(ac_s1 F))=ac_s1 F) by (apply unsigned_lit;lia).
  lazymatch type of slots with rw_cells _ _ _ ?cells =>
    pose proof (GzipUngetcLookCallA.frame resv 192 Seek.depth Seek.child 0 (ac_L F) R Rx start s d (ac_lb F++la) lib
      (ac_fk(arm_ctxA F FB)) ret (wz(ac_s1 F)) thread fc (ac_lo F) (ac_ab F) p g sx dx (ms_mem last) libx (ms_fcsr last) cells) as restore end.
  rewrite spword in restore. destruct (restore ltac:(lia) eq_refl ltac:(unfold Seek.child,Seek.depth,ARM_STACK_A,SA_DS_FRAME;lia)
    eq_refl eq_refl parent hand slots weak) as [_ outer].
  destruct cases as [[nonnegative successful]|reject].
  { assert (space:GzipUngetcTail.space h) by exact (has_space successful).
    subst code. destruct allocation as (fresh & survived & same_self & members & post_low & high & stationary & counter).
    assert (with_io:post Seek.depth (wz(ac_s1 F)) thread (ac_L F) R (ac_lb F++la) lib (ac_fk(arm_ctxA F FB))
      (fun a=>fp_of d lib p g a \/ GzReadP.in_buf AddrAS.d_sc_io 0 a) (ac_lo F) start sx dx (ms_mem last) libx (ms_fcsr last) (ac_ab F) Rx).
    { eapply GzDpostMonoA.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact outer|intros;now left]. }
    pose proof (proj1 (GzipReadRetryReportA.next_budget resv Seek.depth 0 GzRdOpsP.GZUNGETC_TICKS_W (ac_L F) R Rx start
      (ms_mem last) s sx d dx (ac_lb F++la) lib libx (ac_fk(arm_ctxA F FB)) ret (wz(ac_s1 F)) fc (ms_fcsr last) (ac_lo F)
      (ac_ab F) p g 0 ret eq_refl ltac:(unfold Seek.depth,ARM_STACK_A,SA_DS_FRAME;lia) ltac:(lia) parent pin hand with_io
      schedule config (proj1 counter) ltac:(unfold ARM_TICKS_MAX,GzRdOpsP.GZUNGETC_TICKS_W in *;lia))) as before.
    assert (bounded:GzBoundS.gz_bndU h).
    { pose proof (proj1 (proj2 (proj1 hand)) (proj1 active)) as (prior & _). pose proof space as (_ & _ & room).
      eapply (GzipUngetcStoredModel.bounded (d_steps d) g h);try eassumption;[|lia].
      pose proof (di_wf _ inv) as vm;pose proof (vw_steps _ vm);pose proof (vw_budget _ vm);pose proof (vw_step_max _ vm);lia. }
    assert (hinv:GzRdOpsKSA.rdo_hpreKA h).
    { exact (conj rh (conj (conj wb (conj wq ui)) (conj msg (conj copy (conj eof (conj stationary0 bounded)))))). }
    assert (all_heap:GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (d_blocks dx) libx) h ((ac_lb F++la)++libx)).
    { destruct (proj2 new) as (idsx & all & apart). split;[exact idsx|];split;[|exact apart].
      intros b member. destruct (all b member) as (k & at_k & in_lib);exists k;split;[exact at_k|apply in_or_app;now right]. }
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD
      Rx _ ZHooksD.G0 (GzUngetcRunS.ug_tail ch (0,h)) (GzipBufferedUngetc.result ch h) dx sx _ _).
    { intros;apply GzipUngetcTail.outcome;assumption. }
    eapply GzipUngetcSeekReturnA.buffered with (ch:=ch)(p:=p)(top:=ac_s1 F)(lo:=ac_lo F);[lia|exact limit|exact middle|exact pc|].
    intros link t0 t1 t2 u0 a0 a1 a2 a3 a4 a5 a6 a7 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 fr saved0 spill0.
    pose proof (GzipUngetcStoreA.push resv Seek.depth (ac_L F) Rx (ms_mem last) sx dx (ac_lb F++la) libx
      (ac_fk(arm_ctxA F FB)) (ac_lo F) (ac_ab F) h ch p _
      ret (wz (ac_s1 F)) (wz (ac_gp F)) thread (wz (ac_sp F)) (wz(ac_s1 F)) (wz FB) (wz(shadow_of FB)) (wz(V_A F))
      (wz(FB+224)) (wz p) (wz ch) s8 s9 s10 s11 link t0 t1 t2 u0 a0 a1 a2 a3 a4 a5 a6 a7 u4 u5 u6 u7 u8 u9 u10 u11
      t3 t4 t5 fr (ms_fcsr last) ltac:(unfold Seek.depth,ARM_STACK_A,SA_DS_FRAME;lia) (proj1 (proj1 src)) ltac:(lia) before
      rep all_heap hinv space ltac:(rewrite spword;exact saved0) ltac:(rewrite spword;exact spill0)) as physical.
    rewrite spword in physical.
    unfold GzipBufferedUngetc.result in physical |- *;rewrite (proj2 (Z.ltb_ge ch 0) nonnegative) in physical |- *.
    set (out:=GzipBufferedUngetc.pushed ch h) in *. eapply ExecF.evtF_mono;[exact physical|].
    intros result (i0 & i1 & i2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & i3 & i4 & i5 & i6 & final & -> & put & _ & now & _).
    pose proof (GzipUngetcStoredModel.owned ch h) as [self_out blocks_out];fold out in self_out,blocks_out.
    destruct now as (rep_out & rh_out & (wb_out & wq_out & ui_out) & copy_out).
    assert (out_heap:GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (d_blocks dx) libx) out libx).
    { unfold GzStateBlkA.gz_in_heapA;rewrite blocks_out;exact (proj2 new). }
    pose proof (GzipGetcReadTraceA.returned_handle dx libx final p [] out (conj (conj rep_out rh_out) (conj wq_out (conj ui_out copy_out)))
      out_heap wb_out) as final_handle.
    pose proof (GzipUngetcStoredA.join resv Seek.depth 0 GzRdOpsP.GZUNGETC_TICKS_W (ac_L F) R Rx start (ms_mem last)
      final s sx d dx (ac_lb F++la) lib libx (ac_fk(arm_ctxA F FB)) ret (wz(ac_s1 F)) thread fc (ms_fcsr last)
      (ac_lo F) (ac_ab F) p g h out ltac:(unfold Seek.depth,ARM_STACK_A,SA_DS_FRAME;lia) parent hand before new outer
      listed fresh survived same_self members (proj1 counter) self_out blocks_out put) as combined.
    exists start;split;[exact memory1|]. split;[exact frame1|]. split;[exact fake1|]. split;[exact kept|].
    exists la,lib,libx,final,(ms_fcsr last),fr,ret,i0,i1,i2,b1,b2,b3,b4,b5,b6,b7,s8,i3,i4,i5,i6.
    split;[replace (ret_pc ret) with ret by (apply bv_eq;vm_compute;reflexivity);reflexivity|]. split;[exact opened|].
    split;[exact hand|]. split;[lia|]. split;[rewrite (proj1 active);exact (proj1 rh_out)|]. exact (conj final_handle (conj listed combined)). }
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD
    Rx _ ZHooksD.G0 (GzUngetcRunS.ug_tail ch (code,h)) (-1,h) dx sx _ _).
  { unfold GzUngetcRunS.ug_tail;cbn [fst snd];destruct reject as [neg| ->];
      [rewrite (proj2 (Z.ltb_lt _ _) neg);destruct (code=?-1);reflexivity|rewrite Z.eqb_refl;reflexivity]. }
  eapply GzipUngetcSeekReturnA.reject;[exact range|exact reject|exact limit|reflexivity|exact middle|exact pc|].
  intros t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr. apply ExecF.evtF_done.
  exists start;split;[exact memory1|]. split;[exact frame1|]. split;[exact fake1|]. split;[exact kept|].
  exists la,lib,libx,(ms_mem last),(ms_fcsr last),fr,ret,t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,s8,t3,t4,t5,t6.
  split;[replace (ret_pc ret) with ret by (apply bv_eq;vm_compute;reflexivity);reflexivity|].
  split;[exact opened|]. split;[exact hand|]. split;[lia|]. split;[rewrite (proj1 active);exact (proj1 rh)|].
  exact (conj new (conj listed outer)).
Qed.

Theorem call : GzipFetchIndexedA.specification resv Seek.child -> Service.entry resv Service.Seek.
Proof.
  intros native F FB R d s m c sv idx e g p ch low t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    ok top block len fp memory frame fake inv cursor budget frm range src steps bounds file absent reserved kit active limit valid lower geo foot saved spill.
  eapply (File.run_from resv F FB R d s m c sv idx e g p ch s9 s10 s11);try solve [eassumption|exact (proj1 active)].
  eapply (Seek.call_to resv raw native reaches F FB R d s m c sv idx e g p ch low
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc);eassumption.
Qed.
End Driver.
