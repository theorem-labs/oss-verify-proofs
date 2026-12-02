(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Mem Walk ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcFullModel SysState GzipBufferedUngetc GzipUngetcTail GzipUngetcStoreModel GzipUngetcRetryModel GzBoundS GzBoundS_proof GzRdWBridge GzRdSFuel GzReadM GzUngetcRunS ZHooksS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA RTlsA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP GzOpenS GzReadP GzRdOpsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzRdOpsKSA GzDpostMonoA GzCallInstSA ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcReportedA GzipUngetcReportPreA GzipUngetcRoomServiceA GzipUngetcFullWalkA GzipUngetcRetryReturnA GzipUngetcNativeFiledA GzipUngetcRetryActionA
  GzipUngetcStoreA GzipUngetcBufferedFiledA GzipReadRetryReportA
  GzipGetcInvokeA GzipGetcIdleA  GzipUngetcServiceSiteA GzipUngetcDiagnosticFiledA GzRdOpsNrLeafPfA.
Import ListNotations. Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
Module Retry := GzipUngetcRetryActionA.
Module File := GzipUngetcNativeFiledA.
Module Service := GzipUngetcServiceSiteA.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAS.
Local Notation ret := (wz SA_A42_walk.SA42_RET_UNG).
Local Notation thread := (wz RATP_A).
Local Notation depth := (192+GzStackDepthsSA.GZERROR_STACK_SA).
Local Notation ticks := GzRdOpsP.GZUNGETC_TICKS_W.
Local Notation fp_of d lib p g := (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g).
Local Notation window F FB := (ac_fk (arm_ctxA F FB)).
Section Driver.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation raw := (fun F FB R d s m c (_:list word) (_:N) (_:DslState.handle zobj) g p ch s9 s10 s11 =>
  File.returned_at (192+GzStackDepthsSA.GZERROR_STACK_SA) F FB R d s m c p g ch s9 s10 s11).
Definition remaining := Retry.resumed_from resv
  (fun F FB R d s m c p g ch low s8 s9 s10 s11 value sx Rx last=>
     Retry.returned resv F FB R d s m c p g ch low s8 s9 s10 s11 value sx Rx last /\ gz_skip (fst value)<>0) raw.

Definition without_seek := Retry.resumed_from resv
  (fun F FB R d s m c p g ch low s8 s9 s10 s11 value sx Rx last=>
     Retry.returned resv F FB R d s m c p g ch low s8 s9 s10 s11 value sx Rx last /\ gz_skip (fst value)=0) raw.

Lemma settled : without_seek.
Proof.
  intros F FB R d s m c sv idx e g p ch low s8 s9 s10 s11 fc
    ok top block len fp memory frame fake inv cursor budget frm range src steps bounds file absent reserved kit
     active limit valid lower geo foot original spill h dx sx Rx last [state zero].
  destruct state as (la & lib & libx & fc0 & fcx & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 &
    t3 & t4 & t5 & t6 & fr & mm & -> & current & count & schedule & config & system & errno & opened & parent & hand &
    slots & saved_error & saved_shadow & outer & keeps & listed & lookup & pin & new).
  pose proof (proj1 outer) as (growth & checked & whole & _).
  assert (spword:bv_unsigned (wz(ac_s1 F))=ac_s1 F) by (apply unsigned_lit;lia).
  rewrite spword in whole.
  assert (below:stk image mm (ac_lo F) (ac_s1 F + -192)) by
    (apply (proj1 (stk_split image mm _ (ac_s1 F + -192) _ whole ltac:(pose proof (proj1 geo);lia)))).
  assert (foot1:GzRdOpsNrLeafPfA.nrl_fpA Rx 192 (ac_s1 F)).
  { split;[eapply Zone.rng_fpk;[exact growth|exact (proj1 foot)|apply Zone.zapart_img;vm_compute;discriminate]
    |eapply Zone.rng_fpk;[exact growth|exact (proj2 foot)|apply Zone.zapart_atop;pose proof (proj1 geo);
      destruct (proj1 parent) as (_ & _ & _ & _ & _ & _ & _ & _ & floor & _);change (ATOP+4096<=ac_lo F) in floor;lia]]. }
  destruct (File.access _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p h (proj1 (proj1 src)) outer new) as (hblock & hfp & skip).
  rewrite zero in skip.
  destruct (Z_lt_dec ch 0) as [neg|positive].
  2: {
    assert (nonnegative:0<=ch) by lia.
    assert (D:0<depth) by (unfold GzStackDepthsSA.GZERROR_STACK_SA;lia).
    assert (updated:GzipGetcInvokeA.conditions h).
    { subst h;apply GzipGetcInvokeA.clear;exact (proj1 (proj2 active)). }
    assert (bounded:GzBoundS.gz_bndU h).
    { subst h. change (GzBoundS.gz_bndU g);eapply (GzBoundS_proof.gz_runU_bnd (d_steps d-1));[|exact bounds].
      unfold GzBoundS.GZ_STEPS_MAX. pose proof (di_wf _ inv) as vm;pose proof (vw_steps _ vm);pose proof (vw_budget _ vm);pose proof (vw_step_max _ vm);lia. }
    assert (wide:GzipGetcIdleA.native_post depth (wz(ac_s1 F)) thread (ac_L F) R (ac_lb F++la) lib (window F FB)
      (fp_of d lib p g) (ac_lo F) m sx dx mm libx fcx (ac_ab F) Rx).
    { eapply GzDpostMonoA.gz_call_post_monoA;[apply GzCallInstSA.gzc_apres_monoA|exact outer|].
      intros a hit;exact (GzipUngetcDiagnosticFiledA.window d lib p g a (proj2 hand) hit). }
    assert (ownership:GzCallA.gz_bkeepA d dx lib (fp_of d lib p g)).
    { intros b entry at_b;destruct (keeps b entry at_b) as [unchanged|released];[now left|right].
      intros k member ptr a inside;exact (GzipUngetcDiagnosticFiledA.window d lib p g a (proj2 hand) (released k member ptr a inside)). }
    assert (with_io:GzipGetcIdleA.native_post depth (wz(ac_s1 F)) thread (ac_L F) R (ac_lb F++la) lib (window F FB)
      (fun a=>fp_of d lib p g a \/ GzReadP.in_buf AddrAS.d_sc_io 0 a) (ac_lo F) m sx dx mm libx fcx (ac_ab F) Rx).
    { eapply GzDpostMonoA.gz_call_post_monoA;[apply GzCallInstSA.gzc_apres_monoA|exact wide|intros;now left]. }
    destruct (GzipReadRetryReportA.next_budget resv depth GzOpenS.GZERROR_TICKS ticks (ac_L F) R Rx m mm s sx d dx
      (ac_lb F++la) lib libx (window F FB) ret (wz(ac_s1 F)) fc0 fcx (ac_lo F) (ac_ab F) p g 0 ret eq_refl D ltac:(lia)
      parent pin hand with_io schedule config ltac:(lia) ltac:(unfold ARM_TICKS_MAX,GzRdOpsP.GZUNGETC_TICKS_W in *;lia)) as [before current_pin].
    assert (members:forall b,In b (gz_blks h) -> In b (gz_blks g) \/ d_alloc_n d<=Z.of_N b).
    { intros b hit;left;subst h;exact (GzipUngetcRetryModel.cleared_blocks g b hit). }
    assert (same_self:gz_self h=gz_self g) by (subst h;reflexivity).
    destruct (GzipUngetcStoreModel.decide h) as [space|full].
    2: {
      assert (mode:gz_mode h=GZ_READ) by (subst h;exact (proj1 active)).
      pose proof (proj1 (proj2 (proj1 new)) mode) as (read & _).
      destruct (GzipUngetcFullModel.cleared g h (proj2 (proj1 (proj2 active))) ltac:(pose proof (proj2 (proj2 (proj2 active)));lia) current read full)
        as (size & filled & status).
      pose proof (GzReadM.gz_rhinv_want h read) as limit_size.
      pose proof (GzipUngetcReportedA.count_cell mm dx libx p h new) as number. rewrite filled in number.
      destruct (File.status_fields mm dx libx p h mode new) as (err_field & _ & size_field & _). rewrite status in err_field.
      assert (system_wf:SysState.sys_wf (zt_sys (d_t dx))).
      { rewrite system. eapply SysCellsP.sys_cells_wf.
        assert (physical:GzCallInstSA.gzc_sys_cellsA m (zt_sys (d_t d))) by (unfold File.M.MemInvAo in opened;tauto).
        exact physical. }
      pose proof (proj2 before) as (_ & _ & _ & _ & _ & _ & _ & low_count & _ & _ & [old_entries unique] & _).
      assert (report_budget:GzipGetcCallerA.pre resv depth GzOpenS.GZERROR_TICKS (ac_L F) Rx mm sx dx
        (ac_lb F++la) libx (window F FB) ret (wz(ac_s1 F)) thread fcx (ac_lo F) (ac_ab F)).
      { exact (proj1 (GzipReadRetryReportA.next_budget resv depth GzOpenS.GZERROR_TICKS GzOpenS.GZERROR_TICKS (ac_L F) R Rx m mm s sx d dx
        (ac_lb F++la) lib libx (window F FB) ret (wz(ac_s1 F)) fc0 fcx (ac_lo F) (ac_ab F) p g 0 ret eq_refl D ltac:(lia)
        parent pin hand with_io schedule config ltac:(lia) ltac:(unfold ARM_TICKS_MAX,GzOpenS.GZERROR_TICKS in *;lia))). }
      pose proof (GzipUngetcReportPreA.pushed resv 192 depth GzOpenS.GZERROR_TICKS (ac_L F) Rx mm sx dx
        (ac_lb F++la) libx (window F FB) ret (wz GzUngetcCutsA.GZUA_RET_ERRROOM) (wz(ac_s1 F)) thread fcx (ac_lo F) (ac_ab F)
        ltac:(lia) eq_refl ltac:(lia) ltac:(lia) eq_refl checked ltac:(rewrite spword;exact below) report_budget) as child.
      rewrite spword in child.
      eapply (GzipUngetcReportPreA.after_clear resv (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL ch h Rx mm dx libx p sx);
        [exact zero|lia|exact size|exact filled|exact status|exact new|exact mode|exact system_wf|exact low_count|unfold ARM_TICKS_MAX in *;lia|exact unique|].
      apply SA_A37_proof.implMDA_prefix37.
      eapply GzipUngetcRetryReturnA.buffered;[lia|exact (proj1 (proj1 src))|exact checked|exact (proj1 foot1)|exact hblock|exact hfp|exact skip|].
      eapply GzipUngetcFullWalkA.report with (size:=gz_size h)(lo:=ac_lo F);
        [exact limit|exact (proj1 (proj1 src))|lia|exact checked|exact geo|exact foot1|exact hblock|exact hfp|exact number|exact size_field|exact err_field|exact saved_error|exact saved_shadow|].
      apply ExecF.evtF_done. eapply GzipUngetcRoomServiceA.returned;
        first [exact (proj1 src)|exact geo|exact foot1|exact mode|exact new|exact report_budget|exact child|exact current_pin|exact slots|idtac].
      intros gx dy sy Ry i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr2 fcy final liby report after keep rep heap.
      apply ExecF.evtF_done. intros fresh shape.
      eapply (GzipUngetcReportedA.returned resv depth GzOpenS.GZERROR_TICKS F FB R Rx Ry m mm final s sx sy d dx dy c la lib libx liby
        fc0 fcx fcy p g h gx ch);try eassumption;try exact (proj1 active);lia.
    }
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD
      Rx _ ZHooksD.G0 (GzUngetcRunS.ug_after_ac (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL ch h) (GzipBufferedUngetc.result ch h) dx sx _ _).
    { intros;apply GzipUngetcRetryModel.after_clear;assumption. }
    unfold GzipBufferedUngetc.result;rewrite (proj2 (Z.ltb_ge ch 0) nonnegative).
    eapply GzipUngetcRetryReturnA.buffered;[lia|exact (proj1 (proj1 src))|exact checked|exact (proj1 foot1)|exact hblock|exact hfp|exact skip|].
    pose proof (proj1 (proj2 (proj1 new)) (proj1 space)) as (rh & wide_read & ui & wb & copy).
    assert (hinv:GzRdOpsKSA.rdo_hpreKA h).
    { split;[exact rh|]. split;[exact (GzRdWBridge.gz_rdW_of_oi h wide_read ui wb)|].
      split;[exact (GzipGetcInvokeA.msgok mm dx libx p h new)|]. exact (conj copy (conj (proj1 updated) (conj (proj2 updated) bounded))). }
    assert (all_heap:GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (d_blocks dx) libx) h ((ac_lb F++la)++libx)).
    { destruct (proj2 new) as (ids & all & apart);split;[exact ids|];split;[|exact apart].
      intros b member;destruct (all b member) as (k & at_k & in_lib);exists k;split;[exact at_k|apply in_or_app;now right]. }
    pose proof (GzipUngetcStoreA.push resv depth (ac_L F) Rx mm sx dx (ac_lb F++la) libx
      (window F FB) (ac_lo F) (ac_ab F) h ch p low ret (wz(ac_s1 F)) (wz(ac_gp F)) thread (wz(ac_sp F)) (wz(ac_s1 F))
      (wz FB) (wz(shadow_of FB)) (wz(V_A F)) (wz(FB+224)) (wz p) (wz ch) s8 s9 s10 s11 (Service.link Service.Retry) t0 t1 t2 (wz ch) (wz 0) a1 a2 a3 a4 a5 a6 a7
      (wz(p+112)) (wz(p+72)) (wz(Z.shiftr p 3+SHB+9)) (wz ch) s8 (wz(Z.shiftr p 3+SHB+14)) s10 s11 t3 t4 t5 fr fcx
      ltac:(unfold GzStackDepthsSA.GZERROR_STACK_SA;lia) (proj1 (proj1 src)) ltac:(lia) before (proj1 (proj1 new)) all_heap hinv space
      ltac:(rewrite spword;exact slots) ltac:(rewrite spword;exact saved_error)) as run.
    rewrite spword in run;unfold GzipBufferedUngetc.result in run;rewrite (proj2 (Z.ltb_ge ch 0) nonnegative) in run.
    eapply ExecF.evtF_mono;[exact run|].
    intros result (i0 & i1 & i2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & i3 & i4 & i5 & i6 & final & -> & put & _ & now & _).
    eapply (GzipUngetcBufferedFiledA.returned resv depth GzOpenS.GZERROR_TICKS ticks F FB R Rx m mm final s sx d dx c la lib libx fc0 fcx p g h ch);
      try eassumption;try exact (proj1 active);lia.
  }
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD
    Rx _ ZHooksD.G0 (GzUngetcRunS.ug_after_ac (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL ch h) (-1,h) dx sx _ _).
  { unfold GzUngetcRunS.ug_after_ac,GzUngetcRunS.ug_skp;rewrite zero,Z.eqb_refl.
    unfold GzUngetcRunS.ug_tail;cbn;rewrite (proj2 (Z.ltb_lt _ _) neg);reflexivity. }
  eapply GzipUngetcRetryReturnA.reject;[lia|exact (proj1 (proj1 src))|exact limit|exact checked|exact below|exact geo|exact foot1|
    exact hblock|exact hfp|exact skip|exact slots|].
  intros b1 b2;apply ExecF.evtF_done.
  exists la,lib,libx,mm,fcx,fr,ret,t0,t1,t2,b1,b2,a3,a4,a5,a6,a7,s8,t3,t4,t5,(wz ch).
  split;[replace (ret_pc ret) with ret by (apply bv_eq;vm_compute;reflexivity);reflexivity|].
  split;[exact opened|]. split;[exact hand|]. split;[lia|]. split;[subst h;reflexivity|]. split;[exact new|]. split;[exact listed|].
  eapply GzDpostMonoA.gz_call_post_monoA;[apply GzCallInstSA.gzc_apres_monoA|exact outer|].
  intros a hit;exact (GzipUngetcDiagnosticFiledA.window d lib p g a (proj2 hand) hit).
Qed.

Lemma reaches : remaining -> Retry.resumed_to resv raw.
Proof.
  intros rest F FB R d s m c sv idx e g p ch low s8 s9 s10 s11 fc
    ok top block len fp memory frame fake inv cursor budget frm range src steps bounds file absent reserved kit
     active limit valid lower geo foot original spill h dx sx Rx last state.
  destruct (Z.eq_dec (gz_skip h) 0) as [zero|pending].
  - eapply (settled F FB R d s m c sv idx e g p ch low s8 s9 s10 s11 fc);try assumption;split;assumption.
  - eapply (rest F FB R d s m c sv idx e g p ch low s8 s9 s10 s11 fc);try assumption;split;assumption.
Qed.

Theorem call : remaining -> Service.entry resv Service.Retry.
Proof.
  intros rest F FB R d s m c sv idx e g p ch low t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    ok top block len fp memory frame fake inv cursor budget frm range src steps bounds file absent reserved kit  active limit valid lower geo foot saved spill.
  eapply (File.run_at (192+GzStackDepthsSA.GZERROR_STACK_SA) ltac:(unfold File.depth,ARM_STACK_A,SA_DS_FRAME,GzStackDepthsSA.GZERROR_STACK_SA;lia) resv F FB R d s m c sv idx e g p ch s9 s10 s11);try solve [eassumption|exact (proj1 active)].
  eapply (Retry.call_to resv raw (reaches rest) F FB R d s m c sv idx e g p ch low
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc);eassumption.
Qed.
End Driver.
