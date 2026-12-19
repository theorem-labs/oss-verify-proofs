(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From Stdlib Require Import ZArith List Lia Classical_Prop.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem Walk Cells SysStep FP ZBridge RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzBoundS_proof GzRdOpsM GzReadM
  GzGrowS_proof GzStateBlkA LibBlkMapA GzReadRun GzRdWBridge GzRdSFuel ZHooksS GzipUngetcModel GzipUngetcReached
  SysState SysAbsentOk GzipUngetcOperation DriverGzipFrames.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRdOpsP GzReadP SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzSlotUpdatesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA RTlsA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzRepsCA GzCallA GzCallInstSA
  GzWriteSA GzRdOpsKSA GzReadSAW2 GzStateA AddrAS ZtRepA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AMalloc_iface AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA LibLawsStateA GzRhinvCA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Spec Require GzipUngetcSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRestoreA
  GzipGetcIdleA GzipGetcCallerA GzipGetcInvokeA GzipLocaleA GzipUngetcReplayA
  SA_A42_walk.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module K := GzRdOpsKSA.
Module Site := GzipUngetcSiteA.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
Module Laws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsStateA.
Module Zd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.
Module Zi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepA.
Module Zt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.
Local Notation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation rh := GzRhinvCA.gz_rhinvCA.
Local Notation wz := (Z_to_bv 64).
Local Notation table d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation ret := (wz SA_A42_walk.SA42_RET_UNG).

Lemma returned_value ch g hooks gh r gx next :
  GzipUngetcModel.model ch g hooks gh=Prog.MRet ((r,gx),next) -> r=(-1) \/ r=ch.
Proof.
  unfold GzipUngetcModel.model,GzRdOpsM.gzungetc_m;intro result.
  repeat lazymatch type of result with
    | (if ?b then _ else _) _ = _ => destruct b
    | ZIface.sbind _ _ _ = _ =>
      apply GzGrowS_proof.sbind_inv in result as (?u & ?s & _ & result);cbn beta in result
    | ZIface.sret _ _ = _ =>
      apply GzGrowS_proof.sret_inv in result as [result _];injection result;intuition congruence
    end.
Qed.

 
Definition handle_pre g := GzReadM.gz_rhinv g /\ GzReadRun.gz_rdW g /\ GzReadRun.gz_msgok g /\
  (gz_how g=COPY -> gz_avail_in g=0) /\ GzBoundS.gz_bndU g.
Definition file_pre (d:DS) := SysState.sysm_file_size (zt_sys (d_t d))<=SysState.FILE_MAX /\
  SysState.sys_wf (zt_sys (d_t d)) /\ ZtInvU.ZT_ERRNO_RANGE d.

Section PublicCall.
Context {rc:runConstT} (resv:list (Z*Z)).
#[local] Abbreviation instance f :=
  (f (C.gzc_AHEAPA AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA
     C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
     C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA
     (fun L=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok L resv)).
 
Definition at_call depth p g ch (file:DS->Prop) (handle:gzst->Prop) : Prop :=
  instance (@K.rdo_contractKDA rc) resv gd gi
    file depth GzRdOpsP.GZUNGETC_TICKS_W AddrAS.f_gzungetc
    (GzipUngetcModel.model ch g) fst p g
    (fun a0 a1 _ _=>a0=wz ch /\ bv_unsigned a1=p /\ 0<p) handle
    (fun m _ tp=>GzCallA.gz_locale_pinA psegsAS AciLocaleSA.LOCP_SA m tp) GzReadP.no_buf
    (fun res m L mx Lx=>K.rdo_hpostWRKA gd gi snd p res m L mx Lx /\
       (gz_size (snd res)=0 -> gz_how (snd res)=LOOK /\ gz_again (snd res)=0)).
Definition machine depth (extra:Z->DS->gzst->Prop) := forall p g ch, -1<=ch<=256 ->
  at_call depth p g ch (fun d=>file_pre d /\ extra ch d g) handle_pre.
Definition published depth := instance (@K.gzungetc_stmtWRK_SA rc) AciLocaleSA.LOCP_SA resv gd gi depth.
Definition published_entry (d:DS) g := GzReadSAW2.rd_f2A g d /\ GzipGetcInvokeA.conditions g.

Lemma published_at_dispatch d g :
  SysState.sysm_file_size (zt_sys (d_t d))<=SysState.FILE_MAX ->
  SysAbsentOk.sys_absent_ok (zt_sys (d_t d)) -> GzipGetcInvokeA.conditions g -> published_entry d g.
Proof.
  intros cap absent ready;split;[|exact ready]. intros desc. unfold SysState.sysm_file_size in cap.
  rewrite (proj1 absent (gz_fd g) desc) in cap;exact cap.
Qed.

Theorem selected depth extra (native:machine depth extra) F FB R (d:DS) s m c sv idx e g p ch
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6:word) fr fc :
  0<depth<=ARM_STACK_A-SA_DS_FRAME -> actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> MemInvAc LR hp AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_pc d<=d_fe d ->
  d_alloc_n d+ARM_TICKS_MAX<2^31 -> frm0 fc -> -1<=ch<=256 -> ShadowGzipHandle.source d c idx e g p ->
  1<=d_steps d -> GzBoundS.gz_runU (d_steps d-1) g -> SysState.sysm_file_size (zt_sys (d_t d))<=SysState.FILE_MAX ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
  (exists m0,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverRuntimeKitA.kit m0 /\
     presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) -> gz_mode g=GZ_READ -> extra ch d g ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (Site.push resv ch g d) s
    (Site.after F FB R d m sv idx (DslState.h_n e) p ch s9 s10 s11)
    (MS (arm_regsSA F FB (wz (FB+224)) ret (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz ch) (wz p)
      a2 a3 a4 a5 a6 a7 (wz p) (wz ch) s8 s9 s10 s11 t3 t4 t5 t6) fr
      (wz AddrAS.f_gzungetc) fc None m (seg_rom psegsAS)).
Proof.
  intros fits ok stack block len fp mem frame fake inv cursor budget frm range src steps current cap reserved kit mode extra_ok.
  destruct (GzipGetcCallerA.source F FB R d s m c idx e g p mem inv src) as (la & lib & opened & hand).
  pose proof opened as (_ & _ & _ & _ & _ & _ & library & _).
  pose proof (Laws.LR_BLKS_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ library) as [perm _].
  pose proof (Laws.LR_ZTINV_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ library) as target.
  assert (errno:ZtInvU.ZT_ERRNO_RANGE d) by (destruct target as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & last);exact last).
  assert (sc:C.gzc_sys_cellsA m (zt_sys (d_t d))) by (unfold M.MemInvAo in opened;tauto).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ sc) as wf.
  pose proof src as (pv & slot & number & kind & payload & selected_slot & ptr).
  rewrite <-selected_slot in kind,payload.
  assert (bound:GzBoundS.gz_bndU g).
  { apply (GzBoundS_proof.gz_runU_bnd (d_steps d-1));[|exact current]. pose proof (di_wf _ inv) as vm.
    pose proof (vw_steps _ vm);pose proof (vw_budget _ vm);pose proof (vw_step_max _ vm);unfold GzBoundS.GZ_STEPS_MAX;lia. }
  destruct (proj1 (proj2 (proj1 hand)) mode) as (read & wq & ui & wb & copy).
  destruct (GzipGetcCallerA.ready resv F FB R d s m c la lib ret fc depth GzRdOpsP.GZUNGETC_TICKS_W
    ok stack fp opened inv fits ltac:(unfold GzRdOpsP.GZUNGETC_TICKS_W,ARM_TICKS_MAX in *;lia) frm
    ltac:(vm_compute;reflexivity) reserved kit) as [pre free].
  destruct kit as (origin & runtime & kept).
  pose proof (GzipLocaleA.pin_after _ _ _ _ kept (proj1 runtime)) as pin.
  assert (unsigned_p:bv_unsigned (wz p)=p) by (apply unsigned_lit;lia).
  pose proof (native p g ch range (ac_L F) R d s (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)) m ret
    (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F)) (wz ch) (wz p)
    a2 a3 a4 a5 a6 a7 (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz (FB+224)) (wz p) (wz ch) s8 s9 s10 s11
    t3 t4 t5 t6 fr fc (ac_lo F) (ac_ab F)
    (conj eq_refl (conj unsigned_p (proj1 pv))) pre (proj1 (proj1 hand))
    ltac:(destruct (proj2 hand) as (unique & members & alias);split;[exact unique|];split;[|exact alias];
      intros id member;destruct (members id member) as (b & at_b & owned);exists b;split;[exact at_b|apply in_or_app;right;exact owned])
    (conj read (conj (GzRdWBridge.gz_rdW_of_oi g wq ui wb)
      (conj (GzipGetcInvokeA.msgok m d lib p g hand) (conj copy bound))))
    (conj (conj cap (conj wf errno)) extra_ok) pin ltac:(intros x no;contradiction)) as invoked.
  unfold Site.push. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
  - eapply (GzipUngetcReplayA.lift resv R m d lib p ch g idx s _ _ hand mode bound inv errno wf payload perm);
      [unfold ARM_TICKS_MAX in budget;lia|exact invoked].
  - intros [[v gx] dx] sx Rx ms (called & filed & exit & so & count & low & grow & err & gh & trace).
    destruct called as (i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & fr' & fc' & mm & lib' &
      -> & post & keep & (rep & rh' & (wb' & wq' & ui') & copy') & cold).
    pose proof (proj1 rh') as new_mode. change (gz_mode gx=GZ_READ) in new_mode.
    assert (updated:GzStateA.gz_handle_invA gd gi rh (GzCallA.gz_whinvA psegsAS) mm (table dx lib') p gx).
    { split;[exact rep|]. split;[intros _;exact (conj rh' (conj wq' (conj ui' (conj wb' copy'))))|].
      intros write. unfold GZ_READ,GZ_WRITE in *;lia. }
    pose proof (proj1 hand) as ((pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & z1 & z2 & z3 & z4 & self & _) & _).
    assert (run:GzBoundS.gz_runU (d_steps dx) gx).
    { assert (same:d_steps dx=d_steps d) by (rewrite exit;reflexivity). rewrite same.
      replace (d_steps d) with (d_steps d-1+1) by lia. eapply GzBoundS_proof.gz_runU_step;eassumption || lia. }
    assert (al:0<=d_alloc_n dx<2^31) by (pose proof (vw_alloc_n _ (di_wf _ inv));unfold ARM_TICKS_MAX in budget;lia).
    assert (scratch:exists b,rw_cells psegsAS mm AddrAS.d_sc_io [CB 0 b]).
    { exists []. split;[split;[cbn;tauto|apply bytes_at_nil;lia]|].
      unfold wr_at;split;[lia|];split;[cbn;lia|intros j hj;cbn in hj;lia]. }
    set (window:=fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.no_buf a).
    destruct (GzipRestoreA.restore F FB R Rx d dx s sx m mm c la lib lib' idx g gx p depth fc' window 12 0 sv
      ok stack block fp len frame fake opened inv slot kind payload ptr self (proj2 hand) filed exit al so err ltac:(congruence)
      run updated keep ltac:(intros a [hit|outside];[left;exact hit|contradiction]) ltac:(lia) scratch (proj1 fits) ltac:(lia)
      (GzipGetcIdleA.basic_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ post))
      as (fp' & memory & frame' & fake' & same_bytes & valid & _).
    assert (hh:d_h dx=d_h d) by (rewrite exit;reflexivity).
    assert (same:GzipUngetcOperation.filed dx idx (DslState.h_n e) gx=GzSlotUpdatesA.store dx idx gx)
      by (unfold GzipUngetcOperation.filed,GzSlotUpdatesA.store,ZliftSRefileA.gz_refile_h;rewrite hh,selected_slot;reflexivity).
    rewrite <-same in memory,valid. pose proof (returned_value _ _ _ _ _ _ _ trace) as value.
    unfold Site.after. exists 12,c,mm,fc',fr',ret,i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,s8,i3,i4,i5,i6.
    split;[replace (ret_pc ret) with ret by (apply bv_eq;vm_compute;reflexivity);reflexivity|].
    split;[exact (proj1 (proj2 post))|]. split;[lia|]. split;[exact (proj1 (proj1 post))|].
    do 5 (split;[assumption|]). split;[eapply GzipRestoreA.model_frame;[exact exit|exact count|exact cursor|lia]|].
    split;[lia|];exact (conj valid ptr).
Qed.

End PublicCall.
