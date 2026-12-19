(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipUngetc Require Combined.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA RTlsA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU GzCallAU GzCallInstSAU
  GzWriteSAU GzRdOpsKSAU GzReadSAUW2 GzLeafStateAU AddrAUS ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LibLawsStateA GzRhinvCAU A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require DriverAstrUngetcSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrGzipAU GzipRestoreAU GzHeapCloseAU
  GzipGetcIdleAU GzipGetcCallerAU GzipGetcInvokeAU GzipLocaleAU GzipUngetcReplayAU
  DriverAstrUngetcModeAU DriverAstrUngetcDriverAU DriverAstrOperationsAU DriverAstrScopedOperationAU SAU_A42_walk.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module K := GzRdOpsKSAU.
Module Site := DriverAstrUngetcSiteAU.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Laws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.
Module Zd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.
Module Zi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.
Module Zt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.
Local Notation LR := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation rh := GzRhinvCAU.gz_rhinvCA.
Local Notation wz := (Z_to_bv 64).
Local Notation table d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation ret := (wz SAU_A42_walk.SA42_RET_UNG).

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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrUngetcRoomSiteAU DriverAstrUngetcEmptySiteAU.

Section PublicCall.
Context {rc:runConstT} (resv:list (Z*Z)).
#[local] Abbreviation instance f :=
  (f (C.gzc_AHEAPA AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA
     C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
     C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA
     (fun L=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L resv)).
 
Definition machine_for depth (extra:DS->gzst->Z->Prop) : Prop := forall p g ch, -1<=ch<=256 ->
  instance (@K.rdo_contractKDA rc) resv gd gi
    (fun d=>file_pre d /\ extra d g ch) depth GzRdOpsP.GZUNGETC_TICKS_W AddrAUS.f_gzungetc
    (GzipUngetcModel.model ch g) fst p g
    (fun a0 a1 _ _=>a0=wz ch /\ bv_unsigned a1=p /\ 0<p) handle_pre
    (fun m _ tp=>GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU m tp) GzReadP.no_buf
    (fun res m L mx Lx=>K.rdo_hpostWRKA gd gi snd p res m L mx Lx /\
       (gz_size (snd res)=0 -> gz_how (snd res)=LOOK /\ gz_again (snd res)=0)).
Definition machine depth (extra:DS->gzst->Prop) := machine_for depth (fun d g _=>extra d g).
Definition published depth := instance (@K.gzungetc_stmtWRK_SA rc) AciLocaleSAU.LOCP_SAU resv gd gi depth.
Definition published_entry (d:DS) g := GzReadSAUW2.rd_f2A g d /\ GzipGetcInvokeAU.conditions g.

Lemma published_at_dispatch d g :
  SysState.sysm_file_size (zt_sys (d_t d))<=SysState.FILE_MAX ->
  SysAbsentOk.sys_absent_ok (zt_sys (d_t d)) -> GzipGetcInvokeAU.conditions g -> published_entry d g.
Proof.
  intros cap absent ready;split;[|exact ready]. intros desc. unfold SysState.sysm_file_size in cap.
  rewrite (proj1 absent (gz_fd g) desc) in cap;exact cap.
Qed.

Lemma use_published depth : published depth -> machine depth published_entry.
Proof.
  intros native p g ch range L R d s lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo bound args frame rep owned
    (read & stream & msg & copy & bounded) ((capped & wf & err) & file & eof & cold) pin apart.
  eapply (native p g ch GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g));try solve [eassumption|lia].
  - exact (conj read (conj stream (conj msg (conj copy (conj eof (conj cold bounded)))))).
  - exact (conj file (conj wf err)).
Qed.

Theorem selected_for depth extra (native:machine_for depth extra) F FB R (d:DS) s m c sv idx e g p ch
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6:word) fr fc :
  0<depth<=ARM_STACK_A-SAU_DS_FRAME -> actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> MemInvAc LR hp AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_pc d<=d_fe d ->
  d_alloc_n d+ARM_TICKS_MAX<2^31 -> frm0 fc -> -1<=ch<=256 -> ShadowGzipHandle.source d c idx e g p ->
  1<=d_steps d -> GzBoundS.gz_runU (d_steps d-1) g -> SysState.sysm_file_size (zt_sys (d_t d))<=SysState.FILE_MAX ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
  (exists m0,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m0 /\
     presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m) -> gz_mode g=GZ_READ -> extra d g ch ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (Site.push resv ch g d) s
    (Site.after F FB R d m sv idx (DslState.h_n e) p ch s9 s10)
    (MS (arm_regsSAU F FB (wz (FB+224)) ret (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz ch) (wz p)
      a2 a3 a4 a5 a6 a7 (wz p) (wz ch) s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6) fr
      (wz AddrAUS.f_gzungetc) fc None m (seg_rom psegsAUS)).
Proof.
  intros fits ok stack block len fp mem frame fake inv cursor budget frm range src steps current cap reserved kit mode extra_ok.
  destruct (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) mem) as [ordinary retained].
  destruct (GzipGetcCallerAU.source F FB R d s m c idx e g p ordinary inv src) as (la & lib & opened & hand).
  pose proof opened as (_ & _ & _ & _ & _ & _ & library & _).
  pose proof (Laws.LR_BLKS_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ library) as [perm _].
  pose proof (Laws.LR_ZTINV_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ library) as target.
  assert (errno:ZtInvU.ZT_ERRNO_RANGE d) by (destruct target as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & last);exact last).
  assert (sc:C.gzc_sys_cellsA m (zt_sys (d_t d))) by (unfold M.MemInvAo in opened;tauto).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ sc) as wf.
  pose proof (GzHeapCloseAU.change_rep _ LR _ _ _ _ _ _ _ _ _ opened (conj library retained)) as strong.
  pose proof src as (pv & slot & number & kind & payload & selected_slot & ptr).
  rewrite <-selected_slot in kind,payload.
  assert (bound:GzBoundS.gz_bndU g).
  { apply (GzBoundS_proof.gz_runU_bnd (d_steps d-1));[|exact current]. pose proof (di_wf _ inv) as vm.
    pose proof (vw_steps _ vm);pose proof (vw_budget _ vm);pose proof (vw_step_max _ vm);unfold GzBoundS.GZ_STEPS_MAX;lia. }
  destruct (proj1 (proj2 (proj1 hand)) mode) as (read & wq & ui & wb & copy).
  destruct (GzipGetcCallerAU.ready resv F FB R d s m c la lib ret fc depth GzRdOpsP.GZUNGETC_TICKS_W
    ok stack fp opened inv fits ltac:(unfold GzRdOpsP.GZUNGETC_TICKS_W,ARM_TICKS_MAX in *;lia) frm
    ltac:(vm_compute;reflexivity) reserved kit) as [pre free].
  destruct kit as (origin & runtime & kept).
  pose proof (GzipLocaleAU.pin_after _ _ _ _ kept (proj1 runtime)) as pin.
  assert (unsigned_p:bv_unsigned (wz p)=p) by (apply unsigned_lit;lia).
  pose proof (native p g ch range (ac_L F) R d s (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)) m ret
    (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F)) (wz ch) (wz p)
    a2 a3 a4 a5 a6 a7 (wz FB) (wz (shadow_of FB)) (wz FB) (wz (FB+224)) (wz p) (wz ch) s8 s9 s10 (wz (V_A F))
    t3 t4 t5 t6 fr fc (ac_lo F) (ac_ab F)
    (conj eq_refl (conj unsigned_p (proj1 pv))) pre (proj1 (proj1 hand))
    ltac:(destruct (proj2 hand) as (unique & members & alias);split;[exact unique|];split;[|exact alias];
      intros id member;destruct (members id member) as (b & at_b & owned);exists b;split;[exact at_b|apply in_or_app;right;exact owned])
    (conj read (conj (GzRdWBridge.gz_rdW_of_oi g wq ui wb)
      (conj (GzipGetcInvokeAU.msgok m d lib p g hand) (conj copy bound))))
    (conj (conj cap (conj wf errno)) extra_ok) pin ltac:(intros x no;contradiction)) as invoked.
  unfold Site.push. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply (GzipUngetcReplayAU.lift resv R m d lib p ch g idx s _ _ hand mode bound inv errno wf payload perm);
      [unfold ARM_TICKS_MAX in budget;lia|exact invoked].
  - intros [[v gx] dx] sx Rx ms (called & filed & exit & so & count & low & grow & err & gh & trace).
    destruct called as (i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & fr' & fc' & mm & lib' &
      -> & post & keep & (rep & rh' & (wb' & wq' & ui') & copy') & cold).
    pose proof (proj1 rh') as new_mode. change (gz_mode gx=GZ_READ) in new_mode.
    assert (updated:GzLeafStateAU.gz_handle_invA gd gi rh (GzCallAU.gz_whinvA psegsAUS) mm (table dx lib') p gx).
    { split;[exact rep|]. split;[intros _;exact (conj rh' (conj wq' (conj ui' (conj wb' copy'))))|].
      intros write. unfold GZ_READ,GZ_WRITE in *;lia. }
    pose proof (proj1 hand) as ((pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & z1 & z2 & z3 & z4 & self & _) & _).
    assert (run:GzBoundS.gz_runU (d_steps dx) gx).
    { assert (same:d_steps dx=d_steps d) by (rewrite exit;reflexivity). rewrite same.
      replace (d_steps d) with (d_steps d-1+1) by lia. eapply GzBoundS_proof.gz_runU_step;eassumption || lia. }
    assert (al:0<=d_alloc_n dx<2^31) by (pose proof (vw_alloc_n _ (di_wf _ inv));unfold ARM_TICKS_MAX in budget;lia).
    assert (scratch:exists b,rw_cells psegsAUS mm AddrAUS.d_sc_io [CB 0 b]).
    { exists []. split;[split;[cbn;tauto|apply bytes_at_nil;lia]|].
      unfold wr_at;split;[lia|];split;[cbn;lia|intros j hj;cbn in hj;lia]. }
    set (window:=fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.no_buf a).
    destruct (DriverAstrGzipAU.restore F FB R Rx d dx s sx m mm c la lib lib' idx g gx p depth fc' window 12 0 sv
      ok stack block fp len frame fake strong inv slot kind payload ptr self (proj2 hand) filed exit al so err ltac:(congruence)
      run updated keep ltac:(intros a [hit|outside];[left;exact hit|contradiction]) ltac:(lia) scratch (proj1 fits) ltac:(lia)
      (GzipGetcIdleAU.basic_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ post))
      as (fp' & memory & frame' & fake' & same_bytes & valid & _).
    assert (hh:d_h dx=d_h d) by (rewrite exit;reflexivity).
    assert (same:GzipUngetcOperation.filed dx idx (DslState.h_n e) gx=GzSlotUpdatesA.store dx idx gx)
      by (unfold GzipUngetcOperation.filed,GzSlotUpdatesA.store,ZliftSRefileA.gz_refile_h;rewrite hh,selected_slot;reflexivity).
    rewrite <-same in memory,valid. pose proof (returned_value _ _ _ _ _ _ _ trace) as value.
    unfold Site.after. exists 12,c,mm,fc',fr',ret,i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,s8,i3,i4,i5,i6.
    split;[replace (ret_pc ret) with ret by (apply bv_eq;vm_compute;reflexivity);reflexivity|].
    split;[exact (proj1 (proj2 post))|]. split;[lia|]. split;[exact (proj1 (proj1 post))|].
    do 5 (split;[assumption|]). split;[eapply GzipRestoreAU.model_frame;[exact exit|exact count|exact cursor|lia]|].
    split;[lia|];exact (conj valid ptr).
Qed.

Definition selected depth extra (native:machine depth extra) := selected_for depth (fun d g _=>extra d g) native.

Theorem operation depth (fits:0<depth<=ARM_STACK_A-SAU_DS_FRAME) :
  machine depth (fun _ _=>True) -> DriverAstrOperationsAU.operation resv 42%N.
Proof.
  intro native. apply DriverAstrUngetcModeAU.read_suffices.
  unfold Site.call. intros. eapply (selected depth _ native);first [eassumption|exact I].
Qed.
Theorem using_published depth (fits:0<depth<=ARM_STACK_A-SAU_DS_FRAME) :
  published depth -> machine depth (fun d g=>~published_entry d g) -> DriverAstrOperationsAU.operation resv 42%N.
Proof.
  intros library outside. apply (operation depth fits).
  intros p g ch range L R d s lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo top args frame rep owned hand [file _] pin apart.
  destruct (classic (published_entry d g)) as [ready|other].
  - eapply (use_published depth library p g ch range);first [eassumption|exact (conj file ready)].
  - eapply (outside p g ch range);first [eassumption|exact (conj file other)].
Qed.
Definition reached_read (d:DS) g :=
  gz_mode g=GZ_READ /\ GzipUngetcReached.slot d g /\ SysAbsentOk.sys_absent_ok (zt_sys (d_t d)).

Definition reached_call depth := machine depth reached_read.

Lemma reached_from_published depth : published depth -> reached_call depth.
Proof.
  intros native p g ch range L R d s lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo top args frame rep owned hand
    [file [mode [slot absent]]] pin apart.
  eapply (use_published depth native p g ch range);try eassumption.
  split;[exact file|].
  exact (published_at_dispatch d g (proj1 file) absent (GzipUngetcReached.read_conditions d g slot mode)).
Qed.

Definition pending_for (covered:Z->gzst->Prop) depth := machine_for depth (fun d g ch=>reached_read d g /\ ~covered ch g).

Local Theorem at_split depth (fits:0<depth<=ARM_STACK_A-SAU_DS_FRAME) covered (decide:forall ch g,covered ch g \/ ~covered ch g) (closed:Site.call resv covered) :
  pending_for covered depth -> DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots 42%N.
Proof.
  intros library F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 fr fc m
    ok stack block fp mem len (frame & _) fake inv (room & eof & fresh) bits reserved gp0 tp0 form cap [gzip absent] kit.
  assert (arm:DriverAstrUngetcDriverAU.on_input resv d).
  { apply (DriverAstrUngetcDriverAU.on_selected resv (fun _ _=>True) d).
    - apply GzipUngetc.Combined.verify.
      intros ctx fb range dx target table sx mx c saved idx e g p ch
        v0 v1 v2 y2 y3 y4 y5 y6 y7 r8 r9 r10 v3 v4 v5 v6 frx fcx
        okx stackx blockx lenx fpx memx framex fakex invx cursor budget formx width src steps prior capped reservedx runtime _.
      destruct (Z.eq_dec (gz_mode g) GZ_READ) as [read|other].
      + destruct (decide ch g) as [done|pending].
        * eapply closed;eassumption.
        * eapply (selected_for depth _ library);try eassumption.
          split;[|exact pending]. split;[exact read|]. split;[|now rewrite target].
          split;[rewrite table;exact (conj eof fresh)|].
          destruct src as (_ & small & _ & _ & payload & entry & _).
          exists idx;split;[exact small|now rewrite entry].
      + eapply (DriverAstrUngetcModeAU.call resv);eassumption.
    - unfold DriverAstrUngetcDriverAU.accesses.
      destruct (DriverAstrUngetcDriverAU.K.hgetDA K_GZ d) as [w dx].
      destruct (DriverAstrUngetcDriverAU.K.boundedDA 257 dx) as [code dy].
      destruct (GzRdArmsS.gz_of w) as [[[i n] g]|];exact I. }
  eapply arm;eassumption.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrUngetcSlideSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcPosition GzipUngetcNoRoom.
Definition covered (_:Z) g := GzipUngetcNoRoom.positioned g.
Local Lemma covered_call : Site.call resv covered.
Proof.
  intros F FB R d s m c sv idx e g p ch t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 fr fc
    ok sp block len fp mem frame fake inv cursor alloc frm range src steps prior file reserved kit positioned.
  pose proof (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) mem)) as ordinary.
  destruct (GzipGetcCallerAU.source F FB R d s m c idx e g p ordinary inv src) as (la & lib & entry & handle).
  pose proof (proj1 ((proj1 (proj2 (proj1 handle))) (proj1 positioned))) as rhinv.
  destruct (Z_lt_dec ch 0) as [negative|nonnegative].
  - eapply DriverAstrUngetcRoomSiteAU.ready_call;try eassumption. split;[exact positioned|now left].
  - destruct (GzipUngetcPosition.cases ch g positioned rhinv) as [ready|[unchanged|(_ & full & _)]].
    + destruct (Z_lt_dec 0 (gz_have g)) as [buffered|empty].
      * destruct (Z.eq_dec (gz_next g) 0) as [zero|after].
        -- eapply DriverAstrUngetcSlideSiteAU.call;try eassumption. split;[exact ready|split;[lia|exact (conj buffered zero)]].
        -- pose proof rhinv as (_ & _ & _ & _ & extent & _). specialize (extent buffered).
           eapply DriverAstrUngetcEmptySiteAU.direct_call;try eassumption.
           split;[exact ready|split;[lia|intros;lia]].
      * eapply DriverAstrUngetcEmptySiteAU.direct_call;try eassumption. split;[exact ready|split;[lia|intros;lia]].
    + eapply DriverAstrUngetcRoomSiteAU.ready_call;try eassumption.
      split;[exact positioned|]. destruct unchanged as [negative|[full old]];tauto.
    + eapply DriverAstrUngetcRoomSiteAU.ready_call;try eassumption. split;[exact positioned|now right].
Qed.
Definition remaining_call := pending_for covered.
Theorem at_remaining depth (fits:0<depth<=ARM_STACK_A-SAU_DS_FRAME) :
  remaining_call depth -> DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots 42%N.
Proof. exact (at_split depth fits _ (fun _ g=>GzipUngetcPosition.decide g) covered_call). Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrUngetcServiceSiteAU.
Definition service_entries := DriverAstrUngetcServiceSiteAU.entry resv DriverAstrUngetcServiceSiteAU.Look /\ DriverAstrUngetcServiceSiteAU.entry resv DriverAstrUngetcServiceSiteAU.Retry /\ DriverAstrUngetcServiceSiteAU.entry resv DriverAstrUngetcServiceSiteAU.Seek.
Theorem at_service_entries : service_entries -> DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots 42%N.
Proof.
  intros (look & retry & seek) F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 fr fc m
    ok stack block fp mem len (frame & _) fake inv (room & eof & fresh) bits reserved gp0 tp0 form cap [gzip absent] kit.
  assert (arm:DriverAstrUngetcDriverAU.on_input resv d).
  { apply (DriverAstrUngetcDriverAU.on_selected resv (fun _ _=>True) d).
    - apply GzipUngetc.Combined.verify.
      intros ctx fb range dx target table sx mx c saved idx e g p ch
        v0 v1 v2 y2 y3 y4 y5 y6 y7 r8 r9 r10 v3 v4 v5 v6 frx fcx
        okx stackx blockx lenx fpx memx framex fakex invx cursor budget formx width src steps prior capped reservedx runtime _.
      destruct (Z.eq_dec (gz_mode g) GZ_READ) as [read|other].
      + destruct (GzipUngetcPosition.decide g) as [done|pending].
        * eapply covered_call;eassumption.
        * eapply (DriverAstrUngetcServiceSiteAU.reach resv look retry seek);try eassumption.
          { now rewrite target. }
          split;[exact read|]. split;[|exact pending].
          apply (GzipUngetcReached.read_conditions dx g);[|exact read].
          split;[rewrite table;exact (conj eof fresh)|].
          destruct src as (_ & small & _ & _ & payload & selected & _).
          exists idx;split;[exact small|now rewrite selected].
      + eapply (DriverAstrUngetcModeAU.call resv);eassumption.
    - unfold DriverAstrUngetcDriverAU.accesses.
      destruct (DriverAstrUngetcDriverAU.K.hgetDA K_GZ d) as [w dx].
      destruct (DriverAstrUngetcDriverAU.K.boundedDA 257 dx) as [code dy].
      destruct (GzRdArmsS.gz_of w) as [[[i n] g]|];exact I. }
  eapply arm;eassumption.
Qed.

Theorem at_reached_call depth (fits:0<depth<=ARM_STACK_A-SAU_DS_FRAME) :
  reached_call depth -> DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots 42%N.
Proof.
  intro library. eapply (at_split depth fits (fun _ _=>False) (fun _ _=>or_intror (fun e=>e))).
  - unfold Site.call;intros;contradiction.
  - intros p g ch range L R d s lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo top args frame rep owned hand [file [ready _]] pin apart.
    eapply (library p g ch range);first [eassumption|exact (conj file ready)].
Qed.

Theorem at_reached depth (fits:0<depth<=ARM_STACK_A-SAU_DS_FRAME) :
  published depth -> DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots 42%N.
Proof. intro library. exact (at_reached_call depth fits (reached_from_published depth library)). Qed.
End PublicCall.
