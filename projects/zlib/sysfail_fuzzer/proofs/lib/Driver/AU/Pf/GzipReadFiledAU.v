(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked Preserve Spatial Operation Guard Sink Slot Resource Ports Factor.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require ShadowPoint.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipRead Require Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipReader Require Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AProto.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem Walk Cells SysStep RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA GzBoundS GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame ArmStmtSAU RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzWriteSAU GzRepsCAU GzCallAU GzCallInstSAU GzReadSAU GzReadSAUW2 LibRepFullA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA LibLawsStateA GzRhinvCAU ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcIdleAU GzipGetcReadTraceAU GzipReadReplayAU GzipRestoreAU GzipReadCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzSlotUpdatesA SA_A39_steps.
Import ListNotations. Local Open Scope Z_scope.
Module Zd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.
Module Target := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.
Module Zi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.
Module Zt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.
Module Call := GzipReadCallAU.
Module Opened := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Laws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation rh := GzRhinvCAU.gz_rhinvCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi rh).
Local Notation wz := (Z_to_bv 64).
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation table d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation ret := (wz (AddrAUS.f_dsl_step+9952)).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrGzipAU DriverAstrRepAU GzHeapCloseAU.
Section Return.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R:ExecF.footprint) (d:DS) (m:mem) (g:gzst) (p:Z) (keep:bool).
Local Notation X len lib := (fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.in_buf AddrAUS.d_sc_io len a).
Definition returned_at len D la lib (r:((Z*list Z)*gzst)*DS) sx Rx ms :=
  let '(((val,bytes),g'),dx):=r in
  exists i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr fc mx lib',
    ms=MS (arm_regsSAU F FB (wz 2) ret (wz (ac_gp F)) (wz RATP_A) i0 i1 i2 (wz val) y1 y2 y3 y4 y5 y6 y7
        (wz (Z.b2z keep)) (wz len) (wz p) (wz (FB+272)) (wz ShadowA.SHB) (wz (V_A F)) i3 i4 i5 i6) fr (ret_pc ret) fc None mx (seg_rom psegsAUS) /\
    GzipGetcIdleAU.native_post D (wz (ac_s1 F)) (wz RATP_A) (ac_L F) R (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))
      (X len lib) (ac_lo F) m sx dx mx lib' fc (ac_ab F) Rx /\ GzCallAU.gz_lkeepA d dx lib lib' /\
    GzStateBlkA.gz_in_heapA (table dx lib') g' lib' /\ GzCallAU.gz_bkeepA d dx lib (GzStateBlkA.gzfpA (table d lib) p g) /\
    GzReadSAUW2.rd_hpostW2A gd gi (fun _=>g') p (val,bytes,g') mx (table dx lib') /\ GzReadSAU.buf_bytesA AddrAUS.d_sc_io bytes mx /\
    GzReadSAUW2.blk_mkeepA g g' (table d lib) (table dx lib') /\ exists junk,rw_cells psegsAUS mx AddrAUS.d_sc_io [CB (Z.to_nat len) junk].

Definition returned := returned_at 0.
Definition reader_writes len la lib :=
  Preserve.footprint
    (GzCallInstSAU.gzc_aclientA AI (GzCallAU.gz_blocksA (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)))
      (bv_unsigned (wz (ac_s1 F))))
    (fun a => (X len lib) a \/ GzCallAU.gz_xsysA GzCallInstSAU.gzc_sched_fpA
      GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA (wz RATP_A) a).

Lemma reader_keeps len D la lib v sx Rx mx :
  returned_at len D la lib v sx Rx mx ->
  Spatial.modifies (reader_writes len la lib) m (ms_mem mx).
Proof.
  destruct v as [[[val bytes] gx] dx]. intro H. hnf in H.
  Operation.expose_memory H mx. apply Preserve.preserve. intros a Range Client Outside.
  match goal with K : context [GzipGetcIdleAU.native_post] |- _ =>
    destruct (proj1 K) as (_ & _ & _ & _ & _ & _ & Keep & _);
    exact (proj1 (Keep a Range Client Outside)) end.
Qed.

Definition reader_abi len resv s D la lib ms : Hooked.layout GzipRead.Spec.request GzipReader.Spec.program :=
  ShadowPoint.image psegsAUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AProto.fstepS resv
    (GzipRead.Spec.read g len)
    (fun p : GzipReader.Spec.program => p GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g))
    d R s ms m (reader_writes len la lib) (returned_at len D la lib) (reader_keeps len D la lib).

Definition reader_image (len : Z) (resv : list (Z * Z)) (s : PStateA) (D : Z)
    (la lib : list (AsanCtrl.aptr * Z * Z)) (ms : machine_state) : GzipReader.Spec.layout.
Proof.
  refine (Sink.bind GzipReader.Spec.observe
    (Guard.restrict (reader_abi len resv s D la lib ms) (fun _ => sbufs_cellsA m))
    psegsAUS (fun _ => AddrAUS.d_sc_io) (fun _ => 32769)
    (fun _ => Resource.own (Sink.room psegsAUS AddrAUS.d_sc_io 32769))
    (fun out => fst (fst (fst (fst out)))) _ (fun _ _ h => h) _).
  - intros []. lazymatch goal with |- Factor.factor _ ?Y => change (Factor.factor (sbufs_cellsA m /\ True) Y) end.
    unfold sbufs_cellsA. Slot.owned psegsAUS constr:(AddrAUS.d_sc_io) m.
  - intros [] [[[[[[value bytes] gx] dx] sx] Rx] mx] H.
    hnf in H. cbn [fst snd] in H. Operation.expose_memory H mx.
    apply Sink.clip. apply Sink.unpack.
    match goal with W : GzReadSAU.buf_bytesA _ bytes _ |- _ => exact W end.
Defined.

Lemma reader_lift len resv s D la lib ms :
  impl R (SA_A39_steps.rd39_mRD resv len g d) s (returned_at len D la lib) ms ->
  GzipReader.Spec.contract (reader_image len resv s D la lib ms).
Proof. intro Run. apply Ports.lift. intros [] _. exact Run. Qed.

Theorem join_as len (range:0<=len<=32768) (data:Z->list Z->mem->Prop)
    (retain:forall result bytes mm,Call.data_at len result bytes mm -> data result bytes mm)
    resv s c sv idx e D la lib ms :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
  dinv d -> d_pc d<=d_fe d -> 1<=d_steps d -> GzBoundS.gz_runU (d_steps d-1) g -> d_alloc_n d+9<2^31 ->
  fpA F R -> (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> ShadowGzipHandle.source d c idx e g p ->
  Opened.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib (wz (zt_errno (d_t d))) -> handle m d lib p g ->
  gz_mode g=GZ_READ -> 0<D<=ARM_STACK_A-SAU_DS_FRAME ->
  GzipReader.Spec.contract (reader_image len resv s D la lib ms) ->
  impl R (SA_A39_steps.rd39_mRD resv len g d) s (Call.returned_for F FB sv idx (DslState.h_n e) p keep data len R d m) ms.
Proof.
  intros ok stack block length_sv inv cursor steps run space fp frame fake src opened hand mode fits proof.
  assert (buffers : sbufs_cellsA m) by (unfold Opened.MemInvAo in opened; tauto).
  pose proof (Ports.lower _ _ proof tt (conj buffers I)) as native.
  change (impl R (SA_A39_steps.rd39_mRD resv len g d) s (returned_at len D la lib) ms) in native.
  pose proof src as (pv & slot & n & kind & payload & selected & ptr). rewrite <-selected in kind,payload.
  pose proof opened as (_ & _ & _ & _ & _ & _ & library & _).
  pose proof (Laws.LR_BLKS_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ library) as [perm _].
  pose proof (Laws.LR_ZTINV_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ library) as target.
  assert (errno:Target.ZT_ERRNO_RANGE d) by (destruct target as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & last);exact last).
  assert (sys:GzCallInstSAU.gzc_sys_cellsA m (zt_sys (d_t d))) by (unfold Opened.MemInvAo in opened;tauto).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ sys) as wf.
  assert (bound:GzBoundS.gz_bndU g).
  { apply (GzBoundS_proof.gz_runU_bnd (d_steps d-1));[|exact run]. pose proof (di_wf _ inv) as vm.
    pose proof (vw_steps _ vm). pose proof (vw_budget _ vm). pose proof (vw_step_max _ vm). unfold GzBoundS.GZ_STEPS_MAX;lia. }
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - exact (GzipReadReplayAU.lift resv R m d lib p g len idx s ms (returned_at len D la lib) hand mode bound range inv errno wf payload perm space native).
  - intros [[[val bytes] g'] dx] sx Rx mx (call & filed & exit & so & ticks & er & _ & low & grow & mode' & wb & _ & vrange & count & width & octets & _).
    destruct call as (i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & fr & fc & mm & lib' & -> & post & kept & owned & _ & rep & bytes_at_out & _ & window).
    pose proof (GzipGetcReadTraceAU.returned_handle dx lib' mm p bytes g' rep owned wb) as updated.
    destruct hand as [original members]. pose proof original as ((pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & self & _) & _).
    assert (budget:GzBoundS.gz_runU (d_steps dx) g').
    { assert (ds:d_steps dx=d_steps d) by (rewrite exit;reflexivity). rewrite ds. replace (d_steps d) with (d_steps d-1+1) by lia.
      exact (GzBoundS_proof.gz_runU_step (d_steps d-1) g g' ltac:(lia) run low grow). }
    assert (al:0<=d_alloc_n dx<2^31) by (pose proof (vw_alloc_n _ (di_wf _ inv));lia).
    destruct (GzipRestoreAU.restore F FB R Rx d dx s sx m mm c la lib lib' idx g g' p D fc (X len lib) 9 len sv
      ok stack block fp length_sv frame fake opened inv slot kind payload ptr self members filed exit al so er ltac:(congruence) budget
      (proj1 updated) kept (fun a hit=>hit) ltac:(lia) window (proj1 fits) ltac:(lia)
      (GzipGetcIdleAU.basic_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ post)) as (fp' & mem' & frame' & fake' & saved & valid & valid0).
    assert (dh:d_h dx=d_h d) by (rewrite exit;reflexivity).
    assert (same:ShadowGzipHandle.store idx (DslState.h_n e) g' dx=GzSlotUpdatesA.store dx idx g') by
      (unfold ShadowGzipHandle.store,GzSlotUpdatesA.store,ZliftSRefileA.gz_refile_h;rewrite dh,selected;reflexivity).
    rewrite <-same in mem',valid. pose proof (proj1 (proj1 post)) as growing. pose proof (proj1 (proj2 post)) as form.
    assert (progress:ArmKitPA.mfSA 9 d (ShadowGzipHandle.store idx (DslState.h_n e) g' dx)).
    { eapply GzipRestoreAU.model_frame;[exact exit|exact ticks|exact cursor|lia]. }
    unfold Call.returned_for. exists 9,c,mm,fc,fr,ret,y1,y2,y3,y4,y5,y6,y7,i0,i1,i2,i3,i4,i5,i6.
    split;[replace (ret_pc ret) with ret by (apply bv_eq;vm_compute;reflexivity);reflexivity|].
    split;[exact form|]. split;[apply retain;exact (conj vrange (conj count (conj width (conj octets bytes_at_out))))|].
    split;[exact growing|]. split;[exact fp'|]. split;[exact mem'|].
    split;[exact frame'|]. split;[exact fake'|]. split;[exact saved|]. split;[exact progress|].
    split;[lia|]. split;[exact valid|]. split;[|split;[exact ptr|]].
    + rewrite same,(GzSlotUpdatesA.get_stored _ _ _ valid0 slot),dh,selected;reflexivity.
    + intro buffer. pose proof (GzHeapCloseAU.change_rep lr DriverAstrRepAU.rep _ _ _ _ _ _ _ _ _ opened (conj library buffer)) as strong.
      destruct (DriverAstrGzipAU.restore F FB R Rx d dx s sx m mm c la lib lib' idx g g' p D fc (X len lib) 9 len sv
        ok stack block fp length_sv frame fake strong inv slot kind payload ptr self members filed exit al so er ltac:(congruence) budget
        (proj1 updated) kept (fun a hit=>hit) ltac:(lia) window (proj1 fits) ltac:(lia)
        (GzipGetcIdleAU.basic_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ post)) as (_ & strong' & _).
      exact (proj2 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) strong')).
Qed.
Definition join_at len (range:0<=len<=32768) :=
  join_as len range (Call.data_at len) (fun _ _ _ facts=>facts).
Definition join := join_as 0 ltac:(lia) (fun val _ _=>val=0 \/ val=(-1))
  ltac:(intros val bytes mm (vrange & _);lia).
End Return.
