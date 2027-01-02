(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked Preserve Spatial Operation Guard Sink Slot Resource Ports Factor.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require ShadowPoint.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipRead Require Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipReader Require Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AProto.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg SASpFrame ArmStmtSA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzWriteSA GzRepsCA GzCallA GzCallInstSA GzReadSA GzReadSAW2 LibRepFullA ZtRepA ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA LibRepA LibLawsStateA GzRhinvCA ASpPresSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcIdleA GzipGetcReadTraceA GzipReadReplayA GzipRestoreA GzSlotUpdatesA
  SA_A39_steps SA_A39_walk GzipReadSiteA.
Import ListNotations. Local Open Scope Z_scope.
Module Zd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.
Module Target := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.
Module Zi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepA.
Module Zt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.
Module Row := GzipReadSiteA.Row.
Module Opened := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
Module Laws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsStateA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation rh := GzRhinvCA.gz_rhinvCA.
Local Notation handle := (GzWriteSA.gz_ahandleA gd gi rh).
Local Notation wz := (Z_to_bv 64).
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation table d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
Local Notation ret := (wz SA_A39_walk.SA39_RET_READ).
Section Return.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R:ExecF.footprint) (d:DS) (m:mem) (g:gzst) (p len:Z) (s6 s10 s11:word).
Local Notation X lib := (fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.in_buf AddrAS.d_sc_io len a).
Definition returned D la lib (r:((Z*list Z)*gzst)*DS) sx Rx ms :=
  let '(((val,bytes),g'),dx):=r in
  exists i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr fc mx lib',
    ms=MS (arm_regsSA F FB (wz 2) ret (wz (ac_gp F)) (wz RATP_A) i0 i1 i2 (wz val) y1 y2 y3 y4 y5 y6 y7
        s6 (wz p) (wz len) (wz (FB+272)) s10 s11 i3 i4 i5 i6) fr (ret_pc ret) fc None mx (seg_rom psegsAS) /\
    GzipGetcIdleA.native_post D (wz (ac_s1 F)) (wz RATP_A) (ac_L F) R (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))
      (X lib) (ac_lo F) m sx dx mx lib' fc (ac_ab F) Rx /\ GzCallA.gz_lkeepA d dx lib lib' /\
    GzStateBlkA.gz_in_heapA (table dx lib') g' lib' /\ GzCallA.gz_bkeepA d dx lib (GzStateBlkA.gzfpA (table d lib) p g) /\
    GzReadSAW2.rd_hpostW2A gd gi (fun _=>g') p (val,bytes,g') mx (table dx lib') /\ GzReadSA.buf_bytesA AddrAS.d_sc_io bytes mx /\
    GzReadSAW2.blk_mkeepA g g' (table d lib) (table dx lib') /\ exists junk,rw_cells psegsAS mx AddrAS.d_sc_io [CB (Z.to_nat len) junk].

Definition reader_writes la lib :=
  Preserve.footprint
    (GzCallInstSA.gzc_aclientA AI (GzCallA.gz_blocksA (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)))
      (bv_unsigned (wz (ac_s1 F))))
    (fun a => (X lib) a \/ GzCallA.gz_xsysA GzCallInstSA.gzc_sched_fpA
      GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA (wz RATP_A) a).

Lemma reader_keeps D la lib v sx Rx mx :
  returned D la lib v sx Rx mx ->
  Spatial.modifies (reader_writes la lib) m (ms_mem mx).
Proof.
  destruct v as [[[val bytes] gx] dx]. intro H. hnf in H.
  Operation.expose_memory H mx. apply Preserve.preserve. intros a Range Client Outside.
  match goal with K : context [GzipGetcIdleA.native_post] |- _ =>
    destruct (proj1 K) as (_ & _ & _ & _ & _ & _ & Keep & _);
    exact (proj1 (Keep a Range Client Outside)) end.
Qed.

Definition reader_abi resv s D la lib ms : Hooked.layout GzipRead.Spec.request GzipReader.Spec.program :=
  ShadowPoint.image psegsAS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AProto.fstepS resv
    (GzipRead.Spec.read g len)
    (fun p : GzipReader.Spec.program => p GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g))
    d R s ms m (reader_writes la lib) (returned D la lib) (reader_keeps D la lib).

Definition reader_image (resv : list (Z * Z)) (s : PStateA) (D : Z)
    (la lib : list (AsanCtrl.aptr * Z * Z)) (ms : machine_state) : GzipReader.Spec.layout.
Proof.
  refine (Sink.bind GzipReader.Spec.observe
    (Guard.restrict (reader_abi resv s D la lib ms) (fun _ => sbufs_cellsA m))
    psegsAS (fun _ => AddrAS.d_sc_io) (fun _ => 32769)
    (fun _ => Resource.own (Sink.room psegsAS AddrAS.d_sc_io 32769))
    (fun out => fst (fst (fst (fst out)))) _ (fun _ _ h => h) _).
  - intros []. lazymatch goal with |- Factor.factor _ ?Y => change (Factor.factor (sbufs_cellsA m /\ True) Y) end.
    unfold sbufs_cellsA. Slot.owned psegsAS constr:(AddrAS.d_sc_io) m.
  - intros [] [[[[[[value bytes] gx] dx] sx] Rx] mx] H.
    hnf in H. cbn [fst snd] in H. Operation.expose_memory H mx.
    apply Sink.clip. apply Sink.unpack.
    match goal with W : GzReadSA.buf_bytesA _ bytes _ |- _ => exact W end.
Defined.

Lemma reader_lift resv s D la lib ms :
  impl R (SA_A39_steps.rd39_mRD resv len g d) s (returned D la lib) ms ->
  GzipReader.Spec.contract (reader_image resv s D la lib ms).
Proof. intro Run. apply Ports.lift. intros [] _. exact Run. Qed.

Theorem join resv d0 s m0 c sv idx e D la lib ms :
  Row.ctx39 resv F FB sv -> arm_roomA d0 -> gz_roomSA d0 -> ArmKitPA.mfSA 0 d0 d -> d_h d=d_h d0 -> dinv d ->
  fpA F R -> (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m ->
  presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m -> ShadowGzipHandle.source d c idx e g p ->
  Opened.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib (wz (zt_errno (d_t d))) -> handle m d lib p g ->
  gz_mode g=GZ_READ -> 0<=len<=32768 -> 0<D<=ARM_STACK_A-SA_DS_FRAME ->
  GzipReader.Spec.contract (reader_image resv s D la lib ms) ->
  impl R (SA_A39_steps.rd39_mRD resv len g d) s (fun r sx Rx mx=>Row.rd_post39 lr hp AI F FB R d0 m0 sv idx (DslState.h_n e) p
    s6 (wz len) s10 s11 (fst r) (snd r) sx Rx mx) ms.
Proof.
  intros (ok & stack & block & length_sv & _) room gzroom prefix handles inv fp frame fake before src opened hand mode length_ok fits proof.
  assert (buffers : sbufs_cellsA m) by (unfold Opened.MemInvAo in opened; tauto).
  pose proof (Ports.lower _ _ proof tt (conj buffers I)) as native.
  change (impl R (SA_A39_steps.rd39_mRD resv len g d) s (returned D la lib) ms) in native.
  pose proof src as (pv & slot & n & kind & payload & selected & ptr). rewrite <-selected in kind,payload.
  pose proof opened as (_ & _ & _ & _ & _ & _ & library & _).
  pose proof (Laws.LR_BLKS_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ library) as [perm _].
  pose proof (Laws.LR_ZTINV_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ library) as target.
  assert (errno:Target.ZT_ERRNO_RANGE d) by (destruct target as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & last);exact last).
  assert (sys:GzCallInstSA.gzc_sys_cellsA m (zt_sys (d_t d))) by (unfold Opened.MemInvAo in opened;tauto).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ sys) as wf.
  assert (steps:1<=d_steps d) by (rewrite (ArmKitPA.mf_stepsA _ _ _ prefix);exact (proj1 gzroom)).
  assert (run:GzBoundS.gz_runU (d_steps d-1) g).
  { rewrite (ArmKitPA.mf_stepsA _ _ _ prefix). apply (proj2 gzroom idx g slot). now rewrite <-handles. }
  assert (bound:GzBoundS.gz_bndU g).
  { apply (GzBoundS_proof.gz_runU_bnd (d_steps d-1));[|exact run]. pose proof (di_wf _ inv) as vm.
    pose proof (vw_steps _ vm). pose proof (vw_budget _ vm). pose proof (vw_step_max _ vm). unfold GzBoundS.GZ_STEPS_MAX;lia. }
  pose proof (ArmKitPA.mf_alloc_nA _ _ _ prefix) as count0.
  assert (space:d_alloc_n d+9<2^31) by (destruct room as ((_ & room' & _) & _);unfold ARM_TICKS_MAX in room';lia).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
  - exact (GzipReadReplayA.lift resv R m d lib p g len idx s ms (returned D la lib) hand mode bound length_ok inv errno wf payload perm space native).
  - intros [[[val bytes] g'] dx] sx Rx mx (call & filed & exit & so & ticks & er & _ & low & grow & mode' & wb & _ & vrange & count & width & octets & _).
    destruct call as (i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & fr & fc & mm & lib' & -> & post & kept & owned & _ & rep & bytes_at_out & _ & window).
    pose proof (GzipGetcReadTraceA.returned_handle dx lib' mm p bytes g' rep owned wb) as updated.
    destruct hand as [original members]. pose proof original as ((pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & self & _) & _).
    assert (budget:GzBoundS.gz_runU (d_steps dx) g').
    { assert (ds:d_steps dx=d_steps d) by (rewrite exit;reflexivity). rewrite ds. replace (d_steps d) with (d_steps d-1+1) by lia.
      exact (GzBoundS_proof.gz_runU_step (d_steps d-1) g g' ltac:(lia) run low grow). }
    assert (al:0<=d_alloc_n dx<2^31) by (pose proof (vw_alloc_n _ (di_wf _ inv));lia).
    destruct (GzipRestoreA.restore F FB R Rx d dx s sx m mm c la lib lib' idx g g' p D fc (X lib) 9 len sv
      ok stack block fp length_sv frame fake opened inv slot kind payload ptr self members filed exit al so er ltac:(congruence) budget
      (proj1 updated) kept (fun a hit=>hit) ltac:(lia) window (proj1 fits) ltac:(lia)
      (GzipGetcIdleA.basic_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ post)) as (fp' & mem' & frame' & fake' & saved & valid & valid0).
    assert (dh:d_h dx=d_h d) by (rewrite exit;reflexivity).
    assert (same:Row.hs39 idx (DslState.h_n e) g' dx=GzSlotUpdatesA.store dx idx g') by
      (unfold Row.hs39,GzSlotUpdatesA.store,ZliftSRefileA.gz_refile_h;rewrite dh,selected;reflexivity).
    rewrite <-same in mem',valid. pose proof (proj1 (proj1 post)) as growing. pose proof (proj1 (proj2 post)) as form.
    assert (progress:ArmKitPA.mfSA 9 d (Row.hs39 idx (DslState.h_n e) g' dx)).
    { eapply GzipRestoreA.model_frame;[exact exit|exact ticks|rewrite (ArmKitPA.mf_feA _ _ _ prefix);exact (proj2 (ArmKitPA.mf_pcA _ _ _ prefix))|lia]. }
    unfold Row.rd_post39. cbn [fst snd]. split;[exact growing|]. exists fc,mm,c. split.
    + unfold Row.ret39,arm_regsSA. replace (ret_pc ret) with ret by (apply bv_eq;vm_compute;reflexivity). repeat eexists.
    + split;[exact form|]. split;[lia|]. split;[exact (conj fp' (conj mem' (conj frame' fake')))|].
      split;[eapply ASpPresSA.presFA_trans;eassumption|]. split.
      * exact (conj room (conj gzroom (conj (ArmKitPA.mf_transA 0 9 _ _ _ prefix progress ltac:(lia) ltac:(lia)) valid))).
      * split.
        -- unfold Row.gzh39. rewrite same,GzSlotUpdatesA.get_stored by assumption. rewrite dh,selected. auto.
        -- intros positive. specialize (count positive). split;[symmetry;exact count|]. split;[exact octets|]. split;[change (val<=32768);lia|].
           apply rw_cells_bytes_at in bytes_at_out. cbn [cells_bytes cbytes] in bytes_at_out. now rewrite app_nil_r in bytes_at_out.
Qed.
End Return.
