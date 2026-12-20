(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcIdleAU GzipGetcReadTraceAU GzipFreadReplayAU GzipRestoreAU DriverAstrFreadCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzSlotUpdatesA.
Import ListNotations. Local Open Scope Z_scope.
Module Zd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.
Module Target := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.
Module Zi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.
Module Zt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.
Module Call := DriverAstrFreadCallAU.
Module C := GzCallInstSAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipFreadModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunCPf GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostSeqAU GzStateKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrGzipAU GzHeapCloseAU WriterHandleAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import FP ZBridge.
Local Open Scope Z_scope.
Local Notation image := psegsAUS.
Local Notation io := AddrAUS.d_sc_io.
Local Notation ret := (wz (AddrAUS.f_dsl_step+0x3a6c)).
Local Notation X d lib p g len := (fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.in_buf io len a).

Section Return.
Context {rc:runConstT}.
Definition public_post D F FB R d m la lib p g (ov:bool) (size items:Z) (rresult rerr:word) (r:((Z*list Z)*gzst)*DS) sx Rx ms :=
  let '(((v,bs),gx),dx):=r in let len:=if ov then 0 else size*items in
  exists i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 frx fx mm lib',
    ms=MS (arm_regsSAU F FB (wz (FB+256)) ret (wz (ac_gp F)) (wz RATP_A) i0 i1 i2 (wz v) y1 y2 y3 y4 y5 y6 y7
      (wz (Z.b2z ov)) (wz p) (wz (if ov then 0 else items)) (wz (if ov then 0 else size)) rerr rresult i3 i4 i5 i6)
      frx (ret_pc ret) fx None mm (seg_rom image) /\
    GzipGetcIdleAU.native_post D (wz (ac_s1 F)) (wz RATP_A) (ac_L F) R (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))
      (X d lib p g len) (ac_lo F) m sx dx mm lib' fx (ac_ab F) Rx /\ GzCallAU.gz_lkeepA d dx lib lib' /\
    GzStateBlkA.gz_in_heapA (table dx lib') gx lib' /\
    (gz_mode gx=GZ_READ -> GzReadSAUW2.rd_hpostW2A gd gi snd p (bs,gx) mm (table dx lib')) /\
    GzReadSAU.buf_bytesA io bs mm /\ (exists b,rw_cells image mm io [CB (Z.to_nat len) b]) /\
    v=Z.of_nat (length bs)/size /\ Z.of_nat (length bs)<=len.

Theorem returned resv D F FB R d s m c sv idx e la lib p g (ov:bool) size items rresult rerr entry :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  length sv=13%nat -> fpA F R -> (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m ->
  dinv d -> d_pc d<=d_fe d -> 1<=d_steps d -> GzBoundS.gz_runU (d_steps d-1) g -> d_alloc_n d+9<2^31 ->
  ShadowGzipHandle.source d c idx e g p -> MemInvAc DriverAstrRepAU.rep hp AI (arm_ctxA F FB) R d s m c ->
  Opened.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib (wz (zt_errno (d_t d))) -> handle m d lib p g ->
  0<D<=ARM_STACK_A-SAU_DS_FRAME -> gz_mode g=GZ_READ ->
  (gz_again g=0 -> GzReadM.gz_serious g=false \/ 0<gz_have g) -> (size*items=0 -> gz_again g<>0) ->
  (if ov then size=4294967297 /\ items=4294967296 else 0<=size<=16 /\ 0<=items<=4096 /\ size*items<=32768) ->
  Call.spills F ov size items m ->
  impl R (GzipFreadModel.read resv size items g d) s (public_post D F FB R d m la lib p g ov size items rresult rerr) entry ->
  impl R (GzipFreadModel.read resv size items g d) s (Call.returned F FB sv idx (DslState.h_n e) p ov size items R d m) entry.
Proof.
  intros ok stack block length_sv fp frame fake inv cursor steps prior space src mem opened hand depth mode status zero_retry shape spills native.
  assert (sw:0<=size<2^64 /\ 0<=items<2^64) by (destruct ov;lia).
  assert (item_range:size*items<=32768 \/ 2^64<=size*items) by (destruct ov;[right;destruct shape as [-> ->];apply Z.leb_le;reflexivity|left;lia]).
  set (len:=if ov then 0 else size*items).
  assert (extent:0<=len<=32768) by (unfold len;destruct ov;nia).
  pose proof src as (pv & slot & number & kind & payload & selected & ptr). rewrite <-selected in kind,payload.
  pose proof opened as (_ & _ & _ & _ & _ & _ & library & _).
  pose proof (Laws.LR_BLKS_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ library) as [perm _].
  pose proof (Laws.LR_ZTINV_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ library) as target.
  assert (errno:Target.ZT_ERRNO_RANGE d) by (destruct target as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & last);exact last).
  assert (sys:GzCallInstSAU.gzc_sys_cellsA m (zt_sys (d_t d))) by (unfold Opened.MemInvAo in opened;tauto).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ sys) as wf.
  assert (bound:GzBoundS.gz_bndU g).
  { apply (GzBoundS_proof.gz_runU_bnd (d_steps d-1));[|exact prior]. pose proof (di_wf _ inv) as vm.
    pose proof (vw_steps _ vm). pose proof (vw_budget _ vm). pose proof (vw_step_max _ vm). unfold GzBoundS.GZ_STEPS_MAX;lia. }
  pose proof (proj2 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) mem)) as format.
  pose proof (GzHeapCloseAU.change_rep lr DriverAstrRepAU.rep _ _ _ _ _ _ _ _ _ opened (conj library format)) as strong.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - exact (GzipFreadReplayAU.lift_selected resv R m d lib p g size items idx s entry _ hand mode status bound
      ltac:(lia) ltac:(lia) zero_retry item_range inv errno wf payload perm space native).
  - intros [[[v bs] gx] dx] sx Rx ms (call & filed & exit & so & count & err & low & grow & mode' & wb & octets).
    destruct call as (i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & frx & fx & mm & lib' &
      -> & post & keep & own & rep & data & window & val & upper).
    pose proof (GzipGetcReadTraceAU.returned_handle dx lib' mm p bs gx (rep mode') own wb) as updated.
    pose proof (proj1 hand) as ((pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & self & _) & _).
    assert (run:GzBoundS.gz_runU (d_steps dx) gx).
    { assert (ds:d_steps dx=d_steps d) by (rewrite exit;reflexivity). rewrite ds. replace (d_steps d) with (d_steps d-1+1) by lia.
      exact (GzBoundS_proof.gz_runU_step (d_steps d-1) g gx ltac:(lia) prior low grow). }
    assert (alloc:0<=d_alloc_n dx<2^31) by (pose proof (vw_alloc_n _ (di_wf _ inv));lia).
    destruct (DriverAstrGzipAU.restore F FB R Rx d dx s sx m mm c la lib lib' idx g gx p D fx (X d lib p g len) 9 len sv
      ok stack block fp length_sv frame fake strong inv slot kind payload ptr self (proj2 hand) filed exit alloc so err ltac:(congruence)
      run (proj1 updated) keep (fun a h=>h) ltac:(lia) window ltac:(lia) ltac:(lia)
      (GzipGetcIdleAU.basic_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ post)) as (fp' & mem' & frame' & fake' & saved & valid & inv').
    assert (dh:d_h dx=d_h d) by (rewrite exit;reflexivity).
    assert (same:ShadowGzipHandle.store idx (DslState.h_n e) gx dx=GzSlotUpdatesA.store dx idx gx)
      by (unfold ShadowGzipHandle.store,GzSlotUpdatesA.store,ZliftSRefileA.gz_refile_h;rewrite dh,selected;reflexivity).
    rewrite <-same in mem',valid.
    assert (spill:forall a off,0<=off<=88 -> rw_cells image m (ac_s1 F+off) [C8 a] -> rw_cells image mm (ac_s1 F+off) [C8 a]).
    { intros a off ofs old. pose proof ok as (_ & above & room & high & ceil & _). pose proof (@ATOP_lo rc).
      assert (wordsp:0<=ac_s1 F<2^47 /\ ac_s1 F+off+8<=2^47) by (unfold ARM_STACK_A,SAU_DS_FRAME,ATOP_MIN in *;lia).
      assert (agree:forall x,ac_s1 F+off<=x<ac_s1 F+off+8 ->
        mm (wa x)=m (wa x) /\ (wview image m (wa x)<>None -> wview image mm (wa x)<>None)).
      { intros x inside. eapply (GzDpostSeqAU.gz_call_post_stk_sameA image (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI) (C.gzc_apresA AI)
          C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA
          C.gzc_glob_shzA (C.gzc_aclientA AI) (C.gzc_apres_clientA AI) (C.gzc_aclient_aboveA AI) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x post).
        - rewrite wa_unsigned by lia;lia.
        - lia.
        - intros [touch|io'].
          + destruct (WriterHandleAU.hnd_fp_blkA gd gi _ p g lib m x (proj1 (proj1 hand)) (proj2 hand) touch) as (b & member & range).
            pose proof opened as (_ & _ & _ & _ & _ & heap & _).
            pose proof (Opened.blkA_range AI _ _ _ (arm_ctxA F FB) la lib m b heap
              ltac:(apply in_or_app;right;apply in_or_app;right;exact member)) as (_ & _ & below).
            change (LibBlkMapA.ab3_addr b+LibBlkMapA.ab3_size b<=ATOP) in below. unfold ARM_STACK_A,SAU_DS_FRAME in *;lia.
          + unfold GzReadP.in_buf in io'. assert (base:io+32768<=ATOP_MIN) by (apply Z.leb_le;reflexivity).
            unfold ARM_STACK_A,SAU_DS_FRAME in *;lia.
        - intros hit. pose proof (C.gzc_xsys_belowA _ hit). unfold ARM_STACK_A,SAU_DS_FRAME in *;lia. }
      eapply GzStateKeepAU.rw_cells_agree_wkA;[exact old| |];intros x inside;change (ac_s1 F+off<=x<ac_s1 F+off+8) in inside.
      - exact (proj2 (agree _ inside)).
      - exact (proj1 (agree _ inside)). }
    assert (vnonneg:0<=v) by (rewrite val;destruct (Z.eq_dec size 0) as [->|neq];[rewrite Z.div_0_r;lia|apply Z.div_pos;lia]).
    assert (used:0<=v*size<=Z.of_nat (length bs)).
    { destruct (Z.eq_dec size 0) as [->|neq];[nia|]. pose proof (Z.div_mod (Z.of_nat (length bs)) size ltac:(lia)).
      pose proof (Z.mod_pos_bound (Z.of_nat (length bs)) size ltac:(lia)). nia. }
    unfold Call.returned. exists 9,c,mm,fx,frx,ret,y1,y2,y3,y4,y5,y6,y7,rresult,rerr,i0,i1,i2,i3,i4,i5,i6.
    replace (ret_pc ret) with ret by (apply bv_eq;vm_compute;reflexivity).
    split;[reflexivity|]. split;[exact (proj1 (proj2 post))|]. split;[nia|]. split;[exact (proj1 (proj1 post))|].
    split;[exact fp'|]. split;[exact mem'|]. split;[exact frame'|]. split;[exact fake'|]. split;[exact saved|].
    split;[eapply GzipRestoreAU.model_frame;[exact exit|exact count|exact cursor|lia]|].
    split;[lia|]. split;[exact valid|]. split;[rewrite same,GzSlotUpdatesA.get_stored by assumption;reflexivity|]. split;[exact ptr|]. split.
    + destruct spills as (it & sz & note). split;[intro normal;apply spill;[lia|apply it;exact normal]|].
      split;[intro normal;apply spill;[lia|apply sz;exact normal]|apply spill;[lia|exact note]].
    + intros _ _. cbv zeta. set (n:=Z.to_nat (v*size)).
      assert (amount:Z.of_nat (length (firstn n bs))=v*size) by (rewrite firstn_length_le;unfold n;lia).
      split;[exact amount|]. split;[unfold zlength;lia|]. split;[apply GzCompRunCPf.Forall_firstn_c;exact octets|].
      apply rw_cells_bytes_at in data. cbn [cells_bytes cbytes] in data;rewrite app_nil_r in data.
      rewrite <-(firstn_skipn n bs) in data. unfold to_bytes in data |- *. rewrite map_app in data. exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) data)).
Qed.
End Return.
