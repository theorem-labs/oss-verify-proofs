(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Walk Frame FP SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS
  GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA DinvKeepDA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU SAUSpFrame RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzWriteSAU GzRepsCAU LibRepFullA
  GzCallAU GzCallInstSAU GzDpostSeqAU GzDpostMonoAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA GzRhinvCAU LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcIdleAU GzipRestoreAU
  GzArmCallSAU BufferContractAU DriverAstrGzipAU GzHeapCloseAU DriverAstrRepAU DriverAstrGetsAU DriverAstrGetsContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof GzSlotUpdatesA.
Import ListNotations.
Local Open Scope Z_scope.
Module Op := SA_A43_proof.
Module C := GzCallInstSAU.
Module Opened := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Target := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.
Module Inflater := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.
Module Deflater := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAUS.d_sc_io.
Local Notation thread := (wz RATP_A).
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation post := GzipGetcIdleAU.native_post.
Local Notation X d lib p g n := (fun a=>GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g a \/ GzReadP.in_buf io n a).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsReplayAU GzipGetsLineAU GzipGetsPublicEntryAU.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Section Return.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R:ExecF.footprint) (d:DS) (m:mem) (p n:Z) (g:gzst).
Definition native D la lib (r:((option (list Z)*gzst)*DS)) sx Rx ms :=
  let '((out,last),dx):=r in exists final lib' fc s9 s10 data,
  post D (wz (ac_s1 F)) thread (ac_L F) R (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)) (X d lib p g n)
    (ac_lo F) m sx dx final lib' fc (ac_ab F) Rx /\ GzCallAU.gz_lkeepA d dx lib lib' /\
  handle final dx lib' p last /\ GzipGetsLineAU.line final out /\ rw_cells psegsAUS final io [CB 32769 data] /\
  BufferContractAU.ret37 F FB (wz 2) DriverAstrGetsContextAU.SA43_RET_GETS (wz (match out with None=>0 | Some _=>io end))
      (wz n) (wz p) (wz (FB+208)) s9 s10 (wz (V_A F)) fc final ms.
Definition witness D s c r sx Rx ms := exists la lib,
  Opened.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib (wz (zt_errno (d_t d))) /\
  handle m d lib p g /\ native D la lib r sx Rx ms.
Theorem join_witness resv D d0 s c sv i e la lib ms :
  DriverAstrGetsContextAU.ctx resv F FB sv -> GzipGetsPublicEntryAU.state_for DriverAstrRepAU.rep F FB R d s m c sv -> Op.room43 d0 0 d -> Op.hslot43 d c i e p ->
  h_kind e=K_GZ -> h_p e=Some (ZO_gz g) -> Opened.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib (wz (zt_errno (d_t d))) ->
  handle m d lib p g -> gz_mode g=GZ_READ -> 0<=n<=32768 -> 0<D<=ARM_STACK_A-SAU_DS_FRAME -> GzBoundS.gz_runU (d_steps d-1) g ->
  impl R (Op.mGG43 resv n g d) s (witness D s c) ms ->
  impl R (Op.mGG43 resv n g d) s (DriverAstrGetsAU.call_return F FB R d0 m sv i (h_n e) p n) ms.
Proof.
  intros (ok & aligned & fb & slen & reserved) (fp & memc & frame & fake) (room & prior & prev & inv)
    (pointer & index & selected & _ & ptr) kind payload opened represented read width depth run call.
  rewrite <-selected in kind,payload.
  pose proof opened as (_ & _ & _ & _ & _ & _ & library & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.LR_BLKS_lawA_ok Deflater.srep_defA Inflater.srep_infA Target.trepA Target.tfpA
    GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA _ _ _ _ _ library) as [perm _].
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.LR_ZTINV_lawA_ok Deflater.srep_defA Inflater.srep_infA Target.trepA Target.tfpA
    GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA _ _ _ _ _ library) as zt.
  assert (errno:ZtInvU.ZT_ERRNO_RANGE d) by (destruct zt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & last);exact last).
  assert (sc:C.gzc_sys_cellsA m (zt_sys (d_t d))) by (unfold Opened.MemInvAo in opened;tauto).
  assert (bounded:GzBoundS.gz_bndU g).
  { apply (GzBoundS_proof.gz_runU_bnd (d_steps d-1));[|exact run].
    pose proof (di_wf _ inv) as vm. pose proof (vw_steps _ vm);pose proof (vw_budget _ vm);pose proof (vw_step_max _ vm).
    pose proof (proj1 prior);pose proof (ArmKitPA.mf_stepsA _ _ _ prev);unfold GzBoundS.GZ_STEPS_MAX;lia. }
  pose proof (ArmKitPA.mf_alloc_nA _ _ _ prev) as count.
  assert (space:d_alloc_n d+32<2^31) by (destruct room as ((_ & limit & _) & _);unfold ARM_TICKS_MAX in limit;lia).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - exact (GzipGetsReplayAU.lift resv R m d lib p g i n s ms (witness D s c)
       represented read bounded inv errno (SysCellsP.sys_cells_wf _ _ _ _ sc) payload perm width space call).
  - intros [[out last] dx] sx Rx mx (result & filed & exit & so & ticks & low & grow & mode & err).
    destruct result as (la1 & lib1 & opened1 & represented1 & result).
    pose proof opened1 as (_ & _ & _ & _ & _ & _ & new_library & _).
    pose proof (proj2 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) memc)) as format.
    pose proof (GzHeapCloseAU.change_rep lr DriverAstrRepAU.rep _ _ _ _ _ _ _ _ _ opened1 (conj new_library format)) as strong.
    destruct result as (final & libx & fc & s9 & s10 & data & after & kept & updated & line & entire & registers).
    destruct represented1 as [original members].
    pose proof original as ((? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & self & _) & _).
    pose proof (ArmKitPA.mf_stepsA _ _ _ prev) as steps. pose proof (proj1 prior) as begun.
    assert (bound:GzBoundS.gz_runU (d_steps dx) last).
    { assert (same:d_steps dx=d_steps d) by (rewrite exit;reflexivity). rewrite same.
      replace (d_steps d) with (d_steps d-1+1) by lia. eapply GzBoundS_proof.gz_runU_step;eassumption || lia. }
    assert (alloc:0<=d_alloc_n dx<2^31) by (pose proof (vw_alloc_n _ (di_wf _ inv));lia).
    destruct (DriverAstrGzipAU.restore F FB R Rx d dx s sx m final c la1 lib1 libx i g last p D fc (X d lib1 p g n) 8 32769 sv
      ok aligned fb fp slen frame fake strong inv index kind payload ptr self members filed exit alloc so err ltac:(congruence)
      bound (proj1 updated) kept ltac:(intros a [owned|buf];[now left|right;unfold GzReadP.in_buf in *;lia])
      ltac:(lia) (ex_intro _ data entire) (proj1 depth) ltac:(lia)
      (GzipGetcIdleAU.basic_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ after)) as (grown & mem' & frame' & fake' & pres & valid & valid0).
    assert (dh:d_h dx=d_h d) by (rewrite exit;reflexivity).
    assert (same:Op.hs43 dx i last (h_n e)=GzSlotUpdatesA.store dx i last) by
      (unfold Op.hs43,GzSlotUpdatesA.store,ZliftSRefileA.gz_refile_h;rewrite dh,selected;reflexivity).
    rewrite <-same in mem',valid. pose proof (proj1 (proj1 after)) as fpk. pose proof (proj1 (proj2 after)) as form.
    assert (spent:ArmKitPA.mfSA 8 d (Op.hs43 dx i last (h_n e))).
    { eapply GzipRestoreAU.model_frame;[exact exit|exact ticks|exact (DinvKeepDA.dinv_pcA _ inv)|lia]. }
    split;[exact fpk|]. exists c,final,8,fc,s9,s10.
    split;[exact (conj grown (conj mem' (conj frame' fake')))|]. split.
    + exact (conj room (conj prior (conj (ArmKitPA.mf_transA 0 8 _ _ _ prev spent ltac:(lia) ltac:(lia)) valid))).
    + split;[lia|]. split.
      * split;[exact pointer|]. split;[exact index|]. split;[|exact ptr].
        change (h_p (nthN i (d_h (Op.hs43 dx i last (h_n e))) h_empty) = Some (ZO_gz last)).
        rewrite same,GzSlotUpdatesA.get_stored by assumption;rewrite dh,selected;reflexivity.
      * exact (conj (or_introl mode) (conj pres (conj line (conj form registers)))).
Qed.
Theorem join resv D d0 s c sv i e la lib ms :
  DriverAstrGetsContextAU.ctx resv F FB sv -> GzipGetsPublicEntryAU.state_for DriverAstrRepAU.rep F FB R d s m c sv -> Op.room43 d0 0 d -> Op.hslot43 d c i e p ->
  h_kind e=K_GZ -> h_p e=Some (ZO_gz g) -> Opened.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib (wz (zt_errno (d_t d))) ->
  handle m d lib p g -> gz_mode g=GZ_READ -> 0<=n<=32768 -> 0<D<=ARM_STACK_A-SAU_DS_FRAME -> GzBoundS.gz_runU (d_steps d-1) g ->
  impl R (Op.mGG43 resv n g d) s (native D la lib) ms ->
  impl R (Op.mGG43 resv n g d) s (DriverAstrGetsAU.call_return F FB R d0 m sv i (h_n e) p n) ms.
Proof.
  intros ctx entry room slot kind payload opened hand mode width depth bound call.
  eapply (join_witness resv D d0 s c sv i e la lib ms);try assumption.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono;[exact call|].
  intros r sx Rx last native_result. exists la,lib. exact (conj opened (conj hand native_result)).
Qed.
End Return.
