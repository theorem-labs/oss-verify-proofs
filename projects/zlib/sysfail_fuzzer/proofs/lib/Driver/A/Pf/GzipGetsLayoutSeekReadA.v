(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchIndexedA GzipFetchLayoutA.
 
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Frame Cells FP Walk ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM ZHooksS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_prefix.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA SASpFrame ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzDpostSeqA GzDpostMonoA GzCallInstSA ZliftSKitA GzWriteSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA LibRepA DriverRuntimeKitA GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof SA_A43_walk GzipGetsLayoutSkipInvokeA GzipGetsRefillStartA GzipGetsRefillEntryA GzSkipWalkA
  GzipGetsFetchFiledA GzipGetsSeekFrameA GzipGetsSkipTraceA GzipGetsLayoutSeekLoopA GzipGetsLayoutEmptyFetchA GzipGetsNativeFetchA GzipReadCallFrameA GzipGetcCallerA GzipGetcIdleA GzipReadBufferLoopFrameA.
Local Open Scope Z_scope. Import ListNotations.
Module Op := SA_A43_proof.
Module I := GzipGetsLayoutSkipInvokeA.
Module C := GzCallInstSA.
Local Notation io := AddrAS.d_sc_io.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA.
Local Notation wz := (Z_to_bv 64).
Local Notation ret := (wz SA_A43_walk.SA43_RET_GETS).
Local Notation thread := (wz RATP_A).
Local Notation window d lib p g n := (fun a=>GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g a \/ GzReadP.in_buf AddrAS.d_sc_io n a).
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation post := GzipGetcIdleA.native_post.

Theorem run {rc:runConstT} resv D child F FB R d0 d s m c sv g p n h dx sx Rx ms :
  GzipFetchIndexedA.specification resv child -> 0<child<=D-176 -> child mod 8=0 ->
  0<p<2^64 -> 1<n<=32768 -> gz_pos g+gz_skip g<=GzBoundS.GZ_BND ->
  GzipGetsSkipTraceA.result d g dx h -> I.returned resv D F FB R d s m c p g n ((0,h),dx) sx Rx ms -> 4528<=D<=ARM_STACK_A-SA_DS_FRAME ->
  Op.ctx43 resv F FB sv -> Op.st43c lr hp AI F FB R d s m c sv -> Op.room43 d0 0 d ->
  (exists mx,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverRuntimeKitA.kit mx /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) mx m) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA Rx (lift resv (gzgets_siteP_prefix.RESTm n GzReadM.GZ_RD_FUEL (0,h)) dx) sx
    (GzipGetsFetchFiledA.witness F FB R d m p n g D s c) ms.
Proof.
  intros fetch fits aligned pointer width posbound trace (la & lib & er & start & old & libx & junk & s9 & s10 & opened & edits & wm & hand & updated & outer & kept &
    maps & schedule & config & alloc & hvalid & lower & upper & files & saved & original_data & data & next & (cleared & rs & link & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & live & machine) &
    f0 & prepared & at_start) depth (ok & ds & fb & slen & reserved) (foot & _) (arm & prior & effect & inv) runtime.
  assert (er=wz (zt_errno (d_t d))) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo in opened;
    repeat lazymatch type of opened with | ?A /\ _ => first [exact (proj1 opened)|apply proj2 in opened] end). subst er.
  set (top:=ac_s1 F) in *. set (lb:=ac_lb F++la) in *. set (fk:=ac_fk (arm_ctxA F FB)) in *.
  set (lo:=ac_lo F) in *. set (L:=ac_L F) in *. set (B:=ac_ab F) in *. set (mf:=ms_mem ms) in *. set (fcx:=ms_fcsr ms) in *.
  pose proof prepared as [(_ & _ & _ & _ & _ & sys & _ & _ & _ & valid & _) (_ & _ & _ & form & _ & _ & _ & _ & budget & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & free & _).
  pose proof (proj1 (GzipGetcCallerA.ready resv F FB R d s m c la lib ret f0 D 0 ok ds foot opened inv ltac:(lia)
    budget form eq_refl reserved runtime)) as before. fold L lo B top lb fk in before.
  assert (topw:bv_unsigned (wz top)=top).
  { pose proof saved as (_ & (_ & _ & _ & (_ & _ & high & low & _) & _) & _).  change (top<=2^47) in high;change (LayoutA.HIGHMEM_LO<=top-176) in low;apply unsigned_lit;unfold LayoutA.HIGHMEM_LO in low;lia. }
  pose proof (GzipGetsSkipTraceA.tracked resv D 0 0 L R Rx m start mf s sx d dx lb lib libx fk ret (wz top)
    thread f0 fcx lo B p g h n ltac:(lia) ltac:(lia) before prepared hand at_start updated
    ltac:(now rewrite topw) wm outer kept trace) as tracked.
  pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 trace))))))) as spent.
  assert (budgetx:d_alloc_n dx+15<2^31).
  { destruct arm as ((_ & cap & _) & _). pose proof (ArmKitPA.mf_alloc_nA _ _ _ effect);unfold ARM_TICKS_MAX in cap;lia. }
  destruct (next 15 budgetx) as [parent pin].
  destruct saved as (block & (cells & stack & validx & geometry & area) & apart & fp).
  pose proof (GzipReadBufferLoopFrameA.bounds resv D 15 L Rx mf sx dx lb libx fk ret (wz top) thread fcx lo B p h ltac:(lia)
    parent updated) as (above & cap & floor & enough & _). rewrite topw in enough.
  pose proof trace as (_ & _ & _ & _ & [sklow poslow] & position & stationary & _).
  assert (up:gz_pos h+(n-1)<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP) by (unfold GzBoundS.GZ_STEP;lia).
  pose proof (proj1 hvalid) as rh.
  set (sp:=wz top) in *.
  pose proof (GzipGetsRefillStartA.header_at (GzSkipWalkA.r_s0 rs) (GzSkipWalkA.r_s1 rs) a0 a1 a2 a3 a4 (GzSkipWalkA.r_s11 rs)
    Rx mf top lo p n junk ret (wz (ac_sp F)) sp (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz 2) (wz p) (wz (FB+208))
    (wz n) s9 s10 (wz SHB) link (wz (ac_gp F)) thread t0 t1 t2 (GzSkipWalkA.r_s5 rs) (GzSkipWalkA.r_s7 rs)
    (GzSkipWalkA.r_s8 rs) (GzSkipWalkA.r_s9 rs) (GzSkipWalkA.r_s10 rs) a5 a6 a7 t3 t4 t5 t6 fr fcx
    block fp geometry area ltac:(lia) validx stack cells width) as header.
  apply Op.implMDA_prefix43. eapply evtF_cut.
  - rewrite machine. destruct live as [live|live];subst rs;exact header.
  - intros head (mid & -> & newcells & writes & good & short & mono).
    set (registers:=GzipGetsRefillEntryA.outer F FB p n junk s9 s10).
    pose proof (GzipGetsSeekFrameA.header resv D 0 15 R m s d lb lib fk L ret sp thread f0 lo B p n g Rx mf sx dx libx h fcx mid old registers
      ltac:(lia) ltac:(lia) before tracked parent pin updated block fp ltac:(now rewrite topw) ltac:(now rewrite topw) data eq_refl
      ltac:(now rewrite topw) mono good ltac:(now rewrite topw) ltac:(now rewrite topw)) as (tracked' & parent' & pin' & represented & saves & full).
    destruct (GzipReadCallFrameA.status_fields _ _ _ _ (proj1 (proj1 represented))) as (_ & _ & _ & _ & _ & have).
    apply evtF_done. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
    + pose proof (GzipGetsLayoutSeekLoopA.run resv D child 0 L lb fk lo B p n R m s d lib g f0 Rx mid sx dx libx h fcx junk old
        ret sp (wz (ac_gp F)) thread (wz (ac_sp F)) sp (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz 2) (wz p) (wz (FB+208)) (wz n) s9 s10 (wz SHB)
        link (wz (p+112)) (wz (p+88)) (wz (p+144)) (wz (shadow_of p+2))
        t0 t1 t2 (wz 3) (wz SHB) (wz io) a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fetch (GzipFetchIndexedA.driver F FB ok fb) fits aligned ltac:(lia)
        pointer width before tracked' parent' pin' represented saves full have rh cleared stationary files poslow up) as resumed.
      cbv zeta in resumed;rewrite topw in resumed;exact resumed.
    + intros r sy Ry last completed. exists la,lib;split;[exact opened|];split;[exact hand|].
      exact (GzipGetsLayoutEmptyFetchA.finish D F FB R d m la lib g p n s9 s10 r sy Ry last completed).
Qed.
