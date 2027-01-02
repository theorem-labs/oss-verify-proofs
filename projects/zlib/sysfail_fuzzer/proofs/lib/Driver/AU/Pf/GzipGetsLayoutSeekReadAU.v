(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchIndexedAU GzipFetchLayoutAU.
 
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU SAUSpFrame ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzDpostSeqAU GzDpostMonoAU GzCallInstSAU ZliftSKitA GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA DriverRuntimeKitA GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrGetsContextAU DriverAstrRepAU GzipGetsPublicEntryAU BufferContractAU GzRdOpsNrLeafPfAU GzipGetsLayoutSkipInvokeAU GzipGetsSeekHeadAU GzipGetsRefillEntryAU
  GzipGetsFetchFiledAU GzipGetsSeekFrameAU GzipGetsSkipTraceAU GzipGetsLayoutSeekLoopAU GzipGetsLayoutEmptyFetchAU GzipGetsNativeFetchAU GzipReadFieldsAU CharNativeRepresentationAU GzipGetcCallerAU GzipGetcIdleAU GzipReadBufferLoopFrameAU.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module Base := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Local Open Scope Z_scope. Import ListNotations.
Module Op := SA_A43_proof.
Module I := GzipGetsLayoutSkipInvokeAU.
Module C := GzCallInstSAU.
Local Notation io := AddrAUS.d_sc_io.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Local Notation wz := (Z_to_bv 64).
Local Notation ret := (wz DriverAstrGetsContextAU.SA43_RET_GETS).
Local Notation thread := (wz RATP_A).
Local Notation window d lib p g n := (fun a=>GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g a \/ GzReadP.in_buf AddrAUS.d_sc_io n a).
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation post := GzipGetcIdleAU.native_post.

Theorem run {rc:runConstT} resv D child F FB R d0 d s m c sv g p n h dx sx Rx ms :
  GzipFetchIndexedAU.specification resv child -> 0<child<=D-144 -> child mod 8=0 ->
  0<p<2^64 -> 1<n<=32768 -> gz_pos g+gz_skip g<=GzBoundS.GZ_BND ->
  GzipGetsSkipTraceAU.result d g dx h -> I.returned resv D F FB R d s m c p g n ((0,h),dx) sx Rx ms -> 4528<=D<=ARM_STACK_A-SAU_DS_FRAME ->
  DriverAstrGetsContextAU.ctx resv F FB sv -> GzipGetsPublicEntryAU.state_for DriverAstrRepAU.rep F FB R d s m c sv -> Op.room43 d0 0 d ->
  (exists mx,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit mx /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) mx m) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA Rx (lift resv (gzgets_siteP_prefix.RESTm n GzReadM.GZ_RD_FUEL (0,h)) dx) sx
    (GzipGetsFetchFiledAU.witness F FB R d m p n g D s c) ms.
Proof.
  intros fetch fits aligned pointer width posbound trace (la & lib & er & start & libx & junk & s9 & old & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 &
    t3 & t4 & t5 & t6 & fr & es & machine & opened & edits & wm & hand & outer & kept & maps & fresh & oldblocks &
    relation & schedule & config & count & outcome & files & updated & cells & before_data & data & (f0 & prepared & at_start & geometry & area) &
    events & next) depth (ok & ds & fb & slen & reserved) (foot & _) (arm & prior & effect & inv) runtime.
  assert (er=wz (zt_errno (d_t d))) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in opened;
    repeat lazymatch type of opened with | ?A /\ _ => first [exact (proj1 opened)|apply proj2 in opened] end). subst er.
  set (top:=ac_s1 F) in *. set (lb:=ac_lb F++la) in *. set (fk:=ac_fk (arm_ctxA F FB)) in *.
  set (lo:=ac_lo F) in *. set (L:=ac_L F) in *. set (B:=ac_ab F) in *. set (mf:=ms_mem ms) in *. set (fcx:=ms_fcsr ms) in *.
  pose proof prepared as [(_ & _ & _ & _ & _ & sys & _ & _ & floor & valid & _) (_ & _ & _ & form & _ & _ & _ & _ & budget & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & free & _).
  pose proof (proj1 (GzipGetcCallerAU.ready resv F FB R d s m c la lib ret f0 D 15 ok ds foot opened inv ltac:(lia)
    budget form eq_refl reserved runtime)) as before. fold L lo B top lb fk in before.
  assert (topw:bv_unsigned (wz top)=top).
  { pose proof geometry as (_ & _ & high & low & _).  change (top<=2^47) in high;change (LayoutA.HIGHMEM_LO<=top-144) in low;apply unsigned_lit;unfold LayoutA.HIGHMEM_LO in low;lia. }
  pose proof (GzipGetsSkipTraceAU.tracked resv D 15 15 L R Rx m start mf s sx d dx lb lib libx fk ret (wz top)
    thread f0 fcx lo B p g h n ltac:(lia) ltac:(lia) before prepared hand at_start updated
    ltac:(now rewrite topw) wm outer kept trace) as tracked.
  pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 trace))))))) as spent.
  assert (budgetx:d_alloc_n dx+15<2^31).
  { destruct arm as ((_ & cap & _) & _). pose proof (ArmKitPA.mf_alloc_nA _ _ _ effect);unfold ARM_TICKS_MAX in cap;lia. }
  destruct (next 15 budgetx) as [parent pin].
  pose proof outer as [(grow & validx & wholex & _) _]. rewrite topw in wholex.
    destruct area as [img frame]. pose proof geometry as (enough & _). change (ATOP+4096<=lo) in floor.
    assert (end_area:GzRdOpsNrLeafPfAU.nrl_fpA Rx 144 top).
    { split;eapply Zone.rng_fpk;[exact grow|exact img|apply Zone.zapart_img;unfold Base.AIMG_HI;lia|
        exact grow|exact frame|apply Zone.zapart_atop;lia]. }
    pose proof (proj1 (stk_split psegsAUS mf lo (top-144) top wholex ltac:(lia))) as freex.
  pose proof (GzipReadBufferLoopFrameAU.bounds resv D 15 L Rx mf sx dx lb libx fk ret (wz top) thread fcx lo B p h ltac:(lia)
    parent updated) as (above & cap & floorx & roomx & _). rewrite topw in roomx.
  destruct (GzipReadFieldsAU.status_fields _ _ _ _ (proj1 (proj1 updated))) as (_ & block & _).
  pose proof (CharNativeRepresentationAU.footprint L Rx (ModelA.psa_m sx) mf dx lb libx fk p h updated (proj1 (proj1 parent))) as fp.
  pose proof trace as (_ & _ & _ & _ & [sklow poslow] & position & stationary & _).
  assert (cleared:gz_skip h=0) by (destruct outcome as [bad|[_ done]];[lia|exact done]).
  assert (up:gz_pos h+(n-1)<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP) by (unfold GzBoundS.GZ_STEP;lia).
  pose proof (proj1 (proj1 (proj1 relation))) as rh.
  set (sp:=wz top) in *.
  apply BufferContractAU.implMDA_prefix37. rewrite machine. eapply evtF_cut.
  - exact (GzipGetsSeekHeadAU.read_after_seek Rx mf p top (wz (AddrAUS.f_gzgets+304)) (wz (ac_gp F)) thread t0 t1 t2 n a1 a2 a3 a4 a5 a6 a7
      (wz (shadow_of FB)) (wz FB) (wz p) (wz (FB+208)) s9 (wz SHB) (wz (V_A F)) t3 t4 t5 t6 fr fcx lo junk
      (wz (V_A F)) (wz SHB) s9 (wz (FB+208)) (wz p) (wz n) (wz 2) (wz FB) (wz (shadow_of FB)) (wz FB) sp (wz (ac_sp F))
      ret width block fp geometry end_area ltac:(lia) validx freex cells).
  - intros head (mid & small & -> & newcells & writes & mono & valid1 & short).
    set (registers:=GzipGetsRefillEntryAU.outer F FB p n small s9).
    pose proof (GzipGetsSeekFrameAU.header resv D 15 15 R m s d lb lib fk L ret sp thread f0 lo B p n g Rx mf sx dx libx h fcx mid old registers
      ltac:(lia) ltac:(lia) before tracked parent pin updated block fp ltac:(now rewrite topw) ltac:(now rewrite topw) data eq_refl
      ltac:(now rewrite topw) mono valid1 ltac:(now rewrite topw) ltac:(now rewrite topw)) as (tracked' & parent' & pin' & represented & saves & full).
    destruct (GzipReadFieldsAU.status_fields _ _ _ _ (proj1 (proj1 represented))) as (_ & _ & _ & _ & _ & have).
    apply evtF_done. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    + pose proof (GzipGetsLayoutSeekLoopAU.run resv D child 15 L lb fk lo B p n R m s d lib g f0 Rx mid sx dx libx h fcx small old
        ret sp (wz (ac_gp F)) thread (wz (ac_sp F)) sp (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2) (wz n) (wz p) (wz (FB+208)) s9 (wz SHB) (wz (V_A F))
        (wz (AddrAUS.f_gzgets+304)) (wz SHB) (wz p) (wz (FB+208)) (wz SHB)
        t0 t1 t2 (wz io) (wz n) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fetch (GzipFetchIndexedAU.driver F FB ok fb) fits aligned ltac:(lia)
        pointer width before tracked' parent' pin' represented saves full have rh cleared stationary files poslow up) as resumed.
      cbv zeta in resumed;rewrite topw in resumed;exact resumed.
    + intros r sy Ry last completed. exists la,lib;split;[exact opened|];split;[exact hand|].
      exact (GzipGetsLayoutEmptyFetchAU.finish D F FB R d m la lib g p n s9 r sy Ry last completed).
Qed.
