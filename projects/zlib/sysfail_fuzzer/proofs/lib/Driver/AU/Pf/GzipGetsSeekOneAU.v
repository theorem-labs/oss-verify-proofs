(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrGetsContextAU DriverAstrRepAU GzipGetsPublicEntryAU BufferContractAU GzRdOpsNrLeafPfAU GzipGetsSkipInvokeAU GzipGetsSeekOneWalkAU
  GzipGetsFetchFiledAU GzipGetsSeekFrameAU GzipGetsSkipTraceAU GzipGetsBufferedInputsAU GzipGetcCallerAU GzipGetcIdleAU GzipReadBufferLoopFrameAU.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module Base := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Local Open Scope Z_scope. Import ListNotations.
Module Op := SA_A43_proof.
Module I := GzipGetsSkipInvokeAU.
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

Theorem run {rc:runConstT} resv D F FB R d0 d s m c sv g p h dx sx Rx ms :
  GzipGetsSkipTraceAU.result d g dx h -> I.returned resv D F FB R d s m c p g 1 ((0,h),dx) sx Rx ms -> 4368<=D<=ARM_STACK_A-SAU_DS_FRAME ->
  DriverAstrGetsContextAU.ctx resv F FB sv -> GzipGetsPublicEntryAU.state_for DriverAstrRepAU.rep F FB R d s m c sv -> Op.room43 d0 0 d ->
  (exists mx,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit mx /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) mx m) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA Rx (lift resv (gzgets_siteP_prefix.RESTm 1 GzReadM.GZ_RD_FUEL (0,h)) dx) sx
    (GzipGetsFetchFiledAU.witness F FB R d m p 1 g D s c) ms.
Proof.
  intros trace (la & lib & er & start & libx & junk & s9 & old & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 &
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
    thread f0 fcx lo B p g h 1 ltac:(lia) ltac:(lia) before prepared hand at_start updated
    ltac:(now rewrite topw) wm outer kept trace) as tracked.
  pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 trace))))))) as spent.
  assert (budgetx:d_alloc_n dx+0<2^31).
  { destruct arm as ((_ & cap & _) & _). pose proof (ArmKitPA.mf_alloc_nA _ _ _ effect);unfold ARM_TICKS_MAX in cap;lia. }
  destruct (next 0 budgetx) as [parent pin].
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD Rx _ ZHooksD.G0 _ (Some [0],h) dx sx).
  - reflexivity.
  - pose proof outer as [(grow & validx & wholex & _) _]. rewrite topw in wholex.
    destruct area as [img frame]. pose proof geometry as (enough & _). change (ATOP+4096<=lo) in floor.
    assert (end_area:GzRdOpsNrLeafPfAU.nrl_fpA Rx 144 top).
    { split;eapply Zone.rng_fpk;[exact grow|exact img|apply Zone.zapart_img;unfold Base.AIMG_HI;lia|
        exact grow|exact frame|apply Zone.zapart_atop;lia]. }
    pose proof (proj1 (stk_split psegsAUS mf lo (top-144) top wholex ltac:(lia))) as freex.
    pose proof parent as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & globals & _ & _ & (_ & _ & _ & shfp) & _) _].
    destruct (GzipGetsBufferedInputsAU.terminator mf Rx old 0 ltac:(lia) data globals (proj1 end_area) shfp) as (b & byte & byte_area & shadow & shadow_area).
    rewrite Z.add_0_r in byte,byte_area,shadow,shadow_area.
    rewrite machine. eapply evtF_mono.
    + exact (GzipGetsSeekOneWalkAU.run Rx mf p top lo (wz (ac_gp F)) thread junk b ret (wz (ac_sp F)) (wz top) (wz FB) (wz (shadow_of FB))
        (wz FB) (wz 2) (wz 1) (wz p) (wz (FB+208)) s9 (wz SHB) (wz (V_A F))
        t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 (wz (shadow_of FB)) (wz FB) (wz p) (wz (FB+208)) s9 (wz SHB) (wz (V_A F))
        t3 t4 t5 t6 fr fcx geometry end_area cells byte shadow shadow_area validx freex).
    + intros last (final & eqn & wrote & edits' & mono' & good & free').
      pose proof (GzipGetsSeekFrameAU.terminated resv D 15 R m s d lb lib fk L ret (wz top) thread f0 lo B p g Rx mf sx dx libx h fcx final old
        ltac:(lia) before tracked parent updated data wrote ltac:(now rewrite topw) mono' good ltac:(now rewrite topw)) as (all & keep & hnd & line & buf).
      exists la,lib;split;[exact opened|];split;[exact hand|]. exists final,libx,fcx,s9,(wz SHB),((Z_to_bv 8 0)::skipn 1 old).
      refine (conj all (conj keep (conj hnd (conj line (conj buf _))))).
      unfold BufferContractAU.ret37,arm_regsSAU. replace (ret_pc ret) with ret in eqn by (apply bv_eq;reflexivity).
      exists ret,t0,t1,t2,(wz 0),a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr. exact eqn.
Qed.
