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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM ZHooksS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_prefix.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA SASpFrame ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzDpostSeqA GzDpostMonoA GzCallInstSA ZliftSKitA GzWriteSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA LibRepA DriverRuntimeKitA GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof SA_A43_walk GzipGetsSkipInvokeA GzipGetsSkipErrorA
  GzipGetsFetchFiledA GzipGetcCallerA GzipGetcIdleA GzipReadBufferLoopFrameA.
Local Open Scope Z_scope. Import ListNotations.
Module Op := SA_A43_proof.
Module I := GzipGetsSkipInvokeA.
Module C := GzCallInstSA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA.
Local Notation wz := (Z_to_bv 64).
Local Notation ret := (wz SA_A43_walk.SA43_RET_GETS).
Local Notation thread := (wz RATP_A).
Local Notation window d lib p g n := (fun a=>GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g a \/ GzReadP.in_buf AddrAS.d_sc_io n a).
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation post := GzipGetcIdleA.native_post.

Theorem run {rc:runConstT} resv D F FB R d0 d s m c sv g p n h dx sx Rx ms :
  I.returned resv D F FB R d s m c p g n ((-1,h),dx) sx Rx ms -> 4368<=D<=ARM_STACK_A-SA_DS_FRAME ->
  Op.ctx43 resv F FB sv -> Op.st43c lr hp AI F FB R d s m c sv -> Op.room43 d0 0 d -> 0<=n<=32768 ->
  (exists mx,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverRuntimeKitA.kit mx /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) mx m) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA Rx (lift resv (gzgets_siteP_prefix.RESTm n GzReadM.GZ_RD_FUEL (-1,h)) dx) sx
    (GzipGetsFetchFiledA.witness F FB R d m p n g D s c) ms.
Proof.
  intros (la & lib & er & start & old & libx & junk & s9 & s10 & opened & edits & wm & hand & updated & outer & kept &
    maps & schedule & config & alloc & hvalid & lower & upper & files & saved & original_data & data & next & (_ & _ & failed) &
    f0 & prepared & at_start) depth (ok & ds & fb & slen & reserved) (foot & _) (arm & prior & effect & inv) width runtime.
  assert (er=wz (zt_errno (d_t d))) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo in opened;
    repeat lazymatch type of opened with | ?A /\ _ => first [exact (proj1 opened)|apply proj2 in opened] end). subst er.
  set (top:=ac_s1 F) in *. set (lb:=ac_lb F++la) in *. set (fk:=ac_fk (arm_ctxA F FB)) in *.
  set (lo:=ac_lo F) in *. set (L:=ac_L F) in *. set (B:=ac_ab F) in *. set (mf:=ms_mem ms) in *.
  pose proof prepared as [(_ & _ & _ & _ & _ & sys & _ & _ & _ & valid & _) (_ & _ & _ & form & _ & _ & _ & _ & budget & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & free & _).
  pose proof (proj1 (GzipGetcCallerA.ready resv F FB R d s m c la lib ret f0 D 0 ok ds foot opened inv ltac:(lia)
    budget form eq_refl reserved runtime)) as before. fold L lo B top lb fk in before.
  assert (topw:bv_unsigned (wz top)=top).
  { pose proof saved as (_ & (_ & _ & _ & (_ & _ & high & low & _) & _) & _).  change (top<=2^47) in high;change (LayoutA.HIGHMEM_LO<=top-176) in low;apply unsigned_lit;unfold LayoutA.HIGHMEM_LO in low;lia. }
  assert (first:post D (wz top) thread L R lb lib fk (window d lib p g n) lo m s d start lib f0 B R).
  { eapply GzipReadBufferLoopFrameA.caller;first [exact before|exact hand|eassumption|lia|idtac].
    eapply munch_weaken;[|exact edits]. intros a away;rewrite topw in away;cbn [outside] in *;intuition lia. }
  assert (total:post D (wz top) thread L R lb lib fk (window d lib p g n) lo m sx dx mf libx (ms_fcsr ms) B Rx).
  { eapply GzDpostMonoA.gz_call_post_monoA;[apply C.gzc_apres_monoA| |].
    - eapply GzDpostSeqA.gz_call_post_transA;[apply C.gzc_apres_transA|apply C.gzc_apres_monoA|apply C.gzc_apres_listA|exact first|exact outer].
    - intros a [previous|active];[exact previous|now left]. }
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD Rx _ ZHooksD.G0 _ (None,h) dx sx).
  - reflexivity.
  - destruct saved as (_ & (cells & stack & ok_mem & geometry & frame) & _). eapply evtF_mono.
    + exact (GzipGetsSkipErrorA.run Rx mf p n top lo (wz (ac_gp F)) thread junk ret (wz (ac_sp F)) (wz top) (wz FB) (wz (shadow_of FB))
        (wz (V_A F)) (wz 2) (wz p) (wz (FB+208)) (wz n) s9 s10 (wz SHB) ms geometry frame cells ok_mem stack failed).
    + intros final (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & eqn & _).
      exists la,lib;split;[exact opened|];split;[exact hand|]. exists mf,libx,(ms_fcsr ms),s9,s10,(wz SHB),old.
      refine (conj total (conj kept (conj updated (conj Logic.I (conj data _))))).
      unfold Op.ret43,arm_regsSA. replace (ret_pc ret) with ret in eqn by (apply bv_eq;reflexivity).
      exists ret,t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr. exact eqn.
Qed.
