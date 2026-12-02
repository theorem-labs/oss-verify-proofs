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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA SASpFrame ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzDpostSeqA GzDpostMonoA GzCallInstSA ZliftSKitA GzWriteSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA LibRepA DriverRuntimeKitA GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof SA_A43_walk GzipGetsSkipInvokeA GzipGetsSkipBufferA
  GzipGetsFetchFiledA GzipGetsSeekFrameA GzipGetsSkipTraceA GzipGetsBufferedInputsA GzipGetcCallerA GzipGetcIdleA GzipReadBufferLoopFrameA.
Local Open Scope Z_scope. Import ListNotations.
Module Op := SA_A43_proof.
Module I := GzipGetsSkipInvokeA.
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

Theorem run {rc:runConstT} resv D F FB R d0 d s m c sv g p h dx sx Rx ms :
  GzipGetsSkipTraceA.result d g dx h -> I.returned resv D F FB R d s m c p g 1 ((0,h),dx) sx Rx ms -> 4368<=D<=ARM_STACK_A-SA_DS_FRAME ->
  Op.ctx43 resv F FB sv -> Op.st43c lr hp AI F FB R d s m c sv -> Op.room43 d0 0 d ->
  (exists mx,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverRuntimeKitA.kit mx /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) mx m) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA Rx (lift resv (gzgets_siteP_prefix.RESTm 1 GzReadM.GZ_RD_FUEL (0,h)) dx) sx
    (GzipGetsFetchFiledA.witness F FB R d m p 1 g D s c) ms.
Proof.
  intros trace (la & lib & er & start & old & libx & junk & s9 & s10 & opened & edits & wm & hand & updated & outer & kept &
    maps & schedule & config & alloc & hvalid & lower & upper & files & saved & original_data & data & next & (_ & rs & link & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & live & machine) &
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
    thread f0 fcx lo B p g h 1 ltac:(lia) ltac:(lia) before prepared hand at_start updated
    ltac:(now rewrite topw) wm outer kept trace) as tracked.
  pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 trace))))))) as spent.
  assert (budgetx:d_alloc_n dx+0<2^31).
  { destruct arm as ((_ & cap & _) & _). pose proof (ArmKitPA.mf_alloc_nA _ _ _ effect);unfold ARM_TICKS_MAX in cap;lia. }
  destruct (next 0 budgetx) as [parent pin].
  destruct saved as (_ & (cells & stack & validx & geometry & frame) & _).
  destruct (GzipGetsBufferedInputsA.terminator_at resv D 0 L Rx mf sx dx lb libx fk ret (wz top) thread fcx lo B old 0
    parent (proj1 frame) ltac:(lia) data) as (b & byte & area & shadow & shadow_area).
  rewrite Z.add_0_r in byte,area,shadow,shadow_area.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD Rx _ ZHooksD.G0 _ (Some [0],h) dx sx).
  - reflexivity.
  - rewrite machine. destruct live as [live|live];subst rs;eapply evtF_mono.
    all: try lazymatch goal with |- evtF _ _ _ _ =>
      eapply GzipGetsSkipBufferA.finish_one_at;first [exact geometry|exact frame|exact cells|exact byte|exact shadow|exact shadow_area|exact validx|exact stack] end.
    all: intros last (final & eqn & wrote & edits' & mono' & good & free').
    all: pose proof (GzipGetsSeekFrameA.terminated resv D 0 R m s d lb lib fk L ret (wz top) thread f0 lo B p g Rx mf sx dx libx h fcx final old
      ltac:(lia) before tracked parent updated data wrote ltac:(now rewrite topw) mono' good ltac:(now rewrite topw)) as (all & keep & hnd & line & buf).
    all: exists la,lib;split;[exact opened|];split;[exact hand|].
    all: exists final,libx,fcx,s9,s10,(wz SHB),((Z_to_bv 8 0)::skipn 1 old).
    all: refine (conj all (conj keep (conj hnd (conj line (conj buf _))))).
    all: unfold Op.ret43,arm_regsSA;replace (ret_pc ret) with ret in eqn by (apply bv_eq;reflexivity).
    all: exists ret,t0,t1,t2,(wz SHB),(wz io),a3,a4,a5,a6,a7,t3,t4,t5,t6,fr;exact eqn.
Qed.
