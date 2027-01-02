(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst AddrEval Tac Walk Arr Frame Mem ZBridge SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMapA GzOpenM GzStateS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzOpenWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallInstSAU GzCallAU GzOpenSAU
  GzRepsCAU GzStateAU GzMallocCalleeSAU GzRclientInstSAU ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA CalleeF6a ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenGrantedAU GzipOpenAfterAU GzipOpenFreeAU GzipModeStartAU GzipOpenStateAU
  GzipOpenReturnAU GzipOpenRejectedAU GzipOpenSecondAU GzipOpenStoreAU GzipOpenModeAU GzipModeStepAU GzipOpenDeniedAU GzipInitHeadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenReplayAU GzipOpenCopyAU GzipOpenCopiedAU GzipOpenFileAU
  GzipOpenTailAU GzipDescriptorFdAU GzipOpenSyscallAU GzipOpenPlainAU GzipOpenPathRouteAU GzipOpenFinishAU GzipOpenLayoutAU GzipOpenLengthAU GzipOpenHandleAU GzipOpenSelectAU GzipOpenPrepareAU GzipOpenResetAU GzipOpenFdStoreAU GzipOpenStringAU GzipModeTableAU.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := AMalloc_iface.
Module Grant := GzipOpenGrantedAU.
Module Second := GzipOpenSecondAU.
Module OpenMode := GzipOpenModeAU.
Module U := GzOpenWalkU.
Module Start := GzipModeStartAU.
Module Step := GzipModeStepAU.
#[local] Abbreviation wz := (Z_to_bv 64).
Module Copy := GzipOpenCopyAU.
Module File := GzipOpenFileAU.
Module Store := GzipOpenFdStoreAU.
Module Fd := GzipDescriptorFdAU.
Module Select := GzipOpenSelectAU.
Module Prepare := GzipOpenPrepareAU.
Module Reset := GzipOpenResetAU.
Section Flags.
Context {rc : runConstT} (resv : list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation pre := (@GzOpenSAU.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv)).
#[local] Abbreviation post := (@GzOpenSAU.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).

#[local] Abbreviation pin := (GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).
#[local] Abbreviation result := (@GzOpenSAU.gz_open_post_atA rc (H.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
  C.gzc_rt_cellsA C.gzc_glob_shzA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).

#[local] Abbreviation DS := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Context (D T : Z) (L : ABase.alayout) (R : footprint) (m : word -> option byte) (st : ModelA.PStateA) (d : DS)
  (lb lbl : list (AsanCtrl.aptr*Z*Z)) (fk : list ABase.ablock) (lo B : Z)
  (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
  (ks kp : AsanCtrl.aptr*Z*Z) (self b : N) (p dest : Z) (path : list Z) (fd : Z) (gm : GzStateS.gzmode) (pathw : word)
  (j0 j28 j48 j68 j104 j124 j136 l0 : list byte) (Fx : bvmap 5 word) (fcx : bv 32).
#[local] Abbreviation q := (bv_unsigned sp-176).
#[local] Abbreviation n := (Z.of_nat (length path)+1).
#[local] Abbreviation changed dx sy en := (DState.sd_t dx (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (DState.d_t dx) sy) en)).
#[local] Abbreviation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Definition pending (dx : DS) sx Rx mx :=
  post D sp tp L R lb lbl fk (fun _=>False) lo m sx dx mx (kp::ks::lbl) fcx B Rx /\
  DState.d_blocks dx=(b,(fst (fst kp),n))::(self,(fst (fst ks),248))::DState.d_blocks d /\
  DState.d_sched32 dx=DState.d_sched32 d /\ DState.d_cfg dx=DState.d_cfg d /\ DState.d_alloc_n d<=DState.d_alloc_n dx<2^31 /\
  rw_cells psegsAUS mx p (GzipOpenStoreAU.fields gm dest j0 j28 j48 j68 j104 j124 j136) /\
  rw_cells psegsAUS mx dest [CB (length path+1) (GzStateP.zbytes (path++[0]))] /\
  rw_cells psegsAUS mx q (Start.loopframe p l0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Hypotheses (deep : 240<=D) (ticks : 2<=T) (entry : pre D T L R m st d lb lbl fk ra sp tp fc lo B) (locale : pin m tp)
  (addr1 : LibBlkMapA.ab3_addr ks=p) (size1 : LibBlkMapA.ab3_size ks=248)
  (addr2 : LibBlkMapA.ab3_addr kp=dest) (size2 : LibBlkMapA.ab3_size kp=n) (fdok : 0<=fd<2^31).
Lemma equivalent A (op alt : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) dx sx Rx Q ms :
  op (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 dx)=alt (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 dx) ->
  U.lf_ok alt -> ImplA.implMDA Rx (lift alt dx) sx Q ms -> ImplA.implMDA Rx (lift op dx) sx Q ms.
Proof.
  intros same logs original. destruct (logs (DState.d_alloc_n dx) (DState.d_sched32 dx) (DState.d_cfg dx)
    (DslZlibS.zt_sys (DState.d_t dx)) (DslZlibS.zt_errno (DState.d_t dx))) as (v & gs & run & _).
  apply (proj2 (ZliftSKitA.zliftS_unfoldA _ _ Rx _ ZHooksD.G0 op dx v gs sx Q ms ltac:(rewrite same;exact run))).
  apply (proj1 (ZliftSKitA.zliftS_unfoldA _ _ Rx _ ZHooksD.G0 alt dx v gs sx Q ms run));exact original.
Qed.

Lemma call dx sx Rx mx site cmd arg (K : Z->ZHooksS.gzhooks ZHooksS.zgS->ZIface.SM ZHooksS.zgS (option GzStateS.gzst)) Q
    save0 save1 save9 save10 save11 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :
  pending dx sx Rx mx -> 0<=site<2^47 -> site mod 2=0 -> -2^31<=cmd<2^31 ->
  (forall sy e, SysState.sys_fcntl sy e fd cmd (TrampSysStmt.int_of a2)=SysState.sys_fcntl sy e fd cmd arg) ->
  (forall r, U.lf_ok (K r)) ->
  (forall r dy my u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6,
    pending dy sx Rx my ->
    ImplA.implMDA Rx (lift (K r) dy) sx Q
      (MS (Fd.regs (wz site) q gp tp p fd pathw n save0 save1 save9 save10 save11
        u0 u1 u2 (wz r) y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6) Fx (wz site) fcx None my (seg_rom psegsAUS))) ->
  ImplA.implMDA Rx (lift (fun hk=>ZIface.sbind (ZHooksS.gh_fcntl hk fd cmd arg) (fun r=>K r hk)) dx) sx Q
    (MS (Fd.regs (wz site) q gp tp p fd pathw n save0 save1 save9 save10 save11 t0 t1 t2 (wz fd) (wz cmd) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)
      Fx (wz AddrAUS.f_tramp_sys_fcntl) fcx None mx (seg_rom psegsAUS)).
Proof.
  intros (cp & ids & sched & cfg & tick & fields & pathx & frame) bound alg command physical logs next.
  pose proof entry as [_ (_ & _ & even & _)].
  destruct (GzipOpenAfterAU.next resv D T D 0 L R Rx m st d lb lbl fk ra sp tp fc lo B sx dx mx (kp::ks::lbl) fcx ra
    entry locale cp ltac:(lia) even sched cfg ltac:(lia) ltac:(lia)) as [current _].
  set (sy:=DslZlibS.zt_sys (DState.d_t dx)). set (er:=DslZlibS.zt_errno (DState.d_t dx)).
  destruct (SysState.sys_fcntl sy er fd cmd arg) as [[r en] sy'] eqn:run.
  destruct (logs r (DState.d_alloc_n dx) (DState.d_sched32 dx) (DState.d_cfg dx) sy' en) as (v & gs & _ & rest).
  eapply (ZliftSKitA.zliftS_seqA (ModelA.amallocD resv) ModelA.afreeD Rx _ _ ZHooksD.G0
    (fun hk=>ZHooksS.gh_fcntl hk fd cmd arg) K dx r (DState.d_alloc_n dx) sy' en [] v (ZHooksS.gs_tick gs)
    (ZHooksS.gs_sys gs) (ZHooksS.gs_errno gs) (ZHooksS.gs_log gs) sx _ Q).
  - cbn [ZHooksS.hooksS ZHooksS.gh_fcntl]. unfold ZHooksS.sys_step,ZHooksS.gs0.
    cbn [ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_log]. now rewrite run.
  - exact rest.
  - unfold Fd.regs. eapply (GzipOpenPlainAU.fcntl resv D 0 L Rx sx dx lb (kp::ks::lbl) fk ra sp tp fcx lo B mx site);
      first [exact current|eassumption|lia|apply physical].
  - intros dy sty Ry ms finished. unfold GzipOpenSyscallAU.returned in finished;fold sy er in finished;rewrite run in finished.
    destruct finished as (ident & -> & -> & w0 & w1 & w2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & w3 & w4 & w5 & w6 & my & -> & stack_kept & child).
    injection ident as dy_eq;subst dy.
    assert (pc : ret_pc (wz site)=wz site).
    { apply ret_pc_even;lia. }
    rewrite pc. eapply next.
    refine (conj _ (conj ids (conj sched (conj cfg (conj tick (conj _ (conj _ (stack_kept _ frame)))))))).
    + exact (Second.consecutive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cp child).
    + eapply (GzipOpenStringAU.cells resv) with (bk:=GzCallAU.to_ablockS ks);[exact current|exact child| | | |exact fields].
      * apply in_or_app;left;apply in_map;apply in_or_app;right;now right;left.
      * change (LibBlkMapA.ab3_addr ks<=p);lia.
      * change (p+248<=LibBlkMapA.ab3_addr ks+LibBlkMapA.ab3_size ks);lia.
    + eapply (GzipOpenStringAU.cells resv) with (bk:=GzCallAU.to_ablockS kp);[exact current|exact child| | | |exact pathx].
      * apply in_or_app;left;apply in_map;apply in_or_app;right;now left.
      * change (LibBlkMapA.ab3_addr kp<=dest);lia.
      * change (dest+Z.of_nat (length path+1+0)<=LibBlkMapA.ab3_addr kp+LibBlkMapA.ab3_size kp);lia.
Qed.

#[local] Abbreviation out := (result D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R lb lbl fk lo B m d).
#[local] Abbreviation pc ofs := (wz (AddrAUS.f_gz_open+ofs)).
Definition tail_model (hk : ZHooksS.gzhooks ZHooksS.zgS):=GzOpenM.gz_open_tail hk self b path gm fd.
Definition close_model hk :=
  if GzStateS.gm_cloexec gm then
    ZIface.sbind (ZHooksS.gh_fcntl hk fd 1 0) (fun r=>
    ZIface.sbind (ZHooksS.gh_fcntl hk fd 2 (Z.lor r 1)) (fun _=>tail_model hk)) else tail_model hk.
Definition flags_model hk :=
  if GzStateS.gm_nonblock gm then
    ZIface.sbind (ZHooksS.gh_fcntl hk fd 3 0) (fun r=>
    ZIface.sbind (ZHooksS.gh_fcntl hk fd 4 (Z.lor r 2048)) (fun _=>close_model hk)) else close_model hk.
Definition saves (v0 v10 v11 : word) := v0=wz (shadow_of (p+24)) /\ v11=wz 7247.
Hypotheses (legal : GzStateS.gm_mode gm=GzStateS.GZ_WRITE \/ GzStateS.gm_mode gm=GzStateS.GZ_READ \/ GzStateS.gm_mode gm=GzStateS.GZ_APPEND)
  (scan : U.scan_ok gm) (size : Z.of_nat (length path)<=GzPathS.GZ_PATH_MAX) (chars : Forall (fun x=>0<x<256) path)
  (float : forall k,bv_unsigned k<>10 -> LinuxProcessSemantics.Riscv.Sem.reg_get Fx k=LinuxProcessSemantics.Riscv.Sem.reg_get F k).

Lemma install dx sx Rx mx (closed : bool) link v0 v1 v9 v10 v11 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :
  pending dx sx Rx mx -> saves v0 v10 v11 ->
  ImplA.implMDA Rx (lift tail_model dx) sx out
    (MS (Fd.regs link q gp tp p fd pathw n v0 v1 v9 v10 v11 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)
      Fx (pc (if closed then 0x4e0 else 0x454)) fcx None mx (seg_rom psegsAUS)).
Proof.
  intros (cp & ids & sched & cfg & tick & fields & pathx & frame) [sh tbl].
  pose proof cp as [(growth & inv & stkx & _ & heap & _) (flag & _)].
  destruct (GzipOpenFinishAU.objects _ _ _ _ _ kp ks _ _ p dest n heap addr1 size1 addr2 size2 ltac:(lia))
    as (perm & live2 & live1 & pos & upper & apart & ne_id & block & blockfp & shade).
  pose proof (@ATOP_hi rc). pose proof entry as [(_ & _ & _ & _ & _ & _ & _ & _ & floor & _) _].
  unfold GzCallAU.GZA_PAGE in floor.
  destruct (GzipOpenReturnAU.ranges resv 176 D T L R Rx m st d lb lbl fk ra sp tp fc lo B ltac:(lia) entry growth) as (room & _).
  apply GzipInitHeadAU.gziA_implMDA_prefix. eapply Fd.install;[exact pos|lia|exact fdok|exact block|exact blockfp|exact inv|exact fields|].
  intros my installed writes wm invy.
  assert (cp' : post D sp tp L R lb lbl fk (fun _=>False) lo m sx dx my (kp::ks::lbl) fcx B Rx).
  { eapply (Copy.written resv) with (fresh:=ks);[exact entry|exact cp| |lia|exact writes|exact wm|exact invy| |exact flag|].
    - exists [GzCallAU.to_ablockS kp];eapply Permutation_trans;[exact perm|apply perm_swap].
    - eapply stk_transport_disjoint;[exact stkx|exact writes|exact wm|cbn [disjoint_from];lia].
    - intros x band;rewrite addr1,size1 in band;cbn [outside] in *;lia. }
  assert (framey : rw_cells psegsAUS my q (Start.loopframe p l0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
  { eapply rw_cells_transport;[exact frame|exact writes|exact wm|cbn [disjoint_from];lia]. }
  assert (pathy : rw_cells psegsAUS my dest [CB (length path+1) (GzStateP.zbytes (path++[0]))]).
  { eapply rw_cells_transport;[exact pathx|exact writes|exact wm|cbn [disjoint_from cells_size csize];lia]. }
  apply evtF_done. unfold tail_model. eapply (GzipOpenTailAU.tail resv D T L R m st d lb lbl fk lo B);first [eassumption|lia|idtac].
  unfold GzipOpenPathRouteAU.ready. exists ks,kp,p,dest,j0,j48,j68,j104,j124,j136,l0,my,Fx,fcx,
    link,t0,t1,t2,a4,a5,a6,a7,t3,t4,t5,t6,v0,v1,v9,v10,v11.
  repeat (split;[first [reflexivity|assumption]|]);exact float.
Qed.

Local Ltac get_arg := intros sy er;apply U.fcntl_get_arg;first [left;reflexivity|right;reflexivity].
Local Ltac set_arg := intros sy er;apply U.fcntl_set_arg;
  [first [left;reflexivity|right;reflexivity]|apply U.setarg_word;U.zlit].
Local Ltac lf := let answer:=fresh "answer" in intros answer; unfold close_model,tail_model;U.lf_auto.
Local Ltac advance := apply GzipInitHeadAU.gziA_implMDA_prefix;unfold Fd.regs;do 4 zstep;apply evtF_done.
Lemma cloexec dx sx Rx mx link v0 v1 v9 v10 v11 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :
  pending dx sx Rx mx -> saves v0 v10 v11 ->
  ImplA.implMDA Rx (lift close_model dx) sx out
    (MS (Fd.regs link q gp tp p fd pathw n v0 v1 v9 v10 v11 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)
      Fx (pc (if GzStateS.gm_cloexec gm then 0x4c4 else 0x454)) fcx None mx (seg_rom psegsAUS)).
Proof.
  intros run saved. unfold close_model. destruct (GzStateS.gm_cloexec gm).
  - apply GzipInitHeadAU.gziA_implMDA_prefix;unfold Fd.regs;do 3 zstep;apply evtF_done.
    eapply (call dx sx Rx mx (AddrAUS.f_gz_open+0x4d0) 1 0);
      [exact run|U.zlit|reflexivity|U.zlit|get_arg|lf|].
    intros r dy my u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 runy. advance.
    eapply (call dy sx Rx my (AddrAUS.f_gz_open+0x4e0) 2 (Z.lor r 1));
      [exact runy|U.zlit|reflexivity|U.zlit|set_arg|lf|].
    intros val dz mz w0 w1 w2 c1 c2 c3 c4 c5 c6 c7 w3 w4 w5 w6 runz.
    eapply (install dz sx Rx mz true);eassumption.
  - eapply (install dx sx Rx mx false);eassumption.
Qed.

Lemma flags dx sx Rx mx t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :
  pending dx sx Rx mx ->
  ImplA.implMDA Rx (lift (fun hk=>ZIface.sbind (GzOpenM.gz_fd_flags hk gm fd) (fun _=>tail_model hk)) dx) sx out
    (MS (GzipOpenCopiedAU.returned_regs q gp tp p (wz fd) pathw gm n t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)
      Fx (pc 0x43c) fcx None mx (seg_rom psegsAUS)).
Proof.
  intros run. eapply equivalent with (alt:=flags_model).
  - unfold flags_model,close_model,GzOpenM.gz_fd_flags,GzOpenM.F_GETFL,GzOpenM.F_SETFL,GzOpenM.F_GETFD,GzOpenM.F_SETFD,GzOpenM.FD_CLOEXEC,GzStateS.O_NONBLOCK.
    destruct (GzStateS.gm_nonblock gm),(GzStateS.gm_cloexec gm);U.run_steps;reflexivity.
  - unfold flags_model,close_model,tail_model;U.lf_auto.
  - unfold flags_model,GzipOpenCopiedAU.returned_regs. destruct (GzStateS.gm_nonblock gm) eqn:nb.
    + apply GzipInitHeadAU.gziA_implMDA_prefix;do 2 zstep;brF_f descriptor.
      assert (flag : U.gm_flags gm = if GzStateS.gm_cloexec gm then 526336 else 2048)
        by (unfold U.gm_flags;rewrite nb;destruct (GzStateS.gm_cloexec gm);reflexivity).
      rewrite flag. destruct (GzStateS.gm_cloexec gm) eqn:ce;do 2 zstep;try if_true.
      all: do 5 zstep;apply evtF_done.
      all: eapply (call dx sx Rx mx (AddrAUS.f_gz_open+0x4ac) 3 0);
        [exact run|U.zlit|reflexivity|U.zlit|get_arg|lf|].
      all: intros r dy my u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 runy;advance.
      all: eapply (call dy sx Rx my (AddrAUS.f_gz_open+0x4bc) 4 (Z.lor r 2048));
        [exact runy|U.zlit|reflexivity|U.zlit|set_arg|lf|].
      all: intros val dz mz w0 w1 w2 c1 c2 c3 c4 c5 c6 c7 w3 w4 w5 w6 runz;
        apply GzipInitHeadAU.gziA_implMDA_prefix;unfold Fd.regs;do 2 zstep;first [if_true|if_false];apply evtF_done.
      all: pose proof (cloexec dz sx Rx mz (pc 0x4bc)) as close;
        rewrite ce in close; eapply close;[exact runz|split;reflexivity].
    + apply GzipInitHeadAU.gziA_implMDA_prefix;do 2 zstep;brF_f descriptor.
      assert (flag : U.gm_flags gm = if GzStateS.gm_cloexec gm then 524288 else 0)
        by (unfold U.gm_flags;rewrite nb;destruct (GzStateS.gm_cloexec gm);reflexivity).
      rewrite flag. destruct (GzStateS.gm_cloexec gm) eqn:ce;do 2 zstep;try if_false.
      all: do 2 zstep;first [if_true|if_false];apply evtF_done.
      all: pose proof (cloexec dx sx Rx mx (pc 0x43c)) as close;rewrite ce in close;
        eapply close;[exact run|split;reflexivity].
Qed.
End Flags.
