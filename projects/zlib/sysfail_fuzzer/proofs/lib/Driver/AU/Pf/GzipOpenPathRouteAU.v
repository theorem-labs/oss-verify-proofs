(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst AddrEval Tac Walk Arr Frame Mem ZBridge.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenReplayAU GzipOpenCopyAU GzipOpenCopiedAU GzipOpenFileAU
  GzipOpenFdStoreAU GzipOpenFileFailureAU GzipOpenSyscallAU GzipOpenStringAU GzipModeTableAU.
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
Module Table := GzipModeTableAU.
Section Route.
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

Lemma legal mode gm : GzStateS.gz_mode_of mode=Some gm ->
  (GzStateS.gm_mode gm=GzStateS.GZ_WRITE \/ GzStateS.gm_mode gm=GzStateS.GZ_READ \/ GzStateS.gm_mode gm=GzStateS.GZ_APPEND)
  /\ U.scan_ok gm.
Proof.
  rewrite U.gz_mode_of_fin. destruct (GzStateS.gz_scan mode GzStateS.gm_init) as [g|] eqn:scan; [|discriminate].
  intros fin. apply (U.fin_facts g gm);[eapply U.scan_ok_scan;[apply U.scan_ok_init|exact scan]|exact fin].
Qed.

Definition ready D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L R m (d : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) lb lbl fk lo B
    pathw gm self path b fd d3 st3 R3 ms :=
  let n:=Z.of_nat (length path)+1 in let q:=bv_unsigned sp-176 in
  exists ks kp p dest j0 j48 j68 j104 j124 j136 l0 mx F3 fc3 link u0 u1 u2 a4 a5 a6 a7 u3 u4 u5 u6 save0 save1 save9 save10 save11,
    ms=MS (Store.installed link q gp tp p fd pathw n save0 save1 save9 save10 save11 u0 u1 u2 a4 a5 a6 a7 u3 u4 u5 u6)
      F3 (wz (AddrAUS.f_gz_open+0x548)) fc3 None mx (seg_rom psegsAUS) /\
    save0=wz (shadow_of (p+24)) /\ save11=wz 7247 /\
    post D sp tp L R lb lbl fk (fun _=>False) lo m st3 d3 mx (kp::ks::lbl) fc3 B R3 /\
    LibBlkMapA.ab3_addr ks=p /\ LibBlkMapA.ab3_size ks=248 /\ LibBlkMapA.ab3_addr kp=dest /\ LibBlkMapA.ab3_size kp=n /\
    DState.d_blocks d3=(b,(fst (fst kp),n))::(self,(fst (fst ks),248))::DState.d_blocks d /\
    DState.d_sched32 d3=DState.d_sched32 d /\ DState.d_cfg d3=DState.d_cfg d /\
    DState.d_alloc_n d<=DState.d_alloc_n d3<2^31 /\
    rw_cells psegsAUS mx p (Store.fields gm fd dest j0 j48 j68 j104 j124 j136) /\
    rw_cells psegsAUS mx dest [CB (length path+1) (GzStateP.zbytes (path++[0]))] /\
    rw_cells psegsAUS mx q (Start.loopframe p l0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) /\
    (forall k,bv_unsigned k<>10 -> LinuxProcessSemantics.Riscv.Sem.reg_get F3 k=LinuxProcessSemantics.Riscv.Sem.reg_get F k).

Definition after_open self b path gm fd' := ltac:(let t:=type of (U.lf_k3 self b path gm fd') in lazymatch t with U.lf_ok ?f=>exact f end).

Lemma pathname D T L R m st d lb lbl fk lo B mode self path gm b f d2 st2 R2 ms
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc pathw Q :
  32944<=D -> 2<=T -> pre D T L R m st d lb lbl fk ra sp tp fc lo B -> pin m tp ->
  GzStateS.gz_mode_of mode=Some gm ->
  GzipOpenCopiedAU.copied D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L R m d lb lbl fk lo B
    (wz (-1)) pathw gm self path b d2 st2 R2 ms ->
  (forall v st' R' ms', result D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R lb lbl fk lo B m d v st' R' ms' ->
    Q v st' R' ms') ->
  (forall fd st3 d3 R3 ms', 0<=fd<2^31 ->
    ready D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L R m d lb lbl fk lo B pathw gm self path b fd d3 st3 R3 ms' ->
    ImplA.implMDA R3 (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
      (fun hk=>GzOpenM.gz_open_tail hk self b path gm fd) d3) st3 Q ms') ->
  ImplA.implMDA R2 (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
    (GzipOpenReplayAU.after_path self path (-1) gm (Some (b,f))) d2) st2 Q ms.
Proof.
  intros depth ticks entry locale model (ks & kp & p & dest & d1 & j0 & j28 & j48 & j68 & j104 & j124 & j136 & l0 & m2 & F2 & fc2 &
    u0 & u1 & u2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & u3 & u4 & u5 & u6 &
    -> & cp & state1 & state2 & addr1 & size1 & addr2 & size2 & bk1 & lk1 & bk2 & lk2 & fields & path2 & frame & keep) final success.
  pose proof entry as [(_ & _ & _ & _ & sb & sy_pre & _ & _ & floor & _) (_ & _ & even & _ & upper & _ & _ & positive & max_tick & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sy_pre) as (_ & _ & room).
  set (q:=bv_unsigned sp-176) in *. set (n:=Z.of_nat (length path)+1) in *.
  set (bs:=GzCallAU.gz_blocksA lb (kp::ks::lbl) fk) in *.
  assert (perm : Permutation bs (GzCallAU.to_ablockS kp::GzCallAU.to_ablockS ks::GzCallAU.gz_blocksA lb lbl fk)).
  { eapply Permutation_trans;[apply Copy.order|apply perm_skip,Copy.order]. }
  assert (live1 : In (GzCallAU.to_ablockS ks) bs) by (apply (Permutation_in _ (Permutation_sym perm));now right;left).
  assert (live2 : In (GzCallAU.to_ablockS kp) bs) by (apply (Permutation_in _ (Permutation_sym perm));now left).
  assert (hb1 : In (ABase.HB (fst (fst ks)) p 248) bs) by (rewrite <-addr1,<-size1;exact live1).
  pose proof cp as [(_ & inv & _ & _ & heap & _) _].
  destruct (Second.state_block _ _ _ _ _ _ _ heap hb1) as [block fp].
  pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap hb1) as (low & _ & high).
  change (ABase.AIMG_HI<=p) in low. change (p+248<=ATOP) in high.
  pose proof (@ATOP_hi rc) as atop. unfold GzCallAU.GZA_PAGE in floor. unfold ABase.AIMG_HI in low.
  assert (tick1 : DState.d_alloc_n d1=DState.d_alloc_n d+1) by
    (rewrite state1;cbn [DState.d_alloc_n DState.sd_alloc_n];apply U.m32_small;lia).
  assert (tick2 : DState.d_alloc_n d2=DState.d_alloc_n d1+1) by
    (rewrite state2;cbn [DState.d_alloc_n DState.sd_alloc_n];apply U.m32_small;lia).
  assert (sched : DState.d_sched32 d2=DState.d_sched32 d) by (rewrite state2,state1;reflexivity).
  assert (cfg : DState.d_cfg d2=DState.d_cfg d) by (rewrite state2,state1;reflexivity).
  assert (blocks : DState.d_blocks d2=(b,(fst (fst kp),n))::(self,(fst (fst ks),248))::DState.d_blocks d) by (rewrite state2,state1;reflexivity).
  destruct (GzipOpenAfterAU.next resv D T D 0 L R R2 m st d lb lbl fk ra sp tp fc lo B st2 d2 m2 (kp::ks::lbl) fc2
    ra entry locale cp ltac:(lia) even sched cfg ltac:(lia) ltac:(lia)) as [current _].
  apply GzipInitHeadAU.gziA_implMDA_prefix. eapply File.flags; [lia|lia|exact block|exact fp|exact inv|exact (proj1 (legal _ _ model))|exact fields|].
  intros x. apply evtF_done. unfold GzipOpenReplayAU.after_path. change ((-1)=?(-1)) with true. cbv iota.
  set (sy:=DslZlibS.zt_sys (DState.d_t d2)). set (er:=DslZlibS.zt_errno (DState.d_t d2)).
  destruct (SysState.sys_open sy er (GzStateS.gz_oflag gm)) as [[fd en] sy'] eqn:sys_run.
  pose proof (U.sys_open_r _ _ _ _ _ _ sys_run) as fd_range.
  destruct (U.lf_k3 self b path gm fd (DState.d_alloc_n d2) (DState.d_sched32 d2) (DState.d_cfg d2) sy' en) as (v & g & _ & run).
  eapply (ZliftSKitA.zliftS_seqA (ModelA.amallocD resv) ModelA.afreeD R2 _ _ ZHooksD.G0
    (fun hk=>ZHooksS.gh_open hk path (GzStateS.gz_oflag gm) GzStateS.GZ_OPEN_PERM) (after_open self b path gm)
    d2 fd (DState.d_alloc_n d2) sy' en [] v (ZHooksS.gs_tick g) (ZHooksS.gs_sys g) (ZHooksS.gs_errno g) (ZHooksS.gs_log g) st2 _ Q).
  - cbn [ZHooksS.hooksS ZHooksS.gh_open]. unfold ZHooksS.sys_step,ZHooksS.gs0.
    cbn [ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_log]. now rewrite sys_run.
  - exact run.
  - unfold File.open_regs. eapply (GzipOpenSyscallAU.open_file resv D 0 L R2 st2 d2 lb (kp::ks::lbl) fk ra sp tp fc2 lo B m2 path gm).
    all: first [exact current|change (176+4192<=D);lia|lia|split;[apply Z.leb_le|apply Z.ltb_lt];reflexivity|reflexivity].
  - intros d3 st3 R3 ms3 finished. unfold GzipOpenSyscallAU.returned in finished. fold sy er in finished. rewrite sys_run in finished.
    destruct finished as (ident & -> & -> & w0 & w1 & w2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & w3 & w4 & w5 & w6 & mx & -> & stack_kept & child).
    injection ident as state3. subst d3. set (d3:=DState.sd_t d2 (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (DState.d_t d2) sy') en)) in *.
    pose proof (Second.consecutive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cp child) as joined.
    pose proof child as [(_ & invx & stackx & _ & heapx & _) _].
    destruct (Second.state_block _ _ _ _ _ _ _ heapx hb1) as [blockx fpx].
    assert (fieldsx : rw_cells psegsAUS mx p (GzipOpenStoreAU.fields gm dest j0 j28 j48 j68 j104 j124 j136)).
    { eapply (GzipOpenStringAU.cells resv) with (bk:=GzCallAU.to_ablockS ks);[exact current|exact child|exact live1| | |exact fields].
      - change (LibBlkMapA.ab3_addr ks<=p);lia.
      - change (p+248<=LibBlkMapA.ab3_addr ks+LibBlkMapA.ab3_size ks);lia. }
    assert (pathx : rw_cells psegsAUS mx dest [CB (length path+1) (GzStateP.zbytes (path++[0]))]).
    { eapply (GzipOpenStringAU.cells resv) with (bk:=GzCallAU.to_ablockS kp);[exact current|exact child|exact live2| | |exact path2].
      - change (LibBlkMapA.ab3_addr kp<=dest);lia.
      - change (dest+Z.of_nat (length path+1+0)<=LibBlkMapA.ab3_addr kp+LibBlkMapA.ab3_size kp);unfold n in *;lia. }
    assert (framex : rw_cells psegsAUS mx q (Start.loopframe p l0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
    { apply stack_kept;exact frame. }
    assert (apart : dest+n<=p \/ p+248<=dest).
    { pose proof (Permutation_NoDup perm (H.AI_blocks_nodup AI _ _ _ _ _ heapx)) as all.
      apply NoDup_cons_iff in all as [other _].
      pose proof (H.AI_blocks_disjoint AI _ _ _ _ _ _ _ heapx live2 live1 ltac:(intro eq;apply other;left;exact (eq_sym eq))) as apart.
      change (LibBlkMapA.ab3_addr kp+LibBlkMapA.ab3_size kp<=LibBlkMapA.ab3_addr ks \/
        LibBlkMapA.ab3_addr ks+LibBlkMapA.ab3_size ks<=LibBlkMapA.ab3_addr kp) in apart. now rewrite addr1,size1,addr2,size2 in apart. }
    assert (after_store : forall mm, munch [(p+28,p+32)] mx mm -> wmono psegsAUS mx mm -> mem_inv psegsAUS mm ->
      post D sp tp L R lb lbl fk (fun _=>False) lo m st2 d3 mm (kp::ks::lbl) fc2 B R2 /\
      rw_cells psegsAUS mm q (Start.loopframe p l0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) /\
      rw_cells psegsAUS mm dest [CB (length path+1) (GzStateP.zbytes (path++[0]))]).
    { intros mm writes wm mi. split.
      - eapply (Copy.written resv) with (fresh:=ks); [exact entry|exact joined| |lia|exact writes|exact wm|exact mi| |exact (proj1 (proj2 joined))|].
        + exists [GzCallAU.to_ablockS kp];eapply Permutation_trans;[exact perm|apply perm_swap].
        + eapply stk_transport_disjoint; [exact stackx|exact writes|exact wm|cbn [disjoint_from];lia].
        + intros y off;rewrite addr1,size1 in off;cbn [outside] in *;lia.
      - split; eapply rw_cells_transport; first [exact framex|exact pathx|exact writes|exact wm|idtac].
        + cbn [disjoint_from];unfold q;lia.
        + cbn [disjoint_from cells_size csize];unfold n in *;lia. }
    replace (ret_pc (wz (AddrAUS.f_gz_open+0x520))) with (wz (AddrAUS.f_gz_open+0x520)) by (apply bv_eq;vm_compute;reflexivity).
    apply GzipInitHeadAU.gziA_implMDA_prefix. eapply Store.from_open; [lia|lia|lia|exact blockx|exact fpx|exact invx|exact fieldsx| |].
    + intros mm r -> freeing writes wm mi. destruct (after_store mm writes wm mi) as (cp4 & saved4 & _).
      lazymatch type of saved4 with rw_cells _ _ _ ?cs=>pose proof (rw_cells_merge _ _ _ [] (firstn 9 cs) (skipn 9 cs) saved4) as raw end.
      apply evtF_done. eapply ImplAKit.implMDA_mono;[|exact final].
      unfold after_open. change ((-1)=?(-1)) with true. cbv iota.
      eapply (GzipOpenFileFailureAU.both resv) with (ks:=ks) (kp:=kp) (p:=p) (dest:=dest) (n:=n).
      all: first [eassumption|solve [unfold d3;exact blocks]|solve [unfold d3;exact sched]|solve [unfold d3;exact cfg]
        |solve [change (DState.d_alloc_n d<=DState.d_alloc_n d2<2^31);lia]|unfold q,ABase.AFREE_STACK in *;lia].
    + intros mm fd_ok native writes wm mi. destruct (after_store mm writes wm mi) as (cp4 & frame4 & path4).
      apply evtF_done. unfold after_open. rewrite (proj2 (Z.eqb_neq fd (-1)) ltac:(lia)). eapply success;[exact fd_ok|].
      unfold ready. fold n q. exists ks,kp,p,dest,j0,j48,j68,j104,j124,j136,l0,mm,F2,fc2,
        (wz (AddrAUS.f_gz_open+0x520)),w0,w1,w2,c4,c5,c6,c7,w3,w4,w5,w6,
        (wz (shadow_of (p+24))),(wz (U.oflag_base gm)),(wz (U.gm_flags gm)),(wz (shadow_of (p+32))),(wz 7247).
      repeat (split;[first [reflexivity|assumption|exact blocks|exact sched|exact cfg|
        solve [change (DState.d_alloc_n d<=DState.d_alloc_n d2<2^31);lia]]|]);exact keep.
Qed.
End Route.
