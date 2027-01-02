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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA CalleeF6a ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenGrantedAU GzipOpenAfterAU GzipOpenFreeAU GzipModeStartAU GzipOpenStateAU
  GzipOpenInitializeAU GzipOpenReturnAU GzipFormatPostAU GzErrPathBr2AU GzipOpenDeniedAU GzipInitHeadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenRejectedAU GzipOpenDroppedAU GzipOpenCopyAU GzipOpenFdStoreAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := AMalloc_iface.
Module Init := GzipOpenInitializeAU.
#[local] Abbreviation wz := (Z_to_bv 64).
Section FileFailure.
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

#[local] Abbreviation site := (AddrAUS.f_gz_open+0x5a8).
#[local] Abbreviation release_state := (AddrAUS.f_gz_open+0x5ac).

Lemma flags D T L R m st d lb lbl fk ra sp tp fc fc' lo B :
  pre D T L R m st d lb lbl fk ra sp tp fc lo B -> frm0 fc' ->
  pre D T L R m st d lb lbl fk ra sp tp fc' lo B.
Proof.
  intros [data (thread & alignment & even & _ & others)] good.
  split;[exact data|]. exact (conj thread (conj alignment (conj even (conj good others)))).
Qed.

Lemma floating D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F F3 fc fc3 L R lb lbl fk lo B m d
    v st R' ms :
  (forall k,bv_unsigned k<>10 -> LinuxProcessSemantics.Riscv.Sem.reg_get F3 k=LinuxProcessSemantics.Riscv.Sem.reg_get F k) ->
  result D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F3 fc3 L R lb lbl fk lo B m d v st R' ms ->
  result D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R lb lbl fk lo B m d v st R' ms.
Proof.
  destruct v as [out d']. intros kept (u0 & u1 & u2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & u3 & u4 & u5 & u6 &
    mx & lbl' & val & F' & fc' & regs & cp & bk & lk & rep & keep').
  exists u0,u1,u2,a1,a2,a3,a4,a5,a6,a7,u3,u4,u5,u6,mx,lbl',val,F',fc'. repeat (split;[assumption|]).
  intros k diff;rewrite (keep' k diff);exact (kept k diff).
Qed.

Lemma both D T L R R3 m mx st st3 d d3 lb lbl fk lo B ra sp gp tp fc fc3 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    F F3 b self kp ks p dest n r raw :
  let q:=bv_unsigned sp-176 in
  176+ABase.AFREE_STACK<=D -> pre D T L R m st d lb lbl fk ra sp tp fc lo B -> pin m tp ->
  post D sp tp L R lb lbl fk (fun _=>False) lo m st3 d3 mx (kp::ks::lbl) fc3 B R3 ->
  DState.d_blocks d3=(b,(fst (fst kp),n))::(self,(fst (fst ks),248))::DState.d_blocks d ->
  DState.d_sched32 d3=DState.d_sched32 d -> DState.d_cfg d3=DState.d_cfg d ->
  DState.d_alloc_n d<=DState.d_alloc_n d3<2^31 ->
  LibBlkMapA.ab3_addr ks=p -> LibBlkMapA.ab3_size ks=248 ->
  LibBlkMapA.ab3_addr kp=dest -> LibBlkMapA.ab3_size kp=n ->
  0<=p<=q -> GzipOpenFdStoreAU.path_free q gp tp p dest r ->
  rw_cells psegsAUS mx q (GzipOpenStateAU.saved raw ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
  (forall k,bv_unsigned k<>10 -> LinuxProcessSemantics.Riscv.Sem.reg_get F3 k=LinuxProcessSemantics.Riscv.Sem.reg_get F k) ->
  ImplA.implMDA R3 (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
    (fun hk=>ZIface.sbind (ZHooksS.gh_free hk b) (fun _=>ZIface.sbind (ZHooksS.gh_free hk self)
      (fun _=>ZIface.sret (@None GzStateS.gzst)))) d3) st3
    (result D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R lb lbl fk lo B m d)
    (MS r F3 (wz AddrAUS.f___wrap_free) fc3 None mx (seg_rom psegsAUS)).
Proof.
  intros q deep entry locale cp blocks sched cfg times addr1 size1 addr2 size2 pointers regs saved fkeep.
  destruct kp as [[pid a] count]. cbn [LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd] in addr2,size2;subst a count.
  pose proof entry as [_ (_ & _ & even & _ & _ & _ & _ & _ & _ & _ & _ & _ & traces & _)].
  destruct (GzipOpenAfterAU.next resv D T D 0 L R R3 m st d lb lbl fk ra sp tp fc lo B st3 d3 mx
    ((pid,dest,n)::ks::lbl) fc3 ra entry locale cp ltac:(unfold ABase.AFREE_STACK in *;lia) even sched cfg ltac:(lia) ltac:(lia)) as [current _].
  destruct regs as (u0 & u1 & u2 & v1 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & v2 & v3 & v4 & v5 & v6 & v7 & v8 & v9 & v10 & v11
    & u3 & u4 & u5 & u6 & ->).
  assert (listed : LibBlkMapA.bmapA (DState.d_blocks d3) ((pid,dest,n)::ks::lbl) b = Some (pid,dest,n)).
  { rewrite blocks. cbn [LibBlkMapA.bmapA]. now rewrite N.eqb_refl. }
  assert (row : In [ABase.AFREE_PC;site] (ABase.al_U L)) by (apply ArmStmtSAU.atraces_inA; [exact traces|vm_compute;tauto]).
  pose proof (GzipOpenFreeAU.release resv tt b D 0 site 176 (GzipOpenStateAU.saved raw ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
    ra sp gp tp u0 u1 u2 (wz p) v1 a1 a2 a3 a4 a5 a6 a7 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
    u3 u4 u5 u6 F3 fc3 L R3 mx st3 d3 lb ((pid,dest,n)::ks::lbl) fk lo B pid dest n
    ltac:(lia) eq_refl deep eq_refl ltac:(split;[apply Z.leb_le|apply Z.ltb_lt];reflexivity) ltac:(discriminate)
    row ltac:(pose proof (bv_unsigned_in_range 64 sp);unfold q,bv_modulus in *;rewrite unsigned_lit by lia;lia) current listed saved) as first_free.
  set (sy:=DslZlibS.zt_sys (DState.d_t d3));set (er:=DslZlibS.zt_errno (DState.d_t d3)).
  eapply (ZliftSKitA.zliftS_seqA (ModelA.amallocD resv) ModelA.afreeD R3 _ _ ZHooksD.G0
    (fun hk=>ZHooksS.gh_free hk b) (fun _ hk=>ZIface.sbind (ZHooksS.gh_free hk self) (fun _=>ZIface.sret (@None GzStateS.gzst)))
    d3 tt (DState.d_alloc_n d3) sy er [ZHooksD.ZF b] None (DState.d_alloc_n d3) sy er [ZHooksD.ZF self] st3 _ _).
  - reflexivity.
  - reflexivity.
  - exact first_free.
  - intros d4 st4 R4 ms4 (ident & w0 & w1 & w2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & w3 & w4 & w5 & w6 &
      m4 & -> & free & frame4). injection ident as state4. subst d4.
    assert (drop : LibBlkMapA.lremA b (DState.d_blocks d3) ((pid,dest,n)::ks::lbl)=ks::lbl).
    { rewrite blocks. cbn [LibBlkMapA.lremA]. now rewrite N.eqb_refl. }
    rewrite drop in free. set (d4:=DState.sd_blocks d3 (ZHooksD.blk_remove b (DState.d_blocks d3))) in *.
    assert (left_blocks : DState.d_blocks d4=(self,(fst (fst ks),248))::DState.d_blocks d).
    { unfold d4. cbn [DState.d_blocks DState.sd_blocks]. rewrite blocks. cbn [ZHooksD.blk_remove]. now rewrite N.eqb_refl. }
    assert (post4 : post D sp tp L R lb lbl fk (fun _=>False) lo m st4 d4 m4 (ks::lbl) fc3 B R4).
    { eapply (GzipOpenDroppedAU.remove resv) with (fresh:=(pid,dest,n)); [unfold ABase.AFREE_STACK in *;lia|exact entry| | |exact cp|exact free].
      - exists [GzCallAU.to_ablockS ks]. eapply Permutation_trans;[apply GzipOpenCopyAU.order|apply perm_skip,GzipOpenCopyAU.order].
      - intros k in_k. now right. }
    replace (ret_pc (wz site)) with (wz site) by (apply bv_eq;vm_compute;reflexivity).
    apply GzipInitHeadAU.gziA_implMDA_prefix. zstep. apply evtF_done.
    eapply ImplAKit.implMDA_mono with (Q:=result D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F3 fc3 L R lb lbl fk lo B m d).
    2: { intros v sx rx msx reached. eapply floating; [exact fkeep|exact reached]. }
    eapply (GzipOpenRejectedAU.discard resv) with (fc:=fc3) (fresh:=ks) (p:=p) (ra:=ra).
    all: first [eassumption|solve [eapply flags;[exact entry|exact (proj1 (proj2 post4))]]
      |solve [unfold d4;cbn [DState.d_sched32 DState.d_cfg DState.d_alloc_n DState.sd_blocks];assumption]
      |solve [unfold GzipModeStartAU.releasing;repeat eexists]
      |solve [change (bv_unsigned (wz p)<=q);rewrite unsigned_lit;pose proof (bv_unsigned_in_range 64 sp);unfold q,bv_modulus in *;lia]].
Qed.
End FileFailure.
