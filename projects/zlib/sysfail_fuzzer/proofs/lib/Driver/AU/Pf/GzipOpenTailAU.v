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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenReplayAU GzipOpenCopyAU GzipOpenCopiedAU GzipOpenFileAU
  GzipOpenSyscallAU GzipOpenPlainAU GzipOpenPathRouteAU GzipOpenFinishAU GzipOpenLayoutAU GzipOpenLengthAU GzipOpenHandleAU GzipOpenSelectAU GzipOpenPrepareAU GzipOpenResetAU GzipOpenFdStoreAU GzipOpenStringAU GzipModeTableAU.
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
Module Select := GzipOpenSelectAU.
Module Prepare := GzipOpenPrepareAU.
Module Reset := GzipOpenResetAU.
Section Tail.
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

Definition seek_model side self b path gm fd (hk : ZHooksS.gzhooks ZHooksS.zgS) :=
  ZIface.sbind (ZHooksS.gh_lseek hk fd 0 (Select.whence side))
    (fun r=>ZIface.sret (Some (GzStateS.gz_opened self b path gm fd (Prepare.offset side r)))).

Lemma seek D T L R m st d lb lbl fk lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
  stx dx mx Rx Fx fcx ks kp self b p dest path fd gm side J l0 pathw save0 save1 save9 save10
  t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :
  let q:=bv_unsigned sp-176 in let n:=Z.of_nat (length path)+1 in let site:=Select.site side in
  192<=D -> 2<=T -> pre D T L R m st d lb lbl fk ra sp tp fc lo B -> pin m tp ->
  post D sp tp L R lb lbl fk (fun _=>False) lo m stx dx mx (kp::ks::lbl) fcx B Rx ->
  LibBlkMapA.ab3_addr ks=p -> LibBlkMapA.ab3_size ks=248 -> LibBlkMapA.ab3_addr kp=dest -> LibBlkMapA.ab3_size kp=n ->
  DState.d_blocks dx=(b,(fst (fst kp),n))::(self,(fst (fst ks),248))::DState.d_blocks d ->
  DState.d_sched32 dx=DState.d_sched32 d -> DState.d_cfg dx=DState.d_cfg d ->
  DState.d_alloc_n d<=DState.d_alloc_n dx<2^31 ->
  side<>Select.writing -> GzStateS.gm_mode gm=Select.mode side -> U.scan_ok gm -> 0<=fd<2^31 ->
  Z.of_nat (length path)<=GzPathS.GZ_PATH_MAX -> Forall (fun x=>0<x<256) path -> length J=248%nat ->
  rw_cells psegsAUS mx p (U.ocells gm fd dest J) ->
  rw_cells psegsAUS mx dest [CB (length path+1) (GzStateP.zbytes (path++[0]))] ->
  rw_cells psegsAUS mx q (Start.loopframe p l0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
  (forall k,bv_unsigned k<>10 -> LinuxProcessSemantics.Riscv.Sem.reg_get Fx k=LinuxProcessSemantics.Riscv.Sem.reg_get F k) ->
  ImplA.implMDA Rx (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 (seek_model side self b path gm fd) dx) stx
    (result D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R lb lbl fk lo B m d)
    (MS (Select.working side (wz site) q gp tp p fd n pathw save0 save1 save9 save10 t0 t1 t2 (wz fd) (wz 0) (wz (Select.whence side))
      a3 a4 a5 a6 a7 t3 t4 t5 t6) Fx (wz AddrAUS.f_tramp_sys_lseek) fcx None mx (seg_rom psegsAUS)).
Proof.
  intros q n site depth ticks entry locale cp addr1 size1 addr2 size2 ids sched cfg tick which md scan descriptor size chars len state pathx frame float.
  pose proof entry as [_ (_ & _ & even & _)].
  destruct (GzipOpenAfterAU.next resv D T D 0 L R Rx m st d lb lbl fk ra sp tp fc lo B stx dx mx (kp::ks::lbl) fcx ra
    entry locale cp ltac:(lia) even sched cfg ltac:(lia) ltac:(lia)) as [current _].
  set (sy:=DslZlibS.zt_sys (DState.d_t dx)). set (er:=DslZlibS.zt_errno (DState.d_t dx)).
  destruct (SysState.sys_lseek sy er fd 0 (Select.whence side)) as [[r en] sy'] eqn:run.
  pose proof (U.sys_lseek_r _ _ _ _ _ _ _ _ run) as range.
  unfold seek_model. eapply (ZliftSKitA.zliftS_seqA (ModelA.amallocD resv) ModelA.afreeD Rx _ _ ZHooksD.G0
    (fun hk=>ZHooksS.gh_lseek hk fd 0 (Select.whence side))
    (fun r _=>ZIface.sret (Some (GzStateS.gz_opened self b path gm fd (Prepare.offset side r))))
    dx r (DState.d_alloc_n dx) sy' en [] _ (DState.d_alloc_n dx) sy' en [] stx _ _).
  - cbn [ZHooksS.hooksS ZHooksS.gh_lseek]. unfold ZHooksS.sys_step,ZHooksS.gs0.
    cbn [ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_log]. now rewrite run.
  - intros;reflexivity.
  - unfold Select.working. eapply (GzipOpenPlainAU.lseek resv D 0 L Rx stx dx lb (kp::ks::lbl) fk ra sp tp fcx lo B mx site).
    all: first [exact current|lia|solve [unfold site,Select.site;destruct side;U.zlit]
      |solve [unfold site;destruct side;reflexivity]|solve [destruct side;cbn [Select.whence];lia]].
  - intros dy sty Ry ms finished. unfold GzipOpenSyscallAU.returned in finished;fold sy er in finished;rewrite run in finished.
    destruct finished as (ident & -> & -> & w0 & w1 & w2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & w3 & w4 & w5 & w6 & my & -> & stack_kept & child).
    injection ident as statey;subst dy.
    pose proof (Second.consecutive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cp child) as joined.
    assert (live1 : In (GzCallAU.to_ablockS ks) (GzCallAU.gz_blocksA lb (kp::ks::lbl) fk)).
    { apply in_or_app;left;apply in_map;apply in_or_app;right;now right;left. }
    assert (live2 : In (GzCallAU.to_ablockS kp) (GzCallAU.gz_blocksA lb (kp::ks::lbl) fk)).
    { apply in_or_app;left;apply in_map;apply in_or_app;right;now left. }
    assert (statey : rw_cells psegsAUS my p (U.ocells gm fd dest J)).
    { eapply (GzipOpenStringAU.cells resv) with (bk:=GzCallAU.to_ablockS ks);[exact current|exact child|exact live1| | |exact state].
      - change (LibBlkMapA.ab3_addr ks<=p);lia.
      - change (p+248<=LibBlkMapA.ab3_addr ks+LibBlkMapA.ab3_size ks);lia. }
    assert (pathy : rw_cells psegsAUS my dest [CB (length path+1) (GzStateP.zbytes (path++[0]))]).
    { eapply (GzipOpenStringAU.cells resv) with (bk:=GzCallAU.to_ablockS kp);[exact current|exact child|exact live2| | |exact pathx].
      - change (LibBlkMapA.ab3_addr kp<=dest);lia.
      - change (dest+Z.of_nat (length path+1+0)<=LibBlkMapA.ab3_addr kp+LibBlkMapA.ab3_size kp); unfold n in *;lia. }
    assert (pc : ret_pc (wz site)=wz site) by (unfold site;destruct side;apply bv_eq;vm_compute;reflexivity).
    rewrite pc. assert (first : Prepare.first side p r=r) by (destruct side;first [reflexivity|contradiction]).
    pose proof (GzipOpenFinishAU.finish resv D T L R m st d lb lbl fk lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      F fc stx _ my Rx Fx fcx ks kp self b p dest path fd gm side J l0 pathw (wz site) save0 save1 save9 save10
      r w0 w1 w2 c1 c2 c3 c4 c5 c6 c7 w3 w4 w5 w6 ltac:(lia) entry joined addr1 size1 addr2 size2 ids md scan descriptor range
      size chars len statey pathy (stack_kept _ frame) float) as final.
    rewrite first in final;exact final.
Qed.

Lemma tail D T L R m st d lb lbl fk lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
  stx dx Rx self b path fd gm pathw ms :
  192<=D -> 2<=T -> pre D T L R m st d lb lbl fk ra sp tp fc lo B -> pin m tp ->
  (GzStateS.gm_mode gm=GzStateS.GZ_WRITE \/ GzStateS.gm_mode gm=GzStateS.GZ_READ \/ GzStateS.gm_mode gm=GzStateS.GZ_APPEND) ->
  U.scan_ok gm -> 0<=fd<2^31 -> Z.of_nat (length path)<=GzPathS.GZ_PATH_MAX -> Forall (fun x=>0<x<256) path ->
  GzipOpenPathRouteAU.ready D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L R m d lb lbl fk lo B pathw gm self path b fd dx stx Rx ms ->
  ImplA.implMDA Rx (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
    (fun hk=>GzOpenM.gz_open_tail hk self b path gm fd) dx) stx
    (result D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R lb lbl fk lo B m d) ms.
Proof.
  intros depth ticks entry locale modes scan descriptor size chars
    (ks & kp & p & dest & j0 & j48 & j68 & j104 & j124 & j136 & l0 & mx & Fx & fcx & link & u0 & u1 & u2 &
      a4 & a5 & a6 & a7 & u3 & u4 & u5 & u6 & save0 & save1 & save9 & save10 & save11 & -> & sh & tbl & cp &
      addr1 & size1 & addr2 & size2 & ids & sched & cfg & tick & state & pathx & frame & float).
  set (q:=bv_unsigned sp-176) in *. set (n:=Z.of_nat (length path)+1) in *.
  pose proof cp as [(growth & inv & _ & _ & heap & _) _].
  destruct (GzipOpenReturnAU.ranges resv 176 D T L R Rx m st d lb lbl fk ra sp tp fc lo B ltac:(lia) entry growth)
    as (room & top & image_low & image & zone).
  destruct (GzipOpenFinishAU.objects _ _ _ _ _ kp ks _ _ p dest n heap addr1 size1 addr2 size2 ltac:(unfold n;lia))
    as (_ & _ & _ & pos & upper & _ & _ & block & block_fp & _).
  pose proof entry as [(_ & _ & _ & _ & _ & _ & _ & _ & floor & _) _]. unfold GzCallAU.GZA_PAGE in floor.
  destruct (GzipOpenLayoutAU.installed _ _ _ _ _ _ _ _ _ _ _ state) as (J & len & layout).
  assert (side : exists s, GzStateS.gm_mode gm=Select.mode s).
  { destruct modes as [md|[md|md]];[exists Select.writing|exists Select.reading|exists Select.appending];exact md. }
  destruct side as [side md].
  apply GzipInitHeadAU.gziA_implMDA_prefix. eapply (Select.select Rx _) with (s:=side); first [eassumption|solve [unfold q;lia]|idtac].
  intros y1 y2 y3 y4. destruct side; cbn [Select.mode] in md.
  - apply evtF_done. unfold GzOpenM.gz_open_tail;rewrite md.
    change (GzStateS.GZ_READ=?GzStateS.GZ_APPEND) with false;change (GzStateS.GZ_READ=?GzStateS.GZ_READ) with true;cbv iota.
    eapply (seek D T L R m st d lb lbl fk lo B) with (side:=Select.reading) (ks:=ks) (kp:=kp) (dest:=dest);
      first [eassumption|discriminate|lia].
  - apply evtF_done. unfold GzOpenM.gz_open_tail;rewrite md.
    change (GzStateS.GZ_WRITE=?GzStateS.GZ_APPEND) with false;change (GzStateS.GZ_WRITE=?GzStateS.GZ_READ) with false;cbv iota.
    eapply (GzipOpenFinishAU.finish resv D T L R m st d lb lbl fk lo B) with (side:=Select.writing) (ks:=ks) (kp:=kp) (dest:=dest) (r:=0);
      first [eassumption|lia].
  - apply evtF_done. unfold GzOpenM.gz_open_tail;rewrite md.
    change (GzStateS.GZ_APPEND=?GzStateS.GZ_APPEND) with true;cbv iota.
    eapply (seek D T L R m st d lb lbl fk lo B) with (side:=Select.appending) (ks:=ks) (kp:=kp) (dest:=dest);
      first [eassumption|discriminate|lia].
Qed.
End Tail.
