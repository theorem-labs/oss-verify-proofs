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
  GzipOpenLengthAU GzipOpenHandleAU GzipOpenSelectAU GzipOpenPrepareAU GzipOpenResetAU GzipOpenFdStoreAU GzipOpenStringAU GzipModeTableAU.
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
Section OpenFinish.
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

Lemma objects L R st m lb kp ks lbl fk p dest n :
  let bs:=GzCallAU.gz_blocksA lb (kp::ks::lbl) fk in
  H.AHEAP AI L R st bs m -> LibBlkMapA.ab3_addr ks=p -> LibBlkMapA.ab3_size ks=248 ->
  LibBlkMapA.ab3_addr kp=dest -> LibBlkMapA.ab3_size kp=n -> 0<n ->
  Permutation bs (GzCallAU.to_ablockS kp::GzCallAU.to_ablockS ks::GzCallAU.gz_blocksA lb lbl fk) /\
  In (GzCallAU.to_ablockS kp) bs /\ In (GzCallAU.to_ablockS ks) bs /\
  0<p /\ p+248<=ATOP /\ (dest+n<=p \/ p+248<=dest) /\ fst (fst ks)<>fst (fst kp) /\
  gz_blkA m p /\ gz_fpA R p /\ GzStateAU.blk_shA m dest n.
Proof.
  intros bs heap addr1 size1 addr2 size2 length.
  assert (perm : Permutation bs (GzCallAU.to_ablockS kp::GzCallAU.to_ablockS ks::GzCallAU.gz_blocksA lb lbl fk))
    by (eapply Permutation_trans;[apply Copy.order|apply perm_skip,Copy.order]).
  assert (live1 : In (GzCallAU.to_ablockS ks) bs) by (apply (Permutation_in _ (Permutation_sym perm));now right;left).
  assert (live2 : In (GzCallAU.to_ablockS kp) bs) by (apply (Permutation_in _ (Permutation_sym perm));now left).
  assert (hb1 : In (ABase.HB (fst (fst ks)) p 248) bs) by (rewrite <-addr1,<-size1;exact live1).
  assert (hb2 : In (ABase.HB (fst (fst kp)) dest n) bs) by (rewrite <-addr2,<-size2;exact live2).
  destruct (H.AI_block_bounds AI _ _ _ _ _ _ heap hb1) as (low & _ & high).
  change (ABase.AIMG_HI<=p) in low. change (p+248<=ATOP) in high. unfold ABase.AIMG_HI in low.
  destruct (Second.state_block _ _ _ _ _ _ _ heap hb1) as [block fp].
  pose proof (Permutation_NoDup perm (H.AI_blocks_nodup AI _ _ _ _ _ heap)) as unique.
  apply NoDup_cons_iff in unique as [diff _].
  assert (ne : GzCallAU.to_ablockS kp<>GzCallAU.to_ablockS ks) by (intro eq;apply diff;now left).
  pose proof (H.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap live2 live1 ne) as apart.
  change (LibBlkMapA.ab3_addr kp+LibBlkMapA.ab3_size kp<=LibBlkMapA.ab3_addr ks \/
    LibBlkMapA.ab3_addr ks+LibBlkMapA.ab3_size ks<=LibBlkMapA.ab3_addr kp) in apart. rewrite addr1,size1,addr2,size2 in apart.
  assert (ne_id : fst (fst ks)<>fst (fst kp)).
  { intros eq. apply ne. rewrite (C.gzc_aheap_id_eqA AI _ _ _ _ _ _ _ heap live1 live2 eq). reflexivity. }
  destruct (GzipOpenLengthAU.range L R _ _ m (fst (fst kp)) dest n dest n heap hb2 length ltac:(lia) ltac:(lia))
    as (slack & _ & _ & _ & shade & win & _).
  split;[exact perm|]. split;[exact live2|]. split;[exact live1|]. split;[lia|]. split;[exact high|].
  split;[exact apart|]. split;[exact ne_id|]. split;[exact block|]. split;[exact fp|]. split;[exact shade|]. destruct (proj1 win) as [lowp|highp];[left|right];lia.
Qed.

Lemma finish D T L R m st d lb lbl fk lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
    stx dx mx Rx Fx fcx ks kp self b p dest path fd gm side J l0 pathw
    link save0 save1 save9 save10 r t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :
  let q:=bv_unsigned sp-176 in let n:=Z.of_nat (length path)+1 in
  let g:=GzStateS.gz_opened self b path gm fd (Prepare.offset side r) in
  176<=D -> pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  post D sp tp L R lb lbl fk (fun _=>False) lo m stx dx mx (kp::ks::lbl) fcx B Rx ->
  LibBlkMapA.ab3_addr ks=p -> LibBlkMapA.ab3_size ks=248 -> LibBlkMapA.ab3_addr kp=dest -> LibBlkMapA.ab3_size kp=n ->
  DState.d_blocks dx=(b,(fst (fst kp),n))::(self,(fst (fst ks),248))::DState.d_blocks d ->
  GzStateS.gm_mode gm=Select.mode side -> U.scan_ok gm -> 0<=fd<2^31 -> (r=(-1) \/ 0<=r<2^63) ->
  Z.of_nat (length path)<=GzPathS.GZ_PATH_MAX -> Forall (fun x=>0<x<256) path -> length J=248%nat ->
  rw_cells psegsAUS mx p (U.ocells gm fd dest J) ->
  rw_cells psegsAUS mx dest [CB (length path+1) (GzStateP.zbytes (path++[0]))] ->
  rw_cells psegsAUS mx q (Start.loopframe p l0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
  (forall k,bv_unsigned k<>10 -> LinuxProcessSemantics.Riscv.Sem.reg_get Fx k=LinuxProcessSemantics.Riscv.Sem.reg_get F k) ->
  ImplA.implMDA Rx (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 (fun _=>ZIface.sret (Some g)) dx) stx
    (result D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R lb lbl fk lo B m d)
    (MS (Select.working side link q gp tp p fd n pathw save0 save1 save9 save10 t0 t1 t2 (wz (Prepare.first side p r))
      a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) Fx (wz (Select.site side)) fcx None mx (seg_rom psegsAUS)).
Proof.
  intros q n g depth entry cp addr1 size1 addr2 size2 ids md mode descriptor seek size chars len state path_cells frame float.
  pose proof cp as [(growth & inv & stack & _ & heap & _) (flags & nodup & _)].
  destruct (GzipOpenReturnAU.ranges resv 176 D T L R Rx m st d lb lbl fk ra sp tp fc lo B ltac:(lia) entry growth)
    as (room & top & image_low & image & zone).
  assert (npos : 0<n) by (unfold n;lia).
  destruct (objects _ _ _ _ _ kp ks _ _ p dest n heap addr1 size1 addr2 size2 npos)
    as (perm & live2 & live1 & pos & ceiling & apart & ne_id & block & block_fp & _).
  pose proof entry as [(_ & _ & _ & _ & _ & _ & _ & _ & floor & _) _]. unfold GzCallAU.GZA_PAGE in floor.
  destruct (GzipOpenHandleAU.keeps d dx lbl ks kp b self n ids nodup) as (bk & lk & other & ls & lp).
  apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD Rx _ ZHooksD.G0 _ (Some g) dx stx);[reflexivity|].
  eapply Prepare.fields; [exact pos|unfold q;lia|unfold q;lia|exact seek|exact md|exact block|exact block_fp|exact zone|exact inv|exact state|exact frame|].
  intros my v0 v2 v3 v5 v7 v9 v10 v11 y4 cy changes wm invy.
  assert (framey : rw_cells psegsAUS my q (Start.loopframe p l0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
  { eapply rw_cells_transport;[exact frame|exact changes|exact wm|cbn [disjoint_from];unfold q;lia]. }
  assert (blocky : gz_blkA my p).
  { eapply gz_blkA_munch;[lia| |exact block|exact changes]. intros x band;pose proof block as (_ & _ & legal).
    cbn [outside]. unfold amem_rng in legal;lia. }
  eapply Reset.run; [exact pos|unfold q;lia|lia|exact top|exact invy|exact blocky|exact block_fp|exact zone|exact image|exact cy|exact framey|].
  intros mz regs cz changes' wm' invz restored.
  pose proof (munch_trans _ _ _ _ changes changes') as writes. pose proof (wmono_trans _ _ _ _ wm wm') as writable.
  assert (cpz : post D sp tp L R lb lbl fk (fun _=>False) lo m stx dx mz (kp::ks::lbl) fcx B Rx).
  { eapply (Copy.written resv) with (fresh:=ks);[exact entry|exact cp| |lia|exact writes|exact writable|exact invz| |exact flags|].
    - exists [GzCallAU.to_ablockS kp];eapply Permutation_trans;[exact perm|apply perm_swap].
    - eapply stk_transport_disjoint;[exact stack|exact writes|exact writable|cbn [disjoint_from];lia].
    - intros x band;rewrite addr1,size1 in band;cbn [outside] in *;lia. }
  pose proof cpz as [(_ & _ & _ & _ & heapz & _) _].
  destruct (objects _ _ _ _ _ kp ks _ _ p dest n heapz addr1 size1 addr2 size2 npos)
    as (_ & _ & _ & _ & _ & _ & _ & blockz & _ & shadez).
  assert (pathz : rw_cells psegsAUS mz dest [CB (length path+1) (GzStateP.zbytes (path++[0]))]).
  { eapply rw_cells_transport;[exact path_cells|exact writes|exact writable|cbn [disjoint_from cells_size csize];unfold n in *;lia]. }
  assert (rd : (GzStateS.gm_mode gm=?GzStateS.GZ_READ)=Prepare.is_read side) by (rewrite md;destruct side;reflexivity).
  rewrite <-rd in cz.
  assert (sr : -2^63<=Prepare.offset side r<2^63) by (destruct side;cbn [Prepare.offset];try lia;destruct seek as [->|h];[cbn;lia|rewrite (proj2 (Z.eqb_neq r (-1)) ltac:(lia));lia]).
  pose proof (GzipOpenHandleAU.handle mz _ lbl ks kp self b p dest path gm fd (Prepare.offset side r) J len chars size mode ltac:(lia) sr
    ls lp other ne_id addr1 size1 addr2 size2 apart blockz shadez cz pathz) as rep.
  destruct restored as (w0 & w1 & w2 & y1 & y2 & y3 & y4' & y5 & y6 & y7 & w3 & w4 & w5 & w6 & ->).
  unfold GzOpenSAU.gz_open_post_atA. cbv beta iota. exists w0,w1,w2,y1,y2,y3,y4',y5,y6,y7,w3,w4,w5,w6,mz,(kp::ks::lbl),p,Fx,fcx.
  split;[now rewrite Z_to_bv_bv_unsigned|]. split;[exact cpz|]. split;[exact bk|]. split;[exact lk|]. exact (conj rep float).
Qed.
End OpenFinish.
