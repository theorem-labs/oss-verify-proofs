(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst AddrEval Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMapA GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzOpenWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallInstSAU GzCallAU GzOpenSAU
  GzDpostSeqAU GzMallocCalleeSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenReplayAU GzipOpenCopyAU GzipOpenFormatAU GzipOpenLengthAU
  GzipOpenStoreAU GzipPrintExecuteAU GzipPrintRuntimeAU GzipPrintShadowAU GzipModeTableAU GzipModeStartAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a CalleeSnp6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := AMalloc_iface.
Module Copy := GzipOpenCopyAU.
Module Store := GzipOpenStoreAU.
Module Table := GzipModeTableAU.
Module U := GzOpenWalkU.
Module Start := GzipModeStartAU.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Copied.
Context {rc : runConstT} (resv : list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation pre := (@GzOpenSAU.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv)).
#[local] Abbreviation post := (@GzOpenSAU.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).


#[local] Abbreviation S := CalleeSnp6a.SNP6A_STK.
#[local] Abbreviation alloc_state d b k n := (DState.sd_alloc_n (DState.sd_t
  (DState.sd_blocks d ((b,(fst (fst k),n))::DState.d_blocks d))
  (GzMallocCalleeSAU.malloc_tA d (DslZlibS.zt_errno (DState.d_t d)))) (DslBytes.m32 (DState.d_alloc_n d+1))).

Definition returned_regs q gp tp p fd path gm n t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :=
  mkR (wz (AddrAUS.f_gz_open+0x43c)) (wz q) gp tp t0 t1 t2 (wz (shadow_of (p+24))) (wz (U.oflag_base gm))
    (wz (n-1)) a1 a2 a3 a4 a5 a6 a7 (wz (p+24)) fd path (wz p) (wz (p+32)) (wz n)
    (wz SHB) (wz (U.gm_flags gm)) (wz (shadow_of (p+32))) (wz 7247) t3 t4 t5 t6.

Definition copied D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L R m d lb lbl fk lo B
    fdw pathw gm self path path_id d2 st2 R2 ms :=
  let n:=Z.of_nat (length path)+1 in let q:=bv_unsigned sp-176 in
  exists ks kp p dest d1 j0 j28 j48 j68 j104 j124 j136 l0 m3 F3 fc3
      t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms=MS (returned_regs q gp tp p fdw pathw gm n t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)
      F3 (wz (AddrAUS.f_gz_open+0x43c)) fc3 None m3 (seg_rom psegsAUS) /\
    post D sp tp L R lb lbl fk (fun _=>False) lo m st2 d2 m3 (kp::ks::lbl) fc3 B R2 /\
    d1=alloc_state d self ks 248 /\ d2=alloc_state d1 path_id kp n /\
    LibBlkMapA.ab3_addr ks=p /\ LibBlkMapA.ab3_size ks=248 /\
    LibBlkMapA.ab3_addr kp=dest /\ LibBlkMapA.ab3_size kp=n /\
    GzCallAU.gz_bkeepA d d1 lbl (fun _=>False) /\ GzCallAU.gz_lkeepA d d1 lbl (ks::lbl) /\
    GzCallAU.gz_bkeepA d1 d2 (ks::lbl) (fun _=>False) /\ GzCallAU.gz_lkeepA d1 d2 (ks::lbl) (kp::ks::lbl) /\
    rw_cells psegsAUS m3 p (Store.fields gm dest j0 j28 j48 j68 j104 j124 j136) /\
    rw_cells psegsAUS m3 dest [CB (length path+1) (GzStateP.zbytes (path++[0]))] /\
    rw_cells psegsAUS m3 q (Start.loopframe p l0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) /\
    (forall k, bv_unsigned k<>10 -> LinuxProcessSemantics.Riscv.Sem.reg_get F3 k=LinuxProcessSemantics.Riscv.Sem.reg_get F k).

Lemma copy D T L R m st d lb lbl fk lo B pid base capacity path mode self gm b f d2 st2 R2 ms
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc fdw pathw :
  32944<=D -> Z.of_nat (length path)<=65535 -> GzipPrintShadowAU.prefix_clean m ->
  pre D T L R m st d lb lbl fk ra sp tp fc lo B -> GzStateS.gz_mode_of mode=Some gm ->
  In (ABase.HB pid base capacity) (GzCallAU.gz_blocksA lb lbl fk) ->
  base<=bv_unsigned pathw -> bv_unsigned pathw+Z.of_nat (length path)+1<=base+capacity ->
  bytes_at psegsAUS m (bv_unsigned pathw) (map (Z_to_bv 8) path++[Z_to_bv 8 0]) -> Forall (fun c=>0<c<256) path ->
  GzipOpenReplayAU.positive D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R m lb lbl fk lo B d
    fdw pathw mode self path (Some (b,f)) d2 st2 R2 ms ->
  evtF psegsAUS R2 (copied D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L R m d lb lbl fk lo B
    fdw pathw gm self path b d2 st2 R2) ms.
Proof.
  intros deep size prefix entry mode_ok source_live start finish bytes chars
    (gm0 & ks & p & last & j0 & j28 & j48 & j68 & j104 & j124 & j136 & l0 & R1 & st1 & d1
     & gm_eq & state1 & addr1 & size1 & bk1 & lk1 & granted).
  rewrite mode_ok in gm_eq. inversion gm_eq;subst gm0.
  set (q:=bv_unsigned sp-176). set (n:=Z.of_nat (length path)+1) in *.
  destruct granted as (u0 & u1 & u2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6
    & m2 & lbl2 & dest & mlen & -> & prior & child & cp & bk2 & lk2
    & (bid & gens & positive & alg & kp & junk & -> & addr2 & size2 & state2 & target & target_sh) & block & fp1 & fields & frame).
  pose proof entry as [(_ & _ & _ & _ & spB & sys & _ & _ & floor & _ & _ & _ & _ & _ & fp0 & _)
    (thread & _ & _ & _ & B47 & _ & _ & _ & _ & _ & _ & ceiling & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  pose proof cp as [(fp & inv & stack & _ & heap & _) flags].
  unfold GzCallAU.GZA_PAGE in floor. pose proof (@ATOP_lo rc) as high. pose proof (@ATOP_hi rc) as top.
  set (blocks:=GzCallAU.gz_blocksA lb (kp::ks::lbl) fk) in *.
  assert (perm : Permutation blocks (GzCallAU.to_ablockS kp::GzCallAU.to_ablockS ks::GzCallAU.gz_blocksA lb lbl fk)).
  { eapply Permutation_trans; [apply Copy.order|apply perm_skip, Copy.order]. }
  assert (live_s : In (GzCallAU.to_ablockS ks) blocks) by (apply (Permutation_in _ (Permutation_sym perm));now right;left).
  assert (live_p : In (GzCallAU.to_ablockS kp) blocks) by (apply (Permutation_in _ (Permutation_sym perm));now left).
  assert (separate : GzCallAU.to_ablockS kp <> GzCallAU.to_ablockS ks).
  { pose proof (Permutation_NoDup perm (H.AI_blocks_nodup AI _ _ _ _ _ heap)) as uniq.
    apply NoDup_cons_iff in uniq as [different _]. intros eq;apply different;now left. }
  pose proof (H.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap live_p live_s separate) as sep.
  change (LibBlkMapA.ab3_addr kp+LibBlkMapA.ab3_size kp<=LibBlkMapA.ab3_addr ks \/
    LibBlkMapA.ab3_addr ks+LibBlkMapA.ab3_size ks<=LibBlkMapA.ab3_addr kp) in sep.
  rewrite addr1,size1,addr2,size2 in sep.
  pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap live_s) as (slo & _ & shi).
  pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap live_p) as (plo & _ & phi).
  change (ABase.AIMG_HI<=LibBlkMapA.ab3_addr ks) in slo.
  change (LibBlkMapA.ab3_addr ks+LibBlkMapA.ab3_size ks<=ATOP) in shi.
  change (ABase.AIMG_HI<=LibBlkMapA.ab3_addr kp) in plo.
  change (LibBlkMapA.ab3_addr kp+LibBlkMapA.ab3_size kp<=ATOP) in phi.
  rewrite addr1 in slo. rewrite addr1,size1 in shi. rewrite addr2 in plo. rewrite addr2,size2 in phi.
  eapply Store.store; first [eassumption|solve [unfold ABase.AIMG_HI,q,HIGHMEM_LO in *;lia]|idtac].
  - intros mx jj _ statex writes writable invx.
    assert (stackx : stk psegsAUS mx lo (bv_unsigned sp)).
    { eapply stk_transport_disjoint; [exact stack|exact writes|exact writable|cbn [disjoint_from];lia]. }
    assert (cpx : post D sp tp L R lb lbl fk (fun _=>False) lo m st2 d2 mx (kp::ks::lbl) fc B R2).
    { eapply (Copy.written resv) with (fresh:=ks); [exact entry|exact cp| |lia|exact writes|exact writable|exact invx|exact stackx|exact (proj1 flags)|].
      - exists [GzCallAU.to_ablockS kp]. eapply Permutation_trans; [exact perm|apply perm_swap].
      - intros x off;rewrite addr1,size1 in off;cbn [outside] in *;lia. }
    assert (framex : rw_cells psegsAUS mx q (Start.loopframe p l0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
    { eapply rw_cells_transport; [exact frame|exact writes|exact writable|cbn [disjoint_from];unfold q;lia]. }
    assert (targetx : rw_cells psegsAUS mx dest [CB (Z.to_nat n) junk]).
    { eapply rw_cells_transport; [exact target|exact writes|exact writable|].
      cbn [disjoint_from cells_size csize]. rewrite Nat.add_0_r,Z2Nat.id by (unfold n;lia). lia. }
    pose proof cpx as [(_ & _ & _ & _ & heapx & _ & kept & _ & _ & _ & _ & _ & globals & zero & wr) _].
    assert (hb : In (ABase.HB (fst (fst kp)) dest n) blocks) by (rewrite <-addr2,<-size2;exact live_p).
    destruct (GzipOpenLengthAU.range _ _ _ _ _ _ dest n dest n heapx hb ltac:(unfold n;lia) ltac:(lia) ltac:(lia))
      as (slack & _ & _ & data0 & cleanx & winx & shx).
    pose proof (H.AI_block AI _ _ _ _ _ _ _ _ heapx hb) as (_ & _ & bufrange & _).
    pose proof (Copy.source resv D T L R R2 m mx st st2 d d2 lb lbl (kp::ks::lbl) fk ra sp tp fc fc lo B pid base capacity
      (bv_unsigned pathw) path dest kp [GzCallAU.to_ablockS ks] q entry cpx perm addr2 size2 alg source_live start
      ltac:(unfold n in *;lia) bytes chars) as src.
    destruct (GzDpostSeqAU.gz_fp0A_fpkA AddrAUS.img_lo AddrAUS.img_hi L R R2 lo
      ltac:(apply Z.leb_le;reflexivity) ltac:(apply Z.leb_le;reflexivity) ltac:(lia) fp fp0)
      as (stackrange & stackshadow & image & imageshadow).
    destruct (GzipPrintRuntimeAU.runtime _ _ _ _ _ heapx) as (env & canary & guard).
    destruct (GzipPrintRuntimeAU.stack _ _ _ _ _ q lo heapx ltac:(lia) ltac:(unfold q;lia) ltac:(unfold q;lia) stackshadow)
      as [stackwin shstack].
    assert (pinx : GzipPrintShadowAU.prefix_clean mx).
    { eapply GzipPrintShadowAU.prefix_apres; [exact prefix|exact kept|].
      intros y at_y [never|control]; [exact never|]. rewrite thread in control. exact (GzipPrintShadowAU.outside_controls _ at_y control). }
    pose proof (GzipPrintShadowAU.format_prefix R2 mx pinx (proj1 globals) imageshadow) as pfx.
    assert (zq : stk_shz0 psegsAUS mx q S).
    { exact (proj1 (GzDpostSeqAU.shok_sub psegsAUS mx (bv_unsigned sp-D) D (q-S) S (conj zero wr)
        ltac:(lia) ltac:(unfold q;change S with 16480;lia) ltac:(change S with 16480;lia) ltac:(unfold q;lia))). }
    assert (wordq : bv_unsigned (wz q)=q) by (apply unsigned_lit;unfold q;lia).
    unfold Store.print_regs. eapply evtF_cut.
    + eapply (GzipOpenFormatAU.call R2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc mx dest junk path lo canary);
        rewrite ?wordq.
      all: first [exact size|exact targetx|exact plo|exact cleanx|exact winx|exact src|exact pfx|exact (proj1 globals)
        |exact imageshadow|exact zq|exact stackwin|exact guard|exact invx|exact env|exact (proj1 flags)|exact shstack
        |exact image|exact bufrange|exact shx
        |solve [eapply rng_sub;[exact stackrange|lia|unfold q;lia]]
        |solve [apply (proj1 (stk_split _ _ lo q _ stackx ltac:(unfold q;lia)))]
        |solve [unfold Shadow.KHIGH,ATOP,ABase.AIMG_HI in *;lia]|solve [unfold q;change S with 16480;lia]|solve [unfold q;lia]|unfold n,zlength in *;lia].
    + intros ms3 (w0 & w1 & w2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & w3 & w4 & w5 & w6 & F3 & fc3 & garbage & m3 &
        -> & changes & wm & inv3 & flags3 & fkeep & stack3 & _ & output).
      rewrite wordq in changes,stack3. unfold zlength in changes. fold n in changes.
      assert (saved3 : rw_cells psegsAUS m3 q (Start.loopframe p l0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
      { eapply rw_cells_transport; [exact framex|exact changes|exact wm|cbn [disjoint_from];unfold q;lia]. }
      assert (fields3 : rw_cells psegsAUS m3 p (Store.fields gm dest j0 jj j48 j68 j104 j124 j136)).
      { eapply rw_cells_transport; [exact statex|exact changes|exact wm|cbn [disjoint_from Store.fields cells_size csize];lia]. }
      assert (whole : stk psegsAUS m3 lo (bv_unsigned sp)).
      { eapply stk_merge; [exact stack3| |unfold q;lia].
        lazymatch type of saved3 with rw_cells _ _ _ ?cs =>
          replace (bv_unsigned sp) with (q+Z.of_nat (cells_size cs)) by (change (q+176=bv_unsigned sp);unfold q;lia) end.
        eapply stk_of_rw_cells;exact saved3. }
      assert (post3 : post D sp tp L R lb lbl fk (fun _=>False) lo m st2 d2 m3 (kp::ks::lbl) fc3 B R2).
      { eapply (Copy.written resv) with (fresh:=kp); [exact entry|exact cpx| |lia|exact changes|exact wm|exact inv3|exact whole|exact flags3|].
        - exists [GzCallAU.to_ablockS ks];exact perm.
        - intros x off;rewrite addr2,size2 in off;cbn [outside] in *;unfold q,n,zlength in *;lia. }
      pose proof (GzipPrintExecuteAU.output_cells m3 dest path n garbage ltac:(unfold n,zlength;lia) output) as output3.
      replace (ret_pc (wz (AddrAUS.f_gz_open+0x43c))) with (wz (AddrAUS.f_gz_open+0x43c)) by (apply bv_eq;vm_compute;reflexivity).
      apply evtF_done. unfold copied. fold n q. exists ks,kp,p,dest,d1,j0,jj,j48,j68,j104,j124,j136,l0,m3,F3,fc3,w0,w1,w2,a1,a2,a3,a4,a5,a6,a7,w3,w4,w5,w6.
      unfold returned_regs. replace (n-1) with (zlength path) by (unfold n,zlength;lia).
      repeat (split; [first [reflexivity|assumption]|]);exact fkeep.
Qed.
End Copied.
