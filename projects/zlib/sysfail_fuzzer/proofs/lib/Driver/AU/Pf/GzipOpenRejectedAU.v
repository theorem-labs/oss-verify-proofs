(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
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
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := AMalloc_iface.
Module Init := GzipOpenInitializeAU.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Rejected.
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
#[local] Abbreviation site := (AddrAUS.f_gz_open+0x5b0).
Local Abbreviation reg r ix := (LinuxProcessSemantics.Riscv.Sem.reg_get r (Z_to_bv 5 ix)).

Lemma epilogue R (Q : machine_state -> Prop) (m : word -> option byte) bytes sp
  (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 link gp tp t0 t1 t2 y0 y1 a0 a1 a2 a3 a4 a5 a6 a7
      y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 t3 t4 t5 t6 : word) F fc :
  AddrAUS.img_hi<=sp-176 -> sp<=2^47 ->
  rw_cells psegsAUS m (sp-176) (GzipOpenStateAU.saved bytes ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
  rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) -> rng R (sp-176) 176 ->
  Q (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7
        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR link (wz (sp-176)) gp tp t0 t1 t2 y0 y1 a0 a1 a2 a3 a4 a5 a6 a7
      y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 t3 t4 t5 t6) F (wz site) fc None m (seg_rom psegsAUS)).
Proof.
  intros bound top cells image stack done. unfold GzipOpenStateAU.saved in cells.
  do 16 zstep. replace (sp-176+176) with sp by ring. apply evtF_done;exact done.
Qed.

Lemma discard D T L R R1 m mx st st1 d d1 lb lbl fk ra sp gp tp fc lo B s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    F b fresh p r raw :
  let q := bv_unsigned sp-176 in
  176+ABase.AFREE_STACK<=D ->
  pre D T L R m st d lb lbl fk ra sp tp fc lo B -> pin m tp ->
  post D sp tp L R lb lbl fk (fun _=>False) lo m st1 d1 mx (fresh::lbl) fc B R1 ->
  DState.d_blocks d1=(b,(fst (fst fresh),248))::DState.d_blocks d ->
  DState.d_sched32 d1=DState.d_sched32 d -> DState.d_cfg d1=DState.d_cfg d ->
  DState.d_alloc_n d<=DState.d_alloc_n d1<2^31 ->
  LibBlkMapA.ab3_addr fresh=p -> LibBlkMapA.ab3_size fresh=248 ->
  GzipModeStartAU.releasing q gp tp p r -> bv_unsigned (reg r 8)<=q ->
  rw_cells psegsAUS mx q (GzipOpenStateAU.saved raw ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
  ImplA.implMDA R1 (GzipOpenFreeAU.model resv b (@None GzStateS.gzst) d1) st1
    (result D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R lb lbl fk lo B m d)
    (MS r F (wz (AddrAUS.f_gz_open+0x5ac)) fc None mx (seg_rom psegsAUS)).
Proof.
  intros q deep entry locale cp entries sched cfg tick addr size regs bound saved.
  destruct fresh as [[pid adr] sz]. cbn [LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd] in addr,size;subst adr sz.
  pose proof entry as [_ (_ & _ & even & _ & _ & _ & _ & positive & limit & _ & _ & _ & traces & _)].
  assert (listed : LibBlkMapA.bmapA (DState.d_blocks d1) ((pid,p,248)::lbl) b=Some (pid,p,248)).
  { rewrite entries. cbn [LibBlkMapA.bmapA]. now rewrite N.eqb_refl. }
  assert (room : 0< D) by (unfold ABase.AFREE_STACK in deep;lia).
  destruct (GzipOpenAfterAU.next resv D T D 0 L R R1 m st d lb lbl fk ra sp tp fc lo B st1 d1 mx
    ((pid,p,248)::lbl) fc ra entry locale cp ltac:(lia) even sched cfg ltac:(lia) ltac:(lia)) as [current _].
  destruct (GzipOpenReturnAU.ranges resv 176 D T L R R1 m st d lb lbl fk ra sp tp fc lo B
    ltac:(unfold ABase.AFREE_STACK in deep;lia) entry (proj1 (proj1 cp))) as (_ & _ & _ & image & _).
  assert (row : In [ABase.AFREE_PC;site] (ABase.al_U L)).
  { apply ArmStmtSAU.atraces_inA; [exact traces|]. vm_compute;tauto. }
  destruct regs as (link & u0 & u1 & u2 & z0 & z1 & c1 & c2 & c3 & c4 & c5 & c6 & c7 &
    z2 & z3 & z4 & z5 & z6 & z7 & z8 & z9 & z10 & z11 & u3 & u4 & u5 & u6 & ->).
  change (bv_unsigned z0<=q) in bound.
  apply GzipInitHeadAU.gziA_implMDA_prefix. zstep. apply evtF_done.
  pose proof (GzipOpenFreeAU.release resv (@None GzStateS.gzst) b D 0 site 176
    (GzipOpenStateAU.saved raw ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
    ra sp gp tp u0 u1 u2 z0 z1 c1 c2 c3 c4 c5 c6 c7 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11
    u3 u4 u5 u6 F fc L R1 mx st1 d1 lb ((pid,p,248)::lbl) fk lo B pid p 248
    ltac:(lia) eq_refl deep eq_refl ltac:(split;[apply Z.leb_le|apply Z.ltb_lt];reflexivity) ltac:(discriminate)
    row bound current listed saved) as released.
  unfold ImplA.implMDA in released |- *. eapply SysStepF.implF_epost_evtF; [exact released|].
  intros [v st2] R2 ms2. cbn [fst snd]. intros (-> & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 &
    t3 & t4 & t5 & t6 & m2 & -> & free & frame2).
  assert (origlist : LibBlkMapA.lremA b (DState.d_blocks d1) ((pid,p,248)::lbl)=lbl).
  { rewrite entries. cbn [LibBlkMapA.lremA]. now rewrite N.eqb_refl. }
  rewrite origlist in free.
  pose proof (GzipOpenAfterAU.temporary resv D T L R R1 R2 m st d lb lbl fk ra sp tp fc lo B
    st1 d1 mx (pid,p,248) fc st2 _ m2 fc ltac:(lia) entry cp free) as parent.
  assert (oldblocks : ZHooksD.blk_remove b (DState.d_blocks d1)=DState.d_blocks d).
  { rewrite entries. cbn [ZHooksD.blk_remove]. now rewrite N.eqb_refl. }
  destruct (GzipOpenReturnAU.ranges resv 176 D T L R R2 m st d lb lbl fk ra sp tp fc lo B
    ltac:(unfold ABase.AFREE_STACK in deep;lia) entry (proj1 (proj1 parent))) as (space & ceiling & floor & img & stack).
  replace (ret_pc (wz site)) with (wz site) by (apply bv_eq;vm_compute;reflexivity).
  eapply epilogue; first [eassumption|lia|idtac]. rewrite Z_to_bv_bv_unsigned.
  exists t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,m2,lbl,0,F,fc.
  split; [reflexivity|]. split; [exact parent|]. split.
  - intros x e hit. left. cbn [DState.d_blocks DState.sd_blocks]. now rewrite oldblocks.
  - split; [intros x e k hit keep map;exact (LibBlkMapA.bmapA_In _ _ _ _ map)|].
    exact (conj eq_refl (fun _ _=>eq_refl)).
Qed.

Lemma rejected D T L R R1 m mx st st1 d d1 lb lbl fk ra sp gp tp fc lo B s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    F b f path fd mode fresh p r raw :
  let q := bv_unsigned sp-176 in
  176+ABase.AFREE_STACK<=D -> 1<=T ->
  pre D T L R m st d lb lbl fk ra sp tp fc lo B -> pin m tp ->
  post D sp tp L R lb lbl fk (fun _=>False) lo m st1 d1 mx (fresh::lbl) fc B R1 ->
  d1 = DState.sd_alloc_n (DState.sd_t
        (DState.sd_blocks d ((b,(fst (fst fresh),248)) :: DState.d_blocks d))
        (GzMallocCalleeSAU.malloc_tA d (DslZlibS.zt_errno (DState.d_t d)))) (DslBytes.m32 (DState.d_alloc_n d+1)) ->
  LibBlkMapA.ab3_addr fresh=p -> LibBlkMapA.ab3_size fresh=248 ->
  GzStateS.gz_mode_of mode=None -> GzipModeStartAU.releasing q gp tp p r -> bv_unsigned (reg r 8)<=q ->
  rw_cells psegsAUS mx q (GzipOpenStateAU.saved raw ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
  ImplA.implMDA R1 (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
    (GzipOpenGrantedAU.after_state path fd mode (Some (b,f))) d1) st1
    (result D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R lb lbl fk lo B m d)
    (MS r F (wz (AddrAUS.f_gz_open+0x5ac)) fc None mx (seg_rom psegsAUS)).
Proof.
  intros q deep ticks entry locale cp state1 addr size refused regs bound saved.
  pose proof entry as [_ (_ & _ & _ & _ & _ & _ & _ & pos & limit & _)].
  assert (tick : DState.d_alloc_n d1=DState.d_alloc_n d+1).
  { rewrite state1. cbn [DState.d_alloc_n DState.sd_alloc_n]. rewrite DslBytes.m32_mod.
    apply Z.mod_small. unfold DslBytes.two32;lia. }
  assert (model : GzipOpenGrantedAU.after_state path fd mode (Some (b,f)) =
    (fun hk=>ZIface.sbind (ZHooksS.gh_free hk b) (fun _=>ZIface.sret (@None GzStateS.gzst)))).
  { unfold GzipOpenGrantedAU.after_state. now rewrite refused. }
  rewrite model. eapply discard with (fresh:=fresh) (p:=p) (raw:=raw);
    first [eassumption|solve [rewrite state1;reflexivity]|lia].
Qed.
End Rejected.
