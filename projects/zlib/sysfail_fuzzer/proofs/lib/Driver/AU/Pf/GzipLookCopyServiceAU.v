(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzErrorS StrError ZHooksS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA StackA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostMonoAU GzCallAU GzCallInstSAU GzDpostSeqAU GzReadSAUW2 GzRepsCAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AciLocaleSAU AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookAvailEntryAU GzipAvailStartAU GzipLookAvailInvokeAU LookExistingAU GzipReadModeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LocPin0InstSAU ShadowA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module W := GzReadSAUW2.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation image := psegsAUS.
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation wz := (Z_to_bv 64).
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation pin := (GzipRuntimePinAU.pin image loc).
Local Notation ticks := GzReadP.GZAVAIL_TICKS_S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.

Local Notation frame_size:=GzipLookAvailInvokeAU.frame_size.
Local Notation window d lib p g := (fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.no_buf a).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookHeaderAU GzipLookCopyDataAU GzipLookCopyAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookCopyFrameAU GzipLookReturnBudgetAU.
Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc image heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookReturnedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Pf.GzqRepCellsP.

Definition copied {Context:Type} (resource:(word->option byte)->Context->Prop) (ghost:Context)
    D L R m d lb lib fk ra sp gp tp lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 h dx sx Rx last :=
  exists mx libx src dst oldptr old fr' fc',
    post D sp tp L R lb lib fk (window d lib p g) lo m sx dx mx libx fc' B Rx /\
    GzCallAU.gz_lkeepA d dx lib libx /\ GzStateBlkA.gz_in_heapA (table dx libx) h (lb++libx) /\
    W.rd_hpostW2A gd gi snd p (0,h) mx (table dx libx) /\ W.blk_mkeepA g h (table d lib) (table dx libx) /\ resource mx ghost /\
    Z.of_nat (length old)=2*gz_size h /\
    GzipLookCopyDataAU.buffers mx Rx p (gz_avail_in h) src dst oldptr (GzStateP.zbytes (GzReadM.gz_in_bytes h)) old /\
    GzipLookCopyFrameAU.result mx p dst (gz_avail_in h) (bv_unsigned sp) lo (GzStateP.zbytes (GzReadM.gz_in_bytes h)) old ra gp tp
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr' fc' last.

Theorem run {Context:Type} (resource:(word->option byte)->Context->Prop) (ghost:Context)
    D T L R m st d lb lib fk ra sp gp tp fc lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 h dx sx Rx pad v4 v7 v8 cur9 cur10 cur11
    u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fr' fc' mx libx :
  let pending:=gz_junk g=?0 in let top:=bv_unsigned sp in
  let ms:=GzLookWalkPfAU.glk_msAU (AddrAUS.f_gz_look+GzipLookAvailInvokeAU.site pending) p (wz (p+64)) (wz (p+68))
    v4 (wz (shadow_of p+8)) v7 v8 cur9 cur10 cur11 (GzipLookAvailInvokeAU.link pending) gp tp u0 u1 u2 (wz 0)
    b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fr' fc' mx top in
  frame_size+4096<=D -> pre D T L R m st d lb lib fk ra sp tp fc lo B ->
  gz_junk g<>0 -> gz_have h=0 -> 0<gz_avail_in h -> (3<gz_avail_in h \/ gz_again h=0) -> GzipLookHeaderAU.recognised h=false ->
  (frame_size=96 -> cur11=s11) ->
  rw_cells image mx (top-frame_size) (GzipLookAvailEntryAU.restore pad s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  post D sp tp L R lb lib fk (window d lib p g) lo m sx dx mx libx fc' B Rx ->
  GzCallAU.gz_lkeepA d dx lib libx -> GzStateBlkA.gz_in_heapA (table dx libx) h (lb++libx) ->
  W.rd_hpostW2A gd gi snd p (0,h) mx (table dx libx) -> W.blk_mkeepA g h (table d lib) (table dx libx) -> resource mx ghost ->
  evtF image Rx (copied resource ghost D L R m d lb lib fk ra sp gp tp lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 h dx sx Rx) ms.
Proof.
  intros pending top ms width pre0 junk no_out available sniff raw kept11 saved parent kept live repr map res.
  set (q:=top-frame_size). unfold ms,pending.
  destruct (GzipLookReturnBudgetAU.return_frame_budget resv D T L R m st d lb lib fk ra sp tp fc lo B p g sx dx mx libx fc' Rx _ ltac:(lia) pre0 parent saved) as [foot mid].
  pose proof pre0 as [(_ & _ & _ & _ & bound & sys & _ & _ & page & _ & _ & _ & _ & _ & oldfp & _)
    (_ & _ & _ & _ & bcap & _ & _ & _ & _ & _ & _ & upper & _)].
  change (ATOP+4096<=lo) in page. pose proof (@ATOP_lo rc).
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & depth). fold top in depth,upper,bound.
  pose proof (proj1 parent) as (fpk & _ & _ & _ & heap1 & _ & _ & _ & _ & _ & _ & rt & _ & sh0 & shw).
  pose proof repr as [[physical rh] _]. change (GzReadM.gz_rhinv h) in rh.
  destruct (GzipLookReturnedAU.fields L Rx mx (ModelA.psa_m sx) (DState.d_blocks dx) lb libx fk p h heap1 physical rh) as (block & fp & cap & mode & ain & again).
  destruct (GzipLookCopyDataAU.extract_extent L Rx mx (ModelA.psa_m sx) (DState.d_blocks dx) lb libx fk p h heap1 physical live rh no_out available)
    as (src & dst & oldptr & old & data & oldlen).
  assert (start:AddrAUS.img_hi<=p /\ rw_cells image mx p [C4 (wz (gz_have h))]).
  { destruct physical as (pa & ma & ia & oa & nx & zs & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2 &
      (obj & lookup & addr & fits) & cells & _).
    assert (listed:In (GzCallAU.to_ablockS obj) (GzCallAU.gz_blocksA lb libx fk)).
    { apply in_or_app;left;apply in_map,in_or_app;right;eapply LibBlkMapA.bmapA_In;exact lookup. }
    pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ heap1 listed) as base_low;change (AddrAUS.img_hi<=LibBlkMapA.ab3_addr obj) in base_low;rewrite addr in base_low.
    split;[exact base_low|]. pose proof (GzqRepCellsP.rw_cells_slice image mx p _ 0 1 cells) as have;change (rw_cells image mx (p+0) [C4 (wz (gz_have h))]) in have;now rewrite Z.add_0_r in have. }
  destruct (GzDpostSeqAU.gz_fp0A_fpkA AddrAUS.img_lo AddrAUS.img_hi L R Rx lo ltac:(apply Z.leb_le;reflexivity)
    ltac:(apply Z.leb_le;reflexivity) ltac:(lia) fpk oldfp) as (stackfp & _).
  assert (child:rng Rx (q-4096) 4096) by (eapply rng_sub;[exact stackfp|unfold q,frame_size in *;lia|unfold q,frame_size in *;lia]).
  assert (clean:stk_shz0 image mx q 4096).
  { apply (proj1 (GzDpostSeqAU.shok_sub image mx (top-D) D (q-4096) 4096 (conj sh0 shw) ltac:(lia) ltac:(unfold q,frame_size in *;lia) ltac:(lia) ltac:(unfold q,frame_size in *;lia))). }
  assert (ready:GzLookWalkPfAU.glk_rd_preAU p mx Rx top) by exact (conj block (conj foot fp)).
  assert (apart:p+248<=top-frame_size \/ top<=p) by (left;unfold frame_size in *;lia).
  pose proof (GzipLookCopyDataAU.size_positive _ _ _ _ _ _ _ _ _ data) as value.
  rewrite (proj2 (Z.eqb_neq _ _) junk).
  eapply evtF_cut;[eapply GzLookWalkPfAU.gz_look_avail_ret_sniff_walkAU with (a0:=wz 0);[exact ready|exact ain|exact again|lia]|].
  intros sniffing (tmp & ->);eapply evtF_cut.
  - eapply GzipLookHeaderAU.decide;[exact heap1|exact physical|exact rh|exact available|exact ready].
  - intros decided header;rewrite raw in header. eapply evtF_mono.
    + eapply GzipLookCopyFrameAU.call_frame with (m:=mx)(p:=p)(n:=gz_avail_in h)(dst:=dst)(old:=old)(top:=top)(lo:=lo)
          (ra:=ra)(s0:=s0)(s1:=s1)(s2:=s2)(s3:=s3)(s4:=s4)(s5:=s5)(s6:=s6)(s7:=s7)(s8:=s8)(s9:=s9)(s10:=s10)(s11:=s11)
          (current11:=cur11)(c8:=v8)(c9:=cur9)(pad:=pad)(oldptr:=oldptr)(src:=src)(hv:=gz_have h)(hw:=gz_how h).
      all:try exact header.
      all:
        first [exact header|exact data|exact (proj1 start)|exact (proj2 start)|assumption|exact (proj1 rt)|
          exact (conj block (conj mid (conj apart fp)))|unfold q,frame_size in *;lia].
    + intros last copied_;do 8 eexists;exact (conj parent (conj kept (conj live (conj repr (conj map (conj res (conj oldlen (conj data copied_)))))))).
Qed.
End Caller.
