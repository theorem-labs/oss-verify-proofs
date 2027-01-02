(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Frame Cells Tac Walk ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadLfrS GzReadM GzReadRun ZHooksS DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLookAllocU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFrameAU GzipLookInitBuffersAU GzLookWalkPfAU LookAllocationAU LookCleanupAU LookReleasedMemoryAU
  LookBufferReleaseAU LookMallocReturnAU LookFieldMemoryAU BufferContractAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameAU. Module Release:=LookBufferReleaseAU. Module W:=GzLookWalkPfAU.
Module EK:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Module C:=GzCallInstSAU. Module AB:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64). Local Notation k:=GzipLookInitBuffersAU.frame_size.
Local Notation out_site:=(AddrAUS.f_gz_look+676+20).
Local Notation in_site:=(AddrAUS.f_gz_look+676+36).
Local Notation error_site:=(AddrAUS.f_gz_look+676+100).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation tab d lib:=(bmapA (DState.d_blocks d) lib).
Local Notation pin:=(GzCallAU.gz_locale_pinA img AciLocaleSAU.LOCP_SAU).
Local Notation done b d:=(Release.after (Some b) d). Local Notation labels b d lib:=(Release.labels (Some b) d lib).

Theorem run {rc:runConstT} resv D T L R m st d lb lib fk caller sp gp tp fc lo B p self id g bi bo i o ni no want
    (pad:list byte) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 (s11:word) kept fr t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q :
  let top:=bv_unsigned sp in let saved:=W.glk_savedAU pad s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 caller in
  let d1:=done bo d in let lib1:=labels bo d lib in let d2:=done bi d1 in let lib2:=labels bi d1 lib1 in
  let lift:=ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 in
  k+AB.AFREE_STACK<=D -> Z.of_nat (cells_size saved)=k ->
  F.pre resv D T L R m st d lb lib fk caller sp tp fc lo B -> pin m tp ->
  tab d lib id=Some self -> ab3_addr self=p -> 248<=ab3_size self -> bi<>id -> bo<>id -> bi<>bo ->
  Release.pointer (Some bi) d lib i ni -> Release.pointer (Some bo) d lib o no ->
  W.glk_st_preAU p m R top lo saved -> rw_cells img m (p+48) [C8 (wz i)] -> rw_cells img m (p+40) [C4 (wz want)] ->
  GzReadRun.gz_msgok g -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  (forall st2 R2 m2 v0 v1 v2 c3 c4 c5 c6 c7 v3 v4 v5 v6,
     F.post D sp tp L R lb lib fk (fun a=>i<=a<i+ni \/ o<=a<o+no \/ p<=a<p+248) lo m st2 d2 m2 lib2 fc B R2 ->
     F.pre resv D T L R2 m2 st2 d2 lb lib2 fk caller sp tp fc lo B -> pin m2 tp -> tab d2 lib2 id=Some self ->
     W.glk_st_preAU p m2 R2 top lo saved -> rw_cells img m2 (p+40) [C4 (wz 0)] ->
     (forall a cs,p<=a -> a+Z.of_nat (cells_size cs)<=p+248 -> a+Z.of_nat (cells_size cs)<=p+40 \/ p+44<=a ->
        rw_cells img m a cs -> rw_cells img m2 a cs) ->
     impl R2 (lift (LookCleanupAU.report g) d2) st2 Q
        (W.glk_msAU AddrAUS.f_gz_error p (wz (p+40)) (wz (p+48)) (wz (p+56)) (wz (p+44)) kept (wz (shadow_of p+5)) (wz (shadow_of p+6)) (wz (shadow_of p+7)) (wz (shadow_of p+5))
          (wz error_site) gp tp v0 v1 v2 (wz p) (wz (-4)) (wz AddrAUS.d_gzread____str__5) c3 c4 c5 c6 c7 v3 v4 v5 v6 fr fc m2 top)) ->
  impl R (lift (fun hk=>LookCleanupAU.cleanup g (Some bi) (Some bo) hk) d) st Q
     (W.glk_msAU AddrAUS.f___interceptor_trampoline_free p (wz (p+40)) (wz (p+48)) (wz (p+56)) (wz (p+44))
          kept (wz (shadow_of p+5)) (wz (shadow_of p+6)) (wz (shadow_of p+7)) (wz (shadow_of p+5)) (wz out_site) gp tp t0 t1 t2 (wz o) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros top saved d1 lib1 d2 lib2 lift depth width pre locale mapped addr cap iself oself different input output frame ci cw msg wf cont.
  pose proof pre as [(heap & relation & unique & _ & upper & sys & _ & _ & floor & _)
      (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & rows & _)].
  assert (member:In (GzCallAU.to_ablockS self) (GzCallAU.gz_blocksA lb lib fk)) by
    (apply in_or_app;left;apply in_map;apply in_or_app;right;eapply bmapA_In;exact mapped).
  pose proof (C.gzc_aheap_below_lawA AInstanceFSAU.AI_SA _ _ _ _ _ _ heap member) as (positive & _ & high).
  change (0<=ab3_addr self) in positive;change (ab3_addr self+ab3_size self<=ATOP) in high.
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  assert (unwind:bv_unsigned (wz p)<=top-k) by (rewrite unsigned_lit;unfold k,top;unfold k,AB.AFREE_STACK in depth;change (ATOP+4096<=lo) in floor;pose proof (@ATOP_hi rc);lia).
  assert (outrow:In [AB.AFREE_PC;out_site] (AB.al_U L)).
  { apply (ArmStmtSAU.atraces_inA L _ rows);unfold ArmStmtSAU.ATRACES_A;repeat first [left;reflexivity|right]. }
  assert (inrow:In [AB.AFREE_PC;in_site] (AB.al_U L)).
  { apply (ArmStmtSAU.atraces_inA L _ rows);unfold ArmStmtSAU.ATRACES_A;repeat first [left;reflexivity|right]. }
  assert (total:GzLookAllocU.tot (LookCleanupAU.report g (ZHooksS.hooksS ZHooksD.G0)))
    by (apply GzLookAllocU.tot_bind;[now apply GzLookAllocU.tot_error_mem|intros;apply GzLookAllocU.tot_ret]).
  assert (framed:GzReadLfrS.lf (LookCleanupAU.report g (ZHooksS.hooksS ZHooksD.G0)))
    by (apply GzReadLfrS.lf_bind;[apply GzReadLfrS.error_h_lf|intros;apply GzReadLfrS.lf_ret]).
  assert (smaller:k<=D) by (unfold AB.AFREE_STACK in depth;lia).
  unfold LookCleanupAU.cleanup;apply (LookAllocationAU.sequence resv (fun hk=>GzReadM.gz_free_opt hk (Some bo))
       (fun _ hk=>ZIface.sbind (GzReadM.gz_free_opt hk (Some bi)) (fun _=>LookCleanupAU.report g hk)));
     [apply GzLookAllocU.tot_free_opt|intros;apply GzLookAllocU.tot_bind;[apply GzLookAllocU.tot_free_opt|intros;exact total]|
      intros;apply GzReadLfrS.lf_bind;[apply GzReadLfrS.free_opt_lf|intros;exact framed]|exact wf|].
  eapply EK.implMDA_mono.
  - exact (Release.release resv (Some bo) o no D T out_site k saved caller sp gp tp t0 t1 t2 (wz p) (wz (p+136)) a1 a2 a3 a4 a5 a6 a7
        (wz (p+40)) (wz (p+48)) (wz (p+56)) (wz (p+44)) (wz SHB) kept (wz (shadow_of p+5)) (wz (shadow_of p+6)) (wz (shadow_of p+7)) (wz (shadow_of p+5)) t3 t4 t5 t6 fr fc
        L R m st d lb lib fk lo B ltac:(unfold k;lia) eq_refl depth width ltac:(vm_compute;split;discriminate || reflexivity)
        ltac:(vm_compute;discriminate) outrow unwind pre output (proj1 (proj1 (proj2 frame)))).
  - intros result st1 R1 ms1 (-> & v0 & v1 & v2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & v3 & v4 & v5 & v6 & m1 & -> & cp1 & saved1).
    cbn [fst snd]. destruct (LookReleasedMemoryAU.resume resv D T L R R1 st st1 d lb lib fk caller sp tp fc lo B p id self
       (Some bo) o no m m1 saved smaller pre locale mapped addr cap ltac:(congruence) output frame cp1 saved1)
       as (pre1 & locale1 & self1 & frame1 & keep1).
    assert (input1:Release.pointer (Some bi) d1 lib1 i ni).
    { destruct input as [pid hit];exists pid;unfold d1,lib1;cbn [Release.after Release.labels DState.d_blocks DState.sd_blocks].
      now rewrite (bmapA_rem bo (DState.d_blocks d) lib bi unique different relation). }
    apply (LookAllocationAU.sequence resv (fun hk=>GzReadM.gz_free_opt hk (Some bi)) (fun _ hk=>LookCleanupAU.report g hk));
      [apply GzLookAllocU.tot_free_opt|intros;exact total|intros;exact framed|exact wf|].
    apply BufferContractAU.implMDA_prefix37.
    assert (even:ret_pc (wz out_site)=wz out_site) by (apply bv_eq;reflexivity). rewrite even.
    eapply evtF_mono.
    { destruct frame1 as (block & (_ & _ & _ & _ & foot) & _ & owned).
      eapply W.gz_look_free_out_ret_walkAU with (iw:=wz i);
        first [exact (conj block (conj foot owned))|eapply keep1;[lia|change (p+48+8<=p+248);lia|exact ci]|exact (wz 0)]. }
    intros called ->. eapply EK.implMDA_mono.
    + exact (Release.release resv (Some bi) i ni D T in_site k saved caller sp gp tp v0 v1 v2 (wz p) (wz (p+136)) b1 b2 b3 b4 b5 b6 b7
        (wz (p+40)) (wz (p+48)) (wz (p+56)) (wz (p+44)) (wz SHB) kept (wz (shadow_of p+5)) (wz (shadow_of p+6)) (wz (shadow_of p+7)) (wz (shadow_of p+5)) v3 v4 v5 v6 fr fc
        L R1 m1 st1 d1 lb lib1 fk lo B ltac:(unfold k;lia) eq_refl depth width ltac:(vm_compute;split;discriminate || reflexivity)
        ltac:(vm_compute;discriminate) inrow unwind pre1 input1 saved1).
    + intros result st2 R2 ms2 (-> & h0 & h1 & h2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & h3 & h4 & h5 & h6 & m2 & -> & cp2 & saved2).
      cbn [fst snd]. destruct (LookReleasedMemoryAU.resume resv D T L R1 R2 st1 st2 d1 lb lib1 fk caller sp tp fc lo B p id self
        (Some bi) i ni m1 m2 saved smaller pre1 locale1 self1 addr cap ltac:(congruence) input1 frame1 cp2 saved2)
        as (pre2 & locale2 & self2 & frame2 & keep2).
      apply BufferContractAU.implMDA_prefix37.
      assert (even':ret_pc (wz in_site)=wz in_site) by (apply bv_eq;reflexivity). rewrite even'.
      eapply evtF_mono.
      { eapply W.gz_look_free_in_ret_walkAU with (sz:=want);first [exact frame2|
            apply keep2;[lia|change (p+40+4<=p+248);lia|apply keep1;[lia|change (p+40+4<=p+248);lia|exact cw]]|exact (wz 0)]. }
      intros last (mf & -> & cleared & store & sf).
      assert (member2:In (GzCallAU.to_ablockS self) (GzCallAU.gz_blocksA lb lib2 fk)) by
        (apply in_or_app;left;apply in_map;apply in_or_app;right;eapply bmapA_In;exact self2).
      assert (allstores:munch [(p,p+248)] m2 mf) by (eapply munch_weaken;[|exact store];intros a [off _];split;[intros inside;apply off;lia|exact I]).
      destruct sf as (saved3 & valid & stack & mono).
      destruct (LookFieldMemoryAU.store resv D T L R2 m2 st2 d2 lb lib2 fk caller sp tp fc lo B self p mf
        ltac:(unfold k in smaller;lia) pre2 locale2 member2 addr cap allstores mono valid) as (cp3 & pre3 & locale3).
      apply cont;[|exact pre3|exact locale3|exact self2| |exact cleared|].
      * eapply LookFieldMemoryAU.combine with (X1:=fun a=>o<=a<o+no \/ i<=a<i+ni);[|exact cp3|intros a [old|in_handle];tauto].
        eapply LookFieldMemoryAU.combine;[exact cp1|exact cp2|intros a alternatives;cbv [Release.window] in alternatives;tauto].
      * destruct frame2 as ((al & extent & live) & (_ & _ & _ & geometry & foot) & apart & covered).
        destruct (LookMallocReturnAU.block _ _ _ _ mf self p (proj1 (proj1 pre3)) member2 addr cap live al) as [block _].
        exact (conj block (conj (conj saved3 (conj stack (conj valid (conj geometry foot)))) (conj apart covered))).
      * intros a cs low limit outside_window rw.
        eapply rw_cells_transport;[apply keep2;[exact low|exact limit|now apply keep1]|exact store|exact mono|].
        cbn [disjoint_from];intuition lia.
Qed.
