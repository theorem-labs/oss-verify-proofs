(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLookBufferFields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzOpenSA GzCallInstSA GzDpostSeqA GzCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzLookWalkPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require LookScratchMemoryA LookFieldMemoryA LookAllocatorClearA.
Import ListNotations.
Open Scope Z_scope.
Module C := GzCallInstSA.
Module Walk := GzLookWalkPfA.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module AB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Fields.
  Context {rc : runConstT} (resv : list (Z * Z)).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation pre := (@GzOpenSA.cpreA rc (H.AHEAP AI)
    C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA
    C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA (fun L => H.aresv_ok L resv)).
  #[local] Abbreviation post := (@GzOpenSA.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
  #[local] Abbreviation pin := (GzCallA.gz_locale_pinA psegsAS AciLocaleSA.LOCP_SA).

  Local Lemma window lb lbl fk lo sp p self W :
    In (GzCallA.to_ablockS self) (GzCallA.gz_blocksA lb lbl fk) -> LibBlkMapA.ab3_addr self=p ->
    248<=LibBlkMapA.ab3_size self ->
    Forall (fun iv => (lo<=fst iv /\ snd iv<=sp) \/ (p<=fst iv /\ snd iv<=p+248)) W ->
    GzDpostSeqA.gz_wfx_okA (GzCallA.gz_blocksA lb lbl fk) lo sp (fun x=>p<=x<p+248) W.
  Proof.
    intros listed base cap limits. eapply Forall_impl;[|exact limits].
    intros [a b] [stack|[lower upper]];cbn [fst snd] in *;[left;exact stack|].
    right;split;[exists self;split;[exact listed|lia]|intros;lia].
  Qed.

   
  Lemma failed D T L R st d lb lbl fk caller sp gp tp fc lo B self p g i o m ra s2 s4 s9 s11 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F
      ret x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 :
    let frame := Walk.glk_savedA x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 ret in
    96<=D -> pre D T L R m st d lb lbl fk caller sp tp fc lo B -> pin m tp ->
    In (GzCallA.to_ablockS self) (GzCallA.gz_blocksA lb lbl fk) -> LibBlkMapA.ab3_addr self=p ->
    248<=LibBlkMapA.ab3_size self -> Walk.glk_st_preA p m R (bv_unsigned sp) lo frame ->
    rw_cells psegsAS m (p+48) [C8 (wz i)] -> GzipLookBufferFields.fields psegsAS m p g ->
    0<=i<2^64 -> 0<=o<2^64 -> i=0 \/ o=0 ->
    evtF psegsAS R (fun state => exists m',
      state=Walk.glk_msA AddrAS.f___interceptor_trampoline_free p s2 (wz (p+48)) (wz (p+56)) (wz (p+44)) (wz (shadow_of p+5)) (wz (shadow_of p+6)) (wz (shadow_of p+7)) (wz (shadow_of p+5)) s11
        (wz (AddrAS.f_gz_look+672)) gp tp t0 t1 t2 (wz o) (wz i) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m' (bv_unsigned sp)
      /\ post D sp tp L R lb lbl fk (fun a=>p<=a<p+248) lo m st d m' lbl fc B R
      /\ pre D T L R m' st d lb lbl fk caller sp tp fc lo B /\ pin m' tp
      /\ Walk.glk_st_preA p m' R (bv_unsigned sp) lo frame
      /\ munch [(p+56,p+64)] m m' /\ wmono psegsAS m m'
      /\ rw_cells psegsAS m' (p+56) [C8 (wz o)] /\ rw_cells psegsAS m' (p+48) [C8 (wz i)])
      (Walk.glk_msA (AddrAS.f_gz_look+456) p s2 (wz (p+48)) s4 (wz (p+44)) (wz (shadow_of p+5)) (wz (shadow_of p+6)) s9 (wz (shadow_of p+5)) s11
        ra gp tp t0 t1 t2 (wz o) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m (bv_unsigned sp)).
  Proof.
    intros frame depth start pinned listed base cap raw ptr (old & ni & z1 & z2 & z3 & out & _) ir or null.
    eapply evtF_mono.
    { eapply Walk.gz_look_malloc2_ret_null_walkA;[exact raw|exact out|exact ptr|exact ir|exact or|exact null]. }
    intros state (m' & -> & output & mu & saved).
    destruct (LookScratchMemoryA.rejoin resv D T L R m st d lb lbl fk caller sp tp fc lo B self p frame m' _ depth
      eq_refl start pinned listed base cap raw mu
      (window lb lbl fk lo (bv_unsigned sp) p self [(p+56,p+64)] listed base cap ltac:(constructor;[right;cbn [fst snd];lia|constructor])) saved)
      as (step & ready & loc & raw2).
    pose proof saved as (_ & _ & _ & wm).
    exists m'. refine (conj eq_refl (conj step (conj ready (conj loc (conj raw2 (conj mu (conj wm (conj output _)))))))).
    eapply rw_cells_transport;[exact ptr|exact mu|exact wm|change ((p+48+8<=p+56 \/ p+64<=p+48) /\ True);lia].
  Qed.

   
  Lemma granted D T L R st d lb lbl fk caller sp gp tp fc lo B self p g i o m ra s2 s4 s9 s11 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F
      ret x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 :
    let frame := Walk.glk_savedA x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 ret in let q:=bv_unsigned sp-96 in
    96+2224<=D -> pre D T L R m st d lb lbl fk caller sp tp fc lo B -> pin m tp ->
    In (GzCallA.to_ablockS self) (GzCallA.gz_blocksA lb lbl fk) -> LibBlkMapA.ab3_addr self=p ->
    248<=LibBlkMapA.ab3_size self -> Walk.glk_st_preA p m R (bv_unsigned sp) lo frame ->
    rw_cells psegsAS m (p+48) [C8 (wz i)] -> GzipLookBufferFields.fields psegsAS m p g ->
    0<=gz_want g<2^31 -> 0<i<2^64 -> 0<o<2^64 ->
    evtF psegsAS R (fun state => exists r0 r1 r2 v4 v5 v6 v7 r3 r4 r5 r6 m',
      state=Walk.glk_msA AddrAS.f_inflateInit2_ p s2 (wz (p+48)) (wz (p+56)) (wz (p+44)) (wz (shadow_of p+5)) (wz (shadow_of p+6)) (wz (shadow_of p+7)) (wz (shadow_of p+5)) s11 (wz (AddrAS.f_gz_look+608)) gp tp r0 r1 r2
        (wz (p+136)) (wz 31) (wz AddrAS.d_gzread____str__7) (wz 112) v4 v5 v6 v7 r3 r4 r5 r6 F fc m' (bv_unsigned sp)
      /\ post D sp tp L R lb lbl fk (fun a=>p<=a<p+248) lo m st d m' lbl fc B R
      /\ pre D T L R m' st d lb lbl fk caller sp tp fc lo B /\ pin m' tp
      /\ Walk.glk_st_preA p m' R (bv_unsigned sp) lo frame
      /\ munch [(q-2224,q);(p+200,p+224);(p+56,p+64);(p+40,p+44);(p+144,p+148);(p+136,p+144)] m m' /\ wmono psegsAS m m'
      /\ rw_cells psegsAS m' (p+56) [C8 (wz o)] /\ rw_cells psegsAS m' (p+40) [C4 (wz (gz_want g))]
      /\ rw_cells psegsAS m' (p+144) [C4 (wz 0)] /\ rw_cells psegsAS m' (p+136) [C8 (wz 0)]
      /\ rw_cells psegsAS m' (p+200) [C8 (wz 0)] /\ rw_cells psegsAS m' (p+208) [C8 (wz 0)]
      /\ rw_cells psegsAS m' (p+216) [C8 (wz 0)])
      (Walk.glk_msA (AddrAS.f_gz_look+456) p s2 (wz (p+48)) s4 (wz (p+44)) (wz (shadow_of p+5)) (wz (shadow_of p+6)) s9 (wz (shadow_of p+5)) s11
        ra gp tp t0 t1 t2 (wz o) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m (bv_unsigned sp)).
  Proof.
    intros frame q depth start pinned listed base cap raw ptr (old & ni & z1 & z2 & z3 & out & want & size & avail & input & aZ & fZ & oZ) range ir or.
    eapply evtF_cut.
    { eapply Walk.gz_look_malloc2_ret_ok_walkA;[exact raw|exact out|exact ptr|exact want|exact size|exact avail|exact input|exact range|exact ir|exact or]. }
    intros state (m1 & -> & output & size1 &  avail1 & input1 & changed & saved).
    assert (bounds : forall W, Forall (fun iv=> (lo<=fst iv /\ snd iv<=bv_unsigned sp) \/ (p<=fst iv /\ snd iv<=p+248)) W ->
      GzDpostSeqA.gz_wfx_okA (GzCallA.gz_blocksA lb lbl fk) lo (bv_unsigned sp) (fun x=>p<=x<p+248) W).
    { intros W h;exact (window lb lbl fk _ _ _ self W listed base cap h). }
    destruct (LookScratchMemoryA.rejoin resv D T L R m st d lb lbl fk caller sp tp fc lo B self p frame m1 _ ltac:(lia)
      eq_refl start pinned listed base cap raw changed
      (bounds [(p+56,p+64);(p+40,p+44);(p+144,p+148);(p+136,p+144)] ltac:(repeat (constructor;[right;cbn [fst snd];lia|]);constructor)) saved) as (step & ready & loc & raw2).
    pose proof saved as (frame1 & _ & _ & wm1).
    pose proof raw2 as ((aligned & _) & _).
    eapply evtF_mono.
    { eapply (LookAllocatorClearA.run resv D T L R st d lb lbl fk caller sp gp tp fc lo B self p frame m1);
        first [exact depth|reflexivity|exact ready|exact listed|exact base|exact cap|exact aligned|exact frame1]. }
    intros state2 (r0 & r1 & r2 & v4 & v5 & v6 & v7 & r3 & r4 & r5 & r6 & m2 & -> & zero & writes & saved2).
    pose proof start as [(_ & _ & _ & _ & _ & sys & _) _].
    destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
    destruct (LookScratchMemoryA.rejoin resv D T L R m1 st d lb lbl fk caller sp tp fc lo B self p frame m2 _ ltac:(lia)
      eq_refl ready loc listed base cap raw2 writes
      (bounds [(bv_unsigned sp-96-2224,bv_unsigned sp-96);(p+200,p+224)] ltac:(constructor;[left;cbn [fst snd];lia|constructor;[right;cbn [fst snd];lia|constructor]])) saved2) as (step2 & ready2 & loc2 & raw3).
    exists r0,r1,r2,v4,v5,v6,v7,r3,r4,r5,r6,m2. split;[reflexivity|]. split.
    - eapply LookFieldMemoryA.combine;[exact step|exact step2|tauto].
    - split;[exact ready2|]. split;[exact loc2|]. split;[exact raw3|]. split.
      + eapply munch_trans;[eapply munch_weaken;[|exact changed]|eapply munch_weaken;[|exact writes]];
          intros a W;change (outside [(q-2224,q);(p+200,p+224);(p+56,p+64);(p+40,p+44);(p+144,p+148);(p+136,p+144)] a) in W;cbn [outside fst snd] in W |- *;intuition.
      + pose proof saved2 as (_ & _ & _ & wm2). split;[exact (wmono_trans psegsAS _ _ _ wm1 wm2)|].
        pose proof (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ (proj1 (proj1 start)) listed) as (_ & _ & high).
        change (LibBlkMapA.ab3_addr self+LibBlkMapA.ab3_size self<=ATOP) in high.
        pose proof start as [(_ & _ & _ & _ & _ & _ & _ & _ & page & _) _]. change (ATOP+4096<=lo) in page.
        assert (carry : forall a cs, a+Z.of_nat (cells_size cs)<=p+200 -> p<=a ->
            rw_cells psegsAS m1 a cs -> rw_cells psegsAS m2 a cs).
        { intros a cs upper lower cells. eapply rw_cells_transport;[exact cells|exact writes|exact wm2|].
          cbn [disjoint_from];lia. }
        split;[apply carry;[change (p+56+8<=p+200);lia|lia|exact output]|].
        split;[apply carry;[change (p+40+4<=p+200);lia|lia|exact size1]|].
        split;[apply carry;[change (p+144+4<=p+200);lia|lia|exact avail1]|].
        split;[apply carry;[change (p+136+8<=p+200);lia|lia|exact input1]|].
        split;[replace (p+200) with ((p+200)+0) at 1 by ring;exact (GzqRepCellsP.rw_cells_slice psegsAS m2 (p+200) _ 0 1 zero)|].
        split;[replace (p+208) with ((p+200)+8) by ring;exact (GzqRepCellsP.rw_cells_slice psegsAS m2 (p+200) _ 1 1 zero)|].
        replace (p+216) with ((p+200)+16) by ring;exact (GzqRepCellsP.rw_cells_slice psegsAS m2 (p+200) _ 2 1 zero).
  Qed.
End Fields.
