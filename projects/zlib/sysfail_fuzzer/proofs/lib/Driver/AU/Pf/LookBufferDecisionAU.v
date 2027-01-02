(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLookBufferFields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzOpenSAU GzCallInstSAU GzDpostSeqAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzLookWalkPfAU GlobalShadowAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LookScratchMemoryAU LookFieldMemoryAU.
Import ListNotations.
Open Scope Z_scope.
Module C := GzCallInstSAU.
Module Walk := GzLookWalkPfAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module AB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Fields.
  Context {rc : runConstT} (resv : list (Z * Z)).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation pre := (@GzOpenSAU.cpreA rc (H.AHEAP AI)
    C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA
    C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L => H.aresv_ok L resv)).
  #[local] Abbreviation post := (@GzOpenSAU.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
  #[local] Abbreviation pin := (GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).

  Local Lemma window lb lbl fk lo sp p self W :
    In (GzCallAU.to_ablockS self) (GzCallAU.gz_blocksA lb lbl fk) -> LibBlkMapA.ab3_addr self=p ->
    248<=LibBlkMapA.ab3_size self ->
    Forall (fun iv => (lo<=fst iv /\ snd iv<=sp) \/ (p<=fst iv /\ snd iv<=p+248)) W ->
    GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA lb lbl fk) lo sp (fun x=>p<=x<p+248) W.
  Proof.
    intros listed base cap limits. eapply Forall_impl;[|exact limits].
    intros [a b] [stack|[lower upper]];cbn [fst snd] in *;[left;exact stack|].
    right;split;[exists self;split;[exact listed|lia]|intros;lia].
  Qed.

   
  Lemma failed D T L R st d lb lbl fk caller sp gp tp fc lo B self p g i o m ra s2 s4 s7 s10 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F
      ret x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 j :
    let frame := Walk.glk_savedAU j x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 ret in
    112<=D -> pre D T L R m st d lb lbl fk caller sp tp fc lo B -> pin m tp ->
    In (GzCallAU.to_ablockS self) (GzCallAU.gz_blocksA lb lbl fk) -> LibBlkMapA.ab3_addr self=p ->
    248<=LibBlkMapA.ab3_size self -> Walk.glk_st_preAU p m R (bv_unsigned sp) lo frame ->
    rw_cells psegsAUS m (p+48) [C8 (wz i)] -> GzipLookBufferFields.fields psegsAUS m p g ->
    0<=i<2^64 -> 0<=o<2^64 -> i=0 \/ o=0 ->
    evtF psegsAUS R (fun state => exists m',
      state=Walk.glk_msAU AddrAUS.f___interceptor_trampoline_free p s2 (wz (p+48)) (wz (p+56)) (wz (p+44)) s7 (wz (shadow_of p+5)) (wz (shadow_of p+6)) (wz (shadow_of p+7)) (wz (shadow_of p+5))
        (wz (AddrAUS.f_gz_look+740)) gp tp t0 t1 t2 (wz o) (wz i) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m' (bv_unsigned sp)
      /\ post D sp tp L R lb lbl fk (fun a=>p<=a<p+248) lo m st d m' lbl fc B R
      /\ pre D T L R m' st d lb lbl fk caller sp tp fc lo B /\ pin m' tp
      /\ Walk.glk_st_preAU p m' R (bv_unsigned sp) lo frame
      /\ munch [(p+56,p+64)] m m' /\ wmono psegsAUS m m'
      /\ rw_cells psegsAUS m' (p+56) [C8 (wz o)] /\ rw_cells psegsAUS m' (p+48) [C8 (wz i)])
      (Walk.glk_msAU (AddrAUS.f_gz_look+468) p s2 (wz (p+48)) s4 (wz (p+44)) s7 (wz (shadow_of p+5)) (wz (shadow_of p+6)) s10 (wz (shadow_of p+5))
        ra gp tp t0 t1 t2 (wz o) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m (bv_unsigned sp)).
  Proof.
    intros frame depth start pinned listed base cap raw ptr (old & ni & z1 & z2 & z3 & out & _) ir or null.
    eapply evtF_mono.
    { eapply Walk.gz_look_malloc2_ret_null_walkAU;[exact raw|exact out|exact ptr|exact ir|exact or|exact null]. }
    intros state (m' & -> & output & mu & saved).
    destruct (LookScratchMemoryAU.rejoin resv D T L R m st d lb lbl fk caller sp tp fc lo B self p frame m' _ depth
      eq_refl start pinned listed base cap raw mu
      (window lb lbl fk lo (bv_unsigned sp) p self [(p+56,p+64)] listed base cap ltac:(constructor;[right;cbn [fst snd];lia|constructor])) saved)
      as (step & ready & loc & raw2).
    pose proof saved as (_ & _ & _ & wm).
    exists m'. refine (conj eq_refl (conj step (conj ready (conj loc (conj raw2 (conj mu (conj wm (conj output _)))))))).
    eapply rw_cells_transport;[exact ptr|exact mu|exact wm|change ((p+48+8<=p+56 \/ p+64<=p+48) /\ True);lia].
  Qed.

   
  Lemma granted D T L R st d lb lbl fk caller sp gp tp fc lo B self p g i o m ra s2 s4 s7 s10 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F
      ret x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 j :
    let frame := Walk.glk_savedAU j x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 ret in
    112<=D -> pre D T L R m st d lb lbl fk caller sp tp fc lo B -> pin m tp ->
    In (GzCallAU.to_ablockS self) (GzCallAU.gz_blocksA lb lbl fk) -> LibBlkMapA.ab3_addr self=p ->
    248<=LibBlkMapA.ab3_size self -> Walk.glk_st_preAU p m R (bv_unsigned sp) lo frame ->
    rw_cells psegsAUS m (p+48) [C8 (wz i)] -> GzipLookBufferFields.fields psegsAUS m p g ->
    0<=gz_want g<2^31 -> 0<i<2^64 -> 0<o<2^64 ->
    evtF psegsAUS R (fun state => exists r0 r1 r2 v4 v5 v6 v7 r3 r4 r5 r6 m',
      state=Walk.glk_msAU AddrAUS.f_inflateInit2_ p s2 (wz (p+48)) (wz (p+56)) (wz (p+44)) s7 (wz (shadow_of p+5)) (wz (shadow_of p+6)) (wz (shadow_of p+7)) (wz (shadow_of p+5)) (wz (AddrAUS.f_gz_look+676)) gp tp r0 r1 r2
        (wz (p+136)) (wz 31) (wz AddrAUS.d_gzread____str__7) (wz 112) v4 v5 v6 v7 r3 r4 r5 r6 F fc m' (bv_unsigned sp)
      /\ post D sp tp L R lb lbl fk (fun a=>p<=a<p+248) lo m st d m' lbl fc B R
      /\ pre D T L R m' st d lb lbl fk caller sp tp fc lo B /\ pin m' tp
      /\ Walk.glk_st_preAU p m' R (bv_unsigned sp) lo frame
      /\ munch [(p+56,p+64);(p+40,p+44);(p+200,p+208);(p+208,p+216);(p+216,p+224);(p+144,p+148);(p+136,p+144)] m m' /\ wmono psegsAUS m m'
      /\ rw_cells psegsAUS m' (p+56) [C8 (wz o)] /\ rw_cells psegsAUS m' (p+40) [C4 (wz (gz_want g))]
      /\ rw_cells psegsAUS m' (p+144) [C4 (wz 0)] /\ rw_cells psegsAUS m' (p+136) [C8 (wz 0)]
      /\ rw_cells psegsAUS m' (p+200) [C8 (wz 0)] /\ rw_cells psegsAUS m' (p+208) [C8 (wz 0)]
      /\ rw_cells psegsAUS m' (p+216) [C8 (wz 0)])
      (Walk.glk_msAU (AddrAUS.f_gz_look+468) p s2 (wz (p+48)) s4 (wz (p+44)) s7 (wz (shadow_of p+5)) (wz (shadow_of p+6)) s10 (wz (shadow_of p+5))
        ra gp tp t0 t1 t2 (wz o) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m (bv_unsigned sp)).
  Proof.
    intros frame depth start pinned listed base cap raw ptr (old & ni & z1 & z2 & z3 & out & want & size & avail & input & aZ & fZ & oZ) range ir or.
    eapply evtF_cut.
    { eapply (Walk.gz_look_malloc2_ret_ok_walkAU s2 (wz 0) s4 (wz 0) s7 (wz 0) (wz 0) s10 (wz 0) ra gp tp t0 t1 t2 (wz o) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 old ni z1 z2 z3 F fc m p (gz_want g) i o (gz_size g) (gz_avail_in g) R (bv_unsigned sp) lo ret x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 j);eassumption. }
    intros state (m1 & -> & output & size1 & az & fz & oz & avail1 & input1 & changed & saved).
    assert (bounds : forall W, Forall (fun iv=> (lo<=fst iv /\ snd iv<=bv_unsigned sp) \/ (p<=fst iv /\ snd iv<=p+248)) W ->
      GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA lb lbl fk) lo (bv_unsigned sp) (fun x=>p<=x<p+248) W).
    { intros W h;exact (window lb lbl fk _ _ _ self W listed base cap h). }
    destruct (LookScratchMemoryAU.rejoin resv D T L R m st d lb lbl fk caller sp tp fc lo B self p frame m1 _ ltac:(lia)
      eq_refl start pinned listed base cap raw changed
      (bounds [(p+56,p+64);(p+40,p+44);(p+200,p+208);(p+208,p+216);(p+216,p+224);(p+144,p+148);(p+136,p+144)] ltac:(repeat (constructor;[right;cbn [fst snd];lia|]);constructor)) saved) as (step & ready & loc & raw2).
    pose proof saved as (frame1 & _ & _ & wm1).
    apply evtF_done. exists t0,t1,t2,a4,a5,a6,a7,t3,t4,t5,t6,m1.
    exact (conj eq_refl (conj step (conj ready (conj loc (conj raw2 (conj changed (conj wm1
      (conj output (conj size1 (conj avail1 (conj input1 (conj az (conj fz oz))))))))))))).
  Qed.
End Fields.
