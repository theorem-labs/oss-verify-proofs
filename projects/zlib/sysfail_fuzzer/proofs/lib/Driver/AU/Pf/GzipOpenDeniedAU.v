(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzOpenM GzDopenM GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallInstSAU GzCallAU GzOpenSAU
  GzMallocCalleeSAU GzRepsCAU ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenAllocateAU GzipOpenFirstAU GzipOpenReturnAU
  GzipOpenStateAU GzipDescriptorWalkAU GzipInitHeadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module Heap := AMalloc_iface.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation DSA := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Definition denied (d : DSA) :=
  DslState.aef_bit (DState.d_sched32 d) (DslState.sched_ext (DState.d_cfg d)) (DState.d_alloc_n d).
Section Denial.
Context {rc : runConstT} (resv : list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation pre := (@GzOpenSAU.cpreA rc (Heap.AHEAP AI)
  C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA
  C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L => Heap.aresv_ok L resv)).
#[local] Abbreviation post := (@GzOpenSAU.gz_open_post_atA rc (Heap.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
  C.gzc_rt_cellsA C.gzc_glob_shzA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).

Local Lemma null_result R n
  (rest : option (Prog.blk*(Z->Z)) -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS (option GzStateS.gzst))
  d st Q1 Q ms :
  denied d=true -> (forall hk, rest None hk = ZIface.sret None) ->
  ImplA.implMDA R (GzipOpenAllocateAU.model resv n d) st Q1 ms ->
  (forall d1 s1 R1 ms1, Q1 (None,d1) s1 R1 ms1 -> evtF psegsAUS R1 (Q (None,d1) s1 R1) ms1) ->
  ImplA.implMDA R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
    (fun hk => ZIface.sbind (ZHooksS.gh_malloc hk n) (fun a => rest a hk)) d) st Q ms.
Proof.
  intros hit returned alloc physical.
  set (t := DslBytes.m32 (DState.d_alloc_n d+1)). set (sy := DslZlibS.zt_sys (DState.d_t d)).
  eapply (ZliftSKitA.zliftS_seqA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0
    (fun hk => ZHooksS.gh_malloc hk n) rest d None t sy DslZlibS.ENOMEM [ZHooksD.ZD (DState.d_alloc_n d)]
    None t sy DslZlibS.ENOMEM [] st Q1 Q).
  - unfold t,sy,denied in *. cbv beta iota zeta delta [ZHooksS.hooksS ZHooksS.gh_malloc ZHooksS.tramp_alloc ZHooksS.gs0
      ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg]. rewrite hit. reflexivity.
  - intros l. rewrite returned. reflexivity.
  - exact alloc.
  - intros d1 s1 R1 ms1 inner. apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R1 _ ZHooksD.G0
      (rest None) None d1 s1 Q ms1); [rewrite returned;reflexivity|exact (physical _ _ _ _ inner)].
Qed.

Lemma state D T L R st d lb lbl fk lo B path mode fd ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m :
  176+ABase.AMALLOC_STACK<=D -> 1<=T -> denied d=true -> bv_unsigned a0<>0 -> bv_unsigned a2<>0 ->
  bv_unsigned s0<>bv_unsigned sp-176+8 -> GzOpenSAU.gz_open_unwA L m sp s0 ->
  pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  ImplA.implMDA R (GzOpenSAU.gz_open_zA resv path fd mode d) st
    (post D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R lb lbl fk lo B m d)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) F (wz AddrAUS.f_gz_open) fc None m (seg_rom psegsAUS)).
Proof.
  intros depth ticks hit path_ok mode_ok separate unwind entry.
  unfold GzOpenSAU.gz_open_zA,GzOpenM.gz_open_m. eapply null_result; [exact hit|reflexivity| |].
  { eapply GzipOpenFirstAU.state; eassumption. }
  intros d1 st1 R1 ms1 (m1 & changed & mono & inv1 & stack1 & (bytes & saved) & alloc).
  destruct alloc as (v0 & v1 & v2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & v3 & v4 & v5 & v6 &
    m2 & lbl2 & addr & -> & cp & bk & lk & -> & listing & state1).
  destruct (GzipOpenReturnAU.caller resv 176 D T L R R1 m m1 m2 st st1 d d1 lb lbl lbl2 fk ra sp tp fc fc lo B
    (GzipOpenStateAU.saved bytes ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ltac:(lia) eq_refl depth eq_refl entry changed mono saved cp) as [saved2 parent].
  destruct (GzipOpenReturnAU.ranges resv 176 D T L R R1 m st d lb lbl fk ra sp tp fc lo B
    ltac:(unfold ABase.AMALLOC_STACK in depth;lia) entry (proj1 (proj1 cp))) as (room & bound & floor & image & stack).
  assert (wordq : bv_unsigned (wz (bv_unsigned sp-176))=bv_unsigned sp-176) by (apply unsigned_lit;lia).
  pose proof (proj1 (proj2 (proj2 (proj1 cp)))) as stack2. rewrite wordq in stack2.
  replace (ret_pc (wz (AddrAUS.f_gz_open+100))) with (wz (AddrAUS.f_gz_open+100)) by (apply bv_eq;vm_compute;reflexivity).
  eapply GzipOpenStateAU.denied; first [eassumption|idtac]. intros restored. rewrite Z_to_bv_bv_unsigned.
  apply evtF_done. exists v0,v1,v2,b1,b2,b3,b4,b5,b6,b7,v3,v4,v5,v6,m2,lbl2,0,F,fc.
  exact (conj eq_refl (conj parent (conj bk (conj lk (conj eq_refl (fun _ _=>eq_refl)))))).
Qed.

Lemma pathname D T L R st d lb lbl fk lo B path mode ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m :
  176+ABase.AMALLOC_STACK<=D -> 1<=T -> denied d=true -> bv_unsigned a0<>0 -> bv_unsigned a1<>0 ->
  bv_unsigned s0<>bv_unsigned sp-176+8 -> GzOpenSAU.gz_open_unwA L m sp s0 ->
  pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  ImplA.implMDA R (GzOpenSAU.gz_open_zA resv path (-1) mode d) st
    (post D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R lb lbl fk lo B m d)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) F (wz AddrAUS.f_gzopen) fc None m (seg_rom psegsAUS)).
Proof.
  intros depth ticks hit path_ok mode_ok separate unwind entry.
  pose proof (GzipOpenAllocateAU.entry_frame resv 176 D T L R st d lb lbl fk lo B ra sp tp fc m
    ltac:(unfold ABase.AMALLOC_STACK in depth; lia) entry) as (_ & _ & _ & _ & _ & image & _).
  apply GzipInitHeadAU.gziA_implMDA_prefix. eapply GzipOpenStateAU.wrapper; [exact image|].
  apply evtF_done. eapply state; eassumption.
Qed.

Lemma descriptor D T L R st d lb lbl fk lo B mode fd ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m :
  32+ABase.AMALLOC_STACK<=D -> 1<=T -> denied d=true -> bv_signed a0=fd -> 0<=fd ->
  bv_unsigned a1<=bv_unsigned sp-32 -> pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  ImplA.implMDA R (GzOpenSAU.gzdopen_zA resv fd mode d) st
    (post D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R lb lbl fk lo B m d)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) F (wz AddrAUS.f_gzdopen) fc None m (seg_rom psegsAUS)).
Proof.
  intros depth ticks hit signed nonneg below entry.
  assert (small : bv_unsigned a0<2^63).
  { rewrite zb_signed in signed. destruct (Z.ltb_spec (bv_unsigned a0) (2^63)); [assumption|].
    pose proof (bv_unsigned_in_range 64 a0) as range. unfold bv_modulus in range. lia. }
  unfold GzOpenSAU.gzdopen_zA,GzDopenM.gzdopen_m. rewrite (proj2 (Z.ltb_ge _ _) nonneg).
  eapply null_result; [exact hit|reflexivity| |].
  { eapply GzipOpenFirstAU.descriptor; eassumption. }
  intros d1 st1 R1 ms1 (m1 & changed & mono & inv1 & stack1 & saved & alloc).
  destruct alloc as (v0 & v1 & v2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & v3 & v4 & v5 & v6 &
    m2 & lbl2 & addr & -> & cp & bk & lk & -> & listing & state1).
  destruct (GzipOpenReturnAU.caller resv 32 D T L R R1 m m1 m2 st st1 d d1 lb lbl lbl2 fk ra sp tp fc fc lo B
    [C8 s2; C8 s1; C8 s0; C8 ra] ltac:(lia) eq_refl depth eq_refl entry changed mono saved cp) as [saved2 parent].
  destruct (GzipOpenReturnAU.ranges resv 32 D T L R R1 m st d lb lbl fk ra sp tp fc lo B
    ltac:(unfold ABase.AMALLOC_STACK in depth;lia) entry (proj1 (proj1 cp))) as (room & bound & floor & image & stack).
  assert (wordq : bv_unsigned (wz (bv_unsigned sp-32))=bv_unsigned sp-32) by (apply unsigned_lit;lia).
  pose proof (proj1 (proj2 (proj2 (proj1 cp)))) as stack2. rewrite wordq in stack2.
  replace (ret_pc (wz (AddrAUS.f_gzdopen+40))) with (wz (AddrAUS.f_gzdopen+40)) by (apply bv_eq;vm_compute;reflexivity).
  eapply GzipOpenStateAU.descriptor_denied; first [eassumption|idtac]. intros restored. rewrite Z_to_bv_bv_unsigned.
  apply evtF_done. exists v0,v1,v2,b1,b2,b3,b4,b5,b6,b7,v3,v4,v5,v6,m2,lbl2,0,F,fc.
  exact (conj eq_refl (conj parent (conj bk (conj lk (conj eq_refl (fun _ _=>eq_refl)))))).
Qed.
End Denial.
