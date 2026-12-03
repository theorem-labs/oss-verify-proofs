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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenNativeAU GzipDescriptorHookAU GzipOpenReplayAU GzipOpenCopyAU GzipOpenCopiedAU GzipOpenFileAU
  GzipOpenTailAU GzipPrintShadowAU GzipOpenAllocateAU GzipOpenSyscallAU GzipOpenPlainAU GzipOpenPathRouteAU GzipOpenFinishAU GzipOpenLayoutAU GzipOpenLengthAU GzipOpenHandleAU GzipOpenSelectAU GzipOpenPrepareAU GzipOpenResetAU GzipOpenFdStoreAU GzipOpenStringAU GzipModeTableAU.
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
Section Inner.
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

Lemma state D T L R m st d lb lbl fk lo B path mode pid base capacity c slot room
  ra sp gp tp t0 t1 t2 s0 s1 pathw fd fdw modew a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc :
  let n:=Z.of_nat (length (mode++[0])) in
  bv_signed fdw=fd -> 0<=fd<2^31 -> 32944<=D -> 2<=T -> bv_unsigned pathw<>0 -> bv_unsigned modew<>0 -> bv_unsigned s0<>bv_unsigned sp-176+8 ->
  GzOpenSAU.gz_open_unwA L m sp s0 -> pre D T L R m st d lb lbl fk ra sp tp fc lo B -> pin m tp ->
  GzipPrintShadowAU.prefix_clean m ->
  In (ABase.HB pid base capacity) (GzCallAU.gz_blocksA lb lbl fk) ->
  base<=bv_unsigned pathw -> bv_unsigned pathw+Z.of_nat (length path)+1<=base+capacity ->
  bytes_at psegsAUS m (bv_unsigned pathw) (map (Z_to_bv 8) path++[Z_to_bv 8 0]) -> Forall (fun x=>0<x<256) path ->
  Z.of_nat (length path)<=GzPathS.GZ_PATH_MAX ->
  In (ABase.mkABlock (ABase.ABFake c) slot room) fk -> (slot+room) mod 8=0 ->
  slot<=bv_unsigned modew -> bv_unsigned modew+n<=slot+room ->
  bytes_at psegsAUS m (bv_unsigned modew) (map (Z_to_bv 8) (mode++[0])) -> Forall (fun x=>0<x<256) mode ->
  GzOpenSAU.str_shA R m (bv_unsigned modew) n n ->
  ImplA.implMDA R (GzOpenSAU.gz_open_zA resv path fd mode d) st
    (result D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R lb lbl fk lo B m d)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 pathw fdw modew a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) F (wz AddrAUS.f_gz_open) fc None m (seg_rom psegsAUS)).
Proof.
  intros n signed fdok depth ticks pp mp separate unwind entry locale prefix source start end0 bytes chars size fake alg lb0 hb0 modebytes modechars shadow.
  rewrite (U.fd_word fdw fd signed ltac:(lia)).
  eapply (GzipOpenNativeAU.state resv D T L R m st d lb lbl fk lo B path mode pid base capacity c slot room);
    first [eassumption|idtac].
  intros gm self b f d2 st2 R2 ms model (ks & kp & p & dest & d1 & j0 & j28 & j48 & j68 & j104 & j124 & j136 & l0 & m2 & F2 & fc2 &
    u0 & u1 & u2 & a1x & a2x & a3x & a4x & a5x & a6x & a7x & u3 & u4 & u5 & u6 &
    -> & cp & state1 & state2 & addr1 & size1 & addr2 & size2 & bk1 & lk1 & bk2 & lk2 & fields & path2 & frame & keep).
  pose proof entry as [_ (_ & _ & _ & _ & _ & _ & _ & positive & max_tick & _)].
  assert (tick1 : DState.d_alloc_n d1=DState.d_alloc_n d+1) by
    (rewrite state1;cbn [DState.d_alloc_n DState.sd_alloc_n];apply U.m32_small;lia).
  assert (tick2 : DState.d_alloc_n d2=DState.d_alloc_n d1+1) by
    (rewrite state2;cbn [DState.d_alloc_n DState.sd_alloc_n];apply U.m32_small;lia).
  destruct (GzipOpenPathRouteAU.legal _ _ model) as [legal scan].
  unfold GzipOpenReplayAU.after_path. rewrite (proj2 (Z.eqb_neq fd (-1)) ltac:(lia)).
  eapply (GzipDescriptorHookAU.flags resv D T L R m st d lb lbl fk lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    F fc ks kp self b p dest path fd gm pathw j0 j28 j48 j68 j104 j124 j136 l0 F2 fc2);
    first [eassumption|lia|idtac].
  unfold GzipDescriptorHookAU.pending. refine (conj cp (conj _ (conj _ (conj _ (conj _ (conj fields (conj path2 frame)))))));
    first [rewrite state2,state1;reflexivity|lia].
Qed.
End Inner.
