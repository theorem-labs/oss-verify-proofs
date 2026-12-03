(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk Arr Tac Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallInstSA GzCallA ArmStmtSA GzOpenSA GzDpostSeqA GzRclientInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AMalloc_iface AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GlobalShadowA GzVprintfTopLawsA GzipFormatPostA GzipOpenDroppedA.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
#[local] Abbreviation wz := (Z_to_bv 64).
Section After.
Context {rc : runConstT} (resv : list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
#[local] Abbreviation pre := (@GzOpenSA.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSA.atraces_okA (fun L=>H.aresv_ok L resv)).
#[local] Abbreviation post := (@GzOpenSA.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
#[local] Abbreviation pin := (GzCallA.gz_locale_pinA psegsAS AciLocaleSA.LOCP_SA).

Lemma next D T D2 T2 L R R1 m st d lb lbl fk ra sp tp fc lo B st1 d1 m1 lbl1 fc1 site :
  pre D T L R m st d lb lbl fk ra sp tp fc lo B -> pin m tp ->
  post D sp tp L R lb lbl fk (fun _=>False) lo m st1 d1 m1 lbl1 fc1 B R1 ->
  0<D2<=D -> bv_unsigned site mod 2=0 -> DState.d_sched32 d1=DState.d_sched32 d -> DState.d_cfg d1=DState.d_cfg d ->
  DState.d_alloc_n d<=DState.d_alloc_n d1 -> DState.d_alloc_n d1+T2<2^31 ->
  pre D2 T2 L R1 m1 st1 d1 lb lbl1 fk site sp tp fc1 lo B /\ pin m1 tp.
Proof.
  intros entry locale cp depth even sched config older ticks.
  eapply (GzDpostSeqA.gz_call_pre_nextA psegsAS AddrAS.img_lo AddrAS.img_hi (H.AHEAP AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA
    C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun L=>H.aresv_ok L resv) AciLocaleSA.LOCP_SA).
  all: first [exact C.gzc_sys_pre_lawA|exact C.gzc_sys_nextA|exact C.gzc_errno_nextA|
    exact GzVprintfTopLawsA.gzv_top_locpin_xsysA|exact C.gzc_errno_zapartA|
    solve [apply Z.leb_le;reflexivity]|eassumption|tauto|idtac].
  apply C.gzc_locpin_apresA.
  all: first [solve [split;apply Z.leb_le;reflexivity]|solve [rewrite AInstanceFSA.AI_SA_aci;apply AciRowsSA.covb_ok;vm_compute;reflexivity]].
Qed.

Lemma written D T L R R1 m st d lb lbl fk ra sp tp fc lo B st1 d1 m1 fresh fc1 m2 W :
  pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  post D sp tp L R lb lbl fk (fun _=>False) lo m st1 d1 m1 (fresh::lbl) fc1 B R1 ->
  0<=D -> munch W m1 m2 -> wmono psegsAS m1 m2 -> mem_inv psegsAS m2 -> stk psegsAS m2 lo (bv_unsigned sp) ->
  sub_fp W [(lo,bv_unsigned sp);(LibBlkMapA.ab3_addr fresh,LibBlkMapA.ab3_addr fresh+LibBlkMapA.ab3_size fresh)] ->
  post D sp tp L R lb lbl fk (fun _=>False) lo m st1 d1 m2 (fresh::lbl) fc1 B R1.
Proof.
  intros entry cp depth stores writable inv full inside.
  pose proof entry as [(orig & _ & _ & _ & spB & sys & _ & _ & floor & _)
    (thread & _ & _ & _ & B47 & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  eapply (GzipFormatPostA.after_format AI _ _ _ _ _ _ _ _ _ (C.gzc_aclientA AI)) with (stored:=m1) (fc:=fc1) (st:=st).
  all: first [eassumption|exact (GzRclientInstSA.gzc_apres_nonclientA AI)|exact (GzRclientInstSA.gzc_aclient_freshA AI)
    |exact (C.gzc_aheap_wrA AI)|exact (C.gzc_rauxv_wrA AI)|exact (C.gzc_sched_wrA AI)|exact (C.gzc_sys_wrA AI)
    |exact (C.gzc_rt_wrA AI)|exact (C.gzc_glob_wrA AI)|exact (C.gzc_stksh_wrA AI)|exact (C.gzc_apres_wr_lawA AI)
    |exact (C.gzc_apres_transA AI)|solve [apply C.gzc_errno_wrA;first [apply Z.leb_le;reflexivity|split;apply Z.leb_le;reflexivity]]
    |exact (proj1 (proj2 cp))|eapply munch_weaken;eassumption|lia].
Qed.

Lemma temporary D T L R R1 R2 m st d lb lbl fk ra sp tp fc lo B st1 d1 m1 fresh fc1 st2 d2 m2 fc2 :
  0<=D -> pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  post D sp tp L R lb lbl fk (fun _=>False) lo m st1 d1 m1 (fresh::lbl) fc1 B R1 ->
  post D sp tp L R1 lb (fresh::lbl) fk
    (fun a=>LibBlkMapA.ab3_addr fresh<=a<LibBlkMapA.ab3_addr fresh+LibBlkMapA.ab3_size fresh) lo m1 st2 d2 m2 lbl fc2 B R2 ->
  post D sp tp L R lb lbl fk (fun _=>False) lo m st2 d2 m2 lbl fc2 B R2.
Proof.
  intros depth entry grant free.
  eapply (GzipOpenDroppedA.remove resv) with (fresh:=fresh); first [eassumption|tauto|idtac].
  exists []. unfold GzCallA.gz_blocksA. rewrite !map_app. cbn [map app].
  rewrite <- !app_assoc. apply Permutation_sym,Permutation_middle.
Qed.
End After.
