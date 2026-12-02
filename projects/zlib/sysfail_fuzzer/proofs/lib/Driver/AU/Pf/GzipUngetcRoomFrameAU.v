(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallInstSAU GzCallAU
  GzWriteSAU GzRepsCAU GzDpostSeqAU GzStateKeepAU GzOpenSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzRdOpsNrPfAU PublicWriteFrameAU GzipErrorSavedRegionAU.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module Heap := AMalloc_iface.
Local Notation wz := (Z_to_bv 64).
Section Nested.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pre := (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi (Heap.AHEAP AI) C.gzc_sched_repA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSAU.atraces_okA (fun l=>Heap.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc psegsAUS (Heap.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
  C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Notation mapping d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation changes d lib p g := (GzOpenSAU.gz_error_xA (mapping d lib) p g).

Lemma saved_locally q :
  LazyCallRegion.local_to psegsAUS (fun a=>q<=a<q+64)
    (fun m cells=>Z.of_nat (cells_size cells)=64 /\ rw_cells psegsAUS m q cells).
Proof.
  intros m mx cells same [size saved]. split;[exact size|].
  eapply GzStateKeepAU.rw_cells_agree_wkA;[exact saved| |];intros a band;rewrite size in band;
    first [exact (proj2 (same a band))|exact (proj1 (same a band))].
Qed.

Lemma pop D T L R R' m m2 st st' d d' lb lib lib' fk ra sp fc fc' lo B p g cells :
  let q:=bv_unsigned sp-64 in let X:=changes d lib p g in
  64<D -> Z.of_nat (cells_size cells)=64 ->
  pre D T L R m st d lb lib fk ra sp (wz C.gzc_RATPA) fc lo B ->
  handle m d lib p g -> rw_cells psegsAUS m q cells ->
  post (D-64) (wz q) (wz C.gzc_RATPA) L R lb lib fk X lo m st' d' m2 lib' fc' B R' ->
  rw_cells psegsAUS m2 q cells /\ post D sp (wz C.gzc_RATPA) L R lb lib fk X lo m st' d' m2 lib' fc' B R'.
Proof.
  intros q X deep size entry hand saved inner. set (tp:= wz C.gzc_RATPA) in *.
  pose proof entry as [(heap & _ & _ & _ & low & sys & _ & _ & page & _) (_ & alignment & _ & _ & upper & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & floor).
  pose proof GzRdOpsNrPfAU.atop_geoA as (high & _). unfold GzCallAU.GZA_PAGE,ABase.AMALLOC_STACK in *.
  assert (wordq:bv_unsigned (wz q)=q) by (apply unsigned_lit;unfold q;lia).
  assert (chg:GzCallAU.gz_stk_chgA psegsAUS q (bv_unsigned sp) m m) by (split;[apply wmono_refl|reflexivity]).
  pose proof (GzipErrorSavedRegionAU.saved (D-64) L R m _ d lb lib fk p g (wz q) lo st' d' m2 lib' fc' B R' q 64
    heap hand inner ltac:(lia) ltac:(unfold q;lia) ltac:(unfold q;lia)) as region.
  pose proof (proj2 (saved_locally q m m2 cells region (conj size saved))) as restored.
  split;[exact restored|]. pose proof inner as ((_ & inv & _) & _).
  assert (block:stk psegsAUS m2 q (bv_unsigned sp)).
  { replace (bv_unsigned sp) with (q+Z.of_nat (cells_size cells)) by (rewrite size;unfold q;ring).
    exact (stk_of_rw_cells psegsAUS m2 q cells restored). }
  assert (away:forall a,q<=a<bv_unsigned sp -> ~X (shadow_of a)).
  { intros a band touch.
    destruct (PublicWriteFrameAU.w0_errx_blkA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA
      _ p g lib m (shadow_of a) (proj1 (proj1 hand)) (proj2 hand) touch) as (k & member & inside).
    eapply (C.gzc_aheap_off_shadowA AI _ _ _ _ _ k a heap);
      [apply in_or_app;left;apply in_map,in_or_app;now right|unfold q in *;lia|exact inside]. }
  apply (GzDpostSeqAU.gz_call_post_seqA psegsAUS AddrAUS.img_lo AddrAUS.img_hi (Heap.AHEAP AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA
    C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L => Heap.aresv_ok L resv) (C.gzc_aclientA AI)
    (C.gzc_aheap_frameA AI) (C.gzc_aheap_below_lawA AI) (C.gzc_apres_stk_lawA AI)
    C.gzc_rauxv_frameA C.gzc_sched_frameA C.gzc_rt_frameA C.gzc_glob_frameA C.gzc_sys_pre_lawA
    (C.gzc_sys_wrA AI) (C.gzc_errno_wrA AI) (C.gzc_apres_transA AI) (C.gzc_apres_monoA AI)
    (C.gzc_apres_clientA AI) (C.gzc_aclient_stkshA AI) C.gzc_xsys_off_stkshA
    D (D-64) T L R m st d lb lib fk ra sp (wz q) tp fc fc' lo B m m2 m2
    X X st' d' lib' R' entry); rewrite ?wordq.
  all: first [exact chg|exact inner|exact inv|exact block|exact away|tauto|solve [unfold q;lia]
    |solve [unfold q;Z.div_mod_to_equations;lia]|solve [split;[apply wmono_refl|intros;reflexivity]]].
Qed.
End Nested.
