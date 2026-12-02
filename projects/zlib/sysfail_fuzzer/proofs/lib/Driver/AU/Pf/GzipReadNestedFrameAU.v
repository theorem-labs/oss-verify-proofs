(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallInstSAU GzCallAU
  GzWriteSAU GzRepsCAU GzDpostSeqAU GzLeafKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzRdOpsNrPfAU WriterHandleAU.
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
Lemma pop k D T L R R' m first final st st' d d' lb lib lib' fk ra sp tp fc fc' lo B cs p g n :
  let top:=bv_unsigned sp in let q:=top-k in
  let X:=fun a=>GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d) lib) p g a \/ GzReadP.in_buf AddrAUS.d_sc_io n a in
  0<k<D -> k mod 16=0 -> 0<=n<=32769 -> Z.of_nat (cells_size cs)=k ->
  pre D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  munch [(q,top)] m first -> wmono psegsAUS m first -> rw_cells psegsAUS first q cs ->
  post (D-k) (wz q) tp L R lb lib fk X lo first st' d' final lib' fc' B R' ->
  rw_cells psegsAUS final q cs /\ post D sp tp L R lb lib fk X lo m st' d' final lib' fc' B R'.
Proof.
  intros top q X depth aligned size frame_size outer hand entered wm saved inner.
  pose proof outer as [(heap & _ & _ & _ & low & sys & _ & _ & page & _) (rtp & alignment & _ & _ & upper & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & floor).
  pose proof GzRdOpsNrPfAU.atop_geoA as (high & image). fold top in low,floor,alignment,upper.
  unfold GzCallAU.GZA_PAGE,ABase.AMALLOC_STACK in *.
  assert (qword:bv_unsigned (wz q)=q) by (apply unsigned_lit;unfold q;lia).
  assert (chg:GzCallAU.gz_stk_chgA psegsAUS q top m first).
  { split;[exact wm|]. intros x outside_frame;apply entered;cbn [outside];intuition lia. }
  assert (foreign:forall a, GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d) lib) p g a ->
    exists b, In (GzCallAU.to_ablockS b) (GzCallAU.gz_blocksA lb lib fk) /\
      LibBlkMapA.ab3_addr b<=a<LibBlkMapA.ab3_addr b+LibBlkMapA.ab3_size b).
  { intros a touched. destruct (WriterHandleAU.hnd_fp_blkA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA _ p g lib m a
       (proj1 (proj1 hand)) (proj2 hand) touched) as (b & member & inside).
    exists b. split;[apply in_or_app;left;apply in_map,in_or_app;right;exact member|exact inside]. }
  assert (away:forall x, q<=x<top -> ~X x /\ ~X (shadow_of x)).
  { intros x band. split;intros [touch|io].
    - destruct (foreign _ touch) as (b & member & inside).
      pose proof (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ heap member) as (_ & _ & below).
      change (LibBlkMapA.ab3_addr b+LibBlkMapA.ab3_size b<=ATOP) in below;unfold q in *;lia.
    - unfold GzReadP.in_buf in io. assert (limit:AddrAUS.d_sc_io+32769<=HIGHMEM_LO) by (apply Z.leb_le;reflexivity). unfold q in *;lia.
    - destruct (foreign _ touch) as (b & member & inside).
      eapply (C.gzc_aheap_off_shadowA AI _ _ _ _ _ b x heap member);[unfold q in *;lia|exact inside].
    - unfold GzReadP.in_buf in io. assert (limit:AddrAUS.d_sc_io+32769<=SHB) by (apply Z.leb_le;reflexivity).
      assert (0<=x) by (unfold q,HIGHMEM_LO in *;lia).
      unfold shadow_of in io;rewrite Z.shiftr_div_pow2 in io by lia;pose proof (Z.div_pos x (2^3) ltac:(lia) ltac:(lia));lia. }
  assert (preserve:forall a, q<=a<top ->
    final (wa a)=first (wa a) /\ (wview psegsAUS first (wa a)<>None -> wview psegsAUS final (wa a)<>None)).
  { intros a inside. apply (GzDpostSeqAU.gz_call_post_stk_sameA psegsAUS (Heap.AHEAP AI) (C.gzc_apresA AI)
      C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
      C.gzc_rt_cellsA C.gzc_glob_shzA (C.gzc_aclientA AI) (C.gzc_apres_clientA AI) (C.gzc_aclient_aboveA AI)
      (D-k) (wz q) tp L R R' lb lib lib' fk X lo B first final st' d' fc' a inner).
    - rewrite qword;lia.
    - unfold q in *;lia.
    - exact (proj1 (away a inside)).
    - rewrite rtp. intros changed. pose proof (C.gzc_xsys_belowA _ changed). unfold q in *;lia. }
  assert (restored:rw_cells psegsAUS final q cs).
  { eapply GzLeafKeepAU.rw_cells_agree_wkA;[exact saved| |];intros a range;rewrite frame_size in range.
    - apply (proj2 (preserve a ltac:(unfold q in *;lia))).
    - apply (proj1 (preserve a ltac:(unfold q in *;lia))). }
  split;[exact restored|]. pose proof inner as ((_ & inv & _) & _).
  assert (stack:stk psegsAUS final q top).
  { replace top with (q+Z.of_nat (cells_size cs)) by (rewrite frame_size;unfold q;ring).
    exact (stk_of_rw_cells psegsAUS final q cs restored). }
  eapply (GzDpostSeqAU.gz_call_post_seqA psegsAUS AddrAUS.img_lo AddrAUS.img_hi (Heap.AHEAP AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA
    C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L=>Heap.aresv_ok L resv) (C.gzc_aclientA AI)
    (C.gzc_aheap_frameA AI) (C.gzc_aheap_below_lawA AI) (C.gzc_apres_stk_lawA AI)
    C.gzc_rauxv_frameA C.gzc_sched_frameA C.gzc_rt_frameA C.gzc_glob_frameA C.gzc_sys_pre_lawA
    (C.gzc_sys_wrA AI) (C.gzc_errno_wrA AI) (C.gzc_apres_transA AI) (C.gzc_apres_monoA AI)
    (C.gzc_apres_clientA AI) (C.gzc_aclient_stkshA AI) C.gzc_xsys_off_stkshA
    D (D-k) T L R m st d lb lib fk ra sp (wz q) tp fc fc' lo B first final final X X st' d' lib' R' outer).
  all: rewrite ?qword;try fold top. all: first [exact chg|exact inner|exact inv|exact stack|tauto|intros a h;exact (proj2 (away a h))
    |solve [unfold q;lia]|solve [unfold q;Z.div_mod_to_equations;lia]|solve [split;[apply wmono_refl|intros;reflexivity]]].
Qed.
End Nested.
