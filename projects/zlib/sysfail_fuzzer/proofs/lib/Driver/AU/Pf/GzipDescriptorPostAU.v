(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk Arr Tac Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallInstSAU GzCallAU ArmStmtSAU GzOpenSAU GzDpostSeqAU GzRclientInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenCopyAU.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := AMalloc_iface.
#[local] Abbreviation wz := (Z_to_bv 64).
Section DescriptorPost.
Context {rc : runConstT} (resv : list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation pre := (@GzOpenSAU.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv)).
#[local] Abbreviation post := (@GzOpenSAU.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).

Lemma mask D T L R R1 m st d lb lbl fk ra sp tp fc lo B st1 d1 m1 fresh fc1 :
  0<=D -> pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  post D sp tp L R lb lbl fk (fun _=>False) lo m st1 d1 m1 (fresh::lbl) fc1 B R1 ->
  (forall a, LibBlkMapA.ab3_addr fresh<=a<LibBlkMapA.ab3_addr fresh+LibBlkMapA.ab3_size fresh ->
    ~ C.gzc_aclientA AI (GzCallAU.gz_blocksA lb lbl fk) (bv_unsigned sp) a) /\ ~ In fresh lbl.
Proof.
  intros depth entry grant.
  set (extra:=@nil ABase.ablock).
  assert (perm : Permutation (GzCallAU.gz_blocksA lb (fresh::lbl) fk)
    (GzCallAU.to_ablockS fresh :: extra ++ GzCallAU.gz_blocksA lb lbl fk)) by apply GzipOpenCopyAU.order.
  pose proof entry as [(heap0 & _ & _ & _ & _ & sys & _ & _ & floor & _) _].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & room).
  pose proof grant as [(_ & _ & _ & _ & heap1 & _) _].
  set (old := GzCallAU.gz_blocksA lb lbl fk) in *.
  set (current := GzCallAU.gz_blocksA lb (fresh::lbl) fk) in *.
  set (block := GzCallAU.to_ablockS fresh) in *.
  assert (live : In block current) by (apply (Permutation_in block (Permutation_sym perm));now left).
  pose proof (Permutation_NoDup perm (H.AI_blocks_nodup AI _ _ _ _ _ heap1)) as unique.
  apply NoDup_cons_iff in unique as [new_block _].
  pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap1 live) as (_ & nz & limit).
  change (LibBlkMapA.ab3_addr fresh + LibBlkMapA.ab3_size fresh <= ATOP) in limit.
  assert (off : forall a, LibBlkMapA.ab3_addr fresh<=a<LibBlkMapA.ab3_addr fresh+LibBlkMapA.ab3_size fresh ->
    ~ C.gzc_aclientA AI old (bv_unsigned sp) a).
  { intros a in_range. eapply (GzRclientInstSAU.gzc_aclient_freshA AI L L R R1 _ _ old current m m1 fresh
      (bv_unsigned sp) a heap0 heap1 live in_range).
    - intros (other & member & contains).
      assert (below : In other (extra++old)) by (apply in_or_app;now right).
      assert (member' : In other current) by (apply (Permutation_in other (Permutation_sym perm));now right).
      assert (diff : block<>other) by (intro eq;apply new_block;now rewrite eq).
      pose proof (H.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap1 live member' diff) as sep.
      change (LibBlkMapA.ab3_addr fresh+LibBlkMapA.ab3_size fresh<=ABase.ab_addr other \/
        ABase.ab_addr other+ABase.ab_size other<=LibBlkMapA.ab3_addr fresh) in sep;lia.
    - pose proof stack as (_ & _ & _). unfold GzCallAU.GZA_PAGE in floor. lia. }
  split;[exact off|]. intros member. apply new_block. unfold extra,old. cbn [app].
  apply in_or_app;left;apply in_map;apply in_or_app;now right.
Qed.

Lemma finish D T L R R1 R2 m st d lb lbl lbl1 lbl2 fk ra sp tp fc lo B st1 d1 m1 fresh fc1 st2 d2 m2 fc2 :
  0<=D -> pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  (forall a, LibBlkMapA.ab3_addr fresh<=a<LibBlkMapA.ab3_addr fresh+LibBlkMapA.ab3_size fresh ->
    ~ C.gzc_aclientA AI (GzCallAU.gz_blocksA lb lbl fk) (bv_unsigned sp) a) ->
  (forall k, In k lbl -> In k lbl2) ->
  post D sp tp L R lb lbl fk (fun _=>False) lo m st1 d1 m1 lbl1 fc1 B R1 ->
  post D sp tp L R1 lb lbl1 fk
    (fun a=>LibBlkMapA.ab3_addr fresh<=a<LibBlkMapA.ab3_addr fresh+LibBlkMapA.ab3_size fresh) lo m1 st2 d2 m2 lbl2 fc2 B R2 ->
  post D sp tp L R lb lbl fk (fun _=>False) lo m st2 d2 m2 lbl2 fc2 B R2.
Proof.
  intros depth entry off carry grant free.
  pose proof (GzDpostSeqAU.gz_call_post_transA psegsAUS (H.AHEAP AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA
    C.gzc_glob_shzA (C.gzc_apres_transA AI) (C.gzc_apres_monoA AI) (C.gzc_apres_listA AI)
    D sp tp L R R1 R2 lb lbl lbl1 lbl2 fk _ _ lo B m m1 m2 st1 st2 d1 d2 fc1 fc2 grant free)
    as [(fp & inv & stack2 & aux & heap2 & rel & apres & sy & er & sched & kept & rt & glob & zero & wr) tail].
  split; [|exact tail].
  refine (conj fp (conj inv (conj stack2 (conj aux (conj heap2 (conj rel (conj _ (conj sy (conj er
    (conj sched (conj _ (conj rt (conj glob (conj zero wr)))))))))))))).
  - eapply (GzRclientInstSAU.gzc_apres_nonclientA AI); [exact apres|].
    intros x [[impossible|hit]|sysx]; first [contradiction|left;now right|right;exact (off _ hit)].
  - intros k member. left. now apply carry.
Qed.
End DescriptorPost.
