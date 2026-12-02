(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst AddrEval Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallInstSAU GzCallAU GzOpenSAU GzRclientInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFormatPostAU GzipOpenStringAU GzipOpenLengthAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeSnpSH6a.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := AMalloc_iface.
Section Copy.
Context {rc : runConstT} (resv : list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation pre := (@GzOpenSAU.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv)).
#[local] Abbreviation post := (@GzOpenSAU.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).


Lemma order lb lbl fk fresh :
  Permutation (GzCallAU.gz_blocksA lb (fresh::lbl) fk)
    (GzCallAU.to_ablockS fresh::GzCallAU.gz_blocksA lb lbl fk).
Proof.
  unfold GzCallAU.gz_blocksA. rewrite !map_app. cbn [map]. rewrite <- !app_assoc.
  apply Permutation_sym, Permutation_middle.
Qed.

Lemma written D T L R R1 m st d lb lbl fk ra sp tp fc lo B st1 d1 m1 lbl1 fresh fc1 m2 fc2 W :
  pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  post D sp tp L R lb lbl fk (fun _=>False) lo m st1 d1 m1 lbl1 fc1 B R1 ->
  (exists extra, Permutation (GzCallAU.gz_blocksA lb lbl1 fk)
    (GzCallAU.to_ablockS fresh :: extra ++ GzCallAU.gz_blocksA lb lbl fk)) ->
  0<=D -> munch W m1 m2 -> wmono psegsAUS m1 m2 -> mem_inv psegsAUS m2 ->
  stk psegsAUS m2 lo (bv_unsigned sp) -> frm0 fc2 ->
  sub_fp W [(lo,bv_unsigned sp);(LibBlkMapA.ab3_addr fresh,LibBlkMapA.ab3_addr fresh+LibBlkMapA.ab3_size fresh)] ->
  post D sp tp L R lb lbl fk (fun _=>False) lo m st1 d1 m2 lbl1 fc2 B R1.
Proof.
  intros entry cp perm depth stores writable inv stack flags inside.
  pose proof entry as [(orig & _ & _ & _ & spB & sys & _ & _ & floor & _)
    (thread & _ & _ & _ & B47 & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  eapply (GzipFormatPostAU.after_block AI _ _ _ _ _ _ _ _ _ (C.gzc_aclientA AI))
    with (stored:=m1) (fc:=fc1) (st:=st) (fresh:=fresh).
  all: first [eassumption|exact (GzRclientInstSAU.gzc_apres_nonclientA AI)|exact (GzRclientInstSAU.gzc_aclient_freshA AI)
    |exact (C.gzc_aheap_wrA AI)|exact (C.gzc_rauxv_wrA AI)|exact (C.gzc_sched_wrA AI)|exact (C.gzc_sys_wrA AI)
    |exact (C.gzc_rt_wrA AI)|exact (C.gzc_glob_wrA AI)|exact (C.gzc_stksh_wrA AI)|exact (C.gzc_apres_wr_lawA AI)
    |exact (C.gzc_apres_transA AI)|solve [apply C.gzc_errno_wrA;first [apply Z.leb_le;reflexivity|split;apply Z.leb_le;reflexivity]]
    |solve [eapply munch_weaken;eassumption]|lia].
Qed.

Lemma source D T L R R1 m m1 st st1 d d1 lb lbl lbl1 fk ra sp tp fc fc1 lo B pid base capacity a path
    dest fresh extra stack :
  let n:=Z.of_nat (length path)+1 in
  pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  post D sp tp L R lb lbl fk (fun _=>False) lo m st1 d1 m1 lbl1 fc1 B R1 ->
  Permutation (GzCallAU.gz_blocksA lb lbl1 fk) (GzCallAU.to_ablockS fresh :: extra ++ GzCallAU.gz_blocksA lb lbl fk) ->
  LibBlkMapA.ab3_addr fresh=dest -> LibBlkMapA.ab3_size fresh=n -> dest mod 8=0 ->
  In (ABase.HB pid base capacity) (GzCallAU.gz_blocksA lb lbl fk) ->
  base<=a -> a+n<=base+capacity ->
  bytes_at psegsAUS m a (map (Z_to_bv 8) path++[Z_to_bv 8 0]) -> Forall (fun c=>0<c<256) path ->
  CalleeSnpSH6a.hstrA R1 m1 dest n lo stack a path.
Proof.
  intros n entry cp perm addr size alg member start limit bytes chars.
  pose proof entry as [(_ & _ & _ & _ & _ & _ & _ & _ & floor & _) _].
  pose proof cp as [(_ & _ & _ & _ & heap & _) _].
  set (current:=GzCallAU.gz_blocksA lb lbl1 fk) in *.
  set (b:=ABase.HB pid base capacity) in *.
  assert (kept : In b (extra++GzCallAU.gz_blocksA lb lbl fk)) by (apply in_or_app;now right).
  assert (live : In b current) by (apply (Permutation_in b (Permutation_sym perm));now right).
  assert (fresh_live : In (GzCallAU.to_ablockS fresh) current) by (apply (Permutation_in _ (Permutation_sym perm));now left).
  pose proof (Permutation_NoDup perm (H.AI_blocks_nodup AI _ _ _ _ _ heap)) as unique.
  apply NoDup_cons_iff in unique as [diff _].
  pose proof (H.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap fresh_live live ltac:(intro eq;apply diff;rewrite eq;exact kept)) as sep.
  change (LibBlkMapA.ab3_addr fresh+LibBlkMapA.ab3_size fresh<=base \/ base+capacity<=LibBlkMapA.ab3_addr fresh) in sep.
  rewrite addr,size in sep.
  pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap live) as (floor_base & _ & top).
  change (ABase.AIMG_HI<=base) in floor_base. change (base+capacity<=ATOP) in top.
  unfold GzCallAU.GZA_PAGE in floor. pose proof (@ATOP_hi rc) as ceiling.
  destruct (GzipOpenLengthAU.range _ _ _ _ _ pid base capacity a n heap live ltac:(unfold n;lia) start limit)
    as (slack & tail & length_slack & data & clean & window & shade).
  assert (now_bytes : bytes_at psegsAUS m1 a (map (Z_to_bv 8) path++[Z_to_bv 8 0])).
  { eapply (GzipOpenStringAU.bytes resv) with (bk:=b); [exact entry|exact cp|exact member|exact start| |exact bytes].
    cbn [b ABase.ab_addr ABase.ab_size]. rewrite length_app,length_map,Nat2Z.inj_add. exact limit. }
  exists slack. unfold zlength. replace (a+Z.of_nat (length path)+1) with (a+n) by (unfold n;ring).
  repeat (split; [first [exact now_bytes|exact chars|exact tail|exact data|exact clean|exact window|exact shade
    |solve [unfold n;lia]|solve [unfold ABase.AIMG_HI in floor_base;lia]
    |solve [left;pose proof (Z.mod_pos_bound (-(a+n)) 8 ltac:(lia));lia]
    |solve [destruct sep as [x|x];[right;lia|left;Z.div_mod_to_equations;lia]]]|]).
  pose proof (Z.mod_pos_bound (-(a+n)) 8 ltac:(lia)). unfold ATOP_MAX in ceiling;lia.
Qed.
End Copy.
