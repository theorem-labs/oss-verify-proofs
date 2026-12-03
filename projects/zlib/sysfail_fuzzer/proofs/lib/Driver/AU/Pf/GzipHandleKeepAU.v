(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec Step RunConst Cells Mem Frame ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzFreeStepSAU GzLeafStateAU GzCallAU GzLeafKeepAU GzLeafRebuildAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDirectMemoryAU GzErrorCellsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
Import ListNotations.
Local Open Scope Z_scope.

Section Keep.
 Context {rc : runConstT}.
 Variable AI : AMalloc_iface.AMallocIface.
 Lemma through_error L R st L' R' st' LB LBL LBL' FK m m' map p g err msg addr pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 :
   AMalloc_iface.AHEAP AI L R st (GzCallAU.gz_blocksA LB LBL FK) m ->
   AMalloc_iface.AHEAP AI L' R' st' (GzCallAU.gz_blocksA LB LBL' FK) m' ->
   (forall k, In k LBL -> In k LBL') ->
   blk_isA map (gz_self g) p 248 -> gz_in_heapA map g LBL ->
   (forall k a, In k LBL -> ab3_addr k <= a < ab3_addr k + ab3_size k ->
       ~ (p + 120 <= a < p + 124) -> ~ (p + 128 <= a < p + 136) ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
   rw_cells psegsAUS m' (p+120) [C4 (Z_to_bv 64 err)] -> rw_cells psegsAUS m' (p+128) [C8 (Z_to_bv 64 addr)] ->
   rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
   length pad1 = 4%nat -> length pad2 = 4%nat ->
   GzLeafKeepAU.gz_wkeepA (fun a => p <= a < p + 248 \/ gz_blks_fpA map (gz_ownedA g) a) m m' /\
   GzLeafRebuildAU.gz_stw_keepA map p g m m' /\
   rw_cells psegsAUS m' p (GzStateP.gz_cells (gz_set_errmsg err msg g) pa addr ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2).
 Proof.
   intros heap heap' survives self owned kept err_cell msg_cell cells l1 l2.
   assert (into : forall b, In b (gz_ownedA g) -> In b (gz_blks g)).
   { intros b h. change (In b (gz_self g :: gz_ownedA g)). right. exact h. }
   assert (listed : forall a, p <= a < p + 248 \/ gz_blks_fpA map (gz_ownedA g) a ->
                exists k, In k LBL /\ ab3_addr k <= a < ab3_addr k + ab3_size k).
   { intros a [state|(b & k & in_g & at_b & inside)].
     - eapply GzipDirectMemoryAU.footprint_block; [exact self|exact owned|now left].
     - exists k. split; [exact (GzLeafStateAU.gz_in_heapA_blk map g LBL b k owned (into b in_g) at_b)|exact inside]. }
   assert (agree : forall a, p <= a < p + 248 \/ gz_blks_fpA map (gz_ownedA g) a ->
       ~ (p + 120 <= a < p + 124) -> ~ (p + 128 <= a < p + 136) ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)).
   { intros a in_handle. destruct (listed a in_handle) as (k & live & inside). exact (kept k a live inside). }
   assert (rw : forall a, (p <= a < p + 248 \/ gz_blks_fpA map (gz_ownedA g) a) ->
             wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None).
   { intros a in_handle old.
     destruct (Z_le_dec (p+120) a), (Z_lt_dec a (p+124)), (Z_le_dec (p+128) a), (Z_lt_dec a (p+136));
       first [exact (proj2 (agree a in_handle ltac:(lia) ltac:(lia)) old)
             |let h := fresh in pose proof (stk_of_rw_cells psegsAUS m' _ _ err_cell) as (_ & _ & h);
                 apply (proj1 (h a ltac:(cbn; lia)))
             |let h := fresh in pose proof (stk_of_rw_cells psegsAUS m' _ _ msg_cell) as (_ & _ & h);
                 apply (proj1 (h a ltac:(cbn; lia)))]. }
   assert (sh : forall k, In k LBL -> 0 < ab3_size k /\ forall a, ab3_addr k <= a < ab3_addr k + ab3_size k ->
                                  m' (wa (shadow_of a)) = m (wa (shadow_of a))).
   { intros k live.
     assert (member : forall xs, In k xs -> In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB xs FK)).
     { intros xs ik. unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. now right. }
     destruct k as [[pid base] n]. pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ pid base n heap (member _ live)) as [bound _].
     split; [change (0 < n); lia|]. intros a range. eapply GzFreeStepSAU.gz_blk_shadow_sameA;
       [exact heap|exact heap'|exact (member _ live)|exact (member _ (survives _ live))|exact range]. }
   assert (stw : GzLeafRebuildAU.gz_stw_keepA map p g m m').
   { unfold GzLeafRebuildAU.gz_stw_keepA.
     split; [|split].
     - intros a covered off. unfold GzStateP.gz_state_w in off. exact (proj1 (agree a covered ltac:(lia) ltac:(lia))).
     - intros a covered. destruct (listed a covered) as (k & live & inside). exact (proj2 (sh k live) a inside).
     - intros b k hb hk. destruct (sh k (GzLeafStateAU.gz_in_heapA_blk _ _ _ _ _ owned (into b hb) hk)) as [pos hold].
       apply hold. lia. }
   assert (transfer : forall a cs, rw_cells psegsAUS m a cs -> p <= a -> a + Z.of_nat (cells_size cs) <= p+248 ->
             (a + Z.of_nat (cells_size cs) <= p+120 \/ p+124 <= a) ->
             (a + Z.of_nat (cells_size cs) <= p+128 \/ p+136 <= a) -> rw_cells psegsAUS m' a cs).
   { intros a cs old lo hi e1 e2. eapply GzLeafKeepAU.rw_cells_agree_wkA; [exact old| |].
     - intros x hx. cbv beta in hx. apply rw. left. lia.
     - intros x hx. cbv beta in hx. assert (inside : p <= x < p + 248) by lia.
       apply (proj1 (agree x (or_introl inside) ltac:(lia) ltac:(lia))). }
   split; [exact rw|]. split; [exact stw|].
   destruct (GzErrorCellsSAU.ge_cells_split psegsAUS m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
               cells l1 l2) as (c0 & c1 & c2 & c3 & c4 & c5 & c6).
   eapply (GzErrorCellsSAU.ge_cells_join psegsAUS m' p g (gz_set_errmsg err msg g) pa ma addr ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2);
     [apply GzErrorCellsSAU.ge_cells_errmsg|exact l1| | | |exact err_cell| |exact msg_cell|];
     eapply transfer; first [eassumption|change (Z.of_nat (cells_size _)) with 32; lia|
          change (Z.of_nat (cells_size _)) with 80; lia|change (Z.of_nat (cells_size _)) with 112; lia|cbn; lia].
 Qed.
End Keep.
