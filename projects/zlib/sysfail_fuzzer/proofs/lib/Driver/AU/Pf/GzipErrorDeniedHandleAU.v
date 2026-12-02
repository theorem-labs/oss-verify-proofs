(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec Step RunConst Cells Mem Frame ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU GzCallAU GzLeafKeepAU GzLeafRebuildAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipHandleKeepAU GzErrorNullKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
Import ListNotations.
Local Open Scope Z_scope.

Section Denied.
 Context {rc : runConstT}.
 Variable AI : AMalloc_iface.AMallocIface.
 Lemma rebuild defrep infrep L R st L' R' st' LB LBL FK m m' map p g :
   GzLeafKeepAU.GZA_DEFREP_HEAP_KEEP defrep -> GzLeafKeepAU.GZA_INFREP_HEAP_KEEP infrep ->
   AMalloc_iface.AHEAP AI L R st (GzCallAU.gz_blocksA LB LBL FK) m ->
   AMalloc_iface.AHEAP AI L' R' st' (GzCallAU.gz_blocksA LB LBL FK) m' ->
   GzLeafStateAU.gzrepA defrep infrep m map p g -> gz_in_heapA map g LBL -> gz_msg g = GzNoMsg ->
   (forall k a, In k LBL -> ab3_addr k <= a < ab3_addr k + ab3_size k ->
       ~ (p + 120 <= a < p + 124) -> ~ (p + 128 <= a < p + 136) ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
   rw_cells psegsAUS m' (p + 120) [C4 (Z_to_bv 64 (-4))] ->
   rw_cells psegsAUS m' (p + 128) [C8 (Z_to_bv 64 0)] ->
   GzLeafStateAU.gzrepA defrep infrep m' map p (GzErrorNullKitSAU.gzerr_nullA g Z_MEM_ERROR).
 Proof.
   intros def_keep inf_keep heap heap' before owned no_msg kept err_cell msg_cell.
   pose proof before as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
      & self & cells & l1 & l2 & l3 & l4 & ranges & rest & bufs & mode & apart & blk).
   assert (zero : ma = 0).
   { destruct rest as (_ & _ & _ & msg & _). unfold GzLeafStateAU.msg_okA in msg. now rewrite no_msg in msg. }
   subst ma.
   set (g' := GzErrorNullKitSAU.gzerr_nullA g Z_MEM_ERROR).
   assert (same : gz_blks g' = gz_blks g) by exact (GzErrorNullKitSAU.gzerr_null_blksA g Z_MEM_ERROR no_msg).
   assert (same_owned : gz_ownedA g' = gz_ownedA g) by (unfold gz_ownedA; now rewrite same).
   destruct (GzipHandleKeepAU.through_error AI L R st L' R' st' LB LBL LBL FK m m' map p g
      Z_MEM_ERROR GzNoMsg 0 pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
      heap heap' (fun _ k => k) self owned kept err_cell msg_cell cells l1 l2) as (rw & stw0 & copied).
   assert (stw : GzLeafRebuildAU.gz_stw_keepA map p g' m m').
   { unfold GzLeafRebuildAU.gz_stw_keepA in *. now rewrite same_owned. }
   eapply (GzLeafKeepAU.gzrepA_rebuild_dropK defrep infrep m m' map map p g g' pa 0 ia oa nx st0 jk hw ef rs fn ni no ao
               pad1 pad2 zr1 zr2); [exact def_keep|exact inf_keep|exact before|apply GzErrorNullKitSAU.gzerr_null_sameA|
                 reflexivity| | |exact bufs|exact mode|exact l1|exact l2|exact l3|exact l4| |exact stw|].
   - eapply GzErrorNullKitSAU.gzerr_null_restA; [exact no_msg|exact rest].
   - apply GzErrorNullKitSAU.gzerr_null_rangesA; [exact ranges|unfold gz_s32, Z_MEM_ERROR; lia].
   - unfold GzLeafKeepAU.gz_wkeepA. rewrite same_owned. exact rw.
   - exact copied.
 Qed.
End Denied.
