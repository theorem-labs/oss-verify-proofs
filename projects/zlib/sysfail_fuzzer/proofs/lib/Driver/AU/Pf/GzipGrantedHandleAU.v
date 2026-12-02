(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Frame Step RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipMessageBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU GzCallAU GzLeafKeepAU GzLeafRebuildAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipHandleKeepAU GzErrorCaseDPathSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
Import ListNotations.
Local Open Scope Z_scope.

Section Handle.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Lemma rebuild defrep infrep L R st R' st' LB LBL FK fresh m m' map new p g id err text addr :
  GzLeafKeepAU.GZA_DEFREP_HEAP_KEEP defrep -> GzLeafKeepAU.GZA_INFREP_HEAP_KEEP infrep ->
  AMalloc_iface.AHEAP AI L R st (GzCallAU.gz_blocksA LB LBL FK) m ->
  AMalloc_iface.AHEAP AI L R' st' (GzCallAU.gz_blocksA LB (fresh::LBL) FK) m' ->
  GzLeafStateAU.gzrepA defrep infrep m map p g -> gz_in_heapA map g LBL ->
  gz_msg g = GzNoMsg -> err <> Z_MEM_ERROR -> gz_s32 err -> Forall (fun c => 0 < c < 256) text ->
  (forall k a, In k LBL -> ab3_addr k <= a < ab3_addr k + ab3_size k ->
       ~ (p+120 <= a < p+124) -> ~ (p+128 <= a < p+136) ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
  (forall b k, map b = Some k -> new b = Some k) -> new id = Some fresh ->
  ab3_addr fresh = addr -> ab3_size fresh = gz_msg_size g text -> (addr+gz_msg_size g text <= p \/ p+248 <= addr) ->
  rw_cells psegsAUS m' (p+120) [C4 (Z_to_bv 64 err)] -> rw_cells psegsAUS m' (p+128) [C8 (Z_to_bv 64 addr)] ->
  let out := gz_path g ++ [58;32] ++ text in
  rw_cells psegsAUS m' addr [CB (length out + 1) (GzStateP.zbytes (out ++ [0]))] -> GzLeafStateAU.blk_shA m' addr (gz_msg_size g text) ->
  GzLeafStateAU.gzrepA defrep infrep m' new p (gz_set_errmsg err (GzMsg id out) g).
Proof.
  intros def_keep inf_keep old_heap new_heap before in_heap no_old not_oom err_range chars kept preserve fresh_cell
    fresh_addr fresh_size apart_new err_cell msg_cell out bytes shadow.
  destruct before as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
    self & cells & len1 & len2 & len3 & len4 & bounds & rest & buffers & mode & apart & (align & sh & app)).
  assert (zero : ma = 0).
  { pose proof rest as (_ & _ & _ & msg & _). unfold GzLeafStateAU.msg_okA in msg. now rewrite no_old in msg. }
  subst ma.
  destruct (GzipHandleKeepAU.through_error AI L R st L R' st' LB LBL (fresh::LBL) FK m m' map p g err (GzMsg id out) addr
    pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 old_heap new_heap (fun k i => or_intror i)
    self in_heap kept err_cell msg_cell cells len1 len2) as (writable & framed & fields).
  assert (known : forall b, In b (gz_ownedA g) -> new b = map b).
  { intros b listed. destruct (proj1 (proj2 in_heap) b (or_intror listed)) as (k & found & _).
    now rewrite (preserve _ _ found),found. }
  pose proof (GzLeafKeepAU.gzrestA_wkeep_L defrep infrep m m' map new p g pa 0 ia oa def_keep inf_keep rest
    apart writable known framed) as (path_block & path_data & path_clean & _ & buf_rep & stream_rep).
  assert (out_size : Z.of_nat (length out)+1 = gz_msg_size g text) by (unfold out,gz_msg_size; rewrite !length_app; cbn; lia).
  assert (characters : Forall (fun c => 0 < c < 256) out).
  { unfold out. apply Forall_app. split; [exact (GzErrorCaseDPathSAU.gecdo_path_bytesA g bounds)|]. constructor; [lia|]. constructor; [lia|exact chars]. }
  exists pa,addr,ia,oa,nx,st0,jk,hw,ef,rs,fn,ni,no,ao,pad1,pad2,zr1,zr2.
  split; [destruct self as (k & found & rel); exists k; exact (conj (preserve _ _ found) rel)|].
  split; [exact fields|]. split; [exact len1|]. split; [exact len2|]. split; [exact len3|]. split; [exact len4|].
  split; [apply GzipMessageBlocks.ranges; assumption|].
  split.
  - split; [exact path_block|]. split; [exact path_data|]. split; [exact path_clean|]. split; [|exact (conj buf_rep stream_rep)].
    split; [exact not_oom|]. split; [exists fresh; split; [exact fresh_cell|]; split; [exact fresh_addr|lia]|].
    split; [exact bytes|now rewrite out_size].
  - split; [exact buffers|]. split; [exact mode|]. split.
    + intros b k member mapped. destruct (GzipMessageBlocks.owned g err id out b no_old member) as [->|old].
      * rewrite fresh_cell in mapped. injection mapped as <-. lia.
      * apply (apart b k old). rewrite <- (known b old). exact mapped.
    + split; [exact align|]. split; [|exact app].
      pose proof (rw_cells_bound psegsAUS m p _ cells) as [low _].
      apply (GzLeafStateAU.shz0_agreeA psegsAUS m m' p 248 low ltac:(lia) sh).
      intros x inside. apply (proj1 (proj2 framed)). now left.
Qed.
End Handle.
