(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Step Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafRebuildAU GzCallInstSAU GzDpostSeqAU GzCallAU GzWriteSAU AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfMiddleEnvironmentAU GzipPrintfOutputFieldsAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation image := psegsAUS.
Local Notation map d lib := (bmapA (DState.d_blocks d) lib).
Local Notation block := GzCallAU.to_ablockS.
Local Notation wz := (Z_to_bv 64).
Module C := GzCallInstSAU.
Module O := GzipPrintfOutputFieldsAU.

Local Lemma rw_cells_app_atD : forall (m : word -> option byte) A cs1 cs2 B,
  rw_cells psegsAUS m A cs1 -> rw_cells psegsAUS m B cs2 -> B = A + Z.of_nat (cells_size cs1) ->
  rw_cells psegsAUS m A (cs1 ++ cs2).
Proof.
  intros m A cs1 cs2 B H1 H2 E. subst B.
  apply (proj2 (Startup_kit.rw_cells_app psegsAUS m A cs1 cs2)). split; assumption.
Qed.

Lemma state_cells (m mf:word->option byte) p g pa ma ia oa nx st jk hw ef rs fn ni no ao z1 z2 z3 z4 b s q :
  let cs:=GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao z1 z2 z3 z4 in
  rw_cells image m p cs -> wmono image m mf ->
  (forall a,p<=a<p+248 -> ~(p+136<=a<p+144) -> mf (wa a)=m (wa a)) ->
  rw_cells image mf (p+136) [C8 (wz (ia+q))] ->
  rw_cells image mf p (GzStateP.gz_cells (gz_set_next_in (GpBuf q) (gz_set_in (Some(b,s)) g))
     pa ma ia oa nx st jk hw ef rs fn (ia+q) no ao z1 z2 z3 z4).
Proof.
  intros cs cells mono agree field.
  assert (part:forall i j, (forall a,p+Z.of_nat(cells_size(firstn i cs))<=a<
    p+Z.of_nat(cells_size(firstn i cs))+Z.of_nat(cells_size(firstn j (skipn i cs))) -> p<=a<p+248 /\ ~(p+136<=a<p+144)) ->
    rw_cells image mf (p+Z.of_nat(cells_size(firstn i cs))) (firstn j (skipn i cs))).
  { intros i j bound;eapply GzStateP.rw_cells_agree;[apply GzqRepCellsP.rw_cells_slice;exact cells|exact mono|].
    intros a inside;destruct (bound a inside);apply agree;assumption. }
  assert (prefix:rw_cells image mf (p+0) (firstn 26 cs)).
  { apply (part 0%nat 26%nat);intros a inside;unfold cs in inside;cbn [GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8 firstn skipn app] in inside;lia. }
  assert (suffix:rw_cells image mf (p+144) (skipn 27 cs)).
  { apply (part 27%nat 40%nat);intros a inside;unfold cs in inside;cbn [GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8 firstn skipn app] in inside;lia. }
  rewrite Z.add_0_r in prefix. set (next:=GzStateP.gz_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
  change (rw_cells image mf p (firstn 26 next++(firstn 1 (skipn 26 next)++skipn 27 next))).
  apply (rw_cells_app_atD mf p _ _ (p+136));[exact prefix| |unfold next;cbn;lia].
  apply (rw_cells_app_atD mf (p+136) _ _ (p+144));[|exact suffix|unfold next;cbn;lia].
  change (rw_cells image mf (p+136) [C8 (wz (if gz_avail_in g=?0 then ia+q else ia+q))]).
  destruct (gz_avail_in g=?0);exact field.
Qed.

Section Memory.
Context {rc:runConstT}.
Local Notation AI := (@AInstanceFSAU.AI_SA rc).
Lemma keep gd gi L R st LB lib FK m mp mf d p g b data k q r low high :
  let base:=ab3_addr k in let dst:=base+q+gz_avail_in g in let n:=gz_size g in
  GzWriteSAU.gz_whandleAU gd gi m d lib p g ->
  AMalloc_iface.AHEAP AI L R st (GzCallAU.gz_blocksA LB lib FK) m -> gz_in g=Some(b,data) -> map d lib b=Some k ->
  0<=q -> 0<=gz_avail_in g -> 0<n -> 0<=r -> q+gz_avail_in g<=n -> 2*n<=ab3_size k ->
  ATOP<=low -> low<=high ->
  munch [(p+136,p+144);(dst+n-1,dst+n)] m mp -> munch [(low,high);(dst,dst+n)] mp mf ->
  wmono image mp mf -> rw_cells image mp (p+136) [C8 (wz(base+q))] ->
  AddrAUS.img_hi<=base /\ 0<=p /\ p+248<=ATOP /\ base+2*n<=ATOP /\
  (forall x,0<=x<2^47 -> mf (wa(shadow_of x))=m (wa(shadow_of x))) /\
  (forall a,p<=a<p+248 -> ~(p+136<=a<p+144) -> mf (wa a)=m (wa a)) /\
  (forall a,base+q<=a<dst -> mf (wa a)=m (wa a)) /\
  rw_cells image mf (p+136) [C8 (wz(base+q))] /\
  GzLeafRebuildAU.gz_stw_keepA (map d lib) p (gz_set_in None g) m mf.
Proof.
  intros base dst n wh heap input mapped q0 av0 size r0 room cap floor order first second mono field.
  destruct wh as (_ & rep & _ & _ & [unique [_ ids]]).
  destruct rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & (ks & self & addr & slab) & _ & _ & _ & _ & _ & _ & _ & _ & _ & apart & _).
  assert (listed:=GzipPrintfMiddleEnvironmentAU.listed LB lib FK d).
  pose proof (listed _ _ self) as ks_in. pose proof (listed _ _ mapped) as k_in.
  pose proof (C.gzc_aheap_below_lawA AI _ _ _ _ _ (block ks) heap ks_in) as slab_bound.
  pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ (block k) heap k_in) as (img & kpos & ktop).
  change (0<=ab3_addr ks /\ 0<=ab3_size ks /\ ab3_addr ks+ab3_size ks<=ATOP) in slab_bound.
  change (ABase.AIMG_HI<=base) in img;change (0<=ab3_size k) in kpos;change (base+ab3_size k<=ATOP) in ktop.
  assert (old:=GzStateP.in_owned_in g b data input). pose proof (apart _ _ old mapped) as apart_input;fold base in apart_input.
  assert (base0:0<=base) by (unfold ABase.AIMG_HI in img;lia).
  assert (pwin:0<=p /\ p+248<=ATOP) by lia.
  assert (ceiling:=@ATOP_hi rc).
  assert (hold:forall a,0<=a<2^64 -> ~(p+136<=a<p+144) -> ~(dst<=a<dst+n) -> ~(low<=a<high) -> mf (wa a)=m (wa a)).
  { intros a a_unsigned np nd ns. transitivity (mp (wa a));[apply second|apply first];rewrite wa_unsigned by lia;
    cbn [outside fst snd];repeat split;lia. }
  assert (shadow:forall x,0<=x<2^47 -> mf (wa (shadow_of x))=m (wa (shadow_of x))).
  { intros client_addr xbound.
    pose proof (C.gzc_aheap_off_shadowA AI _ _ _ _ _ ks client_addr heap ks_in xbound) as off_self.
    pose proof (C.gzc_aheap_off_shadowA AI _ _ _ _ _ k client_addr heap k_in xbound) as off_input.
    pose proof (O.gzv_shadow_belowA client_addr low xbound ltac:(pose proof (@ATOP_lo rc);unfold HIGHMEM_LO in *;lia)).
    fold base in off_input. apply hold;[exact (GzDpostSeqAU.sh_addrA client_addr xbound)|lia|unfold dst;lia|lia]. }
  assert (state_same:forall a,p<=a<p+248 -> ~(p+136<=a<p+144) -> mf (wa a)=m (wa a)).
  { intros a inside np;apply hold;[lia|exact np|unfold dst;lia|lia]. }
  split;[exact img|]. split;[lia|]. split;[lia|]. split;[lia|]. split;[exact shadow|]. split;[exact state_same|]. split.
  - intros a inside;apply hold;unfold dst in *;lia.
  - split.
    + eapply GzStateP.rw_cells_agree;[exact field|exact mono|]. intros a inside;apply second;cbn [cells_size csize] in inside;rewrite wa_unsigned by lia;cbn [outside fst snd];repeat split;unfold dst;lia.
    + split;[|split].
      * intros a [inside|(id & kb & owns & lookup & range)] nw.
        -- apply state_same;[exact inside|unfold GzStateP.gz_state_w in nw;lia].
        -- destruct (O.gzv_owned0A g b data input unique id owns) as [previous unequal]. pose proof (listed _ _ lookup) as member.
           pose proof (C.gzc_aheap_below_lawA AI _ _ _ _ _ (block kb) heap member) as kb_bound.
           change (0<=ab3_addr kb /\ 0<=ab3_size kb /\ ab3_addr kb+ab3_size kb<=ATOP) in kb_bound.
           apply hold;[lia|unfold GzStateP.gz_state_w in nw;lia| |lia]. intros overlap.
           assert (equal:=C.gzc_aheap_blk_eqA AI _ _ _ _ _ kb k a heap member k_in range ltac:(fold base;unfold dst in overlap;lia)).
           subst kb. apply unequal. apply (ids id b k k);[right;exact previous|right;exact old|exact lookup|exact mapped|reflexivity].
      * intros a [inside|(id & kb & owns & lookup & range)]. apply shadow;lia.
        pose proof (C.gzc_aheap_below_lawA AI _ _ _ _ _ (block kb) heap (listed _ _ lookup)) as kb_bound.
        change (0<=ab3_addr kb /\ 0<=ab3_size kb /\ ab3_addr kb+ab3_size kb<=ATOP) in kb_bound;apply shadow;lia.
      * intros id kb owns lookup. pose proof (C.gzc_aheap_below_lawA AI _ _ _ _ _ (block kb) heap (listed _ _ lookup)) as kb_bound.
        change (0<=ab3_addr kb /\ 0<=ab3_size kb /\ ab3_addr kb+ab3_size kb<=ATOP) in kb_bound;apply shadow;lia.
Qed.
End Memory.
