(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac RunConst FP Mem Cells Frame Walk Arr SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzipBufferedRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU GzStateRewinAU GzRepsCAU GzWriteSAU GzCallAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a CalleeF6a.
Import ListNotations.
Local Open Scope Z_scope.
Module P := GzStateP.
Module C := GzCallInstSAU.
Local Notation image := psegsAUS.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation wz := (Z_to_bv 64).

Lemma slice m lm id s base next have n :
  GzStateAU.buf_okA m lm (Some (id,s)) base next (next+have) -> 0<n<=have ->
  bytes_at image m (base+next) (P.zbytes (firstn (Z.to_nat n) (skipn (Z.to_nat next) s))).
Proof.
  intros buffer count. pose proof buffer as (_ & window & limit & _).
  destruct (GzStateRewinAU.buf_okA_sub m lm (Some (id,s)) base next (next+have) next (next+n)
    buffer ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & _ & (j1 & j2 & cells) & _).
  pose proof (proj2 (proj1 (rw_cells_app image m base [CB (Z.to_nat next) j1] _) cells)) as suffix.
  cbn [cells_size csize] in suffix. rewrite Nat.add_0_r,Z2Nat.id in suffix by lia.
  pose proof (proj1 (proj1 (rw_cells_app image m (base+next) [_] [_]) suffix)) as part.
  apply rw_cells_bytes_at in part. cbn [cells_bytes cbytes] in part. rewrite app_nil_r in part.
  unfold gz_slice in part. replace (next+n-next) with n in part by lia. exact part.
Qed.

Section Source.
Context {rc:runConstT}.
Lemma output L R st lb lib fk m d p g n :
  AMalloc_iface.AHEAP AI L R st (GzCallAU.gz_blocksA lb lib fk) m ->
  handle m d lib p g -> gz_mode g=GZ_READ -> 0<n<=gz_have g ->
  gz_have g<2^31 /\ -2^31<=gz_err g<2^31 /\ gz_blkA m p /\
  rw_cells image m p [C4 (wz (gz_have g))] /\ rw_cells image m (p+16) [C8 (wz (gz_pos g))] /\
  rw_cells image m (p+112) [C8 (wz (gz_skip g))] /\ rw_cells image m (p+120) [C4 (wz (gz_err g))] /\
  exists cursor id k, In id (gz_ownedA g) /\ bmapA (DState.d_blocks d) lib id=Some k /\
    ab3_addr k<=cursor /\ cursor+n<=ab3_addr k+ab3_size k /\
    rw_cells image m (p+8) [C8 (wz cursor)] /\
    bytes_at image m cursor (P.zbytes (GzipBufferedRead.bytes g n)) /\
    shz image m cursor n /\ rng R cursor n /\ Callee6a.asan_win m cursor n /\ CalleeF6a.win_shad_rng R cursor n.
Proof.
  intros hp [[rep [rd _]] in_heap] read take.
  pose proof (proj1 (rd read)) as rh.
  pose proof rh as (_ & _ & bufs & _ & sizes & _ & _ & _ & _ & _ & _ & _ & _ & _ & maxsz & _).
  specialize (sizes ltac:(lia)) as (nx_lo & nx_hi).
  destruct bufs as [(empty & _)|(size & bi & si & bo & so & in_b & in_len & out_b & out_len)];[lia|].
  destruct rep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao &
    pad & pad2 & zr1 & zr2 & self & cells & l1 & l2 & l3 & l4 & ranges & rest & _ & _ & _ & block).
  assert (live:P.gz_next_live g=true).
  { unfold P.gz_next_live,P.gz_rd;rewrite read,Z.eqb_refl. apply Z.ltb_lt;lia. }
  unfold P.gz_cells,P.c4,P.c8 in cells. rewrite live in cells.
  rdk_split_groups cells [1;1;1;1;18;1;1;8]%nat.
  split;[lia|]. split;[exact (rdk_ranges_err g ranges)|].
  split;[exact block|]. do 4 (split;[assumption|]).
  assert (bufs:P.gz_bufs g=true) by (unfold P.gz_bufs;apply negb_true_iff,Z.eqb_neq;lia).
  destruct rest as (_ & _ & _ & _ & buffers & _).
  pose proof (proj2 (buffers bufs)) as out.
  assert (positive:0<gz_have g) by lia.
  assert (window:gz_out_live g=(gz_next g,gz_next g+gz_have g))
    by (unfold gz_out_live;rewrite read,Z.eqb_refl,(proj2 (Z.ltb_lt _ _) positive);reflexivity).
  rewrite window,out_b in out;cbn [fst snd] in out.
  pose proof out as ((k & mapped & loc & room) & _ & _ & _ & marked & region).
  pose proof (P.in_owned_out g bo so out_b) as owned.
  assert (listed:In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk)).
  { apply in_or_app;left;apply in_map,in_or_app;right. eapply GzStateAU.gz_in_heapA_blk;[exact in_heap|right;exact owned|exact mapped]. }
  pose proof (C.gzc_aheap_fp_lawA AI _ _ _ _ _ k hp listed) as (fp & shadow).
  pose proof (C.gzc_aheap_winA AI 0 ltac:(split;apply Z.leb_le;reflexivity) _ _ _ _ _ k (oa+gz_next g) n hp listed ltac:(lia) ltac:(lia) ltac:(lia)) as allowed.
  exists (oa+gz_next g),bo,k. split;[exact owned|]. split;[exact mapped|]. split;[lia|]. split;[lia|].
  split;[assumption|]. split.
  - unfold GzipBufferedRead.bytes. rewrite out_b. eapply slice;[exact out|exact take].
  - split;[eapply A_dkitF.shz_sub;[exact marked|unfold amem_rng,SHB,HIGHMEM_LO in region;lia|lia|lia|lia]|].
    split;[eapply rng_sub;[exact fp|lia|lia]|exact allowed].
Qed.
End Source.
