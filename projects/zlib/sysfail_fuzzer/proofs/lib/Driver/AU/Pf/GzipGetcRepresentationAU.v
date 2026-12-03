(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac RunConst FP Mem Cells Frame Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsM GzRdOpsMF GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU GzLeafKeepAU GzRepsCKeepAU
  GzStateRewinAU GzLeafRebuildAU GzRepsCAU GzWriteSAU GzCallAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcBufferAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
Import ListNotations.
Local Open Scope Z_scope.
Module G := GzStateAU.
Module C := GzCallInstSAU.
Module P := GzStateP.
Module W := GzStateRewinAU.
Module RB := GzLeafRebuildAU.
Local Notation image := psegsAUS.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation stores := GzipGetcBufferAU.stores.
Local Notation wz := (Z_to_bv 64).
Local Notation take := GzRdOpsM.gz_take1.
Local Notation value g := (GzRdOpsM.gz_out_at g (gz_next g)).
Local Notation cursor g oa := (oa+gz_next g).

Local Lemma one_byte (s:list Z) i :
  (i<length s)%nat -> firstn 1 (skipn i s)=[nth i s 0].
Proof. revert i. induction s as [|x s IH];intros [|i] b;cbn in *;try lia;try reflexivity. apply IH;lia. Qed.

Local Lemma live_byte m L id s oa nx have :
  G.buf_okA m L (Some (id,s)) oa nx (nx+have) -> 0<have ->
  rw_cells image m (oa+nx) [C1 (Z_to_bv 8 (nth (Z.to_nat nx) s 0))].
Proof.
  intros buffer pending. pose proof buffer as (_ & range & size & _).
  destruct (W.buf_okA_sub m L (Some (id,s)) oa nx (nx+have) nx (nx+1) buffer ltac:(lia) ltac:(lia) ltac:(lia))
    as (_ & _ & _ & (j1 & j2 & cells) & _).
  replace (nx+1-nx) with 1 in cells by lia.
  pose proof (proj2 (proj1 (rw_cells_app image m oa [CB (Z.to_nat nx) j1] _ ) cells)) as suffix.
  cbn [cells_size csize] in suffix. rewrite Nat.add_0_r,Z2Nat.id in suffix by lia.
  pose proof (proj1 (proj1 (rw_cells_app image m (oa+nx) [_] [_]) suffix)) as byte_cell.
  unfold gz_slice in byte_cell. replace (nx+1-nx) with 1 in byte_cell by lia.
  rewrite one_byte in byte_cell by lia. apply rdk_cb1_c1. exact byte_cell.
Qed.

Local Lemma keep L p g m mm :
  gz_blkA m p ->
  (forall b k,In b (gz_ownedA g) -> L b=Some k ->
    0<ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<2^47) ->
  munch (stores p) m mm -> RB.gz_stw_keepA L p g m mm.
Proof.
  intros (_ & _ & geo) owned written.
  assert (pr:0<=p /\ p+248<=2^47) by (unfold amem_rng,SHB,HIGHMEM_LO in geo;lia).
  assert (ar:forall a,p<=a<p+248 \/ gz_blks_fpA L (gz_ownedA g) a -> 0<=a<2^47).
  { intros a [self|(b & k & member & mapped & within)];[lia|].
    specialize (owned _ _ member mapped);lia. }
  assert (shadow:forall a,0<=a<2^47 -> mm (wa (shadow_of a))=m (wa (shadow_of a))).
  { intros a bound. assert (band:SHB<=shadow_of a<HIGHMEM_LO)
      by (unfold shadow_of,SHB,HIGHMEM_LO;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
    apply written. rewrite wa_unsigned by (unfold SHB,HIGHMEM_LO in band;lia).
    cbn [stores outside fst snd]. unfold amem_rng in geo;intuition lia. }
  split.
  - intros a reg outside_state. apply written. rewrite wa_unsigned by (specialize (ar _ reg);lia).
    unfold P.gz_state_w in outside_state. cbn [stores outside fst snd];intuition lia.
  - split;[intros a reg;apply shadow,ar;exact reg|].
    intros b k member mapped. specialize (owned _ _ member mapped). apply shadow;lia.
Qed.

Section Representation.
Context {rc:runConstT}.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (AMalloc_iface.AHEAP AI).
Local Notation blocks := GzCallAU.gz_blocksA.
Local Notation ablock := GzCallAU.to_ablockS.
Lemma pending L R st lb lib fk m d p g :
  heap L R st (blocks lb lib fk) m -> handle m d lib p g ->
  gz_mode g=GZ_READ -> 0<gz_have g ->
  0<gz_have g<2^31 /\ -2^63<=gz_pos g<2^63-1 /\ 0<=value g<256 /\
  gz_blkA m p /\ rw_cells image m p [C4 (wz (gz_have g))] /\ rw_cells image m (p+16) [C8 (wz (gz_pos g))] /\
  exists addr marker, rw_cells image m (p+8) [C8 (wz addr)] /\
    rw_cells image m addr [C1 (Z_to_bv 8 (value g))] /\ 0<addr<2^47 /\ (addr<p \/ p+24<=addr) /\
    0<=marker<8 /\ (marker=0 \/ addr mod 8<marker) /\
    ov_read_bytes image m (wa (shadow_of addr)) 1=Some [Z_to_bv 8 marker] /\
    rng R addr 1 /\ rng R (shadow_of addr) 1 /\
    forall mm, munch (stores p) m mm -> wmono image m mm ->
      rw_cells image mm p [C4 (wz (gz_have g-1))] ->
      rw_cells image mm (p+8) [C8 (wz (addr+1))] ->
      rw_cells image mm (p+16) [C8 (wz (gz_pos g+1))] -> handle mm d lib p (take g).
Proof.
  intros hp [[rep [rd wr]] in_heap] read have.
  set (lm:=bmapA (DState.d_blocks d) lib) in *.
  pose proof (rd read) as (rh & laws).
  pose proof rep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao &
    pad & pad2 & zr1 & zr2 & self & cells & l1 & l2 & l3 & l4 & range & rest & buf & modes & apart & blk).
  pose proof rh as (_ & _ & bufs & _ & sizes & _ & _ & _ & _ & _ & _ & _ & _ & _ & maxsz & _).
  specialize (sizes have) as (nx_lo & nx_hi).
  destruct bufs as [(empty & _)|(size & bi & si & bo & so & in_b & in_len & out_b & out_len)];[lia|].
  assert (listed:forall b k,In b (gz_ownedA g) -> lm b=Some k -> In (ablock k) (blocks lb lib fk)).
  { intros b k member mapped. apply in_or_app;left. apply in_map,in_or_app;right.
    eapply G.gz_in_heapA_blk;[exact in_heap|right;exact member|exact mapped]. }
  assert (geometry:forall b k,In b (gz_ownedA g) -> lm b=Some k ->
    0<ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<2^47).
  { intros b k member mapped. specialize (listed _ _ member mapped).
    pose proof (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ hp listed) as below.
    pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ hp listed) as (base & _).
    assert (pos:0<ABase.ab_addr (ablock k)) by (unfold ABase.AIMG_HI in base;lia).
    pose proof (@RunDraw.atop_range rc). cbn [ablock ABase.ab_addr ABase.ab_size] in below,pos.
    unfold ab3_addr,ab3_size;lia. }
  assert (bounds:-2^63<=gz_pos g<2^63-1).
  { pose proof (proj1 (proj2 range)) as pr.
    assert (pb:gz_posbound g) by (unfold gz_ranges in range;tauto).
    unfold gz_posbound,GZ_OFF_MAX in pb. unfold gz_s64 in pr;lia. }
  split;[lia|]. split;[exact bounds|]. split.
  { apply GzRdOpsMF.take1_byte;[exact rh|unfold gz_ranges in range;tauto|exact have]. }
  split;[exact blk|].
  assert (live:P.gz_next_live g=true).
  { unfold P.gz_next_live,P.gz_rd;rewrite read,Z.eqb_refl. apply Z.ltb_lt;exact have. }
  unfold P.gz_cells,P.c4,P.c8 in cells. rewrite live in cells.
  rdk_split_groups cells [1;1;1;1;28]%nat.
  split;[assumption|]. split;[assumption|].
  assert (bufs:P.gz_bufs g=true) by (unfold P.gz_bufs;apply negb_true_iff,Z.eqb_neq;lia).
  pose proof rest as (_ & _ & _ & _ & buffers & _).
  pose proof (proj2 (buffers bufs)) as out.
  assert (window:gz_out_live g=(gz_next g,gz_next g+gz_have g))
    by (unfold gz_out_live;rewrite read,Z.eqb_refl,(proj2 (Z.ltb_lt _ _) have);reflexivity).
  rewrite window,out_b in out;cbn [fst snd] in out.
  pose proof out as ((k & mapped & loc & room) & _ & _ & _ & marked & _).
  pose proof (P.in_owned_out g bo so out_b) as member.
  pose proof (geometry bo k member mapped) as kr. pose proof (apart bo k member mapped) as different.
  pose proof (C.gzc_aheap_fp_lawA AI _ _ _ _ _ k hp (listed bo k member mapped)) as (dr & sr).
  rewrite loc in dr,sr,kr,different.
  destruct (shz_read image m oa (Z.of_nat (length so)) (cursor g oa) ltac:(lia) ltac:(lia) ltac:(lia) marked ltac:(lia))
    as (marker & marker_read & allowed).
  exists (cursor g oa),marker. split;[assumption|]. split.
  { unfold GzRdOpsM.gz_out_at;rewrite out_b. eapply live_byte;[exact out|exact have]. }
  split;[lia|]. split;[lia|]. split;[unfold addr_ok in allowed;lia|]. split;[unfold addr_ok in allowed;tauto|].
  split.
  { rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.ov_rdn.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.rdn_unfold. rewrite marker_read. reflexivity. }
  split;[eapply rng_sub;[exact dr|lia|lia]|]. split.
  { eapply rng_sub;[exact sr| |];unfold shadow_of,nshz;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia. }
  intros mm written writable count ptr pos.
  split;[|exact in_heap]. split;[|split;[intro _mode;split;[now apply GzRdOpsMF.take1_rhinv|exact laws]|intro w;unfold GZ_READ,GZ_WRITE in *;change (gz_mode g=31153) in w;lia]].
  eapply (RB.gzrepA_rebuild gd gi m mm lm p g (take g) pa ma ia oa (cursor g oa+1) st0 jk hw ef rs fn ni no ao pad pad2 zr1 zr2);
    try solve [eassumption|apply GzRdOpsMF.take1_ranges;assumption].
  - apply GzLeafKeepAU.gz_defrep_frame_of_keepA, GzRepsCKeepAU.gz_defrepCA_keepA.
  - apply GzLeafKeepAU.gz_infrep_frame_of_keepA, GzRepsCKeepAU.gz_infrepCA_keepA.
  - repeat split;try reflexivity. now left.
  - eapply W.gzrestA_rewin_out;try solve [exact rest|reflexivity].
    unfold P.gz_win_in;rewrite window. unfold gz_out_live. change (gz_mode (take g)) with (gz_mode g).
    change (gz_have (take g)) with (gz_have g-1). change (gz_next (take g)) with (gz_next g+1).
    rewrite read,Z.eqb_refl. destruct (Z.ltb_spec 0 (gz_have g-1));[right;cbn [fst snd];lia|left;reflexivity].
  - eapply keep;[exact blk|exact geometry|exact written].
  - assert (pad_keep:rw_cells image mm (p+4) [CB 4 pad]).
    { eapply rw_cells_transport;[eassumption|exact written|exact writable|cbn [stores disjoint_from cells_size csize fst snd];intuition lia]. }
    match goal with H:rw_cells _ m (p+24) ?cs |- _ => assert (tail:rw_cells image mm (p+24) cs) by
      (eapply rw_cells_transport;[exact H|exact written|exact writable|cbn [stores disjoint_from fst snd];intuition lia]) end.
    unfold P.gz_cells,P.c4,P.c8. rewrite (GzRdOpsMF.take1_pos g range have).
    change (gz_next (take g)) with (gz_next g+1). change (gz_have (take g)) with (gz_have g-1).
    replace (if P.gz_next_live (take g) then oa+(gz_next g+1) else cursor g oa+1)
       with (cursor g oa+1) by (destruct (P.gz_next_live (take g));lia).
    rdk_join_groups [1;1;1;1;28]%nat.
Qed.
End Representation.
