(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac RunConst FP Mem Cells Frame Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsMF GzReadM GzipBufferedRead SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU GzLeafKeepAU GzRepsCKeepAU
  GzStateRewinAU GzLeafRebuildAU GzRepsCAU GzWriteSAU GzCallAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcBufferAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
Import ListNotations.
Local Open Scope Z_scope.
Module P := GzStateP.
Module W := GzStateRewinAU.
Module RB := GzLeafRebuildAU.
Local Notation image := psegsAUS.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation wz := (Z_to_bv 64).
Local Notation consumed := GzipBufferedRead.consumed.

Lemma position g n : gz_ranges g -> 0<n<=gz_have g ->
  gz_pos (consumed g n)=gz_pos g+n.
Proof.
  intros range count. change (SysState.s64 (gz_pos g+n)=gz_pos g+n).
  pose proof (proj1 (proj2 range)) as pos.
  assert (bound:gz_posbound g) by (unfold gz_ranges in range;tauto).
  unfold gz_posbound,GZ_OFF_MAX in bound. unfold gz_s64 in pos. apply GzRdOpsMF.s64_id;lia.
Qed.

Lemma ranges g n : gz_ranges g -> 0<n<=gz_have g -> gz_ranges (consumed g n).
Proof.
  intros range count. pose proof (position g n range count) as pos.
  unfold gz_ranges in range |- *. rewrite pos.
  change (gz_have (consumed g n)) with (gz_have g-n).
  assert (bound:gz_posbound g) by tauto.
  assert (count_ok:gz_u32 (gz_have g)) by tauto.
  assert (pos_ok:gz_s64 (gz_pos g)) by tauto.
  assert (new_count:gz_u32 (gz_have g-n)) by (unfold gz_u32 in *;lia).
  assert (new_pos:gz_s64 (gz_pos g+n)) by (unfold gz_posbound,GZ_OFF_MAX,gz_s64 in *;lia).
  assert (new_bound:gz_posbound (consumed g n)).
  { unfold gz_posbound in bound |- *. rewrite pos.
    change (gz_skip (consumed g n)) with (gz_skip g).
    change (gz_have (consumed g n)) with (gz_have g-n). lia. }
  repeat match type of range with _ /\ _ => destruct range as [? range] end.
  repeat first [assumption|split].
Qed.

Lemma read_invariant g n : GzReadM.gz_rhinv g -> 0<n<=gz_have g ->
  GzReadM.gz_rhinv (consumed g n).
Proof.
  intros (mode & how & buf & count & size & rest) take.
  specialize (size ltac:(lia)).
  refine (conj mode (conj how (conj buf (conj _ (conj _ rest))))).
  - change (0<=gz_have g-n);lia.
  - change (0<gz_have g-n -> 0<=gz_next g+n /\ gz_next g+n+(gz_have g-n)<=2*gz_size g);lia.
Qed.

Definition kept (m mm:word->option byte) lm p g :=
  (forall a,(p<=a<p+248 \/ gz_blks_fpA lm (gz_ownedA g) a) ->
    outside (GzipGetcBufferAU.stores p) a -> mm (wa a)=m (wa a)) /\
  (forall a,(p<=a<p+248 \/ gz_blks_fpA lm (gz_ownedA g) a) ->
    mm (wa (shadow_of a))=m (wa (shadow_of a))) /\
  (forall b k,In b (gz_ownedA g) -> lm b=Some k ->
    mm (wa (shadow_of (ab3_addr k)))=m (wa (shadow_of (ab3_addr k)))).

Lemma pending m d lib p g :
  handle m d lib p g -> gz_mode g=GZ_READ -> 0<gz_have g ->
  exists addr, rw_cells image m (p+8) [C8 (wz addr)] /\
    forall n mm, 0<n<=gz_have g -> wmono image m mm ->
    kept m mm (bmapA (DState.d_blocks d) lib) p g ->
    rw_cells image mm p [C4 (wz (gz_have g-n))] ->
    rw_cells image mm (p+8) [C8 (wz (addr+n))] ->
    rw_cells image mm (p+16) [C8 (wz (gz_pos g+n))] ->
    handle mm d lib p (consumed g n).
Proof.
  intros [[rep [rd wr]] in_heap] read have.
  set (lm:=bmapA (DState.d_blocks d) lib) in *.
  destruct (rd read) as (rh & laws).
  pose proof rep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao &
    pad & pad2 & zr1 & zr2 & self & cells & l1 & l2 & l3 & l4 & range & rest & buf & modes & apart & blk).
  assert (live:P.gz_next_live g=true).
  { unfold P.gz_next_live,P.gz_rd;rewrite read,Z.eqb_refl. apply Z.ltb_lt;exact have. }
  unfold P.gz_cells,P.c4,P.c8 in cells. rewrite live in cells.
  rdk_split_groups cells [1;1;1;1;28]%nat.
  exists (oa+gz_next g);split;[assumption|].
  intros n mm count writable (data & shadows & bases) count_cell ptr pos.
  split;[|exact in_heap]. split;[|split;[intro read_again;split;[now apply read_invariant|exact laws]|
     intro w;unfold GZ_READ,GZ_WRITE in *;change (gz_mode g=31153) in w;lia]].
  eapply (RB.gzrepA_rebuild gd gi m mm lm p g (consumed g n) pa ma ia oa (oa+gz_next g+n)
     st0 jk hw ef rs fn ni no ao pad pad2 zr1 zr2);try solve [eassumption|apply ranges;assumption].
  - apply GzLeafKeepAU.gz_defrep_frame_of_keepA, GzRepsCKeepAU.gz_defrepCA_keepA.
  - apply GzLeafKeepAU.gz_infrep_frame_of_keepA, GzRepsCKeepAU.gz_infrepCA_keepA.
  - repeat split;try reflexivity. now left.
  - eapply W.gzrestA_rewin_out;try solve [exact rest|reflexivity].
    unfold P.gz_win_in,gz_out_live.
    change (gz_mode (consumed g n)) with (gz_mode g).
    change (gz_have (consumed g n)) with (gz_have g-n).
    change (gz_next (consumed g n)) with (gz_next g+n).
    rewrite read,Z.eqb_refl,(proj2 (Z.ltb_lt _ _) have).
    destruct (Z.ltb_spec 0 (gz_have g-n));[right;cbn [fst snd];lia|left;reflexivity].
  - split;[|split;assumption].
    intros a region nonfield. apply data;[exact region|].
    unfold P.gz_state_w in nonfield. cbn [GzipGetcBufferAU.stores outside fst snd];intuition lia.
  - assert (pad_keep:rw_cells image mm (p+4) [CB 4 pad]).
    { eapply P.rw_cells_agree;[eassumption|exact writable|].
      intros a where_a. cbn [cells_size csize] in where_a.
      apply data;[left;lia|cbn [GzipGetcBufferAU.stores outside fst snd];intuition lia]. }
    match goal with H:rw_cells _ m (p+24) ?cs |- _ => assert (tail:rw_cells image mm (p+24) cs) by
      (eapply P.rw_cells_agree;[exact H|exact writable|intros a where_a;cbn [cells_size csize] in where_a;
       apply data;[left;lia|cbn [GzipGetcBufferAU.stores outside fst snd];intuition lia]]) end.
    unfold P.gz_cells,P.c4,P.c8. rewrite (position g n range count).
    change (gz_next (consumed g n)) with (gz_next g+n). change (gz_have (consumed g n)) with (gz_have g-n).
    replace (if P.gz_next_live (consumed g n) then oa+(gz_next g+n) else oa+gz_next g+n)
       with (oa+gz_next g+n) by (destruct (P.gz_next_live (consumed g n));lia).
    rdk_join_groups [1;1;1;1;28]%nat.
Qed.

Lemma pending_at m d lib p g addr n mm :
  handle m d lib p g -> gz_mode g=GZ_READ -> 0<n<=gz_have g ->
  rw_cells image m (p+8) [C8 (wz addr)] -> wmono image m mm ->
  kept m mm (bmapA (DState.d_blocks d) lib) p g ->
  rw_cells image mm p [C4 (wz (gz_have g-n))] ->
  rw_cells image mm (p+8) [C8 (wz (addr+n))] ->
  rw_cells image mm (p+16) [C8 (wz (gz_pos g+n))] ->
  handle mm d lib p (consumed g n).
Proof.
  intros hand read count before writable agreement have next offset.
  destruct (pending m d lib p g hand read ltac:(lia)) as (base & base_cell & build).
  pose proof (A_hinsPfA.rw_cells_C8_eqHA _ _ _ _ before base_cell) as same.
  assert (advanced:wz (addr+n)=wz (base+n)).
  { pose proof (f_equal (fun w=>wz (bv_unsigned w+n)) same) as eqn.
    cbn beta in eqn. now rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.unsigned_Z_to_bv_add in eqn. }
  apply build;try assumption. now rewrite <-advanced.
Qed.
