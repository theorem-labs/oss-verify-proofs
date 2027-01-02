(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Mem RunConst FP Cells Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedRead GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA AddrAS GzReadSA GzRepsCA GzStateA GzWriteSA GzCallA GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzDpostSeqA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpPresSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CharNativeRepresentationA GzipReadWrapperA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA ShadowKitA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadSourceA GzipReadTransferA GzipReadFrameA GzRdOpsNrPfA
  GzipGetcRangeA GzipGetcBufferA.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
Module P := GzStateP.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation image := psegsAS.
Local Notation wz := (Z_to_bv 64).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation heap := (H.AHEAP AI).
Local Notation buffer := (GzReadSA.buf_preA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA).

Section Caller.
Context {rc:runConstT}.
Variable resv : list (Z*Z).
Variables depth ticks : Z.
Local Notation pre := (@GzCallA.gz_call_preA rc image AddrAS.img_lo AddrAS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun l => H.aresv_ok l resv)).

Local Notation link := (wz (AddrAS.f_gzread+260)).
Local Notation blocks := GzCallA.gz_blocksA.

Lemma status_fields m L p g :
  GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m L p g ->
  gz_ranges g /\ gz_blkA m p /\ rw_cells image m (p+24) [C4 (wz (gz_mode g))] /\
  rw_cells image m (p+120) [C4 (wz (gz_err g))] /\ rw_cells image m (p+76) [C4 (wz (gz_again g))] /\
  rw_cells image m p [C4 (wz (gz_have g))].
Proof.
  intros (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao &
    pad & pad2 & zr1 & zr2 & self & cells & _ & _ & _ & _ & ranges & _ & _ & _ & _ & block).
  unfold P.gz_cells,P.c4,P.c8 in cells. rdk_split_groups cells [1;3;1;9;1;8;1;8]%nat.
  split;[exact ranges|]. split;[exact block|]. do 3 (split;[assumption|]);assumption.
Qed.

Lemma have_range g : GzReadM.gz_rhinv g -> 0<=gz_have g<2^31.
Proof.
  intros (_ & _ & _ & low & window & _ & _ & _ & _ & _ & _ & _ & _ & _ & bound & _).
  destruct (Z_lt_dec 0 (gz_have g)) as [pos|zero];[specialize (window pos)|];lia.
Qed.

Lemma entry_fields L R st lb lib fk m d p g : heap L R st (blocks lb lib fk) m ->
  handle m d lib p g -> 0<p /\
  rw_cells image m (p+24) [C4 (wz (gz_mode g))] /\ rw_cells image m (p+76) [C4 (wz (gz_again g))].
Proof.
  intros hp [[rep _] owned].
  destruct rep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao &
    pad & pad2 & zr1 & zr2 & (k & mapped & loc & size) & cells & _).
  pose proof (GzStateA.gz_in_heapA_blk _ g lib _ k owned (or_introl eq_refl) mapped) as listed.
  assert (present:In (GzCallA.to_ablockS k) (blocks lb lib fk))
    by (apply in_or_app;left;apply in_map,in_or_app;right;exact listed).
  pose proof (H.AI_block_bounds AI _ _ _ _ _ _ hp present) as (base & _).
  change (ABase.AIMG_HI<=ab3_addr k) in base. unfold ABase.AIMG_HI in base.
  split;[lia|]. unfold P.gz_cells,P.c4,P.c8 in cells. rdk_split_groups cells [4;1;9;1;17]%nat. split;assumption.
Qed.

Lemma push_at (k:Z) (child_ra:word) (child_ticks:Z) L R m m1 st d lb lib fk ra sp tp fc lo B p g :
  let top:=bv_unsigned sp in
  0<k<depth -> k mod 16=0 -> bv_unsigned child_ra mod 2=0 -> child_ticks<=ticks -> pre depth ticks L R m st d lb lib fk ra sp tp fc lo B ->
  handle m d lib p g -> ArmStmtSA.sbufs_cellsA m ->
  munch [(top-k,top)] m m1 -> wmono image m m1 -> mem_inv image m1 -> stk image m1 lo (top-k) ->
  pre (depth-k) child_ticks L R m1 st d lb lib fk child_ra (wz (top-k)) tp fc lo B /\
  handle m1 d lib p g /\ ArmStmtSA.sbufs_cellsA m1.
Proof.
  cbv zeta. intros deep aligned even budget orig hand buffers writes writable valid stack.
  pose proof orig as [(hp & _ & _ & _ & _ & sys & _ & _ & floor & _) _].
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  change (ATOP+4096<=lo) in floor. pose proof (@RunDraw.atop_range rc) as top.
  split.
  - eapply (GzDpostSeqA.gz_call_pre_pushA image AddrAS.img_lo AddrAS.img_hi heap C.gzc_sched_repA
      C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA
      C.gzc_glob_shzA ArmStmtSA.atraces_okA (fun l=>H.aresv_ok l resv) (C.gzc_pre_frameA AI _ _)
      C.gzc_sys_pre_lawA C.gzc_sys_pushA C.gzc_errno_pushA depth ticks (depth-k) child_ticks L R m m1 st d lb lib fk
      ra child_ra sp tp fc (bv_unsigned sp-k) lo B orig);try solve [exact valid|exact stack|exact even|exact budget|lia|replace (bv_unsigned sp-(bv_unsigned sp-k)) with k by lia;exact aligned].
    split;[exact writable|]. intros x out. apply writes. clear -out;cbn [outside];intuition lia.
  - split.
    + eapply (CharNativeRepresentationA.handle_kept m m1 d lb lib fk p g hand writable).
      intros id b n member. pose proof (H.AI_block_bounds AI _ _ _ _ _ _ hp member) as (low & nonneg & high).
      pose proof (H.AI_block AI _ _ _ _ _ _ _ _ hp member) as (size & _).
      change (ABase.AIMG_HI<=b) in low. change (b+n<=ATOP) in high.
      split;[lia|]. intros x within. assert (bounded:0<=x<2^47) by (unfold ABase.AIMG_HI in low;lia).
      assert (band:SHB<=shadow_of x<HIGHMEM_LO)
        by (unfold shadow_of,SHB,HIGHMEM_LO;rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations;lia).
      split;apply writes;rewrite wa_unsigned by (unfold SHB,HIGHMEM_LO in *;lia);
        cbn [outside];unfold HIGHMEM_LO in band;intuition lia.
    + eapply ASpPresSA.sbufs_cellsA_outside;[exact buffers|exact writes|].
      intros x buffer_region. cbn [outside];intuition lia.
Qed.

Lemma push L R m m1 st d lb lib fk ra sp tp fc lo B p g :
  let top:=bv_unsigned sp in
  4448<=depth -> pre depth ticks L R m st d lb lib fk ra sp tp fc lo B ->
  handle m d lib p g -> ArmStmtSA.sbufs_cellsA m ->
  munch [(top-80,top)] m m1 -> wmono image m m1 -> mem_inv image m1 -> stk image m1 lo (top-80) ->
  pre (depth-80) ticks L R m1 st d lb lib fk link (wz (top-80)) tp fc lo B /\
  handle m1 d lib p g /\ ArmStmtSA.sbufs_cellsA m1.
Proof.
  cbv zeta. intros deep. eapply push_at; first [reflexivity|lia].
Qed.
End Caller.
