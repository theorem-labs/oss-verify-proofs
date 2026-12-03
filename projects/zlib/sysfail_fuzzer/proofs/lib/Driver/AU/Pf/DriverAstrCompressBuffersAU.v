(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCompressSlotAU DriverAstrUncompressBuffersAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step MState RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA BlkFactsKA ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require CompressClientStmtAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCompressSlotAU DriverAstrUncompressBuffersAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Block := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Alloc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module Opened := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Contract := CompressClientStmtAU.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAUS.

Section Buffers.
  Context {rc : runConstT}.
  Lemma from_frame F fb R d s m c sv la lbl err src cap input :
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
    Block.ablk fb (fb+1024) -> Opened.MemInvAo LR HP AI (arm_ctxA F fb) R d s m c la lbl err ->
    LK.arm_slotA LR HP AI F fb R d s m c sv 320 40 [C8 (wz cap)] [Z_to_bv 8 0] ->
    0 < src < 2^64 -> rw_cells segs m AddrAUS.d_sc_in [C8 (wz src)] ->
    bytes_at segs m src (to_bytes input) -> Forall (fun b => 0<=b<256) input ->
    0<=zlength input<=8192 -> 0<=cap<=16384 ->
    exists dst junk, 0<dst<2^64 /\ rw_cells segs m AddrAUS.d_sc_out [C8 (wz dst)] /\
      Contract.zc_cbufsA AI R m (ac_lb F++la) (ac_fk (arm_ctxA F fb)) (wz (ac_s1 F))
        dst (fb+320) src cap input junk.
  Proof.
    intros ctx top block opened slot src_range src_cell bytes bounded count capacity.
    pose proof (DriverAstrCompressSlotAU.length_slice F fb R d s m c sv cap block slot) as dl_slice.
    pose proof slot as (_ & minv & _ & _ & dl & _).
    pose proof (FrameAlignment.AU.arm_frame_aligned LR HP F fb R d s m c minv) as fb_aligned.
    pose proof opened as (_ & _ & _ & _ & scratch & heap & _).
    destruct scratch as (_ & _ & _ & _ & prefix & p1 & p2 & p3 & p4 & a & b & g & h & j1 & j2 & j3 &
                         layout & cin & cout & _ & _ & _ & output & _).
    set (lb := ac_lb F++la). set (fk := ac_fk (arm_ctxA F fb)).
    assert (listed : forall x, In x la -> In x lb) by (intros x hx;apply in_or_app;right;exact hx).
    assert (p_in : In (p1,a,8208) la) by (rewrite layout;apply in_or_app;right;cbn;tauto).
    assert (p_out : In (p2,b,16400) la) by (rewrite layout;apply in_or_app;right;cbn;tauto).
    assert (full : forall x, In x la -> In x (ac_lb (arm_ctxA F fb)++la++lbl))
      by (intros x hx;apply in_or_app;right;apply in_or_app;left;exact hx).
    pose proof (Opened.blkA_range AI _ _ _ _ _ _ _ _ heap (full _ p_in)) as (rin & _).
    pose proof (Opened.blkA_range AI _ _ _ _ _ _ _ _ heap (full _ p_out)) as (rout & _).
    change (Block.ablk a (a+8208)) in rin. change (Block.ablk b (b+16400)) in rout.
    destruct (Block.ablk_lin _ _ rin) as (lo1 & _ & _ & hi1).
    destruct (Block.ablk_lin _ _ rout) as (lo2 & _ & _ & hi2).
    destruct (Block.ablk_lin _ _ block) as (lo3 & _ & _ & hi3). unfold Block.AIMG_HI in *.
    pose proof (f_equal bv_unsigned (DriverAstrUncompressBuffersAU.pointer_agrees _ _ _ _ src_cell cin)) as es.
    rewrite !unsigned_lit in es by lia. subst src.
    pose proof (Opened.In_LBa_l (arm_ctxA F fb) la lbl _ (full _ p_in)) as m1.
    pose proof (Opened.In_LBa_l (arm_ctxA F fb) la lbl _ (full _ p_out)) as m2.
    assert (local : In (ds_fkblkA fb) fk) by (left;reflexivity).
    pose proof (Opened.In_LBa_fk (arm_ctxA F fb) la lbl _ local) as m3.
    pose proof (Alloc.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap m1 m2 ltac:(intro e;injection e;lia)) as dis_io.
    pose proof (Alloc.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap m1 m3 ltac:(discriminate)) as dis_if.
    pose proof (Alloc.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap m2 m3 ltac:(discriminate)) as dis_of.
    change (a+8208<=b \/ b+16400<=a) in dis_io.
    change (a+8208<=fb \/ fb+1024<=a) in dis_if.
    change (b+16400<=fb \/ fb+1024<=b) in dis_of.
    destruct (DriverAstrUncompressBuffersAU.split_bytes m (b+16) 16384 (Z.to_nat cap) j2
      ltac:(apply Nat2Z.inj_le;change (Z.of_nat 16384) with 16384;rewrite Z2Nat.id by lia;lia) output) as [target _].
    pose proof ctx as (_ & lower & depth & limit & upper & _).
    pose proof (@ATOP_range rc) as (alo & ahi). unfold ATOP_MIN, ATOP_MAX, ARM_STACK_A, SAU_DS_FRAME in *.
    assert (sp : bv_unsigned (wz (ac_s1 F))=ac_s1 F) by (apply unsigned_lit;lia).
    exists (b+16),(firstn (Z.to_nat cap) j2). split;[lia|]. split;[exact cout|].
    unfold Contract.zc_cbufsA. rewrite sp. do 8 (split;[first [assumption|lia]|]).
    split;[clear - fb_aligned;Z.div_mod_to_equations;lia|].
    split. { intros x hx. right;right;left. exists (to_ablock (p1,a,8208)).
      split;[apply in_or_app;left;apply in_map;apply listed;exact p_in|cbn;lia]. }
    split. { intros x hx. right;right;left. exists (to_ablock (p2,b,16400)).
      split;[apply in_or_app;left;apply in_map;apply listed;exact p_out|cbn;lia]. }
    split. { intros x hx. right;right;left. exists (ds_fkblkA fb).
      split;[apply in_or_app;right;exact local|change (fb<=x<fb+1024);lia]. }
    do 9 (split;[lia|]).
    split. { intros x n lo hi nz. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.BlkFactsKA.blk_factsK AI _ _ _ _ m p1 a 8208 x n heap m1);lia. }
    split. { intros x n lo hi nz. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.BlkFactsKA.blk_factsK AI _ _ _ _ m p2 b 16400 x n heap m2);lia. }
    split;[exact dl_slice|].
    split;[exists p1,a,8208;split;[apply listed;exact p_in|lia]|].
    split;[exists p2,b,16400;split;[apply listed;exact p_out|lia]|].
    exists SAU_DS_FKC,fb,1024. split;[exact local|lia].
  Qed.
End Buffers.
