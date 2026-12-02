(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr Frame RunConst Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA SASpFrame StdioFilesA StackA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AFpZone AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require BlkFactsKA A_zallocA ShadowKitA StreamAreaA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA ArmFrameKitSA LocalCursorA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require BufferSourceA BufferNativeCopyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation LR := LibRepFullA.librepFullA.
#[local] Abbreviation HP := LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSA.AI_SA.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section Copy.
Context {rc:runConstT}.
Variables (source:BufferSourceA.origin) (F:actxA) (R:ExecF.footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc) (tab:Z->option Z).
Variables (p:AsanCtrl.aptr) (A sp:Z) (LA LBL:list (AsanCtrl.aptr*Z*Z)) (er:word) (bs:list Z) (junk:list BvBase.byte).
Variables (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
 (FR:bvmap 5 word) (fc:bv 32).
#[local] Abbreviation n := (zlength bs).
#[local] Abbreviation q := (A+16).
#[local] Abbreviation src := (BufferSourceA.address source).
#[local] Abbreviation head := ((p,A,16+n)::LA).
Theorem call : actx_siteA F -> fpA F R -> ac_lo F+4096<=sp<=ac_sp F-32 -> ac_sp F-ARM_STACK_A+4096<=sp -> 0<n<=BufferSourceA.capacity source -> BufferSourceA.member source LA ->
 MemInvAo (LibRepFullA.librepFullAH tab) HP AI F R d s m c head LBL er -> bytes_at psegsAS m src (to_bytes bs) ->
 rw_cells psegsAS m q [CB (length bs) junk] ->
 ExecF.evtF psegsAS R (BufferNativeCopyA.result ra (wz sp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m (ac_lo F) sp q (length bs) (to_bytes bs))
 (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz q) (wz src) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
    FR (wz AddrAS.f___asan_memcpy) fc None m (seg_rom psegsAS)).
Proof.
 intros site fp sp_ok band positive old_member inv data old.
 pose proof site as (_ & low & depth & height & ceiling & _ & _ & atop & _). pose proof (@ATOP_lo rc) as floor. pose proof (@ATOP_hi rc) as limit.
 pose proof inv as (_ & _ & _ & _ & _ & heap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & stack & _ & rt & shadow & _ & _ & globals & _).
 assert (in_head:BufferSourceA.member source head) by (destruct source as [f|k addr];[exact I|destruct old_member as (u & inside);exists u;now right]).
 pose proof (BufferSourceA.regions F R s m head LBL source n in_head heap fp globals positive) as (szs & aws & rs & ws).
 pose proof (BufferSourceA.bounds F R s m head LBL source heap in_head) as (src0 & srch).
 pose proof (BufferSourceA.separated source F R s m p A n LA LBL positive old_member heap) as separation.
 assert (member:In (to_ablock (p,A,16+n)) (LBa F head LBL)) by (apply In_LBa_l;apply in_or_app;right;now left).
 pose proof (BlkFactsKA.blk_factsK AI _ _ _ _ _ p A (16+n) q n heap member ltac:(lia) ltac:(lia) ltac:(lia)) as (szd & awd & rd & wd).
 pose proof (StreamAreaA.payload_geometry F R s m p A LA LBL n ltac:(lia) heap) as (_ & qp & _ & _ & img & hi & _).
 pose proof fp as (rstk & _ & rimg & _). unfold zlength in *.
 assert (sh:stk_shz0 psegsAS m sp 4096).
 { unfold stk_shz0 in *. eapply (ShadowKitA.shz0_sub psegsAS m (ac_sp F-ARM_STACK_A) ARM_STACK_A);[| | | | |exact shadow];unfold ARM_STACK_A in *;lia. }
 eapply BufferNativeCopyA.copy;first [exact data|exact szs|exact szd|exact aws|exact awd|exact rs|exact rd|exact ws|exact wd|exact rt|exact mi|exact sh|exact rimg|exact old|apply length_map|reflexivity|idtac].
 - eapply (proj1 (stk_split psegsAS m (ac_lo F) sp (ac_sp F) stack ltac:(lia))).
 - lia.
 - lia.
 - lia.
 - lia.
 - lia.
 - lia.
 - exact separation.
 - unfold HIGHMEM_LO;lia.
 - lia.
 - eapply A_zallocA.stk_mapped;[exact stack|lia|lia|lia].
 - left;lia.
 - left;lia.
 - eapply ExecF.rng_sub';[exact rstk|lia].
Qed.
End Copy.
