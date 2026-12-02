(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Image Cells Frame RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA ArmSiteBridgeKitSA ArmFrameEntSA A_hinsPfA LibRepA A_minvA AcquireMemoryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU.
Import ListNotations.
Local Open Scope Z_scope.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module B := DriverAstrInflateBackFrameAU.
Module K := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmSiteBridgeKitSA.
Module LF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AcquireMemoryA.
Module Blocks := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.

Section NativeFrame.
Context {rc:runConstT}.
Variables (F:actxA) (fb:Z) (sv:list word).
Hypotheses (ctx:actx_okA F) (top:ac_sp F=ac_s1 F+SAU_DS_FRAME) (block:Blocks.ablk fb (fb+1024)) (len:length sv=13%nat).
#[local] Abbreviation G := (arm_ctxA F fb).
#[local] Abbreviation sp := (ac_s1 F).
Definition frame rep R d s m c cl tag := LF.arm_slotA rep HP AI F fb R d s m c sv 544 68 cl (B.shadow tag).

Lemma after rep rep' R R' d d' s s' m mx c la lbl cl tag :
 cells_size cl=192%nat -> frame rep R d s m c cl tag -> fp_le R R' ->
 MemInvAc rep' HP AI G R' d' s' mx c ->
 rw_cells psegsAUS mx (fb+544) cl ->
 C.callpresA AI (M.LBa G la lbl) sp (fun _=>False) m mx ->
 presFA AI G (fun _=>False) m mx ->
 frame rep' R' d' s' mx c cl tag.
Proof.
 intros sz old le new cells call keep.
 destruct old as (fp & inv & (lo & mid & stack) & rest & _ & shade).
 pose proof (FrameAlignment.AU.arm_frame_aligned rep HP F fb R d s m c inv) as aligned.
 pose proof ctx as (_ & lower & depth & high & upper & _). pose proof (@ATOP_lo rc) as amin.
 unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top.
 assert (real:dframeA F fb lo mid sv mx).
 { unfold dframeA in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_agreeA;[exact stack|].
   intros a range.
   assert (registers:forall xs:list word, cells_size (map C8 xs)=(8*length xs)%nat).
   { clear. induction xs as [|x xs IH];[reflexivity|change (8+cells_size (map C8 xs)=8*S (length xs))%nat;lia]. }
   change (sp<=a<sp+Z.of_nat (120+cells_size (map C8 sv))) in range.
   rewrite registers,len in range;change (sp<=a<sp+224) in range.
   assert (bound:sp<=a<2^47) by lia.
   refine (proj1 (call a ltac:(lia) (or_introl bound) _)).
   intros [bot|[ef|ctr]];[exact bot| |].
   - assert (PAEF_BLOCK+12<ATOP) by (unfold PAEF_BLOCK;lia);lia.
   - assert (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fa_n+4<ATOP) by lia;lia. }
 assert (inblk:In (ds_fkblkA fb) (ac_fk G)) by (left;reflexivity).
 assert (shape:LF.slot_okA 544 (Z.of_nat (cells_size cl)) 68 (Z.of_nat (length (B.shadow tag)))) by (rewrite sz;exact B.slot_size).
 unfold frame,LF.arm_slotA. split;[exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameEntSA.fpA_mono F R R' le fp)|].
 split;[exact new|]. split;[now exists lo,mid|]. split.
 - eapply (K.dfk_rest2A_presA AI G fb 544 _ 68 _ m mx (fun _=>False));
   [exact rest|exact keep|exact inblk|exact block|exact aligned|exact shape|lia|rewrite sz;cbn;lia|tauto].
 - split;[exact cells|]. eapply (K.slot_shpresA AI G fb 68 (B.shadow tag) m mx (fun _=>False));
   [exact shade|exact keep|exact inblk|exact block|exact aligned|lia|cbn;lia|].
   intros i h;exists (fb+8*(68+i));split;[lia|tauto].
Qed.
End NativeFrame.
