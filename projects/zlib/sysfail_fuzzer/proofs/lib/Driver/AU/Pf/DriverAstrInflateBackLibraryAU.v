(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU InflateBackLibraryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require SAU_fr_RK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Image Cells Frame RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_minvA AcquireMemoryA AcquireCloseA ArmKeepKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
Import ListNotations.
Local Open Scope Z_scope.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AcquireMemoryA.
Module L := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
Module Blocks := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation hook := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA.

Section Library.
Context {rc:runConstT}.
Lemma member F la lbl extra b :
 (In b la \/ In b lbl) -> In (to_ablock b) (M.LBa F la (extra++lbl)).
Proof. intro h. apply M.In_LBa_l. repeat rewrite in_app_iff;tauto. Qed.

Lemma stable F R R' d ps la lbl old new st st' m m' sp :
 DriverAstrRepAU.rep m d ps la lbl -> M.arena_blocks_ofA d la ->
 H.AHEAP AI (ac_L F) R st (M.LBa F la (old++lbl)) m ->
 H.AHEAP AI (ac_L F) R' st' (M.LBa F la (new++lbl)) m' ->
 C.callpresA AI (M.LBa F la (old++lbl)) sp (fun _=>False) m m' ->
 DriverAstrRepAU.rep m' d ps la lbl.
Proof.
 intros [before buffer] arena heap heap' keep. split.
 - eapply (InflateBackLibraryA.stable LibRepFullA.lib_lawsA_full F R R' d ps la lbl old new st st' m m' sp);eassumption.
 - eapply SAU_fr_RK.astr_ok_keepSAU;[|exact buffer]. intros a inside.
   change (AddrAUS.d_sc_astr<=a<AddrAUS.d_sc_astr+40001) in inside.
   assert (image:exists iv, In iv (H.aci AI) /\ fst iv<=A_DSLC_LO /\ A_DSLC_HI<=snd iv).
   { rewrite AInstanceFSAU.AI_SA_aci;apply GlobalShadowAU.covb_ok;vm_compute;reflexivity. }
   destruct image as (iv & inc & lo & hi).
   eapply keep;[lia|right;left;exists iv;split;[exact inc|unfold A_DSLC_LO,A_DSLC_HI in *;lia]|].
   intros [no|[ef|ctr]];[exact no|unfold PAEF_BLOCK in *;lia|lia].
Qed.
End Library.
