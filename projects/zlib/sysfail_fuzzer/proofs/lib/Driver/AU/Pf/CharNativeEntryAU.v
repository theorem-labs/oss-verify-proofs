(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Walk RunConst Cells Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Export SAU_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseDepthA ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostSeqAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA ShadowWrA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface ALayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
Import ListNotations.
Open Scope Z_scope.
Section Entry.
  Context {rc:runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  Lemma entry_facts RESV ticks L R m st d LB LBL FK ra sp tp fc lo B:
    let sz:=bv_unsigned sp in let top:=Z.land (sz-96) (2^64-32) in
    let sh:=shadow_of (top-64) in
    write_prekit44 AI RESV DriverCloseDepthA.depth ticks L R m st d LB LBL FK ra sp tp fc lo B ->
    AMalloc_iface.AHEAP AI L R (psa_m st) (GzCallAU.gz_blocksA LB LBL FK) m /\ RtCellsA.rt_cellsA m /\ mem_inv psegsAUS m /\ stk psegsAUS m lo sz /\
    tp=Z_to_bv 64 ABase.ATP /\ ATOP+4096<=lo /\ lo+4224<=sz /\ sz<2^47 /\ sz<=ABase.al_top L /\ sz mod 16=0 /\
    rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) /\ rng R lo (sz-lo) /\ stk psegsAUS m sh (sh+8) /\ rng R sh 8 /\
    rw_cells psegsAUS m sh [CB 8 (repeat (Z_to_bv 8 0) 8)].
  Proof.
    intros sz top sh [(HP & _ & _ & _ & SB & SYS & _ & _ & LOW & MI & RT & _ & SZ & SW & (RS & SRS & RI & _) & _)
        (TP & AL & _ & _ & B47 & _ & _ & _ & _ & _ & _ & TOP & _)].
    pose proof (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ SYS) as (_ & ST & CLEAR).
    change (lo<=sz-DriverCloseDepthA.depth) in CLEAR. change (ATOP+4096<=lo) in LOW.
    change (sz<=B) in SB. change (sz+16<ABase.al_top L) in TOP. change (sz mod 16=0) in AL.
    assert (DZ:DriverCloseDepthA.depth=49152) by reflexivity.
    pose proof (@RunDraw.atop_range rc) as ATR.
    assert (Z47:sz<2^47) by (pose proof (proj1 HP) as OK;pose proof (ALayout.ao_stack L OK) as (_ & _ & U & _);lia).
    assert (RA:sz-127<=top<=sz-96 /\ top mod 32=0).
    { unfold top. change (2^64-32) with 18446744073709551584. rewrite ShadowKitA.land_m32 by lia. Z.div_mod_to_equations;lia. }
    destruct (GzDpostSeqAU.shok_sub psegsAUS m (sz-DriverCloseDepthA.depth) DriverCloseDepthA.depth (top-64) 64 (conj SZ SW)
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [SHZ SHW].
    assert (NS:nshz (top-64) 64=8%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. apply Nat2Z.inj. rewrite Z2Nat.id;Z.div_mod_to_equations;lia. }
    unfold shz0 in SHZ. unfold ShadowWrA.shw in SHW. rewrite NS in SHZ,SHW. fold sh in SHZ,SHW.
    assert (CELLS:rw_cells psegsAUS m sh [CB 8 (repeat (Z_to_bv 8 0) 8)]).
    { split;[split;[cbn;tauto|exact SHZ]|exact SHW]. }
    split;[exact HP|]. split;[exact (RT)|]. split;[exact MI|]. split;[exact ST|].
    split;[exact TP|]. split;[exact LOW|]. split;[lia|]. split;[exact Z47|]. split;[lia|]. split;[exact AL|].
    split;[exact RI|]. split;[eapply rng_sub;[exact RS|lia|lia]|].
    split;[exact (stk_of_rw_cells psegsAUS m sh _ CELLS)|]. split;[|exact CELLS].
    eapply rng_sub;[exact SRS| |];unfold sh,shadow_of;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia.
  Qed.
End Entry.
