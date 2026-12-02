(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Walk RunConst AddrEval Frame Cells Arr Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzRepsCAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU DriverCloseDepthA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharNativeEntryAU CharNativeStartAU CharNativeRetireAU CharNativeSpaceAU CharNativeReleaseAU CharNativeCleanupAU CharNativeMemoryAU CharNativeRepresentationAU CharNativeClientsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
Import ListNotations.
Open Scope Z_scope.
Local Notation gd:=GzRepsCAU.gz_defrepCA.
Local Notation gi:=GzRepsCAU.gz_infrepCA.
Local Notation handle:=(GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation wz z:=(Z_to_bv 64 z).
Local Notation heap:= (AMalloc_iface.AHEAP AInstanceFSAU.AI_SA).
Section Return.
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state->Prop) (F:bvmap 5 word) (fc:bv 32) (m:word->option BvBase.byte).
  Variables x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word.
  Local Notation ev mm ip regs := (evtF psegsAUS R Q (MS regs F ip fc None mm (seg_rom psegsAUS))).
  Local Notation pc ofs := (wz (addr! (AddrAUS.f_gzputc+ofs))).
  Local Notation blocks LB LBL FK := (GzCallAU.gz_blocksA LB LBL FK).
  Local Notation live f bs := (if f=?0 then bs else ABase.mkABlock (ABase.ABFake 0) f 64::bs).

  Local Notation frame:=(CharNativeStartAU.frame R m x1 x8 x9 x18 x19 x20 x21 x22 x23).
  Local Notation aligned:=CharNativeStartAU.aligned.
  Local Notation local_base:=CharNativeStartAU.local_base.
  Local Notation local_sp:=CharNativeStartAU.local_sp.
  Definition restored L st d LB LBL FK lo sp p g mf : Prop :=
    heap L R (psa_m st) (blocks LB LBL FK) mf /\ handle mf d LBL p g /\ mem_inv psegsAUS mf /\
    wmono psegsAUS m mf /\ munch (CharNativeMemoryAU.completed (ABase.al_fake L) lo sp) m mf /\
    CharNativeClientsAU.keeps_fake (blocks LB LBL FK) m mf.
  Lemma reject resv ticks L st d LB LBL FK lo B sp p g c fake mm t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 u v :
    let top:=aligned sp in let fb:=local_base top fake in let sh:=shadow_of fb in let ls:=local_sp top fake in
    0<=sp<2^64 -> handle m d LBL p g ->
    write_prekit44 AInstanceFSAU.AI_SA resv DriverCloseDepthA.depth ticks L R m st d LB LBL FK x1 (wz sp) x4 fc lo B ->
    frame L st d LB LBL FK lo sp p g fake mm ->
    (forall mf ret,restored L st d LB LBL FK lo sp p g mf ->
      ev mf (ret_pc x1) (mkR x1 (wz sp) x3 x4 t0 t1 t2 x8 x9 (wz (-1)) ret v (wz (-13))
        a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)) ->
    ev mm (pc 0x2d0) (mkR (pc 100) (wz ls) x3 x4 t0 t1 t2 (wz sp) (wz top)
        (wz (-1)) u v (wz (-13)) a4 a5 a6 a7 (wz fake) (wz c) (wz p) (wz fb) (wz sh)
        (wz SHB) x24 x25 x26 x27 t3 t4 t5 t6).
  Proof.
    intros top fb sh ls SP H PRE FR K.
    pose proof (CharNativeEntryAU.entry_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PRE) as EF.
    assert (U:bv_unsigned (wz sp)=sp) by (rewrite Z_to_bv_unsigned;change (sp mod (2^64)=sp);now apply Z.mod_small).
    cbv zeta in EF. rewrite U in EF. fold (aligned sp) in EF. fold top in EF.
    destruct EF as (HP & RT & MI & ST & TP & LOW & ROOM & S47 & SPT & AL & RI & RS & SS & SR & S0).
    assert (AB:sp-127<=top<=sp-96 /\ top mod 32=0).
    { unfold top,aligned. change (2^64-32) with 18446744073709551584. rewrite ShadowKitA.land_m32 by lia.
      Z.div_mod_to_equations;lia. }
    assert (T8:top mod 8=0) by (clear -AB;Z.div_mod_to_equations;lia).
    pose proof (@RunDraw.atop_range rc) as ATR.
    destruct FR as [HP2 H2 I2 W2 M2 OLD HKEEP PTR HEAD CS SAVE FLAG].
    fold top in PTR,HEAD,CS,M2,FLAG. fold fb in PTR,HEAD,CS,FLAG. fold sh in CS,FLAG.
    destruct (CharNativeSpaceAU.physical L R (psa_m st) (blocks LB LBL FK) mm fake lo sp top HP2 LOW
      ltac:(lia) (proj1 AB) S47 RS SR) as (F0 & F1 & S1 & S2 & SEP & E & RS' & RF & RHS).
    fold fb in F0,F1,S1,S2,SEP,E,RF,RHS. fold sh in S1,S2,SEP,RHS.
    pose proof (proj1 (proj1 (ABytes.rw_cells_app _ mm fb [C8 (wz 0x41b58ab3)] _) HEAD)) as HD.
    eapply CharNativeRetireAU.close_frame with (from_write:=false) (flag:=AFake_iface.fflag L 0 fake);
      try solve [exact SAVE|exact CS|exact HD|eassumption|lia].
    - intros N. destruct (FLAG N) as (FOK & FA & FO & FP & FC).
      assert (E':fb=fake) by (unfold fb,local_base;rewrite (proj2 (Z.eqb_neq fake 0) N);reflexivity). rewrite E'.
      split;[exact FOK|]. split;[exact FA|]. split;[exact FO|]. split;[exact FP|eexists;exact FC].
    - intros mf ret IF WF MF HDF SHF DONE.
      change (munch (CharNativeCleanupAU.writes L top fake) mm mf) in MF.
      assert (WM:wmono psegsAUS m mf) by (intros a W;apply WF,W2,W).
      assert (MU:munch (CharNativeMemoryAU.completed (ABase.al_fake L) lo sp) m mf).
      { eapply (CharNativeCleanupAU.footprint L R (psa_m st) (blocks LB LBL FK) m mm mf lo sp top fake);
        try solve [eassumption|lia]. intros ->. rewrite Z.eqb_refl in SHF. exact SHF. }
      assert (KEEP:CharNativeClientsAU.keeps_fake (blocks LB LBL FK) m mf).
      { eapply (CharNativeCleanupAU.previous L R (psa_m st) (blocks LB LBL FK) m mm mf lo sp top fake);
          try solve [eassumption|lia]. }
      assert (HPF:heap L R (psa_m st) (blocks LB LBL FK) mf).
      { destruct (Z.eq_dec fake 0) as [->|N].
        - unfold CharNativeCleanupAU.writes in MF. rewrite Z.eqb_refl in HP2,MF.
          eapply (CharNativeReleaseAU.real L R (psa_m st) (blocks LB LBL FK) mm mf (top-64));
            try solve [eassumption|lia|Z.div_mod_to_equations;lia].
        - assert (NZ:(fake=?0)=false) by (apply Z.eqb_neq;exact N).
          unfold CharNativeCleanupAU.writes in MF. rewrite NZ in HP2,MF.
          eapply (CharNativeReleaseAU.grant L R (psa_m st) (blocks LB LBL FK) mm mf fake);try solve [eassumption|exact (DONE N)]. }
      assert (HF:handle mf d LBL p g).
      { eapply (CharNativeRepresentationAU.handle_kept m mf d LB LBL FK p g);[exact H|exact WM|].
        eapply (CharNativeMemoryAU.allocated_bytes L R (psa_m st) (blocks LB LBL FK) m mf lo sp top);
          try solve [eassumption|lia]. exact (CharNativeMemoryAU.entered_within _ lo sp top 1 m mf MU). }
      apply K. exact (conj HPF (conj HF (conj IF (conj WM (conj MU KEEP))))).
  Qed.
End Return.
