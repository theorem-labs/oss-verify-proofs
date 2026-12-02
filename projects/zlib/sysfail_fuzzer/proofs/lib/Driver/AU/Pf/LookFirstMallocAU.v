(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzOpenSAU GzCallInstSAU GzStateAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzLookWalkPfAU GzipOpenAllocateAU LookEntryAU BufferContractAU.
Import ListNotations.
Open Scope Z_scope.
Module C := GzCallInstSAU.
Module Walk := GzLookWalkPfAU.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module AB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Alloc := GzipOpenAllocateAU.
#[local] Abbreviation wz := (Z_to_bv 64).
Section First.
  Context {rc : runConstT} (resv : list (Z * Z)).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation pre := (@GzOpenSAU.cpreA rc (Heap.AHEAP AI)
    C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA
    C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L => Heap.aresv_ok L resv)).
  #[local] Abbreviation rep := (GzStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
  #[local] Abbreviation site := (AddrAUS.f_gz_look + 420).
  Lemma allocate D L R st d lb lbl fk lo B p g ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m :
    112 + AB.AMALLOC_STACK <= D -> bv_unsigned a0 = p -> gz_size g = 0 ->
    pre D GzReadP.GZLOOK_TICKS_S L R m st d lb lbl fk ra sp tp fc lo B ->
    rep m (LibBlkMapA.bmapA (DState.d_blocks d) lbl) p g ->
    GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) lbl) g (lb ++ lbl) -> GzReadM.gz_rhinv g ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (Alloc.model resv (gz_want g) d) st
      (fun result st' R' ms' => exists j m1, munch [(bv_unsigned sp-112,bv_unsigned sp)] m m1
        /\ Walk.glk_st_postAU m m1 (bv_unsigned sp) lo (Walk.glk_savedAU j s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
        /\ Alloc.outcome (gz_want g) (wz site) (wz (bv_unsigned sp-112)) gp tp (wz p) (wz (p+136))
          (wz (p+40)) s3 s4 (wz (p+44)) (wz SHB) (wz 0) (wz (shadow_of p+5)) s9 s10 (wz (shadow_of p+5)) F fc L R m1 d lb lbl fk lo B result st' R' ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz AddrAUS.f_gz_look) fc None m (seg_rom psegsAUS)).
  Proof.
    intros depth arg zero entry handle heap read.
    destruct (LookEntryAU.inputs resv D L R m st d lb lbl fk ra sp tp fc lo B a0 p g
      ltac:(unfold AB.AMALLOC_STACK in depth;lia) arg entry handle heap read)
      as (start & wanted & range & below). rewrite zero in start.
    apply BufferContractAU.implMDA_prefix37. eapply evtF_mono.
    { eapply Walk.gz_look_entry_alloc_walkAU;eassumption. }
    intros ms' (j & m1 & -> & changed & kept). pose proof kept as (saved & inv & stack & mono).
    unfold Walk.glk_msAU. replace (bv_unsigned sp + -112) with (bv_unsigned sp-112) in * by ring.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    - eapply (Alloc.pushed resv (gz_want g) 112 D GzReadP.GZLOOK_TICKS_S L R st d lb lbl fk lo B site ra);
        first [eassumption|idtac].
      all: first [solve [split; [apply Z.leb_le|apply Z.ltb_lt];reflexivity] |apply Z.leb_le;reflexivity
        |reflexivity|discriminate|solve [pose proof (GzReadM.gz_rhinv_want g read);unfold AB.AREQMAX;lia]|idtac].
      + rewrite <-arg,Z_to_bv_bv_unsigned. rewrite arg;lia.
      + exists []. split;[apply AB.uc_stop;rewrite <-arg,Z_to_bv_bv_unsigned,arg;lia|]. split;[cbn;lia|].
        destruct entry as [_ (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & rows & _)].
        apply (ArmStmtSAU.atraces_inA L _ rows). unfold ArmStmtSAU.ATRACES_A. repeat first [left;reflexivity|right].
    - intros result st' R' ms' done. exists j,m1. exact (conj changed (conj kept done)).
  Qed.
End First.
