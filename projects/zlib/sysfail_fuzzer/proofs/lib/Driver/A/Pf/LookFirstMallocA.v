(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzOpenSA GzCallInstSA GzStateA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzLookWalkPfA GzipOpenAllocateA LookEntryA SA_A37_proof.
Import ListNotations.
Open Scope Z_scope.
Module C := GzCallInstSA.
Module Walk := GzLookWalkPfA.
Module Alloc := GzipOpenAllocateA.
#[local] Abbreviation wz := (Z_to_bv 64).
Section First.
  Context {rc : runConstT} (resv : list (Z * Z)).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation pre := (@GzOpenSA.cpreA rc (AMalloc_iface.AHEAP AI)
    C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA
    C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv)).
  #[local] Abbreviation rep := (GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
  #[local] Abbreviation site := (AddrAS.f_gz_look + 408).
  Lemma allocate D L R st d lb lbl fk lo B p g ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m :
    96 + ABase.AMALLOC_STACK <= D -> bv_unsigned a0 = p -> gz_size g = 0 ->
    pre D GzReadP.GZLOOK_TICKS_S L R m st d lb lbl fk ra sp tp fc lo B ->
    rep m (LibBlkMapA.bmapA (DState.d_blocks d) lbl) p g ->
    GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) lbl) g (lb ++ lbl) -> GzReadM.gz_rhinv g ->
    ImplA.implMDA R (Alloc.model resv (gz_want g) d) st
      (fun result st' R' ms' => exists m1, munch [(bv_unsigned sp-96,bv_unsigned sp)] m m1
        /\ Walk.glk_st_postA m m1 (bv_unsigned sp) lo (Walk.glk_savedA s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
        /\ Alloc.outcome (gz_want g) (wz site) (wz (bv_unsigned sp-96)) gp tp (wz p) (wz (p+136))
          (wz (p+40)) s3 s4 (wz (p+44)) (wz SHB) (wz (shadow_of p+5)) s8 s9 (wz (shadow_of p+5)) s11 F fc L R m1 d lb lbl fk lo B result st' R' ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz AddrAS.f_gz_look) fc None m (seg_rom psegsAS)).
  Proof.
    intros depth arg zero entry handle heap read.
    destruct (LookEntryA.inputs resv D L R m st d lb lbl fk ra sp tp fc lo B a0 p g
      ltac:(unfold ABase.AMALLOC_STACK in depth;lia) arg entry handle heap read)
      as (start & wanted & range & below). rewrite zero in start.
    apply SA_A37_proof.implMDA_prefix37. eapply evtF_mono.
    { eapply Walk.gz_look_entry_alloc_walkA;eassumption. }
    intros ms' (v1 & m1 & -> & changed & kept). pose proof kept as (saved & inv & stack & mono).
    unfold Walk.glk_msA. replace (bv_unsigned sp + -96) with (bv_unsigned sp-96) in * by ring.
    eapply ImplAKit.implMDA_mono.
    - eapply (Alloc.pushed resv (gz_want g) 96 D GzReadP.GZLOOK_TICKS_S L R st d lb lbl fk lo B site ra);
        first [eassumption|idtac].
      all: first [solve [split; [apply Z.leb_le|apply Z.ltb_lt];reflexivity] |apply Z.leb_le;reflexivity
        |reflexivity|discriminate|solve [pose proof (GzReadM.gz_rhinv_want g read);unfold ABase.AREQMAX;lia]|idtac].
      + rewrite <-arg,Z_to_bv_bv_unsigned. rewrite arg;lia.
      + exists []. split;[apply ABase.uc_stop;rewrite <-arg,Z_to_bv_bv_unsigned,arg;lia|]. split;[cbn;lia|].
        destruct entry as [_ (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & rows & _)].
        apply (ArmStmtSA.atraces_inA L _ rows). unfold ArmStmtSA.ATRACES_A. repeat first [left;reflexivity|right].
    - intros result st' R' ms' done. exists m1. exact (conj changed (conj kept done)).
  Qed.
End First.
