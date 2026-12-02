(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require AMalloc_iface AInstanceF AInstanceM ADslRanges.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA DAImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require RTlsA StdioFilesA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require LibRepA GlobShzTopA RelroCellsA ASpMachOf.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Zd Require ZdRepA ZdKillA6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Zi Require ZiRepA ZiKillA2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require AsanCalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A_ksiteC A_ksiteL.
Import ListNotations.
Open Scope Z_scope.

Section ASpMachI.
  Context {rc : runConstT}.

  Definition AI_I : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AInstanceF.AHI_free.

  Lemma aci_I_eq : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI_I
                   = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ADslRanges.drv_img_ranges.
  Proof using rc. reflexivity. Qed.

   
  Local Tactic Notation "aci_row" constr(lo) constr(hi) :=
    exists (lo, hi); split;
      [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of_DRV_CI;
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ADslRanges.drv_img_ranges; cbn [List.In];
        repeat (first [left; reflexivity | right])
      | cbn [fst snd]; split; apply Z.leb_le; vm_compute; reflexivity ].

  Theorem img_factsI : ASpMachOf.img_factsA AI_I GlobShzTopA.glob_shzTopA.
  Proof using rc.
    constructor.
    - exact (GlobShzTopA.gs_frameTopA AI_I aci_I_eq).
    - aci_row (AddrA.d___stderr_FILE) (addr! (AddrA.d___stdin_used + 8)).      
    - aci_row (AddrA.d_ofl_lock) (addr! (AddrA.d_stdin__buf + 0x38)).          
    - aci_row (addr! (AddrA.d__ZN7__ubsan11ubsan_flagsE + 8)) (addr! (AddrA.d__ZZ8logDWARFE3log + 2)).
                                                                                
    - aci_row (addr! (AddrA.d_builtin_tls + 0x20)) (addr! (AddrA.d_builtin_tls + 0x28)).    
    - exact RelroCellsA.got_std_lawA_ok.
    - exact RelroCellsA.stdc_lawA_ok.
    - aci_row (AddrA.d___libc) (addr! (AddrA.d___libc + 0x10)).                
    - exact GlobShzTopA.gs_spineTopA.
  Qed.

  Theorem lawsI : LibRepA.lib_lawsA LibRepFullA.librepFullA LibRepA.hpA.
  Proof using. exact LibRepFullA.lib_lawsA_full. Qed.

  

  #[local] Abbreviation LIBH := (LibRepA.librepAH ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  Local Ltac discK :=
    first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.AsanCalleeF6a.asan_memset_run6aF_ok
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.AsanCalleeF6a.asan_memcpy_run6aF_ok
          | exact LibRepFullA.rep_lawsA_full
          | exact (LibRepFullA.lr_fileAH_full _)
          | exact (LibRepA.ll_frameA _ _ (LibRepFullA.lib_lawsAH_full _))
          | exact (LibRepA.ll_frame_sA _ _ (LibRepFullA.lib_lawsAH_full _))
          | exact (LibRepA.ll_vmA _ _ (LibRepFullA.lib_lawsAH_full _))
          | exact (LibRepA.ll_arenaA _ _ (LibRepFullA.lib_lawsAH_full _))
          | exact (LibRepA.ll_clearA _ _ (LibRepFullA.lib_lawsAH_full _))
          | exact (LibRepA.ll_beginA _ _ (LibRepFullA.lib_lawsAH_full _))
          | exact (LibRepA.ll_emptyA _ _ (LibRepFullA.lib_lawsAH_full _))
          | exact (LibRepA.ll_staticsA _ _ (LibRepFullA.lib_lawsAH_full _))
          | exact (LibRepA.ll_fa_readyA _ _ (LibRepFullA.lib_lawsAH_full _))
          | exact (LibRepA.ll_bytesA _ _ (LibRepFullA.lib_lawsAH_full _))
          | exact (LibRepA.ll_kindsA _ _ (LibRepFullA.lib_lawsAH_full _))
          | exact (LibRepA.ll_zstrmA _ _ (LibRepFullA.lib_lawsAH_full _))
          | exact (ASpMachOf.if_gs_frameA _ _ img_factsI)
          | exact (GlobShzTopA.gs_frameTopA AI_I aci_I_eq)
          | exact (ASpMachOf.if_aci_fileA _ _ img_factsI)
          | exact (ASpMachOf.if_aci_bufA _ _ img_factsI)
          | exact (ASpMachOf.if_aci_dslcA _ _ img_factsI)
          | exact (ASpMachOf.if_aci_errnoA _ _ img_factsI)
          | exact (ASpMachOf.if_aci_gotstdA _ _ img_factsI)
          | exact (ASpMachOf.if_aci_stdcA _ _ img_factsI)
          | exact (ASpMachOf.if_aci_auxvA _ _ img_factsI)
          | aci_row (AddrA.img_lo) (addr! (AddrA.seg1_lo + 0x1000))
          | aci_row (AddrA.d___stack_chk_guard) (addr! (AddrA.d___stack_chk_guard + 8))
          | aci_row (AddrA.d_ofl_lock) (addr! (AddrA.d_stdin__buf + 0x38)) ].

  Lemma KEEPC_I : forall RESV HA,
    A_ksiteC.keep_siteC_stmt RESV (LIBH HA) LibRepA.hpA AI_I GlobShzTopA.glob_shzTopA.
  Proof using rc.
    intros RESV HA. eapply A_ksiteC.keep_siteC.
     
    all: try exact (LibRepA.ll_hp_noneA _ _ (LibRepFullA.lib_lawsAH_full HA)).
    all: try exact (LibRepA.ll_hp_someA _ _ (LibRepFullA.lib_lawsAH_full HA)).
    all: try discK.
    all: try (intros F d i z ds pv H; eapply A_ksiteL.kill_stmtAH_of_x; eapply ZdKillA6.kill_def_A;
              [discK .. | exact H]).
    all: try (intros F d i z st pv H; eapply A_ksiteL.kill_stmtAH_of_x; eapply ZiKillA2.kill_inf_A;
              [discK .. | exact H]).
  Qed.
End ASpMachI.
