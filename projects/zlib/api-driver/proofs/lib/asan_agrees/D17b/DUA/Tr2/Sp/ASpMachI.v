(*                      (claim            ,                     ; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/Sp/ASpMachI.v = THE r2 PORT of         D17b/DUA/Sp/ASpMachI.v (57 lines, replay count 0): the ASan arm
   machine at THE instance, part 1: AI_I, aci_I_eq, img_factsI (r2 ASpMachOf.img_factsA at AI_I and
   GlobShzTopA.glob_shzTopA), lawsI. Symbol plus offset only.
   BY HAND (no relabel base): imports D17b.AsanW -> D17b.DUA.Tr2.AsanW; D17b.DUA RTlsA / StdioFilesA / LibRepFullA ->
   D17b.DUA.Tr2; D17b.DslSpec.ArmStmtA -> D17b.DUA.Tr2.ArmStmtA; D17b.DUA.Sp -> D17b.DUA.Tr2.Sp. RULING      the five
   11-15 hex row bounds of the aci_row calls -> r2's ADslRanges.drv_img_ranges rows by AddrA name (checked by my private
         PrAsanLawsAI, type-check l4); aci_row is a Tactic Notation with constr arguments (AddrA's names are notations,
   which a plain Ltac argument cannot take). lawsI: r2 LibRepFullA.lib_lawsA_full (librepFullA = LibRepInstA.librepC_A
   ZdRepA.srep_defA, the RA-1 ed.2 LIB).
   The 11-15 header below describes the 11-15 text (its row addresses there were 11-15's; written here as [a1115]). *)
(*              (          ,           /         arm_machA's assembly and its block C wiring are mine): the ASan arm
   machine at THE instance, part 1.
   - AI_I := AInstanceF.AI_of AInstanceF.AHI_free (the allocator instance, as g-residue's A_infwAllI and        's
     census), glob_shzA := GlobShzTopA.glob_shzTopA, librep := LibRepFullA.librepFullA, hp := LibRepA.hpA.
   - [img_factsI]: ASpMachOf.img_factsA at it. GS_FRAME by GlobShzTopA.gs_frameTopA (aci AI_I = drv_img_ranges is
     AInstanceM.aci_I's definition); the five client-range cells each lie in one drv_img_ranges row (stdout FILE [a1115],
     its buffer [a1115], dsl.c's statics in the row [a1115], errno [a1115], auxv [a1115]);
     the RELRO cells by RelroCellsA; GS_SPINE by GlobShzTopA.gs_spineTopA.
   - [lawsI]: LibRepA.lib_lawsA at it, LibRepFullA.lib_lawsA_full.
   Part 2 (the arms with their Section laws, block C of        's census              ) and the record by
   ASpMachOf.arm_machA_ofL follow. *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface AInstanceF AInstanceM ADslRanges.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require RTlsA StdioFilesA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA GlobShzTopA RelroCellsA ASpMachOf.
(* KEEPC_I (                 ,            ): keep_siteC at the instance; all placed *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdKillA6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA ZiKillA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require AsanCalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_ksiteC A_ksiteL.
Import ListNotations.
Open Scope Z_scope.

Section ASpMachI.
  Context {rc : runConstT}.

  Definition AI_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AHI_free.

  Lemma aci_I_eq : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI_I
                   = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ADslRanges.drv_img_ranges.
  Proof using rc. reflexivity. Qed.

  (* one drv_img_ranges row covers [P, P + n); r2: constr arguments (AddrA names are notations) *)
  Local Tactic Notation "aci_row" constr(lo) constr(hi) :=
    exists (lo, hi); split;
      [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of_DRV_CI;
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ADslRanges.drv_img_ranges; cbn [List.In];
        repeat (first [left; reflexivity | right])
      | cbn [fst snd]; split; apply Z.leb_le; vm_compute; reflexivity ].

  Theorem img_factsI : ASpMachOf.img_factsA AI_I GlobShzTopA.glob_shzTopA.
  Proof using rc.
    constructor.
    - exact (GlobShzTopA.gs_frameTopA AI_I aci_I_eq).
    - aci_row (AddrA.d___stderr_FILE) (addr! (AddrA.d___stdin_used + 8)).     (* __stdout_FILE, 232 bytes *)
    - aci_row (AddrA.d_ofl_lock) (addr! (AddrA.d_stdin__buf + 0x38)).         (* its buffer, 1024 bytes *)
    - aci_row (addr! (AddrA.d__ZN7__ubsan11ubsan_flagsE + 8)) (addr! (AddrA.d__ZZ8logDWARFE3log + 2)).
                                                                               (* dsl.c's statics [A_DSLC_LO, A_DSLC_HI) *)
    - aci_row (addr! (AddrA.d_builtin_tls + 0x20)) (addr! (AddrA.d_builtin_tls + 0x28)).   (* errno, 4 bytes *)
    - exact RelroCellsA.got_std_lawA_ok.
    - exact RelroCellsA.stdc_lawA_ok.
    - aci_row (AddrA.d___libc) (addr! (AddrA.d___libc + 0x10)).               (* __libc.auxv, 8 bytes *)
    - exact GlobShzTopA.gs_spineTopA.
  Qed.

  Theorem lawsI : LibRepA.lib_lawsA LibRepFullA.librepFullA LibRepA.hpA.
  Proof using. exact LibRepFullA.lib_lawsA_full. Qed.

  (** KEEPC at THE instance (                 ;       's printed-type census found no owner): the Section
      hypothesis KEEPC of A_ksiteL.keep_siteA_of_C / A_kcurA / A_kcurDA (rows A_A01 / A02 / A07, A_A20's KCUR), at their LIBH / hpA. In         it
      was only a dispatch line of ASpMachTac (l.224-225: `intros HA; eapply A_ksiteC.keep_siteC; try discJ`); here ONE named
      lemma. keep_siteC's Section hypotheses: MSETF / AMC (AsanCalleeF6a), the LR_* laws at librepAH HA
      (LibRepFullA.lib_lawsAH_full HA's ll_* fields, lr_fileAH_full), GS_FRAME and the ACI rows (img_factsI, drv_img_ranges
      rows by AddrA name), AM_KILL_DEF / INF (A_ksiteL.kill_stmtAH_of_x over ZdKillA6.kill_def_A / ZiKillA2.kill_inf_A, whose
      own Section hypotheses are rep_lawsA (LibRepFullA.rep_lawsA_full) and the same rows). *)
  #[local] Abbreviation LIBH := (LibRepA.librepAH ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  Local Ltac discK :=
    first [ exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.AsanCalleeF6a.asan_memset_run6aF_ok
          | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.AsanCalleeF6a.asan_memcpy_run6aF_ok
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
    (* LR_HP_NONE / LR_HP_SOME name hp only, not the librep: HA must be given *)
    all: try exact (LibRepA.ll_hp_noneA _ _ (LibRepFullA.lib_lawsAH_full HA)).
    all: try exact (LibRepA.ll_hp_someA _ _ (LibRepFullA.lib_lawsAH_full HA)).
    all: try discK.
    all: try (intros F d i z ds pv H; eapply A_ksiteL.kill_stmtAH_of_x; eapply ZdKillA6.kill_def_A;
              [discK .. | exact H]).
    all: try (intros F d i z st pv H; eapply A_ksiteL.kill_stmtAH_of_x; eapply ZiKillA2.kill_inf_A;
              [discK .. | exact H]).
  Qed.
End ASpMachI.
