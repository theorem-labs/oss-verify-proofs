(*                        (claim             ,                  ;                                 's AU Zi/ZiKillA2          is
   published, so ASpMachKC ed.2 can drop PS_ZiKillA2): EDITION 2 of D17b/DUAU/Tr2/Sp/ASpMachKC.v, SUPERSEDES ed.1         
   (                  l.74). KEEPC_I ONLY, statement text unchanged: keep_siteC at THE instance for every header map HA (the
   Section hypothesis KEEPC of A_ksiteL.keep_siteA_of_C), the DUA ASpMachI (7b537cd1) l.115-127 form with DUA -> DUAU.
   STUBS: 0
   CHANGE (                     , four edits over ed.1, every other line byte for byte): the stub PS_ZiKillA2 is gone; keep_siteC's
   AM_KILL_INF is closed by A_ksiteL.kill_stmtAH_of_x over ZiKillA2.kill_inf_A, as AM_KILL_DEF is closed over ZdKillA6.kill_def_A.
   So KEEPC_I's closed type loses its one premise (forall rc RESV HA, ..).
   The import block is the placed AU            's own (copied in order by                     ), then this text's Requires. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_hsiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_ksiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_keepWA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesAW.   (* the split-by-name walk text of A_sitesA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_keepWAW.   (* the split-by-name walk text of A_keepWA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Stdio_kit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require F_syscalls.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LibRepFullA ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA ZdKillA6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA ZiKillA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanCalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AInstanceF ADslRanges.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA GlobShzTopA ASpMachOf ASpMachI A_ksiteC A_ksiteL A_hclearA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST, as A_ksiteC *)
Import ListNotations.
Open Scope Z_scope.

Section ASpMachKC.
  Context {rc : runConstT}.
  #[local] Abbreviation AIL := (@ASpMachI.AI_I rc).
  #[local] Abbreviation GSZ := GlobShzTopA.glob_shzTopA.
  #[local] Abbreviation LIBH := (LibRepA.librepAH ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).

  (* one AU drv_img_ranges row covers [P, P + n); constr arguments (AddrAU names are notations); as ASpMachI ed.2 *)
  Local Tactic Notation "aci_row" constr(lo) constr(hi) :=
    exists (lo, hi); split;
      [ apply AInstanceF.AI_of_DRV_CI; unfold ADslRanges.drv_img_ranges; cbn [List.In];
        repeat (first [left; reflexivity | right])
      | cbn [fst snd]; split; apply Z.leb_le; vm_compute; reflexivity ].

  Local Ltac discK :=
    first [ exact AsanCalleeF6a.asan_memset_run6aF_ok
          | exact AsanCalleeF6a.asan_memcpy_run6aF_ok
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
          | exact (ASpMachOf.if_gs_frameA _ _ (@ASpMachI.img_factsI rc))
          | exact (GlobShzTopA.gs_frameTopA AIL (@ASpMachI.aci_I_eq rc))
          | exact (ASpMachOf.if_aci_fileA _ _ (@ASpMachI.img_factsI rc))
          | exact (ASpMachOf.if_aci_bufA _ _ (@ASpMachI.img_factsI rc))
          | exact (ASpMachOf.if_aci_dslcA _ _ (@ASpMachI.img_factsI rc))
          | exact (ASpMachOf.if_aci_errnoA _ _ (@ASpMachI.img_factsI rc))
          | exact (ASpMachOf.if_aci_gotstdA _ _ (@ASpMachI.img_factsI rc))
          | exact (ASpMachOf.if_aci_stdcA _ _ (@ASpMachI.img_factsI rc))
          | exact (ASpMachOf.if_aci_auxvA _ _ (@ASpMachI.img_factsI rc))
          (* keep_siteC's ACI_SSP / ACI_BUFH (and ACI_RSEG): AU drv_img_ranges rows BY AddrAU NAME (no DUA bound) *)
          | aci_row (AddrAU.d___stack_chk_guard) (addr! (AddrAU.d___stack_chk_guard + 8))
          | aci_row (AddrAU.d_ofl_lock) (addr! (AddrAU.d_stdin__buf + 0x38))
          | aci_row (AddrAU.seg0_lo) (addr! (AddrAU.seg0_hi + 0x1000)) ].

  (** KEEPC at THE instance *)
  Lemma KEEPC_I : forall RESV HA, A_ksiteC.keep_siteC_stmt RESV (LIBH HA) LibRepA.hpA AIL GSZ.
  Proof.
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
End ASpMachKC.
