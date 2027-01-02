(*                      (             ): the AU_A08 TOP, row piece 3 of 3 (D17b/DUAU/Tr2/Pf/AU_A08_top): Theorem a8U_arm8 :
   ArmStmtA.arm_stmtA .. 8 [def_header] on the r2 ASan+UBSan pin at the AU instance (librep := LibRepA.librepA ZdRepA.srep_defA
   ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA, hp := LibRepA.hpA); the row Pf/AU_A08_proof lifts it by ArmBudA.arm_stmtAxB_of0.
   THE PATH (model DUA/Sp/A8_modelA.op_def_headerA_split): target_run+0x1f6c the hn word s1 + 504 := 0 (A_hnslotA.minvc_hnA);
   want_def(V, hn) (WSITE, want_def_siteA_r2 ED.3); NULL -> the exit with DSL_SKIP; the gzip test (n & 0x100) and
   (n & 0xf0) >= 80 (a8U_wb_gzip = the model's 15 < WB_OF n); no reset -> the grant with rewound 0; deflateReset (RESET,
   deflateReset_siteO_r2): rc <> Z_OK -> the slot at the old n, the exit with DSL_SKIP; Z_OK -> dsl_hset(V, K_DEF, p, p,
   n & ~DEF_USED) (HSSITE, hset_siteA_r2, at LibRepDefA.minvc_hn_clearA's split invariant), s3 := 1; the grant of the 80-byte
   gz_header (a8U_grantA: ax8A opened there by a8U_ax8atA); the fields (core); the tail (AU_A08_tl). Every exit at the
   accounting tail's clamp entry (target_run+0x35e4 = acct_tailK_r2.A_TAIL_CLAMP) by Sites.acct_tailK_r2_proof.tail_clamp over
   Pf.AU_A15_exit.exit_hnA (the end memory's frame facts: arm 8 writes target_run's scratch words, so presFA winArmA from
   the entry; the continuation kxE). The hn word's frame facts are            's Pf.AU_A15_hn. Route:            's
   AU_A15_proof,          's ASan A_A08 rows (DUA/Tr2/Sp/A8_headA). Symbol + offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpVm. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp Require Import H_flagP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_u16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_take. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_stage.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A8_lemA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import A8_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_flag. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_csiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmReadA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKit25A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_flag_specA_r2 dsl_flag_specA_r2_proof dsl_u8_specA_r2 dsl_u8_specA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
(*           A8_axA edition 2 (additive): imports the phase-2 lemmas need *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u32_specA_r2 dsl_u32_specA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_flag. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_csiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_csiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmReadA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKit25A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKitM2A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesAW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import AFpkTacA.   (*         release path *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_csiteAC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2_proof.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation wz z := (Z_to_bv 64 z).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateApi2 GzHeader.
Import -(notations) DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A8_axA A_hnslotA ArmTopKitA A_libfullA A8_tailA A8_nhA ArmReadA ASpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA ArmBudA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require acct_tailK_r2 acct_tailK_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A15_exit AU_A15_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslRunD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require AFpZoneA RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmt2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2 AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A08_walkA AU_A08_walkC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A08_ax AU_A08_tl.
(* the head: want_def ED.3, deflateReset, dsl_hset; the hn word's frame facts (           ); LibRepDefA's n clear *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA LibRepAP LibRepDefA A_tr_T0 A_cstrWA AKitDefs A_ksiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require want_def_siteA_r2 deflateReset_siteO_r2 hset_siteA_r2 deflate_push_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A15_hn AU_A15_proof AU_A02_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A08_walkB.

Module CORE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A08_ax.
Module TL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A08_tl.
Module E15 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A15_exit.
Module L15 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A15_lib.
Module A8T := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_tailA.
Module MV := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.
Module A8X := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.
Module TK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.
Module HS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.
Module H15 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A15_hn.
Module HN := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.
Module AF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.
Module WD := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.
Module AU15P := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A15_proof.
Local Notation scr8A := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A08_ax.scr8A.

Local Notation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk.
Local Notation evtF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF.

Section AU8Top.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation LIB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA
                                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA
                                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
  #[local] Abbreviation hpL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation AX8 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A LIB hpL AI glob_shzA).
  Variable RESV : list (Z * Z).
  (** the core's Section hypotheses (A8_axA ED.2's head, word for word) *)
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Hypothesis AMC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memcpy_run6aF.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Let ACI_SSP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_ssp _ _ LAWS.
  Let ACI_BUFH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_bufh _ _ LAWS.
  Let ACI_RSEG := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_rseg _ _ LAWS.
  (** the tail's sites: the new header's law, deflateSetHeader's whole call, the note *)
  Hypothesis NEW_HEAD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtLawsA.LU_NEW_HEAD_A
                          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA.
  Hypothesis SH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmt2A.deflateSetHeader_stmtA.
  Hypothesis NSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt LIB hpL AI glob_shzA.
  (** the core's steps at the instance (                     over the core's About) *)
  Let a8U_txA := @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A08_ax.a8U_txA rc (LIB) (hpL) AI glob_shzA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_tailA.lr_frame_full) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_tailA.lr_vm_full) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_tailA.lr_arena_full) GS_FRAME ACI_FILE ACI_BUF.
  Let a8U_tmA := @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A08_ax.a8U_tmA rc (LIB) (hpL) AI glob_shzA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_tailA.lr_frame_full) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_tailA.lr_vm_full) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_tailA.lr_arena_full) GS_FRAME ACI_FILE ACI_BUF.
  Let a8U_hcA := @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A08_ax.a8U_hcA rc (LIB) (hpL) AI glob_shzA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_tailA.lr_frame_full) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_tailA.lr_vm_full) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_tailA.lr_arena_full) GS_FRAME ACI_FILE ACI_BUF.
  Let a8U_exA := @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A08_ax.a8U_exA rc RESV (LIB) (hpL) AI glob_shzA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_tailA.lr_frame_full) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_tailA.lr_vm_full) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_tailA.lr_arena_full) GS_FRAME ACI_FILE ACI_BUF MSETF AMC ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV LAWS.
  Let a8U_nmA := @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A08_ax.a8U_nmA rc RESV (LIB) (hpL) AI glob_shzA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_tailA.lr_frame_full) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_tailA.lr_vm_full) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_tailA.lr_arena_full) GS_FRAME ACI_FILE ACI_BUF MSETF AMC ACI_GOTSTD ACI_STDC LAWS.
  Let a8U_cmA := @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A08_ax.a8U_cmA rc RESV (LIB) (hpL) AI glob_shzA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_tailA.lr_frame_full) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_tailA.lr_vm_full) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_tailA.lr_arena_full) GS_FRAME ACI_FILE ACI_BUF MSETF AMC ACI_GOTSTD ACI_STDC LAWS.

  (** the shared exit: at the clamp entry with the loop file of arm_regsA (s4 = rc, s6 = the op), the invariant at the
      end state, the end memory's slots and scratch, presFA winArmA from the arm's entry memory *)
  Lemma a8U_exitA : forall (F : actxA) RNG RNG4 (d d4 : DS) s4 (m0 m4 : mem) c4 (rcv : Z) (k : Z)
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s3 s9 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_s1 F = ac_sp F ->
    ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) -> ac_s1 F + 536 <= 2^47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> 0 <= rcv <= 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_ok d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_liberr d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_skip d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    fpk (ac_L F) RNG RNG4 -> fpA F RNG4 ->
    MemInvAc LIB hpL AI glob_shzA F RNG4 d4 s4 m4 c4 -> pslotsA F m4 -> pscratchA F m4 ->
    presFA AI F (winArmA F) m0 m4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d4 ->
    0 <= k <= 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA k d d4 ->
    0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d4) ->
    evtF psegs RNG4
      (fun ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG4
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.accountD (Z.of_N 8) rcv d4) s4
                    (fun r1 s1 R1 ms1 => fpk (ac_L F) RNG R1
                                         /\ arm_postA LIB hpL AI glob_shzA F 8 d m0 (wz (ac_gp F)) (wz RATP_A) s0 r1 s1 R1 ms1) ms')
      (MS (arm_regsA F ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 (wz (Z.of_N 8)) s3 (wz rcv)
             (wz (Z.of_N 8)) s9 t3 t4 t5 t6)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP) fc None m4 (seg_rom psegs)).
  Proof.
    intros F RNG RNG4 d d4 s4 m0 m4 c4 rcv k ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s3 s9 t3 t4 t5 t6 FR fc
           AOK ES1 STOP S47 FRM RCB NOK NLE NSK FK4 FP4 MC4 PS4 PSC4 PR04 DI4 KB MF4 NP4.
    pose proof (actx_okA_site F AOK) as AS.
    destruct (proj1 (MemInvAc_iff LIB hpL AI glob_shzA F RNG4 d4 s4 m4 c4) MC4) as (LA4 & LBL4 & errv4 & MO4).
    pose proof MO4 as (V4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI4 & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.rd_pre_ofA LIB hpL AI glob_shzA F RNG4 d4 s4 m4 c4 AS MC4 NP4)
      as (WFC4 & _).
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_clamp _ F RNG4 c4 FR fc WFC4 m4 (Z.of_N 8) rcv);
      [lia| lia| | exact V4| exact MI4| ].
    - split; [exact AOK|]. split; [exact ES1|]. split; [exact STOP|]. split; [exact FP4| exact PS4].
    - replace (Z.min rcv 2) with rcv by lia.
      eapply (E15.exit_hnA LIB hpL AI glob_shzA A8T.lr_frame_full A8T.lr_vm_full LAWS 8%N F RNG RNG4 d d4 s4 m0 m4 _ rcv);
        [ exact AOK | exact ES1 | exact S47 | exact FRM | lia | exact NOK | exact NLE | exact NSK | exact FK4 | exact MC4
        | exact PS4 | exact PSC4 | exact PR04 | exact DI4 | exact (L15.mfA_arm_frame15 k d d4 KB MF4) ].
  Qed.

  (** the arm's continuation at the clamp entry P8_ACCT (what the tail hands over; the top closes it by a8U_exitA) *)
  Definition kxA (F : actxA) (RNG : footprint) (m0 : mem) (d0 : DS) (K A hn rewound : Z)
      (Q : (Z * DS)%type -> PStateA -> footprint -> machine_state -> Prop) (x8 x18 x23 x27 : word) : Prop :=
    forall (RNG' : footprint) (D' : DS) (s' : PStateA) (m' : mem) (c' : vmc) (rcv : Z) (FR' : bvmap 5 word) (fc' : bv 32)
           (nn' y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y25 y28 y29 y30 y31 : word),
      fpk (ac_L F) RNG RNG' -> fpA F RNG' -> MemInvAc LIB hpL AI glob_shzA F RNG' D' s' m' c' ->
      presFA AI F (winArmA F) m0 m' -> pslotsA F m' ->
      scr8A F m' (wz (Z.shiftr (A + 16 + 68) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)) (wz rewound)
        (wz (A + 16 + 32)) (wz hn) nn' ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv D' -> mfA (K + 1) d0 D' ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' -> (rcv = Z_OK \/ rcv = Z_STREAM_ERROR) ->
      evtF psegs RNG' (Q (rc_okZ rcv, D') s' RNG')
        (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 x8 (wz (ac_s1 F)) y10 y11 y12 y13 y14 y15 y16 y17
                 x18 y19 (wz (rc_okZ rcv)) (wz (ac_fr F + 160)) x18 x23 (wz 1) y25 (wz (V_A F)) x27 y28 y29 y30 y31)
            FR' (wz AU_A08_walkA.P8_ACCT) fc' None m' (seg_rom psegs)).

  Lemma kxA_fpk : forall F RNG RNG0 m0 d0 K A hn rewound Q x8 x18 x23 x27, fpk (ac_L F) RNG0 RNG ->
    kxA F RNG0 m0 d0 K A hn rewound Q x8 x18 x23 x27 -> kxA F RNG m0 d0 K A hn rewound Q x8 x18 x23 x27.
  Proof.
    intros F RNG RNG0 m0 d0 K A hn rewound Q x8 x18 x23 x27 FK KX. unfold kxA in *. intros.
    eapply KX; try eassumption. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; eassumption.
  Qed.

  (** the comment and the tail: at P8_CMF with the extra / name buffers in place *)
  Lemma a8U_ctA : forall (F : actxA) (RNG : footprint) (m0 : mem) (d0 d2 : DS) (LA2 LBL : list ablk3) (ps : list Z) (K : Z)
      (d : DS) (s : PStateA) (m : mem) (c : vmc) (pre : list ablk3) (errv : word) (p : aptrA) (A : Z) (slot : N) (hn : Z)
      (ds1 : deflate_state) (z1 : zstrm) (hn1 rewound pv : Z)
      (text hcrc : bool) (time : Z) (os xf : N) (ex nm : option (list Z)) (exa nma : Z) (qe qn : list ablk3) (nn : word)
      (Q : (Z * DS)%type -> PStateA -> footprint -> machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x23 x25 x27 x28 x29 x30 x31 : word),
    actx_siteA F -> fpA F RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    ac_s1 F = ac_sp F ->
    ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) -> ac_s1 F + 536 <= 2^47 ->
    AX8 F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d s m c pre errv ->
    pre = qn ++ qe ++ [(p, A, 96)] -> A8X.obufA qe ex exa m -> A8X.obufA qn nm nma m -> (forall l, nm = Some l -> In 0 l) ->
    pslotsA F m ->
    scr8A F m (wz (Z.shiftr (A + 16 + 68) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)) (wz rewound)
      (wz (A + 16 + 32)) (wz hn) nn ->
    (4 <= length LA2)%nat -> 0 <= K ->
    0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    rw_cells psegs m (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells (Z.b2z text) time (Z.of_N xf) (Z.of_N os) exa
                                (match ex with Some l => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l | None => 0 end) nma 0 (Z.b2z hcrc)) ->
    (slot < 16)%N -> nthN slot (d_h d2) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |} ->
    nthN slot ps 0 = pv ->
    0 <= hn < 2^64 -> (Z.land hn1 DslZlib.DEF_USED = 0 \/ DslZlib.WB_OF hn1 <= 15) -> (rewound = 0 \/ rewound = 1) ->
    0 <= time < 2^32 -> (os < 256)%N -> (xf < 256)%N ->
    (forall dx, mfA K d0 dx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes dx + 239 < 2^63) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 3 ->
    kxA F RNG m0 d0 K A hn rewound Q x8 x18 x23 x27 ->
    implMDA RNG (a8A_cM RESV slot hn ds1 z1 hn1 rewound text time os xf hcrc ex nm d) s Q
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
               x18 (wz (A + 16 + 40)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (wz (A + 16 + 68)) (wz (A + 16))
               x23 (wz pv) x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz AU_A08_walkC.P8_CMF) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps K d s m c pre errv p A slot hn ds1 z1 hn1 rewound pv text hcrc time os xf ex nm exa nma
           qe qn nn Q FR fc x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x23 x25 x27 x28 x29 x30 x31
           AOK FP RSV ES1 STOP S47 AX EPRE OE ON NULN PS SC L4 K0 NP FC HC SLT NTH PWSL HNR RST RWR TMR OSR XFR OBQ0 SM0 SM3 KX.
    pose proof AX as (MO & _).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _). fold (LBa F (pre ++ LA2) LBL) in HP.
    assert (INH : In (p, A, 96) pre) by (rewrite EPRE; apply in_or_app; right; apply in_or_app; right; left; reflexivity).
    unfold a8A_cM.
    eapply (a8U_cmA F RNG m0 d0 d2 LA2 LBL ps K d s m c p A pre errv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q FR fc);
      [exact AX| exact INH| exact AOK| exact FP| exact RSV| exact ES1| exact STOP| exact S47| exact PS| exact SC| exact K0| exact L4
      | exact NP| exact FC| exact HC|].
    intros cm d6 s6 RNG6 m6 c6 pre6 FR6 fc6 y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
           FPK6 FC6 AX6 PS6 SC6 NKX6 CMF.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG6 RNG _ _ m AOK HP FPK6 FP) as FP6.
    pose proof AX6 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MF6 & _).
    (* the old buffers ride through the comment's steps *)
    assert (SUBK : forall b, In b (qn ++ qe) -> In b pre /\ b <> (p, A, 96)).
    { intros b Hb. split; [rewrite EPRE, app_assoc; apply in_or_app; left; exact Hb|].
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.pre_last_neA AI F RNG s (qn ++ qe) (p, A, 96) LA2 LBL m b);
        [rewrite <- (app_assoc qn qe [(p, A, 96)]), <- EPRE; exact HP| exact Hb]. }
    pose proof (A8X.obufA_keepA pre (p, A, 96) qe ex exa m m6 ltac:(intros b Hb; apply SUBK; apply in_or_app; right; exact Hb) NKX6 OE)
      as OE6.
    pose proof (A8X.obufA_keepA pre (p, A, 96) qn nm nma m m6 ltac:(intros b Hb; apply SUBK; apply in_or_app; left; exact Hb) NKX6 ON)
      as ON6.
    (* the comment's buffer, uniformly *)
    assert (CMU : exists qc cma, pre6 = qc ++ pre /\ A8X.obufA qc cm cma m6 /\ (forall l, cm = Some l -> In 0 l)
                  /\ rw_cells psegs m6 (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells (Z.b2z text) time
                       (Z.of_N xf) (Z.of_N os) exa (match ex with Some l => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l | None => 0 end)
                       nma cma (Z.b2z hcrc))).
    { destruct cm as [l|].
      - destruct CMF as (pc & Ac & -> & HC6 & BF6 & BY6 & NUL6 & LN6).
        exists [(pc, Ac, 16 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l)], (Ac + 16).
        split; [reflexivity|]. split; [exists pc, Ac; split; [reflexivity|]; split; [reflexivity|]; split; [exact BF6|]; split; [exact BY6| lia]|].
        split; [intros l' E; inversion E; subst; exact NUL6| exact HC6].
      - destruct CMF as (-> & HC6). exists [], 0. split; [reflexivity|]. split; [split; reflexivity|].
        split; [intros l' E; discriminate| exact HC6]. }
    destruct CMU as (qc & cma & EP6 & OC6 & NULC & HC6).
    (* ==== the tail ==== *)
    eapply (TL.a8U_tailA AI glob_shzA GS_FRAME ACI_FILE ACI_BUF ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_SSP ACI_BUFH ACI_RSEG
              NEW_HEAD SH NSITE F RNG6 m0 d0 d2 LA2 LBL ps K d6 s6 m6 c6 pre6 errv p A slot hn ds1 z1 hn1 rewound pv
              text hcrc time os xf ex nm cm exa nma cma nn Q FR6 fc6);
      [ exact AOK | exact FP6 | exact ES1 | exact STOP | exact S47 | exact AX6 | exact PS6 | exact SC6 | exact L4 | exact K0
      | exact SLT | exact NTH | exact PWSL | exact HNR | exact RST | exact RWR
      | exists qe, qn, qc; split; [rewrite EP6, EPRE; reflexivity|]; split; [exact OE6|]; split; [exact ON6| exact OC6]
      | exact NULN | exact NULC | exact HC6 | exact TMR | exact OSR | exact XFR | exact FC6 | exact (OBQ0 _ MF6) | exact SM0 | exact SM3
      | ].
    intros. eapply (kxA_fpk F RNG6 RNG m0 d0 K A hn rewound Q x8 x18 x23 x27 FPK6 KX); eassumption.
  Qed.

  (** the name, then the comment and the tail: at P8_NMF with the extra field's buffer in place *)
  Lemma a8U_nctA : forall (F : actxA) (RNG : footprint) (m0 : mem) (d0 d2 : DS) (LA2 LBL : list ablk3) (ps : list Z) (K : Z)
      (d : DS) (s : PStateA) (m : mem) (c : vmc) (pre : list ablk3) (errv : word) (p : aptrA) (A : Z) (slot : N) (hn : Z)
      (ds1 : deflate_state) (z1 : zstrm) (hn1 rewound pv : Z)
      (text hcrc : bool) (time : Z) (os xf : N) (ex : option (list Z)) (exa : Z) (qe : list ablk3) (nn : word)
      (Q : (Z * DS)%type -> PStateA -> footprint -> machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x23 x25 x27 x28 x29 x30 x31 : word),
    actx_siteA F -> fpA F RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    ac_s1 F = ac_sp F ->
    ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) -> ac_s1 F + 536 <= 2^47 ->
    AX8 F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d s m c pre errv ->
    pre = qe ++ [(p, A, 96)] -> A8X.obufA qe ex exa m ->
    pslotsA F m ->
    scr8A F m (wz (Z.shiftr (A + 16 + 68) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)) (wz rewound)
      (wz (A + 16 + 32)) (wz hn) nn ->
    (4 <= length LA2)%nat -> 0 <= K ->
    0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    rw_cells psegs m (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells (Z.b2z text) time (Z.of_N xf) (Z.of_N os) exa
                                (match ex with Some l => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l | None => 0 end) 0 0 (Z.b2z hcrc)) ->
    (slot < 16)%N -> nthN slot (d_h d2) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |} ->
    nthN slot ps 0 = pv ->
    0 <= hn < 2^64 -> (Z.land hn1 DslZlib.DEF_USED = 0 \/ DslZlib.WB_OF hn1 <= 15) -> (rewound = 0 \/ rewound = 1) ->
    0 <= time < 2^32 -> (os < 256)%N -> (xf < 256)%N ->
    (forall dx, mfA K d0 dx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes dx + 239 < 2^63) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 3 ->
    kxA F RNG m0 d0 K A hn rewound Q x8 x18 x23 x27 ->
    implMDA RNG (a8A_nM RESV slot hn ds1 z1 hn1 rewound text time os xf hcrc ex d) s Q
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (wz (A + 16 + 68)) (wz (A + 16))
               x23 (wz pv) x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz AU_A08_walkC.P8_NMF) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps K d s m c pre errv p A slot hn ds1 z1 hn1 rewound pv text hcrc time os xf ex exa qe nn
           Q FR fc x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x23 x25 x27 x28 x29 x30 x31
           AOK FP RSV ES1 STOP S47 AX EPRE OE PS SC L4 K0 NP FC HC SLT NTH PWSL HNR RST RWR TMR OSR XFR OBQ0 SM0 SM3 KX.
    pose proof AX as (MO & _).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _). fold (LBa F (pre ++ LA2) LBL) in HP.
    assert (INH : In (p, A, 96) pre) by (rewrite EPRE; apply in_or_app; right; left; reflexivity).
    unfold a8A_nM.
    eapply (a8U_nmA F RNG m0 d0 d2 LA2 LBL ps K d s m c p A pre errv _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q FR fc);
      [exact AX| exact INH| exact AOK| exact FP| exact RSV| exact ES1| exact STOP| exact S47| exact PS| exact SC| exact K0| exact L4
      | exact NP| exact FC| exact HC|].
    intros nm d5 s5 RNG5 m5 c5 pre5 FR5 fc5 y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
           FPK5 FC5 AX5 PS5 SC5 NKX5 NMF.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG5 RNG _ _ m AOK HP FPK5 FP) as FP5.
    pose proof (A8X.obufA_keepA pre (p, A, 96) qe ex exa m m5
                  ltac:(intros b Hb; split; [rewrite EPRE; apply in_or_app; left; exact Hb|];
                        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.pre_last_neA AI F RNG s qe (p, A, 96) LA2 LBL m b);
                        [rewrite <- EPRE; exact HP| exact Hb]) NKX5 OE) as OE5.
    assert (NMU : exists qn nma, pre5 = qn ++ pre /\ A8X.obufA qn nm nma m5 /\ (forall l, nm = Some l -> In 0 l)
                  /\ rw_cells psegs m5 (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells (Z.b2z text) time
                       (Z.of_N xf) (Z.of_N os) exa (match ex with Some l => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l | None => 0 end)
                       nma 0 (Z.b2z hcrc))).
    { destruct nm as [l|].
      - destruct NMF as (pn & An & -> & HC5 & BF5 & BY5 & NUL5 & LN5).
        exists [(pn, An, 16 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l)], (An + 16).
        split; [reflexivity|]. split; [exists pn, An; split; [reflexivity|]; split; [reflexivity|]; split; [exact BF5|]; split; [exact BY5| lia]|].
        split; [intros l' E; inversion E; subst; exact NUL5| exact HC5].
      - destruct NMF as (-> & HC5). exists [], 0. split; [reflexivity|]. split; [split; reflexivity|].
        split; [intros l' E; discriminate| exact HC5]. }
    destruct NMU as (qn & nma & EP5 & ON5 & NULN & HC5).
    eapply (a8U_ctA F RNG5 m0 d0 d2 LA2 LBL ps K d5 s5 m5 c5 pre5 errv p A slot hn ds1 z1 hn1 rewound pv
              text hcrc time os xf ex nm exa nma qe qn nn Q FR5 fc5);
      [ exact AOK | exact FP5 | exact RSV | exact ES1 | exact STOP | exact S47 | exact AX5 | rewrite EP5, EPRE; reflexivity
      | exact OE5 | exact ON5 | exact NULN | exact PS5 | exact SC5 | exact L4 | exact K0 | exact NP | exact FC5 | exact HC5
      | exact SLT | exact NTH | exact PWSL | exact HNR | exact RST | exact RWR | exact TMR | exact OSR | exact XFR | exact OBQ0
      | exact SM0 | exact SM3 | exact (kxA_fpk F RNG5 RNG m0 d0 K A hn rewound Q x8 x18 x23 x27 FPK5 KX) ].
  Qed.

  (** the extra field, then the name, the comment and the tail: at the extra field's flag call (back from hcrc's) *)
  Lemma a8U_restA : forall (F : actxA) (RNG : footprint) (m0 : mem) (d0 d2 : DS) (LA2 LBL : list ablk3) (ps : list Z) (K : Z)
      (d : DS) (s : PStateA) (m : mem) (c : vmc) (errv : word) (p : aptrA) (A : Z) (slot : N) (hn : Z)
      (ds1 : deflate_state) (z1 : zstrm) (hn1 rewound pv : Z)
      (text hcrc : bool) (time : Z) (os xf : N) (pk nn : word)
      (Q : (Z * DS)%type -> PStateA -> footprint -> machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x23 x25 x27 x28 x29 x30 x31 : word),
    actx_siteA F -> fpA F RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    ac_s1 F = ac_sp F ->
    ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) -> ac_s1 F + 536 <= 2^47 ->
    AX8 F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d s m c [(p, A, 96)] errv ->
    pslotsA F m ->
    scr8A F m (wz (Z.shiftr (A + 16 + 68) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)) (wz rewound) pk (wz hn) nn ->
    (4 <= length LA2)%nat -> 0 <= K ->
    0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    rw_cells psegs m (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells (Z.b2z text) time (Z.of_N xf) (Z.of_N os)
                                0 0 0 0 (Z.b2z hcrc)) ->
    (slot < 16)%N -> nthN slot (d_h d2) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |} ->
    nthN slot ps 0 = pv ->
    0 <= hn < 2^64 -> (Z.land hn1 DslZlib.DEF_USED = 0 \/ DslZlib.WB_OF hn1 <= 15) -> (rewound = 0 \/ rewound = 1) ->
    0 <= time < 2^32 -> (os < 256)%N -> (xf < 256)%N ->
    (forall dx, mfA K d0 dx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes dx + 239 < 2^63) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 3 ->
    kxA F RNG m0 d0 K A hn rewound Q x8 x18 x23 x27 ->
    implMDA RNG (a8A_eM RESV slot hn ds1 z1 hn1 rewound text time os xf hcrc d) s Q
      (MS (mkR (wz AU_A08_walkA.P8_RET_F3) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 (wz (ac_s1 F)) (wz (V_A F))
               x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (wz (A + 16 + 68))
               (wz (A + 16)) x23 (wz pv) x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_flag) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps K d s m c errv p A slot hn ds1 z1 hn1 rewound pv text hcrc time os xf pk nn
           Q FR fc x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x23 x25 x27 x28 x29 x30 x31
           AOK FP RSV ES1 STOP S47 AX PS SC L4 K0 NP FC HC SLT NTH PWSL HNR RST RWR TMR OSR XFR OBQ0 SM0 SM3 KX.
    pose proof AX as (MO & _).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _). fold (LBa F ([(p, A, 96)] ++ LA2) LBL) in HP.
    unfold a8A_eM.
    eapply (a8U_exA F RNG m0 d0 d2 LA2 LBL ps K d s m c p A [] errv _ _ _ _ _ _ _ _ _ _ _ _ Q FR fc);
      [exact AX| exact AOK| exact FP| exact RSV| exact ES1| exact STOP| exact S47| exact PS| exact SC| exact K0| exact L4| exact NP
      | exact HC|].
    intros ex d4 s4 RNG4 m4 c4 pre4 y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y25 y28 y29 y30 y31 FPK4 AX4 PS4 (nn4 & SC4) EXF.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG4 RNG _ _ m AOK HP FPK4 FP) as FP4.
    assert (EXU : exists qe exa, pre4 = qe ++ [(p, A, 96)] /\ A8X.obufA qe ex exa m4
                  /\ rw_cells psegs m4 (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells (Z.b2z text) time
                       (Z.of_N xf) (Z.of_N os) exa (match ex with Some l => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l | None => 0 end)
                       0 0 (Z.b2z hcrc))).
    { destruct ex as [l|].
      - destruct EXF as (pe & Ae & -> & HC4 & BF4 & BY4 & LN4).
        exists [(pe, Ae, 16 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l)], (Ae + 16).
        split; [reflexivity|]. split; [exists pe, Ae; split; [reflexivity|]; split; [reflexivity|]; split; [exact BF4|]; split; [exact BY4| exact LN4]|].
        exact HC4.
      - destruct EXF as (-> & HC4). exists [], 0. split; [reflexivity|]. split; [split; reflexivity| exact HC4]. }
    destruct EXU as (qe & exa & EP4 & OE4 & HC4).
    eapply (a8U_nctA F RNG4 m0 d0 d2 LA2 LBL ps K d4 s4 m4 c4 pre4 errv p A slot hn ds1 z1 hn1 rewound pv
              text hcrc time os xf ex exa qe nn4 Q FR fc);
      [ exact AOK | exact FP4 | exact RSV | exact ES1 | exact STOP | exact S47 | exact AX4 | exact EP4 | exact OE4 | exact PS4 | exact SC4
      | exact L4 | exact K0 | exact NP | exact FC | exact HC4
      | exact SLT | exact NTH | exact PWSL | exact HNR | exact RST | exact RWR | exact TMR | exact OSR | exact XFR | exact OBQ0
      | exact SM0 | exact SM3 | exact (kxA_fpk F RNG4 RNG m0 d0 K A hn rewound Q x8 x18 x23 x27 FPK4 KX) ].
  Qed.

  (** THE FIELDS (11-15 a8A_zbA's chain on the AU walk): back from the header's dsl_zalloc (P8_RET_Z1, the header h = A + 16
      granted and zero) through text, time, os, xflags (the rewound flag s3 to SB+232), hcrc, then restA *)
  Lemma a8U_fieldsA : forall (F : actxA) (RNG : footprint) (m0 : mem) (d0 d2 : DS) (LA2 LBL : list ablk3) (ps : list Z) (K : Z)
      (d : DS) (s : PStateA) (m : mem) (c : vmc) (p : aptrA) (A : Z) (errv : word) (slot : N) (hn : Z)
      (ds1 : deflate_state) (z1 : zstrm) (hn1 rewound pv : Z) (sa rw pk nn : word)
      (Q : (Z * DS)%type -> PStateA -> footprint -> machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    actx_siteA F -> fpA F RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    ac_s1 F = ac_sp F ->
    ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) -> ac_s1 F + 536 <= 2^47 ->
    AX8 F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d s m c [(p, A, 96)] errv ->
    pslotsA F m -> scr8A F m sa rw pk (wz hn) nn -> (4 <= length LA2)%nat -> 0 <= K ->
    0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    rw_cells psegs m (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells 0 0 0 0 0 0 0 0 0) ->
    (slot < 16)%N -> nthN slot (d_h d2) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |} ->
    nthN slot ps 0 = pv ->
    0 <= hn < 2^64 -> (Z.land hn1 DslZlib.DEF_USED = 0 \/ DslZlib.WB_OF hn1 <= 15) -> (rewound = 0 \/ rewound = 1) ->
    (forall dx, mfA K d0 dx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes dx + 239 < 2^63) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 3 ->
    kxA F RNG m0 d0 K A hn rewound Q x8 x18 x23 x27 ->
    implMDA RNG (a8A_fieldsM RESV slot hn ds1 z1 hn1 rewound d) s Q
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 (wz (ac_s1 F)) (wz (A + 16)) x11 x12 x13 x14 x15 x16 x17
               x18 (wz rewound) x20 x21 x22 x23 (wz pv) x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz AU_A08_walkA.P8_RET_Z1) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps K d s m c p A errv slot hn ds1 z1 hn1 rewound pv sa rw pk nn Q FR fc
           x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x25 x27 x28 x29 x30 x31
           AOK FP RSV ES1 STOP S47 AX PS SC L4 K0 NP FC HC SLT NTH PWSL HNR RST RWR OBQ0 SM0 SM3 KX.
    unfold a8A_fieldsM.
    (* ==== text ==== *)
    eapply (a8U_txA F RNG m0 d0 d2 LA2 LBL ps K d s m c p A [] errv sa rw pk (wz hn) nn _ _ Q FR fc);
      [exact AX| exact AOK| exact FP| exact ES1| exact STOP| exact S47| exact PS| exact SC| exact K0| exact L4| exact NP| exact HC|].
    intros m1 c1 x5a x11a x12a x13a x14a x15a x16a x17a AX1 PS1 SC1 HC1. cbv beta.
    (* ==== time ; os ; xflags (s3, the rewound flag, to SB+232) ==== *)
    eapply (a8U_tmA F RNG m0 d0 d2 LA2 LBL ps K _ s m1 c1 p A [] errv _ sa rw pk (wz hn) nn _ _ Q FR fc);
      [exact AX1| exact AOK| exact FP| exact ES1| exact STOP| exact S47| exact PS1| exact SC1| exact K0| exact L4| exact NP| exact HC1|].
    intros m2 c2 x11b x12b x13b x14b x15b x16b x17b AX2 PS2 SC2 HC2 TR2. cbv beta.
    (* ==== hcrc (its field's shadow address to SB+168) ==== *)
    eapply (a8U_hcA F RNG m0 d0 d2 LA2 LBL ps K _ s m2 c2 p A [] errv _ _ _ _ sa (wz rewound) pk (wz hn) nn _ _ Q FR fc);
      [exact AX2| exact AOK| exact FP| exact ES1| exact STOP| exact S47| exact PS2| exact SC2| exact K0| exact L4| exact NP| exact HC2|].
    intros m3 c3 x5c x11c x12c x13c x14c x15c x16c x17c AX3 PS3 SC3 HC3. cbv beta.
    (* ==== the extra field, the name, the comment, the tail ==== *)
    eapply (a8U_restA F RNG m0 d0 d2 LA2 LBL ps K _ s m3 c3 errv p A slot hn ds1 z1 hn1 rewound pv _ _ _ _ _ pk nn Q FR fc);
      [ exact AOK | exact FP | exact RSV | exact ES1 | exact STOP | exact S47 | exact AX3 | exact PS3 | exact SC3 | exact L4 | exact K0
      | exact NP | exact FC | exact HC3 | exact SLT | exact NTH | exact PWSL | exact HNR | exact RST | exact RWR | exact TR2
      | apply N.mod_lt; discriminate | apply N.mod_lt; discriminate | exact OBQ0 | exact SM0 | exact SM3 | exact KX ].
  Qed.

  (** the arm's continuation at P8_ACCT for every path (rc in s4, the op in s2 / s6, s5 the F + 160 slot, s8 = 1): the end
      state's invariant, its slots and scratch, presFA winArmA from the entry, at most 64 notes since the entry *)
  Definition kxE (F : actxA) (RNG : footprint) (m0 : mem) (d0 : DS) (kb : Z)
      (Q : (Z * DS)%type -> PStateA -> footprint -> machine_state -> Prop) (x8 x18 x23 x27 : word) : Prop :=
    forall (RNG' : footprint) (D' : DS) (s' : PStateA) (m' : mem) (c' : vmc) (rc : Z) (FR' : bvmap 5 word) (fc' : bv 32)
           (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y25 y28 y29 y30 y31 : word),
      fpk (ac_L F) RNG RNG' -> fpA F RNG' -> MemInvAc LIB hpL AI glob_shzA F RNG' D' s' m' c' ->
      presFA AI F (winArmA F) m0 m' -> pslotsA F m' -> pscratchA F m' ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv D' -> (exists k, 0 <= k <= kb /\ mfA k d0 D') ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' -> 0 <= rc <= 2 ->
      evtF psegs RNG' (Q (rc, D') s' RNG')
        (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 x8 (wz (ac_s1 F)) y10 y11 y12 y13 y14 y15 y16 y17
                 x18 y19 (wz rc) (wz (ac_fr F + 160)) x18 x23 (wz 1) y25 (wz (V_A F)) x27 y28 y29 y30 y31)
            FR' (wz AU_A08_walkA.P8_ACCT) fc' None m' (seg_rom psegs)).

  Lemma kxE_fpk : forall F RNG RNG0 m0 d0 kb Q x8 x18 x23 x27, fpk (ac_L F) RNG0 RNG ->
    kxE F RNG0 m0 d0 kb Q x8 x18 x23 x27 -> kxE F RNG m0 d0 kb Q x8 x18 x23 x27.
  Proof.
    intros F RNG RNG0 m0 d0 kb Q x8 x18 x23 x27 FK KE. unfold kxE in *. intros.
    eapply KE; try eassumption. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; eassumption.
  Qed.

  Lemma kxA_of_kxE : forall F RNG m0 d0 kb K A hn rewound Q x8 x18 x23 x27,
    0 <= ac_s1 F -> ac_s1 F + 536 <= 2^64 -> 0 <= K -> K + 1 <= kb ->
    kxE F RNG m0 d0 kb Q x8 x18 x23 x27 -> kxA F RNG m0 d0 K A hn rewound Q x8 x18 x23 x27.
  Proof.
    intros F RNG m0 d0 kb K A hn rewound Q x8 x18 x23 x27 S0 S64 K0 K64 KE. unfold kxA, kxE in *.
    intros RNG' D' s' m' c' rcv FR' fc' nn' y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y25 y28 y29 y30 y31
           FK FP' MC PR PS SC DI MT FC RCV.
    eapply KE; [exact FK| exact FP'| exact MC| exact PR| exact PS| exact (CORE.pscratchA_of_scr8A F m' _ _ _ _ _ S0 S64 SC)
               | exact DI| exists (K + 1); split; [lia| exact MT]| exact FC|].
    unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR. destruct (rcv =? 0); lia.
  Qed.

  Let ax8A_za := @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A_za rc RESV LIB hpL AI glob_shzA
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_tailA.lr_frame_full OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_tailA.lr_vm_full
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_tailA.lr_arena_full GS_FRAME ACI_FILE ACI_BUF MSETF ACI_DSLC ACI_ERRNO
                   ACI_GOTSTD ACI_STDC ACI_AUXV LAWS.

  (** the header's grant (a8A_bodyM): dsl_zalloc(V, 80) ; refused -> the exit with DSL_SKIP | the zero header -> the fields *)
  Lemma a8U_grantA : forall (F : actxA) (RNG : footprint) (m0 : mem) (d0 d2 : DS) (LA2 LBL : list ablk3) (ps : list Z) (K : Z)
      (d : DS) (s : PStateA) (m : mem) (c : vmc) (errv : word) (slot : N) (hn : Z)
      (ds1 : deflate_state) (z1 : zstrm) (hn1 rewound pv kb : Z) (sa rw pk nn : word)
      (Q : (Z * DS)%type -> PStateA -> footprint -> machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    actx_siteA F -> fpA F RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    ac_s1 F = ac_sp F ->
    ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) -> ac_s1 F + 536 <= 2^47 ->
    AX8 F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d s m c [] errv ->
    pslotsA F m -> scr8A F m sa rw pk (wz hn) nn -> (4 <= length LA2)%nat -> 0 <= K -> K + 1 <= kb ->
    0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    (slot < 16)%N -> nthN slot (d_h d2) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |} ->
    nthN slot ps 0 = pv ->
    0 <= hn < 2^64 -> (Z.land hn1 DslZlib.DEF_USED = 0 \/ DslZlib.WB_OF hn1 <= 15) -> (rewound = 0 \/ rewound = 1) ->
    (forall dx, mfA K d0 dx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes dx + 239 < 2^63) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 3 ->
    kxE F RNG m0 d0 kb Q x8 x22 x23 x27 ->
    implMDA RNG (a8A_bodyM RESV slot hn ds1 z1 hn1 rewound d) s Q
      (MS (mkR (wz AU_A08_walkA.P8_RET_Z1) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 (wz (ac_s1 F)) (wz (V_A F)) (wz 80)
               x12 x13 x14 x15 x16 x17 x22 (wz rewound) (wz 2) (wz (ac_fr F + 160)) x22 x23 (wz pv) x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_zalloc) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps K d s m c errv slot hn ds1 z1 hn1 rewound pv kb sa rw pk nn Q FR fc
           x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x22 x23 x25 x27 x28 x29 x30 x31
           AOK FP RSV ES1 STOP S47 AX PS SC L4 K0 K64 NP FC SLT NTH PWSL HNR RST RWR OBQ0 SM0 SM3 KE.
    pose proof AX as (MO & _ & _ & _ & PR0 & _ & _ & _ & _ & MF & DI & _).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _). fold (LBa F ([] ++ LA2) LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & _). unfold ARM_STACK_A in ALS.
    pose proof (@ATOP_lo rc) as AL.
    assert (S0 : 0 <= ac_s1 F) by (clear - ALO AL ALS ES1; lia).
    assert (S64 : ac_s1 F + 536 <= 2^64) by (clear - S47; lia).
    unfold a8A_bodyM.
    replace OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.SIZEOF_gz_header with (Z.to_N 80) by reflexivity.
    eapply (ax8A_za F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d s m c [] errv 80 _ _ Q FR fc);
      [ exact AX | exact AOK | exact FP | exact RSV | lia | exact K0
      | unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.ZALLOC_STACK_A,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK in *; clear - ALS; lia
      | clear - A32; Z.div_mod_to_equations; lia |].
    intros ok d' s' RNG' m' c' pre' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FPK AX' KS CASE.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even AU_A08_walkA.P8_RET_Z1) by (unfold AU_A08_walkA.P8_RET_Z1; lia).
    pose proof KS as (NK & PF).
    pose proof (CORE.scr8A_presFA AI F m m' _ _ _ _ _ AOK ES1 S47 PF SC) as SC'.
    assert (PS' : pslotsA F m').
    { eapply TK.pslotsA_presF; [lia| rewrite ES1; apply Z.le_refl| exact S47| | exact PF| exact PS].
      eapply Z.le_trans; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.V_belowA; exact AOK| lia]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG' RNG _ _ m AOK HP FPK FP) as FP'.
    pose proof AX' as (MO' & _ & _ & _ & PR0' & _ & _ & _ & _ & MF' & DI' & _).
    destruct ok; cbn [negb].
    - (* ---- granted: the zero header at A + 16 ---- *)
      destruct CASE as (pg & Ag & -> & -> & -> & ZB & BR).
      eapply (a8U_fieldsA F RNG' m0 d0 d2 LA2 LBL ps K _ s' m' c' pg Ag errv slot hn ds1 z1 hn1 rewound pv sa rw pk nn Q FR fc);
        [ exact AOK | exact FP' | exact RSV | exact ES1 | exact STOP | exact S47 | exact AX' | exact PS' | exact SC' | exact L4
        | exact K0 | exact NP | exact FC | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.hcells_zeroA m' (Ag + 16) ZB)
        | exact SLT | exact NTH | exact PWSL | exact HNR | exact RST | exact RWR | exact OBQ0 | exact SM0 | exact SM3
        | exact (kxA_of_kxE F RNG' m0 d0 kb K Ag hn rewound Q x8 x22 x23 x27 S0 S64 K0 K64 (kxE_fpk F RNG' RNG m0 d0 kb Q x8 x22 x23 x27 FPK KE)) ].
    - (* ---- refused: the exit with DSL_SKIP ---- *)
      destruct CASE as (-> & -> & ->).
      apply HS.implMDA_retD'.
      pose proof MO' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI' & _).
      eapply (AU_A08_walkB.au8_z1 FR fc _ RNG' m' (V_A F) 0); [lia| | intros X; exfalso; apply X; reflexivity].
      intros _.
      rewrite <- ES1.
      eapply (kxE_fpk F RNG' RNG m0 d0 kb Q x8 x22 x23 x27 FPK KE);
        [ exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_refl _ _) | exact FP'
        | exact (proj2 (MemInvAc_iff LIB hpL AI glob_shzA F RNG' d s' m' c') (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ MO'))))
        | exact PR0' | exact PS' | exact (CORE.pscratchA_of_scr8A F m' _ _ _ _ _ S0 S64 SC') | exact DI'
        | exists K; split; [lia| exact MF'] | exact FC | unfold DSL_SKIP; lia ].
  Qed.

  (* ===================================================================== *)
  (** ** THE HEAD (target_run+0x1f6c .. the header's grant): the hn word := 0, want_def (ED.3), the NULL exit, the gzip
         test, deflateReset (rc <> Z_OK: the exit) and dsl_hset with n & ~DEF_USED, the grant point; then arm_stmtA 8 *)
  (* ===================================================================== *)
  Variable zstepD : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  (** the op's model (         's Z8); the head's three sites at the instance *)
  Hypothesis Z8 : zstepD 8%N = ZArmsGen.op_def_header (amallocD RESV) afreeD psa_so set_so_psa.
  Hypothesis WSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.want_def_siteA_r2_stmt3 RESV LIB hpL AI glob_shzA.
  Hypothesis RESET : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateReset_siteO_r2.deflateReset_siteO_r2_stmt LIB hpL AI glob_shzA.
  Hypothesis HSSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.hset_siteA_r2.hset_siteA_r2_stmt LIB hpL AI glob_shzA.

  (** dsl.c's gzip test [(n & 0xf0) >= 80] is the model's [15 < WB_OF n] (     DUA/Tr2/Sp/A8_headA.land240A / wb_gzipA
      word for word; that text sits in the ASan tree) *)
  Lemma a8U_land240 : forall hn, Z.land hn 240 = (hn mod 256) / 16 * 16.
  Proof.
    intros hn. change 240 with (Z.ldiff (Z.ones 8) (Z.ones 4)).
    replace (Z.land hn (Z.ldiff (Z.ones 8) (Z.ones 4))) with (Z.ldiff (Z.land hn (Z.ones 8)) (Z.ones 4)).
    2:{ apply Z.bits_inj'. intros n Hn. rewrite ?Z.ldiff_spec, ?Z.land_spec, ?Z.ldiff_spec.
        destruct (Z.testbit hn n), (Z.testbit (Z.ones 8) n), (Z.testbit (Z.ones 4) n); reflexivity. }
    rewrite Z.land_ones by lia. rewrite Z.ldiff_ones_r by lia. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. reflexivity.
  Qed.
  Lemma a8U_wb_gzip : forall hn, (15 <? DslZlib.WB_OF hn) = negb (Z.land hn 240 <? 80).
  Proof.
    intros hn. unfold DslZlib.WB_OF, DslZlib.WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. rewrite a8U_land240.
    change (2^8) with 256. pose proof (Z.mod_pos_bound hn 256 ltac:(lia)) as R.
    set (r := hn mod 256) in *.
    assert (D : r / 16 * 16 <= r < r / 16 * 16 + 16)
      by (pose proof (Z.mod_pos_bound r 16 ltac:(lia)); pose proof (Z.div_mod r 16 ltac:(lia)); lia).
    destruct (Z.ltb_spec 15 (r - 64)) as [L|L]; destruct (Z.ltb_spec (r / 16 * 16) 80) as [M|M]; cbn; try reflexivity; exfalso; lia.
  Qed.

  Lemma AU8_ENTRY_arm : AU_A08_walkA.P8_ENTRY = A_ARM_ENTRY 8.
  Proof. vm_compute. reflexivity. Qed.

  (** the slot re-filed twice (the reset's old n, then dsl_hset's): the second entry *)
  Lemma a8U_sdh2 : forall (d : DS) slot e e',
    sd_h (sd_h d (set_nthN slot (d_h d) e)) (set_nthN slot (d_h (sd_h d (set_nthN slot (d_h d) e))) e')
    = sd_h d (set_nthN slot (d_h d) e').
  Proof. intros d slot e e'. cbn [d_h sd_h]. rewrite HS.set_nthN_twiceA. destruct d; reflexivity. Qed.

  (** the allocation phase's invariant at a later point of the arm (AU_A02_proof.ax8A_entry with the cursor fact in place
      of arm_room: want_def's ticks leave no arm_room, and ax8A_entry reads only d_pc <= d_fe of it;    ) *)
  Lemma a8U_ax8atA : forall F RNG (d : DS) s m c LA LBL errv,
    actx_siteA F -> d_pc d <= d_fe d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d ->
    MemInvAo LIB hpL AI glob_shzA F RNG d s m c LA LBL errv ->
    AX8 F RNG m d d LA LBL (pws c) (ac_sp F) [] 0 d s m c [] errv.
  Proof.
    intros F RNG d s m c LA LBL errv AOK PC DI MO.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & _).
    pose proof (@ATOP_lo rc) as AL.
    unfold A8X.ax8A. cbn [app].
    split; [exact MO|].
    split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.rw_cells_nilA; unfold ARM_STACK_A in *; lia|].
    split; [cbn; lia|].
    split; [unfold ARM_STACK_A in *; lia|].
    split; [apply ASpPres.presFA_refl|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.mfA_refl; exact PC|].
    split; [exact DI|]. split; [reflexivity|].
    split; [exact LR| eapply MV.arena_chain_blocks_ofA; exact CH].
  Qed.

  (** the arm's exit continuation at the entry: kxE with arm_stmtA's post (the accounting, arm_postA), by a8U_exitA *)
  Lemma kxE_exitA : forall (F : actxA) RNG (d : DS) (m : mem) (s0 : word),
    actx_okA F -> ac_s1 F = ac_sp F ->
    ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) -> ac_s1 F + 536 <= 2^47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_ok d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_liberr d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_skip d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d) ->
    kxE F RNG m d 64
      (fun (r : (Z * DS)%type) (s' : PStateA) (R' : footprint) (ms' : machine_state) =>
         implMDA R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.accountD (Z.of_N 8) (fst r) (snd r)) s'
           (fun r1 s1 R1 ms1 => fpk (ac_L F) RNG R1
                                /\ arm_postA LIB hpL AI glob_shzA F 8 d m (wz (ac_gp F)) (wz RATP_A) s0 r1 s1 R1 ms1) ms')
      s0 (wz (Z.of_N 8)) (wz (shadow_of (ac_fr F))) (wz (V_A F + 576)).
  Proof.
    intros F RNG d m s0 AOK ES1 STOP S47 NOK NLE NSK NP.
    unfold kxE. intros RNG' D' s' m' c' rcv FR' fc' y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y25 y28 y29 y30 y31
                       FK FP' MC PR PS SC DI (k & KB & MF) FC RCB.
    cbv beta. cbn [fst snd].
    assert (NP' : 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog D'))
      by (rewrite (mfa_prog _ _ _ MF); exact NP).
    pose proof (a8U_exitA F RNG RNG' d D' s' m m' c' rcv k y1 y5 y6 y7 s0 y10 y11 y12 y13 y14 y15 y16 y17 y19 y25 y28 y29 y30 y31
                  FR' fc' AOK ES1 STOP S47 FC RCB NOK NLE NSK FK FP' MC PS SC PR DI KB MF NP') as X.
    unfold arm_regsA in X. rewrite <- ES1 in X. exact X.
  Qed.

  (** kxE carried to a later point of the arm: the footprint grown, presFA winArmA and kh notes on the way *)
  Lemma kxE_shiftA : forall F RNG RNG1 m0 m1 d0 d1 kb kh Q x8 x18 x23 x27,
    fpk (ac_L F) RNG RNG1 -> presFA AI F (winArmA F) m0 m1 -> mfA kh d0 d1 -> 0 <= kh ->
    kxE F RNG m0 d0 kb Q x8 x18 x23 x27 -> kxE F RNG1 m1 d1 (kb - kh) Q x8 x18 x23 x27.
  Proof.
    intros F RNG RNG1 m0 m1 d0 d1 kb kh Q x8 x18 x23 x27 FK PR MF KH KE. unfold kxE in *.
    intros RNG' D' s' m' c' rcv FR' fc' y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y25 y28 y29 y30 y31
           FK' FP' MC PR' PS SC DI (k & KB & MF') FC RCB.
    eapply KE; [ eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FK| exact FK']
               | exact FP' | exact MC | eapply (ASpPres.presFA_trans AI); [exact PR| exact PR'] | exact PS | exact SC | exact DI
               | exists (kh + k); split; [lia| eapply L15.mfA_trans15; [lia| lia| exact MF| exact MF']] | exact FC | exact RCB ].
  Qed.

  (** THE GRANT POINT (+0x30d0 .. jal dsl_zalloc, ra +0x30e0): from the head's facts (presFA winHnA, the hn word and its
      shadow byte kept, kh <= 62 notes since the entry) to a8U_grantA, with ax8A opened here *)
  Lemma a8U_gpA : forall (F : actxA) (RNG0 RNG : footprint) (m0 : mem) (d0 : DS) (kh : Z)
      (d : DS) (s : PStateA) (m : mem) (c : vmc) (slot : N) (hn : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rewound pv : Z)
      (Q : (Z * DS)%type -> PStateA -> footprint -> machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    actx_okA F -> ac_s1 F = ac_sp F ->
    ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) -> ac_s1 F + 536 <= 2^47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    fpA F RNG0 -> fpk (ac_L F) RNG0 RNG -> MemInvAc LIB hpL AI glob_shzA F RNG d s m c ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d ->
    pslotsA F m0 -> pscratchA F m0 -> presFA AI F (H15.winHnA F) m0 m ->
    H15.bkeepA m0 m (shadow_of (ac_s1 F + AF.A_SCR4)) -> rw_cells psegs m (ac_s1 F + AF.A_SCR4) [C8 (wz hn)] ->
    mfA kh d0 d -> 0 <= kh <= 62 ->
    0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d0 + ARM_OUT_MAX < 2^62 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |} ->
    nthN slot (pws c) 0 = pv ->
    0 <= hn < 2^64 -> (Z.land hn1 DslZlib.DEF_USED = 0 \/ DslZlib.WB_OF hn1 <= 15) -> (rewound = 0 \/ rewound = 1) ->
    kxE F RNG0 m0 d0 64 Q x8 x22 x23 x27 ->
    implMDA RNG (a8A_bodyM RESV slot hn ds1 z1 hn1 rewound d) s Q
      (MS (mkR (wz AU_A08_walkA.P8_RET_Z1) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 (wz (ac_s1 F)) (wz (V_A F)) (wz 80)
               x12 x13 x14 x15 x16 x17 x22 (wz rewound) (wz 2) (wz (ac_fr F + 160)) x22 x23 (wz pv) x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_zalloc) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG0 RNG m0 d0 kh d s m c slot hn ds1 z1 hn1 rewound pv Q FR fc
           x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x22 x23 x25 x27 x28 x29 x30 x31
           AOK ES1 STOP S47 RSV FP0 FK MC DI PSL0 PSC0 PRw KS HW MF KH NP0 OB0 FC SLT NTH PWS HNR HN1 RWR KE.
    pose proof (actx_okA_site F AOK) as AS.
    pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SMF3 & _ & _ & _ & _ & _ & SMF0 & _).
    pose proof (H15.pslotsA_presF15 AI F m0 m AOK ES1 S47 PRw PSL0) as PSL.
    pose proof (H15.pscratchA_hnA AI F m0 m (wz hn) AOK ES1 S47 PRw HW KS PSC0) as PSC.
    pose proof (AFpZoneA.fpA_fpk_minvc AI LIB hpL glob_shzA F RNG0 RNG RNG d s m c AS MC FK FP0) as FP.
    destruct (proj1 (MemInvAc_iff LIB hpL AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & _ & (HA & LX) & _).
    pose proof LX as (_ & _ & _ & _ & _ & L4 & _).
    assert (PC : d_pc d <= d_fe d) by (pose proof (mfa_pc _ _ _ MF); pose proof (mfa_fe _ _ _ MF); lia).
    pose proof (a8U_ax8atA F RNG d s m c LA LBL errv AS PC DI MO) as AX.
    destruct (CORE.scr8A_entryA F m PSC) as (sa & rw & pk & hn0 & nn & SC0).
    pose proof SC0 as (_ & C168 & C232 & C360 & _ & _ & C528 & _).
    assert (SC : scr8A F m sa rw pk (wz hn) nn)
      by (apply CORE.scr8A_ofA; [exact PSC| exact C168| exact C232| exact C360| exact HW| exact C528]).
    pose proof (kxE_shiftA F RNG0 RNG m0 m d0 d 64 kh Q x8 x22 x23 x27 FK
                  (ASpPres.presFA_weaken AI F (H15.winHnA F) (winArmA F) m0 m PRw (H15.winHnA_arm F)) MF ltac:(lia) KE) as KE'.
    eapply (a8U_grantA F RNG m d d LA LBL (pws c) 0 d s m c errv slot hn ds1 z1 hn1 rewound pv (64 - kh) sa rw pk nn Q FR fc);
      [ exact AS | exact FP | exact RSV | exact ES1 | exact STOP | exact S47 | exact AX | exact PSL | exact SC | exact L4 | lia | lia
      | rewrite (mfa_prog _ _ _ MF); exact NP0 | exact FC | exact SLT | exact NTH | exact PWS | exact HNR | exact HN1 | exact RWR
      | | exact SMF0 | exact SMF3 | exact KE' ].
    intros dx MX. pose proof (mfa_out_bytes _ _ _ MX) as (_ & O1). pose proof (mfa_out_bytes _ _ _ MF) as (_ & O2).
    unfold ARM_OUT_MAX, ARM_NOTES_MAX in OB0. clear - O1 O2 OB0 KH. lia.
  Qed.

  (** THE RESET PATH (+0x1fac jal deflateReset, ra +0x1fb4): DEF_USED and gzip. rc <> Z_OK: the slot re-filed at the old n,
      the exit with DSL_SKIP; Z_OK: dsl_hset(V, K_DEF, p, p, n & ~DEF_USED) (+0x30b0 .. ra +0x30cc), s3 := 1, the grant *)
  Lemma a8U_rsA : forall (F : actxA) (RNG0 RNG : footprint) (m0 : mem) (d0 : DS) (kh : Z)
      (d : DS) (s : PStateA) (m : mem) (c : vmc) (slot : N) (hn : Z) (z : zstrm) (ds : deflate_state) (pv : Z)
      (Q : (Z * DS)%type -> PStateA -> footprint -> machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    actx_okA F -> ac_s1 F = ac_sp F ->
    ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) -> ac_s1 F + 536 <= 2^47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    fpA F RNG0 -> fpk (ac_L F) RNG0 RNG -> MemInvAc LIB hpL AI glob_shzA F RNG d s m c ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d ->
    pslotsA F m0 -> pscratchA F m0 -> presFA AI F (H15.winHnA F) m0 m ->
    H15.bkeepA m0 m (shadow_of (ac_s1 F + AF.A_SCR4)) -> rw_cells psegs m (ac_s1 F + AF.A_SCR4) [C8 (wz hn)] ->
    mfA kh d0 d -> 0 <= kh <= 62 ->
    0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d0 + ARM_OUT_MAX < 2^62 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    nthN slot (pws c) 0 = pv -> 0 < pv < 2^64 -> 0 <= hn < 2^64 ->
    Z.land hn 256 <> 0 -> 80 <= Z.land hn 240 ->
    kxE F RNG0 m0 d0 64 Q x8 x22 x23 x27 ->
    implMDA RNG (bindD (a8A_preM slot hn z ds)
                   (fun pre => match pre with
                               | None => ret DSL_SKIP
                               | Some (ds1, z1, hn1, rewound) => a8A_bodyM RESV slot hn ds1 z1 hn1 rewound
                               end) d) s Q
      (MS (mkR (wz AU_A08_walkA.P8_RET_RS) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 (wz (ac_s1 F)) (wz pv) x11
               x12 x13 x14 x15 x16 x17 x18 (wz 0) (wz 2) (wz (ac_fr F + 160)) x22 x23 (wz pv) x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateReset) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG0 RNG m0 d0 kh d s m c slot hn z ds pv Q FR fc
           x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x22 x23 x25 x27 x28 x29 x30 x31
           AOK ES1 STOP S47 RSV FP0 FK MC DI PSL0 PSC0 PRw KS HW MF KH NP0 OB0 FC SLT NTH PWS PVP HNR U1 W1 KE.
    pose proof (actx_okA_site F AOK) as AS.
    pose proof (AFpZoneA.fpA_fpk_minvc AI LIB hpL glob_shzA F RNG0 RNG RNG d s m c AS MC FK FP0) as FP.
    pose proof FP as (FSTK & _).
    pose proof AOK as (A32 & ALO & ALS & _). unfold ARM_STACK_A in ALS.
    pose proof (@ATOP_lo rc) as AL.
    assert (S0 : 0 <= ac_s1 F) by (clear - ALO AL ALS ES1; lia).
    destruct (proj1 (MemInvAc_iff LIB hpL AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & WF & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ0 & _).
    pose proof (vw_h_len _ WF) as HL.
    assert (PC : d_pc d <= d_fe d) by (pose proof (mfa_pc _ _ _ MF); pose proof (mfa_fe _ _ _ MF); lia).
    assert (CT : (negb (Z.land hn DslZlib.DEF_USED =? 0) && (15 <? DslZlib.WB_OF hn))%bool = true).
    { rewrite a8U_wb_gzip. unfold DslZlib.DEF_USED. rewrite (proj2 (Z.eqb_neq _ _) U1). rewrite (proj2 (Z.ltb_ge _ _) W1).
      reflexivity. }
    assert (NR : 0 <= Z.land hn (Z.lnot 256) < 2^64).
    { rewrite <- (AU_A08_walkA.land_not256A hn HNR). split; [apply Z.land_nonneg; lia|].
      assert (E : Z.land (Z.land hn 18446744073709551359) (Z.ones 64) = Z.land hn 18446744073709551359)
        by (rewrite <- Z.land_assoc; reflexivity).
      rewrite Z.land_ones in E by lia. rewrite <- E. apply Z.mod_pos_bound. lia. }
    apply HS.implMDA_bindD_cps. unfold a8A_preM. rewrite CT. cbv iota.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [dsr zr] eqn:ER.
    cbv beta iota zeta.
    apply A_zallocA.implMDA_prefix.
    assert (SZR : StackA.stk_shz0 psegs m (ac_sp F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateReset_siteO_r2.RESET_STACK_A).
    { unfold StackA.stk_shz0 in SZ0 |- *.
      eapply (ShadowKitA.shz0_sub _ _ (ac_sp F - 131072) 131072); [| | | | | exact SZ0];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateReset_siteO_r2.RESET_STACK_A; clear - ALO ALS AL ES1 S0 S47; lia. }
    (* ==== deflateReset(s) ==== *)
    rewrite <- PWS.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (RESET F RNG d s m c slot z ds hn);
        [ exact AS | exact FP | exact MC | exact DI | exact SLT | exact NTH | exact SZR
        | unfold AU_A08_walkA.P8_RET_RS; vm_compute; reflexivity | exact FC ]. }
    intros ms3 PO. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateReset_siteO_r2.dreset_postA_r2 in PO.
    rewrite ER in PO. cbv beta iota zeta in PO.
    destruct PO as (u0 & u1 & u2 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & u3 & u4 & u5 & u6 & fc3 & m3 & -> & FRM3 & RCR & MC3 & DI3 & PR3).
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even AU_A08_walkA.P8_RET_RS) by (unfold AU_A08_walkA.P8_RET_RS; lia).
    rewrite PWS.
    set (d3 := sd_h d (set_nthN slot (d_h d) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) dsr); h_n := hn |})) in *.
    destruct (proj1 (MemInvAc_iff LIB hpL AI glob_shzA F RNG d3 s m3 c) MC3) as (LA3 & LBL3 & errv3 & MO3).
    pose proof MO3 as (_ & _ & _ & _ & _ & _ & LR3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI3 & _).
    pose proof (H15.hn_cell_presF AI F m m3 _ AOK ES1 S47 PR3 HW) as HW3.
    assert (PRw3 : presFA AI F (H15.winHnA F) m0 m3).
    { eapply (ASpPres.presFA_trans AI); [exact PRw|].
      eapply (ASpPres.presFA_weaken AI F _ (H15.winHnA F) m m3 PR3). intros x X. left. exact X. }
    assert (KS3 : H15.bkeepA m0 m3 (shadow_of (ac_s1 F + AF.A_SCR4)))
      by (eapply H15.bkeepA_trans; [exact KS| exact (H15.hnsh_presF AI F m m3 AOK ES1 S47 PR3)]).
    assert (MF3 : mfA (kh + 0) d0 d3) by (eapply L15.mfA_trans15; [lia| lia| exact MF| apply L15.mfA_sd_h15; exact PC]).
    replace (wz (zr_rc zr)) with (wz (zr_rc zr mod 2^64))
      by (apply bv_eq; rewrite !Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2^64); rewrite Z.mod_mod by lia;
          reflexivity).
    eapply (AU_A08_walkA.au8_rs FR fc3 _ RNG m3 (ac_s1 F) (V_A F) (zr_rc zr mod 2^64) hn);
      [ exact S0 | clear - S47; lia | apply Z.mod_pos_bound; lia | exact HNR | exact MI3 | exact HW3
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| clear - ALO ALS AL ES1 STOP; lia| clear - STOP; lia]
      | | ].
    - (* ===== rc <> Z_OK: the slot at the old n, ret None, the exit with DSL_SKIP ===== *)
      intros RNZ.
      assert (RC1 : zr_rc zr <> 0) by (intros E; apply RNZ; rewrite E; reflexivity).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      replace (zr_rc zr =? Z_OK) with false by (symmetry; apply Z.eqb_neq; exact RC1).
      cbv iota. unfold ZArmsGen.hstore. apply HS.implMDA_modify_bind. apply HS.implMDA_retD'. cbv beta. cbn [fst snd].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta iota.
      apply HS.implMDA_retD'.
      change DSL_SKIP with 2. rewrite <- ES1.
      eapply (KE RNG d3 s m3 c 2 FR fc3);
        [ exact FK | exact FP | exact MC3
        | exact (ASpPres.presFA_weaken AI F (H15.winHnA F) (winArmA F) m0 m3 PRw3 (H15.winHnA_arm F))
        | exact (H15.pslotsA_presF15 AI F m0 m3 AOK ES1 S47 PRw3 PSL0)
        | exact (H15.pscratchA_hnA AI F m0 m3 (wz hn) AOK ES1 S47 PRw3 HW3 KS3 PSC0)
        | exact DI3 | exists (kh + 0); split; [lia| exact MF3] | exact FRM3 | lia ].
    - (* ===== Z_OK: dsl_hset with n & ~DEF_USED, s3 := 1, the grant ===== *)
      intros R0.
      assert (RCZ : zr_rc zr = 0) by (clear - R0 RCR; Z.div_mod_to_equations; lia).
      assert (NTH3 : nthN slot (d_h d3) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) dsr); h_n := hn |}).
      { unfold d3. rewrite HS.d_h_sd_hA. apply HS.nthN_set_nthN_sameA. lia. }
      assert (ST : ds_status dsr = INIT_STATE \/ ds_status dsr = GZIP_STATE).
      { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.A_deffU.reset_m_init ds (mkZCall [] 0 z)) as Y0.
        rewrite ER in Y0. exact (Y0 RCZ). }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepDefA.minvc_hn_clearA
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LibRepFullA.rep_lawsA_full
                    hpL AI glob_shzA F RNG d3 s m3 c slot (zr_strm zr) dsr hn MC3 SLT NTH3 HNR ST) as MCR.
      set (e' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepDefA.def_e_clearA (zr_strm zr) dsr hn) in *.
      assert (HPS : hpL (h_p e') pv)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_hp_someA _ _
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.LIB_LAWS_A_ok _ _ _ _
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LibRepFullA.rep_lawsA_full) _ pv PVP).
      assert (FIRST : forall j, (j < slot)%N -> h_kind (nthN j (d_h d3) h_empty) = h_kind e' -> nthN j (pws c) 0 <> pv).
      { intros j Hj Hk. rewrite <- PWS.
        apply (AU15P.lr_swa_A _ _ _ _ m3 d3 (pws c) LA3 LBL3 j slot LR3); [lia| exact SLT| lia| |].
        - rewrite Hk. unfold e', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepDefA.def_e_clearA, K_DEF. cbn. lia.
        - rewrite NTH3. cbn. unfold K_DEF. lia. }
      replace (wz 3) with (wz (h_kind e')) by reflexivity.
      replace (wz (Z.land hn (Z.lnot 256))) with (wz (h_n e')) by reflexivity.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
      { eapply (HSSITE F RNG d3 s m3 c slot e' pv).
        - exact AS.
        - exact FP.
        - exact MCR.
        - exact SLT.
        - exact PWS.
        - rewrite NTH3. reflexivity.
        - exact FIRST.
        - exact HPS.
        - lia.
        - exact NR.
        - unfold e', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepDefA.def_e_clearA, K_DEF. cbn. lia.
        - unfold AU_A08_walkA.P8_RET_HS. vm_compute. reflexivity.
        - exact FRM3. }
      intros ms7 PO7. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.hset_siteA_r2.hset_postA_r2 in PO7. cbv zeta in PO7.
      destruct PO7 as (g1 & g5 & g6 & g7 & g10 & g11 & g15 & g16 & g17 & g28 & g29 & m7 & -> & MC7 & PWS7 & PR37).
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even AU_A08_walkA.P8_RET_HS) by (unfold AU_A08_walkA.P8_RET_HS; lia).
      eapply (AU_A08_walkB.au8_hs FR fc3 _ RNG m7 (V_A F)).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      (* the model: Z_OK ; hstore with n & ~DEF_USED ; Some (dsr, z', n', 1) *)
      replace (zr_rc zr =? Z_OK) with true by (rewrite RCZ; reflexivity). cbv iota.
      unfold ZArmsGen.hstore. apply HS.implMDA_modify_bind. apply HS.implMDA_retD'. cbv beta. cbn [fst snd]. cbv beta iota.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      assert (ED7 : sd_h d3 (set_nthN slot (d_h d3) e') = sd_h d (set_nthN slot (d_h d) e')) by (unfold d3; apply a8U_sdh2).
      rewrite ED7 in MC7.
      assert (PRw7 : presFA AI F (H15.winHnA F) m0 m7).
      { eapply (ASpPres.presFA_trans AI); [exact PRw3|].
        eapply (ASpPres.presFA_weaken AI F _ (H15.winHnA F) m3 m7 PR37). intros x X. left. exact X. }
      assert (KS7 : H15.bkeepA m0 m7 (shadow_of (ac_s1 F + AF.A_SCR4)))
        by (eapply H15.bkeepA_trans; [exact KS3| exact (H15.hnsh_presF AI F m3 m7 AOK ES1 S47 PR37)]).
      pose proof (H15.hn_cell_presF AI F m3 m7 _ AOK ES1 S47 PR37 HW3) as HW7.
      eapply (a8U_gpA F RNG0 RNG m0 d0 (kh + 0) _ s m7 _ slot hn dsr (zr_strm zr) (Z.land hn (Z.lnot DslZlib.DEF_USED)) 1 pv
                Q FR fc3);
        [ exact AOK | exact ES1 | exact STOP | exact S47 | exact RSV | exact FP0 | exact FK | exact MC7
        | apply ArmKitM2A.hstore_dinv; [exact DI| reflexivity| unfold K_DEF; lia| exact NR]
        | exact PSL0 | exact PSC0 | exact PRw7 | exact KS7 | exact HW7
        | eapply L15.mfA_trans15; [lia| lia| exact MF| apply L15.mfA_sd_h15; exact PC]
        | lia | exact NP0 | exact OB0 | exact FRM3 | exact SLT
        | rewrite HS.d_h_sd_hA; apply HS.nthN_set_nthN_sameA; lia
        | rewrite PWS7; exact PWS | exact HNR
        | left; unfold DslZlib.DEF_USED; rewrite <- Z.land_assoc; change (Z.land (Z.lnot 256) 256) with 0; apply Z.land_0_r
        | right; reflexivity | exact KE ].
  Qed.

  (** THE HEAD: from the arm's entry (+0x1f6c) to the exit (NULL stream) or the grant (no reset, or after the reset) *)
  Lemma a8U_headA : forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (Q : (Z * DS)%type -> PStateA -> footprint -> machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word),
    actx_okA F -> ac_s1 F = ac_sp F ->
    ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) ->
    fpA F RNG -> MemInvAc LIB hpL AI glob_shzA F RNG d s m c -> pslotsA F m -> pscratchA F m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d -> arm_roomA d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    kxE F RNG m d 64 Q s0 (wz (Z.of_N 8)) (wz (shadow_of (ac_fr F))) (wz (V_A F + 576)) ->
    implMDA RNG (@ZArmsGen.op_def_header PStateA aptrA (amallocD RESV) afreeD psa_so set_so_psa d) s Q
      (MS (arm_regsA F ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz (V_A F + 192)) (wz (Z.of_N 8)) s9
             t3 t4 t5 t6)
          FR (wz (A_ARM_ENTRY 8)) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG d s m c Q FR fc ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6
           AOK ES1 STOP FP MC PSL PSC DI [RM PLP] RSV FRM KE.
    pose proof (actx_okA_site F AOK) as AS.
    destruct (proj1 (MemInvAc_iff LIB hpL AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV0 & VIM & VAB
                       & SMF0 & SMF2 & ATR).
    pose proof (@ATOP_lo rc) as AL.
    assert (TOP47 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) <= 2^47)
      by (pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & X & _);
          exact X).
    assert (S47 : ac_s1 F + 536 <= 2^47) by (clear - STOP TOP47; lia).
    unfold ARM_STACK_A in ALS.
    assert (S0 : 0 <= ac_s1 F) by (clear - ALO AL ALS ES1; lia).
    pose proof FP as (FSTK & _).
    pose proof RM as (_ & _ & ROB).
    rewrite (op_def_headerA_split RESV).
    apply HS.implMDA_bindD_cps.
    (* ==== +0x1f6c sd zero,504(s1) ; add a1,s1,504 ; mv a0,s10 ; jal want_def ==== *)
    apply A_zallocA.implMDA_prefix.
    unfold arm_regsA. rewrite <- AU8_ENTRY_arm.
    pose proof PSC as (_ & _ & _ & (j4 & P4) & _ & _ & _ & _ & _ & _ & _ & _ & Z4 & W4).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_split_CB psegs m (ac_s1 F + AF.A_SCR4) [] 32 j4 [] [8%nat; 24%nat] P4 eq_refl)
      as SP4.
    cbn [app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.mk_CB_cells] in SP4.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_tr_T0.rw_cells_app_inv m (ac_s1 F + AF.A_SCR4)
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (firstn 8 j4)]
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 24 (firstn 24 (skipn 8 j4))] SP4) as (HC0 & _).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_cstrWA.rw_cells_CB8_C8A in HC0.
    eapply (AU_A08_walkA.au8_head FR fc _ RNG m (ac_s1 F) (V_A F) _);
      [ exact S0 | clear - S47; lia | exact MI | exact HC0
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| clear - ALO ALS AL ES1 STOP; lia| clear - STOP; lia] | ].
    intros m1 MU1 WM1 MI1 HC1.
    replace (ac_s1 F + 512) with (ac_s1 F + 504 + 8) in MU1 by lia.
    set (hn := ac_s1 F + 504) in *.
    assert (MC1 : MemInvAc LIB hpL AI glob_shzA F RNG d s m1 c)
      by (apply (HN.minvc_hnA LIB hpL AI glob_shzA A8T.lr_frame_full GS_FRAME F RNG d s m m1 c hn AS MC MU1 WM1 MI1); unfold hn; lia).
    (* hn's zero shadow at m1: pscratchA's SCR4 shadow at m, the store misses the shadow band *)
    assert (HSZ1 : shz0 psegs m1 hn 8).
    { assert (HSZ : shz0 psegs m hn 8).
      { eapply (ShadowKitA.shz0_sub psegs m (ac_s1 F + AF.A_SCR4) 32 hn 8);
          [unfold AF.A_SCR4; lia| unfold hn, AF.A_SCR4; lia| lia| unfold hn, AF.A_SCR4; lia| unfold AF.A_SCR4; lia| exact Z4]. }
      unfold shz0, u8ro in HSZ |- *. eapply Frame.bytes_at_transport; [exact HSZ| exact MU1|].
      rewrite repeat_length. cbn [disjoint_from]. split; [| exact I].
      rewrite MV.nshz_val by (unfold hn; lia). rewrite MV.shadow_of_div. unfold SHB, hn.
      clear - ALO ALS AL ES1 S47. Z.div_mod_to_equations. lia. }
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    destruct (proj1 (MemInvAc_iff LIB hpL AI glob_shzA F RNG d s m1 c) MC1) as (LA1 & LBL1 & errv1 & MO1).
    pose proof MO1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ01 & SW1 & _).
    (* ==== want_def(V, hn) (ED.3) ==== *)
    change (a8A_wantM RESV) with (WD.want_defA RESV).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (WSITE F RNG d s m1 c LA1 LBL1 errv1 hn).
      - exact AS.
      - exact FP.
      - exact MO1.
      - exact DI.
      - exact SMF0.
      - exact SMF3.
      - apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AKitDefs.D2W_FREE_RAS;
          repeat (apply Forall_cons; [apply atraces_inA; [exact ATR| unfold ATRACES_A; cbn [In]; tauto]|]); apply Forall_nil.
      - exact PLP.
      - exact RM.
      - exact RSV.
      - exact ES1.
      - unfold StackA.stk_shz0 in SZ01 |- *.
        eapply (ShadowKitA.shz0_sub _ _ (ac_sp F - 131072) 131072); [| | | | | exact SZ01];
          unfold WD.WD_STACK_A, KILL_STACK_A; clear - ALO ALS AL ES1 S0 S47; lia.
      - unfold ShadowWrA.stk_shw in SW1 |- *.
        eapply (ShadowKitA.shw_sub _ _ (ac_sp F - 131072) 131072); [| | | | | exact SW1];
          unfold WD.WD_STACK_A, KILL_STACK_A; clear - ALO ALS AL ES1 S0 S47; lia.
      - right. split; [reflexivity|]. split; [exists (wz 0); exact HC1|]. split; [exact HSZ1|]. unfold hn. split; lia.
      - unfold AU_A08_walkA.P8_RET_WD. vm_compute. reflexivity.
      - exact FRM. }
    cbv beta. intros [w d1] st1 RNG1 ms1 [FPK1 PO1].
    unfold WD.wdA_postA3 in PO1. cbv beta iota in PO1.
    destruct PO1 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR1 & fc1 & m2 & c1 & pv
                     & -> & FRM1 & MC2 & PR12 & DI1 & MF1 & BW1 & HNC2 & HNSH2 & WRES).
    cbn [fst snd]. cbv beta.
    (* ---- the frame facts so far: presFA over winHnA from m, hn's shadow byte kept ---- *)
    pose proof (HN.presFA_hnA AI F RNG s LA LBL m m m1 hn AS HP MU1 WM1 ltac:(unfold hn; lia) ltac:(unfold hn; lia)) as PR01.
    assert (PRw02 : presFA AI F (H15.winHnA F) m m2).
    { eapply (ASpPres.presFA_trans AI).
      - eapply (ASpPres.presFA_weaken AI F _ (H15.winHnA F) m m1 PR01). intros x X. apply (H15.hnwin_hnA F hn x); [reflexivity| exact X].
      - eapply (ASpPres.presFA_weaken AI F _ (H15.winHnA F) m1 m2 PR12). intros x X. apply (H15.hnwin_hnA F hn x); [reflexivity| exact X]. }
    assert (KS02 : H15.bkeepA m m2 (shadow_of hn)).
    { eapply H15.bkeepA_trans; [eapply (H15.bkeepA_storeA m m1 hn MU1 WM1); unfold hn; lia|].
      exact (HNSH2 ltac:(unfold hn; lia)). }
    pose proof (AFpZoneA.fpA_fpk_minvc AI LIB hpL glob_shzA F RNG RNG1 RNG1 d1 st1 m2 c1 AS MC2 FPK1 FP) as FP1.
    pose proof FP1 as (FSTK1 & _).
    destruct (proj1 (MemInvAc_iff LIB hpL AI glob_shzA F RNG1 d1 st1 m2 c1) MC2) as (LA2 & LBL2 & errv2 & MO2).
    pose proof MO2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI2 & _).
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even AU_A08_walkA.P8_RET_WD) by (unfold AU_A08_walkA.P8_RET_WD; lia).
    destruct w as [[[[slot hnv] z] ds]|].
    2: { (* ===== want_def gave NULL: ret DSL_SKIP ; +0x1f80 beqz a0 -> the exit with s4 = 2 ===== *)
      subst pv.
      destruct (HNC2 ltac:(unfold hn; lia)) as (w' & HW2 & _).
      pose proof (bv_unsigned_in_range 64 w') as WR'. change (bv_modulus 64) with (2^64) in WR'.
      cbv iota. apply HS.implMDA_retD'.
      eapply (AU_A08_walkA.au8_wd FR1 fc1 _ RNG1 m2 (ac_s1 F) 0 (bv_unsigned w'));
        [ exact S0 | clear - S47; lia | lia | exact WR' | exact MI2 | rewrite Z_to_bv_bv_unsigned; exact HW2
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK1| clear - ALO ALS AL ES1 STOP; lia| clear - STOP; lia]
        | | intros ? ? X; exfalso; apply X; reflexivity | intros ? X; exfalso; apply X; reflexivity ].
      intros _.
      change DSL_SKIP with 2. rewrite <- ES1.
      eapply (KE RNG1 d1 st1 m2 c1 2 FR1 fc1);
        [ exact FPK1 | exact FP1 | exact MC2
        | exact (ASpPres.presFA_weaken AI F (H15.winHnA F) (winArmA F) m m2 PRw02 (H15.winHnA_arm F))
        | exact (H15.pslotsA_presF15 AI F m m2 AOK ES1 S47 PRw02 PSL)
        | exact (H15.pscratchA_hnA AI F m m2 w' AOK ES1 S47 PRw02 HW2 KS02 PSC)
        | exact DI1 | exists 6; split; [lia| exact MF1] | exact FRM1 | lia ]. }
    (* ===== a stream in slot [slot] (z, ds) with n = hnv; the hn cell holds hnv ===== *)
    destruct WRES as (PVP & SLT & HNR & NTH1 & PWS1).
    destruct (HNC2 ltac:(unfold hn; lia)) as (w' & HW2 & ->).
    cbv iota.
    apply A_zallocA.implMDA_prefix.
    eapply (AU_A08_walkA.au8_wd FR1 fc1 _ RNG1 m2 (ac_s1 F) pv hnv);
      [ exact S0 | clear - S47; lia | lia | exact HNR | exact MI2 | exact HW2
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK1| clear - ALO ALS AL ES1 STOP; lia| clear - STOP; lia]
      | intros X; exfalso; lia | | ].
    - (* ===== no reset (DEF_USED clear, or not gzip): the grant with rewound = 0 ===== *)
      intros z10 z11 _ LOW.
      eapply (AU_A08_walkB.au8_grant FR1 fc1 _ RNG1 m2 (V_A F)).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      assert (CF : (negb (Z.land hnv DslZlib.DEF_USED =? 0) && (15 <? DslZlib.WB_OF hnv))%bool = false).
      { rewrite a8U_wb_gzip. unfold DslZlib.DEF_USED.
        destruct LOW as [L|L]; [rewrite L; reflexivity| rewrite (proj2 (Z.ltb_lt _ _) L); apply andb_false_r]. }
      apply HS.implMDA_bindD_cps. unfold a8A_preM. rewrite CF. apply HS.implMDA_retD'. cbv beta. cbn [fst snd]. cbv iota.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      eapply (a8U_gpA F RNG RNG1 m d 6 d1 st1 m2 c1 slot hnv ds z hnv 0 pv Q FR1 fc1);
        [ exact AOK | exact ES1 | exact STOP | exact S47 | exact RSV | exact FP | exact FPK1 | exact MC2 | exact DI1 | exact PSL | exact PSC
        | exact PRw02 | exact KS02 | exact HW2 | exact MF1 | lia | exact PLP | exact ROB | exact FRM1 | exact SLT | exact NTH1 | exact PWS1
        | exact HNR | | left; reflexivity | exact KE ].
      destruct LOW as [L|L]; [left; exact L|].
      right. pose proof (a8U_wb_gzip hnv) as G. rewrite (proj2 (Z.ltb_lt _ _) L) in G. cbn [negb] in G.
      apply Z.ltb_ge in G. exact G.
    - (* ===== DEF_USED and gzip: deflateReset ===== *)
      intros z11 _ U1 W1.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      eapply (a8U_rsA F RNG RNG1 m d 6 d1 st1 m2 c1 slot hnv z ds pv Q FR1 fc1);
        [ exact AOK | exact ES1 | exact STOP | exact S47 | exact RSV | exact FP | exact FPK1 | exact MC2 | exact DI1 | exact PSL | exact PSC
        | exact PRw02 | exact KS02 | exact HW2 | exact MF1 | lia | exact PLP | exact ROB | exact FRM1 | exact SLT | exact NTH1 | exact PWS1
        | exact PVP | exact HNR | exact U1 | exact W1 | exact KE ].
  Qed.

  (** ARM 8 (def_header) inlined in target_run, at the AU instance: arm_stmtA 8 *)
  Theorem a8U_arm8 : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hpL AI glob_shzA 8%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 FR fc m
           AOK S1SP SLT FP [c MC] PSL PSC DI ROOM RV NOK NLE NSK NB0 -> -> -> -> FRM.
    destruct (proj1 (MemInvAc_iff LIB hpL AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    assert (TOP47 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) <= 2^47)
      by (pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & X & _);
          exact X).
    assert (S47 : ac_s1 F + 536 <= 2^47) by (clear - SLT TOP47; lia).
    pose proof ROOM as (_ & PLP).
    apply HS.implMDA_bindD_cps.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 8%N d)
      with (zstepD 8%N d).
    rewrite Z8.
    eapply (a8U_headA F RNG d s m c _ FR fc ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6);
      [ exact AOK | exact S1SP | exact SLT | exact FP | exact MC | exact PSL | exact PSC | exact DI | exact ROOM | exact RV | exact FRM | ].
    exact (kxE_exitA F RNG d m s0 AOK S1SP SLT S47 NOK NLE NSK PLP).
  Qed.

End AU8Top.
