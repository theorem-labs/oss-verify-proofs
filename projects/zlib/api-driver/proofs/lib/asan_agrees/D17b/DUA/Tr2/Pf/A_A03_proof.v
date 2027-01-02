(*                      (api r2         , ASan pin         , lps         ): ROW A_A03 = ARM 3 [def_new] of the r2 ASan
   target_run, THE TOP. Statement: D17b/DUA/Tr2/Seg/A_A03.v EDITION 2 (       RA-1; never edited):
     A_A03_stmt := ArmBudAS.arm_stmtAxTSB .. LIB LibRepA.hpA AI glob_shzA exit_kitA 3, at the composition's instance
     LIB := LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA.
   Proof: the core Pf/A3_defnewA.defnew_A (ArmStmtAS.arm_stmtAxTS at k = 3; its grant branch is the Section lemma
   defnew_grantA), lifted to arm_stmtAxTSB by ArmBudAS.arm_stmtAxTSB_of0 with the budget keeps BK3 / BKK3 (   ).
   The core's law hypotheses are discharged here (       RA-2): GS_ACI and the eleven ACI_* ranges from ONE Section
   hypothesis LAWS : AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA (its fields al_gs_frame, al_aci_x); SDF / SIF / TRF / TFP /
   TAR from RL : LibRepA.rep_lawsA at the four representations; PI by A_hputLP.PEND_INTRO_A_ok from RL.
   Section hypotheses LEFT, each the core's statement word for word: Z3 (op 3 = ZArmsGen.op_def_new; r2 did not change
   op 3, as P_A03's Z3), HCI (the hook's image ranges), MSETF (the inlined dsl_zalloc's __asan_memset), the sites HPUT
   (dsl_hput), NSITE_P / NSITE_Qd (dsl_note at the pending library and at A3_tlA.librepQdA), NMSG_H (note_msg), DW2
   (deflateInit2_), VERS (zlib's version string), MSTR (ERR_MSG(Z_MEM_ERROR)'s string), BK3 / BKK3 (   ).
   The walk under it: Pf/A_A03_rows + Pf/A_A03_reads (published          /         ), Pf/A3_zaA, Pf/A3_tlA, Pf/A3_defnewA
   (           relabel/e11 bases fitted to r2). Every proof here ends in Qed. Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit FrameOccA CalleeF6a Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DriverD DslPrimD DslRunD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts DslMonad ZHooksD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmBudA ArmBudA2 ArmStmtAS ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA A_d2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_hookStmt A_i2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites Require AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP A_hputLP A_hputLS A_nsiteS A_notemsgS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A3_tlA A3_defnewA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmBudAS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_A03.   (* the fixed statement, edition 2 *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation SD := ZdRepA.srep_defA.
#[local] Abbreviation SI := ZiRepA.srep_infA.
#[local] Abbreviation TR := ZtRepA.trepA.
#[local] Abbreviation TF := ZtRepA.tfpA.
#[local] Abbreviation LIB := (LibRepA.librepA SD SI TR TF).
#[local] Abbreviation hp := LibRepA.hpA.

(* the core's ASan-layer law hypotheses, from LAWS (as Pf/A_A01_proof) *)
Local Ltac laws1 LAWS :=
  first [ exact (AsanLawsA_r2.al_gs_frame _ _ LAWS) | exact (AsanLawsA_r2.al_aci_file _ _ LAWS)
        | exact (AsanLawsA_r2.al_aci_buf _ _ LAWS) | exact (AsanLawsA_r2.al_aci_rseg _ _ LAWS)
        | exact (AsanLawsA_r2.al_aci_bufh _ _ LAWS) | exact (AsanLawsA_r2.al_aci_dslc _ _ LAWS)
        | exact (AsanLawsA_r2.al_aci_errno _ _ LAWS) | exact (AsanLawsA_r2.al_aci_gotstd _ _ LAWS)
        | exact (AsanLawsA_r2.al_aci_stdc _ _ LAWS) | exact (AsanLawsA_r2.al_aci_auxv _ _ LAWS)
        | exact (AsanLawsA_r2.al_aci_ssp _ _ LAWS) ].

Section A03P.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation ZKD := (zkillD_def (amallocD RESV) afreeD).
  #[local] Abbreviation ZKI := (zkillD_inf (amallocD RESV) afreeD).

  (** the two law bundles (RA-2) *)
  Hypothesis RL : LibRepA.rep_lawsA SD SI TR TF.
  Hypothesis LAWS : AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  (** the core's other Section hypotheses (Pf/A3_defnewA's, word for word) *)
  Hypothesis Z3 : zstepD 3%N = ZArmsGen.op_def_new (amallocD RESV) afreeD psa_so set_so_psa.
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA CI.
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Hypothesis HPUT : A_hputLS.hput_siteLA_stmt SD SI TR TF hp AI glob_shzA ZKD ZKI.
  Hypothesis NSITE_P : forall o pv n nb,
    A_nsiteS.note_siteA_stmt (A_hputLS.librepPendA SD SI TR TF o pv n nb) hp AI glob_shzA.
  Hypothesis NMSG_H : forall HA,
    A_notemsgS.note_msg_siteAo_stmt (LibRepA.librepAH SD SI TR TF HA) hp AI glob_shzA.
  Hypothesis NSITE_Qd : forall HA q ma, A_nsiteS.note_siteA_stmt (A3_tlA.librepQdA HA q ma) hp AI glob_shzA.
  Hypothesis DW2 : A_d2wStmt.deflateInit2_stmtA AI RESV.
  Hypothesis VERS : forall m, mem_inv psegs m -> glob_shzA m ->
    bytes_at psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk]
                  /\ addr_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A vk /\ 0 <= vk < 256.
  Hypothesis MSTR : forall m, mem_inv psegs m -> glob_shzA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.shz psegs m AddrA.d_zutil____str__6 20
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m AddrA.d_zutil____str__6 20.
  (** the arm's budget keeps (   ) *)
  Hypothesis BK3 : ArmBudA2.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 3%N.
  Hypothesis BKK3 : ArmBudA2.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 3%N.

  Theorem A_A03_proof : A_A03_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Proof.
    unfold A_A03_stmt.
    (* RA-2: the representation laws from RL, PEND_INTRO_A at the instance *)
    pose proof RL as (SDF & SIF & SDM & SIM & TRF & TFP & TAR & TCE & TBE & TTT).
    pose proof (A_hputLP.PEND_INTRO_A_ok SD SI TR TF RL) as PI.
    (* the lift (ArmBudAS.arm_stmtAxTSB_of0), then the core with its law hypotheses *)
    apply (ArmBudAS.arm_stmtAxTSB_of0 RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA exit_kitA 3%N);
      [| exact BK3 | exact BKK3].
    eapply A3_defnewA.defnew_A.
    all: first [ laws1 LAWS | exact Z3 | exact HCI | exact MSETF | exact HPUT | exact NSITE_P | exact NMSG_H | exact NSITE_Qd
               | exact TFP | exact TAR | exact PI | exact SDF | exact SIF | exact TRF | exact DW2 | exact VERS | exact MSTR ].
  Qed.
End A03P.
