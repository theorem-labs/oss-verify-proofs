(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Prog.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_lib PA_model PA_minv A26_sim A26_model H_u16 H_bounded.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP ExitKitUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap GzRunFacts ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitP ZliftSRefileP SysCellsP GzStateP GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Mem MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RDriver_kit GzqStmtSU GzReadFrameHU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzqLeafPfU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadArmS GzRdRun39.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS StrError GzReadM GzReadFuel GzReadRun GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS SysState GzCloseRunS GzReadRunW2 SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS GzReadRunW2Pf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC GzReadSUW GzReadNrSUK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallSU GzArmCallSUf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP GzInHeapS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqLeaf GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require U_u16_SU U_u16_SU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRocDSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require kill_stmtSU hput_siteSU keep_capSU SchedRepSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require keep_siteOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Arm39Facts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzEAKeepLoad GzReadSzPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdStepPf GzBytesS GzBytesLC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A40_bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A39_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A39_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A39.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require hget0_siteSU note_siteGSU dsl_flag_spec_r2 report_siteGPSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzArmRdF2 GzRdErrno GzReadRunLen GzRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdDinvS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require WriteKitP GzReadP GzReadPW2 GzReadRunLenC ZliftSExitErrnoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallBufSU GzRefileMachBufSU HStoreKitSU GzPutArmSitesU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From stdpp Require base.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkConcS.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudConcS.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.Keep13S.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.Keep27S.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.KeepGzS.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRocDSU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LawTsysSU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepTsysU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vfprintf.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A00_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A39_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.ZtErrnoRngU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.compressBound_seg_r2_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.strlen_spec_r2_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.zlibCompileFlags_seg_r2_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.zlibVersion_seg_r2_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A_noteGOU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A_reportGOU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.LR_FD_RANGE_PU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtArenaUpU.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A39_proof.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ArmStmtSU.
Open Scope Z_scope.

Local Ltac p3law := lazymatch goal with
  | |- LR_FRAME_lawSU _ => exact asm_frame
  | |- LR_FRAME_S_lawSU _ => exact asm_frame_s
  | |- LR_VM_lawSU _ => exact asm_vm
  | |- LR_STATICS_lawSU _ => exact asm_statics
  | |- LR_EMPTY_lawSU _ => exact asm_empty
  | |- LR_BEGIN_lawSU _ => exact asm_begin
  | |- LR_BLKS_lawSU _ => exact asm_blks
  | |- LR_KINDS_lawSU _ _ _ _ _ _ => exact asm_kinds
  | |- LR_CLEAR_lawSU _ => exact asm_clear
  | |- LR_FA_READY_lawSU _ => exact asm_fa_ready
  | |- LR_BYTES_lawSU _ => exact asm_bytes
  | |- LR_HP_NONE_lawSU _ => exact asm_hp_none
  | |- LR_SER_NOWIN13_lawSU _ => exact asm_nowin13
  | |- LR_HP_NZ_lawSU _ => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_hp_nz_ok
  | |- LR_HP_SOME_lawSU _ => exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_hp_some_ok
  | |- LR_ZSTRM_lawSU _ => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_zstrm_ok; first [repkit | eassumption]
  | |- LR_ZTINV_lawSU _ => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_ztinv_ok; first [repkit | eassumption]
  | |- LR_REFILE_GZ_lawSU _ _ _ _ _ => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_refile_gz_ok; first [repkit | eassumption]
  | |- LR_REFILE_DEF_lawSU _ _ => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_refile_def_ok; first [repkit | eassumption]
  | |- LR_REFILE_INF_lawSU _ _ => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_refile_inf_ok; first [repkit | eassumption]
  | |- LR_SLOT_DEF_lawSU _ _ => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_slot_def_ok; first [repkit | eassumption]
  | |- LR_SLOT_INF_lawSU _ _ _ _ _ => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_slot_inf_ok; first [repkit | eassumption]
  | |- LR_SLOT_DEFHDR_lawSU _ _ _ _ => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_slot_defhdr_ok; first [repkit | eassumption]
  | |- LR_SLOT_INFHDR_lawSU _ _ _ _ => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_slot_infhdr_ok; first [repkit | eassumption]
  | |- LR_DROP_GZ_lawSU _ => eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_drop_gz_ok; first [repkit | eassumption]
  | |- LR_ARENA_lawSU _ => hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_arena_ok; first [repkit | eassumption]
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LawTsysSU.LR_TSYS_lawSU _ => first [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepTsysU.lr_tsys_okU | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepTsysU.lr_tsys_okU; first [repkit | eassumption])]
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites.LibRepDef_r2.LR_WORDS_APART_stmt _ => exact asm_words_apart
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudLift.bud_keep _ _ _ _ _ _ _ _ _ _ => first
      [ (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudConcS.bud_keep_ndS; reflexivity) | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudConcS.bud_keep_dfS; reflexivity)
      | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.KeepGzS.bud_keep_gzS; reflexivity) | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.Keep13S.bud_keep_13_trueS | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.Keep27S.bud_keep_27S
      | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudConcS.bud_keep_13S | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudConcS.bud_keep_pushS | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudConcS.bud_keep_paramsS ]
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkLift.blk_keep _ _ _ _ _ _ _ _ _ _ => first
      [ (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkConcS.blk_keep_ndS; reflexivity) | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkConcS.blk_keep_dfS; reflexivity)
      | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.KeepGzS.blk_keep_gzS; reflexivity) | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.Keep13S.blk_keep_13_trueS | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.Keep27S.blk_keep_27S
      | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkConcS.blk_keep_13S | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkConcS.blk_keep_pushS | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkConcS.blk_keep_paramsS
      | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkConcS.blk_keep_setdictS ]
  | |- runConstT => assumption
  end.
Local Ltac p3num := first [ (split; [lia | vm_compute; congruence]) | (vm_compute; congruence) | lia ].
Local Ltac p3arith := lazymatch goal with
  | |- Z.le _ _ => p3num
  | |- Z.lt _ _ => p3num
  | |- Z.ge _ _ => p3num
  | |- Z.gt _ _ => p3num
  | |- and (Z.le _ _) (Z.le _ _) => p3num
  | |- and (Z.le _ _) (Z.lt _ _) => p3num
  | |- and (Z.lt _ _) (Z.le _ _) => p3num
  | |- @eq Z _ _ => first [reflexivity | (vm_compute; reflexivity) | lia]
  | |- N.le _ _ => lia
  | |- N.lt _ _ => lia
  | |- le _ _ => lia
  | |- lt _ _ => lia
  end.
Local Ltac p3leafS := first [ p3law | assumption | p3arith ].

Lemma W_39_GZRD_LE {rc : runConstT} : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRocDSU.GZREADX_DEPTH_U <= ARM_STACK_SU.
Proof. first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A39_proof.gzreadx_depth_witness39 | (vm_compute; split; intro X; discriminate X) | (vm_compute; intro X; discriminate X) | p3arith ]. Qed.
Lemma W_39_GZS_LE {rc : runConstT} : 0 <= 20480 <= GzCloseS.GZCLOSE_STACK_S.
Proof. first [ (vm_compute; split; intro X; discriminate X) | (vm_compute; intro X; discriminate X) | p3arith ]. Qed.

Definition P_39_HGET0 {rc : runConstT} : Prop :=
  hget0_siteSU.hget0_siteSU_stmt.
Definition P_39_FLAG {rc : runConstT} : Prop :=
  dsl_flag_spec_r2.dsl_flag_spec_stmt_r2.
Definition P_39_NOTE {rc : runConstT} : Prop :=
  note_siteGSU.note_siteGSU_stmt.
Definition P_39_BK39S {rc : runConstT} : Prop :=
  BudLift.bud_keep ZS KD KI KG SD SI SG SF (fun _ => True) 39%N.
Definition P_39_BKK39S {rc : runConstT} : Prop :=
  BlkLift.blk_keep ZS KD KI KG SD SI SG SF (fun _ => True) 39%N.
Definition P_39_GZR {rc : runConstT} : Prop :=
  @GzReadSUW.gzread_stmtSUW2 rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU GzCallConcU.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRocDSU.GZREADX_DEPTH_U.
Definition P_39_GZRNR {rc : runConstT} : Prop :=
  @GzReadNrSUK.gzread_nr_stmtSUK rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU GzCallConcU.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRocDSU.GZREADX_DEPTH_U.
Definition P_39_REPORT {rc : runConstT} : Prop :=
  report_siteGPSU.report_siteGPSU_stmt.
Definition P_39_KEEP_IO {rc : runConstT} : Prop :=
  keep_siteOSU.keep_siteOSU_static_stmt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC LIBU HPU 20480.
Definition P_39_KILLS {rc : runConstT} : Prop :=
  kill_stmtSU.KILL_SU_stmt KD KI KG LIBU HPU 20480.
Definition P_39_HPUT {rc : runConstT} : Prop :=
  hput_siteSU.hput_siteSU_stmt KD KI KG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC LIBU HPU 20480.
Definition P_39_KFILE {rc : runConstT} : Prop :=
  forall (kind : Z) (bs : list Z) (pv : Z), (kind = K_RAW \/ kind = K_ZBUF) -> 0 < pv < 2^64 -> hput_siteSU.pend_lawsSU KD KI KG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC LIBU HPU 20480 (keep_capSU.keep_viewSU LIBU bs pv) kind (DslZlibS.obj_of_kind kind bs) pv (Z.of_N (lengthN bs)).
Definition P_39_GZOK {rc : runConstT} : Prop :=
  forall m L p g, GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m L p g -> List.NoDup (GzStateS.gz_blks g) -> GzCloseRunS.gzclose_ok g.
Definition P_39_GZEA {rc : runConstT} : Prop :=
  forall m L p g, GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m L p g -> GzStateS.gz_mode g = GzStateS.GZ_READ -> (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 -> GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0).
Definition P_39_GZS0 {rc : runConstT} : Prop :=
  forall m L p g, GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m L p g -> GzStateS.gz_mode g = GzStateS.GZ_READ -> (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0).
Definition P_39_GZRRUN {rc : runConstT} : Prop :=
  GzRdRun39.gzread_run_stmt.

Section ArmU39.
  Context {rc : runConstT}.
  Hypothesis H_HGET0 : P_39_HGET0.
  Hypothesis H_FLAG : P_39_FLAG.
  Hypothesis H_NOTE : P_39_NOTE.
  Hypothesis H_BK39S : P_39_BK39S.
  Hypothesis H_BKK39S : P_39_BKK39S.
  Hypothesis H_GZR : P_39_GZR.
  Hypothesis H_GZRNR : P_39_GZRNR.
  Hypothesis H_REPORT : P_39_REPORT.
  Hypothesis H_KEEP_IO : P_39_KEEP_IO.
  Hypothesis H_KILLS : P_39_KILLS.
  Hypothesis H_HPUT : P_39_HPUT.
  Hypothesis H_KFILE : P_39_KFILE.
  Hypothesis H_GZOK : P_39_GZOK.
  Hypothesis H_GZEA : P_39_GZEA.
  Hypothesis H_GZS0 : P_39_GZS0.
  Hypothesis H_GZRRUN : P_39_GZRRUN.
  Lemma arm_39_U : arm_stmtSUxB ZS KD KI KG SD SI SG SF LIBU HPU 39%N.
  Proof.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A39_proof.SU_A39_proof with (GZREADX_DEPTH_SU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRocDSU.GZREADX_DEPTH_U) (GZCLOSE_STACK_SU := 20480).
    - p3law.
    - p3law.
    - p3law.
    - p3law.
    - p3law.
    - p3law.
    - p3law.
    - p3law.
    - exact H_HGET0.
    - exact H_FLAG.
    - exact H_NOTE.
    - first [reflexivity | (vm_compute; reflexivity)].
    - exact H_BK39S.
    - exact H_BKK39S.
    - exact W_39_GZRD_LE.
    - exact H_GZR.
    - exact H_GZRNR.
    - exact W_39_GZS_LE.
    - exact H_REPORT.
    - exact H_KEEP_IO.
    - exact H_KILLS.
    - exact H_HPUT.
    - exact H_KFILE.
    - exact H_GZOK.
    - exact H_GZEA.
    - exact H_GZS0.
    - exact H_GZRRUN.
  Qed.
End ArmU39.
