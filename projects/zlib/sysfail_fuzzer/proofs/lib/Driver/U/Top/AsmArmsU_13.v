(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2 Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BlkDef BlkWantS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmBudKSU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_convs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require LibRepDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_iface Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_hnO PA_model LocalePresSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require kill_stmtSU hput_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require want_def_site_stmtOSU deflateReset_siteOSU note_siteGSU hset_siteA_r2 minvc_reframe_hSU LibRepCurDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A13_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A13.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.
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
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.BudKeepC.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkConcS.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudConcS.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.Keep13S.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.Keep27S.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.KeepGzS.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRocDSU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LawTsysSU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepTsysU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vfprintf.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A04_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A13_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.ZtErrnoRngU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepBudSU_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurDef_r2_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepDef2SU_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepThemesSU_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.deflateParams_siteOSU_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.deflatePending_siteO_r2_proofSU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.deflateReset_siteOSU_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.hset_siteA_r2_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.minvc_reframe_hSU_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.note_msg_siteOSU_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.want_def_site_stmtOSU_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A_noteGOU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A_reportGOU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.KillSU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.LR_FD_RANGE_PU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.LibRepNoWin13.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtArenaUpU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepLawsU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.hput_siteSU_proof.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A13_proof.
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

Lemma W_13_GZS_LE {rc : runConstT} : 0 <= 20480 <= GzCloseS.GZCLOSE_STACK_S.
Proof. first [ (vm_compute; split; intro X; discriminate X) | (vm_compute; intro X; discriminate X) | p3arith ]. Qed.

Definition P_13_LR_DEF_HN_CLEAR {rc : runConstT} : Prop :=
  LibRepDef_r2.LR_DEF_HN_CLEAR_stmt LIBU.
Definition P_13_LibRepCur_def_cnt_r2 {rc : runConstT} : Prop :=
  LibRepCurDef_r2.LibRepCur_def_cnt_r2_stmt LIBU HPU.
Definition P_13_KILL_SU {rc : runConstT} : Prop :=
  kill_stmtSU.KILL_SU_stmt KD KI KG LIBU HPU 20480.
Definition P_13_want_def_site_stmtOSU {rc : runConstT} : Prop :=
  want_def_site_stmtOSU.want_def_site_stmtOSU_stmt DR IR RH WH LIBU HPU 20480.
Definition P_13_deflateReset_siteOSU {rc : runConstT} : Prop :=
  deflateReset_siteOSU.deflateReset_siteOSU_stmt LIBU HPU.

Section ArmU13.
  Context {rc : runConstT}.
  Hypothesis H_LR_DEF_HN_CLEAR : P_13_LR_DEF_HN_CLEAR.
  Hypothesis H_LibRepCur_def_cnt_r2 : P_13_LibRepCur_def_cnt_r2.
  Hypothesis H_KILL_SU : P_13_KILL_SU.
  Hypothesis H_want_def_site_stmtOSU : P_13_want_def_site_stmtOSU.
  Hypothesis H_deflateReset_siteOSU : P_13_deflateReset_siteOSU.
  Lemma arm_13_U : arm_stmtSUxB ZS KD KI KG SD SI SG SF LIBU HPU 13%N.
  Proof.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A13_proof.SU_A13_proof with (gz_defrep := DR) (gz_infrep := IR) (gz_rhinv := RH) (gz_whinv := WH) (GZCLOSE_STACK_SU := 20480).
    - p3law.
    - p3law.
    - p3law.
    - p3law.
    - p3law.
    - p3law.
    - exact H_LR_DEF_HN_CLEAR.
    - p3law.
    - exact H_LibRepCur_def_cnt_r2.
    - first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepThemesSU_proof.LibRepCur_def_align_r2_ok | (intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepThemesSU_proof.LibRepCur_def_align_r2_ok; p3leafS) ].
    - first [reflexivity | (vm_compute; reflexivity)].
    - p3law.
    - p3law.
    - exact H_KILL_SU.
    - first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.hput_siteSU_proof.hput_siteSU_gen | (intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.hput_siteSU_proof.hput_siteSU_gen; p3leafS) ].
    - exact W_13_GZS_LE.
    - first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vfprintf.towrite_proof | (intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vfprintf.towrite_proof; p3leafS) ].
    - exact H_want_def_site_stmtOSU.
    - exact H_deflateReset_siteOSU.
    - first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.hset_siteA_r2_proof.hset_siteA_r2_proof | (intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.hset_siteA_r2_proof.hset_siteA_r2_proof; p3leafS) ].
    - first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.minvc_reframe_hSU_proof.minvc_reframe_hSU_proof | (intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.minvc_reframe_hSU_proof.minvc_reframe_hSU_proof; p3leafS) ].
    - first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A_noteGOU.note_siteGSU_proof | (intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A_noteGOU.note_siteGSU_proof; p3leafS) ].
  Qed.
End ArmU13.
