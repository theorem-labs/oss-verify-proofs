(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate InflateHead GzHeader.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require LocalePresSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import kill_stmtSU hput_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import stage_consts_r2 stage_sitePSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_lib PA_model U_u8 H_u16 H_bounded A26_sim A26_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require U_u16_SU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require LibRepDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require minvc_reframe_hSU_proof keep_siteOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A20_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A20.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require ModelInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require RihLinesS DinvKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_ipushL A_notecntL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require LibRepCurInf_r2 LibRepMsg_r2 LibRepRih_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import LibRepCurDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require report_ihdr_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import want_inf_site_stmtOSU inflate_sitePSU keep_cur_infOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import report_siteGPSU note_siteGSU note_counters_siteASU note_msg_siteOSU.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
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
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A20_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.ZtErrnoRngU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurInf_r2_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepMsg_r2_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepRih_r2_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.compressBound_seg_r2_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.inflate_sitePSU_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_cur_infOSU_P.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.note_counters_siteASU_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.note_msg_siteOSU_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.stage_sitePSU_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.strlen_spec_r2_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.want_inf_site_stmtOSU_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.zlibCompileFlags_seg_r2_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.zlibVersion_seg_r2_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A_noteGOU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A_reportGOU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.KillSU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.LR_FD_RANGE_PU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtArenaUpU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.hput_siteSU_proof.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.report_ihdr_siteSU_proof.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A20_proof.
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

Lemma W_20_GZS_LE {rc : runConstT} : 0 <= 20480 <= GzCloseS.GZCLOSE_STACK_S.
Proof. first [ (vm_compute; split; intro X; discriminate X) | (vm_compute; intro X; discriminate X) | p3arith ]. Qed.

Definition P_20_LR_SLOT_INF {rc : runConstT} : Prop :=
  LR_SLOT_INF_lawSU LIBU SINF TREP TFP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtTfpSU.hfp.
Definition P_20_LR_INF_MSG {rc : runConstT} : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepMsg_r2.LR_INF_MSG_stmt LIBU.
Definition P_20_LR_RIH {rc : runConstT} : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepRih_r2.LR_RIH_stmt LIBU.
Definition P_20_CUR_CELLS {rc : runConstT} : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurInf_r2.LibRepCur_inf4_cells_r2_stmt LIBU HPU.
Definition P_20_CUR_FRAME {rc : runConstT} : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurInf_r2.LibRepCur_inf4_frame_r2_stmt LIBU HPU.
Definition P_20_CUR_CNT {rc : runConstT} : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurInf_r2.LibRepCur_inf_cnt_r2_stmt LIBU HPU.
Definition P_20_KILL {rc : runConstT} : Prop :=
  KILL_SU_stmt KD KI KG LIBU HPU 20480.
Definition P_20_WANT {rc : runConstT} : Prop :=
  want_inf_site_stmtOSU_stmt DR IR RH WH LIBU HPU 20480.
Definition P_20_INFL {rc : runConstT} : Prop :=
  inflate_sitePSU_stmt LIBU HPU SINF TREP TFP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtTfpSU.hfp.
Definition P_20_NCNT {rc : runConstT} : Prop :=
  note_counters_siteASU_stmt.
Definition P_20_RIH {rc : runConstT} : Prop :=
  report_ihdr_siteSU.report_ihdr_siteSU_stmt.
Definition P_20_KEEPC {rc : runConstT} : Prop :=
  keep_cur_infOSU_stmt DR IR RH WH LIBU HPU 20480.

Section ArmU20.
  Context {rc : runConstT}.
  Hypothesis H_LR_SLOT_INF : P_20_LR_SLOT_INF.
  Hypothesis H_LR_INF_MSG : P_20_LR_INF_MSG.
  Hypothesis H_LR_RIH : P_20_LR_RIH.
  Hypothesis H_CUR_CELLS : P_20_CUR_CELLS.
  Hypothesis H_CUR_FRAME : P_20_CUR_FRAME.
  Hypothesis H_CUR_CNT : P_20_CUR_CNT.
  Hypothesis H_KILL : P_20_KILL.
  Hypothesis H_WANT : P_20_WANT.
  Hypothesis H_INFL : P_20_INFL.
  Hypothesis H_NCNT : P_20_NCNT.
  Hypothesis H_RIH : P_20_RIH.
  Hypothesis H_KEEPC : P_20_KEEPC.
  Lemma arm_20_U : arm_stmtSUxB ZS KD KI KG SD SI SG SF LIBU HPU 20%N.
  Proof.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A20_proof.SU_A20_proof with (gz_defrep := DR) (gz_infrep := IR) (gz_rhinv := RH) (gz_whinv := WH) (srep_inf := SINF) (trep := TREP) (tfp := TFP) (hfp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtTfpSU.hfp) (GZCLOSE_STACK_SU := 20480).
    - p3law.
    - p3law.
    - p3law.
    - p3law.
    - p3law.
    - exact H_LR_SLOT_INF.
    - p3law.
    - p3law.
    - p3law.
    - exact H_LR_INF_MSG.
    - exact H_LR_RIH.
    - exact H_CUR_CELLS.
    - exact H_CUR_FRAME.
    - exact H_CUR_CNT.
    - first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vfprintf.towrite_proof | (intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vfprintf.towrite_proof; p3leafS) ].
    - exact H_KILL.
    - first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.hput_siteSU_proof.hput_siteSU_gen | (intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.hput_siteSU_proof.hput_siteSU_gen; p3leafS) ].
    - exact W_20_GZS_LE.
    - first [reflexivity | (vm_compute; reflexivity)].
    - p3law.
    - p3law.
    - exact H_WANT.
    - first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.stage_sitePSU_proof.stage_sitePSU_gen | (intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.stage_sitePSU_proof.stage_sitePSU_gen; p3leafS) ].
    - exact H_INFL.
    - first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A_noteGOU.note_siteGSU_proof | (intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A_noteGOU.note_siteGSU_proof; p3leafS) ].
    - first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A_reportGOU.report_siteGPSU_proof | (intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A_reportGOU.report_siteGPSU_proof; p3leafS) ].
    - exact H_NCNT.
    - first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.note_msg_siteOSU_proof.note_msg_siteOSU_proof | (intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.note_msg_siteOSU_proof.note_msg_siteOSU_proof; p3leafS) ].
    - exact H_RIH.
    - exact H_KEEPC.
  Qed.
End ArmU20.
