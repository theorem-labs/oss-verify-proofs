(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv StepB RSim RSimProg PTotal.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import EquivD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS GzOpenArmS GzCfgArmsS GzPutArmsS GzWriteArmS ArmsGz4951S ArmsGzqS
     GzCloseArmS GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGenS ZArmsGenS48 ZArmsModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZArmsRS ZArmsSysR ZArmsRgzB ZArmsGzRdRS ArmsGzWRP ArmsGzRP
     ZArmsGz4955R ZArmsFactsR ZKillGzR.
Open Scope Z_scope.

 
Definition HPRINTF_stmt : Prop :=
  RSDPo (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.op_gz_printf PState bptr raw_malloc raw_free ps_so set_so_ps)
        (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.op_gz_printf PState bptr raw_malloc raw_free ps_so set_so_ps).

 
Definition AR_instS_stmt : Prop :=
  HPRINTF_stmt ->
  forall sc : Z,
    arm_rsim (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc)
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKD
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKI
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKG.

#[local] Abbreviation OPG := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.op_gz_printf PState bptr raw_malloc raw_free ps_so set_so_ps).



Local Ltac sysP_inst :=
  first [ exact sub1 | exact same1 | exact io1 | exact RXP_get | exact RXP_set | exact RXP_perm | exact malloc_pairC | exact CL_P
        | (intros kind p n;
           exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsFactsR.killD_RG nstep nstep PhiP PhiP raw_malloc raw_malloc
                    raw_free raw_free RXP RXP_perm CL_P free_pair OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZKillGzR.zkillD_gz_RP
                    kind p n)) ].

Lemma file_get_RPs : RSDP (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysArmsS.op_file_get PState bptr raw_malloc raw_free ps_so set_so_ps)
                          (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysArmsS.op_file_get PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. unfold RSDP. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsSysR.file_get_R; sysP_inst. Qed.

Lemma fd_open_RPs : RSDP (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysArmsS.op_fd_open PState bptr raw_malloc raw_free ps_so set_so_ps)
                         (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysArmsS.op_fd_open PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. unfold RSDP. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsSysR.fd_open_R; sysP_inst. Qed.

Section ArmLeavesS.
  Hypothesis HPRINTF : HPRINTF_stmt.
  Variable sc : Z.
  #[local] Abbreviation ARS k := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsRS.armRS OPG sc k).
  

  Local Ltac at_arm := unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsRS.armRS.
  Lemma A28 : ARS 28. Proof. at_arm. exact (RSDPo_of _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsSysR.sys_plan_RP). Qed.
  Lemma A29 : ARS 29. Proof. at_arm. exact (RSDPo_of _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsSysR.file_set_RP). Qed.
  Lemma A30 : ARS 30. Proof. at_arm. exact (RSDPo_of _ _ file_get_RPs). Qed.
  Lemma A31 : ARS 31. Proof. at_arm. exact (RSDPo_of _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsSysR.file_unlink_RP). Qed.
  Lemma A32 : ARS 32. Proof. at_arm. exact (RSDPo_of _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsSysR.sys_stat_RP). Qed.
  Lemma A33 : ARS 33. Proof. at_arm. exact (RSDPo_of _ _ fd_open_RPs). Qed.
  Lemma A34 : ARS 34. Proof. at_arm. exact (RSDPo_of _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsSysR.fd_close_RP). Qed.
  Lemma A35 : ARS 35. Proof. at_arm. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsRgzB.arm35_RP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZKillGzR.zkillD_gz_RPr). Qed.
  Lemma A36 : ARS 36. Proof. at_arm. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsRgzB.arm36_RP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZKillGzR.zkillD_gz_RPr). Qed.
  Lemma A37 : ARS 37. Proof. at_arm. exact (RSDPo_of _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsSysR.gz_buffer_RP). Qed.
  Lemma A38 : ARS 38. Proof. at_arm. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsRgzB.arm38_RPO OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZKillGzR.zkillD_gz_RPr). Qed.
  Lemma A39 : ARS 39. Proof. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsGzRdRS.armRS_39 OPG sc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZKillGzR.zkillD_gz_RP). Qed.
  Lemma A40 : ARS 40. Proof. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsGzRdRS.armRS_40 OPG sc). Qed.
  Lemma A41 : ARS 41. Proof. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsGzRdRS.armRS_41 OPG sc). Qed.
  Lemma A42 : ARS 42. Proof. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsGzRdRS.armRS_42 OPG sc). Qed.
  Lemma A43 : ARS 43. Proof. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsGzRdRS.armRS_43 OPG sc). Qed.
  Lemma A44 : ARS 44. Proof. at_arm. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmsGzWRP.armP_44 sc). Qed.
  Lemma A45 : ARS 45. Proof. at_arm. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmsGzWRP.armP_45 sc). Qed.
  Lemma A46 : ARS 46. Proof. at_arm. exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmsGzRP.armP_46. Qed.
  Lemma A47 : ARS 47. Proof. at_arm. exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmsGzWRP.armP_47. Qed.
  Lemma A48 : ARS 48. Proof. at_arm. exact HPRINTF. Qed.
  Lemma A49 : ARS 49. Proof. at_arm. exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsGz4955R.arm49_RP. Qed.
  Lemma A50 : ARS 50. Proof. at_arm. exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsGz4955R.arm50_RP. Qed.
  Lemma A51 : ARS 51. Proof. at_arm. exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsGz4955R.arm51_RP. Qed.
  Lemma A52 : ARS 52. Proof. at_arm. exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmsGzRP.armP_52. Qed.
  Lemma A53 : ARS 53. Proof. at_arm. exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmsGzRP.armP_53. Qed.
  Lemma A54 : ARS 54. Proof. at_arm. exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmsGzRP.armP_54. Qed.
  Lemma A55 : ARS 55. Proof. at_arm. exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsGz4955R.arm55_RP. Qed.
  Lemma A56 : ARS 56. Proof. at_arm. exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmsGzRP.armP_56. Qed.
  Lemma A57 : ARS 57. Proof. at_arm. exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmsGzRP.armP_57. Qed.
  Lemma A58 : ARS 58. Proof. at_arm. exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmsGzRP.armP_58. Qed.

   
  Lemma ar_step_instS : forall k, (k < 59)%N -> k <> 27%N ->
    RSDPo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc k)
          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc k).
  Proof.
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsRS.ar_stepS OPG sc
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZKillGzR.zkillD_gz_RP
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZKillGzR.zkillD_gz_RPr
             A28 A29 A30 A31 A32 A33 A34 A35 A36 A37 A38 A39 A40 A41 A42 A43 A44 A45 A46 A47 A48 A49 A50 A51 A52 A53 A54 A55 A56 A57 A58).
  Qed.
End ArmLeavesS.

 
Theorem AR_instS : AR_instS_stmt.
Proof.
  intros HPRINTF sc. constructor.
  - exact (ar_step_instS HPRINTF sc).
  - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsFactsR.zkillD_def_RP.
  - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsFactsR.zkillD_inf_RP.
  - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZKillGzR.zkillD_gz_RP.
Qed.
