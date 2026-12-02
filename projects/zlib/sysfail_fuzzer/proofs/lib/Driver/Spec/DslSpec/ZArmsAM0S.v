(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState GzCloseRunNoWf GzBoundS GzBoundS_proof.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio PState KEv ModelInv
  LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef LibInvD ZArmsD ZKillFacts ZKillGzFacts ZKillGzFactsP ZKillGzFactsQ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

 
Definition ZDUMMYS : N -> MDP Z := fun _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret 0.

 
Lemma AM0S : GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  ArmSpec.arm_model ZDUMMYS ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG ZArmsModelS.libinvS.
Proof.
  intros GZ.
  pose proof (LibInvD.LIBK_def_ok OIdef.OI_DEB (fun z ds H => OIdef.OI_D_def z ds (OIdef.OI_DE_D _ (OIdef.OI_DEB_DE _ H)))) as LKD.
  pose proof (LibInvD.LIBK_inf_ok OIdef.OI_DEB (fun z st H => OIdef.OI_D_inf z st (OIdef.OI_DE_D _ (OIdef.OI_DEB_DE _ H)))) as LKI.
  assert (LG : ZKillGzFacts.LIBG_law ZArmsModelS.libinvS)
    by (exact (ZKillGzFactsP.LIBG_libinvD OIdef.OI_DEB (fun o H => OIdef.OI_DE_D o (OIdef.OI_DEB_DE o H)))).
  assert (LK : ZKillGzFacts.LIBK_gz_law ZArmsModelS.libinvS) by (exact (ZKillGzFactsP.LIBK_gz_libinvD OIdef.OI_DEB)).
  assert (LF : ZKillGzFacts.LIBF_law ZArmsModelS.libinvS) by (exact (LibInvD.LI_facts_ok OIdef.OI_DEB)).
  assert (AFR : forall d : DS, d_pc d <= d_fe d -> arm_frame d d)
    by (intros d Hpc; constructor; try reflexivity; try (exists []; reflexivity);
        unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; lia).
  constructor.
  - exact (LibInvD.LI_vm_ok OIdef.OI_DEB).
  - exact (LibInvD.LI_clear_ok OIdef.OI_DEB).
  - exact (LibInvD.LI_put_ok OIdef.OI_DEB).
  - exact (LibInvD.LI_empty_ok OIdef.OI_DEB).
  - exact (LibInvD.LI_init_ok OIdef.OI_DEB).
  - exact (LibInvD.LI_facts_ok OIdef.OI_DEB).
  - intros k d X _ _ _ _ _ (_ & _ & Hru) Hd Hl (Hpc & _ & _). unfold ZDUMMYS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret, retD.
    apply mspecP_ret. intros s mo HG. cbn beta iota.
    split; [exact HG|]. split; [exact Hd|]. split; [exact Hl|]. split; [apply AFR; exact Hpc|]. split; [lia|].
    intros slot g Hp. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS_proof.gz_runU_mono (d_steps d - 1) (d_steps d) g ltac:(lia) (Hru slot g Hp)).
  - intros k d X _ _ _ _ _ (_ & _ & Hru) Hd Hl (Hpc & _ & _) HX. unfold ZDUMMYS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret, retD.
    apply mspecL_ret. intros s mo HQ. cbn beta iota.
    split; [exact HQ|]. split; [exact Hd|]. split; [exact Hl|]. split; [apply AFR; exact Hpc|]. split; [lia|].
    intros slot g Hp. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS_proof.gz_runU_mono (d_steps d - 1) (d_steps d) g ltac:(lia) (Hru slot g Hp)).
  - exact (ZKillFacts.AK_specP_def_ok ZArmsModelS.libinvS LKD).
  - exact (ZKillFacts.AK_live_def_ok ZArmsModelS.libinvS LKD).
  - exact (ZKillFacts.AK_specP_inf_ok ZArmsModelS.libinvS LKI).
  - exact (ZKillFacts.AK_live_inf_ok ZArmsModelS.libinvS LKI).
  - exact (ZKillGzFactsQ.AK_specP_gz_ok ZArmsModelS.libinvS GZ LG LK).
  - exact (ZKillGzFactsQ.AK_live_gz_ok ZArmsModelS.libinvS GZ LG LK LF).
Qed.
