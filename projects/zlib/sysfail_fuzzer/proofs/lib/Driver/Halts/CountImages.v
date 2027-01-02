(* SPDX-License-Identifier: MIT *)
From OSSVerify.zlib.sysfail_fuzzer Require ScriptedShapes.
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit.
From OSSVerify.Core Require Import Shapes.
From OSSVerify.zlib.sysfail_fuzzer Require Images Statements.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes MState PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import TopLevel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg DPSImgFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require DUSImg DUSImgFacts AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require Import AsmBindP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require AssembleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZTopDsl ModelOKD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ProgD ZArmsModelS SysOkInstD Run27InstD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import ExitIn CountTree ExitRange.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require PlainModel ScratchAddress FrozenImages.
Open Scope Z_scope.

Module MachineTop := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZTopDsl.

#[local] Abbreviation program := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ProgD.progDsl ZS KD KI KG SD SI SG SF).
#[local] Abbreviation model_ok := (MachineTop.model_okD_stmt ZS KD KI KG SD SI SG SF).

Lemma halts_from_exit_tree segs pc ph rs lim :
  2^31 <= lim ->
  (forall en inp, valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
    impl segs (at_node segs) (program segs rs inp en)
      (epost (fun (_ : unit) (_ : machine_state) => True)) (ms0 segs pc ph en inp)) ->
  model_ok segs pc ph rs ->
  (forall en inp, valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
    tsafe nstep (exit_in ScriptedShapes.Exits.count_status) (program segs rs inp en) (mo0 segs lim en inp)) ->
  halts_within_budget lim ScriptedShapes.Exits.count_status (mkImage segs pc ph).
Proof.
  intros Floor I M E en inp Hen Hin _.
  pose proof (valid_input_either_of_valid_input _ Hin) as Hvi.
  destruct (M lim en inp Floor Hen Hvi) as [Leaves Safe].
  exact (must_exit_of_tree_in _ segs pc ph lim _ _ en inp Hen
    (valid_input_either_va_size _ Hvi) (valid_input_either_reader _ Hvi)
    (valid_input_either_image _ Hvi) (I en inp Hen Hvi) Leaves Safe (E en inp Hen Hvi)).
Qed.

Lemma plain_exit_range :
  halts_within_budget Budgets.Standard.lim_source ScriptedShapes.Exits.count_status Images.plain.
Proof.
  rewrite FrozenImages.image_plain.
  eapply (halts_from_exit_tree _ _ _ DPSImg.PREAD_STAGE); [vm_compute; discriminate|
    exact PlainModel.plain_impl|exact AssembleP.asm_mok_P|].
  intros en inp Hv Hi. exact (tree_count_status DPSImg.psegsS DPSImg.p_init_pc DPSImg.p_phdrs
    DPSImg.PREAD_STAGE Budgets.Standard.lim_source en inp DPSImgFacts.top_pos_dslP DPSImgFacts.ceil_dslP
    DPSImgFacts.floor_dslP DPSImgFacts.resv_dslP DPSImgFacts.low_dslP
    ltac:(vm_compute; discriminate) Hv Hi).
Qed.

Theorem plain_counting_and_any_exit :
  Statements.plain_halts_counting /\ Statements.plain_halts_any_exit.
Proof. exact (counting_and_any_exit _ _ plain_exit_range). Qed.

Local Definition ubsan_model_ok :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ModelOKD.model_okD_U
    ZS KD KI KG SD SI SG SF ZArmsModelS.libinvS AssembleP.asm_am_P
    (PlainModel.keeps_syscalls SCP)
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KSW27_at
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.PS_OF_at
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KSWK_def_at
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KSWK_inf_at
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KSWK_gz_at
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KTIE_at SCP)
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KTIE27_at
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.Run27InstD.KRUN27_at.

Lemma ubsan_counting_and_any_exit
  (U : MachineTop.ubsanD_impl_stmt (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS AddrUS.d_sc_io) KD KI KG SD SI SG SF) :
  Statements.ubsan_halts_counting /\ Statements.ubsan_halts_any_exit.
Proof.
  unfold Statements.ubsan_halts_counting, Statements.ubsan_halts_any_exit.
  rewrite FrozenImages.image_ubsan. apply counting_and_any_exit.
  rewrite (ScratchAddress.plain_steps_sc AddrUS.d_sc_io SCP) in U.
  eapply (halts_from_exit_tree _ _ _ DUSImg.UREAD_STAGE); [vm_compute; discriminate|
    exact U|exact ubsan_model_ok|].
  intros en inp Hv Hi. exact (tree_count_status DUSImg.usegs DUSImg.u_init_pc DUSImg.u_phdrs
    DUSImg.UREAD_STAGE Budgets.Standard.lim_source en inp DUSImgFacts.top_pos_dslU DUSImgFacts.ceil_dslU
    DUSImgFacts.floor_dslU DUSImgFacts.resv_dslU DUSImgFacts.low_dslU
    ltac:(vm_compute; discriminate) Hv Hi).
Qed.
