(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import TopLevel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Image InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad Prog PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ProgD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.FO Require Import FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

 
#[local] Abbreviation PSEGS := DPSImg.psegsS.    #[local] Abbreviation PPC := DPSImg.p_init_pc.  #[local] Abbreviation PPH := DPSImg.p_phdrs.
#[local] Abbreviation PRS := DPSImg.PREAD_STAGE.
#[local] Abbreviation USEGS := DUSImg.usegs.     #[local] Abbreviation UPC := DUSImg.u_init_pc.  #[local] Abbreviation UPH := DUSImg.u_phdrs.
#[local] Abbreviation URS := DUSImg.UREAD_STAGE.

Section Top.
  Variable zstepD : N -> MD PState bptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr zt zobj unit.                  
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : zt -> Z -> GzStateS.gzst -> list Z.                  
  Variable zser_fd : zt -> Z -> list Z.                  

  #[local] Abbreviation TREE := (progDsl zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).
  Definition tP : prog_tree (exc unit) := fun inp en => TREE PSEGS PRS inp en.
  Definition tU : prog_tree (exc unit) := fun inp en => TREE USEGS URS inp en.
  #[local] Abbreviation QTRUE := (epost (fun (_ : unit) (_ : machine_state) => True)).

   
  Definition plainD_impl_stmt : Prop :=
    forall (en : ExecEntry) (inp : ProcInput),
      valid_entry (mkImage PSEGS PPC PPH) en inp -> valid_input_either inp ->
      impl PSEGS (at_node PSEGS) (tP inp en) QTRUE (ms0 PSEGS PPC PPH en inp).

  Definition ubsanD_impl_stmt : Prop :=
    forall (en : ExecEntry) (inp : ProcInput),
      valid_entry (mkImage USEGS UPC UPH) en inp -> valid_input_either inp ->
      impl USEGS (at_node USEGS) (tU inp en) QTRUE (ms0 USEGS UPC UPH en inp).

   
   
  Definition model_okD_stmt (segs : list Segment) (pc : N) (ph : PhdrInfo) (rs : Z) : Prop :=
    forall lim en inp, 2^31 <= lim ->
      valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
      leaves_unreachable_m nstep (TREE segs rs inp en) (mo0 segs lim en inp)
      /\ tsafe nstep nsafe (TREE segs rs inp en) (mo0 segs lim en inp).

   
  Definition equivD_stmt : Prop := trees_equiv PSEGS PPC PPH USEGS UPC UPH tP tU.

  Hypothesis PIMPL : plainD_impl_stmt.
  Hypothesis UIMPL : ubsanD_impl_stmt.
  Hypothesis MOKP : model_okD_stmt PSEGS PPC PPH PRS.
  Hypothesis MOKU : model_okD_stmt USEGS UPC UPH URS.
  Hypothesis EQV : equivD_stmt.

  Lemma lim_src : 2^31 <= source_alloc_limit.  Proof. cbv. discriminate. Qed.
  Lemma lim_tgt : 2^31 <= target_alloc_limit.  Proof. cbv. discriminate. Qed.

  Lemma plain_tree_okD : tree_ok PSEGS PPC PPH source_alloc_limit tP QTRUE.
  Proof.
    intros en inp Hen Hinp. split; [exact (PIMPL en inp Hen Hinp)|]. exact (MOKP source_alloc_limit en inp lim_src Hen Hinp).
  Qed.

  Lemma ubsan_tree_okD : tree_ok USEGS UPC UPH target_alloc_limit tU QTRUE.
  Proof.
    intros en inp Hen Hinp. split; [exact (UIMPL en inp Hen Hinp)|]. exact (MOKU target_alloc_limit en inp lim_tgt Hen Hinp).
  Qed.

   
  Theorem zc_dsl_ubsan_plain :
    strong_universal_error_free_T_scfg alloc_forced_cfg (mkImage PSEGS PPC PPH) (mkImage USEGS UPC UPH).
  Proof.
    exact (strong_universal_error_free_from_trees_gen PSEGS PPC PPH USEGS UPC UPH tP tU _ _ plain_tree_okD ubsan_tree_okD EQV).
  Qed.

  

  Theorem zc_dsl_ubsan :
    strong_universal_error_free_T_scfg_budgets alloc_forced_cfg ShippedBudgets.lim_source ShippedBudgets.lim_target
      (mkImage PSEGS PPC PPH) (mkImage USEGS UPC UPH).
  Proof.
    cbv delta [ShippedBudgets.lim_source ShippedBudgets.lim_target].
    apply strong_universal_error_free_T_scfg_budgets_of_scfg. exact zc_dsl_ubsan_plain.
  Qed.
End Top.
