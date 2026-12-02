(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Exec ITree Nodes ITreeFO RegsEquivFO.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import TopLevel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ProgD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZTopDsl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import ExitIn VmNoExit MainCode ProgExit SerNoExit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section Halts.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : zt -> Z -> list Z.
  Hypothesis LAWI : ARM_NOEXIT_lawS zstepD zkill_def zkill_inf zkill_gz.
  Lemma hx_ser_noexit : forall k p n,
    noexitD (DslZlibDS.z_serS (ptr:=bptr) ps_so set_so_ps zser_def zser_inf zser_gz zser_fd k p n).
  Proof. intros k p n. exact (nx_z_serS ps_so set_so_ps zser_def zser_inf zser_gz zser_fd k p n). Qed.

   
  Lemma halts_exit_gen : forall segs pc ph rs lim,
    (forall en inp, valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
       impl segs (at_node segs) (ProgD.progDsl zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd segs rs inp en)
         (epost (fun (_ : unit) (_ : machine_state) => True)) (ms0 segs pc ph en inp)) ->
    ZTopDsl.model_okD_stmt zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd segs pc ph rs ->
    2^31 <= lim ->
    forall en inp, valid_entry (mkImage segs pc ph) en inp -> valid_input inp ->
      ~ counting_requested_fs (in_fs inp) (in_cwd inp) (in_argv inp) ->
      must_exit_in_scfg forced_only_cfg S3 (mkImage segs pc ph) lim en inp.
  Proof.
    intros segs pc ph rs lim IMPL MOK Hlim en inp Hve Hvi HC.
    assert (Hvie : valid_input_either inp) by exact (valid_input_either_of_valid_input _ Hvi).
    destruct (MOK lim en inp Hlim Hve Hvie) as [Hl Hs].
    exact (must_exit_of_tree_in S3 segs pc ph lim _ _ en inp Hve (valid_input_either_va_size _ Hvie)
             (valid_input_either_reader _ Hvie) (valid_input_either_image _ Hvie) (IMPL en inp Hve Hvie) Hl Hs
             (tree_exit_in zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd LAWI hx_ser_noexit rs segs inp en lim HC Hs)).
  Qed.

   
  Theorem plain_halts_exit :
    ZTopDsl.plainD_impl_stmt zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd ->
    ZTopDsl.model_okD_stmt zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd
      DPSImg.psegsS DPSImg.p_init_pc DPSImg.p_phdrs DPSImg.PREAD_STAGE ->
    forall lim, 2^31 <= lim ->
    forall en inp, valid_entry (mkImage DPSImg.psegsS DPSImg.p_init_pc DPSImg.p_phdrs) en inp -> valid_input inp ->
      ~ counting_requested_fs (in_fs inp) (in_cwd inp) (in_argv inp) ->
      must_exit_in_scfg forced_only_cfg S3 (mkImage DPSImg.psegsS DPSImg.p_init_pc DPSImg.p_phdrs) lim en inp.
  Proof. intros PIMPL MOKP lim Hlim. exact (halts_exit_gen _ _ _ _ lim PIMPL MOKP Hlim). Qed.

   
  Theorem ubsan_halts_exit :
    ZTopDsl.ubsanD_impl_stmt zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd ->
    ZTopDsl.model_okD_stmt zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd
      DUSImg.usegs DUSImg.u_init_pc DUSImg.u_phdrs DUSImg.UREAD_STAGE ->
    forall lim, 2^31 <= lim ->
    forall en inp, valid_entry (mkImage DUSImg.usegs DUSImg.u_init_pc DUSImg.u_phdrs) en inp -> valid_input inp ->
      ~ counting_requested_fs (in_fs inp) (in_cwd inp) (in_argv inp) ->
      must_exit_in_scfg forced_only_cfg S3 (mkImage DUSImg.usegs DUSImg.u_init_pc DUSImg.u_phdrs) lim en inp.
  Proof. intros UIMPL MOKU lim Hlim. exact (halts_exit_gen _ _ _ _ lim UIMPL MOKU Hlim). Qed.
End Halts.
