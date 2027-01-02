(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad STree Malloc Stdio PState Driver Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import VmNoExit NoExitDrv SpineNoExit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section Inst.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Variable zstepS : N -> MD St ptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD St ptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD St ptr zt zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD St ptr zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : zt -> Z -> list Z.
  Hypothesis HM : forall n, noexitM (dmalloc n).
  Hypothesis HF : forall p, noexitM (dfree p).
   
  Hypothesis HSTEP : forall op, noexitD (zstepS op).
  Hypothesis HKD : forall z ds, noexitD (zkill_def z ds).
  Hypothesis HKI : forall z st, noexitD (zkill_inf z st).
  Hypothesis HKG : forall g, noexitD (zkill_gz g).
   
  Hypothesis HSER : forall k p n, noexitD (DslZlibDS.z_serS (ptr:=ptr) get_so set_so zser_def zser_inf zser_gz zser_fd k p n).
  Hint Resolve HSTEP HKD HKI HKG HSER : nx.

  Lemma nx_z_killS : forall k p n, noexitD (DslZlibDS.z_killS zkill_def zkill_inf zkill_gz k p n).
  Proof. intros k p n. unfold DslZlibDS.z_killS. destruct p as [[]|]; first [apply HKD | apply HKI | apply HKG | apply noexitD_ret]. Qed.
  Hint Resolve nx_z_killS : nx.
  Lemma nx_z_beginS : noexitD (DslZlibDS.z_beginS (St:=St) dmalloc).
  Proof. unfold DslZlibDS.z_beginS. nxD; apply nx_dsl_zalloc; exact HM. Qed.
  Lemma nx_z_endS : noexitD (DslZlibDS.z_endS (St:=St) (ptr:=ptr)).
  Proof. unfold DslZlibDS.z_endS. nxD. Qed.
  Lemma nx_op_mutateS : noexitD (DslZlibDS.op_mutateS dmalloc get_so set_so zkill_def zkill_inf zkill_gz).
  Proof.
    unfold DslZlibDS.op_mutateS, DslZlibDS.znote, DslZlibDS.zreport. cbv zeta. nxD.
    all: first [ apply nx_dsl_dup; exact HM | apply nx_dsl_note | apply nx_dsl_vnote_v
               | (unfold dsl_hput; nxD; apply nx_dsl_hclear; exact nx_z_killS) | idtac ].
  Qed.
  Lemma nx_z_stepS : forall op, noexitD (DslZlibDS.z_stepS dmalloc get_so set_so zstepS zkill_def zkill_inf zkill_gz op).
  Proof.
    intros op. unfold DslZlibDS.z_stepS, DslZlibDS.znote. nxD.
    all: first [ apply nx_op_mutateS | apply nx_dsl_note | apply nx_dsl_vnote_v | apply HSTEP | idtac ].
  Qed.

  Theorem nx_runD_zlibS_e : forall e0 bitmap config payload,
    noexitM (DslZlibDS.runD_zlibS_e dmalloc dfree get_so set_so zstepS zkill_def zkill_inf zkill_gz
               zser_def zser_inf zser_gz zser_fd e0 bitmap config payload).
  Proof.
    intros. unfold DslZlibDS.runD_zlibS_e. apply nx_target_runD.
    - exact HF.
    - exact nx_z_beginS.
    - exact nx_z_endS.
    - intros op. apply nx_z_stepS.
    - intros k p n. apply nx_z_killS.
    - intros k p n. apply HSER.
  Qed.
End Inst.
