(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdNoGuardU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.    
Open Scope Z_scope.

Section NoWin13U.
  Context {rc : runConstT}.
  Variable srep_def : (word -> option byte) -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : (word -> option byte) -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : (word -> option byte) -> zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis srep_def_rdi : forall m L HA pv z ds, srep_def m L HA pv z ds -> ZdRdiDefU.dsk_rdi ds z.

   
  Lemma lr_ser_nowin13_U : forall m (d : dstate bptr zt zobj) ps LA LBL i z ds,
    librepP srep_def srep_inf trep tfp m d ps LA LBL ->
    h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) -> dslp_win13 ds = false.
  Proof.
    intros m d ps LA LBL i z ds [HA LRX] E.
    rewrite nthN_nth in E.
    destruct (Nat.lt_ge_cases (N.to_nat i) 16) as [Hi|Hi].
    - pose proof (LibRepP.lux_slot_rep LRX (N.to_nat i) Hi) as SR. unfold slot_rep in SR. destruct SR as (_ & _ & SR).
      rewrite E in SR. destruct SR as (_ & SD).
      exact (ZdNoGuardU.rdi_win13_false ds z (srep_def_rdi _ _ _ _ _ _ SD)).
    - rewrite nth_overflow in E by (rewrite (LibRepP.lux_h16 LRX); lia). discriminate E.
  Qed.
End NoWin13U.



Lemma srep_def_rdi_U : forall m L HA pv z ds,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.srep_def m L HA pv z ds -> ZdRdiDefU.dsk_rdi ds z.
Proof.
  intros m L HA pv z ds H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.srep_def,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.srep_def_hz in H.
  destruct H as (ds' & _ & _ & _ & _ & _ & R). exact R.
Qed.

 
Lemma lr_ser_nowin13_Uc {rc : runConstT} : forall srep_inf trep tfp m (d : dstate bptr zt zobj) ps LA LBL i z ds,
  librepP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.srep_def srep_inf trep tfp m d ps LA LBL ->
  h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) -> dslp_win13 ds = false.
Proof.
  intros srep_inf trep tfp. exact (lr_ser_nowin13_U _ srep_inf trep tfp srep_def_rdi_U).
Qed.
