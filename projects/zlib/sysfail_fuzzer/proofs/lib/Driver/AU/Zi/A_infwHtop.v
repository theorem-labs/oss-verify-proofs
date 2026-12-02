(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState HarnessFacts.
Import -(notations) ZIface InflateState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwHStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwHRStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwHSStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwHWStmt.
Open Scope Z_scope.

Section Htop.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Variable RESV : list (Z * Z).
  Hypothesis CHR : A_infwHRStmt.inflate_HR_stmtA AI RESV.
  Hypothesis CHS : A_infwHSStmt.inflate_HS_stmtA AI RESV.
  Hypothesis CHW : A_infwHWStmt.inflate_HW_stmtA AI RESV.

  Theorem inflate_H_okA : A_infwHStmt.inflate_H_stmtA AI RESV.
  Proof.
    unfold A_infwHStmt.inflate_H_stmtA. intros.
    destruct (Z.eq_dec (is_mode ist) SYNC) as [YS|NS].
    - eapply CHS; eassumption.
    - destruct (snd (HarnessFacts.inflate_p ivar_16 None ist (mkZCall inb out_cap z) flush)) eqn:EA.
      + eapply CHW; try eassumption. rewrite EA. discriminate.
      + eapply CHR; eassumption.
  Qed.
End Htop.
