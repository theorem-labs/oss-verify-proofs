(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipTableInputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadPlace.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState HarnessFacts.
Import -(notations) ZIface InflateState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipFreshStatement. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipFreshZcInfRStmtAE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipFreshZcInfSStmtAE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipFreshZcInfWStmtAE.
Open Scope Z_scope.

Section ZTop.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Variable RESV : list (Z * Z).
  Hypothesis CR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.GzipFreshZcInfRStmtAE.inflate_R_stmtZA AI RESV.
  Hypothesis CS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.GzipFreshZcInfSStmtAE.inflate_S_stmtZA AI RESV.
  Hypothesis CW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.GzipFreshZcInfWStmtAE.inflate_W_stmtZA AI RESV.

  Theorem inflate_zc_okA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.GzipFreshStatement.inflate_zcA AI RESV.
  Proof.
    unfold GzipFreshStatement.inflate_zcA. intros.
    destruct (Z.eq_dec (is_mode ist) SYNC) as [YS|NS].
    - eapply CS; eassumption.
    - destruct (snd (HarnessFacts.inflate_p ivar_16 None ist (mkZCall inb out_cap z) flush)) eqn:EA.
      + eapply CW; try eassumption. rewrite EA. discriminate.
      + eapply CR; eassumption.
  Qed.
End ZTop.
