(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompStaticOutputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputLayoutA GzipOutputCtxA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputTableInputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadPlace.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState HarnessFacts.
Import -(notations) ZIface InflateState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require GzipUserStatement GzipUserZcInfRStmtAE GzipUserZcInfSStmtAE GzipUserZcInfWStmtAE.
Open Scope Z_scope.

Section ZTop.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Variable RESV : list (Z * Z).
  Hypothesis CR : GzipUserZcInfRStmtAE.inflate_R_stmtZA AI RESV.
  Hypothesis CS : GzipUserZcInfSStmtAE.inflate_S_stmtZA AI RESV.
  Hypothesis CW : GzipUserZcInfWStmtAE.inflate_W_stmtZA AI RESV.

  Theorem inflate_zc_okA : GzipUserStatement.inflate_zcA AI RESV.
  Proof.
    unfold GzipUserStatement.inflate_zcA. intros.
    destruct (Z.eq_dec (is_mode ist) SYNC) as [YS|NS].
    - eapply CS; eassumption.
    - destruct (snd (HarnessFacts.inflate_p ivar_16 None ist (mkZCall inb out_cap z) flush)) eqn:EA.
      + eapply CW; try eassumption. rewrite EA. discriminate.
      + eapply CR; eassumption.
  Qed.
End ZTop.
