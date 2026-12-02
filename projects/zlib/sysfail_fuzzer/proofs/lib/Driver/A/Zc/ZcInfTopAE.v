(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState HarnessFacts.
Import -(notations) ZIface InflateState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require UncompressInflateStmtAE ZcInfRStmtAE ZcInfSStmtAE ZcInfWStmtAE.
Open Scope Z_scope.

Section ZTop.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Variable RESV : list (Z * Z).
  Hypothesis CR : ZcInfRStmtAE.inflate_R_stmtZA AI RESV.
  Hypothesis CS : ZcInfSStmtAE.inflate_S_stmtZA AI RESV.
  Hypothesis CW : ZcInfWStmtAE.inflate_W_stmtZA AI RESV.

  Theorem inflate_zc_okA : UncompressInflateStmtAE.inflate_zcA AI RESV.
  Proof.
    unfold UncompressInflateStmtAE.inflate_zcA. intros.
    destruct (Z.eq_dec (is_mode ist) SYNC) as [YS|NS].
    - eapply CS; eassumption.
    - destruct (snd (HarnessFacts.inflate_p ivar_16 None ist (mkZCall inb out_cap z) flush)) eqn:EA.
      + eapply CW; try eassumption. rewrite EA. discriminate.
      + eapply CR; eassumption.
  Qed.
End ZTop.
