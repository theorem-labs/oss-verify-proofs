(*                      (                     ): r2 port (ASan pin) of         D17b/DUA/Zc/ZcInfTopA.v (replay 0) by           's relabel_a1 + repath_a1; no hand rule. Names and statements are kept otherwise. *)
(* unit-d            (zc item 6, piece Z5, the split): ZcHkStmtIA.inflate_zcA (r3) from its three cases, which cover
   every call (inflate_zcA is head-less): a SYNC entry (case S,        's ZcInfSStmtA), a call the model's inflate_p
   answers with a window ask (case W, g-residue's ZcInfWStmtA) and one it answers with none (case R,        's
   ZcInfRStmtA). Each case statement is inflate_zcA's binders and premises word for word, then the case premise. The
   twin of g-residue's A_infwTop at hp = 0. The cases are Section hypotheses here. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface InflateState HarnessFacts.
Import -(notations) ZIface InflateState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcHkStmtIA ZcInfRStmtA ZcInfSStmtA ZcInfWStmtA.
Open Scope Z_scope.

Section ZTop.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable RESV : list (Z * Z).
  Hypothesis CR : ZcInfRStmtA.inflate_R_stmtZA AI RESV.
  Hypothesis CS : ZcInfSStmtA.inflate_S_stmtZA AI RESV.
  Hypothesis CW : ZcInfWStmtA.inflate_W_stmtZA AI RESV.

  Theorem inflate_zc_okA : ZcHkStmtIA.inflate_zcA AI RESV.
  Proof.
    unfold ZcHkStmtIA.inflate_zcA. intros.
    destruct (Z.eq_dec (is_mode ist) SYNC) as [YS|NS].
    - eapply CS; eassumption.
    - destruct (snd (HarnessFacts.inflate_p ivar_16 None ist (mkZCall inb out_cap z) flush)) eqn:EA.
      + eapply CW; try eassumption. rewrite EA. discriminate.
      + eapply CR; eassumption.
  Qed.
End ZTop.
