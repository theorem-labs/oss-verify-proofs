(*                      (                     ;                  ,                                    ): D17b/DUA/Tr2/Zi/
   A_infwTop.v = the r2 ASan edition of         (     )                         (replay-free by grep -c), made by           's
                 (relabel log: -) +              ({'from': 6, 'qual': 1});                 none. BYTECMP: inflate's ASan code is
   RELOC-UB vs 11-15, "carries by sym+off". No statement or proof line changed. The 11-15 header follows. *)
(* g-residue (inflate() G6, the case split,           ): inflate_stmtA (A_infwStmt r5) from its four cases, which
   cover every call: the header layer (hp <> 0, A_infwHStmt), and at hp = 0 a SYNC entry (case S, A_infwSStmt), a
   call that asks a window (cases G / D, A_infwWStmt) and a call that asks none (case R, A_infwRStmt). Cases R and S
   are proved (A_infwRtop.inflate_R_ok, A_infwStop.inflate_S_ok); W and H are Section hypotheses here. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface InflateState HarnessFacts.
Import -(notations) ZIface InflateState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwStmt A_infwRStmt A_infwSStmt A_infwWStmt A_infwHStmt.
Open Scope Z_scope.

Section Top.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable RESV : list (Z * Z).
  Hypothesis CR : A_infwRStmt.inflate_R_stmtA AI RESV.
  Hypothesis CS : A_infwSStmt.inflate_S_stmtA AI RESV.
  Hypothesis CW : A_infwWStmt.inflate_W_stmtA AI RESV.
  Hypothesis CH : A_infwHStmt.inflate_H_stmtA AI RESV.

  Theorem inflate_okA : A_infwStmt.inflate_stmtA AI RESV.
  Proof.
    unfold A_infwStmt.inflate_stmtA. intros.
    destruct (Z.eq_dec hp 0) as [HP0|HP0].
    - destruct (Z.eq_dec (is_mode ist) SYNC) as [YS|NS].
      + eapply CS; eassumption.
      + destruct (snd (HarnessFacts.inflate_p ivar_16 None ist (mkZCall inb out_cap z) flush)) eqn:EA.
        * eapply CW; try eassumption. rewrite EA. discriminate.
        * eapply CR; eassumption.
    - eapply CH; eassumption.
  Qed.
End Top.
