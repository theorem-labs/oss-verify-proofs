(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_infwTop.v (b5 (                ), seat of             ,           ), handed in in
                           NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* g-residue (inflate() G6, the case split,           ): inflate_stmtA (A_infwStmt r5) from its four cases, which
   cover every call: the header layer (hp <> 0, A_infwHStmt), and at hp = 0 a SYNC entry (case S, A_infwSStmt), a
   call that asks a window (cases G / D, A_infwWStmt) and a call that asks none (case R, A_infwRStmt). Cases R and S
   are proved (A_infwRtop.inflate_R_ok, A_infwStop.inflate_S_ok); W and H are Section hypotheses here. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState HarnessFacts.
Import -(notations) ZIface InflateState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwRStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwSStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwWStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHStmt.
Open Scope Z_scope.

Section Top.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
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
