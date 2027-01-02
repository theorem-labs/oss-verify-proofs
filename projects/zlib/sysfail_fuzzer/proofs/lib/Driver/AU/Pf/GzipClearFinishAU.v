(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipInitialDispatchAU GzipTailCompleteAU GzipOutputWriteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteSAU ZliftTblA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL GzWrite_m GzErrorS StrError.
Local Open Scope Z_scope.

Section Site.
  Context {rc : runConstT}.
  Variable resv : list (Z*Z).

  Lemma clear D T : GzipOutputWriteAU.needed <= D -> GzOpenS.GZERROR_TICKS <= T ->
    GzipInitialDispatchAU.clear_site resv D T.
  Proof.
    intros fits ticks caller sp gp tp x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      L R LB bs FK lo B p st d g m0 fc0 m fc flush ext ja jb extra
      link t0 t1 t2 r8 r18 r19 r21 r26 r27 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F
      size direct finish flags pre pin handle source point slots.
    unfold GzWriteSAU.gz_comp_zAU.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftTblA.zliftS_eqrunA with (m1:=fun hk =>
      GzWrite_m.gz_comp_tail hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush).
    - symmetry. now apply GzCompModelL.comp_x_tail.
    - exact (GzipTailCompleteAU.from_test resv D T lo B p flush L R LB bs FK m0 st d g caller sp gp tp
        x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 fc0 fits flags pre pin handle ticks
        g d m fc ext ja jb extra link t0 t1 t2 r8 r18 r19 r21 r26 r27 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F
        size direct (eq_sym (ZliftSKitP.zexit_gs0 d)) source point slots).
  Qed.

  Lemma pending_budget D T : 1 <= T ->
    GzipInitialDispatchAU.pending_site resv D 1 -> GzipInitialDispatchAU.pending_site resv D T.
  Proof.
    intros limit pending caller sp gp tp x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      L R LB bs FK lo B p st d g m0 fc0 m fc flush ext ja jb extra
      link t0 t1 t2 r8 r18 r19 r21 r26 r27 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F
      size direct finish flags pre pin handle source point slots.
    apply (pending caller sp gp tp x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      L R LB bs FK lo B p st d g m0 fc0 m fc flush ext ja jb extra
      link t0 t1 t2 r8 r18 r19 r21 r26 r27 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F);
      try assumption.
    destruct pre as [physical (thread & align & even & frm & high & locale & sched & nonneg & budget & remaining)].
    assert (budget1 : DState.d_alloc_n d + 1 < 2^31) by (clear -budget limit; lia).
    exact (conj physical (conj thread (conj align (conj even (conj frm (conj high (conj locale
      (conj sched (conj nonneg (conj budget1 remaining)))))))))).
  Qed.
End Site.
