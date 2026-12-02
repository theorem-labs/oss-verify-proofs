(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateInvCall.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU DAUSImg StackA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressInflateStmtAE GzInflCallSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipInflateLiftAU.
Local Open Scope Z_scope.
Module Native := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.UncompressInflateStmtAE.
Module Gzip := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.GzInflCallSAU.
Module Lift := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipInflateLiftAU.
Local Notation rep := GzRepsCAU.gz_infrepCA.

Theorem post {rc : runConstT} AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R
    entry s LB LBL FK HA lo pv inp outp cap bytes ist m value returned s' R' ms' :
  Native.INFZ_STACK_A <= bv_unsigned sp < 2^47 ->
  Native.infz_postA AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R entry s LB LBL FK HA
    lo pv inp outp cap bytes ist m (Z_to_bv 64 (DslZlibS.zt_errno (d_t entry))) (value, returned) s' R' ms' ->
  InflateInvCall.UI (fst (fst value)) -> 0 <= ZIface.zr_consumed (snd (fst value)) ->
  Gzip.gzi_postAU AI rep Native.INFZ_STACK_A ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R entry s LB LBL FK
    lo pv inp outp cap bytes ist m (value, Lift.set_errno entry returned) s' R' ms'.
Proof.
  destruct value as [[ist' zr] header]. intros stack (growth & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 &
    t3 & t4 & t5 & t6 & FR & fc & m' & nb & NL & machine & frm & shape & count & ids & unique & related & heap & so &
    cells & mem & rt & errcell & stk & shstk & frame & rc_bound & perm & represented & cursors & output & consumed &
    count_out & valid & car & head) ui lower.
  split; [exact growth|]. exists t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,FR,fc,m',nb,NL.
  assert (target : d_t returned = d_t entry) by exact (f_equal (@d_t _ _ _) shape).
  assert (counter : d_alloc_n (Lift.set_errno entry returned) = d_alloc_n returned).
  { unfold Lift.set_errno. destruct (Lift.denied entry returned); reflexivity. }
  split; [exact machine|]. split; [exact frm|]. split.
  { unfold Lift.set_errno. destruct (Lift.denied entry returned) eqn:D.
    - rewrite target. now rewrite shape at 1.
    - assert (same : forall t, DslZlibS.zt_set_errno t (DslZlibS.zt_errno t) = t) by (intros []; reflexivity).
      rewrite target, same. rewrite shape at 1. destruct entry; reflexivity. }
  split.
  { unfold Lift.set_errno. destruct (Lift.denied entry returned); [right; reflexivity|left; now rewrite target]. }
  rewrite counter. split; [exact count|]. split; [exact ids|]. split; [exact unique|].
  split; [exact related|]. split; [exact heap|]. split; [exact so|]. split.
  { unfold Lift.set_errno. destruct (Lift.denied entry returned); exact cells. }
  split; [exact mem|]. split; [exact rt|]. split.
  { unfold Lift.set_errno, Lift.denied. destruct (d_alloc_n returned =? d_alloc_n entry) eqn:N.
    - rewrite target. exact errcell.
    - destruct (DslState.aef_bit _ _ _); [exact errcell|rewrite target; exact errcell]. }
  split; [exact stk|]. split.
  { first [exact shstk |
    change Native.INFZ_STACK_A with 17152 in stack, shstk;
    change (ShadowA.shz0 DAUSImg.psegsAUS m' (bv_unsigned sp - 17056) 17056);
    unfold StackA.stk_shz0 in shstk; eapply ShadowKitA.shz0_sub; [| | | | |exact shstk]; lia]. }
  split; [exact frame|].
  split; [exact rc_bound|]. split; [exact perm|]. split; [exists HA; exact represented|].
  split; [exact cursors|]. split; [exact output|]. split; [exact (conj lower (proj2 consumed))|].
  split; [exact count_out|]. split; [exact valid|]. split; [exact car|]. exact (conj head ui).
Qed.
