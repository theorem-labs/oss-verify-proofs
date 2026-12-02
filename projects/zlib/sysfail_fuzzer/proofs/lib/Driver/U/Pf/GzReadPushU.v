(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadLoopInvU GzReadCallKitU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.

Section PushU.
  Context {rc : runConstT}.

  Lemma rc_pre_push80 : forall (Dr Tr : Z) (m0 m1 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block)
      (ra ra1 sp tp : word) (fc0 : bv 32) (lo B : Z),
    @GzReadLoopInvU.ZCPREU rc Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B -> 80 <= Dr -> 0 <= Tr -> bv_unsigned ra1 mod 2 = 0 ->
    Frame.munch [(bv_unsigned sp - 80, bv_unsigned sp)] m0 m1 -> Frame.wmono PS m0 m1 -> mem_inv PS m1 ->
    stk PS m1 lo (bv_unsigned sp + -80) ->
    @GzReadLoopInvU.ZCPREU rc (Dr - 80) 0 m1 st0 d0 LB LBL0 ra1 (Z_to_bv 64 (bv_unsigned sp + -80)) tp fc0 lo B.
  Proof using.
    intros Dr Tr m0 m1 st0 d0 LB LBL0 ra ra1 sp tp fc0 lo B PRE HDr HTr Hra MU WM MI ST.
    pose proof PRE as [_ XP]. destruct XP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HT & _).
    assert (HT0 : DState.d_alloc_n d0 + 0 < 2^31) by (clear - HT HTr; lia).
    exact (GzReadCallKitU.zpre_pushU Dr Tr (Dr - 80) 0 m0 m1 st0 d0 LB LBL0 ra ra1 sp tp fc0 lo B PRE
             ltac:(lia) ltac:(lia) HTr HT0 Hra MU WM MI ST).
  Qed.
End PushU.
