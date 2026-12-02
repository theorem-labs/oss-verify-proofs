(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzDpostSeqP RMalloc_iface RMallocRep GzZrC0
  GzZrC1 GzZrC1b GzZrC9a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzRpresLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.

Section Push.
  Context {rc : runConstT}.

  Lemma rc_pre_push112 : forall (Dr Tr : Z) (m0 m1 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block)
      (ra ra1 sp tp : word) (fc0 : bv 32) (lo B : Z),
    GzZrC0.ZCPRE Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B -> 112 <= Dr -> 0 <= Tr -> bv_unsigned ra1 mod 2 = 0 ->
    Frame.munch [(bv_unsigned sp - 112, bv_unsigned sp)] m0 m1 -> Frame.wmono PS m0 m1 -> mem_inv PS m1 ->
    stk PS m1 lo (bv_unsigned sp + -112) ->
    GzZrC0.ZCPRE (Dr - 112) 0 m1 st0 d0 LB LBL0 ra1 (Z_to_bv 64 (bv_unsigned sp + -112)) tp fc0 lo B.
  Proof.
    intros Dr Tr m0 m1 st0 d0 LB LBL0 ra ra1 sp tp fc0 lo B PRE HDr HTr Hra MU WM MI ST.
    pose proof PRE as [_ XP]. destruct XP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HT & _).
    assert (HT0 : DState.d_alloc_n d0 + 0 < 2^31) by (clear - HT HTr; lia).
    assert (HD0 : 0 <= Dr - 112) by (clear - HDr; lia).
    destruct (GzZrC1b.zcpre_mem Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B PRE) as (_ & _ & Hlo).
    pose proof (GzDpostSeqP.gz_call_pre_push PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_lbl_rel
                  GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP
                  GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rheap_frame GzCallConcP.gzc_rauxv_frame
                  GzCallConcP.gzc_sched_frame GzCallConcP.gzc_sched_below GzCallConcP.gzc_prelro_frame
                  GzRpresLawsP.gz_tls_belowP
                  Dr Tr (Dr - 112) 0 m0 m1 st0 d0 LB LBL0 ra ra1 sp tp fc0 (bv_unsigned sp + -112) lo B PRE HD0
                  ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(replace (bv_unsigned sp - (bv_unsigned sp + -112)) with 112 by lia; reflexivity)
                  ltac:(lia) Hra MU WM MI ST) as P1.
    exact (GzZrC9a.zpre_next (Dr - 112) 0 (Dr - 112) 0 m1 st0 d0 LB LBL0 ra1 ra1 _ tp fc0 lo B (fun _ => False) st0 d0
             m1 LBL0 fc0 P1
             (GzZrC1b.cpost_refl (Dr - 112) 0 m1 st0 d0 LB LBL0 ra1 _ tp fc0 lo B (fun _ => False) P1 HD0)
             (fun a H => False_ind _ H) (Z.le_refl (Dr - 112)) Hra eq_refl eq_refl (Z.le_refl _) HT0).
  Qed.
End Push.
