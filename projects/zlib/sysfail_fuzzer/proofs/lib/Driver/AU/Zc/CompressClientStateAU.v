(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcLogC2D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcHkStmtAE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require CompressClientShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
Import ListNotations.
Local Open Scope Z_scope.
Module AM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.

Lemma compress_errno d cap bytes level ev :
  ZcHkStmtAE.d2z_errnoA level ZIface.MAX_WBITS ZIface.DEF_MEM_LEVEL ZIface.Z_DEFAULT_STRATEGY
    (DState.sd_blocks d []) ev =
  (if ZHooksS.has_deny (ZHooksSFacts.zlog ZHooksD.req_zc ZHooksD.G0 (fun hk => Deflate.compress2_m hk cap bytes level) d)
   then Z_to_bv 64 12 else ev).
Proof.
  unfold ZcHkStmtAE.d2z_errnoA. rewrite ZcLogC2D.zlc2_compress2_den, ZcLogC2D.zlc2_zlogD_sdb. reflexivity.
Qed.

Section Marked.
  Context {rc : runConstT}.
  Variables (AI : AM.AMallocIface) (marked : (word -> option byte) -> AM.AMallocIface).
  Hypothesis same_clients : forall entry, AM.aci (marked entry) = AM.aci AI.
  Hypothesis heap_contract : forall entry L R st bs m,
    AM.AHEAP (marked entry) L R st bs m <-> AM.AHEAP AI L R st bs m /\ CompressClientShadowAU.keep entry m.

  Lemma return_state entry ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      L rng d s lb lbl fk lo pv m level wb ml strategy errv fr result s' rng' ms' :
    ZcHkStmtAE.d2z_postA_e (marked entry) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      L rng d s lb lbl fk lo pv m level wb ml strategy errv fr result s' rng' ms' ->
    ZcHkStmtAE.d2z_postA_e AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      L rng d s lb lbl fk lo pv m level wb ml strategy errv fr result s' rng' ms' /\
    CompressClientShadowAU.keep entry (ms_mem ms').
  Proof.
    destruct result as [[os zr] d']. unfold ZcHkStmtAE.d2z_postA_e.
    intros (footprint & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6
       & fc & m' & nb & nl & -> & frm & dstate & ticks & ids & unique & blocks & heap & rest).
    apply heap_contract in heap as [heap shadow]. rewrite same_clients in rest.
    split; [|exact shadow]. split; [exact footprint|].
    exists t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fc,m',nb,nl.
    do 8 (split; [first [reflexivity | assumption]|]). exact rest.
  Qed.
End Marked.
