(*                      (             ): row-local facts of AU arm 1 (OP_COMPRESS). [dcfg_heapA] (                    ONE row-local
   lemma, no Section hypothesis): the deflate config premise of Zc/ZcStmtA.compress_stmtA / compress2_stmtA, D6A/DeflPremA.dcfg_okA
   = relro_noneA /\ shz0 CFG_TBL_A 160, from the heap view alone: the first half is the allocator interface's field
                                (as the placed note site            uses it), the second                                  
   Symbol plus offset only. *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA GlobRelroHeapA.
Local Open Scope Z_scope.

Section LibAU01.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.

  Lemma dcfg_heapA : forall L RNG st LB m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.dcfg_okA m.
  Proof.
    intros L RNG st LB m H. split.
    - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ H).
    - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobRelroHeapA.cfg_shz_heapA AI _ _ _ _ _ H).
  Qed.
End LibAU01.
