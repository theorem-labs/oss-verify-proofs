(* mmap-port (A-RT, handle_no_return,           ;          's rulings        and       ): the thread state
   __asan_handle_no_return reads beyond the heap representation, and the heap predicate after it.
   - thread_hnrA: AsanThread::fake_stack_ (T + 72, T = al_t L) is 0 before the first fake frame exists and the fake
     region afterwards. (T's stack_top_ / stack_bottom_, T + 40 and the TSD chain are AHEAP_P's: ARep.athread,
     arep_rt.)
   - AHEAP_P_ngc: AHEAP_P's memory with FakeStack::needs_gc_ (al_fake L + 96) set to 1, which HandleNoReturn stores.
     AFAKE pins that byte to 0, so after the exit call the heap predicate is this variant; nothing after the exit call
     needs stack_malloc (                ). *)
(*                     (claim                  ; r2 ASan pin         ):         D17b/D6A/ThreadA through relabel_a1 +
   repath_a1 (no           pass; no literal in the text: hex 0, dec 0). NO change: the two definitions read AHEAP_P
   (AsanW.AHeapP), AHI (AsanW.AInstance) and ABase's al_t / al_fake, all by name. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Cells RunConst Mem Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AImg ABase AHeapP AInstance.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.

Definition thread_hnrA (L : alayout) (m : amem) (fs : Z) : Prop :=
  rw_cells asegs m (al_t L + 72) [C8 (Z_to_bv 64 fs)] /\ (fs = 0 \/ fs = al_fake L).

Definition AHEAP_P_ngc (L : alayout) (RNG : footprint) (st : astate) (LB : list ablock) (m : amem) : Prop :=
  exists m0, AHEAP_P AHI L RNG st LB m0
    /\ (forall x, x <> wa (al_fake L + 96) -> m x = m0 x) /\ m (wa (al_fake L + 96)) = Some (Z_to_bv 8 1).

End CANSEC1.
