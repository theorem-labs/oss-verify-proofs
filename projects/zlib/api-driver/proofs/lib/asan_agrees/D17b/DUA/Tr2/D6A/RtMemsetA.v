(*                        (          's              split, claim                    ; RULING    ): D17b/DUA/Tr2/D6A/RtMemsetA.v =
   the r2 ASan twin of the 11-15                      (       ), same lemma name and statement. Changes only: the imports to
   the r2 ASan vocabulary (D17b/DUA/Tr2/AsanW/ABase, D17b/DUA/Tr2/D6A/{Segs6a, Callee6a, RtCellsA, DeflPremA}). The r2
   RtCellsA.rt_cellsA keeps the 11-15 conjunct order (shbase_ok, uar_on, the UAR .got cell, rt_asan_mem with real_memset
   LAST, ...), so the 11-15 proof stands. The 11-15 header follows. *)
(*           (ASan layer, r0           ,                   question 3): the two cells __asan_set_shadow_* reads before it
   jumps to REAL(memset) (Callee6a.rt_real_memset), from what every arm already holds: the .got slot lies in the RELRO
   page (DeflPremA.relro_noneA, the heap interface's AI_relro), so its bytes are the ROM's; REAL(memset) itself is a
   conjunct of the layer's runtime cells (RtCellsA.rt_asan_mem, inside rt_cellsA). So the Section hypothesis RTMS that
   A_armexitA and           's frag_X take is discharged by [rt_real_memsetA]. *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a RtCellsA DeflPremA.
Local Open Scope Z_scope.

Section RtMemset. Context {rc : runConstT}.
  Lemma rt_real_memsetA : forall m, DeflPremA.relro_noneA m -> RtCellsA.rt_cellsA m -> Callee6a.rt_real_memset m.
  Proof.
    intros m HR (_ & _ & _ & (_ & _ & _ & RM) & _). split; [| exact RM].
    unfold cell. rewrite (DeflPremA.relro_rdnA m) by (exact HR || (unfold ABase.ARELRO_LO, ABase.ARELRO_HI; lia)).
    (etransitivity; [vm_compute; reflexivity|]). f_equal.
    apply STower.bytes_eq_of_unsigned'. vm_compute. reflexivity.
  Qed.
End RtMemset.
