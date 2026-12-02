(*                        (api r2         , ASAN+UBSAN pin         , lps         ),              D17b/DUAU/Tr2/D6A/RtMemsetA, ported
   from the 11-15 ASan+UBSan text D17b/Both/D6A/RtMemsetA.v (            unreplayed edition, md5                                 ) by                    
   module paths (                       path rule) and 0 image addresses relabelled to D17b/DUAU/AddrAU symbol +
   offset (the walked runtime functions are BYTECMP-equal to the 11-15 build). *)
(*           (ASan layer, r0           ,                   question 3): the two cells __asan_set_shadow_* reads before it
   jumps to REAL(memset) (Callee6a.rt_real_memset), from what every arm already holds: the .got slot lies in the RELRO
   page (DeflPremA.relro_noneA, the heap interface's AI_relro), so its bytes are the ROM's; REAL(memset) itself is a
   conjunct of the layer's runtime cells (RtCellsA.rt_asan_mem, inside rt_cellsA). So the Section hypothesis RTMS that
   A_armexitA and           's frag_X take is discharged by [rt_real_memsetA]. *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA.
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
