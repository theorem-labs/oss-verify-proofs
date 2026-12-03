(*                      (                     ; the     's piece FS_RTMS          , brief            ): the AU KIT
   D17b/DUAU/Tr2/D6A/RtMemsetArtA.v = the RELABEL (                                         11 path rewrites, 7 AddrA. -> AddrAU.,
   REVIEW lines 0) of             's placed ASan r2                                 (md5         , 0 replay lines), names kept
   (   ), no statement or proof changed. It gives the AU top's RTMS hypothesis from the heap interface alone:
   rtms_heapA : AHEAP AI L RNG st LB m -> Callee6a.rt_real_memset m, by AI_relro (DeflPremA.relro_noneA, which no placed AU lemma
   gave from AHEAPa) and AI_rtcells (ABase.artcells: the AU artcells' REAL(memcpy) / REAL(memset) pair at
   AddrAU.d__ZN14__interception11real_memcpyE, as the ASan one). The ASan headers follow. *)
(*                         (claim              , RTMS; RULING     names kept): r2 port of the 11-15        
   D17b/D6A/RtMemsetArtA.v (replay-free) to D17b/DUA/Tr2/D6A/RtMemsetArtA.v = relabel_a1 + repath_a1 (          's tools),
   statements and proofs unchanged (3 symbol + 0 relabels: REAL(memcpy)'s cell). r2's ABase.artcells keeps the pair
   REAL(memcpy) = memcpy, REAL(memset) = memset at AddrAU.d__ZN14__interception11real_memcpyE. *)
(* reloc14 4160d8fb8ab709675a73744a7adb8dc5 *)
(*              (          , the arm_machA instance;        's census row RTMS, 20 arms): the arms' Section law
     RTMS : forall L RNG st LB m, AHEAPa L RNG st LB m -> Callee6a.rt_real_memset m
   at ANY allocator instance, from the heap interface alone: AI_relro gives DeflPremA.relro_noneA (the .got slot's bytes
   are the ROM's, as in          's RtMemsetA), and AI_rtcells gives ABase.artcells, whose word pair at [a1115] is
   REAL(memcpy) = [a1115] and REAL(memset) = [a1115] (AddrAU.d__ZN14__interception11real_memsetE = [a1115],
   AddrAU.f_memset = [a1115]). RtStrlenA's reading of an artcells cell, at offset 8. NEW. *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec Mem Step RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AImg AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a DeflPremA.
Import ListNotations.
Local Open Scope Z_scope.

Lemma rt_real_memset_artA : forall m, DeflPremA.relro_noneA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells m ->
  Callee6a.rt_real_memset m.
Proof.
  intros m HR AC. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells in AC.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs with s6a_segs in AC.
  repeat match type of AC with _ /\ _ => let H := fresh "C" in destruct AC as [H AC] end.
  split.
  - (* the .got slot, in the RELRO page: the ROM's bytes (RtMemsetA.rt_real_memsetA's first half) *)
    unfold cell. rewrite (DeflPremA.relro_rdnA m) by (exact HR || (unfold ABase.ARELRO_LO, ABase.ARELRO_HI; lia)).
    (etransitivity; [vm_compute; reflexivity|]). f_equal.
    apply STower.bytes_eq_of_unsigned'. vm_compute. reflexivity.
  - (* REAL(memset): artcells' second word at [a1115] *)
    unfold cell. change (zw AddrAU.d__ZN14__interception11real_memsetE) with (wa (AddrAU.d__ZN14__interception11real_memcpyE + Z.of_nat 8)).
    rewrite <- ov_rdn.
    lazymatch goal with H : rw_cells _ _ AddrAU.d__ZN14__interception11real_memcpyE _ |- _ =>
      rewrite (rw_cells_readn s6a_segs m AddrAU.d__ZN14__interception11real_memcpyE _ 8 _ 8 H eq_refl eq_refl) end.
    cbn [Cells.cbytes].
    f_equal; try (apply STower.bytes_eq_of_unsigned'; vm_compute; reflexivity).
Qed.

Section RtmsHeap. Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Lemma rtms_heapA : forall L RNG st LB m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    Callee6a.rt_real_memset m.
  Proof.
    intros L RNG st LB m H. apply rt_real_memset_artA.
    - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro AI L RNG st LB m H).
    - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_rtcells AI L RNG st LB m H).
  Qed.
End RtmsHeap.
