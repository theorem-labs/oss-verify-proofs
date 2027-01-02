(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec Mem Step RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AImg AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a DeflPremA.
Import ListNotations.
Local Open Scope Z_scope.

Lemma rt_real_memset_artA : forall m, DeflPremA.relro_noneA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.artcells m ->
  Callee6a.rt_real_memset m.
Proof.
  intros m HR AC. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.artcells in AC.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs with s6a_segs in AC.
  repeat match type of AC with _ /\ _ => let H := fresh "C" in destruct AC as [H AC] end.
  split.
  -
    unfold cell. rewrite (DeflPremA.relro_rdnA m) by (exact HR || (unfold ABase.ARELRO_LO, ABase.ARELRO_HI; lia)).
    (etransitivity; [vm_compute; reflexivity|]). f_equal.
    apply STower.bytes_eq_of_unsigned'. vm_compute. reflexivity.
  -
    unfold cell. change (zw AddrAUS.d__ZN14__interception11real_memsetE) with (wa (AddrAUS.d__ZN14__interception11real_memcpyE + Z.of_nat 8)).
    rewrite <- ov_rdn.
    lazymatch goal with H : rw_cells _ _ AddrAUS.d__ZN14__interception11real_memcpyE _ |- _ =>
      rewrite (rw_cells_readn s6a_segs m AddrAUS.d__ZN14__interception11real_memcpyE _ 8 _ 8 H eq_refl eq_refl) end.
    cbn [Cells.cbytes].
    f_equal; try (apply STower.bytes_eq_of_unsigned'; vm_compute; reflexivity).
Qed.

Section RtmsHeap. Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Lemma rtms_heapA : forall L RNG st LB m, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    Callee6a.rt_real_memset m.
  Proof.
    intros L RNG st LB m H. apply rt_real_memset_artA.
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_relro AI L RNG st LB m H).
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_rtcells AI L RNG st LB m H).
  Qed.
End RtmsHeap.
