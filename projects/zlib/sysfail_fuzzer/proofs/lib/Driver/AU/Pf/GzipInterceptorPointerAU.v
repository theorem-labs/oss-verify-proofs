(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Step Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg GzCallAU GzCallInstSAU SchedRepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require GzipPinAU.
Local Open Scope Z_scope.
Local Notation img := DAUSImg.psegsAUS.
Local Notation slot := AddrAUS.d__ZN14__interception13real_strerrorE.
Definition pointer := GzipPinAU.pointer.
Definition byte_at a := slot <= a < slot + 8.

Section Laws.
Context {rc : runConstT}.
Local Notation AI := (@AInstanceFSAU.AI_SA rc).
Lemma slot_range a : byte_at a -> ABase.in_ranges (AMalloc_iface.aci AI) a.
Proof. intros inside. rewrite AInstanceFSAU.AI_SA_aci. eapply GlobalShadowAU.covb_in_ranges; [exact inside|vm_compute; reflexivity]. Qed.
Lemma client blocks sp a : byte_at a -> AMalloc_iface.aclient_addr (AMalloc_iface.aci AI) blocks sp a.
Proof. intros at_slot. right; left. now apply slot_range. Qed.

Lemma across_call (alloc : AMalloc_iface.AMallocIface) blocks sp X m m' :
  (forall a, byte_at a -> AMalloc_iface.aclient_addr (AMalloc_iface.aci alloc) blocks sp a) ->
  pointer m -> GzCallInstSAU.gzc_apresA alloc blocks sp X m m' -> (forall a, byte_at a -> ~ X a) -> pointer m'.
Proof.
  intros access initial frame outside. eapply (DrvAgree.rw_cells_magree img byte_at m m'); [|exact initial|].
  - intros a range slot_byte. exact (frame a range (access a slot_byte) (outside a slot_byte)).
  - intros a range. exact range.
Qed.
Lemma across_stack m m' lo sp : pointer m -> ATOP <= lo -> GzCallAU.gz_stk_chgA img lo sp m m' -> pointer m'.
Proof.
  intros old floor [writable changed]. eapply (DrvAgree.rw_cells_magree img byte_at m m'); [|exact old|].
  - intros a range inside. split; [|apply writable]. apply changed. rewrite wa_unsigned by lia.
    pose proof (@ATOP_lo rc). unfold byte_at in inside. lia.
  - intros a range. exact range.
Qed.
Lemma heap_outside (alloc : AMalloc_iface.AMallocIface) L R st blocks m b a :
  AMalloc_iface.AHEAP alloc L R st blocks m -> In b blocks -> ABase.ab_addr b <= a < ABase.ab_addr b + ABase.ab_size b -> ~ byte_at a.
Proof.
  intros heap member inside overlap. pose proof (AMalloc_iface.AI_block_bounds alloc _ _ _ _ _ _ heap member) as (lower & _).
  unfold ABase.AIMG_HI,byte_at in *. lia.
Qed.
Lemma controls a : byte_at a -> ~ GzCallAU.gz_xsysA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA
      GzCallInstSAU.gzc_sys_fpA (Z_to_bv 64 GzCallInstSAU.gzc_RATPA) a.
Proof.
  intros inside [sys|[errno|sched]]; unfold byte_at in inside.
  - change (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent <= a < TrampSysStmt.SYS_END AddrAUS.d_fabsent) in sys.
    let l := eval vm_compute in (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent) in
    let h := eval vm_compute in (TrampSysStmt.SYS_END AddrAUS.d_fabsent) in change (l <= a < h) in sys. lia.
  - let l := eval vm_compute in (GzCallInstSAU.gzc_errno_addrA (Z_to_bv 64 GzCallInstSAU.gzc_RATPA)) in
    change (l <= a < l+4) in errno. lia.
  - unfold SchedRepSAU.sched_fpSAU,DAUSImg.PAEF_BLOCK,DAUSImg.PAEF_EXT in sched. lia.
Qed.
End Laws.
