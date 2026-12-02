(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Step Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg GzCallAU GzCallInstSAU LocPin0SAU LocPin0InstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipInterceptorPointerAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation image := DAUSImg.psegsAUS.
Definition pin segs loc (m : mem) tp := GzCallAU.gz_locale_pinA segs loc m tp /\
  (ro_cells segs m (loc+40) [C8 (Z_to_bv 64 0)] /\ GzipInterceptorPointerAU.pointer m) /\ GzipPrintShadowAU.prefix_clean m.
Lemma zero_pin segs loc m tp : pin segs loc m tp -> LocPin0SAU.gz_locale_pin0A segs loc m tp.
Proof. intros [original [[zero ptr] _]]. exact (conj original zero). Qed.
Lemma make_pin segs loc m tp : LocPin0SAU.gz_locale_pin0A segs loc m tp -> GzipPrintShadowAU.prefix_clean m -> GzipInterceptorPointerAU.pointer m -> pin segs loc m tp.
Proof. intros [original zero] prefix pointer. exact (conj original (conj (conj zero pointer) prefix)). Qed.
Definition region loc tp y := GzCallAU.gz_locale_fpA loc tp y \/ GzipPrintShadowAU.prefix_byte y \/ GzipInterceptorPointerAU.byte_at y.
Section Laws.
Context {rc : runConstT}.
Definition call_law segs (apres : list ABase.ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop) thread loc :=
  forall blocks q X m m', pin segs loc m (Z_to_bv 64 thread) -> apres blocks q X m m' ->
    (forall a, region loc (Z_to_bv 64 thread) a -> ~ X a) -> pin segs loc m' (Z_to_bv 64 thread).
Definition stack_law segs thread loc :=
  forall (m m' : mem) lo sp, pin segs loc m (Z_to_bv 64 thread) -> ATOP <= lo ->
    GzCallAU.gz_stk_chgA segs lo sp m m' -> pin segs loc m' (Z_to_bv 64 thread).
Definition controls_law sched errno sys thread loc :=
  forall a, region loc (Z_to_bv 64 thread) a -> ~ GzCallAU.gz_xsysA sched errno sys (Z_to_bv 64 thread) a.
Definition heap_law (heap : ABase.alayout -> ExecF.footprint -> AsanCtrl.astate -> list ABase.ablock -> mem -> Prop) thread loc :=
  forall L R st blocks m b a, heap L R st blocks m -> In b blocks -> ABase.ab_addr b <= a < ABase.ab_addr b + ABase.ab_size b ->
    ~ region loc (Z_to_bv 64 thread) a.
Definition prefix_client (AI : AMalloc_iface.AMallocIface) := forall blocks q y, (GzipPrintShadowAU.prefix_byte y \/ GzipInterceptorPointerAU.byte_at y) ->
  AMalloc_iface.aclient_addr (AMalloc_iface.aci AI) blocks q y.

Lemma native_client : prefix_client (@AInstanceFSAU.AI_SA rc).
Proof. intros blocks q a [prefix|slot]; [exact (GzipPrintShadowAU.prefix_client blocks q a prefix)|exact (GzipInterceptorPointerAU.client blocks q a slot)]. Qed.
Lemma across_call (AI : AMalloc_iface.AMallocIface) thread loc :
  LocPin0InstSAU.GZA_LOCPIN0_APRES image (GzCallInstSAU.gzc_apresA AI) thread loc -> prefix_client AI ->
  call_law image (GzCallInstSAU.gzc_apresA AI) thread loc.
Proof.
  intros locale client blocks q X m m' pinned keep outside. apply make_pin.
  - apply (locale blocks q X m m' (zero_pin _ _ _ _ pinned) keep). intros y part. apply outside. now left.
  - eapply Shadow.unpoisoned_agree; [exact (proj2 (proj2 pinned))|]. intros y part.
    change (GzipPrintShadowAU.prefix_byte y) in part.
    exact (proj1 (keep y (proj1 (GzipPrintShadowAU.prefix_bounds y part)) (client blocks q y (or_introl part)) (outside _ (or_intror (or_introl part))))).
  - eapply GzipInterceptorPointerAU.across_call; [|exact (proj2 (proj1 (proj2 pinned)))|exact keep|].
    + intros a slot. apply client. now right.
    + intros a slot. apply outside. right. now right.
Qed.
Lemma across_stack thread loc :
  LocPin0InstSAU.GZA_LOCPIN0_FRAME image thread loc -> stack_law image thread loc.
Proof.
  intros locale m m' lo sp pinned floor ch. apply make_pin.
  - exact (locale _ _ _ _ (zero_pin _ _ _ _ pinned) floor ch).
  - exact (GzipPrintShadowAU.prefix_stack _ _ _ _ (proj2 (proj2 pinned)) floor ch).
  - exact (GzipInterceptorPointerAU.across_stack _ _ _ _ (proj2 (proj1 (proj2 pinned))) floor ch).
Qed.
Lemma outside_controls loc : GzCallAU.GZA_LOCPIN_XSYS GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA
   GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_RATPA loc ->
  controls_law GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_RATPA loc.
Proof. intros locale a [old|[prefix|ptr]]; [exact (locale a old)|exact (GzipPrintShadowAU.outside_controls _ prefix)|exact (GzipInterceptorPointerAU.controls _ ptr)]. Qed.
Lemma outside_heap (AI : AMalloc_iface.AMallocIface) thread loc :
  GzCallAU.GZA_AHEAP_OFF_LOCALE (AMalloc_iface.AHEAP AI) thread loc -> heap_law (AMalloc_iface.AHEAP AI) thread loc.
Proof.
  intros locale L R st blocks m b a heap live inside [old|[prefix|ptr]]; [exact (locale _ _ _ _ _ _ _ heap live inside old)| |exact (GzipInterceptorPointerAU.heap_outside AI _ _ _ _ _ _ _ heap live inside ptr)].
  destruct (GzipPrintShadowAU.prefix_bounds a prefix) as (_ & _ & band). unfold SHB,HIGHMEM_LO in band.
  destruct b as [[id|c] addr size]; change (addr <= a < addr+size) in inside.
  - pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ id addr size heap live) as (_ & (app & _) & _).
    unfold ABase.ablk,ABase.KLS,AsanEmbed.ASHOFF,Shadow.KHIGH in app. lia.
  - pose proof (proj2 (AMalloc_iface.AI_zone AI _ _ _ _ _ heap) c addr size live) as bounds.
    pose proof (AMalloc_iface.AI_fakez AI _ _ _ _ _ heap) as clear.
    unfold ABase.sclr,ABase.KLS,AsanEmbed.ASHOFF,Shadow.KHIGH in clear. lia.
Qed.
End Laws.
