(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Frame Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA LocPin0InstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AciLocaleSA AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipPrintShadowA GzipRuntimePinA GlobalShadowA GzVprintfTopLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require CalleeSnp6a.
Local Open Scope Z_scope.
Module C := GzCallInstSA.
Local Notation wz := (Z_to_bv 64).
Local Notation loc := AciLocaleSA.LOCP_SA.
Local Notation tp := (wz C.gzc_RATPA).
Local Notation pin := (GzipRuntimePinA.pin psegsAS loc).
Definition globals m := C.gzc_glob_shzA m /\ pin m tp.
Section Skip.
Context {rc:runConstT}.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation heap := (AMalloc_iface.AHEAP AI).
Local Ltac concrete := first [exact AInstanceFSA.AI_SA_tp16|exact GlobalShadowA.gs_frame_AI_SA|
  exact GzVprintfTopLawsA.gzv_top_locpin_xsysA|solve [split;apply Z.leb_le;reflexivity]|
  solve [rewrite AInstanceFSA.AI_SA_aci;apply AciRowsSA.covb_ok;vm_compute;reflexivity]|
  apply Z.leb_le;reflexivity|reflexivity].

Lemma across_stores : GzCallA.GZA_GLOB_WR psegsAS heap globals.
Proof.
  intros L R st blocks m mx lo sp wrote [old pinned] hp floor top change mono disjoint.
  split.
  - eapply C.gzc_glob_wrA; eassumption.
  - apply GzipRuntimePinA.make_pin.
    + eapply (LocPin0InstSA.gzc_locpin0_wrA AI loc ltac:(split;apply Z.leb_le;reflexivity));
        first [exact (GzipRuntimePinA.zero_pin _ _ _ _ pinned)|eassumption].
    + eapply Shadow.unpoisoned_agree;[exact (proj2 (proj2 pinned))|].
      intros a byte_. change (GzipPrintShadowA.prefix_byte a) in byte_.
      pose proof (GzipPrintShadowA.prefix_bounds _ byte_) as (range & _ & band).
      apply change;rewrite wa_unsigned by lia. apply (C.gzc_wr_outside AI L R st blocks m lo sp wrote hp floor disjoint).
      right;right;exists (8*(a-AsanEmbed.ASHOFF)). change (AsanEmbed.shad CalleeSnp6a.A6A_PFX<=a<=AsanEmbed.shad (CalleeSnp6a.A6A_PFX+8)) in byte_.
      unfold AsanEmbed.shad,AsanEmbed.ASHOFF,CalleeSnp6a.A6A_PFX in *;rewrite !Z.shiftr_div_pow2 in * by lia;
        change (2^3) with 8 in *;Z.div_mod_to_equations;lia.
Qed.

Lemma across_call blocks q X m mx :
  pin m tp -> C.gzc_apresA AI blocks q (fun a=>X a \/ GzCallA.gz_xsysA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA tp a) m mx ->
  (forall a,GzipRuntimePinA.region loc tp a -> ~X a) -> pin mx tp.
Proof.
  intros pinned edits outside. eapply (GzipRuntimePinA.across_call AI C.gzc_RATPA loc).
  - eapply LocPin0InstSA.gzc_locpin0_apresA;concrete.
  - exact GzipPrintShadowA.prefix_client.
  - exact pinned.
  - exact edits.
  - intros a region [hit|sys].
    + exact (outside _ region hit).
    + exact ((GzipRuntimePinA.outside_controls loc GzVprintfTopLawsA.gzv_top_locpin_xsysA) a region sys).
Qed.

Lemma excludes_heap L R st blocks m k a :
  heap L R st blocks m -> In k blocks -> ABase.ab_addr k<=a<ABase.ab_addr k+ABase.ab_size k ->
  ~GzipRuntimePinA.region loc tp a.
Proof. eapply GzipRuntimePinA.outside_heap. eapply C.gzc_aheap_off_localeA;concrete. Qed.
End Skip.
