(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipInterceptorPointerAU.
 
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Frame Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU LocPin0InstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AciLocaleSAU AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintShadowAU GzipRuntimePinAU GlobalShadowAU GzLocpinXsysTopAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeSnp6a.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Local Notation wz := (Z_to_bv 64).
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation tp := (wz C.gzc_RATPA).
Local Notation pin := (GzipRuntimePinAU.pin psegsAUS loc).
Definition globals m := C.gzc_glob_shzA m /\ pin m tp.
Section Skip.
Context {rc:runConstT}.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (AMalloc_iface.AHEAP AI).
Local Ltac concrete := first [exact GlobalShadowAU.gs_frame_AI_SA|
  exact GzLocpinXsysTopAU.gzv_top_locpin_xsysAU|solve [split;apply Z.leb_le;reflexivity]|
  solve [rewrite AInstanceFSAU.AI_SA_aci;apply GlobalShadowAU.covb_ok;vm_compute;reflexivity]|
  apply Z.leb_le;reflexivity|reflexivity].

Lemma across_stores : GzCallAU.GZA_GLOB_WR psegsAUS heap globals.
Proof.
  intros L R st blocks m mx lo sp wrote [old pinned] hp floor top change mono disjoint.
  split.
  - eapply C.gzc_glob_wrA; eassumption.
  - apply GzipRuntimePinAU.make_pin.
    + eapply (LocPin0InstSAU.gzc_locpin0_wrA AI loc ltac:(split;apply Z.leb_le;reflexivity));
        first [exact (GzipRuntimePinAU.zero_pin _ _ _ _ pinned)|eassumption].
    + eapply Shadow.unpoisoned_agree;[exact (proj2 (proj2 pinned))|].
      intros a byte_. change (GzipPrintShadowAU.prefix_byte a) in byte_.
      pose proof (GzipPrintShadowAU.prefix_bounds _ byte_) as (range & _ & band).
      apply change;rewrite wa_unsigned by lia. apply (C.gzc_wr_outside AI L R st blocks m lo sp wrote hp floor disjoint).
      right;right;exists (8*(a-AsanEmbed.ASHOFF)). change (AsanEmbed.shad CalleeSnp6a.A6A_PFX<=a<=AsanEmbed.shad (CalleeSnp6a.A6A_PFX+8)) in byte_.
      unfold AsanEmbed.shad,AsanEmbed.ASHOFF,CalleeSnp6a.A6A_PFX in *;rewrite !Z.shiftr_div_pow2 in * by lia;
        change (2^3) with 8 in *;Z.div_mod_to_equations;lia.
    + eapply (DrvAgree.rw_cells_magree psegsAUS (C.gzc_safeA sp) m mx).
      * exact (C.gzc_wr_magree AI L R st blocks m mx lo sp wrote hp floor disjoint change mono).
      * exact (proj2 (proj1 (proj2 pinned))).
      * intros a inside. left. change (AddrAUS.d__ZN14__interception13real_strerrorE<=a<AddrAUS.d__ZN14__interception13real_strerrorE+8) in inside.
        unfold ABase.AIMG_HI. lia.
Qed.

Lemma across_call blocks q X m mx :
  pin m tp -> C.gzc_apresA AI blocks q (fun a=>X a \/ GzCallAU.gz_xsysA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA tp a) m mx ->
  (forall a,GzipRuntimePinAU.region loc tp a -> ~X a) -> pin mx tp.
Proof.
  intros pinned edits outside. eapply (GzipRuntimePinAU.across_call AI C.gzc_RATPA loc).
  - eapply LocPin0InstSAU.gzc_locpin0_apresA;concrete.
  - exact GzipRuntimePinAU.native_client.
  - exact pinned.
  - exact edits.
  - intros a region [hit|sys].
    + exact (outside _ region hit).
    + exact ((GzipRuntimePinAU.outside_controls loc GzLocpinXsysTopAU.gzv_top_locpin_xsysAU) a region sys).
Qed.

Lemma excludes_heap L R st blocks m k a :
  heap L R st blocks m -> In k blocks -> ABase.ab_addr k<=a<ABase.ab_addr k+ABase.ab_size k ->
  ~GzipRuntimePinAU.region loc tp a.
Proof. eapply GzipRuntimePinAU.outside_heap. eapply C.gzc_aheap_off_localeA;concrete. Qed.
End Skip.
