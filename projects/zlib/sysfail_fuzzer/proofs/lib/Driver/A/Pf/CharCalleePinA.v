(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame Cells Walk Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA AsanW.AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require CalleeSnp6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CharNestedRulesA CharNestedReadsA CharNativeMemoryA GzipRuntimePinA GzipPrintShadowA.
Import ListNotations.
Open Scope Z_scope.
Local Notation P:=CalleeSnp6a.A6A_PFX.
Local Notation loc:=AciLocaleSA.LOCP_SA.
Local Notation wz z:=(Z_to_bv 64 z).
Section Pin.
  Context {rc:runConstT}.
  Local Notation AI:=(@AInstanceFSA.AI_SA rc).
  Lemma preserve L R st blocks m mm lo sp top fake :
    let W:=CharNativeMemoryA.entered (ABase.al_fake L) lo sp top fake in
    AMalloc_iface.AHEAP AI L R st blocks m -> ATOP+4096<=lo ->
    CharNestedRulesA.gz_fk_okA top fake L lo sp W ->
    munch W m mm -> wmono psegsAS m mm ->
    GzipRuntimePinA.pin psegsAS loc m (wz ABase.ATP) ->
    GzipRuntimePinA.pin psegsAS loc mm (wz ABase.ATP).
  Proof.
    intros W HP LOW WR MU WM (PIN & ZERO & PREFIX).
    pose proof (CharNestedReadsA.gzv_fk_magreeA AI top fake L R st blocks m mm lo sp W HP LOW WR MU WM) as MG.
    assert (cells:forall a cs,0<=a -> a+Z.of_nat (cells_size cs)<=ABase.AIMG_HI ->
      ro_cells psegsAS m a cs -> ro_cells psegsAS mm a cs).
    { intros a cs low high [wf bytes]. split;[exact wf|]. eapply DrvAgree.bytes_at_magree;[exact MG|exact bytes|].
      intros x X. left. rewrite (cells_bytes_length _ wf) in X. lia. }
    apply GzipRuntimePinA.make_pin.
    - destruct PIN as (TP & LOC & PTR & (c & CAT) & ROM).
      split;[|eapply cells;[vm_compute;discriminate|vm_compute;discriminate|exact ZERO]].
      split;[exact TP|]. split;[exact LOC|]. split.
      + eapply cells;[vm_compute;discriminate|vm_compute;discriminate|exact PTR].
      + split;[exists c;eapply cells;[vm_compute;discriminate|vm_compute;discriminate|exact CAT]|exact ROM].
    - eapply Shadow.unpoisoned_agree;[exact PREFIX|]. intros y stripe.
      assert (SAFE:CharNestedReadsA.gzv_fk_safeA top fake sp y).
      { right;right. exists (8*(y-AsanEmbed.ASHOFF)). split;[left|symmetry;apply AMalloc_iface.shad_unshad].
      unfold P,CalleeSnp6a.A6A_PFX,AsanEmbed.shad,AsanEmbed.ASHOFF in stripe.
      unfold AsanEmbed.ASHOFF,ABase.AIMG_HI. rewrite !Z.shiftr_div_pow2 in stripe by lia. Z.div_mod_to_equations;lia. }
      exact (proj1 (MG y (proj1 (GzipPrintShadowA.prefix_bounds _ stripe)) SAFE)).
  Qed.
End Pin.
