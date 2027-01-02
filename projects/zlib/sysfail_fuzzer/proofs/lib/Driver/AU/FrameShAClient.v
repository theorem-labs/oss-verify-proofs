(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AImg AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameShA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section F. Context {rc : runConstT}.
   
  Lemma aclient_range_shadow : forall (CI : list (Z * Z)) LB lo k,
      ATOP <= lo -> 0 <= k -> lo + 8 * k <= 2^47 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_range CI LB (ATOP + 4096) (shad lo) k.
  Proof using.
    intros CI LB lo k H1 H2 H3.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_range,
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_app_range.
    right. right. left.
     
    assert (SD : forall a, shad a = a / 8 + ASHOFF) by (intros a; unfold shad; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; lia).
    rewrite SD.
    pose proof ATOP_al16 as A16. clear -H1 H2 H3 A16. change (2^47) with 140737488355328 in *.
    Z.div_mod_to_equations. lia.
  Qed.
End F.
