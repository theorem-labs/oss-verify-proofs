(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPrepare Require Spec Plain.
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRepsC GzCallConcP GzWriteDS GzZrC0b GzZrC0d GzZrTopC.
Open Scope Z_scope.

Section GzZeroDBridgeP.
  Context {rc : runConstT}.

   
  Definition ZZERO_D : Prop :=
    @GzWriteDS.gz_zero_stmtD rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
      GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_bmap GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC.

   
  Lemma zero_link :
    GzZrC0b.zzero_at5 GzWriteDS.GZZERO_DEPTH_P GzWriteDS.GZZERO_TICKS_D ->
    GzipPrepare.Spec.contract GzipPrepare.Spec.Fill
      (GzipPrepare.Plain.image GzipPrepare.Spec.Fill).
  Proof. intro Run. exact (GzipPrepare.Plain.lift GzipPrepare.Spec.Fill Run). Qed.

  Lemma gz_zero_stmtD_of_at5 :
    GzZrC0b.zzero_at5 GzWriteDS.GZZERO_DEPTH_P GzWriteDS.GZZERO_TICKS_D -> ZZERO_D.
  Proof. intro H. exact (GzipPrepare.Plain.lower GzipPrepare.Spec.Fill (zero_link H)). Qed.

   
  Theorem gz_zero_stmtD_at : forall (Dc Di Ti : Z),
    GzZrC0b.zcomp_at5 Dc GzWriteDS.GZCOMP_TICKS_D -> GzZrC0b.zinit_at5 Di Ti -> GzZrC0d.F2G8_stmt ->
    (forall g, gz_wok g -> 8 <= gz_want g) ->
    0 <= Dc -> Dc + 48 <= GzWriteDS.GZZERO_DEPTH_P -> 0 <= Di -> Di + 48 <= GzWriteDS.GZZERO_DEPTH_P ->
    0 <= Ti <= GzWriteDS.GZZERO_TICKS_D ->
    ZZERO_D.
  Proof.
    intros Dc Di Ti HCOMP HINIT F2G8 WANT8 HDc0 HDc HDi0 HDi HTi.
    apply gz_zero_stmtD_of_at5.
    destruct GzWriteDS.depths_values_P as (_ & _ & _ & _ & EZ & _).
    destruct GzWriteDS.ticks_values_D as (ET & _).
    assert (ETc : GzWriteDS.GZCOMP_TICKS_D = 8) by reflexivity.
    apply (GzZrTopC.gz_zero_at_c _ _ Dc GzWriteDS.GZCOMP_TICKS_D Di Ti HCOMP HINIT F2G8 WANT8).
    rewrite EZ, ET, ETc in *. lia.
  Qed.
End GzZeroDBridgeP.
