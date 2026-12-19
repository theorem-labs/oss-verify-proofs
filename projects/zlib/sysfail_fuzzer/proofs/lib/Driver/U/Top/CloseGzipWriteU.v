(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPuts Require Spec Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPutc Require Spec Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipFwrite Require Spec Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipWrite Require Spec Ubsan.
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWritePf GzWriteRunPf DeflMuFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsFactsS44_58.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzWriteDSU RHeapTailU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres GzRclientSplitU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require G_put_fwCU G_putc_CU G_put_psCU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require strlen_spec_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import GzipLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require BindGzPut45U BindGzPut46U BindGzPut47U ClosedArmsU44 ClosedArmsU40Read.
Open Scope Z_scope.

Section Put.
Context {rc : runConstT}.
Hypothesis write : GzipWrite.Spec.contract (@GzipWrite.Ubsan.image rc).

Local Ltac put_law strings := first [gzip_law | exact (GzipWrite.Ubsan.lower write)
    | exact DeflMuFuel.dloop_fuel | exact GzWritePf.gz_write_run_pb | exact GzWriteRunPf.gz_write_lfr
    | exact USpPres.rpres_refl | exact GzRclientSplitU.gz_rclient_splitU
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.strlen_spec_r2_proof.strlen_spec_r2
    | exact (ClosedArmsU40Read.error_U strings) | solve [apply Z.leb_le; vm_compute; reflexivity]].

Lemma fwrite_U : @BindGzPut45U.P_45_GZFWRITE rc.
Proof.
  intros F LA. eapply G_put_fwCU.gzfwrite_proofU with (GZERROR_STACK_S := GzWriteDSU.GZERROR_DEPTH_U);
    put_law (GzCallConcU.gzc_str_outU F LA).
Qed.
Definition fwrite_contract : forall F LA, GzipFwrite.Spec.contract (@GzipFwrite.Ubsan.image rc F LA) :=
  fun F LA => GzipFwrite.Ubsan.lift F LA (fwrite_U F LA).
Definition arm_45_U := @BindGzPut45U.arm_45_U rc fwrite_contract ZArmsFactsS44_58.put_fwrite_run.

Lemma putc_U : @BindGzPut46U.P_46_GZPUTC rc.
Proof.
  eapply G_putc_CU.gzputc_proofU with (GZERROR_STACK_S := GzWriteDSU.GZERROR_DEPTH_U)
    (str_out := fun _ _ => True) (rclientS := GzCallConcU.gzc_rclientU); put_law (fun _ _ : Z => True).
Qed.
Definition putc_contract : GzipPutc.Spec.contract (@GzipPutc.Ubsan.image rc) :=
  GzipPutc.Ubsan.lift (putc_U).
Definition arm_46_U := @BindGzPut46U.arm_46_U rc putc_contract ZArmsFactsS44_58.put_putc_run.

Lemma puts_U : @BindGzPut47U.P_47_GZPUTS rc.
Proof.
  intros F LA. eapply G_put_psCU.gzputs_proofU with (GZERROR_STACK_S := GzWriteDSU.GZERROR_DEPTH_U);
    try put_law (GzCallConcU.gzc_str_outU F LA).
  intros st blocks m b x heap present range.
  destruct (RHeapTailU.RHEAP_rd_upto8 st blocks m b x heap present range) as (bs & bytes & len & _).
  exists bs. split; assumption.
Qed.
Definition puts_contract : forall F LA, GzipPuts.Spec.contract (@GzipPuts.Ubsan.image rc F LA) :=
  fun F LA => GzipPuts.Ubsan.lift F LA (puts_U F LA).
Definition arm_47_U := @BindGzPut47U.arm_47_U rc puts_contract.
End Put.
