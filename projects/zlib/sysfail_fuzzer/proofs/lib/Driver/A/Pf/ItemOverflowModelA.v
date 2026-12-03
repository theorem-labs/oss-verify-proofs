(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPut_m.
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzWrite_m GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunFacts GzRunNoWf GzWriteRunNoWf GzCompRunNoWf GzReadLfrS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPutRunPf GzRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
Import ListNotations.
Open Scope Z_scope.

Lemma gzwrite_len_run2 : forall (garb : Z -> Z -> Z) (g1 : gzst),
    (gz_err g1 = ZIface.Z_MEM_ERROR -> gz_msg g1 = GzNoMsg) -> GzPathS.gz_path_ok g1 ->
    GzRunNoWf.gz_runL_nowf (1 + 0) (1 + 0) garb
      (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g1 GzWrite_m.ZW_STREAM_ERROR (Some GzPut_m.MSG_SIZET))
                   (fun g2 => ZIface.sret (0, g2)))
      (gz_blks g1)
      (fun (r : Z * gzst) kept =>
         Permutation (gz_blks (snd r)) kept /\ fst r = 0
         /\ exists alloc, snd r = gz_error_m g1 GzWrite_m.ZW_STREAM_ERROR (Some GzPut_m.MSG_SIZET) alloc).
Proof.
  intros garb g1 HA HP.
  apply (GzRunNoWf.gz_runL_bind_nowf 1 1 0 0 garb
           (fun hk => GzErrorS.gz_error_h hk g1 GzWrite_m.ZW_STREAM_ERROR (Some GzPut_m.MSG_SIZET))
           (fun (g2 : gzst) (_ : ZHooksS.gzhooks ZHooksS.zgS) => ZIface.sret (0, g2)) (gz_blks g1)
           (fun g2 kept => Permutation (gz_blks g2) kept
                           /\ exists alloc, g2 = gz_error_m g1 GzWrite_m.ZW_STREAM_ERROR (Some GzPut_m.MSG_SIZET) alloc)).
  - lia.
  - apply (GzCompRunNoWf.gz_error_runL_nowf garb g1 GzWrite_m.ZW_STREAM_ERROR (Some GzPut_m.MSG_SIZET) (gz_blks g1) HA
             (Permutation_refl _)).
    intros s E b. injection E as <-.
    apply (GzPutRunPf.msg_req_ok g1 GzPut_m.MSG_SIZET b HP). vm_compute. intros HC. discriminate HC.
  - intros g2 kept (PM & AL).
    apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
    cbn [fst snd]. split; [exact PM |]. split; [reflexivity | exact AL].
Qed.

Lemma gzwrite_len_lfr2 : forall (garb : Z -> Z -> Z) (g1 : gzst),
    GzRunFacts.gz_lfr garb
      (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g1 GzWrite_m.ZW_STREAM_ERROR (Some GzPut_m.MSG_SIZET))
                   (fun g2 => ZIface.sret (0, g2))).
Proof.
  intros garb g1.
  apply (GzRunFacts.gz_lfr_bind garb
           (fun hk => GzErrorS.gz_error_h hk g1 GzWrite_m.ZW_STREAM_ERROR (Some GzPut_m.MSG_SIZET))
           (fun (g2 : gzst) (_ : ZHooksS.gzhooks ZHooksS.zgS) => ZIface.sret (0, g2))).
  - exact (GzReadLfrS.gz_error_h_lfr garb g1 GzWrite_m.ZW_STREAM_ERROR (Some GzPut_m.MSG_SIZET)).
  - intros g2. exact (GzRunFacts.gz_lfr_ret garb (0, g2)).
Qed.
