(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Update Require Spec Plain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiStmtU ZdDeqSmallU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP ZdLiftP.
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require TreeModel Deflate Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdDeqResetP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRows14U.

Local Open Scope Z_scope.
Theorem deq_prime14_okP : forall ds1 ds2 bits value,
  (Deflate.deflateStateCheck ds1 = false -> ds_pending ds1 = 0) ->
  ZdRepP.dsizesP ds2 -> TreeModel.tree_lens ds2 -> (exists S p, ZdRepP.dsk_inv ds2 S p) -> ZdDeqU.DEQs ds1 ds2 ->
  snd (Api14.deflatePrime14_m ds1 bits value) = snd (Api14.deflatePrime14_m ds2 bits value)
  /\ ZdDeqU.DEQs (fst (Api14.deflatePrime14_m ds1 bits value)) (fst (Api14.deflatePrime14_m ds2 bits value)).
Proof.
  intros ds1 ds2 bits value G SZ TL IV DQ.
  destruct (ZdDeqResetP.shape_twinP ds1 ds2 (proj1 DQ) SZ TL IV) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Rm).
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRows14U.deq_prime14_core ds1 ds2 bits value G DQ Rm).
Qed.

Section Link.
Context {rc : runConstT}.
Variable laws : ZdRdiStmtU.rdi_apisU.

Definition image := Update.Plain.image ZdRepP.srep_def.
Definition verified : Update.Spec.contract image :=
  Update.Plain.lift ZdRepP.srep_def
    (ZdLiftP.deflateSetHeader_stmtP_r11 laws ZdDeqSmallU.deq_setheader_ok)
    (ZdLiftP.deflatePrime_stmtP_r11 laws deq_prime14_okP)
    (ZdLiftP.deflateTune_stmtP_r11 laws ZdDeqSmallU.deq_tune_ok).

Definition header := Update.Plain.header ZdRepP.srep_def verified.
Definition prime := Update.Plain.prime ZdRepP.srep_def verified.
Definition tune := Update.Plain.tune ZdRepP.srep_def verified.
End Link.
