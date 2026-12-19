(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateReset Require Spec Plain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiStmtU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP ZdLiftP.
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require TreeModel Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU ZdHzNewU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdDeqResetP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRows14U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Ck Require CkLibP.

Theorem deq_reset14_okP : forall ds1 ds2 zc,
  ZdRepP.dsizesP ds2 -> TreeModel.tree_lens ds2 -> (exists S p, ZdRepP.dsk_inv ds2 S p) -> ZdDeqU.DEQs ds1 ds2 ->
  snd (Api14.deflateReset14_m ds1 zc) = snd (Api14.deflateReset14_m ds2 zc)
  /\ ZdDeqU.DEQs (fst (Api14.deflateReset14_m ds1 zc)) (fst (Api14.deflateReset14_m ds2 zc)).
Proof.
  intros ds1 ds2 zc SZ TL IV DQ.
  destruct (ZdDeqResetP.shape_twinP ds1 ds2 (proj1 DQ) SZ TL IV) as (Lh & _ & _ & _ & _ & L1 & L2 & L3 & Hw & _).
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRows14U.deq_reset14_core ds1 ds2 zc DQ Lh L1 L2 L3 Hw).
Qed.

Theorem deq_resetkeep14_okP : forall ds1 ds2 zc,
  ZdRepP.dsizesP ds2 -> TreeModel.tree_lens ds2 -> (exists S p, ZdRepP.dsk_inv ds2 S p) ->
  ZdHzNewU.KEEP_NOBUF ds1 -> ZdDeqU.DEQs ds1 ds2 ->
  snd (Api14.deflateResetKeep14_m ds1 zc) = snd (Api14.deflateResetKeep14_m ds2 zc)
  /\ ZdDeqU.DEQs (fst (Api14.deflateResetKeep14_m ds1 zc)) (fst (Api14.deflateResetKeep14_m ds2 zc)).
Proof.
  intros ds1 ds2 zc SZ TL IV NOBUF DQ.
  destruct (ZdDeqResetP.shape_twinP ds1 ds2 (proj1 DQ) SZ TL IV) as (_ & _ & _ & _ & (SS0 & _) & L1 & L2 & L3 & _ & _).
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRows14U.deq_resetkeep14_core ds1 ds2 zc DQ L1 L2 L3 SS0 NOBUF).
Qed.

Section Link.
Context {rc : runConstT}.
Variable laws : ZdRdiStmtU.rdi_apisU.

Definition image := DeflateReset.Plain.image ZdRepP.srep_def.
Theorem verified m : DeflateReset.Spec.contract m (image m).
Proof.
  apply (DeflateReset.Plain.lift ZdRepP.srep_def m). destruct m.
  - exact (ZdLiftP.deflateReset_stmtP_r11 laws deq_reset14_okP
      (fun F fc => CkLibP.ck_libP (fx := Model.PropExec.mkFP F fc))).
  - exact (ZdLiftP.deflateResetKeep_stmtP_r11 laws deq_resetkeep14_okP
      (fun F fc => CkLibP.ck_libP (fx := Model.PropExec.mkFP F fc))).
Qed.

Definition lower m := DeflateReset.Plain.lower ZdRepP.srep_def m (verified m).
Definition reset := lower DeflateReset.Spec.Clear.
Definition keep := lower DeflateReset.Spec.Keep.
End Link.
