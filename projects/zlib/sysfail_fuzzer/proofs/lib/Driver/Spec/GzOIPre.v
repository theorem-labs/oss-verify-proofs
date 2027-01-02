(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzWriteRun GzqS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef RSimD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition oiE (e : handle DslZlibS.zobj) : Prop := match h_p e with Some o => OIdef.OI_D o | None => True end.

Lemma oiE_OKH : forall hs, RSimD.OKH hs -> Forall oiE hs.
Proof. intros hs H. exact H. Qed.

Lemma oiE_empty : oiE h_empty.
Proof. exact I. Qed.

 
Lemma OI_D_of_oiE : forall e g, h_p e = Some (DslZlibS.ZO_gz g) -> oiE e -> OIdef.OI_D (DslZlibS.ZO_gz g).
Proof. intros e g E H. unfold oiE in H. rewrite E in H. exact H. Qed.

 
Lemma gz_wokw_of_OI_D : forall g, OIdef.OI_D (DslZlibS.ZO_gz g) -> gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g.
Proof.
  intros g H MW. apply (proj1 (OIdef.OI_D_gz g)) in H. destruct H as (_ & MD & _).
  destruct MD as [(MR & _)|(_ & WH)];
    [| lazymatch type of WH with _ /\ _ => exact (proj1 WH) | _ => exact WH end].
  exfalso. rewrite MW in MR. unfold GZ_READ, GZ_WRITE in MR. lia.
Qed.

 
Lemma gz_rhinv_of_OI_D : forall g, OIdef.OI_D (DslZlibS.ZO_gz g) -> gz_mode g = GZ_READ -> GzReadM.gz_rhinv g.
Proof.
  intros g H MR. apply (proj1 (OIdef.OI_D_gz g)) in H. destruct H as (_ & MD & _).
  destruct MD as [(_ & RH & _)|(MW & _)]; [exact RH|].
  exfalso. rewrite MR in MW. unfold GZ_READ, GZ_WRITE in MW. lia.
Qed.

 
Lemma gzdirect_pre_of_OI_D : forall g, OIdef.OI_D (DslZlibS.ZO_gz g) ->
  GzqS.gzdirect_looks g = true -> GzReadM.gz_rhinv g.
Proof.
  intros g H L. unfold GzqS.gzdirect_looks in L. apply andb_true_iff in L as [L _]. apply andb_true_iff in L as [L _].
  apply Z.eqb_eq in L. exact (gz_rhinv_of_OI_D g H L).
Qed.
