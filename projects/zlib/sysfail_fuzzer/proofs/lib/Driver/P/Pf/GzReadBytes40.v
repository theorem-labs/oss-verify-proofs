(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS ZHooksS SysState StrError GzErrorS GzReadM GzReadFuel
  GzBytesL GzBytesLC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A40_bytes.
Import ListNotations.
Open Scope Z_scope.

Lemma cb_too_long40 : Forall (fun c : Z => 0 < c < 256) GzReadM.msg_too_long.
Proof. unfold GzReadM.msg_too_long. repeat constructor; lia. Qed.

 
Lemma gzread40 : forall f fuel sf ff len g, GzBytesL.RB GzBytesLC.WBc g ->
  GzBytesL.sm_postI GzBytesLC.Ib (fun r => Forall (fun b => 0 <= b < 256) (snd (fst r)))
    (GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
       (@GzReadFuel.rd_decomp StrError.strerror_m f) (ZHooksS.hooksS ZHooksD.G0) fuel sf ff len g).
Proof.
  intros f fuel sf ff len g H. unfold GzReadM.gzread_m.
  destruct (negb (GzStateS.gz_mode g =? GzStateS.GZ_READ)); [apply GzBytesL.sm_postI_ret; constructor|].
  destruct (GzReadM.gz_serious g && (GzStateS.gz_again g =? 0) && (GzStateS.gz_have g =? 0));
    [apply GzBytesL.sm_postI_ret; constructor|].
  apply (GzBytesL.sm_postI_bindQ GzBytesLC.Ib (GzBytesL.RB GzBytesLC.WBc)).
  { destruct (negb (GzStateS.gz_again g =? 0));
      [apply S_A40_bytes.herr40; [exact H| intros s E; discriminate]| apply GzBytesL.sm_postI_ret; exact H]. }
  intros g0 H0.
  destruct (2147483648 <=? len).
  { apply (GzBytesL.sm_postI_bindQ GzBytesLC.Ib (GzBytesL.RB GzBytesLC.WBc)).
    { destruct (negb (GzReadM.gz_serious g0));
        [apply S_A40_bytes.herr40; [exact H0| intros s E; injection E as <-; exact cb_too_long40]|
         apply GzBytesL.sm_postI_ret; exact H0]. }
    intros g1 _. apply GzBytesL.sm_postI_ret. constructor. }
  eapply GzBytesL.sm_postI_bindQ; [apply S_A40_bytes.read40; exact H0|].
  intros [bytes g1] [HB H1]. cbn [fst snd] in HB, H1. cbv zeta.
  destruct (Nat.eqb (length bytes) 0).
  - destruct (GzReadM.gz_serious g1); [apply GzBytesL.sm_postI_ret; exact HB|].
    destruct (negb (GzStateS.gz_again g1 =? 0)); [| apply GzBytesL.sm_postI_ret; exact HB].
    apply (GzBytesL.sm_postI_bindQ GzBytesLC.Ib (fun _ : Z => True));
      [apply (GzBytesL.hooksS_errno_keep (fun s => Forall (fun c => 0 <= c < 256) (SysState.s_bytes s)))|].
    intros e _.
    apply (GzBytesL.sm_postI_bindQ GzBytesLC.Ib (GzBytesL.RB GzBytesLC.WBc));
      [apply S_A40_bytes.herr40; [exact H1| intros s E; injection E as <-; exact (GzBytesL.cb_strerror e)]|].
    intros g2 _. apply GzBytesL.sm_postI_ret. exact HB.
  - apply GzBytesL.sm_postI_ret. exact HB.
Qed.
