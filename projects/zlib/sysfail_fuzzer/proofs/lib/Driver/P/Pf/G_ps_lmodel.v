(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState ZHooksS GzWrite_m GzErrorS StrError GzRunS GzRunFacts GzPut_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun GzPutRunPf.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).

Definition ps_lcont (a : Z) (str : list Z) (g1 : gzst) (hk : GH) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
  ZIface.sbind (GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 a str (GzWrite_m.zlen str))
    (fun rg => let '(put, g2) := rg in
       ZIface.sret (if negb (GzWrite_m.zlen str =? 0) && (put =? 0) then -1 else put, g2)).

Lemma ps_z_len : forall (g : gzst) (a : Z) (str : list Z),
  GzPut_m.gz_guard_w g = true -> GzWrite_m.zlen str < 2^31 ->
  (fun hk => GzPut_m.gzputs_m hk g a str)
  = (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g Z_OK None) (fun g1 => ps_lcont a str g1 hk)).
Proof.
  intros g a str HG LR. unfold GzPut_m.gzputs_m, ps_lcont. rewrite HG. cbv zeta.
  rewrite (proj2 (Z.leb_gt 2147483648 (GzWrite_m.zlen str)) ltac:(lia)).
  reflexivity.
Qed.

Section PsRun.
  Hypothesis HWRUN : GzWriteRun.gz_write_run_pb_stmt.
  Hypothesis HLFR : GzWriteRun.gz_write_lfr_stmt.

  Lemma ps_lcont_runL : forall a str g1, GzWriteRun.gz_wokw g1 -> 0 < GzWrite_m.zlen str < 2^31 ->
    GzWrite_m.byte_list str ->
    GzRunFacts.gz_runL 8 8 ZHooksD.G0 (ps_lcont a str g1) (gz_blks g1) (fun _ _ => True).
  Proof using HWRUN HLFR.
    intros a str g1 W LR BL. unfold ps_lcont.
    eapply (GzRunFacts.gz_runL_weaken (8 + 0) (8 + 0) 8 8); [lia | lia | intros r k H; exact H |].
    eapply (GzRunFacts.gz_runL_bind 8 8 0 0);
      [lia | exact (GzPutRunPf.write_runL HWRUN HLFR g1 a str (GzWrite_m.zlen str) W LR ltac:(lia) BL) |].
    intros [put g2] k _. cbv beta iota. apply GzRunFacts.gz_runL_ret; [lia | lia | exact I].
  Qed.

  Lemma ps_lcont_runL0 : forall a str g1, str = [] ->
    GzRunFacts.gz_runL 8 8 ZHooksD.G0 (ps_lcont a str g1) (gz_blks g1) (fun _ _ => True).
  Proof.
    intros a str g1 ->. unfold ps_lcont. cbn. apply GzRunFacts.gz_runL_ret; [lia | lia | exact I].
  Qed.

  Lemma ps_lcont_lfr : forall a str g1, GzRunFacts.gz_lfr ZHooksD.G0 (ps_lcont a str g1).
  Proof using HLFR.
    intros a str g1. unfold ps_lcont.
    apply (GzRunFacts.gz_lfr_bind ZHooksD.G0
             (fun hk => GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 a str
                          (GzWrite_m.zlen str))).
    - destruct (HLFR ZHooksD.G0 g1 0 a str (GzWrite_m.zlen str)) as (_ & _ & _ & H & _). exact H.
    - intros [put g2]. apply GzRunFacts.gz_lfr_ret.
  Qed.
End PsRun.
