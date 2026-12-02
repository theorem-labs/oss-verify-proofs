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

About GzPutRunPf.write_runL.
About GzWriteRun.gz_write_lfr_stmt.

Definition fw_lcont (a : Z) (src : list Z) (size nitems : Z) (g1 : gzst) (hk : GH) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
  ZIface.sbind (GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 a src (size * nitems))
    (fun rg => let '(put, g2) := rg in ZIface.sret (put / size, g2)).

Lemma fw_z_len : forall (g : gzst) (a : Z) (src : list Z) (size nitems : Z),
  GzPut_m.gz_guard_w g = true -> size <> 0 -> 0 < size * nitems < 2^31 ->
  (fun hk => GzPut_m.gzfwrite_m hk g a src size nitems)
  = (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g Z_OK None) (fun g1 => fw_lcont a src size nitems g1 hk)).
Proof.
  intros g a src size nitems HG SN LR. unfold GzPut_m.gzfwrite_m, fw_lcont. rewrite HG. cbv zeta.
  rewrite (proj2 (Z.eqb_neq size 0) SN).
  rewrite (proj2 (Z.leb_gt GzPut_m.SIZE_T_MOD (size * nitems)) ltac:(unfold GzPut_m.SIZE_T_MOD; lia)).
  rewrite (proj2 (Z.eqb_neq (size * nitems) 0) ltac:(lia)).
  reflexivity.
Qed.

Section FwRun.
  Hypothesis HWRUN : GzWriteRun.gz_write_run_pb_stmt.
  Hypothesis HLFR : GzWriteRun.gz_write_lfr_stmt.

  Lemma fw_lcont_runL : forall a src size nitems g1, GzWriteRun.gz_wokw g1 -> 0 < size * nitems < 2^31 ->
    size * nitems <= GzWrite_m.zlen src -> GzWrite_m.byte_list src ->
    GzRunFacts.gz_runL 8 8 ZHooksD.G0 (fw_lcont a src size nitems g1) (gz_blks g1) (fun _ _ => True).
  Proof using HWRUN HLFR.
    intros a src size nitems g1 W LR ZL BL. unfold fw_lcont.
    eapply (GzRunFacts.gz_runL_weaken (8 + 0) (8 + 0) 8 8); [lia | lia | intros r k H; exact H |].
    eapply (GzRunFacts.gz_runL_bind 8 8 0 0);
      [lia | exact (GzPutRunPf.write_runL HWRUN HLFR g1 a src (size * nitems) W ltac:(lia) ltac:(lia) BL) |].
    intros [put g2] k _. cbv beta iota. apply GzRunFacts.gz_runL_ret; [lia | lia | exact I].
  Qed.

  Lemma fw_lcont_lfr : forall a src size nitems g1, GzRunFacts.gz_lfr ZHooksD.G0 (fw_lcont a src size nitems g1).
  Proof using HLFR.
    intros a src size nitems g1. unfold fw_lcont.
    apply (GzRunFacts.gz_lfr_bind ZHooksD.G0
             (fun hk => GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 a src (size * nitems))).
    - destruct (HLFR ZHooksD.G0 g1 0 a src (size * nitems)) as (_ & _ & _ & H & _). exact H.
    - intros [put g2]. apply GzRunFacts.gz_lfr_ret.
  Qed.
End FwRun.
