(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunNoWfPf GzSetparamsRunPf GzCompRunPf GzWritePf GzReadRunPf GzPrintfRunPf ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadGzreadCS GzRdDinvRunS GzGetsRunOI
  DinvGz4951SA DinvGzqDA DinvGzqLA DinvGzqSA DinvSysSA GzCfgDinv36SA GzCfgDinv37SA GzCfgDinv38SA GzGetsDinv43SA GzPrintfDinvSA GzPutDinvSA GzRdDinvSA GzReadDinv39SA GzWriteDinvSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepDA DinvKeepInstA
  DinvKeep35A DinvKeep58A DinvLiftA ZArmsInstDA ZArmsModelSA ZArmsFactsS44_58.

#[local] Hint Resolve GzCloseRunNoWfPf.gzclose_run_nowf_pf GzSetparamsRunPf.gzsetparams_run
  GzCompRunPf.gz_zero_run_fine GzCompRunPf.gz_comp_run_bufs GzCompRunPf.gz_comp_run_L
  GzReadGzreadCS.gzread_run GzRdDinvRunS.gzfread_run GzRdDinvRunS.gzgetc_run
  GzRdDinvRunS.gzungetc_run GzGetsRunOI.gzgets_run_of_OI GzWritePf.gzwrite_run
  ZArmsFactsS44_58.put_fwrite_run ZArmsFactsS44_58.put_putc_run ZArmsFactsS44_58.put_puts_run
  GzPrintfRunPf.gzprintf_run GzReadRunPf.gz_look_runB : gzip.

Section Driver.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  Variable sc : Z.

  Lemma high_operations : ZArmsInstDA.AD_HI_stmtA resv sc.
  Proof.
    intros k bound. destruct k as [|p]; [exfalso; lia|].
    do 6 (try (destruct p as [p|p|]); try (exfalso; lia)).
    all: lazymatch goal with |- DinvKeepDA.keeps_dinvA _ (ZArmsModelSA.z_stepSA_all _ _ ?n) =>
      cbv beta iota zeta delta [ZArmsModelSA.z_stepSA_all N.leb N.compare Pos.compare Pos.compare_cont ZArmsInstDA.PS_A];
      lazymatch n with
      | 28%N => eapply DinvSysSA.ad_step_28A
      | 29%N => eapply DinvSysSA.ad_step_29A
      | 30%N => eapply DinvSysSA.ad_step_30A
      | 31%N => eapply DinvSysSA.ad_step_31A
      | 32%N => eapply DinvSysSA.ad_step_32A
      | 33%N => eapply DinvSysSA.ad_step_33A
      | 34%N => eapply DinvSysSA.ad_step_34A
      | 35%N => eapply DinvKeep35A.ad_step35A
      | 36%N => eapply GzCfgDinv36SA.ad_step_36A
      | 37%N => eapply GzCfgDinv37SA.ad_step_37A
      | 38%N => eapply GzCfgDinv38SA.ad_step_38A
      | 39%N => eapply GzReadDinv39SA.ad_step_39A
      | 40%N => eapply GzRdDinvSA.ad_step_40A
      | 41%N => eapply GzRdDinvSA.ad_step_41A
      | 42%N => eapply GzRdDinvSA.ad_step_42A
      | 43%N => eapply GzGetsDinv43SA.ad_step_43A
      | 44%N => eapply GzWriteDinvSA.ad_step_44A
      | 45%N => eapply GzPutDinvSA.ad_step_45A
      | 46%N => eapply GzPutDinvSA.ad_step_46A
      | 47%N => eapply GzPutDinvSA.ad_step_47A
      | 48%N => eapply GzPrintfDinvSA.ad_step_48A
      | 49%N => eapply DinvGz4951SA.ad_step_49A
      | 50%N => eapply DinvGz4951SA.ad_step_50A
      | 51%N => eapply DinvGz4951SA.ad_step_51A
      | 52%N => eapply DinvGzqSA.ad_step_52A
      | 53%N => eapply DinvGzqLA.ad_step_53A
      | 54%N => eapply DinvGzqSA.ad_step_54A
      | 55%N => eapply DinvGzqDA.ad_step_55A
      | 56%N => eapply DinvGzqLA.ad_step_56A
      | 57%N => eapply DinvGzqSA.ad_step_57A
      | 58%N => eapply DinvKeep58A.ad_step58A
      end
    end; solve [eauto 3 with gzip].
  Qed.

  Theorem preserves : DinvLiftA.dinv_keep59A resv (ZArmsModelSA.ZSTEPSA resv sc)
    (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)
    ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS.
  Proof. apply DinvKeepInstA.dinv_keep59A_inst; [exact high_operations|exact GzCloseRunNoWfPf.gzclose_run_nowf_pf]. Qed.
End Driver.
