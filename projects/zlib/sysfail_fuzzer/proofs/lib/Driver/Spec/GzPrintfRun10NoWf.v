(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From LinuxProcessSemantics.LinuxProcessSem Require State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState SysStateBody GzRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS GzRunS GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError GzRunS GzRunFacts GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDinvDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWokC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateState Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate DeflateState DeflateLz Api14 DeflateHdrpDef GzHeader DeflInitLib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS GzRunS GzRunFacts GzPathS GzWriteRun GzErrorRun StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDinvFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSizeInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvInit DeflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate DeflateState DeflateGz GzHeader Api14 DeflateHdrpDef RefDeflateRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS GzRunS GzRunFacts GzPathS GzErrorRun StrError GzDinvFacts GzWriteRunPf GzWriteRun GzBoundS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDeflDrain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvCore DeflInvMain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeflGzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateState RefDeflateRel Deflate DeflateGz GzHeader DeflateHdrpDef Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun GzDinvFacts GzRunFacts GzErrorRun GzErrorS StrError GzWriteRunPf GzCompRunPf GzPathS SysState ZHooksS GzRunS GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzRunS GzWriteRun GzPut_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError GzRunS GzRunFacts GzErrorRun GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPathS GzPut_m GzPutRun GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWokC GzWritePf GzCompRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError GzRunS GzRunFacts GzErrorRun SysState GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzWriteRun GzWokC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzRunS GzWriteRun GzWrite_m GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_model2 Printf_sn2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS ZHooksS GzErrorS StrError GzRunS GzRunFacts GzErrorRun SysState GzWriteRun GzCompRunPf GzPrintf_m GzPrintfRun GzGrowS GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzVprintfRunW6 GzCompRunCPf GzCompFrame GzGrowW_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunS GzRunFacts GzErrorRun GzWriteRun GzWriteRunPf GzCompRunPf GzWritePf GzPutRun GzPutRunPf GzCompRunCPf GzVprintfRunW6 GzPrintfRun GzPrintfRunPf GzCompRunNoWf GzRunNoWf GzWriteRunNoWf GzPutRunNoWf.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Import GzStateS.
Module GCR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.
Module GD := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.GzWdir_q2.
Module GPM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPrintf_m.
Module GW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRun.
Module P2 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.GzWdir_q2.
Module PAS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.
Module PM2 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model2.
Module Q1 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.GzWrun_q1.
Module VW6 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzVprintfRunW6.
Module VWE := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzErrorRun.
Module VWF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunFacts.
Module VWW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRun.
Module W3 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.GzWbuf_p3.
Module WM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPrintfRunNoWf.




Definition gzprintf_run10_stmt_nowf : Prop :=
  forall (g : GzStateS.gzst) (fmt : N) (a : Z) (str : list Z) (wc : Z),
    (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) -> GzWrite_m.byte_list str ->
    GzRunNoWf.gz_runS_nowf 10 16 ZHooksD.G0
      (fun hk => GzPrintf_m.gzprintf_x hk g (GzPrintfArmS.pf_fmt fmt) (GzPrintfArmS.pf_args fmt a str wc)) (GzStateS.gz_blks g)
      (fun r kept => (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.wrel g r kept)
                     /\ (GzStateS.gz_mode g <> GzStateS.GZ_WRITE -> r = (GzPrintf_m.Z_STREAM_ERROR, g) /\ Permutation (GzStateS.gz_blks g) kept)).

 
Lemma pr_run10_nowf : forall g out r, (gz_mode g = GZ_WRITE -> VWW.gz_wokw g) -> WM.byte_list out ->
  GzRunNoWf.gz_runL_nowf 10 16 ZHooksD.G0 (fun hk => GPM.gzvprintf_x hk g out r) (gz_blks g) (GzPrintfRunPf.pr_post g).
Proof.
  intros g out r WG BO. unfold GPM.gzvprintf_x.
  destruct (negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? Z_OK) && (gz_again g =? 0))) eqn:REF.
  - apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split; [| split; [intros _; split; [reflexivity | apply Permutation_refl] | reflexivity]].
    intros MW. pose proof (WG MW) as W. split; [exact W |]. split; [apply Permutation_refl |].
    split; [reflexivity | intros H; exact H].
  - assert (MW : gz_mode g = GZ_WRITE).
    { apply Bool.orb_false_iff in REF. destruct REF as [R1 _]. apply Bool.negb_false_iff, Z.eqb_eq in R1. exact R1. }
    pose proof (WG MW) as W.
    apply (GzRunNoWf.gz_runL_weaken_nowf (0 + (7 + 3)) (0 + (7 + (1 + (1 + 2)))) 10 16 ZHooksD.G0 _ _ (GzPrintfRunPf.pr_wpost g));
      [lia | lia | intros p kept H; exact (GzPrintfRunPf.pr_post_w g p kept MW H) |].
    apply (GzRunNoWf.gz_runL_bind_nowf 0 0 (7 + 3) (7 + (1 + (1 + 2))))
      with (R1 := fun g1 kept => Permutation (gz_blks g1) kept /\ g1 = gz_error_m g Z_OK None None); [lia | |].
    { apply GzWriteRunNoWf.gz_error_none_runL_nowf; [exact (proj1 (proj2 W)) | apply Permutation_refl]. }
    intros g1 kept1 (P1 & E1).
    assert (W1 : VWW.gz_wokw g1) by (rewrite E1; apply VW6.vw_error_m_wokw; exact W).
    assert (SF1 : gz_self g1 = gz_self g) by (rewrite E1; apply VW6.vw_error_m_self).
    assert (HV1 : gz_have g1 = gz_have g) by (rewrite E1; apply VW6.vw_error_m_psh).
    assert (ES1 : gz_s32 (gz_err g1)).
    { rewrite E1. destruct (VW6.vw_error_m_err g Z_OK None None) as [-> | ->];
        unfold gz_s32; split; [apply Z.leb_le | apply Z.ltb_lt | apply Z.leb_le | apply Z.ltb_lt]; reflexivity. }
    clear E1. cbv beta.
     
    apply (GzRunNoWf.gz_runL_bind_nowf 7 7 3 (1 + (1 + 2))) with (R1 := GCR.irel g1); [lia | |].
    { destruct (Z.eqb_spec (gz_size g1) 0) as [SZ | SZ].
      - eapply GzRunNoWf.gz_runL_perm_nowf; [exact P1 | intros a k k' Pk (WR & X); exact (conj (GzPrintfRunPf.pr_wrel_perm _ _ _ _ WR Pk) X) |].
        apply GzCompRunNoWf.init_runL6_nowf; [exact W1 | exact SZ].
      - apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. unfold GCR.irel. cbn [fst snd].
        split; [split; [exact W1 | split; [exact P1 | split; [reflexivity | intros H; exact H]]] |].
        split; [right; split; [reflexivity | exact SZ] |]. split; [reflexivity | split; reflexivity]. }
    intros [ri g2] kept2 (WR2 & RS2 & SK2 & PO2 & HV2). cbn [fst snd] in WR2, RS2, SK2, PO2, HV2. cbv beta iota.
    destruct WR2 as (W2 & P2 & SF2 & ES2). cbn [snd] in W2, P2, SF2, ES2.
    destruct (Z.eqb_spec ri (-1)) as [RI | RI].
    { apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
      apply GzPrintfRunPf.pr_ret; [exact W2 | exact P2 | rewrite SF2; exact SF1 | exact (ES2 ES1) | rewrite HV2; exact HV1]. }
    destruct RS2 as [[RI' _] | [RI0 NZ2]]; [exfalso; exact (RI RI') |]. subst ri.
     
    apply (GzRunNoWf.gz_runLd_bind_nowf GCR.ntz (fun a : Z * gzst => if fst a =? -1 then 0 else 3) 1 (1 + 2) 3 ZHooksD.G0)
      with (R1 := GCR.zrel_pb g2 kept2);
      [lia | intros a; cbv beta; unfold GCR.ntz; cbv beta; destruct (fst a =? -1); lia | |].
    { destruct (gz_skip g2 =? 0) eqn:SKZ; cbn [negb].
      - apply GzCompRunNoWf.runLd_ret_nowf; [apply GCR.ntz_nn | lia |]. unfold GCR.zrel_pb, GCR.zrel. cbn [fst snd].
        split; [| split; [intros PB U; split; [exact PB | split; [exact U | reflexivity]] | reflexivity]].
        split; [exact W2 |]. split; [exact P2 |]. split; [reflexivity |]. split; [reflexivity |].
        split; [intros H; exact H |].
        split; [intros B U; split; [exact B | split; [exact U | reflexivity]] | left; split; reflexivity].
      - unfold GzWrite_m.gz_zero_m. rewrite (proj2 (Z.eqb_neq _ _) NZ2).
        apply (GzCompRunNoWf.runLd_weaken_rel_nowf GCR.ntz GCR.ntz (0 + 1) 1 ZHooksD.G0 _ _ (GCR.zrel_pb g2 kept2) (GCR.zrel_pb g2 kept2));
          [lia | intros a k H; split; [lia | exact H] |].
        apply (GzCompRunNoWf.runLd_bind_add_nowf (fun _ : Z * gzst => 0) 0 (fun (_ : Z * gzst) (b : Z * gzst) => GCR.ntz b) 1 GCR.ntz ZHooksD.G0)
          with (R1 := fun p k => p = (0, g2) /\ k = kept2); [lia | intros a b; cbv beta; lia | |].
        { apply GzCompRunNoWf.runLd_ret_nowf; [cbv beta; lia | lia | split; reflexivity]. }
        intros p k (-> & ->). cbv beta iota. change (0 =? -1) with false. cbv iota.
        exact (GzPutRunNoWf.zero_rest_pb_nowf g2 kept2 W2 NZ2 P2). }
    intros [rz g3] kept3 ((W3 & P3 & SF3 & SZ3 & ES3 & _ & _) & _ & HV3). cbn [fst snd] in *. cbv beta iota.
    destruct (Z.eqb_spec rz (-1)) as [RZ | RZ].
    { apply GzRunNoWf.gz_runL_ret_nowf; [cbn; lia | lia |].
      apply GzPrintfRunPf.pr_ret; [exact W3 | exact P3 | rewrite SF3, SF2; exact SF1 | exact (ES3 (ES2 ES1)) | rewrite HV3, HV2; exact HV1]. }
    change (if false then 0 else 3) with (1 + 2).
     
    assert (NZ3 : gz_size g3 <> 0) by (rewrite SZ3; exact NZ2).
    destruct (GzPrintfRunPf.pr_wok_bounds g3 W3 NZ3) as (NUL3 & _ & AV3).
    apply (GzRunNoWf.gz_runL_bind_nowf 1 1 2 2) with (R1 := VW6.vw_post g3); [lia | |].
    { eapply GzRunNoWf.gz_runL_perm_nowf; [exact P3 | intros a k k' Pk (Pa & X); exact (conj (perm_trans Pa Pk) X) |].
      exact (GzPrintfRunNoWf.vw_vacate_runL_nowf GzPrintfRunNoWf.gz_comp_run_bufs_c_nowf g3 (VWW.gz_wokw_wokwc g3 W3) NZ3 NUL3). }
    intros [v g4] kept4 (P4 & W4c & SF4 & AV4 & V01 & V0 & V1 & SZ4 & ES4 & _ & _ & HV4). cbn [fst snd] in *.
    assert (Ev : v = 0).
    { destruct V01 as [Ev | Ev]; [exact Ev | exfalso]. destruct (V1 Ev) as (_ & L). lia. }
    subst v. destruct (V0 eq_refl) as (NUL4 & BQ4).
    assert (W4 : VWW.gz_wokw g4) by (apply VW6.vw_wokwc_strict; [exact W4c | intros _; split; [exact NUL4 | exact BQ4]]).
    assert (NZ4 : gz_size g4 <> 0) by (rewrite SZ4; exact NZ3).
    assert (SF4' : gz_self g4 = gz_self g) by (rewrite SF4, SF3, SF2; exact SF1).
    assert (ES4' : gz_s32 (gz_err g4)) by exact (ES4 (ES3 (ES2 ES1))).
    assert (HV4' : gz_have g4 = gz_have g) by (rewrite HV4, HV3, HV2; exact HV1).
    destruct (GzPrintfRunPf.pr_wok_bounds g4 W4 NZ4) as (NUL4' & BQ4' & AV4').
    cbv beta iota.
    destruct (negb (gz_err g4 =? Z_OK) && (gz_again g4 =? 0)).
    { apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. apply GzPrintfRunPf.pr_ret; [exact W4 | exact P4 | exact SF4' | exact ES4' | exact HV4']. }
    change (0 =? 1) with false. rewrite andb_false_r. cbv iota.
    destruct (Z.eqb_spec (gz_avail_in g4) 0) as [A4 | A4].
    + apply (GzPrintfRunNoWf.pr_last_nowf g (gz_set_next_in (GpBuf 0) g4) out r kept4 0
               (VW6.vw_wokwc_avail0 g4 W4c A4) NZ4 eq_refl ltac:(lia) ltac:(cbn; lia) ltac:(cbn; lia)
               P4 SF4' ES4' HV4' BO).
    + assert (XQ : exists q4, gz_next_in g4 = GpBuf q4).
      { destruct (gz_next_in g4) as [q4 | a4] eqn:NX4; [exists q4; reflexivity |].
        exfalso. destruct (NUL4' a4 eq_refl) as (_ & A0). exact (A4 A0). }
      destruct XQ as (q4 & NX4). destruct (BQ4' q4 NX4 ltac:(lia)) as (Q4 & QA4).
      apply (GzPrintfRunNoWf.pr_last_nowf g g4 out r kept4 q4 W4c NZ4 NX4 Q4 ltac:(lia) QA4 P4 SF4' ES4' HV4' BO).
Qed.

 
Lemma pr_runP10_nowf : forall g fmt a str wc, (gz_mode g = GZ_WRITE -> VWW.gz_wokw g) -> WM.byte_list str ->
  GzRunNoWf.gz_runL_nowf 10 16 ZHooksD.G0
    (fun hk => GPM.gzprintf_x hk g (PAS.pf_fmt fmt) (PAS.pf_args fmt a str wc)) (gz_blks g) (GzPrintfRunPf.pr_post g).
Proof.
  intros g fmt a str wc WG BS. unfold GPM.gzprintf_x.
  destruct (PM2.printf_pieces2 (PAS.pf_fmt fmt) (PAS.pf_args fmt a str wc)) as [[ps r]|] eqn:EP.
  - apply pr_run10_nowf; [exact WG | exact (GzPrintfRunPf.pp_op48 fmt a str wc ps r BS EP)].
  - apply pr_run10_nowf; [exact WG | apply Forall_nil].
Qed.

 
Theorem gzprintf_run10_nowf : gzprintf_run10_stmt_nowf.
Proof.
  intros g fmt a str wc WG BS. apply GzRunNoWf.gz_runS_of_runL_nowf.
  apply (GzRunNoWf.gz_runL_weaken_nowf 10 16 10 16 ZHooksD.G0 _ _ (GzPrintfRunPf.pr_post g)); [lia | lia | | exact (pr_runP10_nowf g fmt a str wc WG BS)].
  intros p kept (H1 & H2 & _). split; [exact H1 | exact H2].
Qed.
