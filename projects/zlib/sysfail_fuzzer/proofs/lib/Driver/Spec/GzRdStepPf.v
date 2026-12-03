(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState StrError GzErrorS GzReadFuel GzReadRun GzReadCP0
  GzBoundS GzReadFacts GzReadRunPf GzReadRunPd GzReadTurnPf GzRdSFuel GzReadFuelS GzReadFuelSPf GzRdPreFetch GzRdStepS
  GzRdOpsM GzGetsM.
Module RP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadRunPf.
Module F := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadFuelSPf.
Module PF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRdPreFetch.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation hk0 := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation err := (@GzErrorS.gz_error_h).
#[local] Abbreviation strerr := StrError.strerror_m.

Lemma P62 : 2 ^ 62 = 4611686018427387904. Proof. reflexivity. Qed.
Lemma P63 : 2 ^ 63 = 9223372036854775808. Proof. reflexivity. Qed.
Lemma P21 : 2 ^ 21 = 2097152. Proof. reflexivity. Qed.

 
Lemma have_bound : forall g, GzReadM.gz_rhinv g -> 0 <= gz_have g <= 2 * GZ_RD_BUF_MAX.
Proof.
  intros g RH. pose proof RH as (_ & _ & _ & H4 & H5 & _ & _ & _ & _ & _ & _ & _ & _ & _ & H15 & _).
  unfold GZ_RD_BUF_MAX. destruct (Z.eq_dec (gz_have g) 0) as [Z0|Z0]; [lia|]. destruct (H5 ltac:(lia)). lia.
Qed.

Section ReadB.
   
  Lemma rl_bound : forall a f len acc g gh r gh' T, F.fj g gh -> (GZ_RD_FUEL <= f)%nat ->
    0 < len <= GZ_RD_LEN_MAX -> 0 <= gz_pos g + gz_have g -> gz_pos g + len <= T -> T < 2 ^ 62 + 2 ^ 21 ->
    gz_read_loop strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 a f len acc g gh
      = MRet (r, gh') ->
    F.fj (snd r) gh' /\ gz_pos (snd r) <= T /\ gz_skip (snd r) = gz_skip g
    /\ gz_pos g + gz_have g <= gz_pos (snd r) + gz_have (snd r).
  Proof.
    pose proof P62 as Q62. pose proof P63 as Q63. pose proof P21 as Q21.
    induction a as [|a IH]; intros f len acc g gh r gh' T J LF L LO PT TB H; cbn [gz_read_loop] in H.
    { apply GzReadCP0.sret_mret in H as (-> & ->). cbn [snd]. split; [exact J|]. split; [lia|]. split; [reflexivity | lia]. }
    cbv beta iota zeta in H.
    pose proof J as ((RH & MO) & RW & W & CP & QB).
    pose proof (have_bound g RH) as HB. unfold GZ_RD_BUF_MAX in HB.
    assert (N0 : Z.min len 4294967295 = len) by (unfold GZ_RD_LEN_MAX in L; lia).
    rewrite N0 in H.
    destruct (negb (gz_have g =? 0)) eqn:HV.
    -  
      apply negb_true_iff, Z.eqb_neq in HV.
      set (k := Z.min len (gz_have g)) in *.
      assert (KB : 1 <= k <= len /\ k <= gz_have g) by (unfold k; lia).
      assert (SK : SysState.s64 (gz_pos g + k) = gz_pos g + k) by (apply PF.s64_id; lia).
      assert (J2 : F.fj (GzReadM.gz_set_xfer (gz_have (GzReadM.gz_set_xfer (gz_have g - k) (gz_next g + k) (gz_pos g)
                    (gz_skip g) g)) (gz_next (GzReadM.gz_set_xfer (gz_have g - k) (gz_next g + k) (gz_pos g) (gz_skip g) g))
                    (SysState.s64 (gz_pos (GzReadM.gz_set_xfer (gz_have g - k) (gz_next g + k) (gz_pos g) (gz_skip g) g) + k))
                    (gz_skip (GzReadM.gz_set_xfer (gz_have g - k) (gz_next g + k) (gz_pos g) (gz_skip g) g))
                    (GzReadM.gz_set_xfer (gz_have g - k) (gz_next g + k) (gz_pos g) (gz_skip g) g)) gh).
      { apply F.xfer_pos_fj. apply F.xfer_fj; [exact J | lia]. }
      destruct ((len - k =? 0) || negb (gz_err g =? Z_OK)) eqn:X.
      + apply GzReadCP0.sret_mret in H as (-> & ->). cbn [snd]. split; [exact J2|].
        cbn [gz_pos gz_have gz_skip GzReadM.gz_set_xfer gz_set_skip gz_set_x gz_set_pos gz_set_next gz_set_have].
        rewrite SK. split; [lia|]. split; [reflexivity | lia].
      + apply orb_false_iff in X as (X1 & _). apply Z.eqb_neq in X1.
        apply IH with (T := T) in H; [ | exact J2 | exact LF | lia | | | exact TB].
        * destruct H as (J3 & P3 & S3 & L3). split; [exact J3|]. split; [exact P3|].
          cbn [gz_pos gz_have gz_skip GzReadM.gz_set_xfer gz_set_skip gz_set_x gz_set_pos gz_set_next gz_set_have] in S3, L3.
          rewrite SK in L3. split; [exact S3 | lia].
        * cbn [gz_pos gz_have gz_skip GzReadM.gz_set_xfer gz_set_skip gz_set_x gz_set_pos gz_set_next gz_set_have].
          rewrite SK. lia.
        * cbn [gz_pos gz_have gz_skip GzReadM.gz_set_xfer gz_set_skip gz_set_x gz_set_pos gz_set_next gz_set_have].
          rewrite SK. lia.
    - apply negb_false_iff, Z.eqb_eq in HV.
      destruct ((negb (gz_eof g =? 0)) && (gz_avail_in g =? 0)) eqn:EE.
      +  
        apply GzReadCP0.sbind_mret in H as (g1 & gh1 & E1 & H). apply GzReadCP0.sret_mret in H as (-> & ->). cbn [snd].
        destruct ((gz_how g =? GZIP) && (gz_err g =? Z_OK)).
        * pose proof (F.gz_error_h_fj g gh ZIface.Z_BUF_ERROR _ g1 gh1 J ltac:(cbn; tauto) E1) as J1.
          destruct (PF.gz_error_h_phk hk0 _ _ _ _ _ _ E1) as (K1 & K2).
          pose proof (F.gz_error_h_skip ZHooksD.G0 _ _ _ _ _ _ E1) as K3.
          split; [exact J1|]. rewrite K1, K2, K3. split; [lia|]. split; [reflexivity | lia].
        * apply GzReadCP0.sret_mret in E1 as (-> & ->). split; [exact J|]. split; [lia|]. split; [reflexivity | lia].
      + destruct ((gz_how g =? LOOK) || (len <? 2 * gz_size g)) eqn:FB.
        *  
          apply GzReadCP0.sbind_mret in H as ([rc g1] & gh1 & E1 & H). cbv beta iota in H.
          pose proof (F.fetch_fj f g gh (rc, g1) gh1 J HV LF E1) as J1. cbn [snd] in J1.
          pose proof (PF.gz_fetch_m_pos hk0 f f g gh (rc, g1) gh1 E1) as K1. cbn [snd] in K1.
          pose proof (F.gz_fetch_m_skip ZHooksD.G0 f f g gh (rc, g1) gh1 E1) as K2. cbn [snd] in K2.
          pose proof J1 as ((RH1 & _) & _). pose proof (have_bound g1 RH1) as HB1.
          destruct ((len =? 0) || ((rc =? -1) && (gz_have g1 =? 0))).
          -- apply GzReadCP0.sret_mret in H as (-> & ->). cbn [snd]. split; [exact J1|].
             rewrite K1, K2. split; [lia|]. split; [reflexivity | lia].
          -- apply IH with (T := T) in H; [ | exact J1 | exact LF | exact L | rewrite K1; lia | rewrite K1; lia | exact TB].
             destruct H as (J3 & P3 & S3 & L3). split; [exact J3|]. split; [exact P3|].
             rewrite K1 in L3. split; [rewrite S3; exact K2 | lia].
        * destruct (gz_how g =? COPY) eqn:HC.
          --  
             apply Z.eqb_eq in HC. pose proof (CP HC) as A0.
             pose proof (F.rhinv_path g RH) as PO.
             assert (L0 : 0 <= len) by lia.
             apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & EL & H). cbv beta iota zeta in H.
             destruct (RP.gz_load_runL2 ZHooksD.G0 g len (gz_blks g) L0 MO PO (Permutation_refl _) gh W)
               as ([[rc' bytes'] g1'] & gh1' & es & EL' & _ & _ & _ & _ & _ & _ & _ & _ & W1 & (_ & MO1 & CE & LB)).
             pose proof (eq_trans (eq_sym EL) EL') as EQ. injection EQ as <- <- <- <-.
             cbn [fst snd] in MO1, CE, LB.
             destruct (F.gz_load_fl ZHooksD.G0 strerr g len gh ((rc, bytes), g1) gh1 (F.sysok_of_wf _ W) L0 EL)
               as (_ & _ & LF1 & LB2 & LD). cbn [fst snd] in LF1, LB2, LD.
             pose proof (GzReadFacts.gz_load_m_keeps strerr _ _ _ len gh rc bytes g1 gh1 EL) as KP.
             assert (RH1 : GzReadM.gz_rhinv g1) by (destruct KP as (_ & _ & _ & _ & _ & _ & K7); exact (K7 RH)).
             pose proof CE as CE0.
             destruct CE as (_ & _ & _ & _ & _ & _ & _ & _ & CA & _ & CH & _ & CW & _).
             assert (QG : F.qm g1 gh1 = F.qm g gh - 2 * Z.of_nat (length bytes)) by (unfold F.qm; rewrite LD, CA; lia).
             assert (J1 : F.fj g1 gh1).
             { split; [exact (conj RH1 MO1)|]. split; [exact (F.rdW_core g1 g CE0 RW)|].
               split; [exact W1|]. split; [intros _; rewrite CA; exact A0|].
               pose proof (F.qm_nonneg g gh RH). lia. }
             destruct (PF.gz_load_pos_skip hk0 g len gh ((rc, bytes), g1) gh1 EL) as (K1 & K2). cbn [snd] in K1, K2.
             assert (SK : SysState.s64 (gz_pos g1 + Z.of_nat (length bytes)) = gz_pos g + Z.of_nat (length bytes))
               by (rewrite K1; apply PF.s64_id; lia).
             pose proof (F.xfer_pos_fj g1 gh1 (SysState.s64 (gz_pos g1 + Z.of_nat (length bytes))) J1) as J2.
             destruct ((len - Z.of_nat (length bytes) =? 0) || (rc =? -1)) eqn:X.
             ++ apply GzReadCP0.sret_mret in H as (-> & ->). cbn [snd]. split; [exact J2|].
                cbn [gz_pos gz_have gz_skip GzReadM.gz_set_xfer gz_set_skip gz_set_x gz_set_pos gz_set_next gz_set_have].
                rewrite SK, CH, HV, K2. split; [lia|]. split; [reflexivity | lia].
             ++ apply orb_false_iff in X as (X1 & _). apply Z.eqb_neq in X1.
                apply IH with (T := T) in H; [ | exact J2 | exact LF | lia | | | exact TB].
                ** destruct H as (J3 & P3 & S3 & L3). split; [exact J3|]. split; [exact P3|].
                   cbn [gz_pos gz_have gz_skip GzReadM.gz_set_xfer gz_set_skip gz_set_x gz_set_pos gz_set_next gz_set_have]
                     in S3, L3.
                   rewrite SK, CH, HV in L3. rewrite K2 in S3. split; [exact S3 | lia].
                ** cbn [gz_pos gz_have gz_skip GzReadM.gz_set_xfer gz_set_skip gz_set_x gz_set_pos gz_set_next gz_set_have].
                   rewrite SK, CH, HV. lia.
                ** cbn [gz_pos gz_have gz_skip GzReadM.gz_set_xfer gz_set_skip gz_set_x gz_set_pos gz_set_next gz_set_have].
                   rewrite SK. lia.
          --  
             apply Z.eqb_neq in HC.
             assert (HG : gz_how g = GZIP).
             { pose proof RH as (_ & R2 & _). apply orb_false_iff in FB as (FB1 & _). apply Z.eqb_neq in FB1.
               destruct R2 as [R2|[R2|R2]]; [contradiction | contradiction | exact R2]. }
             assert (D : RP.dinv g) by exact (GzReadTurnPf.dinv_entry g RH MO RW HG).
             apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & E1 & H). cbv beta iota zeta in H.
             destruct (GzReadRunPd.gz_decomp_user_runW g f len ltac:(lia) ltac:(unfold GZ_RD_LEN_MAX in L; lia)
                         (conj (conj RH HV) MO) RW HG gh W)
               as ([[rc' bytes'] g1'] & gh1' & es & E10 & _ & _ & _ & _ & _ & _ & _ & _ & W1 & ((RHE1 & _ & _) & RW1)).
             pose proof (eq_trans (eq_sym E1) E10) as EQ. injection EQ as <- <- <- <-.
             unfold GzReadFuel.rd_decomp in E1. cbv beta in E1.
             pose proof (F.qm_nonneg g gh RH) as Q0. pose proof (F.size_bound g RH) as SB.
             assert (DMf : F.dm g gh len [] < Z.of_nat f).
             { pose proof F.GZ_RD_FUEL_Z as G1. apply (proj1 (Nat2Z.inj_le _ _)) in LF.
               unfold F.dm in *. cbn [length Z.of_nat] in *.
               unfold F.QMAX, GZ_RD_FILE_MAX, GZ_RD_BUF_MAX, GZ_RD_LEN_MAX in *. lia. }
             destruct (F.duser_exit ZHooksD.G0 f g gh len ((rc, bytes), g1) gh1 D W
                         ltac:(unfold GZ_RD_LEN_MAX in L; lia) DMf E1) as (DQ & DF & DL & DH & DX).
             cbn [fst snd] in DQ, DF, DL, DH, DX.
             assert (NC : gz_how g <> COPY) by (rewrite HG; exact (fun Y => GzReadCP0.copy_not_gzip (eq_sym Y))).
             pose proof (GzReadCP0.gz_decomp_cp0 strerr hk0 f g GzToUser len gh ((rc, bytes), g1) gh1 NC E1) as NC1.
             cbn [snd] in NC1.
             assert (J1 : F.fj (gz_set_have 0 g1) gh1).
             { split; [exact RHE1|]. split; [exact RW1|]. split; [exact W1|].
               split; [exact (GzReadCP0.not_copy_cp0 _ NC1) | unfold F.qm in *; cbn; lia]. }
             pose proof (PF.gz_decomp_pos hk0 f g GzToUser len gh ((rc, bytes), g1) gh1 E1) as K1. cbn [snd] in K1.
             pose proof (F.gz_decomp_skip ZHooksD.G0 f g GzToUser len gh ((rc, bytes), g1) gh1 E1) as K2. cbn [snd] in K2.
             assert (SK : SysState.s64 (gz_pos g1 + gz_have g1) = gz_pos g + gz_have g1)
               by (rewrite K1; apply PF.s64_id; lia).
             pose proof (F.xfer_pos_fj (gz_set_have 0 g1) gh1 (SysState.s64 (gz_pos (gz_set_have 0 g1) + gz_have g1)) J1)
               as J2.
             destruct ((len - gz_have g1 =? 0) || (rc =? -1)) eqn:X.
             ++ apply GzReadCP0.sret_mret in H as (-> & ->). cbn [snd]. split; [exact J2|].
                cbn [gz_pos gz_have gz_skip GzReadM.gz_set_xfer gz_set_skip gz_set_x gz_set_pos gz_set_next gz_set_have].
                rewrite SK, K2. split; [lia|]. split; [reflexivity | lia].
             ++ apply orb_false_iff in X as (X1 & _). apply Z.eqb_neq in X1.
                apply IH with (T := T) in H; [ | exact J2 | exact LF | lia | | | exact TB].
                ** destruct H as (J3 & P3 & S3 & L3). split; [exact J3|]. split; [exact P3|].
                   cbn [gz_pos gz_have gz_skip GzReadM.gz_set_xfer gz_set_skip gz_set_x gz_set_pos gz_set_next gz_set_have]
                     in S3, L3.
                   rewrite SK in L3. rewrite K2 in S3. split; [exact S3 | lia].
                ** cbn [gz_pos gz_have gz_skip GzReadM.gz_set_xfer gz_set_skip gz_set_x gz_set_pos gz_set_next gz_set_have].
                   rewrite SK. lia.
                ** cbn [gz_pos gz_have gz_skip GzReadM.gz_set_xfer gz_set_skip gz_set_x gz_set_pos gz_set_next gz_set_have].
                   rewrite SK. lia.
  Qed.
End ReadB.

 
Definition kb (g g1 : gzst) : Prop :=
  gz_pos g1 + gz_skip g1 <= gz_pos g + gz_skip g /\ gz_pos g + gz_have g <= gz_pos g1 + gz_have g1.

Section OpsB.
   
  Lemma pre_skip : forall sf f g gh rc0 g0 gh0, F.fj g gh -> (GZ_RD_FUEL <= f)%nat -> GzBoundS.gz_lowU g ->
    gz_pos g + gz_skip g <= GzBoundS.GZ_BND ->
    (if gz_skip g =? 0 then ZIface.sret (0, g)
     else gz_skip_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 sf f g) gh
      = MRet ((rc0, g0), gh0) ->
    F.fj g0 gh0 /\ kb g g0.
  Proof.
    intros sf f g gh rc0 g0 gh0 J LF (LS & LP) SB E. pose proof P62 as Q62. pose proof P63 as Q63.
    unfold GzBoundS.GZ_BND in SB.
    destruct (gz_skip g =? 0).
    - apply GzReadCP0.sret_mret in E as (E & ->). injection E as -> ->. split; [exact J | unfold kb; lia].
    - unfold gz_skip_m in E.
      pose proof J as ((RH & _) & _). pose proof (have_bound g RH) as HB.
      destruct (PF.skip_loop_bound sf f g gh (rc0, g0) gh0 J LF LP ltac:(unfold GZ_RD_BUF_MAX, GZ_OFF_MAX in *; lia) E)
        as (B1 & B2).
      cbn [snd] in B1, B2.
      split; [exact (F.skip_post_fj sf f g gh (rc0, g0) gh0 J LF E) | unfold kb; lia].
  Qed.

   
  Lemma pre_skip_n : forall sf f g gh rc0 g0 gh0, F.fj g gh -> (GZ_RD_FUEL <= f)%nat -> GzBoundS.gz_lowU g ->
    gz_pos g + gz_skip g <= GzBoundS.GZ_BND ->
    (if negb (gz_skip g =? 0)
     then gz_skip_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 sf f g
     else ZIface.sret (0, g)) gh = MRet ((rc0, g0), gh0) ->
    F.fj g0 gh0 /\ kb g g0.
  Proof.
    intros sf f g gh rc0 g0 gh0 J LF LU SB E. apply (pre_skip sf f g gh rc0 g0 gh0 J LF LU SB).
    destruct (gz_skip g =? 0); exact E.
  Qed.

   
  Lemma bndU_ps : forall g, GzReadM.gz_rhinv g -> GzBoundS.gz_bndU g -> gz_pos g + gz_skip g <= GzBoundS.GZ_BND.
  Proof.
    intros g RH (_ & SB). pose proof (have_bound g RH) as HB. unfold GzBoundS.gz_sum in SB. lia.
  Qed.

   
  Lemma read_m_bound : forall f sf len g gh r gh', F.fj g gh -> (GZ_RD_FUEL <= f)%nat -> 0 <= len <= GZ_RD_LEN_MAX ->
    GzBoundS.gz_bndU g ->
    gz_read_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 f sf f len g gh = MRet (r, gh') ->
    GzBoundS.gz_lowU (snd r) /\ GzBoundS.gz_sum (snd r) <= GzBoundS.gz_sum g + len + 2 * GZ_RD_BUF_MAX.
  Proof.
    intros f sf len g gh r gh' J LF L BU H. pose proof P62 as Q62. pose proof P63 as Q63. pose proof P21 as Q21.
    pose proof BU as ((LS & LP) & SB). unfold GzBoundS.gz_sum, GzBoundS.GZ_BND in SB.
    pose proof J as ((RH & _) & _). pose proof (have_bound g RH) as HB.
    unfold gz_read_m in H.
    destruct (len =? 0) eqn:LZ.
    { apply GzReadCP0.sret_mret in H as (-> & ->). cbn [snd]. unfold GzBoundS.gz_lowU, GzBoundS.gz_sum.
      unfold GZ_RD_BUF_MAX in *. split; [split; lia | lia]. }
    apply Z.eqb_neq in LZ.
    apply GzReadCP0.sbind_mret in H as ([rc0 g0] & gh0 & E0 & H). cbv beta iota in H.
    destruct (pre_skip sf f g gh rc0 g0 gh0 J LF (proj1 BU) (bndU_ps g RH BU) E0) as (J0 & K01 & K02).
    pose proof J0 as ((RH0 & _) & _). pose proof (have_bound g0 RH0) as HB0.
    pose proof RH0 as (_ & _ & _ & _ & _ & _ & _ & S0 & _).
    destruct (rc0 =? -1).
    { apply GzReadCP0.sret_mret in H as (-> & ->). cbn [snd]. unfold GzBoundS.gz_lowU, GzBoundS.gz_sum.
      unfold GZ_RD_BUF_MAX in *. split; [split; lia | lia]. }
    apply GzReadCP0.sbind_mret in H as ([bytes g1] & gh1 & E1 & H). cbv beta iota zeta in H.
    apply GzReadCP0.sret_mret in H as (-> & ->). cbn [snd].
    destruct (rl_bound f f len [] g0 gh0 (bytes, g1) gh1 (gz_pos g0 + len) J0 LF ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(unfold GZ_RD_LEN_MAX, GZ_RD_BUF_MAX in *; lia) E1) as (J1 & P1 & S1 & L1).
    cbn [snd] in J1, P1, S1, L1.
    pose proof J1 as ((RH1 & _) & _). pose proof (have_bound g1 RH1) as HB1.
    pose proof RH1 as (_ & _ & _ & _ & _ & _ & _ & S1' & _).
    unfold GZ_RD_BUF_MAX in *.
    match goal with |- context [if ?c then _ else _] => destruct c end;
      unfold GzBoundS.gz_lowU, GzBoundS.gz_sum; cbn [gz_pos gz_skip gz_have gz_set_past]; (split; [split; lia | lia]).
  Qed.

   
  Lemma gzread_m_bound : forall f sf len g gh r gh', F.fj g gh -> (GZ_RD_FUEL <= f)%nat -> 0 <= len <= GZ_RD_LEN_MAX ->
    GzBoundS.gz_bndU g ->
    gzread_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 f sf f len g gh = MRet (r, gh') ->
    GzBoundS.gz_lowU (snd r) /\ GzBoundS.gz_sum (snd r) <= GzBoundS.gz_sum g + len + 2 * GZ_RD_BUF_MAX.
  Proof.
    intros f sf len g gh r gh' J LF L BU H. pose proof P62 as Q62. pose proof P63 as Q63.
    pose proof BU as ((LS & LP) & SB).
    assert (TRIV : GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g <= GzBoundS.gz_sum g + len + 2 * GZ_RD_BUF_MAX)
      by (split; [exact (conj LS LP) | unfold GZ_RD_BUF_MAX; lia]).
    unfold gzread_m in H.
    destruct (negb (gz_mode g =? GZ_READ)); [apply GzReadCP0.sret_mret in H as (-> & ->); exact TRIV|].
    destruct (gz_serious g && (gz_again g =? 0) && (gz_have g =? 0));
      [apply GzReadCP0.sret_mret in H as (-> & ->); exact TRIV|].
    apply GzReadCP0.sbind_mret in H as (g0 & gh0 & E0 & H).
    assert (G0 : F.fj g0 gh0 /\ gz_pos g0 = gz_pos g /\ gz_have g0 = gz_have g /\ gz_skip g0 = gz_skip g).
    { destruct (negb (gz_again g =? 0)).
      - pose proof (F.gz_error_h_fj g gh Z_OK None g0 gh0 J ltac:(cbv; tauto) E0) as J0.
        destruct (PF.gz_error_h_phk hk0 _ _ _ _ _ _ E0) as (K1 & K2).
        exact (conj J0 (conj K1 (conj K2 (F.gz_error_h_skip ZHooksD.G0 _ _ _ _ _ _ E0)))).
      - apply GzReadCP0.sret_mret in E0 as (-> & ->). exact (conj J (conj eq_refl (conj eq_refl eq_refl))). }
    destruct G0 as (J0 & K1 & K2 & K3).
    assert (SU0 : GzBoundS.gz_sum g0 = GzBoundS.gz_sum g) by (unfold GzBoundS.gz_sum; rewrite K1, K2, K3; reflexivity).
    assert (BU0 : GzBoundS.gz_bndU g0).
    { unfold GzBoundS.gz_bndU, GzBoundS.gz_lowU. rewrite SU0, K1, K2, K3. exact BU. }
    replace (2147483648 <=? len) with false in H by (symmetry; apply Z.leb_gt; unfold GZ_RD_LEN_MAX in L; lia).
    apply GzReadCP0.sbind_mret in H as ([bytes g1] & gh1 & E1 & H). cbv beta iota in H.
    destruct (read_m_bound f sf len g0 gh0 (bytes, g1) gh1 J0 LF L BU0 E1) as (B1 & B2). cbn [snd] in B1, B2.
    rewrite SU0 in B2.
    assert (FIN : forall g2, gz_pos g2 = gz_pos g1 -> gz_have g2 = gz_have g1 -> gz_skip g2 = gz_skip g1 ->
                  GzBoundS.gz_lowU g2 /\ GzBoundS.gz_sum g2 <= GzBoundS.gz_sum g + len + 2 * GZ_RD_BUF_MAX).
    { intros g2 E2 E3 E4. unfold GzBoundS.gz_lowU, GzBoundS.gz_sum in *. rewrite E2, E3, E4. exact (conj B1 B2). }
    destruct ((length bytes =? 0)%nat).
    - destruct (gz_serious g1); [apply GzReadCP0.sret_mret in H as (-> & ->); exact (FIN g1 eq_refl eq_refl eq_refl)|].
      destruct (negb (gz_again g1 =? 0)).
      + apply GzReadCP0.sbind_mret in H as (e & gh2 & _ & H). apply GzReadCP0.sbind_mret in H as (g2 & gh3 & E3 & H).
        apply GzReadCP0.sret_mret in H as (-> & ->). cbn [snd].
        destruct (PF.gz_error_h_phk hk0 _ _ _ _ _ _ E3) as (K4 & K5).
        exact (FIN g2 K4 K5 (F.gz_error_h_skip ZHooksD.G0 _ _ _ _ _ _ E3)).
      + apply GzReadCP0.sret_mret in H as (-> & ->). exact (FIN g1 eq_refl eq_refl eq_refl).
    - apply GzReadCP0.sret_mret in H as (-> & ->). exact (FIN g1 eq_refl eq_refl eq_refl).
  Qed.
End OpsB.

 
Lemma fj_of_spre : forall g gh, GzRdStepS.rd_spre g gh -> F.fj g gh /\ GzBoundS.gz_bndU g.
Proof. intros g gh (RHE & RW & CP & BU & W & F2). split; [exact (F.fj_intro g gh RHE RW W CP F2) | exact BU]. Qed.

Lemma step_of : forall g g1 len, 0 <= len <= GZ_RD_LEN_MAX ->
  GzBoundS.gz_lowU g1 /\ GzBoundS.gz_sum g1 <= GzBoundS.gz_sum g + len + 2 * GZ_RD_BUF_MAX -> GzRdStepS.gz_rstep g g1.
Proof.
  intros g g1 len L (B1 & B2). pose proof P21 as Q21. split; [exact B1|]. unfold GzBoundS.GZ_STEP.
  unfold GZ_RD_LEN_MAX, GZ_RD_BUF_MAX in *. lia.
Qed.

Lemma gzread_rstep : GzRdStepS.gzread_rstep_stmt.
Proof.
  intros g gh len f sf r gh' SP LF LS L H. destruct (fj_of_spre g gh SP) as (J & BU).
  unfold GzReadFuelS.rd_gzread2 in H. exact (step_of g (snd r) len L (gzread_m_bound f sf len g gh r gh' J LF L BU H)).
Qed.

 
Lemma again_clear_b : forall g gh g1 gh1, F.fj g gh ->
  (if negb (gz_again g =? 0) then GzErrorS.gz_error_h hk0 g Z_OK None else ZIface.sret g) gh = MRet (g1, gh1) ->
  F.fj g1 gh1 /\ gz_pos g1 = gz_pos g /\ gz_have g1 = gz_have g /\ gz_skip g1 = gz_skip g.
Proof.
  intros g gh g1 gh1 J E. destruct (negb (gz_again g =? 0)).
  - pose proof (F.gz_error_h_fj g gh Z_OK None g1 gh1 J ltac:(cbv; tauto) E) as J1.
    destruct (PF.gz_error_h_phk hk0 _ _ _ _ _ _ E) as (K1 & K2).
    exact (conj J1 (conj K1 (conj K2 (F.gz_error_h_skip ZHooksD.G0 _ _ _ _ _ _ E)))).
  - apply GzReadCP0.sret_mret in E as (-> & ->). exact (conj J (conj eq_refl (conj eq_refl eq_refl))).
Qed.

 
Lemma bndU_eq : forall g g1, gz_pos g1 = gz_pos g -> gz_have g1 = gz_have g -> gz_skip g1 = gz_skip g ->
  GzBoundS.gz_bndU g -> GzBoundS.gz_bndU g1 /\ GzBoundS.gz_sum g1 = GzBoundS.gz_sum g.
Proof.
  intros g g1 E1 E2 E3 B. unfold GzBoundS.gz_bndU, GzBoundS.gz_lowU, GzBoundS.gz_sum in *. rewrite E1, E2, E3.
  split; [exact B | reflexivity].
Qed.

 
Lemma step_same : forall g g1, GzBoundS.gz_lowU g -> gz_pos g1 = gz_pos g -> gz_have g1 = gz_have g ->
  gz_skip g1 = gz_skip g -> GzRdStepS.gz_rstep g g1.
Proof.
  intros g g1 (L1 & L2) E1 E2 E3. pose proof P21 as Q21.
  unfold GzRdStepS.gz_rstep, GzBoundS.gz_lowU, GzBoundS.gz_sum, GzBoundS.GZ_STEP. rewrite E1, E2, E3.
  split; [split; lia | lia].
Qed.

Lemma gzgetc_rstep : GzRdStepS.gzgetc_rstep_stmt.
Proof.
  intros g gh f sf r gh' SP LF LS H. destruct (fj_of_spre g gh SP) as (J & BU).
  pose proof P62 as Q62. pose proof P63 as Q63. pose proof P21 as Q21.
  pose proof BU as (LU & _).
  unfold GzReadFuelS.rd_getc2, GzRdOpsM.gzgetc_m, GzRdOpsM.gz_again_clear in H.
  destruct (negb (gz_mode g =? GZ_READ));
    [apply GzReadCP0.sret_mret in H as (-> & ->); exact (step_same g g LU eq_refl eq_refl eq_refl)|].
  destruct (gz_serious g && (gz_again g =? 0) && (gz_have g =? 0));
    [apply GzReadCP0.sret_mret in H as (-> & ->); exact (step_same g g LU eq_refl eq_refl eq_refl)|].
  apply GzReadCP0.sbind_mret in H as (g1 & gh1 & E1 & H).
  destruct (again_clear_b g gh g1 gh1 J E1) as (J1 & K1 & K2 & K3).
  destruct (bndU_eq g g1 K1 K2 K3 BU) as (BU1 & SU1).
  cbv beta in H.
  destruct (negb (gz_have g1 =? 0)) eqn:HV.
  - apply GzReadCP0.sret_mret in H as (-> & ->). cbn [snd].
    apply negb_true_iff, Z.eqb_neq in HV.
    pose proof BU1 as ((LS1 & LP1) & SB1). unfold GzBoundS.gz_sum, GzBoundS.GZ_BND in SB1.
    pose proof J1 as ((RH1 & _) & _). pose proof (have_bound g1 RH1) as HB1.
    assert (SK : SysState.s64 (gz_pos g1 + 1) = gz_pos g1 + 1) by (apply PF.s64_id; unfold GZ_RD_BUF_MAX in HB1; lia).
    unfold GzRdOpsM.gz_take1, GzRdStepS.gz_rstep, GzBoundS.gz_lowU, GzBoundS.gz_sum, GzBoundS.GZ_STEP.
    cbn [gz_pos gz_have gz_skip gz_set_x gz_set_pos gz_set_next gz_set_have]. rewrite SK.
    unfold GzBoundS.gz_sum in SU1. split; [split; lia | lia].
  - apply GzReadCP0.sbind_mret in H as ([bytes g2] & gh2 & E2 & H). cbv beta in H.
    assert (SN : snd r = g2) by (destruct bytes; cbn [fst snd] in H; apply GzReadCP0.sret_mret in H as (-> & _); reflexivity).
    rewrite SN.
    destruct (read_m_bound f sf 1 g1 gh1 (bytes, g2) gh2 J1 LF ltac:(unfold GZ_RD_LEN_MAX; lia) BU1 E2) as (B1 & B2).
    cbn [snd] in B1, B2. rewrite SU1 in B2. apply (step_of g g2 1); [unfold GZ_RD_LEN_MAX; lia | exact (conj B1 B2)].
Qed.

Lemma gzfread_rstep : GzRdStepS.gzfread_rstep_stmt.
Proof.
  intros g gh size nitems f sf r gh' SP LF LS S0 N0 SN H. destruct (fj_of_spre g gh SP) as (J & BU).
  pose proof BU as (LU & _).
  unfold GzReadFuelS.rd_fread2, GzRdOpsM.gzfread_m, GzRdOpsM.gz_again_clear in H.
  destruct (negb (gz_mode g =? GZ_READ));
    [apply GzReadCP0.sret_mret in H as (-> & ->); exact (step_same g g LU eq_refl eq_refl eq_refl)|].
  destruct (gz_serious g && (gz_again g =? 0) && (gz_have g =? 0));
    [apply GzReadCP0.sret_mret in H as (-> & ->); exact (step_same g g LU eq_refl eq_refl eq_refl)|].
  apply GzReadCP0.sbind_mret in H as (g1 & gh1 & E1 & H).
  destruct (again_clear_b g gh g1 gh1 J E1) as (J1 & K1 & K2 & K3).
  destruct (bndU_eq g g1 K1 K2 K3 BU) as (BU1 & SU1).
  cbv beta in H.
  destruct (negb (size =? 0) && (2 ^ 64 <=? size * nitems)) eqn:OV.
  - destruct (gz_serious g1); [apply GzReadCP0.sret_mret in H as (-> & ->); exact (step_same g g1 LU K1 K2 K3)|].
    apply GzReadCP0.sbind_mret in H as (g2 & gh2 & E2 & H). apply GzReadCP0.sret_mret in H as (-> & ->). cbn [snd].
    destruct (PF.gz_error_h_phk hk0 _ _ _ _ _ _ E2) as (K4 & K5).
    exact (step_same g g2 LU (eq_trans K4 K1) (eq_trans K5 K2) (eq_trans (F.gz_error_h_skip ZHooksD.G0 _ _ _ _ _ _ E2) K3)).
  - destruct (size * nitems =? 0) eqn:SZ; [apply GzReadCP0.sret_mret in H as (-> & ->); exact (step_same g g1 LU K1 K2 K3)|].
    apply Z.eqb_neq in SZ.
    assert (L : 0 <= size * nitems <= GZ_RD_LEN_MAX).
    { split; [apply Z.mul_nonneg_nonneg; assumption|].
      apply andb_false_iff in OV as [OV|OV].
      - apply negb_false_iff, Z.eqb_eq in OV. subst size. cbn in SZ. contradiction.
      - apply Z.leb_gt in OV. destruct SN as [SN|SN]; [exact SN | lia]. }
    apply GzReadCP0.sbind_mret in H as ([bytes g2] & gh2 & E2 & H). apply GzReadCP0.sret_mret in H as (-> & ->). cbn [snd].
    destruct (read_m_bound f sf (size * nitems) g1 gh1 (bytes, g2) gh2 J1 LF L BU1 E2) as (B1 & B2).
    cbn [snd] in B1, B2. rewrite SU1 in B2. exact (step_of g g2 (size * nitems) L (conj B1 B2)).
Qed.

 
Lemma step_kb2 : forall g h h', GzBoundS.gz_lowU g -> GzReadM.gz_rhinv g -> GzReadM.gz_rhinv h -> kb g h ->
  gz_pos h' + gz_have h' = gz_pos h + gz_have h -> gz_skip h' = gz_skip h -> GzRdStepS.gz_rstep g h'.
Proof.
  intros g h h' (LS & LP) RHg RHh (K1 & K2) E1 E2. pose proof P21 as Q21.
  pose proof (have_bound g RHg) as HBg. pose proof (have_bound h RHh) as HBh.
  pose proof RHh as (_ & _ & _ & _ & _ & _ & _ & S8 & _).
  unfold GzRdStepS.gz_rstep, GzBoundS.gz_lowU, GzBoundS.gz_sum, GzBoundS.GZ_STEP. unfold GZ_RD_BUF_MAX in *.
  rewrite E2. split; [split; lia | lia].
Qed.

Lemma step_kb : forall g h, GzBoundS.gz_lowU g -> GzReadM.gz_rhinv g -> GzReadM.gz_rhinv h -> kb g h ->
  GzRdStepS.gz_rstep g h.
Proof. intros g h LU RHg RHh K. exact (step_kb2 g h h LU RHg RHh K eq_refl eq_refl). Qed.

Lemma gzungetc_rstep : GzRdStepS.gzungetc_rstep_stmt.
Proof.
  intros g gh c f sf r gh' SP LF LS H. destruct (fj_of_spre g gh SP) as (J & BU).
  pose proof P62 as Q62. pose proof P63 as Q63. pose proof P21 as Q21.
  pose proof BU as (LU & _). pose proof J as ((RH & MO) & RW & W & CP & QB).
  pose proof (bndU_ps g RH BU) as PS0. unfold GzBoundS.GZ_BND in PS0.
  unfold GzReadFuelS.rd_ungetc2, GzRdOpsM.gzungetc_m, GzRdOpsM.gz_again_clear in H.
  destruct (negb (gz_mode g =? GZ_READ));
    [apply GzReadCP0.sret_mret in H as (-> & ->); exact (step_same g g LU eq_refl eq_refl eq_refl)|].
  apply GzReadCP0.sbind_mret in H as (g1 & gh1 & E1 & H).
   
  assert (G1 : F.fj g1 gh1 /\ kb g g1).
  { destruct ((gz_how g =? LOOK) && (gz_have g =? 0)) eqn:LH.
    - apply andb_prop in LH as (HL & H0). apply Z.eqb_eq in HL, H0.
      apply GzReadCP0.sbind_mret in E1 as ([rc g1x] & gh1x & EL & E1).
      apply GzReadCP0.sret_mret in E1 as (E1a & E1b). cbn [snd] in E1a. subst g1 gh1.
      destruct (GzReadRunPd.gz_look_runW g (conj (conj RH H0) MO) RW gh W)
        as ([rc' g1'] & gh1' & es & EL' & _ & _ & _ & _ & _ & _ & _ & _ & W1 & ((RHE1 & _ & _) & RW1)).
      pose proof (eq_trans (eq_sym EL) EL') as EQ. injection EQ as <- <- <-.
      assert (NC : gz_how g <> COPY) by (rewrite HL; exact (fun X => GzReadCP0.copy_not_look (eq_sym X))).
      pose proof (GzReadCP0.gz_look_cp0 strerr hk0 g gh (rc, g1x) gh1x NC EL) as CP1. cbn [snd] in CP1.
      destruct (F.look_exit ZHooksD.G0 g gh (rc, g1x) gh1x RH W EL) as (LQ & _). cbn [snd] in LQ.
      pose proof (PF.gz_look_pos hk0 g gh (rc, g1x) gh1x EL) as K1. cbn [snd] in K1.
      pose proof (F.gz_look_skip ZHooksD.G0 g gh (rc, g1x) gh1x EL) as K2. cbn [snd] in K2.
      pose proof RHE1 as (RH1 & _). pose proof (have_bound g1x RH1) as HB1.
      split.
      + split; [exact RHE1|]. split; [exact RW1|]. split; [exact W1|]. split; [exact CP1 | lia].
      + unfold kb. rewrite K1, K2, H0. lia.
    - apply GzReadCP0.sret_mret in E1 as (-> & ->). split; [exact J | unfold kb; lia]. }
  destruct G1 as (J1 & KB1). pose proof J1 as ((RH1 & _) & _).
  cbv beta in H.
  destruct (gz_serious g1 && (gz_again g1 =? 0) && (gz_size g1 =? 0)).
  { apply GzReadCP0.sret_mret in H as (-> & ->). exact (step_kb g g1 LU RH RH1 KB1). }
  apply GzReadCP0.sbind_mret in H as (g2 & gh2 & E2 & H).
  destruct (again_clear_b g1 gh1 g2 gh2 J1 E2) as (J2 & K21 & K22 & K23).
  assert (KB2 : kb g g2) by (unfold kb in *; rewrite K21, K22, K23; exact KB1).
  pose proof J2 as ((RH2 & _) & _). pose proof RH2 as (_ & _ & _ & _ & _ & _ & _ & S82 & _).
  assert (LU2 : GzBoundS.gz_lowU g2).
  { unfold GzBoundS.gz_lowU. destruct KB2 as (_ & B2). destruct LU as (_ & LP). split; lia. }
  assert (PS2 : gz_pos g2 + gz_skip g2 <= GzBoundS.GZ_BND).
  { destruct KB2 as (B1 & _). unfold GzBoundS.GZ_BND. lia. }
  cbv beta in H.
  apply GzReadCP0.sbind_mret in H as ([rc g3] & gh3 & E3 & H). cbv beta iota zeta in H.
  destruct (pre_skip_n sf f g2 gh2 rc g3 gh3 J2 LF LU2 PS2 E3) as (J3 & KB23).
  assert (KB3 : kb g g3) by (unfold kb in *; lia).
  pose proof J3 as ((RH3 & _) & _). pose proof (have_bound g3 RH3) as HB3.
  pose proof RH3 as (_ & _ & _ & _ & _ & _ & _ & S83 & _). unfold GZ_RD_BUF_MAX in HB3.
  cbn [fst snd] in H.
  destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & ->); exact (step_kb g g3 LU RH RH3 KB3)|].
  destruct (c <? 0); [apply GzReadCP0.sret_mret in H as (-> & ->); exact (step_kb g g3 LU RH RH3 KB3)|].
  destruct (gz_have g3 =? 0) eqn:H30.
  {  
    apply Z.eqb_eq in H30. apply GzReadCP0.sret_mret in H as (-> & ->). cbn [snd].
    pose proof KB3 as (B1 & B2). pose proof LU as (LS0 & LP0).
    assert (SK : SysState.s64 (gz_pos g3 - 1) = gz_pos g3 - 1) by (apply PF.s64_id; lia).
    apply (step_kb2 g g3 _ LU RH RH3 KB3); unfold GzRdOpsM.gz_push_empty, GzRdOpsM.gz_put_out, GzRdOpsM.gz_map_out;
      cbn [gz_pos gz_have gz_skip gz_set_past gz_set_x gz_set_pos gz_set_next gz_set_have gz_set_out].
    - rewrite SK, H30. lia.
    - reflexivity. }
  destruct (gz_have g3 =? 2 * gz_size g3).
  { destruct (gz_serious g3); [apply GzReadCP0.sret_mret in H as (-> & ->); exact (step_kb g g3 LU RH RH3 KB3)|].
    apply GzReadCP0.sbind_mret in H as (g4 & gh4 & E4 & H). apply GzReadCP0.sret_mret in H as (-> & ->). cbn [snd].
    destruct (PF.gz_error_h_phk hk0 _ _ _ _ _ _ E4) as (K41 & K42).
    apply (step_kb2 g g3 g4 LU RH RH3 KB3); [rewrite K41, K42; reflexivity | exact (F.gz_error_h_skip ZHooksD.G0 _ _ _ _ _ _ E4)]. }
   
  apply GzReadCP0.sret_mret in H as (-> & ->). cbn [snd].
  assert (F5 : forall g5, g5 = (if gz_next g3 =? 0 then GzRdOpsM.gz_slide g3 else g3) ->
               gz_pos g5 = gz_pos g3 /\ gz_have g5 = gz_have g3 /\ gz_skip g5 = gz_skip g3).
  { intros g5 ->. destruct (gz_next g3 =? 0); [|split; [reflexivity | split; reflexivity]].
    unfold GzRdOpsM.gz_slide, GzRdOpsM.gz_map_out.
    cbn [gz_pos gz_have gz_skip gz_set_x gz_set_pos gz_set_next gz_set_have gz_set_out]. split; [reflexivity | split; reflexivity]. }
  destruct (F5 _ eq_refl) as (F51 & F52 & F53).
  pose proof KB3 as (B1 & B2). pose proof LU as (LS0 & LP0).
  assert (SK : SysState.s64 (gz_pos (if gz_next g3 =? 0 then GzRdOpsM.gz_slide g3 else g3) - 1)
               = gz_pos (if gz_next g3 =? 0 then GzRdOpsM.gz_slide g3 else g3) - 1)
    by (rewrite F51; apply PF.s64_id; lia).
  apply (step_kb2 g g3 _ LU RH RH3 KB3); unfold GzRdOpsM.gz_push, GzRdOpsM.gz_put_out, GzRdOpsM.gz_map_out;
    cbn [gz_pos gz_have gz_skip gz_set_past gz_set_x gz_set_pos gz_set_next gz_set_have gz_set_out].
  - rewrite SK, F51, F52. lia.
  - exact F53.
Qed.
