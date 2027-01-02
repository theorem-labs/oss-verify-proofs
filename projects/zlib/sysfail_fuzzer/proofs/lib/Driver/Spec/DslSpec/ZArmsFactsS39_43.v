(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState GzCloseRunNoWf ZHooksS StrError GzErrorS GzReadM GzReadFuel.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio PState KEv ModelInv
  LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslLogic DslRunDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure SpineFactsP LiveD SpineFactsL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef LibInvD ZArmsD ZArmsGenS48 LibInvZtEs ArmKitP ArmKitL
  ZLiftSFacts ZLiftSFactsP ZKillGzFactsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadArmS GzRdArmsS GzGetsArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunS GzRunBig GzRunBigPf GzRunFacts GzWriteRun GzRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepGz ZKillGzFactsQ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS ZArmsModelSD ZArmsFactsS28_34.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsWalkS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Unset Lia Cache.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation libinvS := ZArmsModelSD.libinvSD.
#[local] Abbreviation ZKD := ZArmsModelS.ZKD.
#[local] Abbreviation ZKI := ZArmsModelS.ZKI.
#[local] Abbreviation ZKG := ZArmsModelS.ZKG.
#[local] Abbreviation OIG g := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_gz g)).
#[local] Abbreviation KH_hget := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_hget.
#[local] Abbreviation KH_choice := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_choice.
#[local] Abbreviation KH_bounded := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_bounded.
#[local] Abbreviation KH_flag := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.KH_flag.
#[local] Abbreviation KB_hget := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepS.KB_hget.
#[local] Abbreviation KB_choice := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepS.KB_choice.
#[local] Abbreviation KB_flag := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepS.KB_flag.
#[local] Abbreviation KB_bounded := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZ.KB_bounded.

Local Ltac skip_to_dinv := repeat (match goal with |- dinv _ -> _ => fail 1 | |- _ -> _ => intros _ end).
Local Ltac wf_at d H := first [exact (H ltac:(lia)) | exact (proj1 (H ltac:(lia)))].

 
 
 
Definition M39 (len : Z) (g : GzStateS.gzst) : GH -> SMG (Z * list Z * GzStateS.gzst) :=
  fun hk => GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
              (@GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL) hk GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g)
              GzReadM.GZ_RD_FUEL len g.

Definition RUN39_stmt : Prop :=
  forall (g : GzStateS.gzst) (len : Z), OIG g -> 0 <= len <= Z.of_N SC_IO ->
    (exists j, GzRunS.gz_runS 9 j ZHooksD.G0 (M39 len g) (GzStateS.gz_blks g)
       (fun r kept => List.NoDup kept -> Permutation (GzStateS.gz_blks (snd r)) kept /\ OIG (snd r)))
    /\ GzRunBig.gz_big_run g (M39 len g).

 
 
 
#[local] Abbreviation LKS := (fun G => @GzReadFuel.rd_look StrError.strerror_m G).
#[local] Abbreviation DCS := (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G).

Definition M40 (size nitems : Z) (g : GzStateS.gzst) : GH -> SMG (Z * list Z * GzStateS.gzst) :=
  fun hk => GzRdOpsM.gzfread_m StrError.strerror_m (@GzErrorS.gz_error_h) LKS DCS hk GzReadM.GZ_RD_FUEL
              (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL size nitems g.
Definition RUN40_stmt : Prop :=
  forall (g : GzStateS.gzst) (size nitems : Z), OIG g -> 0 <= size -> 0 <= nitems ->
    (exists j, GzRunS.gz_runS 9 j ZHooksD.G0 (M40 size nitems g) (GzStateS.gz_blks g)
       (fun r kept => List.NoDup kept -> Permutation (GzStateS.gz_blks (snd r)) kept /\ OIG (snd r)))
    /\ GzRunBig.gz_big_run g (M40 size nitems g).

Definition M41 (v : N) (g : GzStateS.gzst) : GH -> SMG (Z * GzStateS.gzst) :=
  fun hk => if (v =? 0)%N
            then GzRdOpsM.gzgetc_macro_m StrError.strerror_m (@GzErrorS.gz_error_h) LKS DCS hk GzReadM.GZ_RD_FUEL
                   (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL g
            else GzRdOpsM.gzgetc_m StrError.strerror_m (@GzErrorS.gz_error_h) LKS DCS hk GzReadM.GZ_RD_FUEL
                   (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL g.
Definition RUN41_stmt : Prop :=
  forall (g : GzStateS.gzst) (v : N), OIG g -> (v < 2)%N ->
    (exists j, GzRunS.gz_runS 9 j ZHooksD.G0 (M41 v g) (GzStateS.gz_blks g)
       (fun r kept => List.NoDup kept -> Permutation (GzStateS.gz_blks (snd r)) kept /\ OIG (snd r)))
    /\ GzRunBig.gz_big_run g (M41 v g).

Definition M42 (c : Z) (g : GzStateS.gzst) : GH -> SMG (Z * GzStateS.gzst) :=
  fun hk => GzRdOpsM.gzungetc_m StrError.strerror_m (@GzErrorS.gz_error_h) LKS DCS hk (GzRdSFuel.GZ_RD_SFUEL g)
              GzReadM.GZ_RD_FUEL c g.
Definition RUN42_stmt : Prop :=
  forall (g : GzStateS.gzst) (c : Z), OIG g -> -1 <= c <= 256 ->
    (exists j, GzRunS.gz_runS 12 j ZHooksD.G0 (M42 c g) (GzStateS.gz_blks g)
       (fun r kept => List.NoDup kept -> Permutation (GzStateS.gz_blks (snd r)) kept /\ OIG (snd r)))
    /\ GzRunBig.gz_big_run g (M42 c g).

 
Definition M43 (len : Z) (g : GzStateS.gzst) : GH -> SMG (option (list Z) * GzStateS.gzst) :=
  fun hk => GzGetsM.gzgets_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
              (@GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL) hk (GzRdSFuel.GZ_RD_SFUEL g)
              GzReadM.GZ_RD_FUEL len g.
Definition RUN43_stmt : Prop :=
  forall (g : GzStateS.gzst) (len : Z), OIG g -> 0 <= len <= Z.of_N SC_IO ->
    (exists j, GzRunS.gz_runS 8 j ZHooksD.G0 (M43 len g) (GzStateS.gz_blks g)
       (fun r kept => List.NoDup kept -> Permutation (GzStateS.gz_blks (snd r)) kept /\ OIG (snd r)))
    /\ GzRunBig.gz_big_run g (M43 len g).


Section GzArmsS.
  Variable zstepD : N -> MDP Z.
  Hypothesis AM : arm_model zstepD ZKD ZKI ZKG libinvS.

  Lemma zsteps_39 : forall sc, ZArmsModelS.ZSTEPS sc 39%N = @GzReadArmS.op_gz_read PState bptr raw_malloc raw_free ps_so set_so_ps.
  Proof. intros sc. reflexivity. Qed.
  Lemma zsteps_40 : forall sc, ZArmsModelS.ZSTEPS sc 40%N =
    @GzRdArmsS.op_gz_fread PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h) LKS DCS.
  Proof. intros sc. reflexivity. Qed.
  Lemma zsteps_41 : forall sc, ZArmsModelS.ZSTEPS sc 41%N =
    @GzRdArmsS.op_gz_getc PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h) LKS DCS.
  Proof. intros sc. reflexivity. Qed.
  Lemma zsteps_42 : forall sc, ZArmsModelS.ZSTEPS sc 42%N =
    @GzRdArmsS.op_gz_ungetc PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h) LKS DCS.
  Proof. intros sc. reflexivity. Qed.
  Lemma zsteps_43 : forall sc, ZArmsModelS.ZSTEPS sc 43%N = @GzGetsArmS.op_gz_gets PState bptr raw_malloc raw_free ps_so set_so_ps.
  Proof. intros sc. reflexivity. Qed.

   
  Lemma keepD_raw_mf : forall X (d0 : DS) p, dinv d0 -> libinvS d0 -> d_pc d0 <= d_fe d0 ->
    d_alloc_n d0 + GZCLOSE_TICKS_S < 2^31 ->
    dspecP (atG X d0) (ZArmsD.keepD raw_malloc raw_free K_RAW p) (stG X (ArmKitP.MP libinvS GZCLOSE_TICKS_S d0)).
  Proof using AM.
    intros X d0 p D L P Hr.
    eapply (ZArmsFactsS28_34.keep_capD_mf zstepD libinvS AM X d0 K_RAW); [exact D| exact L| exact P| exact Hr| left; reflexivity|].
    vm_compute. reflexivity.
  Qed.
  Lemma keepD_raw_mfL : forall X (d0 : DS) p, dinv d0 -> libinvS d0 -> d_pc d0 <= d_fe d0 ->
    d_alloc_n d0 + GZCLOSE_TICKS_S < 2^31 ->
    dspecL (atQ X d0) (ZArmsD.keepD raw_malloc raw_free K_RAW p) (stQ X (ArmKitL.MPL libinvS GZCLOSE_TICKS_S d0)).
  Proof using AM.
    intros X d0 p D L P Hr.
    eapply (ZArmsFactsS28_34.keep_capD_mfL zstepD libinvS AM X d0 K_RAW); [exact D| exact L| exact P| exact Hr| left; reflexivity|].
    vm_compute. reflexivity.
  Qed.

   
  Section Op39.
    Hypothesis RUN39 : RUN39_stmt.

    Lemma armPS_39_W : forall sc, ZArmsModelSD.armPSD sc 39%N.
    Proof using AM RUN39.
      intros sc d X _ _ _ Hwf0 _ D L (P & Hal & Hob).
      assert (Hwf : SysState.sys_wf (zt_sys (d_t d))) by (wf_at d Hwf0).
      rewrite zsteps_39.
      assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
      assert (HG : GZCLOSE_TICKS_S = 15) by reflexivity.
      apply (walkP_specP X 26 d); [lia|]. unfold GzReadArmS.op_gz_read.
      eapply bind_stGv.
      { eapply wk_step_keepP; [apply (wk_dsl_hget_slot zstepD AM X d K_GZ D L P)| apply KH_hget| apply KB_hget]. }
      intros w d1 [(M1 & HW) (Eh1 & Eb1 & Et1)].
      pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitP.MP_pc _ _ _ _ M1) as P1.
      eapply bind_stGv.
      { eapply wk_step_keepP; [apply (ArmKitP.dsl_bounded_mfv zstepD ZKD ZKI ZKG libinvS AM X d1 SC_IO D1 L1 P1)|
          apply KH_bounded| apply KB_bounded]. }
      intros b d2 [(Hb & M2) (Eh2 & Eb2 & Et2)].
      pose proof (wk_MP_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)) as M02. cbn [Z.add] in M02.
      pose proof M02 as (D2 & L2 & F2). pose proof (ArmKitP.MP_pc _ _ _ _ M02) as P2.
      eapply bind_stGv.
      { eapply wk_step_keepP; [| apply KH_flag| apply KB_flag].
        eapply dspecP_post; [apply (ArmKitP.dsl_flag_mf zstepD ZKD ZKI ZKG libinvS AM X d2 D2 L2 P2)|].
        intros fl d' s mo H. exact H. }
      intros keepit d3 [M3 (Eh3 & Eb3 & Et3)].
      pose proof (wk_MP_join 0 0 d d2 d3 M02 M3 ltac:(lia) ltac:(lia)) as M03. cbn [Z.add] in M03.
      pose proof M03 as (D3 & L3 & F3).
      destruct w as [[slot e]|]; [| apply (ArmKitP.ret_rc_mf libinvS X 0 26 d d3); [exact M03| lia| cbv; split; discriminate]].
      destruct (HW slot e eq_refl) as [He Hn]. subst e.
      destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ho;
        try (apply (ArmKitP.ret_rc_mf libinvS X 0 26 d d3); [exact M03| lia| cbv; split; discriminate]).
      assert (Ho3 : h_p (nthN slot (d_h d3) h_empty) = Some (ZO_gz g)) by (rewrite Eh3, Eh2; exact Ho).
      assert (Hwf3 : SysState.sys_wf (zt_sys (d_t d3))) by (rewrite Et3, Et2, Et1; exact Hwf).
      pose proof (wk_slot_OI d1 slot g L1 Ho) as HOI.
      cbv zeta.
      destruct (RUN39 g (Z.of_N b) HOI ltac:(lia)) as [[j RUN] BIG].
      eapply (zliftS_hstore_mf3W (M39 (Z.of_N b) g) _ X 0 9 j d d3 ZHooksD.G0 slot (h_n (nthN slot (d_h d1) h_empty)) g);
        [exact M03| lia| lia| lia| exact Hal| exact Hn| exact Ho3| exact Hwf3| exact RUN| | |].
      - intros a kept HRa HND. exact (HRa HND).
      - intros a es ps (gh' & Erun' & ->) Hev Hl Hnt _ HRa.
        pose proof (ArmKitP.mf_alloc_n _ _ _ F3) as Ha3.
        pose proof (wk_kept_nodup d3 slot g _ D3 L3 Ho3 Hev ltac:(lia)) as HND.
        apply (big_bigok d3 slot g (snd a) _ ps D3 L3 Ho3 Hev); [lia| exact (proj1 (HRa HND))|].
        apply gz_bigok_rev_n. exact (BIG ZHooksD.G0 (ZHooksS.gs0 d3) a gh' eq_refl Erun').
      - intros r bz g1 d4 M4. unfold znote.
        eapply (ArmKitP.note_step_mf zstepD ZKD ZKI ZKG libinvS AM _ X (0 + 9) d d4); [exact M4| lia| lia|].
        intros d5 M5.
        eapply (bind_stG _ _ X _ (ArmKitP.MP libinvS 26 d)).
        + destruct (0 <? r).
          * unfold zreport, DslPrimD.dsl_report.
            eapply (ArmKitP.note_step_mf zstepD ZKD ZKI ZKG libinvS AM _ X (0 + 9 + 1) d d5); [exact M5| lia| lia|].
            intros d6 M6. pose proof M6 as (D6 & L6 & F6). pose proof (ArmKitP.mf_alloc_n _ _ _ F6) as Ha6.
            destruct keepit.
            -- eapply (stG_weaken _ X _ (ArmKitP.MP libinvS GZCLOSE_TICKS_S d6)).
               2:{ intros d7 M7. pose proof (wk_MP_join (0 + 9 + 1 + 1) GZCLOSE_TICKS_S d d6 d7 M6 M7 ltac:(lia) ltac:(lia)) as M.
                   rewrite HG in M. exact M. }
               apply keepD_raw_mf; [exact D6| exact L6| exact (ArmKitP.MP_pc _ _ _ _ M6)| lia].
            -- eapply resG_stG; [apply ret_G|].
               split; [exact D6| split; [exact L6| exact (ArmKitP.mf_mono _ 26 _ _ F6 ltac:(lia))]].
          * pose proof M5 as (D5 & L5 & F5).
            eapply resG_stG; [apply ret_G|].
            split; [exact D5| split; [exact L5| exact (ArmKitP.mf_mono _ 26 _ _ F5 ltac:(lia))]].
        + intros [] d7 M7. apply (ArmKitP.ret_rc_mf libinvS X 26 26 d d7); [exact M7| lia|].
          destruct (r <? 0); cbv; split; discriminate.
    Qed.

    Lemma armLS_39_W : forall sc, ZArmsModelSD.armLSD sc 39%N.
    Proof using AM RUN39.
      intros sc d X _ _ _ Hwf0 _ D L (P & Hal & Hob) HX.
      assert (Hwf : SysState.sys_wf (zt_sys (d_t d))) by (wf_at d Hwf0).
      rewrite zsteps_39.
      assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
      assert (HG : GZCLOSE_TICKS_S = 15) by reflexivity.
      apply (walkL_specL X 26 d); [exact HX| lia|]. unfold GzReadArmS.op_gz_read.
      eapply bind_stQv.
      { eapply wk_step_keepL; [apply (wk_dsl_hget_slotL zstepD AM X d K_GZ D L P)| apply KH_hget| apply KB_hget]. }
      intros w d1 [(M1 & HW) (Eh1 & Eb1 & Et1)].
      pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitL.MPL_pc _ _ _ _ M1) as P1.
      eapply bind_stQv.
      { eapply wk_step_keepL; [apply (ArmKitL.dsl_bounded_mfv zstepD ZKD ZKI ZKG libinvS AM X d1 SC_IO D1 L1 P1)|
          apply KH_bounded| apply KB_bounded]. }
      intros b d2 [(Hb & M2) (Eh2 & Eb2 & Et2)].
      pose proof (wk_MPL_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)) as M02. cbn [Z.add] in M02.
      pose proof M02 as (D2 & L2 & F2). pose proof (ArmKitL.MPL_pc _ _ _ _ M02) as P2.
      eapply bind_stQv.
      { eapply wk_step_keepL; [| apply KH_flag| apply KB_flag].
        eapply dspecL_post; [apply (ArmKitL.dsl_flag_mf zstepD ZKD ZKI ZKG libinvS AM X d2 D2 L2 P2)|].
        intros fl d' s mo H. exact H. }
      intros keepit d3 [M3 (Eh3 & Eb3 & Et3)].
      pose proof (wk_MPL_join 0 0 d d2 d3 M02 M3 ltac:(lia) ltac:(lia)) as M03. cbn [Z.add] in M03.
      pose proof M03 as (D3 & L3 & F3).
      destruct w as [[slot e]|]; [| apply (ArmKitL.ret_rc_mf libinvS X 0 26 d d3); [exact M03| lia| cbv; split; discriminate]].
      destruct (HW slot e eq_refl) as [He Hn]. subst e.
      destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ho;
        try (apply (ArmKitL.ret_rc_mf libinvS X 0 26 d d3); [exact M03| lia| cbv; split; discriminate]).
      assert (Ho3 : h_p (nthN slot (d_h d3) h_empty) = Some (ZO_gz g)) by (rewrite Eh3, Eh2; exact Ho).
      assert (Hwf3 : SysState.sys_wf (zt_sys (d_t d3))) by (rewrite Et3, Et2, Et1; exact Hwf).
      pose proof (wk_slot_OI d1 slot g L1 Ho) as HOI.
      cbv zeta.
      destruct (RUN39 g (Z.of_N b) HOI ltac:(lia)) as [[j RUN] BIG].
      eapply (zliftS_hstore_mfL3W (M39 (Z.of_N b) g) _ X 0 9 j d d3 ZHooksD.G0 slot (h_n (nthN slot (d_h d1) h_empty)) g);
        [exact M03| lia| lia| lia| lia| exact Hal| exact Hn| exact Ho3| exact Hwf3| exact RUN| | |].
      - intros a kept HRa HND. exact (HRa HND).
      - intros a es ps (gh' & Erun' & ->) Hev Hl Hnt _ HRa.
        pose proof (ArmKitL.mfL_alloc_n _ _ _ F3) as Ha3.
        pose proof (wk_kept_nodup d3 slot g _ D3 L3 Ho3 Hev ltac:(lia)) as HND.
        apply (big_bigok d3 slot g (snd a) _ ps D3 L3 Ho3 Hev); [lia| exact (proj1 (HRa HND))|].
        apply gz_bigok_rev_n. exact (BIG ZHooksD.G0 (ZHooksS.gs0 d3) a gh' eq_refl Erun').
      - intros r bz g1 d4 M4. unfold znote.
        eapply (ArmKitL.note_step_mf zstepD ZKD ZKI ZKG libinvS AM _ X (0 + 9) d d4); [exact M4| lia| lia|].
        intros d5 M5.
        eapply (bind_stQ _ _ X _ (ArmKitL.MPL libinvS 26 d)).
        + destruct (0 <? r).
          * unfold zreport, DslPrimD.dsl_report.
            eapply (ArmKitL.note_step_mf zstepD ZKD ZKI ZKG libinvS AM _ X (0 + 9 + 1) d d5); [exact M5| lia| lia|].
            intros d6 M6. pose proof M6 as (D6 & L6 & F6). pose proof (ArmKitL.mfL_alloc_n _ _ _ F6) as Ha6.
            destruct keepit.
            -- eapply (stQ_weaken _ X _ (ArmKitL.MPL libinvS GZCLOSE_TICKS_S d6)).
               2:{ intros d7 M7. pose proof (wk_MPL_join (0 + 9 + 1 + 1) GZCLOSE_TICKS_S d d6 d7 M6 M7 ltac:(lia) ltac:(lia)) as M.
                   rewrite HG in M. exact M. }
               apply keepD_raw_mfL; [exact D6| exact L6| exact (ArmKitL.MPL_pc _ _ _ _ M6)| lia].
            -- eapply resQ_stQ; [apply ret_Q|].
               split; [exact D6| split; [exact L6| exact (ArmKitL.mfL_mono _ 26 _ _ F6 ltac:(lia))]].
          * pose proof M5 as (D5 & L5 & F5).
            eapply resQ_stQ; [apply ret_Q|].
            split; [exact D5| split; [exact L5| exact (ArmKitL.mfL_mono _ 26 _ _ F5 ltac:(lia))]].
        + intros [] d7 M7. apply (ArmKitL.ret_rc_mf libinvS X 26 26 d d7); [exact M7| lia|].
          destruct (r <? 0); cbv; split; discriminate.
    Qed.
  End Op39.

   
  Section Op40_42.
    Hypothesis RUN40 : RUN40_stmt.
    Hypothesis RUN41 : RUN41_stmt.
    Hypothesis RUN42 : RUN42_stmt.

    Lemma armPS_40_W : forall sc, ZArmsModelSD.armPSD sc 40%N.
    Proof using AM RUN40.
      intros sc d X _ _ _ Hwf0 _ D L (P & Hal & Hob).
      assert (Hwf : SysState.sys_wf (zt_sys (d_t d))) by (wf_at d Hwf0).
      rewrite zsteps_40.
      assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
      apply (walkP_specP X 11 d); [lia|]. unfold GzRdArmsS.op_gz_fread.
      eapply bind_stGv.
      { eapply wk_step_keepP; [apply (wk_dsl_hget_slot zstepD AM X d K_GZ D L P)| apply KH_hget| apply KB_hget]. }
      intros w d1 [(M1 & HW) (Eh1 & Eb1 & Et1)].
      pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitP.MP_pc _ _ _ _ M1) as P1.
      eapply bind_stGv.
      { eapply wk_step_keepP; [apply (ArmKitP.dsl_choice_mfv zstepD ZKD ZKI ZKG libinvS AM X d1 17 D1 L1 P1)| apply KH_choice| apply KB_choice]. }
      intros size0 d2 [(Hs0 & M2) (Eh2 & Eb2 & Et2)].
      pose proof (wk_MP_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)) as M02. cbn [Z.add] in M02.
      pose proof M02 as (D2 & L2 & F2). pose proof (ArmKitP.MP_pc _ _ _ _ M02) as P2.
      eapply bind_stGv.
      { eapply wk_step_keepP; [apply (ArmKitP.dsl_bounded_mfv zstepD ZKD ZKI ZKG libinvS AM X d2 4096 D2 L2 P2)| apply KH_bounded| apply KB_bounded]. }
      intros nitems0 d3 [(Hn0 & M3) (Eh3 & Eb3 & Et3)].
      pose proof (wk_MP_join 0 0 d d2 d3 M02 M3 ltac:(lia) ltac:(lia)) as M03. cbn [Z.add] in M03.
      pose proof M03 as (D3 & L3 & F3). pose proof (ArmKitP.MP_pc _ _ _ _ M03) as P3.
      eapply bind_stGv.
      { eapply wk_step_keepP; [| apply KH_flag| apply KB_flag].
        eapply dspecP_post; [apply (ArmKitP.dsl_flag_mf zstepD ZKD ZKI ZKG libinvS AM X d3 D3 L3 P3)|].
        intros fl d' s mo H. exact H. }
      intros ov d4 [M4 (Eh4 & Eb4 & Et4)].
      pose proof (wk_MP_join 0 0 d d3 d4 M03 M4 ltac:(lia) ltac:(lia)) as M04. cbn [Z.add] in M04.
      pose proof M04 as (D4 & L4 & F4).
      unfold GzRdArmsS.gz_of.
      destruct w as [[slot e]|]; [| apply (ArmKitP.ret_rc_mf libinvS X 0 11 d d4); [exact M04| lia| cbv; split; discriminate]].
      destruct (HW slot e eq_refl) as [He Hn]. subst e.
      destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ho;
        try (apply (ArmKitP.ret_rc_mf libinvS X 0 11 d d4); [exact M04| lia| cbv; split; discriminate]).
      assert (Ho4 : h_p (nthN slot (d_h d4) h_empty) = Some (ZO_gz g)) by (rewrite Eh4, Eh3, Eh2; exact Ho).
      assert (Hwf4 : SysState.sys_wf (zt_sys (d_t d4))) by (rewrite Et4, Et3, Et2, Et1; exact Hwf).
      pose proof (wk_slot_OI d1 slot g L1 Ho) as HOI.
      cbv beta iota zeta.
      set (size := if ov then 4294967297 else Z.of_N size0).
      set (nitems := if ov then 4294967296
                     else if negb (size =? 0) && (Z.of_N SC_IO <? size * Z.of_N nitems0) then Z.of_N SC_IO / size
                     else Z.of_N nitems0).
      assert (Hs : 0 <= size) by (unfold size; destruct ov; lia).
      assert (Hni : 0 <= nitems).
      { unfold nitems. destruct ov; [lia|].
        destruct (negb (size =? 0) && (Z.of_N SC_IO <? size * Z.of_N nitems0)) eqn:Ec; [| lia].
        apply andb_true_iff in Ec as [E1 _]. apply negb_true_iff, Z.eqb_neq in E1. apply Z.div_pos; lia. }
      destruct (RUN40 g size nitems HOI Hs Hni) as [[j RUN] BIG].
      eapply (zliftS_hstore_mf3W (M40 size nitems g) _ X 0 9 j d d4 ZHooksD.G0 slot (h_n (nthN slot (d_h d1) h_empty)) g);
        [exact M04| lia| lia| lia| exact Hal| exact Hn| exact Ho4| exact Hwf4| exact RUN| | |].
      - intros a kept HRa HND. exact (HRa HND).
      - intros a es ps (gh' & Erun' & ->) Hev Hl Hnt _ HRa.
        pose proof (ArmKitP.mf_alloc_n _ _ _ F4) as Ha4.
        pose proof (wk_kept_nodup d4 slot g _ D4 L4 Ho4 Hev ltac:(lia)) as HND.
        apply (big_bigok d4 slot g (snd a) _ ps D4 L4 Ho4 Hev); [lia| exact (proj1 (HRa HND))|].
        apply gz_bigok_rev_n. exact (BIG ZHooksD.G0 (ZHooksS.gs0 d4) a gh' eq_refl Erun').
      - intros r bz g1 d5 M5. cbv zeta. unfold znote.
        eapply (ArmKitP.note_step_mf zstepD ZKD ZKI ZKG libinvS AM _ X (0 + 9) d d5); [exact M5| lia| lia|].
        intros d6 M6.
        eapply (bind_stG _ _ X _ (ArmKitP.MP libinvS 11 d)).
        + destruct (negb ov && (0 <? r)).
          * unfold zreport, DslPrimD.dsl_report.
            pose proof M6 as (D6 & L6 & F6). pose proof (ArmKitP.mf_out_bytes _ _ _ F6) as Ob6.
            eapply (stG_weaken _ X _ (ArmKitP.MP libinvS 1 d6)).
            2:{ intros d7 M7. exact (wk_MP_join (0 + 9 + 1) 1 d d6 d7 M6 M7 ltac:(lia) ltac:(lia)). }
            apply (ArmKitP.dsl_note_mf zstepD ZKD ZKI ZKG libinvS AM X d6); [exact D6| exact L6| exact (ArmKitP.MP_pc _ _ _ _ M6)| lia].
          * pose proof M6 as (D6 & L6 & F6).
            eapply resG_stG; [apply ret_G|].
            split; [exact D6| split; [exact L6| exact (ArmKitP.mf_mono _ 11 _ _ F6 ltac:(lia))]].
        + intros [] d8 M8. apply (ArmKitP.ret_rc_mf libinvS X 11 11 d d8); [exact M8| lia|].
          match goal with |- context [if ?b then DSL_LIBERR else DSL_OK] => destruct b end; cbv; split; discriminate.
    Qed.

    Lemma armPS_41_W : forall sc, ZArmsModelSD.armPSD sc 41%N.
    Proof using AM RUN41.
      intros sc d X _ _ _ Hwf0 _ D L (P & Hal & Hob).
      assert (Hwf : SysState.sys_wf (zt_sys (d_t d))) by (wf_at d Hwf0).
      rewrite zsteps_41.
      assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
      apply (walkP_specP X 10 d); [lia|]. unfold GzRdArmsS.op_gz_getc.
      eapply bind_stGv.
      { eapply wk_step_keepP; [apply (wk_dsl_hget_slot zstepD AM X d K_GZ D L P)| apply KH_hget| apply KB_hget]. }
      intros w d1 [(M1 & HW) (Eh1 & Eb1 & Et1)].
      pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitP.MP_pc _ _ _ _ M1) as P1.
      eapply bind_stGv.
      { eapply wk_step_keepP; [apply (ArmKitP.dsl_choice_mfv zstepD ZKD ZKI ZKG libinvS AM X d1 2 D1 L1 P1)| apply KH_choice| apply KB_choice]. }
      intros v d2 [(Hv & M2) (Eh2 & Eb2 & Et2)].
      pose proof (wk_MP_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)) as M02. cbn [Z.add] in M02.
      pose proof M02 as (D2 & L2 & F2).
      assert (Hv' : (v < 2)%N) by (apply Hv; discriminate).
      unfold GzRdArmsS.gz_of.
      destruct w as [[slot e]|]; [| apply (ArmKitP.ret_rc_mf libinvS X 0 10 d d2); [exact M02| lia| cbv; split; discriminate]].
      destruct (HW slot e eq_refl) as [He Hn]. subst e.
      destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ho;
        try (apply (ArmKitP.ret_rc_mf libinvS X 0 10 d d2); [exact M02| lia| cbv; split; discriminate]).
      assert (Ho2 : h_p (nthN slot (d_h d2) h_empty) = Some (ZO_gz g)) by (rewrite Eh2; exact Ho).
      assert (Hwf2 : SysState.sys_wf (zt_sys (d_t d2))) by (rewrite Et2, Et1; exact Hwf).
      pose proof (wk_slot_OI d1 slot g L1 Ho) as HOI.
      cbv beta iota zeta.
      destruct (RUN41 g v HOI Hv') as [[j RUN] BIG].
      eapply (zliftS_hstore_mf2W (M41 v g) _ X 0 9 j d d2 ZHooksD.G0 slot (h_n (nthN slot (d_h d1) h_empty)) g);
        [exact M02| lia| lia| lia| exact Hal| exact Hn| exact Ho2| exact Hwf2| exact RUN| | |].
      - intros a kept HRa HND. exact (HRa HND).
      - intros a es ps (gh' & Erun' & ->) Hev Hl Hnt _ HRa.
        pose proof (ArmKitP.mf_alloc_n _ _ _ F2) as Ha2.
        pose proof (wk_kept_nodup d2 slot g _ D2 L2 Ho2 Hev ltac:(lia)) as HND.
        apply (big_bigok d2 slot g (snd a) _ ps D2 L2 Ho2 Hev); [lia| exact (proj1 (HRa HND))|].
        apply gz_bigok_rev_n. exact (BIG ZHooksD.G0 (ZHooksS.gs0 d2) a gh' eq_refl Erun').
      - intros c g1 d3 M3. unfold znote.
        eapply (ArmKitP.note_step_mf zstepD ZKD ZKI ZKG libinvS AM _ X (0 + 9) d d3); [exact M3| lia| lia|].
        intros d4 M4. apply (ArmKitP.ret_rc_mf libinvS X (0 + 9 + 1) 10 d d4); [exact M4| lia|].
        destruct (c <? 0); cbv; split; discriminate.
    Qed.

    Lemma armPS_42_W : forall sc, ZArmsModelSD.armPSD sc 42%N.
    Proof using AM RUN42.
      intros sc d X _ _ _ Hwf0 _ D L (P & Hal & Hob).
      assert (Hwf : SysState.sys_wf (zt_sys (d_t d))) by (wf_at d Hwf0).
      rewrite zsteps_42.
      assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
      apply (walkP_specP X 13 d); [lia|]. unfold GzRdArmsS.op_gz_ungetc.
      eapply bind_stGv.
      { eapply wk_step_keepP; [apply (wk_dsl_hget_slot zstepD AM X d K_GZ D L P)| apply KH_hget| apply KB_hget]. }
      intros w d1 [(M1 & HW) (Eh1 & Eb1 & Et1)].
      pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitP.MP_pc _ _ _ _ M1) as P1.
      eapply bind_stGv.
      { eapply wk_step_keepP; [apply (ArmKitP.dsl_bounded_mfv zstepD ZKD ZKI ZKG libinvS AM X d1 257 D1 L1 P1)| apply KH_bounded| apply KB_bounded]. }
      intros b d2 [(Hb & M2) (Eh2 & Eb2 & Et2)].
      pose proof (wk_MP_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)) as M02. cbn [Z.add] in M02.
      pose proof M02 as (D2 & L2 & F2).
      cbv zeta. unfold GzRdArmsS.gz_of.
      destruct w as [[slot e]|]; [| apply (ArmKitP.ret_rc_mf libinvS X 0 13 d d2); [exact M02| lia| cbv; split; discriminate]].
      destruct (HW slot e eq_refl) as [He Hn]. subst e.
      destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ho;
        try (apply (ArmKitP.ret_rc_mf libinvS X 0 13 d d2); [exact M02| lia| cbv; split; discriminate]).
      assert (Ho2 : h_p (nthN slot (d_h d2) h_empty) = Some (ZO_gz g)) by (rewrite Eh2; exact Ho).
      assert (Hwf2 : SysState.sys_wf (zt_sys (d_t d2))) by (rewrite Et2, Et1; exact Hwf).
      pose proof (wk_slot_OI d1 slot g L1 Ho) as HOI.
      cbv beta iota zeta.
      destruct (RUN42 g (Z.of_N b - 1) HOI ltac:(lia)) as [[j RUN] BIG].
      eapply (zliftS_hstore_mf2W (M42 (Z.of_N b - 1) g) _ X 0 12 j d d2 ZHooksD.G0 slot (h_n (nthN slot (d_h d1) h_empty)) g);
        [exact M02| lia| lia| lia| exact Hal| exact Hn| exact Ho2| exact Hwf2| exact RUN| | |].
      - intros a kept HRa HND. exact (HRa HND).
      - intros a es ps (gh' & Erun' & ->) Hev Hl Hnt _ HRa.
        pose proof (ArmKitP.mf_alloc_n _ _ _ F2) as Ha2.
        pose proof (wk_kept_nodup d2 slot g _ D2 L2 Ho2 Hev ltac:(lia)) as HND.
        apply (big_bigok d2 slot g (snd a) _ ps D2 L2 Ho2 Hev); [lia| exact (proj1 (HRa HND))|].
        apply gz_bigok_rev_n. exact (BIG ZHooksD.G0 (ZHooksS.gs0 d2) a gh' eq_refl Erun').
      - intros r g1 d3 M3. unfold znote.
        eapply (ArmKitP.note_step_mf zstepD ZKD ZKI ZKG libinvS AM _ X (0 + 12) d d3); [exact M3| lia| lia|].
        intros d4 M4. apply (ArmKitP.ret_rc_mf libinvS X (0 + 12 + 1) 13 d d4); [exact M4| lia|].
        destruct (r <? 0); cbv; split; discriminate.
    Qed.
    Lemma armLS_40_W : forall sc, ZArmsModelSD.armLSD sc 40%N.
    Proof using AM RUN40.
      intros sc d X _ _ _ Hwf0 _ D L (P & Hal & Hob) HX.
      assert (Hwf : SysState.sys_wf (zt_sys (d_t d))) by (wf_at d Hwf0).
      rewrite zsteps_40.
      assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
      apply (walkL_specL X 11 d); [exact HX| lia|]. unfold GzRdArmsS.op_gz_fread.
      eapply bind_stQv.
      { eapply wk_step_keepL; [apply (wk_dsl_hget_slotL zstepD AM X d K_GZ D L P)| apply KH_hget| apply KB_hget]. }
      intros w d1 [(M1 & HW) (Eh1 & Eb1 & Et1)].
      pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitL.MPL_pc _ _ _ _ M1) as P1.
      eapply bind_stQv.
      { eapply wk_step_keepL; [apply (ArmKitL.dsl_choice_mfv zstepD ZKD ZKI ZKG libinvS AM X d1 17 D1 L1 P1)| apply KH_choice| apply KB_choice]. }
      intros size0 d2 [(Hs0 & M2) (Eh2 & Eb2 & Et2)].
      pose proof (wk_MPL_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)) as M02. cbn [Z.add] in M02.
      pose proof M02 as (D2 & L2 & F2). pose proof (ArmKitL.MPL_pc _ _ _ _ M02) as P2.
      eapply bind_stQv.
      { eapply wk_step_keepL; [apply (ArmKitL.dsl_bounded_mfv zstepD ZKD ZKI ZKG libinvS AM X d2 4096 D2 L2 P2)| apply KH_bounded| apply KB_bounded]. }
      intros nitems0 d3 [(Hn0 & M3) (Eh3 & Eb3 & Et3)].
      pose proof (wk_MPL_join 0 0 d d2 d3 M02 M3 ltac:(lia) ltac:(lia)) as M03. cbn [Z.add] in M03.
      pose proof M03 as (D3 & L3 & F3). pose proof (ArmKitL.MPL_pc _ _ _ _ M03) as P3.
      eapply bind_stQv.
      { eapply wk_step_keepL; [| apply KH_flag| apply KB_flag].
        eapply dspecL_post; [apply (ArmKitL.dsl_flag_mf zstepD ZKD ZKI ZKG libinvS AM X d3 D3 L3 P3)|].
        intros fl d' s mo H. exact H. }
      intros ov d4 [M4 (Eh4 & Eb4 & Et4)].
      pose proof (wk_MPL_join 0 0 d d3 d4 M03 M4 ltac:(lia) ltac:(lia)) as M04. cbn [Z.add] in M04.
      pose proof M04 as (D4 & L4 & F4).
      unfold GzRdArmsS.gz_of.
      destruct w as [[slot e]|]; [| apply (ArmKitL.ret_rc_mf libinvS X 0 11 d d4); [exact M04| lia| cbv; split; discriminate]].
      destruct (HW slot e eq_refl) as [He Hn]. subst e.
      destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ho;
        try (apply (ArmKitL.ret_rc_mf libinvS X 0 11 d d4); [exact M04| lia| cbv; split; discriminate]).
      assert (Ho4 : h_p (nthN slot (d_h d4) h_empty) = Some (ZO_gz g)) by (rewrite Eh4, Eh3, Eh2; exact Ho).
      assert (Hwf4 : SysState.sys_wf (zt_sys (d_t d4))) by (rewrite Et4, Et3, Et2, Et1; exact Hwf).
      pose proof (wk_slot_OI d1 slot g L1 Ho) as HOI.
      cbv beta iota zeta.
      set (size := if ov then 4294967297 else Z.of_N size0).
      set (nitems := if ov then 4294967296
                     else if negb (size =? 0) && (Z.of_N SC_IO <? size * Z.of_N nitems0) then Z.of_N SC_IO / size
                     else Z.of_N nitems0).
      assert (Hs : 0 <= size) by (unfold size; destruct ov; lia).
      assert (Hni : 0 <= nitems).
      { unfold nitems. destruct ov; [lia|].
        destruct (negb (size =? 0) && (Z.of_N SC_IO <? size * Z.of_N nitems0)) eqn:Ec; [| lia].
        apply andb_true_iff in Ec as [E1 _]. apply negb_true_iff, Z.eqb_neq in E1. apply Z.div_pos; lia. }
      destruct (RUN40 g size nitems HOI Hs Hni) as [[j RUN] BIG].
      eapply (zliftS_hstore_mfL3W (M40 size nitems g) _ X 0 9 j d d4 ZHooksD.G0 slot (h_n (nthN slot (d_h d1) h_empty)) g);
        [exact M04| lia| lia| lia| lia| exact Hal| exact Hn| exact Ho4| exact Hwf4| exact RUN| | |].
      - intros a kept HRa HND. exact (HRa HND).
      - intros a es ps (gh' & Erun' & ->) Hev Hl Hnt _ HRa.
        pose proof (ArmKitL.mfL_alloc_n _ _ _ F4) as Ha4.
        pose proof (wk_kept_nodup d4 slot g _ D4 L4 Ho4 Hev ltac:(lia)) as HND.
        apply (big_bigok d4 slot g (snd a) _ ps D4 L4 Ho4 Hev); [lia| exact (proj1 (HRa HND))|].
        apply gz_bigok_rev_n. exact (BIG ZHooksD.G0 (ZHooksS.gs0 d4) a gh' eq_refl Erun').
      - intros r bz g1 d5 M5. cbv zeta. unfold znote.
        eapply (ArmKitL.note_step_mf zstepD ZKD ZKI ZKG libinvS AM _ X (0 + 9) d d5); [exact M5| lia| lia|].
        intros d6 M6.
        eapply (bind_stQ _ _ X _ (ArmKitL.MPL libinvS 11 d)).
        + destruct (negb ov && (0 <? r)).
          * unfold zreport, DslPrimD.dsl_report.
            pose proof M6 as (D6 & L6 & F6). pose proof (ArmKitL.mfL_out_bytes _ _ _ F6) as Ob6.
            eapply (stQ_weaken _ X _ (ArmKitL.MPL libinvS 1 d6)).
            2:{ intros d7 M7. exact (wk_MPL_join (0 + 9 + 1) 1 d d6 d7 M6 M7 ltac:(lia) ltac:(lia)). }
            apply (ArmKitL.dsl_note_mf zstepD ZKD ZKI ZKG libinvS AM X d6); [exact D6| exact L6| exact (ArmKitL.MPL_pc _ _ _ _ M6)| lia].
          * pose proof M6 as (D6 & L6 & F6).
            eapply resQ_stQ; [apply ret_Q|].
            split; [exact D6| split; [exact L6| exact (ArmKitL.mfL_mono _ 11 _ _ F6 ltac:(lia))]].
        + intros [] d8 M8. apply (ArmKitL.ret_rc_mf libinvS X 11 11 d d8); [exact M8| lia|].
          match goal with |- context [if ?b then DSL_LIBERR else DSL_OK] => destruct b end; cbv; split; discriminate.
    Qed.

    Lemma armLS_41_W : forall sc, ZArmsModelSD.armLSD sc 41%N.
    Proof using AM RUN41.
      intros sc d X _ _ _ Hwf0 _ D L (P & Hal & Hob) HX.
      assert (Hwf : SysState.sys_wf (zt_sys (d_t d))) by (wf_at d Hwf0).
      rewrite zsteps_41.
      assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
      apply (walkL_specL X 10 d); [exact HX| lia|]. unfold GzRdArmsS.op_gz_getc.
      eapply bind_stQv.
      { eapply wk_step_keepL; [apply (wk_dsl_hget_slotL zstepD AM X d K_GZ D L P)| apply KH_hget| apply KB_hget]. }
      intros w d1 [(M1 & HW) (Eh1 & Eb1 & Et1)].
      pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitL.MPL_pc _ _ _ _ M1) as P1.
      eapply bind_stQv.
      { eapply wk_step_keepL; [apply (ArmKitL.dsl_choice_mfv zstepD ZKD ZKI ZKG libinvS AM X d1 2 D1 L1 P1)| apply KH_choice| apply KB_choice]. }
      intros v d2 [(Hv & M2) (Eh2 & Eb2 & Et2)].
      pose proof (wk_MPL_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)) as M02. cbn [Z.add] in M02.
      pose proof M02 as (D2 & L2 & F2).
      assert (Hv' : (v < 2)%N) by (apply Hv; discriminate).
      unfold GzRdArmsS.gz_of.
      destruct w as [[slot e]|]; [| apply (ArmKitL.ret_rc_mf libinvS X 0 10 d d2); [exact M02| lia| cbv; split; discriminate]].
      destruct (HW slot e eq_refl) as [He Hn]. subst e.
      destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ho;
        try (apply (ArmKitL.ret_rc_mf libinvS X 0 10 d d2); [exact M02| lia| cbv; split; discriminate]).
      assert (Ho2 : h_p (nthN slot (d_h d2) h_empty) = Some (ZO_gz g)) by (rewrite Eh2; exact Ho).
      assert (Hwf2 : SysState.sys_wf (zt_sys (d_t d2))) by (rewrite Et2, Et1; exact Hwf).
      pose proof (wk_slot_OI d1 slot g L1 Ho) as HOI.
      cbv beta iota zeta.
      destruct (RUN41 g v HOI Hv') as [[j RUN] BIG].
      eapply (zliftS_hstore_mfL2W (M41 v g) _ X 0 9 j d d2 ZHooksD.G0 slot (h_n (nthN slot (d_h d1) h_empty)) g);
        [exact M02| lia| lia| lia| lia| exact Hal| exact Hn| exact Ho2| exact Hwf2| exact RUN| | |].
      - intros a kept HRa HND. exact (HRa HND).
      - intros a es ps (gh' & Erun' & ->) Hev Hl Hnt _ HRa.
        pose proof (ArmKitL.mfL_alloc_n _ _ _ F2) as Ha2.
        pose proof (wk_kept_nodup d2 slot g _ D2 L2 Ho2 Hev ltac:(lia)) as HND.
        apply (big_bigok d2 slot g (snd a) _ ps D2 L2 Ho2 Hev); [lia| exact (proj1 (HRa HND))|].
        apply gz_bigok_rev_n. exact (BIG ZHooksD.G0 (ZHooksS.gs0 d2) a gh' eq_refl Erun').
      - intros c g1 d3 M3. unfold znote.
        eapply (ArmKitL.note_step_mf zstepD ZKD ZKI ZKG libinvS AM _ X (0 + 9) d d3); [exact M3| lia| lia|].
        intros d4 M4. apply (ArmKitL.ret_rc_mf libinvS X (0 + 9 + 1) 10 d d4); [exact M4| lia|].
        destruct (c <? 0); cbv; split; discriminate.
    Qed.

    Lemma armLS_42_W : forall sc, ZArmsModelSD.armLSD sc 42%N.
    Proof using AM RUN42.
      intros sc d X _ _ _ Hwf0 _ D L (P & Hal & Hob) HX.
      assert (Hwf : SysState.sys_wf (zt_sys (d_t d))) by (wf_at d Hwf0).
      rewrite zsteps_42.
      assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
      apply (walkL_specL X 13 d); [exact HX| lia|]. unfold GzRdArmsS.op_gz_ungetc.
      eapply bind_stQv.
      { eapply wk_step_keepL; [apply (wk_dsl_hget_slotL zstepD AM X d K_GZ D L P)| apply KH_hget| apply KB_hget]. }
      intros w d1 [(M1 & HW) (Eh1 & Eb1 & Et1)].
      pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitL.MPL_pc _ _ _ _ M1) as P1.
      eapply bind_stQv.
      { eapply wk_step_keepL; [apply (ArmKitL.dsl_bounded_mfv zstepD ZKD ZKI ZKG libinvS AM X d1 257 D1 L1 P1)| apply KH_bounded| apply KB_bounded]. }
      intros b d2 [(Hb & M2) (Eh2 & Eb2 & Et2)].
      pose proof (wk_MPL_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)) as M02. cbn [Z.add] in M02.
      pose proof M02 as (D2 & L2 & F2).
      cbv zeta. unfold GzRdArmsS.gz_of.
      destruct w as [[slot e]|]; [| apply (ArmKitL.ret_rc_mf libinvS X 0 13 d d2); [exact M02| lia| cbv; split; discriminate]].
      destruct (HW slot e eq_refl) as [He Hn]. subst e.
      destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ho;
        try (apply (ArmKitL.ret_rc_mf libinvS X 0 13 d d2); [exact M02| lia| cbv; split; discriminate]).
      assert (Ho2 : h_p (nthN slot (d_h d2) h_empty) = Some (ZO_gz g)) by (rewrite Eh2; exact Ho).
      assert (Hwf2 : SysState.sys_wf (zt_sys (d_t d2))) by (rewrite Et2, Et1; exact Hwf).
      pose proof (wk_slot_OI d1 slot g L1 Ho) as HOI.
      cbv beta iota zeta.
      destruct (RUN42 g (Z.of_N b - 1) HOI ltac:(lia)) as [[j RUN] BIG].
      eapply (zliftS_hstore_mfL2W (M42 (Z.of_N b - 1) g) _ X 0 12 j d d2 ZHooksD.G0 slot (h_n (nthN slot (d_h d1) h_empty)) g);
        [exact M02| lia| lia| lia| lia| exact Hal| exact Hn| exact Ho2| exact Hwf2| exact RUN| | |].
      - intros a kept HRa HND. exact (HRa HND).
      - intros a es ps (gh' & Erun' & ->) Hev Hl Hnt _ HRa.
        pose proof (ArmKitL.mfL_alloc_n _ _ _ F2) as Ha2.
        pose proof (wk_kept_nodup d2 slot g _ D2 L2 Ho2 Hev ltac:(lia)) as HND.
        apply (big_bigok d2 slot g (snd a) _ ps D2 L2 Ho2 Hev); [lia| exact (proj1 (HRa HND))|].
        apply gz_bigok_rev_n. exact (BIG ZHooksD.G0 (ZHooksS.gs0 d2) a gh' eq_refl Erun').
      - intros r g1 d3 M3. unfold znote.
        eapply (ArmKitL.note_step_mf zstepD ZKD ZKI ZKG libinvS AM _ X (0 + 12) d d3); [exact M3| lia| lia|].
        intros d4 M4. apply (ArmKitL.ret_rc_mf libinvS X (0 + 12 + 1) 13 d d4); [exact M4| lia|].
        destruct (r <? 0); cbv; split; discriminate.
    Qed.
  End Op40_42.

   
  Section Op43.
    Hypothesis RUN43 : RUN43_stmt.

    Lemma armPS_43_W : forall sc, ZArmsModelSD.armPSD sc 43%N.
    Proof using AM RUN43.
      intros sc d X _ _ _ Hwf0 _ D L (P & Hal & Hob).
      assert (Hwf : SysState.sys_wf (zt_sys (d_t d))) by (wf_at d Hwf0).
      rewrite zsteps_43.
      assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
      apply (walkP_specP X 10 d); [lia|]. unfold GzGetsArmS.op_gz_gets.
      eapply bind_stGv.
      { eapply wk_step_keepP; [apply (wk_dsl_hget_slot zstepD AM X d K_GZ D L P)| apply KH_hget| apply KB_hget]. }
      intros w d1 [(M1 & HW) (Eh1 & Eb1 & Et1)].
      pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitP.MP_pc _ _ _ _ M1) as P1.
      eapply bind_stGv.
      { eapply wk_step_keepP; [apply (ArmKitP.dsl_bounded_mfv zstepD ZKD ZKI ZKG libinvS AM X d1 SC_IO D1 L1 P1)| apply KH_bounded| apply KB_bounded]. }
      intros b d2 [(Hb & M2) (Eh2 & Eb2 & Et2)].
      pose proof (wk_MP_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)) as M02. cbn [Z.add] in M02.
      pose proof M02 as (D2 & L2 & F2).
      destruct w as [[slot e]|]; [| apply (ArmKitP.ret_rc_mf libinvS X 0 10 d d2); [exact M02| lia| cbv; split; discriminate]].
      destruct (HW slot e eq_refl) as [He Hn]. subst e.
      destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ho;
        try (apply (ArmKitP.ret_rc_mf libinvS X 0 10 d d2); [exact M02| lia| cbv; split; discriminate]).
      assert (Ho2 : h_p (nthN slot (d_h d2) h_empty) = Some (ZO_gz g)) by (rewrite Eh2; exact Ho).
      assert (Hwf2 : SysState.sys_wf (zt_sys (d_t d2))) by (rewrite Et2, Et1; exact Hwf).
      pose proof (wk_slot_OI d1 slot g L1 Ho) as HOI.
      cbv zeta.
      destruct (RUN43 g (Z.of_N b) HOI ltac:(lia)) as [[j RUN] BIG].
      eapply (zliftS_hstore_mf2W (M43 (Z.of_N b) g) _ X 0 8 j d d2 ZHooksD.G0 slot (h_n (nthN slot (d_h d1) h_empty)) g);
        [exact M02| lia| lia| lia| exact Hal| exact Hn| exact Ho2| exact Hwf2| exact RUN| | |].
      - intros a kept HRa HND. exact (HRa HND).
      - intros a es ps (gh' & Erun' & ->) Hev Hl Hnt _ HRa.
        pose proof (ArmKitP.mf_alloc_n _ _ _ F2) as Ha2.
        pose proof (wk_kept_nodup d2 slot g _ D2 L2 Ho2 Hev ltac:(lia)) as HND.
        apply (big_bigok d2 slot g (snd a) _ ps D2 L2 Ho2 Hev); [lia| exact (proj1 (HRa HND))|].
        apply gz_bigok_rev_n. exact (BIG ZHooksD.G0 (ZHooksS.gs0 d2) a gh' eq_refl Erun').
      - intros out g1 d3 M3. unfold znote.
        eapply (ArmKitP.note_step_mf zstepD ZKD ZKI ZKG libinvS AM _ X (0 + 8) d d3); [exact M3| lia| lia|].
        intros d4 M4.
        destruct out as [l|]; [| apply (ArmKitP.ret_rc_mf libinvS X (0 + 8 + 1) 10 d d4); [exact M4| lia| cbv; split; discriminate]].
        unfold zreport, DslPrimD.dsl_report.
        eapply (ArmKitP.note_step_mf zstepD ZKD ZKI ZKG libinvS AM _ X (0 + 8 + 1) d d4); [exact M4| lia| lia|].
        intros d5 M5. apply (ArmKitP.ret_rc_mf libinvS X (0 + 8 + 1 + 1) 10 d d5); [exact M5| lia| cbv; split; discriminate].
    Qed.
    Lemma armLS_43_W : forall sc, ZArmsModelSD.armLSD sc 43%N.
    Proof using AM RUN43.
      intros sc d X _ _ _ Hwf0 _ D L (P & Hal & Hob) HX.
      assert (Hwf : SysState.sys_wf (zt_sys (d_t d))) by (wf_at d Hwf0).
      rewrite zsteps_43.
      assert (HO : ARM_OUT_MAX = 15296) by reflexivity. assert (HT : ARM_TICKS_MAX = 64) by reflexivity.
      apply (walkL_specL X 10 d); [exact HX| lia|]. unfold GzGetsArmS.op_gz_gets.
      eapply bind_stQv.
      { eapply wk_step_keepL; [apply (wk_dsl_hget_slotL zstepD AM X d K_GZ D L P)| apply KH_hget| apply KB_hget]. }
      intros w d1 [(M1 & HW) (Eh1 & Eb1 & Et1)].
      pose proof M1 as (D1 & L1 & F1). pose proof (ArmKitL.MPL_pc _ _ _ _ M1) as P1.
      eapply bind_stQv.
      { eapply wk_step_keepL; [apply (ArmKitL.dsl_bounded_mfv zstepD ZKD ZKI ZKG libinvS AM X d1 SC_IO D1 L1 P1)| apply KH_bounded| apply KB_bounded]. }
      intros b d2 [(Hb & M2) (Eh2 & Eb2 & Et2)].
      pose proof (wk_MPL_join 0 0 d d1 d2 M1 M2 ltac:(lia) ltac:(lia)) as M02. cbn [Z.add] in M02.
      pose proof M02 as (D2 & L2 & F2).
      destruct w as [[slot e]|]; [| apply (ArmKitL.ret_rc_mf libinvS X 0 10 d d2); [exact M02| lia| cbv; split; discriminate]].
      destruct (HW slot e eq_refl) as [He Hn]. subst e.
      destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs|bs|z ds|z st|g|fd]|] eqn:Ho;
        try (apply (ArmKitL.ret_rc_mf libinvS X 0 10 d d2); [exact M02| lia| cbv; split; discriminate]).
      assert (Ho2 : h_p (nthN slot (d_h d2) h_empty) = Some (ZO_gz g)) by (rewrite Eh2; exact Ho).
      assert (Hwf2 : SysState.sys_wf (zt_sys (d_t d2))) by (rewrite Et2, Et1; exact Hwf).
      pose proof (wk_slot_OI d1 slot g L1 Ho) as HOI.
      cbv zeta.
      destruct (RUN43 g (Z.of_N b) HOI ltac:(lia)) as [[j RUN] BIG].
      eapply (zliftS_hstore_mfL2W (M43 (Z.of_N b) g) _ X 0 8 j d d2 ZHooksD.G0 slot (h_n (nthN slot (d_h d1) h_empty)) g);
        [exact M02| lia| lia| lia| lia| exact Hal| exact Hn| exact Ho2| exact Hwf2| exact RUN| | |].
      - intros a kept HRa HND. exact (HRa HND).
      - intros a es ps (gh' & Erun' & ->) Hev Hl Hnt _ HRa.
        pose proof (ArmKitL.mfL_alloc_n _ _ _ F2) as Ha2.
        pose proof (wk_kept_nodup d2 slot g _ D2 L2 Ho2 Hev ltac:(lia)) as HND.
        apply (big_bigok d2 slot g (snd a) _ ps D2 L2 Ho2 Hev); [lia| exact (proj1 (HRa HND))|].
        apply gz_bigok_rev_n. exact (BIG ZHooksD.G0 (ZHooksS.gs0 d2) a gh' eq_refl Erun').
      - intros out g1 d3 M3. unfold znote.
        eapply (ArmKitL.note_step_mf zstepD ZKD ZKI ZKG libinvS AM _ X (0 + 8) d d3); [exact M3| lia| lia|].
        intros d4 M4.
        destruct out as [l|]; [| apply (ArmKitL.ret_rc_mf libinvS X (0 + 8 + 1) 10 d d4); [exact M4| lia| cbv; split; discriminate]].
        unfold zreport, DslPrimD.dsl_report.
        eapply (ArmKitL.note_step_mf zstepD ZKD ZKI ZKG libinvS AM _ X (0 + 8 + 1) d d4); [exact M4| lia| lia|].
        intros d5 M5. apply (ArmKitL.ret_rc_mf libinvS X (0 + 8 + 1 + 1) 10 d d5); [exact M5| lia| cbv; split; discriminate].
    Qed.
  End Op43.
End GzArmsS.
