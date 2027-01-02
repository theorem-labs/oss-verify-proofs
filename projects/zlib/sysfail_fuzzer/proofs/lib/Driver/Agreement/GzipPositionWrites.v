(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState SysAbsentOk GzBoundS GzBoundS_proof GzGrowS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzGrowS_proof GzGrowW_proof GzqS GzqM GzCloseOI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzGrowArmsS GzGrowArmsS_proof GzGrowArmsW_proof GzGrowArmsPf_proof
     ArmsGzqS ArmsGz4951S GzCloseArmS GzPutArmsS GzWriteArmS GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzPrintfRunPf GzSeekM.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio PState KEv ModelInv
  LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ByteFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ZArmsGenS ZArmsGenS48 ZArmsModelS ZArmsModelSD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef LibInvD BudKeepD EaKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import GzEaOpsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require GzRunsKeepD GzRunsKeepRd.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require BudKeepC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require DriverWalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require Import GzipPositionLogic GzipPositionInputs GzipPositionQueries.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require GzipPositionRange.
Section Writes.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation DS := (dstate aptr zt zobj).
  #[local] Abbreviation MDP := (DslMonad.MD PStateA aptr zt zobj).
  #[local] Abbreviation KHT := GzEaOpsD.KH.
  #[local] Abbreviation KH0 := BudKeepD.KH.
  #[local] Abbreviation KHQ := EaKeepD.KHQ.
  #[local] Abbreviation dm := (amallocD resv).
  #[local] Abbreviation KILLP := (z_killS (zkillD_def (St:=PStateA) dm afreeD) (zkillD_inf dm afreeD) (zkillD_gz dm afreeD)).
  #[local] Abbreviation runU := GzBoundS.gz_runU.
  #[local] Abbreviation RUN := GzRunsKeepD.RUN.
  #[local] Abbreviation QRU := GzRunsKeepD.QRU.
Ltac rs_end := cbv beta iota; apply RS_of_KHT; kh_tac.

Lemma KRG_44 : forall sc s, 1 <= s <= GzipPositionRange.limit ->
  dT (QS s) (@GzWriteArmS.op_gz_write PStateA aptr dm afreeD psa_so set_so_psa (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.stageD PStateA aptr) sc)
     (fun _ d => RUN s (d_h d)).
Proof.
  intros sc s Hs. unfold GzWriteArmS.op_gz_write, GzWriteArmS.gzw_of, znote, DslPrimD.ret.
  eapply dT_bind; [apply RS_hget| intros w]. apply dT_pre_constR. intros Fw.
  eapply dT_bind; [apply RS_stage| intros bs]. apply dT_pre_constR. intros [Hb Hl].
  eapply dT_bind; [apply RS_frame, BudKeepC.KT_flag| intros sent]. cbv zeta.
  destruct w as [[slot e]|]; [| rs_end]. cbv beta iota.
  destruct (h_p e) as [o|] eqn:He; [destruct o|]; try solve [rs_end]. cbv beta iota.
  destruct (Fw slot e _ eq_refl He) as [Hg HO]. destruct (GzRunsKeepD.RU_entry _ HO) as [Hen Hwh].
  pose proof (GzRunsKeepD.len_cap_ru bs DslZlibS.SC_IO Hl) as Hz. change (Z.of_N DslZlibS.SC_IO) with 32768 in Hz.
  eapply dT_bind;
    [eapply RS_lift_grow;
       [ intros gh a gh' Hw E;
         eapply GzGrowW_proof.gzwrite_grow;
           [exact Hen| exact (GzipPositionRange.before s g Hs Hg)| exact Hwh| exact Hw| | | exact E]
       | | lia | exact Hg]
    | intros [r g1]].
  - destruct sent; unfold GzWriteArmS.GZW_SENT_LEN; lia.
  - intros Hlt. destruct sent; [unfold GzWriteArmS.GZW_SENT_LEN in Hlt; change (2 ^ 31) with 2147483648 in Hlt; lia|].
    split; [unfold GzWrite_m.zlen; lia| exact Hb].
  - apply GzGrowArmsW_proof.gz_write_arm_cap. change (2 ^ 31) with 2147483648.
    destruct sent; [right; unfold GzWriteArmS.GZW_SENT_LEN; lia| left; lia].
  - apply dT_pre_constR. intros E1. cbn [snd] in E1.
    eapply dT_bind; [unfold GzWriteArmS.gzw_hstore, DslPrimD.modify; apply RU_set_gz; exact E1| intros ?].
    apply GzipPositionLogic.RU_tail; kh_tac.
Qed.

Lemma KRG_45 : forall sc s, 1 <= s <= GzipPositionRange.limit ->
  dT (QS s) (@GzPutArmsS.op_gz_fwrite PStateA aptr dm afreeD psa_so set_so_psa (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.stageD PStateA aptr) sc)
     (fun _ d => RUN s (d_h d)).
Proof.
  intros sc s Hs. unfold GzPutArmsS.op_gz_fwrite, GzPutArmsS.gz_of, znote, DslPrimD.ret.
  eapply dT_bind; [apply RS_hget| intros w]. apply dT_pre_constR. intros Fw.
  eapply dT_bind; [apply RS_stage| intros bs]. apply dT_pre_constR. intros [Hb Hl].
  eapply dT_bind; [apply RS_frame, BudKeepC.KT_choice| intros size0].
  eapply dT_bind; [apply RS_frame, BudKeepC.KT_flag| intros ov]. cbv zeta.
  destruct w as [[slot e]|]; [| rs_end]. cbv beta iota.
  destruct (h_p e) as [o|] eqn:He; [destruct o|]; try solve [rs_end]. cbv beta iota.
  destruct (Fw slot e _ eq_refl He) as [Hg HO]. destruct (GzRunsKeepD.RU_entry _ HO) as [Hen Hwh].
  pose proof (GzRunsKeepD.len_cap_ru bs DslZlibS.SC_IO Hl) as Hz. change (Z.of_N DslZlibS.SC_IO) with 32768 in Hz.
  assert (Hsz : 0 <= Z.of_N size0) by lia.
  set (ni := if Z.of_N size0 =? 0 then Z.of_nat (length bs) else Z.of_nat (length bs) / Z.of_N size0) in *.
  assert (Hni : 0 <= ni /\ Z.of_N size0 * ni <= Z.of_nat (length bs)).
  { unfold ni. destruct (Z.eqb_spec (Z.of_N size0) 0) as [E0|E0]; [rewrite E0; lia|].
    split; [apply Z.div_pos; lia| apply Z.mul_div_le; lia]. }
  clearbody ni. destruct Hni as [Hni Hpr].
  set (sz := Z.of_N size0) in *. clearbody sz.
  eapply dT_bind;
    [eapply RS_lift_grow;
       [ intros gh a gh' Hw E;
         eapply GzGrowW_proof.gzfwrite_grow;
           [exact Hen| exact (GzipPositionRange.before s g Hs Hg)| exact Hwh| exact Hw| | | | | exact E]
       | | lia | exact Hg]
    | intros [r g1]].
  - destruct ov; lia.
  - destruct ov; lia.
  - change (2 ^ 64) with 18446744073709551616. change (2 ^ 31) with 2147483648.
    destruct ov; [right; left; lia|]. destruct (Z.eqb_spec sz 0) as [E0|E0]; [left; exact E0| right; right; lia].
  - change (2 ^ 31) with 2147483648. intros Hlt. destruct ov; [lia|].
    split; [unfold GzWrite_m.zlen; lia| exact Hb].
  - apply GzGrowArmsW_proof.gz_fwrite_arm_cap;
      [destruct ov; lia| destruct ov; lia|].
    change (2 ^ 64) with 18446744073709551616. destruct ov; [right; lia| left; lia].
  - apply dT_pre_constR. intros E1. cbn [snd] in E1.
    eapply dT_bind; [unfold GzPutArmsS.gz_hstore, DslPrimD.modify; apply RU_set_gz; exact E1| intros ?].
    apply GzipPositionLogic.RU_tail; kh_tac.
Qed.

Lemma KRG_47 : forall s, 1 <= s <= GzipPositionRange.limit ->
  dT (QS s) (@GzPutArmsS.op_gz_puts PStateA aptr dm afreeD psa_so set_so_psa) (fun _ d => RUN s (d_h d)).
Proof.
  intros s Hs. unfold GzPutArmsS.op_gz_puts, GzPutArmsS.gz_of, znote, DslPrimD.ret.
  eapply dT_bind; [apply RS_hget| intros w]. apply dT_pre_constR. intros Fw.
  eapply dT_bind; [apply RS_cstr| intros so]. apply dT_pre_constR. intros Fs.
  destruct w as [[slot e]|]; [| rs_end]. cbv beta iota.
  destruct (h_p e) as [o|] eqn:He; [destruct o|]; try solve [rs_end]. cbv beta iota.
  destruct so as [cs|]; [| rs_end]. cbv beta iota zeta.
  destruct (Fw slot e _ eq_refl He) as [Hg HO]. destruct (GzRunsKeepD.RU_entry _ HO) as [Hen Hwh].
  destruct (Fs cs eq_refl) as (p & -> & Hp).
  destruct (GzRunsKeepD.dup_str_facts p (N.to_nat 4096) Hp) as [Hlen Hby].
  pose proof Hlen as Hlen'. change (N.to_nat 4096) with 4096%nat in Hlen'.
  eapply dT_bind;
    [eapply RS_lift_grow;
       [ intros gh a gh' Hw E;
         exact (GzGrowW_proof.gzputs_grow g _ _ gh a gh' Hen (GzipPositionRange.before s g Hs Hg) Hwh Hw Hby E)
       | exact (GzGrowArmsW_proof.gz_puts_arm_cap _ Hlen') | lia | exact Hg]
    | intros [r g1]].
  apply dT_pre_constR. intros E1. cbn [snd] in E1.
  eapply dT_bind; [unfold GzPutArmsS.gz_hstore, DslPrimD.modify; apply RU_set_gz; exact E1| intros ?].
  apply GzipPositionLogic.RU_tail; kh_tac.
Qed.

Lemma KRG_48 : forall s, 1 <= s <= GzipPositionRange.limit ->
  dT (QS s) (@GzPrintfArmS.op_gz_printf PStateA aptr dm afreeD psa_so set_so_psa) (fun _ d => RUN s (d_h d)).
Proof.
  intros s Hs. unfold GzPrintfArmS.op_gz_printf, GzPrintfArmS.gz_of, znote, DslPrimD.ret.
  eapply dT_bind; [apply RS_hget| intros w]. apply dT_pre_constR. intros Fw.
  eapply dT_bind; [apply RS_frame, BudKeepC.KT_choice| intros fmt].
  eapply dT_bind; [apply RS_frame, KT_u32_ru| intros a].
  eapply dT_bind; [apply RS_cstr| intros so]. apply dT_pre_constR. intros Fs.
  eapply dT_bind; [apply RS_frame, BudKeepC.KT_u16| intros wv].
  destruct w as [[slot e]|]; [| rs_end]. cbv beta iota.
  destruct (h_p e) as [o|] eqn:He; [destruct o|]; try solve [rs_end]. cbv beta iota.
  destruct so as [cs|]; [| rs_end]. cbv beta iota zeta.
  destruct (Fw slot e _ eq_refl He) as [Hg HO]. destruct (GzRunsKeepD.RU_entry _ HO) as [Hen Hwh].
  destruct (Fs cs eq_refl) as (p & -> & Hp).
  destruct (GzRunsKeepD.dup_str_facts p (N.to_nat 255) Hp) as [Hlen _].
  pose proof Hlen as Hlen'. change (N.to_nat 255) with 255%nat in Hlen'.
  eapply dT_bind;
    [eapply RS_lift_grow;
       [ intros gh a0 gh' Hw E;
         exact (GzPrintfRunPf.gzprintf_grow g _ _ gh a0 gh' Hen (GzipPositionRange.before s g Hs Hg) Hwh Hw E)
       | apply GzGrowArmsPf_proof.gz_printf_cap_any; exact Hlen' | lia | exact Hg]
    | intros [r g1]].
  apply dT_pre_constR. intros E1. cbn [snd] in E1.
  eapply dT_bind; [unfold GzPrintfArmS.gz_hstore, DslPrimD.modify; apply RU_set_gz; exact E1| intros ?].
  apply GzipPositionLogic.RU_tail; kh_tac.
Qed.

Lemma KRG_50 : forall s, 1 <= s <= GzipPositionRange.limit ->
  dT (QS s) (@ArmsGz4951S.op_gz_seek PStateA aptr dm afreeD psa_so set_so_psa) (fun _ d => RUN s (d_h d)).
Proof.
  intros s Hs. unfold ArmsGz4951S.op_gz_seek, znote, DslPrimD.ret.
  eapply dT_bind; [apply RS_hget| intros w]. apply dT_pre_constR. intros Fw.
  eapply dT_bind; [apply RS_frame, BudKeepC.KT_choice| intros wh].
  eapply dT_bind; [apply RS_frame, BudKeepC.KT_choice| intros offsel].
  eapply dT_bind; [apply RS_u16| intros mag]. apply dT_pre_constR. intros Hmag. cbv zeta.
  destruct w as [[slot e]|]; [| rs_end]. cbv beta iota.
  destruct (h_p e) as [o|] eqn:He; [destruct o|]; try solve [rs_end]. cbv beta iota.
  destruct (Fw slot e _ eq_refl He) as [Hg HO]. destruct (GzRunsKeepD.RU_entry _ HO) as [Hen Hwh].
  pose proof (GzipPositionRange.before s g Hs Hg) as Hbnd. pose proof (GzRunsKeepD.RU_have0 g HO) as Hh0.
  assert (Hc : Z.abs (ArmsGz4951S.gz_seek_off (h_n e) (Z.of_N wh) offsel mag (GzqS.gztell_m g)) <= 16 * mag
               \/ GzSeekM.gzseek64_plan g (ArmsGz4951S.gz_seek_off (h_n e) (Z.of_N wh) offsel mag (GzqS.gztell_m g)) (Z.of_N wh)
                  = GzSeekM.SkRefuse).
  { destruct (GzRunsKeepD.seek_off_cases_ru (h_n e) (Z.of_N wh) offsel mag (GzqS.gztell_m g) ltac:(lia)) as [C|[C|(C & W & T)]];
      [left; exact C| right; rewrite C; exact (GzRunsKeepD.plan_min_ru g _ Hbnd Hh0)| right; rewrite C, W; exact (GzRunsKeepD.plan_max_ru g T)]. }
  assert (Hrg : - 2 ^ 63 <= ArmsGz4951S.gz_seek_off (h_n e) (Z.of_N wh) offsel mag (GzqS.gztell_m g) < 2 ^ 63).
  { destruct (GzRunsKeepD.seek_off_cases_ru (h_n e) (Z.of_N wh) offsel mag (GzqS.gztell_m g) ltac:(lia)) as [C|[C|(C & _ & _)]];
      [| rewrite C; unfold ArmsGz4951S.LLONG_MIN, GzSeekM.GZ_OFF_MAX| rewrite C; unfold ArmsGz4951S.LLONG_MAX, GzSeekM.GZ_OFF_MAX];
      GzRunsKeepD.pw_lia. }
  eapply dT_bind;
    [eapply RS_lift_grow;
       [ intros gh a gh' Hw E;
         exact (GzGrowS_proof.gzseek64_grow g _ _ gh a gh' Hen Hbnd Hwh Hrg E)
       | exact (GzGrowArmsS_proof.gz_seek_arm_cap g _ _ mag Hmag Hc) | lia | exact Hg]
    | intros [r g1]].
  apply dT_pre_constR. intros E1. cbn [snd] in E1.
  eapply dT_bind; [apply RU_hstore; exact E1| intros ?].
  apply GzipPositionLogic.RU_tail; kh_tac.
Qed.
End Writes.
