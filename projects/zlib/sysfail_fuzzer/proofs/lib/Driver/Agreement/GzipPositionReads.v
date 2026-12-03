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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState GzBoundS GzBoundS_proof GzGrowS GzGrowS_proof ZHooksS
     StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzGrowArmsS GzGrowArmsS_proof GzOpenArmS GzCfgArmsS GzReadArmS
     GzRdArmsS GzGetsArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require GzEaGzOpsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require GzipPositionLogic GzipPositionTable.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require GzipPositionRange.
Section Reads.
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
Lemma RU_lift_post : forall {A} s (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (P : A -> Prop),
  (forall gh a gh', SysState.sys_wf (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet (a, gh') -> P a) ->
  dT (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) (ZHooksS.zliftS (St:=PStateA) (ptr:=aptr) dm afreeD ZHooksD.G0 m)
     (fun a d => RUN (s - 1) (d_h d) /\ P a).
Proof.
  intros A s m P Hm. unfold ZHooksS.zliftS, DslPrimD.ret, DslPrimD.modify.
  apply dT_at. intros d0 E0.
  eapply dT_bind with (R := fun d (d' : DS) => d = d0 /\ d' = d0); [apply dT_get; intros d ->; split; reflexivity|].
  intros d. apply dT_at. intros d1 [-> ->].
  destruct (m (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d0)) as [[a gh']|bs k|code|k] eqn:Erun; [| apply dT_unr ..].
  destruct E0 as (HR & _ & HW).
  pose proof (Hm (ZHooksS.gs0 d0) a gh' HW Erun) as Pa.
  eapply dT_bind with (R := fun _ (d' : DS) => d_h d' = d_h d0).
  - eapply dT_conseq; [exact (BudKeepD.KH_replay dm afreeD _ (d_h d0))| intros d ->; reflexivity| auto].
  - intros _. eapply dT_bind with (R := fun _ (d' : DS) => RUN (s - 1) (d_h d')).
    + apply dT_modify. intros d E. destruct d. cbn in E |- *. rewrite E. exact HR.
    + intros _. apply dT_ret. intros d Hd. split; [exact Hd| exact Pa].
Qed.

Lemma dT_of_KHR : forall {A} s (P : DS -> Prop) (m : MDP A), (forall d, P d -> RUN s (d_h d)) -> KHT (RUN s) m ->
  dT P m (fun _ d => RUN s (d_h d)).
Proof. intros A s P m HP H. eapply dT_conseq; [exact H| exact HP| auto]. Qed.

Ltac ru_tail s :=
  let HS := fresh "HS" in let HC := fresh "HC" in let HP := fresh "HP" in let HD := fresh "HD" in
  pose proof (GzRunsKeepD.RUN_set_nongz s) as HS; pose proof (GzipPositionTable.KH_RUN_hclear resv s) as HC;
  pose proof (GzipPositionTable.KH_RUN_hput resv s) as HP; pose proof (GzipPositionTable.KH_RUN_hdrop resv s) as HD;
  kh_tac.

Ltac ru_skip :=
  apply dT_ret; let d := fresh "d" in let HR := fresh "HR" in
  intros d (HR & _); eapply GzRunsKeepD.RUN_mono; [| exact HR]; lia.

Ltac ru_frame K := eapply dT_bind; [apply GzipPositionLogic.KQ_of_KHS; apply K|].

Ltac ru_gz w e g He :=
  destruct w as [[?slot e]|]; [| ru_skip];
  destruct (h_p e) as [[]|] eqn:He; try ru_skip;
  match goal with He' : h_p e = Some (ZO_gz ?gg) |- _ => try rename gg into g end.

Theorem grow_35 : forall sc s, 1 <= s <= GzipPositionRange.limit ->
  dT (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) (DriverWalk.arm resv sc 35%N) (fun _ d => RUN s (d_h d)).
Proof.
  intros sc s Hs.
  change (DriverWalk.arm resv sc 35%N) with (@GzOpenArmS.op_gz_open PStateA aptr dm afreeD psa_so set_so_psa).
  unfold GzOpenArmS.op_gz_open, znote, DslPrimD.ret.
  ru_frame @KHS_cstr. intros pc.
  destruct pc as [l|]; [| ru_skip]. cbv zeta.
  ru_frame @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzEaGzOpsD.KHS_gz_modeD. intros [mode rw].
  eapply dT_bind; [apply (RU_lift_post s _ (fun r => forall g, r = Some g -> runU s g))| intros r].
  { intros gh a gh' _ E g ->. destruct (GzGrowS_proof.gzopen_new _ _ gh g gh' E) as [Hl H0].
    apply GzRunsKeepD.RU_fresh; [lia| exact Hl| rewrite H0; exact GzRunsKeepRd.GZ_STEP_nonneg]. }
  cbv beta. apply GzipPositionLogic.dT_pre_constR. intros Pr.
  apply (dT_of_KHR s); [intros d HR; exact (GzRunsKeepD.RUN_mono (s - 1) s _ ltac:(lia) HR)|].
  pose proof (GzRunsKeepD.RUN_set_nongz s) as HS. pose proof (GzipPositionTable.KH_RUN_hclear resv s) as HC.
  pose proof (GzipPositionTable.KH_RUN_hput resv s) as HP. pose proof (GzipPositionTable.KH_RUN_hdrop resv s) as HD.
  kh_tac.
  all: apply HP; intros g0 E; injection E as <-; apply Pr; reflexivity.
Qed.

Theorem grow_36 : forall sc s, 1 <= s <= GzipPositionRange.limit ->
  dT (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) (DriverWalk.arm resv sc 36%N) (fun _ d => RUN s (d_h d)).
Proof.
  intros sc s Hs.
  change (DriverWalk.arm resv sc 36%N) with (@GzCfgArmsS.op_gz_dopen PStateA aptr dm afreeD psa_so set_so_psa).
  unfold GzCfgArmsS.op_gz_dopen, znote, DslPrimD.ret.
  ru_frame @KHS_choice. intros src.
  eapply dT_bind; [| intros fdo].
  { apply GzipPositionLogic.KQ_of_KHS. intros h S. cbv zeta.
    repeat first [apply KHSa_of, KHS_choice | apply KHSa_of, KHS_hget | khs_step]. }
  destruct fdo as [fd|]; [| ru_skip].
  ru_frame @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzEaGzOpsD.KHS_gz_modeD. intros [mode rw].
  eapply dT_bind; [apply (RU_lift_post s _ (fun r => forall g, r = Some g -> runU s g))| intros r].
  { intros gh a gh' _ E g ->. destruct (GzGrowS_proof.gzdopen_new _ _ gh g gh' E) as [Hl H0].
    apply GzRunsKeepD.RU_fresh; [lia| exact Hl| rewrite H0; exact GzRunsKeepRd.GZ_STEP_nonneg]. }
  cbv beta. apply GzipPositionLogic.dT_pre_constR. intros Pr.
  apply (dT_of_KHR s); [intros d HR; exact (GzRunsKeepD.RUN_mono (s - 1) s _ ltac:(lia) HR)|].
  pose proof (GzRunsKeepD.RUN_set_nongz s) as HS. pose proof (GzipPositionTable.KH_RUN_hclear resv s) as HC.
  pose proof (GzipPositionTable.KH_RUN_hput resv s) as HP. pose proof (GzipPositionTable.KH_RUN_hdrop resv s) as HD.
  kh_tac.
  all: apply HP; intros g0 E; injection E as <-; apply Pr; reflexivity.
Qed.

Theorem grow_37 : forall sc s, 1 <= s <= GzipPositionRange.limit ->
  dT (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) (DriverWalk.arm resv sc 37%N) (fun _ d => RUN s (d_h d)).
Proof.
  intros sc s Hs.
  change (DriverWalk.arm resv sc 37%N) with (@GzCfgArmsS.op_gz_buffer PStateA aptr psa_so set_so_psa).
  unfold GzCfgArmsS.op_gz_buffer, znote, DslPrimD.ret, DslPrimD.modify.
  eapply dT_bind; [apply GzipPositionLogic.RU_hget| intros w]. apply GzipPositionLogic.dT_pre_constR. intros Fw.
  ru_frame @KHS_choice. intros sel.
  ru_gz w e g He.
  destruct (Fw _ e g eq_refl He) as [Hg HO]. cbv zeta.
  match goal with |- context [GzBufferS.gzbuffer_m g ?sz] =>
    pose proof (GzGrowS_proof.gzbuffer_grow g sz) as Gb; destruct (GzBufferS.gzbuffer_m g sz) as [r g'] eqn:Eb end.
  try rewrite Eb in Gb. cbn [snd] in Gb.
  pose proof (GzRunsKeepRd.runU_grow s 0 g g' ltac:(lia) GzRunsKeepRd.GZ_STEP_nonneg Hg Gb) as Hg'.
  eapply dT_bind; [eapply dT_conseq; [apply (GzipPositionLogic.RU_set_gz s _ K_GZ g' (h_n e) Hg')| intros d (HR & _); exact HR|
                                      intros a d H; exact H]| intros ?u].
  apply (dT_of_KHR s); [intros d H; exact H|]. ru_tail s.
Qed.

Theorem grow_38 : forall sc s, 1 <= s <= GzipPositionRange.limit ->
  dT (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) (DriverWalk.arm resv sc 38%N) (fun _ d => RUN s (d_h d)).
Proof.
  intros sc s Hs.
  change (DriverWalk.arm resv sc 38%N) with (@GzCfgArmsS.op_gz_setparams PStateA aptr dm afreeD psa_so set_so_psa StrError.strerror_m
                                (@GzErrorS.gz_error_h)).
  unfold GzCfgArmsS.op_gz_setparams, znote, DslPrimD.ret, DslPrimD.modify.
  eapply dT_bind; [apply GzipPositionLogic.RU_hget| intros w]. apply GzipPositionLogic.dT_pre_constR. intros Fw.
  ru_frame @KHS_choice. intros lv. ru_frame @KHS_choice. intros sv. cbv zeta.
  ru_gz w e g He.
  destruct (Fw _ e g eq_refl He) as [Hg HO].
  eapply dT_bind; [eapply (GzipPositionLogic.RU_lift_grow resv s 0 g _ snd)| intros [r g']].
  { intros gh a gh' HW E. eapply GzGrowS_proof.gzsetparams_grow;
      [exact (GzRunsKeepRd.entry_of_OI g HO)| exact (GzipPositionRange.bounded (s - 1) g ltac:(lia) Hg)| exact (GzRunsKeepRd.have0_of_OI g HO)
      | exact HW| exact E]. }
  { exact GzRunsKeepRd.GZ_STEP_nonneg. }
  { lia. }
  { exact Hg. }
  cbv beta. apply GzipPositionLogic.dT_pre_constR. intros Hg'. cbn [snd] in Hg'.
  eapply dT_bind; [apply (GzipPositionLogic.RU_set_gz s _ K_GZ g' (h_n e) Hg')| intros ?u].
  apply (dT_of_KHR s); [intros d H; exact H|]. ru_tail s.
Qed.

Theorem grow_39 : forall sc s, 1 <= s <= GzipPositionRange.limit ->
  dT (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) (DriverWalk.arm resv sc 39%N) (fun _ d => RUN s (d_h d)).
Proof.
  intros sc s Hs.
  change (DriverWalk.arm resv sc 39%N) with (@GzReadArmS.op_gz_read PStateA aptr dm afreeD psa_so set_so_psa).
  unfold GzReadArmS.op_gz_read, znote, zreport, DslPrimD.ret.
  eapply dT_bind; [apply GzipPositionLogic.RU_hget| intros w]. apply GzipPositionLogic.dT_pre_constR. intros Fw.
  eapply dT_bind; [apply BudKeepC.dT_and; [apply GzipPositionLogic.KQ_of_KHS, KHS_bounded| apply BudKeepC.dT_bounded_val]
                  | intros b].
  cbv beta. apply GzipPositionLogic.dT_pre_constR. intros Hb. unfold DslZlibS.SC_IO in Hb.
  ru_frame @KHS_flag. intros keepit.
  ru_gz w e g He.
  destruct (Fw _ e g eq_refl He) as [Hg HO]. cbv zeta.
  eapply dT_bind; [eapply (GzipPositionLogic.RU_lift_grow resv s (Z.of_N b + GzGrowS.GZ_B2) g _ snd)| intros [[r bytes] g']].
  { intros gh a gh' HW E. eapply GzGrowS_proof.gzread_grow;
      [exact (GzRunsKeepRd.entry_of_OI g HO)| exact (GzipPositionRange.bounded (s - 1) g ltac:(lia) Hg)| lia| exact HW| exact E]. }
  { apply GzGrowArmsS_proof.gz_read_arm_cap. lia. }
  { lia. }
  { exact Hg. }
  cbv beta. apply GzipPositionLogic.dT_pre_constR. intros Hg'. cbn [snd] in Hg'.
  eapply dT_bind; [apply (GzipPositionLogic.RU_hstore s _ K_GZ g' (h_n e) Hg')| intros ?u].
  apply (dT_of_KHR s); [intros d H; exact H|]. ru_tail s.
Qed.

Theorem grow_40 : forall sc s, 1 <= s <= GzipPositionRange.limit ->
  dT (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) (DriverWalk.arm resv sc 40%N) (fun _ d => RUN s (d_h d)).
Proof.
  intros sc s Hs.
  change (DriverWalk.arm resv sc 40%N) with (@GzRdArmsS.op_gz_fread PStateA aptr dm afreeD psa_so set_so_psa StrError.strerror_m
                                (@GzErrorS.gz_error_h) (fun G => @GzReadFuel.rd_look StrError.strerror_m G)
                                (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G)).
  unfold GzRdArmsS.op_gz_fread, GzRdArmsS.gz_of, znote, zreport, DslPrimD.ret.
  eapply dT_bind; [apply GzipPositionLogic.RU_hget| intros w]. apply GzipPositionLogic.dT_pre_constR. intros Fw.
  ru_frame @KHS_choice. intros size0. ru_frame @KHS_bounded. intros nitems0. ru_frame @KHS_flag. intros ov.
  ru_gz w e g He.
  destruct (Fw _ e g eq_refl He) as [Hg HO]. cbv zeta.
  set (size := if ov then 4294967297 else Z.of_N size0).
  assert (Hsz : 0 <= size) by (subst size; destruct ov; lia).
  destruct (GzRunsKeepRd.fread_operands size (Z.of_N nitems0) ov Hsz ltac:(lia) ltac:(intros ->; reflexivity)) as [Hn Hcase].
  set (nitems := if ov then 4294967296 else _) in *.
  eapply dT_bind; [eapply (GzipPositionLogic.RU_lift_grow resv s (GzGrowS.gzfread_bound size nitems) g _ snd)| intros [[r bytes] g']].
  { intros gh a gh' HW E. eapply GzGrowS_proof.gzfread_grow;
      [exact (GzRunsKeepRd.entry_of_OI g HO)| exact (GzipPositionRange.bounded (s - 1) g ltac:(lia) Hg)| exact Hsz| exact Hn
      | destruct Hcase as [C|[C|C]]; [left| right; left| right; right]; lia| exact HW| exact E]. }
  { apply GzGrowArmsS_proof.gz_fread_arm_cap; [exact Hsz| exact Hn| exact Hcase]. }
  { lia. }
  { exact Hg. }
  cbv beta. apply GzipPositionLogic.dT_pre_constR. intros Hg'. cbn [snd] in Hg'.
  eapply dT_bind; [apply (GzipPositionLogic.RU_hstore s _ K_GZ g' (h_n e) Hg')| intros ?u].
  apply (dT_of_KHR s); [intros d H; exact H|]. ru_tail s.
Qed.

Theorem grow_41 : forall sc s, 1 <= s <= GzipPositionRange.limit ->
  dT (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) (DriverWalk.arm resv sc 41%N) (fun _ d => RUN s (d_h d)).
Proof.
  intros sc s Hs.
  change (DriverWalk.arm resv sc 41%N) with (@GzRdArmsS.op_gz_getc PStateA aptr dm afreeD psa_so set_so_psa StrError.strerror_m
                                (@GzErrorS.gz_error_h) (fun G => @GzReadFuel.rd_look StrError.strerror_m G)
                                (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G)).
  unfold GzRdArmsS.op_gz_getc, GzRdArmsS.gz_of, znote, DslPrimD.ret.
  eapply dT_bind; [apply GzipPositionLogic.RU_hget| intros w]. apply GzipPositionLogic.dT_pre_constR. intros Fw.
  ru_frame @KHS_choice. intros v.
  ru_gz w e g He.
  destruct (Fw _ e g eq_refl He) as [Hg HO]. cbv zeta.
  destruct (v =? 0)%N.
  all: eapply dT_bind; [eapply (GzipPositionLogic.RU_lift_grow resv s (1 + GzGrowS.GZ_B2) g _ snd)| intros [c g']];
    [ intros gh a gh' HW E;
      first [ eapply GzGrowS_proof.gzgetc_macro_grow;
                [exact (GzRunsKeepRd.entry_of_OI g HO)| exact (GzipPositionRange.bounded (s - 1) g ltac:(lia) Hg)| exact (GzRunsKeepRd.have0_of_OI g HO)
                | exact HW| exact E]
            | eapply GzGrowS_proof.gzgetc_grow;
                [exact (GzRunsKeepRd.entry_of_OI g HO)| exact (GzipPositionRange.bounded (s - 1) g ltac:(lia) Hg)| exact HW| exact E] ]
    | exact GzGrowArmsS_proof.gz_getc_arm_cap
    | lia
    | exact Hg
    | ].
  all: cbv beta; apply GzipPositionLogic.dT_pre_constR; intros Hg'; cbn [snd] in Hg';
    eapply dT_bind; [apply (GzipPositionLogic.RU_hstore s _ K_GZ g' (h_n e) Hg')| intros ?u];
    apply (dT_of_KHR s); [intros d H; exact H|]; ru_tail s.
Qed.

Theorem grow_42 : forall sc s, 1 <= s <= GzipPositionRange.limit ->
  dT (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) (DriverWalk.arm resv sc 42%N) (fun _ d => RUN s (d_h d)).
Proof.
  intros sc s Hs.
  change (DriverWalk.arm resv sc 42%N) with (@GzRdArmsS.op_gz_ungetc PStateA aptr dm afreeD psa_so set_so_psa StrError.strerror_m
                                (@GzErrorS.gz_error_h) (fun G => @GzReadFuel.rd_look StrError.strerror_m G)
                                (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G)).
  unfold GzRdArmsS.op_gz_ungetc, GzRdArmsS.gz_of, znote, DslPrimD.ret.
  eapply dT_bind; [apply GzipPositionLogic.RU_hget| intros w]. apply GzipPositionLogic.dT_pre_constR. intros Fw.
  ru_frame @KHS_bounded. intros b. cbv zeta.
  ru_gz w e g He.
  destruct (Fw _ e g eq_refl He) as [Hg HO].
  eapply dT_bind; [eapply (GzipPositionLogic.RU_lift_grow resv s GzGrowS.GZ_B2 g _ snd)| intros [r g']].
  { intros gh a gh' HW E. eapply GzGrowS_proof.gzungetc_grow;
      [exact (GzRunsKeepRd.entry_of_OI g HO)| exact (GzipPositionRange.bounded (s - 1) g ltac:(lia) Hg)| exact HW| exact E]. }
  { pose proof GzGrowArmsS_proof.gz_getc_arm_cap as C. unfold GzGrowArmsS.gz_getc_arm_cap_stmt in C. lia. }
  { lia. }
  { exact Hg. }
  cbv beta. apply GzipPositionLogic.dT_pre_constR. intros Hg'. cbn [snd] in Hg'.
  eapply dT_bind; [apply (GzipPositionLogic.RU_hstore s _ K_GZ g' (h_n e) Hg')| intros ?u].
  apply (dT_of_KHR s); [intros d H; exact H|]. ru_tail s.
Qed.

Theorem grow_43 : forall sc s, 1 <= s <= GzipPositionRange.limit ->
  dT (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) (DriverWalk.arm resv sc 43%N) (fun _ d => RUN s (d_h d)).
Proof.
  intros sc s Hs.
  change (DriverWalk.arm resv sc 43%N) with (@GzGetsArmS.op_gz_gets PStateA aptr dm afreeD psa_so set_so_psa).
  unfold GzGetsArmS.op_gz_gets, znote, zreport, DslPrimD.ret.
  eapply dT_bind; [apply GzipPositionLogic.RU_hget| intros w]. apply GzipPositionLogic.dT_pre_constR. intros Fw.
  eapply dT_bind; [apply BudKeepC.dT_and; [apply GzipPositionLogic.KQ_of_KHS, KHS_bounded| apply BudKeepC.dT_bounded_val]
                  | intros b].
  cbv beta. apply GzipPositionLogic.dT_pre_constR. intros Hb. unfold DslZlibS.SC_IO in Hb.
  ru_gz w e g He.
  destruct (Fw _ e g eq_refl He) as [Hg HO]. cbv zeta.
  eapply dT_bind; [eapply (GzipPositionLogic.RU_lift_grow resv s (Z.of_N b + GzGrowS.GZ_B2) g _ snd)| intros [out g']].
  { intros gh a gh' HW E. eapply GzGrowS_proof.gzgets_grow;
      [exact (GzRunsKeepRd.entry_of_OI g HO)| exact (GzipPositionRange.bounded (s - 1) g ltac:(lia) Hg)| lia| exact HW| exact E]. }
  { apply GzGrowArmsS_proof.gz_read_arm_cap. lia. }
  { lia. }
  { exact Hg. }
  cbv beta. apply GzipPositionLogic.dT_pre_constR. intros Hg'. cbn [snd] in Hg'.
  eapply dT_bind; [apply (GzipPositionLogic.RU_hstore s _ K_GZ g' (h_n e) Hg')| intros ?u].
  apply (dT_of_KHR s); [intros d H; exact H|]. ru_tail s.
Qed.
End Reads.
