(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState GzBoundS GzBoundS_proof GzGrowS GzGrowS_proof ZHooksS
     GzCloseOI GzCloseRunS GzReadM GzReadFuel GzRdSFuel GzRdOpsM GzGetsM GzOpenM GzDopenM GzBufferS GzSetparamsM GzErrorS
     StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzGrowArmsS GzGrowArmsS_proof GzOpenArmS GzCfgArmsS GzReadArmS
     GzRdArmsS GzGetsArmS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ZArmsGenS ZArmsGenS48 ZArmsModelS OIdef BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import GzEaOpsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require GzEaGzOpsD GzRunsKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).
#[local] Abbreviation KHT := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzEaOpsD.KH.
#[local] Abbreviation runU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_runU.
#[local] Abbreviation RUN := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepD.RUN.
#[local] Abbreviation QRU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsKeepD.QRU.
#[local] Abbreviation ZST := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS.

 
 
Lemma keeps_runs_gzM : forall {A} k s (m : MDP A), (28 <= k)%N ->
  (1 <= s <= GzBoundS.GZ_STEPS_MAX -> dT (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) m (fun _ d => RUN s (d_h d))) ->
  GzRunsKeepD.keeps_runs k s m.
Proof.
  intros A k s m Hk H. unfold GzRunsKeepD.keeps_runs. intros d st (Hs & HR & _ & HL & _ & HW).
  exact (H Hs d st (conj HR (conj (GzRunsKeepD.OIT_of_libinvSD d HL) (HW Hk)))).
Qed.

 
Lemma RU_lift_post : forall {A} s (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (P : A -> Prop),
  (forall gh a gh', SysState.sys_wf (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet (a, gh') -> P a) ->
  dT (fun d : DS => QRU s (d_h d) (zt_sys (d_t d))) (ZHooksS.zliftS (St:=PState) (ptr:=bptr) raw_malloc raw_free ZHooksD.G0 m)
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
  - eapply dT_conseq; [exact (BudKeepD.KH_replay raw_malloc raw_free _ (d_h d0))| intros d ->; reflexivity| auto].
  - intros _. eapply dT_bind with (R := fun _ (d' : DS) => RUN (s - 1) (d_h d')).
    + apply dT_modify. intros d E. destruct d. cbn in E |- *. rewrite E. exact HR.
    + intros _. apply dT_ret. intros d Hd. split; [exact Hd| exact Pa].
Qed.

 
Lemma dT_of_KHR : forall {A} s (P : DS -> Prop) (m : MDP A), (forall d, P d -> RUN s (d_h d)) -> KHT (RUN s) m ->
  dT P m (fun _ d => RUN s (d_h d)).
Proof. intros A s P m HP H. eapply dT_conseq; [exact H| exact HP| auto]. Qed.

 
Lemma runU_grow : forall s b g g', 1 <= s -> b <= GzBoundS.GZ_STEP -> runU (s - 1) g -> GzGrowS.grow b g g' -> runU s g'.
Proof.
  intros s b g g' Hs Hb [Hl Hsum] Gg. destruct (Gg Hl) as [Hl' Hs'].
  replace s with ((s - 1) + 1) by lia.
  apply (GzBoundS_proof.gz_runU_step (s - 1) g g'); [lia| exact (conj Hl Hsum)| exact Hl'| lia].
Qed.

 
Lemma tall_andrd : forall {R} (P Q : R -> Prop) (t : itree node (ITree.Exc.exc R)), tall P t -> tall Q t -> tall (fun r => P r /\ Q r) t.
Proof. induction t as [[|r]|n k IH]; cbn; intros HP HQ; auto. Qed.
Lemma tall_truerd : forall {R} (t : itree node (ITree.Exc.exc R)), tall (fun _ => True) t.
Proof. induction t as [[|r]|n k IH]; cbn; auto. Qed.
Lemma dT_andrd : forall {A} (m : MDP A) (P : DS -> Prop) (Q1 Q2 : A -> DS -> Prop),
  dT P m Q1 -> dT P m Q2 -> dT P m (fun a d => Q1 a d /\ Q2 a d).
Proof. intros A m P Q1 Q2 H1 H2 d s HP. apply tall_andrd; [exact (H1 d s HP)| exact (H2 d s HP)]. Qed.
Lemma dT_bounded_valrd : forall (P : DS -> Prop) cap,
  dT P (dsl_bounded (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz cap) (fun n _ => (n <= cap)%N).
Proof.
  intros P cap. unfold dsl_bounded, DslPrimD.ret. eapply (dT_bind _ _ _ (fun _ _ => True)); [intros d s _; apply tall_truerd|].
  intros x. apply dT_ret. intros d _.
  match goal with |- (Z.to_N x mod (?c + 1) <= cap)%N =>
    pose proof (N.mod_upper_bound (Z.to_N x) (c + 1) ltac:(lia)); destruct (N.ltb_spec (DSL_BUF_MAX Lz) cap); lia end.
Qed.

Lemma GZ_STEP_nonneg : 0 <= GzBoundS.GZ_STEP.
Proof. unfold GzBoundS.GZ_STEP. apply Z.pow_nonneg. lia. Qed.

 
Lemma entry_of_OI : forall g, OIdef.OI_D (ZO_gz g) -> GzGrowS.gz_entry g.
Proof.
  intros g HO. split; [exact (GzCloseOI.gzclose_ok_of_OI_D g HO)|].
  intros Hm. apply OIdef.OI_D_gz in HO. destruct HO as (_ & [(_ & _ & HQ & HU & HB & _)|(Hw & _)] & _).
  - exact (conj HQ (conj HU HB)).
  - exfalso. rewrite Hm in Hw. unfold GzStateS.GZ_READ, GzStateS.GZ_WRITE in Hw. lia.
Qed.
Lemma have0_of_OI : forall g, OIdef.OI_D (ZO_gz g) -> GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzStateS.gz_have g = 0.
Proof.
  intros g HO Hm. apply OIdef.OI_D_gz in HO. destruct HO as (_ & [(Hr & _)|(_ & _ & H0)] & _).
  - exfalso. rewrite Hm in Hr. unfold GzStateS.GZ_READ, GzStateS.GZ_WRITE in Hr. lia.
  - exact H0.
Qed.

 
Lemma fread_operands : forall (size nitems0 : Z) (ov : bool), 0 <= size -> 0 <= nitems0 ->
  (ov = true -> size = 4294967297) ->
  let nitems := if ov then 4294967296
                else if negb (size =? 0) && (Z.of_N DslZlibS.SC_IO <? size * nitems0) then Z.of_N DslZlibS.SC_IO / size
                else nitems0 in
  0 <= nitems /\ (size = 0 \/ size * nitems <= 32768 \/ 2 ^ 64 <= size * nitems).
Proof.
  intros size n0 ov Hs Hn Hov nitems. subst nitems. unfold DslZlibS.SC_IO.
  destruct ov.
  - rewrite (Hov eq_refl). split; [lia|]. right; right. apply Z.leb_le. reflexivity.
  - destruct (Z.eqb_spec size 0) as [E0|N0]; [cbn [negb andb]; split; [lia| left; exact E0]|].
    cbn [negb andb]. destruct (Z.ltb_spec (Z.of_N 32768) (size * n0)) as [Lt|Ge].
    + split; [apply Z.div_pos; lia|]. right; left.
      pose proof (Z.mul_div_le (Z.of_N 32768) size ltac:(lia)). cbn in *. lia.
    + split; [lia|]. right; left. cbn in Ge. lia.
Qed.

 
Ltac ru_tail s :=
  let HS := fresh "HS" in let HC := fresh "HC" in let HP := fresh "HP" in let HD := fresh "HD" in
  pose proof (GzRunsKeepD.RUN_set_nongz s) as HS; pose proof (GzRunsKeepD.KH_RUN_hclear s) as HC;
  pose proof (GzRunsKeepD.KH_RUN_hput s) as HP; pose proof (GzRunsKeepD.KH_RUN_hdrop s) as HD;
  kh_tac.
 
Ltac ru_skip :=
  apply dT_ret; let d := fresh "d" in let HR := fresh "HR" in
  intros d (HR & _); eapply GzRunsKeepD.RUN_mono; [| exact HR]; lia.
 
Ltac ru_frame K := eapply dT_bind; [apply GzRunsKeepD.KQ_of_KHS; apply K|].
 
Ltac ru_gz w e g He :=
  destruct w as [[?slot e]|]; [| ru_skip];
  destruct (h_p e) as [[]|] eqn:He; try ru_skip;
  match goal with He' : h_p e = Some (ZO_gz ?gg) |- _ => try rename gg into g end.

 
Theorem KRUNS_op35 : forall sc s, GzRunsKeepD.keeps_runs 35 s (ZST sc 35%N).
Proof.
  intros sc s. apply keeps_runs_gzM; [lia| intros Hs].
  change (ZST sc 35%N) with (@GzOpenArmS.op_gz_open PState bptr raw_malloc raw_free ps_so set_so_ps).
  unfold GzOpenArmS.op_gz_open, znote, DslPrimD.ret.
  ru_frame @KHS_cstr. intros pc.
  destruct pc as [l|]; [| ru_skip]. cbv zeta.
  ru_frame @GzEaGzOpsD.KHS_gz_modeD. intros [mode rw].
  eapply dT_bind; [apply (RU_lift_post s _ (fun r => forall g, r = Some g -> runU s g))| intros r].
  { intros gh a gh' _ E g ->. destruct (GzGrowS_proof.gzopen_new _ _ gh g gh' E) as [Hl H0].
    apply GzRunsKeepD.RU_fresh; [lia| exact Hl| rewrite H0; exact GZ_STEP_nonneg]. }
  cbv beta. apply GzRunsKeepD.dT_pre_constR. intros Pr.
  apply (dT_of_KHR s); [intros d HR; exact (GzRunsKeepD.RUN_mono (s - 1) s _ ltac:(lia) HR)|].
  pose proof (GzRunsKeepD.RUN_set_nongz s) as HS. pose proof (GzRunsKeepD.KH_RUN_hclear s) as HC.
  pose proof (GzRunsKeepD.KH_RUN_hput s) as HP. pose proof (GzRunsKeepD.KH_RUN_hdrop s) as HD.
  kh_tac.
  all: apply HP; intros g0 E; injection E as <-; apply Pr; reflexivity.
Qed.

Theorem KRUNS_op36 : forall sc s, GzRunsKeepD.keeps_runs 36 s (ZST sc 36%N).
Proof.
  intros sc s. apply keeps_runs_gzM; [lia| intros Hs].
  change (ZST sc 36%N) with (@GzCfgArmsS.op_gz_dopen PState bptr raw_malloc raw_free ps_so set_so_ps).
  unfold GzCfgArmsS.op_gz_dopen, znote, DslPrimD.ret.
  ru_frame @KHS_choice. intros src.
  eapply dT_bind; [| intros fdo].
  { apply GzRunsKeepD.KQ_of_KHS. intros h S. cbv zeta.
    repeat first [apply KHSa_of, KHS_choice | apply KHSa_of, KHS_hget | khs_step]. }
  destruct fdo as [fd|]; [| ru_skip].
  ru_frame @GzEaGzOpsD.KHS_gz_modeD. intros [mode rw].
  eapply dT_bind; [apply (RU_lift_post s _ (fun r => forall g, r = Some g -> runU s g))| intros r].
  { intros gh a gh' _ E g ->. destruct (GzGrowS_proof.gzdopen_new _ _ gh g gh' E) as [Hl H0].
    apply GzRunsKeepD.RU_fresh; [lia| exact Hl| rewrite H0; exact GZ_STEP_nonneg]. }
  cbv beta. apply GzRunsKeepD.dT_pre_constR. intros Pr.
  apply (dT_of_KHR s); [intros d HR; exact (GzRunsKeepD.RUN_mono (s - 1) s _ ltac:(lia) HR)|].
  pose proof (GzRunsKeepD.RUN_set_nongz s) as HS. pose proof (GzRunsKeepD.KH_RUN_hclear s) as HC.
  pose proof (GzRunsKeepD.KH_RUN_hput s) as HP. pose proof (GzRunsKeepD.KH_RUN_hdrop s) as HD.
  kh_tac.
  all: apply HP; intros g0 E; injection E as <-; apply Pr; reflexivity.
Qed.

 
Theorem KRUNS_op37 : forall sc s, GzRunsKeepD.keeps_runs 37 s (ZST sc 37%N).
Proof.
  intros sc s. apply keeps_runs_gzM; [lia| intros Hs].
  change (ZST sc 37%N) with (@GzCfgArmsS.op_gz_buffer PState bptr ps_so set_so_ps).
  unfold GzCfgArmsS.op_gz_buffer, znote, DslPrimD.ret, DslPrimD.modify.
  eapply dT_bind; [apply GzRunsKeepD.RU_hget| intros w]. apply GzRunsKeepD.dT_pre_constR. intros Fw.
  ru_frame @KHS_choice. intros sel.
  ru_gz w e g He.
  destruct (Fw _ e g eq_refl He) as [Hg HO]. cbv zeta.
  match goal with |- context [GzBufferS.gzbuffer_m g ?sz] =>
    pose proof (GzGrowS_proof.gzbuffer_grow g sz) as Gb; destruct (GzBufferS.gzbuffer_m g sz) as [r g'] eqn:Eb end.
  try rewrite Eb in Gb. cbn [snd] in Gb.
  pose proof (runU_grow s 0 g g' ltac:(lia) GZ_STEP_nonneg Hg Gb) as Hg'.
  eapply dT_bind; [eapply dT_conseq; [apply (GzRunsKeepD.RU_set_gz s _ K_GZ g' (h_n e) Hg')| intros d (HR & _); exact HR|
                                      intros a d H; exact H]| intros ?u].
  apply (dT_of_KHR s); [intros d H; exact H|]. ru_tail s.
Qed.

 
Theorem KRUNS_op38 : forall sc s, GzRunsKeepD.keeps_runs 38 s (ZST sc 38%N).
Proof.
  intros sc s. apply keeps_runs_gzM; [lia| intros Hs].
  change (ZST sc 38%N) with (@GzCfgArmsS.op_gz_setparams PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m
                                (@GzErrorS.gz_error_h)).
  unfold GzCfgArmsS.op_gz_setparams, znote, DslPrimD.ret, DslPrimD.modify.
  eapply dT_bind; [apply GzRunsKeepD.RU_hget| intros w]. apply GzRunsKeepD.dT_pre_constR. intros Fw.
  ru_frame @KHS_choice. intros lv. ru_frame @KHS_choice. intros sv. cbv zeta.
  ru_gz w e g He.
  destruct (Fw _ e g eq_refl He) as [Hg HO].
  eapply dT_bind; [eapply (GzRunsKeepD.RU_lift_grow s 0 g _ snd)| intros [r g']].
  { intros gh a gh' HW E. eapply GzGrowS_proof.gzsetparams_grow;
      [exact (entry_of_OI g HO)| exact (GzBoundS_proof.gz_runU_bnd (s - 1) g ltac:(lia) Hg)| exact (have0_of_OI g HO)
      | exact HW| exact E]. }
  { exact GZ_STEP_nonneg. }
  { lia. }
  { exact Hg. }
  cbv beta. apply GzRunsKeepD.dT_pre_constR. intros Hg'. cbn [snd] in Hg'.
  eapply dT_bind; [apply (GzRunsKeepD.RU_set_gz s _ K_GZ g' (h_n e) Hg')| intros ?u].
  apply (dT_of_KHR s); [intros d H; exact H|]. ru_tail s.
Qed.

 
Theorem KRUNS_op39 : forall sc s, GzRunsKeepD.keeps_runs 39 s (ZST sc 39%N).
Proof.
  intros sc s. apply keeps_runs_gzM; [lia| intros Hs].
  change (ZST sc 39%N) with (@GzReadArmS.op_gz_read PState bptr raw_malloc raw_free ps_so set_so_ps).
  unfold GzReadArmS.op_gz_read, znote, zreport, DslPrimD.ret.
  eapply dT_bind; [apply GzRunsKeepD.RU_hget| intros w]. apply GzRunsKeepD.dT_pre_constR. intros Fw.
  eapply dT_bind; [apply dT_andrd; [apply GzRunsKeepD.KQ_of_KHS, KHS_bounded| apply dT_bounded_valrd]
                  | intros b].
  cbv beta. apply GzRunsKeepD.dT_pre_constR. intros Hb. unfold DslZlibS.SC_IO in Hb.
  ru_frame @KHS_flag. intros keepit.
  ru_gz w e g He.
  destruct (Fw _ e g eq_refl He) as [Hg HO]. cbv zeta.
  eapply dT_bind; [eapply (GzRunsKeepD.RU_lift_grow s (Z.of_N b + GzGrowS.GZ_B2) g _ snd)| intros [[r bytes] g']].
  { intros gh a gh' HW E. eapply GzGrowS_proof.gzread_grow;
      [exact (entry_of_OI g HO)| exact (GzBoundS_proof.gz_runU_bnd (s - 1) g ltac:(lia) Hg)| lia| exact HW| exact E]. }
  { apply GzGrowArmsS_proof.gz_read_arm_cap. lia. }
  { lia. }
  { exact Hg. }
  cbv beta. apply GzRunsKeepD.dT_pre_constR. intros Hg'. cbn [snd] in Hg'.
  eapply dT_bind; [apply (GzRunsKeepD.RU_hstore s _ K_GZ g' (h_n e) Hg')| intros ?u].
  apply (dT_of_KHR s); [intros d H; exact H|]. ru_tail s.
Qed.

Theorem KRUNS_op40 : forall sc s, GzRunsKeepD.keeps_runs 40 s (ZST sc 40%N).
Proof.
  intros sc s. apply keeps_runs_gzM; [lia| intros Hs].
  change (ZST sc 40%N) with (@GzRdArmsS.op_gz_fread PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m
                                (@GzErrorS.gz_error_h) (fun G => @GzReadFuel.rd_look StrError.strerror_m G)
                                (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G)).
  unfold GzRdArmsS.op_gz_fread, GzRdArmsS.gz_of, znote, zreport, DslPrimD.ret.
  eapply dT_bind; [apply GzRunsKeepD.RU_hget| intros w]. apply GzRunsKeepD.dT_pre_constR. intros Fw.
  ru_frame @KHS_choice. intros size0. ru_frame @KHS_bounded. intros nitems0. ru_frame @KHS_flag. intros ov.
  ru_gz w e g He.
  destruct (Fw _ e g eq_refl He) as [Hg HO]. cbv zeta.
  set (size := if ov then 4294967297 else Z.of_N size0).
  assert (Hsz : 0 <= size) by (subst size; destruct ov; lia).
  destruct (fread_operands size (Z.of_N nitems0) ov Hsz ltac:(lia) ltac:(intros ->; reflexivity)) as [Hn Hcase].
  set (nitems := if ov then 4294967296 else _) in *.
  eapply dT_bind; [eapply (GzRunsKeepD.RU_lift_grow s (GzGrowS.gzfread_bound size nitems) g _ snd)| intros [[r bytes] g']].
  { intros gh a gh' HW E. eapply GzGrowS_proof.gzfread_grow;
      [exact (entry_of_OI g HO)| exact (GzBoundS_proof.gz_runU_bnd (s - 1) g ltac:(lia) Hg)| exact Hsz| exact Hn
      | destruct Hcase as [C|[C|C]]; [left| right; left| right; right]; lia| exact HW| exact E]. }
  { apply GzGrowArmsS_proof.gz_fread_arm_cap; [exact Hsz| exact Hn| exact Hcase]. }
  { lia. }
  { exact Hg. }
  cbv beta. apply GzRunsKeepD.dT_pre_constR. intros Hg'. cbn [snd] in Hg'.
  eapply dT_bind; [apply (GzRunsKeepD.RU_hstore s _ K_GZ g' (h_n e) Hg')| intros ?u].
  apply (dT_of_KHR s); [intros d H; exact H|]. ru_tail s.
Qed.

Theorem KRUNS_op41 : forall sc s, GzRunsKeepD.keeps_runs 41 s (ZST sc 41%N).
Proof.
  intros sc s. apply keeps_runs_gzM; [lia| intros Hs].
  change (ZST sc 41%N) with (@GzRdArmsS.op_gz_getc PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m
                                (@GzErrorS.gz_error_h) (fun G => @GzReadFuel.rd_look StrError.strerror_m G)
                                (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G)).
  unfold GzRdArmsS.op_gz_getc, GzRdArmsS.gz_of, znote, DslPrimD.ret.
  eapply dT_bind; [apply GzRunsKeepD.RU_hget| intros w]. apply GzRunsKeepD.dT_pre_constR. intros Fw.
  ru_frame @KHS_choice. intros v.
  ru_gz w e g He.
  destruct (Fw _ e g eq_refl He) as [Hg HO]. cbv zeta.
  destruct (v =? 0)%N.
  all: eapply dT_bind; [eapply (GzRunsKeepD.RU_lift_grow s (1 + GzGrowS.GZ_B2) g _ snd)| intros [c g']];
    [ intros gh a gh' HW E;
      first [ eapply GzGrowS_proof.gzgetc_macro_grow;
                [exact (entry_of_OI g HO)| exact (GzBoundS_proof.gz_runU_bnd (s - 1) g ltac:(lia) Hg)| exact (have0_of_OI g HO)
                | exact HW| exact E]
            | eapply GzGrowS_proof.gzgetc_grow;
                [exact (entry_of_OI g HO)| exact (GzBoundS_proof.gz_runU_bnd (s - 1) g ltac:(lia) Hg)| exact HW| exact E] ]
    | exact GzGrowArmsS_proof.gz_getc_arm_cap
    | lia
    | exact Hg
    | ].
  all: cbv beta; apply GzRunsKeepD.dT_pre_constR; intros Hg'; cbn [snd] in Hg';
    eapply dT_bind; [apply (GzRunsKeepD.RU_hstore s _ K_GZ g' (h_n e) Hg')| intros ?u];
    apply (dT_of_KHR s); [intros d H; exact H|]; ru_tail s.
Qed.

Theorem KRUNS_op42 : forall sc s, GzRunsKeepD.keeps_runs 42 s (ZST sc 42%N).
Proof.
  intros sc s. apply keeps_runs_gzM; [lia| intros Hs].
  change (ZST sc 42%N) with (@GzRdArmsS.op_gz_ungetc PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m
                                (@GzErrorS.gz_error_h) (fun G => @GzReadFuel.rd_look StrError.strerror_m G)
                                (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G)).
  unfold GzRdArmsS.op_gz_ungetc, GzRdArmsS.gz_of, znote, DslPrimD.ret.
  eapply dT_bind; [apply GzRunsKeepD.RU_hget| intros w]. apply GzRunsKeepD.dT_pre_constR. intros Fw.
  ru_frame @KHS_bounded. intros b. cbv zeta.
  ru_gz w e g He.
  destruct (Fw _ e g eq_refl He) as [Hg HO].
  eapply dT_bind; [eapply (GzRunsKeepD.RU_lift_grow s GzGrowS.GZ_B2 g _ snd)| intros [r g']].
  { intros gh a gh' HW E. eapply GzGrowS_proof.gzungetc_grow;
      [exact (entry_of_OI g HO)| exact (GzBoundS_proof.gz_runU_bnd (s - 1) g ltac:(lia) Hg)| exact HW| exact E]. }
  { pose proof GzGrowArmsS_proof.gz_getc_arm_cap as C. unfold GzGrowArmsS.gz_getc_arm_cap_stmt in C. lia. }
  { lia. }
  { exact Hg. }
  cbv beta. apply GzRunsKeepD.dT_pre_constR. intros Hg'. cbn [snd] in Hg'.
  eapply dT_bind; [apply (GzRunsKeepD.RU_hstore s _ K_GZ g' (h_n e) Hg')| intros ?u].
  apply (dT_of_KHR s); [intros d H; exact H|]. ru_tail s.
Qed.

Theorem KRUNS_op43 : forall sc s, GzRunsKeepD.keeps_runs 43 s (ZST sc 43%N).
Proof.
  intros sc s. apply keeps_runs_gzM; [lia| intros Hs].
  change (ZST sc 43%N) with (@GzGetsArmS.op_gz_gets PState bptr raw_malloc raw_free ps_so set_so_ps).
  unfold GzGetsArmS.op_gz_gets, znote, zreport, DslPrimD.ret.
  eapply dT_bind; [apply GzRunsKeepD.RU_hget| intros w]. apply GzRunsKeepD.dT_pre_constR. intros Fw.
  eapply dT_bind; [apply dT_andrd; [apply GzRunsKeepD.KQ_of_KHS, KHS_bounded| apply dT_bounded_valrd]
                  | intros b].
  cbv beta. apply GzRunsKeepD.dT_pre_constR. intros Hb. unfold DslZlibS.SC_IO in Hb.
  ru_gz w e g He.
  destruct (Fw _ e g eq_refl He) as [Hg HO]. cbv zeta.
  eapply dT_bind; [eapply (GzRunsKeepD.RU_lift_grow s (Z.of_N b + GzGrowS.GZ_B2) g _ snd)| intros [out g']].
  { intros gh a gh' HW E. eapply GzGrowS_proof.gzgets_grow;
      [exact (entry_of_OI g HO)| exact (GzBoundS_proof.gz_runU_bnd (s - 1) g ltac:(lia) Hg)| lia| exact HW| exact E]. }
  { apply GzGrowArmsS_proof.gz_read_arm_cap. lia. }
  { lia. }
  { exact Hg. }
  cbv beta. apply GzRunsKeepD.dT_pre_constR. intros Hg'. cbn [snd] in Hg'.
  eapply dT_bind; [apply (GzRunsKeepD.RU_hstore s _ K_GZ g' (h_n e) Hg')| intros ?u].
  apply (dT_of_KHR s); [intros d H; exact H|]. ru_tail s.
Qed.
