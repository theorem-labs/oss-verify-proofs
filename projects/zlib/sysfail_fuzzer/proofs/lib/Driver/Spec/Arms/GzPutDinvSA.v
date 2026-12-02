(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzRunS SysState GzWriteRun GzWrite_m GzPut_m GzPutRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD ZArmsGen BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepW DinvKeepS DinvKeepZ DinvKeepH.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA SpinePureSA DinvLiftA ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA DinvKeepDA DinvKeepHA DinvKeepSA DinvKeepWA DinvKeepZA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutDinvS.

Section GzPutDinvSA_R.
  Context {rcA0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).    
#[local] Abbreviation DSA := (dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).


Lemma stage_len_JA : forall cap kind, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAtA 0 (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.stageD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr cap kind)
  (fun bs => Forall (fun b => 0 <= b < 256) bs /\ (length bs <= N.to_nat cap)%nat).
Proof.
  intros cap kind. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.stageD, DslPrimD.ret. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_bind0A; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA 3)|]. intros pick _.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_bind0A with (V := fun r => forall bs, r = Some bs -> Forall (fun b => 0 <= b < 256) bs /\ (length bs <= N.to_nat cap)%nat).
  - destruct (_ && _)%bool.
    + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_bind0A; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.hget_JA kind)|]. intros g Hg. destruct g as [[s e]|]; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_retA; discriminate].
      destruct (h_p e) as [o|] eqn:Ep; [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_retA; discriminate]. cbv zeta. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_retA.
      intros bs E. injection E as <-. unfold zfirstn. split; [apply bytes_ok_firstn; exact (proj2 (Hg s e eq_refl) o Ep)|].
      rewrite length_firstn. destruct (Z.ltb_spec (Z.of_N cap) (h_n e)); cbv beta iota; lia.
    + apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_retA. discriminate.
  - intros r Hr. destruct r as [bs|]; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_retA; exact (Hr bs eq_refl)|].
    destruct (pick =? 1)%N; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.take_JA cap)|].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_bind0A; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.bounded_JA cap)|]. intros n Hn. cbv beta in Hn. destruct (n =? 0)%N; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_retA; split; [constructor| cbn; lia]|].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_conseqA; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.fill_JA n)| lia| intros a [Ha Hl]; split; [exact Ha| lia]].
Qed.


Lemma cstr_bytes_JA : forall cap, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAtA 0 (dsl_cstr (T:=zt) (H:=zobj) ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) Lz cap)
  (fun so => forall cs, so = Some cs -> Forall (fun b => 0 <= b < 256) cs).
Proof.
  intros cap. unfold dsl_cstr. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_bind0A; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.take_JA cap)|]. intros p _.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAt_conseqA; [exact (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dup_JA RESV ) p 1)| lia|]. intros q Hq cs E. rewrite (Hq cs E).
  apply Forall_app. split.
  - apply Forall_forall. intros x Hx. apply in_map_iff in Hx as (b & <- & _). unfold byte_of.
    change 255 with (Z.ones 8). rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound b (2^8) ltac:(lia)). lia.
  - assert (R : repeatN 1 0 = [0]) by reflexivity. rewrite R. constructor; [lia| constructor].
Qed.


Lemma ad_step_46A : GzPutRun.gzputc_run_stmt ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d)
    (@GzPutArmsS.op_gz_putc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).
Proof.
  intros HRUN d0 s (D0 & R0 & HPRE).
  pose proof (proj1 (proj2 HPRE)) as O0. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_sys d0 HPRE) as SW0.
  enough (H : dT (fun d => d = d0) (@GzPutArmsS.op_gz_putc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa) (fun _ d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d))
    by exact (H d0 s eq_refl).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.WK_startA d0 D0 O0 R0) as WK0.
  unfold GzPutArmsS.op_gz_putc, DslPrimD.ret, znote, GzPutArmsS.gz_of.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.stepWKA _ _ 0 0 d0 d0 _ _ WK0 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepHA.hgetok_JA K_GZ) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_hgetA K_GZ)). intros w d1 Hw WK1.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.stepWKA _ _ 0 (0 + 0) d0 d1 _ _ WK1 ltac:(lia) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.u16_JA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_u16A). intros c d2 _ WK2.
  destruct w as [[slot e]|]; cbv beta iota; [| apply dT_ret; intros d ->; exact (proj1 (proj1 (proj1 WK2)))].
  destruct (Hw slot e eq_refl) as (HN & _ & HOK).
  destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|] eqn:HP; cbv beta iota;
    try (apply dT_ret; intros d ->; exact (proj1 (proj1 (proj1 WK2)))).
  pose proof (HRUN g GzPutArmsS.GZ_ADDR_ANY c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutDinvS.wok_of_ok g (HOK g eq_refl))) as RUN.
  assert (LOG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.gzlogDA 16 ZHooksD.G0 (fun hk => GzPut_m.gzputc_m hk g GzPutArmsS.GZ_ADDR_ANY c))
    by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.gzlogD_of_eventsA 16 ZHooksD.G0 _ _ _ ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZ.gzrunE_of_runS _ _ _ _ _ _ RUN)).
  eapply (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.zliftSWA RESV ) 16 ZHooksD.G0); [exact (proj1 WK2)| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.WK_sysA _ _ _ WK2 SW0)| lia| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia| exact LOG|].
  intros [r g'] d3 W3. cbv beta iota. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.TJ_of_WA in W3.
  change (@GzPutArmsS.gz_hstore OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr slot K_GZ (ZO_gz g') (h_n e)) with (@hstore OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr slot K_GZ (ZO_gz g') (h_n e)).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.hstoreTA; [exact W3| unfold K_GZ; lia| exact HN| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.hbytes_ok; cbn [h_p]; intros bs0 [E0|E0]; discriminate E0|].
  intros d4 T4. cbv beta.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.noteTA; [exact T4| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia|]. intros d5 T5. cbv beta.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.retTA _ _ _ _ T5).
Qed.


Lemma ad_step_47A : GzPutRun.gzputs_run_stmt ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d)
    (@GzPutArmsS.op_gz_puts OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).
Proof.
  intros HRUN d0 s (D0 & R0 & HPRE).
  pose proof (proj1 (proj2 HPRE)) as O0. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_sys d0 HPRE) as SW0.
  enough (H : dT (fun d => d = d0) (@GzPutArmsS.op_gz_puts OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa) (fun _ d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d))
    by exact (H d0 s eq_refl).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.WK_startA d0 D0 O0 R0) as WK0.
  unfold GzPutArmsS.op_gz_puts, DslPrimD.ret, znote, GzPutArmsS.gz_of.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.stepWKA _ _ 0 0 d0 d0 _ _ WK0 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepHA.hgetok_JA K_GZ) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_hgetA K_GZ)). intros w d1 Hw WK1.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.stepWKA _ _ 0 (0 + 0) d0 d1 _ _ WK1 ltac:(lia) (cstr_bytes_JA 4096) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.KB_cstrA RESV ) 4096)). intros so d2 Hso WK2.
  destruct w as [[slot e]|]; cbv beta iota; [| destruct so; apply dT_ret; intros d ->; exact (proj1 (proj1 (proj1 WK2)))].
  destruct (Hw slot e eq_refl) as (HN & _ & HOK).
  destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|] eqn:HP; cbv beta iota;
    try (destruct so; apply dT_ret; intros d ->; exact (proj1 (proj1 (proj1 WK2)))).
  destruct so as [cs|]; cbv beta iota; [| apply dT_ret; intros d ->; exact (proj1 (proj1 (proj1 WK2)))].
  pose proof (HRUN g GzPutArmsS.GZ_ADDR_ANY (GzPutArmsS.cstr_before_nul cs) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutDinvS.wok_of_ok g (HOK g eq_refl))
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutDinvS.cstr_bytes cs (Hso cs eq_refl))) as RUN.
  assert (LOG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.gzlogDA 8 ZHooksD.G0 (fun hk => GzPut_m.gzputs_m hk g GzPutArmsS.GZ_ADDR_ANY (GzPutArmsS.cstr_before_nul cs)))
    by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.gzlogD_of_eventsA 8 ZHooksD.G0 _ _ _ ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZ.gzrunE_of_runS _ _ _ _ _ _ RUN)).
  eapply (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.zliftSWA RESV ) 8 ZHooksD.G0); [exact (proj1 WK2)| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.WK_sysA _ _ _ WK2 SW0)| lia| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia| exact LOG|].
  intros [r g'] d3 W3. cbv beta iota. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.TJ_of_WA in W3.
  change (@GzPutArmsS.gz_hstore OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr slot K_GZ (ZO_gz g') (h_n e)) with (@hstore OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr slot K_GZ (ZO_gz g') (h_n e)).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.hstoreTA; [exact W3| unfold K_GZ; lia| exact HN| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.hbytes_ok; cbn [h_p]; intros bs0 [E0|E0]; discriminate E0|].
  intros d4 T4. cbv beta.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.noteTA; [exact T4| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia|]. intros d5 T5. cbv beta.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.retTA _ _ _ _ T5).
Qed.


Lemma ad_step_45A : GzPutRun.gzfwrite_run_stmt -> forall sc_io_addr : Z,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d)
    (@GzPutArmsS.op_gz_fwrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.stageD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) sc_io_addr).
Proof.
  intros HRUN sc_io_addr d0 s (D0 & R0 & HPRE).
  pose proof (proj1 (proj2 HPRE)) as O0. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_sys d0 HPRE) as SW0.
  enough (H : dT (fun d => d = d0)
                (@GzPutArmsS.op_gz_fwrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.stageD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) sc_io_addr)
                (fun _ d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d))
    by exact (H d0 s eq_refl).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.WK_startA d0 D0 O0 R0) as WK0.
  unfold GzPutArmsS.op_gz_fwrite, DslPrimD.ret, znote, GzPutArmsS.gz_of.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.stepWKA _ _ 0 0 d0 d0 _ _ WK0 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepHA.hgetok_JA K_GZ) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_hgetA K_GZ)). intros w d1 Hw WK1.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.stepWKA _ _ 0 (0 + 0) d0 d1 _ _ WK1 ltac:(lia) (stage_len_JA SC_IO K_RAW) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.KB_stageA SC_IO K_RAW)).
  intros bs d2 [Hbs Hlen] WK2.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.stepWKA _ _ 0 (0 + 0 + 0) d0 d2 _ _ WK2 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA 17) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_choiceA 17)). intros size0 d3 Hsz WK3. cbv beta in Hsz.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.stepWKA _ _ 0 (0 + 0 + 0 + 0) d0 d3 _ _ WK3 ltac:(lia) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.flag_JA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_flagA). intros ov d4 _ WK4.
  cbv zeta.
  destruct w as [[slot e]|]; cbv beta iota; [| apply dT_ret; intros d ->; exact (proj1 (proj1 (proj1 WK4)))].
  destruct (Hw slot e eq_refl) as (HN & _ & HOK).
  destruct (h_p e) as [[bs'|bs'|z ds|z st|g|fd]|] eqn:HP; cbv beta iota;
    try (apply dT_ret; intros d ->; exact (proj1 (proj1 (proj1 WK4)))).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutDinvS.wok_of_ok g (HOK g eq_refl)) as WOK.
  assert (HL : 0 <= Z.of_nat (length bs) <= 32768) by (unfold SC_IO in Hlen; lia).
  assert (HS : (size0 < 17)%N) by (apply Hsz; discriminate).
  assert (LOG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.gzlogDA 8 ZHooksD.G0 (fun hk => GzPut_m.gzfwrite_m hk g sc_io_addr bs
                  (if ov then 4294967297 else Z.of_N size0)
                  (if ov then 4294967296 else if Z.of_N size0 =? 0 then Z.of_nat (length bs) else Z.of_nat (length bs) / Z.of_N size0))).
  { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.gzlogD_of_eventsA 8 ZHooksD.G0 _ (GzStateS.gz_blks g) [] ltac:(lia)). eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZ.gzrunE_of_runS. apply HRUN; [exact WOK| | | |].
    - destruct ov; lia.
    - destruct ov; [lia|]. destruct (Z.eqb_spec (Z.of_N size0) 0) as [S0|S0]; [lia|].
      pose proof (Z.div_pos (Z.of_nat (length bs)) (Z.of_N size0) ltac:(lia) ltac:(lia)).
      pose proof (Z.mul_div_le (Z.of_nat (length bs)) (Z.of_N size0) ltac:(lia)). nia.
    - destruct ov; [right; left; lia|]. destruct (Z.eqb_spec (Z.of_N size0) 0) as [S0|S0]; [left; exact S0|].
      right; right. pose proof (Z.mul_div_le (Z.of_nat (length bs)) (Z.of_N size0) ltac:(lia)). lia.
    - destruct ov; [lia|]. destruct (Z.eqb_spec (Z.of_N size0) 0) as [S0|S0]; [lia|].
      intros _. pose proof (Z.mul_div_le (Z.of_nat (length bs)) (Z.of_N size0) ltac:(lia)).
      split; [unfold GzWrite_m.zlen; lia| exact Hbs]. }
  eapply (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.zliftSWA RESV ) 8 ZHooksD.G0); [exact (proj1 WK4)| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.WK_sysA _ _ _ WK4 SW0)| lia| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia| exact LOG|].
  intros [r g'] d5 W5. cbv beta iota. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.TJ_of_WA in W5.
  change (@GzPutArmsS.gz_hstore OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr slot K_GZ (ZO_gz g') (h_n e)) with (@hstore OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr slot K_GZ (ZO_gz g') (h_n e)).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.hstoreTA; [exact W5| unfold K_GZ; lia| exact HN| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.hbytes_ok; cbn [h_p]; intros bs0 [E0|E0]; discriminate E0|].
  intros d6 T6. cbv beta.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.noteTA; [exact T6| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia|]. intros d7 T7. cbv beta.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepZA.retTA _ _ _ _ T7).
Qed.

End GzPutDinvSA_R.
