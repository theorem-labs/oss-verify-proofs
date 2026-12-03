(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzRunS GzRunFacts SysState ZHooksS StrError
     GzErrorS GzReadM GzReadFuel GzRdOpsM GzRdSFuel.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD ZArmsGen BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepW DinvKeepS DinvKeepZ DinvKeepH.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation fuelS := GzReadM.GZ_RD_FUEL.


#[local] Abbreviation LK := (fun G => @GzReadFuel.rd_look StrError.strerror_m G).
#[local] Abbreviation DC := (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G).

 
Definition GZGETC_RUN_TICKS : Z := 9.
Definition GZFREAD_RUN_TICKS : Z := 9.
Definition GZUNGETC_RUN_TICKS : Z := 12.

 
Definition rd_entry (g : GzStateS.gzst) : Prop :=
  GzCloseRunS.gzclose_ok g
  /\ (GzStateS.gz_mode g = GzStateS.GZ_READ -> OIdef.WQ g /\ OIdef.GzUI g /\ OIdef.GzWB g).

 
Definition gzgetc_run_stmt : Prop :=
  forall g, rd_entry g ->
    exists j, GzRunFacts.gz_runL GZGETC_RUN_TICKS j ZHooksD.G0
      (fun hk => GzRdOpsM.gzgetc_m strerr (@GzErrorS.gz_error_h) LK DC hk fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS g)
      (GzStateS.gz_blks g) (fun _ _ => True).
Definition gzfread_run_stmt : Prop :=
  forall g size nitems, rd_entry g -> 0 <= size -> 0 <= nitems ->
    exists j, GzRunFacts.gz_runL GZFREAD_RUN_TICKS j ZHooksD.G0
      (fun hk => GzRdOpsM.gzfread_m strerr (@GzErrorS.gz_error_h) LK DC hk
                   fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS size nitems g)
      (GzStateS.gz_blks g) (fun _ _ => True).
Definition gzungetc_run_stmt : Prop :=
  forall g c, rd_entry g ->
    exists j, GzRunFacts.gz_runL GZUNGETC_RUN_TICKS j ZHooksD.G0
      (fun hk => GzRdOpsM.gzungetc_m strerr (@GzErrorS.gz_error_h) LK DC hk (GzRdSFuel.GZ_RD_SFUEL g) fuelS c g)
      (GzStateS.gz_blks g) (fun _ _ => True).



Lemma hget_rd_at : forall (d1 : DS), dinv d1 -> OKG d1 -> WQG d1 -> UIG d1 -> WBG d1 ->
  dT (fun d => d = d1) (dsl_hget (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz K_GZ)
     (fun w d => (forall slot e, w = Some (slot, e) -> 0 <= h_n e < 2^64 /\
                    (forall o, h_p e = Some o -> Forall (fun b => 0 <= b < 256) (zobj_bytes o)) /\
                    (forall g, h_p e = Some (ZO_gz g) -> rd_entry g))
                 /\ MJ 0 d1 d).
Proof.
  intros d1 Hd Ho Hw Hu Hb.
  pose proof (hgetok_J K_GZ d1 Hd Ho) as HO.
  assert (HQ : dT (fun d => d = d1) (dsl_hget (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz K_GZ)
                 (fun w d => forall slot e g, w = Some (slot, e) -> h_p e = Some (ZO_gz g) ->
                               GzStateS.gz_mode g = GzStateS.GZ_READ -> OIdef.WQ g /\ OIdef.GzUI g /\ OIdef.GzWB g)).
  { unfold dsl_hget.
    eapply dT_bind; [exact (JK_of _ _ _ (choice_J _) (KH_choice _) (KB_choice _) d1 Hd Ho)|]. intros start.
    apply dT_pure. intros d2 [[_ _] [Eh _]]. cbv beta.
    destruct (hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 start K_GZ (d_h d2)) as [slot|]; cbn [fst snd].
    - intros slot' e g E Eg Em. inversion E; subst. rewrite Eh in Eg.
      exact (conj (Hw slot' g Eg Em) (conj (Hu slot' g Eg Em) (Hb slot' g Eg Em))).
    - intros slot' e g E. discriminate E. }
  eapply dT_conseq; [exact (dT_and _ _ _ _ HO HQ)| intros d E; exact E|].
  intros w d [[V M] Q]. split; [| exact M].
  intros slot e E. destruct (V slot e E) as (A & B & C). split; [exact A|]. split; [exact B|].
  intros g Eg. split; [exact (C g Eg)| exact (Q slot e g E Eg)].
Qed.

Section GzRdDinv.
  Hypothesis GZGETC_RUN : gzgetc_run_stmt.
  Hypothesis GZFREAD_RUN : gzfread_run_stmt.
  Hypothesis GZUNGETC_RUN : gzungetc_run_stmt.

   
  Lemma gzgetc_macro_run : forall g, rd_entry g ->
    exists j, GzRunFacts.gz_runL GZGETC_RUN_TICKS j ZHooksD.G0
      (fun hk => GzRdOpsM.gzgetc_macro_m strerr (@GzErrorS.gz_error_h) LK DC hk
                   fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS g)
      (GzStateS.gz_blks g) (fun _ _ => True).
  Proof using GZGETC_RUN.
    intros g HE. unfold GzRdOpsM.gzgetc_macro_m.
    destruct (GzStateS.gz_have g =? 0); cbn [negb].
    - exact (GZGETC_RUN g HE).
    - exists 0. apply GzRunFacts.gz_runL_ret; [unfold GZGETC_RUN_TICKS; lia| lia| exact I].
  Qed.

   
  Theorem ad_step_40 :
    keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d)
      (@GzRdArmsS.op_gz_fread PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h)
         LK DC).
  Proof using GZFREAD_RUN.
    match goal with |- keeps_dinv ?P ?m => change (dT P m (fun _ d => dinv d)) end.
    apply dT_at. intros d0 (D & R & Hp).
    pose proof (DPRE_okg d0 Hp) as O. pose proof (DPRE_sys d0 Hp) as SW.
    pose proof (DPRE_wq d0 Hp) as WQ0. pose proof (DPRE_ui d0 Hp) as UI0. pose proof (DPRE_wb d0 Hp) as WB0.
    unfold GzRdArmsS.op_gz_fread.
    eapply (stepWK_at _ _ 0 0 d0 d0 _ _ (WK_start d0 D O R) ltac:(lia) (hget_rd_at d0 D O WQ0 UI0 WB0) (KB_hget K_GZ)).
    intros w d2 Vw WK2.
    eapply (stepWK _ _ 0 (0 + 0) d0 d2 _ _ WK2 ltac:(lia) (choice_J 17) (KB_choice 17)).
    intros size0 d3 _ WK3.
    eapply (stepWK _ _ 0 (0 + 0 + 0) d0 d3 _ _ WK3 ltac:(lia) (bounded_J 4096) (KB_bounded 4096)).
    intros nitems0 d4 _ WK4.
    eapply (stepWK _ _ 0 (0 + 0 + 0 + 0) d0 d4 _ _ WK4 ltac:(lia) flag_J KB_flag).
    intros ov d5 _ WK5.
    unfold GzRdArmsS.gz_of.
    destruct w as [[slot e]|]; [| eapply retW; exact (proj1 WK5)].
    destruct (Vw slot e eq_refl) as (Hn & _ & Hok).
    destruct (h_p e) as [o|] eqn:Ep; [| eapply retW; exact (proj1 WK5)].
    destruct o as [bs|bs|z ds|z st|g|fd]; try (eapply retW; exact (proj1 WK5)).
    pose proof (Hok g eq_refl) as HE.
    cbv zeta.
     
    assert (Hs : 0 <= (if ov then 4294967297 else Z.of_N size0)) by (destruct ov; cbv iota; lia).
    match goal with |- context [GzRdOpsM.gzfread_m _ _ _ _ _ _ _ _ _ ?ni _] =>
      assert (Hni : 0 <= ni)
        by (destruct ov; cbv iota; [lia|];
            match goal with |- context [if ?b then _ else _] =>
              destruct b eqn:Ec; cbv iota; [| lia];
              apply andb_true_iff in Ec; destruct Ec as [E1 _]; apply negb_true_iff, Z.eqb_neq in E1;
              apply Z.div_pos; lia
            end);
      destruct (GZFREAD_RUN g _ ni HE Hs Hni) as [j RUN]
    end.
    eapply (zliftSW GZFREAD_RUN_TICKS ZHooksD.G0 _ _ (0 + 0 + 0 + 0 + 0) d0 d5 _ (proj1 WK5) (WK_sys _ _ _ WK5 SW)
              ltac:(unfold GZFREAD_RUN_TICKS; lia) ltac:(unfold GZFREAD_RUN_TICKS, ARM_TICKS_MAX; lia)
              (gzlogD_of_runL GZFREAD_RUN_TICKS j ZHooksD.G0 _ _ _ ltac:(unfold GZFREAD_RUN_TICKS; lia) RUN)).
    intros [[r bytes] g'] d6 W6. apply TJ_of_W in W6. cbv beta iota zeta.
     
    eapply (hstoreT slot K_GZ (ZO_gz g') (h_n e) _ _ d0 d6 _ W6);
      [ unfold K_GZ; lia | exact Hn | unfold hbytes_ok; intros bs' [E|E]; discriminate E | ].
    intros d7 T7.
     
    unfold znote. eapply (noteT _ _ _ d0 d7 _ T7); [unfold GZFREAD_RUN_TICKS, ARM_TICKS_MAX; lia|].
    intros d8 T8.
     
    match goal with |- dT _ (bindD (if ?b then _ else _) _) _ => destruct b end.
    - unfold zreport, DslPrimD.dsl_report. eapply (noteT _ _ _ d0 d8 _ T8); [unfold GZFREAD_RUN_TICKS, ARM_TICKS_MAX; lia|].
      intros d9 T9. eapply retT; exact T9.
    - eapply (dT_bind _ _ _ (fun _ d => d = d8)); [apply dT_ret; intros d E; exact E|].
      intros _. eapply retT; exact T8.
  Qed.

   
  Theorem ad_step_41 :
    keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d)
      (@GzRdArmsS.op_gz_getc PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h)
         LK DC).
  Proof using GZGETC_RUN.
    match goal with |- keeps_dinv ?P ?m => change (dT P m (fun _ d => dinv d)) end.
    apply dT_at. intros d0 (D & R & Hp).
    pose proof (DPRE_okg d0 Hp) as O. pose proof (DPRE_sys d0 Hp) as SW.
    pose proof (DPRE_wq d0 Hp) as WQ0. pose proof (DPRE_ui d0 Hp) as UI0. pose proof (DPRE_wb d0 Hp) as WB0.
    unfold GzRdArmsS.op_gz_getc.
    eapply (stepWK_at _ _ 0 0 d0 d0 _ _ (WK_start d0 D O R) ltac:(lia) (hget_rd_at d0 D O WQ0 UI0 WB0) (KB_hget K_GZ)).
    intros w d2 Vw WK2.
    eapply (stepWK _ _ 0 (0 + 0) d0 d2 _ _ WK2 ltac:(lia) (choice_J 2) (KB_choice 2)).
    intros v d3 _ WK3.
    unfold GzRdArmsS.gz_of.
    destruct w as [[slot e]|]; [| eapply retW; exact (proj1 WK3)].
    destruct (Vw slot e eq_refl) as (Hn & _ & Hok).
    destruct (h_p e) as [o|] eqn:Ep; [| eapply retW; exact (proj1 WK3)].
    destruct o as [bs|bs|z ds|z st|g|fd]; try (eapply retW; exact (proj1 WK3)).
    pose proof (Hok g eq_refl) as HE.
    assert (RUN : exists j, GzRunFacts.gz_runL GZGETC_RUN_TICKS j ZHooksD.G0
                    (fun hk => if (v =? 0)%N
                               then GzRdOpsM.gzgetc_macro_m strerr (@GzErrorS.gz_error_h) LK DC hk
                                      fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS g
                               else GzRdOpsM.gzgetc_m strerr (@GzErrorS.gz_error_h) LK DC hk
                                      fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS g)
                    (GzStateS.gz_blks g) (fun _ _ => True)).
    { destruct (v =? 0)%N; [exact (gzgetc_macro_run g HE)| exact (GZGETC_RUN g HE)]. }
    destruct RUN as [j RUN].
    eapply (zliftSW GZGETC_RUN_TICKS ZHooksD.G0 _ _ (0 + 0 + 0) d0 d3 _ (proj1 WK3) (WK_sys _ _ _ WK3 SW)
              ltac:(unfold GZGETC_RUN_TICKS; lia) ltac:(unfold GZGETC_RUN_TICKS, ARM_TICKS_MAX; lia)
              (gzlogD_of_runL GZGETC_RUN_TICKS j ZHooksD.G0 _ _ _ ltac:(unfold GZGETC_RUN_TICKS; lia) RUN)).
    intros [c g'] d4 W4. apply TJ_of_W in W4. cbv beta iota.
    eapply (hstoreT slot K_GZ (ZO_gz g') (h_n e) _ _ d0 d4 _ W4);
      [ unfold K_GZ; lia | exact Hn | unfold hbytes_ok; intros bs' [E|E]; discriminate E | ].
    intros d5 T5.
    unfold znote. eapply (noteT _ _ _ d0 d5 _ T5); [unfold GZGETC_RUN_TICKS, ARM_TICKS_MAX; lia|].
    intros d6 T6. eapply retT; exact T6.
  Qed.

   
  Theorem ad_step_42 :
    keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d)
      (@GzRdArmsS.op_gz_ungetc PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h)
         LK DC).
  Proof using GZUNGETC_RUN.
    match goal with |- keeps_dinv ?P ?m => change (dT P m (fun _ d => dinv d)) end.
    apply dT_at. intros d0 (D & R & Hp).
    pose proof (DPRE_okg d0 Hp) as O. pose proof (DPRE_sys d0 Hp) as SW.
    pose proof (DPRE_wq d0 Hp) as WQ0. pose proof (DPRE_ui d0 Hp) as UI0. pose proof (DPRE_wb d0 Hp) as WB0.
    unfold GzRdArmsS.op_gz_ungetc.
    eapply (stepWK_at _ _ 0 0 d0 d0 _ _ (WK_start d0 D O R) ltac:(lia) (hget_rd_at d0 D O WQ0 UI0 WB0) (KB_hget K_GZ)).
    intros w d2 Vw WK2.
    eapply (stepWK _ _ 0 (0 + 0) d0 d2 _ _ WK2 ltac:(lia) (bounded_J 257) (KB_bounded 257)).
    intros b d3 _ WK3.
    cbv zeta. unfold GzRdArmsS.gz_of.
    destruct w as [[slot e]|]; [| eapply retW; exact (proj1 WK3)].
    destruct (Vw slot e eq_refl) as (Hn & _ & Hok).
    destruct (h_p e) as [o|] eqn:Ep; [| eapply retW; exact (proj1 WK3)].
    destruct o as [bs|bs|z ds|z st|g|fd]; try (eapply retW; exact (proj1 WK3)).
    pose proof (Hok g eq_refl) as HE.
    destruct (GZUNGETC_RUN g (Z.of_N b - 1) HE) as [j RUN].
    eapply (zliftSW GZUNGETC_RUN_TICKS ZHooksD.G0 _ _ (0 + 0 + 0) d0 d3 _ (proj1 WK3) (WK_sys _ _ _ WK3 SW)
              ltac:(unfold GZUNGETC_RUN_TICKS; lia) ltac:(unfold GZUNGETC_RUN_TICKS, ARM_TICKS_MAX; lia)
              (gzlogD_of_runL GZUNGETC_RUN_TICKS j ZHooksD.G0 _ _ _ ltac:(unfold GZUNGETC_RUN_TICKS; lia) RUN)).
    intros [r g'] d4 W4. apply TJ_of_W in W4. cbv beta iota.
    eapply (hstoreT slot K_GZ (ZO_gz g') (h_n e) _ _ d0 d4 _ W4);
      [ unfold K_GZ; lia | exact Hn | unfold hbytes_ok; intros bs' [E|E]; discriminate E | ].
    intros d5 T5.
    unfold znote. eapply (noteT _ _ _ d0 d5 _ T5); [unfold GZUNGETC_RUN_TICKS, ARM_TICKS_MAX; lia|].
    intros d6 T6. eapply retT; exact T6.
  Qed.
End GzRdDinv.
