(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzRunS GzRunFacts SysState ZHooksS StrError
     GzErrorS GzReadM GzReadFuel GzGetsM GzqS GzRdSFuel.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzGetsArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation fuelS := GzReadM.GZ_RD_FUEL.



#[local] Abbreviation GGM g len :=
  (fun hk => GzGetsM.gzgets_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
               (@GzReadFuel.rd_decomp strerr fuelS) hk (GzRdSFuel.GZ_RD_SFUEL g) fuelS len g).

 
Definition GZGETS_TICKS_S : Z := 8.



Definition gzgets_run_stmt : Prop :=
  forall (g : GzStateS.gzst) (len : Z), GzCloseRunS.gzclose_ok g ->
    (GzStateS.gz_mode g = GzStateS.GZ_READ -> OIdef.WQ g) ->
    (GzStateS.gz_mode g = GzStateS.GZ_READ -> OIdef.GzUI g) ->
    (GzStateS.gz_mode g = GzStateS.GZ_READ -> OIdef.GzWB g) -> 0 <= len ->
    exists j, GzRunFacts.gz_runL GZGETS_TICKS_S j ZHooksD.G0 (GGM g len) (GzStateS.gz_blks g) (fun _ _ => True).



Lemma hget_wq_at : forall (d1 : DS), dinv d1 -> OKG d1 -> WQG d1 ->
  dT (fun d => d = d1) (dsl_hget (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz K_GZ)
     (fun w d => (forall slot e, w = Some (slot, e) -> 0 <= h_n e < 2^64 /\
                    (forall o, h_p e = Some o -> Forall (fun b => 0 <= b < 256) (zobj_bytes o)) /\
                    (forall g, h_p e = Some (ZO_gz g) -> GzCloseRunS.gzclose_ok g /\
                                (GzStateS.gz_mode g = GzStateS.GZ_READ -> OIdef.WQ g)))
                 /\ MJ 0 d1 d).
Proof.
  intros d1 Hd Ho Hw.
  pose proof (hgetok_J K_GZ d1 Hd Ho) as HO.
  assert (HQ : dT (fun d => d = d1) (dsl_hget (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz K_GZ)
                 (fun w d => forall slot e g, w = Some (slot, e) -> h_p e = Some (ZO_gz g) ->
                               GzStateS.gz_mode g = GzStateS.GZ_READ -> OIdef.WQ g)).
  { unfold dsl_hget.
    eapply dT_bind; [exact (JK_of _ _ _ (choice_J _) (KH_choice _) (KB_choice _) d1 Hd Ho)|]. intros start.
    apply dT_pure. intros d2 [[_ _] [Eh _]]. cbv beta.
    destruct (hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 start K_GZ (d_h d2)) as [slot|]; cbn [fst snd].
    - intros slot' e g E Eg Em. inversion E; subst. rewrite Eh in Eg. exact (Hw slot' g Eg Em).
    - intros slot' e g E. discriminate E. }
  eapply dT_conseq; [exact (dT_and _ _ _ _ HO HQ)| intros d E; exact E|].
  intros w d [[V M] Q]. split; [| exact M].
  intros slot e E. destruct (V slot e E) as (A & B & C). split; [exact A|]. split; [exact B|].
  intros g Eg. split; [exact (C g Eg)| exact (Q slot e g E Eg)].
Qed.



Lemma hget_read_at : forall (P : GzStateS.gzst -> Prop) (d1 : DS), dinv d1 -> OKG d1 ->
  (forall i g, h_p (nthN i (d_h d1) h_empty) = Some (ZO_gz g) -> GzStateS.gz_mode g = GzStateS.GZ_READ -> P g) ->
  dT (fun d => d = d1) (dsl_hget (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz K_GZ)
     (fun w d => forall slot e g, w = Some (slot, e) -> h_p e = Some (ZO_gz g) ->
                   GzStateS.gz_mode g = GzStateS.GZ_READ -> P g).
Proof.
  intros P d1 Hd Ho Hu. unfold dsl_hget.
  eapply dT_bind; [exact (JK_of _ _ _ (choice_J _) (KH_choice _) (KB_choice _) d1 Hd Ho)|]. intros start.
  apply dT_pure. intros d2 [[_ _] [Eh _]]. cbv beta.
  destruct (hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 start K_GZ (d_h d2)) as [slot|]; cbn [fst snd].
  - intros slot' e g E Eg Em. inversion E; subst. rewrite Eh in Eg. exact (Hu slot' g Eg Em).
  - intros slot' e g E. discriminate E.
Qed.

 
Lemma hget_rd_at : forall (d1 : DS), dinv d1 -> OKG d1 -> WQG d1 -> UIG d1 -> WBG d1 ->
  dT (fun d => d = d1) (dsl_hget (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz K_GZ)
     (fun w d => (forall slot e, w = Some (slot, e) -> 0 <= h_n e < 2^64 /\
                    (forall o, h_p e = Some o -> Forall (fun b => 0 <= b < 256) (zobj_bytes o)) /\
                    (forall g, h_p e = Some (ZO_gz g) -> GzCloseRunS.gzclose_ok g /\
                                (GzStateS.gz_mode g = GzStateS.GZ_READ -> OIdef.WQ g) /\
                                (GzStateS.gz_mode g = GzStateS.GZ_READ -> OIdef.GzUI g) /\
                                (GzStateS.gz_mode g = GzStateS.GZ_READ -> OIdef.GzWB g)))
                 /\ MJ 0 d1 d).
Proof.
  intros d1 Hd Ho Hw Hu Hb.
  pose proof (dT_and _ _ _ _ (hget_read_at OIdef.GzUI d1 Hd Ho Hu) (hget_read_at OIdef.GzWB d1 Hd Ho Hb)) as HUB.
  eapply dT_conseq; [exact (dT_and _ _ _ _ (hget_wq_at d1 Hd Ho Hw) HUB)| intros d E; exact E|].
  intros w d [[V M] [QU QB]]. split; [| exact M].
  intros slot e E. destruct (V slot e E) as (A & B & C). split; [exact A|]. split; [exact B|].
  intros g Eg. destruct (C g Eg) as [C1 C2]. split; [exact C1|]. split; [exact C2|].
  split; [exact (QU slot e g E Eg)| exact (QB slot e g E Eg)].
Qed.

Section GzGetsDinv43.
  Hypothesis GZGETS_RUN : gzgets_run_stmt.

  Theorem ad_step_43 :
    keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (GzGetsArmS.op_gz_gets raw_malloc raw_free ps_so set_so_ps).
  Proof using GZGETS_RUN.
    change (dT (fun d => dinv d /\ arm_room d /\ DPRE d) (GzGetsArmS.op_gz_gets raw_malloc raw_free ps_so set_so_ps)
              (fun _ d => dinv d)).
    apply dT_at. intros d0 (D & R & Hp).
    pose proof (DPRE_okg d0 Hp) as O. pose proof (DPRE_sys d0 Hp) as SW. pose proof (DPRE_wq d0 Hp) as WQ0.
    pose proof (DPRE_ui d0 Hp) as UI0. pose proof (DPRE_wb d0 Hp) as WB0.
    unfold GzGetsArmS.op_gz_gets.
     
    eapply (stepWK_at _ _ 0 0 d0 d0 _ _ (WK_start d0 D O R) ltac:(lia) (hget_rd_at d0 D O WQ0 UI0 WB0) (KB_hget K_GZ)).
    intros w d2 Vw WK2.
     
    eapply (stepWK _ _ 0 (0 + 0) d0 d2 _ _ WK2 ltac:(lia) (bounded_J SC_IO) (KB_bounded SC_IO)).
    intros b d3 Vb WK3.
    destruct w as [[slot e]|]; [| eapply retW; exact (proj1 WK3)].
    destruct (Vw slot e eq_refl) as (Hn & Hb & Hok).
    destruct (h_p e) as [o|] eqn:Ep; [| eapply retW; exact (proj1 WK3)].
    destruct o as [bs|bs|z ds|z st|g|fd]; try (eapply retW; exact (proj1 WK3)).
    destruct (Hok g eq_refl) as (Hc & Hwq & Hui & Hwb).
     
    destruct (GZGETS_RUN g (Z.of_N b) Hc Hwq Hui Hwb ltac:(lia)) as [j RUN].
    eapply (zliftSW GZGETS_TICKS_S ZHooksD.G0 (GGM g (Z.of_N b)) _ (0 + 0 + 0) d0 d3 _ (proj1 WK3) (WK_sys _ _ _ WK3 SW)
              ltac:(unfold GZGETS_TICKS_S; lia) ltac:(unfold GZGETS_TICKS_S, ARM_TICKS_MAX; lia)
              (gzlogD_of_runL GZGETS_TICKS_S j ZHooksD.G0 _ _ _ ltac:(unfold GZGETS_TICKS_S; lia) RUN)).
    intros [out g'] d4 W4. apply TJ_of_W in W4. cbv beta iota.
     
    eapply (hstoreT slot K_GZ (ZO_gz g') (h_n e) _ _ d0 d4 _ W4);
      [ unfold K_GZ; lia | exact Hn | unfold hbytes_ok; intros bs' [E|E]; discriminate E | ].
    intros d5 T5.
     
    unfold znote. eapply (noteT _ _ _ d0 d5 _ T5); [unfold GZGETS_TICKS_S, ARM_TICKS_MAX; lia|].
    intros d6 T6.
    destruct out as [l|].
    -  
      unfold zreport, DslPrimD.dsl_report. eapply (noteT _ _ _ d0 d6 _ T6); [unfold GZGETS_TICKS_S, ARM_TICKS_MAX; lia|].
      intros d7 T7. eapply retT; exact T7.
    - eapply retT; exact T6.
  Qed.
End GzGetsDinv43.
