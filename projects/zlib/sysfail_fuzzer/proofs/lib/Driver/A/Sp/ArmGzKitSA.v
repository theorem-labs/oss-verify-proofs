(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzFreeRouteKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require DispatchSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.

Section ArmGzKitSA.
  Context {rc : runConstT}.

   
  Lemma implMDA_prefixS : forall {A} RNG (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA A) s
      (Q : A -> PStateA -> footprint -> machine_state -> Prop) ms,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAS RNG (fun ms' => implMDA RNG c s Q ms') ms ->
    implMDA RNG c s Q ms.
  Proof. intros A RNG c s Q ms H. exact (GzFreeRouteKitA.implMDA_prefixA RNG c s Q ms H). Qed.

   
  Lemma implMDA_pure_stepS : forall {A B} RNG (x : A * DS) (k : A -> MD PStateA aptrA zt zobj B) s
      (Q : B * DS -> PStateA -> footprint -> machine_state -> Prop) ms,
    implMDA RNG (k (fst x) (snd x)) s Q ms ->
    implMDA RNG (mbind (mret x) (fun p : A * DS => k (fst p) (snd p))) s Q ms.
  Proof.
    intros A B RNG x k s Q ms H.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_bind RNG _ _ s
              (fun p s' RNG' ms' => p = x /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_ret.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. repeat split; reflexivity.
    - cbv beta. intros p s' RNG' ms' (-> & -> & -> & ->). exact H.
  Qed.

  Lemma implMDA_modify_bindS : forall {B} RNG (f : DS -> DS) (k : unit -> MD PStateA aptrA zt zobj B) (d : DS) s
      (Q : B * DS -> PStateA -> footprint -> machine_state -> Prop) ms,
    implMDA RNG (k tt (f d)) s Q ms -> implMDA RNG (bindD (DslPrimD.modify f) k d) s Q ms.
  Proof. intros B RNG f k d s Q ms H. exact (implMDA_pure_stepS RNG (tt, f d) k s Q ms H). Qed.

  Lemma implMDA_put_bindS : forall {B} RNG (d' d : DS) (k : unit -> MD PStateA aptrA zt zobj B) s
      (Q : B * DS -> PStateA -> footprint -> machine_state -> Prop) ms,
    implMDA RNG (k tt d') s Q ms -> implMDA RNG (bindD (putD d') k d) s Q ms.
  Proof. intros B RNG d' d k s Q ms H. exact (implMDA_pure_stepS RNG (tt, d') k s Q ms H). Qed.

  Lemma implMDA_pure_bindS : forall {A B} RNG (f : DS -> A * DS) (k : A -> MD PStateA aptrA zt zobj B) (d : DS) s
      (Q : B * DS -> PStateA -> footprint -> machine_state -> Prop) ms,
    implMDA RNG (k (fst (f d)) (snd (f d))) s Q ms -> implMDA RNG (bindD (pureD f) k d) s Q ms.
  Proof. intros A B RNG f k d s Q ms H. exact (implMDA_pure_stepS RNG (f d) k s Q ms H). Qed.

  Lemma implMDA_getD_bindS : forall {B} RNG (f : DS -> MD PStateA aptrA zt zobj B) (d : DS) s
      (Q : B * DS -> PStateA -> footprint -> machine_state -> Prop) ms,
    implMDA RNG (f d d) s Q ms -> implMDA RNG (bindD getD f d) s Q ms.
  Proof. intros B RNG f d s Q ms H. exact (implMDA_pure_stepS RNG (d, d) f s Q ms H). Qed.

  

  Lemma exit_kit_keep_armA : forall (librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop)
      (hp : option zobj -> Z -> Prop) (AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface)
      (exit_kitA : mem -> Prop) (F F' : actxA) (W : Z -> Prop) (RNG : footprint) (d : DS) (s : PStateA) (m m' : mem)
      (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.vmc),
    DispatchSA.EXIT_KIT_KEEP_lawA AI exit_kitA ->
    exit_kitA m -> presFA AI F W m m' -> MemInvAc librep hp AI F' RNG d s m' c -> exit_kitA m'.
  Proof.
    intros librep hp AI exit_kitA F F' W RNG d s m m' c LAW EK PR MC.
    destruct MC as (LA & LBL & errv & V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR
                    & SPC & MI & STK & AUX & RTC & SZ0 & SW & SHZV & GLOB & REST).
    exact (LAW F W m m' EK PR GLOB).
  Qed.
End ArmGzKitSA.
