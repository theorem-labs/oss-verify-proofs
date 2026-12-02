(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 H_u16 H_hget.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LawsGlueA ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A39_model SA_A39_pre.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.

 
Lemma nthN_In39 : forall {A : Type} (l : list A) (n : N) (d : A), (N.to_nat n < length l)%nat -> In (nthN n l d) l.
Proof.
  intros A l. induction l as [|x t IH]; intros n d H; cbn [length] in H; [lia|].
  cbn [nthN]. destruct (N.eqb_spec n 0) as [E|NE]; [left; reflexivity|].
  right. apply IH. lia.
Qed.

Section Found39.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Hypothesis LR_KINDS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LawsGlueA.LR_KINDS_lawA librep hp.

  Lemma sa39_found_gz : forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc),
    MemInvAc librep hp AI F RNG d s m c ->
    hget_p (hget_res c (to_bytes (d_prog d)) 5) <> 0 ->
    exists (slot : N) (e : handle zobj) (g : GzStateS.gzst) (p : Z),
      rd39_w d = Some (slot, e) /\ e = nthN slot (d_h d) h_empty /\ (slot < 16)%N
      /\ h_p e = Some (ZO_gz g)
      /\ hget_p (hget_res c (to_bytes (d_prog d)) 5) = p /\ hp (Some (ZO_gz g)) p /\ 0 < p < 2^64
      /\ p = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.pword slot (mv_h c).
  Proof using LR_KINDS.
    intros F RNG d s m c MC HNZ.
    apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & _).
    destruct (rd39_sim hp _ _ d c REL WF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HG).
    assert (EK : K_GZ = 5) by reflexivity. rewrite EK in HG.
    destruct (rd39_w d) as [[slot e]|].
    2: { exfalso. apply HNZ. rewrite HG. first [ reflexivity | dbg39 "FGZ_NONE" ]. }
    destruct HG as (EE & SL & HK & p & HR & HPp & PR & PW).
    assert (EIN : In e (d_h d)).
    { rewrite EE.
      pose proof (vw_h_len _ WF) as HL.
      first [ (apply nthN_In39; lia) | dbg39 "FGZ_IN" ]. }
    destruct (LR_KINDS m d _ LA LBL e LR EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
    rewrite <- EK in HK.
    destruct (proj1 KGZ HK) as (g & HPG).
    assert (EP : hget_p (hget_res c (to_bytes (d_prog d)) 5) = p)
      by (rewrite HR; first [ reflexivity | dbg39 "FGZ_P" ]).
    exists slot, e, g, p. rewrite HPG in HPp.
    split; [reflexivity|]. split; [exact EE|]. split; [exact SL|]. split; [exact HPG|].
    split; [exact EP|]. split; [exact HPp|]. split; [lia| exact PW].
  Qed.
End Found39.
