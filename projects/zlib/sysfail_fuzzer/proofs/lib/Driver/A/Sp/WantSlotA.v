(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr Frame RunConst Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslPrimD KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA SASpFrame StdioFilesA StackA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpPresSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA ArmFrameKitSA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation LR := LibRepFullA.librepFullA.
#[local] Abbreviation HP := LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSA.AI_SA.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require RealOutFrameA RealHandleA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmReadKitSA ShadowKitA.
Section Out.
Context {rc:runConstT}.
Definition address (F:actxA) (out:bool) := if out then ac_s1 F+112 else 0.
Definition frame (F:actxA) FB lo mid sv (out:bool) (n:option Z) m :=
  match out,n with
  | true,Some w => (exists l j,dframeA F FB l j sv m) /\ rw_cells psegsAS m (ac_s1 F+112) [C8 (wz w)]
  | _,_ => dframeA F FB lo mid sv m
  end.
Lemma range F out : actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> zu64 (address F out).
Proof. intros (_ & low & depth & high & ceiling & _) top. pose proof (@ATOP_lo rc).
  unfold address,zu64,ARM_STACK_A,SA_DS_FRAME in *;destruct out;lia. Qed.
Variables (F:actxA) (FB:Z) (R:ExecF.footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc) (lo mid:list BvBase.byte) (sv:list word).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation a := (ac_s1 F+112).
Lemma cell : actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> fpA F R -> MemInvAc LR HP AI G R d s m c -> dframeA F FB lo mid sv m ->
  exists w, a mod 8=0 /\ rw_cells psegsAS m a [C8 w] /\ u8ro psegsAS m (shadow_of a) [Z_to_bv 8 0] /\ ExecF.rng R a 8 /\ ExecF.rng R (shadow_of a) 1.
Proof.
  intros ctx top fp inv df. destruct (RealOutFrameA.open_frame F FB sv m (ex_intro _ lo (ex_intro _ mid df))) as (w & fr).
  destruct (RealHandleA.cell F FB R d s m c sv w ctx top fp inv fr) as (word & align & _ & (last & ok & sh) & r1 & r2).
  exists w. split;[exact align|]. split;[exact word|]. split;[|now split].
  assert (bounds:0<=a).
  { pose proof ctx as (_ & low & depth & high & ceiling & _). unfold ARM_STACK_A,SA_DS_FRAME in *. pose proof (@ATOP_lo rc);lia. }
  assert (one:forall x, x mod 8=0 -> 0<=x -> nshz x 8=1%nat /\ (x+8-1) mod 8=7).
  { clear. intros x align ge. split.
    - apply Nat2Z.inj. rewrite ShzArithA.nshz_val by lia. replace (x+8-1) with (x+7) by lia. change ((x+7)/8-x/8+1=1). Z.div_mod_to_equations;lia.
    - replace (x+8-1) with (x+7) by lia. rewrite Z.add_mod by lia. rewrite align. reflexivity. }
  destruct (one _ align bounds) as (nn & edge). unfold shz_last_ok in ok. assert (last=0) by (destruct ok as [ok|[lr er]];[exact ok|rewrite edge in er;lia]).
  subst last. unfold shz_bytes in sh;rewrite nn in sh;exact sh.
Qed.
Lemma write n m' : actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat -> fpA F R ->
  MemInvAc LR HP AI G R d s m c -> dframeA F FB lo mid sv m -> dfkA FB m ->
  munch [(a,a+8)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rw_cells psegsAS m' a [C8 (wz n)] ->
  MemInvAc LR HP AI G R d s m' c /\ frame F FB lo mid sv true (Some n) m' /\ dfkA FB m' /\ presFA AI G (winArmSA F FB) m m'.
Proof.
  intros ctx top fake len fp inv df fk mu mono mi cell'.
  destruct (RealOutFrameA.open_frame F FB sv m (ex_intro _ lo (ex_intro _ mid df))) as (w & fr).
  replace (a+8) with (ac_s1 F+120) in mu by lia.
  destruct (ArmReadKitSA.KEEPO50 LR HP AI ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame)
    ltac:(operation_frame) ltac:(operation_frame) F FB R d s m m' c ctx fake fp inv fk mu mono mi top) as (closed & fk' & pres).
  assert (fr':RealOutFrameA.frame F FB sv m' (wz n)).
  { eapply RealOutFrameA.update;[exact len|exact fr|exact mu|exact mono| | |exact cell'];cbn [disjoint_from];lia. }
  split;[exact closed|]. split;[exact (conj (RealOutFrameA.pack _ _ _ _ _ fr') cell')|now split].
Qed.
End Out.
