(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio StepB RSim RSimProg PState PTotal.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import EquivD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZLogFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZArmsFactsR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD.   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Definition log_reqsNSW (K : Z) {A} (garb : Z -> Z -> Z) (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS A) : Prop :=
  forall t sc cf sy er a g', SysState.sys_wf sy ->
    m (ZHooksS.hooksS garb) (ZHooksS.mkGS t sc cf sy er []) = Prog.MRet (a, g') ->
    Forall req_okT (ZHooksS.gs_log g') /\ Z.of_nat (nZA (ZHooksS.gs_log g')) <= K.

Lemma log_reqsNSW_of_NS {A} (K : Z) (garb : Z -> Z -> Z) (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS A) :
  ZArmsFactsR.log_reqsNS K garb m -> log_reqsNSW K garb m.
Proof. intros H t sc cf sy er a g' _ E. exact (H t sc cf sy er a g' E). Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunS GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZKillGzFactsQ.

Lemma count_run {A} n j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS A) own R :
  GzRunS.gz_runS n j garb m own R -> log_reqsNSW n garb m.
Proof.
  intros H t sc cf sy er a gh' SW E.
  destruct (H (ZHooksS.mkGS t sc cf sy er []) eq_refl SW)
    as (a0 & gh0 & E0 & _ & _ & _ & _ & Hn & Hq & _).
  rewrite E in E0. injection E0 as <- <-. split; [exact Hq|].
  exact (Z.le_trans _ _ _ (proj1 (Nat2Z.inj_le _ _) (ZKillGzFactsQ.nZA_le_ntick _)) Hn).
Qed.

Lemma count_runL {A} n j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS A) own R :
  GzRunFacts.gz_runL n j garb m own R -> log_reqsNSW n garb m.
Proof. intros H. exact (count_run _ _ _ _ _ _ (GzRunFacts.gz_runS_of_runL _ _ _ _ _ _ H)). Qed.

Section LiftRW.
Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Variables (malloc1 : Z -> Monad.M S1 (option P1)) (malloc2 : Z -> Monad.M S2 (option P2)).
Variables (free1 : P1 -> Monad.M S1 unit) (free2 : P2 -> Monad.M S2 unit).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Hypothesis HXperm : forall X Y s1 mo1 s2 mo2, Permutation X Y -> RX X s1 mo1 s2 mo2 -> RX Y s1 mo1 s2 mo2.
Context {RXcap : list (P1 * P2 * Z) -> Z -> Prop}.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
Context {LROOM : nat -> Z -> Prop}.
Hypothesis HM : forall X n, 0 <= n <= REQMAXD -> RXcap X n -> rsim step1 step2 nexit nexit Phi1 Phi2 (RX X) (malloc1 n) (malloc2 n) (QM RX X n).
Variable CL : CapLaws RXcap CAP LROOM.
Hypothesis HF : forall X p q n, rsim step1 step2 nexit nexit Phi1 Phi2 (RX ((p, q, n) :: X)) (free1 p) (free2 q) (fun _ _ => RX X).
#[local] Abbreviation W := (dstate (P1 * P2) zt zobj).
#[local] Abbreviation RSDat := (RSimD.RSDat (CAP:=CAP) step1 step2 Phi1 Phi2 RX).
Implicit Types (w : W) (E : list (P1 * P2 * Z)).

Theorem zliftS_RbW {A} (K : Z) (garb : Z -> Z -> Z) (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS A) :
  log_reqsNSW K garb m ->
  forall E w c, 0 <= c -> LROOM (length (d_blocks w)) (K + c) -> SysState.sys_wf (zt_sys (d_t w)) ->
  RSDat E w (@ZHooksS.zliftS S1 P1 malloc1 free1 A garb m) (@ZHooksS.zliftS S2 P2 malloc2 free2 A garb m)
        (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) c).
Proof.
  intros Hreq E w c Hc HR0 HSW. unfold ZHooksS.zliftS. apply RSDat_getD_bind. unfold ZHooksS.gs0. autorewrite with rdmap.
  destruct (m (ZHooksS.hooksS garb) (ZHooksS.mkGS (d_alloc_n w) (d_sched32 w) (d_cfg w) (zt_sys (d_t w)) (zt_errno (d_t w)) []))
    as [[a g]| | |] eqn:Hm; try apply RSDat_unr.
  destruct (Hreq _ _ _ _ _ _ _ HSW Hm) as [Hok Hk].
  eapply RSDat_bind.
  { apply (ZArmsFactsR.replayD_Rb step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF
             (rev (ZHooksS.gs_log g)) ltac:(apply Forall_rev; exact Hok) E w c Hc).
    rewrite nZA_rev. eapply CL.(cl_LROOM_mono); [| exact HR0]. lia. }
  intros w' a1 a2 [_ HR1].
  unfold RSimD.RSDat.
  set (f := fun d : W => sd_alloc_n (sd_t d (zt_set_errno (zt_set_sys (d_t d) (ZHooksS.gs_sys g)) (ZHooksS.gs_errno g)))
                                    (ZHooksS.gs_tick g)).
  apply (rsim_extm _ _ _ _ _ _ (mret (a, dmap fst (f w'))) _ (mret (a, dmap snd (f w'))));
    [intros s; reflexivity| intros s; reflexivity|].
  apply rsim_ret. intros s1 mo1 s2 mo2 HR. exists (f w'). cbn [Datatypes.fst Datatypes.snd].
  splits; [reflexivity| exact HR1| reflexivity| reflexivity| exact HR].
Qed.
End LiftRW.
