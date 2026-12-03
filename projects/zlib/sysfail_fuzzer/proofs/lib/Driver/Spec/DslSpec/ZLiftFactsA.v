(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     MI_Inv MI_Cnt LB_Tables LB_Inv LB_Sum LB_StmtA LB_Raw LB_Logic LB_Alloc LB_Hist LB_PTarget.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslLogic VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftFacts.
#[local] Abbreviation DSA := (dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).

Fixpoint rapplyA (l : list zev) (ps : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) (bs : list (N * (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z))) : list (N * (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z)) :=
  match l with
  | [] => bs
  | ZA b req :: l' => match ps with p :: ps' => rapplyA l' ps' ((b, (p, req)) :: bs) | [] => bs end
  | ZD _ :: l' => rapplyA l' ps bs
  | ZF b :: l' => rapplyA l' ps (match blk_lookup b bs with Some _ => blk_remove b bs | None => bs end)
  end.

Definition zapplyA (l : list zev) (ps : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) (tick : Z) (d : DSA) : DSA := sd_alloc_n (sd_blocks d (rapplyA l ps (d_blocks d))) tick.


Definition balancedA (l : list zev) : Prop :=
  forall ps (bs : list (N * (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z))), (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.nZA l <= length ps)%nat -> rapplyA (rev l) ps bs = bs.

Record logTA (n : Z) (g g' : zghost) : Prop := mkLogTA {
  lt_schedA : zg_sched32 g' = zg_sched32 g;  lt_cfgA : zg_cfg g' = zg_cfg g;
  lt_tickA : exists k, zg_tick g' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks k (zg_tick g) /\ Z.of_nat k <= n;
  lt_reqA : Forall OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.req_okT (zg_log g');
  lt_nzaA : Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.nZA (zg_log g')) <= n;
  lt_balA : balancedA (zg_log g') }.

Definition log_lemmaA (n : Z) {A} (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) : Prop :=
  forall g, zg_log g = [] -> exists a g', m (hooksD req garb) g = Prog.MRet (a, g') /\ logTA n g g'.

Definition log_lemmaRA (n : Z) {A} (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) (R : A -> Prop) : Prop :=
  forall g, zg_log g = [] -> exists a g', m (hooksD req garb) g = Prog.MRet (a, g') /\ logTA n g g' /\ R a.

Lemma log_lemmaR_weakA n {A} req garb (m : zhooks zghost -> SM zghost A) R : log_lemmaRA n req garb m R -> log_lemmaA n req garb m.
Proof. intros H g Hg. destruct (H g Hg) as (a & g' & E & LT & _). exists a, g'. auto. Qed.
