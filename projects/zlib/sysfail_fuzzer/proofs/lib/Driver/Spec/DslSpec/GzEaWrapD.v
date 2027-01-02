(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState SysAbsentOk.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio PState KEv ModelInv
  LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ZArmsGenS ZArmsGenS48 ZArmsModelS ZArmsModelSD DriverDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef LibInvD GzModeTie EaKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import GzEaOpsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation EAG := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.EaKeepD.eag.
#[local] Abbreviation KHT := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzEaOpsD.KH.
#[local] Abbreviation KILLP := (z_killS (zkillD_def (St:=PState) raw_malloc raw_free) (zkillD_inf raw_malloc raw_free)
                                 (zkillD_gz raw_malloc raw_free)).

 
Definition Gea (g : GzStateS.gzst) : Prop :=
  GzStateS.gz_mode g = GzStateS.GZ_READ -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzEA g.

 
Definition PRE_ea (d : DS) : Prop := EAG (d_h d).

 
Lemma forget_first_nth : forall kind same (h : list (handle zobj)) i,
  nthN i (forget_first kind same h) h_empty = nthN i h h_empty \/ nthN i (forget_first kind same h) h_empty = h_empty.
Proof.
  intros kind same h. induction h as [|e r IH]; intros i; cbn [forget_first]; [left; reflexivity|].
  lazymatch goal with |- context [if ?b then _ else _] => destruct b end; cbn [nthN].
  - destruct (i =? 0)%N; [right; reflexivity| left; reflexivity].
  - destruct (i =? 0)%N; [left; reflexivity| apply IH].
Qed.
Lemma eag_forget_fd : forall h fd, EAG h -> EAG (forget_fd fd h).
Proof.
  intros h fd H i g E M. unfold forget_fd in E.
  destruct (forget_first_nth K_FD (same_fd fd) h i) as [R|R]; rewrite R in E; [exact (H i g E M)| discriminate E].
Qed.
Lemma eag_set_nongz : forall h i e, EAG h -> (forall g, h_p e <> Some (ZO_gz g)) -> EAG (set_nthN i h e).
Proof.
  intros h i e H Ne. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.EaKeepD.eag_set; [exact H|].
  intros g E. exfalso. exact (Ne g E).
Qed.

 
Lemma KHT_hclear : forall slot, KHT EAG (dsl_hclear (St:=PState) KILLP slot).
Proof. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.EaKeepD.KEA_hclear raw_malloc raw_free). Qed.
Lemma KHT_hput : forall L kind p n, (forall g, p = Some (ZO_gz g) -> Gea g) -> KHT EAG (dsl_hput (St:=PState) L KILLP kind p n).
Proof. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.EaKeepD.KEA_hput raw_malloc raw_free). Qed.
Lemma KHT_hdrop : forall L kind, KHT EAG (dsl_hdrop (St:=PState) L KILLP kind).
Proof. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.EaKeepD.KEA_hdrop raw_malloc raw_free). Qed.

 
Lemma keeps_ea_of_KHT : forall {A} (m : DslMonad.MD PState bptr zt zobj A), KHT EAG m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.EaKeepD.keeps_ea PRE_ea m.
Proof. intros A m H. exact H. Qed.

Ltac kht_op k :=
  lazymatch k with
  | 0%N => exact (KH_op0 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop)
  | 1%N => exact (KH_op1 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop)
  | 2%N => exact (KH_op2 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop)
  | 3%N => exact (KH_op3 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop)
  | 4%N => exact (KH_op4 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop)
  | 5%N => exact (KH_op5 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop)
  | 6%N => exact (KH_op6 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop)
  | 7%N => exact (KH_op7 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop)
  | 8%N => exact (KH_op8 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop)
  | 9%N => exact (KH_op9 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop)
  | 10%N => exact (KH_op10 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop)
  | 11%N => exact (KH_op11 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop)
  | 12%N => exact (KH_op12 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop)
  | 13%N => exact (KH_op13 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop)
  | 14%N => exact (KH_op14 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop)
  | 15%N => exact (KH_op15 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop)
  | 16%N => exact (KH_op16 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop)
  | 17%N => exact (KH_op17 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop)
  | 18%N => exact (KH_op18 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop)
  | 19%N => exact (KH_op19 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop)
  | 20%N => exact (KH_op20 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop)
  | 21%N => exact (KH_op21 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop)
  | 22%N => exact (KH_op22 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop)
  | 23%N => exact (KH_op23 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop)
  | 24%N => exact (KH_op24 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop)
  | 25%N => exact (KH_op25 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop)
  | 26%N => exact (KH_op26 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop)
  end.

 
Lemma KHT_lo : forall k, (k <= 26)%N -> KHT EAG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_allP k).
Proof.
  intros k Hk.
  assert (Hn : (N.to_nat k <= 26)%nat) by lia.
  rewrite <- (N2Nat.id k). generalize dependent (N.to_nat k). clear k Hk. intros n Hn.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_allP.
  do 27 (destruct n as [|n];
    [ lazymatch goal with |- context [N.of_nat ?c] => let v := eval vm_compute in (N.of_nat c) in change (N.of_nat c) with v end;
      lazymatch goal with |- KHT _ (_ ?k) => kht_op k end
    | ]).
  lia.
Qed.

 
Lemma KHT_sys : forall sc k, (27 <= k <= 34)%N ->
  KHT EAG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc k).
Proof.
  intros sc k Hk.
  assert (E : k = 27%N \/ k = 28%N \/ k = 29%N \/ k = 30%N \/ k = 31%N \/ k = 32%N \/ k = 33%N \/ k = 34%N) by lia.
  destruct E as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]].
  - exact (KH_ret EAG DSL_SKIP).
  - exact (KH_op28 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop).
  - exact (KH_op29 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop).
  - exact (KH_op30 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop).
  - exact (KH_op31 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop).
  - exact (KH_op32 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop).
  - exact (KH_op33 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz KHT_hclear KHT_hput KHT_hdrop).
  - exact (KH_op34 raw_malloc raw_free ps_so set_so_ps EAG Gea eag_set_nongz eag_forget_fd KHT_hclear KHT_hput KHT_hdrop).
Qed.

 
Theorem KEA_lo : forall sc k, (k <= 34)%N ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.EaKeepD.keeps_ea PRE_ea
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc k).
Proof.
  intros sc k Hk. apply keeps_ea_of_KHT.
  destruct (N.le_gt_cases k 26) as [Hl|Hg]; [| apply KHT_sys; lia].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS,
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGenS48.z_stepS_fin.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGenS.z_stepS_allP_lo by exact Hl.
  exact (KHT_lo k Hl).
Qed.

 
Lemma KHT_27 : KHT EAG (@op_mutateS PState bptr raw_malloc ps_so set_so_ps zkillD_defP zkillD_infP zkillD_gzP).
Proof.
  pose proof eag_set_nongz as HS. pose proof KHT_hclear as HC. pose proof KHT_hput as HP. pose proof KHT_hdrop as HD.
  unfold op_mutateS, zkillD_defP, zkillD_infP, zkillD_gzP. kh_tac.
Qed.
Theorem KEA_27 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.EaKeepD.keeps_ea PRE_ea
  (@op_mutateS PState bptr raw_malloc ps_so set_so_ps zkillD_defP zkillD_infP zkillD_gzP).
Proof. apply keeps_ea_of_KHT. exact KHT_27. Qed.
