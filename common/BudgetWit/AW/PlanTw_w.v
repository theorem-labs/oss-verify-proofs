(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* A plan that the fast checker accepts at the lower memory limit is accepted by the checker of
   the libraries at that limit, YA0c_w.v.

   WHY: YA0c_w.v is YA0c.v's checker again, over its own copy of the plan type.  [T] maps one
   plan type to the other; with it one run of [PlanLim.checkL] at the lower limit gives the
   certificates of both libraries, and the second library needs no run of its own. *)
From OSSVerify.Common.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Common.Reusable Require Import YK11 YK0c YK0d YK09 YA01.
From OSSVerify.Common.Reusable Require YA0c.
From OSSVerify.Common.BudgetWit.AW Require YA0c_w.
From OSSVerify.Common.Reusable Require Import EngineG EngineF StepEq NodeEq PlanEq PlanLim.
Import ListNotations.
Import AX2. Import AX2B.
Open Scope Z_scope.
Module B := YA0c.APG.
Module W := YA0c_w.APG.
Definition Ts (y : B.snode) : W.snode := match y with B.YMunmap => W.YMunmap | B.YBrk => W.YBrk | B.YSetTid => W.YSetTid
end.
Definition Tx (x : B.xnode) : W.xnode :=
match x with
| B.XIMemset => W.XIMemset | B.XIMemcpy => W.XIMemcpy | B.XMemset => W.XMemset | B.XMemcpy => W.XMemcpy
| B.XMemIsZero => W.XMemIsZero | B.XEnvScan => W.XEnvScan | B.XPnScan => W.XPnScan | B.XLayout => W.XLayout
| B.XIStrncpy => W.XIStrncpy | B.XPopFree => W.XPopFree | B.XSniff => W.XSniff
end.
Fixpoint T (p : B.plan) : W.plan :=
match p with
| B.PRun stops k => W.PRun stops (T k)
| B.PSplit e mid k1 k2 => W.PSplit e mid (T k1) (T k2)
| B.PCase2 e mid k1 k2 => W.PCase2 e mid (T k1) (T k2)
| B.PCaseDisj b1 b2 k1 k2 => W.PCaseDisj b1 b2 (T k1) (T k2)
| B.PShDisj b1 n1 b2 n2 k => W.PShDisj b1 n1 b2 n2 (T k)
| B.PContra => W.PContra
| B.PFact K k => W.PFact K (T k)
| B.PJoin b off n k => W.PJoin b off n (T k)
| B.PForget ixs k => W.PForget ixs (T k)
| B.PDropRange b n k => W.PDropRange b n (T k)
| B.PGcKeep ws k => W.PGcKeep ws (T k)
| B.PBump m k => W.PBump m (T k)
| B.PHavoc rs k => W.PHavoc rs (T k)
| B.PHavocBig K k => W.PHavocBig K (T k)
| B.PFresh r logc base k => W.PFresh r logc base (T k)
| B.PSys y k => W.PSys (Ts y) (T k)
| B.PMmap a b => W.PMmap (T a) (T b)
| B.PMmapIn a b c => W.PMmapIn (T a) (T b) (T c)
| B.PMprotect a b => W.PMprotect (T a) (T b)
| B.PBrk2 a b => W.PBrk2 (T a) (T b)
| B.PX x args k => W.PX (Tx x) args (T k)
| B.PExt id args k => W.PExt id args (T k)
| B.PEmit id args k => W.PEmit id args (T k)
| B.PExt2 id args k1 k2 => W.PExt2 id args (T k1) (T k2)
| B.PLoop J N inv body k => W.PLoop J N inv (T body) (T k)
| B.PNext => W.PNext
| B.PHandoff h => W.PHandoff h
| B.PExit => W.PExit
| B.PSpin => W.PSpin
| B.PFog i sz k => W.PFog i sz (T k)
| B.PFogNew i sz k => W.PFogNew i sz (T k)
| B.PGhost b n k => W.PGhost b n (T k)
| B.PUnvis b n k => W.PUnvis b n (T k)
| B.PHavocBrk l h k => W.PHavocBrk l h (T k)
| B.PIntro l h k => W.PIntro l h (T k)
| B.PDiamond joinpc rs k => W.PDiamond joinpc rs (T k)
| B.PRename m k => W.PRename m (T k)
| B.PCompact k => W.PCompact (T k)
| B.PVia j js lo karms k => W.PVia j js lo (T karms) (T k)
| B.PMerge j => W.PMerge j
| B.PAbstractCell b n k => W.PAbstractCell b n (T k)
| B.PHavocWords bs k => W.PHavocWords bs (T k)
| B.PRespell r e k => W.PRespell r e (T k)
| B.PMmapInH a b c => W.PMmapInH (T a) (T b) (T c)
| B.PMmapIn2 a b => W.PMmapIn2 (T a) (T b)
end.
Lemma Tx_ok : forall segs A nx0 rz x args cs, W.node_x segs A nx0 rz (Tx x) args cs = B.node_x segs A nx0 rz x args cs.
Proof. intros. destruct x; reflexivity. Qed.
Lemma Ts_ok : forall A nx0 L y cs, W.node_sys A nx0 L (Ts y) cs = node_sysL L A nx0 y cs.
Proof. intros. destruct y; reflexivity. Qed.
Theorem check_twin : forall segs IT A nx0 L rz XN XE XB HS hl KC bf fuel lc cs p s,
checkL segs IT A nx0 L rz XN XE XB HS hl KC bf fuel lc cs p = B.COk s ->
W.check segs IT A nx0 L rz XN XE XB HS hl KC bf fuel lc cs (T p) = W.COk s.
Proof.
intros segs IT A nx0 L rz XN XE XB HS hl KC bf fuel lc cs p s H. unfold checkL in H.
rewrite (checkG_ext _ _ _ _ _ _ (node_sysL L) run_block_gcF_eq node_mmap2gF_eq node_xF_eq) in H.
revert lc cs p s H. unfold checkG, W.check. induction fuel as [|f IH]; intros lc cs p s H; [discriminate H|].
cbn fix beta iota in H |- *. cbv zeta in H |- *.
destruct p; cbn [T];
repeat match type of H with
| B.CErr _ _ _ = B.COk _ => discriminate H
| match ?x with _ => _ end = B.COk _ =>
  let T := type of x in
  lazymatch T with
  | B.cres => let E := fresh "E" in destruct x eqn:E; [|discriminate H]; try (apply IH in E; rewrite E)
  | _ =>
    lazymatch x with
    | B.node_x segs A nx0 rz ?x0 ?a cs => rewrite (Tx_ok segs A nx0 rz x0 a cs); destruct x
    | node_sysL L A nx0 ?y cs => rewrite (Ts_ok A nx0 L y cs); destruct x
    | _ => destruct x
    end
  end
end; try (injection H as <-; reflexivity); try (apply IH; exact H).
Qed.
