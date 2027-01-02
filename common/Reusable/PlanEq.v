(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* The fast plan checker [checkF] gives the answer of YA0c.v's checker at every argument.

   WHY: a certificate states [check … = COk shape] with YA0c.v's checker, because the soundness
   theorem speaks of that checker.  [checkF_eq] lets the kernel compute the fast one instead.
   No extensionality axiom is used: the two runs agree plan node by plan node. *)
From OSSVerify.Common.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Common.Reusable Require Import YK11 YK0c YK0d YK09 YA01 YA0c.
From OSSVerify.Common.Reusable Require Import EngineG EngineF StepEq NodeEq.
Import ListNotations.
Import AX2. Import AX2B. Import APG.
Open Scope Z_scope.
(* the checker with the fast block run, granted mmap and summary nodes *)
Definition checkF := checkG run_block_gcF node_mmap2gF node_xF node_sys.
Definition check_collF := check_collG run_block_gcF node_mmap2gF node_xF node_sys.
Section S.
Variables (rb rb' : rbtype) (mm mm' : mmtype) (nx nx' : nxtype) (sy : sytype).
Hypothesis Hrb : forall segs IT nx0 K fuel stops cs, rb segs IT nx0 K fuel stops cs = rb' segs IT nx0 K fuel stops cs.
Hypothesis Hmm : forall A nx0 L cs, mm A nx0 L cs = mm' A nx0 L cs.
Hypothesis Hnx : forall segs A nx0 rz x args cs, nx segs A nx0 rz x args cs = nx' segs A nx0 rz x args cs.
Lemma checkG_ext : forall segs IT A nx0 L rz XN XE XB HS hl KC bf fuel lc cs p,
checkG rb mm nx sy segs IT A nx0 L rz XN XE XB HS hl KC bf fuel lc cs p = checkG rb' mm' nx' sy segs IT A nx0 L rz XN XE
XB HS hl KC bf fuel lc cs p.
Proof.
intros segs IT A nx0 L rz XN XE XB HS hl KC bf fuel. unfold checkG.
induction fuel as [|f IH]; intros lc cs p; [reflexivity|].
cbn fix beta iota. cbv zeta.
destruct p; repeat first
[ reflexivity | apply IH
| match goal with |- match ?x with _ => _ end = _ =>
  lazymatch x with
  | rb _ _ _ _ _ _ _ => rewrite Hrb
  | mm _ _ _ _ => rewrite Hmm
  | nx _ _ _ _ _ _ _ => rewrite Hnx
  | _ => lazymatch type of x with cres => rewrite IH | _ => idtac end
  end;
  match goal with |- match ?y with _ => _ end = _ => destruct y end
end ].
Qed.
End S.
Theorem checkF_eq : forall segs IT A nx0 L rz XN XE XB HS hl KC bf fuel lc cs p,
checkF segs IT A nx0 L rz XN XE XB HS hl KC bf fuel lc cs p = check segs IT A nx0 L rz XN XE XB HS hl KC bf fuel lc cs
p.
Proof.
intros. rewrite check_G. unfold checkF. apply checkG_ext; [exact run_block_gcF_eq|exact node_mmap2gF_eq|exact
node_xF_eq].
Qed.
