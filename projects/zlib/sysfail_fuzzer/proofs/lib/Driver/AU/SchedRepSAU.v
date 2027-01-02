(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
Import ListNotations.
Open Scope Z_scope.

Section SchedRep.
Context {T H : Type}.
#[local] Notation mem := (word -> option byte) (only parsing).

Definition sched_repSAU (m : mem) (d : DState.dstate aptr T H) : Prop :=
  VmRepA.aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m d.

Definition sched_fpSAU (a : Z) : Prop :=
  (PAEF_BLOCK <= a < PAEF_BLOCK + 24) \/ (PAEF_EXT <= a < PAEF_EXT + 4096).

Lemma sched_repSAU_magree : forall (P : Z -> Prop) (m m' : mem) (d : DState.dstate aptr T H),
  magree psegsAUS P m m' -> (forall a, sched_fpSAU a -> P a) -> sched_repSAU m d -> sched_repSAU m' d.
Proof.
  intros P m m' d AG HP (C1 & C2 & C3 & (rest & LR & C4)). unfold sched_repSAU, VmRepA.aef_cells.
  split. { eapply rw_cells_magree; [exact AG| exact C1|]. intros a Ha. apply HP. unfold sched_fpSAU. cbn [cells_size csize Nat.add Z.of_nat] in Ha. lia. }
  split. { eapply rw_cells_magree; [exact AG| exact C2|]. intros a Ha. apply HP. unfold sched_fpSAU. cbn [cells_size csize Nat.add] in Ha. lia. }
  split. { eapply rw_cells_magree; [exact AG| exact C3|]. intros a Ha. apply HP. unfold sched_fpSAU. cbn [cells_size csize Nat.add] in Ha. lia. }
  exists rest. split; [exact LR|].
  eapply rw_cells_magree; [exact AG| exact C4|]. intros a Ha. apply HP. unfold sched_fpSAU.
  lazymatch type of Ha with context [Z.of_nat ?k] => let v := eval vm_compute in (Z.of_nat k) in change (Z.of_nat k) with v in Ha end.
  lia.
Qed.

Lemma sched_repSAU_munch : forall (W : list ivl) (m m' : mem) (d : DState.dstate aptr T H),
  munch W m m' -> wmono psegsAUS m m' -> (forall a, sched_fpSAU a -> outside W a) -> sched_repSAU m d -> sched_repSAU m' d.
Proof.
  intros W m m' d MU WM HW H0.
  apply (sched_repSAU_magree (fun a => outside W a) m m' d (magree_of_munch psegsAUS W m m' MU WM)); [exact HW| exact H0].
Qed.

Lemma sched_repSAU_eq : forall (m m' : mem) (d : DState.dstate aptr T H),
  (forall a, sched_fpSAU a -> m' (wa a) = m (wa a)) -> sched_repSAU m d -> sched_repSAU m' d.
Proof.
  intros m m' d E. apply (sched_repSAU_magree sched_fpSAU); [| intros a Ha; exact Ha].
  intros a Ra Ha. specialize (E a Ha). split; [exact E|]. unfold wview. rewrite E. exact (fun X => X).
Qed.

Lemma sched_repSAU_dstate : forall (m : mem) (d d' : DState.dstate aptr T H),
  d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d -> d_cfg d' = d_cfg d -> sched_repSAU m d -> sched_repSAU m d'.
Proof. intros m d d' E1 E2 E3 H0. unfold sched_repSAU, VmRepA.aef_cells in *. rewrite E1, E2, E3. exact H0. Qed.
End SchedRep.
