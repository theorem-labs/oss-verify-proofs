(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac.
Import ListNotations.
Local Open Scope Z_scope.

Definition K34A (r0 R : bvmap 5 word) : Prop := getr R 3 = getr r0 3 /\ getr R 4 = getr r0 4.

Lemma K34A_via : forall r0 R R' (L : list reg), K34A r0 R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  reg_in 3%bv L = false -> reg_in 4%bv L = false -> K34A r0 R'.
Proof. intros r0 R R' L [A3 A4] Hfr H3 H4. split; [rewrite (Hfr _ H3); exact A3 | rewrite (Hfr _ H4); exact A4]. Qed.

Lemma K34A_refl : forall R, K34A R R.
Proof. intros R. split; reflexivity. Qed.

Lemma K34A_trans : forall r0 R1 R2, K34A r0 R1 -> K34A R1 R2 -> K34A r0 R2.
Proof. intros r0 R1 R2 [A B] [C D]. split; congruence. Qed.

 
Ltac k34A_chain :=
  lazymatch goal with
  | |- K34A ?r0 ?R =>
      first [ exact (K34A_refl R)
            | assumption
            | match goal with
              | Hfr : forall r : reg, reg_in r ?L = false -> getr R r = getr ?Rp r |- _ =>
                  apply (K34A_via r0 Rp R L); [k34A_chain | exact Hfr | reflexivity | reflexivity]
              | HK : K34A ?Rp R |- _ =>
                  apply (K34A_trans r0 Rp R); [k34A_chain | exact HK]
              end ]
  end.
