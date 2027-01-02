(*                     gp / tp (x3 / x4) across an ASan composition. lz_contract6aF's register frame leaves them out
   of LZ_CLOB, so a whole-function proof must show them unchanged; every leaf run and callee contract gives it through
   its clobber list (forall r, reg_in r L = false -> getr R r = getr Rp r, with 3 and 4 not in L), and a composite
   piece states K34A regs R. U's K34 (D6U/DeflStoredCall6u), image-free. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac.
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

(* K34A r0 R by walking back through the clobber facts and the composites' K34A facts to r0 *)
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
