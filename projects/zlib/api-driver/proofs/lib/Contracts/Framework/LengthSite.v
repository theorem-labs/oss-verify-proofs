(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Framework Require Length.
Local Open Scope Z_scope.

(* API continuations permit only a1 through a3 to be clobbered alongside
   the result. Keep the other registers, including the stack, in the site. *)
Record site := load {
  make : heap -> word -> word -> word -> word -> word -> machine_state;
  execute : machine_state -> Prop;
  pc : word; ret : word; a1 : word; a2 : word; a3 : word
}.

Definition run I m n r :=
  (forall u v w, execute I (make I m (ret I) (Z_to_bv 64 r) u v w)) ->
  execute I (make I m (pc I) (Z_to_bv 64 n) (a1 I) (a2 I) (a3 I)).

Definition contract I := Length.contract (fun m => m) Length.short (fun _ => True) (run I).

Theorem link I : (forall m n, Length.short n -> run I m n (Length.size n)) -> contract I.
Proof. intro H. apply Length.link. intros m n V _. exact (H m n V). Qed.

Theorem resume I m n : Length.short n -> contract I ->
  run I m n (Length.wrap (Length.size n)).
Proof.
  intros V H. rewrite (Length.wrapped n (Length.extend n V)).
  exact (proj1 (Length.call (fun h => h) Length.short (fun _ => True)
    (run I) _ H m n emp V Logic.I Logic.I)).
Qed.

Ltac prove first_steps last_step :=
  intros until x31;
  let NR := fresh "NR" in intro NR;
  lazymatch goal with
  | |- _ -> ?ev (?ms (?regs ?x1 ?x2 ?x3 ?x4 ?x5 ?x6 ?x7 ?x8 ?x9 _
                         ?u ?v ?w ?x14 ?x15 ?x16 ?x17 ?x18 ?x19 ?x20 ?x21
                         ?x22 ?x23 ?x24 ?x25 ?x26 ?x27 ?x28 ?x29 ?x30 ?x31)
                        ?f ?entry ?fc None ?mem ?rom) =>
    lazymatch goal with
    | |- (forall _ _ _, ?ev (?ms _ ?f ?retpc ?fc None ?mem ?rom)) -> _ =>
      let I := constr:(load
        (fun m pc r a b c => ms (regs x1 x2 x3 x4 x5 x6 x7 x8 x9 r a b c
          x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
          x28 x29 x30 x31) f pc fc None m rom)
        ev entry retpc u v w) in
      let n := match type of NR with 0 <= ?n < _ => n end in
      refine (resume I mem n NR _);
      apply link;
      let h := fresh "h" in let l := fresh "len" in
      let V := fresh "V" in let K := fresh "K" in
      intros h l V; unfold run; cbn [execute make pc ret a1 a2 a3]; intro K;
      unfold Length.short in V; first_steps;
      let E := fresh "E" in pose proof (Length.encoded l (Length.extend l V)) as E;
      unfold Length.sum in E; cbv zeta in E;
      try (change 18446744073709551615 with (Z.ones 64); rewrite !Z.land_ones by lia);
      lazymatch goal with
      | |- context [Z.lor ?x ?y] =>
        replace (Z.lor x y) with (Length.size l) by (symmetry; exact E)
      end;
      last_step tt; apply K
    end
  end.
