(* Scratch proof-script support only. Keep arithmetic solvers away from engine states. *)
From Stdlib Require Import ZArith Lia.
Inductive scalar_seen {P : Prop} (h : P) : Prop := scalar_mark : scalar_seen h.
Ltac scalar_type T :=
 lazymatch T with
 | @eq Z _ _ => idtac
 | @eq nat _ _ => idtac
 | Z.le _ _ => idtac
 | Z.lt _ _ => idtac
 | Z.ge _ _ => idtac
 | Z.gt _ _ => idtac
 | le _ _ => idtac
 | lt _ _ => idtac
 | Nat.le _ _ => idtac
 | Nat.lt _ _ => idtac
 | ?A /\ ?B => scalar_type A; scalar_type B
 | ?A \/ ?B => scalar_type A; scalar_type B
 | not ?A => scalar_type A
 | ?A -> ?B => scalar_type A; scalar_type B
 | False => idtac
 end.
Ltac scalar_prepare finish :=
 let Pack := fresh "ScalarFacts" in
 pose proof I as Pack;
 once (repeat multimatch goal with
 | H : ?T |- _ =>
   tryif constr_eq H Pack then fail 0 else idtac;
   scalar_type T;
   tryif (match goal with _ : scalar_seen H |- _ => idtac end) then fail 0 else idtac;
   let Mark := fresh "ScalarSeen" in pose proof (@scalar_mark T H) as Mark;
   let New := fresh "ScalarNext" in pose proof (conj H Pack) as New;
   clear Pack; rename New into Pack
 end);
 clear - Pack;
 repeat lazymatch type of Pack with
 | _ /\ _ => let H := fresh "Scalar" in destruct Pack as [H Pack]
 | _ => idtac
 end;
 finish.
Ltac scalar_lia := scalar_prepare ltac:(lia).
Ltac scalar_nia := scalar_prepare ltac:(nia).
