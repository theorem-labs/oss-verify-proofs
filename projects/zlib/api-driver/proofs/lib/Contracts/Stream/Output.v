(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Framework Require Permission Protected Resource.
Import ListNotations.
Local Open Scope Z_scope.

Definition formatted (P : Prop) (A : assertion) : assertion.
Proof.
  refine {| support := support A; holds := fun m => P /\ holds A m |}.
  intros m n E [H B]. exact (conj H (local A m n E B)).
Defined.

Definition cells {C : Type} rom segs (wf : list C -> Prop)
    (bytes : list C -> list byte) (size : list C -> nat) p cs :=
  Resource.both (formatted (wf cs) (Protected.contents rom p (bytes cs)))
    (Permission.writable segs p (Z.of_nat (size cs))).

Inductive operation := Encode | Decode.

(* If decoder initialization fails, the old destination length can survive. *)
Definition length_fact op (rc n used : Z) :=
  match op with
  | Encode => n = used
  | Decode => rc = 0 -> n = used
  end.

Definition report op (rc n used cap consumed : Z) :=
  -2^31 <= rc < 2^31 /\
  length_fact op rc n used /\
  match op with
  | Encode => 0 <= consumed < 2^64
  | Decode => 0 <= n <= cap /\ 0 <= consumed < 2^64
  end.

Section Call.
Context {C : Type}.
Variable at_cells : Z -> list C -> assertion.
Variable block : nat -> list byte -> C.
Variable uint : word -> C.
Variables op : operation.
Variables dst cap dl sl : Z.
Variable m : heap.
Variable out : list Z.
Variable tail : list byte.
Variables rc n consumed : Z.
Variable frame : option Prop.

Let used := Z.of_nat (length out).
Definition destination :=
  at_cells dst [block (length out) (map (Z_to_bv 8) out);
                block (Z.to_nat (cap - used)) tail].
Definition count p v := at_cells p [uint (Z_to_bv 64 v)].
Definition result :=
  used <= cap /\ Forall (fun b => 0 <= b < 256) out /\
  holds destination m /\ holds (count dl n) m /\
  (sl <> 0 -> holds (count sl consumed) m) /\
  match frame with
  | None => report op rc n used cap consumed
  | Some P => P /\ report op rc n used cap consumed
  end.

Lemma receive : result ->
  used <= cap /\ Forall (fun b => 0 <= b < 256) out /\
  holds destination m /\ holds (count dl n) m /\
  (sl <> 0 -> holds (count sl consumed) m) /\
  match frame with None => True | Some P => P end /\
  -2^31 <= rc < 2^31 /\ length_fact op rc n used /\
  0 <= n <= cap /\ 0 <= consumed < 2^64.
Proof.
  intros (B & F & D & N & S & R).
  refine (conj B (conj F (conj D (conj N (conj S _))))).
  destruct frame as [P|]; [destruct R as [H R]; split; [exact H|] | split; [exact I|]];
    destruct R as (Irc & L & T); refine (conj Irc (conj L _)); destruct op.
  all: try exact T.
  all: split; [unfold length_fact in L; unfold used in *; lia|exact T].
Qed.
End Call.
