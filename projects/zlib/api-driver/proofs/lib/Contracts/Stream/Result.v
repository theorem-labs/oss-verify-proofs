(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Framework Require Import Spatial.
Import ListNotations.
Local Open Scope Z_scope.

(* The caller supplies the register constructors and the stack resource.
   Keeping the existential binders visible also preserves the normal form
   consumed by the instruction-level proofs. *)
Abbreviation returning make regs pc round F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    value rom post final :=
  (exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (fc' : bv 32) (m' : heap),
     final = make (regs ra sp gp tp t0' t1' t2' s0 s1 value a1 a2 a3 a4 a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                  F (pc ra) fc' None m' rom
     /\ round fc' /\ post m').

Abbreviation framed preserve monotone valid W lo sp m post n :=
  (preserve (W ++ [(lo, bv_unsigned sp)]) m n /\ monotone m n /\ valid n /\ post n).

(* The agreement libraries give different types to streams and their private
   state. The same postcondition serves all of them. *)
Definition update {S M : Type} (step : S * Z)
    (ret : Z -> (heap -> Prop) -> M -> Prop) (rep : heap -> S -> Prop) (final : M) :=
  let '(s, rc) := step in ret rc (fun m => rep m s) final.

Definition stream {S R ZS M : Type} (step : S * R)
    (ret : Z -> (heap -> Prop) -> M -> Prop) (status : R -> Z) (view : R -> ZS)
    (rep : heap -> ZS -> S -> Prop) (final : M) :=
  let '(s, r) := step in ret (status r) (fun m => rep m (view r) s) final.

Definition dictionary {C M : Type} (step : Z * list Z)
    (ret : Z -> (heap -> Prop) -> M -> Prop) (rep : heap -> Prop)
    (cells : heap -> Z -> list C -> Prop) (uint : word -> C) (block : nat -> list byte -> C)
    (size : list Z -> Z) (encode : list Z -> list byte) (word_of : Z -> word)
    (ok dp cap lp : Z) (old : word) (final : M) :=
  let '(rc, d) := step in
  ret rc (fun m => rep m /\
    cells m lp [uint (if rc =? ok then word_of (size d) else old)] /\
    size d <= cap /\ Forall (fun b => 0 <= b < 256) d /\
    exists tail, cells m dp [block (length d) (encode d); block (Z.to_nat (cap - size d)) tail]) final.

Definition prefix {C : Type} (cells : heap -> Z -> list C -> Prop)
    (block : nat -> list byte -> C) (encode : list Z -> list byte)
    (size : list Z -> Z) (m : heap) (out cap : Z) (written : list Z) (tail : list byte) :=
  cells m out [block (length written) (encode written); block (Z.to_nat (cap - size written)) tail].

Definition output {S R ZS M C : Type} (step : S * R)
    (ret : Z -> (heap -> Prop) -> M -> Prop) (status : R -> Z) (view : R -> ZS)
    (produced : R -> list Z) (rep : heap -> ZS -> S -> Prop)
    (cursors : heap -> Z -> Z -> Z -> Z -> Prop)
    (cells : heap -> Z -> list C -> Prop) (block : nat -> list byte -> C)
    (encode : list Z -> list byte) (size : list Z -> Z) (out cap : Z)
    (input : option (Z * Z * (R -> Z))) (post : heap -> S -> Prop) (final : M) :=
  let '(s, r) := step in
  let written := produced r in
  let count := size written in
  ret (status r) (fun m =>
    rep m (view r) s /\
    (match input with
     | None => cursors m 0 0
     | Some (p, len, used) => cursors m (p + used r) (len - used r)
     end) (out + count) (cap - count) /\
    (exists tail, prefix cells block encode size m out cap written tail) /\
    let rest := count <= cap /\ Forall (fun b => 0 <= b < 256) written /\ post m s in
    match input with
    | None => rest
    | Some (_, len, used) => 0 <= used r <= len /\ rest
    end) final.

Definition pending {C M : Type} (step : Z * Z * Z)
    (ret : Z -> (heap -> Prop) -> M -> Prop) (rep : heap -> Prop)
    (cells : heap -> Z -> list C -> Prop) (uint : word -> C)
    (error pendc bitsc : Z) (old_pending old_bits : word) (final : M) :=
  let '(rc, p, b) := step in
  ret rc (fun m => rep m /\ 0 <= p < 2^32 /\ -2^31 <= b < 2^31 /\
    cells m pendc [uint (if rc =? error then old_pending else Z_to_bv 64 p)] /\
    cells m bitsc [uint (if rc =? error then old_bits else Z_to_bv 64 b)]) final.
