(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d           , M0 inflate / route (A) phase (b): inflate_fast of the two models commutes with the translation,
   walked in lockstep (no zeta): the entry lets, the fast loop (tr_iterZ over s_fast_trip, its exit message through
   msgmap), the exit's lets. *)

From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr Core.M0J.TrAM Core.M0J.TrLoop
  Core.M0J.TrFastA Core.M0J.TrFastD.
Open Scope Z_scope.

Ltac tr_of e ::=
  let T := type of e in
  lazymatch T with
  | Z => constr:(fun z : Z => z)
  | bool => constr:(fun z : bool => z)
  | ubsan_halts.Z.InflateFast.ffs => constr:(trF)
  | ubsan_halts.Z.InflateFast.fromptr => constr:(trFP)
  | ubsan_halts.Z.InflateFast.ffx => constr:(trFX)
  | ubsan_halts.Z.InflateState.inflate_state => constr:(trIS)
  | ubsan_halts.Z.InflateState.icall => constr:(trIC)
  | ubsan_halts.Z.InflateState.iregs => constr:(trIR)
  end.

Lemma tr_mkW : forall s c r, trW (ubsan_halts.Z.InflateState.mkW s c r) = ubsan_halts.ZlibSpec.zmodel.InflateState.mkW
  (trIS s) (trIC c) (trIR r).
Proof. reflexivity. Qed.
Lemma s_mkFX : forall a b c d e f g h i j k,
  ubsan_halts.ZlibSpec.zmodel.InflateFast.mkFX a b c d e f g h i j k = trFX (ubsan_halts.Z.InflateFast.mkFX a b c d e f
    g h i j k).
Proof. reflexivity. Qed.
Lemma s_mkF : forall a b c d e f g fr ob, ubsan_halts.ZlibSpec.zmodel.InflateFast.mkF a b c d e f g (trFP fr) ob = trF
  (ubsan_halts.Z.InflateFast.mkF a b c d e f g fr ob).
Proof. reflexivity. Qed.
#[global] Hint Rewrite tr_mkW : tr.
#[global] Hint Rewrite s_mkFX s_mkF : trfast.

Definition trPM (p : ubsan_halts.Z.InflateFast.ffs * option (Z * option Z)) :
  ubsan_halts.ZlibSpec.zmodel.InflateFast.ffs * option (Z * option Z) :=
  (trF (fst p), option_map (fun mm => (fst mm, option_map msgmap (snd mm))) (snd p)).

Ltac fast_loop :=
  lazymatch goal with |- context [ubsan_halts.Z.ZIface.iterZ ?n ?st ?d ?a] => lazymatch goal with |- context
    [ubsan_halts.ZlibSpec.zmodel.ZIface.iterZ ?n' ?st' ?d' ?a'] =>
    let E := fresh "E" in
    assert (E : ubsan_halts.ZlibSpec.zmodel.ZIface.iterZ n' st' d' a' = trPM (ubsan_halts.Z.ZIface.iterZ n st d a))
      by (symmetry; apply (tr_iterZ trF trPM);
          [ let g := fresh "g" in intros g; cbv beta;
            lazymatch goal with |- context [ubsan_halts.Z.InflateFast.fast_trip ?X0 ?S0 g] =>
              lazymatch goal with |- context [ubsan_halts.ZlibSpec.zmodel.InflateFast.fast_trip ?X1 ?S1 (trF g)] =>
                replace X1 with (trFX X0) by reflexivity; replace S1 with (trIS S0) by reflexivity end end;
            rewrite s_fast_trip;
            destruct (ubsan_halts.Z.InflateFast.fast_trip _ _ g) as [g'|g' mode msg]; cbn [trFS trSum trPM fst snd
              option_map];
            [ autorewrite with trfast trh; destruct (_ && _); reflexivity | reflexivity ]
          | let g := fresh "g" in intros g; reflexivity ]);
    rewrite E; clear E;
    let g := fresh "g" in let mm := fresh "mm" in
    destruct (ubsan_halts.Z.ZIface.iterZ n st d a) as [g mm]; cbn [trPM fst snd];
    destruct mm as [[? [?|]]|]; cbn [option_map fst snd]
  end end.

Lemma s_inflate_fast : forall w, ubsan_halts.ZlibSpec.zmodel.InflateFast.inflate_fast (trW w) = trW
  (ubsan_halts.Z.InflateFast.inflate_fast w).
Proof.
  intros [s c r]. cbv beta delta [ubsan_halts.ZlibSpec.zmodel.InflateFast.inflate_fast
    ubsan_halts.Z.InflateFast.inflate_fast].
  fls ltac:(first [ fast_loop; fls ltac:(first [ reflexivity | autorewrite with tr; reflexivity ])
                  | reflexivity ]).
Qed.
