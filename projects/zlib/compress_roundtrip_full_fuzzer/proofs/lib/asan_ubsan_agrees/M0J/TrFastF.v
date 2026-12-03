(* unit-d           , M0 inflate / route (A) phase (b): inflate_fast of the two models commutes with the translation,
   walked in lockstep (no zeta): the entry lets, the fast loop (tr_iterZ over s_fast_trip, its exit message through
   msgmap), the exit's lets. *)

From Stdlib Require Import ZArith List Bool.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.Tr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrAM
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrLoop OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrFastA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrFastD.
Open Scope Z_scope.

Ltac tr_of e ::=
  let T := type of e in
  lazymatch T with
  | Z => constr:(fun z : Z => z)
  | bool => constr:(fun z : bool => z)
  | ZF.ffs => constr:(trF)
  | ZF.fromptr => constr:(trFP)
  | ZF.ffx => constr:(trFX)
  | ZS.inflate_state => constr:(trIS)
  | ZS.icall => constr:(trIC)
  | ZS.iregs => constr:(trIR)
  end.

Lemma tr_mkW : forall s c r, trW (ZS.mkW s c r) = SS.mkW (trIS s) (trIC c) (trIR r).
Proof. reflexivity. Qed.
Lemma s_mkFX : forall a b c d e f g h i j k,
  SF.mkFX a b c d e f g h i j k = trFX (ZF.mkFX a b c d e f g h i j k).
Proof. reflexivity. Qed.
Lemma s_mkF : forall a b c d e f g fr ob, SF.mkF a b c d e f g (trFP fr) ob = trF (ZF.mkF a b c d e f g fr ob).
Proof. reflexivity. Qed.
#[global] Hint Rewrite tr_mkW : tr.
#[global] Hint Rewrite s_mkFX s_mkF : trfast.

Definition trPM (p : ZF.ffs * option (Z * option Z)) : SF.ffs * option (Z * option Z) :=
  (trF (fst p), option_map (fun mm => (fst mm, option_map msgmap (snd mm))) (snd p)).

Ltac fast_loop :=
  lazymatch goal with |- context [ZI.iterZ ?n ?st ?d ?a] => lazymatch goal with |- context [SI.iterZ ?n' ?st' ?d' ?a'] =>
    let E := fresh "E" in
    assert (E : SI.iterZ n' st' d' a' = trPM (ZI.iterZ n st d a))
      by (symmetry; apply (tr_iterZ trF trPM);
          [ let g := fresh "g" in intros g; cbv beta;
            lazymatch goal with |- context [ZF.fast_trip ?X0 ?S0 g] =>
              lazymatch goal with |- context [SF.fast_trip ?X1 ?S1 (trF g)] =>
                replace X1 with (trFX X0) by reflexivity; replace S1 with (trIS S0) by reflexivity end end;
            rewrite s_fast_trip;
            destruct (ZF.fast_trip _ _ g) as [g'|g' mode msg]; cbn [trFS trSum trPM fst snd option_map];
            [ autorewrite with trfast trh; destruct (_ && _); reflexivity | reflexivity ]
          | let g := fresh "g" in intros g; reflexivity ]);
    rewrite E; clear E;
    let g := fresh "g" in let mm := fresh "mm" in
    destruct (ZI.iterZ n st d a) as [g mm]; cbn [trPM fst snd];
    destruct mm as [[? [?|]]|]; cbn [option_map fst snd]
  end end.

Lemma s_inflate_fast : forall w, SF.inflate_fast (trW w) = trW (ZF.inflate_fast w).
Proof.
  intros [s c r]. cbv beta delta [SF.inflate_fast ZF.inflate_fast].
  fls ltac:(first [ fast_loop; fls ltac:(first [ reflexivity | autorewrite with tr; reflexivity ])
                  | reflexivity ]).
Qed.
