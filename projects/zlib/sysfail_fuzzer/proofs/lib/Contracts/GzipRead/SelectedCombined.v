(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Leaf Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports Sink Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipRead Require Import Spec Combined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipRead Require Runtime.
Local Open Scope Z_scope.

Section Call.
Context {rc : runConstT} (resv : list (Z * Z)).
Variable runtime : (word -> option byte) -> word -> Prop.
Variable depth : Z.
Variable g : gzst.
Variable n : Z.
#[local] Abbreviation io := AddrAUS.d_sc_io.
#[local] Abbreviation wz := (Z_to_bv 64).

Definition native_at : Prop.
Proof.
  let sig := eval hnf in (native resv depth) in
  lazymatch sig with
  | forall p h a1 a2 b len, @?rest p h a1 a2 b len =>
    Runtime.with_runtime runtime constr:(forall p, rest p g (wz io) (wz n) io n)
  end.
Defined.

Definition selected :=
  Sink.restrict observe (image resv depth) (fun t =>
    stream t = g /\ count t = n /\ destination t = wz io /\
    length_word t = wz n /\ buffer t = io /\ runtime (mem (r t)) (x4 (r t))).

Lemma verify : native_at -> contract selected.
Proof.
  intro Native. apply Ports.lift. intros t [(G & N & Dst & Len & Buf & Pin) Valid].
  change (Hooked.run (abi resv depth) t (model (read (stream t) (count t)))
    (Hooked.returns (abi resv depth) t)).
  hnf in Native. specialize (Native (ptr t)).
  rewrite <- Dst, <- Len, <- Buf, <- G, <- N in Native.
  destruct Valid as (Addr & Size & Width & Fuel & Skip & Valid).
  specialize (Native Addr Size Width (fuel t) (skip t) Fuel Skip).
  hnf in Native. pose proof (conj Pin Valid) as All. apply_premises Native All.
Qed.

Lemma lower : contract selected -> native_at.
Proof.
  intros H p Addr Size Width f sf Fuel Skip L RNG d st LB LBL FK.
  do 34 intro. intros lo B Pin.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Ports.lower _ _ H
        (here L RNG rs st d LB LBL FK p g (wz io) (wz n) io n f sf lo B)
        (conj (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl Pin)))))
          (conj Addr (conj Size (conj Width (conj Fuel (conj Skip facts))))))))).
Qed.
End Call.
