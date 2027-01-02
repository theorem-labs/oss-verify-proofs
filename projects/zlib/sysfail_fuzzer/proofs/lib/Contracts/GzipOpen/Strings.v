(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step PropExec Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Resource Factor Conditional Granular.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipOpen Require Import Spec.
Import ListNotations.
Local Open Scope Z_scope.

Definition text segs m p s :=
  bytes_at segs m p (map (Z_to_bv 8) (s ++ [0])) /\ Forall (fun b => 0 < b < 256) s.

Lemma read_string segs m p s :
  text segs m p s <->
  holds (Resource.payload (string_at (Resource.direct (seg_rom segs)) p s)) m.
Proof.
  split.
  - intros [Bytes Chars]. split; [split; [exact Bytes|]|exact Chars].
    change (Forall (fun b => 0 <= b < 256) (s ++ [0])).
    apply Forall_app. split.
    + eapply Forall_impl; [|exact Chars]. intros x H. cbn in *. lia.
    + constructor; [lia|constructor].
  - intros [[Bytes _] Chars]. exact (conj Bytes Chars).
Qed.

Definition read_name segs m p src :=
  match src with
  | Descriptor _ => True
  | Path s => text segs m p s
  end.

Lemma read_both segs m p bits src mode access :
  (read_name segs m p src /\ text segs m bits mode /\ holds (access bits (mode ++ [0])) m)
  <-> holds (Resource.footprint
         (strings (Resource.Build_interpretation (seg_rom segs) access) p bits (src,mode))) m.
Proof.
  destruct src; cbn [read_name]; rewrite !read_string.
  - split.
    + intros [N [M Watch]]. exact (conj (conj N M) Watch).
    + intros [[N M] Watch]. exact (conj N (conj M Watch)).
  - split; [exact (@proj2 True _)|exact (conj I)].
Qed.

Definition monitored segs R m p s :=
  let n := Z.of_nat (length (s ++ [0])) in
  shz segs m p n /\ amem_rng p n /\ rng R p n /\ rng R (shadow_of p) (Z.of_nat (nshz p n)).

Lemma watch segs R m p s :
  monitored segs R m p s <->
    holds (Resource.access (Granular.interpret segs R amem_rng) p (s ++ [0])) m.
Proof.
  assert (N : 0 < Z.of_nat (length (s ++ [0]))) by (rewrite length_app; cbn; lia).
  split.
  - intros [H [A B]]. exact (conj (fun _ => conj H A) (fun _ => B)).
  - intros [H B]. exact (conj (proj1 (H N)) (conj (proj2 (H N)) (B N))).
Qed.

Lemma appended segs m p s :
  (bytes_at segs m p (map (Z_to_bv 8) s ++ [Z_to_bv 8 0]) /\
   Forall (fun b => 0 < b < 256) s) <-> text segs m p s.
Proof. unfold text. rewrite map_app. reflexivity. Qed.

Ltac separate tac :=
  lazymatch goal with
  | |- Factor.factor ?P (?X /\ _) =>
    let f := constr:(ltac:(tac) : Factor.factor P X) in
    refine (Factor.pair f _);
    cbn [Factor.rest Factor.earlier Factor.later Factor.here Factor.pair
         Factor.empty Conditional.iff_resource]
  end.

Ltac inputs k t valid segs mem reg1 reg2 handle path bits interpret :=
  let a := constr:(Resource.access interpret) in
  lazymatch goal with
  | |- Factor.factor _ ?Y => change (Factor.factor (valid k t) Y)
  end;
  destruct k; cbv beta iota zeta delta [valid];
  [refine (Conditional.iff_resource (read_both segs mem reg1 reg2 (Descriptor handle) bits a) _)
  |refine (Conditional.iff_resource (read_both segs mem reg1 reg2 (Path path) bits a) _)].

Ltac shadow :=
  cbn [read_name];
  separate ltac:(first [exact (Factor.empty _)
                       |refine (Conditional.iff_resource (appended _ _ _ _) _); Factor.gather]);
  separate ltac:(unfold text; Factor.gather);
  refine (Conditional.iff_resource (watch _ _ _ _ _) _); Factor.select_fact.
