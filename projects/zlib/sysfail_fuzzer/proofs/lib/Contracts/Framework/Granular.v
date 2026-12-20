(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec Mem Arr Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Resource.
Open Scope Z_scope.

(* A bytewise scan only needs the granules it traverses. Its last shadow
   byte may describe a partially accessible granule. *)
Definition block (segs : list Segment) (member : Prop) (p n : Z) : assertion.
Proof.
  pose (size := Z.of_nat (nshz p n)).
  pose (zone := fun i => shadow_of p <= i < shadow_of p + size).
  refine {| support := fun x => zone (bv_unsigned x);
            holds := fun m =>
              (0 < n -> shz segs m p n /\ member) |}.
  intros m m' E H N.
  destruct (H N) as [[r [Last Read]] Member]. split; [|exact Member].
  exists r. split; [exact Last|].
  eapply (DrvAgree.bytes_at_magree segs zone m m').
  - intros i I S. assert (Eq : m' (wa i) = m (wa i)) by (apply E; rewrite wa_unsigned by lia; exact S).
    split; [exact Eq|]. unfold wview. rewrite Eq. auto.
  - exact Read.
  - unfold shz_bytes, zone, size, nshz. rewrite length_app, repeat_length. cbn [length].
    rewrite !Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. lia.
Defined.

Definition grant (segs : list Segment) (R : footprint) (member : Prop) (p n : Z) : assertion.
Proof.
  pose (size := Z.of_nat (nshz p n)).
  pose (zone := fun i => shadow_of p <= i < shadow_of p + size).
  refine {| support := fun x => zone (bv_unsigned x);
            holds := fun m =>
              (0 < n -> shz segs m p n /\ member) /\
              (0 < n -> rng R p n /\ rng R (shadow_of p) size) |}.
  intros m m' E [H T]. exact (conj (local (block segs member p n) m m' E H) T).
Defined.

Definition interpret segs R (member : Z -> Z -> Prop) :=
  Resource.Build_interpretation (seg_rom segs)
    (fun p xs => let n := Z.of_nat (length xs) in grant segs R (member p n) p n).
