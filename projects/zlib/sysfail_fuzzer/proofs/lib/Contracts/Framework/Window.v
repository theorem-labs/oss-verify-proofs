(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec Mem Arr Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Resource.
Open Scope Z_scope.

Definition lower p := 64 * (p / 64).
Definition upper p := 64 * ((p + 63) / 64).
Definition zone a k i := shadow_of (lower a) <= i < shadow_of (upper (a + k)).

Section Window.
Variable segs : list Segment.

Definition writable m p n :=
  amem_rng p (n + 8) /\ n <= 2^40 /\
  exists l h, l mod 64 = 0 /\ h mod 64 = 0 /\ l <= p /\ p + n <= h /\ shw segs m l (h-l).

Definition valid R a k m :=
  forall p n, a <= p -> p+n <= a+k -> 0 < n ->
    shz segs m p n /\ writable m p n /\ rng R p n /\
    rng R (AsanEmbed.shad (lower p))
      (AsanEmbed.shad (upper (p+n)) - AsanEmbed.shad (lower p)).

Ltac shadow_bounds :=
  unfold zone, lower, upper, nshz, shadow_of in *;
  rewrite ?Z.shiftr_div_pow2 in * by lia;
  Z.div_mod_to_equations; lia.

(* The witness for writable shadow can extend beyond the requested slice.
   Shrink it to the two enclosing 64-byte boundaries before framing. *)
Lemma shrink m p n l h :
  0 < n -> l mod 64 = 0 -> h mod 64 = 0 -> l <= p -> p + n <= h ->
  shw segs m l (h-l) -> shw segs m (lower p) (upper (p+n) - lower p).
Proof.
  intros N L H A B [X [Y W]].
  assert (D : shadow_of l <= shadow_of (lower p)) by shadow_bounds.
  assert (E : shadow_of (lower p) + Z.of_nat (nshz (lower p) (upper (p+n) - lower p))
               <= shadow_of l + Z.of_nat (nshz l (h-l))) by shadow_bounds.
  split; [lia|]. split; [lia|].
  intros i I. replace (shadow_of (lower p) + i)
    with (shadow_of l + (shadow_of (lower p) + i - shadow_of l)) by lia. apply W. lia.
Qed.

Lemma transport a k (m m' : heap) p n :
  agrees (fun x => zone a k (bv_unsigned x)) m m' ->
  a <= p -> p+n <= a+k -> 0 < n ->
  shz segs m p n /\ writable m p n -> shz segs m' p n /\ writable m' p n.
Proof.
  intros E A B N [[r [Last Read]] [Range [Bound [l [h [L [H [X [Y Write]]]]]]]]].
  assert (G : DrvAgree.magree segs (zone a k) m m').
  { intros i I S. assert (Eq : m' (wa i) = m (wa i)) by (apply E; rewrite wa_unsigned by lia; exact S).
    split; [exact Eq|]. unfold wview. rewrite Eq. auto. }
  split.
  - exists r. split; [exact Last|]. eapply DrvAgree.bytes_at_magree; [exact G|exact Read|].
    unfold shz_bytes. rewrite length_app, repeat_length. cbn [length]. intros i I. shadow_bounds.
  - split; [exact Range|]. split; [exact Bound|].
    exists (lower p), (upper (p+n)).
    do 4 (split; [shadow_bounds|]).
    eapply DrvAgree.wr_at_magree; [exact G|exact (shrink m p n l h N L H X Y Write)|].
    intros i I. shadow_bounds.
Qed.

Definition grant (R : footprint) (a k : Z) : assertion.
Proof.
  refine {| support := fun x => zone a k (bv_unsigned x); holds := valid R a k |}.
  intros m m' E V p n A B N.
  destruct (V p n A B N) as (Read & Write & Rest).
  destruct (transport a k m m' p n E A B N (conj Read Write)) as [X Y].
  exact (conj X (conj Y Rest)).
Defined.

(* The gzip ABI checks one extent. A zero-length call does not inspect shadow.
   Negative extents have no locality guarantee and are excluded by the ABI. *)
Definition single (R : footprint) (p n : Z) : assertion.
Proof.
  refine {| support := fun x => n < 0 \/ (0 < n /\ zone p n (bv_unsigned x));
            holds := fun m => n = 0 \/
              (shz segs m p n /\ writable m p n /\
               rng R (AsanEmbed.shad (lower p))
                 (AsanEmbed.shad (upper (p+n)) - AsanEmbed.shad (lower p)) /\
               rng R p n) |}.
  intros m m' E [Z0|[Read [Write Rest]]]; [left; exact Z0|].
  destruct (Z.lt_trichotomy n 0) as [N|[Z0|N]].
  - right. assert (G : DrvAgree.magree segs (fun _ => True) m m').
    { intros i I _. assert (Eq : m' (wa i) = m (wa i)) by (apply E; left; exact N).
      split; [exact Eq|]. unfold wview. rewrite Eq. auto. }
    split.
    + destruct Read as [r [Last Read]]. exists r. split; [exact Last|].
      eapply DrvAgree.bytes_at_magree; [exact G|exact Read|intros; exact I].
    + split; [|exact Rest]. destruct Write as [X [Y [l [h [A [B [C [D W]]]]]]]].
      split; [exact X|]. split; [exact Y|]. exists l,h. do 4 (split; [assumption|]).
      eapply DrvAgree.wr_at_magree; [exact G|exact W|intros; exact I].
  - left. exact Z0.
  - right. destruct (transport p n m m' p n (fun x H => E x (or_intror (conj N H)))
                       (Z.le_refl _) (Z.le_refl _) N (conj Read Write)) as [X Y].
    exact (conj X (conj Y Rest)).
Defined.

Definition interpret R (base size : Z -> Z -> Z) :=
  Resource.Build_interpretation (seg_rom segs)
    (fun p bs => let n := Z.of_nat (length bs) in grant R (base p n) (size p n)).
End Window.
