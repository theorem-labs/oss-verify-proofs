(* inflate_table, the frame and shadow ranges of the fake-stack and real-stack paths: each write range lies apart
   from the ranges the post keeps; one range fact per sentence, the kept-range fact one write range per sentence. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_23.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

Definition NUMf (usp s1 S al F FL : Z) : Prop :=
  (0x7fff7f800000 <= ATOP <= 0x7FFFFF800000) /\ ATOP + 8624 <= usp /\ usp <= 2 ^ 47 /\ usp mod 16 = 0
  /\ usp - 272 <= s1 <= usp - 256 /\ s1 mod 32 = 0
  /\ 0 < S /\ S mod 16 = 0 /\ S + 7176 <= usp - 4528 /\ AddrAU.img_hi <= S /\ S + 7176 <= ATOP
  /\ AddrAU.img_hi <= al /\ al + 11571200 <= ATOP
  /\ 0 < F /\ F mod 64 = 0 /\ al + 36864 <= F /\ F + 256 <= al + 11571200 /\ al + 4096 <= FL < al + 36864
  /\ (S + 7176 <= 0x7fff7000 \/ 0x10007fff8000 <= S) /\ (al + 11571200 <= 0x7fff7000 \/ 0x10007fff8000 <= al)
  /\ (S + 7176 <= al \/ al + 11571200 <= S).

Definition QAx (S x : Z) : Prop :=
  AddrAU.img_hi <= x /\ (x < S / 8 + SHB \/ S / 8 + SHB + 897 <= x)
  /\ (x < SHB + (addr! (AddrAU.d_inflate_table__lbase / 8)) \/ SHB + (addr! ((AddrAU.d_inflate_table__dext + 0x40) / 8)) <= x) /\ (x < S + 168 \/ S + 808 <= x).

Definition FOx (al usp S pb : Z) : franges :=
  [(al, 11571200); (al / 8 + 2147450880, 1446400); (usp - 4528, 4528); ((usp - 4528) / 8 + 2147450880, 566);
   (S + 808, 6352); (S + 160, 8); (pb, 4)].

Local Ltac nlia := Z.to_euclidean_division_equations; lia.
Local Ltac rng_tac := intros; unfold NUMf, QAx, SHB in *; cbn [in_franges FOx] in *; repeat split; nlia.
Local Ltac rng_open := intros; unfold NUMf, QAx, SHB in *; cbn [in_franges FOx] in *; repeat split.
Local Ltac in_split := repeat match goal with H : (_ <= _ < _) \/ _ |- _ => destruct H as [H|H] end.
Local Ltac rng_pick := first [ solve [ repeat (first [ left; solve [nlia] | right ]) ] | nlia ].

Lemma rngW2 : forall usp s1 S al F FL pb x, NUMf usp s1 S al F FL ->
  in_franges [(al, 11571200); (al / 8 + 2147450880, 1446400); (s1 - 4096, 4096); ((s1 - 4096) / 8 + 2147450880, 512)] x ->
  QAx S x /\ (x < usp - 104 \/ usp <= x) /\ (x < S \/ S + 7176 <= x) /\ in_franges (FOx al usp S pb) x
  /\ (x < (usp - 4528) / 8 + 2147450880 \/ (s1 - 4096) / 8 + 2147450880 <= x < s1 / 8 + 2147450880 \/ usp / 8 + 2147450880 <= x)
  /\ (x < s1 + 120 \/ s1 + 128 <= x).
Proof using.
  rng_open.
  9: nlia.
  8: nlia.
  7: in_split.
  11: rng_pick.
  10: rng_pick.
  9: rng_pick.
  8: rng_pick.
  7: rng_pick.
  6: nlia.
  5: nlia.
  4: nlia.
  3: nlia.
  2: nlia.
  1: nlia.
Qed.

Lemma rngW3 : forall usp s1 S al F FL pb x, NUMf usp s1 S al F FL ->
  in_franges [(s1 + 144, 8); (F, 24); (F / 2 ^ 3 + 2147450880, 20)] x ->
  QAx S x /\ (x < usp - 104 \/ usp <= x) /\ (x < S \/ S + 7176 <= x) /\ in_franges (FOx al usp S pb) x
  /\ (x < (usp - 4528) / 8 + 2147450880 \/ usp / 8 + 2147450880 <= x)
  /\ (x < s1 + 120 \/ s1 + 128 <= x) /\ (x < F + 248 \/ F + 256 <= x).
Proof using.
  rng_open.
  10: nlia.
  9: nlia.
  8: nlia.
  7: in_split.
  10: rng_pick.
  9: rng_pick.
  8: rng_pick.
  7: rng_pick.
  6: nlia.
  5: nlia.
  4: nlia.
  3: nlia.
  2: nlia.
  1: nlia.
Qed.

Lemma rngW1 : forall usp s1 S al F FL pb x, NUMf usp s1 S al F FL ->
  in_franges [(usp - 4528, 4528)] x ->
  QAx S x /\ (x < S \/ S + 7176 <= x) /\ in_franges (FOx al usp S pb) x
  /\ (x < (usp - 4528) / 8 + 2147450880 \/ usp / 8 + 2147450880 <= x).
Proof using.
  rng_open.
  7: nlia.
  6: nlia.
  5: nlia.
  4: nlia.
  3: nlia.
  2: nlia.
  1: nlia.
Qed.

Lemma rngW4 : forall usp s1 S al F FL pb x, NUMf usp s1 S al F FL ->
  in_franges [(F + 32, 32); (s1 - 4096, 4096); ((s1 - 4096) / 8 + 2147450880, 512)] x ->
  QAx S x /\ (x < usp - 104 \/ usp <= x) /\ (x < S \/ S + 7176 <= x) /\ in_franges (FOx al usp S pb) x
  /\ (x < (usp - 4528) / 8 + 2147450880 \/ (s1 - 4096) / 8 + 2147450880 <= x < s1 / 8 + 2147450880 \/ usp / 8 + 2147450880 <= x)
  /\ (x < s1 + 120 \/ s1 + 128 <= x) /\ (x < s1 + 144 \/ s1 + 152 <= x) /\ (x < F + 248 \/ F + 256 <= x)
  /\ (x < F / 8 + 2147450884 \/ F / 8 + 2147450888 <= x) /\ (x < F / 8 + 2147450892 \/ F / 8 + 2147450896 <= x).
Proof using.
  rng_open.
  13: nlia.
  12: nlia.
  11: nlia.
  10: nlia.
  9: nlia.
  8: nlia.
  7: in_split.
  10: rng_pick.
  9: rng_pick.
  8: rng_pick.
  7: rng_pick.
  6: nlia.
  5: nlia.
  4: nlia.
  3: nlia.
  2: nlia.
  1: nlia.
Qed.

Lemma rngW5 : forall usp s1 S al F FL pb x, NUMf usp s1 S al F FL -> S + 136 <= pb <= S + 140 ->
  in_franges [(S + 160, 8); (pb, 4); (S + 808, 576); (S + 1384, 5776); (F + 32, 32); (F + 96, 32); (s1 + 8, 112)] x ->
  QAx S x /\ (x < usp - 104 \/ usp <= x) /\ in_franges (FOx al usp S pb) x
  /\ (x < (usp - 4528) / 8 + 2147450880 \/ usp / 8 + 2147450880 <= x) /\ (x < F + 248 \/ F + 256 <= x)
  /\ (x < FL \/ FL + 1 <= x).
Proof using.
  rng_open.
  9: nlia.
  8: nlia.
  7: nlia.
  6: in_split.
  13: rng_pick.
  12: rng_pick.
  11: rng_pick.
  10: rng_pick.
  9: rng_pick.
  8: rng_pick.
  7: rng_pick.
  6: rng_pick.
  5: nlia.
  4: nlia.
  3: nlia.
  2: nlia.
  1: nlia.
Qed.

Lemma rngW6 : forall usp s1 S al F FL pb x, NUMf usp s1 S al F FL ->
  in_franges [(F, 8); (F / 2 ^ 3 + 2147450880, 32); (FL, 1)] x ->
  QAx S x /\ (x < usp - 104 \/ usp <= x) /\ (x < S \/ S + 7176 <= x) /\ in_franges (FOx al usp S pb) x
  /\ (x < (usp - 4528) / 8 + 2147450880 \/ usp / 8 + 2147450880 <= x).
Proof using.
  rng_open.
  8: nlia.
  7: in_split.
  10: rng_pick.
  9: rng_pick.
  8: rng_pick.
  7: rng_pick.
  6: nlia.
  5: nlia.
  4: nlia.
  3: nlia.
  2: nlia.
  1: nlia.
Qed.

Definition NUMr (usp s1 S al : Z) : Prop :=
  (0x7fff7f800000 <= ATOP <= 0x7FFFFF800000) /\ ATOP + 8624 <= usp /\ usp <= 2 ^ 47 /\ usp mod 16 = 0
  /\ usp - 272 <= s1 <= usp - 256 /\ s1 mod 32 = 0
  /\ 0 < S /\ S mod 16 = 0 /\ S + 7176 <= usp - 4528 /\ AddrAU.img_hi <= S /\ S + 7176 <= ATOP
  /\ AddrAU.img_hi <= al /\ al + 11571200 <= ATOP
  /\ (S + 7176 <= 0x7fff7000 \/ 0x10007fff8000 <= S) /\ (al + 11571200 <= 0x7fff7000 \/ 0x10007fff8000 <= al)
  /\ (S + 7176 <= al \/ al + 11571200 <= S).

Local Ltac rng_tacr := intros; unfold NUMr, QAx, SHB in *; cbn [in_franges FOx] in *; repeat split; nlia.
Local Ltac rng_openr := intros; unfold NUMr, QAx, SHB in *; cbn [in_franges FOx] in *; repeat split.

Lemma rngR1 : forall usp s1 S al pb x, NUMr usp s1 S al ->
  in_franges [(usp - 4528, 4528)] x ->
  QAx S x /\ (x < S \/ S + 7176 <= x) /\ in_franges (FOx al usp S pb) x
  /\ (x < (usp - 4528) / 8 + 2147450880 \/ usp / 8 + 2147450880 <= x).
Proof using.
  rng_openr.
  7: nlia.
  6: nlia.
  5: nlia.
  4: nlia.
  3: nlia.
  2: nlia.
  1: nlia.
Qed.

Lemma rngR2 : forall usp s1 S al pb x, NUMr usp s1 S al ->
  in_franges [(al, 11571200); (al / 8 + 2147450880, 1446400); (s1 - 4096, 4096); ((s1 - 4096) / 8 + 2147450880, 512)] x ->
  QAx S x /\ (x < usp - 104 \/ usp <= x) /\ (x < S \/ S + 7176 <= x) /\ in_franges (FOx al usp S pb) x
  /\ (x < (usp - 4528) / 8 + 2147450880 \/ (s1 - 4096) / 8 + 2147450880 <= x < s1 / 8 + 2147450880 \/ usp / 8 + 2147450880 <= x)
  /\ (x < s1 + 120 \/ s1 + 128 <= x).
Proof using.
  rng_openr.
  9: nlia.
  8: nlia.
  7: in_split.
  11: rng_pick.
  10: rng_pick.
  9: rng_pick.
  8: rng_pick.
  7: rng_pick.
  6: nlia.
  5: nlia.
  4: nlia.
  3: nlia.
  2: nlia.
  1: nlia.
Qed.

Lemma shz0_of_cells : forall m P n, 0 <= P -> P mod 8 = 0 -> 0 < n -> P + 8 * n <= 2 ^ 60 ->
  (forall i, 0 <= i < n -> cell s6a_segs m (P / 2 ^ 3 + 2147450880 + i) 1 0) -> shz0 s6a_segs m P (8 * n).
Proof using.
  intros m P n H0 H8 Hn HT C. unfold shz0, Arr.u8ro, Mem.bytes_at.
  assert (EN : nshz P (8 * n) = Z.to_nat n).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. f_equal. Z.to_euclidean_division_equations; lia. }
  assert (ES : shadow_of P = P / 2 ^ 3 + 2147450880) by apply shadow_of_div.
  rewrite EN, ES, repeat_length. assert (0 <= P / 2 ^ 3 <= 2 ^ 57) by (change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia).
  split; [lia|]. split; [lia|]. intros i Hi. rewrite nth_error_repeat by exact Hi. apply mrd_cell1_0. apply C. lia.
Qed.

Lemma W4g : forall a x, a mod 8 = 0 -> 4096 <= a -> in_franges ((a + 32, 32) :: stk_out a Callee6a.AM_STK) x ->
  in_franges [(a + 32, 32); (a - 4096, 4096); ((a - 4096) / 8 + 2147450880, 512)] x.
Proof using.
  intros a x H8 H0 Hx. unfold stk_out, Callee6a.AM_STK in Hx.
  assert (EN : Z.of_nat (nshz (a - 4096) 4096) = 512).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - H8 H0.
    rewrite Z2Nat.id by (Z.to_euclidean_division_equations; lia). Z.to_euclidean_division_equations; lia. }
  rewrite EN, shadow_of_div in Hx. cbn [in_franges] in *. change (2 ^ 3) with 8 in Hx. clear - Hx. lia.
Qed.

Lemma rngR3 : forall usp s1 S al pb x, NUMr usp s1 S al ->
  in_franges [(s1 - 4096, 8); (s1 + 144, 8); (s1 - 160, 24); ((s1 - 160) / 2 ^ 3 + 2147450880, 20)] x ->
  QAx S x /\ (x < usp - 104 \/ usp <= x) /\ (x < S \/ S + 7176 <= x) /\ in_franges (FOx al usp S pb) x
  /\ (x < (usp - 4528) / 8 + 2147450880 \/ (s1 - 160) / 8 + 2147450880 <= x < s1 / 8 + 2147450880 \/ usp / 8 + 2147450880 <= x)
  /\ (x < s1 + 120 \/ s1 + 128 <= x).
Proof using.
  rng_openr.
  9: nlia.
  8: nlia.
  7: in_split.
  11: rng_pick.
  10: rng_pick.
  9: rng_pick.
  8: rng_pick.
  7: rng_pick.
  6: nlia.
  5: nlia.
  4: nlia.
  3: nlia.
  2: nlia.
  1: nlia.
Qed.

Lemma rngR4 : forall usp s1 S al pb x, NUMr usp s1 S al ->
  in_franges [(s1 - 160 + 32, 32); (s1 - 160 - 4096, 4096); ((s1 - 160 - 4096) / 8 + 2147450880, 512)] x ->
  QAx S x /\ (x < usp - 104 \/ usp <= x) /\ (x < S \/ S + 7176 <= x) /\ in_franges (FOx al usp S pb) x
  /\ (x < (usp - 4528) / 8 + 2147450880 \/ (s1 - 4256) / 8 + 2147450880 <= x < (s1 - 160) / 8 + 2147450880
      \/ usp / 8 + 2147450880 <= x)
  /\ (x < s1 + 120 \/ s1 + 128 <= x) /\ (x < s1 + 144 \/ s1 + 152 <= x)
  /\ (x < (s1 - 160) / 8 + 2147450884 \/ (s1 - 160) / 8 + 2147450888 <= x)
  /\ (x < (s1 - 160) / 8 + 2147450892 \/ (s1 - 160) / 8 + 2147450896 <= x).
Proof using.
  rng_openr.
  12: nlia.
  11: nlia.
  10: nlia.
  9: nlia.
  8: nlia.
  7: in_split.
  10: rng_pick.
  9: rng_pick.
  8: rng_pick.
  7: rng_pick.
  6: nlia.
  5: nlia.
  4: nlia.
  3: nlia.
  2: nlia.
  1: nlia.
Qed.

Lemma rngR5 : forall usp s1 S al pb x, NUMr usp s1 S al -> S + 136 <= pb <= S + 140 ->
  in_franges [(S + 160, 8); (pb, 4); (S + 808, 576); (S + 1384, 5776); (s1 - 160 + 32, 32); (s1 - 160 + 96, 32);
              (s1 + 8, 112)] x ->
  QAx S x /\ (x < usp - 104 \/ usp <= x) /\ in_franges (FOx al usp S pb) x
  /\ (x < (usp - 4528) / 8 + 2147450880 \/ usp / 8 + 2147450880 <= x).
Proof using.
  rng_openr.
  7: nlia.
  6: in_split.
  13: rng_pick.
  12: rng_pick.
  11: rng_pick.
  10: rng_pick.
  9: rng_pick.
  8: rng_pick.
  7: rng_pick.
  6: rng_pick.
  5: nlia.
  4: nlia.
  3: nlia.
  2: nlia.
  1: nlia.
Qed.

Lemma rngR6 : forall usp s1 S al pb x, NUMr usp s1 S al ->
  in_franges [(s1 - 160, 8); ((s1 - 160) / 2 ^ 3 + 2147450880, 20)] x ->
  QAx S x /\ (x < usp - 104 \/ usp <= x) /\ (x < S \/ S + 7176 <= x) /\ in_franges (FOx al usp S pb) x
  /\ (x < (usp - 4528) / 8 + 2147450880 \/ (s1 - 160) / 8 + 2147450880 <= x < s1 / 8 + 2147450880 \/ usp / 8 + 2147450880 <= x).
Proof using.
  rng_openr.
  8: nlia.
  7: in_split.
  9: rng_pick.
  8: rng_pick.
  7: rng_pick.
  6: nlia.
  5: nlia.
  4: nlia.
  3: nlia.
  2: nlia.
  1: nlia.
Qed.

End FXG.
