(* reloc14 92b8f0ecc960a324d1079e4a97ac7f99 *)
(* I6AF (       ,           ,          ): the footprint-form copy of        's                (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table, the composition's range lemmas, image-free: the fake path's and
   the real-stack path's numbers (NUMf / NUMr), and for each step of each path where its written bytes lie (rngW1 ..
   rngW6, rngR1 .. rngR6) against the state, its shadow, lens, the static tables' shadow, the save area, the stack
   window's shadow and the post's write set. Split from It6a_26 so they build beside It6a_1 .. It6a_24. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.I6AF Require Import It6a_23.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.

(** the fake path's numbers: ATOP, the caller's sp and the aligned s1, the state S, the fake region al, the frame F and
    its flag FL (image-free; the range lemmas below run on these alone, so lia sees no other hypothesis) *)
Definition NUMf (usp s1 S al F FL : Z) : Prop :=
  (0x7fff7f800000 <= ATOP <= 0x7FFFFF800000) /\ ATOP + 8592 <= usp /\ usp <= 2 ^ 47 /\ usp mod 16 = 0
  /\ usp - 240 <= s1 <= usp - 224 /\ s1 mod 32 = 0
  /\ 0 < S /\ S mod 16 = 0 /\ S + 7176 <= usp - 4496 /\ AddrA.img_hi <= S /\ S + 7176 <= ATOP
  /\ AddrA.img_hi <= al /\ al + 11571200 <= ATOP
  /\ 0 < F /\ F mod 64 = 0 /\ al + 36864 <= F /\ F + 256 <= al + 11571200 /\ al + 4096 <= FL < al + 36864
  /\ (S + 7176 <= 0x7fff7000 \/ 0x10007fff8000 <= S) /\ (al + 11571200 <= 0x7fff7000 \/ 0x10007fff8000 <= al)
  /\ (S + 7176 <= al \/ al + 11571200 <= S).

(* QA's text; the static tables' shadow [shadow_of lbase, shadow_of (dext + 0x40)) by AddrA name (the            ,
           's scan: the 11-15 text had that image's derived decimals here) *)
Definition QAx (S x : Z) : Prop :=
  AddrA.img_hi <= x /\ (x < S / 8 + SHB \/ S / 8 + SHB + 897 <= x)
  /\ (x < shadow_of AddrA.d_inflate_table__lbase \/ shadow_of (AddrA.d_inflate_table__dext + 0x40) <= x)
  /\ (x < S + 168 \/ S + 808 <= x).

(* the post's agree_out list, normalized *)
Definition FOx (al usp S pb : Z) : franges :=
  [(al, 11571200); (al / 8 + 2147450880, 1446400); (usp - 4496, 4496); ((usp - 4496) / 8 + 2147450880, 562);
   (S + 808, 6352); (S + 160, 8); (pb, 4)].

Local Ltac nlia := Z.to_euclidean_division_equations; lia.
(* QAx's two tables-shadow ends as numbers, computed (vm_compute) from the AddrA names, in every hypothesis and the goal *)
Local Ltac tsh_num :=
  let a := eval vm_compute in (shadow_of AddrA.d_inflate_table__lbase) in
  let b := eval vm_compute in (shadow_of (AddrA.d_inflate_table__dext + 0x40)) in
  repeat match goal with
         | H : context [shadow_of AddrA.d_inflate_table__lbase] |- _ =>
             change (shadow_of AddrA.d_inflate_table__lbase) with a in H
         | H : context [shadow_of (AddrA.d_inflate_table__dext + 0x40)] |- _ =>
             change (shadow_of (AddrA.d_inflate_table__dext + 0x40)) with b in H
         | |- context [shadow_of AddrA.d_inflate_table__lbase] => change (shadow_of AddrA.d_inflate_table__lbase) with a
         | |- context [shadow_of (AddrA.d_inflate_table__dext + 0x40)] =>
             change (shadow_of (AddrA.d_inflate_table__dext + 0x40)) with b
         end.
Local Ltac rng_tac := intros; unfold NUMf, QAx, SHB in *; tsh_num; cbn [in_franges FOx] in *; repeat split; nlia.
(*     (         ): a write-set goal `in_franges (FOx ..) x` (one per range lemma; 2-5 s for nlia over the whole case
   space): the hypothesis's ranges one case each, the numbers' disjunctions (gap / order facts, not needed for a
   containment) dropped, then the goal's ranges in order, each by nlia over that case alone; the original nlia last *)
Local Ltac fo_fast :=
  first [ solve [ repeat match goal with
                         | H : (_ <= _ < _) \/ _ |- _ => destruct H as [H|H]
                         | H : False |- _ => destruct H
                         end;
                  repeat match goal with H : _ /\ _ |- _ => destruct H end;
                  repeat match goal with H : _ \/ _ |- _ => clear H end;
                  repeat (first [ solve [ left; nlia ] | right ]) ]
        | nlia ].

(* stack_malloc's writes: the fake region and its shadow, its stack window below s1 and that window's shadow *)
Lemma rngW2 : forall usp s1 S al F FL pb x, NUMf usp s1 S al F FL ->
  in_franges [(al, 11571200); (al / 8 + 2147450880, 1446400); (s1 - 4096, 4096); ((s1 - 4096) / 8 + 2147450880, 512)] x ->
  QAx S x /\ (x < usp - 104 \/ usp <= x) /\ (x < S \/ S + 7176 <= x) /\ in_franges (FOx al usp S pb) x
  /\ (x < (usp - 4496) / 8 + 2147450880 \/ (s1 - 4096) / 8 + 2147450880 <= x < s1 / 8 + 2147450880 \/ usp / 8 + 2147450880 <= x)
  /\ (x < s1 + 88 \/ s1 + 96 <= x).
Proof.
  (*     (         ): rng_tac as its steps, then its 9 goals in goal ranges from the last (      sum 5.20 s, max 3.46 s; was one sentence); a goal over 1.2 s by fo_fast *)
  intros; unfold NUMf, QAx, SHB in *; tsh_num; cbn [in_franges FOx] in *; repeat split.
  8-9: nlia.
  7: fo_fast.
  2-6: nlia.
  1: nlia.
Qed.

(* the setup's writes: slot 112(s1), the frame's header, 20 bytes of its shadow *)
Lemma rngW3 : forall usp s1 S al F FL pb x, NUMf usp s1 S al F FL ->
  in_franges [(s1 + 112, 8); (F, 24); (F / 2 ^ 3 + 2147450880, 20)] x ->
  QAx S x /\ (x < usp - 104 \/ usp <= x) /\ (x < S \/ S + 7176 <= x) /\ in_franges (FOx al usp S pb) x
  /\ (x < (usp - 4496) / 8 + 2147450880 \/ usp / 8 + 2147450880 <= x)
  /\ (x < s1 + 88 \/ s1 + 96 <= x) /\ (x < F + 248 \/ F + 256 <= x).
Proof.
  (*     (         ): rng_tac as its steps, then its 10 goals in goal ranges from the last (      sum 5.76 s, max 4.83 s; was one sentence); a goal over 1.2 s by fo_fast *)
  intros; unfold NUMf, QAx, SHB in *; tsh_num; cbn [in_franges FOx] in *; repeat split.
  8-10: nlia.
  7: fo_fast.
  1-6: nlia.
Qed.

(* the caller's stack window (the entry's stores) *)
Lemma rngW1 : forall usp s1 S al F FL pb x, NUMf usp s1 S al F FL ->
  in_franges [(usp - 4496, 4496)] x ->
  QAx S x /\ (x < S \/ S + 7176 <= x) /\ in_franges (FOx al usp S pb) x
  /\ (x < (usp - 4496) / 8 + 2147450880 \/ usp / 8 + 2147450880 <= x).
Proof.
  (*     (         ): rng_tac as its steps, then its 7 goals in goal ranges from the last (      sum 0.57 s, max 0.17 s; was one sentence); a goal over 1.2 s by fo_fast *)
  intros; unfold NUMf, QAx, SHB in *; tsh_num; cbn [in_franges FOx] in *; repeat split.
  1-7: nlia.
Qed.

(* __asan_memset's writes: count, its stack window below s1 and that window's shadow *)
Lemma rngW4 : forall usp s1 S al F FL pb x, NUMf usp s1 S al F FL ->
  in_franges [(F + 32, 32); (s1 - 4096, 4096); ((s1 - 4096) / 8 + 2147450880, 512)] x ->
  QAx S x /\ (x < usp - 104 \/ usp <= x) /\ (x < S \/ S + 7176 <= x) /\ in_franges (FOx al usp S pb) x
  /\ (x < (usp - 4496) / 8 + 2147450880 \/ (s1 - 4096) / 8 + 2147450880 <= x < s1 / 8 + 2147450880 \/ usp / 8 + 2147450880 <= x)
  /\ (x < s1 + 88 \/ s1 + 96 <= x) /\ (x < s1 + 112 \/ s1 + 120 <= x) /\ (x < F + 248 \/ F + 256 <= x)
  /\ (x < F / 8 + 2147450884 \/ F / 8 + 2147450888 <= x) /\ (x < F / 8 + 2147450892 \/ F / 8 + 2147450896 <= x).
Proof.
  (*     (         ): rng_tac as its steps, then its 13 goals in goal ranges from the last (      sum 5.84 s, max 4.51 s; was one sentence); a goal over 1.2 s by fo_fast *)
  intros; unfold NUMf, QAx, SHB in *; tsh_num; cbn [in_franges FOx] in *; repeat split.
  8-13: nlia.
  7: fo_fast.
  1-6: nlia.
Qed.

(* the body's writes (ItMemA.ITW) *)
Lemma rngW5 : forall usp s1 S al F FL pb x, NUMf usp s1 S al F FL -> S + 136 <= pb <= S + 140 ->
  in_franges [(S + 160, 8); (pb, 4); (S + 808, 576); (S + 1384, 5776); (F + 32, 32); (F + 96, 32); (s1 + 8, 112)] x ->
  QAx S x /\ (x < usp - 104 \/ usp <= x) /\ in_franges (FOx al usp S pb) x
  /\ (x < (usp - 4496) / 8 + 2147450880 \/ usp / 8 + 2147450880 <= x) /\ (x < F + 248 \/ F + 256 <= x)
  /\ (x < FL \/ FL + 1 <= x).
Proof.
  (*     (         ): rng_tac as its steps, then its 9 goals in goal ranges from the last (      sum 5.58 s, max 4.62 s; was one sentence); a goal over 1.2 s by fo_fast *)
  intros; unfold NUMf, QAx, SHB in *; tsh_num; cbn [in_franges FOx] in *; repeat split.
  7-9: nlia.
  6: fo_fast.
  1-5: nlia.
Qed.

(* the return path's writes: the magic, the frame's 32 shadow bytes, the flag *)
Lemma rngW6 : forall usp s1 S al F FL pb x, NUMf usp s1 S al F FL ->
  in_franges [(F, 8); (F / 2 ^ 3 + 2147450880, 32); (FL, 1)] x ->
  QAx S x /\ (x < usp - 104 \/ usp <= x) /\ (x < S \/ S + 7176 <= x) /\ in_franges (FOx al usp S pb) x
  /\ (x < (usp - 4496) / 8 + 2147450880 \/ usp / 8 + 2147450880 <= x).
Proof.
  (*     (         ): rng_tac as its steps, then its 8 goals in goal ranges from the last (      sum 5.10 s, max 4.36 s; was one sentence); a goal over 1.2 s by fo_fast *)
  intros; unfold NUMf, QAx, SHB in *; tsh_num; cbn [in_franges FOx] in *; repeat split.
  8: nlia.
  7: fo_fast.
  1-6: nlia.
Qed.

(** the real-stack path's numbers (no fake frame; the frame is s1 - 160) *)
Definition NUMr (usp s1 S al : Z) : Prop :=
  (0x7fff7f800000 <= ATOP <= 0x7FFFFF800000) /\ ATOP + 8592 <= usp /\ usp <= 2 ^ 47 /\ usp mod 16 = 0
  /\ usp - 240 <= s1 <= usp - 224 /\ s1 mod 32 = 0
  /\ 0 < S /\ S mod 16 = 0 /\ S + 7176 <= usp - 4496 /\ AddrA.img_hi <= S /\ S + 7176 <= ATOP
  /\ AddrA.img_hi <= al /\ al + 11571200 <= ATOP
  /\ (S + 7176 <= 0x7fff7000 \/ 0x10007fff8000 <= S) /\ (al + 11571200 <= 0x7fff7000 \/ 0x10007fff8000 <= al)
  /\ (S + 7176 <= al \/ al + 11571200 <= S).

Local Ltac rng_tacr := intros; unfold NUMr, QAx, SHB in *; tsh_num; cbn [in_franges FOx] in *; repeat split; nlia.

(* the shadow pieces of the real path: [usp - 4496, s1 - 160) and [s1, usp); the frame's own [s1 - 160, s1) between *)
Lemma rngR1 : forall usp s1 S al pb x, NUMr usp s1 S al ->
  in_franges [(usp - 4496, 4496)] x ->
  QAx S x /\ (x < S \/ S + 7176 <= x) /\ in_franges (FOx al usp S pb) x
  /\ (x < (usp - 4496) / 8 + 2147450880 \/ usp / 8 + 2147450880 <= x).
Proof.
  (*     (         ): rng_tacr as its steps, then its 7 goals in goal ranges from the last (      sum 0.38 s, max 0.11 s; was one sentence); a goal over 1.2 s by fo_fast *)
  intros; unfold NUMr, QAx, SHB in *; tsh_num; cbn [in_franges FOx] in *; repeat split.
  1-7: nlia.
Qed.

Lemma rngR2 : forall usp s1 S al pb x, NUMr usp s1 S al ->
  in_franges [(al, 11571200); (al / 8 + 2147450880, 1446400); (s1 - 4096, 4096); ((s1 - 4096) / 8 + 2147450880, 512)] x ->
  QAx S x /\ (x < usp - 104 \/ usp <= x) /\ (x < S \/ S + 7176 <= x) /\ in_franges (FOx al usp S pb) x
  /\ (x < (usp - 4496) / 8 + 2147450880 \/ (s1 - 4096) / 8 + 2147450880 <= x < s1 / 8 + 2147450880 \/ usp / 8 + 2147450880 <= x)
  /\ (x < s1 + 88 \/ s1 + 96 <= x).
Proof.
  (*     (         ): rng_tacr as its steps, then its 9 goals in goal ranges from the last (      sum 3.21 s, max 2.29 s; was one sentence); a goal over 1.2 s by fo_fast *)
  intros; unfold NUMr, QAx, SHB in *; tsh_num; cbn [in_franges FOx] in *; repeat split.
  8-9: nlia.
  7: fo_fast.
  1-6: nlia.
Qed.

(* one-byte zero cells over a granule-aligned range make its shz0 *)
Lemma shz0_of_cells : forall m P n, 0 <= P -> P mod 8 = 0 -> 0 < n -> P + 8 * n <= 2 ^ 60 ->
  (forall i, 0 <= i < n -> cell s6a_segs m (P / 2 ^ 3 + 2147450880 + i) 1 0) -> shz0 s6a_segs m P (8 * n).
Proof.
  intros m P n H0 H8 Hn HT C. unfold shz0, Arr.u8ro, Mem.bytes_at.
  assert (EN : nshz P (8 * n) = Z.to_nat n).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. f_equal. Z.to_euclidean_division_equations; lia. }
  assert (ES : shadow_of P = P / 2 ^ 3 + 2147450880) by apply shadow_of_div.
  rewrite EN, ES, repeat_length. assert (0 <= P / 2 ^ 3 <= 2 ^ 57) by (change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia).
  split; [lia|]. split; [lia|]. intros i Hi. rewrite nth_error_repeat by exact Hi. apply mrd_cell1_0. apply C. lia.
Qed.

(* __asan_memset's write list at any 8-aligned sp *)
Lemma W4g : forall a x, a mod 8 = 0 -> 4096 <= a -> in_franges ((a + 32, 32) :: stk_out a Callee6a.AM_STK) x ->
  in_franges [(a + 32, 32); (a - 4096, 4096); ((a - 4096) / 8 + 2147450880, 512)] x.
Proof.
  intros a x H8 H0 Hx. unfold stk_out, Callee6a.AM_STK in Hx.
  assert (EN : Z.of_nat (nshz (a - 4096) 4096) = 512).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - H8 H0.
    rewrite Z2Nat.id by (Z.to_euclidean_division_equations; lia). Z.to_euclidean_division_equations; lia. }
  rewrite EN, shadow_of_div in Hx. cbn [in_franges] in *. change (2 ^ 3) with 8 in Hx. clear - Hx. lia.
Qed.

Lemma rngR3 : forall usp s1 S al pb x, NUMr usp s1 S al ->
  in_franges [(s1 - 4096, 8); (s1 + 112, 8); (s1 - 160, 24); ((s1 - 160) / 2 ^ 3 + 2147450880, 20)] x ->
  QAx S x /\ (x < usp - 104 \/ usp <= x) /\ (x < S \/ S + 7176 <= x) /\ in_franges (FOx al usp S pb) x
  /\ (x < (usp - 4496) / 8 + 2147450880 \/ (s1 - 160) / 8 + 2147450880 <= x < s1 / 8 + 2147450880 \/ usp / 8 + 2147450880 <= x)
  /\ (x < s1 + 88 \/ s1 + 96 <= x).
Proof.
  (*     (         ): rng_tacr as its steps, then its 9 goals in goal ranges from the last (      sum 5.07 s, max 4.10 s; was one sentence); a goal over 1.2 s by fo_fast *)
  intros; unfold NUMr, QAx, SHB in *; tsh_num; cbn [in_franges FOx] in *; repeat split.
  8-9: nlia.
  7: fo_fast.
  1-6: nlia.
Qed.

Lemma rngR4 : forall usp s1 S al pb x, NUMr usp s1 S al ->
  in_franges [(s1 - 160 + 32, 32); (s1 - 160 - 4096, 4096); ((s1 - 160 - 4096) / 8 + 2147450880, 512)] x ->
  QAx S x /\ (x < usp - 104 \/ usp <= x) /\ (x < S \/ S + 7176 <= x) /\ in_franges (FOx al usp S pb) x
  /\ (x < (usp - 4496) / 8 + 2147450880 \/ (s1 - 4256) / 8 + 2147450880 <= x < (s1 - 160) / 8 + 2147450880
      \/ usp / 8 + 2147450880 <= x)
  /\ (x < s1 + 88 \/ s1 + 96 <= x) /\ (x < s1 + 112 \/ s1 + 120 <= x)
  /\ (x < (s1 - 160) / 8 + 2147450884 \/ (s1 - 160) / 8 + 2147450888 <= x)
  /\ (x < (s1 - 160) / 8 + 2147450892 \/ (s1 - 160) / 8 + 2147450896 <= x).
Proof.
  (*     (         ): rng_tacr as its steps, then its 12 goals in goal ranges from the last (      sum 3.91 s, max 3.00 s; was one sentence); a goal over 1.2 s by fo_fast *)
  intros; unfold NUMr, QAx, SHB in *; tsh_num; cbn [in_franges FOx] in *; repeat split.
  8-12: nlia.
  7: fo_fast.
  1-6: nlia.
Qed.

Lemma rngR5 : forall usp s1 S al pb x, NUMr usp s1 S al -> S + 136 <= pb <= S + 140 ->
  in_franges [(S + 160, 8); (pb, 4); (S + 808, 576); (S + 1384, 5776); (s1 - 160 + 32, 32); (s1 - 160 + 96, 32);
              (s1 + 8, 112)] x ->
  QAx S x /\ (x < usp - 104 \/ usp <= x) /\ in_franges (FOx al usp S pb) x
  /\ (x < (usp - 4496) / 8 + 2147450880 \/ usp / 8 + 2147450880 <= x).
Proof.
  (*     (         ): rng_tacr as its steps, then its 7 goals in goal ranges from the last (      sum 2.96 s, max 2.45 s; was one sentence); a goal over 1.2 s by fo_fast *)
  intros; unfold NUMr, QAx, SHB in *; tsh_num; cbn [in_franges FOx] in *; repeat split.
  7: nlia.
  6: fo_fast.
  1-5: nlia.
Qed.

Lemma rngR6 : forall usp s1 S al pb x, NUMr usp s1 S al ->
  in_franges [(s1 - 160, 8); ((s1 - 160) / 2 ^ 3 + 2147450880, 20)] x ->
  QAx S x /\ (x < usp - 104 \/ usp <= x) /\ (x < S \/ S + 7176 <= x) /\ in_franges (FOx al usp S pb) x
  /\ (x < (usp - 4496) / 8 + 2147450880 \/ (s1 - 160) / 8 + 2147450880 <= x < s1 / 8 + 2147450880 \/ usp / 8 + 2147450880 <= x).
Proof.
  (*     (         ): rng_tacr as its steps, then its 8 goals in goal ranges from the last (      sum 2.72 s, max 2.07 s; was one sentence); a goal over 1.2 s by fo_fast *)
  intros; unfold NUMr, QAx, SHB in *; tsh_num; cbn [in_franges FOx] in *; repeat split.
  8: nlia.
  7: fo_fast.
  1-6: nlia.
Qed.

End FXG.
