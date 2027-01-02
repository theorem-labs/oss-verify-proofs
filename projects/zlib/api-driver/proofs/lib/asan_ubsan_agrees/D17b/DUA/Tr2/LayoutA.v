(*                             (          for           ): D17b/DUA/Tr2/LayoutA.v = 11-15 D17b/DUA/LayoutA.v (md5         )
   for the r2 ASan pin         ; hand read: HIGHMEM_LO (BIGLIT) kept, in decimal, to confirm; ShadowA from D17b/DUA/Tr2. *)
(*           (ASan statement layer,           ;        's        question): ASan's riscv64 memory layout as the walks
   need it. Client memory (the image, the heap, the fake stack, the thread stack) lies in LowMem [0, SHB) or HighMem
   [HIGHMEM_LO, 2^47); the shadow of LowMem is [SHB, SHB + SHB / 8) and the shadow of HighMem lies in
   [HIGHMEM_LO / 8 + SHB, HIGHMEM_LO): so no shadow byte of a client address is a client address. A walk states each
   range it reads or writes with [amem_rng]; [shadow_apart] then separates every shadow read from every client range.
   The heap side proves amem_rng for the heap representation's blocks (ASan reserves the shadow and the gap). *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
Local Open Scope Z_scope.

(* kHighMemBeg, an ASan runtime layout constant (not a program address): the 11-15 value 0x10007fff8000 = 2^44 + 2^31 - 2^15,
   written in decimal. r2 start-up value: to confirm (          ). *)
Definition HIGHMEM_LO : Z := 17594333495296.

(* the range [a, a + n) lies in LowMem or in HighMem *)
Definition amem_rng (a n : Z) : Prop :=
  (0 <= a /\ a + n <= SHB) \/ (HIGHMEM_LO <= a /\ a + n <= 2 ^ 47).

Lemma shadow_apart : forall a n b m x,
  amem_rng a n -> amem_rng b m -> a <= x < a + n -> ~ (b <= shadow_of x < b + m).
Proof.
  intros a n b m x Ha Hb Hx Hs. unfold amem_rng, shadow_of, SHB, HIGHMEM_LO in *.
  rewrite Z.shiftr_div_pow2 in Hs by lia. change (2 ^ 3) with 8 in Hs. change (2 ^ 47) with 140737488355328 in *.
  destruct Ha as [Ha|Ha]; destruct Hb as [Hb|Hb]; Z.div_mod_to_equations; lia.
Qed.

(* the same with the separation as the walks' goals state it: the shadow byte lies wholly below or above the range *)
Lemma shadow_apart_or : forall a n b m x,
  amem_rng a n -> amem_rng b m -> a <= x < a + n -> shadow_of x + 1 <= b \/ b + m <= shadow_of x.
Proof.
  intros a n b m x Ha Hb Hx. pose proof (shadow_apart a n b m x Ha Hb Hx). lia.
Qed.
