(*      (                             ): the 11-15 hex spelling of the ASan layout constants (0x7fff7000, 0x7fff8000, 0x10007fff8000, 0x7fffffffffff, 0x1e00010000, 0x101010101010101,         ) is restored where my retarget map had rewritten it as decimal (                against the       source); the terms are unchanged; non-addresses keep their form with             rows where addr-audit asks. *)
(*                        (api r2         , ASAN+UBSAN pin                     , lps         ):                        ,                
   11-15 ASan+UBSan text D17b/Both/DUA/LayoutA.v (            unreplayed edition, md5                                 ) by                    e1: module paths
   only (D17b/Both -> D17b/DUAU/Tr2, AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USpFrame, USpInv -> DU/Tr2/PSpFrame, PSpInv). Image values: see
   the RETARGET notes below this header (none yet = the 11-15 values). *)
(*           (ASan statement layer,           ;        's        question): ASan's riscv64 memory layout as the walks
   need it. Client memory (the image, the heap, the fake stack, the thread stack) lies in LowMem [0, SHB) or HighMem
   [HIGHMEM_LO, 2^47); the shadow of LowMem is [SHB, SHB + SHB / 8) and the shadow of HighMem lies in
   [HIGHMEM_LO / 8 + SHB, HIGHMEM_LO): so no shadow byte of a client address is a client address. A walk states each
   range it reads or writes with [amem_rng]; [shadow_apart] then separates every shadow read from every client range.
   The heap side proves amem_rng for the heap representation's blocks (ASan reserves the shadow and the gap). *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
Local Open Scope Z_scope.

Definition HIGHMEM_LO : Z := 0x10007fff8000.   (* kHighMemBeg *)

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
