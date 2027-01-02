(*                               r2 port (ASan pin         ) of 11-15 D17b/DUA/Zi/A_i2wSrepA.v (       , md5                                 ) by               (no change) +             ; bundle claim                (                 ). Its 2 decimals 2147450880 are ShadowA.SHB (runtime shadow offset), kept as in 11-15; every import is in            (round h40: 4.36 / 8.67 / 7.91 s u, lia with dead mod facts in
   context): clear RL RH B5 B6 B (their content is already in QL / QH / QR / QD) before those three lia. *)
(* pc-inflate            (                   ): this text held one clause of A_i2wA.inflateInit2_A's post on Z_OK
   (i2w_srepA, the stream's representation), stated over A_i2wA's whole proof context at inflateReset's return as zlib
   1.3.1 had it.
   zlib 1.4 (                 ): that context is gone (see A_i2wKeepA's header), and A_i2wA proves the clause in place
   again (A_initRepA.init_rep2A takes the cells the two 1.4 pieces hand over). This text now states the one law the
   whole call needs twice, for its two __asan_memset calls (inflateInit2_'s own, on the state, and inflateReset's, on
   the z_stream's total_out / msg):
   - blk_winA: a range inside a heap block has __asan_memset's shadow premises (Callee6a.asan_win,
     CalleeF6a.win_shad_rng), from the block's padded shadow range (AMalloc_iface.AI_block's last component). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** [RLO, RHI): page-aligned, its shadow writable at m and in the footprint; [P, P + n) inside it with 64 bytes to
    spare above (the block's right redzone) *)
Lemma blk_winA : forall (RNG : footprint) (m : mem) (P n RLO RHI : Z),
  RLO mod 4096 = 0 -> RHI mod 4096 = 0 -> 0 <= P -> RLO <= P -> P + n + 64 <= RHI -> 0 < n -> n <= 2 ^ 40 ->
  amem_rng P (n + 8) ->
  rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad RLO)
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (RHI - RLO)) ->
  wr_at psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad RLO)
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (RHI - RLO)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m P n
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG P n.
Proof.
  intros RNG m P n RLO RHI RL RH R0 RP PH N0 N40 AM RR WR.
  (* the 64-byte hull of the range *)
  assert (B : forall lo64 hi64, lo64 = 64 * (P / 64) -> hi64 = 64 * ((P + n + 63) / 64) ->
              RLO <= lo64 /\ lo64 <= P /\ P + n <= hi64 /\ hi64 <= RHI /\ lo64 mod 64 = 0 /\ hi64 mod 64 = 0
              /\ lo64 < hi64 /\ 0 <= lo64).
  { intros lo64 hi64 -> ->. Z.div_mod_to_equations. lia. }
  specialize (B _ _ eq_refl eq_refl).
  (* the hull's shadow: writable, and in the footprint; over the hull's bounds as atoms, each division by 8 exact *)
  assert (K : forall lo64 hi64,
            RLO <= lo64 -> hi64 <= RHI -> lo64 mod 64 = 0 -> hi64 mod 64 = 0 -> lo64 < hi64 -> 0 <= lo64 ->
            wr_at psegs m (shadow_of lo64) (Z.of_nat (nshz lo64 (hi64 - lo64)))
            /\ rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad lo64)
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad hi64
                        - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad lo64)).
  { intros lo64 hi64 B1 B4 B5 B6 B7 B8.
    assert (QL : lo64 = 8 * (lo64 / 8)) by (clear - B5; Z.div_mod_to_equations; lia).
    assert (QH : hi64 = 8 * (hi64 / 8)) by (clear - B6; Z.div_mod_to_equations; lia).
    assert (QR : RLO = 8 * (RLO / 8)) by (clear - RL; Z.div_mod_to_equations; lia).
    assert (QD : RHI - RLO = 8 * ((RHI - RLO) / 8)) by (clear - RL RH; Z.div_mod_to_equations; lia).
    assert (QN : (lo64 + (hi64 - lo64) - 1) / 8 = hi64 / 8 - 1) by (clear - B6; Z.div_mod_to_equations; lia).
    destruct WR as (W0 & W1 & W).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in W0, W1, W, RR |- *.
    repeat rewrite Z.shiftr_div_pow2 in W0 by lia. repeat rewrite Z.shiftr_div_pow2 in W1 by lia.
    repeat rewrite Z.shiftr_div_pow2 in RR by lia. repeat rewrite Z.shiftr_div_pow2 by lia.
    change (2 ^ 3) with 8 in *.
    split.
    - rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia. rewrite QN.
      unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      split; [clear RL RH B5 B6 B; lia|]. split; [clear RL RH B5 B6 B; lia|].
      intros i Hi.
      match goal with |- context [Mem.wa (?x + i)] =>
        replace (x + i) with (2147450880 + Z.shiftr RLO 3 + (x - (2147450880 + Z.shiftr RLO 3) + i)) by ring end.
      apply W. repeat rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear RL RH B5 B6 B. lia.
    - eapply rng_sub; [exact RR| clear RL RH B5 B6 B; lia| clear RL RH B5 B6 B; lia]. }
  destruct B as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8).
  destruct (K _ _ B1 B4 B5 B6 B7 B8) as [KW KR].
  split.
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win.
    split; [exact AM|]. split; [exact N40|].
    exists (64 * (P / 64)), (64 * ((P + n + 63) / 64)).
    split; [exact B5|]. split; [exact B6|]. split; [exact B2|]. split; [exact B3|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw.
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs. exact KW.
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng. exact KR.
Qed.
