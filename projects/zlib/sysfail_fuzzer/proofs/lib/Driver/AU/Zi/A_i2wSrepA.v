(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShzArithA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Lemma blk_winA : forall (RNG : footprint) (m : mem) (P n RLO RHI : Z),
  RLO mod 4096 = 0 -> RHI mod 4096 = 0 -> 0 <= P -> RLO <= P -> P + n + 64 <= RHI -> 0 < n -> n <= 2 ^ 40 ->
  amem_rng P (n + 8) ->
  rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad RLO)
          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (RHI - RLO)) ->
  wr_at psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad RLO)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (RHI - RLO)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m P n
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG P n.
Proof.
  intros RNG m P n RLO RHI RL RH R0 RP PH N0 N40 AM RR WR.

  assert (B : forall lo64 hi64, lo64 = 64 * (P / 64) -> hi64 = 64 * ((P + n + 63) / 64) ->
              RLO <= lo64 /\ lo64 <= P /\ P + n <= hi64 /\ hi64 <= RHI /\ lo64 mod 64 = 0 /\ hi64 mod 64 = 0
              /\ lo64 < hi64 /\ 0 <= lo64).
  { intros lo64 hi64 -> ->. Z.div_mod_to_equations. lia. }
  specialize (B _ _ eq_refl eq_refl).

  assert (K : forall lo64 hi64,
            RLO <= lo64 -> hi64 <= RHI -> lo64 mod 64 = 0 -> hi64 mod 64 = 0 -> lo64 < hi64 -> 0 <= lo64 ->
            wr_at psegsAUS m (shadow_of lo64) (Z.of_nat (nshz lo64 (hi64 - lo64)))
            /\ rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad lo64)
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad hi64
                        - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad lo64)).
  { intros lo64 hi64 B1 B4 B5 B6 B7 B8.
    assert (QL : lo64 = 8 * (lo64 / 8)) by (clear - B5; Z.div_mod_to_equations; lia).
    assert (QH : hi64 = 8 * (hi64 / 8)) by (clear - B6; Z.div_mod_to_equations; lia).
    assert (QR : RLO = 8 * (RLO / 8)) by (clear - RL; Z.div_mod_to_equations; lia).
    assert (QD : RHI - RLO = 8 * ((RHI - RLO) / 8)) by (clear - RL RH; Z.div_mod_to_equations; lia).
    assert (QN : (lo64 + (hi64 - lo64) - 1) / 8 = hi64 / 8 - 1) by (clear - B6; Z.div_mod_to_equations; lia).
    destruct WR as (W0 & W1 & W).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in W0, W1, W, RR |- *.
    repeat rewrite Z.shiftr_div_pow2 in W0 by lia. repeat rewrite Z.shiftr_div_pow2 in W1 by lia.
    repeat rewrite Z.shiftr_div_pow2 in RR by lia. repeat rewrite Z.shiftr_div_pow2 by lia.
    change (2 ^ 3) with 8 in *.
    split.
    - rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.nshz_val by lia. rewrite QN.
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
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win.
    split; [exact AM|]. split; [exact N40|].
    exists (64 * (P / 64)), (64 * ((P + n + 63) / 64)).
    split; [exact B5|]. split; [exact B6|]. split; [exact B2|]. split; [exact B3|].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowWrA.shw.
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS. exact KW.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng. exact KR.
Qed.
