(*            (shared C5               , rules                ):                           ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* I6AF (       ,           ): sub-ranges of the footprint facts inflate_table's composition (I6AF/It6a_26) hands to
   its walks and callees: inside the fake region and its shadow (AFake_iface.afake_rng), inside the callees' stack and
   its shadow, and __asan_memset's window shadow (CalleeF6a.win_shad_rng). *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
Local Open Scope Z_scope.

Lemma shad_div : forall a, AsanEmbed.shad a = a / 2 ^ 3 + 2147450880.
Proof. intros a. unfold AsanEmbed.shad, AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia. lia. Qed.

Section Sub.
  Variable RNG : footprint.

  (** inside the fake region *)
  Lemma fk_in : forall L a n, AFake_iface.afake_rng L RNG -> ABase.al_fake L <= a ->
    a + n <= ABase.al_fake L + AFake_iface.FAKESZ -> rng RNG a n.
  Proof. intros L a n (A & _ & _) H1 H2. apply (rng_sub RNG _ _ _ _ A); lia. Qed.

  (** inside the fake region's shadow: k shadow bytes from an 8-aligned P *)
  Lemma fk_sh : forall L P k, AFake_iface.afake_rng L RNG -> 0 <= ABase.al_fake L -> ABase.al_fake L <= P ->
    P + 8 * k <= ABase.al_fake L + AFake_iface.FAKESZ -> 0 <= k ->
    rng RNG (P / 2 ^ 3 + 2147450880) k.
  Proof.
    intros L P k (_ & B & _) H0 H1 H2 Hk. rewrite shad_div in B. unfold AsanEmbed.shlen in B.
    rewrite Z.shiftr_div_pow2 in B by lia. unfold AFake_iface.FAKESZ in *.
    apply (rng_sub RNG _ _ _ _ B); Z.div_mod_to_equations; lia.
  Qed.

  (** inside a window [lo, lo + len), and its shadow given as (lo / 8 + SHB, len / 8) *)
  Lemma win_in : forall lo len a n, rng RNG lo len -> lo <= a -> a + n <= lo + len -> rng RNG a n.
  Proof. intros lo len a n H H1 H2. apply (rng_sub RNG _ _ _ _ H); lia. Qed.

  Lemma win_sh : forall lo len P k, rng RNG (lo / 2 ^ 3 + 2147450880) (len / 8) -> 0 <= lo -> lo mod 8 = 0 ->
    len mod 8 = 0 -> lo <= P -> P + 8 * k <= lo + len -> 0 <= k ->
    rng RNG (P / 2 ^ 3 + 2147450880) k.
  Proof. intros lo len P k H H0 H1 H2 H3 H4 Hk. apply (rng_sub RNG _ _ _ _ H); Z.div_mod_to_equations; lia. Qed.

  (** __asan_memset's window shadow, for a range whose 64-aligned hull lies in a shadowed window *)
  Lemma win_shad_of : forall lo len P n, rng RNG (lo / 2 ^ 3 + 2147450880) (len / 8) -> 0 <= lo -> lo mod 8 = 0 ->
    len mod 8 = 0 -> lo <= 64 * (P / 64) -> 64 * ((P + n + 63) / 64) <= lo + len ->
    CalleeF6a.win_shad_rng RNG P n.
  Proof.
    intros lo len P n H H0 H1 H2 H3 H4. unfold CalleeF6a.win_shad_rng. rewrite !shad_div.
    apply (rng_sub RNG _ _ _ _ H); Z.div_mod_to_equations; lia.
  Qed.

  (** afake_rng's shadow conjunct in the division form *)
  Lemma fk_shwin : forall L, AFake_iface.afake_rng L RNG ->
    rng RNG (ABase.al_fake L / 2 ^ 3 + 2147450880) (AFake_iface.FAKESZ / 8).
  Proof.
    intros L (_ & B & _). rewrite shad_div in B. unfold AsanEmbed.shlen in B.
    rewrite Z.shiftr_div_pow2 in B by lia. exact B.
  Qed.

  Lemma al_fake_mod : forall L, ABase.al_fake L mod 64 = 0.
  Proof. intros L. unfold ABase.al_fake. rewrite <- Z.mul_mod_idemp_l by lia. reflexivity. Qed.
End Sub.
