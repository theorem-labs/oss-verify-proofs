(** * DU/Zc/ZcHwlU: compress2's window fact (HW_PRES,                             ), from efl's relational deflate proof.

    compress2 carries [HWL] (DeflateDeqCore) through its loop: deflate_m keeps it (       's derivation,         efl's
    [DeflateDeqApi.deflate_m_rel] at ds1 = ds2 = s), it gives ZcC2LoopU's [hw_ok] (HWI's first conjunct), and the fresh
    stream of deflateInit2 at Z_DEFAULT_STRATEGY has it (strstart = lookahead = high_water = 0). *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateInv
  DeflateDeq DeflateDeqLz DeflateDeqCore RefDeflateRel DeflateDeqApi DeflInvMain DeflateDeqHarness.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflInitLib.
Local Open Scope Z_scope.

(** DREL is reflexive on a state with DI (the hash-chain part comes from di_hash) *)
Lemma DREL_refl_DI : forall s, DI s -> DREL s s.
Proof.
  intros s [C I]. unfold DREL, DRELh.
  repeat split; try reflexivity; try (intros; reflexivity); try apply agree_refl.
  intros Hl. destruct (di_hash _ _ _ _ I Hl) as [Ins H]. exists Ins. split.
  - exact H.
  - intros p _ _. reflexivity.
Qed.

(** deflate_m keeps HWL *)
Corollary HWL_pres_deflate_m : forall s zc f, 512 <= ds_lit_bufsize s * 4 -> DOK s zc f -> HWL s ->
  HWL (fst (deflate_m s zc f)).
Proof.
  intros s zc f Hp Hd Hh.
  assert (Hdi : DI s) by (destruct Hd as (_ & _ & _ & _ & HDI); exact HDI).
  destruct (deflate_m_rel tfb_safe_holds tfb_room_holds smatch_mid_holds slit_mid_holds stail_mid_holds
              s s zc f Hp Hd (conj (DREL_refl_DI s Hdi) Hh)) as (_ & _ & H).
  exact H.
Qed.

(** HWL gives the window bound the patch-14 guard tests *)
Lemma HWL_hw : forall s, HWL s -> ds_level s <> 0 -> ds_strstart s + ds_lookahead s <= ds_high_water s.
Proof. intros s [[H _] _] _. exact H. Qed.

(** the fresh stream (DeflInitLib's [sLM]) at Z_DEFAULT_STRATEGY has HWL *)
Lemma HWL_LM : forall g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv method,
  HWL (DeflInitLib.sLM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv Z_DEFAULT_STRATEGY method).
Proof.
  intros g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv method.
  pose proof (DeflInitLib.scalars_LM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv Z_DEFAULT_STRATEGY method)
    as (E1 & E2 & _ & _ & E5 & _).
  pose proof (DeflInitLib.sizes_LM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv Z_DEFAULT_STRATEGY method)
    as (_ & _ & _ & _ & _ & _ & E7 & _).
  unfold HWL, HWI, lz_strat. rewrite E1, E2, E5, E7.
  split; [split; [lia| intros _ H; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in H; lia]|].
  intros _. unfold Z_DEFAULT_STRATEGY, Z_HUFFMAN_ONLY, Z_RLE. lia.
Qed.
