(*                        (            ,                   ; api r2         , ASAN+UBSAN pin                     , lps
           ): D17b/DUAU/Tr2/ShzHeapA.v, the AU KIT port of the 11-15 ASan+UBSan text D17b/Both/DUA/ShzHeapA.v (            unreplayed edition, md5
   75a88ad18fd0fe98a15f453bbeb044a8) by                                          e1 rules (module paths only: D17b/Both -> D17b/DUAU/Tr2,
   AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USp{Frame,Inv} -> DU/Tr2/PSp{Frame,Inv}) + the            kit path rule (Both/DUA/Sp/<kit> ->
   DUAU/Tr2/Sp/<kit>). Image values: see the RETARGET notes below this header (none = the 11-15 values). *)
(*           (ASan line, statement layer, heap side,           ): a slice [P, P + len) of a live heap block [A, A + n)
   (8 | A, any n) satisfies ShadowA's [shz]: the heap instance's per-block fact AsanW.ABase.ablock_shadow gives shadow 0
   for every full granule of the block and n - 8 g for its partial last granule g, if any. This generalises
   DUA.ShzHeap.shz_of_ablock, which needs 8 | n. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Mem Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma shz_of_ablock_any : forall (segs : list Segment) (m : word -> option byte) (A n P len : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_shadow m A n -> 0 <= A -> A + n <= 2^60 -> A mod 8 = 0 ->
  A <= P -> P + len <= A + n -> 0 < len ->
  shz segs m P len.
Proof.
  intros segs m A n P len SB A0 AN AM PA PL L0.
  set (gl := (P + len - 1) / 8 - A / 8).
  set (r := if 8 * gl + 8 <=? n then 0 else n - 8 * gl).
  assert (GL0 : 0 <= gl) by (subst gl; Z.div_mod_to_equations; lia).
  assert (GLn : 8 * gl <= P + len - 1 - A) by (subst gl; Z.div_mod_to_equations; lia).
  exists r. split.
  - unfold shz_last_ok, r. destruct (Z.leb_spec (8 * gl + 8) n) as [H|H]; [left; reflexivity|right].
    split; [lia|]. subst gl. Z.div_mod_to_equations. lia.
  - pose proof (nshz_pos P len ltac:(lia) L0) as Hn.
    unfold u8ro, bytes_at, shz_bytes, shadow_of.
    rewrite <- Nat.sub_1_r.
    rewrite app_length, repeat_length. simpl length.
    assert (NE : Z.of_nat (nshz P len) = (P + len - 1) / 8 - P / 8 + 1)
      by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); reflexivity).
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB.
    split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
    intros i Hi.
    set (g := P / 8 + Z.of_nat i - A / 8).
    assert (G0 : 0 <= g) by (subst g; Z.div_mod_to_equations; lia).
    assert (Gl : g <= gl) by (subst g gl; Z.div_mod_to_equations; lia).
    assert (G1 : 8 * g < n) by lia.
    specialize (SB g G0 G1).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa in SB.
    rewrite Z.shiftr_div_pow2 in SB by lia. change (2 ^ 3) with 8 in SB.
    unfold mrd, wa.
    replace (P / 8 + 2147450880 + Z.of_nat i) with (2147450880 + A / 8 + g) by (subst g; lia).
    rewrite SB.
    destruct (Nat.lt_ge_cases i (nshz P len - 1)) as [Hlt|Hge].
    + rewrite nth_error_app1 by (rewrite repeat_length; exact Hlt).
      rewrite nth_error_repeat by exact Hlt.
      assert (Hg : g + 1 <= gl) by (subst g gl; Z.div_mod_to_equations; lia).
      replace (8 * g + 8 <=? n) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
    + rewrite nth_error_app2 by (rewrite repeat_length; exact Hge).
      rewrite repeat_length.
      assert (E : (i - (nshz P len - 1) = 0)%nat) by lia.
      assert (Hg : g = gl) by (subst g gl; Z.div_mod_to_equations; lia).
      rewrite E, Hg. unfold r. reflexivity.
Qed.
