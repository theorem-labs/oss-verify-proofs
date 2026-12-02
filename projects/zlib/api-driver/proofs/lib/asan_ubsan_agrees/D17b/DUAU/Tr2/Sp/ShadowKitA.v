(*                        (            ,                   ; api r2         , ASAN+UBSAN pin                     , lps
           ): D17b/DUAU/Tr2/Sp/ShadowKitA.v, the AU KIT port of the 11-15 ASan+UBSan text D17b/Both/DUA/Sp/ShadowKitA.v (            unreplayed edition, md5
   df792bf4593eb30a904fe22576e57b64) by                                          e1 rules (module paths only: D17b/Both -> D17b/DUAU/Tr2,
   AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USp{Frame,Inv} -> DU/Tr2/PSp{Frame,Inv}) + the            kit path rule (Both/DUA/Sp/<kit> ->
   DUAU/Tr2/Sp/<kit>). Image values: see the RETARGET notes below this header (none = the 11-15 values). *)
(* b6 (                ), seat of             ,             the both image's edition of                     (ASan text md5                                 ): only its Require line of ShadowA and ShadowWrA changes (it takes the both layer's Both.DUA path). Comments below are the ASan text's. *)
(*           (ASan arm walks, kit, draft, twin only until it is reviewed): small facts the first ASan arm walk needs on
   top of the frozen layer: an all-zero shadow window restricts to a sub-window; shadow facts survive a frame write
   that misses them; and the and-with--32 alignment of a stack pointer. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Mem Arr Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Bytes Cells Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
Import ListNotations.
Local Open Scope Z_scope.

Lemma land_m32 : forall x, 0 <= x < 2 ^ 64 -> Z.land x 18446744073709551584 = x / 32 * 32.
Proof.
  intros x Hx.
  replace 18446744073709551584 with ((-32) mod 2 ^ 64) by reflexivity.
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Bytes.land_mod_pow2_r by lia.
  replace (-32) with (Z.lnot (Z.ones 5)) by reflexivity.
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

(* sb's stored bytes in the form the walk kit's cell_of_bytes reads ([b]): le1 of a 64-bit constant is its low byte *)
Lemma le1_Z : forall z, le1 (Z_to_bv 64 z) = [Z_to_bv 8 z].
Proof.
  intros z. unfold le1. cbn. f_equal. apply bv_eq.
  rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn.
  Z.div_mod_to_equations. lia.
Qed.

Section WithSegs.
Variable segs : list Segment.

(* an all-zero shadow window restricts to any sub-window *)
Lemma shz0_sub : forall m P len P' len',
  0 <= P -> P <= P' -> 0 < len' -> P' + len' <= P + len -> P + len <= 2 ^ 60 ->
  shz0 segs m P len -> shz0 segs m P' len'.
Proof.
  intros m P len P' len' HP HPP HL' HE HT H.
  unfold shz0, u8ro, bytes_at, shadow_of, nshz in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  rewrite repeat_length in *. destruct H as (H0 & H1 & H).
  split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
  intros i Hi. rewrite nth_error_repeat by exact Hi.
  set (j := (P' / 8 - P / 8 + Z.of_nat i)).
  assert (J0 : 0 <= j) by (subst j; Z.div_mod_to_equations; lia).
  assert (Jl : (Z.to_nat j < Z.to_nat ((P + len - 1) / 8 - P / 8 + 1))%nat) by (subst j; Z.div_mod_to_equations; lia).
  specialize (H (Z.to_nat j) Jl). rewrite nth_error_repeat in H by exact Jl.
  rewrite Z2Nat.id in H by lia. subst j.
  replace (P' / 8 + SHB + Z.of_nat i) with (P / 8 + SHB + (P' / 8 - P / 8 + Z.of_nat i)) by lia. exact H.
Qed.

(* read facts survive a write confined to W when no byte they cover lies in W *)
Lemma bytes_at_munch : forall W m m' A bs,
  bytes_at segs m A bs -> munch W m m' ->
  (forall i, (i < length bs)%nat -> outside W (A + Z.of_nat i)) ->
  bytes_at segs m' A bs.
Proof.
  intros W m m' A bs (H0 & H1 & H) HM HO. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite <- (H i Hi). unfold mrd.
  assert (E : m' (wa (A + Z.of_nat i)) = m (wa (A + Z.of_nat i))).
  { apply HM. rewrite wa_unsigned by lia. apply HO. exact Hi. }
  rewrite E. reflexivity.
Qed.

(* the same across a call whose effect is confined to the ranges F (E1/MemRel.agree_out) *)
Lemma bytes_at_agree : forall F m m' A bs,
  bytes_at segs m A bs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out F m m' ->
  (forall i, (i < length bs)%nat -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F (A + Z.of_nat i)) ->
  bytes_at segs m' A bs.
Proof.
  intros F m m' A bs (H0 & H1 & H) AG HO. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite <- (H i Hi). unfold mrd.
  assert (E : m' (wa (A + Z.of_nat i)) = m (wa (A + Z.of_nat i))).
  { apply AG. rewrite wa_unsigned by lia. apply HO. exact Hi. }
  rewrite E. reflexivity.
Qed.

Lemma wr_at_agree : forall F m m' A n,
  wr_at segs m A n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out F m m' ->
  (forall i, 0 <= i < n -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F (A + i)) ->
  wr_at segs m' A n.
Proof.
  intros F m m' A n (H0 & H1 & H) AG HO. split; [exact H0|]. split; [exact H1|].
  intros i Hi. specialize (H i Hi). unfold wview in *.
  assert (E : m' (wa (A + i)) = m (wa (A + i))).
  { apply AG. rewrite wa_unsigned by lia. apply HO. exact Hi. }
  rewrite E. exact H.
Qed.

Lemma rw_cells_agree : forall F m m' A cs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells segs m A cs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out F m m' ->
  (forall x, A <= x < A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) ->
     ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F x) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells segs m' A cs.
Proof.
  intros F m m' A cs ((WF & BA) & WR) AG HO. split; [split; [exact WF|]|].
  - eapply bytes_at_agree; [exact BA| exact AG|]. intros i Hi.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes_length cs WF) in Hi. apply HO. lia.
  - eapply wr_at_agree; [exact WR| exact AG|]. intros i Hi. apply HO. lia.
Qed.

(* cells survive a run of writes confined to W (Lib/Frame.munch) when they lie outside W *)
Lemma rw_cells_munch : forall W m m' A cs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells segs m A cs -> munch W m m' ->
  (forall x, A <= x < A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) -> outside W x) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells segs m' A cs.
Proof.
  intros W m m' A cs ((WF & BA) & WR) HM HO. split; [split; [exact WF|]|].
  - eapply bytes_at_munch; [exact BA| exact HM|]. intros i Hi.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes_length cs WF) in Hi. apply HO.
    pose proof (proj1 (proj2 BA)) as BL.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes_length cs WF) in BL. lia.
  - destruct WR as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|].
    intros i Hi. specialize (W2 i Hi). unfold wview in *.
    assert (E : m' (wa (A + i)) = m (wa (A + i))).
    { apply HM. rewrite wa_unsigned by lia. apply HO. lia. }
    rewrite E. exact W2.
Qed.

(* writability survives a call that only grows the memory (FrameA's (forall x, m x <> None -> m' x <> None)) *)
Lemma wmono_grow : forall m m', (forall x, m x <> None -> m' x <> None) -> wmono segs m m'.
Proof.
  intros m m' G x H. unfold wview in *.
  destruct (m x) eqn:E.
  - assert (N : m' x <> None) by (apply G; rewrite E; discriminate).
    destruct (m' x); [discriminate| contradiction].
  - destruct (m' x); [discriminate| exact H].
Qed.

(* a writable shadow window restricts to any sub-window *)
Lemma shw_sub : forall m P len P' len',
  0 <= P -> P <= P' -> 0 < len' -> P' + len' <= P + len -> P + len <= 2 ^ 60 ->
  shw segs m P len -> shw segs m P' len'.
Proof.
  intros m P len P' len' HP HPP HL' HE HT H.
  unfold shw, wr_at, shadow_of, nshz in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  destruct H as (H0 & H1 & H).
  rewrite Z2Nat.id in H1, H by (Z.div_mod_to_equations; lia).
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
  split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
  intros i Hi. specialize (H (P' / 8 - P / 8 + i) ltac:(Z.div_mod_to_equations; lia)).
  replace (P' / 8 + SHB + i) with (P / 8 + SHB + (P' / 8 - P / 8 + i)) by lia. exact H.
Qed.

(* two adjacent all-zero shadow windows, split at a granule boundary, make one *)
Lemma shz0_app : forall m P l1 l2,
  0 <= P -> 0 < l1 -> 0 < l2 -> P mod 8 = 0 -> (P + l1) mod 8 = 0 -> P + l1 + l2 <= 2 ^ 60 ->
  shz0 segs m P l1 -> shz0 segs m (P + l1) l2 -> shz0 segs m P (l1 + l2).
Proof.
  intros m P l1 l2 HP H1 H2 HP8 HA HT HA1 HB1.
  unfold shz0, u8ro, bytes_at, shadow_of, nshz in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  rewrite repeat_length in *.
  destruct HA1 as (A0 & A1 & A). destruct HB1 as (B0 & B1 & B).
  split; [lia|]. split; [Z.div_mod_to_equations; lia|].
  intros i Hi. rewrite nth_error_repeat by exact Hi.
  destruct (Nat.lt_ge_cases i (Z.to_nat ((P + l1 - 1) / 8 - P / 8 + 1))) as [L|L].
  - specialize (A i L). rewrite nth_error_repeat in A by exact L. exact A.
  - assert (Jl : (i - Z.to_nat ((P + l1 - 1) / 8 - P / 8 + 1) < Z.to_nat ((P + l1 + l2 - 1) / 8 - (P + l1) / 8 + 1))%nat)
      by (Z.div_mod_to_equations; lia).
    specialize (B _ Jl). rewrite nth_error_repeat in B by exact Jl.
    replace (P / 8 + SHB + Z.of_nat i)
      with ((P + l1) / 8 + SHB + Z.of_nat (i - Z.to_nat ((P + l1 - 1) / 8 - P / 8 + 1))) by (Z.div_mod_to_equations; lia).
    exact B.
Qed.

(* the same for writable shadow *)
Lemma shw_app : forall m P l1 l2,
  0 <= P -> 0 < l1 -> 0 < l2 -> P mod 8 = 0 -> (P + l1) mod 8 = 0 -> P + l1 + l2 <= 2 ^ 60 ->
  shw segs m P l1 -> shw segs m (P + l1) l2 -> shw segs m P (l1 + l2).
Proof.
  intros m P l1 l2 HP H1 H2 HP8 HA HT HA1 HB1.
  unfold shw, wr_at, shadow_of, nshz in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  destruct HA1 as (A0 & A1 & A). destruct HB1 as (B0 & B1 & B).
  rewrite Z2Nat.id in A1, A by (Z.div_mod_to_equations; lia).
  rewrite Z2Nat.id in B1, B by (Z.div_mod_to_equations; lia).
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
  split; [lia|]. split; [Z.div_mod_to_equations; lia|].
  intros i Hi.
  destruct (Z_lt_le_dec i ((P + l1 - 1) / 8 - P / 8 + 1)) as [L|L].
  - apply A. lia.
  - specialize (B (i - ((P + l1 - 1) / 8 - P / 8 + 1)) ltac:(Z.div_mod_to_equations; lia)).
    replace (P / 8 + SHB + i) with ((P + l1) / 8 + SHB + (i - ((P + l1 - 1) / 8 - P / 8 + 1))) by (Z.div_mod_to_equations; lia).
    exact B.
Qed.

End WithSegs.
