(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA ShadowWrA LayoutA ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpPresSAU ShadowKitA.
Import ListNotations. Open Scope Z_scope. Unset Lia Cache.
Local Notation mem := (word -> option byte).
Lemma shz0_join3_xSA : forall W (m m' : mem) S1 TOP A k,
  0 < k -> k mod 8 = 0 -> S1 mod 8 = 0 -> A mod 8 = 0 -> k < A -> A <= S1 -> S1 < TOP -> TOP <= 2^47 ->
  shz0 psegsAUS m (S1 - A) A -> shz0 psegsAUS m S1 (TOP - S1) -> munch W m m' ->
  disjoint_from W (shadow_of (S1 - A)) (Z.of_nat (nshz (S1 - A) (A - k))) ->
  disjoint_from W (shadow_of S1) (Z.of_nat (nshz S1 (TOP - S1))) ->
  shz0 psegsAUS m' (S1 - k) k -> shz0 psegsAUS m' (S1 - A) (A + (TOP - S1)).
Proof.
  intros W m m' S1 TOP A k K0 K8 S8 A8 KA AS LT T47 Z0 ZF MU DJ1 DJ2 Z1.
  assert (P1 : shz0 psegsAUS m' (S1 - A) (A - k)).
  { eapply shz0_munchA; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub; [| | | | | exact Z0]| exact MU| exact DJ1]; lia. }
  assert (P3 : shz0 psegsAUS m' S1 (TOP - S1)) by (eapply shz0_munchA; [exact ZF| exact MU| exact DJ2]).
  assert (P12 : shz0 psegsAUS m' (S1 - A) ((A - k) + k)).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_app;
      [lia| lia| lia| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia| lia| exact P1|].
    replace (S1 - A + (A - k)) with (S1 - k) by lia. exact Z1. }
  assert (E : shz0 psegsAUS m' (S1 - A) (((A - k) + k) + (TOP - S1))).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_app;
      [lia| lia| lia| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia| lia| exact P12|].
    replace (S1 - A + (A - k + k)) with S1 by lia. exact P3. }
  replace (A - k + k + (TOP - S1)) with (A + (TOP - S1)) in E by lia. exact E.
Qed.
Section Part. Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Local Notation AHEAPa := (AMalloc_iface.AHEAP AI).
Local Notation asan_win := Callee6a.asan_win.
Local Notation HB p A n := (ABase.mkABlock (ABase.ABHeap p) A n).
  Lemma shz_blkU : forall L RNG st LB m p A k P len, AHEAPa L RNG st LB m -> In (HB p A k) LB ->
    A <= P -> P + len <= A + k -> 0 < len -> shz psegsAUS m P len.
  Proof.
    intros L RNG st LB m p A k P len HA IN H1 H2 H5.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA IN)
      as (_ & (BK & BN0 & BT & BM) & _ & _ & SB & _).
    pose proof (@ATOP_hi rc) as AH.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in BK.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShzHeapA.shz_of_ablock_any psegsAUS m A k P len SB);
      [lia| unfold ATOP_MAX in *; lia| Z.div_mod_to_equations; lia| exact H1| exact H2| exact H5].
  Qed.

  Lemma asan_win_blkU : forall L RNG st LB m p A k P len, AHEAPa L RNG st LB m -> In (HB p A k) LB ->
    A <= P -> P + len <= A + k -> 0 <= len -> asan_win m P len.
  Proof.
    intros L RNG st LB m p A k P len HA IN H1 H2 H3.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA IN)
      as ((N1 & N2) & (BK & BN0 & BT & BM) & _ & _ & _ & _ & _ & (RLO & RHI & RL0 & RH0 & RLA & RHA & RRW & WRW)).
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX in *.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win.
    split; [unfold amem_rng, SHB, HIGHMEM_LO; unfold ATOP_MAX, ATOP_MIN in *; lia|].
    split; [lia|]. exists RLO, RHI. split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
    split; [lia|]. split; [lia|]. unfold shw. change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS.
    replace (shadow_of RLO) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad RLO)
      by (unfold shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, SHB; lia).
    replace (Z.of_nat (nshz RLO (RHI - RLO))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (RHI - RLO)); [exact WRW|].
    unfold nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
  Qed.

End Part.
