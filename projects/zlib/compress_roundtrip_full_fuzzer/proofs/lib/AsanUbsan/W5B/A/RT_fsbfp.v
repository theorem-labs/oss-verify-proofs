(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): A/RT_fsbfp.v, from W5A md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(*             ,                   (the RTB malloc lift, the sec front).  NEW.
   r2 (fp-r6): the reveal's footprint W_rev and the shadow-page lemma, MOVED here from RT_fsbsec (which sits above
   RT_malsec_B) so that RT_malsec_pre can use them: bp_pre's record picks for bpre's mA the memory AFTER the secondary
   mmap's zeroing and reveal, so the front's footprint (RT_malsec_pre.bp_fpR) carries the grant [P, P + smsz n) and
   W_rev besides the two stack frames.  r1's bp_fp (two stack frames only, to a memory the record never uses) is
   dropped. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_sec_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_malsec_rev.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fsbmiss.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fsbgeo.
Import ListNotations.
Open Scope Z_scope.

(** ** the reveal's footprint W_rev (the chunk's shadow, and up to two shadow PAGES at its ends), in the box form:
    a page next to the grant's shadow may graze the shadow's first or last page, never the box inside it *)

Lemma pg_dn_bounds : forall x, 0 <= x -> x - 4095 <= pg_dn x <= x.
Proof.
  intros x Hx. unfold pg_dn. pose proof (Z.div_mod x 4096 ltac:(lia)) as D. pose proof (Z.mod_pos_bound x 4096 ltac:(lia)) as M.
  remember (x / 4096) as q eqn:Eq. remember (x mod 4096) as r eqn:Er. clear Eq Er. lia.
Qed.

Lemma pg_dn_ge_SHB : forall x, SHB <= x -> SHB <= pg_dn x.
Proof.
  intros x Hx. unfold pg_dn, SHB in *. pose proof (Z.div_mod x 4096 ltac:(lia)) as D.
  pose proof (Z.mod_pos_bound x 4096 ltac:(lia)) as M.
  remember (x / 4096) as q eqn:Eq. remember (x mod 4096) as r eqn:Er. clear Eq Er. lia.
Qed.

Lemma fsb_page : forall L q, layout_ok L -> SHB <= q -> q + 4096 <= 2 ^ 44 + SHB ->
  (q + 4096 <= shad (l_FSB L) + 0xa1200 \/ shad (l_FSB L) + 0xc1200 <= q) -> DRV_SH_SHORT + 5 <= q ->
  fsb_miss L [(q, q + 4096)].
Proof.
  intros L q LO H1 H2 H3 H4. pose proof (fg_facts L LO) as ((_ & _ & _ & GS & _) & _ & F2 & F0 & _).
  unfold kFakeStackSize, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SHB in *.
  split.
  { unfold fsb_box. cbn [disjoint_from].
    split; [split; [|exact I]|]. { destruct GS as [GS|GS]; lia. }
    split; [split; [|exact I]|]. { destruct GS as [GS|GS]; lia. }
    split; [split; [|exact I]|]. { destruct GS as [GS|GS]; lia. }
    split; [|exact I]. destruct H3 as [H3|H3]; lia. }
  (* r6: a heap shadow page is above the driver cells and above both shadow windows *)
  apply drv_miss_cons; [right; lia| right; exact H4| exact drv_miss_nil].
Qed.

Lemma fsb_W_rev : forall Σ P n, layout_ok (lay Σ) -> grant_ok (lay Σ) P (smsz n) ->
  apart P (smsz n) (l_FSB (lay Σ)) kFakeStackSize -> 0 < smsz n -> SEGTOP_A <= P -> fsb_miss (lay Σ) (W_rev Σ P n).
Proof.
  intros Σ P n LO GP AP Hm PSG. set (L := lay Σ) in *.
  assert (PS8 : 785920 <= P / 8) by (apply Z.div_le_lower_bound; unfold SEGTOP_A in PSG; lia).
  pose proof (fg_facts L LO) as ((_ & F1 & _ & _ & _) & _ & F2 & F0 & (_ & SP)).
  pose proof GP as (P0 & PM & P2 & _).
  unfold l_ACEIL, STACK_WIN, sp_window_hi, kFakeStackSize in *.
  (* the shadows, as numbers over P / 8 and FSB / 8 *)
  assert (EF : shad (l_FSB L + 11571200) = shad (l_FSB L) + 1446400).
  { unfold shad. replace (l_FSB L + 11571200) with (1446400 * 8 + l_FSB L) by lia. rewrite Z.div_add_l by lia. lia. }
  assert (SM : shad P <= shad (P + smsz n)) by (unfold shad; apply Z.add_le_mono_r, Z.div_le_mono; lia).
  assert (SB0 : SHB <= shad P) by (unfold shad; pose proof (Z.div_pos P 8 ltac:(lia) ltac:(lia)); lia).
  assert (ST : shad (P + smsz n) <= 2 ^ 44 - 2 ^ 20 + SHB).
  { unfold shad. apply Z.add_le_mono_r. apply Z.div_le_upper_bound; lia. }
  assert (APS : shad (P + smsz n) <= shad (l_FSB L) \/ shad (l_FSB L) + 1446400 <= shad P).
  { unfold apart in AP. destruct AP as [AP|AP]; [left| right].
    - unfold shad. apply Z.add_le_mono_r, Z.div_le_mono; lia.
    - rewrite <- EF. unfold shad. apply Z.add_le_mono_r, Z.div_le_mono; lia. }
  assert (SP0 : SHB + 785920 <= shad P) by (unfold shad; lia).
  unfold W_rev. apply fsb_miss_app; [|apply fsb_miss_app].
  - apply fsb_miss_of_pair. apply (fsb_grant_shad L LO _ _ _ _ _ GP AP); [lia| lia| apply fsb_miss_pair_nil].
  - destruct (page_allowedb (rtA_allow Σ) (Z_to_bv 64 (p_first P))); [apply fsb_miss_nil|].
    unfold p_first. pose proof (pg_dn_bounds (shad P) ltac:(unfold SHB in SB0; lia)) as (D1 & D2).
    pose proof (pg_dn_ge_SHB (shad P) SB0) as D3.
    apply (fsb_page L _ LO D3); [lia| destruct APS as [A|A]; [left| right]; lia| unfold DRV_SH_SHORT, SHB in *; lia].
  - destruct (page_allowedb (rtA_allow Σ) (Z_to_bv 64 (p_last P n))); [apply fsb_miss_nil|].
    unfold p_last. pose proof (pg_dn_bounds (shad (P + smsz n) - 1) ltac:(unfold SHB in SB0; lia)) as (D1 & D2).
    assert (SB1 : SHB <= shad (P + smsz n) - 1).
    { unfold shad.
      assert (P4 : 4096 <= P).
      { pose proof PM as PM'. apply Z.mod_divide in PM'; [|discriminate]. destruct PM' as [k Hk]. clear - Hk P0. lia. }
      assert (H8 : 8 <= P + smsz n) by (clear - P4 Hm; lia).
      assert (H1 : 1 <= (P + smsz n) / 8) by (apply Z.div_le_lower_bound; [reflexivity| clear - H8; lia]).
      clear - H1; lia. }
    pose proof (pg_dn_ge_SHB _ SB1) as D3.
    apply (fsb_page L _ LO D3); [lia| destruct APS as [A|A]; [left| right]; lia| unfold DRV_SH_SHORT, SHB in *; lia].
Qed.
