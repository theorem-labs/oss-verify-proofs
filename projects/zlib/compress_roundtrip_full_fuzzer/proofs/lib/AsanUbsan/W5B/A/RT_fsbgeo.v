(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): A/RT_fsbgeo.v, from W5A md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(*             ,                   (the RTB lifts: malloc's footprint sets miss the fake-stack grant).  NEW.
   From layout_ok alone: an interval of the primary-region space, of the thread block, or of the stack window above the
   allocation ceiling misses the FSB grant and its shadow, and so does the shadow of an interval of the primary space.
   Then the refill's footprint (rf_post's W_R and the class window refill_revc reveals) as one fsb_miss_pair each, which
   both RTB lifts read (malloc's refill call and free's). *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rfkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fsbmiss.
Import ListNotations.
Open Scope Z_scope.

Section Geo.
Variable L : layoutA.
Hypothesis LO : layout_ok L.
#[local] Notation FSB := (l_FSB L).
#[local] Notation K := kFakeStackSize.
#[local] Notation PRBZ := 0x2000011000.

Lemma fg_facts :
  grant_ok L FSB K /\ FSB mod 4096 = 0 /\ FSB + K <= 2 ^ 47 /\ 0 < FSB
  /\ grant_ok L (l_PRB L) PRBZ /\ apart (l_PRB L) PRBZ FSB K /\ l_PRB L <= l_SB L <= l_PRB L + 2 ^ 16
  /\ grant_ok L (l_T L) 4096 /\ apart (l_T L) 4096 FSB K
  /\ sp_window_lo <= l_sp0 L <= sp_window_hi.
Proof using LO.
  unfold layout_ok in LO.
  destruct LO as (SPW & _ & _ & _ & GPRB & _ & PRBSB & _ & GT & _ & _ & GF & _ & _ & _ & _ & _ & APF & _ & _ & _ & ATF & _).
  unfold kFakeStackSize. pose proof GF as (F0 & F1 & F2 & _).
  unfold l_ACEIL, STACK_WIN, sp_window_lo, sp_window_hi in *.
  split; [exact GF|]. split; [exact F1|]. split; [lia|]. split; [exact F0|].
  split; [exact GPRB|]. split; [exact APF|]. split; [exact PRBSB|]. split; [exact GT|]. split; [exact ATF|]. exact SPW.
Qed.

(** an application-memory interval apart from the grant *)
Lemma fsb_app_ok : forall lo hi W, (hi <= K_LOW_SHADOW_lo \/ K_HIGH_SHADOW_hi <= lo) -> (hi <= FSB \/ FSB + K <= lo) ->
  (* r-cmp at B (       ): the image premise's right arm also misses the bcmp cells (RT_fsbmiss.img_apart) *)
  img_apart lo hi -> fsb_miss_pair L W -> fsb_miss_pair L ((lo, hi) :: W).
Proof using LO.
  intros lo hi W HS HF HD FM. pose proof fg_facts as (_ & F1 & F2 & F0 & _).
  apply fsb_miss_pair_cons; [lia| | exact HD |
    clear - HS; unfold DRV_SH_OVER, DRV_SH_SHORT, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi in *; lia| exact FM].
  unfold shad, SHB, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, kFakeStackSize in *.
  assert (E : (FSB + 11571200) / 8 = FSB / 8 + 1446400).
  { replace (FSB + 11571200) with (1446400 * 8 + FSB) by lia. rewrite Z.div_add_l by lia. lia. }
  assert (D : FSB / 8 + 1446400 <= 2 ^ 44) by (rewrite <- E; apply Z.div_le_upper_bound; lia).
  assert (D0 : 0 <= FSB / 8) by (apply Z.div_pos; lia).
  change (11571200 / 8) with 1446400. lia.
Qed.

(** the shadow of an interval apart from the grant *)
Lemma fsb_shad_ok : forall a b W, 0 <= a -> b <= 2 ^ 47 -> (b <= FSB \/ FSB + K <= a) ->
  (b <= 0x15875 \/ 0x20000 <= a) -> fsb_miss_pair L W -> fsb_miss_pair L ((shad a, shad b) :: W).
Proof using LO.
  intros a b W Ha Hb HF HW FM. pose proof fg_facts as ((_ & _ & _ & GS & _) & F1 & F2 & F0 & _).
  apply fsb_miss_pair_cons; [| | | |exact FM]; unfold shad, SHB, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, kFakeStackSize in *.
  - assert (A0 : 0 <= a / 8) by (apply Z.div_pos; lia).
    assert (B0 : b / 8 <= 2 ^ 44) by (apply Z.div_le_upper_bound; lia).
    destruct GS as [GS|GS]; [left| right]; lia.
  - change (11571200 / 8) with 1446400.
    assert (E : (FSB + 11571200) / 8 = FSB / 8 + 1446400).
    { replace (FSB + 11571200) with (1446400 * 8 + FSB) by lia. rewrite Z.div_add_l by lia. lia. }
    destruct HF as [HF|HF].
    + right. assert (b / 8 <= FSB / 8) by (apply Z.div_le_mono; lia). lia.
    + left. assert ((FSB + 11571200) / 8 <= a / 8) by (apply Z.div_le_mono; lia). lia.
  - (* r6: a shadow interval sits above the driver cells *)
    right. assert (0 <= a / 8) by (apply Z.div_pos; lia). lia.
  - (* r6: and below (b <=        ) or above (        <= a) the two driver shadow windows *)
    unfold DRV_SH_OVER, DRV_SH_SHORT. destruct HW as [HW|HW].
    (*                   (B 1.4, as the ASan a18 edition): b <= S_OVER =        , so b / 8 <= 11022 < 11023 *)
    + left. assert (b / 8 < 11023) by (apply Z.div_lt_upper_bound; lia). lia.
    + right. assert (16384 <= a / 8) by (apply Z.div_le_lower_bound; lia). lia.
Qed.

(** the primary-region space [PRB, PRB + 0x2000011000), which holds every class region and the region infos *)
Lemma fsb_prb : forall lo hi W, l_PRB L <= lo -> hi <= l_PRB L + PRBZ -> fsb_miss_pair L W -> fsb_miss_pair L ((lo, hi) :: W).
Proof using LO.
  intros lo hi W H1 H2 FM. pose proof fg_facts as (_ & _ & _ & _ & (P0 & _ & _ & GS & GG) & AP & _).
  apply fsb_app_ok; [| | |exact FM]; unfold apart in AP; [destruct GS as [GS|GS]; [left| right] | destruct AP as [AP|AP]; [left| right]
    | destruct GG as [GG|GG]; unfold SEGTOP_A in *]; lia.
Qed.

Lemma fsb_prb_shad : forall a b W, l_PRB L <= a -> b <= l_PRB L + PRBZ -> fsb_miss_pair L W -> fsb_miss_pair L ((shad a, shad b) :: W).
Proof using LO.
  intros a b W H1 H2 FM. pose proof fg_facts as (_ & _ & _ & _ & (P0 & _ & P2 & _ & GG) & AP & _).
  unfold l_ACEIL, STACK_WIN in P2. pose proof fg_facts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & SP)).
  unfold sp_window_hi in SP.
  apply fsb_shad_ok; [lia| lia | | right; destruct GG as [GG|GG]; unfold SEGTOP_A in *; lia |exact FM].
  unfold apart in AP. destruct AP as [AP|AP]; [left| right]; lia.
Qed.

(** the thread block [T, T + 4096) *)
Lemma fsb_T : forall lo hi W, l_T L <= lo -> hi <= l_T L + 4096 -> fsb_miss_pair L W -> fsb_miss_pair L ((lo, hi) :: W).
Proof using LO.
  intros lo hi W H1 H2 FM. pose proof fg_facts as (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & GS & GG) & AP & _).
  apply fsb_app_ok; [| | |exact FM]; unfold apart in AP; [destruct GS as [GS|GS]; [left| right] | destruct AP as [AP|AP]; [left| right]
    | destruct GG as [GG|GG]; unfold SEGTOP_A in *]; lia.
Qed.

(** the stack window above the allocation ceiling *)
Lemma fsb_stack : forall lo hi W, l_ACEIL L <= lo -> fsb_miss_pair L W -> fsb_miss_pair L ((lo, hi) :: W).
Proof using LO.
  intros lo hi W H1 FM. pose proof fg_facts as ((_ & _ & GA & _) & _ & _ & _ & _ & _ & _ & _ & _ & (SL & _)).
  apply fsb_app_ok; [| | |exact FM]; unfold l_ACEIL, STACK_WIN, sp_window_lo, K_HIGH_SHADOW_hi, kFakeStackSize in *; lia.
Qed.

(** the static image below SEGTOP_A *)
Lemma fsb_static : forall lo hi W, hi <= SEGTOP_A -> img_apart lo hi ->
  fsb_miss_pair L W -> fsb_miss_pair L ((lo, hi) :: W).
Proof using LO.
  intros lo hi W H1 HD FM. pose proof fg_facts as ((F0 & _ & _ & _ & GG) & _).
  apply fsb_app_ok; [| | exact HD |exact FM]; unfold SEGTOP_A, K_LOW_SHADOW_lo, kFakeStackSize in *; lia.
Qed.

(** the depot's node block and stack store (startup grants 6 and 7, apart from the FSB grant, 5) *)
Lemma fsb_grant_k : forall b n lo hi W, grant_ok L b n -> apart FSB K b n -> b <= lo -> hi <= b + n ->
  fsb_miss_pair L W -> fsb_miss_pair L ((lo, hi) :: W).
Proof using LO.
  intros b n lo hi W (_ & _ & _ & GS & GG) AP H1 H2 FM. unfold apart in AP.
  apply fsb_app_ok; [| | |exact FM]; [destruct GS as [GS|GS]; [left| right] | destruct AP as [AP|AP]; [right| left]
    | destruct GG as [GG|GG]; unfold SEGTOP_A in *]; lia.
Qed.

Lemma fg_dnb_ssb : grant_ok L (l_DNB L) 0x100000 /\ apart FSB K (l_DNB L) 0x100000
  /\ grant_ok L (l_SSB L) 0x800000 /\ apart FSB K (l_SSB L) 0x800000.
Proof using LO.
  pose proof LO as LO'. unfold layout_ok in LO'.
  destruct LO' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GD & GS & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                   & _ & _ & PA).
  split; [exact GD|]. split; [exact (PA 5%nat 6%nat _ _ ltac:(lia) eq_refl eq_refl)|].
  split; [exact GS| exact (PA 5%nat 7%nat _ _ ltac:(lia) eq_refl eq_refl)].
Qed.

(** a fresh grant apart from the FSB grant (a secondary chunk: sgrant_ok + rv_grant_apart), and its shadow *)
Lemma fsb_grant_k' : forall b n lo hi W, grant_ok L b n -> apart b n FSB K -> b <= lo -> hi <= b + n ->
  fsb_miss_pair L W -> fsb_miss_pair L ((lo, hi) :: W).
Proof using LO.
  intros b n lo hi W GB AP H1 H2 FM. apply (fsb_grant_k b n); [exact GB| unfold apart in *; lia| exact H1| exact H2| exact FM].
Qed.

Lemma fsb_grant_shad : forall b n a c W, grant_ok L b n -> apart b n FSB K -> b <= a -> c <= b + n ->
  fsb_miss_pair L W -> fsb_miss_pair L ((shad a, shad c) :: W).
Proof using LO.
  intros b n a c W (G0 & _ & G2 & _ & GG) AP H1 H2 FM. pose proof fg_facts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & SP)).
  unfold l_ACEIL, STACK_WIN, sp_window_hi in *.
  apply fsb_shad_ok; [lia| lia| unfold apart in AP; destruct AP as [AP|AP]; [left| right]; lia|
                      destruct GG as [GG|GG]; [left| right]; unfold SEGTOP_A in *; lia| exact FM].
Qed.

(** the secondary allocator's chunk table [PAB, PAB +         ) (startup grant 1) *)
Lemma fsb_PAB : forall lo hi W, l_PAB L <= lo -> hi <= l_PAB L + 0x800000 -> fsb_miss_pair L W -> fsb_miss_pair L ((lo, hi) :: W).
Proof using LO.
  intros lo hi W H1 H2 FM. pose proof LO as LO'. unfold layout_ok in LO'.
  destruct LO' as (_ & _ & _ & _ & _ & _ & _ & GPAB & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & APABF & _).
  exact (fsb_grant_k' (l_PAB L) 0x800000 lo hi W GPAB APABF H1 H2 FM).
Qed.

(** the keep form as a footprint: the complement of the class-5 box (in the order the layout puts grant and shadow) *)
Lemma keep_to_munch : forall (m m' : word -> option byte), fsb_keep L m m' -> exists W, munch W m m' /\ fsb_box L W.
Proof using LO.
  (* concrete numbers throughout: lia in this file's world refuses a bare constant divided by 8 *)
  intros m m' KP. pose proof fg_facts as ((_ & _ & _ & GS & _) & F1 & F2 & F0 & _).
  unfold kFakeStackSize in F2.
  assert (E : (FSB + 11571200) / 8 = FSB / 8 + 1446400).
  { replace (FSB + 11571200) with (1446400 * 8 + FSB) by lia. rewrite Z.div_add_l by lia. lia. }
  assert (D0 : 0 <= FSB / 8) by (apply Z.div_pos; lia).
  assert (D1 : (FSB + 11571200) / 8 <= 2 ^ 44) by (apply Z.div_le_upper_bound; lia).
  assert (ORD : FSB + 11571200 <= shad FSB \/ shad FSB + 1446400 <= FSB).
  { clear KP. unfold shad, SHB, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, kFakeStackSize in *.
    destruct GS as [GS|GS]; [left| right]; lia. }
  assert (XR : forall x : word, 0 <= bv_unsigned x < 2 ^ 64) by (intros x; exact (bv_unsigned_in_range _ x)).
  clear E D0 D1 GS F1 F2.
  (* r4: the complement of the class-5 box (four intervals; the shadow one above or below the three data ones) *)
  destruct ORD as [O|O].
  - exists [(0, FSB + 40); (FSB + 48, FSB + 35840); (FSB + 36352, FSB + 0x509000); (FSB + 0x609000, shad FSB + 0xa1200);
            (shad FSB + 0xc1200, 2 ^ 64)]. split.
    + intros x Hx. cbn [outside] in Hx. destruct Hx as (X1 & X2 & X3 & X4 & X5 & _). apply KP. apply fsb_cell_box.
      pose proof (XR x) as Rx. clear - X1 X2 X3 X4 X5 O Rx. lia.
    + unfold fsb_box. clear - O F0.
      split; [|split; [|split]]; cbn [disjoint_from]; repeat (split; [lia|]); exact I.
  - exists [(0, shad FSB + 0xa1200); (shad FSB + 0xc1200, FSB + 40); (FSB + 48, FSB + 35840); (FSB + 36352, FSB + 0x509000);
            (FSB + 0x609000, 2 ^ 64)]. split.
    + intros x Hx. cbn [outside] in Hx. destruct Hx as (X1 & X2 & X3 & X4 & X5 & _). apply KP. apply fsb_cell_box.
      pose proof (XR x) as Rx. clear - X1 X2 X3 X4 X5 O Rx. lia.
    + unfold fsb_box. clear - O F0.
      split; [|split; [|split]]; cbn [disjoint_from]; repeat (split; [lia|]); exact I.
Qed.

(** ** the refill's footprint *)

Lemma prb_region : forall c, 0 <= c <= 31 -> l_PRB L <= rb (l_SB L) c /\ rb (l_SB L) c + 2 ^ 32 <= l_PRB L + PRBZ.
Proof using LO. intros c Hc. pose proof fg_facts as (_ & _ & _ & _ & _ & _ & PS & _). unfold rb. lia. Qed.

Lemma fsb_W_R : forall c au usp, 1 <= c <= 31 -> 0 <= au -> l_ACEIL L <= usp - 1024 ->
  fsb_miss_pair L (W_R (l_T L) (l_SB L) c au usp).
Proof using LO.
  intros c au usp Hc Hau Hsp. pose proof (prb_region c ltac:(lia)) as (R1 & R2).
  pose proof fg_facts as (_ & _ & _ & _ & _ & _ & PS & _).
  unfold W_R.
  apply fsb_T; [lia| lia|].
  apply fsb_prb; [unfold rinfo, RIS_of; lia| unfold rinfo, RIS_of; lia|].
  apply fsb_prb; [lia| lia|].
  apply fsb_prb_shad; [lia| lia|].
  apply fsb_stack; [lia|].
  apply fsb_miss_pair_nil.
Qed.

Lemma fsb_rvw : forall c mu, 1 <= c <= 31 -> 0 <= mu ->
  fsb_miss_pair L [(shad (rb (l_SB L) c + mu), shad (rb (l_SB L) c + 2 ^ 32))].
Proof using LO.
  intros c mu Hc Hmu. pose proof (prb_region c ltac:(lia)) as (R1 & R2).
  apply fsb_prb_shad; [lia| lia|]. apply fsb_miss_pair_nil.
Qed.

End Geo.
