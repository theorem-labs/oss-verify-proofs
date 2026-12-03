(*      (                             ): the 11-15 hex spelling of the ASan layout constants (0x7fff7000, 0x7fff8000, 0x10007fff8000, 0x7fffffffffff, 0x1e00010000, 0x101010101010101,         ) is restored where my retarget map had rewritten it as decimal (                against the       source); the terms are unchanged; non-addresses keep their form with             rows where addr-audit asks. *)
(*                        (api r2         , ASAN+UBSAN pin                     , lps         ):                              ,                
   11-15 ASan+UBSan text D17b/Both/AsanW/AFpZone.v (            unreplayed edition, md5                                 ) by                    e1: module paths
   only (D17b/Both -> D17b/DUAU/Tr2, AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USpFrame, USpInv -> DU/Tr2/PSpFrame, PSpInv). Image values: see
   the RETARGET notes below this header (none yet = the 11-15 values). *)
(*         (the release path,                     ;          's design,                               item 3; r0 NEW):
   the footprint relation an afree gives, and so every post above one. A recycle hands a secondary chunk's shadow back
   (W8's madvise, AFpKeep), so afree_post can no longer promise fp_le. It promises [fpk L RNG RNG']: every footprint
   range apart from the shadow of the zone a secondary chunk can occupy (AHeapP.sec_wf1's ablk and sec_clear, restated
   here below AHeapP as sec_zone) is kept.
   - fp_le gives it (fpk_of_le); it composes (fpk_trans, fpk_le_l / _r); a range apart from the zone survives it
     (rng_fpk).
   - Inside the allocator a release keeps exactly what lies apart from the recycled chunks' shadows (AFpKeep.fp_keep W);
     fpk_of_keep turns that into fpk once every interval of W is a zone chunk's shadow (zone_W).
   - What a caller carries is apart from the zone by numbers: client memory (ablk) lies below LowShadow or above
     HighShadow (zapart_ablk), the stack and its shadow above ATOP's shadow (zapart_hi), the image and its shadow below
     AIMG_HI's (zapart_low), the fake stack's shadow by sec_clear's al_fake clause (zapart_fake). The shadow of a heap
     block still in the list comes back from AHEAP at the new footprint (AMalloc_iface.AI_block).
   r1: sec_zone drops r0's `0 <= ms` (no lemma reads it; sec_wf1 does not state it); NEW zapart_sclr, zapart_hm,
   zapart_img and the tactic zap. *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ALayout. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AFpKeep.
Import ListNotations.
Open Scope Z_scope.

Section AFpZone. Context {rc : runConstT}.

(** where a secondary chunk [mb, mb + ms) can be: AHeapP.sec_wf1's ablk and sec_clear *)
Definition sec_zone (L : alayout) (mb ms : Z) : Prop :=
  ablk mb (mb + ms)
  /\ (mb + ms <= al_t L \/ al_t L + 4096 <= mb) /\ (mb + ms <= al_ctx L \/ al_ctx L + 65536 <= mb)
  /\ (mb + ms <= al_res L \/ al_res L + 137439023104 <= mb)
  /\ (mb + ms <= al_ptr_array L \/ al_ptr_array L + 8388608 <= mb)
  /\ (mb + ms <= al_nodes L \/ al_nodes L + 1048576 <= mb) /\ (mb + ms <= al_store L \/ al_store L + 8388608 <= mb)
  /\ (mb + ms <= al_fake L \/ al_fake L + 11571200 <= mb) /\ (mb + ms <= al_dtls L \/ al_dtls L + 4096 <= mb).

(** [lo, lo + n) lies apart from the shadow of every chunk the zone allows *)
Definition zapart (L : alayout) (lo n : Z) : Prop :=
  forall mb ms, sec_zone L mb ms -> lo + n <= shad mb \/ shad mb + shlen ms <= lo.

(** the release relation: every footprint range apart from the zone's shadow is kept *)
Definition fpk (L : alayout) (R R' : footprint) : Prop :=
  forall b (j : nat), R b j -> zapart L b (Z.of_nat j) -> R' b j.

Lemma fpk_of_le : forall L R R', fp_le R R' -> fpk L R R'.
Proof. intros L R R' H b j Hb _. exact (H b j Hb). Qed.

Lemma fpk_refl : forall L R, fpk L R R.
Proof. intros L R b j Hb _. exact Hb. Qed.

Lemma fpk_trans : forall L R R' R'', fpk L R R' -> fpk L R' R'' -> fpk L R R''.
Proof. intros L R R' R'' H1 H2 b j Hb Ha. apply H2; [apply H1|]; assumption. Qed.

Lemma fpk_le_l : forall L R R' R'', fp_le R R' -> fpk L R' R'' -> fpk L R R''.
Proof. intros L R R' R'' H1 H2 b j Hb Ha. apply H2; [apply H1, Hb| exact Ha]. Qed.

Lemma fpk_le_r : forall L R R' R'', fpk L R R' -> fp_le R' R'' -> fpk L R R''.
Proof. intros L R R' R'' H1 H2 b j Hb Ha. apply H2, H1; assumption. Qed.

Lemma zapart_sub : forall L lo n lo' n', zapart L lo n -> lo <= lo' -> lo' + n' <= lo + n -> zapart L lo' n'.
Proof. intros L lo n lo' n' Z H1 H2 mb ms S. destruct (Z mb ms S); lia. Qed.

(** a footprint range apart from the zone survives *)
Lemma rng_fpk : forall L R R' lo n, fpk L R R' -> rng R lo n -> zapart L lo n -> rng R' lo n.
Proof.
  intros L R R' lo n H (A & B & HR) Z. split; [exact A|]. split; [exact B|].
  intros b j Hb Hj. apply H; [apply HR; assumption|]. eapply zapart_sub; [exact Z| lia| lia].
Qed.

(** the allocator's exact form: every interval of W is a zone chunk's shadow *)
Definition zone_W (L : alayout) (W : list (Z * Z)) : Prop :=
  Forall (fun iv => exists mb ms, sec_zone L mb ms /\ iv = (shad mb, shad mb + shlen ms)) W.

Lemma zone_W_nil : forall L, zone_W L [].
Proof. intros L. constructor. Qed.

Lemma zone_W_app : forall L W1 W2, zone_W L W1 -> zone_W L W2 -> zone_W L (W1 ++ W2).
Proof. intros L W1 W2 H1 H2. unfold zone_W. rewrite Forall_app. split; assumption. Qed.

Lemma zone_W_one : forall L mb ms, sec_zone L mb ms -> zone_W L [(shad mb, shad mb + shlen ms)].
Proof. intros L mb ms S. constructor; [exists mb, ms; split; [exact S| reflexivity]| constructor]. Qed.

Lemma fpk_of_keep : forall L W R R', zone_W L W -> fp_keep W R R' -> fpk L R R'.
Proof.
  intros L W R R' ZW K b j Hb Ha. apply K; [exact Hb|]. unfold apart, zone_W in *. rewrite Forall_forall in ZW |- *.
  intros iv Hiv. destruct (ZW iv Hiv) as (mb & ms & S & ->). cbn [fst snd]. destruct (Ha mb ms S); lia.
Qed.

(** ** the zone's numbers *)
Lemma shr3_mono : forall x y, x <= y -> Z.shiftr x 3 <= Z.shiftr y 3.
Proof. intros x y H. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. Qed.

Lemma shr3_add : forall x y, Z.shiftr x 3 + Z.shiftr y 3 <= Z.shiftr (x + y) 3.
Proof. intros x y. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. Qed.

(** a chunk's shadow ends at most at its end's shadow *)
Lemma shad_end_le : forall mb ms, shad mb + shlen ms <= shad (mb + ms).
Proof. intros mb ms. unfold shad, shlen. pose proof (shr3_add mb ms). lia. Qed.

Lemma zone_lo : forall L mb ms, sec_zone L mb ms -> AIMG_HI <= mb.
Proof. intros L mb ms (B & _). unfold ablk, AIMG_HI, KLS in *. lia. Qed.

Lemma zone_hi : forall L mb ms, sec_zone L mb ms -> mb + ms <= ATOP.
Proof. intros L mb ms (B & _). pose proof (@ATOP_lo rc). unfold ablk, AIMG_HI, KLS in B. lia. Qed.

(** below AIMG_HI's shadow: LowMem, the image and the image's shadow *)
Lemma zapart_low : forall L lo n, lo + n <= shad AIMG_HI -> zapart L lo n.
Proof.
  intros L lo n H mb ms S. left. pose proof (zone_lo L mb ms S) as Z. pose proof (shr3_mono _ _ Z). unfold shad in *. lia.
Qed.

(** above ATOP's shadow: HighMem, the stack and the stack's shadow *)
Lemma zapart_hi : forall L lo n, shad ATOP <= lo -> zapart L lo n.
Proof.
  intros L lo n H mb ms S. right. pose proof (zone_hi L mb ms S) as Z. pose proof (shr3_mono _ _ Z).
  pose proof (shad_end_le mb ms). unfold shad in *. lia.
Qed.

Lemma shad_atop_lt : shad ATOP < 0x10007fff8000 /\ shad ATOP <= ATOP.
Proof.
  pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc). unfold shad, ASHOFF.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Lemma zapart_atop : forall L lo n, ATOP <= lo -> zapart L lo n.
Proof. intros L lo n H. apply zapart_hi. pose proof shad_atop_lt. lia. Qed.

(** HighMem (the primary space, the batches) *)
Lemma zapart_hm : forall L lo n, 0x10007fff8000 <= lo -> zapart L lo n.
Proof. intros L lo n H. apply zapart_hi. pose proof shad_atop_lt. lia. Qed.

(** the image (below AIMG_HI) *)
Lemma zapart_img : forall L lo n, lo + n <= AIMG_HI -> zapart L lo n.
Proof.
  intros L lo n H. apply zapart_low. unfold shad, ASHOFF, AIMG_HI in *. rewrite Z.shiftr_div_pow2 by lia.
  change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

(** client memory (ablk) *)
Lemma zapart_ablk : forall L lo n, ablk lo (lo + n) -> zapart L lo n.
Proof.
  intros L lo n B. pose proof shad_atop_lt as [H1 _]. unfold ablk, KLS, AIMG_HI in B. destruct B as [[B1 B2]|[B1 B2]].
  - apply zapart_low. unfold shad, ASHOFF, AIMG_HI. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    Z.div_mod_to_equations. lia.
  - apply zapart_hi. lia.
Qed.

(** a range clear of the shadow gap (ABase.sclr: LowMem or HighMem) *)
Lemma zapart_sclr : forall L lo n, sclr lo n -> zapart L lo n.
Proof.
  intros L lo n S. pose proof shad_atop_lt as [H1 _]. unfold sclr, KLS in S. destruct S as [S|S].
  - apply zapart_low. unfold shad, ASHOFF, AIMG_HI. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    Z.div_mod_to_equations. lia.
  - apply zapart_hi. lia.
Qed.

(** a range between two shadows, when no zone chunk meets [x, y) *)
Lemma zapart_shad : forall L lo n x y,
  (forall mb ms, sec_zone L mb ms -> y <= mb \/ mb + ms <= x) -> shad x <= lo -> lo + n <= shad y -> zapart L lo n.
Proof.
  intros L lo n x y C H1 H2 mb ms S. destruct (C mb ms S) as [A|A].
  - left. pose proof (shr3_mono _ _ A). unfold shad in *. lia.
  - right. pose proof (shr3_mono _ _ A). pose proof (shad_end_le mb ms). unfold shad in *. lia.
Qed.

(** the fake stack's shadow (sec_clear's al_fake clause) and the dtls page's *)
Lemma zapart_fake : forall L lo n,
  shad (al_fake L) <= lo -> lo + n <= shad (al_fake L + 11571200) -> zapart L lo n.
Proof.
  intros L lo n. apply zapart_shad. intros mb ms (_ & _ & _ & _ & _ & _ & _ & F & _). lia.
Qed.

Lemma zapart_dtls : forall L lo n,
  shad (al_dtls L) <= lo -> lo + n <= shad (al_dtls L + 4096) -> zapart L lo n.
Proof.
  intros L lo n. apply zapart_shad. intros mb ms (_ & _ & _ & _ & _ & _ & _ & _ & D). lia.
Qed.

End AFpZone.

(** a carried range is zone-apart by numbers: the stack (above ATOP), HighMem, the image, or below AIMG_HI's shadow *)
Ltac zap :=
  first [ apply zapart_atop; lia
        | apply zapart_hm; lia
        | apply zapart_img; unfold AIMG_HI; lia
        | apply zapart_low; lia ].
