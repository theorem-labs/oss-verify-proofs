(* SCRATCH (runs/zero12v-body link 2, job zero12v-body / B142; PLAYBOOK rule 9: not a checked result).
   The Z-level invariant of the ZERO12V loop nest and the soundness of the seeded group conditions:
     geo E       dimensions, stride, linesizes, plane rows inside the plane extents, packet rows inside the packet;
     HG E L x    group head of group x/6 of row L (registers as in ZEng.gh_ov):
                 aYp = Y0 + ls0 L + 2x, aUp = U0 + ls1 L + x, aVp = V0 + ls2 L + x, aE = PKT + (L+1) st (line end),
                 aS = PKT + L st + 16 (x/6), aD = w - x, aD2 = 2 (w - x), aX = x, aL = L;
     kof r       the number of complete packet words a tail group reads (min 4 (r/4)).
   Qgf / Qgt: at a group head the seeded conditions and windows of gf_st (full group) or gt_st (kof rem) (tail group)
   hold.  These are the facts addQ adds (ZCov), stated in the target environment (subst_denot / lsubst_sound). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK1b YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZArithZ ZBr ZEng.
Import ListNotations.
Open Scope Z_scope.

Definition hw2 (w : Z) : Z := 2 * ((w + 1) / 2).
Definition geo (E : env) : Prop :=
  2 <= u E aW <= 2 ^ 21 /\ 1 <= u E aH <= 2 ^ 21 /\ B3 (u E aW) <= u E aST /\ u E aH * u E aST < 2 ^ 31 /\
  2 * u E aW <= u E 85 /\ hw2 (u E aW) <= u E 86 /\ hw2 (u E aW) <= u E 87 /\
  u E 85 < 2 ^ 31 /\ u E 86 < 2 ^ 31 /\ u E 87 < 2 ^ 31 /\
  4096 <= u E AY <= u E 82 /\ u E 82 + u E 85 * (u E aH - 1) + 2 * u E aW <= u E YEND /\
  4096 <= u E AU <= u E 83 /\ u E 83 + u E 86 * (u E aH - 1) + hw2 (u E aW) <= u E UEND /\
  4096 <= u E AV <= u E 84 /\ u E 84 + u E 87 * (u E aH - 1) + hw2 (u E aW) <= u E VEND /\
  4096 <= u E PKT /\ u E PKT + u E aH * u E aST <= u E PEND /\
  u E YEND <= 2 ^ 47 /\ u E UEND <= 2 ^ 47 /\ u E VEND <= 2 ^ 47 /\ u E PEND <= 2 ^ 47.
Definition HG (E : env) (L x : Z) : Prop :=
  geo E /\ 0 <= L < u E aH /\ 0 <= x < u E aW /\ x mod 6 = 0 /\ u E aL = L /\ u E aX = x /\
  u E aD = u E aW - x /\ u E aD2 = 2 * (u E aW - x) /\
  u E aYp = u E 82 + u E 85 * L + 2 * x /\ u E aUp = u E 83 + u E 86 * L + x /\ u E aVp = u E 84 + u E 87 * L + x /\
  u E aE = u E PKT + (L + 1) * u E aST /\ u E aS = u E PKT + L * u E aST + 16 * (x / 6).
Definition kof (r : Z) : nat := Z.to_nat (Z.min 4 (r / 4)).

(* ---------- clean Z facts ---------- *)
Lemma mul_le_h : forall l y h, 0 <= l -> 0 <= y < h -> l * y <= l * (h - 1).
Proof. intros l y h Hl Hy. apply Z.mul_le_mono_nonneg_l; lia. Qed.
Lemma hw2_ge : forall w, 0 <= w -> w <= hw2 w /\ hw2 w <= w + 1.
Proof. intros w Hw. unfold hw2. pose proof (Z.div_mod (w + 1) 2 ltac:(lia)). pose proof (Z.mod_pos_bound (w + 1) 2 ltac:(lia)). lia. Qed.
(* the packet bytes left at a group head are nonnegative; a full group has at least 16 *)
Lemma rem_nonneg : forall w st x, 0 <= x < w -> x mod 6 = 0 -> B3 w <= st -> 16 * (x / 6) <= st.
Proof.
intros w st x Hx Hm Hs. pose proof (Z.div_mod x 6 ltac:(lia)) as D. unfold B3 in Hs.
assert (16 * (x / 6) <= (8 * w) / 3) by (apply Z.div_le_lower_bound; lia). lia.
Qed.
Lemma rem_full : forall w st x, 0 <= x -> x + 6 <= w -> x mod 6 = 0 -> B3 w <= st -> 16 * (x / 6) + 16 <= st.
Proof.
intros w st x Hx Hw Hm Hs. pose proof (Z.div_mod x 6 ltac:(lia)) as D.
apply (full_group w st (x / 6)); [apply Z.div_pos; lia|exact Hs|lia].
Qed.
Lemma kof_spec : forall r, 0 <= r ->
  (kof r = 0%nat \/ kof r = 1%nat \/ kof r = 2%nat \/ kof r = 3%nat \/ kof r = 4%nat) /\
  4 * Z.of_nat (kof r) <= r /\ ((kof r < 4)%nat -> r < 4 * Z.of_nat (kof r) + 4).
Proof.
intros r Hr. unfold kof. pose proof (Z.div_mod r 4 ltac:(lia)). pose proof (Z.mod_pos_bound r 4 ltac:(lia)).
pose proof (Z.div_pos r 4 Hr ltac:(lia)).
destruct (Z.min_spec 4 (r / 4)) as [[M1 M2]|[M1 M2]]; rewrite M2.
- cbn. split; [tauto|]. split; [lia|intros; lia].
- rewrite Z2Nat.id by lia. split; [|split; [lia|intros _; lia]].
  assert (r / 4 = 0 \/ r / 4 = 1 \/ r / 4 = 2 \/ r / 4 = 3 \/ r / 4 = 4) as C by lia.
  destruct C as [C|[C|[C|[C|C]]]]; rewrite C; cbn; tauto.
Qed.

(* ---------- modular denotations ---------- *)
Lemma zc_idem : forall a, zcanon (zcanon a) = zcanon a.
Proof. intros a. unfold zcanon, M64. apply Z.mod_mod. lia. Qed.
Lemma zc_add_l : forall a b, zcanon (zcanon a + b) = zcanon (a + b).
Proof. intros a b. unfold zcanon, M64. apply Zplus_mod_idemp_l. Qed.
Lemma zc_add_r : forall a b, zcanon (a + zcanon b) = zcanon (a + b).
Proof. intros a b. unfold zcanon, M64. apply Zplus_mod_idemp_r. Qed.
Lemma zc_mul_l : forall a b, zcanon (zcanon a * b) = zcanon (a * b).
Proof. intros a b. unfold zcanon, M64. apply Zmult_mod_idemp_l. Qed.
Lemma zc_mul_r : forall a b, zcanon (a * zcanon b) = zcanon (a * b).
Proof. intros a b. unfold zcanon, M64. apply Zmult_mod_idemp_r. Qed.
Lemma zc_s1 : forall a b c, zcanon (zcanon a * b + c) = zcanon (a * b + c).
Proof. intros a b c. unfold zcanon, M64. rewrite (Zplus_mod (_ * b) c), (Zplus_mod (a * b) c), (Zmult_mod_idemp_l a b). reflexivity. Qed.
Lemma zc_s2 : forall a b c, zcanon (a * zcanon b + c) = zcanon (a * b + c).
Proof. intros a b c. unfold zcanon, M64. rewrite (Zplus_mod (a * _) c), (Zplus_mod (a * b) c), (Zmult_mod_idemp_r b a). reflexivity. Qed.
Lemma zc_s3 : forall a b c, zcanon (zcanon a + b + c) = zcanon (a + b + c).
Proof. intros a b c. unfold zcanon, M64. rewrite (Zplus_mod (_ + b) c), (Zplus_mod (a + b) c), (Zplus_mod_idemp_l a b). reflexivity. Qed.
Lemma zc_s4 : forall a b c, zcanon (a + zcanon b + c) = zcanon (a + b + c).
Proof. intros a b c. unfold zcanon, M64. rewrite (Zplus_mod (a + _) c), (Zplus_mod (a + b) c), (Zplus_mod_idemp_r b a). reflexivity. Qed.
Ltac zcs := repeat first [rewrite zc_idem | rewrite zc_s1 | rewrite zc_s2 | rewrite zc_s3 | rewrite zc_s4 | rewrite zc_add_l | rewrite zc_add_r | rewrite zc_mul_l | rewrite zc_mul_r].

Lemma zden_rem : forall E c, zden E (remT c) = zcanon (u E aE - u E aS + c).
Proof.
intros E c. unfold remT. destruct (Z.eqb_spec c 0) as [->|Hc]; cbn [zden];
  unfold zalu64, zmd64; cbn [zalu_raw zmd_raw]; unfold zcanon, M64; clear; lia.
Qed.
Lemma swrap_small64 : forall z, - 2 ^ 63 <= z < 2 ^ 63 -> bv_swrap 64 (zcanon z) = z.
Proof.
intros z Hz. change (bv_swrap 64 (bv_wrap 64 z) = z). rewrite bv_swrap_wrap.
apply bv_swrap_small. unfold bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
replace (2 ^ 64 / 2) with (2 ^ 63) by reflexivity. lia.
Qed.
Lemma sden_rem : forall E c, - 2 ^ 63 <= u E aE - u E aS + c < 2 ^ 63 ->
  bv_signed (sv_denot E (remT c)) = u E aE - u E aS + c.
Proof. intros E c H. rewrite zden_ok, signed_lit, zden_rem, zc_idem. apply swrap_small64. exact H. Qed.
Lemma slt_val : forall a b, - 2 ^ 63 <= a < 2 ^ 63 -> - 2 ^ 63 <= b < 2 ^ 63 ->
  zalu64 ALU_SLT (zcanon a) (zcanon b) = if a <? b then 1 else 0.
Proof.
intros a b Ha Hb. unfold zalu64. cbn [zalu_raw]. rewrite !zc_idem, !swrap_small64 by lia.
destruct (a <? b); reflexivity.
Qed.
Definition b2z (b : bool) : Z := if b then 1 else 0.
Lemma zden_mode : forall E, u E aD < 2 ^ 62 -> - 2 ^ 62 <= u E aE - u E aS < 2 ^ 62 ->
  zden E modeT = Z.lor (b2z (u E aD <? 6)) (b2z (u E aE - u E aS <? 16)).
Proof.
intros E HD HR. pose proof (u_range E aD). unfold modeT. cbn [zden]. rewrite zden_rem.
change (zcanon 6) with (zcanon 6). change (zcanon 16) with (zcanon 16).
rewrite (slt_val (u E aD + 0) 6) by lia. rewrite (slt_val (u E aE - u E aS + 0) 16) by lia.
rewrite !Z.add_0_r. unfold b2z.
destruct (u E aD <? 6); destruct (u E aE - u E aS <? 16); reflexivity.
Qed.
Lemma zden_full : forall E, u E aD < 2 ^ 62 -> zden E fullT = b2z (negb (u E aD <? 6)).
Proof.
intros E HD. pose proof (u_range E aD). unfold fullT. cbn [zden].
rewrite (slt_val (u E aD + 0) 6) by lia. rewrite Z.add_0_r. unfold b2z.
destruct (u E aD <? 6); reflexivity.
Qed.

(* ---------- the conditions ---------- *)
Lemma den_lit : forall E v z, zden E v = z -> sv_denot E v = Z_to_bv 64 z.
Proof. intros E v z H. rewrite zden_ok, H. reflexivity. Qed.
Lemma c_eq0 : forall E v, zden E v = 0 -> acond_ok E (mkAC BC_EQ v (SLit 0)).
Proof. intros E v H. unfold acond_ok. cbn [ac_c ac_a ac_b]. rewrite (den_lit E v 0 H). vm_compute. reflexivity. Qed.
Lemma c_ne0 : forall E v, zden E v = 1 -> acond_ok E (mkAC BC_NE v (SLit 0)).
Proof. intros E v H. unfold acond_ok. cbn [ac_c ac_a ac_b]. rewrite (den_lit E v 1 H). vm_compute. reflexivity. Qed.
Lemma c_rem_ge : forall E c, - 2 ^ 62 <= u E aE - u E aS < 2 ^ 62 -> - 2 ^ 8 <= c <= 0 ->
  4 <= u E aE - u E aS + c -> acond_ok E (mkAC BC_GE (remT c) (SLit 4)).
Proof.
intros E c HR Hc H. unfold acond_ok. cbn [ac_c ac_a ac_b branch_taken]. unfold bv_lts.
apply negb_true_iff, Z.ltb_ge. rewrite sden_rem by lia. cbn [sv_denot]. rewrite signed_lit.
change (bv_swrap 64 (zcanon 4)) with 4. lia.
Qed.
Lemma c_rem_lt : forall E c, - 2 ^ 62 <= u E aE - u E aS < 2 ^ 62 -> - 2 ^ 8 <= c <= 0 ->
  u E aE - u E aS + c < 4 -> acond_ok E (mkAC BC_LT (remT c) (SLit 4)).
Proof.
intros E c HR Hc H. unfold acond_ok. cbn [ac_c ac_a ac_b branch_taken]. unfold bv_lts.
apply Z.ltb_lt. rewrite sden_rem by lia. cbn [sv_denot]. rewrite signed_lit.
change (bv_swrap 64 (zcanon 4)) with 4. lia.
Qed.

Lemma lf1 : forall E a b c d, u E a + c <= u E b + d -> lden E ([a], c) <= lden E ([b], d).
Proof. intros E a b c d H. unfold lden, asum, uat. cbn [fst snd]. fold (u E a) (u E b). lia. Qed.

Lemma HG_ranges : forall E L x, HG E L x ->
  u E aD < 2 ^ 62 /\ - 2 ^ 62 <= u E aE - u E aS < 2 ^ 62 /\ 16 * (x / 6) <= u E aST /\
  u E aE - u E aS = u E aST - 16 * (x / 6) /\ u E PKT + (L + 1) * u E aST <= u E PEND.
Proof.
intros E L x (G & HL & Hx & Hm & _ & _ & HD & _ & _ & _ & _ & HE & HS). pose proof G as G'. unfold geo in G'.
destruct G' as (G1 & G2 & G3 & G4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G17 & G18 & _ & _ & _ & G22).
pose proof (rem_nonneg (u E aW) (u E aST) x Hx Hm G3) as R. pose proof (u_range E aST).
assert (M : (L + 1) * u E aST <= u E aH * u E aST) by (apply Z.mul_le_mono_nonneg_r; lia).
assert (M0 : 0 <= L * u E aST) by (apply Z.mul_nonneg_nonneg; lia).
split; [lia|]. split; [rewrite HE, HS; nia|]. split; [exact R|]. split; [rewrite HE, HS; ring|]. lia.
Qed.

Lemma Qgf : forall E L x, HG E L x -> x + 6 <= u E aW -> conds_ok E gf_conds /\ lfacts_ok E g_le.
Proof.
intros E L x HI Hw. pose proof (HG_ranges E L x HI) as (RD & RR & R16 & RE & RP).
pose proof HI as (G & HL & Hx & Hm & _ & _ & HD & _ & HY & HU & HV & HE & HS). pose proof G as G'. unfold geo in G'.
destruct G' as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & G16 & G17 & G18 & G19 & G20 & G21 & G22).
pose proof (rem_full (u E aW) (u E aST) x ltac:(lia) Hw Hm G3) as F.
pose proof (hw2_ge (u E aW) ltac:(lia)) as HW.
pose proof (mul_le_h (u E 85) L (u E aH) ltac:(pose proof (u_range E 85); lia) HL).
pose proof (mul_le_h (u E 86) L (u E aH) ltac:(pose proof (u_range E 86); lia) HL).
pose proof (mul_le_h (u E 87) L (u E aH) ltac:(pose proof (u_range E 87); lia) HL).
assert (M0 : 0 <= L * u E aST) by (apply Z.mul_nonneg_nonneg; pose proof (u_range E aST); lia).
assert (N5 : 0 <= u E 85 * L) by (apply Z.mul_nonneg_nonneg; pose proof (u_range E 85); lia).
assert (N6 : 0 <= u E 86 * L) by (apply Z.mul_nonneg_nonneg; pose proof (u_range E 86); lia).
assert (N7 : 0 <= u E 87 * L) by (apply Z.mul_nonneg_nonneg; pose proof (u_range E 87); lia).
pose proof (Z.div_pos x 6 ltac:(lia) ltac:(lia)) as X6.
split.
- unfold gf_conds. cbn [conds_ok].
  split; [apply c_eq0; rewrite zden_mode by lia; replace (u E aD <? 6) with false by (symmetry; apply Z.ltb_ge; lia);
          replace (u E aE - u E aS <? 16) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity|].
  split; [apply c_rem_ge; lia|]. split; [apply c_rem_ge; lia|]. split; [apply c_rem_ge; lia|]. split; [apply c_rem_ge; lia|].
  split; [|exact I]. apply c_ne0. rewrite zden_full by lia. replace (u E aD <? 6) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
- unfold g_le, lfacts_ok. repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; apply lf1; lia.
Qed.

Lemma Qgt : forall E L x, HG E L x -> u E aW < x + 6 ->
  conds_ok E (gt_conds (kof (u E aE - u E aS))) /\ lfacts_ok E (gt_le (kof (u E aE - u E aS))).
Proof.
intros E L x HI Hw. pose proof (HG_ranges E L x HI) as (RD & RR & R16 & RE & RP).
pose proof HI as (G & HL & Hx & Hm & _ & _ & HD & _ & HY & HU & HV & HE & HS).
assert (M0 : 0 <= L * u E aST) by (apply Z.mul_nonneg_nonneg; pose proof (u_range E aST); lia).
pose proof (Z.div_pos x 6 ltac:(lia) ltac:(lia)) as X6.
destruct (kof_spec (u E aE - u E aS) ltac:(lia)) as (K & K1 & K2).
set (k := kof (u E aE - u E aS)) in *.
assert (MD : zden E modeT = 1).
{ rewrite zden_mode by lia. replace (u E aD <? 6) with true by (symmetry; apply Z.ltb_lt; lia). destruct (u E aE - u E aS <? 16); reflexivity. }
assert (FD : zden E fullT = 0).
{ rewrite zden_full by lia. replace (u E aD <? 6) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
split.
- destruct K as [K|[K|[K|[K|K]]]]; rewrite K in K1, K2 |- *; cbn [gt_conds seq map app Nat.ltb Nat.leb conds_ok Z.of_nat] in K1, K2 |- *;
    (split; [apply c_ne0; exact MD|]); (split; [apply c_eq0; exact FD|]);
    repeat match goal with
    | |- True => exact I
    | |- _ /\ _ => split
    | |- acond_ok _ (mkAC BC_GE _ _) => apply c_rem_ge; lia
    | |- acond_ok _ (mkAC BC_LT _ _) => apply c_rem_lt; [lia|lia|]; specialize (K2 ltac:(lia)); lia
    end.
- unfold gt_le, lfacts_ok. repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; apply lf1; lia.
Qed.
