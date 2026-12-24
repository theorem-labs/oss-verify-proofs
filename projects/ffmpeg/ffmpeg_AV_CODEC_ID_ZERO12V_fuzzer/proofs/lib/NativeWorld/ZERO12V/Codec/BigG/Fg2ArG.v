(* SPDX-License-Identifier: MIT *)
(** Fg2ArG (agent G, 2026-11-20): the values of fuzz_get_buffer2's computed terms and its branch facts for pix_fmt 47
    (YUV422P16, three planes), for EVERY frame width w and height h in [1, 2^24].  Port of the QOI root's
    Qoi/QoiFg2Ar.v (one RGB24 / RGBA plane); changes: the terms are ZERO12V's ([Exp.Fg2EngG]: FFALIGN(w, 16),
    FFALIGN(h, 32), the chroma width AV_CEIL_RSHIFT(w', 1), linesizes 2 w' and w', three planes), 15 branch facts
    instead of 8.  Pure arithmetic over [ZdenW.zdenw]; no image, no address.  (The ZERO12V root checked the
    corresponding facts by enumerating the aligned widths up to 16,384, [FlN] / [FpsN]; here they are proved for all
    widths.)  Lesson kept from QOI: one-step [zdenw] rewrites ([zw]), never [cbn [zdenw]] in kernel-checked goals. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Y216NestArith.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Fg2EngG.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import ZdenW.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require GbArith.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BigG Require Import GbArithN.
Import ListNotations.
Open Scope Z_scope.

Lemma sw32_small : forall z, - 2 ^ 31 <= z < 2 ^ 31 -> bv_swrap 32 z = z.
Proof. intros z Hz. apply bv_swrap_small. change (bv_half_modulus 32) with (2 ^ 31). lia. Qed.
Lemma sw64_small : forall z, - 2 ^ 63 <= z < 2 ^ 63 -> bv_swrap 64 z = z.
Proof. intros z Hz. apply bv_swrap_small. change (bv_half_modulus 64) with (2 ^ 63). lia. Qed.
Lemma zc_sm : forall z, 0 <= z < 2 ^ 64 -> zcanon z = z.
Proof. intros z Hz. unfold zcanon, M64. apply Z.mod_small. exact Hz. Qed.
Lemma zc_neg : forall z, - 2 ^ 64 <= z < 0 -> zcanon z = 2 ^ 64 + z.
Proof. intros z Hz. unfold zcanon, M64. rewrite <- (Z.mod_unique z (2 ^ 64) (-1) (2 ^ 64 + z)) by lia. reflexivity. Qed.

(** one-step unfoldings of [zdenw] *)
Lemma zw_lit : forall E z, zdenw E (SLit z) = zcanon z. Proof. reflexivity. Qed.
Lemma zw_off : forall E n z, zdenw E (SOff n z) = zcanon (u E n + z). Proof. reflexivity. Qed.
Lemma zw_alu : forall E op a b, zdenw E (SAlu op a b) = zalu64 op (zdenw E a) (zdenw E b). Proof. reflexivity. Qed.
Lemma zw_aluw : forall E op a b, zdenw E (SAluw op a b) = zalu32 op (zdenw E a) (zdenw E b). Proof. reflexivity. Qed.
Lemma zw_md : forall E op a b, zdenw E (SMd op a b) = zmd64 op (zdenw E a) (zdenw E b). Proof. reflexivity. Qed.
Lemma zw_mdw : forall E op a b, zdenw E (SMdw op a b) = zmd32 op (zdenw E a) (zdenw E b). Proof. reflexivity. Qed.
Lemma zw_ext : forall E sg w a, zdenw E (SExt sg w a) = zext_low sg w (zdenw E a). Proof. reflexivity. Qed.

(** FFALIGN as the 64-bit mask *)
Lemma land_mk : forall x k, 0 <= x < 2 ^ 64 -> 0 <= k <= 64 -> Z.land x (Z.land (- 2 ^ k) (Z.ones 64)) = x / 2 ^ k * 2 ^ k.
Proof.
intros x k Hx Hk. rewrite Z.land_assoc, Z.land_ones by lia. rewrite land_pow2 by lia.
apply Z.mod_small. pose proof (Z.div_mod x (2 ^ k) ltac:(apply Z.pow_nonzero; lia)). pose proof (Z.mod_pos_bound x (2 ^ k) ltac:(apply Z.pow_pos_nonneg; lia)).
assert (0 <= x / 2 ^ k) by (apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia]). nia.
Qed.
Lemma and_val : forall a k x, 0 <= x < 2 ^ 64 -> 0 <= k <= 64 -> a = Z.land (- 2 ^ k) (Z.ones 64) ->
  zalu64 ALU_AND x a = x / 2 ^ k * 2 ^ k.
Proof.
intros a k x Hx Hk Ha. unfold zalu64, zalu_raw. rewrite (zc_sm x) by lia.
assert (Ra : 0 <= a < 2 ^ 64) by (rewrite Ha, Z.land_ones by lia; apply Z.mod_pos_bound; lia).
rewrite (zc_sm a) by lia. rewrite Ha, land_mk by lia. apply zc_sm.
assert (0 <= x / 2 ^ k) by (apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia]).
pose proof (Z.mul_div_le x (2 ^ k) ltac:(apply Z.pow_pos_nonneg; lia)). split; [|lia].
apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia].
Qed.

Lemma aw_val : forall E w, u E 202 = w -> 1 <= w <= 2 ^ 24 -> zdenw E aw_t = GbArith.aw w.
Proof.
intros E w Hu Hw. unfold aw_t. rewrite zw_alu, zw_off, zw_lit, Hu. rewrite (zc_sm (w + 15)) by lia.
rewrite (and_val _ 4 (w + 15)) by (try lia; vm_compute; reflexivity).
unfold GbArith.aw, GbArith.ffalign. replace (w + 16 - 1) with (w + 15) by ring. reflexivity.
Qed.
Lemma ah_val : forall E h, u E 203 = h -> 1 <= h <= 2 ^ 24 -> zdenw E ah_t = GbArith.ah h.
Proof.
intros E h Hu Hh. unfold ah_t. rewrite zw_alu, zw_off, zw_lit, Hu. rewrite (zc_sm (h + 31)) by lia.
rewrite (and_val _ 5 (h + 31)) by (try lia; vm_compute; reflexivity).
unfold GbArith.ah, GbArith.ffalign. replace (h + 32 - 1) with (h + 31) by ring. reflexivity.
Qed.
Lemma add0_val : forall E t x, zdenw E t = x -> 0 <= x < 2 ^ 64 -> zdenw E (SAlu ALU_ADD t (SLit 0)) = x.
Proof. intros E t x Ht Hx. rewrite zw_alu, Ht, zw_lit. change (zcanon 0) with 0. rewrite zalu_add by lia. rewrite Z.add_0_r. apply zc_sm. exact Hx. Qed.

(** the range facts of the aligned dimensions *)
Lemma aw_rng : forall w, 1 <= w <= 2 ^ 24 -> 16 <= GbArith.aw w <= 2 ^ 24 + 15 /\ GbArith.aw w mod 16 = 0.
Proof. intros w Hw. change (GbArith.aw w) with (GbArithN.aw w). destruct (aw_facts_n w ltac:(lia)) as (A1 & A2 & A3). split; [lia | exact A2]. Qed.
Lemma ah_rng : forall h, 1 <= h <= 2 ^ 24 -> 32 <= GbArith.ah h <= 2 ^ 24 + 31.
Proof. intros h Hh. change (GbArith.ah h) with (GbArithN.ah h). destruct (ah_facts_n h ltac:(lia)) as (A1 & A2). lia. Qed.

(** 0 - (x >> s) (32-bit arithmetic shift of 0 - x) for 1 <= x < 2^31 *)
Lemma sra_val : forall E t x s, zdenw E t = x -> 1 <= x < 2 ^ 31 -> 0 <= s < 31 ->
  zdenw E (SAluw ALU_SRA (SAlu ALU_SUB (SLit 0) t) (SLit s)) = zcanon ((- x) / 2 ^ s).
Proof.
intros E t x s Ht Hx Hs. rewrite zw_aluw, zw_alu, zw_lit, zw_lit, Ht. rewrite (zc_sm s) by lia. change (zcanon 0) with 0.
assert (A1 : zalu64 ALU_SUB 0 x = 2 ^ 64 - x).
{ unfold zalu64, zalu_raw. rewrite (zc_sm x) by lia. change (zcanon 0) with 0. rewrite zc_neg by lia. lia. }
rewrite A1. unfold zalu32, zalu_raw, zu32, M32.
rewrite <- (Z.mod_unique (2 ^ 64 - x) (2 ^ 32) (2 ^ 32 - 1) (2 ^ 32 - x)) by lia.
rewrite (Z.mod_small s) by lia. replace (Z.land s 31) with s by (change 31 with (Z.ones 5); rewrite Z.land_ones by lia; rewrite Z.mod_small by lia; reflexivity).
assert (E2 : bv_swrap 32 (2 ^ 32 - x) = - x).
{ unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  rewrite <- (Z.mod_unique (2 ^ 32 - x + 2 ^ 31) (2 ^ 32) 1 (2 ^ 31 - x)) by lia. lia. }
rewrite E2, Z.shiftr_div_pow2 by lia.
assert (Q : - 2 ^ 31 <= - x / 2 ^ s <= 0).
{ split; [apply Z.div_le_lower_bound; [apply Z.pow_pos_nonneg; lia|]; assert (0 < 2 ^ s) by (apply Z.pow_pos_nonneg; lia); nia|].
  apply Z.div_le_upper_bound; [apply Z.pow_pos_nonneg; lia | lia]. }
rewrite sw32_small by lia. reflexivity.
Qed.
Lemma nsx_val : forall E t x s, zdenw E t = x -> 1 <= x < 2 ^ 31 -> 0 <= s < 31 ->
  zdenw E (SAlu ALU_SUB (SLit 0) (SAluw ALU_SRA (SAlu ALU_SUB (SLit 0) t) (SLit s))) = - ((- x) / 2 ^ s).
Proof.
intros E t x s Ht Hx Hs. rewrite zw_alu, (sra_val E t x s Ht Hx Hs), zw_lit. change (zcanon 0) with 0.
assert (Q : - 2 ^ 31 <= - x / 2 ^ s <= 0).
{ split; [apply Z.div_le_lower_bound; [apply Z.pow_pos_nonneg; lia|]; assert (0 < 2 ^ s) by (apply Z.pow_pos_nonneg; lia); nia|].
  apply Z.div_le_upper_bound; [apply Z.pow_pos_nonneg; lia | lia]. }
set (q := - x / 2 ^ s) in *. clearbody q. unfold zalu64, zalu_raw. change (zcanon 0) with 0.
destruct (Z.eq_dec q 0) as [->|Hq]; [reflexivity|].
rewrite (zc_neg q) by lia. rewrite (zc_sm (2 ^ 64 + q)) by lia. rewrite zc_neg by lia. lia.
Qed.
Lemma half16 : forall a, a mod 16 = 0 -> - ((- a) / 2 ^ 1) = a / 2 /\ - ((- a) / 2 ^ 0) = a.
Proof.
intros a Ha. apply Z.mod_divide in Ha as [q ->]; [|lia]. change (2 ^ 1) with 2. change (2 ^ 0) with 1.
replace (- (q * 16)) with ((- (8 * q)) * 2) by ring. rewrite !Z.div_mul by lia. rewrite Z.div_1_r.
replace (q * 16) with ((8 * q) * 2) by ring. rewrite Z.div_mul by lia. lia.
Qed.

Section W.
Variables (E : env) (w h : Z).
Hypothesis Hu : u E 202 = w.
Hypothesis Hv : u E 203 = h.
Hypothesis Hw : 1 <= w <= 2 ^ 24.
Hypothesis Hh : 1 <= h <= 2 ^ 24.

Lemma awz_val : zdenw E (SAlu ALU_ADD aw_t (SLit 0)) = GbArith.aw w.
Proof. pose proof (aw_rng w Hw). apply add0_val; [exact (aw_val E w Hu Hw) | lia]. Qed.
Lemma ahz_val : zdenw E (SAlu ALU_ADD ah_t (SLit 0)) = GbArith.ah h.
Proof. pose proof (ah_rng h Hh). apply add0_val; [exact (ah_val E h Hv Hh) | lia]. Qed.
Lemma nws0_val : zdenw E (nws 0) = GbArith.aw w.
Proof.
destruct (aw_rng w Hw) as [R M]. unfold nws. rewrite (nsx_val E _ (GbArith.aw w) 0 awz_val ltac:(lia) ltac:(lia)).
exact (proj2 (half16 _ M)).
Qed.
Lemma nws1_val : zdenw E (nws 1) = GbArith.aw w / 2.
Proof.
destruct (aw_rng w Hw) as [R M]. unfold nws. rewrite (nsx_val E _ (GbArith.aw w) 1 awz_val ltac:(lia) ltac:(lia)).
exact (proj1 (half16 _ M)).
Qed.
Lemma nh0_val : zdenw E nh0 = GbArith.ah h.
Proof.
pose proof (ah_rng h Hh) as R. unfold nh0. rewrite (nsx_val E _ (GbArith.ah h) 0 ahz_val ltac:(lia) ltac:(lia)).
change (2 ^ 0) with 1. rewrite Z.div_1_r. lia.
Qed.

(** the chroma / luma widths v_s = w' / 2^s *)
Definition vs (s : Z) : Z := if Z.eqb s 0 then GbArith.aw w else GbArith.aw w / 2.
Lemma vs_val : forall s, s = 0 \/ s = 1 -> zdenw E (nws s) = vs s.
Proof. intros s [-> | ->]; unfold vs; cbn [Z.eqb]; [exact nws0_val | exact nws1_val]. Qed.
Lemma vs_rng : forall s, s = 0 \/ s = 1 -> 8 <= vs s <= 2 ^ 24 + 15 /\ vs s mod 8 = 0.
Proof.
intros s Hs. destruct (aw_rng w Hw) as [R M]. apply Z.mod_divide in M as [q Hq]; [|lia].
destruct Hs as [-> | ->]; unfold vs; cbn [Z.eqb]; rewrite Hq.
- split; [lia|]. replace (q * 16) with ((2 * q) * 8) by ring. apply Z.mod_mul. lia.
- replace (q * 16) with ((8 * q) * 2) by ring. rewrite Z.div_mul by lia. split; [lia|]. replace (8 * q) with (q * 8) by ring. apply Z.mod_mul. lia.
Qed.
Lemma mws_val : forall k s, 0 <= k <= 2 -> (s = 0 \/ s = 1) -> zdenw E (mws k s) = k * vs s.
Proof.
intros k s Hk Hs. pose proof (vs_rng s Hs) as [R _]. unfold mws. rewrite zw_mdw, zw_lit, (vs_val s Hs). rewrite (zc_sm k) by lia.
unfold zmd32, zmd_raw, zu32, M32. rewrite (Z.mod_small k), (Z.mod_small (vs s)) by lia.
rewrite sw32_small by nia. apply zc_sm. nia.
Qed.
Lemma ext_val : forall v x, zdenw E v = x -> 0 <= x < 2 ^ 31 -> zdenw E (SExt true 32 v) = x.
Proof.
intros v x Hv' Hx. rewrite zw_ext, Hv'. unfold zext_low. rewrite (zc_sm x) by lia.
change (2 ^ Z.of_N 32) with (2 ^ 32). rewrite (Z.mod_small x) by lia. rewrite sw32_small by lia. apply zc_sm. lia.
Qed.
Lemma lts_val : forall s, s = 0 \/ s = 1 -> zdenw E (lts s) = 2 * vs s.
Proof.
intros s Hs. pose proof (vs_rng s Hs) as [R M]. unfold lts. rewrite zw_alu, zw_aluw, zw_alu, zw_lit, zw_lit, zw_lit.
rewrite (ext_val _ (2 * vs s) (mws_val 2 s ltac:(lia) Hs) ltac:(lia)).
rewrite (zc_sm 8) by lia. rewrite zalu_add by lia. rewrite (zc_sm (2 * vs s + 8)) by lia.
change (zcanon (-1)) with (2 ^ 64 - 1).
assert (A : zalu32 ALU_ADD (2 * vs s + 8) (2 ^ 64 - 1) = 2 * vs s + 7).
{ unfold zalu32, zalu_raw, zu32, M32. rewrite (Z.mod_small (2 * vs s + 8)) by lia. change ((2 ^ 64 - 1) mod 2 ^ 32) with (2 ^ 32 - 1).
  unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  rewrite <- (Z.mod_unique (2 * vs s + 8 + (2 ^ 32 - 1) + 2 ^ 31) (2 ^ 32) 1 (2 * vs s + 7 + 2 ^ 31)) by lia.
  rewrite zc_sm by lia. lia. }
rewrite A. rewrite (and_val _ 3 (2 * vs s + 7)) by (try lia; vm_compute; reflexivity).
apply Z.mod_divide in M as [q Hq]; [|lia]. rewrite Hq. change (2 ^ 3) with 8.
replace (2 * (q * 8) + 7) with (7 + (2 * q) * 8) by ring. rewrite Z.div_add by lia. rewrite Z.div_small by lia. ring.
Qed.

Lemma ls0_v : 2 * vs 0 = GbArith.ls0 w.
Proof. unfold vs; cbn [Z.eqb]. symmetry. exact (ls0_eq_n w ltac:(lia)). Qed.
Lemma ls12_v : 2 * vs 1 = GbArith.ls12 w.
Proof.
unfold vs; cbn [Z.eqb]. destruct (aw_rng w Hw) as [_ M]. apply Z.mod_divide in M as [q Hq]; [|lia].
change (GbArith.ls12 w) with (GbArithN.ls12 w). rewrite (ls12_eq_n w ltac:(lia)). unfold GbArithN.aw. change (GbArithN.ffalign w 16) with (GbArith.aw w).
rewrite Hq. replace (q * 16) with ((8 * q) * 2) by ring. rewrite Z.div_mul by lia. ring.
Qed.
Lemma lts0_val : zdenw E (lts 0) = GbArith.ls0 w.
Proof. rewrite (lts_val 0 ltac:(lia)). exact ls0_v. Qed.
Lemma lts1_val : zdenw E (lts 1) = GbArith.ls12 w.
Proof. rewrite (lts_val 1 ltac:(lia)). exact ls12_v. Qed.

Lemma dims_rng : 16 <= GbArith.aw w <= 2 ^ 24 + 15 /\ 32 <= GbArith.ah h <= 2 ^ 24 + 31 /\
  GbArith.ls0 w = 2 * GbArith.aw w /\ GbArith.ls12 w = GbArith.aw w.
Proof.
destruct (aw_rng w Hw) as [R _]. pose proof (ah_rng h Hh). split; [exact R|]. split; [lia|].
split; [rewrite <- ls0_v; unfold vs; reflexivity|]. rewrite <- ls12_v. unfold vs. cbn [Z.eqb].
destruct (aw_rng w Hw) as [_ M]. apply Z.mod_divide in M as [q Hq]; [|lia]. rewrite Hq. replace (q * 16) with ((8 * q) * 2) by ring. rewrite Z.div_mul by lia. ring.
Qed.

(** the sizes av_buffer_allocz is called with *)
Definition size0_t : sv := SMd M_MUL (lts 0) (SAlu ALU_ADD ah_t (SLit 0)).
Definition size1_t : sv := SMd M_MUL (lts 1) nh0.
Lemma size0_val : zdenw E size0_t = GbArith.sz0 w h.
Proof.
destruct dims_rng as (R1 & R2 & R3 & R4). unfold size0_t. rewrite zw_md, lts0_val, ahz_val. unfold GbArith.sz0.
rewrite zmd_mul by nia. apply zc_sm. nia.
Qed.
Lemma size1_val : zdenw E size1_t = GbArith.sz12 w h.
Proof.
destruct dims_rng as (R1 & R2 & R3 & R4). unfold size1_t. rewrite zw_md, lts1_val, nh0_val. unfold GbArith.sz12.
rewrite zmd_mul by nia. apply zc_sm. nia.
Qed.
Lemma t_ap_val : forall al, u E 204 = al -> sv_denot E t_ap = Z_to_bv 64 ((al + GbArith.pixels w h) mod 2 ^ 64).
Proof.
intros al Ha. pose proof (u_range E 204) as UR. rewrite Ha in UR. destruct dims_rng as (R1 & R2 & R3 & R4).
rewrite zdenw_ok. f_equal. unfold t_ap. rewrite zw_alu, zw_md, zw_off, (ah_val E h Hv Hh), (aw_val E w Hu Hw). rewrite Z.add_0_r, Ha.
rewrite zmd_mul by nia. rewrite (zc_sm (GbArith.ah h * GbArith.aw w)) by nia. rewrite (zc_sm al) by lia. rewrite zalu_add by nia.
unfold GbArith.pixels. unfold zcanon, M64. f_equal. ring.
Qed.

(** the branch facts hold *)
Lemma sgn_lit : forall z, 0 <= z < 2 ^ 63 -> bv_signed (Z_to_bv 64 z) = z.
Proof. intros z Hz. rewrite signed_lit, zc_sm by lia. apply sw64_small. lia. Qed.
Lemma uns_lit : forall z, 0 <= z < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 z) = z.
Proof. intros z Hz. rewrite unsigned_lit. apply zc_sm. exact Hz. Qed.
Lemma div_val : forall s, s = 0 \/ s = 1 -> zdenw E (SMdw M_DIV (SLit IMX) (nws s)) = (2 ^ 31 - 1) / vs s.
Proof.
intros s Hs. pose proof (vs_rng s Hs) as [R _]. rewrite zw_mdw, zw_lit, (vs_val s Hs).
unfold zmd32, zmd_raw, zu32, M32. change (zcanon IMX mod 2 ^ 32) with (2 ^ 31 - 1). rewrite (Z.mod_small (vs s)) by lia.
destruct (Z.eqb_spec (vs s) 0) as [E0|_]; [lia|].
rewrite (sw32_small (2 ^ 31 - 1)), (sw32_small (vs s)) by lia. rewrite Z.quot_div_nonneg by lia.
assert (Q : 0 <= (2 ^ 31 - 1) / vs s <= 2 ^ 31 - 1) by (split; [apply Z.div_pos; lia | apply Z.div_le_upper_bound; nia]).
rewrite sw32_small by lia. apply zc_sm. lia.
Qed.
Lemma mulhu0 : forall a b, 0 <= a < 2 ^ 64 -> 0 <= b < 2 ^ 64 -> a * b < 2 ^ 64 -> zmd64 M_MULHU a b = 0.
Proof.
intros a b Ha Hb Hab. unfold zmd64, zmd_raw.
rewrite (zc_sm a), (zc_sm b) by lia. rewrite Z.shiftr_div_pow2 by lia. change (Z.of_N 64) with 64.
rewrite Z.div_small by nia. reflexivity.
Qed.

Lemma fs_conds_ok : conds_ok E fs_conds.
Proof.
destruct dims_rng as (R1 & R2 & R3 & R4).
pose proof (vs_rng 0 ltac:(lia)) as [V0 _]. pose proof (vs_rng 1 ltac:(lia)) as [V1 _].
assert (Ev0 : vs 0 = GbArith.aw w) by reflexivity.
assert (Ev1 : vs 1 = GbArith.aw w / 2) by reflexivity.
assert (DV0 : 2 <= (2 ^ 31 - 1) / vs 0) by (apply Z.div_le_lower_bound; lia).
assert (DV1 : 2 <= (2 ^ 31 - 1) / vs 1) by (apply Z.div_le_lower_bound; lia).
assert (DU0 : (2 ^ 31 - 1) / vs 0 <= 2 ^ 31 - 1) by (apply Z.div_le_upper_bound; nia).
assert (DU1 : (2 ^ 31 - 1) / vs 1 <= 2 ^ 31 - 1) by (apply Z.div_le_upper_bound; nia).
pose proof (div_val 0 ltac:(lia)) as D0. pose proof (div_val 1 ltac:(lia)) as D1.
pose proof (mws_val 0 0 ltac:(lia) ltac:(lia)) as M00. pose proof (mws_val 2 0 ltac:(lia) ltac:(lia)) as M20.
pose proof (mws_val 2 1 ltac:(lia) ltac:(lia)) as M21.
assert (X00 : zdenw E (SExt true 32 (mws 0 0)) = 0) by (apply ext_val; [rewrite M00; ring | lia]).
assert (X20 : zdenw E (SExt true 32 (mws 2 0)) = 2 * vs 0) by (apply ext_val; [exact M20 | lia]).
assert (X21 : zdenw E (SExt true 32 (mws 2 1)) = 2 * vs 1) by (apply ext_val; [exact M21 | lia]).
assert (S0 : zdenw E (SAluw ALU_SRA (SAlu ALU_SUB (SLit 0) (SAlu ALU_ADD aw_t (SLit 0))) (SLit 0)) = zcanon (- GbArith.aw w / 2 ^ 0))
  by (apply sra_val; [exact awz_val | lia | lia]).
assert (S1 : zdenw E (SAluw ALU_SRA (SAlu ALU_SUB (SLit 0) (SAlu ALU_ADD aw_t (SLit 0))) (SLit 1)) = zcanon (- GbArith.aw w / 2 ^ 1))
  by (apply sra_val; [exact awz_val | lia | lia]).
change (2 ^ 0) with 1 in S0. rewrite Z.div_1_r in S0. rewrite zc_neg in S0 by lia. change (2 ^ 1) with 2 in S1.
assert (Q1 : - 2 ^ 31 <= - GbArith.aw w / 2 < 0) by (split; [apply Z.div_le_lower_bound; lia | apply Z.div_lt_upper_bound; lia]).
rewrite zc_neg in S1 by lia.
assert (HU0 : zdenw E (SMd M_MULHU (SAlu ALU_ADD ah_t (SLit 0)) (lts 0)) = 0)
  by (rewrite zw_md, ahz_val, lts0_val; apply mulhu0; nia).
assert (HU1 : zdenw E (SMd M_MULHU nh0 (lts 1)) = 0) by (rewrite zw_md, nh0_val, lts1_val; apply mulhu0; nia).
pose proof size0_val as SZ0. pose proof size1_val as SZ1. unfold size0_t, size1_t in SZ0, SZ1.
unfold GbArith.sz0, GbArith.sz12 in SZ0, SZ1.
unfold fs_conds. cbn [conds_ok]. unfold acond_ok. cbn [ac_c ac_a ac_b branch_taken].
rewrite !zdenw_ok. rewrite !zw_lit.
rewrite SZ0, SZ1, HU0, HU1, X00, X20, X21, M00, M20, M21, D0, D1, S0, S1.
unfold bv_lts, bv_eqb.
assert (P0 : 0 < GbArith.ls0 w * GbArith.ah h < 2 ^ 60) by nia.
assert (P1 : 0 < GbArith.ls12 w * GbArith.ah h < 2 ^ 60) by nia.
assert (P2 : 0 < 2 * vs 0 < 2 ^ 31) by lia. assert (P3 : 0 < 2 * vs 1 < 2 ^ 31) by lia.
assert (P4 : 0 < 2 ^ 64 + - GbArith.aw w < 2 ^ 64) by lia. assert (P5 : 0 < 2 ^ 64 + - GbArith.aw w / 2 < 2 ^ 64) by lia.
clear - P0 P1 P2 P3 P4 P5 DV0 DV1 DU0 DU1.
replace (0 * vs 0) with 0 by ring. change (zcanon 0) with 0. change (zcanon 2) with 2.
rewrite (sgn_lit 0), (sgn_lit 2), (uns_lit 0) by lia.
rewrite (uns_lit (GbArith.ls0 w * GbArith.ah h)), (uns_lit (GbArith.ls12 w * GbArith.ah h)) by lia.
rewrite (uns_lit (2 * vs 0)), (uns_lit (2 * vs 1)), (sgn_lit (2 * vs 0)), (sgn_lit (2 * vs 1)) by lia.
rewrite (sgn_lit ((2 ^ 31 - 1) / vs 0)), (sgn_lit ((2 ^ 31 - 1) / vs 1)) by lia.
rewrite (uns_lit (2 ^ 64 + - GbArith.aw w)), (uns_lit (2 ^ 64 + - GbArith.aw w / 2)) by lia.
repeat split; first [apply negb_true_iff, Z.ltb_ge; lia | apply negb_true_iff, Z.eqb_neq; lia | apply Z.eqb_eq; lia | exact I].
Qed.
End W.
