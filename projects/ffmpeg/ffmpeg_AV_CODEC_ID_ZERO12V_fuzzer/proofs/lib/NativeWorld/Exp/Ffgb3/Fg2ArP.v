(* SPDX-License-Identifier: MIT *)
(* Fg2ArP: PROVED.
   Content: the values of fuzz_get_buffer2's computed terms and its 15 branch facts for every w, h in [1, 2^24], over
   GbFmt at Params.pf.
   Template of the three-plane buffer-path set ffgb3 (ProofKit, FFmpeg/Composition/Ffgb3), rendered into a decoder
   root by stage_canon.py --set ffgb3 as theories/Harness/NativeExecution/Ffgb3/Fg2ArP.v (logical
   NativeWorld.Exp.Ffgb3.Fg2ArP); substitutions ZERO12V_fuzzer / ZERO12V only.  Requires the decode-rule set canon rendered
   in the same root (GbFmt, Fg2SpecP, FfgbP, FfgbEP) and the decoder-local NativeWorld.Exp.Canon.Params.
   Descends from CLJR (in-progress-proofs/ffmpeg-cljr-main) theories/Codec/Gb411/Fg2Ar411.v;
   generator chain: hand-generalised in runs/x3-generic-chain, widened in runs/x3b-wider-record; byte-identical through runs/ffgb-generic2/scripts/gen_x3c.py (planes_differ01/02 widening).
   Template made by runs/ffgb-template/scripts/mk_templates.py.  Comments below that name format 7 / codec 36 / 411
   are inherited from the CLJR text and describe its format-7 instance.
   Checked: Dune build at format 7 (CLJR) in a private root copy; scratch compiles at formats 75 and 0 on the R210
   image.  No Admitted / Axiom; end theorems assume only the Rocq primitives and Classical_Prop.classic. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Y216NestArith.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import Params.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import Fg2EngP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import ZdenW.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require GbArith.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require GbFmt.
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
Lemma land_pow2 : forall x k, 0 <= k -> Z.land x (- 2 ^ k) = x / 2 ^ k * 2 ^ k.
Proof.
intros x k Hk. replace (- 2 ^ k) with (Z.lnot (Z.ones k)) by (rewrite Z.ones_equiv; unfold Z.lnot; lia).
rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. reflexivity.
Qed.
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

Notation aw w := (GbFmt.awf pf w) (only parsing).
Notation ah h := (GbFmt.ahf pf h) (only parsing).

(** the numeral facts of the record, decided per instance *)
Lemma fmt_num_v : 0 <= VS <= 5 /\ GbFmt.pf_vshift pf = VS.
Proof. vm_compute. split; [split; discriminate | reflexivity]. Qed.
Lemma fmt_num : 0 <= CS <= WAK /\ 3 <= WAK <= 5 /\ 1 <= STEP <= 2 /\
  (STEP * 2 ^ (WAK - 0)) mod 8 = 0 /\ (STEP * 2 ^ (WAK - CS)) mod 8 = 0 /\
  Z.land (- 2 ^ WAK) (Z.ones 64) = 2 ^ 64 - 2 ^ WAK /\ GbFmt.pf_walign pf = 2 ^ WAK /\ GbFmt.pf_halign pf = 32 /\
  GbFmt.pf_bpp0 pf = STEP /\ GbFmt.pf_cbpp pf = STEP /\ GbFmt.pf_cshift pf = CS.
Proof. vm_compute. repeat split; try reflexivity; discriminate. Qed.

Lemma aw_val : forall E w, u E 202 = w -> 1 <= w <= 2 ^ 24 -> zdenw E aw_t = aw w.
Proof.
intros E w Hu Hw. destruct fmt_num as (_ & K & _ & _ & _ & M & PW & _).
assert (P : 8 <= 2 ^ WAK <= 32) by (split; [change 8 with (2 ^ 3); apply Z.pow_le_mono_r | change 32 with (2 ^ 5); apply Z.pow_le_mono_r]; lia).
unfold aw_t. rewrite zw_alu, zw_off, zw_lit, Hu. rewrite (zc_sm (w + (2 ^ WAK - 1))) by lia.
rewrite (and_val _ WAK (w + (2 ^ WAK - 1))) by (try lia; rewrite M; unfold zcanon, M64; apply Z.mod_small; lia).
unfold GbFmt.awf, GbArith.ffalign. rewrite PW. replace (w + 2 ^ WAK - 1) with (w + (2 ^ WAK - 1)) by ring. reflexivity.
Qed.
Lemma ah_val : forall E h, u E 203 = h -> 1 <= h <= 2 ^ 24 -> zdenw E ah_t = ah h.
Proof.
intros E h Hu Hh. destruct fmt_num as (_ & _ & _ & _ & _ & _ & _ & PH & _).
unfold ah_t. rewrite zw_alu, zw_off, zw_lit, Hu. rewrite (zc_sm (h + 31)) by lia.
rewrite (and_val _ 5 (h + 31)) by (try lia; vm_compute; reflexivity).
unfold GbFmt.ahf, GbArith.ffalign. rewrite PH. replace (h + 32 - 1) with (h + 31) by ring. reflexivity.
Qed.
Lemma add0_val : forall E t x, zdenw E t = x -> 0 <= x < 2 ^ 64 -> zdenw E (SAlu ALU_ADD t (SLit 0)) = x.
Proof. intros E t x Ht Hx. rewrite zw_alu, Ht, zw_lit. change (zcanon 0) with 0. rewrite zalu_add by lia. rewrite Z.add_0_r. apply zc_sm. exact Hx. Qed.

Lemma aw_rng : forall w, 1 <= w <= 2 ^ 24 -> 2 ^ WAK <= aw w <= 2 ^ 24 + 2 ^ WAK - 1 /\ aw w mod 2 ^ WAK = 0.
Proof.
intros w Hw. destruct fmt_num as (_ & _ & _ & _ & _ & _ & PW & _).
destruct (GbFmt.awf_facts pf pf_ok w ltac:(lia)) as (A1 & A2 & A3). rewrite PW in A1, A2, A3. split; [lia | exact A2].
Qed.
Lemma ah_rng : forall h, 1 <= h <= 2 ^ 24 -> 32 <= ah h <= 2 ^ 24 + 31.
Proof.
intros h Hh. destruct fmt_num as (_ & _ & _ & _ & _ & _ & _ & PH & _).
destruct (GbFmt.ahf_facts pf pf_ok h ltac:(lia)) as (A1 & A2). rewrite PH in A1, A2. lia.
Qed.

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
(** the exact shift of a multiple of 2^s *)
Lemma shift_exact : forall a s, 0 <= s -> a mod 2 ^ s = 0 -> - ((- a) / 2 ^ s) = a / 2 ^ s.
Proof.
intros a s Hs Ha. assert (P : 0 < 2 ^ s) by (apply Z.pow_pos_nonneg; lia).
apply Z.mod_divide in Ha as [q ->]; [|lia]. replace (- (q * 2 ^ s)) with ((- q) * 2 ^ s) by ring. rewrite !Z.div_mul by lia. ring.
Qed.

Section W.
Variables (E : env) (w h : Z).
Hypothesis Hu : u E 202 = w.
Hypothesis Hv : u E 203 = h.
Hypothesis Hw : 1 <= w <= 2 ^ 24.
Hypothesis Hh : 1 <= h <= 2 ^ 24.

Lemma P8 : 8 <= 2 ^ WAK <= 32.
Proof. destruct fmt_num as (_ & K & _). split; [change 8 with (2 ^ 3); apply Z.pow_le_mono_r | change 32 with (2 ^ 5); apply Z.pow_le_mono_r]; lia. Qed.
Lemma awz_val : zdenw E (SAlu ALU_ADD aw_t (SLit 0)) = aw w.
Proof. pose proof (aw_rng w Hw). pose proof P8. apply add0_val; [exact (aw_val E w Hu Hw) | lia]. Qed.
Lemma ahz_val : zdenw E (SAlu ALU_ADD ah_t (SLit 0)) = ah h.
Proof. pose proof (ah_rng h Hh). apply add0_val; [exact (ah_val E h Hv Hh) | lia]. Qed.

Lemma nhv_val : zdenw E nhv = GbFmt.chf pf h.
Proof.
destruct fmt_num_v as ((V0 & V1) & PV). pose proof (ah_rng h Hh) as R. unfold nhv.
rewrite (nsx_val E _ (ah h) VS ahz_val ltac:(lia) ltac:(lia)). unfold GbFmt.chf, GbFmt.ceil_rshift. rewrite PV. reflexivity.
Qed.
Lemma chf_rng : 1 <= GbFmt.chf pf h <= ah h.
Proof. destruct (GbFmt.chf_eq pf pf_ok h ltac:(lia)) as (CE & C1 & C2). lia. Qed.

(** the plane widths v_s = w' / 2^s for s = 0 and s = CS *)
Definition vs (s : Z) : Z := aw w / 2 ^ s.
Lemma aw_div : forall s, s = 0 \/ s = CS -> aw w mod 2 ^ s = 0 /\ aw w / 2 ^ s = (aw w / 2 ^ WAK) * 2 ^ (WAK - s).
Proof.
intros s Hs. destruct fmt_num as ((C0 & C1) & _). destruct (aw_rng w Hw) as [_ M].
assert (S : 0 <= s <= WAK) by (destruct Hs as [-> | ->]; lia).
apply Z.mod_divide in M as [q Hq]; [|pose proof P8; lia].
assert (E2 : 2 ^ WAK = 2 ^ (WAK - s) * 2 ^ s) by (rewrite <- Z.pow_add_r by lia; f_equal; ring).
rewrite Hq. rewrite Z.div_mul by (pose proof P8; lia). rewrite E2. split.
- replace (q * (2 ^ (WAK - s) * 2 ^ s)) with ((q * 2 ^ (WAK - s)) * 2 ^ s) by ring. apply Z.mod_mul. apply Z.pow_nonzero; lia.
- replace (q * (2 ^ (WAK - s) * 2 ^ s)) with ((q * 2 ^ (WAK - s)) * 2 ^ s) by ring. rewrite Z.div_mul by (apply Z.pow_nonzero; lia). reflexivity.
Qed.
Lemma nws_val : forall s, s = 0 \/ s = CS -> zdenw E (nws s) = vs s.
Proof.
intros s Hs. destruct fmt_num as ((C0 & C1) & (K0 & K1) & _). destruct (aw_rng w Hw) as [R _]. pose proof P8.
assert (S : 0 <= s <= WAK) by (destruct Hs as [-> | ->]; lia).
unfold nws. rewrite (nsx_val E _ (aw w) s awz_val ltac:(lia) ltac:(lia)).
exact (shift_exact _ s ltac:(lia) (proj1 (aw_div s Hs))).
Qed.
Lemma nh0_val : zdenw E nh0 = ah h.
Proof.
pose proof (ah_rng h Hh) as R. unfold nh0. rewrite (nsx_val E _ (ah h) 0 ahz_val ltac:(lia) ltac:(lia)).
change (2 ^ 0) with 1. rewrite Z.div_1_r. lia.
Qed.
Lemma vs_rng : forall s, s = 0 \/ s = CS -> 1 <= vs s <= 2 ^ 24 + 31 /\ (STEP * vs s) mod 8 = 0.
Proof.
intros s Hs. destruct fmt_num as ((C0 & C1) & (K0 & K1) & _ & N0 & N1 & _). destruct (aw_rng w Hw) as [R _]. pose proof P8.
assert (S : 0 <= s <= WAK) by (destruct Hs as [-> | ->]; lia).
destruct (aw_div s Hs) as [_ D]. unfold vs. rewrite D.
assert (Q1 : 1 <= aw w / 2 ^ WAK) by (apply Z.div_le_lower_bound; lia).
assert (Q2 : 1 <= 2 ^ (WAK - s)) by (assert (0 < 2 ^ (WAK - s)) by (apply Z.pow_pos_nonneg; lia); lia).
assert (Q3 : aw w / 2 ^ WAK * 2 ^ (WAK - s) <= aw w).
{ rewrite <- D. apply Z.div_le_upper_bound; [apply Z.pow_pos_nonneg; lia|]. assert (1 <= 2 ^ s) by (assert (0 < 2 ^ s) by (apply Z.pow_pos_nonneg; lia); lia). nia. }
split; [split; nia|].
replace (STEP * (aw w / 2 ^ WAK * 2 ^ (WAK - s))) with ((aw w / 2 ^ WAK) * (STEP * 2 ^ (WAK - s))) by ring.
destruct Hs as [-> | ->]; rewrite Z.mul_mod by lia; [rewrite N0 | rewrite N1]; rewrite Z.mul_0_r; reflexivity.
Qed.
Lemma mws_val : forall k s, 0 <= k <= 2 -> (s = 0 \/ s = CS) -> zdenw E (mws k s) = k * vs s.
Proof.
intros k s Hk Hs. pose proof (vs_rng s Hs) as [R _]. unfold mws. rewrite zw_mdw, zw_lit, (nws_val s Hs). rewrite (zc_sm k) by lia.
unfold zmd32, zmd_raw, zu32, M32. rewrite (Z.mod_small k), (Z.mod_small (vs s)) by lia.
rewrite sw32_small by nia. apply zc_sm. nia.
Qed.
Lemma ext_val : forall v x, zdenw E v = x -> 0 <= x < 2 ^ 31 -> zdenw E (SExt true 32 v) = x.
Proof.
intros v x Hv' Hx. rewrite zw_ext, Hv'. unfold zext_low. rewrite (zc_sm x) by lia.
change (2 ^ Z.of_N 32) with (2 ^ 32). rewrite (Z.mod_small x) by lia. rewrite sw32_small by lia. apply zc_sm. lia.
Qed.
Lemma lts_val : forall s, s = 0 \/ s = CS -> zdenw E (lts s) = STEP * vs s.
Proof.
intros s Hs. destruct fmt_num as (_ & _ & (T0 & T1) & _). pose proof (vs_rng s Hs) as [R M].
unfold lts. rewrite zw_alu, zw_aluw, zw_alu, zw_lit, zw_lit, zw_lit.
rewrite (ext_val _ (STEP * vs s) (mws_val STEP s ltac:(lia) Hs) ltac:(nia)).
rewrite (zc_sm 8) by lia. rewrite zalu_add by nia. rewrite (zc_sm (STEP * vs s + 8)) by nia.
change (zcanon (-1)) with (2 ^ 64 - 1).
assert (A : zalu32 ALU_ADD (STEP * vs s + 8) (2 ^ 64 - 1) = STEP * vs s + 7).
{ unfold zalu32, zalu_raw, zu32, M32. rewrite (Z.mod_small (STEP * vs s + 8)) by nia. change ((2 ^ 64 - 1) mod 2 ^ 32) with (2 ^ 32 - 1).
  unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  rewrite <- (Z.mod_unique (STEP * vs s + 8 + (2 ^ 32 - 1) + 2 ^ 31) (2 ^ 32) 1 (STEP * vs s + 7 + 2 ^ 31)) by nia.
  rewrite zc_sm by nia. lia. }
rewrite A. rewrite (and_val _ 3 (STEP * vs s + 7)) by (try nia; vm_compute; reflexivity).
apply Z.mod_divide in M as [q Hq]; [|lia]. rewrite Hq. change (2 ^ 3) with 8.
replace (q * 8 + 7) with (7 + q * 8) by ring. rewrite Z.div_add by lia. rewrite Z.div_small by lia. ring.
Qed.

Lemma ls0_v : STEP * vs 0 = GbFmt.ls0f pf w.
Proof.
destruct fmt_num as (_ & _ & _ & _ & _ & _ & _ & _ & B0 & _). rewrite (GbFmt.ls0f_eq _ pf_ok w ltac:(lia)), B0.
unfold vs. change (2 ^ 0) with 1. rewrite Z.div_1_r. reflexivity.
Qed.
Lemma ls12_v : STEP * vs CS = GbFmt.ls12f pf w.
Proof.
destruct fmt_num as (_ & _ & _ & _ & _ & _ & _ & _ & _ & B1 & B2). rewrite (GbFmt.ls12f_eq _ pf_ok w ltac:(lia)), B1, B2. reflexivity.
Qed.
Lemma lts0_val : zdenw E (lts 0) = GbFmt.ls0f pf w.
Proof. rewrite (lts_val 0 ltac:(lia)). exact ls0_v. Qed.
Lemma ltsC_val : zdenw E (lts CS) = GbFmt.ls12f pf w.
Proof. rewrite (lts_val CS ltac:(lia)). exact ls12_v. Qed.

(** the sizes av_buffer_allocz is called with *)
Definition size0_t : sv := SMd M_MUL (lts 0) (SAlu ALU_ADD ah_t (SLit 0)).
Definition size1_t : sv := SMd M_MUL (lts CS) nhv.
Lemma size0_val : zdenw E size0_t = GbFmt.sz0f pf w h.
Proof.
destruct fmt_num as (_ & _ & (T0 & T1) & _). pose proof (vs_rng 0 ltac:(lia)) as [R _]. pose proof (ah_rng h Hh).
unfold size0_t. rewrite zw_md, lts0_val, ahz_val. unfold GbFmt.sz0f. rewrite <- ls0_v.
assert (X1 : 0 <= STEP * vs 0 <= 2 * (2 ^ 24 + 31)) by nia.
assert (X2 : 0 <= STEP * vs 0 * ah h <= 2 * (2 ^ 24 + 31) * (2 ^ 24 + 31)) by nia.
rewrite zmd_mul by lia. apply zc_sm. lia.
Qed.
Lemma size1_val : zdenw E size1_t = GbFmt.sz12f pf w h.
Proof.
destruct fmt_num as (_ & _ & (T0 & T1) & _). pose proof (vs_rng CS ltac:(lia)) as [R _]. pose proof (ah_rng h Hh).
pose proof chf_rng as CR.
unfold size1_t. rewrite zw_md, ltsC_val, nhv_val. unfold GbFmt.sz12f. rewrite <- ls12_v.
assert (X1 : 0 <= STEP * vs CS <= 2 * (2 ^ 24 + 31)) by nia.
assert (X2 : 0 <= STEP * vs CS * GbFmt.chf pf h <= 2 * (2 ^ 24 + 31) * (2 ^ 24 + 31)) by nia.
rewrite zmd_mul by lia. apply zc_sm. lia.
Qed.
Lemma t_ap_val : forall al, u E 204 = al -> sv_denot E t_ap = Z_to_bv 64 ((al + GbFmt.pixelsf pf w h) mod 2 ^ 64).
Proof.
intros al Ha. pose proof (u_range E 204) as UR. rewrite Ha in UR. destruct (aw_rng w Hw) as [R1 _]. pose proof (ah_rng h Hh). pose proof P8.
rewrite zdenw_ok. f_equal. unfold t_ap. rewrite zw_alu, zw_md, zw_off, (ah_val E h Hv Hh), (aw_val E w Hu Hw). rewrite Z.add_0_r, Ha.
rewrite zmd_mul by nia. rewrite (zc_sm (ah h * aw w)) by nia. rewrite (zc_sm al) by lia. rewrite zalu_add by nia.
unfold GbFmt.pixelsf. unfold zcanon, M64. f_equal. ring.
Qed.

(** the branch facts, one generic lemma per kind *)
Lemma sgn_lit : forall z, 0 <= z < 2 ^ 63 -> bv_signed (Z_to_bv 64 z) = z.
Proof. intros z Hz. rewrite signed_lit, zc_sm by lia. apply sw64_small. lia. Qed.
Lemma uns_lit : forall z, 0 <= z < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 z) = z.
Proof. intros z Hz. rewrite unsigned_lit. apply zc_sm. exact Hz. Qed.
Lemma c_ne : forall a v, zdenw E a = v -> 0 < v < 2 ^ 64 -> acond_ok E (mkAC BC_NE a (SLit 0)).
Proof.
intros a v Ha Hv'. unfold acond_ok. cbn [ac_c ac_a ac_b branch_taken]. rewrite !zdenw_ok, zw_lit, Ha.
change (zcanon 0) with 0. unfold bv_eqb. rewrite (uns_lit v), (uns_lit 0) by lia. apply negb_true_iff, Z.eqb_neq. lia.
Qed.
Lemma c_eq0 : forall a, zdenw E a = 0 -> acond_ok E (mkAC BC_EQ a (SLit 0)).
Proof.
intros a Ha. unfold acond_ok. cbn [ac_c ac_a ac_b branch_taken]. rewrite !zdenw_ok, zw_lit, Ha.
change (zcanon 0) with 0. unfold bv_eqb. apply Z.eqb_eq. reflexivity.
Qed.
Lemma c_ge : forall a v k, zdenw E a = v -> 0 <= k <= v -> v < 2 ^ 63 -> acond_ok E (mkAC BC_GE a (SLit k)).
Proof.
intros a v k Ha Hk Hv'. unfold acond_ok. cbn [ac_c ac_a ac_b branch_taken]. rewrite !zdenw_ok, zw_lit, Ha.
rewrite (zc_sm k) by lia. unfold bv_lts. rewrite (sgn_lit v), (sgn_lit k) by lia. apply negb_true_iff, Z.ltb_ge. lia.
Qed.
Lemma div_val : forall s, s = 0 \/ s = CS -> zdenw E (SMdw M_DIV (SLit IMX) (nws s)) = (2 ^ 31 - 1) / vs s.
Proof.
intros s Hs. pose proof (vs_rng s Hs) as [R _]. rewrite zw_mdw, zw_lit, (nws_val s Hs).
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
destruct fmt_num as ((C0 & C1) & (K0 & K1) & (T0 & T1) & _).
pose proof (vs_rng 0 ltac:(lia)) as [V0 _]. pose proof (vs_rng CS ltac:(lia)) as [VC _]. pose proof (ah_rng h Hh) as AH.
destruct (aw_rng w Hw) as [AW _]. pose proof P8.
assert (L0 : 1 <= STEP * vs 0 <= 2 * (2 ^ 24 + 31)) by nia.
assert (LC : 1 <= STEP * vs CS <= 2 * (2 ^ 24 + 31)) by nia.
assert (Q0 : 1 <= STEP * vs 0 * ah h <= 2 * (2 ^ 24 + 31) * (2 ^ 24 + 31)) by nia.
pose proof chf_rng as CR.
assert (QC : 1 <= STEP * vs CS * GbFmt.chf pf h <= 2 * (2 ^ 24 + 31) * (2 ^ 24 + 31)) by nia.
assert (QC' : GbFmt.chf pf h * (STEP * vs CS) = STEP * vs CS * GbFmt.chf pf h) by ring.
assert (Q0' : ah h * (STEP * vs 0) = STEP * vs 0 * ah h) by ring.
assert (DV : forall s, s = 0 \/ s = CS -> STEP <= (2 ^ 31 - 1) / vs s <= 2 ^ 31 - 1).
{ intros s Hs. pose proof (vs_rng s Hs) as [V _]. split; [apply Z.div_le_lower_bound; nia | apply Z.div_le_upper_bound; nia]. }
assert (SRA : forall s, s = 0 \/ s = CS ->
  zdenw E (SAluw ALU_SRA (SAlu ALU_SUB (SLit 0) (SAlu ALU_ADD aw_t (SLit 0))) (SLit s)) = 2 ^ 64 - vs s).
{ intros s Hs. assert (S : 0 <= s <= WAK) by (destruct Hs as [-> | ->]; lia).
  rewrite (sra_val E _ (aw w) s awz_val ltac:(lia) ltac:(lia)).
  pose proof (shift_exact (aw w) s ltac:(lia) (proj1 (aw_div s Hs))) as X. unfold vs.
  pose proof (vs_rng s Hs) as [V _]. unfold vs in V.
  assert (Y : (- aw w) / 2 ^ s = - (aw w / 2 ^ s)) by lia. rewrite Y. apply zc_neg. lia. }
pose proof size0_val as SZ0. pose proof size1_val as SZ1. unfold size0_t, size1_t in SZ0, SZ1.
unfold GbFmt.sz0f, GbFmt.sz12f in SZ0, SZ1. rewrite <- ls0_v in SZ0. rewrite <- ls12_v in SZ1.
unfold fs_conds. cbn [conds_ok].
refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ I))))))))))))))).
- apply (c_ne _ _ SZ1). lia.
- apply (c_ne _ _ SZ0). lia.
- apply c_eq0. rewrite zw_md, nhv_val, ltsC_val. rewrite <- ls12_v. apply mulhu0; lia.
- apply c_eq0. rewrite zw_md, ahz_val, lts0_val. rewrite <- ls0_v. apply mulhu0; lia.
- apply c_eq0. apply ext_val; [rewrite (mws_val 0 0 ltac:(lia) ltac:(lia)); ring | lia].
- apply (c_ne _ (STEP * vs CS)); [apply ext_val; [exact (mws_val STEP CS ltac:(lia) ltac:(lia)) | lia] | lia].
- apply (c_ne _ (STEP * vs 0)); [apply ext_val; [exact (mws_val STEP 0 ltac:(lia) ltac:(lia)) | lia] | lia].
- apply (c_ge _ 0); [rewrite (mws_val 0 0 ltac:(lia) ltac:(lia)); ring | lia | lia].
- apply (c_ge _ ((2 ^ 31 - 1) / vs 0)); [exact (div_val 0 ltac:(lia)) | pose proof (DV 0 ltac:(lia)); lia | pose proof (DV 0 ltac:(lia)); lia].
- apply (c_ge _ (STEP * vs CS)); [exact (mws_val STEP CS ltac:(lia) ltac:(lia)) | lia | lia].
- apply (c_ge _ ((2 ^ 31 - 1) / vs CS)); [exact (div_val CS ltac:(lia)) | pose proof (DV CS ltac:(lia)); lia | pose proof (DV CS ltac:(lia)); lia].
- apply (c_ne _ _ (SRA CS ltac:(lia))). lia.
- apply (c_ge _ (STEP * vs 0)); [exact (mws_val STEP 0 ltac:(lia) ltac:(lia)) | lia | lia].
- apply (c_ge _ ((2 ^ 31 - 1) / vs 0)); [exact (div_val 0 ltac:(lia)) | pose proof (DV 0 ltac:(lia)); lia | pose proof (DV 0 ltac:(lia)); lia].
- apply (c_ne _ _ (SRA 0 ltac:(lia))). lia.
Qed.
End W.
