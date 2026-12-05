From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZScalar.
(* SCRATCH, runtime receipt pending. Entry leaves: frame, thirteen saves, register projections. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ExtLin ExtMem ExtBDef ExtBSnd ExtBLoop ExtBFrame.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngBase ZdenBase FnBaseH LibEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.PreP OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.OkHelpP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZBr ZEng ZImpl1.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZArithZ.

Definition thr_t : sv := SAlu ALU_SLL (SOff 200 0) (SLit 3).
Definition thr_sv : sv :=
  SAlu ALU_ADD (SAlu ALU_SRL (SMd M_MUL thr_t (SLit 1431655766)) (SLit 32))
                (SAlu ALU_SRL (SMd M_MUL thr_t (SLit 1431655766)) (SLit 63)).
Lemma div3_recip : forall n, 0 <= n < 2 ^ 31 -> (n * 1431655766) / 2 ^ 32 = n / 3.
Proof.
intros n Hn. pose proof (Z.div_mod n 3 ltac:(scalar_lia)) as Dm. pose proof (Z.mod_pos_bound n 3 ltac:(scalar_lia)) as Mb.
set (q := n / 3) in *. set (r := n mod 3) in *.
symmetry. apply (Z.div_unique (n * 1431655766) (2 ^ 32) q (n * 1431655766 - 2 ^ 32 * q)); [left|]; scalar_lia.
Qed.
Lemma thr_val : forall E, 0 <= u E 200 < 2 ^ 21 -> zden E thr_sv = B3 (u E 200).
Proof.
intros E H. pose proof (u_range E 200).
unfold thr_sv, thr_t. cbn [zden]. rewrite !Z.add_0_r, !zc_u.
set (s := u E 200) in *.
assert (E2 : zalu64 ALU_SLL s (zcanon 3) = 8 * s).
{ unfold zalu64, zalu_raw. replace (zcanon (zcanon 3)) with 3 by reflexivity.
  rewrite (zc_small s) by (clear - H; lia). change (Z.land 3 63) with 3.
  rewrite Z.shiftl_mul_pow2 by scalar_lia. change (2 ^ 3) with 8. replace (s * 8) with (8 * s) by ring.
  apply zc_small. clear - H; lia. }
assert (E3 : zmd64 M_MUL (8 * (s)) (zcanon 1431655766) = 8 * (s) * 1431655766).
{ unfold zmd64, zmd_raw. replace (zcanon 1431655766) with 1431655766 by reflexivity.
  rewrite (zc_small (8 * (s))), (zc_small 1431655766) by scalar_lia. apply zc_small. scalar_lia. }
rewrite E2, E3.
set (X := 8 * (s) * 1431655766).
assert (HX : 0 <= X < 2 ^ 62) by (unfold X; scalar_lia).
assert (E4 : zalu64 ALU_SRL X (zcanon 32) = X / 2 ^ 32).
{ unfold zalu64, zalu_raw. replace (zcanon (zcanon 32)) with 32 by reflexivity. change (Z.land 32 63) with 32.
  rewrite (zc_small X) by scalar_lia. rewrite Z.shiftr_div_pow2 by scalar_lia. apply zc_small.
  split; [apply Z.div_pos; scalar_lia | apply Z.div_lt_upper_bound; scalar_lia]. }
assert (E5 : zalu64 ALU_SRL X (zcanon 63) = 0).
{ unfold zalu64, zalu_raw. replace (zcanon (zcanon 63)) with 63 by reflexivity. change (Z.land 63 63) with 63.
  rewrite (zc_small X) by scalar_lia. rewrite Z.shiftr_div_pow2 by scalar_lia. rewrite Z.div_small by scalar_lia. reflexivity. }
rewrite E4, E5.
assert (HD : X / 2 ^ 32 = 8 * (s) / 3) by (unfold X; apply div3_recip; scalar_lia).
assert (HR : 0 <= X / 2 ^ 32 < 2 ^ 31) by (rewrite HD; split; [apply Z.div_pos; scalar_lia | apply Z.div_lt_upper_bound; scalar_lia]).
unfold zalu64, zalu_raw. rewrite (zc_small (X / 2 ^ 32)), (zc_small 0) by (clear - HR; lia).
rewrite Z.add_0_r, zc_small by (clear - HR; lia). rewrite HD. reflexivity.
Qed.
Lemma sgn_lit : forall z, 0 <= z < 2 ^ 63 -> bv_signed (Z_to_bv 64 z) = z.
Proof. intros z Hz. rewrite signed_lit, zcanon_small by scalar_lia. apply swrap64_small. exact Hz. Qed.
Lemma thr_sgn : forall E, 0 <= u E 200 < 2 ^ 21 -> bv_signed (sv_denot E thr_sv) = B3 (u E 200).
Proof.
intros E H. rewrite zden_ok, thr_val by exact H. apply sgn_lit. unfold B3.
split; [apply Z.div_pos; scalar_lia | apply Z.div_lt_upper_bound; scalar_lia].
Qed.


Definition qT : sv := SMdw M_DIV (SOff 203 0) (SOff 201 0).
Definition remTz : sv := SAluw ALU_SUB (SOff 203 0) (SMd M_MUL qT (SOff 201 0)).
Definition cmpT : sv := SAluw ALU_ADD (SAlu ALU_SLL qT (SLit 1)) qT.
Definition selT : sv := SAlu ALU_ADD qT (SLit 0).
Definition prodT (st : sv) : sv := SMdw M_MUL st (SOff 201 0).
Lemma q_val : forall E, 0 <= u E 203 < 2 ^ 31 -> 1 <= u E 201 < 2 ^ 21 ->
 zden E qT = u E 203 / u E 201.
Proof.
intros E Rs Rh.
assert (Q : 0 <= u E 203 / u E 201 <= u E 203).
{ split; [apply Z.div_pos | apply Z.div_le_upper_bound]; clear - Rs Rh; nia. }
unfold qT. cbn [zden]. rewrite !Z.add_0_r, !zc_u.
unfold zmd32, zmd_raw, zu32, M32. rewrite !Z.mod_small by (clear - Rs Rh; lia).
rewrite (swrap32_small (u E 203)), (swrap32_small (u E 201)) by (clear - Rs Rh; lia).
replace (u E 201 =? 0) with false by (symmetry; apply Z.eqb_neq; clear - Rh; lia).
rewrite Z.quot_div_nonneg by (clear - Rs Rh; lia).
rewrite swrap32_small, zc_small by (clear - Q Rs; lia). reflexivity.
Qed.
Lemma rem_val : forall E, 0 <= u E 203 < 2 ^ 31 -> 1 <= u E 201 < 2 ^ 21 ->
 zden E remTz = u E 203 mod u E 201.
Proof.
intros E Rs Rh. pose proof (Z.div_mod (u E 203) (u E 201) ltac:(clear - Rh; lia)) as D.
pose proof (Z.mod_pos_bound (u E 203) (u E 201) ltac:(clear - Rh; lia)) as R.
assert (Q : 0 <= u E 203 / u E 201 <= u E 203).
{ split; [apply Z.div_pos | apply Z.div_le_upper_bound]; clear - Rs Rh; nia. }
unfold remTz. cbn [zden]. change (zmd32 M_DIV _ _) with (zden E qT).
rewrite q_val by assumption. rewrite !Z.add_0_r, !zc_u.
unfold zmd64, zmd_raw. rewrite (zc_small (u E 203 / u E 201)), zc_u by (clear - Q Rs; lia).
rewrite (zc_small (u E 203 / u E 201 * u E 201)) by (clear - D R Rs; lia).
unfold zalu32, zalu_raw, zu32, M32. rewrite !Z.mod_small by (clear - D R Rs; lia).
replace (u E 203 - u E 203 / u E 201 * u E 201) with (u E 203 mod u E 201) by (clear - D; lia).
rewrite swrap32_small, zc_small by (clear - R Rh; lia). reflexivity.
Qed.
Lemma prod_val : forall E st n, 1 <= u E 201 < 2 ^ 21 -> 0 <= n < 2 ^ 31 ->
 zden E st = n -> 0 <= n * u E 201 < 2 ^ 31 ->
 bv_signed (sv_denot E (prodT st)) = n * u E 201.
Proof.
intros E st n Rh Rn Hn P. rewrite zden_ok. unfold prodT. cbn [zden]. rewrite Hn, Z.add_0_r, zc_u.
unfold zmd32, zmd_raw, zu32, M32. rewrite !Z.mod_small by (clear - Rn Rh; lia).
rewrite swrap32_small by exact P. rewrite zc_small by (clear - P; lia). apply sgn_lit. clear - P; lia.
Qed.
Lemma sel_val : forall E, 0 <= u E 203 < 2 ^ 31 -> 1 <= u E 201 < 2 ^ 21 ->
 zden E selT = u E 203 / u E 201.
Proof.
intros E Rs Rh. unfold selT. cbn [zden]. change (zmd32 M_DIV _ _) with (zden E qT).
rewrite q_val by assumption.
assert (Q : 0 <= u E 203 / u E 201 <= u E 203).
{ split; [apply Z.div_pos | apply Z.div_le_upper_bound]; clear - Rs Rh; nia. }
unfold zalu64, zalu_raw. rewrite (zc_small (u E 203 / u E 201)) by (clear - Q Rs; lia).
change (zcanon (zcanon 0)) with 0. rewrite Z.add_0_r. apply zc_small. clear - Q Rs; lia.
Qed.
Lemma cmp_val : forall E, 0 <= u E 203 < 2 ^ 31 -> 1 <= u E 201 < 2 ^ 21 ->
 bv_signed (sv_denot E cmpT) = bv_swrap 32 (3 * (u E 203 / u E 201)).
Proof.
intros E Rs Rh. assert (Q : 0 <= u E 203 / u E 201 <= u E 203).
{ split; [apply Z.div_pos | apply Z.div_le_upper_bound]; clear - Rs Rh; nia. }
rewrite zden_ok. unfold cmpT. cbn [zden]. change (zmd32 M_DIV _ _) with (zden E qT).
rewrite q_val by assumption.
unfold zalu64, zalu_raw. rewrite (zc_small (u E 203 / u E 201)) by (clear - Q Rs; lia).
change (zcanon (zcanon 1)) with 1. change (Z.land 1 63) with 1.
rewrite Z.shiftl_mul_pow2 by scalar_lia. change (2 ^ 1) with 2.
rewrite (zc_small (u E 203 / u E 201 * 2)) by (clear - Q Rs; lia).
unfold zalu32, zalu_raw, zu32, M32. rewrite !Z.mod_small by (clear - Q Rs; lia).
replace (u E 203 / u E 201 * 2 + u E 203 / u E 201) with (3 * (u E 203 / u E 201)) by ring.
rewrite Z_to_bv64_canon, Z_to_bv_signed. apply bv_swrap_small.
pose proof (bv_swrap_in_range 32 (3 * (u E 203 / u E 201))) as R.
unfold bv_half_modulus, bv_modulus in R |- *; cbn in R |- *; clear - R; lia.
Qed.
Lemma wrap32_le : forall z, 0 <= z -> bv_swrap 32 z <= z.
Proof.
intros z Hz. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn.
pose proof (Z.mod_le (z + 2147483648) 4294967296 ltac:(clear - Hz; lia) ltac:(scalar_lia)). scalar_lia.
Qed.
