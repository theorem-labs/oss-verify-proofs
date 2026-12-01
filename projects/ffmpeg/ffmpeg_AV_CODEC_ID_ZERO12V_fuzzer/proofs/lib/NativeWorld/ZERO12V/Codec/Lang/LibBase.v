(* Decoder-neutral lemmas the library chain uses: bytes of words and chunks, FP-register atoms, the memory
   merge mmerge, the zdec split and hlow_eq (two heap views equal below the allocator ceiling).  Moved verbatim
   out of Y216Impl1, Y216Impl3 (= Y216Impl3b), Y216Impl2b and Y216Epi (runs/split-neutral/split.py). *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ExtLin ExtMem ExtBDef ExtBSnd.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngBase ZdenBase FnBaseH.
Import ListNotations.
Open Scope Z_scope.

(* ---------- bytes of chunks ---------- *)
Lemma byte4 : forall v i, 0 <= v < 2 ^ 32 -> 0 <= i < 4 ->
  byte_of_word (Z_to_bv 64 v) i = Z_to_bv 8 (le_byte v 4 (Z.to_nat i)).
Proof.
intros v i Hv Hi. unfold byte_of_word, le_byte. rewrite unsigned_lit, zcanon_small by lia.
rewrite Z2Nat.id by lia. rewrite (Z.mod_small v (2 ^ (8 * Z.of_nat 4))) by (cbn; lia).
apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma byte8 : forall v k, 0 <= v < 2 ^ 64 -> (k < 8)%nat ->
  Z_to_bv 8 (le_byte v 8 k) = byte_of_word (Z_to_bv 64 v) (Z.of_nat k).
Proof.
intros v k Hv Hk. rewrite <- le_byte_of_word by exact Hk. rewrite Z_to_bv_unsigned.
rewrite (bv_wrap_small 64 v) by (unfold bv_modulus; cbn; lia). reflexivity.
Qed.

Lemma frs_get : forall r : reg, sfr_get frs r = SOff (100 + ridx r) 0.
Proof.
intros r. destruct (reg_cases r) as (m & Hlt & ->).
do 32 (destruct m as [|m]; [vm_compute; reflexivity|]). lia.
Qed.
Lemma ridx_bv : forall r : reg, Z_to_bv 5 (Z.of_nat (ridx r)) = r.
Proof.
intros r. destruct (reg_cases r) as (m & Hlt & ->). do 32 (destruct m as [|m]; [vm_compute; reflexivity|]). lia.
Qed.
Lemma ridx_lt32 : forall r : reg, (ridx r < 32)%nat.
Proof. intros r. destruct (reg_cases r) as (m & Hlt & ->). do 32 (destruct m as [|m]; [vm_compute; lia|]). lia. Qed.
Lemma frs_h : frs = h_fregs. Proof. reflexivity. Qed.
Lemma h_ew_fp : forall regs fr xs k, (k < 32)%nat -> ew (h_env regs fr xs) (100 + k) = reg_get fr (Z_to_bv 5 (Z.of_nat k)).
Proof.
intros regs fr xs k Hk. unfold h_env. cbn [ew].
replace (Nat.ltb (100 + k) 32) with false by (symmetry; apply Nat.ltb_ge; lia).
replace (Nat.leb 100 (100 + k) && Nat.ltb (100 + k) 132) with true
  by (symmetry; apply andb_true_intro; split; [apply Nat.leb_le | apply Nat.ltb_lt]; lia).
replace (100 + k - 100)%nat with k by lia. reflexivity.
Qed.

Definition mmerge (lo hi : Z) (m1 m2 : word -> option byte) : word -> option byte :=
  fun x => if (lo <=? bv_unsigned x) && (bv_unsigned x <? hi) then m1 x else m2 x.
Lemma mmerge_in : forall lo hi m1 m2 x, lo <= bv_unsigned x < hi -> mmerge lo hi m1 m2 x = m1 x.
Proof. intros lo hi m1 m2 x H. unfold mmerge. replace ((lo <=? bv_unsigned x) && (bv_unsigned x <? hi)) with true; [reflexivity|].
  symmetry. apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt]; lia. Qed.
Lemma mmerge_out : forall lo hi m1 m2 x, ~ (lo <= bv_unsigned x < hi) -> mmerge lo hi m1 m2 x = m2 x.
Proof. intros lo hi m1 m2 x H. unfold mmerge. destruct ((lo <=? bv_unsigned x) && (bv_unsigned x <? hi)) eqn:E; [|reflexivity].
  apply andb_prop in E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia. Qed.

Lemma zdec : forall lo a hi, lo <= a < hi \/ ~ (lo <= a < hi).
Proof. intros. lia. Qed.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Lemma chunk4_ok : forall E m base off k v, 0 <= v < 2 ^ 32 -> ew E k = Z_to_bv 64 v -> fld4 m (base + off) v ->
  chunk_ok zsegs E m base (mkChunk off (CVal 4 (SOff k 0))).
Proof.
intros E m base off k v Hv Hk Hf i Hi. unfold c_len in Hi. cbn [c_val cv_len c_off] in Hi |- *.
exists (Z_to_bv 8 (le_byte v 4 (Z.to_nat i))). split.
- cbn [cbyte]. rewrite denot_off0, Hk, byte4 by lia. reflexivity.
- replace (base + off + i) with (base + off + Z.of_nat (Z.to_nat i)) by lia. apply Hf. lia.
Qed.
Lemma chunk8_ok : forall E m base off k v, 0 <= v < 2 ^ 64 -> ew E k = Z_to_bv 64 v -> fld8 m (base + off) v ->
  chunk_ok zsegs E m base (mkChunk off (CVal 8 (SOff k 0))).
Proof.
intros E m base off k v Hv Hk Hf i Hi. unfold c_len in Hi. cbn [c_val cv_len c_off] in Hi |- *.
exists (Z_to_bv 8 (le_byte v 8 (Z.to_nat i))). split.
- cbn [cbyte]. rewrite denot_off0, Hk. rewrite byte8 by lia. rewrite Z2Nat.id by lia. reflexivity.
- replace (base + off + i) with (base + off + Z.of_nat (Z.to_nat i)) by lia. apply Hf. lia.
Qed.


Section hl. Context {rc : RunCeil}.
(* two heap views that agree on everything the allocator can hand out (memory below its ceiling) *)
Definition hlow_eq (h1 h2 : hstate) : Prop :=
  h_L h1 = h_L h2 /\ h_A h1 = h_A h2 /\ h_md h1 = h_md h2 /\
  forall a, 0 <= a < alloc_ceiling -> mbyte zsegs (h_mem h1) a = mbyte zsegs (h_mem h2) a.
End hl.
End NativeWorldImage.
