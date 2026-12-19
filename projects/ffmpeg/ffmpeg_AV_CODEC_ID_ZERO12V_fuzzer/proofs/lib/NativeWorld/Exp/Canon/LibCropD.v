(* LibCropD: PROVED: desc_ok_chk (table computation, vm_compute, ~75 s), crop_desc_holds (premise desc_okb on the descriptor bytes).
   Content: the descriptor-byte condition desc_okb (112 bytes; flags & 14 = 0, i.e. no PAL / BITSTREAM / HWACCEL;
   planes 0, 1, 2 each named by a component j < 4, j < nb_components) and the image-table computation that
   desc_okb implies CROP_CHK at every format below 270.  RESTRICTION: three live planes, data[3] = 0.
   Template of the canonical decode-rule set (ProofKit, FFmpeg/Composition/Canon), rendered into a decoder root by
   stage_canon.py as theories/Harness/NativeExecution/Canon/LibCropD.v (logical NativeWorld.Exp.Canon.LibCropD); the only
   substitutions are ZERO12V_fuzzer (binary tag) and ZERO12V (codec library tag).
   Stage D of revision 3 (runs/sets-rev3b, B068 link 2): source runs/sets-rev3/canon/src/lib/LibCropD.v.in, written by
   runs/sets-rev3/canon/scripts/edit_lib.py from the candidate runs/lib-rules2/templates/LibCropD.v.in (job lib-rules2;
   scratch modules of runs/cljr-control-root/theories/LibRules).  No Admitted / Axiom; assumptions: Rocq
   primitives, Classical_Prop.classic, FunctionalExtensionality.functional_extensionality_dep (the latter two
   only through the root allocator proofs). *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YP0m YP0e YP09 YP0l YP06 YM05.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02 OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CropEnt.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.LibCrop OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.LibCropC.
Import ListNotations.
Open Scope Z_scope.

(* ---------- the condition on descriptor bytes ---------- *)
Definition desc_okb (bs : list Z) : bool :=
  let bt := fun k : nat => nth k bs 0 in
  let u32 := fun k : nat => bt k + bt (S k) * 256 + bt (S (S k)) * 65536 + bt (S (S (S k))) * 16777216 in
  Nat.eqb (length bs) 112 && (Z.land (bt 16%nat) 14 =? 0) &&
  forallb (fun i => existsb (fun j => (Z.of_nat j <? bt 8%nat) && (u32 (24 + 20 * j)%nat =? Z.of_nat i)) (seq 0 4)) (seq 0 3).
Definition PIX_FMT_NB : Z := 270.
Definition DESC_TBL : Z := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CropEnt.CR_DESC - 47 * 112.
Definition desc_of (fmt : Z) : Z := DESC_TBL + 112 * fmt.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

(* the image's descriptor bytes (an unmapped byte reads as -1, which fails no field test by itself but makes
   CROP_CHK false; desc_ok_chk covers that) *)
Definition dbytes (desc : Z) : list Z :=
  map (fun k => match img_byte zsegs (desc + Z.of_nat k) with Some b => bv_unsigned b | None => -1 end) (seq 0 112).
Definition fmt_chk (n : nat) : bool :=
  negb (desc_okb (dbytes (desc_of (Z.of_nat n)))) || OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.LibCropC.CROP_CHK (Z.of_nat n) (desc_of (Z.of_nat n)).

(* the table computation, in chunks of 30 formats *)
Lemma chk_c0 : forallb fmt_chk (seq 0 30) = true. Proof. vm_compute. reflexivity. Qed.
Lemma chk_c1 : forallb fmt_chk (seq 30 30) = true. Proof. vm_compute. reflexivity. Qed.
Lemma chk_c2 : forallb fmt_chk (seq 60 30) = true. Proof. vm_compute. reflexivity. Qed.
Lemma chk_c3 : forallb fmt_chk (seq 90 30) = true. Proof. vm_compute. reflexivity. Qed.
Lemma chk_c4 : forallb fmt_chk (seq 120 30) = true. Proof. vm_compute. reflexivity. Qed.
Lemma chk_c5 : forallb fmt_chk (seq 150 30) = true. Proof. vm_compute. reflexivity. Qed.
Lemma chk_c6 : forallb fmt_chk (seq 180 30) = true. Proof. vm_compute. reflexivity. Qed.
Lemma chk_c7 : forallb fmt_chk (seq 210 30) = true. Proof. vm_compute. reflexivity. Qed.
Lemma chk_c8 : forallb fmt_chk (seq 240 30) = true. Proof. vm_compute. reflexivity. Qed.

Lemma seq_split : forall a n m, seq a (n + m) = seq a n ++ seq (a + n) m.
Proof. intros a n m. revert a. induction n as [|n IH]; intros a; cbn; [rewrite Nat.add_0_r; reflexivity|].
rewrite IH. rewrite Nat.add_succ_r. reflexivity. Qed.
Lemma chk_all : forallb fmt_chk (seq 0 270) = true.
Proof.
change 270%nat with (30 + (30 + (30 + (30 + (30 + (30 + (30 + (30 + 30))))))))%nat.
repeat rewrite seq_split, forallb_app. cbn [Nat.add].
rewrite chk_c0, chk_c1, chk_c2, chk_c3, chk_c4, chk_c5, chk_c6, chk_c7, chk_c8. reflexivity.
Qed.
Theorem desc_ok_chk : forall fmt, 0 <= fmt < PIX_FMT_NB -> desc_okb (dbytes (desc_of fmt)) = true ->
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.LibCropC.CROP_CHK fmt (desc_of fmt) = true.
Proof.
intros fmt Hf Hd. pose proof chk_all as C. rewrite forallb_forall in C.
assert (Hn : In (Z.to_nat fmt) (seq 0 270)) by (apply in_seq; unfold PIX_FMT_NB in Hf; lia).
specialize (C _ Hn). unfold fmt_chk in C. rewrite Z2Nat.id in C by lia. rewrite Hd in C. exact C.
Qed.

Section c. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Hypothesis AX : AllocExtra B (aa_MR API).
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.
(* THE GENERIC CONTRACT BY DESCRIPTOR BYTES: any format of the table whose descriptor passes desc_okb *)
Theorem crop_desc_holds : forall fmt, 0 <= fmt < PIX_FMT_NB -> desc_okb (dbytes (desc_of fmt)) = true ->
  s_holds API (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.LibCrop.S_cropP fmt (desc_of fmt)) OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CropEnt.CR_ENTRY.
Proof.
intros fmt Hf Hd. exact (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.LibCropC.cropP_holds API AX ERRNO_LOW fmt (desc_of fmt) (desc_ok_chk fmt Hf Hd)).
Qed.
End c.
End NativeWorldImage.
