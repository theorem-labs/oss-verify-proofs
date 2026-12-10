(* Decoder-neutral: the bytes of get_frame_defaults (covers, lit_val, dflt_ok) and the frame_dflt lemmas
   (lit_byte, dflt_same, dflt_fields, dflt_move).  Moved verbatim out of FgbEinv3 (runs/split-neutral/split.py). *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtBFrame.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv FnRet CallSiteK CallKit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import FfgbRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import ImgRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbHarness.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbFuzz2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbFuzz3.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Log Require Import AvLog.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FfgbSpec FgbE FgbCall FgbEinval.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvLogEnt.
Import ListNotations.
Open Scope Z_scope.

(* ---------- get_frame_defaults' bytes, by computation over [fdef_chunks] ---------- *)
Definition covers (ch : chunk) (i : Z) : bool := (c_off ch <=? i) && (i <? c_off ch + c_len ch).
Definition lit_val (ch : chunk) (j : Z) : Z :=
  match c_val ch with CZero _ => 0 | CVal _ (SLit z) => bv_unsigned (byte_of_word (Z_to_bv 64 z) j) | _ => 0 end.
Lemma fdef_cover : forall i, 0 <= i < 424 ->
  (exists ch, In ch fdef_chunks /\ covers ch i = true) \/ 96 <= i < 104.
Proof.
assert (C : forallb (fun k => existsb (fun ch => covers ch (Z.of_nat k)) fdef_chunks ||
   ((96 <=? Z.of_nat k) && (Z.of_nat k <? 104))) (seq 0 424) = true) by (vm_compute; reflexivity).
intros i Hi. rewrite forallb_forall in C. specialize (C (Z.to_nat i) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in C by lia.
apply orb_prop in C as [C|C].
- left. apply existsb_exists in C. exact C.
- right. apply andb_prop in C as [C1 C2]. apply Z.leb_le in C1. apply Z.ltb_lt in C2. lia.
Qed.
Definition dflt_ok (e : Z * Z * Z) : bool :=
  let '(o, n, v) := e in
  (o =? 96) || ((0 <=? o) && (o + n <=? 424) && (0 <=? n) &&
    forallb (fun k => match find (fun ch => covers ch (o + Z.of_nat k)) fdef_chunks with
                      | Some ch => lit_chunk ch && Z.eqb (lit_val ch (o + Z.of_nat k - c_off ch)) (le_byte v (Z.to_nat n) k)
                      | None => false end) (seq 0 (Z.to_nat n))).
Lemma dflt_ok_all : forallb dflt_ok (frame_defaults 0) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fd_cases : forall f o n v, In (o, n, v) (frame_defaults f) ->
  (o = 96 /\ n = 8 /\ v = f) \/ (o <> 96 /\ In (o, n, v) (frame_defaults 0)).
Proof.
intros f o n v H. unfold frame_defaults in *. cbn [In] in H.
repeat (destruct H as [H|H]; [injection H as <- <- <-; first [left; auto; fail | right; split; [lia | cbn [In]; tauto]] |]).
destruct H.
Qed.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Section c. Context {rc : RunCeil}.

Lemma lit_byte : forall E m b ch i, lit_chunk ch = true -> chunk_ok zsegs E m b ch -> covers ch i = true ->
  mbyte zsegs m (b + i) = Some (Z_to_bv 8 (lit_val ch (i - c_off ch))).
Proof.
intros E m b [off cv] i Hl Hc Hi. unfold covers in Hi. cbn [c_off] in *.
apply andb_prop in Hi as [Hi1 Hi2]. apply Z.leb_le in Hi1. apply Z.ltb_lt in Hi2.
destruct (Hc (i - off) ltac:(lia)) as (bb & B1 & B2). cbn [c_off c_val] in B1, B2.
replace (b + off + (i - off)) with (b + i) in B2 by lia. rewrite B2. f_equal.
unfold lit_chunk in Hl. unfold lit_val. cbn [c_val] in Hl |- *.
destruct cv as [n v| n | n | d s n]; try discriminate Hl.
- destruct v; try discriminate Hl. cbn [cbyte sv_denot] in B1. injection B1 as <-. symmetry. apply Z_to_bv_bv_unsigned.
- cbn [cbyte] in B1. injection B1 as <-. reflexivity.
Qed.

Lemma dflt_same : forall (E : env) h h' f, frame_dflt h f -> frame_dflt h' f ->
  forall i, 0 <= i < 424 -> mbyte zsegs (h_mem h') (f + i) = mbyte zsegs (h_mem h) (f + i).
Proof.
intros E h h' f (D1 & D96) (D1' & D96') i Hi. destruct (fdef_cover i Hi) as [(ch & Hin & Hcv)|Hi96].
- pose proof (D1 E) as Q. pose proof (D1' E) as Q'. rewrite Forall_forall in Q, Q'.
  destruct (fdef_lit ch Hin) as (Hl & _).
  rewrite (lit_byte E _ f ch i Hl (Q' ch Hin) Hcv), (lit_byte E _ f ch i Hl (Q ch Hin) Hcv). reflexivity.
- unfold h8, fld8, word_mem in D96, D96'.
  replace (f + i) with (f + 96 + Z.of_nat (Z.to_nat (i - 96))) by lia.
  rewrite D96, D96' by lia. reflexivity.
Qed.

Lemma dflt_fields : forall (E : env) h f, frame_dflt h f -> 0 <= f -> f + 424 <= alloc_ceiling ->
  Forall (fun t => let '(o, n, v) := t in fldL h n (f + o) v) (frame_defaults f).
Proof.
intros E h f (D1 & D96) Hf0 Hf1. rewrite Forall_forall. intros [[o n] v] Hin.
destruct (fd_cases f o n v Hin) as [(-> & -> & ->)|(Ho & Hin0)].
- split; [lia|]. split; [lia|]. split; [lia|]. intros k Hk. change (Z.to_nat 8) with 8%nat in *. exact (D96 k Hk).
- pose proof dflt_ok_all as C. rewrite forallb_forall in C. specialize (C _ Hin0). unfold dflt_ok in C.
  apply orb_prop in C as [C|C]; [apply Z.eqb_eq in C; contradiction|].
  apply andb_prop in C as [C Ck]. apply andb_prop in C as [C C3]. apply andb_prop in C as [C1 C2].
  apply Z.leb_le in C1, C2, C3.
  split; [lia|]. split; [lia|]. split; [lia|].
  intros k Hk. rewrite forallb_forall in Ck. specialize (Ck k ltac:(apply in_seq; lia)).
  destruct (find (fun ch => covers ch (o + Z.of_nat k)) fdef_chunks) as [ch|] eqn:Hf; [|discriminate].
  apply andb_prop in Ck as [Hl Heq]. apply Z.eqb_eq in Heq.
  destruct (find_some _ _ Hf) as (Hin1 & Hcv).
  pose proof (D1 E) as Q. rewrite Forall_forall in Q.
  replace (f + o + Z.of_nat k) with (f + (o + Z.of_nat k)) by lia.
  rewrite (lit_byte E _ f ch _ Hl (Q ch Hin1) Hcv), Heq. reflexivity.
Qed.

(* frame_dflt depends only on the frame's bytes *)
Lemma dflt_move : forall h h' f, frame_dflt h f ->
  (forall i, 0 <= i < 424 -> mbyte zsegs (h_mem h') (f + i) = mbyte zsegs (h_mem h) (f + i)) -> frame_dflt h' f.
Proof.
intros h h' f (D1 & D96) Hm. split.
- intros E. rewrite Forall_forall. intros ch Hch. destruct (fdef_lit ch Hch) as (Hl & O1 & O2).
  pose proof (D1 E) as Q. rewrite Forall_forall in Q.
  apply (chunk_ok_move E E (h_mem h) (h_mem h') f ch Hl); [|exact (Q ch Hch)].
  intros i Hi. replace (f + c_off ch + i) with (f + (c_off ch + i)) by lia. apply Hm. lia.
- unfold h8, fld8, word_mem in *. intros k Hk. replace (f + 96 + Z.of_nat k) with (f + (96 + Z.of_nat k)) by lia.
  rewrite Hm by lia. replace (f + (96 + Z.of_nat k)) with (f + 96 + Z.of_nat k) by lia. exact (D96 k Hk).
Qed.

End c.
End NativeWorldImage.
