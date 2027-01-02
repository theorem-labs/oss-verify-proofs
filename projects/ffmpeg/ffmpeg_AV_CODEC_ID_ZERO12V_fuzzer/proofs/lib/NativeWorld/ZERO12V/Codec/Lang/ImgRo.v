(* SPDX-License-Identifier: MIT *)
(** One read-only-image invariant instead of many per-contract pins.

    [IMG_RO rs h]: for every range (a, n) of the list [rs] -- image bytes no code writes after startup
    (.data.rel.ro, .got, .rodata tables) -- the n bytes at a in the heap view h are the loaded image's bytes.

    Why "the loaded image's" and not "their post-startup value": the binary is a static, non-PIE executable
    (ELF type EXEC, no .rela.* / .dynamic sections), so nothing applies relocations at load; the model's loaded
    segments are the file's bytes, and the initial symbolic image [ZImage.zimg] describes the whole image,
    .data.rel.ro and .got included (one CImg region over [0x1d5000, 0x1f9000)), as unmodified image bytes.

    What is here (all generic: the list is a parameter, no address):
      - [ro_same] (the same predicate as [Gb2SpecN.img_same]) and the projections [img_ro_get], [ro_same_sub];
      - preservation: [img_ro_hsame] (a step whose footprint misses the ranges) and [img_ro_hframe] (an
        FnLang.hframe step: its frame clause keeps non-owned image bytes outside the footprint and the exempt set),
        with [img_not_owned] (an image byte outside the allocator context and statics is never owned), so a
        contract can take IMG_RO in its precondition and return it in its post without proof work at the call site;
      - the harness-side statement lives in [Link/ImgRoLink.v]: at a symbolic call state, the ranges are CImg
        chunks of absolute regions ([img_chk]). *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
Import ListNotations.
Open Scope Z_scope.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section c. Context {rc : RunCeil}.

Definition ro_same (h : hstate) (a n : Z) : Prop :=
  forall i, 0 <= i < n -> mbyte zsegs (h_mem h) (a + i) = img_byte zsegs (a + i).
Definition IMG_RO (rs : list (Z * Z)) (h : hstate) : Prop := Forall (fun an => ro_same h (fst an) (snd an)) rs.
(* an address in one of the ranges *)
Definition ro_cell (rs : list (Z * Z)) (x : Z) : Prop := Exists (fun an => fst an <= x < fst an + snd an) rs.

Lemma img_ro_get : forall rs h a n, IMG_RO rs h -> In (a, n) rs -> ro_same h a n.
Proof. intros rs h a n H Hin. unfold IMG_RO in H. rewrite Forall_forall in H. exact (H (a, n) Hin). Qed.
Lemma ro_same_sub : forall h a n a' n', ro_same h a n -> a <= a' -> a' + n' <= a + n -> ro_same h a' n'.
Proof. intros h a n a' n' H H1 H2 i Hi. replace (a' + i) with (a + (a' + i - a)) by lia. apply H. lia. Qed.
Lemma img_ro_sub : forall rs h a n a' n', IMG_RO rs h -> In (a, n) rs -> a <= a' -> a' + n' <= a + n -> ro_same h a' n'.
Proof. intros rs h a n a' n' H Hin H1 H2. exact (ro_same_sub h a n a' n' (img_ro_get rs h a n H Hin) H1 H2). Qed.
Lemma ro_cell_in : forall rs x, ro_cell rs x <-> exists a n, In (a, n) rs /\ a <= x < a + n.
Proof.
intros rs x. unfold ro_cell. rewrite Exists_exists. split.
- intros ((a, n) & Hin & Hx). exists a, n. split; assumption.
- intros (a & n & Hin & Hx). exists (a, n). split; assumption.
Qed.

(* a step that leaves every byte of the ranges alone keeps the invariant *)
Lemma img_ro_eq : forall rs h h', (forall x, ro_cell rs x -> mbyte zsegs (h_mem h') x = mbyte zsegs (h_mem h) x) ->
  IMG_RO rs h -> IMG_RO rs h'.
Proof.
intros rs h h' Heq H. unfold IMG_RO in *. rewrite Forall_forall in H |- *. intros (a, n) Hin i Hi. cbn [fst snd] in *.
rewrite Heq; [exact (H (a, n) Hin i Hi)|]. apply ro_cell_in. exists a, n. split; [exact Hin | lia].
Qed.
Lemma img_ro_hsame : forall rs fp h h', hsame fp h h' -> (forall x, ro_cell rs x -> 0 <= x < 2 ^ 64 /\ ~ fp x) ->
  IMG_RO rs h -> IMG_RO rs h'.
Proof.
intros rs fp h h' (_ & _ & _ & Hm) Hc. apply img_ro_eq. intros x Hx. destruct (Hc x Hx) as [Hr Hn]. exact (proj1 (Hm x Hr Hn)).
Qed.
Lemma img_ro_hframe : forall rs fp X h h', hframe fp X h h' ->
  (forall x, ro_cell rs x -> (alloc_ceiling <= x < 2 ^ 64 \/ in_img B x) /\
     ~ owned B (h_L h) (h_A h) x /\ ~ owned B (h_L h') (h_A h') x /\ ~ X x /\ ~ fp x) ->
  IMG_RO rs h -> IMG_RO rs h'.
Proof.
intros rs fp X h h' (_ & _ & _ & _ & _ & Hm & _) Hc. apply img_ro_eq. intros x Hx.
destruct (Hc x Hx) as (Hi & N1 & N2 & N3 & N4). exact (proj1 (Hm x Hi N1 N2 N3 N4)).
Qed.

(* image bytes outside the allocator context and its statics are never owned (the allocator's own law) *)
Lemma img_not_owned : forall (MR : MR_t), AllocExtra B MR -> forall L A m md x, MR L A m md -> in_img B x ->
  ~ static_owned B x -> ~ (ms_ctx B <= x < ms_ctx B + CTX_SIZE) -> ~ owned B L A x.
Proof.
intros MR AX L A m md x HMR Hi Hs Hc [Ho|Ho]; [exact (Hc (ax_img AX L A m md x HMR Hi Ho)) | exact (Hs Ho)].
Qed.
(* so: across any hframe step between two MR states, ranges of plain image bytes (in the image, not allocator
   statics or context) outside the footprint and the exempt set keep the invariant *)
Lemma img_ro_hframe_mr : forall (MR : MR_t), AllocExtra B MR -> forall rs fp X h h' m m',
  MR (h_L h) (h_A h) m (h_md h) -> MR (h_L h') (h_A h') m' (h_md h') -> hframe fp X h h' ->
  (forall x, ro_cell rs x -> in_img B x /\ ~ static_owned B x /\ ~ (ms_ctx B <= x < ms_ctx B + CTX_SIZE) /\ ~ X x /\ ~ fp x) ->
  IMG_RO rs h -> IMG_RO rs h'.
Proof.
intros MR AX rs fp X h h' m m' HM HM' Hf Hc. apply (img_ro_hframe rs fp X h h' Hf). intros x Hx.
destruct (Hc x Hx) as (Hi & Hs & Hctx & HX & Hfp). split; [right; exact Hi|].
split; [exact (img_not_owned MR AX _ _ m _ x HM Hi Hs Hctx)|]. split; [exact (img_not_owned MR AX _ _ m' _ x HM' Hi Hs Hctx)|].
split; assumption.
Qed.
End c.
End NativeWorldImage.
