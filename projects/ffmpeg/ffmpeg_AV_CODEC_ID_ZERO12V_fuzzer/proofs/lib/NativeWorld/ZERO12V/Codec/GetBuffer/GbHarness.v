(* Decoder-neutral: the ff_get_buffer instance of the fuzzer harness (exp3's R_tdec post: FRAME_W, frame_post,
   the fresh-block cells, GBfp_e / GBX_e / GBfail_e / GBok_e and their locality lemmas).  The values are those of
   the Targa pixel format; a decoder with another format needs its own instance.  Moved verbatim out of
   TdecBridge (runs/split-neutral/split.py). *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import Conseq.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
Import ListNotations.
Open Scope Z_scope.

(* ---------- exp3's constants (TDecDefs.v) ---------- *)
Definition AV_BUFFER_DEFAULT_FREE : Z := CA_av_buffer_default_free.
Definition DECODE_DATA_FREE : Z := CA_decode_data_free.
Definition AV_FREE : Z := CA_av_free.
Definition ALLOC_PIXELS : Z := CA_alloc_pixels.
Definition FRAME_W : list (Z * Z) :=
  [(0, 64); (64, 32); (96, 8); (104, 4); (108, 4); (116, 4); (124, 8); (136, 8); (168, 8); (184, 64);
   (280, 4); (284, 4); (288, 4); (292, 4); (296, 4); (376, 8); (408, 8); (416, 4)].
(* FRAME_POST, with the symbolic values made explicit: ad i = address of fresh block i (0..2 data, 3..5 AVBuffer,
   6..8 AVBufferRef, 9 refstruct), xs i = the fresh values aX i *)
Definition frame_post (f w ht : Z) (x : gbx) (ad : nat -> Z) (xs : nat -> Z) : list (Z * Z * Z) :=
  [(0, 8, ad 0%nat); (8, 8, ad 1%nat); (16, 8, ad 2%nat); (24, 8, 0); (32, 8, 0); (40, 8, 0); (48, 8, 0); (56, 8, 0);
   (64, 4, gl0 x); (68, 4, gl1 x); (72, 4, gl2 x); (76, 4, 0); (80, 4, 0); (84, 4, 0); (88, 4, 0); (92, 4, 0);
   (96, 8, f); (104, 4, w); (108, 4, ht); (116, 4, 47);
   (124, 8, xs 0%nat); (136, 8, xs 1%nat); (168, 8, xs 2%nat);
   (184, 8, ad 6%nat); (192, 8, ad 7%nat); (200, 8, ad 8%nat); (208, 8, 0); (216, 8, 0); (224, 8, 0); (232, 8, 0); (240, 8, 0);
   (280, 4, xs 4%nat); (284, 4, xs 5%nat); (288, 4, xs 6%nat); (292, 4, xs 7%nat); (296, 4, xs 8%nat);
   (376, 8, ad 9%nat + 32); (408, 8, xs 9%nat); (416, 4, xs 10%nat)].
(* buf_regions *)
Definition buf_cells (ad : nat -> Z) (sz : nat -> Z) (i : nat) : list (Z * Z * Z) :=
  let b := ad (3 + i)%nat in let r := ad (6 + i)%nat in
  [(b, 8, ad i); (b + 8, 8, sz i); (b + 16, 4, 1); (b + 20, 4, 0); (b + 24, 8, AV_BUFFER_DEFAULT_FREE); (b + 32, 8, 0);
   (b + 40, 4, 0); (b + 44, 4, 0); (r, 8, b); (r + 8, 8, ad i); (r + 16, 8, sz i)].
Definition ref_cells (ad : nat -> Z) : list (Z * Z * Z) :=
  let F := ad 9%nat in
  [(F, 8, 1); (F + 8, 8, 0); (F + 16, 8, DECODE_DATA_FREE); (F + 24, 8, AV_FREE);
   (F + 32, 8, 0); (F + 40, 8, 0); (F + 48, 8, 0); (F + 56, 8, 0); (F + 64, 8, 0)].
Definition tdec_cells (c f w ht : Z) (x : gbx) (ad sz xs : nat -> Z) : list (Z * Z * Z) :=
  map (fun t => let '(o, n, v) := t in (f + o, n, v)) (frame_post f w ht x ad xs) ++ [(c + 140, 4, 47)] ++
  buf_cells ad sz 0 ++ buf_cells ad sz 1 ++ buf_cells ad sz 2 ++ ref_cells ad.
(* the block lengths: data s_i, AVBuffer 48, AVBufferRef 24, refstruct 72 *)
Definition blen (sz : nat -> Z) (i : nat) : Z :=
  match i with 0%nat | 1%nat | 2%nat => sz i | 3%nat | 4%nat | 5%nat => 48 | 6%nat | 7%nat | 8%nat => 24 | _ => 72 end.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Definition fld (h : hstate) (n a v : Z) : Prop :=
  forall k, (k < Z.to_nat n)%nat -> mbyte zsegs (h_mem h) (a + Z.of_nat k) = Some (Z_to_bv 8 (le_byte v (Z.to_nat n) k)).
Definition cells_at (h : hstate) (l : list (Z * Z * Z)) : Prop := Forall (fun t => let '(a, n, v) := t in fld h n a v) l.

Section c. Context {rc : RunCeil}.
(* the cells lie in heap memory below the ceiling and outside the pixel planes *)
Definition cells_safe (x : gbx) (l : list (Z * Z * Z)) : Prop :=
  Forall (fun t => let '(a, n, _) := t in 0 <= a /\ a + n <= alloc_ceiling /\ 0 <= n /\
                     forall k, 0 <= k < n -> ~ planes x (a + k)) l.

(* ---------- the ff_get_buffer instance of the fuzzer harness (exp3's R_tdec post) ---------- *)
Definition GBfp_e (cf : Z * Z) (a : Z) : Prop :=
  let '(c, f) := cf in
  (exists o n, In (o, n) FRAME_W /\ f + o <= a < f + o + n) \/ c + 140 <= a < c + 144 \/ ALLOC_PIXELS <= a < ALLOC_PIXELS + 8.
Definition GBX_e (cf : Z * Z) (a : Z) : Prop := False.
Definition GBfail_e (h : hstate) (cf : Z * Z) (h' : hstate) (r : Z) : Prop := False.
Definition GBok_e (h : hstate) (cf : Z * Z) (h' : hstate) (x : gbx) : Prop :=
  let '(c, f) := cf in
  exists (P : nat -> sptr) (sz xs : nat -> Z) (w ht : Z),
    h4 h (c + 112) w /\ h4 h (c + 116) ht /\ 0 <= c + 112 /\ c + 120 <= alloc_ceiling /\
    (forall i, (i < 10)%nat -> In (P i, blen sz i) (user_blocks (h_A h')) /\ ~ In (P i, blen sz i) (user_blocks (h_A h))) /\
    (forall i, (i < 3)%nat -> 1 <= sz i <= 2 ^ 31) /\
    gd0 x = ptr_addr (h_L h') (P 0%nat) /\ gd1 x = ptr_addr (h_L h') (P 1%nat) /\ gd2 x = ptr_addr (h_L h') (P 2%nat) /\
    cells_at h' (tdec_cells c f w ht x (fun i => ptr_addr (h_L h') (P i)) sz xs) /\
    cells_safe x (tdec_cells c f w ht x (fun i => ptr_addr (h_L h') (P i)) sz xs).

Lemma fld_low : forall h1 h2 n a v, 0 <= a -> a + n <= alloc_ceiling -> 0 <= n ->
  (forall b, 0 <= b < alloc_ceiling -> mbyte zsegs (h_mem h2) b = mbyte zsegs (h_mem h1) b) -> fld h1 n a v -> fld h2 n a v.
Proof. intros h1 h2 n a v Ha Hn Hn0 E F k Hk. rewrite E by lia. exact (F k Hk). Qed.

Lemma GBok_e_local : forall h1 h2 h1' h2' cf x, hlow_eq h1 h2 -> hlow_eq h1' h2' -> GBok_e h1 cf h1' x -> GBok_e h2 cf h2' x.
Proof.
intros h1 h2 h1' h2' [c f] x (L1 & A1 & _ & M1) (L2 & A2 & _ & M2)
  (P & sz & xs & w & ht & Hw & Hh & C0 & C1 & Hb & Hs & E0 & E1 & E2 & Hc & Hsafe).
pose proof YM05.alloc_ceiling_val as ACV.
exists P, sz, xs, w, ht. rewrite <- L2. split; [|split; [|split; [exact C0|split; [exact C1|split]]]].
- intros k Hk. rewrite <- M1 by lia. exact (Hw k Hk).
- intros k Hk. rewrite <- M1 by lia. exact (Hh k Hk).
- intros i Hi. rewrite <- A1, <- A2. exact (Hb i Hi).
- split; [exact Hs|]. split; [exact E0|]. split; [exact E1|]. split; [exact E2|]. split; [|exact Hsafe].
  unfold cells_at, cells_safe in *. rewrite Forall_forall in Hc, Hsafe |- *. intros [[a n] v] Hin.
  destruct (Hsafe _ Hin) as (Ha & Hn & Hn0 & _). apply (fld_low h1' h2' n a v Ha Hn Hn0); [|exact (Hc _ Hin)].
  intros b Hb'. symmetry. apply M2. exact Hb'.
Qed.

Lemma GBok_e_hsame : forall h cf hg h' x g, alloc_ceiling <= g ->
  hsame (fun y => g <= y < g + 4 \/ planes x y) hg h' -> GBok_e h cf hg x -> GBok_e h cf h' x.
Proof.
intros h [c f] hg h' x g Hg (L & A & _ & M) (P & sz & xs & w & ht & Hw & Hh & C0 & C1 & Hb & Hs & E0 & E1 & E2 & Hc & Hsafe).
exists P, sz, xs, w, ht. rewrite L, A. split; [exact Hw|]. split; [exact Hh|]. split; [exact C0|]. split; [exact C1|].
split; [exact Hb|]. split; [exact Hs|]. split; [exact E0|]. split; [exact E1|]. split; [exact E2|]. split; [|exact Hsafe].
unfold cells_at, cells_safe in *. rewrite Forall_forall in Hc, Hsafe |- *. intros [[a n] v] Hin.
destruct (Hsafe _ Hin) as (Ha & Hn & Hn0 & Hp). intros k Hk. pose proof YM05.alloc_ceiling_val as ACV.
rewrite (proj1 (M (a + Z.of_nat k) ltac:(lia) ltac:(intros [Q|Q]; [lia | exact (Hp (Z.of_nat k) ltac:(lia) Q)]))).
exact (Hc _ Hin k Hk).
Qed.

End c.
End NativeWorldImage.
