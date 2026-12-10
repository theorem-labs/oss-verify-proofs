(* Experiment 11, task 3: the CORRECTED ff_get_buffer obligation for the fuzzer harness (exp8's
   GbSpec.FF_GET_BUFFER_OBLIGATION had four groups of facts missing or false, found by exp3 round 2, RESULT.md 8.6):
     1. frame->flags (offset 276): written on success (|= AV_FRAME_FLAG_DISCARD when last_pkt_props carries
        AV_PKT_FLAG_DISCARD) and reset on failure, so (276, 4) joins the write set; pict_type (120) is reset on
        failure, so (120, 4) joins too.  FRAME_W2 = FRAME_W ++ [(120,4); (276,4)].
     2. success: the colour properties (280..296), alpha_mode (416) = the context's (156/144/148/152/160, 860); the
        sample aspect ratio (124) = the context's (128) when av_image_check_sar accepts it, else {0, 1};
     3. success: pts (136) and duration (408) = last_pkt_props' (avctx->internal (40) -> last_pkt_props (56): pts at
        +8, duration at +64; its flags at +40);
     4. failure: every FRAME_W2 field holds get_frame_defaults' value (exp3's FRAME_DEFAULTS), pict_type = flags = 0.
   Then the bridge to exp3's decode outcomes is re-proved from y216_holds_closed against the corrected obligation:
   tdec_out2_holds covers BOTH the success outcome and the ff_get_buffer-failure outcome (exp8's tdec_ok_holds had
   assumed a never-failing ff_get_buffer: GBfail_e = False). *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import Conseq.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbHarness GbFuzz.
Import ListNotations.
Open Scope Z_scope.

Definition FRAME_W2 : list (Z * Z) := FRAME_W ++ [(120, 4); (276, 4)].
(* get_frame_defaults' values on FRAME_W2 (offset, length, unsigned value); f + 0 for extended_data = frame->data *)
Definition frame_defaults (f : Z) : list (Z * Z * Z) :=
  [(0, 64, 0); (64, 32, 0); (96, 8, f); (104, 4, 0); (108, 4, 0); (116, 4, 2 ^ 32 - 1); (120, 4, 0); (124, 8, 2 ^ 32);
   (136, 8, 2 ^ 63); (168, 8, 0); (184, 64, 0); (276, 4, 0); (280, 4, 0); (284, 4, 2); (288, 4, 2); (292, 4, 2);
   (296, 4, 0); (376, 8, 0); (408, 8, 0); (416, 4, 0)].

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section c. Context {rc : RunCeil}.

Definition fldL (h : hstate) (n a v : Z) : Prop := 0 <= a /\ a + n <= alloc_ceiling /\ 0 <= n /\ fld h n a v.
(* copied h h' l: for each (src, dst, n), dst in h' holds the n-byte value src held in h *)
Definition copied (h h' : hstate) (l : list (Z * Z * Z)) : Prop :=
  Forall (fun t => let '(sa, da, n) := t in exists v, fldL h n sa v /\ fldL h' n da v) l.
Definition noplanes (x : gbx) (l : list (Z * Z)) : Prop :=
  Forall (fun t => let '(a, n) := t in forall k, 0 <= k < n -> ~ planes x (a + k)) l.

(* the exact frame properties of a successful call (groups 1-3).  sar_ok w ht s: av_image_check_sar(w, ht, s) >= 0
   (a parameter: av_image_check_sar is not modelled here) *)
Variable sar_ok : Z -> Z -> Z -> Prop.
Definition exact_ok (h : hstate) (cf : Z * Z) (h' : hstate) (x : gbx) : Prop :=
  let '(c, f) := cf in
  exists avci lpp fl pfl s w ht,
    fldL h 8 (c + 40) avci /\ fldL h 8 (avci + 56) lpp /\ fldL h 4 (f + 276) fl /\ fldL h 4 (lpp + 40) pfl /\
    fldL h 4 (c + 112) w /\ fldL h 4 (c + 116) ht /\ fldL h 8 (c + 128) s /\
    fldL h' 4 (f + 276) (Z.lor fl (Z.land pfl 4)) /\
    copied h h' [(c + 156, f + 280, 4); (c + 144, f + 284, 4); (c + 148, f + 288, 4); (c + 152, f + 292, 4);
                 (c + 160, f + 296, 4); (c + 860, f + 416, 4); (lpp + 8, f + 136, 8); (lpp + 64, f + 408, 8);
                 (f + 120, f + 120, 4)] /\
    (sar_ok w ht s -> fldL h' 8 (f + 124) s) /\ (~ sar_ok w ht s -> fldL h' 8 (f + 124) (2 ^ 32)) /\
    noplanes x [(f + 276, 4); (f + 124, 8); (f + 280, 20); (f + 416, 4); (f + 136, 8); (f + 408, 8); (f + 120, 4)].
Definition GBfp_e2 (cf : Z * Z) (a : Z) : Prop :=
  let '(c, f) := cf in
  (exists o n, In (o, n) FRAME_W2 /\ f + o <= a < f + o + n) \/ c + 140 <= a < c + 144 \/ ALLOC_PIXELS <= a < ALLOC_PIXELS + 8.
Definition GBok_e2 (h : hstate) (cf : Z * Z) (h' : hstate) (x : gbx) : Prop := GBok_e h cf h' x /\ exact_ok h cf h' x.
Definition GBfail_fuzz2 (h : hstate) (cf : Z * Z) (h' : hstate) (r : Z) : Prop :=
  GBfail_fuzz h cf h' r /\ let '(_, f) := cf in Forall (fun t => let '(o, n, v) := t in fldL h' n (f + o) v) (frame_defaults f).

Variable GBstk : Z.
Variable GBpre : hstate -> Z * Z -> Prop.
Definition S_ff_get_buffer_fuzz2 : scontract (Z * Z * Z * Z) :=
  @S_ff_get_buffer native_image_ctx rc GBstk GBpre GBfp_e2 GBX_e GBfail_fuzz2 GBok_e2.
Definition FF_GET_BUFFER_OBLIGATION2 (API : AllocAPI B) : Prop :=
  s_holds API S_ff_get_buffer_fuzz2 FF_GET_BUFFER_PC.

(* ---------- locality and transport (what y216_holds_closed and the bridge need) ---------- *)
Lemma fldL_low : forall h1 h2 n a v, (forall b, 0 <= b < alloc_ceiling -> mbyte zsegs (h_mem h2) b = mbyte zsegs (h_mem h1) b) ->
  fldL h1 n a v -> fldL h2 n a v.
Proof. intros h1 h2 n a v E (H0 & H1 & H2 & F). split; [exact H0|]. split; [exact H1|]. split; [exact H2|]. exact (fld_low h1 h2 n a v H0 H1 H2 E F). Qed.
Lemma copied_low : forall h1 h2 h1' h2' l, (forall b, 0 <= b < alloc_ceiling -> mbyte zsegs (h_mem h2) b = mbyte zsegs (h_mem h1) b) ->
  (forall b, 0 <= b < alloc_ceiling -> mbyte zsegs (h_mem h2') b = mbyte zsegs (h_mem h1') b) -> copied h1 h1' l -> copied h2 h2' l.
Proof.
intros h1 h2 h1' h2' l E E' H. unfold copied in *. rewrite Forall_forall in H |- *. intros [[sa da] n] Hin.
destruct (H _ Hin) as (v & A1 & A2). exists v. split; [exact (fldL_low _ _ _ _ _ E A1) | exact (fldL_low _ _ _ _ _ E' A2)].
Qed.
Lemma exact_ok_local : forall h1 h2 h1' h2' cf x, hlow_eq h1 h2 -> hlow_eq h1' h2' -> exact_ok h1 cf h1' x -> exact_ok h2 cf h2' x.
Proof.
intros h1 h2 h1' h2' [c f] x (_ & _ & _ & M1) (_ & _ & _ & M2) (avci & lpp & fl & pfl & s & w & ht & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & Cp & S1 & S2 & Np).
assert (E : forall b, 0 <= b < alloc_ceiling -> mbyte zsegs (h_mem h2) b = mbyte zsegs (h_mem h1) b) by (intros b Hb; symmetry; apply M1; exact Hb).
assert (E' : forall b, 0 <= b < alloc_ceiling -> mbyte zsegs (h_mem h2') b = mbyte zsegs (h_mem h1') b) by (intros b Hb; symmetry; apply M2; exact Hb).
exists avci, lpp, fl, pfl, s, w, ht.
repeat (split; [apply (fldL_low _ _ _ _ _ E); assumption|]).
split; [apply (fldL_low _ _ _ _ _ E'); exact F8|]. split; [exact (copied_low _ _ _ _ _ E E' Cp)|].
split; [intros Q; exact (fldL_low _ _ _ _ _ E' (S1 Q))|]. split; [intros Q; exact (fldL_low _ _ _ _ _ E' (S2 Q)) | exact Np].
Qed.
Lemma GBok_e2_local : forall h1 h2 h1' h2' cf x, hlow_eq h1 h2 -> hlow_eq h1' h2' -> GBok_e2 h1 cf h1' x -> GBok_e2 h2 cf h2' x.
Proof. intros h1 h2 h1' h2' cf x H1 H2 [A B']. split; [exact (GBok_e_local _ _ _ _ cf x H1 H2 A) | exact (exact_ok_local _ _ _ _ cf x H1 H2 B')]. Qed.
Lemma GBfail_fuzz2_local : forall h1 h2 h1' h2' cf r, hlow_eq h1 h2 -> hlow_eq h1' h2' -> GBfail_fuzz2 h1 cf h1' r -> GBfail_fuzz2 h2 cf h2' r.
Proof.
intros h1 h2 h1' h2' [c f] r (L1 & A1 & _ & M1) (L2 & A2 & _ & M2) ((Hr & Hb) & Hd).
assert (E' : forall b, 0 <= b < alloc_ceiling -> mbyte zsegs (h_mem h2') b = mbyte zsegs (h_mem h1') b) by (intros b Hb'; symmetry; apply M2; exact Hb').
split; [split; [exact Hr | rewrite <- A1, <- A2; exact Hb]|].
rewrite Forall_forall in Hd |- *. intros [[o n] v] Hin. exact (fldL_low _ _ _ _ _ E' (Hd _ Hin)).
Qed.
(* across the final hsame of y216 (the got_frame cell above the ceiling, the planes) *)
Lemma exact_ok_hsame : forall h cf hg h' x g, alloc_ceiling <= g ->
  hsame (fun y => g <= y < g + 4 \/ planes x y) hg h' -> exact_ok h cf hg x -> exact_ok h cf h' x.
Proof.
intros h [c f] hg h' x g Hg (_ & _ & _ & M) (avci & lpp & fl & pfl & s & w & ht & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & Cp & S1 & S2 & Np).
pose proof YM05.alloc_ceiling_val as ACV.
assert (T : forall n a v, (forall k, 0 <= k < n -> ~ planes x (a + k)) -> fldL hg n a v -> fldL h' n a v).
{ intros n a v Hp (H0 & H1 & H2 & F). split; [exact H0|]. split; [exact H1|]. split; [exact H2|]. intros k Hk.
  rewrite (proj1 (M (a + Z.of_nat k) ltac:(lia) ltac:(intros [Q|Q]; [lia | exact (Hp (Z.of_nat k) ltac:(lia) Q)]))). exact (F k Hk). }
unfold noplanes in Np. inversion Np as [|? ? N1 Np2]; subst. inversion Np2 as [|? ? N2 Np3]; subst.
inversion Np3 as [|? ? N3 Np4]; subst. inversion Np4 as [|? ? N4 Np5]; subst. inversion Np5 as [|? ? N5 Np6]; subst.
inversion Np6 as [|? ? N6 Np7]; subst. inversion Np7 as [|? ? N7 _]; subst.
exists avci, lpp, fl, pfl, s, w, ht. repeat (split; [assumption|]).
split; [exact (T _ _ _ N1 F8)|]. split.
- unfold copied in *. inversion Cp as [|? ? C1 Cp2]; subst. inversion Cp2 as [|? ? C2 Cp3]; subst. inversion Cp3 as [|? ? C3 Cp4]; subst.
  inversion Cp4 as [|? ? C4 Cp5]; subst. inversion Cp5 as [|? ? C5 Cp6]; subst. inversion Cp6 as [|? ? C6 Cp7]; subst.
  inversion Cp7 as [|? ? C7 Cp8]; subst. inversion Cp8 as [|? ? C8 Cp9]; subst. inversion Cp9 as [|? ? C9 _]; subst.
  repeat constructor;
    [ destruct C1 as (v & A & Bq); exists v; split; [exact A | apply T; [intros k Hk; apply N3; lia | exact Bq]]
    | destruct C2 as (v & A & Bq); exists v; split; [exact A | apply T; [intros k Hk; replace (f + 284 + k) with (f + 280 + (4 + k)) by lia; apply N3; lia | exact Bq]]
    | destruct C3 as (v & A & Bq); exists v; split; [exact A | apply T; [intros k Hk; replace (f + 288 + k) with (f + 280 + (8 + k)) by lia; apply N3; lia | exact Bq]]
    | destruct C4 as (v & A & Bq); exists v; split; [exact A | apply T; [intros k Hk; replace (f + 292 + k) with (f + 280 + (12 + k)) by lia; apply N3; lia | exact Bq]]
    | destruct C5 as (v & A & Bq); exists v; split; [exact A | apply T; [intros k Hk; replace (f + 296 + k) with (f + 280 + (16 + k)) by lia; apply N3; lia | exact Bq]]
    | destruct C6 as (v & A & Bq); exists v; split; [exact A | apply T; [exact N4 | exact Bq]]
    | destruct C7 as (v & A & Bq); exists v; split; [exact A | apply T; [exact N5 | exact Bq]]
    | destruct C8 as (v & A & Bq); exists v; split; [exact A | apply T; [exact N6 | exact Bq]]
    | destruct C9 as (v & A & Bq); exists v; split; [exact A | apply T; [exact N7 | exact Bq]] ].
- split; [intros Q; exact (T _ _ _ N2 (S1 Q))|]. split; [intros Q; exact (T _ _ _ N2 (S2 Q)) | exact Np].
Qed.

End c.
End NativeWorldImage.
