(* SPDX-License-Identifier: MIT *)
(* GbFmt: PROVED (definitions and arithmetic lemmas).
   Content: the buffer-request arithmetic of fuzz_get_buffer2 over the pixel-format record pixfmt
   (width alignment, pixel steps, chroma shifts): plane sizes sz0f / sz12f, linesizes, pixel counts, their bounds.
   Template of the canonical decode-rule set (ProofKit, FFmpeg/Composition/Canon), rendered into a decoder root by
   stage_canon.py as theories/Harness/NativeExecution/Canon/GbFmt.v (logical NativeWorld.Exp.Canon.GbFmt); the only
   substitutions are ZERO12V_fuzzer (binary tag) and ZERO12V (codec library tag).  The decoder-local inputs it imports
   (NativeWorld.Exp.Canon.Params: FMT, CODEC, WAK, STEP, CS, VS, PIXDESC, AL_JT, pf) are written per decoder.
   Generated from runs/canon-template3/src/gen/GbFmt.v by runs/canon-template3/scripts/mk_templates.py
   (history: runs/canon-adapters{,2,3}, runs/canon-template{,2,3}, runs/canon-widen).
   Checked: Dune build at format 7 (CLJR) in a private root copy; scratch compiles at formats 75 and 0 against the
   R210 image with CLJR's get_buffer chain renamed onto it.  No Admitted / Axiom; assumptions of the end theorems:
   Rocq primitives, Classical_Prop.classic, FunctionalExtensionality.functional_extensionality_dep. *)

(** GbFmt WIDENED (2026-11-26, X3b): CLJR's record plus [pf_vshift] (log2_chroma_h): the chroma planes have
    AV_CEIL_RSHIFT(h', vs) rows.  Instances 47/7 and their 16,384-era compatibility lemmas dropped (not used by the
    generic text); [extents_g]'s chroma clause restated over the chroma row count.  Original header:
    GbFmt (2026-11-22, CLJR gb411 port): the buffer-request arithmetic of fuzz_get_buffer2 (tools/target_dec_fuzzer.c,
    fuzz_video_get_buffer, bcbc18326497) for ANY planar three-plane pixel format, as a record of format facts, with
    the instances pix_fmt 47 (YUV422P16, Targa) and pix_fmt 7 (YUV411P, CLJR).  Pure integer arithmetic, no machine
    words, no image, no address; decoder-neutral (ProofKit candidate).

    The format facts ([pixfmt]) are what the code reads for the format:
      avcodec_align_dimensions2 (libavcodec/utils.c:140-364): w' = FFALIGN(w, w_align), h' = FFALIGN(h, h_align)
        (the codec ids of both instances are in none of its special lists, lowres = 0);
      av_image_fill_linesizes (libavutil/imgutils.c:89-109): linesize[0] = bpp0 * w',
        linesize[1] = linesize[2] = cbpp * AV_CEIL_RSHIFT(w', log2_chroma_w), linesize[3] = 0;
      fuzz_video_get_buffer: linesize[i] = FFALIGN(linesize[i], 8) (STRIDE_ALIGN = 8, measured);
      av_image_fill_plane_sizes (imgutils.c:111-140): size[i] = linesize[i] * h' (log2_chroma_h = 0 for both
        instances; a format with log2_chroma_h > 0, or a palette format (PAL8: sizes[1] = 1024, linesize[1] = 0, two
        buffers), is outside this record).
    Measured on the CLJR binary (runs/cljr-gb411/probe_gb.py, evidence, not proof): for pix_fmt 7, w' = FFALIGN(w, 32),
    h' = FFALIGN(h, 32), linesize_align = 8, linesizes [w', w'/4, w'/4, 0], sizes [w' h', w'/4 h', w'/4 h', 0].

    Bounds come from ff_get_buffer's own size check av_image_check_size2(FFALIGN(w, 8), h, max_pixels) with
    max_pixels <= 2^24 (the harness value) ([size2_okN], the Targa BigG/GbArithN form), not from a 16,384 class
    clause.  [GbArith] (16,384 form) is not changed; [pf47]'s functions are its functions ([pf47_aw] ..). *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require GbArith.
Open Scope Z_scope.

Abbreviation ffalign := GbArith.ffalign.

(** ---------- the format record ---------- *)
Record pixfmt := PF {
  pf_id : Z;        (* the AVPixelFormat value stored in ctx->pix_fmt / frame->format *)
  pf_walign : Z;    (* avcodec_align_dimensions2's w_align for this format *)
  pf_halign : Z;    (* its h_align *)
  pf_bpp0 : Z;      (* plane 0: max pixel step (bytes per luma sample) *)
  pf_cbpp : Z;      (* planes 1, 2: max pixel step *)
  pf_cshift : Z;    (* log2_chroma_w *)
  pf_vshift : Z     (* log2_chroma_h *)
}.

Definition ceil_rshift (k x : Z) : Z := - ((- x) / 2 ^ k).      (* AV_CEIL_RSHIFT(x, k) *)

Section f.
Variable pf : pixfmt.
Definition awf (w : Z) : Z := ffalign w (pf_walign pf).
Definition ahf (h : Z) : Z := ffalign h (pf_halign pf).
Definition ls0f (w : Z) : Z := ffalign (pf_bpp0 pf * awf w) 8.
Definition ls12f (w : Z) : Z := ffalign (pf_cbpp pf * ceil_rshift (pf_cshift pf) (awf w)) 8.
Definition sz0f (w h : Z) : Z := ls0f w * ahf h.
Definition chf (h : Z) : Z := ceil_rshift (pf_vshift pf) (ahf h).   (* chroma rows AV_CEIL_RSHIFT(h', vs) *)
Definition sz12f (w h : Z) : Z := ls12f w * chf h.
Definition pixelsf (w h : Z) : Z := awf w * ahf h.
End f.

(** The side conditions under which the closed forms hold and the bounds below follow.  Numeric, decided per
    instance by computation:
      alignments are positive and w_align is a multiple of 2^cshift (the chroma shift is exact on w');
      bpp0 * w_align and cbpp * (w_align / 2^cshift) are multiples of 8 (FFALIGN(., 8) is the identity);
      the alignment slack fits the size-check bounds: bpp * (2^24 + 2^21 (wa + ha) + wa ha) <= 2^28. *)
Definition pf_okb (pf : pixfmt) : bool :=
  let wa := pf_walign pf in let ha := pf_halign pf in let k := pf_cshift pf in
  (1 <=? wa) && (1 <=? ha) && (0 <=? k) && (1 <=? pf_bpp0 pf) && (1 <=? pf_cbpp pf) &&
  (wa mod 2 ^ k =? 0) && ((pf_bpp0 pf * wa) mod 8 =? 0) && ((pf_cbpp pf * (wa / 2 ^ k)) mod 8 =? 0) &&
  (8 <=? wa) && (pf_bpp0 pf * (2 ^ 24 + 2 ^ 21 * (wa + ha) + wa * ha) <=? 2 ^ 28) &&
  (pf_cbpp pf * (2 ^ 24 + 2 ^ 21 * (wa + ha) + wa * ha) <=? 2 ^ 28) &&
  (0 <=? pf_vshift pf) && (pf_vshift pf <=? 5) && (ha mod 2 ^ pf_vshift pf =? 0).

(** ---------- the size check (av_image_check_size2 for pix_fmt NONE), as in Targa BigG/GbArithN ---------- *)
Definition size2_okN (w ht maxp : Z) : Prop :=
  1 <= w < 2 ^ 31 /\ 1 <= ht < 2 ^ 31 /\ (8 * w + 1024) * (ht + 128) < 2 ^ 31 - 1 /\ w * ht <= maxp < 2 ^ 63 - 1.

Lemma size2_dims : forall w' ht mp, size2_okN w' ht mp -> mp <= 2 ^ 24 ->
  1 <= w' < 2 ^ 21 /\ 1 <= ht < 2 ^ 21 /\ w' * ht <= 2 ^ 24.
Proof. intros w' ht mp (H1 & H2 & H3 & H4) Hm. split; [nia|]. split; [nia|]. lia. Qed.

(** ---------- generic facts ---------- *)
Lemma ffalign_mono_div : forall x a b, 0 <= x -> 0 < a -> 0 < b -> b mod a = 0 -> ffalign x a <= ffalign x b.
Proof.
intros x a b Hx Ha Hb Hm. destruct (GbArith.ffalign_bounds x a Hx Ha) as [Ba Ma].
destruct (GbArith.ffalign_bounds x b Hx Hb) as [Bb Mb].
apply Z.mod_divide in Hm as [p Hp]; [|lia]. apply Z.mod_divide in Ma as [qa Hqa]; [|lia].
apply Z.mod_divide in Mb as [qb Hqb]; [|lia].
(* both are multiples of a; ffalign x a is the least multiple of a that is >= x *)
unfold ffalign in *. set (A := (x + a - 1) / a) in *.
assert (HA : a * A <= x + a - 1 < a * (A + 1)).
{ pose proof (Z.div_mod (x + a - 1) a ltac:(lia)). pose proof (Z.mod_pos_bound (x + a - 1) a Ha). unfold A. lia. }
assert (Hq : qb * p * a = (x + b - 1) / b * b) by (rewrite Hqb, Hp; ring).
assert (A <= qb * p) by nia. nia.
Qed.

Section g.
Variable pf : pixfmt.
Hypothesis OK : pf_okb pf = true.

Lemma ok_facts : let wa := pf_walign pf in let ha := pf_halign pf in let k := pf_cshift pf in
  8 <= wa /\ 1 <= ha /\ 0 <= k /\ 1 <= pf_bpp0 pf /\ 1 <= pf_cbpp pf /\
  wa mod 2 ^ k = 0 /\ (pf_bpp0 pf * wa) mod 8 = 0 /\ (pf_cbpp pf * (wa / 2 ^ k)) mod 8 = 0 /\
  pf_bpp0 pf * (2 ^ 24 + 2 ^ 21 * (wa + ha) + wa * ha) <= 2 ^ 28 /\
  pf_cbpp pf * (2 ^ 24 + 2 ^ 21 * (wa + ha) + wa * ha) <= 2 ^ 28 /\
  0 <= pf_vshift pf <= 5 /\ ha mod 2 ^ pf_vshift pf = 0.
Proof.
unfold pf_okb in OK. cbv zeta in *.
repeat match goal with H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?] end.
repeat match goal with H : (_ <=? _) = true |- _ => apply Z.leb_le in H | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H end.
repeat split; assumption.
Qed.

Lemma awf_facts : forall w, 1 <= w ->
  w <= awf pf w <= w + pf_walign pf - 1 /\ awf pf w mod pf_walign pf = 0 /\ pf_walign pf <= awf pf w.
Proof.
intros w Hw. destruct ok_facts as (W8 & _). destruct (GbArith.ffalign_bounds w (pf_walign pf) ltac:(lia) ltac:(lia)) as [B M].
unfold awf. split; [lia|]. split; [exact M|].
unfold ffalign. assert (1 <= (w + pf_walign pf - 1) / pf_walign pf) by (apply Z.div_le_lower_bound; lia). nia.
Qed.
Lemma ahf_facts : forall h, 1 <= h -> h <= ahf pf h <= h + pf_halign pf - 1 /\ pf_halign pf <= ahf pf h.
Proof.
intros h Hh. destruct ok_facts as (_ & H1 & _). destruct (GbArith.ffalign_bounds h (pf_halign pf) ltac:(lia) ltac:(lia)) as [B M].
unfold ahf. split; [lia|].
unfold ffalign. assert (1 <= (h + pf_halign pf - 1) / pf_halign pf) by (apply Z.div_le_lower_bound; lia). nia.
Qed.

Lemma chf_eq : forall h, 1 <= h -> chf pf h = ahf pf h / 2 ^ pf_vshift pf /\ 1 <= ahf pf h / 2 ^ pf_vshift pf <= ahf pf h.
Proof.
intros h Hh. destruct ok_facts as (_ & H1 & _ & _ & _ & _ & _ & _ & _ & _ & (V0 & V1) & Mv).
destruct (ahf_facts h Hh) as (A1 & A2).
assert (P : 0 < 2 ^ pf_vshift pf) by (apply Z.pow_pos_nonneg; lia).
assert (Ma : ahf pf h mod pf_halign pf = 0) by (unfold ahf, ffalign; apply Z.mod_mul; lia).
assert (Mv' : ahf pf h mod 2 ^ pf_vshift pf = 0).
{ apply Z.mod_divide in Ma as [q Hq]; [|lia]. apply Z.mod_divide in Mv as [r Hr]; [|lia]. rewrite Hq, Hr.
  replace (q * (r * 2 ^ pf_vshift pf)) with ((q * r) * 2 ^ pf_vshift pf) by ring. apply Z.mod_mul. lia. }
assert (Hge : 2 ^ pf_vshift pf <= pf_halign pf).
{ apply Z.mod_divide in Mv as [r Hr]; [|lia]. assert (1 <= r) by nia. nia. }
split.
- unfold chf, ceil_rshift. apply Z.mod_divide in Mv' as [q Hq]; [|lia]. rewrite Hq.
  replace (- (q * 2 ^ pf_vshift pf)) with ((- q) * 2 ^ pf_vshift pf) by ring. rewrite !Z.div_mul by lia. ring.
- split; [apply Z.div_le_lower_bound; lia | apply Z.div_le_upper_bound; nia].
Qed.

Lemma ls0f_eq : forall w, 1 <= w -> ls0f pf w = pf_bpp0 pf * awf pf w.
Proof.
intros w Hw. destruct ok_facts as (W8 & _ & _ & _ & _ & _ & M0 & _). destruct (awf_facts w Hw) as (_ & M & _).
unfold ls0f. apply GbArith.ffalign_id; [lia|].
apply Z.mod_divide in M as [q Hq]; [|lia]. rewrite Hq.
replace (pf_bpp0 pf * (q * pf_walign pf)) with (q * (pf_bpp0 pf * pf_walign pf)) by ring.
rewrite Z.mul_mod by lia. rewrite M0. rewrite Z.mul_0_r. reflexivity.
Qed.

(** the chroma width: AV_CEIL_RSHIFT(w', k) = w' / 2^k exactly *)
Lemma crs_eq : forall w, 1 <= w -> ceil_rshift (pf_cshift pf) (awf pf w) = awf pf w / 2 ^ pf_cshift pf.
Proof.
intros w Hw. destruct ok_facts as (W8 & _ & K0 & _ & _ & Mk & _). destruct (awf_facts w Hw) as (_ & M & _).
assert (P : 0 < 2 ^ pf_cshift pf) by (apply Z.pow_pos_nonneg; lia).
apply Z.mod_divide in Mk as [r Hr]; [|lia]. apply Z.mod_divide in M as [q Hq]; [|lia].
unfold ceil_rshift. rewrite Hq, Hr.
replace (- (q * (r * 2 ^ pf_cshift pf))) with ((- (q * r)) * 2 ^ pf_cshift pf) by ring.
replace (q * (r * 2 ^ pf_cshift pf)) with ((q * r) * 2 ^ pf_cshift pf) by ring.
rewrite !Z.div_mul by lia. ring.
Qed.
Lemma ls12f_eq : forall w, 1 <= w -> ls12f pf w = pf_cbpp pf * (awf pf w / 2 ^ pf_cshift pf).
Proof.
intros w Hw. destruct ok_facts as (W8 & _ & K0 & _ & _ & Mk & _ & M1 & _). destruct (awf_facts w Hw) as (_ & M & _).
assert (P : 0 < 2 ^ pf_cshift pf) by (apply Z.pow_pos_nonneg; lia).
unfold ls12f. rewrite crs_eq by exact Hw. apply GbArith.ffalign_id; [lia|].
apply Z.mod_divide in Mk as [r Hr]; [|lia]. apply Z.mod_divide in M as [q Hq]; [|lia].
rewrite Hq. rewrite Hr in M1 |- *. rewrite Z.div_mul in M1 by lia.
replace (q * (r * 2 ^ pf_cshift pf)) with ((q * r) * 2 ^ pf_cshift pf) by ring. rewrite Z.div_mul by lia.
replace (pf_cbpp pf * (q * r)) with (q * (pf_cbpp pf * r)) by ring.
rewrite Z.mul_mod by lia. rewrite M1. rewrite Z.mul_0_r. reflexivity.
Qed.

(** the chroma width w' / 2^k is at least 1 and at most w' *)
Lemma cw_bounds : forall w, 1 <= w -> 1 <= awf pf w / 2 ^ pf_cshift pf <= awf pf w.
Proof.
intros w Hw. destruct ok_facts as (W8 & _ & K0 & _ & _ & Mk & _). destruct (awf_facts w Hw) as (_ & A2 & A3).
assert (P : 1 <= 2 ^ pf_cshift pf) by (assert (0 < 2 ^ pf_cshift pf) by (apply Z.pow_pos_nonneg; lia); lia).
apply Z.mod_divide in Mk as [r Hr]; [|lia]. apply Z.mod_divide in A2 as [q Hq]; [|lia].
assert (Hr1 : 1 <= r) by nia. assert (Hq1 : 1 <= q) by nia.
rewrite Hq, Hr. replace (q * (r * 2 ^ pf_cshift pf)) with ((q * r) * 2 ^ pf_cshift pf) by ring.
rewrite Z.div_mul by lia. split; [nia|]. apply Z.le_mul_diag_r; nia.
Qed.

(** ---------- bounds from the size check (every width; no 16,384 clause) ---------- *)
Section s.
Variables (w h mp : Z).
Hypothesis Hw : 1 <= w.
Hypothesis Hs : size2_okN (ffalign w 8) h mp.
Hypothesis Hm : mp <= 2 ^ 24.

Let dims : 1 <= w < 2 ^ 21 /\ 1 <= h < 2 ^ 21 /\ w * h <= 2 ^ 24.
Proof.
destruct (size2_dims _ _ _ Hs Hm) as (D1 & D2 & D3). destruct (GbArith.ffalign_bounds w 8 ltac:(lia) ltac:(lia)) as [B _].
split; [lia|]. split; [lia|]. assert (w * h <= ffalign w 8 * h) by (apply Z.mul_le_mono_nonneg_r; lia). lia.
Qed.

Theorem dims_of_size2 : 1 <= w < 2 ^ 21 /\ 1 <= h < 2 ^ 21 /\ w * h <= 2 ^ 24.
Proof. exact dims. Qed.

(** the aligned pixel count, w' h' *)
Lemma pixelsf_bound : 1 <= pixelsf pf w h <= 2 ^ 24 + 2 ^ 21 * (pf_walign pf + pf_halign pf) + pf_walign pf * pf_halign pf.
Proof.
destruct dims as (D1 & D2 & D3). destruct ok_facts as (W8 & H1 & _).
destruct (awf_facts w Hw) as (A1 & _ & A3). destruct (ahf_facts h ltac:(lia)) as (B1 & B3).
unfold pixelsf.
assert (P : awf pf w * ahf pf h <= (w + pf_walign pf) * (h + pf_halign pf)) by (apply Z.mul_le_mono_nonneg; lia).
split; nia.
Qed.

Theorem sz_bounds_g : 1 <= sz0f pf w h <= 2 ^ 28 /\ 1 <= sz12f pf w h <= 2 ^ 28.
Proof.
destruct ok_facts as (W8 & H1 & K0 & B0 & C0 & Mk & _ & _ & S0 & S1).
destruct pixelsf_bound as (P1 & P2). destruct dims as (D1 & D2 & D3).
destruct (awf_facts w Hw) as (A1 & A2 & A3). destruct (ahf_facts h ltac:(lia)) as (B1 & B3).
assert (Pk : 1 <= 2 ^ pf_cshift pf) by (assert (0 < 2 ^ pf_cshift pf) by (apply Z.pow_pos_nonneg; lia); lia).
pose proof (cw_bounds w Hw) as Dk.
destruct (chf_eq h ltac:(lia)) as (CE & C1 & C2).
unfold sz0f, sz12f. rewrite CE. rewrite ls0f_eq, ls12f_eq by exact Hw. unfold pixelsf in P1, P2.
assert (Q : awf pf w / 2 ^ pf_cshift pf * ahf pf h <= awf pf w * ahf pf h) by (apply Z.mul_le_mono_nonneg_r; lia).
assert (Q2 : awf pf w / 2 ^ pf_cshift pf * (ahf pf h / 2 ^ pf_vshift pf) <= awf pf w / 2 ^ pf_cshift pf * ahf pf h)
  by (apply Z.mul_le_mono_nonneg_l; lia).
split; split; nia.
Qed.

Theorem ls_bounds_g : 1 <= ls0f pf w <= 2 ^ 28 /\ 1 <= ls12f pf w <= 2 ^ 28 /\
  ls0f pf w * ahf pf h <= 2 ^ 28 /\ ls12f pf w * ahf pf h <= 2 ^ 28.
Proof.
destruct sz_bounds_g as (S0 & _). destruct dims as (D1 & D2 & D3).
destruct (ahf_facts h ltac:(lia)) as (B1 & B3). unfold sz0f in S0.
assert (S1 : 1 <= ls12f pf w * ahf pf h <= 2 ^ 28).
{ destruct ok_facts as (W8 & H1 & K0 & B0 & C0 & Mk & _ & _ & SS0 & SS1 & _).
  destruct pixelsf_bound as (P1 & P2). unfold pixelsf in P1, P2. pose proof (cw_bounds w Hw) as Dk.
  rewrite ls12f_eq by exact Hw.
  assert (Q : awf pf w / 2 ^ pf_cshift pf * ahf pf h <= awf pf w * ahf pf h) by (apply Z.mul_le_mono_nonneg_r; lia).
  split; nia. }
assert (L0 : 1 <= ls0f pf w) by (rewrite ls0f_eq by exact Hw; destruct (awf_facts w Hw) as (_ & _ & A3);
  destruct ok_facts as (W8 & _ & _ & B0 & _); nia).
assert (L1 : 1 <= ls12f pf w).
{ destruct ok_facts as (W8 & H1 & K0 & B0 & C0 & _). rewrite ls12f_eq by exact Hw.
  destruct (cw_bounds w Hw) as (C1 & _). nia. }
split; [split; [exact L0|nia]|]. split; [split; [exact L1|nia]|]. split; lia.
Qed.

(** the plane extents a decoder's success geometry asks for, from row widths that fit the linesizes *)
Theorem extents_g : forall rowY rowC d0 d1 d2, 0 <= rowY <= ls0f pf w -> 0 <= rowC <= ls12f pf w ->
  d0 + ls0f pf w * (h - 1) + rowY <= d0 + sz0f pf w h /\
  d1 + ls12f pf w * (ceil_rshift (pf_vshift pf) h - 1) + rowC <= d1 + sz12f pf w h /\
  d2 + ls12f pf w * (ceil_rshift (pf_vshift pf) h - 1) + rowC <= d2 + sz12f pf w h.
Proof.
intros rowY rowC d0 d1 d2 RY RC. destruct dims as (D1 & D2 & D3). destruct (ahf_facts h ltac:(lia)) as (B1 & B3).
destruct ok_facts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (V0 & V1) & _).
assert (P : 0 < 2 ^ pf_vshift pf) by (apply Z.pow_pos_nonneg; lia).
destruct (chf_eq h ltac:(lia)) as (CE & C1 & C2).
assert (CH : ceil_rshift (pf_vshift pf) h <= ahf pf h / 2 ^ pf_vshift pf).
{ unfold ceil_rshift. assert (-h / 2 ^ pf_vshift pf >= - (ahf pf h / 2 ^ pf_vshift pf)); [|lia].
  assert (- ahf pf h / 2 ^ pf_vshift pf <= - h / 2 ^ pf_vshift pf) by (apply Z.div_le_mono; lia).
  assert (- ahf pf h / 2 ^ pf_vshift pf = - (ahf pf h / 2 ^ pf_vshift pf)).
  { destruct (chf_eq h ltac:(lia)) as (CE' & _). unfold chf, ceil_rshift in CE'. lia. }
  lia. }
assert (CH0 : 1 <= ceil_rshift (pf_vshift pf) h).
{ unfold ceil_rshift. assert (-h / 2 ^ pf_vshift pf < 0) by (apply Z.div_lt_upper_bound; lia). lia. }
unfold sz0f, sz12f. rewrite CE.
assert (E0 : ls0f pf w * (h - 1) + rowY <= ls0f pf w * ahf pf h) by nia.
assert (E1 : ls12f pf w * (ceil_rshift (pf_vshift pf) h - 1) + rowC <= ls12f pf w * (ahf pf h / 2 ^ pf_vshift pf)) by nia.
lia.
Qed.
End s.
End g.
