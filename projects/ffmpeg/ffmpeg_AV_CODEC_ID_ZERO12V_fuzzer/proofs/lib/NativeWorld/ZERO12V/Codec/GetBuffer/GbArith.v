(* Experiment 9: the source-level arithmetic of the fuzzer's video get_buffer (tools/target_dec_fuzzer.c:111-161,
   5ab56a36302c) for AV_PIX_FMT_YUV422P16 (47; log2_chroma_w = 1, log2_chroma_h = 0, 2 bytes per component,
   planes 0, 1, 2), in route-H style: Rocq arithmetic over source quantities, no machine words.
     avcodec_align_dimensions2 (libavcodec/utils.c:141-364): w' = FFALIGN(w, 16), h' = FFALIGN(h, 32) (the
       YUV422P16 case: w_align = 16, h_align = 16 * 2; zero12v is not in the "+2 rows" list; lowres = 0),
       linesize_align[0..3] = STRIDE_ALIGN = 8 (no SIMD alignment configured in this build);
     alloc_pixels += w' * h'; refusal (ENOMEM) if it exceeds max_alloc_pixels;
     av_image_fill_linesizes (libavutil/imgutils.c:89-109): linesize = [2 w', 2 ceil(w'/2), 2 ceil(w'/2), 0];
     linesize[i] = FFALIGN(linesize[i], 8) for the nonzero ones;
     av_image_fill_plane_sizes (imgutils.c:111-140): size = [ls0 h', ls1 h', ls2 h', 0];
     buf[i] = av_buffer_allocz(size[i]), data[i] = buf[i]->data for i < 3.
   What the decoder side consumes (Exp7.Y216Spec.gb_ok, exp6's Hpre): with ge_i = data_i + size_i,
     data_i + linesize_i (h - 1) + rowbytes_i <= ge_i, 0 <= linesize_i <= 2^24, and exp3's 1 <= linesize, size. *)
From Stdlib Require Import ZArith Lia.
Open Scope Z_scope.

Definition ffalign (x a : Z) : Z := (x + a - 1) / a * a.     (* FFALIGN for a power of two a and x >= 0 *)
Definition ceil_rshift1 (x : Z) : Z := - ((- x) / 2).        (* AV_CEIL_RSHIFT(x, 1) *)

(* the quantities, from the frame's width/height (w, h) *)
Definition aw (w : Z) : Z := ffalign w 16.
Definition ah (h : Z) : Z := ffalign h 32.
Definition ls0 (w : Z) : Z := ffalign (2 * aw w) 8.
Definition ls12 (w : Z) : Z := ffalign (2 * ceil_rshift1 (aw w)) 8.
Definition sz0 (w h : Z) : Z := ls0 w * ah h.
Definition sz12 (w h : Z) : Z := ls12 w * ah h.
Definition pixels (w h : Z) : Z := aw w * ah h.

Lemma ffalign_bounds : forall x a, 0 <= x -> 0 < a -> x <= ffalign x a <= x + a - 1 /\ ffalign x a mod a = 0.
Proof.
intros x a Hx Ha. unfold ffalign. pose proof (Z.div_mod (x + a - 1) a ltac:(lia)) as D.
pose proof (Z.mod_pos_bound (x + a - 1) a Ha) as M. split; [lia|]. rewrite Z.mod_mul by lia. reflexivity.
Qed.
Lemma ffalign_id : forall x a, 0 < a -> x mod a = 0 -> ffalign x a = x.
Proof.
intros x a Ha Hm. unfold ffalign. apply Z.mod_divide in Hm as [q ->]; [|lia].
replace (q * a + a - 1) with ((a - 1) + q * a) by ring. rewrite Z.div_add by lia.
rewrite Z.div_small by lia. ring.
Qed.

Section q.
Variables w h : Z.
Hypothesis Hw : 1 <= w <= 16384.
Hypothesis Hh : 1 <= h <= 16384.

Lemma aw_facts : w <= aw w <= w + 15 /\ aw w mod 16 = 0 /\ aw w <= 16384.
Proof.
destruct (ffalign_bounds w 16 ltac:(lia) ltac:(lia)) as [B M]. unfold aw. split; [lia|]. split; [exact M|].
unfold aw, ffalign. replace (w + 16 - 1) with (w + 15) by ring.
assert ((w + 15) / 16 < 1025) by (apply Z.div_lt_upper_bound; lia). lia.
Qed.
Lemma ah_facts : h <= ah h <= h + 31 /\ ah h <= 16384.
Proof.
destruct (ffalign_bounds h 32 ltac:(lia) ltac:(lia)) as [B M]. unfold ah. split; [lia|].
unfold ah, ffalign. replace (h + 32 - 1) with (h + 31) by ring.
assert ((h + 31) / 32 < 513) by (apply Z.div_lt_upper_bound; lia). lia.
Qed.
Lemma ls0_eq : ls0 w = 2 * aw w.
Proof. destruct aw_facts as (_ & M & _). unfold ls0. apply ffalign_id; [lia|]. apply Z.mod_divide in M as [q Hq]; [|lia].
  rewrite Hq. replace (2 * (q * 16)) with ((4 * q) * 8) by ring. apply Z.mod_mul. lia. Qed.
Lemma ls12_eq : ls12 w = aw w.
Proof.
destruct aw_facts as (_ & M & _). apply Z.mod_divide in M as [q Hq]; [|lia].
unfold ls12, ceil_rshift1. rewrite Hq.
replace (- (q * 16)) with ((- (8 * q)) * 2) by ring. rewrite Z.div_mul by lia.
replace (2 * - - (8 * q)) with ((2 * q) * 8) by ring. rewrite ffalign_id by (try lia; apply Z.mod_mul; lia). ring.
Qed.

(* the sizes and linesizes are in range: no int / size_t overflow, exp3's [1, 2^31] *)
Theorem gb_ranges :
  1 <= ls0 w <= 2 ^ 24 /\ 1 <= ls12 w <= 2 ^ 24 /\ ls0 w mod 2 = 0 /\ ls12 w mod 2 = 0 /\
  1 <= sz0 w h <= 2 ^ 31 /\ 1 <= sz12 w h <= 2 ^ 31 /\ 0 <= pixels w h <= 2 ^ 28.
Proof.
destruct aw_facts as (A1 & A2 & A3). destruct ah_facts as (H1 & H2). rewrite ls0_eq, ls12_eq.
unfold sz0, sz12, pixels. rewrite ls0_eq, ls12_eq.
apply Z.mod_divide in A2 as [q Hq]; [|lia].
split; [lia|]. split; [lia|]. split; [rewrite Hq; replace (2 * (q * 16)) with ((16 * q) * 2) by ring; apply Z.mod_mul; lia|].
split; [rewrite Hq; replace (q * 16) with ((8 * q) * 2) by ring; apply Z.mod_mul; lia|].
split; [nia|]. split; [nia|]. nia.
Qed.

(* the plane extents gb_ok asks for: data + linesize (h - 1) + rowbytes <= data + size
   (rowbytes: 2 w for the Y plane, w for U and V, as Exp7.Y216Spec.gb_ok states them) *)
Theorem gb_extents : forall d0 d1 d2,
  d0 + ls0 w * (h - 1) + 2 * w <= d0 + sz0 w h /\
  d1 + ls12 w * (h - 1) + w <= d1 + sz12 w h /\
  d2 + ls12 w * (h - 1) + w <= d2 + sz12 w h.
Proof.
intros d0 d1 d2. destruct aw_facts as (A1 & _ & _). destruct ah_facts as (H1 & _).
unfold sz0, sz12. rewrite ls0_eq, ls12_eq.
assert (aw w * (h - 1) + w <= aw w * ah h) by nia. split; [nia|]. split; nia.
Qed.
End q.

Lemma aw_ge16 : forall w, 1 <= w -> 16 <= aw w.
Proof. intros w Hw. unfold aw, ffalign. assert (1 <= (w + 16 - 1) / 16) by (apply Z.div_le_lower_bound; lia). lia. Qed.
Lemma ah_ge32 : forall h, 1 <= h -> 32 <= ah h.
Proof. intros h Hh. unfold ah, ffalign. assert (1 <= (h + 32 - 1) / 32) by (apply Z.div_le_lower_bound; lia). lia. Qed.
