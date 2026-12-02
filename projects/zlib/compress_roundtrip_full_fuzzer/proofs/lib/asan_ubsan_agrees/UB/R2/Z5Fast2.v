(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.Z5Fast2 — one fast dispatch against slow Steps, up to the dead fields (pc-inflate,           ; Z1's 5a)

    [fast_rel]: from a state at LEN with the fast path's room (have >= 6, left >= 258) and        's invariants,
    [LOAD (inflate_fast (RESTORE w))] equals a slow state reached by [Steps], up to [derase]: the state's saved
    hold / bits and length / offset / extra / back / was, and the call's counters and message. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Fast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Pre.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Main.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Fast.
Local Open Scope Z_scope.

(** ** Erasing the dead fields *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition derase_s (s : inflate_state) : inflate_state :=
  iset_was (iset_back (iset_extra (iset_offset (iset_length (iset_bits (iset_hold s 0) 0) 0) 0) 0) 0) 0.
Definition derase_c (c : icall) : icall :=
  icset_msg (icset_avail_out (icset_next_out (icset_avail_in (icset_next_in c 0) 0) 0) 0) 0.
Definition derase (w : iw) : iw := mkW (derase_s (w_s w)) (derase_c (w_c w)) (w_r w).

Lemma derase_s_of_iclean : forall a b, iclean a = iclean b -> is_mode a = is_mode b -> derase_s a = derase_s b.
Proof.
  intros a b H M. destruct a, b. cbv [iclean derase_s] in *. cbn in M, H |- *. injection H; intros; subst.
  reflexivity.
Qed.

Lemma derase_c_of_crest : forall a b, crest a = crest b -> ic_outbuf a = ic_outbuf b -> derase_c a = derase_c b.
Proof.
  intros a b H O. destruct a, b. cbv [crest derase_c] in *. cbn in O, H |- *. injection H; intros; subst.
  reflexivity.
Qed.

Lemma derase_c_eq : forall a b, ic_input a = ic_input b -> ic_outbuf a = ic_outbuf b ->
  ic_total_in a = ic_total_in b -> ic_total_out a = ic_total_out b -> ic_adler a = ic_adler b ->
  ic_data_type a = ic_data_type b -> derase_c a = derase_c b.
Proof.
  intros a b E1 E2 E3 E4 E5 E6. destruct a, b. cbn in *. subst. reflexivity.
Qed.

Lemma iclean_hold_bits : forall s h b, iclean (iset_bits (iset_hold s h) b) = iclean s.
Proof. intros s h b. destruct s. reflexivity. Qed.

Lemma iclean_mode2 : forall s m, iclean (iset_mode s m) = iclean s.
Proof. intros s m. destruct s. reflexivity. Qed.

(** ** inflate_fast as loop then give-back *)

Definition fx_of (w0 : iw) : ffx :=
  let s := w_s w0 in let c := w_c w0 in let r := w_r w0 in
  let in_ := ic_next_in c in
  let last := in_ + (ic_avail_in c - 5) in
  let out := ic_next_out c in
  let beg := out - (ir_out r - ic_avail_out c) in
  let end_ := out + (ic_avail_out c - 257) in
  mkFX (ic_input c) last beg end_ (is_wsize s) (is_whave s) (is_wnext s) (is_window s)
       (zmask (is_lenbits s)) (zmask (is_distbits s)) (is_sane s).

Definition f0_of (w0 : iw) : ffs :=
  mkF (ic_next_in (w_c w0)) (ic_next_out (w_c w0)) (is_hold (w_s w0)) (is_bits (w_s w0)) 0 0 0 (FOut 0)
      (ic_outbuf (w_c w0)).

Definition gb (w0 : iw) (fm : ffs * option (Z * option Z)) : iw :=
  let s := w_s w0 in let c := w_c w0 in let r := w_r w0 in
  let x := fx_of w0 in
  let '(f, mm) := fm in
  let len := Z.shiftr (f_bits f) 3 in
  let f := fset_in f (f_in f - len) in
  let f := fset_bits f (wrap32 (f_bits f - Z.shiftl len 3)) in
  let f := fset_hold f (Z.land (f_hold f) (zmask (f_bits f))) in
  let c := icset_outbuf c (f_ob f) in
  let c := icset_next_in c (f_in f) in
  let c := icset_next_out c (f_out f) in
  let c := icset_avail_in c ((if f_in f <? x_last x then 5 + (x_last x - f_in f) else 5 - (f_in f - x_last x))) in
  let c := icset_avail_out c ((if f_out f <? x_end x then 257 + (x_end x - f_out f) else 257 - (f_out f - x_end x))) in
  let s := iset_hold s (f_hold f) in
  let s := iset_bits s (f_bits f) in
  let '(s, c) := match mm with
                 | Some (mode, Some msg) => (iset_mode s mode, icset_msg c msg)
                 | Some (mode, None) => (iset_mode s mode, c)
                 | None => (s, c)
                 end in
  mkW s c r.

Lemma inflate_fast_gb : forall w0, inflate_fast w0 =
  gb w0 (fres (fx_of w0) (w_s w0) (Z.to_nat (8 * ic_avail_in (w_c w0) + ic_avail_out (w_c w0) + 80)) (f0_of w0)).
Proof. intros w0. unfold inflate_fast, gb, fres, fx_of, f0_of. rewrite iterZ_nat. reflexivity. Qed.

(** ** The give-back against the slow state *)

Lemma shiftr3 : forall b k, 0 <= b < 8 -> 0 <= k -> Z.shiftr (b + 8 * k) 3 = k.
Proof.
  intros b k Hb Hk. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z.add_comm, Z.mul_comm, Z.div_add_l by lia. rewrite Z.div_small by lia. lia.
Qed.

Lemma hold_mask : forall h s b, 0 <= b < 32 -> 0 <= h < 2 ^ b -> 0 <= s ->
  Z.land (h + s * 2 ^ b) (zmask b) = h.
Proof.
  intros h s b Hb Hh Hs. unfold zmask. rewrite Z.shiftl_1_l.
  assert (E : 2 ^ b - 1 = Z.ones b) by (rewrite Z.ones_equiv; lia).
  rewrite ?wrap32_id by (split; [pose proof (Z.pow_pos_nonneg 2 b ltac:(lia) ltac:(lia)); lia |
                               apply Z.lt_le_trans with (2 ^ b); [lia | apply Z.pow_le_mono_r; lia]]).
  rewrite E, Z.land_ones by lia. rewrite Z.mod_add by (pose proof (Z.pow_pos_nonneg 2 b); lia).
  apply Z.mod_small. exact Hh.
Qed.

Lemma sv_nonneg : forall inp k i, (forall j, i <= j < i + Z.of_nat k -> 0 <= arr_get inp j < 256) -> 0 <= sv inp i k.
Proof.
  intros inp k. induction k as [|k IH]; intros i Hb; cbn [sv]; [lia|].
  pose proof (Hb i ltac:(lia)). pose proof (IH (i + 1) ltac:(intros j Hj; apply Hb; lia)). lia.
Qed.

Section Rel.
  Variable w : iw.

  Lemma gb_rel : forall f' mm v',
    FRc (fx_of (RESTORE w)) (w_s (RESTORE w)) f' v' -> SAME w v' -> ir_bits (w_r v') < 8 ->
    XOK (fx_of (RESTORE w)) (w_s (RESTORE w)) ->
    is_mode (w_s v') = match mm with Some (mode, _) => mode | None => is_mode (w_s (RESTORE w)) end ->
    (forall j, 0 <= j < x_last (fx_of (RESTORE w)) + 5 -> 0 <= arr_get (x_input (fx_of (RESTORE w))) j < 256) ->
    derase (LOAD (gb (RESTORE w) (f', mm))) = derase v'
    /\ is_mode (w_s (LOAD (gb (RESTORE w) (f', mm)))) = is_mode (w_s v').
  Proof.
    intros f' mm v' R Sm Hb X Hm Hby.
    unfold gb. cbv beta iota zeta.
    set (w0 := RESTORE w) in *. set (x := fx_of w0) in *. set (s := w_s w0) in *.
    destruct R as [Rs Rin Rob Rput Rleft Rwr Rav Rah Rbits Rhold Rcl Rfb Rn0 Rinb Rbeg Rroom].
    destruct X as (_ & _ & _ & _ & _ & _ & _ & _ & Xb & Xe & Xl).
    destruct Sm as (Sc & Sin & Sout & Sret).
    set (B := ir_bits (w_r v')) in *. set (N := ir_next (w_r v')) in *. set (H := ir_hold (w_r v')) in *.
    assert (HK : 0 <= f_in f' - N) by lia.
    assert (HB0 : 0 <= B).
    { destruct (Z_lt_le_dec B 0) as [Hn | Hn]; [| exact Hn]. exfalso. rewrite (Z.pow_neg_r 2 B Hn) in Rcl. lia. }
    assert (Elen : Z.shiftr (f_bits f') 3 = f_in f' - N) by (rewrite Rbits; apply shiftr3; lia).
    assert (Ebits : wrap32 (f_bits f' - Z.shiftl (f_in f' - N) 3) = B).
    { rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 3) with 8. rewrite Rbits.
      replace (B + 8 * (f_in f' - N) - (f_in f' - N) * 8) with B by lia. try apply wrap32_id. lia. }
    assert (Ehold : Z.land (f_hold f') (zmask B) = H).
    { rewrite Rhold. apply hold_mask; [lia | exact Rcl | apply sv_nonneg; intros j Hj; apply Hby; lia]. }
    assert (Eai : (if N <? x_last x then 5 + (x_last x - N) else 5 - (N - x_last x)) = ir_have (w_r v')).
    { rewrite ?wrap32_id; destruct (Z.ltb_spec N (x_last x)); lia. }
    assert (Eao : (if f_out f' <? x_end x then 257 + (x_end x - f_out f') else 257 - (f_out f' - x_end x))
                  = ir_left (w_r v')).
    { rewrite ?wrap32_id; destruct (Z.ltb_spec (f_out f') (x_end x)); lia. }
    (* the registers *)
    assert (ER : mkIR N (ir_have (w_r v')) (f_out f') (ir_left (w_r v')) H B (ir_in (w_r w)) (ir_out (w_r w))
                      (ir_ret (w_r w)) = w_r v').
    { rewrite <- Rput, <- Sin, <- Sout, <- Sret. unfold N, H, B. destruct (w_r v'); reflexivity. }
    (* the call *)
    assert (Ci : ic_input (w_c v') = ic_input (w_c w)) by (apply (f_equal ic_input) in Sc; exact Sc).
    assert (Cti : ic_total_in (w_c v') = ic_total_in (w_c w)) by (apply (f_equal ic_total_in) in Sc; exact Sc).
    assert (Cto : ic_total_out (w_c v') = ic_total_out (w_c w)) by (apply (f_equal ic_total_out) in Sc; exact Sc).
    assert (Cad : ic_adler (w_c v') = ic_adler (w_c w)) by (apply (f_equal ic_adler) in Sc; exact Sc).
    assert (Cdt : ic_data_type (w_c v') = ic_data_type (w_c w)) by (apply (f_equal ic_data_type) in Sc; exact Sc).
    (* the state before the break's mode *)
    assert (ES : forall m, is_mode (iset_mode (iset_bits (iset_hold s H) B) m) = is_mode (w_s v') ->
                   derase_s (iset_mode (iset_bits (iset_hold s H) B) m) = derase_s (w_s v')).
    { intros m Em. apply derase_s_of_iclean; [| exact Em]. rewrite iclean_mode2, iclean_hold_bits. symmetry. exact Rs. }
    assert (ES0 : is_mode (iset_bits (iset_hold s H) B) = is_mode (w_s v') ->
                  derase_s (iset_bits (iset_hold s H) B) = derase_s (w_s v')).
    { intros Em. apply derase_s_of_iclean; [| exact Em]. rewrite iclean_hold_bits. symmetry. exact Rs. }
    cbn [fset_in fset_bits fset_hold f_in f_out f_hold f_bits f_ob]. rewrite Elen.
    replace (f_in f' - (f_in f' - N)) with N by lia.
    rewrite Ebits, Ehold, Eai, Eao.
    destruct mm as [[mode [msg|]]|]; unfold LOAD, derase; cbn [w_s w_c w_r wset_r].
    - split; [| exact (eq_sym Hm)]. f_equal; [exact (ES mode (eq_sym Hm)) | | exact ER].
      apply derase_c_eq; cbn; congruence.
    - split; [| exact (eq_sym Hm)]. f_equal; [exact (ES mode (eq_sym Hm)) | | exact ER].
      apply derase_c_eq; cbn; congruence.
    - split; [| exact (eq_sym Hm)]. f_equal; [exact (ES0 (eq_sym Hm)) | | exact ER].
      apply derase_c_eq; cbn; congruence.
  Qed.
End Rel.

(** ** The fast loop's start *)

Section Entry.
  Variable w : iw.
  Hypothesis HL : is_mode (w_s w) = LEN.
  Hypothesis Hh : 6 <= ir_have (w_r w).
  Hypothesis Hl : 258 <= ir_left (w_r w).
  Hypothesis Hn : 0 <= ir_next (w_r w).
  Hypothesis Hp : 0 <= ir_put (w_r w).
  Hypothesis HNI : ir_next (w_r w) + ir_have (w_r w) < rt_bud.
  Hypothesis HNO : ir_put (w_r w) + ir_left (w_r w) < 2 ^ 64.
  Hypothesis Hwr : ir_left (w_r w) <= ir_out (w_r w).
  Hypothesis Hwr2 : ir_out (w_r w) - ir_left (w_r w) <= ir_put (w_r w).
  Hypothesis Hcl : 0 <= ir_hold (w_r w) < 2 ^ ir_bits (w_r w).
  Hypothesis Hb64 : 0 <= ir_bits (w_r w) < 64.
  Hypothesis Hwn : 0 <= is_wnext (w_s w) <= 32768.

  Lemma fx_fields :
    x_last (fx_of (RESTORE w)) = ir_next (w_r w) + ir_have (w_r w) - 5
    /\ x_beg (fx_of (RESTORE w)) = ir_put (w_r w) - (ir_out (w_r w) - ir_left (w_r w))
    /\ x_end (fx_of (RESTORE w)) = ir_put (w_r w) + ir_left (w_r w) - 257
    /\ x_input (fx_of (RESTORE w)) = ic_input (w_c w).
  Proof using rtbud_inst__ Hh Hl Hn HNI HNO Hwr Hwr2 Hcl Hb64.
    unfold fx_of, RESTORE. cbn [w_s w_c w_r x_last x_beg x_end x_input icset_next_out icset_avail_out icset_next_in
      icset_avail_in ic_next_in ic_avail_in ic_next_out ic_avail_out ic_input].
    rewrite ?wrap32_id by lia. repeat split; lia.
  Qed.

  Lemma fast_entry : FR (fx_of (RESTORE w)) (w_s (RESTORE w)) (f0_of (RESTORE w)) w.
  Proof using rtbud_inst__ HL Hh Hl Hn HNI HNO Hwr Hwr2 Hcl Hb64.
    destruct fx_fields as (E1 & E2 & E3 & E4).
    split; [exact HL|]. constructor.
    - unfold RESTORE. cbn [w_s]. symmetry. apply iclean_hold_bits.
    - rewrite E4. reflexivity.
    - reflexivity.
    - reflexivity.
    - cbn [f0_of f_out RESTORE w_c icset_next_out icset_avail_out icset_next_in icset_avail_in ic_next_out]. lia.
    - cbn [f0_of f_out RESTORE w_c icset_next_out icset_avail_out icset_next_in icset_avail_in ic_next_out]. lia.
    - cbn [f0_of f_out RESTORE w_c icset_next_out icset_avail_out icset_next_in icset_avail_in ic_next_out]. lia.
    - cbn [f0_of f_in RESTORE w_c icset_next_out icset_avail_out icset_next_in icset_avail_in ic_next_in]. lia.
    - cbn [f0_of f_in f_bits RESTORE w_c w_s icset_next_out icset_avail_out icset_next_in icset_avail_in ic_next_in
        is_bits iset_bits iset_hold]. lia.
    - change (f_in (f0_of (RESTORE w))) with (ir_next (w_r w)).
      change (f_hold (f0_of (RESTORE w))) with (ir_hold (w_r w)).
      rewrite Z.sub_diag. change (Z.to_nat 0) with O. cbn [sv]. lia.
    - exact Hcl.
    - cbn [f0_of f_bits RESTORE w_s is_bits iset_bits iset_hold]. lia.
    - exact Hn.
    - cbn [f0_of f_in RESTORE w_c icset_next_out icset_avail_out icset_next_in icset_avail_in ic_next_in]. lia.
    - cbn [f0_of f_out RESTORE w_c icset_next_out icset_avail_out icset_next_in icset_avail_in ic_next_out]. lia.
    - cbn [f0_of f_out RESTORE w_c icset_next_out icset_avail_out icset_next_in icset_avail_in ic_next_out]. lia.
  Qed.

  Lemma fast_xok : XOK (fx_of (RESTORE w)) (w_s (RESTORE w)).
  Proof using rtbud_inst__ Hh Hl Hn HNI HNO Hwr Hwr2 Hcl Hb64 Hwn.
    destruct fx_fields as (E1 & E2 & E3 & E4).
    unfold XOK. rewrite E1, E2, E3.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Hwn|]. split; [lia|]. split; lia.
  Qed.

  Lemma fast_guard : f_in (f0_of (RESTORE w)) < x_last (fx_of (RESTORE w))
                     /\ f_out (f0_of (RESTORE w)) < x_end (fx_of (RESTORE w)).
  Proof using rtbud_inst__ Hh Hl Hn HNI HNO Hwr Hwr2 Hcl Hb64.
    destruct fx_fields as (E1 & E2 & E3 & E4). rewrite E1, E3.
    cbn [f0_of f_in f_out RESTORE w_c icset_next_out icset_avail_out icset_next_in icset_avail_in ic_next_in
      ic_next_out]. lia.
  Qed.

  Variable fl : Z.
  Hypothesis HTl : TabOK (w_s w) (is_lencode (w_s w)) (is_lenbits (w_s w)) true.
  Hypothesis HTd : TabOK (w_s w) (is_distcode (w_s w)) (is_distbits (w_s w)) false.
  Hypothesis Hsane : is_sane (w_s w) <> 0.
  Hypothesis Hby : forall i, 0 <= i < ir_next (w_r w) + ir_have (w_r w) -> 0 <= arr_get (ic_input (w_c w)) i < 256.
  Hypothesis Hbb : ir_bits (w_r w) < 8 \/ ir_bits (w_r w) < s1_lcons (w_s w) (ir_hold (w_r w)).

  Theorem fast_rel : exists v', Steps ivar_slow fl w v'
    /\ derase (LOAD (inflate_fast (RESTORE w))) = derase v'
    /\ is_mode (w_s (LOAD (inflate_fast (RESTORE w)))) = is_mode (w_s v').
  Proof.
    destruct fx_fields as (E1 & E2 & E3 & E4).
    rewrite inflate_fast_gb.
    set (x := fx_of (RESTORE w)) in *. set (s := w_s (RESTORE w)) in *. set (f0 := f0_of (RESTORE w)).
    assert (HTl' : TabOK s (is_lencode s) (is_lenbits s) true) by exact (TabOK_codes (w_s w) s _ _ _ eq_refl HTl).
    assert (HTd' : TabOK s (is_distcode s) (is_distbits s) false) by exact (TabOK_codes (w_s w) s _ _ _ eq_refl HTd).
    assert (Hby' : forall i, 0 <= i < x_last x + 5 -> 0 <= arr_get (x_input x) i < 256).
    { intros i Hi. rewrite E4. apply Hby. rewrite E1 in Hi. lia. }
    pose proof fast_xok as HX. fold x s in HX.
    pose proof fast_entry as HF0. fold x s f0 in HF0.
    destruct fast_guard as (G1 & G2). fold x f0 in G1, G2.
    remember (Z.to_nat (8 * ic_avail_in (w_c (RESTORE w)) + ic_avail_out (w_c (RESTORE w)) + 80)) as N eqn:EN.
    destruct N as [|n].
    { exfalso. unfold RESTORE in EN. cbn [w_c icset_next_out icset_avail_out icset_next_in icset_avail_in ic_avail_in
        ic_avail_out] in EN. lia. }
    destruct (loop_sim fl x s HTl' HTd' HX Hsane Hby' n f0 w HF0 G1 G2 Hbb) as (v' & FE).
    destruct (fres x s (S n) f0) as [f' mm] eqn:Ef.
    destruct FE as (S' & Sm & B' & R').
    exists v'. split; [exact S'|].
    destruct mm as [[mode msg]|].
    - destruct R' as (M' & R'' & _). exact (gb_rel w f' (Some (mode, msg)) v' R'' Sm B' HX M' Hby').
    - destruct R' as (M' & R''). apply (gb_rel w f' None v' R'' Sm B' HX); [| exact Hby'].
      rewrite M'. symmetry. exact HL.
  Qed.
End Entry.

End RtBudS.
