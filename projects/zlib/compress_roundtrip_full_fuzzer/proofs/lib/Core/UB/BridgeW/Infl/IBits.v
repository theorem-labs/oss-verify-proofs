(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                      (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(* BridgeW twin of                      (md5                                 ), pc-inflate           , I3a; module paths only *)
(** * Bridge.Infl.IBits — pair I4 of           the inflate bit accumulator and the two-level
    table decode, S5 vs RT.

    S5 keeps the reader in its registers
    ([ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next]/[ir_have]/[ir_hold]/[ir_bits]) over the call's input array; RT
      in a [BR].  [brel w b] relates them.  Each S5 macro
    ([PULLBYTE], [NEEDBITS], [BITS], [HOLD], [DROPBITS], [INITBITS], [BYTEBITS], [DECODE1],
    [DECODE2]) is shown to move S5's registers exactly as RT's matching function moves the
    [BR], in the form [macro w = ARun v (wset_r w (setbr (w_r w) b'))], so an arm's proof
    rewrites each macro in place.

    S5 wraps [hold] to 64 bits and [bits]/[have] to 32; RT computes on [Z].  They agree
    because [bits <= 39], [hold < 2^bits] and the input stays below [2^32] bytes.  S5's
    [NEEDBITS] and [DECODE] loops have fuel 8 and fall through quietly when it runs out;
    RT's fail.  8 is enough because a request is at most 32 bits and, under [tview], a
    table entry needs at most 15. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.BridgeM.S5IFields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** S5's reader registers and input against RT's [BR]. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition brel (w : ubsan_halts.ZlibSpec.zmodel.InflateState.iw) (b : ZBitsIn.BR) : Prop :=
  let r := ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w in let c := ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w in
  ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold r = ZBitsIn.br_hold b /\
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits r = ZBitsIn.br_bits b
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next r = ZBitsIn.br_next b /\
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have r = ZBitsIn.br_have b
  /\ 0 <= ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next r /\ 0 <= ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have r
    /\ ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next r + ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have r < rt_bud
  /\ 0 <= ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits r <= 39 /\ 0 <=
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold r < 2 ^ ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits r
  /\ (forall i, 0 <= i -> arr_get (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input c) i = ZBitsIn.br_in b i /\ 0 <=
    ZBitsIn.br_in b i < 256).

(** S5's registers once RT's reader has moved to [b]. *)
Definition setbr (r : ubsan_halts.ZlibSpec.zmodel.InflateState.iregs) (b : ZBitsIn.BR) :
  ubsan_halts.ZlibSpec.zmodel.InflateState.iregs :=
  ubsan_halts.ZlibSpec.zmodel.InflateState.mkIR (ZBitsIn.br_next b) (ZBitsIn.br_have b)
    (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r) (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left r)
    (ZBitsIn.br_hold b) (ZBitsIn.br_bits b)
          (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_in r) (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out r)
            (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_ret r).

Definition wbr (w : ubsan_halts.ZlibSpec.zmodel.InflateState.iw) (b : ZBitsIn.BR) :
  ubsan_halts.ZlibSpec.zmodel.InflateState.iw := ubsan_halts.ZlibSpec.zmodel.InflateState.wset_r w (setbr
  (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) b).

(** [icore] carries [brel] for RT's live reader. *)
Lemma icore_brel : forall w q, icore w q -> brel w (UB.Spec.PngModel.Inflate.q_br q).
Proof.
  intros w q H. unfold icore, iw_rel in H. cbv zeta in H.
  destruct H as ((_ & Hh & Hb & Hn & Hv & Hn0 & Hv0 & _) & _ & Hbr & Hhr & _ & Hin & _ & _ & Hnv & _).
  exact (conj Hh (conj Hb (conj Hn (conj Hv (conj Hn0 (conj Hv0 (conj Hnv (conj Hbr (conj Hhr Hin))))))))).
Qed.

(* ------------------------------------------------------------------------- *)
(* Kit                                                                       *)
(* ------------------------------------------------------------------------- *)

Lemma iregs_ext : forall r1 r2 : ubsan_halts.ZlibSpec.zmodel.InflateState.iregs,
  ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next r1 = ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next r2 ->
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have r1 = ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have r2 ->
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r1 = ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r2 ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left r1 = ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left r2 ->
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold r1 = ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold r2 ->
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits r1 = ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits r2 ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.ir_in r1 = ubsan_halts.ZlibSpec.zmodel.InflateState.ir_in r2 ->
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out r1 = ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out r2 ->
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_ret r1 = ubsan_halts.ZlibSpec.zmodel.InflateState.ir_ret r2 -> r1 = r2.
Proof. intros [] []; cbn; intros; subst; reflexivity. Qed.

Lemma iw_eta_r : forall w r, ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w = r ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.wset_r w r = w.
Proof. intros [s c r0] r H. cbn in H. subst. reflexivity. Qed.

Lemma wbr_s : forall w b, ubsan_halts.ZlibSpec.zmodel.InflateState.w_s (wbr w b) =
  ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w.
Proof. intros. unfold wbr. autorewrite with s5w. reflexivity. Qed.
Lemma wbr_c : forall w b, ubsan_halts.ZlibSpec.zmodel.InflateState.w_c (wbr w b) =
  ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w.
Proof. intros. unfold wbr. autorewrite with s5w. reflexivity. Qed.
Lemma wbr_r : forall w b, ubsan_halts.ZlibSpec.zmodel.InflateState.w_r (wbr w b) = setbr
  (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) b.
Proof. intros. unfold wbr. autorewrite with s5w. reflexivity. Qed.
Lemma wbr_wbr : forall w b1 b2, wbr (wbr w b1) b2 = wbr w b2.
Proof. reflexivity. Qed.

End RtBudS.
Ltac setbr_cbn :=
  cbn [setbr ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_in ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out
       ubsan_halts.ZlibSpec.zmodel.InflateState.ir_ret ZBitsIn.br_in ZBitsIn.br_next ZBitsIn.br_have ZBitsIn.br_hold
         ZBitsIn.br_bits ZBitsIn.br_dropbits ZBitsIn.br_initbits].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma wbr_id : forall w b, brel w b -> wbr w b = w.
Proof.
  intros w b (Hh & Hbt & Hn & Hv & _).
  unfold wbr. apply iw_eta_r. apply iregs_ext; setbr_cbn; congruence.
Qed.

(** [brel] for the moved reader, from the facts about the new [BR]. *)
Lemma brel_wbr : forall w b b',
  brel w b -> ZBitsIn.br_in b' = ZBitsIn.br_in b ->
  0 <= ZBitsIn.br_next b' -> 0 <= ZBitsIn.br_have b' -> ZBitsIn.br_next b' + ZBitsIn.br_have b' < rt_bud ->
  0 <= ZBitsIn.br_bits b' <= 39 -> 0 <= ZBitsIn.br_hold b' < 2 ^ ZBitsIn.br_bits b' ->
  brel (wbr w b') b'.
Proof.
  intros w b b' Hb Hin Hn Hv Hnv Hbt Hh.
  destruct Hb as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hi).
  unfold brel. cbv zeta. rewrite wbr_r, wbr_c. setbr_cbn. rewrite Hin.
  exact (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
          (conj Hn (conj Hv (conj Hnv (conj Hbt (conj Hh Hi))))))))).
Qed.

Lemma abind_ARun : forall {A B} (m : ubsan_halts.ZlibSpec.zmodel.InflateState.AM A) (f : A ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.AM B) w a w',
  m w = ubsan_halts.ZlibSpec.zmodel.InflateState.ARun a w' -> ubsan_halts.ZlibSpec.zmodel.InflateState.abind m f w = f a
    w'.
Proof. intros A B m f w a w' H. unfold ubsan_halts.ZlibSpec.zmodel.InflateState.abind. rewrite H. reflexivity. Qed.

Lemma pull_bound : forall h n x, 0 <= n -> 0 <= h < 2 ^ n -> 0 <= x < 256 ->
  0 <= h + x * 2 ^ n < 2 ^ (n + 8).
Proof.
  intros h n x Hn Hh Hx. rewrite Z.pow_add_r by lia.
  assert (0 < 2 ^ n) by (apply Z.pow_pos_nonneg; lia). change (2 ^ 8) with 256. nia.
Qed.

Lemma shiftr_bound : forall h m n, 0 <= n <= m -> 0 <= h < 2 ^ m -> 0 <= Z.shiftr h n < 2 ^ (m - n).
Proof.
  intros h m n Hn Hh. rewrite Z.shiftr_div_pow2 by lia.
  assert (0 < 2 ^ n) by (apply Z.pow_pos_nonneg; lia).
  split; [apply Z.div_pos; lia|].
  apply Z.div_lt_upper_bound; [lia|]. rewrite <- Z.pow_add_r by lia.
  replace (n + (m - n)) with m by lia. lia.
Qed.

Lemma land_mask_range : forall hold n, 0 <= n -> 0 <= Z.land hold (Z.shiftl 1 n - 1) < 2 ^ n.
Proof.
  intros hold n Hn. rewrite Z.shiftl_1_l.
  replace (2 ^ n - 1) with (Z.ones n) by (rewrite Z.ones_equiv; lia).
  rewrite Z.land_ones by lia. apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia.
Qed.

Lemma sub_index_range : forall hold cb op, 0 <= cb -> 0 <= op ->
  0 <= Z.shiftr (Z.land hold (Z.shiftl 1 (cb + op) - 1)) cb < 2 ^ op.
Proof.
  intros hold cb op Hc Ho.
  pose proof (land_mask_range hold (cb + op) ltac:(lia)) as H.
  pose proof (shiftr_bound _ (cb + op) cb ltac:(lia) H) as H2.
  replace (cb + op - cb) with op in H2 by lia. exact H2.
Qed.

(** S5's [BITS] index is RT's [br_bits_of] for requests of at most 32 bits. *)
Lemma bitsv_eq : forall hold n, 0 <= n <= 32 ->
  ubsan_halts.ZlibSpec.zmodel.InflateArms.BITSv hold n = Z.land hold (Z.shiftl 1 n - 1).
Proof.
  intros hold n Hn. unfold ubsan_halts.ZlibSpec.zmodel.InflateArms.BITSv,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZlibSpec.zmodel.InflateFast.zmask.
  rewrite Z.shiftl_1_l.
  assert (Hp : 0 < 2 ^ n) by (apply Z.pow_pos_nonneg; lia).
  assert (Hp32 : 2 ^ n <= 2 ^ 32) by (apply Z.pow_le_mono_r; lia).
  rewrite ?(wrap32_id (2 ^ n - 1)) by lia.
  unfold wrap32.
  replace (2 ^ n - 1) with (Z.ones n) by (rewrite Z.ones_equiv; lia).
  change 4294967295 with (Z.ones 32).
  rewrite (Z.land_ones hold 32) by lia.
  rewrite !Z.land_ones by lia.
  apply Z.mod_mod_divide. exists (2 ^ (32 - n)). rewrite <- Z.pow_add_r by lia. f_equal; lia.
Qed.

(** S5's packed table entries read back. *)
Lemma enc_op : forall h, code_rng h -> ubsan_halts.ZlibSpec.zmodel.InflateState.code_op (Base.code_enc h) = Base.c_op h.
Proof.
  intros h (Ho & Hb & Hv). unfold ubsan_halts.ZlibSpec.zmodel.InflateState.code_op, Base.code_enc.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2 ^ 8) with 256.
  symmetry. apply Z.mod_unique with (q := Base.c_bits h + 256 * Base.c_val h); lia.
Qed.

Lemma enc_bits : forall h, code_rng h -> ubsan_halts.ZlibSpec.zmodel.InflateState.code_bits (Base.code_enc h) =
  Base.c_bits h.
Proof.
  intros h (Ho & Hb & Hv). unfold ubsan_halts.ZlibSpec.zmodel.InflateState.code_bits, Base.code_enc.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
  rewrite <- (Z.div_unique (Base.c_op h + 256 * Base.c_bits h + 65536 * Base.c_val h) 256
                (Base.c_bits h + 256 * Base.c_val h) (Base.c_op h)) by lia.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2 ^ 8) with 256.
  symmetry. apply Z.mod_unique with (q := Base.c_val h); lia.
Qed.

Lemma enc_val : forall h, code_rng h -> ubsan_halts.ZlibSpec.zmodel.InflateState.code_val (Base.code_enc h) = Base.c_val
  h.
Proof.
  intros h (Ho & Hb & Hv). unfold ubsan_halts.ZlibSpec.zmodel.InflateState.code_val, Base.code_enc.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 16) with 65536.
  rewrite <- (Z.div_unique (Base.c_op h + 256 * Base.c_bits h + 65536 * Base.c_val h) 65536
                (Base.c_val h) (Base.c_op h + 256 * Base.c_bits h)) by lia.
  change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. change (2 ^ 16) with 65536.
  apply Z.mod_small. lia.
Qed.

(** One-step unfoldings of S5's two fuelled loops. *)
Lemma needbits_k_S : forall k n w, InflateArmsU.NEEDBITS_k (S k) n w =
  if ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) <? n then
    ubsan_halts.ZlibSpec.zmodel.InflateState.abind InflateArmsU.PULLBYTE (fun _ => InflateArmsU.NEEDBITS_k k n) w
  else ubsan_halts.ZlibSpec.zmodel.InflateState.ARun tt w.
Proof.
  intros k n w.
  change (InflateArmsU.NEEDBITS_k (S k) n w) with
    ((if ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) <? n then
      ubsan_halts.ZlibSpec.zmodel.InflateState.abind InflateArmsU.PULLBYTE (fun _ => InflateArmsU.NEEDBITS_k k n)
      else ubsan_halts.ZlibSpec.zmodel.InflateState.aret tt) w).
  destruct (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) <? n);
    reflexivity.
Qed.

Lemma decode_k_O : forall p sidx sneed w,
  InflateArmsU.DECODE_k O p sidx sneed w = ubsan_halts.ZlibSpec.zmodel.InflateState.ARun
    (ubsan_halts.ZlibSpec.zmodel.InflateState.code_at (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) p (sidx
    (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w)))) w.
Proof. reflexivity. Qed.

Lemma decode_k_S : forall k p sidx sneed w,
  InflateArmsU.DECODE_k (S k) p sidx sneed w =
  if sneed (ubsan_halts.ZlibSpec.zmodel.InflateState.code_at (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) p (sidx
    (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w)))) <=?
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w)
  then ubsan_halts.ZlibSpec.zmodel.InflateState.ARun (ubsan_halts.ZlibSpec.zmodel.InflateState.code_at
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) p (sidx (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w)))) w
  else ubsan_halts.ZlibSpec.zmodel.InflateState.abind InflateArmsU.PULLBYTE (fun _ => InflateArmsU.DECODE_k k p sidx
    sneed) w.
Proof.
  intros k p sidx sneed w.
  change (InflateArmsU.DECODE_k (S k) p sidx sneed w) with
    ((if sneed (ubsan_halts.ZlibSpec.zmodel.InflateState.code_at (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) p
      (sidx (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w)))) <=?
      ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w)
      then ubsan_halts.ZlibSpec.zmodel.InflateState.aret (ubsan_halts.ZlibSpec.zmodel.InflateState.code_at
        (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) p (sidx (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold
        (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w))))
      else ubsan_halts.ZlibSpec.zmodel.InflateState.abind InflateArmsU.PULLBYTE (fun _ => InflateArmsU.DECODE_k k p sidx
        sneed)) w).
  destruct (sneed (ubsan_halts.ZlibSpec.zmodel.InflateState.code_at (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) p
    (sidx (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w)))) <=?
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w));
    reflexivity.
Qed.

(** RT's two fetch loops as one loop, indexed from [hold]. *)
Fixpoint gfetch (f : nat) (ix : Z -> Z) (t : Base.ztbl) (cb : Base.Code -> Z) (b : ZBitsIn.BR)
  : UB.Spec.PngModel.Inflate.Fetch :=
  match f with
  | O => UB.Spec.PngModel.Inflate.FetchFuel
  | S k =>
      if Z.leb (cb (t (ix (ZBitsIn.br_hold b)))) (ZBitsIn.br_bits b) then UB.Spec.PngModel.Inflate.FetchOk (t (ix
        (ZBitsIn.br_hold b))) b
      else match ZBitsIn.br_pullbyte b with
           | None => UB.Spec.PngModel.Inflate.FetchLeave b
           | Some b' => gfetch k ix t cb b'
           end
  end.

Lemma fetch_gfetch : forall f t nb b,
  UB.Spec.PngModel.Inflate.inf_fetch_go f t nb b = gfetch f (fun hold => Z.land hold (Z.shiftl 1 nb - 1)) t Base.c_bits
    b.
Proof.
  induction f as [|f IH]; intros t nb b; cbn [UB.Spec.PngModel.Inflate.inf_fetch_go gfetch]; [reflexivity|].
  unfold ZBitsIn.br_bits_of.
  destruct (Z.leb _ _); [reflexivity|].
  destruct (ZBitsIn.br_pullbyte b); [apply IH|reflexivity].
Qed.

Lemma fetch2_gfetch : forall f t lst b,
  UB.Spec.PngModel.Inflate.inf_fetch2_go f t lst b =
  gfetch f (fun hold => Base.c_val lst
                        + Z.shiftr (Z.land hold (Z.shiftl 1 (Base.c_bits lst + Base.c_op lst) - 1))
                                   (Base.c_bits lst))
         t (fun h => Base.c_bits lst + Base.c_bits h) b.
Proof.
  induction f as [|f IH]; intros t lst b; cbn [UB.Spec.PngModel.Inflate.inf_fetch2_go gfetch]; [reflexivity|].
  unfold ZBitsIn.br_bits_of.
  destruct (Z.leb _ _); [reflexivity|].
  destruct (ZBitsIn.br_pullbyte b); [apply IH|reflexivity].
Qed.

(* ------------------------------------------------------------------------- *)
(* The macros                                                                *)
(* ------------------------------------------------------------------------- *)

Lemma pullbyte_sim : forall w b b',
  brel w b -> ZBitsIn.br_bits b < 32 -> ZBitsIn.br_pullbyte b = Some b' ->
  InflateArmsU.PULLBYTE w = ubsan_halts.ZlibSpec.zmodel.InflateState.ARun tt (wbr w b') /\ brel (wbr w b') b'.
Proof.
  intros w b b' Hb Hlt Hp.
  pose proof Hb as (Hh & Hbt & Hn & Hv & Hn0 & Hv0 & Hnv & Hbr & Hhr & Hi).
  rewrite Hbt in Hbr, Hhr. rewrite Hh in Hhr. rewrite Hn, Hv in Hnv. rewrite Hn in Hn0.
  rewrite Hv in Hv0.
  unfold ZBitsIn.br_pullbyte in Hp.
  destruct (Z.eqb_spec (ZBitsIn.br_have b) 0) as [E|E]; [discriminate|].
  injection Hp as <-.
  destruct (Hi (ZBitsIn.br_next b) Hn0) as [Hx Hxr].
  pose proof (pull_bound (ZBitsIn.br_hold b) (ZBitsIn.br_bits b) (ZBitsIn.br_in b (ZBitsIn.br_next b))
                (proj1 Hbr) Hhr Hxr) as Hpb.
  assert (H39 : 2 ^ (ZBitsIn.br_bits b + 8) <= 2 ^ 39) by (apply Z.pow_le_mono_r; lia).
  assert (H64 : 2 ^ 39 < 2 ^ 64) by (cbv; reflexivity).
  assert (Hxp : 0 <= ZBitsIn.br_in b (ZBitsIn.br_next b) * 2 ^ ZBitsIn.br_bits b)
    by (apply Z.mul_nonneg_nonneg; [lia|apply Z.pow_nonneg; lia]).
  split.
  - unfold InflateArmsU.PULLBYTE. cbv zeta.
    rewrite Hv, (proj2 (Z.eqb_neq _ _) E).
    f_equal. unfold wbr. f_equal. apply iregs_ext; setbr_cbn; try reflexivity.
    + rewrite Hn. reflexivity.
    (* U twin: the have field is ir_have - 1 unwrapped, closed by the try reflexivity above *)
    + rewrite Hn, Hh, Hbt, Hx. unfold shl64.
      rewrite Z.shiftl_mul_pow2 by lia.
      rewrite (wrap64_id (_ * _)) by lia.
      apply wrap64_id. lia.
    + rewrite Hbt. try apply wrap32_id. lia.
  - apply (brel_wbr w b _ Hb); setbr_cbn; try reflexivity; try lia.
    rewrite Z.shiftl_mul_pow2 by lia. exact Hpb.
Qed.

Lemma needbits_go_sim : forall f k w b b' n,
  brel w b -> n <= 32 -> n <= ZBitsIn.br_bits b + 8 * Z.of_nat k ->
  UB.Spec.PngModel.Inflate.inf_nb_go f n b = UB.Spec.PngModel.Inflate.NBOk b' ->
  InflateArmsU.NEEDBITS_k k n w = ubsan_halts.ZlibSpec.zmodel.InflateState.ARun tt (wbr w b') /\ brel (wbr w b') b'
  /\ n <= ZBitsIn.br_bits b' /\ ZBitsIn.br_in b' = ZBitsIn.br_in b
  /\ ZBitsIn.br_next b' + ZBitsIn.br_have b' = ZBitsIn.br_next b + ZBitsIn.br_have b.
Proof.
  induction f as [|f IH]; intros k w b b' n Hb Hn32 Hk Hf; cbn [UB.Spec.PngModel.Inflate.inf_nb_go] in Hf;
    pose proof Hb as (_ & Hbt & _).
  - destruct (Z.ltb_spec (ZBitsIn.br_bits b) n) as [L|L]; [discriminate|].
    injection Hf as <-. rewrite (wbr_id w b Hb).
    split; [|split; [exact Hb|split; [exact L|split; reflexivity]]].
    destruct k as [|k]; [reflexivity|].
    rewrite needbits_k_S, Hbt, (proj2 (Z.ltb_ge _ _) L). reflexivity.
  - destruct (Z.ltb_spec (ZBitsIn.br_bits b) n) as [L|L].
    + destruct (ZBitsIn.br_pullbyte b) as [b1|] eqn:Hp; [|discriminate].
      destruct k as [|k]; [lia|].
      destruct (pullbyte_sim w b b1 Hb ltac:(lia) Hp) as [Hpw Hb1].
      pose proof (ZBitsIn.br_pullbyte_step b b1 Hp) as (Hv1 & Hn1 & Hbt1 & Hin1).
      destruct (IH k (wbr w b1) b1 b' n Hb1 Hn32 ltac:(lia) Hf) as (E & Hb' & Hn' & Hin' & Hsum).
      rewrite wbr_wbr in E, Hb'.
      split; [|split; [exact Hb'|split; [exact Hn'|split; [congruence|lia]]]].
      rewrite needbits_k_S, Hbt, (proj2 (Z.ltb_lt _ _) L), (abind_ARun _ _ _ _ _ Hpw).
      exact E.
    + injection Hf as <-. rewrite (wbr_id w b Hb).
      split; [|split; [exact Hb|split; [exact L|split; reflexivity]]].
      destruct k as [|k]; [reflexivity|].
      rewrite needbits_k_S, Hbt, (proj2 (Z.ltb_ge _ _) L). reflexivity.
Qed.

Lemma needbits_sim : forall w b b' n,
  brel w b -> 0 <= n <= 32 -> UB.Spec.PngModel.Inflate.inf_nb n b = UB.Spec.PngModel.Inflate.NBOk b' ->
  InflateArmsU.NEEDBITS n w = ubsan_halts.ZlibSpec.zmodel.InflateState.ARun tt (wbr w b') /\ brel (wbr w b') b'
  /\ n <= ZBitsIn.br_bits b' /\ ZBitsIn.br_in b' = ZBitsIn.br_in b
  /\ ZBitsIn.br_next b' + ZBitsIn.br_have b' = ZBitsIn.br_next b + ZBitsIn.br_have b.
Proof.
  intros w b b' n Hb Hn Hf. unfold UB.Spec.PngModel.Inflate.inf_nb in Hf. unfold InflateArmsU.NEEDBITS.
  pose proof Hb as (_ & Hbt & _ & _ & _ & _ & _ & Hbr & _). rewrite Hbt in Hbr.
  exact (needbits_go_sim _ 8 w b b' n Hb ltac:(lia) ltac:(lia) Hf).
Qed.

Lemma bits_sim : forall w b n,
  brel w b -> 0 <= n <= 32 -> ubsan_halts.ZlibSpec.zmodel.InflateArms.BITS n w =
    ubsan_halts.ZlibSpec.zmodel.InflateState.ARun (ZBitsIn.br_bits_of n b) w.
Proof.
  intros w b n Hb Hn. pose proof Hb as (Hh & _).
  unfold ubsan_halts.ZlibSpec.zmodel.InflateArms.BITS, ubsan_halts.ZlibSpec.zmodel.InflateState.gr. rewrite Hh,
    (bitsv_eq _ _ Hn). reflexivity.
Qed.

Lemma hold_sim : forall w b, brel w b -> ubsan_halts.ZlibSpec.zmodel.InflateArms.HOLD w =
  ubsan_halts.ZlibSpec.zmodel.InflateState.ARun (ZBitsIn.br_hold b) w.
Proof. intros w b Hb. pose proof Hb as (Hh & _). unfold ubsan_halts.ZlibSpec.zmodel.InflateArms.HOLD,
  ubsan_halts.ZlibSpec.zmodel.InflateState.gr. rewrite Hh. reflexivity. Qed.

Lemma dropbits_sim : forall w b n,
  brel w b -> 0 <= n <= ZBitsIn.br_bits b ->
  ubsan_halts.ZlibSpec.zmodel.InflateArms.DROPBITS n w = ubsan_halts.ZlibSpec.zmodel.InflateState.ARun tt (wbr w
    (ZBitsIn.br_dropbits n b)) /\ brel (wbr w (ZBitsIn.br_dropbits n b)) (ZBitsIn.br_dropbits n b).
Proof.
  intros w b n Hb Hn.
  pose proof Hb as (Hh & Hbt & Hnx & Hv & Hn0 & Hv0 & Hnv & Hbr & Hhr & _).
  rewrite Hbt in Hbr, Hhr. rewrite Hh in Hhr. rewrite Hnx, Hv in Hnv. rewrite Hnx in Hn0.
  rewrite Hv in Hv0.
  split.
  - unfold ubsan_halts.ZlibSpec.zmodel.InflateArms.DROPBITS, ubsan_halts.ZlibSpec.zmodel.InflateState.ur. f_equal.
    unfold wbr. f_equal.
    apply iregs_ext; autorewrite with s5ir_bits s5ir_hold; setbr_cbn;
      try reflexivity; try assumption.
    + rewrite Hh. reflexivity.
    + rewrite Hbt. try apply wrap32_id. lia.
  - apply (brel_wbr w b _ Hb); setbr_cbn; try reflexivity; try lia.
    apply shiftr_bound; [lia|exact Hhr].
Qed.

Lemma initbits_sim : forall w b,
  brel w b -> ubsan_halts.ZlibSpec.zmodel.InflateArms.INITBITS w = ubsan_halts.ZlibSpec.zmodel.InflateState.ARun tt (wbr
    w (ZBitsIn.br_initbits b)) /\ brel (wbr w (ZBitsIn.br_initbits b)) (ZBitsIn.br_initbits b).
Proof.
  intros w b Hb.
  pose proof Hb as (Hh & Hbt & Hnx & Hv & Hn0 & Hv0 & Hnv & _).
  rewrite Hnx, Hv in Hnv. rewrite Hnx in Hn0. rewrite Hv in Hv0.
  split.
  - unfold ubsan_halts.ZlibSpec.zmodel.InflateArms.INITBITS, ubsan_halts.ZlibSpec.zmodel.InflateState.ur. f_equal.
    unfold wbr. f_equal.
    apply iregs_ext; autorewrite with s5ir_bits s5ir_hold; setbr_cbn;
      try reflexivity; try assumption.
  - apply (brel_wbr w b _ Hb); setbr_cbn; try reflexivity; lia.
Qed.

Lemma bytebits_sim : forall w b,
  brel w b -> ubsan_halts.ZlibSpec.zmodel.InflateArms.BYTEBITS w = ubsan_halts.ZlibSpec.zmodel.InflateState.ARun tt (wbr
    w (ZBitsIn.br_bytebits b)) /\ brel (wbr w (ZBitsIn.br_bytebits b)) (ZBitsIn.br_bytebits b).
Proof.
  intros w b Hb.
  pose proof Hb as (_ & Hbt & _ & _ & _ & _ & _ & Hbr & _). rewrite Hbt in Hbr.
  assert (Hk : 0 <= Z.land (ZBitsIn.br_bits b) 7 <= ZBitsIn.br_bits b).
  { change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8.
    pose proof (Z.mod_pos_bound (ZBitsIn.br_bits b) 8 ltac:(lia)).
    pose proof (Z.mod_le (ZBitsIn.br_bits b) 8 ltac:(lia) ltac:(lia)). lia. }
  destruct (dropbits_sim w b _ Hb Hk) as [E Hb'].
  unfold ZBitsIn.br_bytebits. split; [|exact Hb'].
  rewrite <- E. unfold ubsan_halts.ZlibSpec.zmodel.InflateArms.BYTEBITS,
    ubsan_halts.ZlibSpec.zmodel.InflateArms.DROPBITS, ubsan_halts.ZlibSpec.zmodel.InflateState.ur. cbv zeta. rewrite
    Hbt. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The two-level decode                                                      *)
(* ------------------------------------------------------------------------- *)

(** The common loop: S5's [DECODE_k] against [gfetch], when every index the accumulator can
    form selects an entry S5 packs as RT's and that needs at most 15 bits. *)
Lemma decode_k_sim : forall p sidx sneed t ridx cb s,
  (forall hold, 0 <= hold ->
     ubsan_halts.ZlibSpec.zmodel.InflateState.code_at s p (sidx hold) = Base.code_enc (t (ridx hold))
     /\ sneed (Base.code_enc (t (ridx hold))) = cb (t (ridx hold)) /\ cb (t (ridx hold)) <= 15) ->
  forall f k w b h b',
  brel w b -> ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w = s -> 16 <= ZBitsIn.br_bits b + 8 * Z.of_nat k ->
  gfetch f ridx t cb b = UB.Spec.PngModel.Inflate.FetchOk h b' ->
  InflateArmsU.DECODE_k k p sidx sneed w = ubsan_halts.ZlibSpec.zmodel.InflateState.ARun (Base.code_enc h) (wbr w b') /\
    brel (wbr w b') b'
  /\ ZBitsIn.br_in b' = ZBitsIn.br_in b /\ ZBitsIn.br_next b' + ZBitsIn.br_have b' = ZBitsIn.br_next b + ZBitsIn.br_have
    b
  /\ h = t (ridx (ZBitsIn.br_hold b')) /\ cb h <= ZBitsIn.br_bits b'.
Proof.
  intros p sidx sneed t ridx cb s Ht f.
  induction f as [|f IH]; intros k w b h b' Hb Hs Hk Hf; cbn [gfetch] in Hf; [discriminate|].
  pose proof Hb as (Hh & Hbt & _ & _ & _ & _ & _ & Hbr & Hhr & _).
  rewrite Hbt in Hbr, Hhr. rewrite Hh in Hhr.
  destruct (Ht (ZBitsIn.br_hold b) (proj1 Hhr)) as (Ec & En & E15).
  destruct (Z.leb_spec (cb (t (ridx (ZBitsIn.br_hold b)))) (ZBitsIn.br_bits b)) as [L|L].
  - injection Hf as <- <-.
    rewrite (wbr_id w b Hb).
    split; [|split; [exact Hb|split; [reflexivity|split; [reflexivity|split; [reflexivity|exact L]]]]].
    destruct k as [|k].
    + rewrite decode_k_O, Hh, Hs, Ec. reflexivity.
    + rewrite decode_k_S, Hh, Hs, Ec, En, Hbt, (proj2 (Z.leb_le _ _) L). reflexivity.
  - destruct (ZBitsIn.br_pullbyte b) as [b1|] eqn:Hp; [|discriminate].
    destruct k as [|k]; [lia|].
    destruct (pullbyte_sim w b b1 Hb ltac:(lia) Hp) as [Hpw Hb1].
    pose proof (ZBitsIn.br_pullbyte_step b b1 Hp) as (Hv1 & Hn1 & Hbt1 & Hin1).
    destruct (IH k (wbr w b1) b1 h b' Hb1 (eq_trans (wbr_s w b1) Hs) ltac:(lia) Hf)
      as (E & Hb' & Hin' & Hsum & Eh & Lc).
    rewrite wbr_wbr in E, Hb'.
    split; [|split; [exact Hb'|split; [congruence|split; [lia|split; assumption]]]].
    rewrite decode_k_S, Hh, Hs, Ec, En, Hbt, (proj2 (Z.leb_gt _ _) L), (abind_ARun _ _ _ _ _ Hpw).
    exact E.
Qed.

(** Root lookup ([inflate.c:1036-1040]).  S5 returns the packed entry, RT the record. *)
Lemma decode1_sim : forall w b b' p g root k h,
  brel w b -> tview (ubsan_halts.ZlibSpec.zmodel.InflateState.code_at (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)
    p) g root k ->
  UB.Spec.PngModel.Inflate.inf_fetch g root b = UB.Spec.PngModel.Inflate.FetchOk h b' ->
  InflateArmsU.DECODE1 p root w = ubsan_halts.ZlibSpec.zmodel.InflateState.ARun (Base.code_enc h) (wbr w b') /\ brel
    (wbr w b') b'
  /\ ZBitsIn.br_in b' = ZBitsIn.br_in b /\ ZBitsIn.br_next b' + ZBitsIn.br_have b' = ZBitsIn.br_next b + ZBitsIn.br_have
    b
  /\ (exists x, 0 <= x < 2 ^ root /\ x = ZBitsIn.br_bits_of root b' /\ h = g x)
  /\ Base.c_bits h <= ZBitsIn.br_bits b'.
Proof.
  intros w b b' p g root k h Hb Htv Hf.
  destruct Htv as [Hroot Htv].
  unfold UB.Spec.PngModel.Inflate.inf_fetch in Hf. rewrite fetch_gfetch in Hf.
  unfold InflateArmsU.DECODE1.
  pose proof Hb as (_ & Hbt & _ & _ & _ & _ & _ & Hbr & _). rewrite Hbt in Hbr.
  match goal with |- InflateArmsU.DECODE_k _ _ ?si ?sn _ = _ /\ _ =>
    match type of Hf with gfetch _ ?ri _ ?c _ = _ =>
      assert (Ht : forall hold, 0 <= hold ->
                ubsan_halts.ZlibSpec.zmodel.InflateState.code_at (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) p (si
                  hold) = Base.code_enc (g (ri hold))
                /\ sn (Base.code_enc (g (ri hold))) = c (g (ri hold)) /\ c (g (ri hold)) <= 15);
      [| pose proof (decode_k_sim p si sn g ri c (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) Ht) as Hd]
    end
  end.
  { intros hold Hh. cbv beta. rewrite (bitsv_eq hold root ltac:(lia)).
    destruct (Htv _ (land_mask_range hold root ltac:(lia))) as (Ef & Hr & Hcb & _).
    rewrite Ef in Hcb |- *. rewrite (enc_bits _ Hr) in Hcb |- *.
    split; [reflexivity|split; [reflexivity|lia]]. }
  destruct (Hd _ 8%nat w b h b' Hb eq_refl ltac:(lia) Hf) as (E & Hb' & Hin & Hsum & Eh & Lc).
  split; [exact E|]. split; [exact Hb'|]. split; [exact Hin|]. split; [exact Hsum|].
  split; [|exact Lc].
  pose proof Hb' as (Hh' & _ & _ & _ & _ & _ & _ & _ & Hhr' & _).
  exists (ZBitsIn.br_bits_of root b'). split; [|split; [reflexivity|exact Eh]].
  unfold ZBitsIn.br_bits_of. apply land_mask_range. lia.
Qed.

(** Sub-table lookup ([inflate.c:1043-1047]), from a root entry [g x] that is a link. *)
Lemma decode2_sim : forall w b b' p g root k x h,
  brel w b -> tview (ubsan_halts.ZlibSpec.zmodel.InflateState.code_at (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)
    p) g root k ->
  0 <= x < 2 ^ root -> tsub k (Base.c_op (g x)) = true -> Base.c_bits (g x) <= ZBitsIn.br_bits b ->
  UB.Spec.PngModel.Inflate.inf_fetch2 g (g x) b = UB.Spec.PngModel.Inflate.FetchOk h b' ->
  InflateArmsU.DECODE2 p (Base.code_enc (g x)) w = ubsan_halts.ZlibSpec.zmodel.InflateState.ARun (Base.code_enc h) (wbr
    w b') /\ brel (wbr w b') b'
  /\ ZBitsIn.br_in b' = ZBitsIn.br_in b /\ ZBitsIn.br_next b' + ZBitsIn.br_have b' = ZBitsIn.br_next b + ZBitsIn.br_have
    b
  /\ (exists y, 0 <= y < 2 ^ Base.c_op (g x) /\ h = g (Base.c_val (g x) + y))
  /\ Base.c_bits (g x) + Base.c_bits h <= ZBitsIn.br_bits b'.
Proof.
  intros w b b' p g root k x h Hb Htv Hx Hsub _ Hf.
  destruct Htv as [Hroot Htv].
  destruct (Htv x Hx) as (Ef & Hr & _ & _ & Hs).
  pose proof Hr as Hr'. unfold code_rng in Hr'.
  rewrite Ef, (enc_op _ Hr) in Hs.
  destruct (Hs Hsub) as (Eb & Hop1 & Hop15 & Hy).
  rewrite (enc_bits _ Hr) in Eb. rewrite (enc_val _ Hr) in Hy.
  cbv zeta in Hy.
  unfold UB.Spec.PngModel.Inflate.inf_fetch2 in Hf. rewrite fetch2_gfetch in Hf.
  unfold InflateArmsU.DECODE2.
  pose proof Hb as (_ & Hbt & _ & _ & _ & _ & _ & Hbr & _). rewrite Hbt in Hbr.
  match goal with |- InflateArmsU.DECODE_k _ _ ?si ?sn _ = _ /\ _ =>
    match type of Hf with gfetch _ ?ri _ ?c _ = _ =>
      assert (Ht : forall hold, 0 <= hold ->
                ubsan_halts.ZlibSpec.zmodel.InflateState.code_at (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) p (si
                  hold) = Base.code_enc (g (ri hold))
                /\ sn (Base.code_enc (g (ri hold))) = c (g (ri hold)) /\ c (g (ri hold)) <= 15);
      [| pose proof (decode_k_sim p si sn g ri c (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) Ht) as Hd]
    end
  end.
  { intros hold Hh. cbv beta.
    rewrite (enc_val _ Hr), (enc_bits _ Hr), (enc_op _ Hr).
    rewrite (bitsv_eq hold (Base.c_bits (g x) + Base.c_op (g x)) ltac:(lia)).
    assert (Hyr : 0 <= Z.shiftr (Z.land hold (Z.shiftl 1 (Base.c_bits (g x) + Base.c_op (g x)) - 1))
                                (Base.c_bits (g x)) < 2 ^ Base.c_op (g x))
      by (apply sub_index_range; lia).
    destruct (Hy _ Hyr) as (Ez & Hrz & Hcbz & _ & _).
    pose proof Hrz as Hrz'. unfold code_rng in Hrz'.
    rewrite Ez, (enc_bits _ Hrz) in Hcbz.
    split; [exact Ez|]. rewrite (enc_bits _ Hrz).
    split; [try apply wrap32_id; lia|lia]. }
  destruct (Hd _ 8%nat w b h b' Hb eq_refl ltac:(lia) Hf) as (E & Hb' & Hin & Hsum & Eh & Lc).
  cbv beta in Eh, Lc.
  split; [exact E|]. split; [exact Hb'|]. split; [exact Hin|]. split; [exact Hsum|].
  split; [|exact Lc].
  eexists. split; [|exact Eh].
  apply sub_index_range; lia.
Qed.

(** S5 reads the fields of a packed entry back. *)
Lemma code_op_enc : forall h, code_rng h -> ubsan_halts.ZlibSpec.zmodel.InflateState.code_op (Base.code_enc h) =
  Base.c_op h.
Proof. exact enc_op. Qed.
Lemma code_bits_enc : forall h, code_rng h -> ubsan_halts.ZlibSpec.zmodel.InflateState.code_bits (Base.code_enc h) =
  Base.c_bits h.
Proof. exact enc_bits. Qed.
Lemma code_val_enc : forall h, code_rng h -> ubsan_halts.ZlibSpec.zmodel.InflateState.code_val (Base.code_enc h) =
  Base.c_val h.
Proof. exact enc_val. Qed.

End RtBudS.
