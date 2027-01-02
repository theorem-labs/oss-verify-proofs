(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                         (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(* BridgeW twin of                         (md5                                 ), pc-inflate           , I3a; module paths only *)
(** * Bridge.Infl.IFastKit — pair I16 kit: the per-trip relation of S5's and RT's
    [inflate_fast] loops, and the facts every trip step uses.

    S5 runs the loop on an [ffs] (its locals, including the output array), RT on an [IfSt].
    [frel N f s] relates them: the four scalars agree, and the two output buffers agree on
    the whole buffer [[0, N)] (S5's array has exactly [N] slots).  [rng s] is the C's ranges
    on RT's side (bits at most 39, hold below 2^bits).  [xrel x c sS N] relates the read-only
    contexts and carries the table views.

    [xent]/[xview] are the extra table-entry facts the fast path needs beyond [IInv.tent]
    (see          of pci-fast): extra bits at most 5 (lengths) / 13 (distances), and every
    entry the fast path chains on is a [tsub] link. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  Arithmetic                                                            *)
(* ------------------------------------------------------------------------- *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma fk_wrap32_u32 : forall z, wrap32 z = Base.u32 z.
Proof. intros z. unfold wrap32, Base.u32. change 4294967295 with (Z.ones 32). now rewrite Z.land_ones by lia. Qed.

Lemma fk_wrap8_u8 : forall z, wrap8 z = Base.u8 z.
Proof. intros z. unfold wrap8, Base.u8. change 255 with (Z.ones 8). now rewrite Z.land_ones by lia. Qed.

Lemma fk_pow_pos : forall n, 0 <= n -> 0 < 2 ^ n.
Proof. intros n Hn. apply Z.pow_pos_nonneg; lia. Qed.

Lemma fk_land_low : forall h n, 0 <= n -> Z.land h (Z.shiftl 1 n - 1) = h mod 2 ^ n.
Proof.
  intros h n Hn. rewrite Z.shiftl_1_l. replace (2 ^ n - 1) with (Z.ones n).
  - now apply Z.land_ones.
  - rewrite Z.ones_equiv. lia.
Qed.

Lemma fk_zmask : forall n, 0 <= n <= 32 -> ubsan_halts.ZlibSpec.zmodel.InflateFast.zmask n = Z.shiftl 1 n - 1.
Proof.
  intros n Hn. unfold ubsan_halts.ZlibSpec.zmodel.InflateFast.zmask. try apply wrap32_id. rewrite Z.shiftl_1_l.
  pose proof (fk_pow_pos n ltac:(lia)).
  assert (2 ^ n <= 2 ^ 32) by (apply Z.pow_le_mono_r; lia). lia.
Qed.

Lemma fk_low_wrap32 : forall h n, 0 <= n <= 32 ->
  Z.land (wrap32 h) (Z.shiftl 1 n - 1) = Z.land h (Z.shiftl 1 n - 1).
Proof.
  intros h n Hn. rewrite !fk_land_low by lia. rewrite wrap32_mod.
  apply Z.mod_mod_divide. exists (2 ^ (32 - n)). rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.

Lemma fk_low_range : forall h n, 0 <= n -> 0 <= Z.land h (Z.shiftl 1 n - 1) < 2 ^ n.
Proof. intros h n Hn. rewrite fk_land_low by lia. apply Z.mod_pos_bound. now apply fk_pow_pos. Qed.

Lemma fk_pull_bound : forall h b n, 0 <= h < 2 ^ n -> 0 <= b < 256 -> 0 <= n ->
  0 <= h + b * 2 ^ n < 2 ^ (n + 8).
Proof.
  intros h b n Hh Hb Hn. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
  pose proof (fk_pow_pos n Hn). nia.
Qed.

Lemma fk_drop_bound : forall h b n, 0 <= h < 2 ^ b -> 0 <= n <= b ->
  0 <= Z.shiftr h n < 2 ^ (b - n).
Proof.
  intros h b n Hh Hn. rewrite Z.shiftr_div_pow2 by lia.
  pose proof (fk_pow_pos n ltac:(lia)). split.
  - apply Z.div_pos; lia.
  - apply Z.div_lt_upper_bound; [lia|]. rewrite <- Z.pow_add_r by lia.
    replace (n + (b - n)) with b by lia. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  Packed table entries                                                  *)
(* ------------------------------------------------------------------------- *)

Lemma fk_code_op : forall h, code_rng h -> ubsan_halts.ZlibSpec.zmodel.InflateState.code_op (Base.code_enc h) =
  Base.c_op h.
Proof.
  intros [op bits val] (Ho & Hb & Hv). unfold ubsan_halts.ZlibSpec.zmodel.InflateState.code_op, Base.code_enc.
  cbn [Base.c_op Base.c_bits Base.c_val] in *.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2 ^ 8) with 256.
  replace (op + 256 * bits + 65536 * val) with (op + (bits + 256 * val) * 256) by ring.
  rewrite Z.mod_add by lia. apply Z.mod_small; lia.
Qed.

Lemma fk_code_bits : forall h, code_rng h -> ubsan_halts.ZlibSpec.zmodel.InflateState.code_bits (Base.code_enc h) =
  Base.c_bits h.
Proof.
  intros [op bits val] (Ho & Hb & Hv). unfold ubsan_halts.ZlibSpec.zmodel.InflateState.code_bits, Base.code_enc.
  cbn [Base.c_op Base.c_bits Base.c_val] in *.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
  replace (op + 256 * bits + 65536 * val) with (op + (bits + 256 * val) * 256) by ring.
  rewrite Z.div_add by lia. rewrite (Z.div_small op 256) by lia. rewrite Z.add_0_l.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2 ^ 8) with 256.
  replace (bits + 256 * val) with (bits + val * 256) by ring.
  rewrite Z.mod_add by lia. apply Z.mod_small; lia.
Qed.

Lemma fk_code_val : forall h, code_rng h -> ubsan_halts.ZlibSpec.zmodel.InflateState.code_val (Base.code_enc h) =
  Base.c_val h.
Proof.
  intros [op bits val] (Ho & Hb & Hv). unfold ubsan_halts.ZlibSpec.zmodel.InflateState.code_val, Base.code_enc.
  cbn [Base.c_op Base.c_bits Base.c_val] in *.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 16) with 65536.
  replace (op + 256 * bits + 65536 * val) with ((op + 256 * bits) + val * 65536) by ring.
  rewrite Z.div_add by lia. rewrite (Z.div_small (op + 256 * bits) 65536) by lia. rewrite Z.add_0_l.
  change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_small. lia.
Qed.

(** The extra entry facts (NEEDS N2, N3), on S5's packed entry like [tent]. *)
Definition xent (k : tkind) (e : Z) : Prop :=
  let op := ubsan_halts.ZlibSpec.zmodel.InflateState.code_op e in
  match k with
  | KCodes => True
  | KLens => (Z.land op 16 <> 0 -> Z.land op 15 <= 5)
             /\ (op <> 0 -> Z.land op 16 = 0 -> Z.land op 64 = 0 -> Z.land op 240 = 0)
  | KDists => (Z.land op 16 <> 0 -> Z.land op 15 <= 13)
              /\ (Z.land op 16 = 0 -> Z.land op 64 = 0 -> Z.land op 240 = 0)
  end.

(** [xent] on every entry [tview] describes. *)
Definition xview (f : Z -> Z) (root : Z) (k : tkind) : Prop :=
  forall x, 0 <= x < 2 ^ root ->
    xent k (f x) /\
    (tsub k (ubsan_halts.ZlibSpec.zmodel.InflateState.code_op (f x)) = true ->
       forall y, 0 <= y < 2 ^ ubsan_halts.ZlibSpec.zmodel.InflateState.code_op (f x) -> xent k (f
         (ubsan_halts.ZlibSpec.zmodel.InflateState.code_val (f x) + y))).

(** [IInv.tent] now carries [xent] (         N2, N3, adopted           ). *)
Lemma tent_xent : forall k e, tent k e -> xent k e.
Proof. intros [| |] e H; unfold tent, xent in *; cbv zeta in *; tauto. Qed.

(** So [xview] is a corollary of [tview]. *)
Lemma xview_of_tview : forall f g root k, (forall e, tent k e -> xent k e) ->
  tview f g root k -> xview f root k.
Proof.
  intros f g root k Himp [_ Hall] x Hx.
  destruct (Hall x Hx) as (_ & _ & _ & Ht & Hsub).
  split; [exact (Himp _ Ht)|].
  intros Hts y Hy. destruct (Hsub Hts) as (_ & _ & _ & Hy').
  destruct (Hy' y Hy) as (_ & _ & _ & _ & Ht2). exact (Himp _ Ht2).
Qed.

Definition xviews_blk (w : ubsan_halts.ZlibSpec.zmodel.InflateState.iw) : Prop :=
  let s := ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w in
  xview (ubsan_halts.ZlibSpec.zmodel.InflateState.code_at s (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lencode s))
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lenbits s) KLens
  /\ xview (ubsan_halts.ZlibSpec.zmodel.InflateState.code_at s (ubsan_halts.ZlibSpec.zmodel.InflateState.is_distcode s))
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_distbits s) KDists.

(** The entry facts on RT's record. *)
Definition lent (h : Base.Code) : Prop :=
  code_rng h
  /\ (Z.land (Base.c_op h) 16 <> 0 ->
        Z.land (Base.c_op h) 15 <= 5 /\ Base.c_val h + 2 ^ Z.land (Base.c_op h) 15 <= 259)
  /\ (Base.c_op h <> 0 -> Z.land (Base.c_op h) 16 = 0 -> Z.land (Base.c_op h) 64 = 0 ->
        Z.land (Base.c_op h) 240 = 0).

Definition dent (h : Base.Code) : Prop :=
  code_rng h /\ Base.c_op h <> 0
  /\ (Z.land (Base.c_op h) 16 <> 0 ->
        Z.land (Base.c_op h) 15 <= 13 /\ 1 <= Base.c_val h
        /\ Base.c_val h + 2 ^ Z.land (Base.c_op h) 15 <= 32769)
  /\ (Z.land (Base.c_op h) 16 = 0 -> Z.land (Base.c_op h) 64 = 0 -> Z.land (Base.c_op h) 240 = 0).

Definition kent (k : tkind) (h : Base.Code) : Prop :=
  match k with KLens => lent h | KDists => dent h | KCodes => code_rng h end.

Lemma fk_kent : forall k h, code_rng h -> tent k (Base.code_enc h) -> xent k (Base.code_enc h) -> kent k h.
Proof.
  intros k h Hr Ht Hx. unfold tent, xent in *. cbv zeta in Ht, Hx.
  rewrite fk_code_op, fk_code_val in Ht by exact Hr. rewrite fk_code_op in Hx by exact Hr.
  destruct k; cbn [kent]; unfold lent, dent; tauto.
Qed.

(** What a decode reads, from [tview] + [xview], on RT's records. *)
Lemma fk_view_at : forall F g root k x,
  tview F g root k -> xview F root k -> 0 <= x < 2 ^ root ->
  F x = Base.code_enc (g x) /\ kent k (g x) /\ Base.c_bits (g x) <= root
  /\ (tsub k (Base.c_op (g x)) = true ->
       Base.c_bits (g x) = root /\ 1 <= Base.c_op (g x) /\ root + Base.c_op (g x) <= 15
       /\ forall y, 0 <= y < 2 ^ Base.c_op (g x) ->
            F (Base.c_val (g x) + y) = Base.code_enc (g (Base.c_val (g x) + y))
            /\ kent k (g (Base.c_val (g x) + y))
            /\ Base.c_bits (g (Base.c_val (g x) + y)) <= 15 - root
            /\ tsub k (Base.c_op (g (Base.c_val (g x) + y))) = false).
Proof.
  intros F g root k x [Hroot Hall] Hxv Hx.
  destruct (Hall x Hx) as (Heq & Hr & Hb & Ht & Hsub).
  destruct (Hxv x Hx) as (Hxe & Hxsub).
  rewrite Heq in Hb, Ht, Hsub, Hxe, Hxsub.
  rewrite fk_code_bits in Hb by exact Hr.
  rewrite fk_code_op in Hsub, Hxsub by exact Hr.
  rewrite fk_code_val in Hsub, Hxsub by exact Hr.
  split; [exact Heq|]. split; [now apply fk_kent|]. split; [exact Hb|].
  intros Hts. destruct (Hsub Hts) as (Hb2 & Ho1 & Ho2 & Hy).
  rewrite fk_code_bits in Hb2 by exact Hr.
  split; [exact Hb2|]. split; [exact Ho1|]. split; [exact Ho2|].
  intros y Hyr. destruct (Hy y Hyr) as (Heq2 & Hr2 & Hb3 & Hts2 & Ht2).
  pose proof (Hxsub Hts y Hyr) as Hxe2. cbv zeta in Heq2, Hb3, Hts2, Ht2.
  rewrite Heq2 in Hb3, Hts2, Ht2, Hxe2.
  rewrite fk_code_bits in Hb3 by exact Hr2. rewrite fk_code_op in Hts2 by exact Hr2.
  split; [exact Heq2|]. split; [now apply fk_kent|]. split; [exact Hb3|exact Hts2].
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The relations                                                         *)
(* ------------------------------------------------------------------------- *)

(** RT's absolute bit position: the next unconsumed input bit. *)
Definition Q (s : UB.Spec.PngModel.InflateFast.IfSt) : Z := 8 * UB.Spec.PngModel.InflateFast.f_in s -
  UB.Spec.PngModel.InflateFast.f_bits s.

Record frel (N : Z) (f : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffs) (s : UB.Spec.PngModel.InflateFast.IfSt) : Prop :=
  mkFrel {
  fr_in   : ubsan_halts.ZlibSpec.zmodel.InflateFast.f_in f = UB.Spec.PngModel.InflateFast.f_in s;
  fr_out  : ubsan_halts.ZlibSpec.zmodel.InflateFast.f_out f = UB.Spec.PngModel.InflateFast.f_out s;
  fr_hold : ubsan_halts.ZlibSpec.zmodel.InflateFast.f_hold f = UB.Spec.PngModel.InflateFast.f_hold s;
  fr_bits : ubsan_halts.ZlibSpec.zmodel.InflateFast.f_bits f = UB.Spec.PngModel.InflateFast.f_bits s;
  fr_len  : arr_len (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_ob f) = N;
  fr_buf  : arr_rel (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_ob f) (UB.Spec.PngModel.InflateFast.f_buf s) 0 N }.

Record rng (s : UB.Spec.PngModel.InflateFast.IfSt) : Prop := mkRng {
  rg_bits : 0 <= UB.Spec.PngModel.InflateFast.f_bits s <= 39;
  rg_hold : 0 <= UB.Spec.PngModel.InflateFast.f_hold s < 2 ^ UB.Spec.PngModel.InflateFast.f_bits s;
  rg_in   : 0 <= UB.Spec.PngModel.InflateFast.f_in s;
  rg_out  : 0 <= UB.Spec.PngModel.InflateFast.f_out s }.

Record xrel (x : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffx) (c : UB.Spec.PngModel.InflateFast.IfCtx) (sS :
  ubsan_halts.ZlibSpec.zmodel.InflateState.inflate_state) (N : Z) : Prop := mkXrel {
  xr_in     : forall i, 0 <= i -> arr_get (ubsan_halts.ZlibSpec.zmodel.InflateFast.x_input x) i =
    UB.Spec.PngModel.InflateFast.f_inbuf c i /\ 0 <= UB.Spec.PngModel.InflateFast.f_inbuf c i < 256;
  xr_last   : ubsan_halts.ZlibSpec.zmodel.InflateFast.x_last x = UB.Spec.PngModel.InflateFast.f_last c;
  xr_end    : ubsan_halts.ZlibSpec.zmodel.InflateFast.x_end x = UB.Spec.PngModel.InflateFast.f_end c;
  xr_N      : UB.Spec.PngModel.InflateFast.f_end c + 257 = N;
  xr_Nlt    : N < rt_bud;
  xr_beg    : ubsan_halts.ZlibSpec.zmodel.InflateFast.x_beg x = 0;
  xr_fbeg   : UB.Spec.PngModel.InflateFast.f_beg c = 0;
  xr_whave  : UB.Spec.PngModel.InflateFast.f_whave c = 0;
  xr_sane   : UB.Spec.PngModel.InflateFast.f_sane c = 1;
  xr_lmask  : ubsan_halts.ZlibSpec.zmodel.InflateFast.x_lmask x = UB.Spec.PngModel.InflateFast.f_lmask c;
  xr_flmask : UB.Spec.PngModel.InflateFast.f_lmask c = Z.shiftl 1 (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lenbits
    sS) - 1;
  xr_dmask  : ubsan_halts.ZlibSpec.zmodel.InflateFast.x_dmask x = UB.Spec.PngModel.InflateFast.f_dmask c;
  xr_fdmask : UB.Spec.PngModel.InflateFast.f_dmask c = Z.shiftl 1 (ubsan_halts.ZlibSpec.zmodel.InflateState.is_distbits
    sS) - 1;
  xr_lview  : tview (ubsan_halts.ZlibSpec.zmodel.InflateState.code_at sS
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lencode sS)) (UB.Spec.PngModel.InflateFast.f_lcode c)
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lenbits sS) KLens;
  xr_dview  : tview (ubsan_halts.ZlibSpec.zmodel.InflateState.code_at sS
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_distcode sS)) (UB.Spec.PngModel.InflateFast.f_dcode c)
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_distbits sS) KDists;
  xr_lx     : xview (ubsan_halts.ZlibSpec.zmodel.InflateState.code_at sS
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lencode sS)) (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lenbits sS)
    KLens;
  xr_dx     : xview (ubsan_halts.ZlibSpec.zmodel.InflateState.code_at sS
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_distcode sS)) (ubsan_halts.ZlibSpec.zmodel.InflateState.is_distbits sS)
    KDists }.

(* ------------------------------------------------------------------------- *)
(* 4.  The primitive moves                                                   *)
(* ------------------------------------------------------------------------- *)

Lemma fk_drop : forall N f s n, frel N f s -> frel N (ubsan_halts.ZlibSpec.zmodel.InflateFast.fdrop f n)
  (UB.Spec.PngModel.InflateFast.if_drop n s).
Proof.
  intros N f s n [Hi Ho Hh Hb Hl Hbuf]. unfold ubsan_halts.ZlibSpec.zmodel.InflateFast.fdrop,
    UB.Spec.PngModel.InflateFast.if_drop.
  constructor; cbn [ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_bits ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_hold
    ubsan_halts.ZlibSpec.zmodel.InflateFast.f_in ubsan_halts.ZlibSpec.zmodel.InflateFast.f_out
    ubsan_halts.ZlibSpec.zmodel.InflateFast.f_hold ubsan_halts.ZlibSpec.zmodel.InflateFast.f_bits
    ubsan_halts.ZlibSpec.zmodel.InflateFast.f_ob
                    UB.Spec.PngModel.InflateFast.f_in UB.Spec.PngModel.InflateFast.f_out
                      UB.Spec.PngModel.InflateFast.f_hold UB.Spec.PngModel.InflateFast.f_bits
                      UB.Spec.PngModel.InflateFast.f_buf]; try assumption.
  - now rewrite Hh.
  - now rewrite Hb, fk_wrap32_u32.
Qed.

Lemma fk_drop_rng : forall n s, rng s -> 0 <= n <= UB.Spec.PngModel.InflateFast.f_bits s ->
  rng (UB.Spec.PngModel.InflateFast.if_drop n s) /\ UB.Spec.PngModel.InflateFast.f_bits
    (UB.Spec.PngModel.InflateFast.if_drop n s) = UB.Spec.PngModel.InflateFast.f_bits s - n
  /\ Q (UB.Spec.PngModel.InflateFast.if_drop n s) = Q s + n.
Proof.
  intros n s [Rb Rh Ri Ro] Hn. unfold Q, UB.Spec.PngModel.InflateFast.if_drop.
  cbn [UB.Spec.PngModel.InflateFast.f_in UB.Spec.PngModel.InflateFast.f_out UB.Spec.PngModel.InflateFast.f_hold
    UB.Spec.PngModel.InflateFast.f_bits].
  rewrite Base.u32_id by lia.
  split; [|split; lia]. constructor; cbn [UB.Spec.PngModel.InflateFast.f_in UB.Spec.PngModel.InflateFast.f_out
    UB.Spec.PngModel.InflateFast.f_hold UB.Spec.PngModel.InflateFast.f_bits]; try lia.
  now apply fk_drop_bound.
Qed.

Lemma fk_pull : forall x c sS N f s, xrel x c sS N -> frel N f s -> rng s -> UB.Spec.PngModel.InflateFast.f_bits s < 31
  ->
  frel N (ubsan_halts.ZlibSpec.zmodel.InflateFast.fpull x f) (UB.Spec.PngModel.InflateFast.if_load1 c s) /\ rng
    (UB.Spec.PngModel.InflateFast.if_load1 c s)
  /\ UB.Spec.PngModel.InflateFast.f_bits (UB.Spec.PngModel.InflateFast.if_load1 c s) =
    UB.Spec.PngModel.InflateFast.f_bits s + 8 /\ UB.Spec.PngModel.InflateFast.f_in
    (UB.Spec.PngModel.InflateFast.if_load1 c s) = UB.Spec.PngModel.InflateFast.f_in s + 1
  /\ Q (UB.Spec.PngModel.InflateFast.if_load1 c s) = Q s.
Proof.
  intros x c sS N f s X [Hi Ho Hh Hb Hl Hbuf] [Rb Rh Ri Ro] H31.
  destruct (xr_in _ _ _ _ X (UB.Spec.PngModel.InflateFast.f_in s) Ri) as [Hin Hbyte].
  pose proof (fk_pull_bound _ _ _ Rh Hbyte ltac:(lia)) as Hpb.
  assert (H39 : 2 ^ (UB.Spec.PngModel.InflateFast.f_bits s + 8) <= 2 ^ 39) by (apply Z.pow_le_mono_r; lia).
  unfold ubsan_halts.ZlibSpec.zmodel.InflateFast.fpull, UB.Spec.PngModel.InflateFast.if_load1, Q.
  cbn [ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_in ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_bits
    ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_hold ubsan_halts.ZlibSpec.zmodel.InflateFast.f_in
    ubsan_halts.ZlibSpec.zmodel.InflateFast.f_out ubsan_halts.ZlibSpec.zmodel.InflateFast.f_hold
    ubsan_halts.ZlibSpec.zmodel.InflateFast.f_bits ubsan_halts.ZlibSpec.zmodel.InflateFast.f_ob
       UB.Spec.PngModel.InflateFast.f_in UB.Spec.PngModel.InflateFast.f_out UB.Spec.PngModel.InflateFast.f_hold
         UB.Spec.PngModel.InflateFast.f_bits UB.Spec.PngModel.InflateFast.f_buf].
  rewrite Hi, Hb, Hh, Hin.
  assert (Hsh : shl64 (UB.Spec.PngModel.InflateFast.f_inbuf c (UB.Spec.PngModel.InflateFast.f_in s))
    (UB.Spec.PngModel.InflateFast.f_bits s)
                = Z.shiftl (UB.Spec.PngModel.InflateFast.f_inbuf c (UB.Spec.PngModel.InflateFast.f_in s))
                  (UB.Spec.PngModel.InflateFast.f_bits s)).
  { unfold shl64. apply wrap64_id. rewrite Z.shiftl_mul_pow2 by lia.
    pose proof (fk_pow_pos (UB.Spec.PngModel.InflateFast.f_bits s) ltac:(lia)). split; [nia|].
    assert (2 ^ 39 < 2 ^ 64) by (apply Z.pow_lt_mono_r; lia). nia. }
  rewrite Hsh. rewrite Z.shiftl_mul_pow2 by lia.
  rewrite wrap64_id.
  2:{ assert (2 ^ 39 < 2 ^ 64) by (apply Z.pow_lt_mono_r; lia). lia. }
  rewrite ?wrap32_id by lia.
  split; [constructor; cbn [ubsan_halts.ZlibSpec.zmodel.InflateFast.f_in ubsan_halts.ZlibSpec.zmodel.InflateFast.f_out
    ubsan_halts.ZlibSpec.zmodel.InflateFast.f_hold ubsan_halts.ZlibSpec.zmodel.InflateFast.f_bits
    ubsan_halts.ZlibSpec.zmodel.InflateFast.f_ob UB.Spec.PngModel.InflateFast.f_in UB.Spec.PngModel.InflateFast.f_out
    UB.Spec.PngModel.InflateFast.f_hold UB.Spec.PngModel.InflateFast.f_bits UB.Spec.PngModel.InflateFast.f_buf]; first
    [reflexivity | assumption]|].
  split; [constructor; cbn [UB.Spec.PngModel.InflateFast.f_in UB.Spec.PngModel.InflateFast.f_out
    UB.Spec.PngModel.InflateFast.f_hold UB.Spec.PngModel.InflateFast.f_bits]; lia|].
  split; [reflexivity|]. split; [reflexivity|]. lia.
Qed.

Lemma fk_set_len : forall N f s v, frel N f s -> frel N (ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_len f v) s.
Proof. intros N f s v [Hi Ho Hh Hb Hl Hbuf]. now constructor. Qed.
Lemma fk_set_dist : forall N f s v, frel N f s -> frel N (ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_dist f v) s.
Proof. intros N f s v [Hi Ho Hh Hb Hl Hbuf]. now constructor. Qed.
Lemma fk_set_op : forall N f s v, frel N f s -> frel N (ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_op f v) s.
Proof. intros N f s v [Hi Ho Hh Hb Hl Hbuf]. now constructor. Qed.
Lemma fk_set_from : forall N f s v, frel N f s -> frel N (ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_from f v) s.
Proof. intros N f s v [Hi Ho Hh Hb Hl Hbuf]. now constructor. Qed.

(** [*out++ = v], the literal write. *)
Lemma fk_put : forall N f s v, frel N f s -> 0 <= UB.Spec.PngModel.InflateFast.f_out s < N ->
  frel N (ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_out (ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_ob f (arr_set
    (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_ob f) (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_out f) v))
    (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_out f + 1))
         (UB.Spec.PngModel.InflateFast.if_put v s).
Proof.
  intros N f s v [Hi Ho Hh Hb Hl Hbuf] Hout. unfold UB.Spec.PngModel.InflateFast.if_put.
  constructor; cbn [ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_out ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_ob
    ubsan_halts.ZlibSpec.zmodel.InflateFast.f_in ubsan_halts.ZlibSpec.zmodel.InflateFast.f_out
    ubsan_halts.ZlibSpec.zmodel.InflateFast.f_hold ubsan_halts.ZlibSpec.zmodel.InflateFast.f_bits
    ubsan_halts.ZlibSpec.zmodel.InflateFast.f_ob
                    UB.Spec.PngModel.InflateFast.f_in UB.Spec.PngModel.InflateFast.f_out
                      UB.Spec.PngModel.InflateFast.f_hold UB.Spec.PngModel.InflateFast.f_bits
                      UB.Spec.PngModel.InflateFast.f_buf]; try congruence.
  - now rewrite arr_len_set.
  - rewrite Ho. apply arr_rel_set; [exact Hbuf|]. intros _. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 5.  Copies                                                                *)
(* ------------------------------------------------------------------------- *)

(** [n] single-byte copies on S5's side, innermost first (as RT's [if_copyn]). *)
Fixpoint cpn (n : nat) (x : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffx) (f :
  ubsan_halts.ZlibSpec.zmodel.InflateFast.ffs) : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffs :=
  match n with O => f | S k => cpn k x (ubsan_halts.ZlibSpec.zmodel.InflateFast.cp1 x f) end.

Lemma fk_cp1 : forall x c N f s i, frel N f s -> ubsan_halts.ZlibSpec.zmodel.InflateFast.f_from f =
  ubsan_halts.ZlibSpec.zmodel.InflateFast.FOut i ->
  0 <= i < N -> 0 <= UB.Spec.PngModel.InflateFast.f_out s < N ->
  frel N (ubsan_halts.ZlibSpec.zmodel.InflateFast.cp1 x f) (UB.Spec.PngModel.InflateFast.if_put
    (UB.Spec.PngModel.InflateFast.if_read c s (UB.Spec.PngModel.InflateFast.SrcOut i)) s)
  /\ ubsan_halts.ZlibSpec.zmodel.InflateFast.f_from (ubsan_halts.ZlibSpec.zmodel.InflateFast.cp1 x f) =
    ubsan_halts.ZlibSpec.zmodel.InflateFast.FOut (i + 1).
Proof.
  intros x c N f s i F Hfr Hi Ho. unfold ubsan_halts.ZlibSpec.zmodel.InflateFast.cp1. rewrite Hfr.
  cbn [ubsan_halts.ZlibSpec.zmodel.InflateFast.from_succ UB.Spec.PngModel.InflateFast.if_read].
  replace (arr_get (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_ob f) i) with (UB.Spec.PngModel.InflateFast.f_buf s i) by
    (symmetry; apply (fr_buf _ _ _ F); lia).
  split; [|cbn [ubsan_halts.ZlibSpec.zmodel.InflateFast.f_from ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_from
    ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_out ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_ob]; rewrite Hfr;
    reflexivity].
  pose proof (fk_put N f s (UB.Spec.PngModel.InflateFast.f_buf s i) F Ho) as H.
  destruct H as [Hi' Ho' Hh' Hb' Hl' Hbuf']. constructor; assumption.
Qed.

Lemma fk_cpn : forall x c n N f s i, frel N f s -> ubsan_halts.ZlibSpec.zmodel.InflateFast.f_from f =
  ubsan_halts.ZlibSpec.zmodel.InflateFast.FOut i ->
  0 <= i < UB.Spec.PngModel.InflateFast.f_out s -> UB.Spec.PngModel.InflateFast.f_out s + Z.of_nat n <= N ->
  frel N (cpn n x f) (fst (UB.Spec.PngModel.InflateFast.if_copyn n c s (UB.Spec.PngModel.InflateFast.SrcOut i)))
  /\ ubsan_halts.ZlibSpec.zmodel.InflateFast.f_from (cpn n x f) = ubsan_halts.ZlibSpec.zmodel.InflateFast.FOut (i +
    Z.of_nat n).
Proof.
  intros x c n. induction n as [|n IH]; intros N f s i F Hfr Hi Hn.
  - cbn [cpn UB.Spec.PngModel.InflateFast.if_copyn fst]. rewrite Z.add_0_r. now split.
  - cbn [cpn UB.Spec.PngModel.InflateFast.if_copyn].
    destruct (fk_cp1 x c N f s i F Hfr ltac:(lia) ltac:(lia)) as [F1 Hfr1].
    cbn [UB.Spec.PngModel.InflateFast.if_bump].
    destruct (IH N _ _ (i + 1) F1 Hfr1) as [F2 Hfr2].
    + cbn [UB.Spec.PngModel.InflateFast.if_put UB.Spec.PngModel.InflateFast.f_out]. lia.
    + cbn [UB.Spec.PngModel.InflateFast.if_put UB.Spec.PngModel.InflateFast.f_out]. lia.
    + split; [exact F2|]. rewrite Hfr2. f_equal. lia.
Qed.

Lemma fk_flen_cp1 : forall x f, ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len
  (ubsan_halts.ZlibSpec.zmodel.InflateFast.cp1 x f) = ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len f.
Proof. intros x [fi fo fh fb fl fd fop ffr fob]. reflexivity. Qed.

Lemma fk_cp1_len : forall x f v, ubsan_halts.ZlibSpec.zmodel.InflateFast.cp1 x
  (ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_len f v) = ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_len
  (ubsan_halts.ZlibSpec.zmodel.InflateFast.cp1 x f) v.
Proof. intros x [fi fo fh fb fl fd fop ffr fob] v. reflexivity. Qed.

Lemma fk_cpn_len : forall n x f v, cpn n x (ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_len f v) =
  ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_len (cpn n x f) v.
Proof.
  induction n as [|n IH]; intros x f v; [reflexivity|].
  cbn [cpn]. rewrite fk_cp1_len. apply IH.
Qed.

Lemma fk_len_len : forall f a b, ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_len
  (ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_len f a) b = ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_len f b.
Proof. intros [fi fo fh fb fl fd fop ffr fob] a b. reflexivity. Qed.

Lemma fk_cpn_add : forall a b x f, cpn (a + b) x f = cpn b x (cpn a x f).
Proof. induction a as [|a IH]; intros b x f; [reflexivity|]. cbn [cpn Nat.add]. apply IH. Qed.

Definition do3_body (x : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffx) : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffs ->
  bool * ubsan_halts.ZlibSpec.zmodel.InflateFast.ffs :=
  fun f => let f := ubsan_halts.ZlibSpec.zmodel.InflateFast.cp1 x (ubsan_halts.ZlibSpec.zmodel.InflateFast.cp1 x
    (ubsan_halts.ZlibSpec.zmodel.InflateFast.cp1 x f)) in
           let f := ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_len f (wrap32
             (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len f - 3)) in
           (2 <? ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len f, f).

Lemma fk_do3_eq : forall x f, ubsan_halts.ZlibSpec.zmodel.InflateFast.copy_do3 x f = loopZ
  (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len f + 1) (do3_body x) f.
Proof. reflexivity. Qed.

Lemma fk_do3_body : forall x f, do3_body x f
  = (2 <? wrap32 (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len f - 3), ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_len
    (cpn 3 x f) (wrap32 (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len f - 3))).
Proof.
  intros x f. unfold do3_body. cbv zeta. cbn [cpn ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len
    ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_len].
  rewrite !fk_flen_cp1. reflexivity.
Qed.

Lemma fk_do3_loop : forall x q f n r, (1 <= q)%nat -> ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len f = 3 * Z.of_nat q +
  r ->
  0 <= r <= 2 -> Z.of_nat q <= n -> 3 * Z.of_nat q + r < 2 ^ 32 ->
  loopZ n (do3_body x) f = ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_len (cpn (3 * q) x f) r.
Proof.
  intros x q. induction q as [|q IH]; intros f n r Hq Hl Hr Hn Hlt; [lia|].
  rewrite loopZ_step by lia. rewrite fk_do3_body, Hl.
  rewrite ?(wrap32_id (3 * Z.of_nat (S q) + r - 3)) by lia.
  cbv beta iota.
  destruct q as [|q].
  - replace (2 <? 3 * Z.of_nat 1 + r - 3) with false by (symmetry; apply Z.ltb_ge; lia).
    replace (3 * Z.of_nat 1 + r - 3) with r by lia. reflexivity.
  - replace (2 <? 3 * Z.of_nat (S (S q)) + r - 3) with true by (symmetry; apply Z.ltb_lt; lia).
    rewrite (IH _ (n - 1) r) by (cbn [ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len
      ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_len]; lia).
    rewrite fk_cpn_len, fk_len_len.
    replace (3 * S (S q))%nat with (3 + 3 * S q)%nat by lia.
    rewrite fk_cpn_add. reflexivity.
Qed.

Lemma fk_tail : forall x g r, 0 <= r <= 2 ->
  ubsan_halts.ZlibSpec.zmodel.InflateFast.copy_tail x (ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_len g r) =
    ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_len (cpn (Z.to_nat r) x g) r.
Proof.
  intros x g r Hr. unfold ubsan_halts.ZlibSpec.zmodel.InflateFast.copy_tail. cbn
    [ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_len].
  assert (r = 0 \/ r = 1 \/ r = 2) as [ -> | [ -> | -> ] ] by lia.
  - reflexivity.
  - cbn [Z.eqb negb Z.ltb Z.compare]. rewrite fk_cp1_len. reflexivity.
  - cbn [Z.eqb negb Z.ltb Z.compare]. rewrite fk_cp1_len.
    cbn [ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_len Z.ltb
      Z.compare]. rewrite fk_cp1_len. reflexivity.
Qed.

(** S5's direct copy is [len] single-byte copies. *)
Lemma fk_copy_s5 : forall x f, 3 <= ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len f <= 258 ->
  ubsan_halts.ZlibSpec.zmodel.InflateFast.copy_tail x (ubsan_halts.ZlibSpec.zmodel.InflateFast.copy_do3 x f)
  = ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_len (cpn (Z.to_nat (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len f)) x
    f) (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len f mod 3).
Proof.
  intros x f Hl. rewrite fk_do3_eq.
  pose proof (Z.div_mod (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len f) 3 ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len f) 3 ltac:(lia)) as Hm.
  assert (Hq : 1 <= ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len f / 3) by (apply Z.div_le_lower_bound; lia).
  rewrite (fk_do3_loop x (Z.to_nat (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len f / 3)) f _
    (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len f mod 3)) by lia.
  rewrite fk_tail by lia. rewrite <- fk_cpn_add.
  f_equal. f_equal. lia.
Qed.

Lemma fk_copyn_add : forall a b c s r,
  UB.Spec.PngModel.InflateFast.if_copyn (a + b) c s r
  = UB.Spec.PngModel.InflateFast.if_copyn b c (fst (UB.Spec.PngModel.InflateFast.if_copyn a c s r)) (snd
    (UB.Spec.PngModel.InflateFast.if_copyn a c s r)).
Proof. induction a as [|a IH]; intros b c s r; [reflexivity|]. cbn [UB.Spec.PngModel.InflateFast.if_copyn Nat.add].
  apply IH. Qed.

Lemma fk_copy3w_ok : forall k c s r len, 0 <= len < 2 ^ 32 -> len / 3 < Z.of_nat k ->
  UB.Spec.PngModel.InflateFast.if_copy3w k c s r len = Some (UB.Spec.PngModel.InflateFast.if_copyn (3 * Z.to_nat (len /
    3)) c s r, len mod 3).
Proof.
  induction k as [|k IH]; intros c s r len Hl Hk.
  - pose proof (Z.div_pos len 3 ltac:(lia) ltac:(lia)). lia.
  - cbn [UB.Spec.PngModel.InflateFast.if_copy3w]. destruct (Z.ltb_spec 2 len) as [H2|H2].
    + destruct (UB.Spec.PngModel.InflateFast.if_copyn 3 c s r) as [s1 r1] eqn:E.
      rewrite Base.u32_id by lia.
      assert (Hd : len / 3 = (len - 3) / 3 + 1).
      { replace len with ((len - 3) + 1 * 3) at 1 by ring. now rewrite Z.div_add by lia. }
      assert (Hm : len mod 3 = (len - 3) mod 3).
      { replace len with ((len - 3) + 1 * 3) at 1 by ring. now rewrite Z.mod_add by lia. }
      pose proof (Z.div_pos (len - 3) 3 ltac:(lia) ltac:(lia)).
      rewrite IH by lia. rewrite Hd, Hm.
      replace (3 * Z.to_nat ((len - 3) / 3 + 1))%nat with (3 + 3 * Z.to_nat ((len - 3) / 3))%nat by lia.
      rewrite fk_copyn_add, E. reflexivity.
    + rewrite (Z.div_small len 3) by lia. rewrite (Z.mod_small len 3) by lia. reflexivity.
Qed.

Lemma fk_copy3w_none : forall k c s r len, 3 * Z.of_nat k <= len < 2 ^ 32 ->
  UB.Spec.PngModel.InflateFast.if_copy3w k c s r len = None.
Proof.
  induction k as [|k IH]; intros c s r len Hl; [reflexivity|].
  cbn [UB.Spec.PngModel.InflateFast.if_copy3w]. replace (2 <? len) with true by (symmetry; apply Z.ltb_lt; lia).
  destruct (UB.Spec.PngModel.InflateFast.if_copyn 3 c s r) as [s1 r1]. rewrite Base.u32_id by lia. apply IH. lia.
Qed.

Lemma fk_copytail : forall c s r l, 0 <= l <= 2 ->
  UB.Spec.PngModel.InflateFast.if_copytail c s r l = fst (UB.Spec.PngModel.InflateFast.if_copyn (Z.to_nat l) c s r).
Proof.
  intros c s r l Hl. unfold UB.Spec.PngModel.InflateFast.if_copytail.
  assert (l = 0 \/ l = 1 \/ l = 2) as [ -> | [ -> | -> ] ] by lia; reflexivity.
Qed.

Lemma fk_copydirect_ok : forall c s r len, 3 <= len <= 258 ->
  UB.Spec.PngModel.InflateFast.if_copydirect c s r len = Some (fst (UB.Spec.PngModel.InflateFast.if_copyn (Z.to_nat len)
    c s r)).
Proof.
  intros c s r len Hl. unfold UB.Spec.PngModel.InflateFast.if_copydirect.
  destruct (UB.Spec.PngModel.InflateFast.if_copyn 3 c s r) as [s1 r1] eqn:E.
  rewrite Base.u32_id by lia. unfold UB.Spec.PngModel.InflateFast.copy_fuel.
  pose proof (Z.div_mod (len - 3) 3 ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound (len - 3) 3 ltac:(lia)) as Hm.
  pose proof (Z.div_pos (len - 3) 3 ltac:(lia) ltac:(lia)) as Hq.
  rewrite fk_copy3w_ok by lia.
  destruct (UB.Spec.PngModel.InflateFast.if_copyn (3 * Z.to_nat ((len - 3) / 3)) c s1 r1) as [s2 r2] eqn:E2.
  rewrite fk_copytail by lia. f_equal.
  replace (Z.to_nat len) with (3 + (3 * Z.to_nat ((len - 3) / 3) + Z.to_nat ((len - 3) mod 3)))%nat by lia.
  rewrite fk_copyn_add, E. cbn [fst snd]. rewrite fk_copyn_add, E2. reflexivity.
Qed.

Lemma fk_copydirect_none : forall c s r len, 0 <= len < 3 -> UB.Spec.PngModel.InflateFast.if_copydirect c s r len =
  None.
Proof.
  intros c s r len Hl. unfold UB.Spec.PngModel.InflateFast.if_copydirect.
  destruct (UB.Spec.PngModel.InflateFast.if_copyn 3 c s r) as [s1 r1].
  assert (Hu : Base.u32 (len - 3) = len - 3 + 4294967296).
  { unfold Base.u32. symmetry. apply (Z.mod_unique _ _ (-1)); lia. }
  rewrite Hu. unfold UB.Spec.PngModel.InflateFast.copy_fuel. rewrite fk_copy3w_none by lia. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 6.  One level of each decode, with the intermediate states as arguments   *)
(* ------------------------------------------------------------------------- *)

(** Unfolding a decode level by [cbn] substitutes every [let]-bound state into
    every use (a 200 KB term for one [dodist] level).  These definitions cut the
    body at its states instead; each [*_S] lemma is [reflexivity]. *)

(** RT, [if_dodist]. *)
Definition rd_win (c : UB.Spec.PngModel.InflateFast.IfCtx) (len : Z) (s3 : UB.Spec.PngModel.InflateFast.IfSt) (dist od :
  Z) : UB.Spec.PngModel.InflateFast.IfBody :=
  let ow := Base.u32 (dist - od) in
  if Z.ltb (UB.Spec.PngModel.InflateFast.f_whave c) ow && negb (Z.eqb (UB.Spec.PngModel.InflateFast.f_sane c) 0) then
    UB.Spec.PngModel.InflateFast.BodyBad s3 UB.Spec.PngModel.InflateFast.MSG_DIST_FAR
  else let '(s4, r4, len4) := UB.Spec.PngModel.InflateFast.if_winphase c s3 dist ow len in
       match UB.Spec.PngModel.InflateFast.if_copy3w UB.Spec.PngModel.InflateFast.copy_fuel c s4 r4 len4 with
       | None => UB.Spec.PngModel.InflateFast.BodyFuel
       | Some (s5, r5, l5) => UB.Spec.PngModel.InflateFast.BodyOk (UB.Spec.PngModel.InflateFast.if_copytail c s5 r5 l5)
       end.

Definition rd_tail (c : UB.Spec.PngModel.InflateFast.IfCtx) (len : Z) (s3 : UB.Spec.PngModel.InflateFast.IfSt) (dist :
  Z) : UB.Spec.PngModel.InflateFast.IfBody :=
  let od := (UB.Spec.PngModel.InflateFast.f_out s3 - UB.Spec.PngModel.InflateFast.f_beg c) in   (*         P1: as the
    twin's if_dodist (no u32) *)
  if Z.ltb od dist then rd_win c len s3 dist od
  else match UB.Spec.PngModel.InflateFast.if_copydirect c s3 (UB.Spec.PngModel.InflateFast.SrcOut
    (UB.Spec.PngModel.InflateFast.f_out s3 - dist)) len with
       | None => UB.Spec.PngModel.InflateFast.BodyFuel
       | Some s5 => UB.Spec.PngModel.InflateFast.BodyOk s5
       end.

Definition rd_load2 (c : UB.Spec.PngModel.InflateFast.IfCtx) (e : Z) (s1 : UB.Spec.PngModel.InflateFast.IfSt) :
  UB.Spec.PngModel.InflateFast.IfSt :=
  if Z.ltb (UB.Spec.PngModel.InflateFast.f_bits s1) e
  then let sa := UB.Spec.PngModel.InflateFast.if_load1 c s1 in if Z.ltb (UB.Spec.PngModel.InflateFast.f_bits sa) e then
    UB.Spec.PngModel.InflateFast.if_load1 c sa else sa
  else s1.

Definition rd_base (c : UB.Spec.PngModel.InflateFast.IfCtx) (len : Z) (s1 : UB.Spec.PngModel.InflateFast.IfSt) (h :
  Base.Code) : UB.Spec.PngModel.InflateFast.IfBody :=
  let e := Z.land (Base.c_op h) 15 in
  rd_tail c len (UB.Spec.PngModel.InflateFast.if_drop e (rd_load2 c e s1)) (Base.c_val h +
    UB.Spec.PngModel.InflateFast.if_low e (rd_load2 c e s1)).

Definition rd_lvl (k : nat) (c : UB.Spec.PngModel.InflateFast.IfCtx) (len : Z) (s1 : UB.Spec.PngModel.InflateFast.IfSt)
  (h : Base.Code) : UB.Spec.PngModel.InflateFast.IfBody :=
  if negb (Z.eqb (Z.land (Base.c_op h) 16) 0) then rd_base c len s1 h
  else if Z.eqb (Z.land (Base.c_op h) 64) 0
  then UB.Spec.PngModel.InflateFast.if_dodist k c len s1 (UB.Spec.PngModel.InflateFast.f_dcode c (Base.c_val h +
    UB.Spec.PngModel.InflateFast.if_low (Base.c_op h) s1))
  else UB.Spec.PngModel.InflateFast.BodyBad s1 UB.Spec.PngModel.InflateFast.MSG_DIST_CODE.

Lemma fk_rd_S : forall k c len s h,
  UB.Spec.PngModel.InflateFast.if_dodist (S k) c len s h = rd_lvl k c len (UB.Spec.PngModel.InflateFast.if_drop
    (Base.c_bits h) s) h.
Proof. reflexivity. Qed.

(** RT, [if_dolen]. *)
Definition rl_ext (c : UB.Spec.PngModel.InflateFast.IfCtx) (h : Base.Code) (s1 : UB.Spec.PngModel.InflateFast.IfSt) : Z
  * UB.Spec.PngModel.InflateFast.IfSt :=
  let e := Z.land (Base.c_op h) 15 in
  if Z.eqb e 0 then (Base.c_val h, s1)
  else let sa := if Z.ltb (UB.Spec.PngModel.InflateFast.f_bits s1) e then UB.Spec.PngModel.InflateFast.if_load1 c s1
    else s1 in
       (Base.c_val h + UB.Spec.PngModel.InflateFast.if_low e sa, UB.Spec.PngModel.InflateFast.if_drop e sa).

Definition rl_dist (c : UB.Spec.PngModel.InflateFast.IfCtx) (len : Z) (s2 : UB.Spec.PngModel.InflateFast.IfSt) :
  UB.Spec.PngModel.InflateFast.IfBody :=
  let s3 := UB.Spec.PngModel.InflateFast.if_refill15 c s2 in
  UB.Spec.PngModel.InflateFast.if_dodist UB.Spec.PngModel.InflateFast.tbl_fuel c len s3
    (UB.Spec.PngModel.InflateFast.f_dcode c (Z.land (UB.Spec.PngModel.InflateFast.f_hold s3)
    (UB.Spec.PngModel.InflateFast.f_dmask c))).

Definition rl_lvl (k : nat) (c : UB.Spec.PngModel.InflateFast.IfCtx) (s1 : UB.Spec.PngModel.InflateFast.IfSt) (h :
  Base.Code) : UB.Spec.PngModel.InflateFast.IfBody :=
  if Z.eqb (Base.c_op h) 0 then UB.Spec.PngModel.InflateFast.BodyOk (UB.Spec.PngModel.InflateFast.if_put (Base.u8
    (Base.c_val h)) s1)
  else if negb (Z.eqb (Z.land (Base.c_op h) 16) 0) then
    let '(len, s2) := rl_ext c h s1 in rl_dist c len s2
  else if Z.eqb (Z.land (Base.c_op h) 64) 0
  then UB.Spec.PngModel.InflateFast.if_dolen k c s1 (UB.Spec.PngModel.InflateFast.f_lcode c (Base.c_val h +
    UB.Spec.PngModel.InflateFast.if_low (Base.c_op h) s1))
  else if negb (Z.eqb (Z.land (Base.c_op h) 32) 0) then UB.Spec.PngModel.InflateFast.BodyEob s1
  else UB.Spec.PngModel.InflateFast.BodyBad s1 UB.Spec.PngModel.InflateFast.MSG_LIT_LEN_CODE.

Lemma fk_rl_S : forall k c s h,
  UB.Spec.PngModel.InflateFast.if_dolen (S k) c s h = rl_lvl k c (UB.Spec.PngModel.InflateFast.if_drop (Base.c_bits h)
    s) h.
Proof. intros. cbn [UB.Spec.PngModel.InflateFast.if_dolen]. unfold rl_lvl, rl_ext, rl_dist. cbv beta zeta. reflexivity.
  Qed.

Lemma fk_body_eq : forall c s, UB.Spec.PngModel.InflateFast.if_body c s
  = UB.Spec.PngModel.InflateFast.if_dolen UB.Spec.PngModel.InflateFast.tbl_fuel c
    (UB.Spec.PngModel.InflateFast.if_refill15 c s)
      (UB.Spec.PngModel.InflateFast.f_lcode c (Z.land (UB.Spec.PngModel.InflateFast.f_hold
        (UB.Spec.PngModel.InflateFast.if_refill15 c s)) (UB.Spec.PngModel.InflateFast.f_lmask c))).
Proof. intros. unfold UB.Spec.PngModel.InflateFast.if_body. cbv beta zeta. reflexivity. Qed.

(** S5, [dodist].  [sd_win] is the window branch, verbatim. *)
Definition sd_win (x : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffx) (f : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffs)
  (op : Z) : ubsan_halts.ZlibSpec.zmodel.InflateFast.fstep :=
  let op := wrap32 (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_dist f - op) in
  if (ubsan_halts.ZlibSpec.zmodel.InflateFast.x_whave x <? op) && negb (ubsan_halts.ZlibSpec.zmodel.InflateFast.x_sane x
    =? 0) then
    ubsan_halts.ZlibSpec.zmodel.InflateFast.FBreak (ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_op f op)
      ubsan_halts.ZlibSpec.zmodel.InflateState.BAD (Some MSG_invalid_distance_too_far_back)
  else
  let f := ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_op f op in
  let f :=
    if ubsan_halts.ZlibSpec.zmodel.InflateFast.x_wnext x =? 0 then
      let f := ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_from f (ubsan_halts.ZlibSpec.zmodel.InflateFast.FWin
        (ubsan_halts.ZlibSpec.zmodel.InflateFast.x_wsize x - ubsan_halts.ZlibSpec.zmodel.InflateFast.f_op f)) in
      if ubsan_halts.ZlibSpec.zmodel.InflateFast.f_op f <? ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len f then
        let f := ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_len f (wrap32
          (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len f - ubsan_halts.ZlibSpec.zmodel.InflateFast.f_op f)) in
        let f := ubsan_halts.ZlibSpec.zmodel.InflateFast.copy_op x f in
        ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_from f (ubsan_halts.ZlibSpec.zmodel.InflateFast.FOut
          (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_out f - ubsan_halts.ZlibSpec.zmodel.InflateFast.f_dist f))
      else f
    else if ubsan_halts.ZlibSpec.zmodel.InflateFast.x_wnext x <? ubsan_halts.ZlibSpec.zmodel.InflateFast.f_op f then
      let f := ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_from f (ubsan_halts.ZlibSpec.zmodel.InflateFast.FWin
        (ubsan_halts.ZlibSpec.zmodel.InflateFast.x_wsize x + ubsan_halts.ZlibSpec.zmodel.InflateFast.x_wnext x -
        ubsan_halts.ZlibSpec.zmodel.InflateFast.f_op f)) in
      let f := ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_op f (wrap32 (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_op f
        - ubsan_halts.ZlibSpec.zmodel.InflateFast.x_wnext x)) in
      if ubsan_halts.ZlibSpec.zmodel.InflateFast.f_op f <? ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len f then
        let f := ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_len f (wrap32
          (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len f - ubsan_halts.ZlibSpec.zmodel.InflateFast.f_op f)) in
        let f := ubsan_halts.ZlibSpec.zmodel.InflateFast.copy_op x f in
        let f := ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_from f (ubsan_halts.ZlibSpec.zmodel.InflateFast.FWin 0) in
        if ubsan_halts.ZlibSpec.zmodel.InflateFast.x_wnext x <? ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len f then
          let f := ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_op f (ubsan_halts.ZlibSpec.zmodel.InflateFast.x_wnext x)
            in
          let f := ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_len f (wrap32
            (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len f - ubsan_halts.ZlibSpec.zmodel.InflateFast.f_op f)) in
          let f := ubsan_halts.ZlibSpec.zmodel.InflateFast.copy_op x f in
          ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_from f (ubsan_halts.ZlibSpec.zmodel.InflateFast.FOut
            (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_out f - ubsan_halts.ZlibSpec.zmodel.InflateFast.f_dist f))
        else f
      else f
    else
      let f := ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_from f (ubsan_halts.ZlibSpec.zmodel.InflateFast.FWin
        (ubsan_halts.ZlibSpec.zmodel.InflateFast.x_wnext x - ubsan_halts.ZlibSpec.zmodel.InflateFast.f_op f)) in
      if ubsan_halts.ZlibSpec.zmodel.InflateFast.f_op f <? ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len f then
        let f := ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_len f (wrap32
          (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len f - ubsan_halts.ZlibSpec.zmodel.InflateFast.f_op f)) in
        let f := ubsan_halts.ZlibSpec.zmodel.InflateFast.copy_op x f in
        ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_from f (ubsan_halts.ZlibSpec.zmodel.InflateFast.FOut
          (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_out f - ubsan_halts.ZlibSpec.zmodel.InflateFast.f_dist f))
      else f in
  let f := ubsan_halts.ZlibSpec.zmodel.InflateFast.copy_while3 x f in
  ubsan_halts.ZlibSpec.zmodel.InflateFast.FCont (ubsan_halts.ZlibSpec.zmodel.InflateFast.copy_tail x f).

Definition sd_tail (x : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffx) (f : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffs) :
  ubsan_halts.ZlibSpec.zmodel.InflateFast.fstep :=
  let op := ubsan_halts.ZlibSpec.zmodel.InflateFast.f_out f - ubsan_halts.ZlibSpec.zmodel.InflateFast.x_beg x in
  if op <? ubsan_halts.ZlibSpec.zmodel.InflateFast.f_dist f then sd_win x f op
  else let f := ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_from f (ubsan_halts.ZlibSpec.zmodel.InflateFast.FOut
    (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_out f - ubsan_halts.ZlibSpec.zmodel.InflateFast.f_dist f)) in
       let f := ubsan_halts.ZlibSpec.zmodel.InflateFast.copy_do3 x f in
       ubsan_halts.ZlibSpec.zmodel.InflateFast.FCont (ubsan_halts.ZlibSpec.zmodel.InflateFast.copy_tail x f).

Definition sd_load2 (x : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffx) (op : Z) (f :
  ubsan_halts.ZlibSpec.zmodel.InflateFast.ffs) : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffs :=
  if ubsan_halts.ZlibSpec.zmodel.InflateFast.f_bits f <? op then let f := ubsan_halts.ZlibSpec.zmodel.InflateFast.fpull
    x f in if ubsan_halts.ZlibSpec.zmodel.InflateFast.f_bits f <? op then ubsan_halts.ZlibSpec.zmodel.InflateFast.fpull
    x f else f
  else f.

Definition sd_base (x : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffx) (here : Z) (f :
  ubsan_halts.ZlibSpec.zmodel.InflateFast.ffs) : ubsan_halts.ZlibSpec.zmodel.InflateFast.fstep :=
  let f := ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_dist f (ubsan_halts.ZlibSpec.zmodel.InflateState.code_val here)
    in
  let op := Z.land (ubsan_halts.ZlibSpec.zmodel.InflateState.code_op here) 15 in
  let f := sd_load2 x op f in
  let f := ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_dist f (wrap32 (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_dist f
    + Z.land (wrap32 (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_hold f)) (ubsan_halts.ZlibSpec.zmodel.InflateFast.zmask
    op))) in
  let f := ubsan_halts.ZlibSpec.zmodel.InflateFast.fdrop f op in
  sd_tail x f.

Definition sd_lvl (k : nat) (x : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffx) (s :
  ubsan_halts.ZlibSpec.zmodel.InflateState.inflate_state) (here : Z) (f : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffs) :
  ubsan_halts.ZlibSpec.zmodel.InflateFast.fstep :=
  if negb (Z.land (ubsan_halts.ZlibSpec.zmodel.InflateState.code_op here) 16 =? 0) then sd_base x here f
  else if Z.land (ubsan_halts.ZlibSpec.zmodel.InflateState.code_op here) 64 =? 0 then
    InflateFastU.dodist k x s (ubsan_halts.ZlibSpec.zmodel.InflateState.code_at s
      (ubsan_halts.ZlibSpec.zmodel.InflateState.is_distcode s)
                       (ubsan_halts.ZlibSpec.zmodel.InflateState.code_val here + Z.land
                         (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_hold f)
                         (ubsan_halts.ZlibSpec.zmodel.InflateFast.zmask
                         (ubsan_halts.ZlibSpec.zmodel.InflateState.code_op here)))) f
  else ubsan_halts.ZlibSpec.zmodel.InflateFast.FBreak f ubsan_halts.ZlibSpec.zmodel.InflateState.BAD (Some
    MSG_invalid_distance_code).

Lemma fk_sd_S : forall k x s here f,
  InflateFastU.dodist (S k) x s here f = sd_lvl k x s here (ubsan_halts.ZlibSpec.zmodel.InflateFast.fdrop f
    (ubsan_halts.ZlibSpec.zmodel.InflateState.code_bits here)).
Proof. intros. cbn [InflateFastU.dodist]. unfold sd_lvl, sd_base, sd_load2, sd_tail, sd_win. cbv beta zeta. reflexivity.
  Qed.

(** S5, [dolen]. *)
Definition sl_lit (here : Z) (f : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffs) :
  ubsan_halts.ZlibSpec.zmodel.InflateFast.fstep :=
  let f := ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_ob f (arr_set (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_ob f)
    (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_out f) (wrap8 (ubsan_halts.ZlibSpec.zmodel.InflateState.code_val here)))
    in
  ubsan_halts.ZlibSpec.zmodel.InflateFast.FCont (ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_out f
    (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_out f + 1)).

Definition sl_ext (x : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffx) (here : Z) (f :
  ubsan_halts.ZlibSpec.zmodel.InflateFast.ffs) : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffs :=
  let f := ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_len f (ubsan_halts.ZlibSpec.zmodel.InflateState.code_val here)
    in
  let op := Z.land (ubsan_halts.ZlibSpec.zmodel.InflateState.code_op here) 15 in
  if negb (op =? 0) then
    let f := if ubsan_halts.ZlibSpec.zmodel.InflateFast.f_bits f <? op then
      ubsan_halts.ZlibSpec.zmodel.InflateFast.fpull x f else f in
    let f := ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_len f (wrap32 (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len f
      + Z.land (wrap32 (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_hold f))
      (ubsan_halts.ZlibSpec.zmodel.InflateFast.zmask op))) in
    ubsan_halts.ZlibSpec.zmodel.InflateFast.fdrop f op
  else f.

Definition sl_dist (x : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffx) (s :
  ubsan_halts.ZlibSpec.zmodel.InflateState.inflate_state) (f : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffs) :
  ubsan_halts.ZlibSpec.zmodel.InflateFast.fstep :=
  let f := ubsan_halts.ZlibSpec.zmodel.InflateFast.fpull2_if x f in
  let here := ubsan_halts.ZlibSpec.zmodel.InflateState.code_at s (ubsan_halts.ZlibSpec.zmodel.InflateState.is_distcode
    s) (Z.land (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_hold f) (ubsan_halts.ZlibSpec.zmodel.InflateFast.x_dmask x))
    in
  InflateFastU.dodist 4 x s here f.

Definition sl_lvl (k : nat) (x : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffx) (s :
  ubsan_halts.ZlibSpec.zmodel.InflateState.inflate_state) (here : Z) (f : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffs) :
  ubsan_halts.ZlibSpec.zmodel.InflateFast.fstep :=
  if ubsan_halts.ZlibSpec.zmodel.InflateState.code_op here =? 0 then sl_lit here f
  else if negb (Z.land (ubsan_halts.ZlibSpec.zmodel.InflateState.code_op here) 16 =? 0) then sl_dist x s (sl_ext x here
    f)
  else if Z.land (ubsan_halts.ZlibSpec.zmodel.InflateState.code_op here) 64 =? 0 then
    InflateFastU.dolen k x s (ubsan_halts.ZlibSpec.zmodel.InflateState.code_at s
      (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lencode s)
                      (ubsan_halts.ZlibSpec.zmodel.InflateState.code_val here + Z.land
                        (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_hold f)
                        (ubsan_halts.ZlibSpec.zmodel.InflateFast.zmask (ubsan_halts.ZlibSpec.zmodel.InflateState.code_op
                        here)))) f
  else if negb (Z.land (ubsan_halts.ZlibSpec.zmodel.InflateState.code_op here) 32 =? 0) then
    ubsan_halts.ZlibSpec.zmodel.InflateFast.FBreak f ubsan_halts.ZlibSpec.zmodel.InflateState.TYPE None
  else ubsan_halts.ZlibSpec.zmodel.InflateFast.FBreak f ubsan_halts.ZlibSpec.zmodel.InflateState.BAD (Some
    MSG_invalid_literal_length_code).

Lemma fk_sl_S : forall k x s here f,
  InflateFastU.dolen (S k) x s here f = sl_lvl k x s here (ubsan_halts.ZlibSpec.zmodel.InflateFast.fdrop f
    (ubsan_halts.ZlibSpec.zmodel.InflateState.code_bits here)).
Proof. intros. cbn [InflateFastU.dolen]. unfold sl_lvl, sl_lit, sl_ext, sl_dist. cbv beta zeta. reflexivity. Qed.

Lemma fk_trip_eq : forall x s f, InflateFastU.fast_trip x s f
  = InflateFastU.dolen 4 x s (ubsan_halts.ZlibSpec.zmodel.InflateState.code_at s
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lencode s) (Z.land (ubsan_halts.ZlibSpec.zmodel.InflateFast.f_hold
    (ubsan_halts.ZlibSpec.zmodel.InflateFast.fpull2_if x f)) (ubsan_halts.ZlibSpec.zmodel.InflateFast.x_lmask x)))
      (ubsan_halts.ZlibSpec.zmodel.InflateFast.fpull2_if x f).
Proof. intros. unfold InflateFastU.fast_trip. cbv beta zeta. reflexivity. Qed.

(** [if_dodist] never ends a block. *)
Lemma fk_dodist_not_eob : forall k c len s h s', UB.Spec.PngModel.InflateFast.if_dodist k c len s h <>
  UB.Spec.PngModel.InflateFast.BodyEob s'.
Proof.
  induction k as [|k IH]; intros c len s h s'; [discriminate|].
  rewrite fk_rd_S. unfold rd_lvl.
  destruct (negb (Z.land (Base.c_op h) 16 =? 0)).
  - unfold rd_base, rd_tail. cbv zeta.
    destruct (_ <? _).
    + unfold rd_win. cbv zeta. destruct (_ && _); [discriminate|].
      destruct (UB.Spec.PngModel.InflateFast.if_winphase _ _ _ _ _) as [[s4 r4] len4].
      destruct (UB.Spec.PngModel.InflateFast.if_copy3w _ _ _ _ _) as [[[s5 r5] l5]|]; discriminate.
    + destruct (UB.Spec.PngModel.InflateFast.if_copydirect _ _ _ _); discriminate.
  - destruct (Z.land (Base.c_op h) 64 =? 0); [apply IH|discriminate].
Qed.

(** [op & 240 = 0] clears bits 16, 32 and 64. *)
Lemma fk_l240 : forall op, Z.land op 240 = 0 ->
  Z.land op 16 = 0 /\ Z.land op 32 = 0 /\ Z.land op 64 = 0.
Proof.
  intros op H.
  assert (G : forall m, Z.land 240 m = m -> Z.land op m = 0).
  { intros m Hm. rewrite <- Hm, Z.land_assoc, H. apply Z.land_0_l. }
  split; [apply G; reflexivity|]. split; apply G; reflexivity.
Qed.

End RtBudS.
