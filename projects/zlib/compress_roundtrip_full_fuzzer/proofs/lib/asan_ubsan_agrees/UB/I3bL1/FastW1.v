(* UB twin of                (pc-inflate           , I4d E1 measuring pass,                        ): Requires and qualified paths of link 1's model-dependent modules point at their UB twins. *)
(** * I3bL1.FastW1 — every body trip of RT's fast loop decodes a distance at most W (              ,           ;
             I3b link 1).

    No new table semantics. Suppose a reached fast state [s] had [if_body_d c s = Some d] with [d > W].
    - [body_d_ext]: the _d cuts read only in / hold / bits, so the state [set_out s W] (the same, with the output
      cursor at W) gives the same [d].
    - [body_bad]: at that state the body takes the same decode path and meets the window test with od = W < d and
      whave = 0, so it ends BodyBad ([d] is below       by [lk_ctx_wf0]'s value ranges, [body_d_bound]).
    - The landed trip lemma ([TripSpec]: W3Sel.w3sel_trip at root-only tables, W3DSel.w3dsel_trip at two-level ones)
      then says the stream's next symbol is a reference farther than W, which [syms_within_b W] refutes.
    [fastw_loop] is the [if_iter] induction (w3sel_trip's post facts, as in W4Sel.w4sel_loop); [fastw_args] puts it
    at the fast path's entry state, from the entry facts W4Sel.w4sel_if_model uses. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Bits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  BwStream.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Huff.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  DeflateSpec.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.InflateFast.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.InflateThy.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  ZBitsBridge.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.DecodeBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.W1Content.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.W2Stream.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.W3Trip.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.W4Fold.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.LkBody.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.FixSelCore.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.W3Sel.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.W4Sel.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.A1StmtsV3.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.W3DSel.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.W4DSel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.J1Frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3bRtW.
Local Open Scope Z_scope.

(** ** 1. The _d cuts read only in, hold and bits *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition set_out (s : IfSt) (w : Z) : IfSt := mkIfSt (f_in s) w (f_hold s) (f_bits s) (f_buf s).

(** The bodies one step open. Proofs rewrite by these: an unfold of [if_body] / [if_body_d] inside a larger proof
    can leave the kernel a conversion at fuel 16 that does not finish in 300 s. *)
Lemma if_body_d_eq : forall c s, if_body_d c s
  = if_dolen_d tbl_fuel c (if_refill15 c s) (f_lcode c (Z.land (f_hold (if_refill15 c s)) (f_lmask c))).
Proof. intros. unfold if_body_d. reflexivity. Qed.

Lemma if_body_eq : forall c s, if_body c s
  = if_dolen tbl_fuel c (if_refill15 c s) (f_lcode c (Z.land (f_hold (if_refill15 c s)) (f_lmask c))).
Proof. intros. unfold if_body. reflexivity. Qed.

End RtBudS.
Ltac rdn := cbn [f_in f_hold f_bits f_out f_buf] in *.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac rdsplit := repeat (match goal with |- context [if ?b then _ else _] =>
    lazymatch b with context [if _ then _ else _] => fail | _ => destruct b end end; rdn).
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma dodist_d_ext : forall fuel c h s s', f_in s = f_in s' -> f_hold s = f_hold s' -> f_bits s = f_bits s' ->
  if_dodist_d fuel c s h = if_dodist_d fuel c s' h.
Proof.
  induction fuel as [|k IH]; intros c h s s' Ei Eh Eb; [reflexivity|].
  cbn [if_dodist_d]. cbv zeta. unfold if_drop, if_load1, if_low. rdn.
  rewrite ?Ei, ?Eh, ?Eb.
  rdsplit; first [apply IH; reflexivity | match goal with |- ?x = ?x => reflexivity end].
Qed.

Lemma dolen_d_ext : forall fuel c h s s', f_in s = f_in s' -> f_hold s = f_hold s' -> f_bits s = f_bits s' ->
  if_dolen_d fuel c s h = if_dolen_d fuel c s' h.
Proof.
  induction fuel as [|k IH]; intros c h s s' Ei Eh Eb; [reflexivity|].
  cbn [if_dolen_d]. cbv zeta. unfold if_refill15, if_drop, if_load1, if_low. rdn.
  rewrite ?Ei, ?Eh, ?Eb.
  rdsplit; first [apply dodist_d_ext; reflexivity | apply IH; reflexivity | match goal with |- ?x = ?x => reflexivity end].
Qed.

Lemma body_d_ext : forall c s s', f_in s = f_in s' -> f_hold s = f_hold s' -> f_bits s = f_bits s' ->
  if_body_d c s = if_body_d c s'.
Proof.
  intros c s s' Ei Eh Eb. rewrite !if_body_d_eq.
  assert (E0 : f_in (if_refill15 c s) = f_in (if_refill15 c s')
               /\ f_hold (if_refill15 c s) = f_hold (if_refill15 c s')
               /\ f_bits (if_refill15 c s) = f_bits (if_refill15 c s')).
  { unfold if_refill15, if_load1. rewrite Eb.
    destruct (f_bits s' <? 15); rdn; rewrite ?Ei, ?Eh, ?Eb; auto. }
  destruct E0 as (A & B & C). rewrite B. apply dolen_d_ext; assumption.
Qed.

(** ** 2. A distance beyond the output so far ends the body at BAD (whave 0, sane) *)

Lemma out_moves : forall c n s, f_out (if_drop n s) = f_out s /\ f_out (if_load1 c s) = f_out s
  /\ f_out (if_refill15 c s) = f_out s.
Proof.
  intros c n s. split; [reflexivity|]. split; [reflexivity|].
  unfold if_refill15. destruct (_ <? 15); reflexivity.
Qed.

(** One-step unfoldings of the _d cuts, in W3Trip.if_dodist_S / if_dolen_S's own spelling. *)
Lemma dodist_d_S : forall k c s h,
  if_dodist_d (S k) c s h =
    (let s1 := if_drop (c_bits h) s in
     let op := c_op h in
     if negb (Z.eqb (Z.land op 16) 0) then
       let e := Z.land op 15 in
       let s2 := if Z.ltb (f_bits s1) e
                 then let sa := if_load1 c s1 in
                      if Z.ltb (f_bits sa) e then if_load1 c sa else sa
                 else s1 in
       Some (c_val h + if_low e s2)
     else if Z.eqb (Z.land op 64) 0 then
       if_dodist_d k c s1 (f_dcode c (c_val h + if_low op s1))
     else None).
Proof. reflexivity. Qed.

Lemma dolen_d_S : forall k c s h,
  if_dolen_d (S k) c s h =
    (let s1 := if_drop (c_bits h) s in
     let op := c_op h in
     if Z.eqb op 0 then None
     else if negb (Z.eqb (Z.land op 16) 0) then
       let e := Z.land op 15 in
       let '(_, s2) :=
         if Z.eqb e 0 then (c_val h, s1)
         else let sa := if Z.ltb (f_bits s1) e then if_load1 c s1 else s1 in
              (c_val h + if_low e sa, if_drop e sa) in
       let s3 := if_refill15 c s2 in
       if_dodist_d tbl_fuel c s3 (f_dcode c (Z.land (f_hold s3) (f_dmask c)))
     else if Z.eqb (Z.land op 64) 0 then
       if_dolen_d k c s1 (f_lcode c (c_val h + if_low op s1))
     else None).
Proof. reflexivity. Qed.

Lemma dodist_bad : forall fuel c len s h d,
  if_dodist_d fuel c s h = Some d ->
  f_beg c = 0 -> 0 <= f_out s -> f_out s < d -> d - f_out s < 4294967296 -> f_out s < 4294967296 ->
  f_whave c = 0 -> f_sane c <> 0 ->
  exists s' m, if_dodist fuel c len s h = BodyBad s' m.
Proof.
  induction fuel as [|k IH]; intros c len s h d E Hb Ho0 Ho Hd Hc Hw Hs; [discriminate E|].
  rewrite dodist_d_S in E. rewrite if_dodist_S. cbv zeta in E |- *.
  destruct (negb (Z.land (c_op h) 16 =? 0)) eqn:E16.
  - match type of E with Some ?X = Some _ => assert (Ed : X = d) by congruence end.
    rewrite Ed.
    match goal with |- context [(f_out ?S3 - f_beg c)] =>
      assert (Eo : f_out S3 = f_out s)
        by (repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity)
    end.
    rewrite Eo, Hb, Z.sub_0_r.   (*         P1: the twin has no u32 on od *)
    rewrite (proj2 (Z.ltb_lt (f_out s) d) Ho).
    rewrite (u32_id (d - f_out s)) by lia.
    rewrite Hw, (proj2 (Z.ltb_lt 0 (d - f_out s)) ltac:(lia)).
    rewrite (proj2 (Z.eqb_neq _ 0) Hs). cbn [negb andb].
    eexists; eexists; reflexivity.
  - destruct (Z.land (c_op h) 64 =? 0) eqn:E64; [|discriminate E].
    exact (IH c len _ _ d E Hb Ho0 Ho Hd Hc Hw Hs).
Qed.

Lemma dolen_bad : forall fuel c s h d,
  if_dolen_d fuel c s h = Some d ->
  f_beg c = 0 -> 0 <= f_out s -> f_out s < d -> d - f_out s < 4294967296 -> f_out s < 4294967296 ->
  f_whave c = 0 -> f_sane c <> 0 ->
  exists s' m, if_dolen fuel c s h = BodyBad s' m.
Proof.
  induction fuel as [|k IH]; intros c s h d E Hb Ho0 Ho Hd Hc Hw Hs; [discriminate E|].
  rewrite dolen_d_S in E. rewrite if_dolen_S. cbv zeta in E |- *.
  destruct (c_op h =? 0); [discriminate E|].
  destruct (negb (Z.land (c_op h) 16 =? 0)).
  - destruct (Z.land (c_op h) 15 =? 0); cbv beta iota in E |- *.
    + refine (dodist_bad _ c _ _ _ d E Hb _ _ _ _ Hw Hs);
        rewrite (proj2 (proj2 (out_moves c 0 _))); cbn [f_out if_drop]; lia.
    + match type of E with context [if_dodist_d _ c (if_refill15 c ?S2) _] =>
        assert (Eo : f_out S2 = f_out s)
          by (repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity)
      end.
      refine (dodist_bad _ c _ _ _ d E Hb _ _ _ _ Hw Hs);
        rewrite (proj2 (proj2 (out_moves c 0 _))), Eo; lia.
  - destruct (Z.land (c_op h) 64 =? 0); [|discriminate E].
    exact (IH c _ _ d E Hb Ho0 Ho Hd Hc Hw Hs).
Qed.

Lemma body_bad : forall c s d,
  if_body_d c s = Some d ->
  f_beg c = 0 -> 0 <= f_out s -> f_out s < d -> d - f_out s < 4294967296 -> f_out s < 4294967296 ->
  f_whave c = 0 -> f_sane c <> 0 ->
  exists s' m, if_body c s = BodyBad s' m.
Proof.
  (* Rewrite by the two one-step equations: an unfold here leaves the kernel a conversion at fuel 16 that does
     not finish in 300 s. *)
  intros c s d E Hb Ho0 Ho Hd Hc Hw Hs.
  assert (Eb : if_body_d c s
    = if_dolen_d tbl_fuel c (if_refill15 c s) (f_lcode c (Z.land (f_hold (if_refill15 c s)) (f_lmask c))))
    by (unfold if_body_d; reflexivity).
  assert (Eb2 : if_body c s
    = if_dolen tbl_fuel c (if_refill15 c s) (f_lcode c (Z.land (f_hold (if_refill15 c s)) (f_lmask c))))
    by (unfold if_body; reflexivity).
  rewrite Eb in E. rewrite Eb2.
  pose proof (proj2 (proj2 (out_moves c 0 s))) as Eo.
  assert (A1 : 0 <= f_out (if_refill15 c s)) by (rewrite Eo; lia).
  assert (A2 : f_out (if_refill15 c s) < d) by (rewrite Eo; lia).
  assert (A3 : d - f_out (if_refill15 c s) < 4294967296) by (rewrite Eo; lia).
  assert (A4 : f_out (if_refill15 c s) < 4294967296) by (rewrite Eo; lia).
  exact (dolen_bad tbl_fuel c (if_refill15 c s) (f_lcode c (Z.land (f_hold (if_refill15 c s)) (f_lmask c)))
           d E Hb A1 A2 A3 A4 Hw Hs).
Qed.

(** ** 3. The distance is below       at the tables [lk_ctx_wf0] describes *)

Lemma low_range : forall op s, 0 <= if_low (Z.land op 15) s < 32768.
Proof.
  intros op s. unfold if_low.
  assert (He : 0 <= Z.land op 15 < 16).
  { change 15 with (Z.ones 4). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
  rewrite Z.shiftl_1_l.
  assert (Hp : 1 <= 2 ^ Z.land op 15 <= 32768).
  { split; [apply (Z.pow_le_mono_r 2 0); lia|].
    change 32768 with (2 ^ 15). apply Z.pow_le_mono_r; lia. }
  replace (2 ^ Z.land op 15 - 1) with (Z.ones (Z.land op 15)) by (rewrite Z.ones_equiv; lia).
  rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound (f_hold s) (2 ^ Z.land op 15) ltac:(lia)). lia.
Qed.

Lemma dodist_d_bound : forall fuel c s x d, lk_ctx_wf0 c ->
  if_dodist_d fuel c s (f_dcode c (Z.land x (f_dmask c))) = Some d -> d < 98304.
Proof.
  intros fuel c s x d (_ & H2 & _ & _ & _ & Hv) E.
  destruct fuel as [|k]; [discriminate E|].
  cbn [if_dodist_d] in E. cbv zeta in E.
  destruct (Hv x (if_drop (c_bits (f_dcode c (Z.land x (f_dmask c)))) s)) as (V0 & V1).
  destruct (negb (Z.land (c_op (f_dcode c (Z.land x (f_dmask c)))) 16 =? 0)) eqn:E16.
  - injection E as <-. match goal with |- c_val ?H + if_low (Z.land (c_op ?H) 15) ?S < _ =>
      pose proof (low_range (c_op H) S) end. lia.
  - destruct (Z.land (c_op (f_dcode c (Z.land x (f_dmask c)))) 64 =? 0) eqn:E64; [|discriminate E].
    assert (Hch : dc_chains (c_op (f_dcode c (Z.land x (f_dmask c)))) = true).
    { unfold dc_chains. apply negb_false_iff in E16. rewrite E16, E64. reflexivity. }
    specialize (V1 Hch).
    pose proof (H2 _ x (if_drop (c_bits (f_dcode c (Z.land x (f_dmask c)))) s) eq_refl Hch) as Hno.
    destruct k as [|k]; [discriminate E|].
    cbn [if_dodist_d] in E. cbv zeta in E.
    destruct (negb (Z.land (c_op (f_dcode c (c_val (f_dcode c (Z.land x (f_dmask c)))
               + if_low (c_op (f_dcode c (Z.land x (f_dmask c))))
                   (if_drop (c_bits (f_dcode c (Z.land x (f_dmask c)))) s)))) 16 =? 0)) eqn:F16.
    + injection E as <-. match goal with |- c_val ?H + if_low (Z.land (c_op ?H) 15) ?S < _ =>
        pose proof (low_range (c_op H) S) end. lia.
    + exfalso. unfold dc_chains in Hno. apply negb_false_iff in F16. rewrite F16 in Hno.
      destruct (_ =? 0) eqn:F64 in E; [|discriminate E].
      rewrite F64 in Hno. discriminate Hno.
Qed.

Lemma dolen_d_reach : forall fuel c s h d, if_dolen_d fuel c s h = Some d ->
  exists s3, if_dodist_d tbl_fuel c s3 (f_dcode c (Z.land (f_hold s3) (f_dmask c))) = Some d.
Proof.
  induction fuel as [|k IH]; intros c s h d E; [discriminate E|].
  cbn [if_dolen_d] in E. cbv zeta in E.
  destruct (c_op h =? 0); [discriminate E|].
  destruct (negb (Z.land (c_op h) 16 =? 0)).
  - destruct (Z.land (c_op h) 15 =? 0); eexists; exact E.
  - destruct (Z.land (c_op h) 64 =? 0); [|discriminate E]. exact (IH c _ _ d E).
Qed.

Lemma body_d_bound : forall c s d, lk_ctx_wf0 c -> if_body_d c s = Some d -> d < 98304.
Proof.
  intros c s d Hw E. rewrite if_body_d_eq in E.
  destruct (dolen_d_reach _ c _ _ d E) as (s3 & E3).
  exact (dodist_d_bound _ c s3 (f_hold s3) d Hw E3).
Qed.

(** ** 4. The stream side *)

Lemma syms_head_ref : forall ll dl bits syms r W len dist rest,
  decode_symbols ll dl bits = Some (syms, r) -> syms_within_b W syms = true ->
  decode_lit_len ll dl bits = Some (LzRef len dist, rest) -> Z.of_nat dist <= W.
Proof.
  intros ll dl bits syms r W len dist rest HD HW Hd.
  rewrite decode_symbols_unfold, Hd in HD. cbn [lz_is_end] in HD.
  destruct (decode_symbols ll dl rest) as [[t r']|]; [|discriminate HD].
  injection HD as <- _. unfold syms_within_b in HW. cbn [forallb] in HW.
  apply andb_prop in HW. destruct HW as [HW _]. apply Z.leb_le in HW. exact HW.
Qed.

Lemma syms_tail : forall ll dl bits syms r W sy rest,
  decode_symbols ll dl bits = Some (syms, r) -> syms_within_b W syms = true ->
  decode_lit_len ll dl bits = Some (sy, rest) -> sy <> LzEnd ->
  exists tail, decode_symbols ll dl rest = Some (tail, r) /\ syms_within_b W tail = true.
Proof.
  intros ll dl bits syms r W sy rest HD HW Hd Hne.
  rewrite decode_symbols_unfold, Hd in HD.
  assert (Hend : lz_is_end sy = false) by (destruct sy; [reflexivity | reflexivity | congruence]).
  rewrite Hend in HD.
  destruct (decode_symbols ll dl rest) as [[t r']|]; [|discriminate HD].
  injection HD as <- <-. exists t. split; [reflexivity|].
  unfold syms_within_b in HW |- *. cbn [forallb] in HW. apply andb_prop in HW. exact (proj2 HW).
Qed.

(** ** 5. The fast loop *)

(** The landed trip lemmas' shape (W3Sel.w3sel_trip, W3DSel.w3dsel_trip). *)
Definition TripSpec (c : IfCtx) (ll dl : list nat) : Prop :=
  forall s, if_swf s -> if_haligned c s -> f_bits s <= 60 -> f_in s + 6 <= f_last c + 5 ->
    0 <= f_beg c <= f_out s -> f_beg c = 0 -> f_out s <= (rt_bud - 1) ->
    match if_body c s with
    | BodyOk s' =>
        exists sy rest,
          decode_lit_len ll dl (if_stream c s) = Some (sy, rest)
          /\ sy <> LzEnd
          /\ if_stream c s' = rest
          /\ resolve_lz [sy] (zslice (f_buf s) 0 (f_out s))
             = Some (zslice (f_buf s') 0 (f_out s'))
          /\ w3_post c s s'
    | BodyEob s' =>
        decode_lit_len ll dl (if_stream c s) = Some (LzEnd, if_stream c s')
        /\ f_out s' = f_out s /\ f_buf s' = f_buf s
        /\ w3_post c s s'
    | BodyBad s' m =>
        decode_lit_len ll dl (if_stream c s) = None
        \/ (exists sy rest,
              decode_lit_len ll dl (if_stream c s) = Some (sy, rest)
              /\ exists len' dist', sy = LzRef len' dist'
                 /\ Z.of_nat dist' > f_out s)
    | BodyFuel => True
    end.

Lemma trip_fix : forall c rootL rootD ll dl entl entd,
  W4Sel.w4sel_ctxpack c rootL rootD ll dl entl entd -> TripSpec c ll dl.
Proof.
  intros c rootL rootD ll dl entl entd Hpack s Hswf Hal Hcap Hroom Hbeg Hbeg0 Hocap.
  destruct Hpack as (HVl & HVd & HownL & HownD & Hle & Hde & Hinvl & Hinvd & HrL & HrD & EmL & EmD & Hwh & Hsn
                     & Hinb & _).
  exact (W3Sel.w3sel_trip c s rootL rootD ll dl entl entd HVl HVd HownL HownD Hle Hde Hinvl Hinvd HrL HrD EmL EmD
           Hwh Hsn Hinb Hswf Hal Hcap Hroom Hbeg Hbeg0 Hocap).
Qed.

Lemma trip_dyn : forall c rootL rootD ll dl entl entd,
  W4DSel.w4dsel_ctxpack c rootL rootD ll dl entl entd -> TripSpec c ll dl.
Proof.
  intros c rootL rootD ll dl entl entd Hpack s Hswf Hal Hcap Hroom Hbeg Hbeg0 Hocap.
  destruct Hpack as (HVl & HVd & HownL & HownD & Hle & Hde & _ & _ & HrL & HrD & EmL & EmD & Hwh & Hsn
                     & Hinb & _).
  exact (W3DSel.w3dsel_trip c s rootL rootD ll dl entl entd HVl HVd HownL HownD Hle Hde HrL HrD EmL EmD
           Hwh Hsn Hinb Hswf Hal Hcap Hroom Hbeg Hbeg0 Hocap).
Qed.

(** One fast trip that continues: the body fell through and the guard holds. KERNEL NOTE: [if_step] is never
    unfolded in a goal or hypothesis that is later generalized or case-split. The kernel then has to compare an
    unfolded match on [if_body c s] with a folded one; it evaluates both down every branch of the fuel-16 body
    and does not finish in 300 s (measured: the tactics run in 1 s, the Qed does not end). [if_step_eq] and the
    rewrites below keep every match folded. *)
Lemma if_step_eq : forall c s, if_step c s = match if_body c s with
  | BodyOk s' => if if_guard c s' then IfCont s' else IfStop s'
  | BodyEob s' => IfEob s' | BodyBad s' m => IfBad s' m | BodyFuel => IfFuel end.
Proof. reflexivity. Qed.

Lemma if_step_cont : forall c s s1, if_step c s = IfCont s1 -> if_body c s = BodyOk s1 /\ if_guard c s1 = true.
Proof.
  intros c s s1 H. rewrite if_step_eq in H.
  destruct (if_body c s) as [x|x|x m|] eqn:EB; rewrite ?EB in H.
  - destruct (if_guard c x) eqn:EG; [|discriminate H].
    injection H as <-. split; [reflexivity|exact EG].
  - discriminate H.
  - discriminate H.
  - discriminate H.
Qed.

Lemma if_iter_S_inv : forall c (k : nat) s s', if_iter (S k) c s = Some s' ->
  exists s1, if_body c s = BodyOk s1 /\ if_guard c s1 = true /\ if_iter k c s1 = Some s'.
Proof.
  intros c k s s' HI. rewrite if_iter_S in HI.
  destruct (if_step c s) as [s1|s1|s1|s1 m|] eqn:ES; try discriminate HI.
  destruct (if_step_cont c s s1 ES) as (A & B). exists s1. split; [exact A|]. split; [exact B|exact HI].
Qed.

(** The trip at a reached state: a distance it decodes is at most W. *)
Lemma fastw_base : forall c ll dl, TripSpec c ll dl -> lk_ctx_wf0 c ->
  forall s syms r3 W d,
  if_swf s -> if_haligned c s -> f_bits s <= 60 -> f_in s + 6 <= f_last c + 5 -> f_beg c = 0 ->
  decode_symbols ll dl (if_stream c s) = Some (syms, r3) ->
  syms_within_b W syms = true -> 0 <= W <= (rt_bud - 1) ->
  if_body_d c s = Some d -> d <= W.
Proof.
  intros c ll dl TRIP Hwf0 s syms r3 W d Hswf Hal Hcap Hroom Hbeg0 HD HW HWr Hd.
  destruct (Z.le_gt_cases d W) as [L|G]; [exact L|exfalso].
  pose proof (body_d_bound c s d Hwf0 Hd) as Hdb.
  assert (HdW : if_body_d c (set_out s W) = Some d)
    by (rewrite (body_d_ext c (set_out s W) s) by reflexivity; exact Hd).
  pose proof Hwf0 as (_ & _ & _ & Hwh & Hsn & _).
  assert (B1 : 0 <= f_out (set_out s W)) by (cbn [set_out f_out]; lia).
  assert (B2 : f_out (set_out s W) < d) by (cbn [set_out f_out]; lia).
  assert (B3 : d - f_out (set_out s W) < 4294967296) by (cbn [set_out f_out]; lia).
  assert (B4 : f_out (set_out s W) < 4294967296) by (cbn [set_out f_out]; lia).
  destruct (body_bad c (set_out s W) d HdW Hbeg0 B1 B2 B3 B4 Hwh Hsn) as (s2 & m & EB).
  assert (C1 : 0 <= f_beg c <= f_out (set_out s W)) by (cbn [set_out f_out]; lia).
  assert (C2 : f_out (set_out s W) <= (rt_bud - 1)) by (cbn [set_out f_out]; lia).
  pose proof (TRIP (set_out s W) Hswf Hal Hcap Hroom C1 Hbeg0 C2) as T.
  rewrite EB in T.
  change (if_stream c (set_out s W)) with (if_stream c s) in T.
  destruct T as [HN | (sy & rest & HdS & len' & dist' & -> & Hfar)].
  - rewrite decode_symbols_unfold, HN in HD. discriminate HD.
  - pose proof (syms_head_ref ll dl _ _ _ W len' dist' rest HD HW HdS).
    cbn [set_out f_out] in Hfar. lia.
Qed.

Lemma fastw_loop : forall c ll dl, TripSpec c ll dl -> lk_ctx_wf0 c -> f_end c <= (rt_bud - 1) ->
  forall (k : nat) s syms r3 W s' d,
  if_swf s -> if_haligned c s -> f_bits s <= 60 -> f_in s + 6 <= f_last c + 5 ->
  0 <= f_beg c <= f_out s -> f_beg c = 0 -> f_out s <= (rt_bud - 1) -> f_out s < f_end c ->
  decode_symbols ll dl (if_stream c s) = Some (syms, r3) ->
  syms_within_b W syms = true -> 0 <= W <= (rt_bud - 1) ->
  if_iter k c s = Some s' -> if_body_d c s' = Some d -> d <= W.
Proof.
  intros c ll dl TRIP Hwf0 Hendcap.
  induction k as [|k IH];
    intros s syms r3 W s' d Hswf Hal Hcap Hroom Hbeg Hbeg0 Hocap Hoend HD HW HWr HI Hd.
  - cbn [if_iter] in HI. injection HI as <-.
    exact (fastw_base c ll dl TRIP Hwf0 s syms r3 W d Hswf Hal Hcap Hroom Hbeg0 HD HW HWr Hd).
  - destruct (if_iter_S_inv c k s s' HI) as (s1 & EB & EG & HI1).
    pose proof (TRIP s Hswf Hal Hcap Hroom Hbeg Hbeg0 Hocap) as T.
    rewrite EB in T.
    destruct T as (sy & rest & Hdec & Hne & Hstr1 & _ & Hpost1).
    destruct Hpost1 as (Hsw1 & Hal1 & Hcap1 & Hinm1 & Houtm1 & Hincap1 & Hv1 & Houtc1).
    unfold if_guard in EG. apply andb_prop in EG. destruct EG as (EGin & EGout).
    apply Z.ltb_lt in EGin. apply Z.ltb_lt in EGout.
    destruct (syms_tail ll dl _ _ _ W sy rest HD HW Hdec Hne) as (tail & HDt & HWt).
    rewrite <- Hstr1 in HDt.
    exact (IH s1 tail r3 W s' d Hsw1 Hal1 Hcap1 ltac:(lia) ltac:(lia) Hbeg0 ltac:(lia) EGout HDt HWt HWr HI1 Hd).
Qed.

(** At the fast path's entry ([w4_entry_pack] and the room test), from the entry's [decode_symbols]. *)
Lemma fastw_args : forall a b ll dl syms r3 W,
  TripSpec (if_ctx a) ll dl -> lk_ctx_wf0 (if_ctx a) -> f_end (if_ctx a) <= (rt_bud - 1) ->
  w4_entry_pack a b -> br_wf b -> br_haligned b -> 6 <= br_have b -> br_have b <= (rt_bud - 6) ->
  0 <= a_next_out a -> 258 <= a_avail_out a -> a_next_out a + a_avail_out a <= (rt_bud - 1) ->
  a_start a = a_next_out a + a_avail_out a ->
  decode_symbols ll dl (br_stream b) = Some (syms, r3) -> syms_within_b W syms = true ->
  0 <= W <= (rt_bud - 1) ->
  FastW W a.
Proof.
  intros a b ll dl syms r3 W TRIP Hwf0 Hendcap Hent Hwf Halb Hh6 Hhcap Hno0 Hav258 Hsumcap Hstart HD HW HWr.
  pose proof Hent as (E1 & E2 & E3 & E4 & E5).
  pose proof Hwf as (Hwb & Hwh & Hwhave & Hwbytes).
  assert (Hstr0 : if_stream (if_ctx a) (if_st0 a) = br_stream b) by (apply w2_entry_stream; assumption).
  assert (Hsw0 : if_swf (if_st0 a)) by (apply (w2_entry_swf a b); [exact Hwf | exact E4 | exact E5]).
  assert (Hal0 : if_haligned (if_ctx a) (if_st0 a)) by (apply (w2_entry_haligned a b); assumption).
  assert (Ebits0 : f_bits (if_st0 a) = br_bits b) by (cbn [if_st0 f_bits]; exact E5).
  assert (Ein0 : f_in (if_st0 a) = br_next b) by (cbn [if_st0 f_in]; exact E2).
  assert (Eout0 : f_out (if_st0 a) = a_next_out a) by reflexivity.
  assert (Elast : f_last (if_ctx a) = br_next b + (br_have b - 5))
    by (cbn [if_ctx f_last]; rewrite E2, E3; reflexivity).
  assert (Eend : f_end (if_ctx a) = a_next_out a + (a_avail_out a - 257)) by reflexivity.
  assert (Ebeg : f_beg (if_ctx a) = a_next_out a - (a_start a - a_avail_out a)) by reflexivity.
  assert (Hbeg0 : f_beg (if_ctx a) = 0) by (rewrite Ebeg, Hstart; ring).
  rewrite <- Hstr0 in HD.
  intros k s d HI Hd.
  exact (fastw_loop (if_ctx a) ll dl TRIP Hwf0 Hendcap k (if_st0 a) syms r3 W s d Hsw0 Hal0
           ltac:(lia) ltac:(lia) ltac:(lia) Hbeg0 ltac:(lia) ltac:(lia) HD HW HWr HI Hd).
Qed.

End RtBudS.
