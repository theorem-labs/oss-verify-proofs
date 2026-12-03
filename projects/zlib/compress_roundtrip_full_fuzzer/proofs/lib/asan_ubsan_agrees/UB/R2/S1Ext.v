(* U twin of            (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.S1Ext — the extra bits, and the length base up to the distance decode (            ,           ; S1)

    [XB_ok]: the slow NEEDBITS / BITS / set / DROPBITS / add_back of LENEXT and DISTEXT reads the fast hold's low
    bits.  [LB1]: a length base takes both machines to the distance decode ([DCtx]). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Fast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Bits.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Copy.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Fwd.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Slow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Arms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Pre.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Len.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Lit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Mat.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Mrun.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma code_val_range : forall c, 0 <= code_val c <= 65535.
Proof.
  intros c. unfold code_val.
  assert (E : Z.land (Z.shiftr c 16) 65535 = Z.shiftr c 16 mod 2 ^ 16) by (apply (Z.land_ones (Z.shiftr c 16) 16); lia).
  rewrite E. pose proof (Z.mod_pos_bound (Z.shiftr c 16) (2 ^ 16) ltac:(lia)). change (2 ^ 16) with 65536 in *. lia.
Qed.

Lemma XB_ok : forall set n f lim w,
  BS (ic_input (w_c w)) f (w_r w) -> 0 <= n <= f_bits f -> n <= 15 -> f_bits f < 64 ->
  Avail lim (w_r w) -> f_in f <= lim -> lim < rt_bud ->
  Bytes (ic_input (w_c w)) (ir_next (w_r w)) (f_in f) -> ir_bits (w_r w) < 8 ->
  exists wN, XB set n w = ARun tt (back_drop n (wset_s wN (set (w_s wN) (f_hold f mod 2 ^ n))))
    /\ w_s wN = w_s w /\ w_c wN = w_c w /\ BS (ic_input (w_c w)) f (w_r wN) /\ n <= ir_bits (w_r wN)
    /\ RegsSame (w_r w) (w_r wN) /\ Avail lim (w_r wN) /\ ir_bits (w_r wN) - n < 8.
Proof.
  intros set n f lim w Hbs Hn H15 H64 Hav Hl H32 Hby H8. pose proof (bs_bits_nonneg _ _ _ Hbs) as B0.
  destruct (NEED 8 n f lim w Hbs ltac:(lia) H64 Hav Hl H32 Hby ltac:(cbn [Z.of_nat Pos.of_succ_nat]; lia))
    as (wN & E & S & C & B & Nb & Mo & Rs & Av & D).
  exists wN. split.
  - unfold XB. rewrite (abind_ARun _ _ _ _ _ E). cbv [abind BITS gr us].
    rewrite BITSv_mod by lia. rewrite <- (BS_low _ _ _ n B) by lia. reflexivity.
  - split; [exact S|]. split; [exact C|]. split; [exact B|]. split; [exact Nb|]. split; [exact Rs|].
    split; [exact Av|]. destruct D as [D|D]; [subst wN; lia | lia].
Qed.

(** ** The distance decode's entry *)

Record DCtx (fl : Z) (x : ffx) (s : inflate_state) (f : ffs) (v : iw) (g2 : ffs) (wZ : iw) : Prop := mkDC {
  dc_fr : FR x s f v;
  dc_x : XOK x s;
  dc_out : f_out f < x_end x;
  dc_in : f_in f < x_last x;
  dc_by : forall i, ir_next (w_r v) <= i < x_last x + 5 -> 0 <= arr_get (x_input x) i < 256;
  dc_sane : is_sane s <> 0;
  dc_disp : dispatch ivar_slow fl v = arm_DIST ivar_slow wZ;
  dc_c : w_c wZ = w_c v;
  dc_s : iclean (w_s wZ) = iclean s;
  dc_len : is_length (w_s wZ) = f_len g2;
  dc_rs : RegsSame (w_r v) (w_r wZ);
  dc_av : Avail (x_last x + 5) (w_r wZ);
  dc_bs : BS (x_input x) g2 (w_r wZ);
  dc_b8 : ir_bits (w_r wZ) < 8;
  dc_L : 3 <= f_len g2 <= 258;
  dc_pos : 8 * f_in g2 - f_bits g2 <= 8 * f_in f - f_bits f + 20;
  dc_64 : f_bits g2 < 64;
  dc_o : f_out g2 = f_out f;
  dc_ob : f_ob g2 = f_ob f;
  dc_inb : f_in g2 <= f_in f + 3
}.

Lemma lenset_eq : forall s v, iclean (iset_length s v) = iclean s.
Proof. reflexivity. Qed.

Lemma LB1 : forall fl x s f v f1 e g0 w1,
  XOK x s -> FR x s f v -> f_in f < x_last x -> f_out f < x_end x ->
  (forall i, ir_next (w_r v) <= i < x_last x + 5 -> 0 <= arr_get (x_input x) i < 256) -> is_sane s <> 0 ->
  PostLen fl x s f v f1 e g0 w1 -> 16 <= code_op e <= 21 ->
  exists wZ, DCtx fl x s f v (lext x (Z.land (code_op e) 15) (fset_len (fdrop g0 (code_bits e)) (code_val e))) wZ.
Proof.
  intros fl x s f v f1 e g0 w1 Hx Hfr Hin Hout Hby Hsane P Hb.
  pose proof Hfr as [Hm Fr]. pose proof Fr as [Fs Fi Fo Fp Fl Fw Fa Fah Fb Fh Fc F64 Fn0 Finb Fbeg Frm].
  pose proof Hx as (Xws & Xwh & Xwn & Xwi & Xlm & Xdm & Xsa & Xw0 & Xbeg & Xend & Xlast).
  pose proof P as [Pf1 Pd Pc [b Sb] Pbs Prs Pav [_ Plv] Pb8 P15 P64 Pin Pin2 Ppos Pout Pob Pcb Pgb Ple Pc15].
  destruct (base_bits (code_op e) ltac:(lia)) as (B16 & B32 & B64 & B240 & B15 & B0).
  destruct (Plv eq_refl Hb) as [V3 V258].
  set (E1 := Z.land (code_op e) 15) in *.
  set (g := fdrop g0 (code_bits e)) in *.
  set (wC := wset_s (wset_s (wset_s w1 (iset_length (w_s w1) (code_val e)))
                            (iset_extra (iset_length (w_s w1) (code_val e)) E1))
                    (iset_mode (iset_extra (iset_length (w_s w1) (code_val e)) E1) LENEXT)).
  assert (EC : LENK e w1 = arm_LENEXT ivar_slow wC).
  { unfold LENK. apply Z.eqb_neq in B0. rewrite B0, B32, B64. reflexivity. }
  assert (Xc : is_extra (w_s wC) = E1) by reflexivity.
  assert (Lc : is_length (w_s wC) = code_val e) by reflexivity.
  assert (Cc : w_c wC = w_c w1) by reflexivity. assert (Rc : w_r wC = w_r w1) by reflexivity.
  assert (Scl : iclean (w_s wC) = iclean s)
    by (unfold wC; cbn [w_s wset_s]; rewrite Sb, iclean_mode, iclean_extra, iclean_length, !iclean_back; exact Fs).
  pose proof (code_val_range e) as Cv.
  assert (Gpos : 8 * f_in g - f_bits g <= 8 * f_in f - f_bits f + 15) by (unfold g in *; rewrite Pgb; cbn [fdrop fset_bits fset_hold f_in]; lia).
  assert (Gin : f_in g = f_in f1) by exact Pin.
  pose proof (bs_bits_nonneg _ _ _ Pbs) as Bn0.
  pose proof (bs_bits _ _ _ Pbs) as Bbi. pose proof (bs_ahead _ _ _ Pbs) as Bah.
  destruct (Z.eqb_spec E1 0) as [E0|En].
  - (* no extra bits *)
    set (wZ := wset_s (wset_s wC (iset_was (w_s wC) (is_length (w_s wC))))
                      (iset_mode (iset_was (w_s wC) (is_length (w_s wC))) DIST)).
    exists wZ.
    assert (Lg : lext x E1 (fset_len g (code_val e)) = fset_len g (code_val e)) by (unfold lext; rewrite E0; reflexivity).
    rewrite Lg. constructor; [exact Hfr | exact Hx | exact Hout | exact Hin | exact Hby | exact Hsane | ..].
    + rewrite Pd, EC, arm_LENEXT_slow, Xc, E0. reflexivity.
    + unfold wZ; cbn [w_c wset_s]. exact Pc.
    + unfold wZ; cbn [w_s wset_s]. rewrite iclean_mode, iclean_was. exact Scl.
    + unfold wZ; cbn [w_s wset_s is_length iset_mode iset_was f_len fset_len]. exact Lc.
    + unfold wZ; cbn [w_r wset_s]. exact Prs.
    + unfold wZ; cbn [w_r wset_s]. exact Pav.
    + unfold wZ; cbn [w_r wset_s]. apply (BS_ext _ g _ (w_r w1)); [exact Pbs | reflexivity..].
    + unfold wZ; cbn [w_r wset_s]. exact Pb8.
    + cbn [f_len fset_len]. assert (Op16 : code_op e - 16 = 0) by (unfold E1 in E0; lia).
      rewrite Op16 in V258. change (2 ^ 0) with 1 in V258. lia.
    + cbn [f_in f_bits fset_len]. lia.
    + cbn [f_bits fset_len]. rewrite Pgb; lia.
    + cbn [f_out fset_len]. unfold g; cbn [fdrop fset_bits fset_hold f_out]. exact Pout.
    + cbn [f_ob fset_len]. unfold g; cbn [fdrop fset_bits fset_hold f_ob]. exact Pob.
    + cbn [f_in fset_len]. lia.
  - (* E1 extra bits *)
    assert (HE1 : 1 <= E1 <= 5) by (unfold E1 in *; lia).
    set (gl := fset_len g (code_val e)).
    set (ga := if f_bits gl <? E1 then fpull x gl else gl).
    assert (Ga : BS (x_input x) ga (w_r w1) /\ E1 <= f_bits ga /\ f_bits ga < 64
                 /\ 8 * f_in ga - f_bits ga = 8 * f_in g - f_bits g /\ f_in ga <= f_in g + 1
                 /\ f_len ga = code_val e /\ f_out ga = f_out g /\ f_ob ga = f_ob g).
    { unfold ga. destruct (Z.ltb_spec (f_bits gl) E1) as [Lt|Ge].
      - assert (Bl : BS (x_input x) gl (w_r w1)) by (apply (BS_ext _ g _ (w_r w1)); [exact Pbs | reflexivity..]).
        assert (Bp : BS (x_input x) (fpull x gl) (w_r w1)).
        { apply BS_fpull; [exact Bl | | unfold gl in *; cbn [f_bits fset_len] in *; lia].
          intros i Hi. apply Hby. pose proof Prs as (_ & _ & _ & _ & _ & Rn). unfold gl in Hi; cbn [f_in fset_len] in Hi.
          unfold gl in Lt; cbn [f_bits fset_len] in Lt. lia. }
        destruct (fpull_fields x gl) as (O1 & Ob1 & L1 & D1 & P1 & Fr1 & I1 & Bt1).
        unfold gl in *; cbn [f_bits f_in f_len f_out f_ob fset_len] in *. rewrite ?wrap32_id in Bt1 by lia.
        split; [exact Bp|]. repeat split; first [lia | exact Ob1].
      - split; [apply (BS_ext _ g _ (w_r w1)); [exact Pbs | reflexivity..]|].
        unfold gl in *; cbn [f_bits f_in f_len f_out f_ob fset_len] in *. repeat split; try reflexivity; lia. }
    destruct Ga as (Gbs & Gn & G64 & Gp & Gi1 & Gl & Go & Gob).
    assert (Ain : f_in ga <= x_last x + 5).
    { pose proof (bs_bits _ _ _ Gbs). lia. }
    destruct (XB_ok (fun s v => iset_length s (wrap32 (is_length s + v))) E1 ga (x_last x + 5) wC
                ltac:(rewrite Cc, Pc, Fi, Rc; exact Gbs) ltac:(lia) ltac:(lia) G64
                ltac:(rewrite Rc; exact Pav) Ain ltac:(lia)
                ltac:(rewrite Cc, Pc, Fi, Rc; intros i Hi; apply Hby; pose proof Prs as (_ & _ & _ & _ & _ & Rn); lia)
                ltac:(rewrite Rc; exact Pb8))
      as (wN & EX & SN & CN & BN & NbN & RsN & AvN & BtN).
    set (wX := back_drop E1 (wset_s wN (iset_length (w_s wN) (wrap32 (is_length (w_s wN) + f_hold ga mod 2 ^ E1))))).
    set (wZ := wset_s (wset_s wX (iset_was (w_s wX) (is_length (w_s wX))))
                      (iset_mode (iset_was (w_s wX) (is_length (w_s wX))) DIST)).
    exists wZ.
    assert (Lg : lext x E1 gl = fdrop (fset_len ga (wrap32 (f_len ga + Z.land (wrap32 (f_hold ga)) (zmask E1)))) E1)
      by (unfold lext; replace (E1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact En); reflexivity).
    fold gl. rewrite Lg.
    rewrite land_wrap32_zmask by lia.
    rewrite Rc in RsN. rewrite Cc, Pc, Fi in BN.
    pose proof (bs_bits _ _ _ BN) as BbN. pose proof (bs_ahead _ _ _ BN) as BaN.
    assert (Bdr : BS (x_input x) (fdrop (fset_len ga (wrap32 (f_len ga + f_hold ga mod 2 ^ E1))) E1)
                     (drop_regs E1 (w_r wN))).
    { apply BS_drop; [apply (BS_ext _ ga _ (w_r wN)); [exact BN | reflexivity..] | lia | cbn [f_bits fset_len]; lia]. }
    destruct (drop_regs_same E1 (w_r wN) ltac:(lia) ltac:(lia)) as (Rd & Bd & Nd & Hd).
    pose proof (Z.mod_pos_bound (f_hold ga) (2 ^ E1) ltac:(apply pow2_pos; lia)) as Mb.
    assert (P2E : 2 ^ E1 <= 2 ^ (code_op e - 16)) by (apply Z.pow_le_mono_r; [lia | unfold E1 in *; lia]).
    constructor; [exact Hfr | exact Hx | exact Hout | exact Hin | exact Hby | exact Hsane | ..].
    + rewrite Pd, EC, arm_LENEXT_slow, Xc.
      replace (negb (E1 =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact En).
      rewrite (abind_ARun _ _ _ _ _ EX). reflexivity.
    + unfold wZ, wX; cbn [w_c wset_s wset_r back_drop]. rewrite CN, Cc. exact Pc.
    + unfold wZ, wX; cbn [w_s wset_s wset_r back_drop]. rewrite iclean_mode, iclean_was, iclean_back, iclean_length, SN.
      exact Scl.
    + unfold wZ, wX; cbn [w_s wset_s wset_r back_drop is_length iset_mode iset_was iset_back iset_length f_len fset_len
                          fdrop fset_bits fset_hold].
      rewrite SN, Lc, Gl. reflexivity.
    + unfold wZ, wX; cbn [w_r wset_s wset_r back_drop]. exact (RegsSame_trans _ _ _ Prs (RegsSame_trans _ _ _ RsN Rd)).
    + unfold wZ, wX; cbn [w_r wset_s wset_r back_drop]. exact (Avail_drop _ _ _ AvN).
    + unfold wZ, wX; cbn [w_r wset_s wset_r back_drop]. exact Bdr.
    + unfold wZ, wX; cbn [w_r wset_s wset_r back_drop]. lia.
    + cbn [f_len fdrop fset_bits fset_hold fset_len]. rewrite Gl. rewrite ?wrap32_id by lia. lia.
    + cbn [f_in f_bits fdrop fset_bits fset_hold fset_len]. rewrite ?wrap32_id by lia. lia.
    + cbn [f_bits fdrop fset_bits fset_hold fset_len]. rewrite ?wrap32_id by lia. lia.
    + cbn [f_out fdrop fset_bits fset_hold fset_len]. rewrite Go. unfold g; cbn [fdrop fset_bits fset_hold f_out].
      exact Pout.
    + cbn [f_ob fdrop fset_bits fset_hold fset_len]. rewrite Gob. unfold g; cbn [fdrop fset_bits fset_hold f_ob].
      exact Pob.
    + cbn [f_in fdrop fset_bits fset_hold fset_len]. lia.
Qed.

End RtBudS.
