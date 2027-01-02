(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.S1Mrun — MATCH: the fast match tail against one to three slow MATCH pieces (            ,           )

    [MCtx]: the state after the distance's extra bits on both machines.  [match_fin] builds S1's conclusion from
    the slow end state's fields; the case lemmas supply them: from the output, too far back, one window piece (then
    the output), the wrapped window (two pieces, then the output). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZSem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZMore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.S1Fast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.S1Bits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.S1Copy.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.S1Fwd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.S1Slow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.S1Arms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.S1Pre.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.S1Len.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.S1Lit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.S1Mat.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
(* [lia] need not look for quotients in this file. *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Record MCtx (fl : Z) (x : ffx) (s : inflate_state) (f : ffs) (v : iw) (f5 : ffs) (wM : iw) : Prop := mkMC {
  mc_fr : FR x s f v;
  mc_x : XOK x s;
  mc_out : f_out f < x_end x;
  mc_disp : dispatch ivar_slow fl v = arm_MATCH ivar_slow wM;
  mc_mode : is_mode (w_s wM) = MATCH;
  mc_c : w_c wM = w_c v;
  mc_s : iclean (w_s wM) = iclean s;
  mc_rs : RegsSame (w_r v) (w_r wM);
  mc_av : Avail (x_last x + 5) (w_r wM);
  mc_bs : BS (x_input x) f5 (w_r wM);
  mc_b8 : ir_bits (w_r wM) < 8;
  mc_off : is_offset (w_s wM) = f_dist f5;
  mc_len : is_length (w_s wM) = f_len f5;
  mc_L : 3 <= f_len f5 <= 258;
  mc_D : 0 <= f_dist f5 < 2 ^ 31;
  mc_o5 : f_out f5 = f_out f;
  mc_ob5 : f_ob f5 = f_ob f;
  mc_64 : f_bits f5 < 64;
  mc_in : f_in f5 <= x_last x + 5;
  mc_sane : is_sane s <> 0
}.

Lemma trip_parts : forall f t, trip f = t -> f_ob f = fst (fst t) /\ f_out f = snd (fst t) /\ f_from f = snd t.
Proof. intros f t H. subst t. repeat split. Qed.

Lemma copied_parts : forall win n f g, CopiedFrom win n f g ->
  f_ob g = fst (fst (cpn win n (trip f))) /\ f_out g = snd (fst (cpn win n (trip f)))
  /\ f_in g = f_in f /\ f_hold g = f_hold f /\ f_bits g = f_bits f /\ f_dist g = f_dist f.
Proof.
  intros win n f g (T & I & H & B & D). destruct (trip_parts _ _ T) as (Ob & O & _). repeat split; assumption.
Qed.

(** The slow end state's fields give S1's conclusion. *)
Lemma match_fin : forall fl x s f v f5 wM v' f', MCtx fl x s f v f5 wM ->
  Steps ivar_slow fl v v' -> is_mode (w_s v') = LEN -> iclean (w_s v') = iclean (w_s wM) ->
  crest (w_c v') = crest (w_c wM) -> ic_input (w_c v') = ic_input (w_c wM) -> ic_outbuf (w_c v') = f_ob f' ->
  ir_next (w_r v') = ir_next (w_r wM) -> ir_have (w_r v') = ir_have (w_r wM) -> ir_bits (w_r v') = ir_bits (w_r wM) ->
  ir_hold (w_r v') = ir_hold (w_r wM) -> ir_in (w_r v') = ir_in (w_r wM) -> ir_out (w_r v') = ir_out (w_r wM) ->
  ir_ret (w_r v') = ir_ret (w_r wM) -> ir_put (w_r v') = f_out f' ->
  ir_left (w_r v') = ir_left (w_r wM) - (f_out f' - f_out f5) ->
  f_in f' = f_in f5 -> f_bits f' = f_bits f5 -> f_hold f' = f_hold f5 -> f_out f5 <= f_out f' <= f_out f5 + 258 ->
  exists v'', Steps ivar_slow fl v v'' /\ FR x s f' v'' /\ SAME v v'' /\ ir_bits (w_r v'') < 8.
Proof.
  intros fl x s f v f5 wM v' f' M St Md Sc Cr Ci Co En Eh Eb Eho Ei Eo Er Ep El Fi Fb Fh Fo.
  destruct M. pose proof mc_fr0 as [Hm Fr]. pose proof Fr as [Fs Fi0 Fo0 Fp Fl Fw Fa Fah Fb0 Fh0 Fc F64 Fn0 Finb Fbeg Frm].
  pose proof mc_rs0 as (Rp & Rl & Ri & Ro & Rr & Rn).
  pose proof mc_x0 as (Xws & Xwh & Xwn & Xwi & Xlm & Xdm & Xsa & Xw0 & Xbeg & Xend & Xlast).
  exists v'. split; [exact St|]. split.
  - split; [exact Md|]. destruct v' as [s' c' r']. cbn [w_s w_c w_r] in *.
    apply (FRc_after x s f f' v wM); try assumption.
    + apply (BS_ext _ f5 f' (w_r wM)); auto.
    + lia.
    + lia.
    + lia.
    + lia.
    + congruence.
    + congruence.
  - split; [unfold SAME; rewrite Cr, mc_c0; split; [reflexivity|]; lia|]. lia.
Qed.

(** Derived facts of the context. *)
Lemma mctx_facts : forall fl x s f v f5 wM, MCtx fl x s f v f5 wM ->
  ir_put (w_r wM) = f_out f /\ ir_left (w_r wM) = x_end x + 257 - f_out f /\ mW wM = f_out f - x_beg x
  /\ is_window (w_s wM) = x_window x /\ is_wsize (w_s wM) = x_wsize x /\ is_whave (w_s wM) = x_whave x
  /\ is_wnext (w_s wM) = x_wnext x /\ is_sane (w_s wM) = x_sane x /\ ic_outbuf (w_c wM) = f_ob f
  /\ 0 <= x_beg x <= f_out f /\ x_end x + 257 < 2 ^ 64 /\ 0 <= x_wnext x <= 32768 /\ x_sane x <> 0.
Proof.
  intros fl x s f v f5 wM M. destruct M. pose proof mc_fr0 as [Hm Fr].
  pose proof Fr as [Fs Fi0 Fo0 Fp Fl Fw Fa Fah Fb0 Fh0 Fc F64 Fn0 Finb Fbeg Frm].
  pose proof mc_rs0 as (Rp & Rl & Ri & Ro & Rr & Rn).
  pose proof mc_x0 as (Xws & Xwh & Xwn & Xwi & Xlm & Xdm & Xsa & Xw0 & Xbeg & Xend & Xlast).
  destruct (iclean_fields _ _ mc_s0) as (Ec & Elc & Elb & Edc & Edb & Ewin & Ews & Ewh & Ewn & Esa).
  unfold mW. rewrite Rp, Rl, Ro.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [congruence|]. split; [congruence|]. split; [congruence|].
  split; [congruence|]. split; [congruence|]. split; [rewrite mc_c0; exact Fo0|].
  split; [lia|]. split; [lia|]. split; [lia|]. congruence.
Qed.

(** ** One slow piece, field by field *)

Lemma mpiece_fields : forall w fr n, 0 <= n ->
  let t := cpn (is_window (w_s w)) (Z.to_nat n) (ic_outbuf (w_c w), ir_put (w_r w), fr) in
  ic_outbuf (w_c (mpiece w fr n)) = fst (fst t) /\ ir_put (w_r (mpiece w fr n)) = snd (fst t)
  /\ snd (fst t) = ir_put (w_r w) + n
  /\ ir_left (w_r (mpiece w fr n)) = ir_left (w_r w) - n
  /\ ir_next (w_r (mpiece w fr n)) = ir_next (w_r w) /\ ir_have (w_r (mpiece w fr n)) = ir_have (w_r w)
  /\ ir_bits (w_r (mpiece w fr n)) = ir_bits (w_r w) /\ ir_hold (w_r (mpiece w fr n)) = ir_hold (w_r w)
  /\ ir_in (w_r (mpiece w fr n)) = ir_in (w_r w) /\ ir_out (w_r (mpiece w fr n)) = ir_out (w_r w)
  /\ ir_ret (w_r (mpiece w fr n)) = ir_ret (w_r w)
  /\ ic_input (w_c (mpiece w fr n)) = ic_input (w_c w) /\ crest (w_c (mpiece w fr n)) = crest (w_c w)
  /\ iclean (w_s (mpiece w fr n)) = iclean (w_s w)
  /\ is_length (w_s (mpiece w fr n)) = is_length (w_s w) - n
  /\ is_offset (w_s (mpiece w fr n)) = is_offset (w_s w) /\ is_window (w_s (mpiece w fr n)) = is_window (w_s w)
  /\ is_wsize (w_s (mpiece w fr n)) = is_wsize (w_s w) /\ is_whave (w_s (mpiece w fr n)) = is_whave (w_s w)
  /\ is_wnext (w_s (mpiece w fr n)) = is_wnext (w_s w) /\ is_sane (w_s (mpiece w fr n)) = is_sane (w_s w)
  /\ is_mode (w_s (mpiece w fr n)) = (if is_length (w_s w) - n =? 0 then LEN else is_mode (w_s w)).
Proof.
  intros w fr n Hn t. unfold mpiece. fold t.
  pose proof (cpn_put (is_window (w_s w)) (Z.to_nat n) (ic_outbuf (w_c w), ir_put (w_r w), fr)) as Pp.
  fold t in Pp. cbn [fst snd] in Pp. rewrite Z2Nat.id in Pp by lia.
  destruct (is_length (w_s w) - n =? 0); cbn [w_s w_c w_r]; repeat split; try reflexivity; exact Pp.
Qed.

(** ** From the output *)

Lemma M_out : forall fl x s f v f5 wM, MCtx fl x s f v f5 wM -> f_dist f5 <= f_out f5 - x_beg x ->
  exists v', Steps ivar_slow fl v v' /\ FR x s (copy_tail x (copy_do3 x (toOut f5))) v' /\ SAME v v'
    /\ ir_bits (w_r v') < 8.
Proof.
  intros fl x s f v f5 wM M HD.
  destruct (mctx_facts _ _ _ _ _ _ _ M) as (Fp & Fl & FW & Fwin & Fws & Fwh & Fwn & Fsa & Fob & Fbeg & Fend & Fwn0 & Fsa0).
  pose proof M as [Mfr Mx Mout Md Mm Mc Ms Mrs Mav Mbs Mb8 Moff Mlen ML MD Mo5 Mob5 M64 Min Msane].
  assert (E1 : arm_MATCH ivar_slow wM
               = ARun tt (mpiece wM (FOut (ir_put (w_r wM) - is_offset (w_s wM))) (is_length (w_s wM))))
    by (apply MATCH_out; unfold mW in *; lia).
  assert (C : CopiedFrom (x_window x) (Z.to_nat (f_len (toOut f5))) (toOut f5) (copy_tail x (copy_do3 x (toOut f5))))
    by (apply do3_tail_copied; unfold toOut; cbn [fset_from f_len]; lia).
  set (f' := copy_tail x (copy_do3 x (toOut f5))) in *.
  destruct (copied_parts _ _ _ _ C) as (Cob & Cout & Cin & Chold & Cbits & Cdist).
  pose proof (cpn_put (x_window x) (Z.to_nat (f_len (toOut f5))) (trip (toOut f5))) as Pp.
  unfold toOut, trip in Cob, Cout, Pp, Cin, Chold, Cbits. cbn [fset_from f_ob f_out f_from f_len f_in f_hold f_bits fst snd]
    in Cob, Cout, Pp, Cin, Chold, Cbits.
  rewrite Z2Nat.id in Pp by lia.
  destruct (mpiece_fields wM (FOut (ir_put (w_r wM) - is_offset (w_s wM))) (is_length (w_s wM)) ltac:(lia))
    as (Po & Pu & Pu2 & Pl & Pn & Ph & Pb & Pho & Pi & Pou & Pr & Pci & Pcr & Psc & Pln & _ & _ & _ & _ & _ & _ & Pmd).
  apply (match_fin fl x s f v f5 wM (mpiece wM (FOut (ir_put (w_r wM) - is_offset (w_s wM))) (is_length (w_s wM))) _ M).
  - eapply St_step; [rewrite Md; exact E1 | apply St_refl].
  - rewrite Pmd, Z.sub_diag. reflexivity.
  - exact Psc.
  - exact Pcr.
  - exact Pci.
  - rewrite Po, Cob, Fwin, Fob, Fp, Moff, Mlen, <- Mob5, <- Mo5. reflexivity.
  - exact Pn.
  - exact Ph.
  - exact Pb.
  - exact Pho.
  - exact Pi.
  - exact Pou.
  - exact Pr.
  - rewrite Pu, Cout, Fwin, Fob, Fp, Moff, Mlen, <- Mob5, <- Mo5. reflexivity.
  - rewrite Pl, Cout, Pp, Mlen. lia.
  - exact Cin.
  - exact Cbits.
  - exact Chold.
  - rewrite Cout, Pp. lia.
Qed.

(** ** Too far back *)

Lemma M_far : forall fl x s f v f5 wM, MCtx fl x s f v f5 wM ->
  f_out f5 - x_beg x < f_dist f5 -> x_whave x < f_dist f5 - (f_out f5 - x_beg x) ->
  exists v', Steps ivar_slow fl v v' /\ is_mode (w_s v') = BAD
    /\ FRc x s (fset_op f5 (f_dist f5 - (f_out f5 - x_beg x))) v' /\ SAME v v'
    /\ ic_msg (w_c v') = MSG_invalid_distance_too_far_back /\ ir_bits (w_r v') < 8.
Proof.
  intros fl x s f v f5 wM M HW Hfar.
  destruct (mctx_facts _ _ _ _ _ _ _ M) as (Fp & Fl & FW & Fwin & Fws & Fwh & Fwn & Fsa & Fob & Fbeg & Fend & Fwn0 & Fsa0).
  pose proof M as [Mfr Mx Mout Md Mm Mc Ms Mrs Mav Mbs Mb8 Moff Mlen ML MD Mo5 Mob5 M64 Min Msane].
  pose proof Mfr as [Hm Fr]. pose proof Fr as [Fs Fi0 Fo0 Fp0 Fl0 Fw Fa Fah Fb0 Fh0 Fc F64 Fn0 Finb Fbeg0 Frm].
  pose proof Mrs as (Rp & Rl & Ri & Ro & Rr & Rn).
  assert (E1 : arm_MATCH ivar_slow wM = ARun tt (mbad wM)) by (apply MATCH_far; unfold mop, mW in *; lia).
  exists (mbad wM). split; [eapply St_step; [rewrite Md; exact E1 | apply St_refl]|].
  split; [reflexivity|].
  split.
  { unfold mbad. apply (FRc_after x s f _ v wM); try assumption;
      cbn [w_s w_c w_r wset_s wset_c ic_input ic_outbuf icset_msg f_out f_ob fset_op];
      first [ apply (BS_ext _ f5 _ (w_r wM)); [exact Mbs | reflexivity..]
            | reflexivity | lia | (rewrite iclean_mode; exact Ms) | (rewrite Mc; exact Fi0)
            | (rewrite Mob5; exact Fob) ]. }
  split; [unfold SAME, mbad; cbn [w_c w_r wset_s wset_c]; rewrite crest_msg, Mc; split; [reflexivity | lia]|].
  split; [reflexivity|]. exact Mb8.
Qed.

Lemma trip_toOut : forall f, trip (toOut f) = (f_ob f, f_out f, FOut (f_out f - f_dist f)).
Proof. reflexivity. Qed.

(** ** One window piece (wnext = 0, or the window holds the whole distance), then the output if the match is longer *)

Lemma M_one : forall fl x s f v f5 wM fr0 P, MCtx fl x s f v f5 wM ->
  P = f_dist f5 - (f_out f5 - x_beg x) -> 1 <= P <= x_whave x ->
  arm_MATCH ivar_slow wM = ARun tt (mpiece wM fr0 (if f_len f5 <? P then f_len f5 else P)) ->
  exists v', Steps ivar_slow fl v v' /\ FR x s (copy_tail x (copy_while3 x (W0 x (fset_from (fset_op f5 P) fr0)))) v'
    /\ SAME v v' /\ ir_bits (w_r v') < 8.
Proof.
  intros fl x s f v f5 wM fr0 P M HP HP1 E1.
  destruct (mctx_facts _ _ _ _ _ _ _ M) as (Fp & Fl & FW & Fwin & Fws & Fwh & Fwn & Fsa & Fob & Fbeg & Fend & Fwn0 & Fsa0).
  pose proof M as [Mfr Mx Mout Md Mm Mc Ms Mrs Mav Mbs Mb8 Moff Mlen ML MD Mo5 Mob5 M64 Min Msane].
  set (g0 := fset_from (fset_op f5 P) fr0).
  assert (Eop : f_op g0 = P) by reflexivity. assert (Eln : f_len g0 = f_len f5) by reflexivity.
  assert (Etr : trip g0 = (f_ob f5, f_out f5, fr0)) by reflexivity.
  unfold W0. rewrite Eop, Eln.
  destruct (Z.ltb_spec P (f_len f5)) as [Lt|Ge].
  - (* two pieces: the window, then the output *)
    rewrite ?(wrap32_id (f_len f5 - P)) by lia.
    replace (f_len f5 <? P) with false in E1 by (symmetry; apply Z.ltb_ge; lia).
    set (h0 := fset_len g0 (f_len f5 - P)).
    destruct (copy_op_copied x h0 ltac:(cbn [h0 f_op fset_len]; rewrite Eop; lia)) as [C1 L1].
    set (h1 := copy_op x h0) in *.
    assert (Lh1 : f_len h1 = f_len f5 - P) by (rewrite L1; reflexivity).
    assert (Oh0 : f_op h0 = P) by exact Eop.
    rewrite Oh0 in C1.
    destruct (copied_parts _ _ _ _ C1) as (C1ob & C1out & C1in & C1hold & C1bits & C1dist).
    assert (Th0 : trip h0 = (f_ob f5, f_out f5, fr0)) by exact Etr.
    rewrite Th0 in C1ob, C1out.
    assert (C2 : CopiedFrom (x_window x) (Z.to_nat (f_len (toOut h1))) (toOut h1) (copy_tail x (copy_while3 x (toOut h1))))
      by (apply while3_tail_copied; unfold toOut; cbn [fset_from f_len]; lia).
    set (f' := copy_tail x (copy_while3 x (toOut h1))) in *.
    destruct (copied_parts _ _ _ _ C2) as (C2ob & C2out & C2in & C2hold & C2bits & C2dist).
    rewrite trip_toOut in C2ob, C2out.
    assert (Lt2 : f_len (toOut h1) = f_len f5 - P) by exact Lh1. rewrite Lt2 in C2ob, C2out.
    pose proof (cpn_put (x_window x) (Z.to_nat P) (f_ob f5, f_out f5, fr0)) as Pp1.
    pose proof (cpn_put (x_window x) (Z.to_nat (f_len f5 - P)) (f_ob h1, f_out h1, FOut (f_out h1 - f_dist h1))) as Pp2.
    cbn [fst snd] in Pp1, Pp2. rewrite Z2Nat.id in Pp1, Pp2 by lia.
    (* the slow side *)
    destruct (mpiece_fields wM fr0 P ltac:(lia))
      as (Ao & Au & Au2 & Al & An & Ah & Ab & Aho & Ai & Aou & Ar & Aci & Acr & Asc & Aln & Aof & Awi & Aws & Awh & Awn
          & Asa & Amd).
    set (w2 := mpiece wM fr0 P) in *.
    assert (Md2 : is_mode (w_s w2) = MATCH)
      by (rewrite Amd, Mlen; replace (f_len f5 - P =? 0) with false by (symmetry; apply Z.eqb_neq; lia); exact Mm).
    assert (E2 : arm_MATCH ivar_slow w2
                 = ARun tt (mpiece w2 (FOut (ir_put (w_r w2) - is_offset (w_s w2))) (is_length (w_s w2))))
      by (apply MATCH_out; unfold mW in *; rewrite ?Al, ?Aou, ?Aln, ?Aof, ?Mlen, ?Moff; lia).
    destruct (mpiece_fields w2 (FOut (ir_put (w_r w2) - is_offset (w_s w2))) (is_length (w_s w2)) ltac:(lia))
      as (Bo & Bu & Bu2 & Bl & Bn & Bh & Bb & Bho & Bi & Bou & Br & Bci & Bcr & Bsc & Bln & _ & _ & _ & _ & _ & _ & Bmd).
    set (v' := mpiece w2 (FOut (ir_put (w_r w2) - is_offset (w_s w2))) (is_length (w_s w2))) in *.
    rewrite Awi, Fwin, Ao, Au, Fob, Fp, Aof, Moff, Aln, Mlen, <- Mob5, <- Mo5 in Bo, Bu.
    rewrite Aln, Mlen in Bl.
    apply (match_fin fl x s f v f5 wM v' f' M).
    + eapply St_step; [rewrite Md; exact E1|].
      eapply St_step; [rewrite dispatch_MATCH by exact Md2; exact E2 | apply St_refl].
    + rewrite Bmd, Z.sub_diag. reflexivity.
    + rewrite Bsc. exact Asc.
    + rewrite Bcr. exact Acr.
    + rewrite Bci. exact Aci.
    + rewrite Bo, C2ob. rewrite ?C1ob, ?C1out, ?C1dist, ?Awi, ?Fwin, ?Ao, ?Au, ?Fob, ?Fp, <- ?Mob5, <- ?Mo5.
      cbn [fst snd] in *. unfold h0. cbn [f_dist fset_len]. reflexivity.
    + rewrite Bn. exact An.
    + rewrite Bh. exact Ah.
    + rewrite Bb. exact Ab.
    + rewrite Bho. exact Aho.
    + rewrite Bi. exact Ai.
    + rewrite Bou. exact Aou.
    + rewrite Br. exact Ar.
    + rewrite Bu, C2out. rewrite ?C1ob, ?C1out, ?C1dist, ?Awi, ?Fwin, ?Ao, ?Au, ?Fob, ?Fp, <- ?Mob5, <- ?Mo5.
      cbn [fst snd] in *. unfold h0. cbn [f_dist fset_len]. reflexivity.
    + rewrite Bl, Al, C2out, Pp2, C1out, Pp1. lia.
    + rewrite C2in. exact C1in.
    + rewrite C2bits. exact C1bits.
    + rewrite C2hold. exact C1hold.
    + rewrite C2out, Pp2, C1out, Pp1. lia.
  - (* one piece from the window *)
    replace (if f_len f5 <? P then f_len f5 else P) with (f_len f5) in E1
      by (destruct (Z.ltb_spec (f_len f5) P); lia).
    assert (C : CopiedFrom (x_window x) (Z.to_nat (f_len g0)) g0 (copy_tail x (copy_while3 x g0)))
      by (apply while3_tail_copied; rewrite Eln; lia).
    set (f' := copy_tail x (copy_while3 x g0)) in *.
    destruct (copied_parts _ _ _ _ C) as (Cob & Cout & Cin & Chold & Cbits & Cdist).
    rewrite Etr, Eln in Cob, Cout.
    pose proof (cpn_put (x_window x) (Z.to_nat (f_len f5)) (f_ob f5, f_out f5, fr0)) as Pp.
    cbn [fst snd] in Pp. rewrite Z2Nat.id in Pp by lia.
    destruct (mpiece_fields wM fr0 (f_len f5) ltac:(lia))
      as (Ao & Au & Au2 & Al & An & Ah & Ab & Aho & Ai & Aou & Ar & Aci & Acr & Asc & Aln & _ & _ & _ & _ & _ & _ & Amd).
    apply (match_fin fl x s f v f5 wM (mpiece wM fr0 (f_len f5)) f' M).
    + eapply St_step; [rewrite Md; exact E1 | apply St_refl].
    + rewrite Amd, Mlen, Z.sub_diag. reflexivity.
    + exact Asc.
    + exact Acr.
    + exact Aci.
    + rewrite Ao, Cob, Fwin, Fob, Fp, <- Mob5, <- Mo5. reflexivity.
    + exact An.
    + exact Ah.
    + exact Ab.
    + exact Aho.
    + exact Ai.
    + exact Aou.
    + exact Ar.
    + rewrite Au, Cout, Fwin, Fob, Fp, <- Mob5, <- Mo5. reflexivity.
    + rewrite Al, Cout, Pp. lia.
    + exact Cin.
    + exact Cbits.
    + exact Chold.
    + rewrite Cout, Pp. lia.
Qed.

(** ** The wrapped window: the window's tail, then its head, then the output *)

Lemma M_wrap : forall fl x s f v f5 wM P, MCtx fl x s f v f5 wM ->
  P = f_dist f5 - (f_out f5 - x_beg x) -> P <= x_whave x -> 0 < x_wnext x < P ->
  arm_MATCH ivar_slow wM = ARun tt (mpiece wM (FWin (x_wsize x - (P - x_wnext x)))
                                    (if f_len f5 <? P - x_wnext x then f_len f5 else P - x_wnext x)) ->
  exists v', Steps ivar_slow fl v v'
    /\ FR x s (copy_tail x (copy_while3 x (WW x (fset_from (fset_op f5 P) (FWin (x_wsize x + x_wnext x - P)))))) v'
    /\ SAME v v' /\ ir_bits (w_r v') < 8.
Proof.
  intros fl x s f v f5 wM P M HP HPw Hwn E1.
  destruct (mctx_facts _ _ _ _ _ _ _ M) as (Fp & Fl & FW & Fwin & Fws & Fwh & Fwn & Fsa & Fob & Fbeg & Fend & Fwn0 & Fsa0).
  pose proof M as [Mfr Mx Mout Md Mm Mc Ms Mrs Mav Mbs Mb8 Moff Mlen ML MD Mo5 Mob5 M64 Min Msane].
  set (wn := x_wnext x) in *. set (Q := P - wn) in *.
  replace (FWin (x_wsize x - Q)) with (FWin (x_wsize x + wn - P)) in E1 by (f_equal; unfold Q; lia).
  set (fr0 := FWin (x_wsize x + wn - P)) in *.
  set (g1 := fset_op (fset_from (fset_op f5 P) fr0) Q).
  assert (Ew : WW x (fset_from (fset_op f5 P) fr0) = WW1 x g1)
    by (unfold WW, g1, Q; cbn [f_op fset_from fset_op]; rewrite ?wrap32_id by lia; reflexivity).
  rewrite Ew. unfold WW1.
  assert (Eop : f_op g1 = Q) by reflexivity. assert (Eln : f_len g1 = f_len f5) by reflexivity.
  assert (Etr : trip g1 = (f_ob f5, f_out f5, fr0)) by reflexivity.
  rewrite Eop, Eln.
  destruct (mpiece_fields wM fr0 (if f_len f5 <? Q then f_len f5 else Q) ltac:(destruct (f_len f5 <? Q); lia))
    as (Ao & Au & Au2 & Al & An & Ah & Ab & Aho & Ai & Aou & Ar & Aci & Acr & Asc & Aln & Aof & Awi & Aws & Awh & Awn
        & Asa & Amd).
  destruct (Z.ltb_spec Q (f_len f5)) as [LtQ|GeQ].
  2:{ (* one piece from the window's tail *)
    replace (if f_len f5 <? Q then f_len f5 else Q) with (f_len f5) in *
      by (destruct (Z.ltb_spec (f_len f5) Q); lia).
    assert (C : CopiedFrom (x_window x) (Z.to_nat (f_len g1)) g1 (copy_tail x (copy_while3 x g1)))
      by (apply while3_tail_copied; rewrite Eln; lia).
    set (f' := copy_tail x (copy_while3 x g1)) in *.
    destruct (copied_parts _ _ _ _ C) as (Cob & Cout & Cin & Chold & Cbits & Cdist).
    rewrite Etr, Eln in Cob, Cout.
    pose proof (cpn_put (x_window x) (Z.to_nat (f_len f5)) (f_ob f5, f_out f5, fr0)) as Pp.
    cbn [fst snd] in Pp. rewrite Z2Nat.id in Pp by lia.
    apply (match_fin fl x s f v f5 wM (mpiece wM fr0 (f_len f5)) f' M).
    + eapply St_step; [rewrite Md; exact E1 | apply St_refl].
    + rewrite Amd, Mlen, Z.sub_diag. reflexivity.
    + exact Asc.
    + exact Acr.
    + exact Aci.
    + rewrite Ao, Cob, Fwin, Fob, Fp, <- Mob5, <- Mo5. reflexivity.
    + exact An.
    + exact Ah.
    + exact Ab.
    + exact Aho.
    + exact Ai.
    + exact Aou.
    + exact Ar.
    + rewrite Au, Cout, Fwin, Fob, Fp, <- Mob5, <- Mo5. reflexivity.
    + rewrite Al, Cout, Pp. lia.
    + exact Cin.
    + exact Cbits.
    + exact Chold.
    + rewrite Cout, Pp. lia. }
  (* the window's tail: Q bytes *)
  replace (if f_len f5 <? Q then f_len f5 else Q) with Q in * by (destruct (Z.ltb_spec (f_len f5) Q); lia).
  rewrite ?(wrap32_id (f_len f5 - Q)) by lia.
  set (h0 := fset_len g1 (f_len f5 - Q)).
  destruct (copy_op_copied x h0 ltac:(cbn [h0 f_op fset_len]; rewrite Eop; lia)) as [C1 L1].
  set (h1 := copy_op x h0) in *.
  assert (Oh0 : f_op h0 = Q) by exact Eop. rewrite Oh0 in C1.
  destruct (copied_parts _ _ _ _ C1) as (C1ob & C1out & C1in & C1hold & C1bits & C1dist).
  assert (Th0 : trip h0 = (f_ob f5, f_out f5, fr0)) by exact Etr. rewrite Th0 in C1ob, C1out.
  pose proof (cpn_put (x_window x) (Z.to_nat Q) (f_ob f5, f_out f5, fr0)) as Pp1.
  cbn [fst snd] in Pp1. rewrite Z2Nat.id in Pp1 by lia.
  set (h := fset_from h1 (FWin 0)).
  assert (Lh : f_len h = f_len f5 - Q) by (unfold h; cbn [fset_from f_len]; rewrite L1; reflexivity).
  assert (Th : trip h = (f_ob h1, f_out h1, FWin 0)) by reflexivity.
  (* the slow second piece: the window's head *)
  set (w2 := mpiece wM fr0 Q) in *.
  assert (Md2 : is_mode (w_s w2) = MATCH)
    by (rewrite Amd, Mlen; replace (f_len f5 - Q =? 0) with false by (symmetry; apply Z.eqb_neq; lia); exact Mm).
  assert (Mop2 : mop w2 = wn) by (unfold mop, mW; rewrite Aof, Aou, Al, Moff; unfold mW in FW; lia).
  assert (E2 : arm_MATCH ivar_slow w2
               = ARun tt (mpiece w2 (FWin 0) (if f_len f5 - Q <? wn then f_len f5 - Q else wn))).
  { rewrite MATCH_cont; unfold mop, mW in *; rewrite ?Aln, ?Aof, ?Aou, ?Al, ?Awn, ?Awh, ?Mlen, ?Moff, ?Fwn, ?Fwh in *.
    - f_equal. f_equal; [f_equal; lia|]. rewrite Mop2. reflexivity.
    - lia.
    - lia.
    - lia.
    - lia.
    - lia.
    - lia.
    - lia. }
  destruct (mpiece_fields w2 (FWin 0) (if f_len f5 - Q <? wn then f_len f5 - Q else wn)
              ltac:(destruct (f_len f5 - Q <? wn); lia))
    as (Bo & Bu & Bu2 & Bl & Bn & Bh & Bb & Bho & Bi & Bou & Br & Bci & Bcr & Bsc & Bln & Bof & Bwi & Bws & Bwh & Bwn
        & Bsa & Bmd).
  unfold WW2. fold wn. rewrite Lh.
  destruct (Z.ltb_spec wn (f_len f5 - Q)) as [LtW|GeW].
  2:{ (* two pieces: the window's tail, then its head to the end *)
    replace (if f_len f5 - Q <? wn then f_len f5 - Q else wn) with (f_len f5 - Q) in *
      by (destruct (Z.ltb_spec (f_len f5 - Q) wn); lia).
    assert (C2 : CopiedFrom (x_window x) (Z.to_nat (f_len h)) h (copy_tail x (copy_while3 x h)))
      by (apply while3_tail_copied; rewrite Lh; lia).
    set (f' := copy_tail x (copy_while3 x h)) in *.
    destruct (copied_parts _ _ _ _ C2) as (C2ob & C2out & C2in & C2hold & C2bits & C2dist).
    rewrite Th, Lh in C2ob, C2out.
    pose proof (cpn_put (x_window x) (Z.to_nat (f_len f5 - Q)) (f_ob h1, f_out h1, FWin 0)) as Pp2.
    cbn [fst snd] in Pp2. rewrite Z2Nat.id in Pp2 by lia.
    set (v' := mpiece w2 (FWin 0) (f_len f5 - Q)) in *.
    rewrite ?Bwi, ?Awi, ?Fwin, ?Au, ?Ao, ?Fob, ?Fp, <- ?Mob5, <- ?Mo5 in Bo.
    rewrite ?Bwi, ?Awi, ?Fwin, ?Au, ?Ao, ?Fob, ?Fp, <- ?Mob5, <- ?Mo5 in Bu.
    apply (match_fin fl x s f v f5 wM v' f' M).
    + eapply St_step; [rewrite Md; exact E1|].
      eapply St_step; [rewrite dispatch_MATCH by exact Md2; exact E2 | apply St_refl].
    + rewrite Bmd, Aln, Mlen. replace (f_len f5 - Q - (f_len f5 - Q) =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
      reflexivity.
    + rewrite Bsc. exact Asc.
    + rewrite Bcr. exact Acr.
    + rewrite Bci. exact Aci.
    + rewrite Bo, C2ob, C1ob, C1out. rewrite ?Fwin. reflexivity.
    + rewrite Bn. exact An.
    + rewrite Bh. exact Ah.
    + rewrite Bb. exact Ab.
    + rewrite Bho. exact Aho.
    + rewrite Bi. exact Ai.
    + rewrite Bou. exact Aou.
    + rewrite Br. exact Ar.
    + rewrite Bu, C2out, C1ob, C1out. rewrite ?Fwin. reflexivity.
    + rewrite Bl, Al, C2out, Pp2, C1out, Pp1. lia.
    + rewrite C2in. exact C1in.
    + rewrite C2bits. exact C1bits.
    + rewrite C2hold. exact C1hold.
    + rewrite C2out, Pp2, C1out, Pp1. lia. }
  (* three pieces: the window's tail, its head, then the output *)
  replace (if f_len f5 - Q <? wn then f_len f5 - Q else wn) with wn in *
    by (destruct (Z.ltb_spec (f_len f5 - Q) wn); lia).
  rewrite ?(wrap32_id (f_len f5 - Q - wn)) by lia.
  set (k0 := fset_len (fset_op h wn) (f_len f5 - Q - wn)).
  destruct (copy_op_copied x k0 ltac:(cbn [k0 f_op fset_len fset_op]; lia)) as [C3 L3].
  set (k1 := copy_op x k0) in *.
  assert (Ok0 : f_op k0 = wn) by reflexivity. rewrite Ok0 in C3.
  destruct (copied_parts _ _ _ _ C3) as (C3ob & C3out & C3in & C3hold & C3bits & C3dist).
  assert (Tk0 : trip k0 = (f_ob h1, f_out h1, FWin 0)) by reflexivity. rewrite Tk0 in C3ob, C3out.
  pose proof (cpn_put (x_window x) (Z.to_nat wn) (f_ob h1, f_out h1, FWin 0)) as Pp2.
  cbn [fst snd] in Pp2. rewrite Z2Nat.id in Pp2 by lia.
  assert (Lk1 : f_len (toOut k1) = f_len f5 - Q - wn) by (unfold toOut; cbn [fset_from f_len]; rewrite L3; reflexivity).
  assert (C4 : CopiedFrom (x_window x) (Z.to_nat (f_len (toOut k1))) (toOut k1) (copy_tail x (copy_while3 x (toOut k1))))
    by (apply while3_tail_copied; rewrite Lk1; lia).
  set (f' := copy_tail x (copy_while3 x (toOut k1))) in *.
  destruct (copied_parts _ _ _ _ C4) as (C4ob & C4out & C4in & C4hold & C4bits & C4dist).
  rewrite trip_toOut, Lk1 in C4ob, C4out.
  pose proof (cpn_put (x_window x) (Z.to_nat (f_len f5 - Q - wn)) (f_ob k1, f_out k1, FOut (f_out k1 - f_dist k1)))
    as Pp3.
  cbn [fst snd] in Pp3. rewrite Z2Nat.id in Pp3 by lia.
  set (w3 := mpiece w2 (FWin 0) wn) in *.
  assert (Md3 : is_mode (w_s w3) = MATCH)
    by (rewrite Bmd, Aln, Mlen; replace (f_len f5 - Q - wn =? 0) with false by (symmetry; apply Z.eqb_neq; lia);
        rewrite Md2; reflexivity).
  assert (E3 : arm_MATCH ivar_slow w3
               = ARun tt (mpiece w3 (FOut (ir_put (w_r w3) - is_offset (w_s w3))) (is_length (w_s w3))))
    by (apply MATCH_out; unfold mW in *; rewrite ?Bl, ?Bou, ?Bln, ?Bof, ?Al, ?Aou, ?Aln, ?Aof, ?Mlen, ?Moff; lia).
  destruct (mpiece_fields w3 (FOut (ir_put (w_r w3) - is_offset (w_s w3))) (is_length (w_s w3)) ltac:(lia))
    as (Co & Cu & Cu2 & Cl & Cn & Ch & Cb & Cho & Ci & Cou & Cr & Cci & Ccr & Csc & Cln & _ & _ & _ & _ & _ & _ & Cmd).
  set (v' := mpiece w3 (FOut (ir_put (w_r w3) - is_offset (w_s w3))) (is_length (w_s w3))) in *.
  assert (W3 : is_window (w_s w3) = x_window x) by (rewrite Bwi, Awi; exact Fwin).
  assert (L3' : is_length (w_s w3) = f_len f5 - Q - wn) by (rewrite Bln, Aln, Mlen; reflexivity).
  assert (Ob3 : ic_outbuf (w_c w3) = f_ob k1)
    by (rewrite Bo, C3ob, Awi, Ao, Au, C1ob, C1out, ?Fwin, ?Fob, ?Fp, <- ?Mob5, <- ?Mo5; reflexivity).
  assert (Pu3 : ir_put (w_r w3) = f_out k1)
    by (rewrite Bu, C3out, Awi, Ao, Au, C1ob, C1out, ?Fwin, ?Fob, ?Fp, <- ?Mob5, <- ?Mo5; reflexivity).
  assert (D3 : is_offset (w_s w3) = f_dist k1)
    by (rewrite Bof, Aof, Moff, C3dist; unfold k0, h; cbn [f_dist fset_len fset_op fset_from]; rewrite C1dist;
        reflexivity).
  rewrite W3, L3', Ob3, Pu3, D3 in Co, Cu.
  rewrite ?Bln, ?Aln, ?Mlen in Cl.
  apply (match_fin fl x s f v f5 wM v' f' M).
  - eapply St_step; [rewrite Md; exact E1|].
    eapply St_step; [rewrite dispatch_MATCH by exact Md2; exact E2|].
    eapply St_step; [rewrite dispatch_MATCH by exact Md3; exact E3 | apply St_refl].
  - rewrite Cmd, Z.sub_diag. reflexivity.
  - rewrite Csc, Bsc. exact Asc.
  - rewrite Ccr, Bcr. exact Acr.
  - rewrite Cci, Bci. exact Aci.
  - rewrite Co, C4ob. reflexivity.
  - rewrite Cn, Bn. exact An.
  - rewrite Ch, Bh. exact Ah.
  - rewrite Cb, Bb. exact Ab.
  - rewrite Cho, Bho. exact Aho.
  - rewrite Ci, Bi. exact Ai.
  - rewrite Cou, Bou. exact Aou.
  - rewrite Cr, Br. exact Ar.
  - rewrite Cu, C4out. reflexivity.
  - rewrite Cl, Bl, Al, C4out, Pp3, C3out, Pp2, C1out, Pp1. lia.
  - rewrite C4in. exact (eq_trans C3in C1in).
  - rewrite C4bits. exact (eq_trans C3bits C1bits).
  - rewrite C4hold. exact (eq_trans C3hold C1hold).
  - rewrite C4out, Pp3, C3out, Pp2, C1out, Pp1. lia.
Qed.

(** ** The match tail, all cases *)

Lemma S1_match : forall fl x s f v f5 wM, MCtx fl x s f v f5 wM ->
  match fmatch x f5 with
  | FCont f' => exists v', Steps ivar_slow fl v v' /\ FR x s f' v' /\ SAME v v' /\ ir_bits (w_r v') < 8
  | FBreak f' mode msg =>
      exists v', Steps ivar_slow fl v v' /\ is_mode (w_s v') = mode /\ FRc x s f' v' /\ SAME v v'
                 /\ ic_msg (w_c v') = match msg with Some m => m | None => ic_msg (w_c v) end
                 /\ ir_bits (w_r v') < 8
  end.
Proof.
  intros fl x s f v f5 wM M.
  destruct (mctx_facts _ _ _ _ _ _ _ M) as (Fp & Fl & FW & Fwin & Fws & Fwh & Fwn & Fsa & Fob & Fbeg & Fend & Fwn0 & Fsa0).
  pose proof M as [Mfr Mx Mout Md Mm Mc Ms Mrs Mav Mbs Mb8 Moff Mlen ML MD Mo5 Mob5 M64 Min Msane].
  rewrite fmatch_eq. rewrite ?(wrap32_id (f_out f5 - x_beg x)) by lia.
  destruct (Z.ltb_spec (f_out f5 - x_beg x) (f_dist f5)) as [Win|Out].
  2:{ unfold FOUT. apply (M_out fl x s f v f5 wM M). lia. }
  rewrite ?(wrap32_id (f_dist f5 - (f_out f5 - x_beg x))) by lia.
  set (P := f_dist f5 - (f_out f5 - x_beg x)) in *.
  assert (Mop : mop wM = P) by (unfold mop; rewrite Moff, FW; unfold P; lia).
  unfold FWIN.
  destruct (Z.ltb_spec (x_whave x) P) as [Far|Near].
  - replace (negb (x_sane x =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact Fsa0).
    cbv beta iota delta [andb].
    exact (M_far fl x s f v f5 wM M Win Far).
  - cbv beta iota delta [andb].
    unfold WIN. change (f_op (fset_op f5 P)) with P.
    assert (Lf : 1 <= is_length (w_s wM) <= ir_left (w_r wM)) by (rewrite Mlen, Fl; lia).
    destruct (Z.eqb_spec (x_wnext x) 0) as [W0|Wn0].
    + (* the window from its end *)
      apply (M_one fl x s f v f5 wM (FWin (x_wsize x - P)) P M eq_refl ltac:(lia)).
      rewrite MATCH_wrap; unfold mW in *; rewrite ?Mop, ?Fwn, ?W0, ?Fws, ?Fwh, ?Mlen, ?Moff.
      * rewrite Z.sub_0_r. reflexivity.
      * lia.
      * lia.
      * lia.
      * lia.
      * lia.
      * lia.
      * lia.
    + destruct (Z.ltb_spec (x_wnext x) P) as [Lw|Gw].
      * (* the window wraps *)
        apply (M_wrap fl x s f v f5 wM P M eq_refl ltac:(lia) ltac:(lia)).
        rewrite MATCH_wrap; unfold mW in *; rewrite ?Mop, ?Fwn, ?Fws, ?Fwh, ?Mlen, ?Moff.
        -- reflexivity.
        -- lia.
        -- lia.
        -- lia.
        -- lia.
        -- lia.
        -- lia.
        -- lia.
      * (* the window holds the whole distance *)
        apply (M_one fl x s f v f5 wM (FWin (x_wnext x - P)) P M eq_refl ltac:(lia)).
        rewrite MATCH_cont; unfold mW in *; rewrite ?Mop, ?Fwn, ?Fws, ?Fwh, ?Mlen, ?Moff.
        -- reflexivity.
        -- lia.
        -- lia.
        -- lia.
        -- lia.
        -- lia.
        -- lia.
        -- lia.
Qed.

End RtBudS.
