(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.I3bS1W — the offset a slow trip ends with is the distance its fast iteration used (pc-inflate,
                ;        I3b link 3). NEW.

    R2/S1Main.S1 pairs one fast trip with the slow trips for its symbol, up to the fields one symbol may leave behind
    (the offset among them). Here, under S1's premises: if the slow trip from the fast trip's start runs on to LEN or
    MATCH, it ends with the offset [f_dist] of the fast trip's result ([fres1]): a literal, an end of block or an
    invalid code ends the slow trip at LIT, TYPE or BAD; a length / distance pair reaches S1's MATCH context
    ([R2/UB.R2.S1Mrun.MCtx]: the slow state at MATCH holds the fast distance), MATCH keeps its offset
    ([R2W/UB.R2W.ZWinD.match_trip_offset]), and the fast copy keeps [f_dist] ([fmatch_dist]).
    [LB2W] is R2/UB.R2.S1Dist.LB2 with that conclusion: the proof text is LB2's, with S1_match replaced by [mctx_off] and
    the invalid-distance branch refuted. [S1W] is R2/S1Main.S1's case split. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.S1Fast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.S1Bits.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.S1Copy.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.S1Fwd.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.S1Slow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.S1Arms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.S1Pre.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.S1Len.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.S1Lit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.S1Mat.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.S1Mrun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.S1Ext.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.S1Dist.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.ZDisp.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZWinD.
Local Open Scope Z_scope.

(** The fast state a fast trip ends with. *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.RtBud.
Local Ltac sp_c1 :=
  repeat match goal with
         | H : _ \/ _ |- _ => clear H
         | H : ~ _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         end.
Local Ltac sp_c2 :=
  repeat match goal with
         | H : _ <> _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : _ = _ \/ _ |- _ => clear H
         | H : _ \/ _ = _ |- _ => clear H
         end.
Local Ltac sp_l0 := solve [ sp_c1; Zify.zify; xlia Lia.zchecker ].
Local Ltac sp_d1 :=
  first [ sp_l0
        | match goal with
          | H : _ <= ?B \/ _ <= ?D |- ?G =>
              lazymatch G with context [B] => lazymatch G with context [D] =>
                solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ] end end
          end
        | match goal with
          | H : _ \/ _ \/ _ |- _ => solve [ let K := fresh "spK" in destruct H as [K|[K|K]]; sp_l0 ]
          | H : _ <= ?B \/ _ <= ?D |- ?G =>
              first [ lazymatch G with context [B] => idtac end | lazymatch G with context [D] => idtac end ];
              solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ]
          | H : _ \/ _ |- _ =>
              lazymatch type of H with _ <= _ \/ _ <= _ => fail | _ => idtac end;
              solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ]
          end ].
Local Ltac sp_cj :=
  idtac;
  lazymatch goal with
  | |- True => exact I
  | |- _ /\ _ => split; [ sp_d1 | sp_cj ]
  | |- _ => sp_d1
  end.
Local Ltac sp_orig :=
  Zify.zify; (xlia zchecker).
Local Ltac sp_on := idtac.
Local Ltac Lia.lia ::=
  idtac;
  tryif sp_on then
    lazymatch goal with
    | |- (_ \/ _) /\ _ => solve [ sp_cj ]
    | |- _ <= _ \/ _ <= _ => solve [ sp_cj ]
    | |- _ => first [ solve [ sp_cj ]
                    | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
                    | sp_orig ]
    end
  else sp_orig.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition fres1 (r : fstep) : ffs := match r with FCont f => f | FBreak f _ _ => f end.

(** ** The fast copy keeps the distance *)

Lemma loopZ_pres : forall {A} (P : A -> Prop) n (step : A -> bool * A) a,
  P a -> (forall a, P a -> P (snd (step a))) -> P (loopZ n step a).
Proof.
  intros A P n step a Ha Hs. unfold loopZ. rewrite iterZ_nat. revert a Ha.
  induction (Z.to_nat n) as [|k IH]; intros a Ha; cbn [iterK_nat]; [exact Ha|].
  pose proof (Hs a Ha) as H1. destruct (step a) as [c a'] eqn:E. cbn [snd] in H1.
  destruct c; [apply IH; exact H1 | exact H1].
Qed.

Lemma fdist_cp1 : forall x f, f_dist (cp1 x f) = f_dist f.
Proof. intros x f. reflexivity. Qed.

Lemma fdist_copy_op : forall x f, f_dist (copy_op x f) = f_dist f.
Proof.
  intros x f. unfold copy_op.
  apply (loopZ_pres (fun g => f_dist g = f_dist f)); [reflexivity|]. intros a Ha. cbn [snd]. exact Ha.
Qed.

Lemma fdist_copy_while3 : forall x f, f_dist (copy_while3 x f) = f_dist f.
Proof.
  intros x f. unfold copy_while3.
  apply (loopZ_pres (fun g => f_dist g = f_dist f)); [reflexivity|]. intros a Ha.
  destruct (2 <? f_len a); cbn [snd]; exact Ha.
Qed.

Lemma fdist_copy_do3 : forall x f, f_dist (copy_do3 x f) = f_dist f.
Proof.
  intros x f. unfold copy_do3.
  apply (loopZ_pres (fun g => f_dist g = f_dist f)); [reflexivity|]. intros a Ha. cbn [snd]. exact Ha.
Qed.

Lemma fdist_copy_tail : forall x f, f_dist (copy_tail x f) = f_dist f.
Proof.
  intros x f. unfold copy_tail. destruct (negb (f_len f =? 0)); [| reflexivity].
  destruct (1 <? f_len (cp1 x f)); reflexivity.
Qed.

Lemma fmatch_dist : forall x f, f_dist (fres1 (fmatch x f)) = f_dist f.
Proof.
  intros x f. unfold fmatch. cbv zeta.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; cbn [fres1];
  repeat first [ rewrite fdist_copy_tail | rewrite fdist_copy_while3 | rewrite fdist_copy_do3
               | rewrite fdist_copy_op | progress cbn [f_dist fset_from fset_len fset_op fset_ob fset_out] ];
  reflexivity.
Qed.

(** ** MATCH's context gives the offset *)

Lemma mctx_off : forall fl x s f v f5 wM, MCtx fl x s f v f5 wM ->
  forall u', dispatch ivar_slow fl v = ARun tt u' -> (is_mode (w_s u') = LEN \/ is_mode (w_s u') = MATCH) ->
  is_offset (w_s u') = f_dist (fres1 (fmatch x f5)).
Proof.
  intros fl x s f v f5 wM M u' Eu _.
  rewrite fmatch_dist. rewrite <- (mc_off _ _ _ _ _ _ _ M).
  assert (Ed : dispatch ivar_slow fl wM = ARun tt u').
  { rewrite (UB.R2.ZDisp.dispatch_sel fl wM), (mc_mode _ _ _ _ _ _ _ M).
    change (UB.R2.ZDisp.sel fl MATCH) with (arm_MATCH ivar_slow).
    rewrite <- (mc_disp _ _ _ _ _ _ _ M). exact Eu. }
  exact (proj1 (UB.R2W.ZWinD.match_trip_offset fl wM u' (mc_mode _ _ _ _ _ _ _ M) (or_introl Ed))).
Qed.

(** ** LB2 with the offset conclusion (R2/UB.R2.S1Dist.LB2's proof text) *)

Lemma LB2W : forall fl x s f v g2 wZ, TabOK s (is_distcode s) (is_distbits s) false -> DCtx fl x s f v g2 wZ ->
  forall u', dispatch ivar_slow fl v = ARun tt u' -> (is_mode (w_s u') = LEN \/ is_mode (w_s u') = MATCH) ->
  is_offset (w_s u') =
    f_dist (fres1 (dodist 4 x s (code_at s (is_distcode s) (Z.land (f_hold (fpull2_if x g2)) (x_dmask x)))
                     (fpull2_if x g2))).
Proof.
  intros fl x s f v g2 wZ Td D.
  pose proof D as [Dfr Dx Dout Din Dby Dsane Ddisp Dc Ds Dlen Drs Dav Dbs Db8 DL Dpos D64 Do Dob Dinb].
  pose proof Dfr as [Hm Fr]. pose proof Fr as [Fs Fi Fo Fp Fl Fw Fa Fah Fb Fh Fc F64 Fn0 Finb Fbeg Frm].
  pose proof Dx as (Xws & Xwh & Xwn & Xwi & Xlm & Xdm & Xsa & Xw0 & Xbeg & Xend & Xlast).
  destruct (iclean_fields _ _ Ds) as (Ec & Elc & Elb & Edc & Edb & Ewin & Ews & Ewh & Ewn & Esa).
  pose proof Drs as (Rp & Rl & Ri & Ro & Rr & Rn).
  assert (Fb0 : 0 <= f_bits f) by (rewrite Fb; pose proof (bs_bits_nonneg _ _ _ (BS_of_FRc _ _ _ _ Fr)); lia).
  (* the fast pre-pull *)
  destruct (fpull2_ok x g2 (w_r wZ) Dbs D64 ltac:(intros Hlt i Hi; apply Dby; lia))
    as (Bs3 & L15 & L64 & Cs3 & O3 & Ob3 & Ln3 & D3).
  set (f3 := fpull2_if x g2) in *.
  assert (P3 : 8 * f_in f3 - f_bits f3 = 8 * f_in g2 - f_bits g2 /\ f_in f3 <= f_in g2 + 2)
    by (destruct Cs3 as [(Lt & I & Bt)|(Ge & E)]; [lia | rewrite E; lia]).
  destruct P3 as [P3 I3].
  (* the fast decode *)
  rewrite dodist_dec by (first [exact Td | exact Xdm | exact (proj1 (BS_fhold_range _ _ _ Bs3
                          ltac:(intros i Hi; apply Dby; lia)))]).
  destruct (fdec s (is_distcode s) (is_distbits s) f3) as [ed g3] eqn:Fde. cbn [fst snd].
  (* the slow decode *)
  assert (T0 : TabOK (w_s wZ) (is_distcode (w_s wZ)) (is_distbits (w_s wZ)) false)
    by (rewrite Edc, Edb; apply (TabOK_codes s); [symmetry; exact Ec | exact Td]).
  destruct (SDEC_ok (is_distcode (w_s wZ)) (is_distbits (w_s wZ)) false TD DISTK f3 (x_last x + 5) wZ T0
              (fun i Hi => TD_iff _ _ _ _ T0 Hi) ltac:(rewrite Dc, Fi; exact Bs3) L15 L64 Dav ltac:(lia) ltac:(lia)
              ltac:(rewrite Dc, Fi; intros i Hi; apply Dby; lia))
    as (w4 & E4 & C4 & (b4 & S4) & Bs4 & Rs4 & Av4 & Lf4 & Fb4 & Dis4).
  assert (Fd : fdec (w_s wZ) (is_distcode (w_s wZ)) (is_distbits (w_s wZ)) f3 = fdec s (is_distcode s) (is_distbits s) f3)
    by (rewrite Edc, Edb; apply fdec_codes; exact Ec).
  unfold dec_g, dec_e in *. rewrite Fd, Fde in *. cbn [fst snd] in *.
  assert (B48 : ir_bits (w_r w4) < 8) by (destruct Dis4 as [Lt|[Le Eq]]; [exact Lt|];
                                          pose proof (cons_at_nonneg (w_s wZ) (is_distcode (w_s wZ))
                                                        (is_distbits (w_s wZ)) (ir_hold (w_r wZ))); lia).
  assert (G3 : f_in g3 = f_in f3 /\ f_out g3 = f_out f3 /\ f_ob g3 = f_ob f3 /\ f_len g3 = f_len f3
               /\ f_dist g3 = f_dist f3 /\ f_bits g3 <= f_bits f3 /\ f_bits f3 - f_bits g3 + code_bits ed <= 15
               /\ f_bits (fdrop g3 (code_bits ed)) = f_bits g3 - code_bits ed).
  { unfold fdec in Fde. cbv zeta in Fde. destruct Td as (Hr & _ & Hent).
    assert (Ri' : 0 <= f_hold f3 mod 2 ^ is_distbits s < 2 ^ is_distbits s)
      by (apply Z.mod_pos_bound; apply pow2_pos; lia).
    pose proof (code_bits_range ed) as Cre.
    destruct ((1 <=? code_op (code_at s (is_distcode s) (f_hold f3 mod 2 ^ is_distbits s)))
              && (code_op (code_at s (is_distcode s) (f_hold f3 mod 2 ^ is_distbits s)) <=? 15)) eqn:Lk;
      injection Fde as <- <-.
    - destruct (Hent _ Ri') as [[[Lf0 _] _]|(_ & Cb & Ro' & _ & Sub)].
      + exfalso. apply andb_true_iff in Lk. destruct Lk as [K1 K2]. apply Z.leb_le in K1, K2.
        cbv beta iota in Lf0. destruct Lf0 as [L|[_ L]]; [lia|].
        destruct (link_bits _ (conj K1 K2)) as (_ & B & _). contradiction.
      + assert (Rj : 0 <= (f_hold f3 / 2 ^ code_bits (code_at s (is_distcode s) (f_hold f3 mod 2 ^ is_distbits s)))
                          mod 2 ^ code_op (code_at s (is_distcode s) (f_hold f3 mod 2 ^ is_distbits s))
                     < 2 ^ code_op (code_at s (is_distcode s) (f_hold f3 mod 2 ^ is_distbits s)))
          by (apply Z.mod_pos_bound; apply pow2_pos; pose proof (code_op_range
                (code_at s (is_distcode s) (f_hold f3 mod 2 ^ is_distbits s))); lia).
        destruct (Sub _ Rj) as [_ Cs]. rewrite Cb in *.
        unfold fdrop; cbn [fset_bits fset_hold f_in f_out f_ob f_len f_dist f_bits].
        rewrite ?(wrap32_id (f_bits f3 - is_distbits s)) by lia. rewrite ?wrap32_id by lia.
        repeat split; try reflexivity; lia.
    - destruct (Hent _ Ri') as [[_ Cb]|(Lk2 & _)].
      + unfold fdrop; cbn [fset_bits fset_hold f_bits]. rewrite ?wrap32_id by lia.
        repeat split; try reflexivity; lia.
      + exfalso. unfold is_link in Lk2. apply andb_false_iff in Lk.
        destruct Lk as [K|K]; apply Z.leb_gt in K; lia. }
  destruct G3 as (G3i & G3o & G3ob & G3l & G3d & G3b & G3c & G3g).
  pose proof Lf4 as [Lf4o _].
  pose proof (code_op_range ed) as Ror.
  assert (Fdisp4 : dispatch ivar_slow fl v = DISTK ed w4) by (rewrite Ddisp, arm_DIST_slow; exact E4).
  pose proof Rs4 as (Rp4 & Rl4 & Ri4 & Ro4 & Rr4 & Rn4).
  cbv beta iota in Lf4o. destruct Lf4o as [Lb|[L16 L64']].
  - (* a distance base *)
    rewrite dodist1_base by lia.
    destruct (base_bits (code_op ed) ltac:(lia)) as (B16 & B32 & B64 & B240 & B15 & B0).
    set (E2 := Z.land (code_op ed) 15) in *.
    set (gd := fdrop g3 (code_bits ed)) in *.
    set (gdd := fset_dist gd (code_val ed)).
    pose proof (code_val_range ed) as Cv.
    assert (Bsdd : BS (x_input x) gdd (w_r w4)) by (apply (BS_ext _ gd _ (w_r w4)); [rewrite <- Fi, <- Dc, <- C4 in *; exact Bs4 | reflexivity..]).
    pose proof (code_bits_range ed) as Cre0.
    assert (Bgd : f_bits gdd = f_bits g3 - code_bits ed) by (change (f_bits gdd) with (f_bits gd); exact G3g).
    assert (Ingd : f_in gdd = f_in g3) by reflexivity.
    assert (Pgd : 8 * f_in gdd - f_bits gdd <= 8 * f_in f - f_bits f + 35) by (rewrite Bgd, Ingd; lia).
    assert (Igd : f_in gdd <= x_last x + 5) by (rewrite Ingd; lia).
    destruct (dextra_ok x gdd (w_r w4) E2 (x_last x + 5) Bsdd ltac:(lia) ltac:(rewrite Bgd; lia)
                Igd ltac:(lia) ltac:(intros i Hi; apply Dby; lia))
      as (Bsx & Ex & E64 & Px & Ix & Ox & Obx & Lx & Dx2).
    set (fdd := dextra x E2 gdd) in *.
    assert (Edbase : dbase x ed g3 = fdrop (fset_dist fdd (wrap32 (f_dist fdd + Z.land (wrap32 (f_hold fdd)) (zmask E2)))) E2)
      by reflexivity.
    rewrite Edbase.
    rewrite land_wrap32_zmask by lia.
    pose proof (Z.mod_pos_bound (f_hold fdd) (2 ^ E2) ltac:(apply pow2_pos; lia)) as Mb.
    assert (P2E : 2 ^ E2 <= 2 ^ 13) by (apply Z.pow_le_mono_r; [lia | unfold E2 in *; lia]).
    change (2 ^ 13) with 8192 in P2E.
    assert (Fdx : f_dist fdd = code_val ed) by (rewrite Dx2; reflexivity).
    (* the slow DISTEXT up to MATCH *)
    set (sE := iset_extra (iset_offset (w_s w4) (code_val ed)) E2).
    set (wE := wset_s (wset_s w4 sE) (iset_mode sE DISTEXT)).
    assert (EE : DISTK ed w4 = arm_DISTEXT ivar_slow wE)
      by (unfold DISTK; apply Z.eqb_eq in B64; rewrite B64; reflexivity).
    assert (XE : is_extra (w_s wE) = E2) by reflexivity.
    assert (OE : is_offset (w_s wE) = code_val ed) by reflexivity.
    assert (CE : w_c wE = w_c w4) by reflexivity. assert (RE : w_r wE = w_r w4) by reflexivity.
    assert (SE : iclean (w_s wE) = iclean s)
      by (unfold wE, sE; cbn [w_s wset_s]; rewrite iclean_mode, iclean_extra, iclean_offset, S4, iclean_back; exact Ds).
    assert (LE : is_length (w_s wE) = f_len g2) by (unfold wE, sE; cbn [w_s wset_s is_length iset_mode iset_extra iset_offset];
                                                    rewrite S4; cbn [is_length iset_back]; exact Dlen).
    assert (Hlen5 : f_len (fdrop (fset_dist fdd (wrap32 (f_dist fdd + f_hold fdd mod 2 ^ E2))) E2) = f_len g2)
      by (cbn [f_len fdrop fset_dist fset_bits fset_hold]; rewrite Lx; unfold gdd, gd; cbn [f_len fset_dist fdrop fset_bits
           fset_hold]; rewrite G3l; exact Ln3).
    destruct (Z.eqb_spec E2 0) as [E20|E2n].
    + (* no distance extra bits *)
      set (wM := wset_s wE (iset_mode (w_s wE) MATCH)).
      assert (Bd0 : BS (x_input x) (fdrop (fset_dist fdd (wrap32 (f_dist fdd + f_hold fdd mod 2 ^ E2))) E2) (w_r wM)).
      { apply (BS_ext _ fdd _ (w_r w4)); [exact Bsx | cbn [f_in fdrop fset_dist fset_bits fset_hold]; reflexivity
        | cbn [f_bits fdrop fset_dist fset_bits fset_hold]; rewrite E20; rewrite ?wrap32_id by lia; lia
        | cbn [f_hold fdrop fset_dist fset_bits fset_hold]; rewrite E20; apply Z.shiftr_0_r | reflexivity..]. }
      apply (mctx_off fl x s f v _ wM).
      constructor; try exact Dfr; try exact Dx; try exact Dout; try exact Dsane.
      * rewrite Fdisp4, EE, arm_DISTEXT_slow, XE, E20. reflexivity.
      * reflexivity.
      * unfold wM; cbn [w_c wset_s]. rewrite CE, C4. exact Dc.
      * unfold wM; cbn [w_s wset_s]. rewrite iclean_mode. exact SE.
      * unfold wM; cbn [w_r wset_s]. rewrite RE. exact (RegsSame_trans _ _ _ Drs Rs4).
      * unfold wM; cbn [w_r wset_s]. rewrite RE. exact Av4.
      * exact Bd0.
      * unfold wM; cbn [w_r wset_s]. rewrite RE. exact B48.
      * unfold wM; cbn [w_s wset_s is_offset iset_mode]. rewrite OE.
        cbn [f_dist fdrop fset_dist fset_bits fset_hold]. rewrite Fdx, E20. change (2 ^ 0) with 1.
        rewrite Z.mod_1_r, Z.add_0_r, ?wrap32_id by lia. reflexivity.
      * unfold wM; cbn [w_s wset_s is_length iset_mode]. rewrite LE, Hlen5. reflexivity.
      * rewrite Hlen5. exact DL.
      * cbn [f_dist fdrop fset_dist fset_bits fset_hold]. rewrite Fdx. rewrite ?wrap32_id by lia. lia.
      * cbn [f_out fdrop fset_dist fset_bits fset_hold]. rewrite Ox. unfold gdd, gd; cbn [f_out fset_dist fdrop fset_bits
          fset_hold]. rewrite G3o, O3. exact Do.
      * cbn [f_ob fdrop fset_dist fset_bits fset_hold]. rewrite Obx. unfold gdd, gd; cbn [f_ob fset_dist fdrop fset_bits
          fset_hold]. rewrite G3ob, Ob3. exact Dob.
      * cbn [f_bits fdrop fset_dist fset_bits fset_hold]. rewrite ?wrap32_id by lia. lia.
      * cbn [f_in fdrop fset_dist fset_bits fset_hold]. exact Ix.
    + (* E2 distance extra bits *)
      Local Ltac sp_on ::= fail. assert (HE2 : 1 <= E2 <= 13) by (unfold E2 in *; lia). Local Ltac sp_on ::= idtac.
      destruct (XB_ok (fun s v => iset_offset s (wrap32 (is_offset s + v))) E2 fdd (x_last x + 5) wE
                  ltac:(rewrite CE, C4, Dc, Fi, RE; exact Bsx) ltac:(lia) ltac:(lia) E64
                  ltac:(rewrite RE; exact Av4) Ix ltac:(lia)
                  ltac:(rewrite CE, C4, Dc, Fi, RE; intros i Hi; apply Dby; pose proof Rs4 as (_ & _ & _ & _ & _ & R4n); lia)
                  ltac:(rewrite RE; exact B48))
        as (wN & EX & SN & CN & BN & NbN & RsN & AvN & BtN).
      rewrite CE, C4, Dc, Fi in BN. rewrite RE in RsN.
      pose proof (bs_bits _ _ _ BN) as BbN. pose proof (bs_ahead _ _ _ BN) as BaN.
      destruct (drop_regs_same E2 (w_r wN) ltac:(lia) ltac:(lia)) as (Rd & Bd & Nd & Hd).
      set (wX := back_drop E2 (wset_s wN (iset_offset (w_s wN) (wrap32 (is_offset (w_s wN) + f_hold fdd mod 2 ^ E2))))).
      set (wM := wset_s wX (iset_mode (w_s wX) MATCH)).
      apply (mctx_off fl x s f v _ wM).
      constructor; try exact Dfr; try exact Dx; try exact Dout; try exact Dsane.
      * rewrite Fdisp4, EE, arm_DISTEXT_slow, XE.
        replace (negb (E2 =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact E2n).
        rewrite (abind_ARun _ _ _ _ _ EX). reflexivity.
      * reflexivity.
      * unfold wM, wX; cbn [w_c wset_s wset_r back_drop]. rewrite CN, CE, C4. exact Dc.
      * unfold wM, wX; cbn [w_s wset_s wset_r back_drop]. rewrite iclean_mode, iclean_back, iclean_offset, SN. exact SE.
      * unfold wM, wX; cbn [w_r wset_s wset_r back_drop].
        exact (RegsSame_trans _ _ _ Drs (RegsSame_trans _ _ _ Rs4 (RegsSame_trans _ _ _ RsN Rd))).
      * unfold wM, wX; cbn [w_r wset_s wset_r back_drop]. exact (Avail_drop _ _ _ AvN).
      * unfold wM, wX; cbn [w_r wset_s wset_r back_drop].
        apply BS_drop; [apply (BS_ext _ fdd _ (w_r wN)); [exact BN | reflexivity..] | lia | cbn [f_bits fset_dist]; lia].
      * unfold wM, wX; cbn [w_r wset_s wset_r back_drop]. lia.
      * unfold wM, wX; cbn [w_s wset_s wset_r back_drop is_offset iset_mode iset_back iset_offset].
        rewrite SN, OE. cbn [f_dist fdrop fset_dist fset_bits fset_hold]. rewrite Fdx. reflexivity.
      * unfold wM, wX; cbn [w_s wset_s wset_r back_drop is_length iset_mode iset_back iset_offset].
        rewrite SN, LE, Hlen5. reflexivity.
      * rewrite Hlen5. exact DL.
      * cbn [f_dist fdrop fset_dist fset_bits fset_hold]. rewrite Fdx. rewrite ?wrap32_id by lia. lia.
      * cbn [f_out fdrop fset_dist fset_bits fset_hold]. rewrite Ox. unfold gdd, gd; cbn [f_out fset_dist fdrop fset_bits
          fset_hold]. rewrite G3o, O3. exact Do.
      * cbn [f_ob fdrop fset_dist fset_bits fset_hold]. rewrite Obx. unfold gdd, gd; cbn [f_ob fset_dist fdrop fset_bits
          fset_hold]. rewrite G3ob, Ob3. exact Dob.
      * cbn [f_bits fdrop fset_dist fset_bits fset_hold]. rewrite ?wrap32_id by lia. lia.
      * cbn [f_in fdrop fset_dist fset_bits fset_hold]. exact Ix.
  - (* an invalid distance code: the slow trip ends at BAD *)
    intros u' Eu Hm'. exfalso.
    assert (E5 : DISTK ed w4 = ARun tt (wset_s (wset_c w4 (icset_msg (w_c w4) MSG_invalid_distance_code))
                                         (iset_mode (w_s w4) BAD)))
      by (unfold DISTK; apply Z.eqb_neq in L64'; rewrite L64'; reflexivity).
    rewrite Fdisp4, E5 in Eu. injection Eu as <-. cbn [w_s wset_s wset_c is_mode iset_mode] in Hm'.
    destruct Hm' as [X|X]; discriminate X.
Qed.

(** ** S1's case split, with the offset conclusion *)

Lemma lenk_lit : forall e w u, code_op e = 0 -> LENK e w = ARun tt u -> is_mode (w_s u) = LIT.
Proof.
  intros e w u E0 H. unfold LENK in H. rewrite E0 in H. cbn [Z.eqb] in H.
  unfold abind, us, set_mode in H. cbv beta iota in H. injection H as <-. reflexivity.
Qed.

Lemma lenk_64 : forall e w u, code_op e <> 0 -> Z.land (code_op e) 64 <> 0 -> LENK e w = ARun tt u ->
  is_mode (w_s u) = TYPE \/ is_mode (w_s u) = BAD.
Proof.
  intros e w u N0 N64 H. unfold LENK in H.
  replace (code_op e =? 0) with false in H by (symmetry; apply Z.eqb_neq; exact N0).
  replace (negb (Z.land (code_op e) 64 =? 0)) with true in H
    by (symmetry; apply negb_true_iff, Z.eqb_neq; exact N64).
  destruct (negb (Z.land (code_op e) 32 =? 0)).
  - left. unfold abind, us, set_mode, set_back, aux in H. change (iv_aux ivar_slow) with true in H.
    cbv beta iota in H. injection H as <-. reflexivity.
  - right. unfold abind, us, set_mode, go_bad, set_msg, uc in H. cbv beta iota in H. injection H as <-. reflexivity.
Qed.

Theorem S1W : forall fl x s f v,
  TabOK s (is_lencode s) (is_lenbits s) true -> TabOK s (is_distcode s) (is_distbits s) false ->
  XOK x s -> is_sane s <> 0 -> FR x s f v ->
  f_in f < x_last x -> f_out f < x_end x ->
  (forall i, ir_next (w_r v) <= i < x_last x + 5 -> 0 <= arr_get (x_input x) i < 256) ->
  (ir_bits (w_r v) < 8 \/ ir_bits (w_r v) < s1_lcons (w_s v) (ir_hold (w_r v))) ->
  forall u', dispatch ivar_slow fl v = ARun tt u' -> (is_mode (w_s u') = LEN \/ is_mode (w_s u') = MATCH) ->
  is_offset (w_s u') = f_dist (fres1 (fast_trip x s f)).
Proof.
  intros fl x s f v Tl Td Hx Hsane Hfr Hin Hout Hby Hpb.
  destruct (PLD' fl x s f v Tl Hx Hfr Hin Hby Hpb) as (f1 & e & g0 & w1 & Ft & P).
  pose proof (pl_disp _ _ _ _ _ _ _ _ _ P) as Pd.
  rewrite Ft, dolen_S_eq.
  pose proof P as [_ _ _ _ _ _ _ [Lf _] _ _ _ _ _ _ _ _ _ _ _ _].
  pose proof (code_op_range e) as Ro.
  cbv beta iota in Lf. destruct Lf as [[L0|Lb]|[L16 L64]].
  - (* a literal: the slow trip ends at LIT *)
    intros u' Eu Hm. exfalso. rewrite Pd in Eu. pose proof (lenk_lit e w1 u' L0 Eu) as M.
    rewrite M in Hm. destruct Hm as [X|X]; discriminate X.
  - (* a length base *)
    destruct (base_bits (code_op e) ltac:(lia)) as (B16 & B32 & B64 & B240 & B15 & B0).
    replace (code_op e =? 0) with false by (symmetry; apply Z.eqb_neq; exact B0).
    rewrite B16. cbv beta iota delta [negb Z.eqb].
    destruct (LB1 fl x s f v f1 e g0 w1 Hx Hfr Hin Hout Hby Hsane P Lb) as (wZ & D).
    exact (LB2W fl x s f v _ wZ Td D).
  - (* the bit-64 class: the slow trip ends at TYPE or BAD *)
    destruct (inv_bits (code_op e) Ro L16 L64) as [N0 _].
    intros u' Eu Hm. exfalso. rewrite Pd in Eu. destruct (lenk_64 e w1 u' N0 L64 Eu) as [M|M];
      rewrite M in Hm; destruct Hm as [X|X]; discriminate X.
Qed.

End RtBudS.
