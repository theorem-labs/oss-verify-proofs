(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.I3bS1P — R2's S1 with the slow path exposed (pc-inflate,           ;        I3b link 3). NEW, GENERATED
      by               from R2/S1Lit, S1Mrun, S1Dist, S1Main and S1Fast (            's S1).

    S1 pairs one fast trip with the slow trips for its symbol and says only that the slow end state is reached
    ([Steps]). Here it says [SP fl v v']: the slow path has n >= 1 trips, and every state strictly inside it is at
    LIT or MATCH. The proofs are S1's, each chain of St_step's replaced by [sp1] / [sp2] / [sp3] with the inner
    states' modes, which S1's proofs already have (a literal's LIT state; MATCH's further pieces, Md2 / Md3). *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Ext.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Dist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTrack.
Local Open Scope Z_scope.

(** ** Exposed slow paths *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition InterLM (fl : Z) (n : nat) (v : iw) : Prop :=
  forall j u, (0 < j < n)%nat -> StepsN ivar_slow fl j v u -> is_mode (w_s u) = LIT \/ is_mode (w_s u) = MATCH.

Definition SP (fl : Z) (v v' : iw) : Prop :=
  exists n, (0 < n)%nat /\ StepsN ivar_slow fl n v v' /\ InterLM fl n v.

Lemma SP_Steps : forall fl v v', SP fl v v' -> Steps ivar_slow fl v v'.
Proof. intros fl v v' (n & _ & S & _). exact (StepsN_Steps _ _ _ _ _ S). Qed.

Lemma StepsN_S_inv : forall fl j v a u, dispatch ivar_slow fl v = ARun tt a -> StepsN ivar_slow fl (S j) v u ->
  StepsN ivar_slow fl j a u.
Proof.
  intros fl j v a u E H. inversion H as [| j' w u1 v1 Ed S1 H1 H2 H3]; subst.
  rewrite E in Ed. injection Ed as <-. exact S1.
Qed.

Lemma StepsN_0_inv : forall fl v u, StepsN ivar_slow fl 0 v u -> u = v.
Proof. intros fl v u H. inversion H; reflexivity. Qed.

Lemma ilm_1 : forall fl v, InterLM fl 1 v.
Proof. intros fl v j u Hj _. lia. Qed.

Lemma ilm_cons : forall fl n v a, dispatch ivar_slow fl v = ARun tt a ->
  (is_mode (w_s a) = LIT \/ is_mode (w_s a) = MATCH) -> InterLM fl n a -> InterLM fl (S n) v.
Proof.
  intros fl n v a E Ha Hn j u Hj Sj. destruct j as [|j]; [lia|].
  pose proof (StepsN_S_inv fl j v a u E Sj) as S'. destruct j as [|j].
  - rewrite (StepsN_0_inv _ _ _ S'). exact Ha.
  - exact (Hn (S j) u ltac:(lia) S').
Qed.

Lemma sp1 : forall fl v v', dispatch ivar_slow fl v = ARun tt v' -> SP fl v v'.
Proof.
  intros fl v v' E. exists 1%nat. split; [lia|]. split; [exact (SNS _ _ _ _ _ _ E (SN0 _ _ _)) | apply ilm_1].
Qed.

Lemma sp2 : forall fl v a v', dispatch ivar_slow fl v = ARun tt a ->
  (is_mode (w_s a) = LIT \/ is_mode (w_s a) = MATCH) -> dispatch ivar_slow fl a = ARun tt v' -> SP fl v v'.
Proof.
  intros fl v a v' E1 Ha E2. exists 2%nat. split; [lia|].
  split; [exact (SNS _ _ _ _ _ _ E1 (SNS _ _ _ _ _ _ E2 (SN0 _ _ _))) | exact (ilm_cons fl 1 v a E1 Ha (ilm_1 fl a))].
Qed.

Lemma sp3 : forall fl v a b v', dispatch ivar_slow fl v = ARun tt a ->
  (is_mode (w_s a) = LIT \/ is_mode (w_s a) = MATCH) -> dispatch ivar_slow fl a = ARun tt b ->
  (is_mode (w_s b) = LIT \/ is_mode (w_s b) = MATCH) -> dispatch ivar_slow fl b = ARun tt v' -> SP fl v v'.
Proof.
  intros fl v a b v' E1 Ha E2 Hb E3. exists 3%nat. split; [lia|].
  split; [exact (SNS _ _ _ _ _ _ E1 (SNS _ _ _ _ _ _ E2 (SNS _ _ _ _ _ _ E3 (SN0 _ _ _)))) |].
  exact (ilm_cons fl 2 v a E1 Ha (ilm_cons fl 1 a b E2 Hb (ilm_1 fl b))).
Qed.

(** ** R2/S1Lit's literal, end of block and invalid length code *)

Lemma S1_litP : forall fl x s f v f1 e g0 w1,
  XOK x s -> FR x s f v -> f_in f < x_last x -> f_out f < x_end x -> PostLen fl x s f v f1 e g0 w1 -> code_op e = 0 ->
  exists v', SP fl v v'
    /\ FR x s (fset_out (fset_ob (fdrop g0 (code_bits e))
                 (arr_set (f_ob (fdrop g0 (code_bits e))) (f_out (fdrop g0 (code_bits e))) (wrap8 (code_val e))))
                 (f_out (fdrop g0 (code_bits e)) + 1)) v'
    /\ SAME v v' /\ ir_bits (w_r v') < 8.
Proof.
  intros fl x s f v f1 e g0 w1 Hx Hfr Hin Hout P E0.
  pose proof Hfr as [Hm Fr]. pose proof Fr as [Fs Fi Fo Fp Fl Fw Fa Fah Fb Fh Fc F64 Fn0 Finb Fbeg Frm].
  pose proof Hx as (Xws & Xwh & Xwn & Xwi & Xlm & Xdm & Xsa & Xw0 & Xbeg & Xend & Xlast).
  destruct P as [Pf1 Pd Pc [b Sb] Pbs Prs Pav Plf Pb8 P15 P64 Pin Pin2 Ppos Pout Pob Pcb Pgb Ple Pc15].
  pose proof Prs as (Rp & Rl & Ri & Ro & Rr & Rn).
  set (w2 := wset_s (wset_s w1 (iset_length (w_s w1) (code_val e)))
                    (iset_mode (iset_length (w_s w1) (code_val e)) LIT)).
  assert (E2 : LENK e w1 = ARun tt w2) by (unfold LENK; rewrite E0; reflexivity).
  set (w3 := wset_s (wset_r (wset_c w2 (icset_outbuf (w_c w2)
                 (arr_set (ic_outbuf (w_c w2)) (ir_put (w_r w2)) (wrap8 (is_length (w_s w2))))))
                 (irset_left (irset_put (w_r w2) (ir_put (w_r w2) + 1)) ((ir_left (w_r w2) - 1))))
               (iset_mode (w_s w2) LEN)).
  assert (L0 : (ir_left (w_r w2) =? 0) = false) by (apply Z.eqb_neq; unfold w2; wsimp; lia).
  assert (E3 : arm_LIT w2 = ARun tt w3) by (unfold arm_LIT; cbv [abind gr]; rewrite L0; reflexivity).
  exists w3. split.
  { apply (sp2 fl v w2 w3 ltac:(rewrite Pd; exact E2) (or_introl eq_refl)
             ltac:(rewrite dispatch_LIT by reflexivity; exact E3)). }
  split.
  { split; [reflexivity|].
    unfold w3. apply (FRc_after x s f _ v w1); try assumption.
    - apply (BS_ext _ (fdrop g0 (code_bits e)) _ (w_r w1)); [exact Pbs | reflexivity..].
    - wsimp. lia.
    - wsimp. lia.
    - wsimp. lia.
    - unfold w2; wsimp. reflexivity.
    - unfold w2; wsimp. reflexivity.
    - unfold w2; wsimp. reflexivity.
    - unfold w2; wsimp. reflexivity.
    - unfold w2; wsimp. reflexivity.
    - unfold w2; wsimp. lia.
    - unfold w2; wsimp. rewrite ?wrap32_id by lia. lia.
    - unfold w2; cbn [w_s wset_s]. rewrite Sb, !iclean_mode, iclean_length, !iclean_back. exact Fs.
    - unfold w2; wsimp. rewrite Pc. exact Fi.
    - unfold w2; wsimp. rewrite Pc, Fo, Rp, Fp, <- Pout, <- Pob. reflexivity. }
  split.
  { unfold SAME, w3, w2. wsimp. rewrite crest_outbuf, Pc. split; [reflexivity|]. lia. }
  unfold w3, w2. wsimp. exact Pb8.
Qed.

Lemma S1_eobP : forall fl x s f v f1 e g0 w1,
  XOK x s -> FR x s f v -> f_in f < x_last x -> f_out f < x_end x -> PostLen fl x s f v f1 e g0 w1 ->
  code_op e <> 0 -> Z.land (code_op e) 32 <> 0 ->
  exists v', SP fl v v' /\ is_mode (w_s v') = TYPE /\ FRc x s (fdrop g0 (code_bits e)) v'
    /\ SAME v v' /\ ic_msg (w_c v') = ic_msg (w_c v) /\ ir_bits (w_r v') < 8.
Proof.
  intros fl x s f v f1 e g0 w1 Hx Hfr Hin Hout P E0 E32.
  pose proof Hfr as [Hm Fr]. pose proof Fr as [Fs Fi Fo Fp Fl Fw Fa Fah Fb Fh Fc F64 Fn0 Finb Fbeg Frm].
  pose proof Hx as (Xws & Xwh & Xwn & Xwi & Xlm & Xdm & Xsa & Xw0 & Xbeg & Xend & Xlast).
  destruct P as [Pf1 Pd Pc [b Sb] Pbs Prs Pav Plf Pb8 P15 P64 Pin Pin2 Ppos Pout Pob Pcb Pgb Ple Pc15].
  pose proof Prs as (Rp & Rl & Ri & Ro & Rr & Rn).
  set (sa := iset_back (iset_length (w_s w1) (code_val e)) (-1)).
  set (w2 := wset_s (wset_s (wset_s w1 (iset_length (w_s w1) (code_val e))) sa) (iset_mode sa TYPE)).
  assert (E2 : LENK e w1 = ARun tt w2).
  { unfold LENK. apply Z.eqb_neq in E0. apply Z.eqb_neq in E32. rewrite E0, E32. reflexivity. }
  exists w2. split; [apply (sp1 fl v w2); rewrite Pd; exact E2|].
  split; [reflexivity|].
  split.
  { unfold w2. apply (FRc_after x s f _ v w1); try assumption.
    - lia.
    - wsimp. lia.
    - wsimp. lia.
    - wsimp. reflexivity.
    - wsimp. reflexivity.
    - wsimp. reflexivity.
    - wsimp. reflexivity.
    - wsimp. reflexivity.
    - wsimp. rewrite Rp, Fp, Pout. reflexivity.
    - wsimp. rewrite Rl, Fl, Pout. reflexivity.
    - unfold sa; cbn [w_s wset_s]. rewrite Sb, iclean_mode, !iclean_back, iclean_length, !iclean_back. exact Fs.
    - wsimp. rewrite Pc. exact Fi.
    - wsimp. rewrite Pc, Fo, Pob. reflexivity. }
  split; [unfold SAME, w2; wsimp; rewrite Pc; split; [reflexivity | lia]|].
  split; [unfold w2; wsimp; rewrite Pc; reflexivity|].
  unfold w2. wsimp. exact Pb8.
Qed.

Lemma S1_badlenP : forall fl x s f v f1 e g0 w1,
  XOK x s -> FR x s f v -> f_in f < x_last x -> f_out f < x_end x -> PostLen fl x s f v f1 e g0 w1 ->
  code_op e <> 0 -> Z.land (code_op e) 32 = 0 -> Z.land (code_op e) 64 <> 0 ->
  exists v', SP fl v v' /\ is_mode (w_s v') = BAD /\ FRc x s (fdrop g0 (code_bits e)) v'
    /\ SAME v v' /\ ic_msg (w_c v') = MSG_invalid_literal_length_code /\ ir_bits (w_r v') < 8.
Proof.
  intros fl x s f v f1 e g0 w1 Hx Hfr Hin Hout P E0 E32 E64.
  pose proof Hfr as [Hm Fr]. pose proof Fr as [Fs Fi Fo Fp Fl Fw Fa Fah Fb Fh Fc F64 Fn0 Finb Fbeg Frm].
  pose proof Hx as (Xws & Xwh & Xwn & Xwi & Xlm & Xdm & Xsa & Xw0 & Xbeg & Xend & Xlast).
  destruct P as [Pf1 Pd Pc [b Sb] Pbs Prs Pav Plf Pb8 P15 P64 Pin Pin2 Ppos Pout Pob Pcb Pgb Ple Pc15].
  pose proof Prs as (Rp & Rl & Ri & Ro & Rr & Rn).
  set (wa := wset_s w1 (iset_length (w_s w1) (code_val e))).
  set (wb := wset_c wa (icset_msg (w_c wa) MSG_invalid_literal_length_code)).
  set (w2 := wset_s wb (iset_mode (w_s wb) BAD)).
  assert (E2 : LENK e w1 = ARun tt w2).
  { unfold LENK. apply Z.eqb_neq in E0. apply Z.eqb_neq in E64. rewrite E0, E32, E64. reflexivity. }
  exists w2. split; [apply (sp1 fl v w2); rewrite Pd; exact E2|].
  split; [reflexivity|].
  split.
  { unfold w2, wb, wa. apply (FRc_after x s f _ v w1); try assumption.
    - lia.
    - wsimp. lia.
    - wsimp. lia.
    - wsimp. reflexivity.
    - wsimp. reflexivity.
    - wsimp. reflexivity.
    - wsimp. reflexivity.
    - wsimp. reflexivity.
    - wsimp. rewrite Rp, Fp, Pout. reflexivity.
    - wsimp. rewrite Rl, Fl, Pout. reflexivity.
    - cbn [w_s wset_s wset_c]. rewrite Sb, iclean_mode, iclean_length, !iclean_back. exact Fs.
    - wsimp. rewrite Pc. exact Fi.
    - wsimp. rewrite Pc, Fo, Pob. reflexivity. }
  split; [unfold SAME, w2, wb, wa; wsimp; rewrite crest_msg, Pc; split; [reflexivity | lia]|].
  split; [unfold w2, wb, wa; wsimp; reflexivity|].
  unfold w2, wb, wa. wsimp. exact Pb8.
Qed.

(** ** R2/S1Mrun's match tail *)

Lemma match_finP : forall fl x s f v f5 wM v' f', MCtx fl x s f v f5 wM ->
  SP fl v v' -> is_mode (w_s v') = LEN -> iclean (w_s v') = iclean (w_s wM) ->
  crest (w_c v') = crest (w_c wM) -> ic_input (w_c v') = ic_input (w_c wM) -> ic_outbuf (w_c v') = f_ob f' ->
  ir_next (w_r v') = ir_next (w_r wM) -> ir_have (w_r v') = ir_have (w_r wM) -> ir_bits (w_r v') = ir_bits (w_r wM) ->
  ir_hold (w_r v') = ir_hold (w_r wM) -> ir_in (w_r v') = ir_in (w_r wM) -> ir_out (w_r v') = ir_out (w_r wM) ->
  ir_ret (w_r v') = ir_ret (w_r wM) -> ir_put (w_r v') = f_out f' ->
  ir_left (w_r v') = ir_left (w_r wM) - (f_out f' - f_out f5) ->
  f_in f' = f_in f5 -> f_bits f' = f_bits f5 -> f_hold f' = f_hold f5 -> f_out f5 <= f_out f' <= f_out f5 + 258 ->
  exists v'', SP fl v v'' /\ FR x s f' v'' /\ SAME v v'' /\ ir_bits (w_r v'') < 8.
Proof.
  intros fl x s f v f5 wM v' f' M St Md Sc Cr Ci Co En Eh Eb Eho Ei Eo Er Ep El Fi Fb Fh Fo.
  pose proof M as [mc_fr0 mc_x0 mc_out0 mc_disp0 mc_mode0 mc_c0 mc_s0 mc_rs0 mc_av0 mc_bs0 mc_b80 mc_off0 mc_len0
                   mc_L0 mc_D0 mc_o50 mc_ob50 mc_640 mc_in0 mc_sane0].
  pose proof mc_fr0 as [Hm Fr]. pose proof Fr as [Fs Fi0 Fo0 Fp Fl Fw Fa Fah Fb0 Fh0 Fc F64 Fn0 Finb Fbeg Frm].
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

Lemma M_outP : forall fl x s f v f5 wM, MCtx fl x s f v f5 wM -> f_dist f5 <= f_out f5 - x_beg x ->
  exists v', SP fl v v' /\ FR x s (copy_tail x (copy_do3 x (toOut f5))) v' /\ SAME v v'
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
  apply (match_finP fl x s f v f5 wM (mpiece wM (FOut (ir_put (w_r wM) - is_offset (w_s wM))) (is_length (w_s wM))) _ M).
  - apply sp1; rewrite Md; exact E1.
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

Lemma M_farP : forall fl x s f v f5 wM, MCtx fl x s f v f5 wM ->
  f_out f5 - x_beg x < f_dist f5 -> x_whave x < f_dist f5 - (f_out f5 - x_beg x) ->
  exists v', SP fl v v' /\ is_mode (w_s v') = BAD
    /\ FRc x s (fset_op f5 (f_dist f5 - (f_out f5 - x_beg x))) v' /\ SAME v v'
    /\ ic_msg (w_c v') = MSG_invalid_distance_too_far_back /\ ir_bits (w_r v') < 8.
Proof.
  intros fl x s f v f5 wM M HW Hfar.
  destruct (mctx_facts _ _ _ _ _ _ _ M) as (Fp & Fl & FW & Fwin & Fws & Fwh & Fwn & Fsa & Fob & Fbeg & Fend & Fwn0 & Fsa0).
  pose proof M as [Mfr Mx Mout Md Mm Mc Ms Mrs Mav Mbs Mb8 Moff Mlen ML MD Mo5 Mob5 M64 Min Msane].
  pose proof Mfr as [Hm Fr]. pose proof Fr as [Fs Fi0 Fo0 Fp0 Fl0 Fw Fa Fah Fb0 Fh0 Fc F64 Fn0 Finb Fbeg0 Frm].
  pose proof Mrs as (Rp & Rl & Ri & Ro & Rr & Rn).
  assert (E1 : arm_MATCH ivar_slow wM = ARun tt (mbad wM)) by (apply MATCH_far; unfold mop, mW in *; lia).
  exists (mbad wM). split; [apply sp1; rewrite Md; exact E1|].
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

Lemma M_oneP : forall fl x s f v f5 wM fr0 P, MCtx fl x s f v f5 wM ->
  P = f_dist f5 - (f_out f5 - x_beg x) -> 1 <= P <= x_whave x ->
  arm_MATCH ivar_slow wM = ARun tt (mpiece wM fr0 (if f_len f5 <? P then f_len f5 else P)) ->
  exists v', SP fl v v' /\ FR x s (copy_tail x (copy_while3 x (W0 x (fset_from (fset_op f5 P) fr0)))) v'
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
    apply (match_finP fl x s f v f5 wM v' f' M).
    + apply (sp2 fl v w2 v' ltac:(rewrite Md; exact E1) (or_intror Md2)
             ltac:(rewrite dispatch_MATCH by exact Md2; exact E2)).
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
    apply (match_finP fl x s f v f5 wM (mpiece wM fr0 (f_len f5)) f' M).
    + apply sp1; rewrite Md; exact E1.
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

Lemma M_wrapP : forall fl x s f v f5 wM P, MCtx fl x s f v f5 wM ->
  P = f_dist f5 - (f_out f5 - x_beg x) -> P <= x_whave x -> 0 < x_wnext x < P ->
  arm_MATCH ivar_slow wM = ARun tt (mpiece wM (FWin (x_wsize x - (P - x_wnext x)))
                                    (if f_len f5 <? P - x_wnext x then f_len f5 else P - x_wnext x)) ->
  exists v', SP fl v v'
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
    apply (match_finP fl x s f v f5 wM (mpiece wM fr0 (f_len f5)) f' M).
    + apply sp1; rewrite Md; exact E1.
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
    apply (match_finP fl x s f v f5 wM v' f' M).
    + apply (sp2 fl v w2 v' ltac:(rewrite Md; exact E1) (or_intror Md2)
             ltac:(rewrite dispatch_MATCH by exact Md2; exact E2)).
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
  apply (match_finP fl x s f v f5 wM v' f' M).
  - apply (sp3 fl v w2 w3 v' ltac:(rewrite Md; exact E1) (or_intror Md2)
             ltac:(rewrite dispatch_MATCH by exact Md2; exact E2) (or_intror Md3)
             ltac:(rewrite dispatch_MATCH by exact Md3; exact E3)).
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

Lemma S1_matchP : forall fl x s f v f5 wM, MCtx fl x s f v f5 wM ->
  match fmatch x f5 with
  | FCont f' => exists v', SP fl v v' /\ FR x s f' v' /\ SAME v v' /\ ir_bits (w_r v') < 8
  | FBreak f' mode msg =>
      exists v', SP fl v v' /\ is_mode (w_s v') = mode /\ FRc x s f' v' /\ SAME v v'
                 /\ ic_msg (w_c v') = match msg with Some m => m | None => ic_msg (w_c v) end
                 /\ ir_bits (w_r v') < 8
  end.
Proof.
  intros fl x s f v f5 wM M.
  destruct (mctx_facts _ _ _ _ _ _ _ M) as (Fp & Fl & FW & Fwin & Fws & Fwh & Fwn & Fsa & Fob & Fbeg & Fend & Fwn0 & Fsa0).
  pose proof M as [Mfr Mx Mout Md Mm Mc Ms Mrs Mav Mbs Mb8 Moff Mlen ML MD Mo5 Mob5 M64 Min Msane].
  rewrite fmatch_eq. rewrite ?(wrap32_id (f_out f5 - x_beg x)) by lia.
  destruct (Z.ltb_spec (f_out f5 - x_beg x) (f_dist f5)) as [Win|Out].
  2:{ unfold FOUT. apply (M_outP fl x s f v f5 wM M). lia. }
  rewrite ?(wrap32_id (f_dist f5 - (f_out f5 - x_beg x))) by lia.
  set (P := f_dist f5 - (f_out f5 - x_beg x)) in *.
  assert (Mop : mop wM = P) by (unfold mop; rewrite Moff, FW; unfold P; lia).
  unfold FWIN.
  destruct (Z.ltb_spec (x_whave x) P) as [Far|Near].
  - replace (negb (x_sane x =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact Fsa0).
    cbv beta iota delta [andb].
    exact (M_farP fl x s f v f5 wM M Win Far).
  - cbv beta iota delta [andb].
    unfold WIN. change (f_op (fset_op f5 P)) with P.
    assert (Lf : 1 <= is_length (w_s wM) <= ir_left (w_r wM)) by (rewrite Mlen, Fl; lia).
    destruct (Z.eqb_spec (x_wnext x) 0) as [W0|Wn0].
    + (* the window from its end *)
      apply (M_oneP fl x s f v f5 wM (FWin (x_wsize x - P)) P M eq_refl ltac:(lia)).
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
        apply (M_wrapP fl x s f v f5 wM P M eq_refl ltac:(lia) ltac:(lia)).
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
        apply (M_oneP fl x s f v f5 wM (FWin (x_wnext x - P)) P M eq_refl ltac:(lia)).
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

(** ** R2/S1Dist's distance decode *)

Lemma LB2P : forall fl x s f v g2 wZ, TabOK s (is_distcode s) (is_distbits s) false -> DCtx fl x s f v g2 wZ ->
  match dodist 4 x s (code_at s (is_distcode s) (Z.land (f_hold (fpull2_if x g2)) (x_dmask x))) (fpull2_if x g2) with
  | FCont f' => exists v', SP fl v v' /\ FR x s f' v' /\ SAME v v' /\ ir_bits (w_r v') < 8
  | FBreak f' mode msg =>
      exists v', SP fl v v' /\ is_mode (w_s v') = mode /\ FRc x s f' v' /\ SAME v v'
                 /\ ic_msg (w_c v') = match msg with Some m => m | None => ic_msg (w_c v) end
                 /\ ir_bits (w_r v') < 8
  end.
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
      apply (S1_matchP fl x s f v _ wM).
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
      assert (HE2 : 1 <= E2 <= 13) by (unfold E2 in *; lia).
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
      apply (S1_matchP fl x s f v _ wM).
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
  - (* an invalid distance code *)
    rewrite dodist1_bad by assumption. pose proof (code_bits_range ed) as Cre1.
    set (w5 := wset_s (wset_c w4 (icset_msg (w_c w4) MSG_invalid_distance_code)) (iset_mode (w_s w4) BAD)).
    assert (E5 : DISTK ed w4 = ARun tt w5)
      by (unfold DISTK; apply Z.eqb_neq in L64'; rewrite L64'; reflexivity).
    exists w5. split; [apply (sp1 fl v w5); rewrite Fdisp4; exact E5|].
    split; [reflexivity|].
    split.
    { unfold w5. apply (FRc_after x s f _ v w4); try assumption;
        cbn [w_s w_c w_r wset_s wset_c ic_input ic_outbuf icset_msg f_out f_ob f_in f_bits fdrop fset_bits fset_hold];
        first [ rewrite <- Fi, <- Dc; exact Bs4
              | exact (RegsSame_trans _ _ _ Drs Rs4)
              | reflexivity | lia | (rewrite ?wrap32_id by lia; lia)
              | (rewrite iclean_mode, S4, iclean_back; exact Ds)
              | (rewrite C4, Dc; exact Fi)
              | (rewrite C4, Dc, Fo, G3ob, Ob3, Dob; reflexivity)
              | (rewrite Rp4, Rp, Fp, G3o, O3, Do; reflexivity)
              | (rewrite Rl4, Rl, Fl, G3o, O3, Do; reflexivity) ]. }
    split; [unfold SAME, w5; cbn [w_c w_r wset_s wset_c]; rewrite crest_msg, C4, Dc; split; [reflexivity | lia]|].
    split; [reflexivity|]. exact B48.
Qed.

(** ** R2/S1Fast's statement and R2/S1Main's case split *)

Definition S1P_stmt : Prop :=
  forall fl x s f v,
    TabOK s (is_lencode s) (is_lenbits s) true -> TabOK s (is_distcode s) (is_distbits s) false ->
    XOK x s -> is_sane s <> 0 -> FR x s f v ->
    f_in f < x_last x -> f_out f < x_end x ->
    (forall i, ir_next (w_r v) <= i < x_last x + 5 -> 0 <= arr_get (x_input x) i < 256) ->
    (ir_bits (w_r v) < 8 \/ ir_bits (w_r v) < s1_lcons (w_s v) (ir_hold (w_r v))) ->
    match fast_trip x s f with
    | FCont f' => exists v', SP fl v v' /\ FR x s f' v' /\ SAME v v' /\ ir_bits (w_r v') < 8
    | FBreak f' mode msg =>
        exists v', SP fl v v' /\ is_mode (w_s v') = mode /\ FRc x s f' v' /\ SAME v v'
                   /\ ic_msg (w_c v') = match msg with Some m => m | None => ic_msg (w_c v) end
                   /\ ir_bits (w_r v') < 8
    end.


Theorem S1P : S1P_stmt.
Proof.
  intros fl x s f v Tl Td Hx Hsane Hfr Hin Hout Hby Hpb.
  destruct (PLD' fl x s f v Tl Hx Hfr Hin Hby Hpb) as (f1 & e & g0 & w1 & Ft & P).
  rewrite Ft, dolen_S_eq.
  pose proof P as [_ _ _ _ _ _ _ [Lf _] _ _ _ _ _ _ _ _ _ _ _ _].
  pose proof (code_op_range e) as Ro.
  cbv beta iota in Lf. destruct Lf as [[L0|Lb]|[L16 L64]].
  - (* a literal *)
    replace (code_op e =? 0) with true by (symmetry; apply Z.eqb_eq; exact L0). cbv beta iota.
    exact (S1_litP fl x s f v f1 e g0 w1 Hx Hfr Hin Hout P L0).
  - (* a length base *)
    destruct (base_bits (code_op e) ltac:(lia)) as (B16 & B32 & B64 & B240 & B15 & B0).
    replace (code_op e =? 0) with false by (symmetry; apply Z.eqb_neq; exact B0).
    rewrite B16. cbv beta iota delta [negb Z.eqb].
    destruct (LB1 fl x s f v f1 e g0 w1 Hx Hfr Hin Hout Hby Hsane P Lb) as (wZ & D).
    exact (LB2P fl x s f v _ wZ Td D).
  - (* the bit-64 class: end of block or an invalid code *)
    destruct (inv_bits (code_op e) Ro L16 L64) as [N0 _].
    replace (code_op e =? 0) with false by (symmetry; apply Z.eqb_neq; exact N0).
    replace (negb (Z.land (code_op e) 16 =? 0)) with false by (rewrite L16; reflexivity).
    replace (Z.land (code_op e) 64 =? 0) with false by (symmetry; apply Z.eqb_neq; exact L64).
    cbv beta iota.
    destruct (Z.eqb_spec (Z.land (code_op e) 32) 0) as [E32|E32]; cbv beta iota delta [negb].
    + exact (S1_badlenP fl x s f v f1 e g0 w1 Hx Hfr Hin Hout P N0 E32 L64).
    + exact (S1_eobP fl x s f v f1 e g0 w1 Hx Hfr Hin Hout P N0 E32).
Qed.

End RtBudS.
