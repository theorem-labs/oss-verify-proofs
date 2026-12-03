(* U twin of            (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.S1Lit — S1's short cases: a literal, the end of block, an invalid length code (            ,           )

    [PostLen]: PLD's conclusion as a record.  Each case lemma takes it and closes S1's conclusion for the fast
    leaf's outcome. *)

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
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Record PostLen (fl : Z) (x : ffx) (s : inflate_state) (f : ffs) (v : iw) (f1 : ffs) (e : Z) (g0 : ffs) (w1 : iw)
  : Prop := mkPL {
  pl_f1 : f1 = fpull2_if x f;
  pl_disp : dispatch ivar_slow fl v = LENK e w1;
  pl_c : w_c w1 = w_c v;
  pl_s : exists b, w_s w1 = iset_back (iset_back (w_s v) 0) b;
  pl_bs : BS (x_input x) (fdrop g0 (code_bits e)) (w_r w1);
  pl_rs : RegsSame (w_r v) (w_r w1);
  pl_av : Avail (x_last x + 5) (w_r w1);
  pl_leaf : leaf_ok_e true e;
  pl_b8 : ir_bits (w_r w1) < 8;
  pl_15 : 15 <= f_bits f1;
  pl_64 : f_bits f1 < 64;
  pl_in : f_in g0 = f_in f1;
  pl_in2 : f_in f1 <= f_in f + 2;
  pl_pos : 8 * f_in f1 - f_bits f1 = 8 * f_in f - f_bits f;
  pl_out : f_out g0 = f_out f;
  pl_ob : f_ob g0 = f_ob f;
  pl_cb : 0 <= code_bits e;
  pl_gb : f_bits (fdrop g0 (code_bits e)) = f_bits g0 - code_bits e;
  pl_le : f_bits g0 <= f_bits f1;
  pl_c15 : f_bits f1 - f_bits g0 + code_bits e <= 15
}.

Lemma PLD' : forall fl x s f v,
  TabOK s (is_lencode s) (is_lenbits s) true -> XOK x s -> FR x s f v -> f_in f < x_last x ->
  (forall i, ir_next (w_r v) <= i < x_last x + 5 -> 0 <= arr_get (x_input x) i < 256) ->
  (ir_bits (w_r v) < 8 \/ ir_bits (w_r v) < s1_lcons (w_s v) (ir_hold (w_r v))) ->
  exists f1 e g0 w1, fast_trip x s f = dolen 1 x s e g0 /\ PostLen fl x s f v f1 e g0 w1.
Proof.
  intros fl x s f v T X F I B P.
  destruct (PLD fl x s f v T X F I B P) as (f1 & e & g0 & E1 & _ & Ft & w1 & H).
  exists f1, e, g0, w1. split; [exact Ft|].
  destruct H as (D & C & Sb & Bs & Rs & Av & Lf & B8 & H15 & H64 & Fb & Gi & Gi2 & Po & Go & Gob & Cb & Gb & Gl & G15).
  constructor; assumption || lia.
Qed.

Lemma BS_ext : forall inp f f' r r', BS inp f r ->
  f_in f' = f_in f -> f_bits f' = f_bits f -> f_hold f' = f_hold f ->
  ir_next r' = ir_next r -> ir_bits r' = ir_bits r -> ir_hold r' = ir_hold r -> BS inp f' r'.
Proof.
  intros inp f f' r r' [A Bi Ho C] E1 E2 E3 E4 E5 E6.
  constructor; rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6; assumption.
Qed.

Lemma crest_outbuf : forall c a, crest (icset_outbuf c a) = crest c.
Proof. reflexivity. Qed.
Lemma crest_msg : forall c m, crest (icset_msg c m) = crest c.
Proof. reflexivity. Qed.

End RtBudS.
Ltac wsimp := cbn [w_s w_c w_r wset_s wset_c wset_r is_mode is_length is_back iset_mode iset_length iset_back
  icset_outbuf icset_msg ic_input ic_outbuf ic_msg irset_left irset_put ir_put ir_left ir_next ir_have ir_bits
  ir_hold ir_in ir_out ir_ret fset_out fset_ob f_in f_bits f_hold f_out f_ob fdrop fset_bits fset_hold] in *.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** The relation at the next boundary, for a slow state whose input registers are those of [w1]. *)
Lemma FRc_after : forall x s f g v w1 r' c' s',
  FR x s f v -> RegsSame (w_r v) (w_r w1) -> BS (x_input x) g (w_r w1) -> Avail (x_last x + 5) (w_r w1) ->
  f_bits g < 64 -> f_in g <= x_last x + 5 -> x_beg x <= f_out g <= x_end x + 257 ->
  ir_next r' = ir_next (w_r w1) -> ir_have r' = ir_have (w_r w1) -> ir_bits r' = ir_bits (w_r w1) ->
  ir_hold r' = ir_hold (w_r w1) -> ir_out r' = ir_out (w_r w1) ->
  ir_put r' = f_out g -> ir_left r' = x_end x + 257 - f_out g ->
  iclean s' = iclean s -> ic_input c' = x_input x -> ic_outbuf c' = f_ob g ->
  FRc x s g (mkW s' c' r').
Proof.
  intros x s f g v w1 r' c' s' [Hm Fr] Rs Bs [Av A0] H64 Hgi Hgo En Eh Eb Eho Eo Ep El Es Ei Eob.
  pose proof Fr as [Fs Fi Fo Fp Fl Fw Fa Fah Fb Fh Fc F64 Fn0 Finb Fbeg Frm].
  destruct Rs as (Rp & Rl & Ri & Ro & Rr & Rn).
  apply FRc_of; cbn [w_s w_c w_r]; try assumption.
  - apply (BS_ext _ g g (w_r w1)); auto.
  - lia.
  - split; lia.
Qed.

(** ** A literal: two slow dispatches (LEN -> LIT, LIT -> LEN), one fast byte *)

Lemma S1_lit : forall fl x s f v f1 e g0 w1,
  XOK x s -> FR x s f v -> f_in f < x_last x -> f_out f < x_end x -> PostLen fl x s f v f1 e g0 w1 -> code_op e = 0 ->
  exists v', Steps ivar_slow fl v v'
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
  { apply (St_step _ _ v w2); [rewrite Pd; exact E2|].
    apply (St_step _ _ w2 w3); [rewrite dispatch_LIT by reflexivity; exact E3 | apply St_refl]. }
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

(** ** The end of block: one slow dispatch to TYPE *)

Lemma S1_eob : forall fl x s f v f1 e g0 w1,
  XOK x s -> FR x s f v -> f_in f < x_last x -> f_out f < x_end x -> PostLen fl x s f v f1 e g0 w1 ->
  code_op e <> 0 -> Z.land (code_op e) 32 <> 0 ->
  exists v', Steps ivar_slow fl v v' /\ is_mode (w_s v') = TYPE /\ FRc x s (fdrop g0 (code_bits e)) v'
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
  exists w2. split; [apply (St_step _ _ v w2); [rewrite Pd; exact E2 | apply St_refl]|].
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

(** ** An invalid length code: one slow dispatch to BAD *)

Lemma S1_badlen : forall fl x s f v f1 e g0 w1,
  XOK x s -> FR x s f v -> f_in f < x_last x -> f_out f < x_end x -> PostLen fl x s f v f1 e g0 w1 ->
  code_op e <> 0 -> Z.land (code_op e) 32 = 0 -> Z.land (code_op e) 64 <> 0 ->
  exists v', Steps ivar_slow fl v v' /\ is_mode (w_s v') = BAD /\ FRc x s (fdrop g0 (code_bits e)) v'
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
  exists w2. split; [apply (St_step _ _ v w2); [rewrite Pd; exact E2 | apply St_refl]|].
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

End RtBudS.
