(* SPDX-License-Identifier: MIT *)
(** * Bridge.Infl.IBits — the inflate bit accumulator and the two-level
    table decode, S5 vs RT.

    S5 keeps the reader in its registers ([IS.ir_next]/[ir_have]/[ir_hold]/[ir_bits]) over
    the call's input array; RT in a [BR].  [brel w b] relates them.  Each S5 macro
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
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require InflateState InflateArms.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Base ZBitsIn Inflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Bridge Require Import IRelArr IRelInfl.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Bridge Require S5IFields.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Bridge.Infl Require Import IInv.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_IBits () := "I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelInfl2IS2iw00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelInfl2RB2BR00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge4Infl5IBits4brelC56Stdlib6ZArith6BinInt1Z2ltC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelInfl2RB7br_bitsK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelInfl2RB;br_pullbyteK47Corelib4Init9Datatypes6option01I47Corelib4Init5Logic3and00I47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelInfl2IS7ir_holdC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelInfl2IS3w_rC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelInfl2RB7br_holdC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelInfl2IS7ir_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelInfl2IS7ir_nextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelInfl2RB7br_nextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelInfl2IS7ir_haveC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelInfl2RB7br_haveC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_getC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelInfl2IS8ic_inputC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelInfl2IS3w_cC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelInfl2RB5br_inI99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z<InflateState4ares00I47Corelib4Init9Datatypes4unit00C;9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge4Infl4IInv2IA8PULLBYTEK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelInfl2IS4ares01K47Corelib4Init9Datatypes4unit01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge4Infl5IBits3wbrC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z8eqb_specI47Corelib4Init9Datatypes7reflect00C56Stdlib6ZArith6BinInt1Z3eqbI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes6option02K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelInfl2RB2BR01C56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z6shiftlI47Corelib4Init5Logic5False00I47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C47Corelib4Init5Logic9False_indC47Corelib4Init5Logic3notC47Corelib4Init5Logic7f_equalC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge4Infl5IBits:pull_boundC47Corelib4Init5Logic5proj1C56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z=pow_le_mono_rC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula04I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindK46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op205C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega=RingMicromega3Op203I47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02C56Stdlib6ZArith6BinInt1ZAmul_nonneg_nonnegK46Stdlib9micromega6VarMap1t03K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init5Logic3and01C47Corelib4Init5Logic8eq_ind_rK99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z<InflateState4ares02K99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z<InflateState4ares01C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z<InflateState6wset_rK99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z<InflateState5iregs01C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z<InflateState7ir_nextC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z<InflateState3w_rC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap32C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z<InflateState6ir_putC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z<InflateState7ir_leftC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap64C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z<InflateState7ir_holdC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z6ZIface5shl64C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z<InflateState8ic_inputC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z<InflateState3w_cC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z<InflateState7ir_bitsC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z<InflateState5ir_inC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z<InflateState6ir_outC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z<InflateState6ir_retK47Corelib4Init9Datatypes4bool02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge4Infl5IBits9iregs_extC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge4Infl5IBits5setbrC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z6ZIface9wrap32_idK47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega7EnvRing5PExpr07K47Corelib7Numbers7BinNums1N02K46Stdlib9micromega7EnvRing5PExpr04C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelInfl2IS6ir_putC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelInfl2IS7ir_leftC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z6ZIface9wrap64_idK46Stdlib9micromega7EnvRing5PExpr05C56Stdlib6ZArith6BinInt1Z?shiftl_mul_pow2C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelInfl2IS5ir_inC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelInfl2IS6ir_outC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelInfl2IS6ir_retI99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z<InflateState5iregs00C47Corelib4Init5Logic8eq_transI99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z<InflateState2iw00C57Corelib7BinNums6IntDef1Z3addC57Corelib7BinNums6IntDef1Z3subC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7ZBitsIn7br_haveK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7ZBitsIn2BR01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7ZBitsIn5br_inC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7ZBitsIn7br_nextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7ZBitsIn7br_holdC57Corelib7BinNums6IntDef1Z6shiftlC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7ZBitsIn7br_bitsC47Corelib4Init5Logic5proj2C56Stdlib6ZArith6BinInt1Z7eqb_neqC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z<InflateState7ir_haveC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge4Infl5IBits8brel_wbrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4zarrC;9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge4Infl4IInv2IA8DROPBITSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelInfl2RB;br_dropbitsC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z<InflateState:irset_bitsC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z<InflateState:irset_holdC56Stdlib6ZArith6BinInt1Z6shiftrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge9S5IFields2IS7ir_nextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge9S5IFields2IS:irset_holdC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge9S5IFieldsCir_next__irset_holdC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge9S5IFields2IS:irset_bitsC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge9S5IFieldsCir_next__irset_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge9S5IFields2IS7ir_haveC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge9S5IFieldsCir_have__irset_holdC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge9S5IFieldsCir_have__irset_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge9S5IFields2IS6ir_putC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge9S5IFieldsBir_put__irset_holdC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge9S5IFieldsBir_put__irset_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge9S5IFields2IS7ir_leftC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge9S5IFieldsCir_left__irset_holdC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge9S5IFieldsCir_left__irset_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge9S5IFields2IS7ir_holdC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge9S5IFieldsCir_hold__irset_holdC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge9S5IFieldsCir_hold__irset_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge9S5IFields2IS7ir_bitsC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge9S5IFieldsCir_bits__irset_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge9S5IFields2IS5ir_inC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge9S5IFieldsAir_in__irset_holdC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge9S5IFieldsAir_in__irset_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge9S5IFields2IS6ir_outC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge9S5IFieldsBir_out__irset_holdC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge9S5IFieldsBir_out__irset_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge9S5IFields2IS6ir_retC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge9S5IFieldsBir_ret__irset_holdC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge9S5IFieldsBir_ret__irset_bitsC57Corelib7BinNums6IntDef1Z6shiftrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7ZBitsIn;br_dropbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge4Infl5IBits<shiftr_bound".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** S5's reader registers and input against RT's [BR]. *)
Definition brel (w : IS.iw) (b : RB.BR) : Prop :=
  let r := IS.w_r w in let c := IS.w_c w in
  IS.ir_hold r = RB.br_hold b /\ IS.ir_bits r = RB.br_bits b
  /\ IS.ir_next r = RB.br_next b /\ IS.ir_have r = RB.br_have b
  /\ 0 <= IS.ir_next r /\ 0 <= IS.ir_have r /\ IS.ir_next r + IS.ir_have r < 2 ^ 32
  /\ 0 <= IS.ir_bits r <= 39 /\ 0 <= IS.ir_hold r < 2 ^ IS.ir_bits r
  /\ (forall i, 0 <= i -> arr_get (IS.ic_input c) i = RB.br_in b i /\ 0 <= RB.br_in b i < 256).

(** S5's registers once RT's reader has moved to [b]. *)
Definition setbr (r : IS.iregs) (b : RB.BR) : IS.iregs :=
  IS.mkIR (RB.br_next b) (RB.br_have b) (IS.ir_put r) (IS.ir_left r) (RB.br_hold b) (RB.br_bits b)
          (IS.ir_in r) (IS.ir_out r) (IS.ir_ret r).

Definition wbr (w : IS.iw) (b : RB.BR) : IS.iw := IS.wset_r w (setbr (IS.w_r w) b).

(** [icore] carries [brel] for RT's live reader. *)
Lemma icore_brel : forall w q, icore w q -> brel w (RI.q_br q).
Proof.
  intros w q H. unfold icore, iw_rel in H. cbv zeta in H.
  destruct H as ((_ & Hh & Hb & Hn & Hv & Hn0 & Hv0 & _) & _ & Hbr & Hhr & _ & Hin & _ & _ & Hnv & _).
  exact (conj Hh (conj Hb (conj Hn (conj Hv (conj Hn0 (conj Hv0 (conj Hnv (conj Hbr (conj Hhr Hin))))))))).
Qed.

(* ------------------------------------------------------------------------- *)
(* Kit                                                                       *)
(* ------------------------------------------------------------------------- *)

Lemma iregs_ext : forall r1 r2 : IS.iregs,
  IS.ir_next r1 = IS.ir_next r2 -> IS.ir_have r1 = IS.ir_have r2 -> IS.ir_put r1 = IS.ir_put r2 ->
  IS.ir_left r1 = IS.ir_left r2 -> IS.ir_hold r1 = IS.ir_hold r2 -> IS.ir_bits r1 = IS.ir_bits r2 ->
  IS.ir_in r1 = IS.ir_in r2 -> IS.ir_out r1 = IS.ir_out r2 -> IS.ir_ret r1 = IS.ir_ret r2 -> r1 = r2.
Proof. intros [] []; cbn; intros; subst; reflexivity. Qed.

Lemma iw_eta_r : forall w r, IS.w_r w = r -> IS.wset_r w r = w.
Proof. intros [s c r0] r H. cbn in H. subst. reflexivity. Qed.

Lemma wbr_s : forall w b, IS.w_s (wbr w b) = IS.w_s w.
Proof. intros. unfold wbr. autorewrite with s5w. reflexivity. Qed.
Lemma wbr_c : forall w b, IS.w_c (wbr w b) = IS.w_c w.
Proof. intros. unfold wbr. autorewrite with s5w. reflexivity. Qed.
Lemma wbr_r : forall w b, IS.w_r (wbr w b) = setbr (IS.w_r w) b.
Proof. intros. unfold wbr. autorewrite with s5w. reflexivity. Qed.
Lemma wbr_wbr : forall w b1 b2, wbr (wbr w b1) b2 = wbr w b2.
Proof. reflexivity. Qed.

Ltac setbr_cbn :=
  cbn [setbr IS.ir_next IS.ir_have IS.ir_put IS.ir_left IS.ir_hold IS.ir_bits IS.ir_in IS.ir_out
       IS.ir_ret RB.br_in RB.br_next RB.br_have RB.br_hold RB.br_bits RB.br_dropbits RB.br_initbits].

Lemma wbr_id : forall w b, brel w b -> wbr w b = w.
Proof.
  intros w b (Hh & Hbt & Hn & Hv & _).
  unfold wbr. apply iw_eta_r. apply iregs_ext; setbr_cbn; congruence.
Qed.

(** [brel] for the moved reader, from the facts about the new [BR]. *)
Lemma brel_wbr : forall w b b',
  brel w b -> RB.br_in b' = RB.br_in b ->
  0 <= RB.br_next b' -> 0 <= RB.br_have b' -> RB.br_next b' + RB.br_have b' < 2 ^ 32 ->
  0 <= RB.br_bits b' <= 39 -> 0 <= RB.br_hold b' < 2 ^ RB.br_bits b' ->
  brel (wbr w b') b'.
Proof.
  intros w b b' Hb Hin Hn Hv Hnv Hbt Hh.
  destruct Hb as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hi).
  unfold brel. cbv zeta. rewrite wbr_r, wbr_c. setbr_cbn. rewrite Hin.
  exact (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
          (conj Hn (conj Hv (conj Hnv (conj Hbt (conj Hh Hi))))))))).
Qed.

Lemma abind_ARun : forall {A B} (m : IS.AM A) (f : A -> IS.AM B) w a w',
  m w = IS.ARun a w' -> IS.abind m f w = f a w'.
Proof. intros A B m f w a w' H. unfold IS.abind. rewrite H. reflexivity. Qed.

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
  IA.BITSv hold n = Z.land hold (Z.shiftl 1 n - 1).
Proof.
  intros hold n Hn. unfold IA.BITSv, OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z.InflateFast.zmask.
  rewrite Z.shiftl_1_l.
  assert (Hp : 0 < 2 ^ n) by (apply Z.pow_pos_nonneg; lia).
  assert (Hp32 : 2 ^ n <= 2 ^ 32) by (apply Z.pow_le_mono_r; lia).
  rewrite (wrap32_id (2 ^ n - 1)) by lia.
  unfold wrap32.
  replace (2 ^ n - 1) with (Z.ones n) by (rewrite Z.ones_equiv; lia).
  change 4294967295 with (Z.ones 32).
  rewrite (Z.land_ones hold 32) by lia.
  rewrite !Z.land_ones by lia.
  apply Z.mod_mod_divide. exists (2 ^ (32 - n)). rewrite <- Z.pow_add_r by lia. f_equal; lia.
Qed.

(** S5's packed table entries read back. *)
Lemma enc_op : forall h, code_rng h -> IS.code_op (RBa.code_enc h) = RBa.c_op h.
Proof.
  intros h (Ho & Hb & Hv). unfold IS.code_op, RBa.code_enc.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2 ^ 8) with 256.
  symmetry. apply Z.mod_unique with (q := RBa.c_bits h + 256 * RBa.c_val h); lia.
Qed.

Lemma enc_bits : forall h, code_rng h -> IS.code_bits (RBa.code_enc h) = RBa.c_bits h.
Proof.
  intros h (Ho & Hb & Hv). unfold IS.code_bits, RBa.code_enc.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
  rewrite <- (Z.div_unique (RBa.c_op h + 256 * RBa.c_bits h + 65536 * RBa.c_val h) 256
                (RBa.c_bits h + 256 * RBa.c_val h) (RBa.c_op h)) by lia.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2 ^ 8) with 256.
  symmetry. apply Z.mod_unique with (q := RBa.c_val h); lia.
Qed.

Lemma enc_val : forall h, code_rng h -> IS.code_val (RBa.code_enc h) = RBa.c_val h.
Proof.
  intros h (Ho & Hb & Hv). unfold IS.code_val, RBa.code_enc.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 16) with 65536.
  rewrite <- (Z.div_unique (RBa.c_op h + 256 * RBa.c_bits h + 65536 * RBa.c_val h) 65536
                (RBa.c_val h) (RBa.c_op h + 256 * RBa.c_bits h)) by lia.
  change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. change (2 ^ 16) with 65536.
  apply Z.mod_small. lia.
Qed.

(** One-step unfoldings of S5's two fuelled loops. *)
Lemma needbits_k_S : forall k n w, IA.NEEDBITS_k (S k) n w =
  if IS.ir_bits (IS.w_r w) <? n then IS.abind IA.PULLBYTE (fun _ => IA.NEEDBITS_k k n) w
  else IS.ARun tt w.
Proof.
  intros k n w.
  change (IA.NEEDBITS_k (S k) n w) with
    ((if IS.ir_bits (IS.w_r w) <? n then IS.abind IA.PULLBYTE (fun _ => IA.NEEDBITS_k k n)
      else IS.aret tt) w).
  destruct (IS.ir_bits (IS.w_r w) <? n); reflexivity.
Qed.

Lemma decode_k_O : forall p sidx sneed w,
  IA.DECODE_k O p sidx sneed w = IS.ARun (IS.code_at (IS.w_s w) p (sidx (IS.ir_hold (IS.w_r w)))) w.
Proof. reflexivity. Qed.

Lemma decode_k_S : forall k p sidx sneed w,
  IA.DECODE_k (S k) p sidx sneed w =
  if sneed (IS.code_at (IS.w_s w) p (sidx (IS.ir_hold (IS.w_r w)))) <=? IS.ir_bits (IS.w_r w)
  then IS.ARun (IS.code_at (IS.w_s w) p (sidx (IS.ir_hold (IS.w_r w)))) w
  else IS.abind IA.PULLBYTE (fun _ => IA.DECODE_k k p sidx sneed) w.
Proof.
  intros k p sidx sneed w.
  change (IA.DECODE_k (S k) p sidx sneed w) with
    ((if sneed (IS.code_at (IS.w_s w) p (sidx (IS.ir_hold (IS.w_r w)))) <=? IS.ir_bits (IS.w_r w)
      then IS.aret (IS.code_at (IS.w_s w) p (sidx (IS.ir_hold (IS.w_r w))))
      else IS.abind IA.PULLBYTE (fun _ => IA.DECODE_k k p sidx sneed)) w).
  destruct (sneed (IS.code_at (IS.w_s w) p (sidx (IS.ir_hold (IS.w_r w)))) <=? IS.ir_bits (IS.w_r w));
    reflexivity.
Qed.

(** RT's two fetch loops as one loop, indexed from [hold]. *)
Fixpoint gfetch (f : nat) (ix : Z -> Z) (t : RBa.ztbl) (cb : RBa.Code -> Z) (b : RB.BR)
  : RI.Fetch :=
  match f with
  | O => RI.FetchFuel
  | S k =>
      if Z.leb (cb (t (ix (RB.br_hold b)))) (RB.br_bits b) then RI.FetchOk (t (ix (RB.br_hold b))) b
      else match RB.br_pullbyte b with
           | None => RI.FetchLeave b
           | Some b' => gfetch k ix t cb b'
           end
  end.

Lemma fetch_gfetch : forall f t nb b,
  RI.inf_fetch_go f t nb b = gfetch f (fun hold => Z.land hold (Z.shiftl 1 nb - 1)) t RBa.c_bits b.
Proof.
  induction f as [|f IH]; intros t nb b; cbn [RI.inf_fetch_go gfetch]; [reflexivity|].
  unfold RB.br_bits_of.
  destruct (Z.leb _ _); [reflexivity|].
  destruct (RB.br_pullbyte b); [apply IH|reflexivity].
Qed.

Lemma fetch2_gfetch : forall f t lst b,
  RI.inf_fetch2_go f t lst b =
  gfetch f (fun hold => RBa.c_val lst
                        + Z.shiftr (Z.land hold (Z.shiftl 1 (RBa.c_bits lst + RBa.c_op lst) - 1))
                                   (RBa.c_bits lst))
         t (fun h => RBa.c_bits lst + RBa.c_bits h) b.
Proof.
  induction f as [|f IH]; intros t lst b; cbn [RI.inf_fetch2_go gfetch]; [reflexivity|].
  unfold RB.br_bits_of.
  destruct (Z.leb _ _); [reflexivity|].
  destruct (RB.br_pullbyte b); [apply IH|reflexivity].
Qed.

(* ------------------------------------------------------------------------- *)
(* The macros                                                                *)
(* ------------------------------------------------------------------------- *)

Lemma pullbyte_sim : forall w b b',
  brel w b -> RB.br_bits b < 32 -> RB.br_pullbyte b = Some b' ->
  IA.PULLBYTE w = IS.ARun tt (wbr w b') /\ brel (wbr w b') b'.
Proof.
  ltac2:(KReplay.run1_chk (kr_t_IBits ()) [] "p%1p%2p%3p%4p%5p%6p%7p'2g0000S10g001HS11Q11g002`S12f2f1O2g0047S13g004SS14f2O1g005nS15g006LS16Q16Q16Q16Q16g0071S17O1O1S18O1S19O1O1S1:O1S1;O2g007VS1<g0080S1=Q11O1g008Rf3O1g00:1S1>Q11f2O2O3f2Q12f5f4O2g00:SS1?Q1<g00:nS1@g00;LS1Ag00<gS1Bf6O1O1S1Cg00>>S1Df5O1O3Q1?Q1<Q1@g00?YS1EQ1Bf6O1O1S1FQ14f5O1O3Q1?Q1<Q1@g00A4S1GQ1Bf6O1O1S1Hg00BOS1If5O1O3Q1?Q1<Q1@g00CjS1JQ1Bf6O1O1S1Kg00EES1Lf5O1O3Q1?g00F`S1Mg00G<S1NQ1HO2Q1?Q1MQ1NQ1KO2Q1?Q13g00GZS1OQ1HQ1KO2g00H7S1PQ15Q16Q17O1O1S1QQ1;O2S1RO2Q1?Q1?Q1MQ1NQ1FO2Q1MQ1FQ15g00HTS1SQ1SQ1SQ18O1S1TO1O1S1UO1S1VO2O2Q1?Q1?Q1MQ1NQ1CO2Q13Q1CQ1PQ1QQ1FO2O2O2Q1@Q1MQ1Nf0O2S1WQ1?Q1<Q1@g00I9S1XQ1@g00JJS1Yg00KfS1Zf8O1O1f1O3g00M=S1[f7f1O2S1\O3Q1?Q1MQ1NQ1\O2Q13Q1\Q15Q16Q16Q16Q1:O1S1]O1O1O1S1^O2O2O2pB1000i201ipB1120O2O2O2O2O2O2O2O2Q1?Q1<g00NVS1_g00OlS1`O1g00PLS1af7O1g00QiS1bQ1`g00SCS1cg00ScS1df7f5O2S1eO3O3Q12Q1ef5O2O2f0Q1<Q1@Q1AQ1Bf8O1O1Q1Df7O1O3Q1?Q1<Q1@Q1EQ1Bf9O1O1S1fQ14f8O1O3Q1?Q1<Q1@Q1GQ1Bf9O1O1S1gQ1If8O1O3Q1?Q1<Q1@Q1JQ1Bf9O1O1S1hQ1Lf8O1O3Q1?Q1MQ1NQ1gO2Q1?Q1MQ1NQ1hO2Q1?Q13Q1OQ1gQ1hO2Q1RO2Q1?Q1?Q1MQ1NQ1fO2Q1MQ1fQ1VO2O2Q1?Q1?Q1MQ1NQ1AQ1Bf9O1O1S1iO2Q13Q1iQ1PQ1QQ1fO2O2O2Q1@Q1WQ1?Q1<Q1@Q1XQ1@Q1YQ1Zf;O1O1f1O3Q1[f:f1O2S1jO3Q1?Q1MQ1NQ1jO2Q13Q1jQ1^O2O2O2pB1000pB1120O2O2O2O2O2O2O2O2Q1?Q1<Q1@Q1EQ1Bf:O1O1S1kQ14f9O1O3Q1?Q1<Q1@Q1GQ1Bf:O1O1S1lQ1If9O1O3Q1?Q1<Q1@Q1JQ1Bf:O1O1S1mQ1Lf9O1O3Q1?Q1MQ1NQ1lO2Q1?Q1MQ1NQ1mO2Q1?Q13Q1OQ1lQ1mO2Q1RO2Q1?Q1?Q1MQ1NQ1kO2Q1MQ1kQ1VO2O2Q1?Q1?Q1MQ1NQ1AQ1Bf:O1O1S1nO2Q13Q1nQ1PQ1QQ1kO2O2O2Q1@Q1WQ1?Q1<Q1@Q1XQ1@Q1YQ1Zf<O1O1f1O3Q1[f;f1O2S1oO3Q1?Q1MQ1NQ1oO2Q13Q1oQ1^O2O2O2pB1000pB1120O2O2O2O2O2O2O2Q1?Q1<Q1_Q1`O1Q1af;O1Q1bQ1`Q1cQ1df;f9O2S1pO3O3Q12Q1pf9O2O2f0Q1<Q1@Q1EQ1Bf<O1O1Q14f;O1O3Q1?Q1<Q1@Q1GQ1Bf=O1O1S1qQ1If<O1O3Q1?Q1<Q1@Q1JQ1Bf=O1O1S1rQ1Lf<O1O3Q1?Q1MQ1NQ1qO2Q1?Q1MQ1NQ1rO2Q1?Q13Q1OQ1qQ1rO2Q1RO2Q1?Q1?Q1MQ1NQ1EQ1Bf=O1O1S1sO2Q1MQ1sQ1VO2O2Q1?Q1?Q1MQ1NQ1AQ1Bf=O1O1S1tO2Q13Q1tQ1PQ1QQ1sO2O2O2Q1@Q1WQ1?Q1<Q1@Q1XQ1@Q1YQ1Zf?O1O1f1O3Q1[f>f1O2S1uO3Q1?Q1MQ1NQ1uO2Q13Q1uQ1^O2O2O2pB1000pB1120O2O2O2O2O2O2O2Q1?Q1<Q1@Q1GQ1Bf>O1O1S1vQ1If=O1O3Q1?Q1<Q1@Q1JQ1Bf>O1O1S1wQ1Lf=O1O3Q1?Q1MQ1NQ1vO2Q1?Q1MQ1NQ1wO2Q1?Q13Q1OQ1vQ1wO2Q1RO2Q1?Q1?Q1MQ1NQ1EQ1Bf>O1O1S1xO2Q1MQ1xQ1VO2O2Q1?Q1?Q1MQ1NQ1AQ1Bf>O1O1S1yO2Q13Q1yQ1PQ1QQ1xO2O2O2Q1@Q1WQ1?Q1<Q1@Q1XQ1@Q1YQ1Zf@O1O1f1O3Q1[f?f1O2S1zO3Q1?Q1MQ1NQ1zO2Q13Q1zQ1^O2O2O2pB1000pB1120O2O2O2O2O2O2Q1?Q1<Q1_Q1`O1Q1af?O1Q1bQ1`Q1cQ1df?f=O2S1{O3O3Q12Q1{f=O2O2f0Q1<Q1@Q1GQ1Bf@O1O1Q1If?O1O3Q1?Q1<Q1@Q1JQ1BfAO1O1S1|Q1Lf@O1O3Q1?Q1MQ1NQ1GQ1BfAO1O1S1}O2Q1?Q1MQ1NQ1|O2Q1?Q13Q1OQ1}Q1|O2Q1RO2Q1?Q1?Q1MQ1NQ1EQ1BfAO1O1S1~O2Q1MQ1~Q1VO2O2Q1?Q1?Q1MQ1NQ1AQ1BfAO1O1S20O2Q13Q20Q1PQ1QQ1~O2O2O2Q1@Q1WQ1?Q1<Q1@Q1XQ1@Q1YQ1ZfCO1O1f1O3Q1[fBf1O2S21O3Q1?Q1MQ1NQ21O2Q13Q21Q1^O2O2O2pB1000pB1120O2O2O2O2O2O2Q1?Q1<Q1@Q1JQ1BfBO1O1S22Q1LfAO1O3Q1?Q1MQ1NQ1GQ1BfBO1O1S23O2Q1?Q1MQ1NQ22O2Q1?Q13Q1OQ23Q22O2Q1RO2Q1?Q1?Q1MQ1NQ1EQ1BfBO1O1S24O2Q1MQ24Q1VO2O2Q1?Q1?Q1MQ1NQ1AQ1BfBO1O1S25O2Q13Q25Q1PQ1QQ24O2O2O2Q1@Q1WQ1?Q1<Q1@Q1XQ1@Q1YQ1ZfDO1O1f1O3Q1[fCf1O2S26O3Q1?Q1MQ1NQ26O2Q13Q26Q1^O2O2O2pB1000pB1120O2O2O2O2O2Q1?Q1<Q1_Q1`O1Q1afCO1Q1bQ1`Q1cQ1dfCfAO2S27O3O3Q12Q27fAO2O2f0Q1<Q1@Q1JQ1BfDO1O1Q1LfCO1O3Q1?Q1MQ1NQ1GQ1BfEO1O1S28O2Q1?Q1MQ1NQ1JQ1BfEO1O1S29O2Q1?Q13Q1OQ28Q29O2Q1RO2Q1?Q1?Q1MQ1NQ1EQ1BfEO1O1S2:O2Q1MQ2:Q1VO2O2Q1?Q1?Q1MQ1NQ1AQ1BfEO1O1S2;O2Q13Q2;Q1PQ1QQ2:O2O2O2Q1@Q1WQ1?Q1<Q1@Q1XQ1@Q1YQ1ZfGO1O1f1O3Q1[fFf1O2S2<O3Q1?Q1MQ1NQ2<O2Q13Q2<Q1^O2O2O2pB1000pB1120O2O2O2O2O2Q1?Q1MQ1NQ1GQ1BfFO1O1S2=O2Q1?Q1MQ1NQ1JQ1BfFO1O1S2>O2Q1?Q13Q1OQ2=Q2>O2Q1RO2Q1?Q1?Q1MQ1NQ1EQ1BfFO1O1S2?O2Q1MQ2?Q1VO2O2Q1?Q1?Q1MQ1NQ1AQ1BfFO1O1S2@O2Q13Q2@Q1PQ1QQ2?O2O2O2Q1@Q1WQ1?Q1<Q1@Q1XQ1@Q1YQ1ZfHO1O1f1O3Q1[fGf1O2S2AO3Q1?Q1MQ1NQ2AO2Q13Q2AQ1^O2O2O2pB1000pB1120O2O2O2O2Q1?Q1<Q1_Q1`O1Q1afGO1Q1bQ1`Q1cQ1dfGfEO2S2BO3O3Q12Q2BfEO2O2f0Q1MQ1NQ1GQ1BfHO1O1O2Q1?Q1MQ1NQ1JQ1BfIO1O1S2CO2Q1?Q13Q1OQ1GQ1BfIO1O1Q2CO2Q1RO2Q1?Q1?Q1MQ1NQ1EQ1BfIO1O1S2DO2Q1MQ2DQ1VO2O2Q1?Q1?Q1MQ1NQ1AQ1BfIO1O1S2EO2Q13Q2EQ1PQ1QQ2DO2O2O2Q1@Q1WQ1?Q1<Q1@Q1XQ1@Q1YQ1ZfKO1O1f1O3Q1[fJf1O2S2FO3Q1?Q1MQ1NQ2FO2Q13Q2FQ1^O2O2O2pB1000pB1120O2O2O2O2Q1?Q1MQ1NQ1JQ1BfJO1O1S2GO2Q1?Q13Q1OQ1GQ1BfJO1O1Q2GO2Q1RO2Q1?Q1?Q1MQ1NQ1EQ1BfJO1O1S2HO2Q1MQ2HQ1VO2O2Q1?Q1?Q1MQ1NQ1AQ1BfJO1O1S2IO2Q13Q2IQ1PQ1QQ2HO2O2O2Q1@Q1WQ1?Q1<Q1@Q1XQ1@Q1YQ1ZfLO1O1f1O3Q1[fKf1O2S2JO3Q1?Q1MQ1NQ2JO2Q13Q2JQ1^O2O2O2pB1000pB1120O2O2O2Q1?Q1<Q1_Q1`O1Q1afKO1Q1bQ1`Q1cQ1dfKfIO2S2KO3O3Q12Q2KfIO2O2f0Q1MQ1NQ1JQ1BfLO1O1O2Q1?Q13Q1OQ1GQ1BfMO1O1Q1JQ1BfMO1O1O2Q1RO2Q1?Q1?Q1MQ1NQ1EQ1BfMO1O1S2LO2Q1MQ2LQ1VO2O2Q1?Q1?Q1MQ1NQ1AQ1BfMO1O1S2MO2Q13Q2MQ1PQ1QQ2LO2O2O2Q1@Q1WQ1?Q1<Q1@Q1XQ1@Q1YQ1ZfOO1O1f1O3Q1[fNf1O2S2NO3Q1?Q1MQ1NQ2NO2Q13Q2NQ1^O2O2O2pB1000pB1120O2O2O2Q1?Q13Q1OQ1GQ1BfNO1O1Q1JQ1BfNO1O1O2Q1RO2Q1?Q1?Q1MQ1NQ1EQ1BfNO1O1S2OO2Q1MQ2OQ1VO2O2Q1?Q1?Q1MQ1NQ1AQ1BfNO1O1S2PO2Q13Q2PQ1PQ1QQ2OO2O2O2Q1@Q1WQ1?Q1<Q1@Q1XQ1@Q1YQ1ZfPO1O1f1O3Q1[fOf1O2S2QO3Q1?Q1MQ1NQ2QO2Q13Q2QQ1^O2O2O2pB1000pB1120O2O2Q1?Q1<Q1_Q1`O1Q1afOO1Q1bQ1`Q1cQ1dfOfMO2S2RO3O3Q12Q2RfMO2O2f0Q13Q1OQ1GQ1BfPO1O1Q1JQ1BfPO1O1O2Q1RO2Q1?Q1?Q1MQ1NQ1EQ1BfQO1O1S2SO2Q1MQ2SQ1VO2O2Q1?Q1?Q1MQ1NQ1AQ1BfQO1O1S2TO2Q13Q2TQ1PQ1QQ2SO2O2O2Q1@Q1WQ1?Q1<Q1@Q1XQ1@Q1YQ1ZfSO1O1f1O3Q1[fRf1O2S2UO3Q1?Q1MQ1NQ2UO2Q13Q2UQ1^O2O2O2pB1000pB1120O2O2Q1?Q1?Q1MQ1NQ1EQ1BfRO1O1S2VO2Q1MQ2VQ1VO2O2Q1?Q1?Q1MQ1NQ1AQ1BfRO1O1S2WO2Q13Q2WQ1PQ1QQ2VO2O2O2Q1@Q1WQ1?Q1<Q1@Q1XQ1@Q1YQ1ZfTO1O1f1O3Q1[fSf1O2S2XO3Q1?Q1MQ1NQ2XO2Q13Q2XQ1^O2O2O2pB1000pB1120O2Q1?Q1<Q1_Q1`O1Q1afSO1Q1bQ1`Q1cQ1dfSfQO2S2YO3O3Q12Q2YfQO2O2f0Q1?Q1MQ1NQ1EQ1BfTO1O1S2ZO2Q1MQ2ZQ1VO2O2Q1?Q1?Q1MQ1NQ1AQ1BfUO1O1S2[O2Q13Q2[Q1PQ1QQ1EQ1BfUO1O1O2O2O2Q1@Q1WQ1?Q1<Q1@Q1XQ1@Q1YQ1ZfWO1O1f1O3Q1[fVf1O2S2\O3Q1?Q1MQ1NQ2\O2Q13Q2\Q1^O2O2O2pB1000pB1120O2Q1?Q1?Q1MQ1NQ1AQ1BfVO1O1S2]O2Q13Q2]Q1PQ1QQ1EQ1BfVO1O1O2O2O2Q1@Q1WQ1?Q1<Q1@Q1XQ1@Q1YQ1ZfXO1O1f1O3Q1[fWf1O2S2^O3Q1?Q1MQ1NQ2^O2Q13Q2^Q1^O2O2O2pB1000pB1120Q1?Q1<Q1_Q1`O1Q1afWO1Q1bQ1`Q1cQ1dfWfUO2S2_O3O3Q12Q2_fUO2O2f0Q1?Q1MQ1NQ1AQ1BfXO1O1S2`O2Q13Q2`Q1PQ1QQ1EQ1BfXO1O1O2O2O2Q1@Q1WQ1?Q1<Q1@Q1XQ1@Q1YQ1Zf[O1O1f1O3Q1[fZf1O2S2aO3Q1?Q1MQ1NQ2aO2Q13Q2aQ1^O2O2O2pB1000pB1120g00U9S2bQ1@Q1EQ1BfZO1O1Q1@Q1?Q1WQ1Mf0Q1VO2O2i211zpB0121f5Q14fYO1fMO6Q1?Q1MQ1NQ14fYO1O2Q1MQ14fYO1Q1VO2O2Q2bQ1@Q1EQ1Bf[O1O1Q1@Q1?Q1MQ1NQ1AQ1Bf\O1O1S2cO2Q13Q2cQ1PQ1Qf0O2O2O2pB0121f2Q14fZO1fNO6Q1?Q1MQ1NQ1AQ1Bf[O1O1S2dO2Q13Q2dQ1PQ1QQ14fZO1O2O2O2Q2bQ1@Q2cQ1@Q1?Q1WQ13f0Q1PQ1QQ14f\O1O2O2O2pB0121f0Q1Df[O1fSO6Q1?Q1MQ1NQ1Df[O1O2Q13Q1Df[O1Q1PQ1QQ14f[O1O2O2O2Q2bQ1@Q1GQ1Bf]O1O1Q1@Q13Q1Of0Q1JQ1Bf^O1O1S2eO2Q1RO2pB0121f<Q1If\O1fLO6Q13Q1OQ1If\O1Q1JQ1Bf]O1O1O2Q1RO2Q2bQ1@Q2eQ1@Q13Q1OQ1If^O1f0O2Q1RO2pB0121f0Q1Lf]O1fIO6Q13Q1OQ1If]O1Q1Lf]O1O2Q1RO2Q2bQ1@Q1GQ1Bf_O1O1Q1@Q1WpB0121S2ffFQ1If^O1fNO6Q1MQ1NQ1If^O1O2Q2bQ1@Q1JQ1Bf`O1O1Q2ffCQ1Lf_O1fKO6Q1MQ1NQ1Lf_O1O2g00UUQ1Lf`O1Q1NO2g00V7S2gQ1<Q1@Q1Lf`O1Q1NO3g00VZS2hQ1Lf`O1Q1NO2O2Q2hQ1LfaO1Q1NO2g00W7S2iQ2gQ1<Q1@Q1LfbO1Q1NO3Q1<Q1=Q11O1Q2iQ1=Q11O1f1g00WWS2jQ11O1Q1>Q11g00X9S2kQ1[fdO1g00YQS2lQ1LfdO1Q15Q17O1O2Q1OQ1IfdO1Q15Q17O1O2Q1OQ1DfdO1g00YnS2mQ1[fdQ1IfdO1O2Q14fdO1O2O2Q1OQ14fdO1Q15Q19O1S2nO2O5O2S2on0100000020000Q1>Q11fcO2S2pO3Q1?Q1<Q1_Q1`O1Q1affO1Q1bQ1`Q1cQ1dfffdO2S2qO3O3Q12Q2qfdO2O2i222HppB1122f1Q1<Q1@Q1LfcO1Q1NO3S2rQ1<Q1=Q11O1Q2jQ11O1Q2pO3Q2bQ1=Q11O1Q2jQ11O1Q1=Q11O1Q1=Q11p-0f0g00ZNS2sg00ZkS2ti231on10112300021000000i241epB0124g00[GQ1>Q11fdO2S2uf0O6Q2sg00[cQ1?Q1<Q1_Q1`O1Q1afgO1Q1bQ1`Q1cQ1dfgfeO2S2vO3O3Q12Q2vfeO2O2f0O2i251HpB2125pB0122i261EpB0126f0O1g00\BS2wQ2rO1Q1<Q1=Q11O1Q2oQ2pO3g00\[S2xQ1=Q11O1Q11Q1=Q11O1Q1=Q11Q11f0f0Q2kQ1[ffO1Q2lQ1LffO1Q15Q17O1O2Q1OQ1IffO1Q15Q17O1O2Q1OQ1DffO1Q2mQ1[ffQ1IffO1O2Q14ffO1O2O2Q1OQ14ffO1Q2nO2O5S2yi271bn10112300021012700pB0124Q1>Q11Q2kQ1[feO1Q2lQ1LfeO1Q15Q17O1O2Q1OQ1IfeO1Q15Q17O1O2Q1OQ1DfeO1Q2mQ1[feQ1IfeO1O2Q14feO1O2O2Q1OQ14feO1Q2nO2O5S2zO2Q2uf0O6Q1<Q11Q2zfdO3Q1<Q11Q2yfeO3Q2bQ11Q2kQ1[fgO1Q2lQ1LfgO1Q15Q17O1O2Q1OQ1IfgO1Q15Q17O1O2Q1OQ1DfgO1Q2mQ1[fgQ1IfgO1O2S2{Q14fgO1O2O2Q1OQ14fgO1Q2nO2O5Q11Q1?Q1<Q1_Q1`O1Q1afiO1Q1bQ1`Q1cQ1dfif0O2S2|O3O3Q12Q2|f0O2O2i282b'pB0128f>Q1IfgO1f8O2Q1?Q1<Q1@Q1XQ1@Q1YQ1ZfhO1O1Q1IfgO1O3Q2{O3Q1?Q1MQ1NQ2{O2Q13Q2{Q1^O2O2O2Q1?Q1<Q1@Q1XQ1@Q1YQ1ZfiO1O1Q1IfhO1O3Q1[fhQ1IfhO1O2S2}O3Q1?Q1MQ1NQ2}O2Q13Q2}Q1^O2O2Q1?Q1<Q1_Q1`O1Q1afjO1Q1bQ1`Q1cQ1dfjQ2kQ1[fiO1Q2lQ1LfiO1Q15Q17O1O2Q1OQ1IfiO1Q15Q17O1O2Q1OQ1DfiO1Q2mQ1[fiQ1IfiO1O2Q14fiO1O2O2Q1OQ14fiO1Q2nO2O5S2~O2S30O3O3Q12Q30Q2~O2O2f0Q1<Q1@Q1XQ1@Q1YQ1ZfkO1O1Q1IfjO1O3Q1[fjQ1IfjO1O2O3Q1?Q1MQ1NQ1[fkQ1IfkO1O2S31O2Q13Q31Q1^O2O2g00]8Q1DflO1Q14flO1Q1[flQ1IflO1O2S32g00^UQ1MQ1NQ14flO1O2Q1MQ14flO1Q1VO2fBO3f@f0O6Q1?Q1MQ1NQ1OQ1DflO1g00_0S33Q32Q1PQ1QQ14flO1O2O2O2S34O2Q13Q34Q1PQ1QQ1OQ14flO1Q2nO2O2O2O2g00_MQ1QQ1OQ14fmO1Q2nO2S35Q1Vg00`4S36Q1QQ1;O2S37Q13Q1NQ1QO2S38Q1MQ1NQ1;O2Q13Q1NQ1RO2pB1000S39pB1000S3:Q1MQ1NQ1QO2S3;Q2tg00`\S3<Q1QQ1;f1O3pB0000i292HapB0129S3=Q3;Q2tQ1MQ1NQ1RO2pB1000pB1129S3>Q36Q1QQ14foO1O2S3?Q38Q1MQ1NQ14fpO1O2Q13Q1NQ1PQ1QQ14fqO1O2S3@O2pB1000pB1000S3AQ3;Q2tQ3<Q1QQ14frO1f1O3pB0000pB0129S3BQ3;Q2tQ1MQ1NQ1PQ1QQ14frO1O2O2pB1000pB1129S3CQ36Q1QQ1OQ14fqO1Q2nO2S3DO2S3EQ38Q1MQ1NQ1OQ14frO1Q2nO2O2Q13Q1NQ1PQ1QQ1OQ14fsO1Q2nO2S3FO2S3GO2pB1000pB1000S3HQ3;Q2tQ3<Q1QQ1OQ14ftO1Q2nO2S3If1O3pB0000pB0129S3JQ3;Q2tQ1MQ1NQ1PQ1QQ3IO2O2pB1000pB1129S3KQ1?Q1MQ1NQ1OQ1DfsO1Q33Q1[fsQ1IfsO1O2S3LQ1PQ1QQ14fsO1O2O2O2S3MO2S3NQ13Q3MQ3GO2S3OQ38f6Q1MQ1NQ1OQ1DfuO1Q33Q1[fuQ1IfuO1O2S3PQ1PQ1QQ14fuO1O2O2O2O2S3QQ13Q1OQ1DfvO1Q33Q1[fvQ1IfvO1O2Q1PQ1QQ14fvO1O2O2O2Q1PQ1QQ1OQ14fvO1Q2nO2O2O2S3RQ1?Q1MQ1NQ1[fwQ1IfwO1O2S3SO2S3TQ13Q3SQ1^O2S3UQ38f;Q1MQ1NQ1[fyQ1IfyO1O2S3VO2S3WQ13Q1[fzQ1IfzO1O2S3XQ1^O2S3YQ1?Q1MQ1NQ1Df{O1O2S3ZQ13Q1Df{O1Q1PQ1QQ14f{O1O2S3[O2S3\Q38fOQ1MQ1NQ1Df}O1O2S3]Q13Q1Df~O1Q1PQ1QQ14f~O1O2O2S3^g00a@S3_g00a`S3`O1g00bLS3aQ3`O1g00blS3bQ1@O1g00cJS3cQ1@O1g00chS3dg00dLS3eQ1@O1g00e7S3fQ1`Q1`g00eVS3gg00f6S3hQ1@g00faS3iQ1@Q1NO2S3jg00gDS3kQ3iQ1@Q1QO2S3lO4Q1cO7g00gkQ3eQ1@O1Q3gO2S3mg00hMf0f2g00i?S3nQ2ig00iYS3oO2Q1<Q2ig00j9f0f2O2Q3oO3dg00jeQ1@Q1Nf1O3O4S3pi2:4__ffpB212:i2;8__varmappB212;i2<5__witpB212<Q38f0i2=7__arithpB212=i2>2H4pB012>i2?2H3pB012?f1f0O2n2001000000121000000i2@2H2pB012@i2A2H1pB012Af1f0O2n2001000000121000000i2B2H0pB012BpB0125f1f0O2n2001000000121000000i2C6__sat1pB212Ci2D6__sat2pB212Di2E6__sat3pB212Ei2F6__sat4pB212Fi2G6__sat5pB212Gi2H6__sat6pB212HQ37Q3:Q3=Q3>Q3?Q3AQ3BQ3CQ3EQ3HQ3JQ3KQ1?Q3NQ3OQ1MQ3IQ1VO2f6Q3QQ3RQ1?Q3TQ3UQ1MQ1OQ14fxO1Q2nO2S3qQ1VO2f;Q3WQ3YQ1?Q3ZQ3\Q1MQ1OQ14f|O1Q2nO2S3rQ1VO2fOQ3]Q3^Q1@Q3_Q3`O1Q3aQ3`O1g00kDS3sQ1@f1O2S3tQ3cQ1@O1g00kbS3uQ3eQ1@O1Q3fQ1`Q1`Q3gQ3dQ3eQ1@O1Q3fQ1`Q1`Q3gQ3hQ1@g00lFS3vQ1@Q17O2S3wQ3kQ3iQ1@Q1;O2O4Q1cO7S3xQ2jQ1`O1Q3dQ3eQ1@O1Q3fQ1`Q1`Q3gQ3hQ1@g00liS3yQ1@Q3wQ3iQ1@Q2nO2O3S3zg00mLS3{Q3iQ1@Q1VO2O4Q1cO7S3|O8Q3mQ3ppB212:pB212;pB212<i2I4__x1pB012IQ1@Q13f0Q1;O2Q1MQ1Of1Q2nO2Q1VO2pB1000pB112If0Q14p+01AO1f}O2pB212=pB012>pB012?f1f0O2n2001000000121000000pB012@pB012Af1f0O2n2001000000121000000pB012BpB0125f1f0O2n2001000000121000000pB212CpB212DpB212EpB212FpB212GpB212HO5Q1MQ1PQ1QQ35O2Q1PQ1QQ1VO2S3}O2Q3ng00n3g00nYO2Q13Q3}Q1PQ1QQ15Q1]O1S3~O2S40O2S41eQ41g00o?Q1[foQ1IfoO1O2S42Q1PQ1QQ14foO1O2S43Q36Q1QQ1VO2S44Q38Q1MQ1NQ1VO2Q13Q1NQ3}O2pB1000S45pB1000S46Q3;Q2tQ3<Q1QQ1Vf1O3pB0000pB0129S47Q3;Q2tQ1MQ1NQ3}O2pB1000pB1129S48Q37Q3:Q3=Q3>Q36Q1QQ3~O2S49Q38Q1MQ1NQ3~O2Q13Q1NQ40O2pB1000S4:pB1000S4;Q3;Q2tQ3<Q1QQ3~f1O3pB0000pB0129S4<Q3;Q2tQ1MQ1NQ40O2pB1000pB1129S4=Q36Q1QQ14fuO1O2S4>Q38Q1MQ1NQ14fvO1O2Q13Q1NQ1PQ1QQ14fwO1O2O2pB1000pB1000S4?Q3;Q2tQ3<Q1QQ14fxO1f1O3pB0000pB0129S4@Q3;Q2tQ1MQ1NQ1PQ1QQ14fxO1O2S4AO2pB1000pB1129S4BQ36Q1QQ1OQ14fwO1Q2nO2O2S4CQ38Q1MQ1NQ3qO2Q13Q1NQ1PQ1QQ1OQ14fyO1Q2nO2S4DO2S4EO2pB1000pB1000S4FQ3;Q2tQ3<Q1QQ1OQ14fzO1Q2nO2S4Gf1O3pB0000pB0129S4HQ3;Q2tQ1MQ1NQ1PQ1QQ4GO2S4IO2pB1000pB1129S4JQ1?Q1MQ1NQ1OQ1DfyO1Q33Q3VQ1PQ1QQ14fyO1O2S4KO2O2S4LO2S4MQ13Q4LQ4EO2S4NQ1MQ1NQ3XO2f<Q1MQ1NQ1OQ1Df{O1Q33Q1[f{Q1If{O1O2Q3[O2S4OO2S4PO2S4QQ13Q1OQ1Df|O1Q33Q1[f|Q1If|O1O2Q1PQ1QQ14f|O1O2O2O2S4RQ1PQ1QQ3rO2O2S4SQ1?Q1MQ1NQ1[f}Q1If}O1O2S4TO2S4UQ13Q4TQ1^O2S4VQ1MQ1NQ1[f~Q1If~O1O2S4WO2S4XfAQ1MQ1NQ1[p+01@Q1Ip+01@O1O2S4YO2S4ZQ13Q1[p+01AQ1Ip+01AO1O2S4[Q1^O2S4\Q1?Q1MQ1NQ1Dp+01BO1O2S4]Q13Q1Dp+01BO1Q1PQ1QQ14p+01BO1O2O2S4^Q1MQ1NQ1[p+01CQ1Ip+01CO1O2O2fUQ1MQ1NQ1Dp+01DO1O2S4_Q13Q1Dp+01EO1Q1PQ1QQ14p+01EO1O2O2S4`f=fFO1Q1MQ1NQ1OQ14p+01FO1Q2nO2O2Q13Q1NQ1PQ1QQ1OQ14p+01GO1Q2nO2S4aO2O2pB1000S4bf@fGO1Q1MQ1NQ14p+01GO1O2Q13Q1NQ1PQ1QQ14p+01HO1O2O2pB1000S4cfCfHO1Q4:fFfIO1Q39fIfJO1Q45Q1@Q1@Q3_Q3`O1Q3aQ3`O1g00ojS4dQ1@Q3bQ1@O1f1Q4dQ1@Q4dQ1@Q3sQ1@f2O2S4ef2Q3bQ1@O1O4f2Q3bQ1@O1O4O4Q3cQ1@O1Q3uQ3eQ1@O1Q3fQ1`Q1`Q3gQ3dQ3eQ1@O1Q3fQ1`Q1`Q3gQ3hQ1@Q3jQ3{Q3wO4Q1cO7S4fQ2jQ1`O1Q3uQ3eQ1@O1Q3fQ1`Q1`Q3gg010HS4gQ3eQ1@O1Q3fQ1`Q1`Q3gQ3dQ3eQ1@O1Q3fQ1`Q1`Q3gQ3hQ1@Q3vQ1@Q1TO2S4hg010lS4iQ3jO4Q1cO7O6Q2jQ1`O1Q3uQ3eQ1@O1Q3fQ1`Q1`Q3gQ3dQ3eQ1@O1Q3fQ1`Q1`Q3gQ3hQ1@Q3jQ3{Q4hO4Q1cO7Q2jQ1`O1Q4fO8O8O8Q3mQ3ppB212:pB212;pB212<pB012Ii2J4__x2pB012JQ1@Q1@Q1WQ1<Q1@f2Q1NO3Q2spB1000Q1MQ1Nf3O2S4jQ4jpB1000pB1000pB1000pB112IpB112Jf0Q1Lp+01LO1Q1[p+01LQ1Ip+01LO1O2f;fWf[O5pB212=i2K7__sat74pB212Ki2L7__sat72pB212Li2M7__sat70pB212Mi2N7__sat68pB212Ni2O7__sat66pB212OpB012>pB012?f1f0O2n2001000000121000000pB012@pB012Af1f0O2n2001000000121000000pB012BpB0125f1f0O2n2001000000121000000i2P7__sat65pB212PpB212Oi2Q7__sat67pB212QpB212Ni2R7__sat69pB212RpB212Mi2S7__sat71pB212SpB212Li2T7__sat73pB212TpB212KQ3<Q1QQ14foO1Q44Q46Q47Q48Q37Q3:Q3=Q3>Q49Q4;Q4<Q4=Q4>Q4?Q4@Q4BQ4CQ4FQ4HQ4JQ1?Q4MQ4NQ3;f<Q4QQ4SQ1?Q4UQ4VQ3;fAQ4ZQ4\Q1?Q4]Q4^Q3;fUQ4_Q4`f=fFO1Q4bf@fGO1Q4cfCfHO1Q4:fFfIO1Q39fIfJO1Q45Q3_Q3`O1Q3aQ3`O1Q3bQ1@O1Q3cQ1@O1Q3dQ3eQ1@O1Q3fQ1`Q1`Q3gQ3hQ1@Q3jQ3{Q3lO4Q1cO7Q3mQ3ppB212:pB212;pB212<Q3;f0pB212=pB212KpB212LpB212MpB212NpB212OpB012>pB012?f1f0O2n2001000000121000000pB012@pB012Af1f0O2n2001000000121000000pB012BpB0125f1f0O2n2001000000121000000pB212PpB212OpB212QpB212NpB212RpB212MpB212SpB212LpB212TpB212KO3O4Q1MQ1NQ33Q42Q43O2O2g011SQ1<Q1_Q1`O1Q1afqO1Q1bQ1`Q1cQ1dfqQ2kQ1[fpO1Q2lQ1LfpO1Q15Q17O1O2S4kQ1OQ1IfpO1Q15Q17O1O2S4lQ1OQ1DfpO1Q2mQ1[fpQ1IfpO1O2S4mQ14fpO1O2S4nO2S4oQ1OQ14fpO1Q2nO2S4pO5S4qO2S4rO3S4sO3S4tQ12Q4rQ4qO2g011nS4uQ1@Q1LfpO1Q1@Q1<Q1_Q1`O1Q2iQ1_Q1`O1Q2hf0Q1NO2g012LS4vQ1`frO2S4wg013bS4xQ1`Q1cg0158S4yfrg016NS4zQ1Og017eS4{g019<S4|frO1O1S4}Q15Q17O1O2S4~g01:OS50Q2lf0Q15Q17O1O2O1g01;_S51Q4|frO1O1S52g01=5S53Q4|frO1O1S54g01>LS55Q1Og01?\S56Q4|frO1O1S57g01A3S58Q1XQ1@g01BBS59g01CZS5:frO1O1S5;Q4}O3g01DmS5<Q4|frO1O1S5=O2O2O1S5>Q50Q1OQ5=Q2nO2O1S5?g01FDS5@Q4|frO1O1S5Ag01GYS5BQ4|frO1O1S5Cg01HoS5DQ4|frO1O1S5EO9O2O3n0100000020001Q1bQ1`Q1cQ1dfrQ2kQ1[fqO1Q2lQ1LfqO1Q15Q17O1O2S5FQ1OQ1IfqO1Q15Q17O1O2S5GQ1OQ1DfqO1Q2mQ1[fqQ1IfqO1O2S5HQ14fqO1O2O2S5IQ3DO5O2O3S5JO3pB0121Q4uQ2ig01JES5KQ2iQ1<Q1_Q1`O1Q2iQ1_Q1`O1f0Q4wQ4xQ1`Q1cQ4yfrQ4zQ4~Q50Q5FO1Q52Q54Q5>Q5?Q5AQ5CQ5EO9O2O3n0100000020001Q5JO3pB0127g01JeQ4zQ1OQ4{Q4|fqO1O1S5LQ15Q17O1O2S5MQ50Q4kO1Q51Q4|fqO1O1S5NQ53Q4|fqO1O1S5OQ55Q1OQ56Q4|fqO1O1Q58Q1XQ1@Q59Q5:fqO1O1Q5LO3Q5<Q4|fqO1O1S5PO2O2O1S5QQ50Q1OQ5PQ2nO2O1S5RQ5@Q4|fqO1O1S5SQ5BQ4|fqO1O1S5TQ5DQ4|fqO1O1S5UO9S5Vg01LAS5WQ1BfqO1Q4qO2S5XQ4uQ1@Q1IfpO1Q1@Q1<Q1@Q1Of0Q15Q17O1O2Q5GO3pB0121Q3nQ1@Q4lO2Q1GQ1BfqO1O1S5Yf`O6Q1<Q1@Q1GQ5VO1Q1GQ5XO1O3eg01MYS5ZQ4kQ44Q46Q47Q48Q37Q3:Q3=Q3>Q49Q4;Q4<Q4=Q36Q1QQ14fvO1O2S5[Q38Q1MQ1NQ14fwO1O2Q13Q1NQ4AO2pB1000pB1000S5\Q3;Q2tQ3<Q1QQ14fyO1f1O3pB0000pB0129S5]Q3;Q2tQ1MQ1NQ4KO2pB1000pB1129S5^Q36Q1QQ3qO2S5_Q38Q1MQ1NQ4DO2Q13Q1NQ4IO2pB1000pB1000S5`Q3;Q2tQ3<Q1QQ1OQ14f{O1Q2nO2S5af1O3pB0000pB0129S5bQ3;Q2tQ1MQ1NQ1PQ1QQ5aO2O2pB1000pB1129S5cQ1?Q1MQ1NQ1OQ1DfzO1Q33Q3XQ1PQ1QQ14fzO1O2O2O2S5dO2S5eQ13Q5dQ4IO2S5fQ1?Q1MQ1NQ2lQ1Lf{O1Q15Q17O1O2S5gO2S5hQ13Q5gQ1RO2O2f=Q1MQ1NQ4RO2S5iQ13Q1OQ1Df}O1Q33Q4TQ1PQ1QQ14f}O1O2O2O2Q1PQ1QQ1OQ14f}O1Q2nO2O2O2S5jQ1?Q4XQ13Q4WQ1^O2S5kQ1?Q1MQ1NQ2lQ1Lp+01@O1Q15Q17O1O2S5lO2S5mQ13Q5lQ1RO2O2fBQ1MQ1NQ4[O2S5nQ13Q1[p+01BQ1Ip+01BO1O2Q1^O2S5oQ1?Q1MQ1NQ1Dp+01CO1O2S5pQ13Q1Dp+01CO1Q1PQ1QQ14p+01CO1O2O2S5qQ1?Q1MQ1NQ2lQ1Lp+01DO1Q15Q17O1O2S5rO2S5sQ13Q5rQ1RO2O2fVQ1MQ1NQ1Dp+01EO1O2S5tQ13Q1Dp+01FO1Q1PQ1QQ14p+01FO1O2O2S5uf=fGO1Q1MQ1NQ4aO2Q13Q1NQ1PQ1QQ1OQ14p+01HO1Q2nO2O2O2pB1000S5vf@fHO1Q1MQ1NQ14p+01HO1O2Q13Q1NQ1PQ1QQ14p+01IO1O2O2pB1000S5wfCfIO1Q4:fFfJO1Q39fIfKO1Q45p-0Q1@Q1@Q1@g01NlS5xQ3`g01OLS5yg01P8S5zQ1@g01PaS5{Q1@g01QJS5|Q5|Q5|g01QiS5}O1O1O1S5~O2S60Q5zQ1@Q5{Q1@Q5|Q5}O1O2Q5{Q1@Q5}O2S61O3O3g01RHS62O2Q3_Q3`O1O3Q3aQ3`O1Q4dQ1@Q4ef1Q4dQ1@Q3bQ1@O1f3Q3sQ1@f3O2S63O4O4Q3cQ1@O1Q3uQ3eQ1@O1Q3fQ1`Q1`Q3gQ4gQ3eQ1@O1Q3fQ1`Q1`Q3gQ3dQ3eQ1@O1Q3fQ1`Q1`Q3gQ3hQ1@Q3wQ4iQ3jO4Q1cO7O6S64Q2jQ1`O1Q3uQ3eQ1@O1Q3fQ1`Q1`Q3gg01S4S65Q3eQ1@O1Q3fQ1`Q1`Q3gQ3dQ3eQ1@O1Q3fQ1`Q1`Q3gQ3hQ1@Q3jQ3{Q3vQ1@Q16Q17O1O2S66O4Q1cO7g01SXS67Q3eQ1@O1Q3fQ1`Q1`Q3gf5O6O7Q2jQ1`O1Q3uQ3eQ1@O1Q3fQ1`Q1`Q3gQ3dQ3eQ1@O1Q3fQ1`Q1`Q3gQ3hQ1@Q3yQ1@Q3vQ1@Q1SQ1SQ17O1O1O2S68Q3wO3Q3kg01T<S69Q1@Q3lg01T_S6:Q1:O1O3S6;O4Q1cO7Q2jQ1`O1Q3uQ3eQ1@O1Q3fQ1`Q1`Q3gQ4fQ2jQ1`O1Q3uQ3eQ1@O1Q3fQ1`Q1`Q3gQ3dQ3eQ1@O1Q3fQ1`Q1`Q3gQ3hQ1@Q3jQ3{Q68O4Q1cO7Q2jQ1`O1Q65Q3eQ1@O1Q3fQ1`Q1`Q3gQ3dQ3eQ1@O1Q3fQ1`Q1`Q3gQ3hQ1@Q3jQ3{g01U=S6<Q1@Q3wQ3iQ1@Q15Q17O1O2S6=O3S6>O4Q1cO7S6?Q3dQ3eQ1@O1Q3fQ1`Q1`Q3gQ3hQ1@Q6>Q3kQ6;O4Q1cO7O7O8O8O8O8O8Q3mQ3ppB212:pB212;pB212<pB012IpB012Ji2U4__x3pB012Ui2V4__p1pB012Vp-0Q1@Q1@Q1@Q1<Q1@f0Q1NO3Q2spB1000S6@Q1?Q1MQ1Nf2O2f4O2Q13Q1Of4f2O2Q1RO2Q4jQ1MQ1Nf6O2Q1?Q1MQ1NQ2lf5Q15Q17O1O2S6AO2Q13Q6AQ1RO2O2pB1000pB1000pB1000pB1000pB1000pB112IpB112JpB112UpB112Vf0Q1MQ14p+01MO1Q1VO2S6BQ1Ip+01MO1Q14p+01MO1Q1Lp+01MO1fXfbf^f\f]O9pB212=pB212KpB212LpB212MpB212NpB212OpB012>pB012?f1f0O2n2001000000121000000pB012@pB012Af1f0O2n2001000000121000000pB012BpB0125f1f0O2n2001000000121000000pB212PpB212OpB212QpB212NpB212RpB212MpB212SpB212LpB212TpB212KO2Q1<Q1@Q1JQ5VO1Q1JQ5XO1O3eQ3nQ1@g01U`S6CQ1BfqO1O1O2Q1<Q1@Q6CQ5VO1Q6CQ5XO1O3eQ3nQ1@g01W:S6DQ1BfqO1O1O2Q1<Q1@Q6DQ5VO1Q6DQ5XO1O3eQ4uQ1@Q1IfpO1Q1@Q1<Q1@Q55Q1OQ57Q58Q1XQ1@Q5;f0O3Q5=O2O2O1Q5IO3pB0121Q4uQ1@Q1DfpO1Q1@Q1<Q1@Q55Q1Of0Q58Q1XQ1@Q5;Q1IfqO1O3S6EQ5=O2O2O1Q5IO3pB0121Q4uQ1@Q14fpO1Q1@Q1<Q1@Q55Q1OQ1DfqO1Q58Q6Ef0O2O2O1Q5IO3pB0121Q4uQ1@Q4mQ1@Q1<Q1@Q55Q1OQ1DfqO1Q58f0Q14fqO1O2O2O1Q5IO3pB0121Q4uQ1@Q33Q4mQ1PQ1QQ14fpO1O2O2S6FQ1@Q1<Q1@Q55Q1OQ1DfqO1Q55f0O1O2O1Q1OQ1DfqO1f0O2S6GO3pB0121Q4uQ1@Q6FQ1@Q1<Q1@Q55Q6GO1Q1OQ1DfqO1Q33Q5HQ3@O2O2O3pB0121g01XUS6HQ1OQ1DfpO1Q6FO2Q44Q46Q47Q48Q37Q3:Q3=Q3>Q49Q4;Q4<Q4=Q5[Q5\Q5]Q5^Q5_Q5`Q5bQ5cQ1?Q5eQ5fQ1?Q4QQ13Q4PQ40O2O2f=Q5iQ5jQ1?Q4XQ5kQ1?Q1MQ1NQ1OQ1Dp+01@O1Q33Q4YQ1PQ1QQ14p+01@O1O2O2S6IO2S6JO2Q13Q6JQ40O2O2fBQ5nQ5oQ1?Q5pQ5qQ1?Q1MQ1NQ1OQ1Dp+01DO1Q33Q1[p+01DQ1Ip+01DO1O2Q1PQ1QQ14p+01DO1O2O2S6KO2S6LO2Q13Q6LQ40O2O2fVQ5tQ5uf=fGO1Q5vf@fHO1Q5wfCfIO1Q4:fFfJO1Q39fIfKO1Q45p-0Q1@Q1@Q1@Q1@Q1@Q1@Q5xQ3`Q5yQ5zQ1@Q5{Q1@Q5|Q5|Q5|Q5~O1O1S6MO1O2S6NQ5zQ1@Q5{Q1@Q6MO2S6OQ61O3O3Q62O2Q3_Q3`O1O3Q3aQ3`O1Q4dQ1@Q4dQ1@Q4dQ1@Q3bQ1@O1f4Q3sQ1@f6O2S6PO4f2Q4dQ1@Q3sQ1@f5O2f6Q3bQ1@O1O4S6QO4f1Q63O4Q3cQ1@O1Q3uQ3eQ1@O1Q3fQ1`Q1`Q3gQ3dQ3eQ1@O1Q3fQ1`Q1`Q3gQ3hQ1@Q3vQ1@Q16Q16Q1SQ17O1O1O1O2S6RQ3{Q69Q1@Q3lQ6:Q1UO1O3O4Q1cO7S6SQ2jQ1`O1Q3uQ3eQ1@O1Q3fQ1`Q1`Q3gQ3dQ3eQ1@O1Q3fQ1`Q1`Q3gQ3hQ1@Q3yQ1@Q3wg01YhS6TQ1@Q66Q3vQ1@Q1SQ17O1O2S6UO3O3S6VQ3kQ6RO4Q1cO7Q2jQ1`O1Q3uQ3eQ1@O1Q3fQ1`Q1`Q3gQ3dQ3eQ1@O1Q3fQ1`Q1`Q3gQ3hQ1@Q3jQ3{Q6VO4Q1cO7S6WQ2jQ1`O1Q3uQ3eQ1@O1Q3fQ1`Q1`Q3gQ4gQ3eQ1@O1Q3fQ1`Q1`Q3gQ3dQ3eQ1@O1Q3fQ1`Q1`Q3gQ3hQ1@Q3vQ1@Q16Q1SQ16Q17O1O1S6XO1O2S6YQ4iQ3jO4Q1cO7O6S6ZQ2jQ1`O1Q3uQ3eQ1@O1Q3fQ1`Q1`Q3gQ65Q3eQ1@O1Q3fQ1`Q1`Q3gQ3dQ3eQ1@O1Q3fQ1`Q1`Q3gQ3hQ1@Q3jQ3{Q3vQ1@Q18O2O4Q1cO7Q67Q3eQ1@O1Q3fQ1`Q1`Q3gf8O6S6[O7Q2jQ1`O1Q3uQ3eQ1@O1Q3fQ1`Q1`Q3gQ3dQ3eQ1@O1Q3fQ1`Q1`Q3gQ3hQ1@Q3jQ3{Q6YO4Q1cO7S6\Q2jQ1`O1Q65Q3eQ1@O1Q3fQ1`Q1`Q3gQ6WQ3dQ3eQ1@O1Q3fQ1`Q1`Q3gQ3hQ1@Q6VQ3kQ69Q1@Q3lQ6:Q1]O1O3S6]O4Q1cO7O7O8O8O8O8O8O8Q3mQ3ppB212:pB212;pB212<pB012IpB012JpB012Ui2W4__x4pB012Wi2X4__x5pB012Xi2Y4__x6pB012YpB012Vp-0Q1@Q1@Q1@Q1@Q1@Q1@Q1Mf5Q3}O2Q13Q1Of1Q33f2f3O2S6^O2f6O2Q1MQ1NQ1Of2Q33f3f4O2O2O2Q1<Q1@f7Q1NO3Q2spB1000S6_Q1?Q1MQ1Nf7O2S6`f:O2Q1MQ1Nf9O2Q1?Q1MQ1NQ1Of6Q33f7f8O2S6aO2S6bO2Q13Q6bQ40O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB112IpB112JpB112UpB112WpB112XpB112YpB112Vf0Q6BQ1PQ1QQ1OQ14p+01MO1Q2nO2O2S6cQ1Lp+01MO1Q14p+01MO1Q1PQ1QQ14p+01MO1O2S6dQ1[p+01MQ1Ip+01MO1O2S6eQ1Dp+01MO1fNf>f?fXfbf\O=pB212=pB212KpB212LpB212MpB212NpB212OpB012>pB012?f1f0O2n2001000010121000000pB012@pB012Af1f0O2n2001000010121000000pB012BpB0125f1f0O2n2001000010121000000pB212PpB212OpB212QpB212NpB212RpB212MpB212SpB212LpB212TpB212KO2Q55Q6FO1Q6HQ6FQ44Q46Q47Q48Q37Q3:Q3=Q3>Q49Q4;Q4<Q4=Q5[Q5\Q5]Q5^Q5_Q5`Q5bQ5cQ1?Q5eQ5fQ1?Q1MQ1NQ4OO2Q13Q4OQ40O2O2f=Q5iQ5jQ1?Q4XQ5kQ1?Q1MQ1NQ6IO2Q13Q6IQ40O2O2fBQ5nQ5oQ1?Q5pQ5qQ1?Q1MQ1NQ6KO2Q13Q6KQ40O2O2fVQ5tQ5uf=fGO1Q5vf@fHO1Q5wfCfIO1Q4:fFfJO1Q39fIfKO1Q45p-0Q1@Q1@Q1@Q1@Q1@Q1@Q5xQ3`Q5yQ5zQ1@Q6NQ5zQ1@Q6OQ5zQ1@Q60Q61O3O3O3Q62O2Q3_Q3`O1O3Q3aQ3`O1Q4dQ1@Q4dQ1@Q4dQ1@Q3bQ1@O1f6Q6PO4f2Q6QO4f1Q4dQ1@Q3sQ1@f4O2f3Q3bQ1@O1O4O4Q3cQ1@O1Q3uQ3eQ1@O1Q3fQ1`Q1`Q3gQ3dQ3eQ1@O1Q3fQ1`Q1`Q3gQ3hQ1@Q3jQ3{Q6TQ1@Q3wQ66O3S6fO4Q1cO7S6gQ2jQ1`O1Q3uQ3eQ1@O1Q3fQ1`Q1`Q3gQ6SQ2jQ1`O1Q3uQ3eQ1@O1Q3fQ1`Q1`Q3gQ3dQ3eQ1@O1Q3fQ1`Q1`Q3gQ3hQ1@Q3yQ1@Q3vQ1@Q6XO2S6hQ6fO3Q3kQ6RO4Q1cO7Q2jQ1`O1Q3uQ3eQ1@O1Q3fQ1`Q1`Q3gQ6ZQ2jQ1`O1Q3uQ3eQ1@O1Q3fQ1`Q1`Q3gQ3dQ3eQ1@O1Q3fQ1`Q1`Q3gQ3hQ1@Q3jQ3{Q6hO4Q1cO7Q2jQ1`O1Q3uQ3eQ1@O1Q3fQ1`Q1`Q3gQ65Q3eQ1@O1Q3fQ1`Q1`Q3gQ3dQ3eQ1@O1Q3fQ1`Q1`Q3gQ3hQ1@Q3jQ3{Q6UO4Q1cO7Q6[O7Q2jQ1`O1Q3uQ3eQ1@O1Q3fQ1`Q1`Q3gQ6\Q2jQ1`O1Q65Q3eQ1@O1Q3fQ1`Q1`Q3gQ6gQ3dQ3eQ1@O1Q3fQ1`Q1`Q3gQ3hQ1@Q6fQ3kQ6]O4Q1cO7O7O8O8O8O8O8O8O8Q3mQ3ppB212:pB212;pB212<pB012IpB012JpB012UpB012WpB012XpB012YpB012Vp-0Q1@Q1@Q1@Q1@Q1@Q1@Q1MQ1NQ33f0f1O2O2Q1Mf6Q3}O2Q13Q1Of5Q6^O2f7O2Q6_Q6`Q1?Q6`f;O2Q1MQ1Nf:O2Q1?Q1MQ1NQ6aO2Q13Q6aQ40O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112IpB112JpB112UpB112WpB112XpB112YpB112Vf0Q6BQ6cQ1Lp+01MO1Q1Dp+01MO1Q14p+01MO1Q6dQ6efLfNf>fXf7fbf\O>pB212=pB212KpB212LpB212MpB212NpB212OpB012>pB012?f1f0O2n2001000010121000000pB012@pB012Af1f0O2n2001000010121000000pB012BpB0125f1f0O2n2001000010121000000pB212PpB212OpB212QpB212NpB212RpB212MpB212SpB212LpB212TpB212KO2O6Q4ng01ZKQ4mQ14fpO1Q44Q46Q47Q48Q37Q3:Q3=Q3>Q49Q4;Q4<Q4=Q5[Q5\Q5]Q5^Q5_Q5`Q5bQ5cQ1?Q5eQ5fQ1MQ1NQ14f{O1O2f=Q5iQ5jQ1?Q4XQ5kQ1MQ1NQ14p+01@O1O2fBQ5nQ5oQ1?Q5pQ5qQ1MQ1NQ14p+01DO1O2fVQ5tQ5uf=fGO1Q5vf@fHO1Q5wfCfIO1Q4:fFfJO1Q39fIfKO1Q45p-0Q1@Q3_Q3`O1Q3aQ3`O1Q3tQ3cQ1@O1Q3uQ3eQ1@O1Q3fQ1`Q1`Q3gQ65Q3eQ1@O1Q3fQ1`Q1`Q3gQ4fQ67Q3eQ1@O1Q3fQ1`Q1`Q3gf3O6O7S6iQ2jQ1`O1Q4fO8Q3mQ3ppB212:pB212;pB212<pB012IpB012Vp-0Q1@Q1?Q1Wf1O2S6jQ1MQ1Nf1O2S6kpB1000pB112IpB112Vf0Q6BQ14p+01MO1fbO3pB212=pB212KpB212LpB212MpB212NpB212OpB012>pB012?f1f0O2n2001000000121000000pB012@pB012Af1f0O2n2001000000121000000pB012BpB0125f1f0O2n2001000000121000000pB212PpB212OpB212QpB212NpB212RpB212MpB212SpB212LpB212TpB212KO3S6lO6Q1<Q1@Q55Q1OQ1DfpO1Q58Q4mQ14fpO1O2O2O1Q4oO3eQ1XQ1@Q1YQ1ZfqO1O1Q1IfpO1O3f5O6Q1EQ1BfqO1O1S6mfdO6Q1AQ1BfqO1O1fhO6Q5Yf`O6Q1<Q1@Q1AQ5VO1Q1AQ5XO1O3eQ4uQ1@Q14fpO1Q1@Q1<Q1@Q50Q1Of0Q2nO2O1Q3DO3pB0121Q5ZQ4pQ44Q46Q47Q48Q37Q3:Q3=Q3>Q49Q4;Q4<Q4=Q5[Q5\Q5]Q5^Q5_Q5`Q5bQ5cQ1?Q5eQ5fQ1?Q1MQ1NQ5aO2S6nQ13Q5aQ1RO2O2f=Q5iQ5jQ1?Q4XQ5kQ1?Q1MQ1NQ1OQ14p+01@O1Q2nO2S6oO2S6pQ13Q6oQ1RO2O2fBQ5nQ5oQ1?Q5pQ5qQ1?Q1MQ1NQ1OQ14p+01DO1Q2nO2S6qO2S6rQ13Q6qQ1RO2O2fVQ5tQ5uf=fGO1Q5vf@fHO1Q5wfCfIO1Q4:fFfJO1Q39fIfKO1Q45p-0Q1@Q3_Q3`O1Q3aQ3`O1Q3tQ3cQ1@O1Q3uQ3eQ1@O1Q3fQ1`Q1`Q3gQ6iQ2jQ1`O1Q3uQ3eQ1@O1Q3fQ1`Q1`Q3gQ3xQ2jQ1`O1Q65Q3eQ1@O1Q3fQ1`Q1`Q3gQ3dQ3eQ1@O1Q3fQ1`Q1`Q3gQ3hQ1@Q3jQ3{Q3zO4Q1cO7S6sQ3dQ3eQ1@O1Q3fQ1`Q1`Q3gQ3hQ1@Q3zQ3kQ6;O4Q1cO7O7O8O8Q3mQ3ppB212:pB212;pB212<pB012IpB012Vp-0Q1@Q6jQ13f1Q1;O2S6tQ1?Q1MQ1NQ1Of2Q2nO2S6uO2S6vQ13Q6uQ1RO2O2pB1000pB1000pB112IpB112Vf0Q6BQ14p+01MO1fbp+01JO4S6wpB212=pB212KpB212LpB212MpB212NpB212OpB012>pB012?f1f0O2n2001000000121000000pB012@pB012Af1f0O2n2001000000121000000pB012BpB0125f1f0O2n2001000000121000000pB212PpB212OpB212QpB212NpB212RpB212MpB212SpB212LpB212TpB212KO2Q6mfdO6Q1<Q1@Q1EQ5VO1Q1EQ5XO1O3eQ3nQ1@g01[4S6xQ1BfqO1O1O2Q1<Q1@Q6xQ5VO1Q6xQ5XO1O3eQ3nQ1@g01\MS6yQ1BfqO1O1O2Q1<Q1@Q6yQ5VO1Q6yQ5XO1O3eQ3nQ1@g01]gS6zQ1BfqO1O1O2Q1<Q1@Q6zQ5VO1Q6zQ5XO1O3eO;Q1<g01_AS6{Q5VQ5XO3Q3nQ10frO2Q1<Q10frfrO3Q1<Q10fsfsO3Q1<Q6{Q4zQ1OQ4{Q4|ftO1O1S6|Q15Q17O1O2Q50Q2lQ1LfsO1Q15Q17O1O2S6}O1Q51Q4|ftO1O1Q53Q4|ftO1O1Q55Q1OQ56Q4|ftO1O1Q58Q1XQ1@Q59Q5:ftO1O1Q6|O3Q5<Q4|ftO1O1S6~O2O2O1Q50Q1OQ6~Q2nO2O1Q5@Q4|ftO1O1Q5BQ4|ftO1O1Q5DQ4|ftO1O1O9Q5WQ1BftO1Q2kQ1[fsO1Q6}Q1OQ1IfsO1Q15Q17O1O2Q1OQ1DfsO1Q2mQ3LQ14fsO1O2O2Q3FO5O2O3g01`XS70g01a6S71Q4yfuQ4zg01bJS72Q4{Q4|fuO1O1S73Q15Q17O1O2Q50g01biS74g01cHS75ftO1Q15Q17O1O2S76O1Q51Q4|fuO1O1Q53Q4|fuO1O1Q55Q72Q56Q4|fuO1O1Q58Q1XQ1@Q59Q5:fuO1O1Q73O3Q5<Q4|fuO1O1S77O2O2O1Q50Q72Q77Q2nO2O1Q5@Q4|fuO1O1Q5BQ4|fuO1O1Q5DQ4|fuO1O1O9S78O2S79Q79Q4yfuQ5WQ4|fuO1g01dfS7:g01fAS7;ftO1Q76Q72g01g]S7<ftO1Q15Q17O1O2Q72g01i;S7=ftO1g01jYS7>Q7;ftQ7<ftO1O2g01k;S7?ftO1O2O2Q72Q7?ftO1Q2nO2O5O2S7@O2Q2xQ6{Q71i2Z1rpB112ZQ71Q6{Q71pB112Zf0Q4zQ72Q4{Q4|fvO1O1S7AQ15Q17O1O2Q50Q74Q75fuO1Q15Q17O1O2O1Q51Q4|fvO1O1S7BQ53Q4|fvO1O1S7CQ55Q72Q56Q4|fvO1O1S7DQ58Q1XQ1@Q59Q5:fvO1O1Q7AO3Q5<Q4|fvO1O1S7EO2S7FO2O1Q50Q72Q7EQ2nO2O1Q5@Q4|fvO1O1S7GQ5BQ4|fvO1O1S7HQ5DQ4|fvO1O1S7IO9O1i2[1fpB012[Q4yfuO1Q4yfuO1Q3nQ6{Q71pB112ZQ4yfuO1O2O6Q2xQ6{Q71Q4yfuO1Q78Q7@f0O6O6pB012BpB0125f0O1pB2125f0O1pB2125Q1<Q71Q4yfqQ5VO2Q4rO3S7JeQ7JQ3nQ1`Q1cO2Q1<Q1`Q1cQ1cO3S7KQ3np-1Q1`O2Q1<p-1Q1`Q1`O3S7LQ7LQ7KQ1<Q71Q4yfvQ4zQ1OQ7AQ15Q17O1O2Q50Q2lQ1LfuO1Q15Q17O1O2S7MO1Q7BQ7CQ55Q1OQ7DQ7FO2O1Q50Q1OQ7EQ2nO2O1Q7GQ7HQ7IO9O2Q1dfvQ2kQ1[fuO1Q7MQ1OQ1IfuO1Q15Q17O1O2Q1OQ1DfuO1Q2mQ3PQ14fuO1O2O2Q1OQ14fuO1Q2nO2O5O2O3Q70Q1_Q1`O1Q4xQ1`Q1cQ4yfwQ4zQ72Q4{Q4|fwO1O1S7NQ15Q17O1O2Q50Q74Q75fvO1Q15Q17O1O2S7OO1Q51Q4|fwO1O1Q53Q4|fwO1O1Q55Q72Q56Q4|fwO1O1Q58Q1XQ1@Q59Q5:fwO1O1Q7NO3Q5<Q4|fwO1O1S7PO2O2O1Q50Q72Q7PQ2nO2O1Q5@Q4|fwO1O1Q5BQ4|fwO1O1Q5DQ4|fwO1O1O9O2S7QO3S7RQ7RQ4xQ1`Q1cQ1dfwQ7:Q7;fvO1Q7OQ72Q7<fvO1Q15Q17O1O2Q72Q7=fvO1Q7>Q7;fvQ7<fvO1O2Q7?fvO1O2O2Q72Q7?fvO1Q2nO2O5O2S7SO3Q2xQ71Q1_Q1`O1i2\1wpB112\S7TQ1_Q1`O1Q7Tf0Q4yfxQ4zQ72Q4{Q4|fxO1O1S7UQ15Q17O1O2Q50Q74Q75fwO1Q15Q17O1O2O1Q51Q4|fxO1O1Q53Q4|fxO1O1Q55Q72Q56Q4|fxO1O1Q58Q1XQ1@Q59Q5:fxO1O1Q7UO3Q5<Q4|fxO1O1S7VO2O2O1Q50Q72Q7VQ2nO2O1Q5@Q4|fxO1O1Q5BQ4|fxO1O1Q5DQ4|fxO1O1O9O2O1pB012[Q4xQ1`Q1cO2S7WQ7WQ3nQ7TQ7WO2O6Q2xQ71Q1_Q1`O1Q7WQ7QQ7Sf0O6O6pB012ApB012BpB0125f0O1pB2125f0O1pB2125f0O1pB2125Q2hQ1LfpO1Q1NO2S7Xg01lYQ1<Q2iQ7XQ5KO3Q2wQ1<Q1@Q1LfqO1Q1NO3O1pB1000Q2wQ1<Q1@Q1LfpO1Q1NO3O1Q1<Q2iQ2hQ1LfqO1Q1NO2Q5KO3pB1000g01m4Q1LfpO1Q1NO2f<O4O6Q1JQ1BfqO1O1f\O6Q1<Q1_Q1`O1Q2iQ1_Q1`O1Q2hg01mUQ4|fqO1O1S7YQ1NO2Q4vQ1`fqO2Q4xQ1`Q1cQ4yfqQ4zQ5MQ50Q2lQ7YQ15Q17O1O2O1Q5NQ5OQ5QQ5RQ5SQ5TQ5UO9O2O3n0100000020001Q4sO3eQ4teg01nlfqfpQ4qfnQ3ng020GS7ZQ1[fpO1O2Q1<Q7ZQ1[Q4qO1Q1[fpO1O3eQ44Q46Q47Q48Q37Q3:Q3=Q3>Q49Q4;Q4<Q4=Q5[Q5\Q5]Q5^Q5_Q5`Q5bQ5cQ1?Q5eQ5fQ1MQ1NQ1OQ1If{O1Q15Q17O1O2S7[O2f=Q5iQ5jQ1?Q4XQ5kQ1MQ1NQ1OQ1Ip+01@O1Q15Q17O1O2S7\O2fBQ5nQ5oQ1?Q5pQ5qQ1MQ1NQ1OQ1Ip+01DO1Q15Q17O1O2S7]O2fVQ5tQ5uf=fGO1Q5vf@fHO1Q5wfCfIO1Q4:fFfJO1Q39fIfKO1Q45Q1@Q3_Q3`O1Q3aQ3`O1Q3tQ3cQ1@O1Q3uQ3eQ1@O1Q3fQ1`Q1`Q3gQ4fQ2jQ1`O1Q3dQ3eQ1@O1Q3fQ1`Q1`Q3gQ3hQ1@Q3jQ3{Q3yQ1@Q3wQ6=O3S7^O4Q1cO7O8Q3mQ3ppB212:pB212;pB212<pB012IQ1@Q1WQ1MQ1NQ1Of1Q15Q17O1O2S7_O2pB1000pB112If0Q1Ip+01MO1f]O2pB212=pB212KpB212LpB212MpB212NpB212OpB012>pB012?f1f0O2n2001000000121000000pB012@pB012Af1f0O2n2001000000121000000pB012BpB0125f1f0O2n2001000000121000000pB212PpB212OpB212QpB212NpB212RpB212MpB212SpB212LpB212TpB212KQ1MQ1NQ1IQ4qO1S7`O2eQ44Q46Q47Q48Q37Q3:Q3=Q3>Q49Q4;Q4<Q4=Q5[Q5\Q5]Q5^Q5_Q5`Q5bQ5cQ1?Q5eQ5fQ5hf=Q5iQ5jQ1?Q4XQ5kQ5mfBQ5nQ5oQ1?Q5pQ5qQ5sfVQ5tQ5uf=fGO1Q5vf@fHO1Q5wfCfIO1Q4:fFfJO1Q39fIfKO1Q45Q1@Q3_Q3`O1Q3aQ3`O1Q3tQ3cQ1@O1Q3uQ3eQ1@O1Q3fQ1`Q1`Q3gQ64Q2jQ1`O1Q3uQ3eQ1@O1Q3fQ1`Q1`Q3gQ4fQ2jQ1`O1Q6?O8O8Q3mQ3ppB212:pB212;pB212<pB012IQ1@Q6@Q6kQ1MQ1NQ2lf2Q15Q17O1O2S7aO2pB1000pB1000pB112If0Q1Lp+01MO1fXf\O3pB212=pB212KpB212LpB212MpB212NpB212OpB012>pB012?f1f0O2n2001000000121000000pB012@pB012Af1f0O2n2001000000121000000pB012BpB0125f1f0O2n2001000000121000000pB212PpB212OpB212QpB212NpB212RpB212MpB212SpB212LpB212TpB212KQ1MQ1NQ1LQ4qO1S7bO2eQ44Q46Q47Q48Q37Q3:Q3=Q3>Q49Q4;Q4<Q4=Q5[Q5\Q5]Q5^Q5_Q5`Q5bQ5cQ1?Q5eQ5fQ13Q1OQ7[Q5gO2Q1RO2f=Q5iQ5jQ1?Q4XQ5kQ13Q1OQ7\Q5lO2Q1RO2fBQ5nQ5oQ1?Q5pQ5qQ13Q1OQ7]Q5rO2Q1RO2fVQ5tQ5uf=fGO1Q5vf@fHO1Q5wfCfIO1Q4:fFfJO1Q39fIfKO1Q45Q1@Q1@Q3_Q3`O1Q3aQ3`O1Q4dQ1@Q4ef1Q3bQ1@O1O4Q3cQ1@O1Q3uQ3eQ1@O1Q3fQ1`Q1`Q3gQ3dQ3eQ1@O1Q3fQ1`Q1`Q3gQ3hQ1@Q3yQ1@Q3wQ66O3Q3kQ6;O4Q1cO7Q2jQ1`O1Q3dQ3eQ1@O1Q3fQ1`Q1`Q3gQ3hQ1@Q3yQ1@Q7^Q6<Q1@Q66Q6=O3O3Q3kQ6;O4Q1cO7O8Q3mQ3ppB212:pB212;pB212<pB012IpB012JQ1@Q1@Q13Q1Of0f1O2Q1RO2Q13Q1OQ7_Q7aO2Q1RO2pB1000pB112IpB112Jf0Q1Lp+01MO1Q1Ip+01MO1f^O3pB212=pB212KpB212LpB212MpB212NpB212OpB012>pB012?f1f0O2n2001000000121000000pB012@pB012Af1f0O2n2001000000121000000pB012BpB0125f1f0O2n2001000000121000000pB212PpB212OpB212QpB212NpB212RpB212MpB212SpB212LpB212TpB212KQ13Q1OQ7`Q7bO2Q1RO2eQ44Q46Q47Q48Q37Q3:Q3=Q3>Q49Q4;Q4<Q4=Q5[Q5\Q5]Q5^Q5_Q5`Q5bQ5cQ1?Q5eQ5fQ1?Q6nQ1MQ5aQ1VO2O2f=Q5iQ5jQ1?Q4XQ5kQ1?Q6pQ1MQ6oQ1VO2O2fBQ5nQ5oQ1?Q5pQ5qQ1?Q6rQ1MQ6qQ1VO2O2fVQ5tQ5uf=fGO1Q5vf@fHO1Q5wfCfIO1Q4:fFfJO1Q39fIfKO1Q45p-0Q1@Q3_Q3`O1Q3aQ3`O1Q3tQ3cQ1@O1Q3uQ3eQ1@O1Q3fQ1`Q1`Q3gQ6iQ2jQ1`O1Q3uQ3eQ1@O1Q3fQ1`Q1`Q3gQ3xQ2jQ1`O1Q65Q3eQ1@O1Q3fQ1`Q1`Q3gQ6sQ3|O7O8O8Q3mQ3ppB212:pB212;pB212<pB012IpB012Vp-0Q1@Q6jQ6tQ1?Q6vQ1MQ6uQ1VO2O2pB1000pB1000pB112IpB112VQ6wpB212=pB212KpB212LpB212MpB212NpB212OpB012>pB012?f1f0O2n2001000000121000000pB012@pB012Af1f0O2n2001000000121000000pB012BpB0125f1f0O2n2001000000121000000pB212PpB212OpB212QpB212NpB212RpB212MpB212SpB212LpB212TpB212KQ1?Q1MQ1NQ14Q4qO1S7cO2Q1MQ7cQ1VO2O2eQ4uQ1@Q6FQ1@Q1?Q1MQ1NQ6GO2Q13Q6GQ1PQ1QQ3DO2O2O2pB0121f3Q4nQ6lO6Q1?Q1MQ1NQ1DQ4qO1S7dO2Q13Q7dQ1PQ1QQ7cO2O2O2eO:O4i2]3HxppB212]i2^3H64pB212^i2_3H39pB212_i2`3HpbpB212`i2a3HxrpB012ai2b2HxpB012bf1f0O2n2001000010121000000i2c1apB212cfff0O6pB0125f0O1pB2125pB0122pB0126f0O1i2d1nn10212712Z0102111241112df^O1i2e2b0pB212epB212Zi2f3Hv0pB212fi2g3Hn0pB212gi2h3HnvpB212hpB212hi2i3HhrpB212ipB212ii2j3HbrpB212ji2k2HipB012kpB012if1f0O2n2001000000121000000pB0125pB012jf1f0O2n2011000000121000000pB0125pB012hf1f0O2n2011000000121000000pB0125pB012ff1f0O2n2011000000121000000pB0125pB012gf1f0O2n2011000000121000000pB0125i2l2HvpB012lf1f0O2n2011000000121000000pB0125i2m2HnpB012mf1f0O2n2011000000121000000pB0125i2n3HbtpB012nf1f0O2n2011000000121000000pB0125i2o2HhpB012of1f0O2n2011000000121000000pB2125pB0122i2p3HltpB012pi2q2HbpB012qpB0128pB0127pB012\o").
Qed.

Lemma needbits_go_sim : forall f k w b b' n,
  brel w b -> n <= 32 -> n <= RB.br_bits b + 8 * Z.of_nat k ->
  RI.inf_nb_go f n b = RI.NBOk b' ->
  IA.NEEDBITS_k k n w = IS.ARun tt (wbr w b') /\ brel (wbr w b') b'
  /\ n <= RB.br_bits b' /\ RB.br_in b' = RB.br_in b
  /\ RB.br_next b' + RB.br_have b' = RB.br_next b + RB.br_have b.
Proof.
  induction f as [|f IH]; intros k w b b' n Hb Hn32 Hk Hf; cbn [RI.inf_nb_go] in Hf;
    pose proof Hb as (_ & Hbt & _).
  - destruct (Z.ltb_spec (RB.br_bits b) n) as [L|L]; [discriminate|].
    injection Hf as <-. rewrite (wbr_id w b Hb).
    split; [|split; [exact Hb|split; [exact L|split; reflexivity]]].
    destruct k as [|k]; [reflexivity|].
    rewrite needbits_k_S, Hbt, (proj2 (Z.ltb_ge _ _) L). reflexivity.
  - destruct (Z.ltb_spec (RB.br_bits b) n) as [L|L].
    + destruct (RB.br_pullbyte b) as [b1|] eqn:Hp; [|discriminate].
      destruct k as [|k]; [lia|].
      destruct (pullbyte_sim w b b1 Hb ltac:(lia) Hp) as [Hpw Hb1].
      pose proof (RB.br_pullbyte_step b b1 Hp) as (Hv1 & Hn1 & Hbt1 & Hin1).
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
  brel w b -> 0 <= n <= 32 -> RI.inf_nb n b = RI.NBOk b' ->
  IA.NEEDBITS n w = IS.ARun tt (wbr w b') /\ brel (wbr w b') b'
  /\ n <= RB.br_bits b' /\ RB.br_in b' = RB.br_in b
  /\ RB.br_next b' + RB.br_have b' = RB.br_next b + RB.br_have b.
Proof.
  intros w b b' n Hb Hn Hf. unfold RI.inf_nb in Hf. unfold IA.NEEDBITS.
  pose proof Hb as (_ & Hbt & _ & _ & _ & _ & _ & Hbr & _). rewrite Hbt in Hbr.
  exact (needbits_go_sim _ 8 w b b' n Hb ltac:(lia) ltac:(lia) Hf).
Qed.

Lemma bits_sim : forall w b n,
  brel w b -> 0 <= n <= 32 -> IA.BITS n w = IS.ARun (RB.br_bits_of n b) w.
Proof.
  intros w b n Hb Hn. pose proof Hb as (Hh & _).
  unfold IA.BITS, IS.gr. rewrite Hh, (bitsv_eq _ _ Hn). reflexivity.
Qed.

Lemma hold_sim : forall w b, brel w b -> IA.HOLD w = IS.ARun (RB.br_hold b) w.
Proof. intros w b Hb. pose proof Hb as (Hh & _). unfold IA.HOLD, IS.gr. rewrite Hh. reflexivity. Qed.

Lemma dropbits_sim : forall w b n,
  brel w b -> 0 <= n <= RB.br_bits b ->
  IA.DROPBITS n w = IS.ARun tt (wbr w (RB.br_dropbits n b)) /\ brel (wbr w (RB.br_dropbits n b)) (RB.br_dropbits n b).
Proof.
  ltac2:(KReplay.run1 (kr_t_IBits ()) [] "p%1p%2p%3p%4p'2g0000S10g001Hg00:nS11g002`S12f2f1O2g00:SS13g00F`S14g00G<S15f1O2S16Q14f1g004SS17f2O1O2O2f1Q12f4f3O2Q13g007VS18Q11g00;LS19g00<gS1:f5O1O1S1;g00>>S1<f4O1O3Q13Q18Q11g00?YS1=Q1:f5O1O1S1>Q17f4O1O3Q13Q18Q11g00A4S1?Q1:f5O1O1S1@g00BOS1Af4O1O3Q13Q18Q11g00CjS1BQ1:f5O1O1S1Cg00EES1Df4O1O3Q13Q14Q15Q1@O2Q13Q14Q15Q1CO2Q13g0047S1Eg00GZS1FQ1@Q1CO2g00H7S1Gg005nS1Hg006LS1Ig0071S1JO1O1S1KQ1HQ1IQ1IQ1IQ1IQ1IQ1JO1O1S1LO1O1O1S1MO1S1NO2S1OO2Q13Q13Q14Q15Q1>O2Q14Q1>Q1Hg00HTS1PQ1PQ1PQ1LO1O1O1O1S1QO2O2Q13Q13Q14Q15Q1;O2Q1EQ1;Q1GQ1KQ1>O2O2O2Q11Q14Q15f0O2S1RQ13Q18Q11g00I9S1SQ11g00JJS1Tg00KfS1Uf7O1O1f1O3g00M=S1Vf6f1O2S1WO3Q13Q14Q15Q1WO2Q1EQ1WQ1HQ1IQ1IQ1IQ1MO1O1O1O1S1XO2O2O2pB1000i201ipB1120O2O2O2O2O2O2O2O2Q13Q18g00NVS1Yg00OlS1ZO1g021_S1[f4f6O2g00QiS1\Q1Zg00SCS1]g00ScS1^f6g023<S1_f4f5O2S1`O2S1aO3O3Q12Q1aQ1`O2O2f0Q18Q11Q19Q1:f7O1O1Q1<f6O1O3Q13Q18Q11Q1=Q1:f8O1O1S1bQ17f7O1O3Q13Q18Q11Q1?Q1:f8O1O1S1cQ1Af7O1O3Q13Q18Q11Q1BQ1:f8O1O1S1dQ1Df7O1O3Q13Q14Q15Q1cO2Q13Q14Q15Q1dO2Q13Q1EQ1FQ1cQ1dO2Q1OO2Q13Q13Q14Q15Q1bO2Q14Q1bQ1QO2O2Q13Q13Q14Q15Q19Q1:f8O1O1S1eO2Q1EQ1eQ1GQ1KQ1bO2O2O2Q11Q1RQ13Q18Q11Q1SQ11Q1TQ1Uf:O1O1f1O3Q1Vf9f1O2S1fO3Q13Q14Q15Q1fO2Q1EQ1fQ1XO2O2O2pB1000pB1120O2O2O2O2O2O2O2O2Q13Q18Q11Q1=Q1:f9O1O1S1gQ17f8O1O3Q13Q18Q11Q1?Q1:f9O1O1S1hQ1Af8O1O3Q13Q18Q11Q1BQ1:f9O1O1S1iQ1Df8O1O3Q13Q14Q15Q1hO2Q13Q14Q15Q1iO2Q13Q1EQ1FQ1hQ1iO2Q1OO2Q13Q13Q14Q15Q1gO2Q14Q1gQ1QO2O2Q13Q13Q14Q15Q19Q1:f9O1O1S1jO2Q1EQ1jQ1GQ1KQ1gO2O2O2Q11Q1RQ13Q18Q11Q1SQ11Q1TQ1Uf;O1O1f1O3Q1Vf:f1O2S1kO3Q13Q14Q15Q1kO2Q1EQ1kQ1XO2O2O2pB1000pB1120O2O2O2O2O2O2O2Q13Q18Q1YQ1ZO1Q1[f8f:O2Q1\Q1ZQ1]Q1^f:Q1_f8f9O2S1lO2S1mO3O3Q12Q1mQ1lO2O2f0Q18Q11Q1=Q1:f;O1O1Q17f:O1O3Q13Q18Q11Q1?Q1:f<O1O1S1nQ1Af;O1O3Q13Q18Q11Q1BQ1:f<O1O1S1oQ1Df;O1O3Q13Q14Q15Q1nO2Q13Q14Q15Q1oO2Q13Q1EQ1FQ1nQ1oO2Q1OO2Q13Q13Q14Q15Q1=Q1:f<O1O1S1pO2Q14Q1pQ1QO2O2Q13Q13Q14Q15Q19Q1:f<O1O1S1qO2Q1EQ1qQ1GQ1KQ1pO2O2O2Q11Q1RQ13Q18Q11Q1SQ11Q1TQ1Uf>O1O1f1O3Q1Vf=f1O2S1rO3Q13Q14Q15Q1rO2Q1EQ1rQ1XO2O2O2pB1000pB1120O2O2O2O2O2O2O2Q13Q18Q11Q1?Q1:f=O1O1S1sQ1Af<O1O3Q13Q18Q11Q1BQ1:f=O1O1S1tQ1Df<O1O3Q13Q14Q15Q1sO2Q13Q14Q15Q1tO2Q13Q1EQ1FQ1sQ1tO2Q1OO2Q13Q13Q14Q15Q1=Q1:f=O1O1S1uO2Q14Q1uQ1QO2O2Q13Q13Q14Q15Q19Q1:f=O1O1S1vO2Q1EQ1vQ1GQ1KQ1uO2O2O2Q11Q1RQ13Q18Q11Q1SQ11Q1TQ1Uf?O1O1f1O3Q1Vf>f1O2S1wO3Q13Q14Q15Q1wO2Q1EQ1wQ1XO2O2O2pB1000pB1120O2O2O2O2O2O2Q13Q18Q1YQ1ZO1Q1[f<f>O2Q1\Q1ZQ1]Q1^f>Q1_f<f=O2S1xO2S1yO3O3Q12Q1yQ1xO2O2f0Q18Q11Q1?Q1:f?O1O1Q1Af>O1O3Q13Q18Q11Q1BQ1:f@O1O1S1zQ1Df?O1O3Q13Q14Q15Q1?Q1:f@O1O1S1{O2Q13Q14Q15Q1zO2Q13Q1EQ1FQ1{Q1zO2Q1OO2Q13Q13Q14Q15Q1=Q1:f@O1O1S1|O2Q14Q1|Q1QO2O2Q13Q13Q14Q15Q19Q1:f@O1O1S1}O2Q1EQ1}Q1GQ1KQ1|O2O2O2Q11Q1RQ13Q18Q11Q1SQ11Q1TQ1UfBO1O1f1O3Q1VfAf1O2S1~O3Q13Q14Q15Q1~O2Q1EQ1~Q1XO2O2O2pB1000pB1120O2O2O2O2O2O2Q13Q18Q11Q1BQ1:fAO1O1S20Q1Df@O1O3Q13Q14Q15Q1?Q1:fAO1O1S21O2Q13Q14Q15Q20O2Q13Q1EQ1FQ21Q20O2Q1OO2Q13Q13Q14Q15Q1=Q1:fAO1O1S22O2Q14Q22Q1QO2O2Q13Q13Q14Q15Q19Q1:fAO1O1S23O2Q1EQ23Q1GQ1KQ22O2O2O2Q11Q1RQ13Q18Q11Q1SQ11Q1TQ1UfCO1O1f1O3Q1VfBf1O2S24O3Q13Q14Q15Q24O2Q1EQ24Q1XO2O2O2pB1000pB1120O2O2O2O2O2Q13Q18Q1YQ1ZO1Q1[f@fBO2Q1\Q1ZQ1]Q1^fBQ1_f@fAO2S25O2S26O3O3Q12Q26Q25O2O2f0Q18Q11Q1BQ1:fCO1O1Q1DfBO1O3Q13Q14Q15Q1?Q1:fDO1O1S27O2Q13Q14Q15Q1BQ1:fDO1O1S28O2Q13Q1EQ1FQ27Q28O2Q1OO2Q13Q13Q14Q15Q1=Q1:fDO1O1S29O2Q14Q29Q1QO2O2Q13Q13Q14Q15Q19Q1:fDO1O1S2:O2Q1EQ2:Q1GQ1KQ29O2O2O2Q11Q1RQ13Q18Q11Q1SQ11Q1TQ1UfFO1O1f1O3Q1VfEf1O2S2;O3Q13Q14Q15Q2;O2Q1EQ2;Q1XO2O2O2pB1000pB1120O2O2O2O2O2Q13Q14Q15Q1?Q1:fEO1O1S2<O2Q13Q14Q15Q1BQ1:fEO1O1S2=O2Q13Q1EQ1FQ2<Q2=O2Q1OO2Q13Q13Q14Q15Q1=Q1:fEO1O1S2>O2Q14Q2>Q1QO2O2Q13Q13Q14Q15Q19Q1:fEO1O1S2?O2Q1EQ2?Q1GQ1KQ2>O2O2O2Q11Q1RQ13Q18Q11Q1SQ11Q1TQ1UfGO1O1f1O3Q1VfFf1O2S2@O3Q13Q14Q15Q2@O2Q1EQ2@Q1XO2O2O2pB1000pB1120O2O2O2O2Q13Q18Q1YQ1ZO1Q1[fDfFO2Q1\Q1ZQ1]Q1^fFQ1_fDfEO2S2AO2S2BO3O3Q12Q2BQ2AO2O2f0Q14Q15Q1?Q1:fGO1O1O2Q13Q14Q15Q1BQ1:fHO1O1S2CO2Q13Q1EQ1FQ1?Q1:fHO1O1Q2CO2Q1OO2Q13Q13Q14Q15Q1=Q1:fHO1O1S2DO2Q14Q2DQ1QO2O2Q13Q13Q14Q15Q19Q1:fHO1O1S2EO2Q1EQ2EQ1GQ1KQ2DO2O2O2Q11Q1RQ13Q18Q11Q1SQ11Q1TQ1UfJO1O1f1O3Q1VfIf1O2S2FO3Q13Q14Q15Q2FO2Q1EQ2FQ1XO2O2O2pB1000pB1120O2O2O2O2Q13Q14Q15Q1BQ1:fIO1O1S2GO2Q13Q1EQ1FQ1?Q1:fIO1O1Q2GO2Q1OO2Q13Q13Q14Q15Q1=Q1:fIO1O1S2HO2Q14Q2HQ1QO2O2Q13Q13Q14Q15Q19Q1:fIO1O1S2IO2Q1EQ2IQ1GQ1KQ2HO2O2O2Q11Q1RQ13Q18Q11Q1SQ11Q1TQ1UfKO1O1f1O3Q1VfJf1O2S2JO3Q13Q14Q15Q2JO2Q1EQ2JQ1XO2O2O2pB1000pB1120O2O2O2Q13Q18Q1YQ1ZO1Q1[fHfJO2Q1\Q1ZQ1]Q1^fJQ1_fHfIO2S2KO2S2LO3O3Q12Q2LQ2KO2O2f0Q14Q15Q1BQ1:fKO1O1O2Q13Q1EQ1FQ1?Q1:fLO1O1Q1BQ1:fLO1O1O2Q1OO2Q13Q13Q14Q15Q1=Q1:fLO1O1S2MO2Q14Q2MQ1QO2O2Q13Q13Q14Q15Q19Q1:fLO1O1S2NO2Q1EQ2NQ1GQ1KQ2MO2O2O2Q11Q1RQ13Q18Q11Q1SQ11Q1TQ1UfNO1O1f1O3Q1VfMf1O2S2OO3Q13Q14Q15Q2OO2Q1EQ2OQ1XO2O2O2pB1000pB1120O2O2O2Q13Q1EQ1FQ1?Q1:fMO1O1Q1BQ1:fMO1O1O2Q1OO2Q13Q13Q14Q15Q1=Q1:fMO1O1S2PO2Q14Q2PQ1QO2O2Q13Q13Q14Q15Q19Q1:fMO1O1S2QO2Q1EQ2QQ1GQ1KQ2PO2O2O2Q11Q1RQ13Q18Q11Q1SQ11Q1TQ1UfOO1O1f1O3Q1VfNf1O2S2RO3Q13Q14Q15Q2RO2Q1EQ2RQ1XO2O2O2pB1000pB1120O2O2Q13Q18Q1YQ1ZO1Q1[fLfNO2Q1\Q1ZQ1]Q1^fNQ1_fLfMO2S2SO2S2TO3O3Q12Q2TQ2SO2O2f0Q1EQ1FQ1?Q1:fOO1O1Q1BQ1:fOO1O1O2Q1OO2Q13Q13Q14Q15Q1=Q1:fPO1O1S2UO2Q14Q2UQ1QO2O2Q13Q13Q14Q15Q19Q1:fPO1O1S2VO2Q1EQ2VQ1GQ1KQ2UO2O2O2Q11Q1RQ13Q18Q11Q1SQ11Q1TQ1UfRO1O1f1O3Q1VfQf1O2S2WO3Q13Q14Q15Q2WO2Q1EQ2WQ1XO2O2O2pB1000pB1120O2O2Q13Q13Q14Q15Q1=Q1:fQO1O1S2XO2Q14Q2XQ1QO2O2Q13Q13Q14Q15Q19Q1:fQO1O1S2YO2Q1EQ2YQ1GQ1KQ2XO2O2O2Q11Q1RQ13Q18Q11Q1SQ11Q1TQ1UfSO1O1f1O3Q1VfRf1O2S2ZO3Q13Q14Q15Q2ZO2Q1EQ2ZQ1XO2O2O2pB1000pB1120O2Q13Q18Q1YQ1ZO1Q1[fPfRO2Q1\Q1ZQ1]Q1^fRQ1_fPfQO2S2[O2S2\O3O3Q12Q2\Q2[O2O2f0Q13Q14Q15Q1=Q1:fSO1O1S2]O2Q14Q2]Q1QO2O2Q13Q13Q14Q15Q19Q1:fTO1O1S2^O2Q1EQ2^Q1GQ1KQ1=Q1:fTO1O1O2O2O2Q11Q1RQ13Q18Q11Q1SQ11Q1TQ1UfVO1O1f1O3Q1VfUf1O2S2_O3Q13Q14Q15Q2_O2Q1EQ2_Q1XO2O2O2pB1000pB1120O2Q13Q13Q14Q15Q19Q1:fUO1O1S2`O2Q1EQ2`Q1GQ1KQ1=Q1:fUO1O1O2O2O2Q11Q1RQ13Q18Q11Q1SQ11Q1TQ1UfWO1O1f1O3Q1VfVf1O2S2aO3Q13Q14Q15Q2aO2Q1EQ2aQ1XO2O2O2pB1000pB1120Q13Q18Q1YQ1ZO1Q1[fTfVO2Q1\Q1ZQ1]Q1^fVQ1_fTfUO2S2bO2S2cO3O3Q12Q2cQ2bO2O2f0Q13Q14Q15Q19Q1:fWO1O1S2dO2Q1EQ2dQ1GQ1KQ1=Q1:fWO1O1O2O2O2Q11Q1RQ13Q18Q11Q1SQ11Q1TQ1UfZO1O1f1O3Q1VfYf1O2S2eO3Q13Q14Q15Q2eO2Q1EQ2eQ1XO2O2O2pB1000pB1120g00U9S2fQ11Q1=Q1:fYO1O1Q11Q13Q1RQ14f0Q1QO2O2S2gi211zpB0121f5Q17fXO1fMO6Q13Q14Q15Q17fXO1O2Q14Q17fXO1Q1QO2O2Q2fQ11Q1=Q1:fZO1O1Q11Q13Q14Q15Q19Q1:f[O1O1S2hO2Q1EQ2hQ1GQ1Kf0O2O2O2pB0121f2Q17fYO1fNO6Q13Q14Q15Q19Q1:fZO1O1S2iO2Q1EQ2iQ1GQ1KQ17fYO1O2O2O2Q2fQ11Q2hQ11Q13Q1RQ1Ef0Q1GQ1KQ17f[O1O2O2O2pB0121f0Q1<fZO1fSO6Q13Q14Q15Q1<fZO1O2Q1EQ1<fZO1Q1GQ1KQ17fZO1O2O2O2Q2fQ11Q1?Q1:f\O1O1Q11Q1EQ1Ff0Q1BQ1:f]O1O1S2jO2Q1OO2pB0121f<Q1Af[O1fLO6Q1EQ1FQ1Af[O1Q1BQ1:f\O1O1O2Q1OO2Q2fQ11Q2jQ11Q1EQ1FQ1Af]O1f0O2Q1OO2pB0121f0Q1Df\O1fIO6Q1EQ1FQ1Af\O1Q1Df\O1O2Q1OO2Q2fQ11Q1?Q1:f^O1O1Q11Q1RpB0121S2kfFQ1Af]O1fNO6Q14Q15Q1Af]O1O2Q2fQ11Q1BQ1:f_O1O1Q2kfCQ1Df^O1fKO6Q14Q15Q1Df^O1O2g011SQ18Q1YQ1ZO1Q1[f^f`O2Q1\Q1ZQ1]Q1^f`Q1_f^f_O2S2lO2S2mO3O3S2nQ12Q2mQ2lO2g01Jeg024[S2og0265S2pg019<S2qf`O1g027OS2rg01?\S2sQ2qf`O1O1f^O2S2tO2S2ug01:OS2vg00YQS2wg01DmS2xQ2qf`O1O1f^O2O1S2yO2S2zg01LAS2{Q1:f`O1Q2lO2S2|g011nS2}Q11g027oS2~Q2uO1Q11Q18Q11f0Q1?Q2{Q1:faO1Q1_f_f`O2O2S30O1O3pB0121S31Q2}Q11Q2~Q2qf`O1O1S32Q31fPQ18Q11Q32Q1?Q2|O1O3eQ2~g029KQ2qf`O1Q2tO2S33O1g02:jQ2qf`O1Q2tO2O6Q2~g02<OQ2uQ2yO2S34O1g02=nQ2uQ2yO2O6Q2}Q11g02?SS35Q2uO1Q11Q18Q11f0Q1BQ30O1O3pB0121S36Q2}Q11Q35Q2qf`O1O1S37Q36fLQ18Q11Q37Q1BQ2|O1O3eQ35Q33O1g02@oQ2qf`O1Q2tO2O6Q35Q34O1g02BTQ2uQ2yO2O6Q2}Q11g02D9S38Q2uO1Q11Q18Q11f0g01U`S39Q30O1O3pB0121S3:Q2}Q11Q38Q2qf`O1O1S3;Q3:g00i?S3<Q11Q39Q1:f`O1O1O2Q18Q11Q3;Q39Q2|O1O3eQ38Q33O1g02ETQ2qf`O1Q2tO2O6Q38Q34O1g02G8Q2uQ2yO2O6Q2}Q11g02H\S3=Q2uO1Q11Q18Q11f0g01W:S3>Q30O1O3pB0121S3?Q2}Q11Q3=Q2qf`O1O1S3@Q3?Q3<Q11Q3>Q1:f`O1O1O2Q18Q11Q3@Q3>Q2|O1O3eQ3=Q33O1g02J8Q2qf`O1Q2tO2O6Q3=Q34O1g02K]Q2uQ2yO2O6Q2}Q11g02MBS3AQ2uO1Q11Q18Q11f0Q19Q30O1O3pB0121S3BQ2}Q11Q2tQ3BQ2}Q11Q1<f_O1Q11Q18Q11Q2rf0f_O2Q2rQ1<f`O1f_O2O3pB0121Q3<Q11Q2rQ1<f_O1f^O2O2Q19Q1:f`O1O1fXO6Q18Q11Q2tQ19Q2|O1O3eQ3AQ33O1g02N^Q2qf`O1Q2tO2O6Q3AQ34O1g02PCQ2uQ2yO2O6Q2}Q11Q2yQ11Q18Q11f0Q1=Q30O1O3pB0121Q2}Q11Q17f_O1Q11Q18Q11Q2vQ2wf0f_O2O1Q2wQ17f`O1f_O2O3pB0121g01MYQ2wQ17f_O1f^O2g00`4S3CQ1KQ1NO2S3DQ1EQ15Q1KO2S3EQ14Q15Q1NO2Q1EQ15Q1OO2pB1000pB1000S3FQ14Q15Q1KO2S3Gg00ZkS3Hg00`\S3IQ1KQ1Nf1O3pB0000i222HapB0122S3JQ3GQ3HQ14Q15Q1OO2pB1000pB1122S3KQ3CQ1KQ17faO1O2S3LQ3EQ14Q15Q17fbO1O2Q1EQ15Q1GQ1KQ17fcO1O2S3MO2pB1000pB1000S3NQ3GQ3HQ3IQ1KQ17fdO1f1O3pB0000pB0122S3OQ3GQ3HQ14Q15Q1GQ1KQ17fdO1O2O2pB1000pB1122S3PQ13Q14Q15Q1<fcO1O2S3QQ1EQ1<fcO1Q3MO2S3RQ13Q14Q15Q2wQ17fdO1fcO2S3SO2S3TQ1EQ3SQ1OO2O2f8Q14Q15Q1<feO1O2S3UQ1EQ1<ffO1Q1GQ1KQ17ffO1O2O2S3VQ11Q11g01Nlg00a`S3Wg01OLg01P8S3XQ11g01PaS3YQ11g01QJS3ZQ3ZQ3Zg01QiS3[O1O1S3\O1O2Q3XQ11Q3YQ11Q3\O2Q3YQ11Q3[O2O3O3g01RHO2g00a@S3]Q3WO1O3S3^g00bLS3_Q3WO1g00ojQ11g00kDS3`Q11f2O2f1g00blQ11O1O4S3ag00cJS3bQ11O1g00kbS3cg00dLS3dQ11O1g00e7S3eQ1ZQ1Zg00eVS3fg01S4S3gQ3dQ11O1Q3eQ1ZQ1ZQ3fg00chS3hQ3dQ11O1Q3eQ1ZQ1ZQ3fg00f6S3iQ11g00faS3jQ11Q15O2S3kg00mLS3lg00lFS3mQ11Q1JO2S3nO4Q1]O7S3oQ3hQ3dQ11O1Q3eQ1ZQ1ZQ3fQ3iQ11Q3nQ3lQ3jQ11Q1QO2S3pO4Q1]O7O7S3qg00WWS3rQ1ZO1Q3cQ3dQ11O1Q3eQ1ZQ1ZQ3fQ3gQ3dQ11O1Q3eQ1ZQ1ZQ3fQ3hQ3dQ11O1Q3eQ1ZQ1ZQ3fQ3iQ11Q3kQ3lQ3mQ11Q1IQ1JO1O2S3sO4Q1]O7Q3hQ3dQ11O1Q3eQ1ZQ1ZQ3fQ3iQ11Q3sQ3lQ3nO4Q1]O7O7S3tQ3rQ1ZO1Q3gQ3dQ11O1Q3eQ1ZQ1ZQ3fQ3hQ3dQ11O1Q3eQ1ZQ1ZQ3fQ3iQ11Q3kQ3lg01U=Q11Q3nQ3sO3S3uO4Q1]O7S3vQ3hQ3dQ11O1Q3eQ1ZQ1ZQ3fQ3iQ11Q3ug00gDS3wg01T<Q11Q3jQ11Q1KO2g01T_Q1MO1O3S3xO4Q1]O7O7O8O8g00gkQ3dQ11O1Q3fO2S3yg00hMf0f2Q3<g00W7S3zg00iYS3{O2Q18Q3zg00j9f0f2O2Q3{O3dg00jeQ11Q15f1O3O4S3|i234__ffpB2123i248__varmappB2124i255__witpB2125i264__x1pB0126i274__x2pB0127Q11Q11Q2gQ13Q14Q15f2O2Q14f2f1O2O2S3}Q13Q14Q15Q2wf2f3O2S3~O2S40Q1EQ3~Q1OO2O2pB1000pB1000pB1126pB1127f0fgQ17fhO1f?feO4S41i287__arithpB2128i292H0pB0129i2:1HpB012:f1f0O2n2001000000121000000i2;6__sat1pB212;i2<6__sat2pB212<i2=6__sat3pB212=i2>6__sat4pB212>O2Q1=Q1:f`O1O1fTO6Q18Q11Q2yQ1=Q2|O1O3eg02QhQ34O1g02SDQ2uQ2yO2O6Q2}Q11g02TiS42Q2uO1Q11Q18Q11f0g01[4S43Q30O1O3pB0121S44Q2}Q11Q42Q2qf`O1O1S45Q44Q3<Q11Q43Q1:f`O1O1O2Q18Q11Q45Q43Q2|O1O3eQ42Q33O1g02VCQ2qf`O1Q2tO2O6Q42Q34O1g02WfQ2uQ2yO2O6Q2}Q11g02YIS46Q2uO1Q11Q18Q11f0g01\MS47Q30O1O3pB0121S48Q2}Q11Q46Q2qf`O1O1S49Q48Q3<Q11Q47Q1:f`O1O1O2Q18Q11Q49Q47Q2|O1O3eQ46Q33O1g02ZdQ2qf`O1Q2tO2O6Q46Q34O1g02\HQ2uQ2yO2O6Q2}Q11g02]lS4:Q2uO1Q11Q18Q11f0g01]gS4;Q30O1O3pB0121S4<Q2}Q11Q4:Q2qf`O1O1S4=Q4<Q3<Q11Q4;Q1:f`O1O1O2Q18Q11Q4=Q4;Q2|O1O3eQ4:Q33O1g02_GQ2qf`O1Q2tO2O6Q4:Q34O1g02`kQ2uQ2yO2O6O;Q18g01_AS4>Q2zQ2|O3Q3<Q10faO2Q18Q10fafaO3Q18Q10fbfbO3Q18Q4>Q2oQ2pQ2qfcO1Q2rQ2sQ2qfcO1O1faO2O2Q2vQ2wQ2xQ2qfcO1O1faO2O1O2Q2{Q1:fcO1Q1_fafbO2O2O3g01`XS4?g01a6S4@g0158S4AfdQ2oQ2pQ2qfdO1g02bOS4BQ2sQ2qfdO1O1fbO2O2Q2vg01biS4CQ2xQ2qfdO1O1fbO2O1O2S4DO2S4EQ4EQ4AfdQ2{Q2qfdO1g02c1S4FfbfcO2O2S4GO2g00\[S4HQ4>Q4@i2?1rpB112?Q4@Q4>Q4@pB112?f0Q2oQ2pQ2qfeO1Q4BQ2sQ2qfeO1O1S4IfcO2O2Q2vQ4CQ2xQ2qfeO1O1S4JfcO2O1O2O1i2@1fpB012@Q4AfdO1Q4AfdO1Q3<Q4>Q4@pB112?Q4AfdO1O2O6Q4HQ4>Q4@Q4AfdO1Q4DQ4Gf0O6O6pB0129pB012:f0O1pB212:f0O1pB212:Q18Q4@Q4Af`Q2zO2Q2mO3S4KeQ4KQ3<Q1ZQ1]O2Q18Q1ZQ1]Q1]O3S4LQ3<p-1Q1ZO2Q18p-1Q1ZQ1ZO3S4MQ4MQ4LQ18Q4@Q4AfeQ2oQ2pQ2qfeO1Q2rQ4IfcO2O2Q2vQ2wQ4JfcO2O1O2O2Q1^feQ1_fcfdO2O2O3Q4?Q1YQ1ZO1g013bS4NQ1ZQ1]Q4AffQ2oQ2pQ2qffO1Q4BQ2sQ2qffO1O1fdO2O2Q2vQ4CQ2xQ2qffO1O1fdO2O1O2O2S4OO3S4PQ4PQ4NQ1ZQ1]Q1^ffQ4FfdfeO2O2S4QO3Q4HQ4@Q1YQ1ZO1i2A1wpB112AS4RQ1YQ1ZO1Q4Rf0Q4AfgQ2oQ2pQ2qfgO1Q4BQ2sQ2qfgO1O1feO2O2Q2vQ4CQ2xQ2qfgO1O1feO2O1O2O2O1pB012@Q4NQ1ZQ1]O2S4SQ4SQ3<Q4RQ4SO2O6Q4HQ4@Q1YQ1ZO1Q4SQ4OQ4Qf0O6O6i2B2H1pB012BpB0129pB012:f0O1pB212:f0O1pB212:f0O1pB212:Q2neg01nlf`f_Q2lf]Q3<g020GS4TQ1Vf_O1O2Q18Q4TQ1VQ2lO1Q1Vf_O1O3eQ3DQ3FQ3JQ3KQ3LQ3NQ3OQ3PQ13Q3QQ3RQ14Q15Q1AfdO1O2f8Q3UQ3VQ11Q3]Q3WO1Q3_Q3WO1Q3`Q11f1O2Q3bQ11O1Q3cQ3dQ11O1Q3eQ1ZQ1ZQ3fQ3oQ3rQ1ZO1Q3oO8Q3yQ3|pB2123pB2124pB2125pB0126S4UQ11Q1RQ16pB1000pB1126S4Vf0Q1AfhO1f:O2pB2128pB0129pB012:f1f0O2n2001000000121000000pB212;pB212<pB212=pB212>Q14Q15Q1AQ2lO1S4WO2eQ3DQ3FQ3JQ3KQ3LQ3NQ3OQ3PQ13Q3QQ3RQ14Q15Q1DfdO1O2f8Q3UQ3VQ4UQ4Vf0Q1DfhO1f9O2pB2128pB0129pB012:f1f0O2n2001000000121000000pB212;pB212<pB212=pB212>Q14Q15Q1DQ2lO1S4XO2eQ3DQ3FQ3JQ3KQ3LQ3NQ3OQ3PQ13Q3QQ3RQ1EQ1FQ1AfdO1Q1DfdO1O2Q1OO2f8Q3UQ3VQ11Q11Q3]Q3WO1Q3_Q3WO1Q3aQ3bQ11O1Q3cQ3dQ11O1Q3eQ1ZQ1ZQ3fQ3hQ3dQ11O1Q3eQ1ZQ1ZQ3fQ3iQ11g00liQ11Q3nQ3sO3Q3wQ3xO4Q1]O7S4YQ3rQ1ZO1Q4YO8Q3yQ3|pB2123pB2124pB2125pB0126pB0127Q11Q11Q1EQ1Ff0f1O2Q1OO2Q1EQ1Ff1f2O2Q1OO2pB1000pB1126pB1127f0Q1DfhO1Q1AfhO1f;O3pB2128pB0129pB012:f1f0O2n2001000000121000000pB212;pB212<pB212=pB212>Q1EQ1FQ4WQ4XO2Q1OO2eQ3DQ3FQ3JQ3KQ3LQ3NQ3OQ3PQ13Q3QQ3RQ13Q3TQ14Q3SQ1QO2O2f8Q3UQ3VQ11Q11Q3^Q3_Q3WO1Q3aQ3bQ11O1Q3cQ3dQ11O1Q3eQ1ZQ1ZQ3fQ3qQ3rQ1ZO1Q3cQ3dQ11O1Q3eQ1ZQ1ZQ3fQ3tQ3rQ1ZO1Q3gQ3dQ11O1Q3eQ1ZQ1ZQ3fQ3vQ3hQ3dQ11O1Q3eQ1ZQ1ZQ3fQ3iQ11Q3uQ3lQ3pO4Q1]O7O7O8O8Q3yQ3|pB2123pB2124pB2125pB0126pB0127Q11Q11Q2gQ3}Q13Q40Q14Q3~Q1QO2O2pB1000pB1000pB1126pB1127Q41pB2128pB0129pB012:f1f0O2n2001000000121000000pB212;pB212<pB212=pB212>Q13Q14Q15Q17Q2lO1S4ZO2Q14Q4ZQ1QO2O2eg02dSQ1<f_O1Q17f_O1f^Q3DQ3FQ3JQ3KQ3LQ3NQ3OQ3PQ13Q3QQ3RQ13Q14Q15fcO2Q14fcQ17fdO1O2O2f8Q3UQ3VQ11Q11Q3]Q3WO1Q3_Q3WO1Q3aQ3bQ11O1Q3cQ3dQ11O1Q3eQ1ZQ1ZQ3fQ3gQ3dQ11O1Q3eQ1ZQ1ZQ3fQ3oQ3hQ3dQ11O1Q3eQ1ZQ1ZQ3fQ3iQ11Q3nQ3lQ3sO4Q1]O7O7S4[Q3rQ1ZO1Q4[O8Q3yQ3|pB2123pB2124pB2125pB0126pB0127Q11Q11Q13Q1RQ14f0f1O2O2Q13Q16Q14f1f2O2O2pB1000pB1126pB1127f0Q17fhO1fgfeO3pB2128pB0129pB012:f1f0O2n2001000000121000000pB212;pB212<pB212=pB212>f4O5Q13Q14Q15Q1<Q2lO1S4\O2Q1EQ4\Q1GQ1KQ4ZO2O2O2eO:O4i2C3Hv0pB212Ci2D3Hn0pB212Di2E3HnvpB212EpB212Ei2F3HhrpB212FpB212Fi2G3HbrpB212Gi2H2_HpB012HpB012Ff1f0O2n2001000000121000000pB012:pB012Gf1f0O2n2011000000121000000pB012:pB012Ef1f0O2n2011000000121000000pB012:pB012Cf1f0O2n2011000000121000000pB012:pB012Df1f0O2n2011000000121000000pB012:i2I2HvpB012If1f0O2n2011000000121000000pB012:i2J3HnxpB012Jf1f0O2n2011000000121000000pB012:i2K3HbtpB012Kf1f0O2n2011000000121000000pB012:i2L2HhpB012Lf1f0O2n2011000000121000000pB212:i2M2HnpB012Mi2N2HbpB012Ni2O1npB012Oi2P1bpB012PpB012Ao").
Qed.

Lemma initbits_sim : forall w b,
  brel w b -> IA.INITBITS w = IS.ARun tt (wbr w (RB.br_initbits b)) /\ brel (wbr w (RB.br_initbits b)) (RB.br_initbits b).
Proof.
  intros w b Hb.
  pose proof Hb as (Hh & Hbt & Hnx & Hv & Hn0 & Hv0 & Hnv & _).
  rewrite Hnx, Hv in Hnv. rewrite Hnx in Hn0. rewrite Hv in Hv0.
  split.
  - unfold IA.INITBITS, IS.ur. f_equal. unfold wbr. f_equal.
    apply iregs_ext; autorewrite with s5ir_bits s5ir_hold; setbr_cbn;
      try reflexivity; try assumption.
  - apply (brel_wbr w b _ Hb); setbr_cbn; try reflexivity; lia.
Qed.

Lemma bytebits_sim : forall w b,
  brel w b -> IA.BYTEBITS w = IS.ARun tt (wbr w (RB.br_bytebits b)) /\ brel (wbr w (RB.br_bytebits b)) (RB.br_bytebits b).
Proof.
  intros w b Hb.
  pose proof Hb as (_ & Hbt & _ & _ & _ & _ & _ & Hbr & _). rewrite Hbt in Hbr.
  assert (Hk : 0 <= Z.land (RB.br_bits b) 7 <= RB.br_bits b).
  { change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8.
    pose proof (Z.mod_pos_bound (RB.br_bits b) 8 ltac:(lia)).
    pose proof (Z.mod_le (RB.br_bits b) 8 ltac:(lia) ltac:(lia)). lia. }
  destruct (dropbits_sim w b _ Hb Hk) as [E Hb'].
  unfold RB.br_bytebits. split; [|exact Hb'].
  rewrite <- E. unfold IA.BYTEBITS, IA.DROPBITS, IS.ur. cbv zeta. rewrite Hbt. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The two-level decode                                                      *)
(* ------------------------------------------------------------------------- *)

(** The common loop: S5's [DECODE_k] against [gfetch], when every index the accumulator can
    form selects an entry S5 packs as RT's and that needs at most 15 bits. *)
Lemma decode_k_sim : forall p sidx sneed t ridx cb s,
  (forall hold, 0 <= hold ->
     IS.code_at s p (sidx hold) = RBa.code_enc (t (ridx hold))
     /\ sneed (RBa.code_enc (t (ridx hold))) = cb (t (ridx hold)) /\ cb (t (ridx hold)) <= 15) ->
  forall f k w b h b',
  brel w b -> IS.w_s w = s -> 16 <= RB.br_bits b + 8 * Z.of_nat k ->
  gfetch f ridx t cb b = RI.FetchOk h b' ->
  IA.DECODE_k k p sidx sneed w = IS.ARun (RBa.code_enc h) (wbr w b') /\ brel (wbr w b') b'
  /\ RB.br_in b' = RB.br_in b /\ RB.br_next b' + RB.br_have b' = RB.br_next b + RB.br_have b
  /\ h = t (ridx (RB.br_hold b')) /\ cb h <= RB.br_bits b'.
Proof.
  intros p sidx sneed t ridx cb s Ht f.
  induction f as [|f IH]; intros k w b h b' Hb Hs Hk Hf; cbn [gfetch] in Hf; [discriminate|].
  pose proof Hb as (Hh & Hbt & _ & _ & _ & _ & _ & Hbr & Hhr & _).
  rewrite Hbt in Hbr, Hhr. rewrite Hh in Hhr.
  destruct (Ht (RB.br_hold b) (proj1 Hhr)) as (Ec & En & E15).
  destruct (Z.leb_spec (cb (t (ridx (RB.br_hold b)))) (RB.br_bits b)) as [L|L].
  - injection Hf as <- <-.
    rewrite (wbr_id w b Hb).
    split; [|split; [exact Hb|split; [reflexivity|split; [reflexivity|split; [reflexivity|exact L]]]]].
    destruct k as [|k].
    + rewrite decode_k_O, Hh, Hs, Ec. reflexivity.
    + rewrite decode_k_S, Hh, Hs, Ec, En, Hbt, (proj2 (Z.leb_le _ _) L). reflexivity.
  - destruct (RB.br_pullbyte b) as [b1|] eqn:Hp; [|discriminate].
    destruct k as [|k]; [lia|].
    destruct (pullbyte_sim w b b1 Hb ltac:(lia) Hp) as [Hpw Hb1].
    pose proof (RB.br_pullbyte_step b b1 Hp) as (Hv1 & Hn1 & Hbt1 & Hin1).
    destruct (IH k (wbr w b1) b1 h b' Hb1 (eq_trans (wbr_s w b1) Hs) ltac:(lia) Hf)
      as (E & Hb' & Hin' & Hsum & Eh & Lc).
    rewrite wbr_wbr in E, Hb'.
    split; [|split; [exact Hb'|split; [congruence|split; [lia|split; assumption]]]].
    rewrite decode_k_S, Hh, Hs, Ec, En, Hbt, (proj2 (Z.leb_gt _ _) L), (abind_ARun _ _ _ _ _ Hpw).
    exact E.
Qed.

(** Root lookup ([inflate.c:1036-1040]).  S5 returns the packed entry, RT the record. *)
Lemma decode1_sim : forall w b b' p g root k h,
  brel w b -> tview (IS.code_at (IS.w_s w) p) g root k ->
  RI.inf_fetch g root b = RI.FetchOk h b' ->
  IA.DECODE1 p root w = IS.ARun (RBa.code_enc h) (wbr w b') /\ brel (wbr w b') b'
  /\ RB.br_in b' = RB.br_in b /\ RB.br_next b' + RB.br_have b' = RB.br_next b + RB.br_have b
  /\ (exists x, 0 <= x < 2 ^ root /\ x = RB.br_bits_of root b' /\ h = g x)
  /\ RBa.c_bits h <= RB.br_bits b'.
Proof.
  intros w b b' p g root k h Hb Htv Hf.
  destruct Htv as [Hroot Htv].
  unfold RI.inf_fetch in Hf. rewrite fetch_gfetch in Hf.
  unfold IA.DECODE1.
  pose proof Hb as (_ & Hbt & _ & _ & _ & _ & _ & Hbr & _). rewrite Hbt in Hbr.
  match goal with |- IA.DECODE_k _ _ ?si ?sn _ = _ /\ _ =>
    match type of Hf with gfetch _ ?ri _ ?c _ = _ =>
      assert (Ht : forall hold, 0 <= hold ->
                IS.code_at (IS.w_s w) p (si hold) = RBa.code_enc (g (ri hold))
                /\ sn (RBa.code_enc (g (ri hold))) = c (g (ri hold)) /\ c (g (ri hold)) <= 15);
      [| pose proof (decode_k_sim p si sn g ri c (IS.w_s w) Ht) as Hd]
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
  exists (RB.br_bits_of root b'). split; [|split; [reflexivity|exact Eh]].
  unfold RB.br_bits_of. apply land_mask_range. lia.
Qed.

(** Sub-table lookup ([inflate.c:1043-1047]), from a root entry [g x] that is a link. *)
Lemma decode2_sim : forall w b b' p g root k x h,
  brel w b -> tview (IS.code_at (IS.w_s w) p) g root k ->
  0 <= x < 2 ^ root -> tsub k (RBa.c_op (g x)) = true -> RBa.c_bits (g x) <= RB.br_bits b ->
  RI.inf_fetch2 g (g x) b = RI.FetchOk h b' ->
  IA.DECODE2 p (RBa.code_enc (g x)) w = IS.ARun (RBa.code_enc h) (wbr w b') /\ brel (wbr w b') b'
  /\ RB.br_in b' = RB.br_in b /\ RB.br_next b' + RB.br_have b' = RB.br_next b + RB.br_have b
  /\ (exists y, 0 <= y < 2 ^ RBa.c_op (g x) /\ h = g (RBa.c_val (g x) + y))
  /\ RBa.c_bits (g x) + RBa.c_bits h <= RB.br_bits b'.
Proof.
  intros w b b' p g root k x h Hb Htv Hx Hsub _ Hf.
  destruct Htv as [Hroot Htv].
  destruct (Htv x Hx) as (Ef & Hr & _ & _ & Hs).
  pose proof Hr as Hr'. unfold code_rng in Hr'.
  rewrite Ef, (enc_op _ Hr) in Hs.
  destruct (Hs Hsub) as (Eb & Hop1 & Hop15 & Hy).
  rewrite (enc_bits _ Hr) in Eb. rewrite (enc_val _ Hr) in Hy.
  cbv zeta in Hy.
  unfold RI.inf_fetch2 in Hf. rewrite fetch2_gfetch in Hf.
  unfold IA.DECODE2.
  pose proof Hb as (_ & Hbt & _ & _ & _ & _ & _ & Hbr & _). rewrite Hbt in Hbr.
  match goal with |- IA.DECODE_k _ _ ?si ?sn _ = _ /\ _ =>
    match type of Hf with gfetch _ ?ri _ ?c _ = _ =>
      assert (Ht : forall hold, 0 <= hold ->
                IS.code_at (IS.w_s w) p (si hold) = RBa.code_enc (g (ri hold))
                /\ sn (RBa.code_enc (g (ri hold))) = c (g (ri hold)) /\ c (g (ri hold)) <= 15);
      [| pose proof (decode_k_sim p si sn g ri c (IS.w_s w) Ht) as Hd]
    end
  end.
  { intros hold Hh. cbv beta.
    rewrite (enc_val _ Hr), (enc_bits _ Hr), (enc_op _ Hr).
    rewrite (bitsv_eq hold (RBa.c_bits (g x) + RBa.c_op (g x)) ltac:(lia)).
    assert (Hyr : 0 <= Z.shiftr (Z.land hold (Z.shiftl 1 (RBa.c_bits (g x) + RBa.c_op (g x)) - 1))
                                (RBa.c_bits (g x)) < 2 ^ RBa.c_op (g x))
      by (apply sub_index_range; lia).
    destruct (Hy _ Hyr) as (Ez & Hrz & Hcbz & _ & _).
    pose proof Hrz as Hrz'. unfold code_rng in Hrz'.
    rewrite Ez, (enc_bits _ Hrz) in Hcbz.
    split; [exact Ez|]. rewrite (enc_bits _ Hrz).
    split; [apply wrap32_id; lia|lia]. }
  destruct (Hd _ 8%nat w b h b' Hb eq_refl ltac:(lia) Hf) as (E & Hb' & Hin & Hsum & Eh & Lc).
  cbv beta in Eh, Lc.
  split; [exact E|]. split; [exact Hb'|]. split; [exact Hin|]. split; [exact Hsum|].
  split; [|exact Lc].
  eexists. split; [|exact Eh].
  apply sub_index_range; lia.
Qed.

(** S5 reads the fields of a packed entry back. *)
Lemma code_op_enc : forall h, code_rng h -> IS.code_op (RBa.code_enc h) = RBa.c_op h.
Proof. exact enc_op. Qed.
Lemma code_bits_enc : forall h, code_rng h -> IS.code_bits (RBa.code_enc h) = RBa.c_bits h.
Proof. exact enc_bits. Qed.
Lemma code_val_enc : forall h, code_rng h -> IS.code_val (RBa.code_enc h) = RBa.c_val h.
Proof. exact enc_val. Qed.
