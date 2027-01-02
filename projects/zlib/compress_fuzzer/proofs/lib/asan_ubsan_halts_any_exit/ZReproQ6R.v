(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Chunk Bits BwStream ZBitsIn Huff DeflateSpec InflateFast Inflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import
  ZReproQ6F ZReproQ6P.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require ZReproQ6M.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_ZReproQ6R () := "I47Corelib4Init9Datatypes4list00I47Corelib4Init9Datatypes4bool00C47Corelib4Init9Datatypes8list_indI47Corelib4Init5Logic2eq00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel4Bits:write_bitsC47Corelib4Init9Datatypes6lengthC89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit9ZReproQ6R8zr_cwvalK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4prod00I46Stdlib;setoid_ring<Ring_polynom5PExpr00I47Corelib7Numbers7BinNums1Z00K47Corelib4Init9Datatypes4list02K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums1Z01C46Stdlib;setoid_ring:ZArithRing>Zr_ring_lemma1C46Stdlib;setoid_ring8Ring_tac@ring_subst_niterK46Stdlib;setoid_ring<Ring_polynom5PExpr05K46Stdlib;setoid_ring<Ring_polynom5PExpr07K46Stdlib;setoid_ring<Ring_polynom5PExpr04K46Stdlib;setoid_ring<Ring_polynom5PExpr03K47Corelib7Numbers7BinNums8positive02K47Corelib4Init5Logic4True01K47Corelib4Init9Datatypes4bool01C46Stdlib;setoid_ring<Ring_polynom>mk_monpol_listC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3oppC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z7quotremI46Stdlib;setoid_ring<Ring_polynom3Mon00I46Stdlib;setoid_ring<Ring_polynom3Pol00C46Stdlib;setoid_ring<Ring_polynom3PeqC46Stdlib;setoid_ring<Ring_polynom:norm_substC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z3divC47Corelib4Init5Logic8eq_ind_rC56Stdlib6ZArith6BinInt1Z7add_0_rC56Stdlib6ZArith6BinInt1Z9div_add_lI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula07I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findI47Corelib4Init5Logic5False00C56Stdlib6ZArith6BinInt1Z3oddC56Stdlib6ZArith6BinInt1Z=odd_add_mul_2K47Corelib4Init9Datatypes4bool02C47Corelib4Init5Logic8eq_transC56Stdlib6ZArith9BinIntDef1Z3oddC57Corelib7BinNums6IntDef1Z3addC57Corelib7BinNums6IntDef1Z3mulC57Corelib7BinNums6IntDef1Z3divC47Corelib4Init5Logic7f_equalC46Stdlib5Lists4List7forallbI47Corelib4Init9Datatypes3nat00C89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit9ZReproQ6R=zr_ownl_ok_atC47Corelib5Lists7ListDef3seqK47Corelib4Init9Datatypes3nat01K47Corelib4Init9Datatypes3nat02C89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit9ZReproQ6R>zr_entsl_ok_at".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   1.  The codeword value: the inverse of [write_bits].
   ========================================================================== *)

Fixpoint zr_cwval (cw : list bool) : Z :=
  match cw with
  | [] => 0
  | b :: tl => (if b then 1 else 0) + 2 * zr_cwval tl
  end.

Lemma zr_write_cwval : forall cw,
  write_bits (length cw) (zr_cwval cw) = cw.
Proof.
  ltac2:(KReplay.run1 (kr_t_ZReproQ6R ()) [] "p%1p'2g0000S10g000PS11O1g0010Q11Q10Q11O1g001RS12Q10Q11O1g001lS13g003PS14Q11f0O2g0040S15f0O1O2f0O3S16i202cwpB0120g005IS17Q10Q11O1g005cS18Q11O1O2Q11Q10Q11O1Q16Q18g006CS19g006cS1:g007MS1;O1Q1:Q1;O1O2S1<O1Q10Q1<O1g007kS1=Q1;Q15f2O1Q1=Q1;Q11Q1;f3g008KS1>g008iS1?O1g009NS1@i211bn0112100020000S1AQ18Q1;O1O3O3Q10Q1;O1g009lg00:[S1Bf0f1g00;JS1CQ1;g00<4S1DQ1;g00<^S1EQ1;Q1?O2S1Fg00=HQ1;Q1>g00>2S1GQ1?O1O1S1HO2S1IO3Q1EQ1;Q1GQ1?O1O2S1JO3S1KQ1CQ1;Q1JQ1DQ1;Q1IQ1FO3O3S1Lg00>WQ17Q11g00?3S1MO2S1NQ12Q11g00?SQ1;Q1@Q1>Q1?O1g00@DS1Og00@aS1Pg00A>S1Qg00A[S1Rg00B8S1Sg00BUS1Tf1O:Q10Q19Q19Q1;g00C6O2g00C^Q1;O1O2O1g00DFQ1;Q1Sg00DlS1UQ1;Q1@Q1>Q1?O1Q1OQ1PQ1QQ1RQ1SQ1TQ1Bf0Q1KO<Q1UQ1;Q1@Q1>Q1?O1Q1OQ1PQ1QQ1RQ1SQ1TQ1Bf0Q1LO<O4i223lmppB2122Q1MO3dO7i237fv_listpB2123i248hyp_listpB2124Q12Q1;Q1OQ1PQ15f1O1Q1HO2Q11Q1;f2Q1>Q1?O1Q1@n0112100020000S1VO2Q1OQ1VQ1PQ1HQ15f1O1O2O2S1WO3S1XeQ1Xg00EYQ1;Q1OQ1PQ15f2O1Q1HO2Q1AO2S1YQ1;Q12Q10Q11O1Q13Q14Q11f3O2S1Zg00F5S1[f0Q1HO2O2f3O3i251zpB0125g00FRS1\Q1;Q1OQ15f2O1Q1[Q1AQ1HO2O2Q1;Q12Q10Q11O1Q13Q1Zf0O2f3O3pB0125S1]Q11Q12Q10Q11O1Q13Q1ZQ1OQ15f3O1Q1[Q11Q1;f0Q1>Q1?O1Q1@n0112100020000S1^Q1HO2O2O2f3O3f3Q1\Q1;Q15f2O1Q1]f1Q1OQ15f2O1Q1@O2g00G0Q15f2O1O1O6S1_Q12Q10Q11O1Q13Q14Q11f2O2S1`Q1OQ15f2O1Q1[Q1>Q1?O1Q1HO2O2O2f2O3eQ1_Q12Q10Q11O1Q13Q1`Q1OQ15f2O1Q1[Q1@Q1HO2O2O2f2O3en0112100020000Q1[Q1YQ1HO2g00GQQ15f2O1Q1HQ1AQ18g00H4S1aO1Q10Q1aO1g00H`Q1;O1g00I>Q1;O1g00I\g00J@S1bQ1;O1g00JkS1cg00KJS1dQ1dg00KjS1eg00LJQ1bQ1;O1Q1cQ1dQ1dQ1eg00LnQ1;g00MYS1fQ1;Q1HO2g00N<Q1fQ1;Q1@O2O4g00NcO7O6g00OCQ1bQ1;O1Q1eO2g00Oef0f2Q1NQ12Q11g00PWf0f2O2Q1MO3dg00QCQ1;Q1@f1O3O4i264__ffpB2126i278__varmappB2127i285__witpB2128Q12Q1;Q1HQ1@O3g00QbpB1000f0i297__arithpB2129O4O6Q1OQ1AQ1PQ1HQ15f2O1O2S1gO2S1hf0O6i2:1HpB212:Q12Q10Q11O1Q13Q14Q11f1O2Q1[Q1WQ1HO2O2f1O3Q11Q12Q11g00R?S1iQ1OQ1^Q1PQ1HQ15f3O1O2O2O1f0O3f3Q1\Q11Q1iQ1>Q1?O1O1Q11Q12Q11f0Q1MO3pB0121Q1NQ1iQ1OQ1>Q1?O1Q1gO2O1g00R\S1jQ1>Q1?O1Q15f2O1O2O6Q1\Q11Q1iQ1@O1Q11Q12Q11f0g00SCS1kO3pB0121Q17Q11Q1kO2Q1iQ1OQ1@Q1gO2O1Q1jQ1@Q15f2O1O2O6n0112100020000Q12Q11Q1iQ1hO1f3O3Q17p-1Q11O2Q12p-1Q11Q11O3S1lQ1lQ12Q11Q1iQ1OQ11Q1;f6Q1>Q1?O1Q1@n0112100020000Q1PQ1HQ15f5O1O2O2O1f6O3Q12Q10Q11O1Q13Q14Q11f6O2Q1[Q1OQ11Q1;f7Q1>Q1?O1Q1@n0112100020000Q1PQ1HQ15f6O1O2O2Q1HO2O2f6O3g00ScS1mQ10Q11O1Q1=Q11g00TAS1ng00TaS1oQ11Q1;f8Q1>Q1?O1Q1@n0112100020000g00U@S1pQ1HQ15f7O1O2O2S1qO1S1rQ13Q14Q11f7O2g00U_S1sQ1qQ1HO2O2S1tO3Q1=Q11f8Q1tO3Q1=Q11f8f7O3g00V>S1uQ10Q11O1Q10Q11O1i2;1lpB112;S1vQ10Q11O1Q1vf0Q13Q14Q11f8O2Q1sQ1oQ11Q1;f9Q1>Q1?O1Q1@n0112100020000Q1pQ1HQ15f8O1O2O2S1wQ1HO2O2O1i2<1fpB012<Q1=Q11Q1rO2S1xQ1=Q11f8O2S1yQ1mQ1vQ1xQ1xQ1yQ1uQ11Q1vi2=1apB112=S1zQ1vQ1zf0Q1nQ1wO1O1pB012<Q1=Q11O1Q1=Q11O1Q17Q1zQ1=Q11O1O2O6Q1uQ11Q1vQ1=Q11O1Q1rf8f1O6O6O6Q1uQ10Q11O1Q10Q11O1Q1yQ1tf7f0O6O6i2>2H1pB012>i2?2H0pB012?pB012:f0O1pB212:f0O1pB212:f0O1pB212:Q12Q10Q11O1Q13Q14Q11Q1=Q11f2f1O3S1{O2Q15Q1{O1O2Q1{O3ei2@2IHpB012@i2A2tlpB012ApB0121f0O5pB0120o").
Qed.

(* ==========================================================================
   2.  The fixed ent functions.
   ========================================================================== *)

Definition zr_entl_fix (sym : nat) : Code :=
  match code_for fixed_lit_lengths 15%nat sym with
  | Some cw => lenfix (zr_cwval cw)
  | None => mkCode 0 0 0
  end.

Definition zr_entd_fix (sym : nat) : Code :=
  match code_for fixed_dist_lengths 15%nat sym with
  | Some cw => distfix (zr_cwval cw)
  | None => mkCode 0 0 0
  end.

Definition zr_code_eqb (a b : Code) : bool :=
  (c_op a =? c_op b) && (c_bits a =? c_bits b) && (c_val a =? c_val b).

Lemma zr_code_eqb_eq : forall a b, zr_code_eqb a b = true -> a = b.
Proof.
  intros [oa ba va] [ob bb vb] H. unfold zr_code_eqb in H. cbn in H.
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Z.eqb_eq in H1, H2, H3. congruence.
Qed.

(* ==========================================================================
   3.  Root ownership, decided per index.  The canonical code tables are
       PRECOMPUTED once — the finder is only a witness device, so no
       bridge lemma is needed; every Prop-bearing fact re-checks against
       [code_for] itself.
   ========================================================================== *)

Definition zr_flltab : list (list bool * nat) :=
  Eval vm_compute in code_table fixed_lit_lengths 15%nat.

Definition zr_fdltab : list (list bool * nat) :=
  Eval vm_compute in code_table fixed_dist_lengths 15%nat.

Definition zr_ownl_ok_at (i : nat) : bool :=
  let idx := Z.of_nat i in
  let E := lenfix idx in
  match zr_tbl_find (zr_cw E idx) zr_flltab with
  | Some sym =>
      match code_for fixed_lit_lengths 15%nat sym with
      | Some cw =>
          (Z.of_nat (length cw) <=? 9)
          && zr_code_eqb (lenfix idx) (zr_entl_fix sym)
          && (c_bits (zr_entl_fix sym) =? Z.of_nat (length cw))
          && zr_blist_eqb
               (firstn (length cw) (write_bits (Z.to_nat 9) idx)) cw
      | None => false
      end
  | None => false
  end.

Definition zr_ownd_ok_at (i : nat) : bool :=
  let idx := Z.of_nat i in
  let E := distfix idx in
  match zr_tbl_find (zr_cw E idx) zr_fdltab with
  | Some sym =>
      match code_for fixed_dist_lengths 15%nat sym with
      | Some cw =>
          (Z.of_nat (length cw) <=? 5)
          && zr_code_eqb (distfix idx) (zr_entd_fix sym)
          && (c_bits (zr_entd_fix sym) =? Z.of_nat (length cw))
          && zr_blist_eqb
               (firstn (length cw) (write_bits (Z.to_nat 5) idx)) cw
      | None => false
      end
  | None => false
  end.

Lemma zr_ownl_all : forallb zr_ownl_ok_at (seq 0 512) = true.
Proof. ltac2:(KReplay.run1 (kr_t_ZReproQ6R ()) [] "p%1g005Ig000PS10g00?3S11O2g001RQ10g00V[g00W7g00WVg00Y4g00YPS12g00YoS13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q12O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O2O3Q11O3do").
Qed.

Lemma zr_ownd_all : forallb zr_ownd_ok_at (seq 0 32) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma zr_ownl_fix :
  ZReproQ6M.zr_root_own lenfix 9 fixed_lit_lengths 15%nat zr_entl_fix.
Proof.
  intros i Hi.
  pose proof (proj1 (forallb_forall zr_ownl_ok_at (seq 0 512))
                zr_ownl_all (Z.to_nat i)
                ltac:(apply in_seq; lia)) as HB.
  unfold zr_ownl_ok_at in HB.
  rewrite Z2Nat.id in HB by lia.
  destruct (zr_tbl_find (zr_cw (lenfix i) i) zr_flltab) as [sym|] eqn:HF;
    [|discriminate].
  destruct (code_for fixed_lit_lengths 15%nat sym) as [cw|] eqn:HC;
    [|discriminate].
  apply andb_prop in HB as [HB B4]. apply andb_prop in HB as [HB B3].
  apply andb_prop in HB as [B1 B2].
  exists sym, cw.
  split; [exact HC|].
  split; [apply Z.leb_le in B1; lia|].
  split; [exact (zr_code_eqb_eq _ _ B2)|].
  split; [apply Z.eqb_eq in B3; exact B3|].
  exact (zr_blist_eqb_eq _ _ B4).
Qed.

Lemma zr_ownd_fix :
  ZReproQ6M.zr_root_own distfix 5 fixed_dist_lengths 15%nat zr_entd_fix.
Proof.
  intros i Hi.
  pose proof (proj1 (forallb_forall zr_ownd_ok_at (seq 0 32))
                zr_ownd_all (Z.to_nat i)
                ltac:(apply in_seq; lia)) as HB.
  unfold zr_ownd_ok_at in HB.
  rewrite Z2Nat.id in HB by lia.
  destruct (zr_tbl_find (zr_cw (distfix i) i) zr_fdltab) as [sym|] eqn:HF;
    [|discriminate].
  destruct (code_for fixed_dist_lengths 15%nat sym) as [cw|] eqn:HC;
    [|discriminate].
  apply andb_prop in HB as [HB B4]. apply andb_prop in HB as [HB B3].
  apply andb_prop in HB as [B1 B2].
  exists sym, cw.
  split; [exact HC|].
  split; [apply Z.leb_le in B1; lia|].
  split; [exact (zr_code_eqb_eq _ _ B2)|].
  split; [apply Z.eqb_eq in B3; exact B3|].
  exact (zr_blist_eqb_eq _ _ B4).
Qed.

(* ==========================================================================
   4.  The entry-interpretation packs and sub guards, decided per symbol.
   ========================================================================== *)

Definition zr_entsl_ok_at (sym : nat) : bool :=
  match code_for fixed_lit_lengths 15%nat sym with
  | None => true
  | Some _ =>
      let E := zr_entl_fix sym in
      negb (sub_len E)
      && (if (sym <? 256)%nat then
            (c_op E =? 0) && (c_val E =? Z.of_nat sym)
          else if (sym =? 256)%nat then
            negb (c_op E =? 0) && negb (Z.land (c_op E) 32 =? 0)
            && (Z.land (c_op E) 16 =? 0) && negb (Z.land (c_op E) 64 =? 0)
          else
            match nth_error length_base (sym - 257)%nat,
                  nth_error length_extra (sym - 257)%nat with
            | Some b0, Some e0 =>
                (c_op E =? 16 + Z.of_nat e0)
                && (Z.land (c_op E) 32 =? 0)
                && (Z.land (c_op E) 64 =? 0)
                && (Z.land (c_op E) 15 =? Z.of_nat e0)
                && (c_val E =? Z.of_nat b0)
                && (3 <=? b0)%nat && (b0 <=? 258)%nat && (e0 <=? 5)%nat
                && (b0 + 2 ^ e0 - 1 <=? 258)%nat
            | _, _ =>
                negb (c_op E =? 0) && (Z.land (c_op E) 32 =? 0)
                && (Z.land (c_op E) 16 =? 0)
                && negb (Z.land (c_op E) 64 =? 0)
            end)
  end.

Definition zr_entsd_ok_at (sym : nat) : bool :=
  match code_for fixed_dist_lengths 15%nat sym with
  | None => true
  | Some _ =>
      let E := zr_entd_fix sym in
      negb (sub_dist E)
      && match nth_error dist_base sym, nth_error dist_extra sym with
         | Some b0, Some e0 =>
             (c_op E =? 16 + Z.of_nat e0)
             && (Z.land (c_op E) 64 =? 0)
             && (Z.land (c_op E) 15 =? Z.of_nat e0)
             && (c_val E =? Z.of_nat b0)
             && (1 <=? Z.of_nat b0) && (Z.of_nat b0 <=? 32768)
             && (e0 <=? 13)%nat
         | _, _ => negb (Z.land (c_op E) 64 =? 0)
                   && (Z.land (c_op E) 16 =? 0)
         end
  end.

Lemma zr_entsl_all : forallb zr_entsl_ok_at (seq 0 288) = true.
Proof. ltac2:(KReplay.run1 (kr_t_ZReproQ6R ()) [] "p%1g005Ig000PS10g00?3S11O2g001RQ10g00V[g00W7g00ZNg00Y4g00YPS12g00YoS13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q12O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O2O3Q11O3do").
Qed.

Lemma zr_entsd_all : forallb zr_entsd_ok_at (seq 0 32) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma zr_lit_len_288 : length fixed_lit_lengths = 288%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma zr_dist_len_32 : length fixed_dist_lengths = 32%nat.
Proof. vm_compute. reflexivity. Qed.

(** Symbols beyond the length table have no codeword, making the pack
    vacuous there; inside, the vm decision rules. *)
Lemma zr_entsl_at : forall sym, zr_entsl_ok_at sym = true.
Proof.
  intro sym.
  destruct (Nat.ltb_spec sym 288) as [Hlt|Hge].
  - exact (proj1 (forallb_forall zr_entsl_ok_at (seq 0 288))
             zr_entsl_all sym ltac:(apply in_seq; lia)).
  - unfold zr_entsl_ok_at.
    destruct (code_for fixed_lit_lengths 15%nat sym) eqn:HC;
      [|reflexivity].
    exfalso. unfold code_for in HC.
    rewrite (proj2 (nth_error_None fixed_lit_lengths sym)) in HC;
      [discriminate | rewrite zr_lit_len_288; lia].
Qed.

Lemma zr_entsd_at : forall sym, zr_entsd_ok_at sym = true.
Proof.
  intro sym.
  destruct (Nat.ltb_spec sym 32) as [Hlt|Hge].
  - exact (proj1 (forallb_forall zr_entsd_ok_at (seq 0 32))
             zr_entsd_all sym ltac:(apply in_seq; lia)).
  - unfold zr_entsd_ok_at.
    destruct (code_for fixed_dist_lengths 15%nat sym) eqn:HC;
      [|reflexivity].
    exfalso. unfold code_for in HC.
    rewrite (proj2 (nth_error_None fixed_dist_lengths sym)) in HC;
      [discriminate | rewrite zr_dist_len_32; lia].
Qed.

Lemma zr_subl_fix : forall sym cw,
  code_for fixed_lit_lengths 15%nat sym = Some cw ->
  sub_len (zr_entl_fix sym) = false.
Proof.
  intros sym cw HC.
  pose proof (zr_entsl_at sym) as HB.
  unfold zr_entsl_ok_at in HB. rewrite HC in HB.
  apply andb_prop in HB as [Hs _].
  apply negb_true_iff in Hs. exact Hs.
Qed.

Lemma zr_subd_fix : forall sym cw,
  code_for fixed_dist_lengths 15%nat sym = Some cw ->
  sub_dist (zr_entd_fix sym) = false.
Proof.
  intros sym cw HC.
  pose proof (zr_entsd_at sym) as HB.
  unfold zr_entsd_ok_at in HB. rewrite HC in HB.
  apply andb_prop in HB as [Hs _].
  apply negb_true_iff in Hs. exact Hs.
Qed.

Lemma zr_entsl_fix : zr_len_ents fixed_lit_lengths zr_entl_fix.
Proof.
  intros sym cw HC.
  pose proof (zr_entsl_at sym) as HB.
  unfold zr_entsl_ok_at in HB. rewrite HC in HB.
  apply andb_prop in HB as [_ HB].
  destruct (Nat.ltb_spec sym 256) as [Hlt|Hge].
  - left.
    apply andb_prop in HB as [H1 H2].
    apply Z.eqb_eq in H1, H2. auto.
  - destruct (Nat.eqb_spec sym 256) as [Heq|Hne].
    + right; left.
      apply andb_prop in HB as [HB H64].
      apply andb_prop in HB as [HB H16].
      apply andb_prop in HB as [H1 H2].
      apply negb_true_iff in H1, H2, H64.
      apply Z.eqb_neq in H1, H2, H64.
      apply Z.eqb_eq in H16.
      repeat split; assumption.
    + destruct (nth_error length_base (sym - 257)%nat) as [b0|] eqn:HBb;
        destruct (nth_error length_extra (sym - 257)%nat) as [e0|] eqn:HEe.
      * right; right; left.
        split; [lia|].
        exists b0, e0.
        apply andb_prop in HB as [HB B9]. apply andb_prop in HB as [HB B8].
        apply andb_prop in HB as [HB B7]. apply andb_prop in HB as [HB B6].
        apply andb_prop in HB as [HB B5]. apply andb_prop in HB as [HB B4].
        apply andb_prop in HB as [HB B3]. apply andb_prop in HB as [B1 B2].
        apply Z.eqb_eq in B1, B2, B3, B4, B5.
        apply Nat.leb_le in B6, B7, B8, B9.
        repeat split; assumption.
      * right; right; right.
        apply andb_prop in HB as [HB H4]. apply andb_prop in HB as [HB H3].
        apply andb_prop in HB as [H1 H2].
        apply negb_true_iff in H1, H4.
        apply Z.eqb_neq in H1, H4. apply Z.eqb_eq in H2, H3.
        repeat split; assumption.
      * right; right; right.
        apply andb_prop in HB as [HB H4]. apply andb_prop in HB as [HB H3].
        apply andb_prop in HB as [H1 H2].
        apply negb_true_iff in H1, H4.
        apply Z.eqb_neq in H1, H4. apply Z.eqb_eq in H2, H3.
        repeat split; assumption.
      * right; right; right.
        apply andb_prop in HB as [HB H4]. apply andb_prop in HB as [HB H3].
        apply andb_prop in HB as [H1 H2].
        apply negb_true_iff in H1, H4.
        apply Z.eqb_neq in H1, H4. apply Z.eqb_eq in H2, H3.
        repeat split; assumption.
Qed.

Lemma zr_entsd_fix : zr_dist_ents fixed_dist_lengths zr_entd_fix.
Proof.
  intros sym cw HC.
  pose proof (zr_entsd_at sym) as HB.
  unfold zr_entsd_ok_at in HB. rewrite HC in HB.
  apply andb_prop in HB as [_ HB].
  destruct (nth_error dist_base sym) as [b0|] eqn:HBb;
    destruct (nth_error dist_extra sym) as [e0|] eqn:HEe.
  - left. exists b0, e0.
    apply andb_prop in HB as [HB B7]. apply andb_prop in HB as [HB B6].
    apply andb_prop in HB as [HB B5]. apply andb_prop in HB as [HB B4].
    apply andb_prop in HB as [HB B3]. apply andb_prop in HB as [B1 B2].
    apply Z.eqb_eq in B1, B2, B3, B4.
    apply Z.leb_le in B5, B6. apply Nat.leb_le in B7.
    repeat split; assumption.
  - right.
    apply andb_prop in HB as [HB H16].
    apply negb_true_iff in HB. apply Z.eqb_neq in HB.
    apply Z.eqb_eq in H16.
    split; [exact HB | exact H16].
  - right.
    apply andb_prop in HB as [HB H16].
    apply negb_true_iff in HB. apply Z.eqb_neq in HB.
    apply Z.eqb_eq in H16.
    split; [exact HB | exact H16].
  - right.
    apply andb_prop in HB as [HB H16].
    apply negb_true_iff in HB. apply Z.eqb_neq in HB.
    apply Z.eqb_eq in H16.
    split; [exact HB | exact H16].
Qed.

Print Assumptions zr_ownl_fix.
Print Assumptions zr_ownd_fix.
Print Assumptions zr_entsl_fix.
Print Assumptions zr_entsd_fix.
Print Assumptions zr_subl_fix.
Print Assumptions zr_subd_fix.
