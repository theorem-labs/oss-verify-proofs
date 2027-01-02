(* SPDX-License-Identifier: MIT *)
(** * ZReproG6D — the bound fit, part D: [send_all_trees]'s exact bit cost.


    The dynamic-arm header: 5+5+4 bits, 3 bits per bl_order rank, then the
    two RLE-coded length streams.  [SendGo.send_go_emit] already factors
    each [send_tree] through the item stream [send_tree_items]; this file
    counts those items ([item_cost]) and regroups the count into the
    BL-frequency-weighted sum — the SAME [hid_zcount] vocabulary
    [ScanCount.scan_tree_counts] uses for the frequencies [build_bl_tree]
    feeds into [opt_len].  So emitted tree-header bits tie to the counter
    with no new aliasing argument.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import
  Base Bits Chunk ZBitsOut BwStream Trees BtWin CbEmit ClStream SendItems
  SendGo SendGoWf ScanCount HuffCover.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import ZReproL0 ZReproG6A
  ZReproG6C.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_ZReproG6D () := "I47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees3TSt00C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6A3bwvC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees5ts_bwI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z3subK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive02I47Corelib4Init5Logic2eq00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees5t_lenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees8ts_treesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees4TK_LC56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees4TK_DC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6D5LenBLC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees5TK_BLC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6A?zbits_send_bitsK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula05I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut8Buf_sizeC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6A5zbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut<bw_send_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees9send_treeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees9sat_ranksC47Corelib4Init3Nat3addC56Stdlib6ZArith6BinInt1Z6to_natC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees8BL_CODESK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C56Stdlib6ZArith6BinInt1Z3mulC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5BtWin4wsumC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9ScanCount:hid_zcountC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9HuffCover:items_symsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6SendGo?send_tree_itemsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees<extra_blbitsI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut2BW00C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6D=sat_ranks_lenK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega5Tauto8GFormula03K47Corelib4Init9Datatypes6option02C46Stdlib9micromega;ZifyClasses;rew_iff_revC47Corelib4Init5Peano2ltC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3maxC46Stdlib9micromega;ZifyClasses5mkrelI47Corelib4Init9Datatypes3nat00C56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith4Znat5Nat2Z6inj_ltC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC46Stdlib9micromega;ZifyClasses6mkapp2C56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00K47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6SendGo<send_go_emitC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees7L_CODESC56Stdlib6ZArith6BinInt1Z3eqbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9SendItems:emit_itemsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8SendGoWfBsend_tree_items_wfC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ClStream4CLWfC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6D>emit_items_lenC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6D:items_costC47Corelib4Init5Logic8eq_ind_rK47Corelib4Init5Logic3and01I47Corelib4Init9Datatypes4prod00I46Stdlib;setoid_ring<Ring_polynom5PExpr00C46Stdlib;setoid_ring:ZArithRing>Zr_ring_lemma1C46Stdlib;setoid_ring8Ring_tac@ring_subst_niterK46Stdlib;setoid_ring<Ring_polynom5PExpr05K46Stdlib;setoid_ring<Ring_polynom5PExpr04K46Stdlib;setoid_ring<Ring_polynom5PExpr03K46Stdlib;setoid_ring<Ring_polynom5PExpr07K46Stdlib;setoid_ring<Ring_polynom5PExpr06K47Corelib4Init5Logic4True01C46Stdlib;setoid_ring<Ring_polynom>mk_monpol_listC56Stdlib6ZArith6BinInt1Z3oppC56Stdlib6ZArith6BinInt1Z7quotremI46Stdlib;setoid_ring<Ring_polynom3Mon00I46Stdlib;setoid_ring<Ring_polynom3Pol00C46Stdlib;setoid_ring<Ring_polynom3PeqC46Stdlib;setoid_ring<Ring_polynom:norm_substC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6DBitems_cost_regroupC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees>send_all_trees".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   1.  BL extra-bits table facts (reflection, as in part C).
   ========================================================================== *)

Definition g6_ebl_at (c : Z) : bool :=
  (0 <=? extra_blbits c) && (extra_blbits c <=? 16).

Lemma g6_ebl_all : forallb g6_ebl_at (zseq 19 0) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma extra_blbits_range : forall c, 0 <= c < 19 -> 0 <= extra_blbits c <= 16.
Proof.
  intros c Hc.
  pose proof (forallb_zseq' g6_ebl_at 19 19 c
                ltac:(vm_compute; reflexivity) g6_ebl_all Hc) as H.
  unfold g6_ebl_at in H.
  apply andb_true_iff in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. lia.
Qed.

Definition g6_ebl0_at (c : Z) : bool := extra_blbits c =? 0.

Lemma g6_ebl0_all : forallb g6_ebl0_at (zseq 16 0) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma extra_blbits_low : forall c, 0 <= c < 16 -> extra_blbits c = 0.
Proof.
  intros c Hc.
  pose proof (forallb_zseq' g6_ebl0_at 16 16 c
                ltac:(vm_compute; reflexivity) g6_ebl0_all Hc) as H.
  unfold g6_ebl0_at in H. apply Z.eqb_eq in H. exact H.
Qed.

(* ==========================================================================
   2.  Item cost.
   ========================================================================== *)

Definition item_cost (bl : Tree) (it : CLItem) : Z :=
  match it with
  | CLit l   => t_len bl (Z.of_nat l)
  | CRep _ _ => t_len bl 16 + 2
  | CZ3 _    => t_len bl 17 + 3
  | CZ11 _   => t_len bl 18 + 7
  end.

Fixpoint items_cost (bl : Tree) (items : list CLItem) : Z :=
  match items with
  | [] => 0
  | it :: tl => item_cost bl it + items_cost bl tl
  end.

(** All 19 BL code lengths inside the writer window. *)
Definition LenBL (bl : Tree) : Prop :=
  forall s, 0 <= s < 19 -> 0 <= t_len bl s <= 15.

Lemma emit_item_len : forall bl it b,
  bwv b -> LenBL bl ->
  (forall l, it = CLit l -> (l <= 15)%nat) ->
  zbits (emit_item bl it b) = zbits b + item_cost bl it
  /\ bwv (emit_item bl it b).
Proof.
  intros bl it b Hb HBL Hlit.
  destruct it as [l | p k | k | k]; cbn [emit_item item_cost].
  - specialize (Hlit l eq_refl).
    apply zbits_send_code; [exact Hb|].
    unfold Buf_size. pose proof (HBL (Z.of_nat l) ltac:(lia)). lia.
  - destruct (zbits_send_code 16 bl b Hb
                ltac:(unfold Buf_size; pose proof (HBL 16 ltac:(lia)); lia))
      as [Z1 V1].
    destruct (zbits_send_bits (Z.of_nat k - 3) 2 (send_code 16 bl b) V1
                ltac:(unfold Buf_size; lia)) as [Z2 V2].
    split; [rewrite Z2, Z1; ring | exact V2].
  - destruct (zbits_send_code 17 bl b Hb
                ltac:(unfold Buf_size; pose proof (HBL 17 ltac:(lia)); lia))
      as [Z1 V1].
    destruct (zbits_send_bits (Z.of_nat k - 3) 3 (send_code 17 bl b) V1
                ltac:(unfold Buf_size; lia)) as [Z2 V2].
    split; [rewrite Z2, Z1; ring | exact V2].
  - destruct (zbits_send_code 18 bl b Hb
                ltac:(unfold Buf_size; pose proof (HBL 18 ltac:(lia)); lia))
      as [Z1 V1].
    destruct (zbits_send_bits (Z.of_nat k - 11) 7 (send_code 18 bl b) V1
                ltac:(unfold Buf_size; lia)) as [Z2 V2].
    split; [rewrite Z2, Z1; ring | exact V2].
Qed.

Lemma emit_items_len : forall items acc bl b,
  bwv b -> LenBL bl -> CLWf acc items ->
  zbits (emit_items bl items b) = zbits b + items_cost bl items
  /\ bwv (emit_items bl items b).
Proof.
  induction items as [|it tl IH]; intros acc bl b Hb HBL Hwf;
    cbn [emit_items items_cost].
  - split; [ring | exact Hb].
  - assert (Hlit : forall l, it = CLit l -> (l <= 15)%nat).
    { intros l ->. cbn [CLWf] in Hwf. tauto. }
    destruct (emit_item_len bl it b Hb HBL Hlit) as [Z1 V1].
    assert (Hwf' : exists acc', CLWf acc' tl).
    { destruct it as [l | p k | k | k]; cbn [CLWf] in Hwf.
      - exists (acc ++ [l]). tauto.
      - exists (acc ++ repeat p k). tauto.
      - exists (acc ++ repeat 0%nat k). tauto.
      - exists (acc ++ repeat 0%nat k). tauto. }
    destruct Hwf' as [acc' Hwf'].
    destruct (IH acc' bl (emit_item bl it b) V1 HBL Hwf') as [Z2 V2].
    split; [rewrite Z2, Z1; ring | exact V2].
Qed.

(* ==========================================================================
   3.  The regroup into hid_zcount.
   ========================================================================== *)

Lemma hid_one : forall x s, hid_zcount s [x] = if Z.eqb x s then 1 else 0.
Proof.
  intros x s. destruct (Z.eqb_spec x s) as [->|Ne].
  - apply hid_zcount_one_same.
  - apply hid_zcount_one_diff. exact Ne.
Qed.

Theorem items_cost_regroup : forall bl items acc,
  CLWf acc items ->
  items_cost bl items
  = wsum (fun s => hid_zcount s (items_syms items)
                   * (t_len bl s + extra_blbits s)) 0 19.
Proof.
  intros bl items; induction items as [|it tl IH]; intros acc Hwf.
  - cbn [items_cost items_syms flat_map].
    symmetry. apply g6_wsum_zero.
    intros i _. rewrite hid_zcount_nil. ring.
  - cbn [items_cost].
    assert (Hsplit : items_syms (it :: tl) = item_syms it ++ items_syms tl)
      by reflexivity.
    (* the item's single symbol, and its range *)
    assert (Hone : exists x, item_syms it = [x] /\ 0 <= x < 19
                   /\ item_cost bl it = t_len bl x + extra_blbits x).
    { destruct it as [l | p k | k | k]; cbn [item_syms item_cost CLWf] in *.
      - exists (Z.of_nat l).
        assert (Hl : (l <= 15)%nat) by tauto.
        repeat split; try lia.
        all: rewrite (extra_blbits_low (Z.of_nat l) ltac:(lia)); ring.
      - exists REP_3_6. unfold REP_3_6.
        repeat split; try lia.
        all: replace (extra_blbits 16) with 2 by (vm_compute; reflexivity);
             ring.
      - exists REPZ_3_10. unfold REPZ_3_10.
        repeat split; try lia.
        all: replace (extra_blbits 17) with 3 by (vm_compute; reflexivity);
             ring.
      - exists REPZ_11_138. unfold REPZ_11_138.
        repeat split; try lia.
        all: replace (extra_blbits 18) with 7 by (vm_compute; reflexivity);
             ring. }
    destruct Hone as (x & Ex & Hx & Ecost).
    assert (Hwf' : exists acc', CLWf acc' tl).
    { destruct it as [l | p k | k | k]; cbn [CLWf] in Hwf.
      - exists (acc ++ [l]). tauto.
      - exists (acc ++ repeat p k). tauto.
      - exists (acc ++ repeat 0%nat k). tauto.
      - exists (acc ++ repeat 0%nat k). tauto. }
    destruct Hwf' as [acc' Hwf'].
    rewrite (IH acc' Hwf').
    rewrite (wsum_ext
               (fun s => hid_zcount s (items_syms (it :: tl))
                         * (t_len bl s + extra_blbits s))
               (fun s => (if Z.eqb x s then 1 else 0)
                           * (t_len bl s + extra_blbits s)
                         + hid_zcount s (items_syms tl)
                             * (t_len bl s + extra_blbits s))
               0 19%nat).
    2:{ intros p _.
        rewrite Hsplit, hid_zcount_app, Ex, hid_one. ring. }
    rewrite wsum_plus.
    rewrite (wsum_delta (fun s => t_len bl s + extra_blbits s) x 0 19%nat)
      by (cbn [Z.of_nat]; lia).
    rewrite Ecost. ring.
Qed.

(* ==========================================================================
   4.  sat_ranks and send_all_trees.
   ========================================================================== *)

Lemma sat_ranks_len : forall fuel rank blcodes bl b,
  bwv b ->
  0 <= rank <= blcodes ->
  (Z.to_nat (blcodes - rank) < fuel)%nat ->
  zbits (sat_ranks fuel rank blcodes bl b) = zbits b + 3 * (blcodes - rank)
  /\ bwv (sat_ranks fuel rank blcodes bl b).
Proof.
  induction fuel as [|fuel IH]; intros rank blcodes bl b Hb Hr Hf; [lia|].
  cbn [sat_ranks].
  destruct (Z.leb_spec blcodes rank) as [Hle|Hlt].
  - split; [replace (blcodes - rank) with 0 by lia; ring | exact Hb].
  - destruct (zbits_send_bits (t_len bl (bl_order rank)) 3 b Hb
                ltac:(unfold Buf_size; lia)) as [Z1 V1].
    destruct (IH (rank + 1) blcodes bl
                 (bw_send_bits (t_len bl (bl_order rank)) 3 b) V1
                 ltac:(lia) ltac:(lia)) as [Z2 V2].
    split; [rewrite Z2, Z1; ring | exact V2].
Qed.

Theorem send_all_trees_len : forall lcodes dcodes blcodes s,
  bwv (ts_bw s) ->
  0 <= lcodes - 1 <= 285 ->
  0 <= dcodes - 1 <= 285 ->
  0 <= blcodes <= 19 ->
  t_len (ts_trees s TK_L) (lcodes - 1 + 1) = 65535 ->
  t_len (ts_trees s TK_D) (dcodes - 1 + 1) = 65535 ->
  (forall i, 0 <= i <= lcodes - 1 -> 0 <= t_len (ts_trees s TK_L) i <= 15) ->
  (forall i, 0 <= i <= dcodes - 1 -> 0 <= t_len (ts_trees s TK_D) i <= 15) ->
  (forall i, 0 <= t_len (ts_trees s TK_L) i) ->
  (forall i, 0 <= t_len (ts_trees s TK_D) i) ->
  LenBL (ts_trees s TK_BL) ->
  zbits (send_all_trees lcodes dcodes blcodes s)
    = zbits (ts_bw s) + 14 + 3 * blcodes
      + wsum (fun sy => hid_zcount sy
                          (items_syms (send_tree_items (ts_trees s TK_L)
                                         (lcodes - 1)))
                        * (t_len (ts_trees s TK_BL) sy
                           + extra_blbits sy)) 0 19
      + wsum (fun sy => hid_zcount sy
                          (items_syms (send_tree_items (ts_trees s TK_D)
                                         (dcodes - 1)))
                        * (t_len (ts_trees s TK_BL) sy
                           + extra_blbits sy)) 0 19
  /\ bwv (send_all_trees lcodes dcodes blcodes s).
Proof.
  ltac2:(KReplay.run1 (kr_t_ZReproG6D ()) [] "p%1p%2p%3p%4p'2g0000S10Q10Q10g000Ng001hS11g0036S12f0O1O1g004PS13g004kS14g005GS15g005eS16f4g006BS17g006`S18O1O2S19O2Q14Q19Q17g007ES1:g007jS1;Q1:Q1:Q1:Q1;Q1;Q1;Q18O1O1S1<O1S1=O1S1>O1S1?O1O1O1O1S1@O2O2S1AQ1AQ13Q14Q15f4O2Q14f4Q17Q1:Q1:Q1<O1O1O1S1BO2S1CO2g008OS1DQ10g008iS1Eg00:CS1Ff4g00;`S1GO2g00=9S1HQ16f7Q17Q18O1O2Q17Q18O1O2S1IO2Q17Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q18O1O1S1JO1S1KO1O1O1O1O1O1O1O1O1O1O1O1O1S1LO3Q1DQ10Q1EQ1Ff5g00=VS1MO2Q1IO2Q1LO3Q10Q13Q14Q15f0O2S1NQ14f0Q16f:Q17Q18O1O2O2O2S1OQ13Q14Q15Q1EQ1Ff8Q1GO2f1O2S1PO2Q14Q1PQ17Q1KO1S1QO2O2pB1000i201ipB1120Q10Q1OQ13Q14Q15Q1EQ1Ff9Q1MO2f1O2S1RO2Q14Q1RQ1QO2O2pB1000pB1120Q10Q14Q15Q1EQ1Ff9Q1GO2f0O2O2pB1120Q10Q14Q15Q1EQ1Ff:Q1MO2f0O2O2pB1120g00>oQ1Ff:g00@?S1SO2O1g00AYS1TQ16f>Q17Q1:Q1;Q1;Q1;Q1;Q1=O1S1UO1O1O1O1O1S1VO2S1WQ17Q1:Q1;Q18O1O1S1XO1S1YQ12f;O1f:g00C3S1Zg00CSS1[O1g00D?S1\Q1[O1g00D_S1]Q10O1g00E=S1^Q10O1g00E[S1_g00F?S1`Q10O1g00FjS1ag00GIS1bQ1bg00GiS1cg00HIS1dQ1`Q10O1Q1aQ1bQ1bQ1cg00HmS1eQ10g00IXS1fQ10Q15O2S1gg00J;S1hQ1fQ10Q1YO2S1iO4g00JbS1jO7Q1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q1iQ1hQ1fQ10Q17Q1UO1S1kO2S1lO4Q1jO7O7g00KBQ1`Q10O1Q1cO2S1mg00Kdf0f2g00LVS1ng00M0S1og00MPS1pO2S1qQ1DQ1og00N0f0f2O2Q1pO3dg00N\Q10Q15f1O3O4S1ri214__ffpB2121i228__varmappB2122i235__witpB2123Q13Q14Q15Q1YO2S1sQ14Q1YQ1kO2O2f0i247__arithpB2124Q13Q1sQ14Q1Yg00O;S1tO2O2eS1uO5Q13Q1DQ10g00P[S1vg00QkS1wQ1WQ1YQ12f;O1O3S1xO1Q1HQ1vQ12f;O1O1S1yQ1YO2O3Q11Q1xO1O2Q13Q1DQ10Q1vQ1wQ16f?Q1VO2Q1YQ12f<O1O3S1zO1Q1HQ1vQ12f<O1O1Q1YO2O3Q11Q1zO1Q13Q1DQ10Q1vg00SOS1{Q1Ff=Q1MO2Q16f?Q17Q18O1O2S1|Q1Ff=Q1SO2S1}Q1{Q1Ff=Q1GO2Q16f@Q17Q18O1O2S1~Q1}g00TmS20g00VKS21g00VbS22g00WBO1g00X_S23g00Y>S24O1O2S25Q15f>Q1}Q1wQ16f>Q17Q1<O1S26O2Q26Q1wQ1|Q1YQ1wQ16f@Q1VO2Q1YQ12f=O1O3O3O3O5O4O4S27O1Q1HQ1HQ1HQ1HQ1vQ12f=O1O1Q17Q1;Q1JO1O1S28O2g00Y]S29Q17Q1:Q18O1O1S2:f>O2O2g00Z:S2;Q10Q29g00[SS2<f0g00]6S2=g00^YS2>Q1Ff>Q1GO2Q16fAQ17Q18O1O2O2O1O2Q1HQ1EQ1Ff>Q1SO2f0O2g00`>S2?f0O1O2S2@O2i252sypB0125Q15Q23Q23Q23Q23Q23Q23Q23Q23Q23Q23Q23Q23Q23Q23Q23Q23Q23Q23Q23Q24O1O1S2AO1S2BO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S2CO3O2Q2;Q10Q29Q2<f0Q2=Q2>Q1Ff>Q1MO2Q1~O2O1O2Q2@O2pB0125Q15Q2CO3O2O3Q11Q27O1O2f0Q1DQ10Q1vQ1wQ16fAQ1VO2Q1YQ12f>O1O3O1Q1HQ1vQ12f>O1O1Q1YO2O3Q11Q1wQ16fBQ1VO2Q1YQ12f?O1O3O1Q1wQ16fCQ1VO2Q1YQ12f@O1O3g00a_S2DQ1TQ16fCQ17Q18O1O2S2EQ1Yf0f1Q1uO5Q13Q1DQ10Q1vQ1wQ2EQ1Yf0O3S2FO1Q1HQ1vf0O1Q1YO2O3Q11Q2FO1O2Q13Q1DQ10Q1vQ1wQ16fDQ17Q18O1O2Q1Yf1O3S2GO1Q1HQ1vf1O1Q1YO2O3Q11Q2GO1Q13Q1DQ10Q1vQ1{Q1FfCQ1MO2Q16fEQ17Q18O1O2S2HQ1FfCQ1SO2S2IQ1{Q1FfCQ1GO2Q16fFQ17Q18O1O2S2JQ2IQ20Q25Q15fDQ2IQ1wQ16fDQ26O2Q26Q1wQ2HQ1Yf2O3O3O5O4O4S2KO1Q1HQ1HQ1HQ1HQ1vQ12fCO1O1Q28O2Q29Q2:fDO2O2Q2;Q10Q29Q2<f0Q2=Q2>Q1FfDQ1GO2Q16fGQ17Q18O1O2S2LO2O1O2Q1HQ1EQ1FfDQ1SO2f0O2Q2?f0O1O2S2MO2pB0125Q15Q2CO3O2Q2;Q10Q29Q2<f0Q2=Q2>Q1FfDQ1MO2Q2JO2O1O2Q2MO2pB0125Q15Q2CO3O2O3Q11Q2KO1O2f0Q1DQ10Q1vQ1wQ2JQ1Yf3O3O1Q1HQ1vf3O1Q1YO2O3Q11Q1wQ2LQ1Yf4O3O1Q1wQ16fHQ17Q18O1O2Q1Yf5O3Q2DQ1TQ16fHQ26O2S2NQ26f0f1Q1ZQ1[O1Q1\Q1[O1Q1]Q10O1Q1^Q10O1Q1_Q1`Q10O1Q1aQ1bQ1bQ1cQ1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q1gQ1hQ1fQ10Q26O2S2OO4Q1jO7Q1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q2OQ1hQ1lO4Q1jO7O7Q1mQ1rpB2121pB2122pB2123Q13Q14Q15Q26O2S2PQ14Q26Q1kO2O2f0pB2124Q13Q2PQ14Q26Q1tO2O2eO5Q13Q1DQ10Q1vQ1wQ2NQ26f0O3S2QO1Q1HQ1vf0O1Q26O2O3Q11Q2QO1O2Q13Q1DQ10Q1vQ1wQ16fIQ26O2Q26f1O3S2RO1Q1HQ1vf1O1Q26O2O3Q11Q2RO1Q13Q1DQ10Q1vQ1{Q1FfIQ1MO2Q16fKQ17Q18O1O2Q1FfIQ1SO2S2SQ1{Q1FfIQ1GO2Q16fLQ17Q18O1O2S2TQ2SQ20Q25Q15fJQ2SQ1wQ16fJQ26O2Q26f2O3O5O4O4S2UO1Q1HQ1HQ1HQ1HQ1vQ12fIO1O1Q28O2Q29Q2:fJO2O2Q2;Q10Q29Q2<f0Q2=Q2>Q1FfJQ1GO2Q16fMQ17Q18O1O2O2O1O2Q1HQ1EQ1FfJQ1SO2f0O2Q2?f0O1O2S2VO2pB0125Q15Q2CO3O2Q2;Q10Q29Q2<f0Q2=Q2>Q1FfJQ1MO2Q2TO2O1O2Q2VO2pB0125Q15Q2CO3O2O3Q11Q2UO1O2f0Q1DQ10Q1vQ1wQ16fKQ26O2Q26f3O3O1Q1HQ1vf3O1Q26O2O3Q11Q1wQ16fLQ26O2Q26f4O3O1Q1wQ16fMQ26O2Q26f5O3Q2Dg00c;Q25Q15fNQ1FfMQ1SO2S2Wf0f1p-0Q10Q1ZQ1[O1Q1\Q1[O1g00dSS2XQ10f1O2S2YQ1^Q10O1g00e1S2ZQ1`Q10O1Q1aQ1bQ1bQ1cQ1_Q1`Q10O1Q1aQ1bQ1bQ1cQ1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q1gQ1hg00eUS2[Q10Q18O2S2\O4Q1jO7S2]g00f8S2^Q1`Q10O1Q1aQ1bQ1bQ1cf3O6O7g00f\S2_Q1bO1Q1_Q1`Q10O1Q1aQ1bQ1bQ1cQ1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q1gQ1hQ1gO4Q1jO7S2`Q2]O7O8Q1mQ1rpB2121pB2122pB2123i264__x1pB0126i274__p1pB0127p-0Q10Q13Q1Nf1O2Q13Q14Q15Q15O2S2aQ14Q15f1O2O2pB1000pB1126pB1127f0Q14fOQ1BO2fOfJO3pB2124g00g>g00giS2bQ22Q16fNQ15O2S2cO1S2dQ21Q22Q1BO1S2eQ23Q24O1O2S2fO2g00hAS2gg00h]S2hQ15Q2cO2S2iQ1HQ2hQ15Q1BO2S2jQ17Q18O1O2S2kO2g00i:g00i_S2lQ10Q2bg00j>S2mQ2gg00j^Q2dQ2ig00k@S2nQ10Q2lQ10Q10Q22Q10f0i281xpB0128Q2mQ10Q2hQ15f0O2pB0128S2og00keS2pQ2cQ2cQ1nQ10Q2cO2O<Q2fQ2kg00lRQ2lQ2lQ2lQ10Q10Q10g00m8Q2mQ2mQ2mQ1Hg00mXQ2eQ2jQ2nQ10Q2lQ10Q10Q22Q10f0pB0128Q2mQ2oQ2pQ1BQ1BQ1nQ10Q1BO2O<Q23Q24O1Q17Q18O1Q1nQ10Q17Q18O1O2OBO<g00n;S2qQ15Q1BO2g00n]S2rQ13Q2gQ15Q1BO2S2sQ1DQ10Q2jQ1BO3O2Q13Q14Q1BQ15O2S2tQ1DQ10Q2jQ15O3O2O2Q2jQ10Q2qQ15Q16fPQ15O2S2uO2Q2rQ13Q2gQ15Q2uO2Q1DQ10Q2hQ15Q2uO2S2vQ2uO3O2Q13Q14Q2uQ15O2Q1DQ10Q2vQ15O3O2O2Q2hQ15Q16fQQ15O2S2wO2Q10p-0p-0p-0p-0p-0Q10Q10Q10g00o7S2xQ1[g00oWS2yg010CS2zQ10g010lS2{Q10Q2BO2S2|Q2zQ10g011UQ10g012>Q10g012_S2}Q18O1O2Q2{Q10Q2AO2O3S2~Q2{Q10Q24O2S30O3O3g013=S31O2Q2xQ1[Q2yQ2zQ10Q2|Q2zQ10Q2~Q2zQ10Q2{Q10Q23Q24O1O2Q30O3O3O3Q31O2Q1ZQ1[O1O3O3Q1\Q1[O1g013iS32Q10Q2XQ10f2O2f1Q32Q10Q2XQ10f3O2f3Q1]Q10O1O4O4Q1^Q10O1Q2ZQ1`Q10O1Q1aQ1bQ1bQ1cg014GS33Q1`Q10O1Q1aQ1bQ1bQ1cQ1_Q1`Q10O1Q1aQ1bQ1bQ1cQ2^Q1`Q10O1Q1aQ1bQ1bQ1cf5O6Q1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q2\g014kS34g015RS35Q10Q2[Q10Q1XO2S36Q1gO3O4Q1jO7O7Q1_Q1`Q10O1Q1aQ1bQ1bQ1cQ2^Q1`Q10O1Q1aQ1bQ1bQ1cf6O6Q1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q2\Q34Q1gO4Q1jO7O7O7Q2_Q1bO1Q2ZQ1`Q10O1Q1aQ1bQ1bQ1cQ33Q1`Q10O1Q1aQ1bQ1bQ1cQ1_Q1`Q10O1Q1aQ1bQ1bQ1cQ2^Q1`Q10O1Q1aQ1bQ1bQ1cf7O6Q1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q2[Q10Q1;Q18O1O2S37Q34Q1fQ10Q1BO2S38O4Q1jO7O7Q1_Q1`Q10O1Q1aQ1bQ1bQ1cQ1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q38Q1hQ1gO4Q1jO7Q2^Q1`Q10O1Q1aQ1bQ1bQ1cf8O6O7O7Q2_Q1bO1Q2ZQ1`Q10O1Q1aQ1bQ1bQ1cQ1_Q1`Q10O1Q1aQ1bQ1bQ1cQ2^Q1`Q10O1Q1aQ1bQ1bQ1cf9O6Q1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q36Q1hQ38O4Q1jO7O7Q2_Q1bO1Q1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q2\g0165g016\Q10Q37Q1fQ10Q17Q18O1O2S39O3O4Q1jO7O8O8O8Q1mQ1rpB2121pB2122pB2123pB0126i294__x2pB0129i2:4__x3pB012:pB0127i2;4__p2pB012;i2<4__p3pB012<i2=4__p4pB012=i2>4__p5pB012>p-0p-0p-0p-0p-0Q10Q10Q10Q2rQ13f3Q1DQ10f0Q16f2Q15O2O3O2Q13f4Q1DQ10f0Q15O3O2O2Q2rQ13f6Q1DQ10f2Q1BO3O2Q13Q2tf7O2O2Q13f9Q1CO2Q2gf3Q1Hf4Q17Q18O1O2O2pB1000pB1000pB1000pB1126pB1129pB112:pB1127pB112;pB112<pB112=pB112>f0Q14Q15fSO2Q1DQ10f3Q15O3Q2sQ14Q16fSQ15O2S3:Q15O2Q2gQ15Q3:O2fSf3f1f2f4fNO;pB2124i2?2z4pB212?i2@2H4pB212@i2A2z3pB212Ai2B2H3pB212BO4Q2bQ2dQ25O2eO8Q13Q1DQ10Q1vQ20Q25Q15fNQ2Wf0O5S3;O1Q1HQ1vf0O1Q29Q2:Q2cO2O2O3Q11Q3;O1O2Q13Q1DQ10Q1vQ20Q25Q15fOQ1FfNQ1SO2f1O5S3<O1Q1HQ1vf1O1Q29Q2:Q16fOQ15O2O2O2O3Q11Q3<O1Q13Q1DQ10Q1vQ1{Q1FfOQ1MO2Q16fQQ17Q18O1O2Q1FfOQ1SO2S3=Q1{Q1FfOQ1GO2Q16fRQ17Q18O1O2S3>Q3=Q20Q25Q15fPQ3=f2O5O4O4S3?O1Q1HQ1HQ1HQ1HQ1vQ12fOO1O1Q28O2Q29Q2:fPO2O2Q2;Q10Q29Q2<f0Q2=Q2>Q1FfPQ1GO2Q16fSQ17Q18O1O2O2O1O2Q1HQ1EQ1FfPQ1SO2S3@f0O2Q2?f0O1O2S3AO2pB0125Q15Q2CO3O2Q2;Q10Q29Q2<f0Q2=Q2>Q1FfPQ1MO2Q3>O2O1O2Q3AO2pB0125Q15Q2CO3O2O3Q11Q3?O1O2f0Q1DQ10Q1vQ20Q25Q15fQQ3@f3O5O1Q1HQ1vf3O1Q29Q2:Q2wO2O2O3Q11Q20Q25Q15fRQ1FfQQ1SO2f4O5O1Q20Q25Q15fSQ1FfRQ1SO2f5O5Q2Dg017?S3BQ21Q22g018aO1Q2BO2S3CQ1FfSQ1GO2S3DQ16fVQ17Q18O1O2S3EQ15Q2}Q18O1Q1EQ3DQ15O2S3FQ15Q1oQ10g01:=S3GQ3FQ15O2S3HQ17Q1;Q1:Q1;Q1>O1O1O1O1S3IQ17Q1JO1S3Jn0100000020000Q1oQ10Q3HQ2:Q26n0100000020000Q1FfSQ1SO2S3Kf0fJQ1ZQ1[O1Q1\Q1[O1Q1]Q10O1Q1^Q10O1Q2`Q1mQ1rpB2121pB2122pB2123Q2af0pB2124S3LfJQ15O1Q3HQ1oQ1oQ14Q1oQ10f0Q2:Q26n0100000020000Q17Q1:Q1;Q1?O1O1O1S3MO2f0Q1ZQ1[O1Q1\Q1[O1Q1]Q10O1Q1^Q10O1Q1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q1fQ10Q2:O2Q1hQ1fQ10Q3MO2S3NO4Q1jO7Q1mQ1rpB2121pB2122pB2123Q14Q2:Q3MO2f0pB2124Q1ZQ1[O1Q1\Q1[O1Q1]Q10O1Q1^Q10O1Q1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q2OQ1hQ3NO4Q1jO7Q1mQ1rpB2121pB2122pB2123Q14Q26Q3MO2f0pB2124i2C1bn0112C00020101S3OpB212CO?Q1DQ2DQ1{Q3DQ3EQ3Kf0O4g01:ZS3PQ3KQ2>Q3DQ3EO2f0O3O3S3QeQ3Qg01<=S3RQ1FfTQ1GO2S3SQ16fWQ17Q18O1O2S3TQ10Q1ZQ1[O1Q1\Q1[O1Q2YQ1^Q10O1Q2ZQ1`Q10O1Q1aQ1bQ1bQ1cQ1_Q1`Q10O1Q1aQ1bQ1bQ1cQ1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q1gQ1hQ35Q10Q2\Q39O3S3UO4Q1jO7Q1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q3UQ1hQ1fQ10Q1@O2O4Q1jO7O7S3VQ2_Q1bO1Q3VO8Q1mQ1rpB2121pB2122pB2123pB0126S3WQ10Q13Q14Q15Q16f0Q17Q18O1O2S3XO2Q14Q3XQ1@O2O2Q13Q14Q15Q16f1Q17Q18O1O2S3YO2Q14Q3YQ1@O2O2pB1000pB1126S3Zf0fXfSO2pB2124fOfMO5g01=gS3[Q1ZQ2lO1Q2>Q3SQ3TO2O2g01?CS3\Q2>Q1FfUQ1GO2Q16fXQ17Q18O1O2O2S3]Q1ZQ2lO1Q1FfUQ1SO2S3^f2f3fJf0O7Q13Q1DQ10Q1vQ3PQ3^Q3]f2O3S3_O1Q1HQ1vf2O1g01@\S3`Q3^Q3]O2O2O3Q11Q3_O1O2Q13Q1DQ10Q1vQ3PQ1FfVQ1SO2S3aQ2>Q1FfVQ1GO2Q16fYQ17Q18O1O2S3bO2S3cf3O3S3dO1Q1HQ1vf3O1Q3`Q3aQ3cO2O2O3Q11Q3dO1Q13Q1DQ10Q1vQ1{Q1FfWQ1MO2Q3bQ1FfWQ1SO2S3eQ1{Q1FfWQ1GO2Q16fZQ17Q18O1O2S3fQ3ef4O4O4S3gO1Q1HQ1HQ1HQ1HQ1vQ12fWO1O1Q28O2Q29Q2:fXO2O2Q2;Q10Q29Q2<f0Q2=Q2>Q1FfXQ1GO2Q16f[Q17Q18O1O2O2S3hO1O2Q1HQ1EQ1FfXQ1SO2S3if0O2Q2?f0O1O2S3jO2pB0125Q15Q2CO3O2Q2;Q10Q29Q2<f0Q2=Q2>Q1FfXQ1MO2Q3fO2O1O2Q3jO2pB0125Q15Q2CO3O2O3Q11Q3gO1O2f0Q1DQ10Q1vQ3PQ3iQ3hf5O3O1Q1HQ1vf5O1Q3`Q3iQ3hO2O2O3Q11Q3PQ1FfYQ1SO2Q2>Q1FfYQ1GO2Q16f\Q17Q18O1O2O2f6O3O1Q3PQ1FfZQ1SO2Q2>Q1FfZQ1GO2Q16f]Q17Q18O1O2S3kO2f7O3Q2DQ3BQ3CQ1Ff[Q1MO2S3lQ3kQ15Q2}Q18O1Q1EQ3lQ15O2S3mQ15Q1oQ10Q3GQ3mQ15O2S3nQ3IQ3Jn0100000020000Q1oQ10Q3nQ2:Q26n0100000020000Q1Ff[Q1SO2S3of0fQQ3LfQQ15O1Q3nQ1oQ3OpB212CO?Q1DQ2DQ1{Q3lQ3kQ3of0O4Q3PQ3oQ2>Q3lQ3kO2f0O3O3S3peQ3pQ3RQ1Ff\Q1MO2S3qQ16f^Q17Q18O1O2S3rQ3WQ3Zf0f_fZO2pB2124fVfTO5Q3[Q1ZQ2lO1Q2>Q3qQ3rO2O2Q3\Q2>Q1Ff]Q1MO2Q16f_Q17Q18O1O2O2S3sQ1ZQ2lO1Q1Ff]Q1SO2S3tf2f3fRf0O7Q13Q1DQ10Q1vQ3PQ3tQ3sf2O3S3uO1Q1HQ1vf2O1Q3`Q3tQ3sO2O2O3Q11Q3uO1O2Q13Q1DQ10Q1vQ3PQ1Ff^Q1SO2S3vQ2>Q1Ff^Q1MO2Q16f`Q17Q18O1O2O2S3wf3O3S3xO1Q1HQ1vf3O1Q3`Q3vQ3wO2O2O3Q11Q3xO1Q13Q1DQ10Q1vQ1{Q1Ff_Q1MO2Q16faQ17Q18O1O2Q1Ff_Q1SO2S3yQ1{Q1Ff_Q1GO2Q16fbQ17Q18O1O2S3zQ3yf<O4O4S3{O1Q1HQ1HQ1HQ1HQ1vQ12f_O1O1Q28O2Q29Q2:f`O2O2Q2;Q10Q29Q2<f0Q2=Q2>Q1Ff`Q1GO2Q16fcQ17Q18O1O2S3|O2O1O2Q1HQ1EQ1Ff`Q1SO2S3}f0O2Q2?f0O1O2S3~O2pB0125Q15Q2CO3O2Q2;Q10Q29Q2<f0Q2=Q2>Q1Ff`Q1MO2Q3zO2S40O1O2Q3~O2pB0125Q15Q2CO3O2O3Q11Q3{O1O2f0Q1DQ10Q1vQ3PQ3}Q40f5O3O1Q1HQ1vf5O1Q3`Q3}Q40O2O2O3Q11Q3PQ1FfaQ1SO2Q2>Q1FfaQ1MO2Q3|O2f6O3O1g01B1S41Q2Df7Q2DQ13Q1DQ10Q1vQ1{Q1FfcQ1MO2S42Q16feQ17Q18O1O2S43Q1FfcQ1SO2S44f0O4S45O1Q1HQ1HQ1HQ1HQ1vQ12fcO1O1S46Q28O2Q29Q2:fdO2O2Q2;Q10Q29Q2<f0Q2=Q2>Q1FfdQ1GO2Q16fgQ17Q18O1O2O2O1O2Q1HQ1EQ1FfdQ1SO2f0O2Q2?f0O1O2S47O2S48pB0125Q15Q2CO3O2Q2;Q10Q29Q2<f0Q2=Q2>Q1FfdQ1MO2Q16ffQ17Q18O1O2S49O2O1O2Q47O2S4:pB0125Q15Q2CO3O2S4;O3Q11Q45O1O2pB012CQ41Q2DQ3PQ1FfbQ1SO2S4<Q2>Q1FfbQ1MO2S4=Q16fdQ17Q18O1O2S4>O2S4?f7O3S4@Q2DQ13Q1DQ10Q1vf0O1Q4;O3Q11f0O1O2pB012Cg01BOQ1DQ10Q1vQ4@O1S4AQ1HQ1HQ1HQ1HQ1vQ12fbO1O1S4BQ28O2Q29Q2:fcO2O2Q2;Q10Q29Q2<f0Q2=Q2>Q1FfcQ1GO2Q49O2S4CO1O2Q1HQ1EQ44f0O2Q2?f0O1O2S4DO2S4EpB0125Q15Q2CO3O2Q2;Q10Q29Q2<f0Q2=Q2>Q42Q43O2S4FO1O2Q4DO2S4GpB0125Q15Q2CO3O2S4HO3Q11Q4@O1Q41Q10Q1HQ1vf7O1Q3`Q4<Q4?O2S4IO2Q10Q1DQ10f0Q4;O3i2D1zpB012DQ41Q10Q1HQ1vf?O1Q3`Q4<Q2>Q1FfbQ1GO2S4JQ43O2S4KO2S4LO2Q10Q1DQ10Q1Hf0Q3`Q44Q4FO2S4MO2Q4;O3pB012DQ41Q10Q1HQ1vfEO1Q29Q2:Q16fcQ15O2O2S4NO2Q10Q1DQ10Q1HQ1Hf0Q3`Q44Q4CO2S4OO2Q4MO2Q4;O3pB012DQ41Q10Q1HQ1vfKO1Q26O2Q10Q1DQ10Q1HQ1HQ1Hf0Q29Q2:Q16fdQ15O2O2S4PO2Q4OO2Q4MO2Q4;O3pB012DQ41Q10Q1HQ1vfQO1Q1YO2Q10Q1DQ10Q1HQ1HQ1HQ1Hf0Q26O2Q4PO2Q4OO2Q4MO2Q4;O3pB012DQ41Q10Q1HQ4BQ1YO2S4QQ10Q1DQ10Q1HQ1HQ1HQ1HQ1Hf0Q1YO2Q26O2Q4PO2Q4OO2Q4MO2Q4;O3pB012DQ41Q10Q2;Q10Q4Ei2E1spB012EQ15Q2CO3S4RQ10Q1DQ10Q1HQ1HQ1HQ1HQ1HQ1HQ46Q1YO2Q1YO2Q26O2Q4PO2S4Sf0O2Q4MO2Q4;O3pB012DQ41Q10Q2;Q10Q4GpB012EQ15Q2CO3S4TQ10Q1DQ10Q1HQ1HQ4SQ2;Q10Q48pB012EQ15Q2CO3S4UO2f0O2Q4;O3pB012DQ1Zg01BjS4Vg01CJS4WQ10O1Q4WQ10O1O2S4XO1Q1\Q4XO1Q2xQ10Q46Q2xQ10fdQ2xQ10Q4UQ2xQ10Q2;Q10Q4:pB012EQ15Q2CO3Q1ZQ10O1O3O3O3O3Q1\Q10O1g01D4g01DcS4Yf0f1g01ERS4ZQ10Q4ZQ10Q4ZQ10Q4ZQ10Q4ZQ10Q4ZQ10g01F<S4[Q10Q18O2S4\g01FfS4]Q10Q1YO2S4^O3Q4^O3Q4]Q10Q26O2O3g01GPS4_Q10Q4]Q10Q2:O2S4`g01H:Q10Q4[Q10Q1;Q18O1O2S4aQ4]Q10Q15O2O3O3O3Q4[Q10Q1:Q18O1O2S4bO3Q4[Q10Q1<O2S4cO3S4dQ4ZQ10Q4ZQ10Q4ZQ10Q4ZQ10Q4\Q4]Q10Q28O2O3Q4_Q10Q4`Q4aO3O3Q4bO3Q4cO3S4eg01HdQ1qQ1DQ1og01I@Q10Q15Q17Q18O1Q1HQ29Q16g01J1S4fQ3Gg01JNS4gf1O:Q1\Q4VQ4VQ10g01JoO2g01KWQ10O1O2O1g01L?Q10Q3Gg01LeS4hQ10Q15Q17Q18O1Q1HQ29Q16Q4fQ3GQ4gQ4Yf0Q4dO<Q4hQ10Q15Q17Q18O1Q1HQ29Q16Q4fQ3GQ4gQ4Yf0Q4eO<O4i2F3lmppB212FQ1pO3dO7i2G7fv_listpB212Gi2H8hyp_listpB212HQ1DQ10Q1HQ1HQ1HQ1HQ1HQ4QQ1YO2Q26O2Q4NO2Q4RO2Q4TO2Q4HO3eQ4Ig01MRS4iQ4<Q4?Q1ZQ2lO1f5O4O6Q4LQ4iQ4<Q4KQ1ZQ2lO1f=O4O6Q1vfQO1fSO6Q1vfKO1fMO6Q1vfEO1fGO6Q1vf?O1fAO6Q1vf7O1f9O6Q4Af1O6f0O4Q1{Q4=Q4>Q4<f7O4S4jf6O6Q13Q1DQ10Q1vQ4jO1Q4HO3Q11Q4jO1O2eQ1{Q4JQ43Q4<f?O4f>O6i2I2V5pB012Ii2J2Z5pB012Jf1f0O2n2001000010121000000i2K1apB212Ki2L4HwfDpB212Li2M2EDpB212Mi2N2b4pB212Ni2O2V4pB012Oi2P2Z4pB012Pf1f0O2n2001000010121000000pB212Ki2Q4HwfLpB212Qi2R2ELpB212Ri2S2b3pB212Si2T2V3pB012Ti2U2Z3pB012Uf1f0O2n2001000010121000000pB212Ki2V2b2pB212Vi2W2V2pB012Wi2X2Z2pB012Xf1f0O2n2001000010121000000pB212Ki2Y2b1pB212Yi2Z2V1pB012Zi2[2Z1pB012[f1f0O2n2001000010121000000pB212Ki2\2b0pB212\i2]2V0pB012]i2^2Z0pB012^f1f0O2n2001000010121000000pB212KQ13Q1DQ10Q1vQ1{Q1Ff;Q1MO2Q16f=Q17Q18O1O2S4kQ1Ff;Q1SO2S4lQ1{Q1Ff;Q1GO2Q16f>Q17Q18O1O2S4mQ4lQ20Q25Q15f<Q4lQ1wQ16f<Q26O2Q26Q1wQ4kQ1YQ1xO3O3O5O4O4S4nO1Q1HQ1HQ1HQ1HQ1yQ28O2Q29Q2:f<O2O2Q2;Q10Q29Q2<f0Q2=Q2>Q1Ff<Q1GO2Q1|O2O1O2Q1HQ1EQ1Ff<Q1SO2f0O2Q2?f0O1O2S4oO2pB0125Q15Q2CO3O2Q2;Q10Q29Q2<f0Q2=Q2>Q1Ff<Q1MO2Q4mO2O1O2Q4oO2pB0125Q15Q2CO3O2S4pO3Q11Q4nO1O2eQ13Q1DQ10Q1vg01Nof>f=f<f;O4S4qO1Q4pO3Q11Q4qO1O2ei2_3HBLpB012_i2`4HnnDpB012`i2a4HnnLpB012ai2b4H15DpB012bi2c4H15LpB012ci2d3HgDpB012di2e3HgLpB012ei2f3HblpB012fi2g4HmcDpB012gi2h4HmcLpB012hi2i2HbpB012ipB012Ei2j7blcodespB012ji2k6dcodespB012ki2l6lcodespB012lo").
Qed.

Set Printing All.
Set Printing Fully Qualified.
Set Printing Depth 10000000000.
Set Printing Width 2000.
Print Assumptions send_all_trees_len.
Print Assumptions items_cost_regroup.
Print Assumptions emit_items_len.
