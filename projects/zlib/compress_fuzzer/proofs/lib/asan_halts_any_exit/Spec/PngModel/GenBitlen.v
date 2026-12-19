(* SPDX-License-Identifier: MIT *)
(** * GenBitlen — (B)'s UPPER half: every length [gen_bitlen] writes is at most
      [max_length], so the code-length tree's widths fit in 7 bits.

    (B) is HuffCover.v's sole residual.

    (B) IN FULL, as HuffCover states it: [build_bl_tree] gives every
    POSITIVE-FREQUENCY symbol a length in [1, 7].  Reading [gen_bitlen] against
    the code splits that cleanly, and the two halves have very different prices:

      (B-upper)  every length written is <= max_length.
                 TRACTABLE, and proved here.  Both passes CLAMP:
                 [gb_pass1] writes [if maxlen < dad+1 then maxlen else dad+1]
                 ([Trees.gb_pass1], zlib's own overflow test), and [gb_pass2] writes
                 [bits] which starts at [maxlen] and only decreases.  So the
                 bound is structural, not a consequence of the heap being right.

      (B-lower)  positive frequency => length >= 1.
                 HARD, and NOT proved here.  [gb_pass1] does give every symbol it
                 visits [bits >= 1] (the dad's length is >= 0 and [maxlen >= 1]),
                 so the arithmetic is free.  What is NOT free is that every
                 positive-frequency symbol IS visited: [gb_pass1] walks only
                 [heap[heap_max+1 .. HEAP_SIZE-1]], so the obligation is
                 **"[bt_init] puts every nonzero-frequency symbol into the heap
                 and [bt_loop] leaves it in that range"** — a heap invariant over
                 [bt_init] / [bt_force2] / [bt_heapify] / [bt_loop] /
                 [pqdownheap].  That is the genuinely expensive part of
                 build_tree and it is a different kind of proof from anything in
                 the code-construction layer.

    NAMING THE SPLIT IS THE POINT, again: (B) as one statement looked like "prove
    build_tree correct".  Split, one half falls out of two clamps and the other is
    a single named heap invariant, not started here.

    ONE MORE THING THE CLAMP BUYS, worth stating because it is not obvious: the
    upper bound holds WHETHER OR NOT the overflow adjustment runs.  zlib's
    [gb_adjust] exists to make the code KRAFT-VALID after clamping, not to make
    the lengths short — the clamp already did that.  So (B-upper) is independent
    of [gb_adjust]'s correctness, which is the hardest single function in the
    file. *)

(** NOTE.

    (B-lower), named in the header, IS PROVED:

      BtCover.bt_init_covers_all              the bt_init half
      PqDown.pqdownheap_preserves             + bt_heapify_preserves
      BtForce2.bt_force2_preserves            the append-only stage
      BtRoot.combine_loop_parks_every_symbol  bt_loop leaves it in range
      GbVisit.gen_bitlen_pos                  every parked symbol gets length >= 1

    and they are COMPOSED, not merely adjacent: [BuildChain.build_chain] concludes
    [1 <= t_len (ts_trees (gen_bitlen k s1) k) s0 <= sd_max_length k] from
    [t_freq (ts_trees s k) s0 <> 0].  That is (B) IN FULL, both halves, for any
    tree kind, and [BtTerm.build_tree_bl_final] is the heap-free instance of it. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import
  Base Bits Huff Trees.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_GenBitlen () := "I47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees3TSt00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees=sd_max_lengthK47Corelib7Numbers7BinNums8positive01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9GenBitlen8LenBoundC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees8ts_treesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9GenBitlen?LenBound_setlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees7ts_heapC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees:ts_heapmaxK47Corelib7Numbers7BinNums1Z01K47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega5Tauto8GFormula03K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic2eq00C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees8t_setlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees8gb_pass1C47Corelib4Init3Nat3addC56Stdlib6ZArith6BinInt1Z6to_natC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees9HEAP_SIZEK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees:ts_maxcodeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees=sd_extra_baseC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees8sd_extraC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees8sd_streeC56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees8arr_zeroC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees8MAX_BITSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees:ts_blcountC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees9ts_optlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees:ts_statlenI47Corelib4Init9Datatypes4prod00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees4Tree00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4zarrC56Stdlib6ZArith6BinInt1Z3eqbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees;set_statlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees:set_optlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees;set_blcountC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees8set_treeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees8gb_pass2C47Corelib4Init3Nat3mulC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees9gb_adjustK47Corelib4Init9Datatypes4prod01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9GenBitlen>gb_pass1_boundC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9GenBitlen8gb1_treeC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z8eqb_reflC47Corelib4Init5Logic8eq_ind_rK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees3TSt01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees:ts_heaplenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees8ts_depthC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees9ts_symbufC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees:ts_symnextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees:ts_matchesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees5ts_bwC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9GenBitlen>gb_pass2_boundC47Corelib4Init9Datatypes3fstC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees:gen_bitlen".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** Every length in the tree is within [0, m]. *)
Definition LenBound (t : Tree) (m : Z) : Prop := forall i, 0 <= t_len t i <= m.

Lemma t_len_setlen_same' : forall t i v, t_len (t_setlen t i v) i = u16 v.
Proof. intros t i v. unfold t_len, t_setlen. cbn [tr_dl]. apply zset_same. Qed.

Lemma t_len_setlen_other' : forall t i v j,
  j <> i -> t_len (t_setlen t i v) j = t_len t j.
Proof.
  intros t i v j H. unfold t_len, t_setlen. cbn [tr_dl]. apply zset_other. exact H.
Qed.

(** Writing a value inside the bound keeps the bound.  The [u16] is the identity
    because [m <= 15] — zlib's lengths are [ush] fields and the bound is what makes
    the truncation invisible, the same shape as everywhere else in this development. *)
Lemma LenBound_setlen : forall t m i v,
  LenBound t m -> 0 <= v <= m -> m <= 15 -> LenBound (t_setlen t i v) m.
Proof.
  intros t m i v Hb Hv Hm j.
  destruct (Z.eq_dec j i) as [->|Hne].
  - rewrite t_len_setlen_same'. unfold u16. rewrite Z.mod_small by lia. lia.
  - rewrite t_len_setlen_other' by lia. apply Hb.
Qed.

(** ** Pass 1 preserves the bound

    [Trees.gb_pass1]: [bits := if maxlen < dad+1 then maxlen else dad+1], which is
    zlib's overflow test doubling as a clamp.  Whichever branch is taken the value
    is at most [maxlen]. *)
Definition gb1_tree (r : Tree * zarr * Z * Z * Z) : Tree :=
  match r with (t, _, _, _, _) => t end.

Lemma gb_pass1_bound : forall fuel k hp maxc maxlen base extra stree h t blc ol sl ov,
  1 <= maxlen <= 15 ->
  LenBound t maxlen ->
  LenBound (gb1_tree (gb_pass1 fuel k hp maxc maxlen base extra stree
                               h t blc ol sl ov)) maxlen.
Proof.
  induction fuel as [|f IH];
    intros k hp maxc maxlen base extra stree h t blc ol sl ov Hm Hb.
  - cbn [gb_pass1 gb1_tree]. exact Hb.
  - cbn [gb_pass1].
    destruct (Z.leb HEAP_SIZE h); [exact Hb|].
    (* the clamped value is in range whichever branch the test takes *)
    assert (Hv : 0 <= (if Z.ltb maxlen (t_len t (t_dad t (hp h)) + 1)
                       then maxlen else t_len t (t_dad t (hp h)) + 1) <= maxlen).
    { destruct (Z.ltb maxlen (t_len t (t_dad t (hp h)) + 1)) eqn:E.
      - lia.
      - apply Z.ltb_ge in E. pose proof (Hb (t_dad t (hp h))) as Hd. lia. }
    assert (Hb' : LenBound (t_setlen t (hp h)
                    (if Z.ltb maxlen (t_len t (t_dad t (hp h)) + 1)
                     then maxlen else t_len t (t_dad t (hp h)) + 1)) maxlen)
      by (apply LenBound_setlen; [exact Hb | exact Hv | lia]).
    destruct (Z.ltb maxc (hp h)); apply IH; assumption.
Qed.

(** ** Pass 2 preserves the bound

    [gb_pass2] writes [bits], which starts at [maxlen] and only ever decreases,
    so the invariant is [1 <= bits <= maxlen]. *)
Lemma gb_pass2_bound : forall fuel hp maxc t blc bits n h ol maxlen,
  1 <= maxlen <= 15 -> 1 <= bits <= maxlen ->
  LenBound t maxlen ->
  LenBound (fst (gb_pass2 fuel hp maxc t blc bits n h ol)) maxlen.
Proof.
  induction fuel as [|f IH];
    intros hp maxc t blc bits n h ol maxlen Hm Hbits Hb.
  - cbn [gb_pass2 fst]. exact Hb.
  - cbn [gb_pass2].
    destruct (Z.eqb n 0).
    + destruct (Z.leb bits 1) eqn:E1; [exact Hb|].
      apply Z.leb_gt in E1. apply IH; try assumption; lia.
    + destruct (Z.ltb maxc (hp (h - 1))); [apply IH; assumption|].
      destruct (Z.eqb (t_len t (hp (h - 1))) bits); [apply IH; assumption|].
      apply IH; try assumption.
      apply LenBound_setlen; [exact Hb | lia | lia].
Qed.

(** ** (B-upper), at [gen_bitlen]

    Both branches of the overflow test are covered, so the bound does NOT depend
    on [gb_adjust] being right — only on the two clamps. *)
Theorem gen_bitlen_len_bound : forall k s,
  1 <= sd_max_length k <= 15 ->
  LenBound (ts_trees s k) (sd_max_length k) ->
  LenBound (ts_trees (gen_bitlen k s) k) (sd_max_length k).
Proof.
  ltac2:(KReplay.run1 (kr_t_GenBitlen ()) [] "p%1p%2p'2g0000S10g000NS11g001hS12g002CS13g002_S14g003=S15O1g003bS16f1O1O2Q13Q16f1O1Q14g005DS17Q17Q17Q15O1O1O1O1S18O2O2g005iS19g007JS1:f1f2O2Q16f2O1O2g008gQ1:f2f3O2S1;Q16f3O1g00:OS1<f2g00;kS1=f2O1O2S1>g00=JS1?f0p-0Q10g00=hS1@g00>HS1AO1g00?4S1BQ1AO1g00?TQ10f1O2S1Cg00@2S1DQ10O1g00@PS1Eg00A4S1FQ10O1g00A_S1Gg00B>S1HQ1Hg00B^S1Ig00C>S1JQ1FQ10O1Q1GQ1HQ1HQ1Ig00CbS1KQ1FQ10O1Q1GQ1HQ1HQ1Ig00DFS1LQ10g00E1S1MQ10Q14Q15O1O2g00ETS1Ng00F;Q10Q15O2S1OO4g00F^S1PO7S1Qg00G>Q1FQ10O1Q1GQ1HQ1HQ1If3O6S1RO7S1Sg00GbS1TQ1HO1Q1JQ1FQ10O1Q1GQ1HQ1HQ1IQ1KQ1FQ10O1Q1GQ1HQ1HQ1IQ1LQ10Q1MQ10Q1?O2S1UQ1NQ1UO4Q1PO7Q1KQ1FQ10O1Q1GQ1HQ1HQ1IQ1LQ10Q1UQ1NQ1OO4Q1PO7O7O8g00HDQ1FQ10O1Q1IO2S1Vg00Hff0f2g00IXS1Wg00J2S1Xg00JRS1YO2g00K2S1ZQ1Xg00KLf0f2O2Q1YO3dg00L8Q10Q1?f1O3O4S1[i204__ffpB2120i218__varmappB2121i225__witpB2122i234__x1pB0123i244__p1pB0124p-0Q10Q12Q13Q14Q15O1f0O2f1O2S1\Q12Q13Q1?Q1?O2Q13Q1?f1O2O2pB1000pB1123pB1124f0Q13Q16f4O1Q18O2Q16f4O1f2O3i257__arithpB2125p-0Q10Q1@Q1AO1Q1BQ1AO1Q1CQ1DQ10O1Q1EQ1FQ10O1Q1GQ1HQ1HQ1IQ1JQ1FQ10O1Q1GQ1HQ1HQ1IQ1RQ1KQ1FQ10O1Q1GQ1HQ1HQ1IQ1LQ10Q1OQ1NQ1MQ10Q18O2O4Q1PO7S1]O7Q1TQ1HO1Q1]O8Q1VQ1[pB2120pB2121pB2122pB0123pB0124p-0Q10Q12f1Q13f0Q18O2O2Q13f1Q18O2pB1000pB1123pB1124f0Q13Q14Q15O1Q16f4O1O2Q16f4O1f2O3pB2125O7Q19g00LWS1^Q1;Q1>Q1?O3Q16f3O1O2g00N4S1_g00OQS1`g00OhS1ag00PHS1bO1g00QfS1cg00RES1dO1O2S1ef4Q1<f3O1g00RdS1ff3f4O2Q16f4O1g00TCS1gf4O1g00UeS1hf4O1g00WBS1if4O1g00X_S1jQ1=f3O1Q14Q15O1O2Q1^Q1:f3f4O2Q1<f3Q1=f3O1O2Q1?O3g00Y<S1kQ1`Q1ag00ZYS1lO1Q1cQ1dO1O2S1mQ1?g00\6S1nf3O1O3g00]US1of3O1g00_3S1pf3O1Q1?O>g00`RS1qQ1qQ1qQ1qg00a2S1rg00bMS1sO2S1tQ10O2S1uQ10O2S1vQ10O2S1wQ1WQ1wf0O2Q1ZQ1wQ1_Q1ef5Q1<f4O1Q1ff4f5O2Q16f5O1Q1gf5O1Q1hf5O1Q1if5O1Q1jQ1=f4O1Q14Q15O1O2Q1^Q1:f4f5O2Q1<f4Q1=f4O1O2Q1?O3Q1kQ1mQ1?Q1nf4O1O3Q1of4O1Q1pf4O1Q1?O>f0O3Q1qQ1vQ10Q1ZQ1wQ1_Q1ef7Q1<f6O1Q1ff6f7O2Q16f7O1Q1gf7O1Q1hf7O1Q1if7O1Q1jQ1=f6O1Q14Q15O1O2Q1^Q1:f6f7O2Q1<f6Q1=f6O1O2Q1?O3Q1kQ1mQ1?Q1nf6O1O3Q1of6O1Q1pf6O1Q1?O>f0O3Q19Q1:Q1qQ1vQ10Q11f1Q1qQ1uQ10Q11f1Q1qQ1tQ10Q11f1Q1qQ1rQ1sQ11f1Q1XQ11g00ceS1xf6Q1?O2g00dBS1yf4g00ebS1zf2g00gAS1{f0g00haS1|f@f1f?O3O2O2O2Q1qQ1rQ10Q11g00j>S1}Q1`Q1`g00k[Q1cQ1cQ1dO1O1S1~Q1aQ1bO1O2Q1aQ1lO1O2Q1cQ1cQ1~O1O1O2S20Q1<f?O1Q1ff?f@O2f1g00l2S21Q1`Q1af6O1Q1cQ1dO1O2S22Q16f@O1f0f6O4Q16f@O1Q21Q22Q16f@O1f0f6Q16f@O1O5Q1bf2O9Q1yf6Q1zf0Q1{Q21Q1`Q1af8O1Q1cQ1dO1O2Q16fBO1f2f8O4Q1|fBf1fAO3S23O2O2O2i262r2i272t3i283ol2n2001126000120127128n0100000020001i292p1i2:2t2i2;4blc1n200112900012112:12;i2<2p0i2=3ol1n200112<00012112912=i2>1pi2?3sl1n200112>00012112<12?i2@1ri2A2ovn200112@00012112>12Af8O2Q16f8O1O2i2B2E1pB112Bf1Q1vQ1qQ1uQ10Q10Q1ZQ1wQ1_Q1ef;Q1<f:O1Q1ff:f;O2Q16f;O1Q1gf;O1Q1hf;O1Q1if;O1Q1jQ1=f:O1Q14Q15O1O2Q1^Q1:f:f;O2Q1<f:Q1=f:O1O2Q1?O3Q1kQ1mQ1?Q1nf:O1O3Q1of:O1Q1pf:O1Q1?O>g00mPS24Q1vQ10f1f0O4O3Q19Q1:Q1qQ1uQ10Q11f2Q1qQ1tQ10Q11f1Q1qQ1rQ1sQ11f1Q1XQ11Q1xf7Q1?O2Q1yf4Q1zf2Q1{f0Q23O2O2O2Q1qQ1rQ10Q11Q1}Q20Q1<fAO1Q1ffAfBO2f1Q21Q1`Q1af7O1Q1cQ1dO1O2S25Q16fBO1f0f7O4Q16fBO1Q21Q25Q16fBO1f0f7Q16fBO1O5Q1bf2O9Q1yf6Q1zf0Q1{Q21Q1`Q1af9O1Q1cQ1dO1O2S26Q16fDO1f2f9O4Q1|fDf1fCO3S27O2O2O2n2001126000120127128n0100000020001n200112900012112:12;n200112<00012112912=n200112>00012112<12?f<O2Q16f<O1O2pB112Bi2C1zpB112Cf0Q1uQ1qQ1tQ10Q10Q10Q1ZQ1wQ1_Q1ef?Q1<f>O1Q1ff>f?O2Q16f?O1Q1gf?O1Q1hf?O1Q1if?O1Q1jQ1=f>O1Q14Q15O1O2Q1^Q1:f>f?O2Q1<f>Q1=f>O1O2Q1?O3Q1kQ1mQ1?Q1nf>O1O3Q1of>O1Q1pf>O1Q1?O>Q24Q1vQ10Q24Q1uQ10f2f1O4f0O4O3Q19Q1:Q1qQ1tQ10Q11f3Q1qQ1rQ1sQ11f1Q1XQ11Q1xf5Q1?O2Q1yf6Q1zf2Q1{f0Q27O2O2O2Q1qQ1rQ10Q11Q1}Q20Q1<fCO1Q1ffCfDO2f1Q21Q1`Q1af5O1Q1cQ1dO1O2S28Q16fDO1f0f5O4Q16fDO1Q21Q28Q16fDO1f0f5Q16fDO1O5Q1bf2O9Q1yf8Q1zf0Q1{Q21Q25Q16fFO1f2f7O4Q1|fFf1fEO3S29O2O2O2n2001126000120127128n0100000020001n200112900012112:12;n200112<00012112912=f@O2Q16f@O1O2pB112BpB112CpB112Cf0Q1tQ1qQ1rQ1sQ10Q10Q10Q1ZQ1wQ1_Q1efCQ1<fBO1Q1ffBfCO2Q16fCO1Q1gfCO1Q1hfCO1Q1ifCO1Q1jQ1=fBO1Q14Q15O1O2Q1^Q1:fBfCO2Q1<fBQ1=fBO1O2Q1?O3Q1kQ1mQ1?Q1nfBO1O3Q1ofBO1Q1pfBO1Q1?O>Q24Q1vQ10Q24Q1uQ10Q24Q1tQ10f3f2O4f1O4f0O4O3Q19Q1:Q1qQ1rQ1sQ11f4Q1XQ11Q1xf3Q1?O2Q1yf4Q1zf5Q1{f0Q29O2O2O2Q1qQ1rQ10Q11Q1}Q20Q1<fEO1Q1ffEfFO2S2:f1Q21Q1`Q1af3O1Q1cQ1dO1O2S2;Q16fFO1f0f3O4Q16fFO1Q21Q2;Q16fFO1f0f3Q16fFO1O5Q1bf5O9Q1yf6Q1zf0Q1{Q21Q28Q16fHO1f2f5O4Q1|fHf1fGO3O2O2O2n2001126000120127128n0100000020001n200112900012112:12;fDO2Q16fDO1O2pB112BpB112CpB112CpB112Cf0Q1rQ1sQ10Q10Q10Q1ZQ1wQ1_Q1efFQ1<fEO1Q2:Q16fFO1Q1gfFO1Q1hfFO1Q1ifFO1Q1jQ1=fEO1Q14Q15O1O2Q1^Q1:fEfFO2Q1<fEQ1=fEO1O2Q1?O3Q1kQ1mQ1?Q1nfEO1O3Q1ofEO1Q1pfEO1Q1?O>Q24Q1vQ10Q24Q1uQ10Q24Q1tQ10Q24Q1rQ1sf4f3O4f2O4f1O4f0O4O3g00n0Q1efGQ1<fFO1Q1ffFfGO2S2<Q16fGO1Q1gfGO1Q1hfGO1Q1ifGO1Q1jQ1=fFO1Q14Q15O1O2S2=Q1^Q1:fFfGO2Q1<fFQ1=fFO1O2Q1?O3S2>Q1kQ1mQ1?Q1nfFO1O3S2?Q1ofFO1Q1pfFO1Q1?fEfCO@Q19g00oWS2@Q1_Q1efGQ1<fFO1Q2<Q16fGO1Q1gfGO1Q1hfGO1Q1ifGO1Q2=Q2>Q2?Q1ofFO1Q1pfFO1Q1?O>O1Q16fGO1O2g0118S2AQ1wQ1_Q1efHQ1<fGO1Q1ffGfHO2Q16fHO1Q1gfHO1Q1hfHO1Q1ifHO1Q1jQ1=fGO1Q14Q15O1O2Q1^Q1:fGfHO2Q1<fGQ1=fGO1O2Q1?O3Q1kQ1mQ1?Q1nfGO1O3Q1ofGO1Q1pfGO1Q1?O>Q1wQ19Q2@f0O1Q16fIO1O2pB012>f0Q24Q1vQ10Q24Q1uQ10Q24Q1tQ10Q24Q1rQ1sf6f5O4f4O4f3O4f2O4S2Bf1O6Q19Q2@Q2BO1Q16fHO1O2f0i2D1HpB212DpB212DQ19f5Q16fGO1O2Q1xf2Q1?O2Q1XQ1XQ19Q1:Q1XQ11f0Q1yf5Q1zf6Q1{f7Q1|fJf8fIO3O2O2O2S2CQ1qQ1rQ10Q11Q1}Q20Q1<fIO1Q1ffIfJO2f8Q21Q1`Q1af4O1Q1cQ1dO1O2S2DQ16fJO1f7f4O4Q16fJO1Q21Q2DQ16fJO1f7f4Q16fJO1O5Q1bf6O9S2EQ1yf7Q1zf0Q1{Q21Q22Q16fLO1f9f6O4S2FQ1|fLf1fKO3O2O2O2n2001126000120127128n0100000020001fJO2Q16fJO1O2f0g011TS2GfIO1Q1ZQ1XQ1xfIfIO2Q1YO3g0126S2HQ1XQ1YQ1XQ19Q1XQ1rf0f9Q1:fJfKO2n0100000020000Q16fKO1O2i2E1bpB012Ef2Q1xfJfJO2f0O6Q19Q1:g012TS2IQ1:Q2IQ1:Q2IQ1:Q2IQ10Q1XQ1rQ1xf0fKO2f9Q1:fJf0O2n0100000020000i2F1jpB012FQ1ffIO1Q1nfIO1Q1<fIO1g013nS2JfIO1Q1=fIO1g015MS2KfIO1g016jS2LfIO1g018HS2MfIO1Q1ofIO1Q1pfIO1g019gS2NfIO1g01;FS2OfIO1O=S2PO1Q1fQ2PO1f7Q1<Q2PO1Q2JQ2PO1Q1=Q2PO1Q2KQ2PO1Q2LQ2PO1Q2MQ2PO1Q1oQ2PO1Q1pQ2PO1Q2NQ2PO1Q2OQ2PO1O=S2QO1Q1fQ2QO1Q1nQ2QO1Q1<Q2QO1Q2JQ2QO1Q1=Q2QO1Q2KQ2QO1Q2LQ2QO1Q2MQ2QO1f6Q1pQ2QO1Q2NQ2QO1Q2OQ2QO1O=S2RO1Q1fQ2RO1Q1nQ2RO1Q1<Q2RO1Q2JQ2RO1Q1=Q2RO1Q2KQ2RO1Q2LQ2RO1Q2MQ2RO1Q1oQ2RO1f5Q2NQ2RO1Q2OQ2RO1O=fJO2Q16fJO1O2eQ19Q1:Q2CfJO2Q16fJO1O2ei2G2HkpB212GQ1}Q20Q1<fHO1Q1ffHfIO2f7Q21Q2;Q16fIO1f6f3O4Q16fIO1Q21Q2;Q16fIO1f6f3Q16fIO1O5Q1bf5O9Q1qQ1rQ10O2S2SQ1WQ2Sf0O2Q1ZQ2SQ2Ef0O3Q1qQ1rQ10Q1ZQ2SQ1}Q20Q1<fKO1Q1ffKfLO2f:Q2FQ16fLO1Q21Q22Q16fLO1f9f6Q16fLO1O5Q1bf8O9f0O3Q19Q1:Q1qQ1rQ10Q11f1Q1yf:Q1zf0Q1{Q21Q26Q16fOO1f<f9O4S2TQ1|fOf1fNO3O2O2O2n2001126000120127128fMO2Q16fMO1O2i2H2E2pB112Hf1Q1rQ10Q1ZQ2SQ1}Q20Q1<fNO1Q1ffNfOO2f=Q2TQ16fOO1Q21Q26Q16fOO1f<f9Q16fOO1O5Q1bf;O9Q24Q1rQ10f1f0O4O3g01<`Q20Q1<fOO1Q1ffOfPO2f>Q21Q1`Q1af:O1Q1cQ1dO1O2S2UQ16fPO1f=f:O4Q16fPO1Q21Q2UQ16fPO1f=f:Q16fPO1O5Q1bf<Q16fPO1fNO;Q12Q13Q14Q15O1Q16fPO1O2Q13Q16fPO1Q16fPO1O2O2Q19f?Q16fQO1O2Q19g01>GS2VQ1rQ10Q1}Q20Q1<fQO1Q1ffQfRO2f@Q21Q1`Q1af<O1Q1cQ1dO1O2S2WQ16fRO1f?f<O4S2XQ16fRO1Q21Q2WQ16fRO1f?f<Q16fRO1O5Q1bf>O9O3Q16fRO1O2pB1000pB1000Q2AQ2SQ1}Q20Q1<fPO1Q1ffPfQO2f?Q21Q1`Q1af;O1Q1cQ1dO1O2S2YQ16fQO1f>f;O4Q16fQO1Q21Q2YQ16fQO1f>f;Q16fQO1O5Q1bf=O9Q2SQ12Q13Q14Q15O1Q16fRO1O2Q13Q16fRO1Q16fRO1O2O2Q19fAQ16fSO1O2Q19Q2VQ1rQ10f2O3Q16fTO1O2pB1000pB1000pB012>f0Q24Q1rQ10f3f2O4f1O6Q12Q13Q14Q15O1Q16fQO1O2Q13Q16fQO1Q16fQO1O2O2Q19f@Q16fRO1O2Q19Q2VQ1rQ10Q24Q1rQ10f5f4O4O3Q16fSO1O2pB1000pB1000f0p-0Q10Q1@Q1AO1Q1BQ1AO1Q1CQ1DQ10O1Q1EQ1FQ10O1Q1GQ1HQ1HQ1IQ1SQ1TQ1HO1Q1JQ1FQ10O1Q1GQ1HQ1HQ1IQ1QQ1KQ1FQ10O1Q1GQ1HQ1HQ1IQ1LQ10Q1OQ1NQ1OO4Q1PO7O7O8Q1VQ1[pB2120pB2121pB2122pB0123pB0124p-0Q10Q1\Q12Q13Q14Q15O1f1O2Q13f1f1O2O2pB1000pB1123pB1124f0Q13Q16fSO1Q18O2Q16fSO1fQO3pB2125f:O2pB212DpB212DQ19f2Q16fPO1O2Q2GfQO1Q1ZQ1XQ1xfQfQO2Q1YO3Q2HQ1XQ1YQ1XQ19Q1XQ1rf0f5Q1:fRfSO2n0100000020000Q16fSO1O2pB012Ef1Q1xfRfRO2f0O6Q19Q1:Q2IQ1:Q2IQ1:Q2IQ1:Q2IQ10Q1XQ1rQ1xf0fSO2f5Q1:fRf0O2n0100000020000pB012FQ1ffQO1Q1nfQO1Q1<fQO1Q2JfQO1Q1=fQO1Q2KfQO1Q2LfQO1Q2MfQO1Q1ofQO1Q1pfQO1Q2NfQO1Q2OfQO1O=S2ZO1Q1fQ2ZO1Q2XQ1<Q2ZO1Q2JQ2ZO1Q1=Q2ZO1Q2KQ2ZO1Q2LQ2ZO1Q2MQ2ZO1Q1oQ2ZO1Q1pQ2ZO1Q2NQ2ZO1Q2OQ2ZO1O=S2[O1Q1fQ2[O1Q1nQ2[O1Q1<Q2[O1Q2JQ2[O1Q1=Q2[O1Q2KQ2[O1Q2LQ2[O1Q2MQ2[O1f3Q1pQ2[O1Q2NQ2[O1Q2OQ2[O1O=S2\O1Q1fQ2\O1Q1nQ2\O1Q1<Q2\O1Q2JQ2\O1Q1=Q2\O1Q2KQ2\O1Q2LQ2\O1Q2MQ2\O1Q1oQ2\O1f=Q2NQ2\O1Q2OQ2\O1O=fRO2Q16fRO1O2eQ19Q1:Q1yf=Q1zf3Q1{Q2XQ1|fRf4fQO3O2O2O2fRO2Q16fRO1O2epB212Gi2I3Ht3pB212IpB012HpB0128pB0127f1f0O2i2J1tn200112>01012112J12Cf0O1pB212HpB212>n0112E01020101pB212Ei2K3Ht2pB212KpB012BpB012ApB012?pB012=pB012;pB012:f1f0O2n200112>01012112J12CpB012>f1f0O2n200112>01012112>12CpB012>f1f0O2n200112>01012112>12CpB012>f1f0O2n200112>01012112>12Cf0O1pB212BpB212>i2L3Hb1pB212LQ19Q1:g01>df3f2O2f3O2Q16f3O1O2ei2M2HbpB012Mi2N2HmpB012Ni2O1spB012Oi2P1kpB012Po").
Qed.

(** ** The instance HuffCover wants

    The code-length tree's bound is [MAX_BL_BITS = 7] (Trees.v,
    [sd_max_length TK_BL]), which is exactly the [<= 7] in [CLCovers]. *)
Example bl_max_length_is_7 : sd_max_length TK_BL = 7.
Proof. reflexivity. Qed.

Corollary gen_bitlen_bl_le_7 : forall s,
  LenBound (ts_trees s TK_BL) 7 ->
  LenBound (ts_trees (gen_bitlen TK_BL s) TK_BL) 7.
Proof.
  intro s. rewrite <- bl_max_length_is_7.
  apply gen_bitlen_len_bound. rewrite bl_max_length_is_7. lia.
Qed.

(** And the other two trees, since the same clamp governs them at 15. *)
Example l_max_length_is_15 : sd_max_length TK_L = 15.
Proof. reflexivity. Qed.

Example d_max_length_is_15 : sd_max_length TK_D = 15.
Proof. reflexivity. Qed.

Print Assumptions gb_pass1_bound.
Print Assumptions gb_pass2_bound.
Print Assumptions gen_bitlen_len_bound.
Print Assumptions gen_bitlen_bl_le_7.
