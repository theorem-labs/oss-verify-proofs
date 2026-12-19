(* SPDX-License-Identifier: MIT *)
(** * EnoughFitsDesign — the ENOUGHFITS bridge-lemma STATEMENT PACK


    TARGET: EnoughFits_STMT of Gap7Strict.v (restated VERBATIM
    below).

    FINDING (machine-checked, [stmt_falsifier] below):
    EnoughFits_STMT without an entry cap is FALSE.  The band carries no cap on the
    ENTRIES of [l], and uncapped lengths are invisible to it_kraft's
    [1..15] window but NOT to [it_sort]: a length-47 entry writes
    through [offs 47 = 0] (zarr default — it_offs never touches index
    47) into the LOW work slots, clobbering sorted symbols.  Witness
    [1;2;2;47;47] at the LENS band: kraft-complete (the 47s do not
    contribute), PreGo, and trip 0 reads the clobbered work[1] as the
    next length (47), opens a sub-table with curr' = 45, and
    [it_enough] fires: it_loop 2 = Some (ItOverflow _).
    Gap7Strict's statement carries the
    per-arm entry cap ALREADY PRESENT in build_accepts_of_kraft_STMT's
    own premise band ([forall len, In len l -> (len <= 15)%nat]; the
    CODES arm needs none — it is overflow-immune, proven below).

    The interfaces: the assembly, the regime
    split, the regime-b arm, the main arm, the CODES arm (PROVEN).
    The working machinery, as sketches:
    the juncture abstraction, the chain accounting, the invariant, the
    step/guard/seed statements.  By design, no Qed is
    spent on bridge lemmas here; the only Qeds are the
    falsifier (decisive evidence), the CODES arm
    (trivial), and glue. *)

From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import
  Base Inftrees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import Gap7Strict.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import EnoughDP.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_EnoughFitsDesign () := "I47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4zarrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4ztblI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItCtx00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees4ItSt00I47Corelib4Init5Logic2eq00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItPre00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6it_preK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItPre04C56Stdlib6ZArith6BinInt1Z3eqbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees:it_findmaxK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7MAXBITSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees8it_countC56Stdlib6ZArith6BinInt1Z6to_natK47Corelib7Numbers7BinNums1Z01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base5zzeroI47Corelib4Init9Datatypes4bool00K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItPre02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4tsetC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base7mkCodeTK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees8it_kraftC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees=it_incompleteK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItPre01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees9it_enoughC56Stdlib6ZArith6BinInt1Z6shiftlC56Stdlib6ZArith6BinInt1Z3ltbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees:it_findminK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItPre03K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItCtx01C56Stdlib6ZArith6BinInt1Z3subC47Corelib4Init9Datatypes3sndC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7it_sortC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7it_offsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4zsetC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7CT_LENSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5lbaseC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees8CT_DISTSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5dbaseC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees4lextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees4dextK47Corelib7Numbers7BinNums8positive01K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees4ItSt01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6x_typeC47Corelib4Init5Logic6eq_indI47Corelib4Init5Logic5False00I47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C47Corelib4Init5Logic9False_indC47Corelib4Init5Logic7f_equalC56Stdlib6ZArith6BinInt1Z3gebC56Stdlib6ZArith6BinInt1Z3addK47Corelib4Init5Logic2eq01".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   0.  The statement without the entry cap.
   ========================================================================== *)

(* lens_of_list: defined in Gap7Strict. *)

(** The statement without the entry cap (falsified below).  The proved
    Gap7Strict.EnoughFits_STMT carries the lens_capped premise. *)
Definition EnoughFits_STMT_unrepaired : Prop :=
  forall ty (l : list nat) root0 c st,
    (ty = CT_CODES /\ (length l <= 19)%nat /\ root0 = 7
     \/ ty = CT_LENS /\ (length l <= 286)%nat /\ root0 = 9
     \/ ty = CT_DISTS /\ (length l <= 30)%nat /\ root0 = 6) ->
    it_pre ty (lens_of_list l) (Z.of_nat (length l)) root0 tnone
      = PreGo c st ->
    forall n t, it_loop n c st <> Some (ItOverflow t).

(* ==========================================================================
   1.  THE FALSIFIER (machine-checked).
   ========================================================================== *)

Definition bad_l : list nat := [1;2;2;47;47]%nat.

Lemma stmt_falsifier : ~ EnoughFits_STMT_unrepaired.
Proof.
  intro H.
  destruct (it_pre CT_LENS (lens_of_list bad_l) (Z.of_nat (length bad_l))
              9 tnone) as [| t0 | | c st] eqn:E;
    [ vm_compute in E; discriminate
    | vm_compute in E; discriminate
    | vm_compute in E; discriminate | ].
  assert (B : CT_LENS = CT_CODES /\ (length bad_l <= 19)%nat /\ 9 = 7
              \/ CT_LENS = CT_LENS /\ (length bad_l <= 286)%nat /\ 9 = 9
              \/ CT_LENS = CT_DISTS /\ (length bad_l <= 30)%nat /\ 9 = 6).
  { right; left. split; [reflexivity|]. split; [cbn; lia|reflexivity]. }
  specialize (H CT_LENS bad_l 9 c st B E 2%nat).
  vm_compute in E. injection E as Ec Est. subst c st.
  match goal with
  | H : forall t, ?loop <> Some (ItOverflow t) |- _ =>
      let r := eval vm_compute in loop in
      match r with
      | Some (ItOverflow ?tt) =>
          apply (H tt);
          vm_compute; reflexivity
      end
  end.
Qed.

(* ==========================================================================
   2.  THE CODES ARM (trivial; proven NOW, cap-free —
       CT_CODES is overflow-immune because it_enough has no CODES
       disjunct, Inftrees:106).
   ========================================================================== *)

Lemma it_enough_codes : forall u, it_enough CT_CODES u = false.
Proof. intro u. reflexivity. Qed.

Lemma it_pre_go_type : forall ty lens codes root0 t0 c st,
  it_pre ty lens codes root0 t0 = PreGo c st -> x_type c = ty.
Proof.
  ltac2:(KReplay.run1 (kr_t_EnoughFitsDesign ()) [] "p%1p%2p%3p%4p%5p%6p'2g0000S10g000NS11Q10Q10g001fg003>S12g004]S13g006;S14g006US15g0084f6f5f4f3f2O5g009RS16f1f0O2O3g00;1S17g00;NS18g00=0S19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19g00=OO1O1O1O1O1O1O1O1O1O1O1O1O1O1S1:O1S1;g00=nS1<g00?MS1=g00@mS1>f5O1g00AMS1?f6g00AkS1@O4O3Q1?O2g00CDS1AQ1AQ14Q15Q1AQ15f0g00CdS1Bg00ECS1CQ1Cf5Q1?g00F[g00H6S1Dg00HTS1EQ1EQ1EQ1EQ1EQ1Eg00I9S1FO1O1S1GO1S1HO1S1IO1O1S1JO1Q1DQ1FO1Q1?O3S1KO3Q1DQ1FO1Q1KO3O1S1Lg00I^S1MQ10Q15g00J@S1NQ1;Q1DQ1FO1Q1DQ1FO1Q1=Q1>f7O1Q1?f8Q1@O4S1OO4S1PQ1AQ15g00K`S1Qf:f0Q18Q1;Q1<Q1=Q1>f8O1Q1?f9Q1@O4S1RO3S1SO3g00MES1TQ1AQ15g00NdS1Uf:g00PES1VQ1DQ1FO1Q1AQ10g00PeS1WQ1AQ10Q1WQ1Sf7O2Q1Sf7n0100000020000S1Xg00QBS1YQ19Q1;O1S1ZQ1DQ1FO1Q1SQ1RO4S1[O2Q1[Q1Xn0100000020101S1\O2S1]O2g00RdS1^Q16g00TCS1_f:f8f9Q1\Q1Sg00UbS1`Q1]Q1DQ1FO1O2g00V?S1aQ11Q11g00V\S1bQ1>f8O1Q1?f9g00X;S1cQ1:Q1DQ1FO1Q1Rg00YZS1dQ1@Q1DQ1FO1Q1?O3S1eO4Q1@O5O3S1fQ1AQ11Q17f:g00[2S1gO2S1hg00\QS1iQ1AQ11Q17f:g00]nS1jO2S1kg00_NS1lQ1fn0100000020000n0100000020001Q1AQ11Q1hg00`kS1mQ1AQ11Q1kg00bGS1nQ1fn0100000020000n0100000020001Q1AQ10Q1hQ1Dg00ccS1oQ1EQ1JO1O1O1S1pQ1AQ10Q1kQ1?Q1DQ1EQ1EQ1oQ1EQ1FO1O1S1qO1S1rO1O1S1sn0100000020000n0100000020000O:g00dHS1tQ1?Q1?Q1[Q1?Q1\Q1?Q1DQ1oQ1oQ1oQ1oQ1oQ1oQ1oQ1oQ1oQ1oQ1oQ1oQ1oQ1oQ1oQ1oQ1oQ1oQ1oQ1oQ1oQ1oQ1oQ1oQ1oQ1oQ1oQ1oQ1oQ1oQ1oQ1FO1O1S1uO1S1vO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1wQ1]Q1[Q1Rf6O;O2n0100000020001n0100000020001Q1Ti201xi213lftn10112000021112100n0100000020001Q16f4f3O2S1xO3Q14Q10g00efS1yf5O1f:O3S1zi221HpB1122f0Q14Q15Q1BQ1CQ1Cf4Q1?Q1KO3Q1DQ1FO1Q1KO3O1Q16f3f2O2S1{O3g00gDS1|Q15Q1LQ15Q15p-0f0g00g`S1}g00h=S1~Q1}Q1}i231ii241ti251ci262stn01123000400101240020125126i271epB0127g00hYS20Q1xf0O6Q1}g00i5S21Q1zf0O2i282H0pB2128pB0122Q14Q15Q1MQ10Q15Q1NQ1;Q1DQ1FO1Q1DQ1FO1Q1=Q1>f6O1Q1?f7Q1@O4O4Q1AQ15Q1Qf9f0Q18Q1;Q1<Q1OO3S22O3Q1TQ1AQ15Q1Uf9Q1VQ1DQ1FO1Q1AQ10Q1WQ1AQ10Q1WQ22f6O2Q22f6n0100000020000S23Q1YQ1ZQ1DQ1FO1Q22Q1OO4S24O2Q24Q23n0100000020101S25O2S26O2Q1^Q16Q1_f9f7f8Q25Q22Q1`Q26Q1DQ1FO1O2Q1aQ11Q11Q1bQ1>f7O1Q1?f8Q1cQ1:Q1DQ1FO1Q1OQ1eO4Q1@O5O3S27Q1AQ11Q17f9Q1gO2S28Q1iQ1AQ11Q17f9Q1jO2S29Q1lQ27n0100000020000n0100000020001Q1AQ11Q28Q1mQ1AQ11Q29Q1nQ27n0100000020000n0100000020001Q1AQ10Q28Q1pQ1AQ10Q29Q1?Q1sn0100000020000n0100000020000O:Q1tQ1?Q1?Q24Q1?Q25Q1?Q1wQ26Q24Q1Of5O;O2n0100000020001n0100000020001Q1Tn10112000021112100Q1{O3Q1PQ1MQ10O1Q1MQ10Q14Q15Q1MQ10Q15f0Q1AQ15Q1Qf<f0Q18Q1;Q1<Q1=Q1>f:O1Q1?f;Q1@O4S2:O3S2;O3Q1TQ1AQ15Q1Uf<Q1VQ1DQ1FO1Q1AQ10Q1WQ1AQ10Q1WQ2;f9O2Q2;f9n0100000020000S2<Q1YQ1ZQ1DQ1FO1Q2;Q2:O4S2=O2Q2=Q2<n0100000020101S2>O2S2?O2Q1^Q16Q1_f<f:f;Q2>Q2;Q1`Q2?Q1DQ1FO1O2Q1aQ11Q11Q1bQ1>f:O1Q1?f;Q1cQ1:Q1DQ1FO1Q2:Q1eO4Q1@O5O3S2@Q1AQ11Q17f<Q1gO2S2AQ1iQ1AQ11Q17f<Q1jO2S2BQ1lQ2@n0100000020000n0100000020001Q1AQ11Q2AQ1mQ1AQ11Q2BQ1nQ2@n0100000020000n0100000020001Q1AQ10Q2AQ1pQ1AQ10Q2BQ1?Q1sn0100000020000n0100000020000O:Q1tQ1?Q1?Q2=Q1?Q2>Q1?Q1wQ2?Q2=Q2:f8O;O2n0100000020001n0100000020001S2CQ1Tn10112000021112100Q16f6f5O2S2DO3Q14Q10Q1yf7O1f<O3S2EpB1122f0Q10Q14Q15Q2CQ16f7f6O2O3Q1Qf=f1Q18Q1;Q1<Q1=Q1>f;O1Q1?f<Q1@O4O3O3Q1AQ1AQ14Q15Q1AQ15f0Q1TQ1AQ15Q1Uf?Q1VQ1DQ1FO1Q1AQ10Q1WQ1AQ10Q1WQ18Q1;Q1<Q1=Q1>f=O1Q1?f>Q1@O4S2FO3S2Gf<O2Q2Gf<n0100000020000S2HQ1YQ1ZQ1DQ1FO1Q2GQ2FO4S2IO2Q2IQ2Hn0100000020101S2JO2S2KO2S2LQ1^Q16Q1_f?f=f>Q2JQ2GQ1`Q2KQ1DQ1FO1O2Q1aQ11Q11Q1bQ1>f=O1Q1?f>Q1cQ1:Q1DQ1FO1Q2FQ1eO4Q1@O5O3S2MQ1AQ11Q17f?Q1gO2S2NQ1iQ1AQ11Q17f?Q1jO2S2OQ1lQ2Mn0100000020000n0100000020001Q1AQ11Q2NQ1mQ1AQ11Q2OQ1nQ2Mn0100000020000n0100000020001Q1AQ10Q2NQ1pQ1AQ10Q2OQ1?Q1sn0100000020000n0100000020000O:Q1tQ1?Q1?Q2IQ1?Q2JQ1?Q1wQ2KQ2IQ2Ff;O;O2n0100000020001n0100000020001Q16f:f9O2S2PO3Q14Q10Q1yf;O1f@O3S2QpB1122f0Q14Q15Q1TQ16f9f8O2S2RO3Q1|Q15Q1TQ15Q15p-0f0Q1~Q1}Q1}Q1}n01123000400101240020125126pB0127S2SQ20Q2Pf0O6Q1}Q21Q2Qf0O2pB2128pB0122Q14Q15Q1AQ15Q1Uf>Q1VQ1DQ1FO1Q1AQ10Q1WQ1AQ10Q1WQ18Q1;Q1<Q1=Q1>f<O1Q1?f=Q1@O4S2TO3S2Uf;O2Q2Uf;n0100000020000S2VQ1YQ1ZQ1DQ1FO1Q2UQ2TO4S2WO2Q2WQ2Vn0100000020101S2XO2S2YO2Q1^Q16Q1_f>f<f=Q2XQ2UQ1`Q2YQ1DQ1FO1O2Q1aQ11Q11Q1bQ1>f<O1Q1?f=Q1cQ1:Q1DQ1FO1Q2TQ1eO4Q1@O5O3S2ZQ1AQ11Q17f>Q1gO2S2[Q1iQ1AQ11Q17f>Q1jO2S2\Q1lQ2Zn0100000020000n0100000020001Q1AQ11Q2[Q1mQ1AQ11Q2\Q1nQ2Zn0100000020000n0100000020001Q1AQ10Q2[Q1pQ1AQ10Q2\Q1?Q1sn0100000020000n0100000020000O:Q1tQ1?Q1?Q2WQ1?Q2XQ1?Q1wQ2YQ2WQ2Tf:O;O2n0100000020001Q2RO3Q2LQ1AQ1AQ14Q15Q1AQ15f0Q1^Q16Q1_fAf?f@Q1AQ10Q1WQ1AQ10Q1WQ18Q1;Q1<Q1=Q1>f?O1Q1?f@Q1@O4S2]O3S2^f>O2Q2^f>n0100000020000S2_Q1YQ1ZQ1DQ1FO1Q2^Q2]O4S2`O2Q2`Q2_n0100000020101S2aQ2^Q1`Q1VQ1DQ1FO1Q2aO2S2bQ1DQ1FO1O2Q1aQ11Q11Q1bQ1>f?O1Q1?f@Q1cQ1:Q1DQ1FO1Q2]Q1eO4Q1@O5O3S2cQ1AQ11Q17fAQ1gO2S2dQ1iQ1AQ11Q17fAQ1jO2S2eQ1lQ2cn0100000020000n0100000020001Q1AQ11Q2dQ1mQ1AQ11Q2eQ1nQ2cn0100000020000n0100000020001Q1AQ10Q2dQ1pQ1AQ10Q2eQ1?Q1sn0100000020000n0100000020000O:Q1tQ1?Q1?Q2`Q1?Q2aQ1?Q1wQ2bQ2`Q2]f=O;O2S2fn0100000020001Q16f<f;O2S2gO3Q14Q10Q1yf=O1fBO3S2hpB1122f0Q14Q15Q1^Q16f;f:O2S2iO3Q1|Q15Q1^Q15Q15p-0f0Q1}Q1}Q1~Q1}n01123000400101240020125126pB0127Q20Q2gf0O6Q1}Q21Q2hf0O2pB2128pB0122Q14Q15Q16Q1_f@f>f?Q1AQ10Q1WQ1AQ10Q1WQ18Q1;Q1<Q1=Q1>f>O1Q1?f?Q1@O4S2jO3S2kf=O2Q2kf=n0100000020000S2lQ1YQ1ZQ1DQ1FO1Q2kQ2jO4S2mO2Q2mQ2ln0100000020101S2nQ2kQ1`Q1VQ1DQ1FO1Q2nO2S2oQ1DQ1FO1O2Q1aQ11Q11Q1bQ1>f>O1Q1?f?Q1cQ1:Q1DQ1FO1Q2jQ1eO4Q1@O5O3S2pQ1AQ11Q17f@Q1gO2S2qQ1iQ1AQ11Q17f@Q1jO2S2rQ1lQ2pn0100000020000n0100000020001Q1AQ11Q2qQ1mQ1AQ11Q2rQ1nQ2pn0100000020000n0100000020001Q1AQ10Q2qQ1pQ1AQ10Q2rQ1?Q1sn0100000020000n0100000020000O:Q1tQ1?Q1?Q2mQ1?Q2nQ1?Q1wQ2oQ2mQ2jf<O;O2Q2iO3g00iTS2sQ15Q13Q15Q15Q13f0Q1tQ1?Q1?Q1YQ1ZQ1DQ1FO1Q18Q1;Q1<Q1=Q1>f@O1Q1?fAQ1@O4S2tO3S2uQ2tO4S2vQ1?Q1AQ10Q1WQ1AQ10Q1WQ2uf?O2Q2uf?n0100000020000S2wQ2vO2Q2vQ2wn0100000020101S2xQ1?Q1wQ1VQ1DQ1FO1Q2xO2S2yQ2vQ2tf>O;S2zQ1tQ1?Q1?Q1YQ1ZQ1DQ1FO1Q18Q1;Q1<Q1=Q1>fAO1Q1?fBQ1@O4S2{O3S2|Q2{O4S2}Q1?Q1AQ10Q1WQ1AQ10Q1WQ2|f@O2Q2|f@n0100000020000S2~Q2}O2Q2}Q2~n0100000020101S30Q1?Q1wQ1VQ1DQ1FO1Q30O2S31Q2}Q2{f?O;Q2zf0n01123000401111240120125126pB0127Q2fQ2gf0O6Q14Q13Q1tQ1?Q1?Q1AQ10g00j1S32Q1DQ1FO1Q1AQ10Q17Q1=Q1>f?O1Q1?f@Q1@Q1<O5Q1?O2Q1AQ10Q17Q1=Q1>f?O1Q1?f@Q1@Q1DQ1EQ1uO1O1S33O5Q1?O2S34Q1AQ10Q17Q1=Q1>f?O1Q1?f@Q1@Q1DQ1oQ1EQ1oQ1FO1O1S35O1O1S36O5Q1?O2S37Q1AQ10Q17Q1=Q1>f?O1Q1?f@Q1@Q1DQ1EQ35O1O1S38O5Q1?O2S39Q1AQ10Q17Q1=Q1>f?O1Q1?f@Q1@Q1DQ1oQ1qO1O1S3:O5Q1?O2S3;Q1AQ10Q17Q1=Q1>f?O1Q1?f@Q1@Q1DQ1rO1S3<O5Q1?O2S3=Q1AQ10Q17Q1=Q1>f?O1Q1?f@Q1@Q1DQ1oQ1GO1O1S3>O5Q1?O2S3?Q1AQ10Q17Q1=Q1>f?O1Q1?f@Q1@Q1DQ1HO1S3@O5Q1?O2S3AQ1AQ10Q17Q1=Q1>f?O1Q1?f@Q1@Q1DQ1uO1S3BO5Q1?O2S3CQ1AQ10Q17Q1=Q1>f?O1Q1?f@Q1@Q1DQ35O1S3DO5Q1?O2S3EQ1AQ10Q17Q1=Q1>f?O1Q1?f@Q1@Q1DQ1qO1S3FO5Q1?O2S3GQ1AQ10Q17Q1=Q1>f?O1Q1?f@Q1@Q1DQ1GO1S3HO5Q1?O2S3IQ1AQ10Q17Q1=Q1>f?O1Q1?f@Q1@Q1DQ1oQ1FO1O1S3JO5Q1?O2S3KQ1AQ10Q17Q1=Q1>f?O1Q1?f@Q1@Q1DQ1EQ1FO1O1S3LO5Q1?O2S3MQ1AQ10Q17Q1=Q1>f?O1Q1?f@Q1@Q1DQ1FO1O5Q1?O2S3NQ1?Q1DQ1FO1n0100000020000Q3Ln0100000020000Q3Jn0100000020000Q3Hn0100000020100Q3Fn0100000020100Q3Dn0100000020100Q3Bn0100000020100Q3@n0100000020100Q3>n0100000020100Q3<n0100000020100Q3:n0100000020100Q38n0100000020100Q36n0100000020100Q33n0100000020100Q1<n0100000020100S3OO2Q3OQ1AQ10Q3NQ1AQ10Q32Q3LQ3OO2Q3OQ1AQ10Q3MQ1AQ10Q32Q3JQ3OO2Q3OQ1AQ10Q3KQ1AQ10Q32Q3HQ3OO2Q3OQ1AQ10Q3IQ1AQ10Q32Q3FQ3OO2Q3OQ1AQ10Q3GQ1AQ10Q32Q3DQ3OO2Q3OQ1AQ10Q3EQ1AQ10Q32Q3BQ3OO2Q3OQ1AQ10Q3CQ1AQ10Q32Q3@Q3OO2Q3OQ1AQ10Q3AQ1AQ10Q32Q3>Q3OO2Q3OQ1AQ10Q3?Q1AQ10Q32Q3<Q3OO2Q3OQ1AQ10Q3=Q1AQ10Q32Q3:Q3OO2Q3OQ1AQ10Q3;Q1AQ10Q32Q38Q3OO2Q3OQ1AQ10Q39Q1AQ10Q32Q36Q3OO2Q3OQ1AQ10Q37Q1AQ10Q32Q33Q3OO2Q3OQ1AQ10Q34Q1AQ10Q32Q1DQ1vO1S3PQ3OO2Q3OQ1AQ10Q17Q1=Q1>f?O1Q1?f@Q1@Q3PO5Q1?O2Q1AQ10Q32Q1DQ1IO1S3QQ3OO2Q3OQ1AQ10Q17Q1=Q1>f?O1Q1?f@Q1@Q3QO5Q1?O2Q3OQ3Qn0100000020100n0100000020101Q3Pn0100000020100n0100000020101Q33n0100000020100n0100000020101Q36n0100000020100n0100000020101Q38n0100000020100n0100000020101Q3:n0100000020100n0100000020101Q3<n0100000020100n0100000020101Q3>n0100000020100n0100000020101Q3@n0100000020100n0100000020101Q3Bn0100000020100n0100000020101Q3Dn0100000020100n0100000020101Q3Fn0100000020100n0100000020101Q3Hn0100000020100n0100000020101Q3Jn0100000020100n0100000020101Q3Ln0100000020100n0100000020101Q1DQ1FO1n0100000020100n0100000020101S3RQ1?Q1AQ10Q1WQ1AQ10Q1WQ3Of>O2Q3Of>n0100000020100S3SQ3RO2Q3RQ3Sn0100000020101S3TQ1?Q1wQ1VQ1DQ1FO1Q3TO2Q3RQ2]f=O;f;O3Q2sQ15Q12Q15Q15Q12f0Q1_fCfAfBQ30Q2|Q1`Q31Q1DQ1FO1O2Q1aQ11Q11Q1bQ1>fAO1Q1?fBQ1cQ1:Q1DQ1FO1Q2{Q1eO4Q1@O5O3S3UQ1AQ11Q17fCQ1gO2S3VQ1iQ1AQ11Q17fCQ1jO2S3WQ1lQ3Un0100000020000n0100000020001Q1AQ11Q3VQ1mQ1AQ11Q3WQ1nQ3Un0100000020000n0100000020001Q1AQ10Q3VQ1pQ1AQ10Q3WQ1?Q1sn0100000020000n0100000020000S3XO:S3YQ1_fDfBfCQ1AQ10Q1WQ1AQ10Q1WQ18Q1;Q1<Q1=Q1>fBO1Q1?fCQ1@O4S3ZO3S3[fAO2Q3[fAn0100000020000S3\Q1YQ1ZQ1DQ1FO1Q3[Q3ZO4S3]O2Q3]Q3\n0100000020101S3^Q3[Q1`Q1VQ1DQ1FO1Q3^O2Q1DQ1FO1O2Q1aQ11Q11Q1bQ1>fBO1Q1?fCQ1cQ1:Q1DQ1FO1Q3ZQ1eO4Q1@O5O3S3_Q1AQ11Q17fDQ1gO2S3`Q1iQ1AQ11Q17fDQ1jO2S3aQ1lQ3_n0100000020000n0100000020001Q1AQ11Q3`Q1mQ1AQ11Q3aQ1nQ3_n0100000020000n0100000020001Q1AQ10Q3`Q1pQ1AQ10Q3aQ1?Q1sn0100000020000n0100000020000O:Q3Yf1n01123000401111240120125126pB0127Q16Q1_fBf@fAQ2xQ2uQ1`Q2yQ1DQ1FO1O2Q1aQ11Q11Q1bQ1>f@O1Q1?fAQ1cQ1:Q1DQ1FO1Q2tQ1eO4Q1@O5O3S3bQ1AQ11Q17fBQ1gO2S3cQ1iQ1AQ11Q17fBQ1jO2S3dQ1lQ3bn0100000020000n0100000020001Q1AQ11Q3cQ1mQ1AQ11Q3dQ1nQ3bn0100000020000n0100000020001Q1AQ10Q3cQ1pQ1AQ10Q3dQ1?Q1sn0100000020000n0100000020000S3eO:Q2zO2Q16f=f<O2f1O6Q14Q12Q1_fBf@fAQ1AQ10Q1WQ1AQ10Q1WQ1AQ10Q17Q1=Q1>f@O1Q1?fAQ1@Q1<O5Q1?O2Q1AQ10Q17Q1=Q1>f@O1Q1?fAQ1@Q33O5S3fQ1?O2S3gQ1AQ10Q17Q1=Q1>f@O1Q1?fAQ1@Q36O5S3hQ1?O2S3iQ1AQ10Q17Q1=Q1>f@O1Q1?fAQ1@Q38O5S3jQ1?O2S3kQ1AQ10Q17Q1=Q1>f@O1Q1?fAQ1@Q3:O5S3lQ1?O2S3mQ1AQ10Q17Q1=Q1>f@O1Q1?fAQ1@Q3<O5S3nQ1?O2S3oQ1AQ10Q17Q1=Q1>f@O1Q1?fAQ1@Q3>O5S3pQ1?O2S3qQ1AQ10Q17Q1=Q1>f@O1Q1?fAQ1@Q3@O5S3rQ1?O2S3sQ1AQ10Q17Q1=Q1>f@O1Q1?fAQ1@Q3BO5S3tQ1?O2S3uQ1AQ10Q17Q1=Q1>f@O1Q1?fAQ1@Q3DO5S3vQ1?O2S3wQ1AQ10Q17Q1=Q1>f@O1Q1?fAQ1@Q3FO5S3xQ1?O2S3yQ1AQ10Q17Q1=Q1>f@O1Q1?fAQ1@Q3HO5S3zQ1?O2S3{Q1AQ10Q17Q1=Q1>f@O1Q1?fAQ1@Q3JO5S3|Q1?O2S3}Q1AQ10Q17Q1=Q1>f@O1Q1?fAQ1@Q3LO5S3~Q1?O2S40Q1AQ10Q17Q1=Q1>f@O1Q1?fAQ1@Q1DQ1FO1O5S41Q1?O2S42Q1?Q1DQ1FO1n0100000020000Q3Ln0100000020000Q3Jn0100000020000Q3Hn0100000020100Q3Fn0100000020100Q3Dn0100000020100Q3Bn0100000020100Q3@n0100000020100Q3>n0100000020100Q3<n0100000020100Q3:n0100000020100Q38n0100000020100Q36n0100000020100Q33n0100000020100Q1<n0100000020100S43f?O2Q43f?n0100000020100S44Q1AQ10Q32Q1DQ1FO1Q43O2Q43Q1AQ10Q42Q1AQ10Q32Q3LQ43O2Q43Q1AQ10Q40Q1AQ10Q32Q3JQ43O2Q43Q1AQ10Q3}Q1AQ10Q32Q3HQ43O2Q43Q1AQ10Q3{Q1AQ10Q32Q3FQ43O2Q43Q1AQ10Q3yQ1AQ10Q32Q3DQ43O2Q43Q1AQ10Q3wQ1AQ10Q32Q3BQ43O2Q43Q1AQ10Q3uQ1AQ10Q32Q3@Q43O2Q43Q1AQ10Q3sQ1AQ10Q32Q3>Q43O2Q43Q1AQ10Q3qQ1AQ10Q32Q3<Q43O2Q43Q1AQ10Q3oQ1AQ10Q32Q3:Q43O2Q43Q1AQ10Q3mQ1AQ10Q32Q38Q43O2Q43Q1AQ10Q3kQ1AQ10Q32Q36Q43O2Q43Q1AQ10Q3iQ1AQ10Q32Q33Q43O2Q43Q1AQ10Q3gQ1AQ10Q32Q3PQ43O2Q43Q1AQ10Q17Q1=Q1>f@O1Q1?fAQ1@Q3PO5Q1?O2Q1AQ10Q32Q3QQ43O2Q43Q1AQ10Q17Q1=Q1>f@O1Q1?fAQ1@Q3QO5Q1?O2Q43Q3Qn0100000020100n0100000020101Q3Pn0100000020100n0100000020101Q33n0100000020100n0100000020101Q36n0100000020100n0100000020101Q38n0100000020100n0100000020101Q3:n0100000020100n0100000020101Q3<n0100000020100n0100000020101Q3>n0100000020100n0100000020101Q3@n0100000020100n0100000020101Q3Bn0100000020100n0100000020101Q3Dn0100000020100n0100000020101Q3Fn0100000020100n0100000020101Q3Hn0100000020100n0100000020101Q3Jn0100000020100n0100000020101Q3Ln0100000020100n0100000020101Q1DQ1FO1n0100000020100n0100000020101S45O2Q45Q44n0100000020101S46Q43Q1`Q1VQ1DQ1FO1Q46O2Q1DQ1FO1O2Q1aQ11Q11Q1bQ1>f@O1Q1?fAQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1eQ3LQ41O3S47Q3Jg00jNS48Q1dQ1eQ3LQ41Q3LO4Q3~O2S49O3S4:Q3HQ48Q1dQ47Q3JQ49Q3JO4Q3|O2S4;O3S4<Q3FQ48Q1dQ4:Q3HQ4;Q3HO4Q3zO2S4=O3S4>Q3DQ48Q1dQ4<Q3FQ4=Q3FO4Q3xO2S4?O3S4@Q3BQ48Q1dQ4>Q3DQ4?Q3DO4Q3vO2S4AO3S4BQ3@Q48Q1dQ4@Q3BQ4AQ3BO4Q3tO2S4CO3S4DQ3>Q48Q1dQ4BQ3@Q4CQ3@O4Q3rO2S4EO3S4FQ3<Q48Q1dQ4DQ3>Q4EQ3>O4Q3pO2S4GO3S4HQ3:Q48Q1dQ4FQ3<Q4GQ3<O4Q3nO2S4IO3S4JQ38Q48Q1dQ4HQ3:Q4IQ3:O4Q3lO2S4KO3S4LQ36Q48Q1dQ4JQ38Q4KQ38O4Q3jO2S4MO3S4NQ33Q48Q1dQ4LQ36Q4MQ36O4Q3hO2S4OO3Q3PQ48Q1dQ4NQ33Q4OQ33O4Q3fO2O3Q1@O5O3S4PQ1AQ11Q3cQ1iQ1AQ11Q3dQ1lQ4Pn0100000020001n0100000020001Q1AQ11Q3cQ1mQ1AQ11Q3dQ1nQ4Pn0100000020001n0100000020001Q3eO:f=O3Q14Q12Q1_fCfAfBQ1AQ10Q1WQ1AQ10Q1WQ1AQ10Q17Q1=Q1>fAO1Q1?fBQ1@Q1<O5Q1?O2Q1AQ10Q17Q1=Q1>fAO1Q1?fBQ1@Q33O5S4QQ1?O2S4RQ1AQ10Q17Q1=Q1>fAO1Q1?fBQ1@Q36O5S4SQ1?O2S4TQ1AQ10Q17Q1=Q1>fAO1Q1?fBQ1@Q38O5S4UQ1?O2S4VQ1AQ10Q17Q1=Q1>fAO1Q1?fBQ1@Q3:O5S4WQ1?O2S4XQ1AQ10Q17Q1=Q1>fAO1Q1?fBQ1@Q3<O5S4YQ1?O2S4ZQ1AQ10Q17Q1=Q1>fAO1Q1?fBQ1@Q3>O5S4[Q1?O2S4\Q1AQ10Q17Q1=Q1>fAO1Q1?fBQ1@Q3@O5S4]Q1?O2S4^Q1AQ10Q17Q1=Q1>fAO1Q1?fBQ1@Q3BO5S4_Q1?O2S4`Q1AQ10Q17Q1=Q1>fAO1Q1?fBQ1@Q3DO5S4aQ1?O2S4bQ1AQ10Q17Q1=Q1>fAO1Q1?fBQ1@Q3FO5S4cQ1?O2S4dQ1AQ10Q17Q1=Q1>fAO1Q1?fBQ1@Q3HO5S4eQ1?O2S4fQ1AQ10Q17Q1=Q1>fAO1Q1?fBQ1@Q3JO5S4gQ1?O2S4hQ1AQ10Q17Q1=Q1>fAO1Q1?fBQ1@Q3LO5S4iQ1?O2S4jQ1AQ10Q17Q1=Q1>fAO1Q1?fBQ1@Q1DQ1FO1O5S4kQ1?O2S4lQ1?Q1DQ1FO1n0100000020000Q3Ln0100000020000Q3Jn0100000020000Q3Hn0100000020100Q3Fn0100000020100Q3Dn0100000020100Q3Bn0100000020100Q3@n0100000020100Q3>n0100000020100Q3<n0100000020100Q3:n0100000020100Q38n0100000020100Q36n0100000020100Q33n0100000020100Q1<n0100000020100S4mf@O2Q4mf@n0100000020100S4nQ1AQ10Q32Q1DQ1FO1Q4mO2Q4mQ1AQ10Q4lQ1AQ10Q32Q3LQ4mO2Q4mQ1AQ10Q4jQ1AQ10Q32Q3JQ4mO2Q4mQ1AQ10Q4hQ1AQ10Q32Q3HQ4mO2Q4mQ1AQ10Q4fQ1AQ10Q32Q3FQ4mO2Q4mQ1AQ10Q4dQ1AQ10Q32Q3DQ4mO2Q4mQ1AQ10Q4bQ1AQ10Q32Q3BQ4mO2Q4mQ1AQ10Q4`Q1AQ10Q32Q3@Q4mO2Q4mQ1AQ10Q4^Q1AQ10Q32Q3>Q4mO2Q4mQ1AQ10Q4\Q1AQ10Q32Q3<Q4mO2Q4mQ1AQ10Q4ZQ1AQ10Q32Q3:Q4mO2Q4mQ1AQ10Q4XQ1AQ10Q32Q38Q4mO2Q4mQ1AQ10Q4VQ1AQ10Q32Q36Q4mO2Q4mQ1AQ10Q4TQ1AQ10Q32Q33Q4mO2Q4mQ1AQ10Q4RQ1AQ10Q32Q3PQ4mO2Q4mQ1AQ10Q17Q1=Q1>fAO1Q1?fBQ1@Q3PO5Q1?O2Q1AQ10Q32Q3QQ4mO2Q4mQ1AQ10Q17Q1=Q1>fAO1Q1?fBQ1@Q3QO5Q1?O2Q4mQ3Qn0100000020100n0100000020101Q3Pn0100000020100n0100000020101Q33n0100000020100n0100000020101Q36n0100000020100n0100000020101Q38n0100000020100n0100000020101Q3:n0100000020100n0100000020101Q3<n0100000020100n0100000020101Q3>n0100000020100n0100000020101Q3@n0100000020100n0100000020101Q3Bn0100000020100n0100000020101Q3Dn0100000020100n0100000020101Q3Fn0100000020100n0100000020101Q3Hn0100000020100n0100000020101Q3Jn0100000020100n0100000020101Q3Ln0100000020100n0100000020101Q1DQ1FO1n0100000020100n0100000020101S4oO2Q4oQ4nn0100000020101S4pQ4mQ1`Q1VQ1DQ1FO1Q4pO2Q1DQ1FO1O2Q1aQ11Q11Q1bQ1>fAO1Q1?fBQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1eQ3LQ4kO3S4qQ3JQ48Q1dQ1eQ3LQ4kQ3LO4Q4iO2S4rO3S4sQ3HQ48Q1dQ4qQ3JQ4rQ3JO4Q4gO2S4tO3S4uQ3FQ48Q1dQ4sQ3HQ4tQ3HO4Q4eO2S4vO3S4wQ3DQ48Q1dQ4uQ3FQ4vQ3FO4Q4cO2S4xO3S4yQ3BQ48Q1dQ4wQ3DQ4xQ3DO4Q4aO2S4zO3S4{Q3@Q48Q1dQ4yQ3BQ4zQ3BO4Q4_O2S4|O3S4}Q3>Q48Q1dQ4{Q3@Q4|Q3@O4Q4]O2S4~O3S50Q3<Q48Q1dQ4}Q3>Q4~Q3>O4Q4[O2S51O3S52Q3:Q48Q1dQ50Q3<Q51Q3<O4Q4YO2S53O3S54Q38Q48Q1dQ52Q3:Q53Q3:O4Q4WO2S55O3S56Q36Q48Q1dQ54Q38Q55Q38O4Q4UO2S57O3S58Q33Q48Q1dQ56Q36Q57Q36O4Q4SO2S59O3Q3PQ48Q1dQ58Q33Q59Q33O4Q4QO2O3Q1@O5O3S5:Q1AQ11Q3VQ1iQ1AQ11Q3WQ1lQ5:n0100000020001n0100000020001Q1AQ11Q3VQ1mQ1AQ11Q3WQ1nQ5:n0100000020001n0100000020001Q3XO:f>O3Q14Q13Q1tQ1?Q1?Q1AQ10Q32Q1DQ1FO1Q1AQ10Q17Q1=Q1>fBO1Q1?fCQ1@Q1<O5Q1?O2Q1AQ10Q17Q1=Q1>fBO1Q1?fCQ1@Q33O5Q1?O2S5;Q1AQ10Q17Q1=Q1>fBO1Q1?fCQ1@Q36O5Q1?O2S5<Q1AQ10Q17Q1=Q1>fBO1Q1?fCQ1@Q38O5Q1?O2S5=Q1AQ10Q17Q1=Q1>fBO1Q1?fCQ1@Q3:O5Q1?O2S5>Q1AQ10Q17Q1=Q1>fBO1Q1?fCQ1@Q3<O5Q1?O2S5?Q1AQ10Q17Q1=Q1>fBO1Q1?fCQ1@Q3>O5Q1?O2S5@Q1AQ10Q17Q1=Q1>fBO1Q1?fCQ1@Q3@O5Q1?O2S5AQ1AQ10Q17Q1=Q1>fBO1Q1?fCQ1@Q3BO5Q1?O2S5BQ1AQ10Q17Q1=Q1>fBO1Q1?fCQ1@Q3DO5Q1?O2S5CQ1AQ10Q17Q1=Q1>fBO1Q1?fCQ1@Q3FO5Q1?O2S5DQ1AQ10Q17Q1=Q1>fBO1Q1?fCQ1@Q3HO5Q1?O2S5EQ1AQ10Q17Q1=Q1>fBO1Q1?fCQ1@Q3JO5Q1?O2S5FQ1AQ10Q17Q1=Q1>fBO1Q1?fCQ1@Q3LO5Q1?O2S5GQ1AQ10Q17Q1=Q1>fBO1Q1?fCQ1@Q1DQ1FO1O5Q1?O2S5HQ1?Q1DQ1FO1n0100000020000Q3Ln0100000020000Q3Jn0100000020000Q3Hn0100000020100Q3Fn0100000020100Q3Dn0100000020100Q3Bn0100000020100Q3@n0100000020100Q3>n0100000020100Q3<n0100000020100Q3:n0100000020100Q38n0100000020100Q36n0100000020100Q33n0100000020100Q1<n0100000020100S5IO2Q5IQ1AQ10Q5HQ1AQ10Q32Q3LQ5IO2Q5IQ1AQ10Q5GQ1AQ10Q32Q3JQ5IO2Q5IQ1AQ10Q5FQ1AQ10Q32Q3HQ5IO2Q5IQ1AQ10Q5EQ1AQ10Q32Q3FQ5IO2Q5IQ1AQ10Q5DQ1AQ10Q32Q3DQ5IO2Q5IQ1AQ10Q5CQ1AQ10Q32Q3BQ5IO2Q5IQ1AQ10Q5BQ1AQ10Q32Q3@Q5IO2Q5IQ1AQ10Q5AQ1AQ10Q32Q3>Q5IO2Q5IQ1AQ10Q5@Q1AQ10Q32Q3<Q5IO2Q5IQ1AQ10Q5?Q1AQ10Q32Q3:Q5IO2Q5IQ1AQ10Q5>Q1AQ10Q32Q38Q5IO2Q5IQ1AQ10Q5=Q1AQ10Q32Q36Q5IO2Q5IQ1AQ10Q5<Q1AQ10Q32Q33Q5IO2Q5IQ1AQ10Q5;Q1AQ10Q32Q3PQ5IO2Q5IQ1AQ10Q17Q1=Q1>fBO1Q1?fCQ1@Q3PO5Q1?O2Q1AQ10Q32Q3QQ5IO2Q5IQ1AQ10Q17Q1=Q1>fBO1Q1?fCQ1@Q3QO5Q1?O2Q5IQ3Qn0100000020100n0100000020101Q3Pn0100000020100n0100000020101Q33n0100000020100n0100000020101Q36n0100000020100n0100000020101Q38n0100000020100n0100000020101Q3:n0100000020100n0100000020101Q3<n0100000020100n0100000020101Q3>n0100000020100n0100000020101Q3@n0100000020100n0100000020101Q3Bn0100000020100n0100000020101Q3Dn0100000020100n0100000020101Q3Fn0100000020100n0100000020101Q3Hn0100000020100n0100000020101Q3Jn0100000020100n0100000020101Q3Ln0100000020100n0100000020101Q1DQ1FO1n0100000020100n0100000020101S5JQ1?Q1AQ10Q1WQ1AQ10Q1WQ5IfAO2Q5IfAn0100000020100S5KQ5JO2Q5JQ5Kn0100000020101S5LQ1?Q1wQ1VQ1DQ1FO1Q5LO2Q5JQ3Zf@O;f>O3Q1|Q12Q1_fEfCfDQ1AQ10Q1WQ1AQ10Q1WQ1AQ10Q17Q1=Q1>fCO1Q1?fDQ1@Q1<O5Q1?O2Q1AQ10Q17Q1=Q1>fCO1Q1?fDQ1@Q33O5S5MQ1?O2S5NQ1AQ10Q17Q1=Q1>fCO1Q1?fDQ1@Q36O5S5OQ1?O2S5PQ1AQ10Q17Q1=Q1>fCO1Q1?fDQ1@Q38O5S5QQ1?O2S5RQ1AQ10Q17Q1=Q1>fCO1Q1?fDQ1@Q3:O5S5SQ1?O2S5TQ1AQ10Q17Q1=Q1>fCO1Q1?fDQ1@Q3<O5S5UQ1?O2S5VQ1AQ10Q17Q1=Q1>fCO1Q1?fDQ1@Q3>O5S5WQ1?O2S5XQ1AQ10Q17Q1=Q1>fCO1Q1?fDQ1@Q3@O5S5YQ1?O2S5ZQ1AQ10Q17Q1=Q1>fCO1Q1?fDQ1@Q3BO5S5[Q1?O2S5\Q1AQ10Q17Q1=Q1>fCO1Q1?fDQ1@Q3DO5S5]Q1?O2S5^Q1AQ10Q17Q1=Q1>fCO1Q1?fDQ1@Q3FO5S5_Q1?O2S5`Q1AQ10Q17Q1=Q1>fCO1Q1?fDQ1@Q3HO5S5aQ1?O2S5bQ1AQ10Q17Q1=Q1>fCO1Q1?fDQ1@Q3JO5S5cQ1?O2S5dQ1AQ10Q17Q1=Q1>fCO1Q1?fDQ1@Q3LO5S5eQ1?O2S5fQ1AQ10Q17Q1=Q1>fCO1Q1?fDQ1@Q1DQ1FO1O5S5gQ1?O2S5hQ1?Q1DQ1FO1n0100000020000Q3Ln0100000020000Q3Jn0100000020000Q3Hn0100000020100Q3Fn0100000020100Q3Dn0100000020100Q3Bn0100000020100Q3@n0100000020100Q3>n0100000020100Q3<n0100000020100Q3:n0100000020100Q38n0100000020100Q36n0100000020100Q33n0100000020100Q1<n0100000020100S5ifBO2Q5ifBn0100000020100S5jQ1AQ10Q32Q1DQ1FO1Q5iO2Q5iQ1AQ10Q5hQ1AQ10Q32Q3LQ5iO2Q5iQ1AQ10Q5fQ1AQ10Q32Q3JQ5iO2Q5iQ1AQ10Q5dQ1AQ10Q32Q3HQ5iO2Q5iQ1AQ10Q5bQ1AQ10Q32Q3FQ5iO2Q5iQ1AQ10Q5`Q1AQ10Q32Q3DQ5iO2Q5iQ1AQ10Q5^Q1AQ10Q32Q3BQ5iO2Q5iQ1AQ10Q5\Q1AQ10Q32Q3@Q5iO2Q5iQ1AQ10Q5ZQ1AQ10Q32Q3>Q5iO2Q5iQ1AQ10Q5XQ1AQ10Q32Q3<Q5iO2Q5iQ1AQ10Q5VQ1AQ10Q32Q3:Q5iO2Q5iQ1AQ10Q5TQ1AQ10Q32Q38Q5iO2Q5iQ1AQ10Q5RQ1AQ10Q32Q36Q5iO2Q5iQ1AQ10Q5PQ1AQ10Q32Q33Q5iO2Q5iQ1AQ10Q5NQ1AQ10Q32Q3PQ5iO2Q5iQ1AQ10Q17Q1=Q1>fCO1Q1?fDQ1@Q3PO5Q1?O2Q1AQ10Q32Q3QQ5iO2Q5iQ1AQ10Q17Q1=Q1>fCO1Q1?fDQ1@Q3QO5Q1?O2Q5iQ3Qn0100000020100n0100000020101Q3Pn0100000020100n0100000020101Q33n0100000020100n0100000020101Q36n0100000020100n0100000020101Q38n0100000020100n0100000020101Q3:n0100000020100n0100000020101Q3<n0100000020100n0100000020101Q3>n0100000020100n0100000020101Q3@n0100000020100n0100000020101Q3Bn0100000020100n0100000020101Q3Dn0100000020100n0100000020101Q3Fn0100000020100n0100000020101Q3Hn0100000020100n0100000020101Q3Jn0100000020100n0100000020101Q3Ln0100000020100n0100000020101Q1DQ1FO1n0100000020100n0100000020101S5kO2Q5kQ5jn0100000020101S5lQ5iQ1`Q1VQ1DQ1FO1Q5lO2Q1DQ1FO1O2Q1aQ11Q11Q1bQ1>fCO1Q1?fDQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1eQ3LQ5gO3S5mQ3JQ48Q1dQ1eQ3LQ5gQ3LO4Q5eO2S5nO3S5oQ3HQ48Q1dQ5mQ3JQ5nQ3JO4Q5cO2S5pO3S5qQ3FQ48Q1dQ5oQ3HQ5pQ3HO4Q5aO2S5rO3S5sQ3DQ48Q1dQ5qQ3FQ5rQ3FO4Q5_O2S5tO3S5uQ3BQ48Q1dQ5sQ3DQ5tQ3DO4Q5]O2S5vO3S5wQ3@Q48Q1dQ5uQ3BQ5vQ3BO4Q5[O2S5xO3S5yQ3>Q48Q1dQ5wQ3@Q5xQ3@O4Q5YO2S5zO3S5{Q3<Q48Q1dQ5yQ3>Q5zQ3>O4Q5WO2S5|O3S5}Q3:Q48Q1dQ5{Q3<Q5|Q3<O4Q5UO2S5~O3S60Q38Q48Q1dQ5}Q3:Q5~Q3:O4Q5SO2S61O3S62Q36Q48Q1dQ60Q38Q61Q38O4Q5QO2S63O3S64Q33Q48Q1dQ62Q36Q63Q36O4Q5OO2S65O3Q3PQ48Q1dQ64Q33Q65Q33O4Q5MO2O3Q1@O5O3S66Q1AQ11Q17fEQ1gO2S67Q1iQ1AQ11Q17fEQ1jO2S68Q1lQ66n0100000020001n0100000020001Q1AQ11Q67Q1mQ1AQ11Q68Q1nQ66n0100000020001n0100000020001Q1AQ10Q67Q1pQ1AQ10Q68Q1?Q1sn0100000020000n0100000020000O:Q12Q14Q10Q1yf0O1fFO3pB0125g00jkQ10fEO2f@f1O6i292_HpB0129i2:2HcpB012:f0O1pB2128f0O1pB2128pB0122i2;1bn0112;01020001f1O1pB212;pB0122n0112;01020001f1O1pB212;pB0122i2<1zpB012<f0O1Q14Q15Q1TQ16f5f4O2O3Q1|Q15Q1TQ2SQ20Q2Df0O6Q1}Q21Q2Ef0O2pB2128pB0122i2=1on10112=01021112<00f1O1pB212=pB0122n0112;01020101f1O1pB212;pB0122pB0126pB0125i2>2t0pB012>i2?5root0pB012?i2@5codespB012@i2A4lenspB012Ai2B2typB012Bo").
Qed.

Lemma it_step_codes_no_overflow : forall c st t,
  x_type c = CT_CODES -> it_step c st <> ItOverflow t.
Proof.
  intros c st t Hty. unfold it_step; cbv zeta.
  rewrite Hty, it_enough_codes.
  repeat lazymatch goal with
         | |- (if true then _ else _) <> _ => cbv iota
         | |- (if false then _ else _) <> _ => cbv iota
         | |- (if ?b then _ else _) <> _ => destruct b
         | |- _ => discriminate
         end.
Qed.

Lemma codes_no_overflow : forall n c st t,
  x_type c = CT_CODES -> it_loop n c st <> Some (ItOverflow t).
Proof.
  induction n as [|k IH]; intros c st t Hty; cbn [it_loop];
    [discriminate|].
  destruct (it_step c st) as [st'|st'|tv] eqn:ES.
  - apply IH; exact Hty.
  - discriminate.
  - intros _. exact (it_step_codes_no_overflow c st tv Hty ES).
Qed.

(** The CODES arm of the capped target. *)
Lemma codes_arm : forall (l : list nat) root0 c st,
  it_pre CT_CODES (lens_of_list l) (Z.of_nat (length l)) root0 tnone
    = PreGo c st ->
  forall n t, it_loop n c st <> Some (ItOverflow t).
Proof.
  intros l root0 c st HP n t.
  exact (codes_no_overflow n c st t (it_pre_go_type _ _ _ _ _ _ _ HP)).
Qed.

(* ==========================================================================
   3.  The interfaces.
       [lens_capped] COPIES build_accepts_of_kraft_STMT's own cap
       vocabulary (Gap7Strict.v); [band2] is the band's
       two live arms.  The capped target [Gap7Strict.EnoughFits_STMT] is
       the assembly's conclusion.
   ========================================================================== *)

(* lens_capped: defined in Gap7Strict. *)

Definition band2 (ty : Z) (l : list nat) (root0 : Z) : Prop :=
  ty = CT_LENS /\ (length l <= 286)%nat /\ root0 = 9
  \/ ty = CT_DISTS /\ (length l <= 30)%nat /\ root0 = 6.

(* The capped target is the proved Gap7Strict.EnoughFits_STMT:
   it IS the capped text; all uses go to that name. *)

(** A1 — regime split.  PreGo at a live band arm forces the root to be
    either the band's nominal R0 (9/6) or the degenerate root = max.
    (Internally: completeness bounds min through the Kraft mass —
    286 < 2^9 gives min <= 8 for LENS, 30 < 2^5 gives min <= 4 for
    DISTS — and the max = 1 incomplete exception lands in root = max.) *)
Definition regime_split_STMT : Prop :=
  forall ty l root0 c st,
    band2 ty l root0 -> lens_capped l ->
    it_pre ty (lens_of_list l) (Z.of_nat (length l)) root0 tnone
      = PreGo c st ->
    x_root c = root0 \/ x_root c = x_max c.

(** A2 — the degenerate arm.  root = max means no sub-table can open
    (opening requires root < len1, and under the cap the work array is
    sort-intact so len1 <= max), hence no overflow.  NOTE: the cap is
    LOAD-BEARING here too — the falsifier's regime-(b) sibling
    ([1;2;2;47;47] itself, r = mx = 2) overflows without it. *)
Definition regime_b_STMT : Prop :=
  forall ty l root0 c st,
    lens_capped l ->
    it_pre ty (lens_of_list l) (Z.of_nat (length l)) root0 tnone
      = PreGo c st ->
    x_root c = x_max c ->
    forall n t, it_loop n c st <> Some (ItOverflow t).

(** A3 — the main arm: root = R0 at a live band arm.  THE theorem; its
    body is the working machinery (juncture abstraction + chain
    accounting + peak-dominance invariant + the DP oracle cells). *)
Definition main_arm_STMT : Prop :=
  forall ty l root0 c st,
    band2 ty l root0 -> lens_capped l ->
    it_pre ty (lens_of_list l) (Z.of_nat (length l)) root0 tnone
      = PreGo c st ->
    x_root c = root0 ->
    forall n t, it_loop n c st <> Some (ItOverflow t).

(** A4 — THE ASSEMBLY, proven from the three interfaces + the CODES arm.
    This is the skeleton's Qed: rc=0 with the real lemmas as Section
    hypotheses (the honest form, with no unfinished proof). *)
Section Assembly.
  Hypothesis A1 : regime_split_STMT.
  Hypothesis A2 : regime_b_STMT.
  Hypothesis A3 : main_arm_STMT.

  Theorem enough_fits_capped : EnoughFits_STMT.
  Proof.
    intros ty l root0 c st BAND CAP HP n t.
    destruct BAND as [B0 | B2].
    - destruct B0 as (Hty & _ & _). subst ty.
      exact (codes_arm l root0 c st HP n t).
    - assert (B : band2 ty l root0) by exact B2.
      destruct (A1 ty l root0 c st B CAP HP) as [HR | HR].
      + exact (A3 ty l root0 c st B CAP HP HR n t).
      + exact (A2 ty l root0 c st CAP HP HR n t).
  Qed.
End Assembly.

(* ==========================================================================
   4.  The working machinery (sketches: they show what the
       proof looks like and what it consumes).

       ABSTRACTION DECISION: the model's per-code trips SIMULATE the DP's inner
       use-loop iterations one-for-one; a juncture (length boundary)
       corresponds to one examineF node, and the model's within-length
       position k matches k iterations of the DP's use-loop accounting.
       enough.c's drain(least) equals `least` use-loop accounting steps
       (proved-by-inspection: both consume one slot per code, opening a
       fresh 2^(len-root) sub-table when the current one fills), so ONE
       uniform per-code accounting step [chain_code] serves the whole
       replay.  zlib's UPFRONT lookahead charge (it_subsz) vs the DP's
       INCREMENTAL doubling is reconciled by the DEBT term below.
   ========================================================================== *)

(** Remaining symbols at lengths [len..mx] (counts of CODES — never
    used-symbols; the bt_force2 trap is structurally avoided because
    everything reads the counts array). *)
Fixpoint rem_syms_aux (n : nat) (cnt : zarr) (l : Z) : Z :=
  match n with
  | O => 0
  | S k => cnt l + rem_syms_aux k cnt (l + 1)
  end.
Definition rem_syms (cnt : zarr) (len mx : Z) : Z :=
  rem_syms_aux (Z.to_nat (mx - len + 1)) cnt len.

(** Free bit patterns entering length [len]: twice the Kraft residual
    after lengths [1..len-1] ([F(len) = 2 * kraft_left(len-1)];
    F(1) = 2, F(len+1) = 2*(F(len) - cnt len) — the DP's own
    left-child law with use = cnt len). *)
Fixpoint kleft_aux (n : nat) (cnt : zarr) (l acc : Z) : Z :=
  match n with
  | O => acc
  | S k => kleft_aux k cnt (l + 1) (2 * acc - cnt l)
  end.
Definition kleft (cnt : zarr) (len : Z) : Z :=
  2 * kleft_aux (Z.to_nat (len - 1)) cnt 1 1.

(** One per-code accounting step of the DP's use loop
    (enough.c:433-442 tail; = one drain slot). *)
Definition chain_code (subsz mem rem : Z) : Z * Z :=
  if rem =? 0 then (mem + subsz, subsz - 1) else (mem, rem - 1).
Fixpoint chain_codes (k : nat) (subsz mem rem : Z) : Z * Z :=
  match k with
  | O => (mem, rem)
  | S k' => let '(m, r) := chain_code subsz mem rem in
            chain_codes k' subsz m r
  end.

(** Descending one length level (enough.c:435-436: the recursion's
    arguments): pay one doubling of the current sub-table if it is
    still open. *)
Definition chain_descend (subsz mem rem : Z) : Z * Z :=
  (mem + (if rem =? 0 then 0 else subsz), 2 * rem).

(** The DP-trace accounting at the boundary of length [len] for the
    ACTUAL code (its counts), seeded at (root+1) with (2^root, 0)
    exactly as enough_phase seeds examineF. *)
Fixpoint chain_at_aux (n : nat) (cnt : zarr) (rt l mem rem : Z) : Z * Z :=
  match n with
  | O => (mem, rem)
  | S k =>
      let subsz := 2 ^ (l - rt) in
      let '(m1, r1) := chain_codes (Z.to_nat (cnt l)) subsz mem rem in
      let '(m2, r2) := chain_descend subsz m1 r1 in
      chain_at_aux k cnt rt (l + 1) m2 r2
  end.
Definition chain_at (cnt : zarr) (rt len : Z) : Z * Z :=
  chain_at_aux (Z.to_nat (len - rt - 1)) cnt rt (rt + 1) (2 ^ rt) 0.

(** The per-juncture DP maximum: examineF from a fresh done-set.  The
    pruning set only skips REVISITED junctures inside one walk, so an
    empty seed gives the true max-over-completions from this node.
    Fuel: enough_phase's own [Z.to_nat mx + 1]. *)
Definition dp_peak (mx rt syms left len mem rem : Z) : Z :=
  fst (examineF (Z.to_nat mx + 1) mx rt syms left len mem rem
        (0, PM.empty unit)).

(** The upfront-vs-incremental DEBT: zlib charges a sub-table's FINAL
    size 2^curr at opening (it_subsz lookahead); the DP pays one
    doubling per descent.  At a state inside a sub-table (drop <> 0),
    the un-descended part of the upfront charge is
    [2^curr - 2^(len - drop)]. *)
Definition debt (st : ItSt) : Z :=
  if s_drop st =? 0 then 0
  else 2 ^ s_curr st - 2 ^ (s_len st - s_drop st).

(** B2 — the invariant (SKETCH).  At a state
    [st] on the loop trajectory of a code with original counts [cnt0],
    root R0 and findmax [mx], with [k] codes already placed at the
    current length: *)
Definition InvB (ty R0 mx : Z) (cnt0 : zarr) (st : ItSt) : Prop :=
  let len := s_len st in
  let k := Z.to_nat (cnt0 len - s_count st len) in
  let '(memB, remB) := chain_at cnt0 R0 len in
  let '(mem, rem) := chain_codes k (2 ^ (len - R0)) memB remB in
  (* i1: the model's charged space is covered by the DP accounting plus
         the current sub-table's un-descended upfront charge *)
  s_used st <= mem + debt st
  (* i2: the whole future stays under the band constant *)
  /\ dp_peak mx R0 (rem_syms cnt0 len mx) (kleft cnt0 len) len mem rem
       <= (if ty =? CT_LENS then ENOUGH_LENS else ENOUGH_DISTS)
  (* i3: debt justification — the remaining counts force the DP to
         descend the current sub-table to depth curr+drop, paying i1's
         debt (candidate spelling: it_subsz stability) *)
  /\ ((s_drop st =? 0) = false ->
      s_curr st
        = it_subsz 16%nat (s_count st) (s_drop st) mx
            (s_len st - s_drop st) (Z.shiftl 1 (s_len st - s_drop st))).

(** B3 — step preservation (SKETCH): one it_step from an invariant
    state lands in an invariant state (ItCont), breaks (ItBreak), or is
    REFUTED as overflow by B4.  Stated at trip granularity; the length-
    boundary/within-length split lives in the proof. *)
Definition step_preserves_STMT : Prop :=
  forall ty R0 mx cnt0 c st st',
    (* ctx coherence premises elided in the sketch: x_root c = R0,
       x_max c = mx, s_count-vs-cnt0 prefix agreement, work-integrity
       under lens_capped *)
    InvB ty R0 mx cnt0 st ->
    it_step c st = ItCont st' ->
    InvB ty R0 mx cnt0 st'.

(** B4 — guard discharge (SKETCH): at an opening from an invariant
    state, the freshly charged used' passes the guard, i.e. it_step
    cannot return ItOverflow. *)
Definition guard_discharge_STMT : Prop :=
  forall ty R0 mx cnt0 c st t,
    InvB ty R0 mx cnt0 st ->
    it_step c st <> ItOverflow t.

(** B5 — the seed: the initial PreGo state satisfies InvB, via
    (B5a) countF-positivity: a juncture reached by an actual code has
          countF >= 1, hence memo_nonzero, hence enough_phase WALKS it;
    (B5b) the walked max is enough_bound's value;
    (B5c) the two native_compute cells (proved, imported from
          EnoughCheck: c_286_9_15 / c_30_6_15). *)
Definition seed_STMT : Prop :=
  forall ty l root0 c st,
    band2 ty l root0 -> lens_capped l ->
    it_pre ty (lens_of_list l) (Z.of_nat (length l)) root0 tnone
      = PreGo c st ->
    x_root c = root0 ->
    InvB ty root0 (x_max c)
      (it_count (Z.to_nat (Z.of_nat (length l))) 0 (lens_of_list l) zzero)
      st.

(** The oracle cells this design consumes, c_286_9_15 (enough_run 286 9
    15 = Some (_, Some 852)) and c_30_6_15 (enough_run 30 6 15 =
    Some (_, Some 592)), are exported by EnoughCheck.  This file does not
    import EnoughCheck: the range-split proof of c_286_9_15
    (EnoughSplit.v) is built on the memo-soundness files, which import
    this one. *)
