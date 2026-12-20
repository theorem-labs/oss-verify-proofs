(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Chunk Bits BwStream ZBitsIn InflateFast Inflate DeflateSpec
  StoredRt.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import
  ZReproQ6A ZReproQ6B ZReproQ6C ZReproQ6D ZReproQ6E ZReproL0E ZReproQ6I.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import Q6HuffResidue.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import GtBrAlign.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require W2Stream.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require InflateThy.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_ZReproQ6W () := "I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5InfSt00C56Stdlib6ZArith6BinInt1Z3eqbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8u_lengthC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5s_curC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4q_stK47Corelib7Numbers7BinNums1Z01I47Corelib4Init9Datatypes4bool00I47Corelib4Init5Logic3and00I47Corelib4Init5Logic2eq00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7InfStep00K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7InfStep01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5qmodeK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0<I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3ltbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6o_leftC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4q_obC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7ZBitsIn7br_haveC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4q_brK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7InfStep02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7qset_obC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7qset_brC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7qset_stC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate:set_lengthC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel4Base3u32C56Stdlib6ZArith6BinInt1Z3subK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7ZBitsIn2BR01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7ZBitsIn5br_inC56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7ZBitsIn7br_nextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7ZBitsIn7br_holdC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7ZBitsIn7br_bitsK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate2OB01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5zcopyC56Stdlib6ZArith6BinInt1Z6to_natC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5o_bufC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5o_putC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5q_retC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4q_inC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5q_outC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6h_lastC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5s_hdrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6h_wrapC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7w_wsizeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5s_winC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7w_whaveC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6t_saneC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5s_tabC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7h_flagsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7h_checkC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7h_totalK47Corelib4Init5Logic3and01C47Corelib4Init5Logic7f_equalK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5InfSt01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8set_modeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate3q_zC47Corelib4Init5Logic6eq_indK47Corelib4Init5Logic2eq01I47Corelib4Init5Logic4True00I47Corelib4Init5Logic5False00K47Corelib4Init5Logic4True01C47Corelib4Init5Logic9False_indC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_COPY".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   2.  The step reduction at M_TYPE and the TOTAL TYPEDO trip.
   ========================================================================== *)

(** The starvation-leave shape of a TYPEDO trip: ret rides untouched.
    Complements [zr_typedo_sound] (which is conditional on
    [InfCont]) into a total case analysis; TYPEDO produces no other
    constructor. *)
Lemma zr_typedo_cases : forall c q,
  n_flush c <> Z_TREES ->
  h_last (s_hdr (q_st q)) = 0 ->
  (exists q', inf_TYPEDO c q = InfCont q')
  \/ (exists q2, inf_TYPEDO c q = InfLeave q2 /\ q_ret q2 = q_ret q).
Proof.
  intros c q HF Hlast.
  unfold inf_TYPEDO. cbv zeta.
  rewrite Hlast. change (negb (0 =? 0)) with false.
  destruct (inf_nb 3 (q_br q)) as [b|b] eqn:EN; cbv beta iota.
  - (* NBOk: every arm below is an InfCont except the TREES leave,
       dead at our flushes *)
    destruct (Z.eqb_spec (br_bits_of 2 (br_dropbits 1 b)) 0) as [E0|N0].
    { left. eexists. reflexivity. }
    destruct (Z.eqb_spec (br_bits_of 2 (br_dropbits 1 b)) 1) as [E1|N1].
    { rewrite (proj2 (Z.eqb_neq (n_flush c) Z_TREES) HF).
      cbv beta iota. left. eexists. reflexivity. }
    destruct (Z.eqb_spec (br_bits_of 2 (br_dropbits 1 b)) 2) as [E2|N2].
    { left. eexists. reflexivity. }
    left. eexists. reflexivity.
  - (* NBLeave: qset_br preserves ret *)
    right. eexists. split; [reflexivity|].
    unfold qset_br. reflexivity.
Qed.

(* ==========================================================================
   3.  The copy loop: from a COPY-mode state with [length] pinned, the
       model transfers exactly [length] bytes (or starves/fills — the
       absorbed arms), byte-for-byte the reader's next bytes, and lands
       at M_TYPE.
   ========================================================================== *)

Definition zr_copy_entry (q : InfSt) : Prop :=
  br_wf (q_br q)
  /\ 0 <= o_put (q_ob q)
  /\ 0 <= o_left (q_ob q)
  /\ 0 <= u_length (s_cur (q_st q)) < 65536
  /\ h_mode (s_hdr (q_st q)) = M_COPY.

(** The copy loop's exit shape, mirroring the residue style: either the
    whole pending length is transferred (the reader advances exactly
    those bytes, the output slice extends by exactly them, exit at
    M_TYPE), or an absorbed arm. *)
Definition zr_copy_exit (c : InfCtx) (q : InfSt) : Prop :=
  (exists k q',
     inf_iter k c q = Some q'
     /\ br_bytes (q_br q)
        = (map (fun m => br_in (q_br q) (br_next (q_br q) + Z.of_nat m))
               (seq 0 (Z.to_nat (u_length (s_cur (q_st q))))))
          ++ br_bytes (q_br q')
     /\ br_hold (q_br q') = br_hold (q_br q)
     /\ br_bits (q_br q') = br_bits (q_br q)
     /\ br_wf (q_br q')
     /\ ob_slice (q_ob q') 0 (o_put (q_ob q'))
        = ob_slice (q_ob q) 0 (o_put (q_ob q))
          ++ map (fun m => br_in (q_br q) (br_next (q_br q) + Z.of_nat m))
                 (seq 0 (Z.to_nat (u_length (s_cur (q_st q)))))
     /\ o_put (q_ob q') = o_put (q_ob q) + u_length (s_cur (q_st q))
     /\ o_put (q_ob q') + o_left (q_ob q')
        = o_put (q_ob q) + o_left (q_ob q)
     /\ 0 <= o_left (q_ob q')
     /\ h_mode (s_hdr (q_st q')) = M_TYPE
     /\ h_last (s_hdr (q_st q')) = h_last (s_hdr (q_st q))
     /\ q_ret q' = q_ret q
     /\ q_in q' = q_in q /\ q_out q' = q_out q
     /\ h_wrap (s_hdr (q_st q')) = h_wrap (s_hdr (q_st q))
     /\ w_wsize (s_win (q_st q')) = w_wsize (s_win (q_st q))
     /\ w_whave (s_win (q_st q')) = w_whave (s_win (q_st q))
     /\ t_sane (s_tab (q_st q')) = t_sane (s_tab (q_st q))
     /\ h_flags (s_hdr (q_st q')) = h_flags (s_hdr (q_st q))
     /\ h_check (s_hdr (q_st q')) = h_check (s_hdr (q_st q))
     /\ h_total (s_hdr (q_st q')) = h_total (s_hdr (q_st q)))
  \/ (exists n s, inf_loop n c q = Some s
        /\ match s with
           | InfLeave q2 => q_ret q2 = q_ret q
           | InfFuel => True
           | _ => False
           end).

(** Frame supplement to [zr_copy_step]: a COPY trip touches
    cursor/reader/output only — the header scalars, return code, entry
    snapshots, window size all ride.  Stated over BOTH result arms so the
    loop's absorbed branch inherits ret-preservation too. *)
Lemma zr_copy_frame : forall q,
  (forall q', inf_COPY q = InfCont q' ->
     q_ret q' = q_ret q /\ q_in q' = q_in q /\ q_out q' = q_out q
     /\ h_last (s_hdr (q_st q')) = h_last (s_hdr (q_st q))
     /\ h_wrap (s_hdr (q_st q')) = h_wrap (s_hdr (q_st q))
     /\ w_wsize (s_win (q_st q')) = w_wsize (s_win (q_st q))
     /\ w_whave (s_win (q_st q')) = w_whave (s_win (q_st q))
     /\ t_sane (s_tab (q_st q')) = t_sane (s_tab (q_st q))
     /\ h_flags (s_hdr (q_st q')) = h_flags (s_hdr (q_st q))
     /\ h_check (s_hdr (q_st q')) = h_check (s_hdr (q_st q))
     /\ h_total (s_hdr (q_st q')) = h_total (s_hdr (q_st q)))
  /\ (forall q2, inf_COPY q = InfLeave q2 -> q_ret q2 = q_ret q).
Proof.
  ltac2:(KReplay.run1 (kr_t_ZReproQ6W ()) [] "p%1p%2p%3p%4p'2g0000S10g001TS11g0021S12g003VS13g0058S14f0O1O1O1g006YS15O2g0077S16Q16g007WS17Q10g0082S18g008LS19Q16Q19f1g00:2S1:g00;XS1;f3g00=:S1<O2S1=O1S1>Q16Q19Q11Q16g00>]S1?g00?;S1@g00?XS1Ag00A;S1Bf3O1O1S1CQ16Q1?Q1@g00B\S1Dg00D@S1Ef3O1O1S1FQ12Q13Q14f3O1O1O1S1GO2Q1FQ1Gn0100000020000S1HO2Q1CQ1Hn0100000020000S1IQ15O2g00EaS1Jf3O1Q1:g00GGS1Kg00HkS1Lg00JOS1Mf3g00L3S1NQ14f3O1g00MZS1Og00O7S1PQ1GQ1IO2O1O2O2g00OTS1Qg00Q5S1RQ1Ef3O1O1S1SQ1PQ1FQ1IO2g00RWS1Tg00S4S1UQ1Ef3O1O1S1VQ1IO2g00TXS1WQ1Ef3O1O1g00V<S1XQ1Ef3O1O1O5O2g00W`S1Yg00YAS1Zg00ZcS1[Q1IO1g00[CS1\Q1Bf3O1O1g00\eS1]Q1Bf3O1O1S1^Q1SQ1VO5Q1TQ1^Q1IO2Q1PQ1CQ1IO2O3O2O1S1_n0100000020001n0100000020001S1`Q1:f0O1O3Q17Q18Q1?g00^GS1af1O1Q1af4O1O3S1bQ17Q18Q1?g00_iS1cf1O1Q1cf4O1O3Q17Q18Q1?g00aJS1df1O1Q1df4O1O3Q17Q18Q1?g00blS1eg00dOS1fQ14f1O1O1S1gO1S1hQ1eQ1fQ14f4O1O1S1iO1O3Q17Q18Q1?g00f1S1jQ1gO1S1kQ1jQ1iO1O3Q17Q18Q1?g00gTS1lg00i8S1mQ14f1O1O1S1nO1S1oQ1lQ1mQ14f4O1O1S1pO1O3Q17Q18Q1?g00jZS1qQ1nO1S1rQ1qQ1pO1O3Q17Q18Q1?g00l>S1sg00maS1tQ14f1O1O1O1S1uQ1sQ1tQ14f4O1O1O1O3Q17Q18Q1?g00oCS1vQ1gO1S1wQ1vQ1iO1O3Q17Q18Q1?g010gS1xQ1gO1S1yQ1xQ1iO1O3Q18Q1?g012KS1zQ1gO1S1{Q1zQ1iO1O3O2O2O2O2O2O2O2O2O2O2S1|pB1000i202q'pB1120Q10Q18Q19Q1`Q1Jf0O1O3Q1bpB1000i212q2pB1121O2f0g013oS1}Q10Q18Q19Q1:Q1;f2Q1<O2O1S1~Q1:f0O1O3S20Q17Q18Q1?Q1af1O1Q1af3O1O3S21Q17Q18Q1?Q1cf1O1Q1cf3O1O3Q17Q18Q1?Q1df1O1Q1df3O1O3Q17Q18Q1?Q1hQ1eQ1fQ14f3O1O1S22O1O3Q17Q18Q1?Q1kQ1jQ22O1O3Q17Q18Q1?Q1oQ1lQ1mQ14f3O1O1S23O1O3Q17Q18Q1?Q1rQ1qQ23O1O3Q17Q18Q1?Q1uQ1sQ1tQ14f3O1O1O1O3Q17Q18Q1?Q1wQ1vQ22O1O3Q17Q18Q1?Q1yQ1xQ22O1O3Q18Q1?Q1{Q1zQ22O1O3O2O2O2O2O2O2O2O2O2O2pB1000pB1120Q10Q18Q19Q1~Q1Jf0O1O3S24Q21pB1000pB1121Q10Q20g014JS25Q19Q10Q19Q19Q10f0f0g014gS26g016KS27Q14f5O1Q1<O2S28g0180S29f5O1Q1Ef5O1Q1Bf5O1Q1cf5O1Q1df5O1Q1af5O1O7S2:Q26Q27Q14f6O1Q1<O2Q29f6O1Q1Ef6O1Q1Bf6O1Q1cf6O1Q1df6O1Q1af6O1O7Q2:Q26Q27Q14f4O1Q1<O2Q29f4O1Q1Ef4O1Q1Bf4O1Q1cf4O1Q1df4O1Q1af4O1O7i221ii231qi241ri251mn0112200051012310123201231241012500i261epB0126Q1>Q1:f1O1f0O6Q18Q10Q1=f1O3Q18Q10Q1;f4Q1<O2f2O3g019PS2;Q10Q1;f5Q1<O2S2<Q10Q17Q18Q1?Q1af0O1Q1af6O1O3Q17Q18Q1?Q1cf0O1Q1cf6O1O3Q17Q18Q1?Q1df0O1Q1df6O1O3Q17Q18Q1?Q1eQ1fQ14f0O1O1S2=O1S2>Q1eQ1fQ14f6O1O1S2?O1S2@O3Q17Q18Q1?Q1jQ2=O1S2AQ1jQ2?O1S2BO3Q17Q18Q1?Q1lQ1mQ14f0O1O1S2CO1S2DQ1lQ1mQ14f6O1O1S2EO1S2FO3Q17Q18Q1?Q1qQ2CO1S2GQ1qQ2EO1S2HO3Q17Q18Q1?Q1sQ1tQ14f0O1O1O1S2IQ1sQ1tQ14f6O1O1O1S2JO3Q17Q18Q1?Q1vQ2=O1S2KQ1vQ2?O1S2LO3Q17Q18Q1?Q1xQ2=O1S2MQ1xQ2?O1S2NO3Q18Q1?Q1zQ2=O1S2OQ1zQ2?O1S2PO3O2O2O2O2O2O2O2O2O2O2pB0120Q1}Q18Q1?Q1aQ1Mf5Q28O2S2QO1Q1af5O1O3Q17Q18Q1?Q1cQ2QO1Q1cf5O1O3S2RQ17Q18Q1?Q1dQ2QO1Q1df5O1O3S2SQ17Q18Q1?Q1eQ1fQ14Q2QO1S2TO1S2UO1Q1eQ1fQ14f5O1O1S2VO1S2WO3S2XQ17Q18Q1?Q1jQ2UO1Q1jQ2VO1S2YO3S2ZQ17Q18Q1?Q1lQ1mQ2TO1S2[O1Q1lQ1mQ14f5O1O1S2\O1S2]O3S2^Q17Q18Q1?Q1qQ2[O1Q1qQ2\O1S2_O3S2`Q17Q18Q1?Q1sQ1tQ2TO1O1Q1sQ1tQ14f5O1O1O1S2aO3S2bQ17Q18Q1?Q1vQ2UO1Q1vQ2VO1S2cO3S2dQ17Q18Q1?Q1xQ2UO1Q1xQ2VO1S2eO3S2fQ18Q1?Q1zQ2UO1Q1zQ2VO1S2gO3S2hO2S2iO2S2jO2S2kO2S2lO2S2mO2S2nO2S2oO2S2pO2g019lS2qQ1?Q1af5O1O2Q1}Q2RQ2pQ2qQ1?Q1cf5O1O2Q1}Q2SQ2oQ2qQ1?Q1df5O1O2Q1}Q2XQ2nQ2qQ1?Q2WO2Q1}Q2ZQ2mQ2qQ1?Q2YO2Q1}Q2^Q2lQ2qQ1?Q2]O2Q1}Q2`Q2kQ2qQ1?Q2_O2Q1}Q2bQ2jQ2qQ1?Q2aO2Q1}Q2dQ2iQ2qQ1?Q2cO2Q1}Q2fQ2hQ2qQ1?Q2eO2Q2qQ1?Q2gO2O4O4O4O4O4O4O4O4O4O4Q17Q18Q1?Q1aQ2<O1Q1af5O1O3Q17Q18Q1?Q1cQ2<O1Q1cf5O1O3Q17Q18Q1?Q1dQ2<O1Q1df5O1O3Q17Q18Q1?Q1eQ1fQ14Q2<O1S2rO1S2sO1Q2WO3Q17Q18Q1?Q1jQ2sO1Q2YO3Q17Q18Q1?Q1lQ1mQ2rO1S2tO1Q2]O3Q17Q18Q1?Q1qQ2tO1Q2_O3Q17Q18Q1?Q1sQ1tQ2rO1O1Q2aO3Q17Q18Q1?Q1vQ2sO1Q2cO3Q17Q18Q1?Q1xQ2sO1Q2eO3Q18Q1?Q1zQ2sO1Q2gO3O2O2O2O2O2O2O2O2O2O2ef3f0O6i271HpB0127f0O1i282H0pB2128pB0127pB0120Q10Q24Q2;Q19Q1>Q19Q19p-0f0g01:FS2ug01:bS2vQ2vQ2vQ2vn0112200051012310123201231241012500pB0126S2wg01;?S2xQ1Jf1O1f0O6Q2vg01;[S2yQ18Q1?Q1af2O1Q1af4O1O3f0O2pB2128pB0127pB0121O4Q11Q16Q1?Q1@Q1AQ1Bf1O1O1S2zQ16Q1?Q1@Q1DQ1Ef1O1O1S2{Q12Q13Q14f1O1O1O1S2|O2Q2{Q2|n0100000020000S2}O2Q2zQ2}n0100000020000S2~Q15O2S30Q16Q16Q17Q10Q18Q19Q16Q19f1Q1Jf4O1Q1:Q1KQ1LQ1Mf4Q1NQ14f4O1Q1OQ1PQ12Q13Q14f4O1O1O1S31Q16Q1?Q1@Q1AQ1Bf4O1O1S32Q16Q1?Q1@Q1DQ1Ef4O1O1S33Q31O2Q33Q31n0100000020000S34O2Q32Q34n0100000020000S35O2O1O2O2Q1QQ1RQ1Ef4O1O1S36Q1PQ33Q35O2Q1TQ1UQ1Ef4O1O1S37Q35O2Q1WQ1Ef4O1O1Q1XQ1Ef4O1O1O5O2Q1YQ1ZQ1[Q35O1Q1\Q1Bf4O1O1Q1]Q1Bf4O1O1S38Q36Q37O5Q1TQ38Q35O2Q1PQ32Q35O2O3O2S39O1S3:n0100000020001S3;Q1:f0O1O3Q17Q18Q1?Q1af1O1Q1af5O1O3S3<Q17Q18Q1?Q1cf1O1Q1cf5O1O3Q17Q18Q1?Q1df1O1Q1df5O1O3Q17Q18Q1?Q1hQ2WO3Q17Q18Q1?Q1kQ2YO3Q17Q18Q1?Q1oQ2]O3Q17Q18Q1?Q1rQ2_O3Q17Q18Q1?Q1uQ2aO3Q17Q18Q1?Q1wQ2cO3Q17Q18Q1?Q1yQ2eO3Q18Q1?Q1{Q2gO3O2O2O2O2O2O2O2O2O2O2pB1000pB1120Q10Q18Q19Q3;Q1Jf0O1O3Q3<pB1000pB1121O2f0Q1}Q10Q18Q19Q1Jf3O1Q1:f0O1O3S3=Q1|pB1000pB1120Q10Q18Q19Q1Jf3O1Q1Jf0O1O3S3>Q1bpB1000pB1121Q10Q3=Q2;Q19Q1Jf4O1Q19Q19p-0f0Q2vQ2uQ2vQ2vQ2vn0112200051012310123201231241012500pB0126Q2xQ1:f1O1f0O6Q2vQ2yQ17Q18Q1?Q1af2O1Q1af5O1O3S3?Q17Q18Q1?Q1cf2O1Q1cf5O1O3Q17Q18Q1?Q1df2O1Q1df5O1O3Q17Q18Q1?Q1eQ1fQ14f2O1O1S3@O1S3AQ2WO3Q17Q18Q1?Q1jQ3@O1S3BQ2YO3Q17Q18Q1?Q1lQ1mQ14f2O1O1S3CO1S3DQ2]O3Q17Q18Q1?Q1qQ3CO1S3EQ2_O3Q17Q18Q1?Q1sQ1tQ14f2O1O1O1S3FQ2aO3Q17Q18Q1?Q1vQ3@O1S3GQ2cO3Q17Q18Q1?Q1xQ3@O1S3HQ2eO3Q18Q1?Q1zQ3@O1S3IQ2gO3O2O2O2O2O2O2O2O2O2O2f0O2pB2128pB0127pB0120Q10Q3>Q25Q19Q10Q19Q19Q10f0f6f0f7f6f5n0112200051012310123201231241012500pB0126Q1Jf4O1Q1Jf1O1f0O6Q18Q10f4f1O3Q18Q10f5f2O3Q2;Q10f6Q10Q18Q1?Q1af0O1Q1af7O1O3S3JpB0121Q2qQ1?Q1af6O1O2S3Kf3f0O6pB0127f0O1pB2128pB0127pB0121O4Q1}Q10Q18Q19Q1_Q1:f0O1O3S3LQ1|pB1000pB1120Q10Q18Q19Q1_Q1Jf0O1O3S3MQ1bpB1000pB1121Q10Q3LQ25Q19Q10Q19Q19Q10f0f0Q26Q14Q1LQ1Mf6Q1NQ14f6O1Q1OQ1PQ12Q13Q14f6O1O1O1S3NQ16Q1?Q1@Q1AQ1Bf6O1O1S3OQ16Q1?Q1@Q1DQ1Ef6O1O1S3PQ3NO2Q3PQ3Nn0100000020000S3QO2Q3OQ3Qn0100000020000S3RO2O1O2S3SO2Q1QQ1RQ1Ef6O1O1S3TQ1PQ3PQ3RO2Q1TQ1UQ1Ef6O1O1S3UQ3RO2Q1WQ1Ef6O1O1Q1XQ1Ef6O1O1O5S3VO2S3WO1Q29Q3WO1Q1EQ3WO1Q1YQ1ZQ1[Q3RO1Q1\Q1Bf6O1O1Q1]Q1Bf6O1O1S3XQ3TQ3UO5Q1TQ3XQ3RO2Q1PQ3OQ3RO2O3S3YQ1cQ3WO1Q1dQ3WO1Q1aQ3WO1O7S3ZQ26Q14Q1LQ1Mf7Q1NQ14f7O1Q1OQ1PQ12Q13Q14f7O1O1O1S3[Q16Q1?Q1@Q1AQ1Bf7O1O1S3\Q16Q1?Q1@Q1DQ1Ef7O1O1S3]Q3[O2Q3]Q3[n0100000020000S3^O2Q3\Q3^n0100000020000S3_O2O1O2O2Q1QQ1RQ1Ef7O1O1S3`Q1PQ3]Q3_O2Q1TQ1UQ1Ef7O1O1S3aQ3_O2Q1WQ1Ef7O1O1Q1XQ1Ef7O1O1O5O2S3bO1Q29Q3bO1Q1EQ3bO1Q1YQ1ZQ1[Q3_O1Q1\Q1Bf7O1O1Q1]Q1Bf7O1O1S3cQ3`Q3aO5Q1TQ3cQ3_O2Q1PQ3\Q3_O2O3Q1cQ3bO1Q1dQ3bO1Q1aQ3bO1O7Q3ZQ26Q14Q1LQ1Mf5Q1NQ14f5O1Q1OQ1PQ12Q13Q14f5O1O1O1S3dQ16Q1?Q1@Q1AQ1Bf5O1O1S3eQ16Q1?Q1@Q1DQ1Ef5O1O1S3fQ3dO2Q3fQ3dn0100000020000S3gO2Q3eQ3gn0100000020000S3hO2O1O2O2Q1QQ1RQ1Ef5O1O1S3iQ1PQ3fQ3hO2Q1TQ1UQ1Ef5O1O1S3jQ3hO2Q1WQ1Ef5O1O1Q1XQ1Ef5O1O1O5O2S3kO1Q29Q3kO1Q1EQ3kO1Q1YQ1ZQ1[Q3hO1Q1\Q1Bf5O1O1Q1]Q1Bf5O1O1S3lQ3iQ3jO5Q1TQ3lQ3hO2Q1PQ3eQ3hO2O3S3mQ1cQ3kO1Q1dQ3kO1Q1aQ3kO1O7n0112200051012311123211231241112501pB0126Q3:Q1:f1O1f0O6Q18Q10Q39f1O3Q18Q10Q1KQ3kQ3mO2f2O3Q2;Q10Q1KQ3WQ3YO2S3nQ10Q17Q3JQ17Q18Q1?Q1cf0O1Q1cf7O1O3Q17Q18Q1?Q1df0O1Q1df7O1O3Q17Q18Q1?Q2>Q1eQ1fQ14f7O1O1S3oO1O3Q17Q18Q1?Q2AQ1jQ3oO1O3Q17Q18Q1?Q2DQ1lQ1mQ14f7O1O1S3pO1O3Q17Q18Q1?Q2GQ1qQ3pO1O3Q17Q18Q1?Q2IQ1sQ1tQ14f7O1O1O1O3Q17Q18Q1?Q2KQ1vQ3oO1O3Q17Q18Q1?Q2MQ1xQ3oO1O3Q18Q1?Q2OQ1zQ3oO1O3O2O2O2O2O2O2O2O2O2O2pB0120Q1}Q18Q1?Q1aQ26Q14Q26Q14Q26Q3SQ29f6O1Q1Ef6O1Q1Bf6O1Q1cf6O1Q1df6O1Q1af6O1O7S3qO1Q29Q3qO1Q3VQ1BQ3qO1Q1cQ3qO1Q1dQ3qO1Q1aQ3qO1O7S3rO1Q29Q3rO1Q1EQ3rO1Q3YQ1cQ3rO1Q1dQ3rO1Q1aQ3rO1O7S3sO1Q1af6O1O3Q17Q18Q1?Q1cQ3sO1Q1cf6O1O3S3tQ17Q18Q1?Q1dQ3sO1Q1df6O1O3S3uQ17Q18Q1?Q1eQ1fQ14Q3sO1S3vO1S3wO1Q2@O3S3xQ17Q18Q1?Q1jQ3wO1Q2BO3S3yQ17Q18Q1?Q1lQ1mQ3vO1S3zO1Q2FO3S3{Q17Q18Q1?Q1qQ3zO1Q2HO3S3|Q17Q18Q1?Q1sQ1tQ3vO1O1Q2JO3S3}Q17Q18Q1?Q1vQ3wO1Q2LO3S3~Q17Q18Q1?Q1xQ3wO1Q2NO3S40Q18Q1?Q1zQ3wO1Q2PO3S41O2S42O2S43O2S44O2S45O2S46O2S47O2S48O2S49O2Q3KQ1}Q3tQ49Q2qQ1?Q1cf6O1O2Q1}Q3uQ48Q2qQ1?Q1df6O1O2Q1}Q3xQ47Q2qQ1?Q2@O2Q1}Q3yQ46Q2qQ1?Q2BO2Q1}Q3{Q45Q2qQ1?Q2FO2Q1}Q3|Q44Q2qQ1?Q2HO2Q1}Q3}Q43Q2qQ1?Q2JO2Q1}Q3~Q42Q2qQ1?Q2LO2Q1}Q40Q41Q2qQ1?Q2NO2Q2qQ1?Q2PO2O4O4O4O4O4O4O4O4O4O4Q17Q18Q1?Q1aQ3nO1Q1af6O1O3Q17Q18Q1?Q1cQ3nO1Q1cf6O1O3Q17Q18Q1?Q1dQ3nO1Q1df6O1O3Q17Q18Q1?Q1eQ1fQ14Q3nO1S4:O1S4;O1Q2@O3Q17Q18Q1?Q1jQ4;O1Q2BO3Q17Q18Q1?Q1lQ1mQ4:O1S4<O1Q2FO3Q17Q18Q1?Q1qQ4<O1Q2HO3Q17Q18Q1?Q1sQ1tQ4:O1O1Q2JO3Q17Q18Q1?Q1vQ4;O1Q2LO3Q17Q18Q1?Q1xQ4;O1Q2NO3Q18Q1?Q1zQ4;O1Q2PO3O2O2O2O2O2O2O2O2O2O2ef3f0O6pB0127f0O1pB2128pB0127pB0120Q10Q3MQ2;Q19Q3:Q2wQ2xQ1Jf1O1f0O6Q2vQ2yQ3?f0O2pB2128pB0127pB0121O4i291bn0112901020101pB2129n0112901020101pB2129Q17Q10Q18Q19Q16Q19Q11Q2|Q15O2Q1:Q1;f1Q1<O2O1Q16Q19Q30Q1Jf1O1Q1:Q1KQ1LQ1Mf1Q1NQ14f1O1Q1OQ1PQ2|Q2~O2O1O2O2Q1QQ1RQ1Ef1O1O1S4=Q1PQ2{Q2~O2Q1TQ1UQ1Ef1O1O1S4>Q2~O2Q1WQ1Ef1O1O1Q1XQ1Ef1O1O1O5O2Q1YQ1ZQ1[Q2~O1Q1\Q1Bf1O1O1Q1]Q1Bf1O1O1S4?Q4=Q4>O5Q1TQ4?Q2~O2Q1PQ2zQ2~O2O3O2O1n0100000020001n0100000020001S4@Q1:f0O1O3Q17Q18Q1?Q1af1O1Q1af2O1O3S4AQ17Q18Q1?Q1cf1O1Q1cf2O1O3Q17Q18Q1?Q1df1O1Q1df2O1O3Q17Q18Q1?Q1hQ3AO3Q17Q18Q1?Q1kQ3BO3Q17Q18Q1?Q1oQ3DO3Q17Q18Q1?Q1rQ3EO3Q17Q18Q1?Q1uQ3FO3Q17Q18Q1?Q1wQ3GO3Q17Q18Q1?Q1yQ3HO3Q18Q1?Q1{Q3IO3O2O2O2O2O2O2O2O2O2O2S4BpB1000pB1120Q10Q18Q19Q4@Q1Jf0O1O3Q4ApB1000pB1121O2eQ17Q10Q18Q19g01<:S4Cf1O1Q1:f0O1O3Q4BpB1000pB1120Q10Q18Q19Q4Cf1O1Q1Jf0O1O3Q4ApB1000pB1121O2epB0123o").
Qed.

(** Prefix identification: equal-length prefixes of one list are equal. *)
Lemma zr_app_inj : forall (l1 l2 r1 r2 : list Z),
  length l1 = length l2 -> l1 ++ r1 = l2 ++ r2 ->
  l1 = l2 /\ r1 = r2.
Proof.
  induction l1 as [|a l1 IH]; intros [|b l2] r1 r2 HL HE;
    try discriminate HL.
  - split; [reflexivity | exact HE].
  - cbn in HL, HE. injection HE as <- HE.
    destruct (IH l2 r1 r2 ltac:(lia) HE) as [-> ->].
    split; reflexivity.
Qed.

Lemma zr_mapseq_len : forall (f : nat -> Z) n,
  length (map f (seq 0 n)) = n.
Proof. intros f n. now rewrite length_map, length_seq. Qed.

(** THE COPY LOOP: the whole pending stored length transfers (with the
    reader/output accounting of [zr_copy_exit]), or the run exits into
    an absorbed arm. *)
Lemma zr_copy_loop : forall n c q,
  (Z.to_nat (u_length (s_cur (q_st q))) <= n)%nat ->
  zr_copy_entry q ->
  zr_copy_exit c q.
Proof.
  induction n as [|n IH]; intros c q Hn Hentry;
  pose proof Hentry as (Hwf & Hput & Hleft & Hlen & Hm);
  destruct (zr_copy_step q Hwf Hleft Hput Hlen)
    as [[E0 EC] | [EL | (c2 & q' & Hc2 & Hc2h & Hc2o & EC & HLen'
                         & HMode & HHold & HBits & HBytes & HWf'
                         & HPut' & HLeft' & HSlice)]].
  (* --- length 0: one step to M_TYPE (both n cases) --- *)
  1,4:
    left;
    exists 1%nat, (qmode q M_TYPE);
    rewrite E0; change (Z.to_nat 0) with 0%nat; cbn [seq map];
    (split;
     [ apply inf_iter_one; rewrite (zr_step_at_copy c q Hm); exact EC |]);
    unfold qmode, qset_st; cbn [q_br q_ob q_st q_in q_out q_ret];
    repeat split; try reflexivity; try lia;
    try (rewrite app_nil_r; reflexivity);
    try (destruct Hwf as (Hw1 & Hw2 & Hw3 & Hw4); try lia;
         match goal with |- context [br_in ?b ?k] =>
           specialize (Hw4 k); lia end).
  (* --- starvation/fill leave (both n cases) --- *)
  1,3:
    right;
    exists 1%nat, (InfLeave q);
    (split;
     [ apply inf_loop_one_exit;
       [ rewrite (zr_step_at_copy c q Hm); exact EL | exact I ]
     | reflexivity ]).
  (* --- transfer at n = 0: measure exhausted --- *)
  { exfalso.
    pose proof (Z2Nat.id (u_length (s_cur (q_st q))) ltac:(lia)) as HID.
    assert (HZ : Z.to_nat (u_length (s_cur (q_st q))) = 0%nat) by lia.
    rewrite HZ in HID. cbn in HID. lia. }
  (* --- transfer at n = S n: recurse and compose --- *)
  destruct (zr_copy_frame q) as [HF _].
  destruct (HF q' EC)
    as (HRet & HIn & HOut & HLast & HWrap & HWsz & HWh & HSn & HFl
        & HCk & HTo).
  assert (Hentry' : zr_copy_entry q').
  { unfold zr_copy_entry.
    split; [exact HWf'|].
    split; [rewrite HPut'; lia|].
    split; [rewrite HLeft'; lia|].
    split; [rewrite HLen'; lia|].
    rewrite HMode; exact Hm. }
  assert (Hn' : (Z.to_nat (u_length (s_cur (q_st q'))) <= n)%nat)
    by (rewrite HLen'; lia).
  destruct (IH c q' Hn' Hentry') as [AG | EX].
  - (* agreement composes *)
    left.
    destruct AG as (k & q'' & HI & HBt2 & HH2 & HB2 & HW2 & HS2 & HP2
                    & HSum2 & HOl2 & HM2 & HL2 & HR2 & HIn2 & HOut2
                    & HWr2 & HWs2 & HWh2 & HSn2 & HFl2 & HCk2 & HTo2).
    set (lenq := u_length (s_cur (q_st q))) in *.
    set (A := map (fun m => br_in (q_br q) (br_next (q_br q) + Z.of_nat m))
                  (seq 0 (Z.to_nat c2))) in *.
    set (B := map (fun m => br_in (q_br q') (br_next (q_br q') + Z.of_nat m))
                  (seq 0 (Z.to_nat (u_length (s_cur (q_st q')))))) in *.
    set (P := map (fun m => br_in (q_br q) (br_next (q_br q) + Z.of_nat m))
                  (seq 0 (Z.to_nat lenq))) in *.
    assert (HAB : br_bytes (q_br q) = (A ++ B) ++ br_bytes (q_br q''))
      by (rewrite HBytes, HBt2; now rewrite app_assoc).
    assert (HlenAB : length (A ++ B) = Z.to_nat lenq).
    { rewrite length_app. unfold A, B.
      rewrite !zr_mapseq_len, HLen'. unfold lenq. lia. }
    assert (Hlenhave : lenq <= br_have (q_br q)).
    { pose proof (br_bytes_length (q_br q)) as HhaveN.
      assert (HLL : length (br_bytes (q_br q))
              = (length (A ++ B) + length (br_bytes (q_br q'')))%nat)
        by (rewrite HAB; apply length_app).
      rewrite HhaveN, HlenAB in HLL. unfold lenq in *. lia. }
    assert (HP : br_bytes (q_br q)
                 = P ++ map (fun m => br_in (q_br q)
                              (br_next (q_br q) + lenq + Z.of_nat m))
                        (seq 0 (Z.to_nat (br_have (q_br q) - lenq)))).
    { unfold br_bytes at 1. unfold P.
      apply (zr_bytes_split (br_in (q_br q)) (br_have (q_br q))
               (br_next (q_br q)) lenq).
      unfold lenq in *. lia. }
    assert (HABP : A ++ B = P).
    { destruct (zr_app_inj (A ++ B) P
                  (br_bytes (q_br q''))
                  (map (fun m => br_in (q_br q)
                         (br_next (q_br q) + lenq + Z.of_nat m))
                       (seq 0 (Z.to_nat (br_have (q_br q) - lenq))))
                  ltac:(rewrite HlenAB; unfold P;
                        now rewrite zr_mapseq_len)
                  ltac:(rewrite <- HAB; exact HP)) as [HH _].
      exact HH. }
    exists (1 + k)%nat, q''.
    split.
    { rewrite (inf_iter_add 1 k c q q'); [ exact HI |].
      apply inf_iter_one. rewrite (zr_step_at_copy c q Hm). exact EC. }
    split.
    { rewrite HAB, HABP. reflexivity. }
    split. { now rewrite HH2, HHold. }
    split. { now rewrite HB2, HBits. }
    split. { exact HW2. }
    split.
    { rewrite HS2, HSlice, <- app_assoc, HABP. reflexivity. }
    split. { rewrite HP2, HPut', HLen'. unfold lenq. lia. }
    split. { rewrite HSum2, HPut', HLeft'. lia. }
    split. { exact HOl2. }
    split. { exact HM2. }
    split. { now rewrite HL2, HLast. }
    split. { now rewrite HR2, HRet. }
    split. { now rewrite HIn2, HIn. }
    split. { now rewrite HOut2, HOut. }
    split. { now rewrite HWr2, HWrap. }
    split. { now rewrite HWs2, HWsz. }
    split. { now rewrite HWh2, HWh. }
    split. { now rewrite HSn2, HSn. }
    split. { now rewrite HFl2, HFl. }
    split. { now rewrite HCk2, HCk. }
    { now rewrite HTo2, HTo. }
  - (* absorbed exit composes through the first step *)
    right.
    destruct EX as (m & sx & HLp & HMatch).
    exists (1 + m)%nat, sx.
    split.
    { apply (inf_loop_after_iter 1 c q q');
        [ apply inf_iter_one; rewrite (zr_step_at_copy c q Hm); exact EC
        | exact HLp ]. }
    { destruct sx as [qx|qx|qx r| |mx]; try exact HMatch; try contradiction.
      rewrite HMatch. exact HRet. }
Qed.

(* ==========================================================================
   4.  Frame/dispatch plumbing for the walk: TYPEDO preserves [h_wrap]
       (the ONLY writer of [h_wrap] is [set_wrap], whose lone call site is
       [inflateReset2] -- initialisation, not the step loop; so every arm
       is a reflexivity leaf), the M_STORED dispatch, and first-step
       aliasing (two states whose next step is THE SAME step function
       value share every iterate/loop of positive index).
   ========================================================================== *)

Lemma zr_typedo_ride : forall c q q',
  inf_TYPEDO c q = InfCont q' ->
  h_wrap (s_hdr (q_st q')) = h_wrap (s_hdr (q_st q))
  /\ w_whave (s_win (q_st q')) = w_whave (s_win (q_st q))
  /\ t_sane (s_tab (q_st q')) = t_sane (s_tab (q_st q))
  /\ h_flags (s_hdr (q_st q')) = h_flags (s_hdr (q_st q))
  /\ h_check (s_hdr (q_st q')) = h_check (s_hdr (q_st q))
  /\ h_total (s_hdr (q_st q')) = h_total (s_hdr (q_st q)).
Proof.
  intros c q q' H.
  unfold inf_TYPEDO in H. cbv zeta in H.
  destruct (negb (h_last (s_hdr (q_st q)) =? 0)); cbv beta iota in H.
  { injection H as <-. repeat split; reflexivity. }
  destruct (inf_nb 3 (q_br q)) as [b|b]; cbv beta iota in H;
    [| discriminate].
  destruct (Z.eqb (br_bits_of 2 (br_dropbits 1 b)) 0); cbv beta iota in H.
  { injection H as <-. repeat split; reflexivity. }
  destruct (Z.eqb (br_bits_of 2 (br_dropbits 1 b)) 1); cbv beta iota in H.
  { destruct (Z.eqb (n_flush c) Z_TREES); cbv beta iota in H;
      [discriminate | injection H as <-; repeat split; reflexivity]. }
  destruct (Z.eqb (br_bits_of 2 (br_dropbits 1 b)) 2); cbv beta iota in H;
    injection H as <-; repeat split; reflexivity.
Qed.

(** Reader-side companions: [br_haligned] vacuity at a
    drained hold, and its preservation through the TYPEDO reads on the
    walk's [h_last = 0] path. *)
Lemma zr_haligned0 : forall b, br_bits b = 0 -> W2Stream.br_haligned b.
Proof.
  intros b E j Hj. exfalso. rewrite E in Hj. cbn in Hj. lia.
Qed.

Lemma zr_typedo_reader : forall c q q',
  h_last (s_hdr (q_st q)) = 0 ->
  br_wf (q_br q) ->
  inf_TYPEDO c q = InfCont q' ->
  W2Stream.br_haligned (q_br q) -> W2Stream.br_haligned (q_br q').
Proof.
  intros c q q' Hlast Hwf H Hal.
  unfold inf_TYPEDO in H. cbv zeta in H.
  rewrite Hlast in H. change (negb (0 =? 0)) with false in H.
  cbv beta iota in H.
  destruct (inf_nb 3 (q_br q)) as [b|b] eqn:EN; cbv beta iota in H;
    [| discriminate].
  pose proof (inf_nb_align 3 (q_br q) b Hwf ltac:(lia) EN Hal) as Hab.
  pose proof (InflateThy.inf_nb_ok 3 (q_br q) b EN) as H3.
  assert (Hb1 : br_bits (br_dropbits 1 b) = br_bits b - 1)
    by (unfold br_dropbits; reflexivity).
  assert (Hgoal : W2Stream.br_haligned (br_dropbits 2 (br_dropbits 1 b))).
  { apply br_haligned_dropbits; [rewrite Hb1; lia|].
    apply br_haligned_dropbits; [lia | exact Hab]. }
  destruct (Z.eqb (br_bits_of 2 (br_dropbits 1 b)) 0);
    cbv beta iota in H.
  { injection H as <-. exact Hgoal. }
  destruct (Z.eqb (br_bits_of 2 (br_dropbits 1 b)) 1);
    cbv beta iota in H.
  { destruct (Z.eqb (n_flush c) Z_TREES); cbv beta iota in H;
      [discriminate | injection H as <-; exact Hgoal]. }
  destruct (Z.eqb (br_bits_of 2 (br_dropbits 1 b)) 2);
    cbv beta iota in H;
    injection H as <-; exact Hgoal.
Qed.

(* ==========================================================================
   5.  The stored BLOCK TRIP: from the post-TYPEDO [M_STORED] dispatch
       state, the machine trip IS [decode_stored] on the same stream (the
       header via [zr_stored_sound], the payload via [zr_copy_loop] and
       the [read_bytes]/[bytes_bits] bridge), or an absorbed arm.  Exit
       arms mirror [zr_huff_exit] so the walk composes all three block
       kinds uniformly.
   ========================================================================== *)

Lemma zr_stored_trip : forall c q,
  zr_cflush_ok c ->
  br_wf (q_br q) ->
  0 <= o_put (q_ob q) ->
  0 <= o_left (q_ob q) ->
  h_mode (s_hdr (q_st q)) = M_STORED ->
  (exists k q' payload,
     inf_iter k c q = Some q'
     /\ decode_stored (br_stream (q_br q))
        = Some (payload, br_stream (q_br q'))
     /\ br_wf (q_br q')
     /\ ob_slice (q_ob q') 0 (o_put (q_ob q'))
        = ob_slice (q_ob q) 0 (o_put (q_ob q)) ++ payload
     /\ o_put (q_ob q') + o_left (q_ob q')
        = o_put (q_ob q) + o_left (q_ob q)
     /\ 0 <= o_put (q_ob q')
     /\ 0 <= o_left (q_ob q')
     /\ h_mode (s_hdr (q_st q')) = M_TYPE
     /\ h_last (s_hdr (q_st q')) = h_last (s_hdr (q_st q))
     /\ q_ret q' = q_ret q /\ q_in q' = q_in q /\ q_out q' = q_out q
     /\ h_wrap (s_hdr (q_st q')) = h_wrap (s_hdr (q_st q))
     /\ w_wsize (s_win (q_st q')) = w_wsize (s_win (q_st q))
     /\ w_whave (s_win (q_st q')) = w_whave (s_win (q_st q))
     /\ t_sane (s_tab (q_st q')) = t_sane (s_tab (q_st q))
     /\ h_flags (s_hdr (q_st q')) = h_flags (s_hdr (q_st q))
     /\ h_check (s_hdr (q_st q')) = h_check (s_hdr (q_st q))
     /\ h_total (s_hdr (q_st q')) = h_total (s_hdr (q_st q))
     /\ W2Stream.br_haligned (q_br q'))
  \/ (exists k q',
       inf_iter k c q = Some q' /\ h_mode (s_hdr (q_st q')) = M_BAD)
  \/ (exists n s,
       inf_loop n c q = Some s
       /\ match s with
          | InfLeave q2 => q_ret q2 = q_ret q
          | InfCont _ => False | InfRet _ _ => False | InfDead _ => False
          | InfFuel => True
          end).
Proof.
  intros c q Hc Hwf Hput Hleft Hm.
  assert (HF : n_flush c <> Z_TREES) by (destruct Hc as [_ HT]; exact HT).
  destruct (zr_stored_sound c q HF Hwf)
    as [ (b & ES)
       | [ (b & ES)
         | (b & len & r1 & R1 & R2 & Hlen & Hwfb & Hb0 & EARM) ] ].
  - (* starved leave: ret untouched *)
    right; right. exists 1%nat, (InfLeave (qset_br q b)).
    split.
    { apply inf_loop_one_exit;
        [ rewrite (zr_step_at_stored c q Hm); exact ES | exact I ]. }
    reflexivity.
  - (* failed complement check: one continuing step into M_BAD *)
    right; left. exists 1%nat, (qbad (qset_br q b) MSG_STORED_LEN).
    split.
    { apply inf_iter_one. rewrite (zr_step_at_stored c q Hm). exact ES. }
    reflexivity.
  - (* the transfer: header agreed, payload via the copy loop *)
    set (q1 := qmode (qset_br (qset_st q (set_length (q_st q) len))
                        (br_initbits b)) M_COPY_) in *.
    set (q2 := qmode q1 M_COPY).
    assert (Hm2 : h_mode (s_hdr (q_st q2)) = M_COPY) by reflexivity.
    assert (HSTEP : inf_step c q = inf_step c q2).
    { rewrite (zr_step_at_stored c q Hm), EARM,
        (zr_step_at_copy c q2 Hm2).
      unfold inf_COPY_. reflexivity. }
    assert (Hentry2 : zr_copy_entry q2).
    { unfold zr_copy_entry.
      split; [exact Hwfb|].
      split; [exact Hput|].
      split; [exact Hleft|].
      split; [exact Hlen|].
      exact Hm2. }
    destruct (zr_copy_loop (Z.to_nat (u_length (s_cur (q_st q2)))) c q2
                (Nat.le_refl _) Hentry2) as [AG | EX].
    + (* agreement: identify the trip with decode_stored *)
      destruct AG as (k & q3 & HI & HBytes & HHold & HBits & HWf3 & HSlice
                      & HPut3 & HSum3 & HOl3 & HM3 & HL3 & HR3 & HIn3
                      & HOut3 & HWr3 & HWs3 & HWh3 & HSn3 & HFl3c
                      & HCk3c & HTo3c).
      destruct k as [|k'].
      { exfalso. cbn [inf_iter] in HI. injection HI as <-.
        rewrite Hm2 in HM3. discriminate. }
      left. exists (S k'), q3.
      exists (map (fun m => br_in (q_br q2) (br_next (q_br q2) + Z.of_nat m))
                  (seq 0 (Z.to_nat (u_length (s_cur (q_st q2)))))).
      split. { exact (inf_iter_alias_S c q q2 k' q3 HSTEP HI). }
      split.
      { unfold decode_stored.
        rewrite R1. cbv beta iota.
        rewrite R2. cbv beta iota.
        rewrite <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l, Z.eqb_refl.
        cbv beta iota.
        assert (HS1 : br_stream (br_initbits b)
                      = bytes_bits (br_bytes (q_br q2))).
        { unfold br_stream. rewrite Hb0, zwrite_0. reflexivity. }
        assert (HB3 : br_bits (q_br q3) = 0)
          by (rewrite HBits; exact Hb0).
        assert (HS3 : br_stream (q_br q3)
                      = bytes_bits (br_bytes (q_br q3))).
        { unfold br_stream. rewrite HB3, zwrite_0. reflexivity. }
        rewrite HS1, HS3, HBytes, bytes_bits_app.
        set (MAP := map (fun m => br_in (q_br q2)
                           (br_next (q_br q2) + Z.of_nat m))
                        (seq 0 (Z.to_nat (u_length (s_cur (q_st q2)))))).
        replace (Z.to_nat len) with (length MAP)
          by (unfold MAP; rewrite zr_mapseq_len; reflexivity).
        rewrite read_bytes_bytes_bits.
        rewrite stored_map_u8_id; [reflexivity|].
        apply Forall_forall. intros y Hy.
        apply in_map_iff in Hy. destruct Hy as (m & Hme & _).
        rewrite <- Hme.
        destruct Hwfb as (_ & _ & _ & Hr4). exact (Hr4 _). }
      split. { exact HWf3. }
      split. { exact HSlice. }
      split. { exact HSum3. }
      split.
      { rewrite HPut3.
        change (o_put (q_ob q2)) with (o_put (q_ob q)).
        change (u_length (s_cur (q_st q2))) with len.
        lia. }
      split. { exact HOl3. }
      split. { exact HM3. }
      split. { exact HL3. }
      split. { exact HR3. }
      split. { exact HIn3. }
      split. { exact HOut3. }
      split. { exact HWr3. }
      split. { exact HWs3. }
      split. { exact HWh3. }
      split. { exact HSn3. }
      split. { rewrite HFl3c. reflexivity. }
      split. { rewrite HCk3c. reflexivity. }
      split. { rewrite HTo3c. reflexivity. }
      apply zr_haligned0. rewrite HBits. exact Hb0.
    + (* absorbed exit transfers through the shared first step *)
      right; right.
      destruct EX as (n & s & HL & HMatch).
      destruct n as [|n']; [cbn [inf_loop] in HL; discriminate|].
      exists (S n'), s.
      split. { exact (inf_loop_alias_S c q q2 n' s HSTEP HL). }
      destruct s as [qx|qx|qx r| |]; exact HMatch.
Qed.

(* ==========================================================================
   6.  THE BODY WALK.  Wrap-agnostic; hypothesized on the two huffman
       residues; two entries (M_TYPE; wrap-0 M_HEAD via the delegated
       TYPEDO).  The agreement arm IS [dec_stream_from] on the entry
       stream at the entry output slice (general-acc form; at the face
       assemblies' entry states [o_put = 0] gives [dec_stream_rem]).
   ========================================================================== *)

Definition zr_body_entry (q : InfSt) : Prop :=
  br_wf (q_br q)
  /\ 0 <= o_put (q_ob q)
  /\ 0 <= o_left (q_ob q)
  /\ q_out q = o_put (q_ob q) + o_left (q_ob q)
  /\ q_out q <= 4294967295
  /\ w_whave (s_win (q_st q)) = 0
  /\ t_sane (s_tab (q_st q)) <> 0
  /\ q_ret q = 0
  /\ h_last (s_hdr (q_st q)) = 0
  /\ W2Stream.br_haligned (q_br q)
  /\ br_have (q_br q) + br_bits (q_br q) / 8 <= 4294967290.

Definition zr_body_exit (c : InfCtx) (q : InfSt) : Prop :=
  (exists k q' out,
     inf_iter k c q = Some q'
     /\ dec_stream_from (br_stream (q_br q))
          (ob_slice (q_ob q) 0 (o_put (q_ob q)))
        = Some (out, br_stream (q_br q'))
     /\ ob_slice (q_ob q') 0 (o_put (q_ob q')) = out
     /\ br_wf (q_br q')
     /\ 0 <= o_put (q_ob q')
     /\ 0 <= o_left (q_ob q')
     /\ o_put (q_ob q') + o_left (q_ob q')
        = o_put (q_ob q) + o_left (q_ob q)
     /\ h_mode (s_hdr (q_st q')) = M_TYPE
     /\ h_last (s_hdr (q_st q')) <> 0
     /\ q_ret q' = q_ret q /\ q_in q' = q_in q /\ q_out q' = q_out q
     /\ h_wrap (s_hdr (q_st q')) = h_wrap (s_hdr (q_st q))
     /\ h_flags (s_hdr (q_st q')) = h_flags (s_hdr (q_st q))
     /\ h_check (s_hdr (q_st q')) = h_check (s_hdr (q_st q))
     /\ h_total (s_hdr (q_st q')) = h_total (s_hdr (q_st q))
     /\ w_wsize (s_win (q_st q')) = w_wsize (s_win (q_st q))
     /\ w_whave (s_win (q_st q')) = w_whave (s_win (q_st q))
     /\ t_sane (s_tab (q_st q')) = t_sane (s_tab (q_st q))
     /\ W2Stream.br_haligned (q_br q')
     /\ br_have (q_br q') + br_bits (q_br q') / 8 <= 4294967290)
  \/ (exists k q',
      inf_iter k c q = Some q' /\ h_mode (s_hdr (q_st q')) = M_BAD)
  \/ (exists n s,
      inf_loop n c q = Some s
      /\ match s with
         | InfLeave q2 => q_ret q2 = q_ret q
         | InfCont _ => False | InfRet _ _ => False | InfDead _ => False
         | InfFuel => True
         end).

Lemma zr_body_tail : forall n' c q k13 lastb q3,
  (forall q0,
      (length (br_stream (q_br q0)) < n')%nat ->
      zr_body_entry q0 ->
      h_mode (s_hdr (q_st q0)) = M_TYPE ->
      zr_body_exit c q0) ->
  (length (br_stream (q_br q)) <= n')%nat ->
  0 <= lastb < 2 ->
  br_wf (q_br q) ->
  q_out q = o_put (q_ob q) + o_left (q_ob q) ->
  q_out q <= 4294967295 ->
  w_whave (s_win (q_st q)) = 0 ->
  t_sane (s_tab (q_st q)) <> 0 ->
  q_ret q = 0 ->
  br_have (q_br q) + br_bits (q_br q) / 8 <= 4294967290 ->
  inf_iter k13 c q = Some q3 ->
  dec_blk (br_stream (q_br q)) (ob_slice (q_ob q) 0 (o_put (q_ob q)))
    = Some (Z.eqb lastb 1,
            ob_slice (q_ob q3) 0 (o_put (q_ob q3)),
            br_stream (q_br q3)) ->
  br_wf (q_br q3) ->
  0 <= o_put (q_ob q3) ->
  0 <= o_left (q_ob q3) ->
  o_put (q_ob q3) + o_left (q_ob q3) = o_put (q_ob q) + o_left (q_ob q) ->
  h_mode (s_hdr (q_st q3)) = M_TYPE ->
  h_last (s_hdr (q_st q3)) = lastb ->
  q_ret q3 = q_ret q -> q_in q3 = q_in q -> q_out q3 = q_out q ->
  h_wrap (s_hdr (q_st q3)) = h_wrap (s_hdr (q_st q)) ->
  w_wsize (s_win (q_st q3)) = w_wsize (s_win (q_st q)) ->
  w_whave (s_win (q_st q3)) = w_whave (s_win (q_st q)) ->
  t_sane (s_tab (q_st q3)) = t_sane (s_tab (q_st q)) ->
  h_flags (s_hdr (q_st q3)) = h_flags (s_hdr (q_st q)) ->
  h_check (s_hdr (q_st q3)) = h_check (s_hdr (q_st q)) ->
  h_total (s_hdr (q_st q3)) = h_total (s_hdr (q_st q)) ->
  W2Stream.br_haligned (q_br q3) ->
  zr_body_exit c q.
Proof.
  intros n' c q k13 lastb q3 IH Hn Hlb Hwf0 Htie Hcap Hwh0 Hsn0 Hrt0
         Hbud0 HI13 Hdec Hwf3 Hput3 Hleft3 Hsum3 Hm3 Hl3 Hret3 Hin3 Hout3
         Hwr3 Hws3 Hwh3 Hsn3 Hfl3 Hck3 Hto3 Hha3.
  pose proof (dec_blk_shorter _ _ _ _ _ Hdec) as Hshort.
  assert (Hbud3d : br_have (q_br q3) + br_bits (q_br q3) / 8
                   <= 4294967290).
  { pose proof (br_budget_mono (q_br q) (q_br q3) Hwf0 Hwf3
                  ltac:(lia)) as HBM. lia. }
  destruct (Z.eqb_spec lastb 1) as [E|N].
  - (* final block: the walk exits here *)
    left. exists k13, q3, (ob_slice (q_ob q3) 0 (o_put (q_ob q3))).
    split. { exact HI13. }
    split.
    { rewrite dec_stream_from_unfold, Hdec. cbv beta iota. reflexivity. }
    split. { reflexivity. }
    split. { exact Hwf3. }
    split. { exact Hput3. }
    split. { exact Hleft3. }
    split. { exact Hsum3. }
    split. { exact Hm3. }
    split. { rewrite Hl3, E. discriminate. }
    split. { exact Hret3. }
    split. { exact Hin3. }
    split. { exact Hout3. }
    split. { exact Hwr3. }
    split. { exact Hfl3. }
    split. { exact Hck3. }
    split. { exact Hto3. }
    split. { exact Hws3. }
    split. { exact Hwh3. }
    split. { exact Hsn3. }
    split. { exact Hha3. }
    exact Hbud3d.
  -
    assert (E0 : lastb = 0) by lia.
    assert (Hentry3 : zr_body_entry q3).
    { split; [exact Hwf3|]. split; [exact Hput3|]. split; [exact Hleft3|].
      split; [rewrite Hout3, Hsum3; exact Htie|].
      split; [rewrite Hout3; exact Hcap|].
      split; [rewrite Hwh3; exact Hwh0|].
      split; [rewrite Hsn3; exact Hsn0|].
      split; [rewrite Hret3; exact Hrt0|].
      split; [rewrite Hl3; exact E0|].
      split; [exact Hha3|].
      exact Hbud3d. }
    destruct (IH q3 ltac:(lia) Hentry3 Hm3) as [AG | [BAD | EX]].
    + left.
      destruct AG as (k2 & q4 & out2 & HI2 & HD2 & HS4 & Hwf4 & Hput4
                      & Hleft4 & Hsum4 & Hm4 & Hl4 & Hret4 & Hin4 & Hout4
                      & Hwr4 & Hfl4 & Hck4 & Hto4 & Hws4 & Hwh4 & Hsn4
                      & Hha4 & Hbud4).
      exists (k13 + k2)%nat, q4, out2.
      split.
      { rewrite (inf_iter_add k13 k2 c q q3 HI13). exact HI2. }
      split.
      { rewrite dec_stream_from_unfold, Hdec. cbv beta iota. exact HD2. }
      split. { exact HS4. }
      split. { exact Hwf4. }
      split. { exact Hput4. }
      split. { exact Hleft4. }
      split. { rewrite Hsum4. exact Hsum3. }
      split. { exact Hm4. }
      split. { exact Hl4. }
      split. { rewrite Hret4. exact Hret3. }
      split. { rewrite Hin4. exact Hin3. }
      split. { rewrite Hout4. exact Hout3. }
      split. { rewrite Hwr4. exact Hwr3. }
      split. { rewrite Hfl4. exact Hfl3. }
      split. { rewrite Hck4. exact Hck3. }
      split. { rewrite Hto4. exact Hto3. }
      split. { rewrite Hws4. exact Hws3. }
      split. { rewrite Hwh4. exact Hwh3. }
      split. { rewrite Hsn4. exact Hsn3. }
      split. { exact Hha4. }
      exact Hbud4.
    + right; left.
      destruct BAD as (k2 & q4 & HI2 & HM4).
      exists (k13 + k2)%nat, q4.
      split; [ rewrite (inf_iter_add k13 k2 c q q3 HI13); exact HI2
             | exact HM4 ].
    + right; right.
      destruct EX as (n2 & s & HL2 & HMt).
      exists (k13 + n2)%nat, s.
      split; [ exact (inf_loop_after_iter k13 c q q3 n2 s HI13 HL2) |].
      destruct s as [qx|qx|qx r| |]; try exact HMt.
      rewrite HMt. exact Hret3.
Qed.

(** One S-case of the walk, parameterised by the TYPEDO source [qsrc] so
    the two entries share it: [qsrc = q] at M_TYPE, [qmode q M_TYPEDO]
    at wrap-0 M_HEAD (the equation premises are reflexivity at both). *)
Lemma zr_body_blocks : forall n' c q qsrc,
  ZrHuffFixedLeg -> ZrHuffDynLeg -> zr_cflush_ok c ->
  (forall q0,
      (length (br_stream (q_br q0)) < n')%nat ->
      zr_body_entry q0 ->
      h_mode (s_hdr (q_st q0)) = M_TYPE ->
      zr_body_exit c q0) ->
  (length (br_stream (q_br q)) <= n')%nat ->
  br_wf (q_br q) ->
  0 <= o_put (q_ob q) ->
  0 <= o_left (q_ob q) ->
  q_out q = o_put (q_ob q) + o_left (q_ob q) ->
  q_out q <= 4294967295 ->
  w_whave (s_win (q_st q)) = 0 ->
  t_sane (s_tab (q_st q)) <> 0 ->
  q_ret q = 0 ->
  W2Stream.br_haligned (q_br q) ->
  br_have (q_br q) + br_bits (q_br q) / 8 <= 4294967290 ->
  inf_step c q = inf_TYPEDO c qsrc ->
  q_br qsrc = q_br q ->
  q_ob qsrc = q_ob q ->
  q_ret qsrc = q_ret q ->
  q_in qsrc = q_in q ->
  q_out qsrc = q_out q ->
  h_last (s_hdr (q_st qsrc)) = 0 ->
  h_wrap (s_hdr (q_st qsrc)) = h_wrap (s_hdr (q_st q)) ->
  w_wsize (s_win (q_st qsrc)) = w_wsize (s_win (q_st q)) ->
  w_whave (s_win (q_st qsrc)) = w_whave (s_win (q_st q)) ->
  t_sane (s_tab (q_st qsrc)) = t_sane (s_tab (q_st q)) ->
  h_flags (s_hdr (q_st qsrc)) = h_flags (s_hdr (q_st q)) ->
  h_check (s_hdr (q_st qsrc)) = h_check (s_hdr (q_st q)) ->
  h_total (s_hdr (q_st qsrc)) = h_total (s_hdr (q_st q)) ->
  zr_body_exit c q.
Proof.
  intros n' c q qsrc HFix HDyn Hc IH Hn Hwf Hput Hleft Htie Hcap Hwh Hsn
         Hrt0 Hha Hbud HSTEP Hbr Hob Hrt Hin Hout Hl0 Hwr Hws Hwhs Hsns
         Hfls Hcks Htos.
  assert (HFl : n_flush c <> Z_TREES) by (destruct Hc as [_ HT]; exact HT).
  assert (Hwfs : br_wf (q_br qsrc)) by (rewrite Hbr; exact Hwf).
  destruct (zr_typedo_cases c qsrc HFl Hl0)
    as [(q1 & ET) | (q2 & ET & ERet)].
  2:{ (* header starvation leave *)
    right; right. exists 1%nat, (InfLeave q2).
    split.
    { apply inf_loop_one_exit; [ rewrite HSTEP; exact ET | exact I ]. }
    rewrite ERet. exact Hrt. }
  assert (HI1 : inf_iter 1 c q = Some q1)
    by (apply inf_iter_one; rewrite HSTEP; exact ET).
  destruct (zr_typedo_sound c qsrc q1 HFl Hl0 Hwfs ET)
    as [HBad | (lastb & ty & r1 & R1 & R2 & HLast1 & Hwf1 & HFrame1 & HArm)].
  { (* reserved block type: M_BAD *)
    right; left. exists 1%nat, q1. split; [exact HI1 | exact HBad]. }
  rewrite Hbr in R1.
  destruct HFrame1 as (HOb1 & HIn1 & HOut1 & HRet1 & HWs1).
  rewrite Hob in HOb1. rewrite Hin in HIn1. rewrite Hout in HOut1.
  rewrite Hrt in HRet1. rewrite Hws in HWs1.
  destruct (zr_typedo_ride c qsrc q1 ET)
    as (HWr1 & HWh1 & HSn1 & HFl1 & HCk1 & HTo1).
  rewrite Hwr in HWr1. rewrite Hwhs in HWh1. rewrite Hsns in HSn1.
  rewrite Hfls in HFl1. rewrite Hcks in HCk1. rewrite Htos in HTo1.
  assert (Hhas : W2Stream.br_haligned (q_br qsrc))
    by (rewrite Hbr; exact Hha).
  assert (Hha1 : W2Stream.br_haligned (q_br q1))
    by (exact (zr_typedo_reader c qsrc q1 Hl0 Hwfs ET Hhas)).
  assert (HlenT : (length (br_stream (q_br q1))
                   <= length (br_stream (q_br q)))%nat).
  { eapply Nat.le_trans;
      [ exact (read_bits_le _ _ _ _ R2)
      | exact (read_bits_le _ _ _ _ R1) ]. }
  assert (Hbud1 : br_have (q_br q1) + br_bits (q_br q1) / 8
                  <= 4294967290).
  { pose proof (br_budget_mono (q_br q) (q_br q1) Hwf Hwf1 HlenT) as HBM.
    lia. }
  pose proof (read_bits_bound _ _ _ _ R1) as Hlb.
  change (2 ^ Z.of_nat 1) with 2 in Hlb.
  assert (Hput1 : 0 <= o_put (q_ob q1)) by (rewrite HOb1; exact Hput).
  assert (Hleft1 : 0 <= o_left (q_ob q1)) by (rewrite HOb1; exact Hleft).
  assert (Htie1 : q_out q1 = o_put (q_ob q1) + o_left (q_ob q1))
    by (rewrite HOut1, HOb1; exact Htie).
  assert (Hcap1 : q_out q1 <= 4294967295) by (rewrite HOut1; exact Hcap).
  assert (Hwh1 : w_whave (s_win (q_st q1)) = 0)
    by (rewrite HWh1; exact Hwh).
  assert (Hsn1 : t_sane (s_tab (q_st q1)) <> 0)
    by (rewrite HSn1; exact Hsn).
  assert (Hrt1 : q_ret q1 = 0) by (rewrite HRet1; exact Hrt0).
  destruct HArm as [ (Hty & Hm1)
                   | [ (Hty & Hm1 & HtL & HtLb & HtD & HtDb)
                     | (Hty & Hm1) ] ]; subst ty.
  - (* ---- stored block ---- *)
    destruct (zr_stored_trip c q1 Hc Hwf1 Hput1 Hleft1 Hm1)
      as [ (k1 & q3 & payload & HI3 & HDs & Hwf3 & HS3 & Hsum3 & Hput3
            & Hleft3 & Hm3 & Hl3 & Hret3 & Hin3 & Hout3 & Hwr3 & Hws3
            & Hwh3 & Hsn3 & Hfl3s & Hck3s & Hto3s & Hha3s)
         | [ (k1 & q3 & HI3 & HM3) | (n1 & s & HL1 & HMt) ] ].
    + apply (zr_body_tail n' c q (1 + k1)%nat lastb q3 IH Hn Hlb Hwf
               Htie Hcap Hwh Hsn Hrt0 Hbud).
      * rewrite (inf_iter_add 1 k1 c q q1 HI1). exact HI3.
      * unfold dec_blk.
        rewrite R1. cbv beta iota.
        rewrite R2. cbv beta iota zeta.
        change (0 =? 0) with true. cbv beta iota.
        rewrite HDs. cbv beta iota.
        rewrite HS3, HOb1. reflexivity.
      * exact Hwf3.
      * exact Hput3.
      * exact Hleft3.
      * rewrite Hsum3, HOb1. reflexivity.
      * exact Hm3.
      * rewrite Hl3. exact HLast1.
      * rewrite Hret3. exact HRet1.
      * rewrite Hin3. exact HIn1.
      * rewrite Hout3. exact HOut1.
      * rewrite Hwr3. exact HWr1.
      * rewrite Hws3. exact HWs1.
      * rewrite Hwh3. exact HWh1.
      * rewrite Hsn3. exact HSn1.
      * rewrite Hfl3s. exact HFl1.
      * rewrite Hck3s. exact HCk1.
      * rewrite Hto3s. exact HTo1.
      * exact Hha3s.
    + right; left. exists (1 + k1)%nat, q3.
      split; [ rewrite (inf_iter_add 1 k1 c q q1 HI1); exact HI3
             | exact HM3 ].
    + right; right. exists (1 + n1)%nat, s.
      split; [ exact (inf_loop_after_iter 1 c q q1 n1 s HI1 HL1) |].
      destruct s as [qx|qx|qx r| |]; try exact HMt.
      rewrite HMt. exact HRet1.
  - (* ---- fixed huffman block ---- *)
    destruct (HFix c q1 Hc Hwf1 Hha1 Hbud1 Hput1 Hleft1 Htie1 Hcap1
                Hwh1 Hsn1 Hm1 HtL HtLb HtD HtDb)
      as [ (k1 & q3 & syms & r3 & HI3 & HDsym & HSt3 & Hwf3 & HRz & Hsum3
            & Hput3 & Hleft3 & Hm3 & Hl3 & HFr3 & Hha3r & Hbud3r)
         | [ (k1 & q3 & HI3 & HM3) | (n1 & s & HL1 & HMt) ] ].
    + destruct HFr3
        as (Hin3 & Hout3 & Hret3 & Hws3 & Hwr3 & Hfl3h & Hck3h & Hto3h
            & Hwh3 & Hsn3).
      apply (zr_body_tail n' c q (1 + k1)%nat lastb q3 IH Hn Hlb Hwf
               Htie Hcap Hwh Hsn Hrt0 Hbud).
      * rewrite (inf_iter_add 1 k1 c q q1 HI1). exact HI3.
      * unfold dec_blk.
        rewrite R1. cbv beta iota.
        rewrite R2. cbv beta iota zeta.
        change (1 =? 0) with false. change (1 =? 1) with true.
        cbv beta iota.
        rewrite HDsym. cbv beta iota.
        rewrite HOb1 in HRz. rewrite HRz. cbv beta iota.
        rewrite HSt3. reflexivity.
      * exact Hwf3.
      * exact Hput3.
      * exact Hleft3.
      * rewrite Hsum3, HOb1. reflexivity.
      * exact Hm3.
      * rewrite Hl3. exact HLast1.
      * rewrite Hret3. exact HRet1.
      * rewrite Hin3. exact HIn1.
      * rewrite Hout3. exact HOut1.
      * rewrite Hwr3. exact HWr1.
      * rewrite Hws3. exact HWs1.
      * rewrite Hwh3. exact HWh1.
      * rewrite Hsn3. exact HSn1.
      * rewrite Hfl3h, HFl1. reflexivity.
      * rewrite Hck3h, HCk1. reflexivity.
      * rewrite Hto3h, HTo1. reflexivity.
      * exact Hha3r.
    + right; left. exists (1 + k1)%nat, q3.
      split; [ rewrite (inf_iter_add 1 k1 c q q1 HI1); exact HI3
             | exact HM3 ].
    + right; right. exists (1 + n1)%nat, s.
      split; [ exact (inf_loop_after_iter 1 c q q1 n1 s HI1 HL1) |].
      destruct s as [qx|qx|qx r| |]; try exact HMt.
      rewrite HMt. exact HRet1.
  - (* ---- dynamic huffman block ---- *)
    destruct (HDyn c q1 Hc Hwf1 Hha1 Hbud1 Hput1 Hleft1 Htie1 Hcap1
                Hwh1 Hsn1 Hrt1 Hm1)
      as [ (lit & dst & r3 & HDD & HEx)
         | [ (k1 & q3 & HI3 & HM3) | (n1 & s & HL1 & HMt) ] ].
    + destruct HEx
        as [ (k1 & q3 & syms & r4 & HI3 & HDsym & HSt3 & Hwf3 & HRz & Hsum3
              & Hput3 & Hleft3 & Hm3 & Hl3 & HFr3 & Hha3r & Hbud3r)
           | [ (k1 & q3 & HI3 & HM3) | (n1 & s & HL1 & HMt) ] ].
      * destruct HFr3
          as (Hin3 & Hout3 & Hret3 & Hws3 & Hwr3 & Hfl3h & Hck3h & Hto3h
              & Hwh3 & Hsn3).
        apply (zr_body_tail n' c q (1 + k1)%nat lastb q3 IH Hn Hlb Hwf
                 Htie Hcap Hwh Hsn Hrt0 Hbud).
        -- rewrite (inf_iter_add 1 k1 c q q1 HI1). exact HI3.
        -- unfold dec_blk.
           rewrite R1. cbv beta iota.
           rewrite R2. cbv beta iota zeta.
           change (2 =? 0) with false. change (2 =? 1) with false.
           change (2 =? 2) with true. cbv beta iota.
           rewrite HDD. cbv beta iota.
           rewrite HDsym. cbv beta iota.
           rewrite HOb1 in HRz. rewrite HRz. cbv beta iota.
           rewrite HSt3. reflexivity.
        -- exact Hwf3.
        -- exact Hput3.
        -- exact Hleft3.
        -- rewrite Hsum3, HOb1. reflexivity.
        -- exact Hm3.
        -- rewrite Hl3. exact HLast1.
        -- rewrite Hret3. exact HRet1.
        -- rewrite Hin3. exact HIn1.
        -- rewrite Hout3. exact HOut1.
        -- rewrite Hwr3. exact HWr1.
        -- rewrite Hws3. exact HWs1.
        -- rewrite Hwh3. exact HWh1.
        -- rewrite Hsn3. exact HSn1.
        -- rewrite Hfl3h, HFl1. reflexivity.
        -- rewrite Hck3h, HCk1. reflexivity.
        -- rewrite Hto3h, HTo1. reflexivity.
        -- exact Hha3r.
      * right; left. exists (1 + k1)%nat, q3.
        split; [ rewrite (inf_iter_add 1 k1 c q q1 HI1); exact HI3
               | exact HM3 ].
      * right; right. exists (1 + n1)%nat, s.
        split; [ exact (inf_loop_after_iter 1 c q q1 n1 s HI1 HL1) |].
        destruct s as [qx|qx|qx r| |]; try exact HMt.
        rewrite HMt. exact HRet1.
    + right; left. exists (1 + k1)%nat, q3.
      split; [ rewrite (inf_iter_add 1 k1 c q q1 HI1); exact HI3
             | exact HM3 ].
    + right; right. exists (1 + n1)%nat, s.
      split; [ exact (inf_loop_after_iter 1 c q q1 n1 s HI1 HL1) |].
      destruct s as [qx|qx|qx r| |]; try exact HMt.
      rewrite HMt. exact HRet1.
Qed.

Lemma zr_body_walk_fuel : forall n c q,
  ZrHuffFixedLeg -> ZrHuffDynLeg -> zr_cflush_ok c ->
  (length (br_stream (q_br q)) < n)%nat ->
  zr_body_entry q ->
  h_mode (s_hdr (q_st q)) = M_TYPE ->
  zr_body_exit c q.
Proof.
  induction n as [|n' IHn]; intros c q HFix HDyn Hc Hn Hentry Hm;
    [lia|].
  destruct Hentry
    as (Hwf & Hput & Hleft & Htie & Hcap & Hwh & Hsn & Hrt0 & Hlast
        & Hha & Hbud).
  apply (zr_body_blocks n' c q q HFix HDyn Hc).
  - intros q0 Hf He0 Hm0. exact (IHn c q0 HFix HDyn Hc Hf He0 Hm0).
  - lia.
  - exact Hwf.
  - exact Hput.
  - exact Hleft.
  - exact Htie.
  - exact Hcap.
  - exact Hwh.
  - exact Hsn.
  - exact Hrt0.
  - exact Hha.
  - exact Hbud.
  - exact (zr_step_at_type c q Hc Hm).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact Hlast.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(** THE WALK, entry 1: at a block boundary ([M_TYPE], not after the
    final block). *)
Theorem zr_body_walk : forall c q,
  ZrHuffFixedLeg -> ZrHuffDynLeg -> zr_cflush_ok c ->
  zr_body_entry q ->
  h_mode (s_hdr (q_st q)) = M_TYPE ->
  zr_body_exit c q.
Proof.
  intros c q HFix HDyn Hc He Hm.
  exact (zr_body_walk_fuel (S (length (br_stream (q_br q)))) c q
           HFix HDyn Hc ltac:(lia) He Hm).
Qed.

Theorem zr_body_walk_head0 : forall c q,
  ZrHuffFixedLeg -> ZrHuffDynLeg -> zr_cflush_ok c ->
  zr_body_entry q ->
  h_mode (s_hdr (q_st q)) = M_HEAD ->
  h_wrap (s_hdr (q_st q)) = 0 ->
  zr_body_exit c q.
Proof.
  intros c q HFix HDyn Hc Hentry Hm Hw.
  destruct Hentry
    as (Hwf & Hput & Hleft & Htie & Hcap & Hwh & Hsn & Hrt0 & Hlast
        & Hha & Hbud).
  apply (zr_body_blocks (length (br_stream (q_br q))) c q
           (qmode q M_TYPEDO) HFix HDyn Hc).
  - intros q0 Hf He0 Hm0. exact (zr_body_walk c q0 HFix HDyn Hc He0 Hm0).
  - exact (Nat.le_refl _).
  - exact Hwf.
  - exact Hput.
  - exact Hleft.
  - exact Htie.
  - exact Hcap.
  - exact Hwh.
  - exact Hsn.
  - exact Hrt0.
  - exact Hha.
  - exact Hbud.
  - exact (zr_step_at_head0 c q Hm Hw).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact Hlast.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Print Assumptions inf_loop_after_iter.
Print Assumptions zr_typedo_cases.
Print Assumptions zr_copy_frame.
Print Assumptions zr_copy_loop.
Print Assumptions zr_typedo_ride.
Print Assumptions zr_stored_trip.
Print Assumptions zr_body_tail.
Print Assumptions zr_body_blocks.
Print Assumptions zr_body_walk.
Print Assumptions zr_body_walk_head0.
