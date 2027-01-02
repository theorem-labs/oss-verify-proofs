(* SPDX-License-Identifier: MIT *)
(** * Q6TblChain — the TABLE-chain value walk: the endpoint.

    The TABLE-chain half of [Q6HuffResidue.ZrHuffDynLeg]: from the ty=2 dispatch state
    ([M_TABLE]), the header chain (TABLE -> LENLENS -> CODELENS) either
    takes an absorbed arm or reaches the LEN dispatch agreeing with
    [decode_dynamic_tables], the runtime tables installed from accepted
    [it_model] builds in the [DynBuild] vocabulary.  The machine falls
    through INTO [inf_LEN_] inside ONE [inf_step], so the hand-over is
    the STEP EQUATION [inf_step c q = inf_LEN_ qL].

    Deliberately REACH-FREE: the payload is [db_installed] plus the raw
    acceptance equations ([db_acc]) — NOT [db_ok], whose [amb_ok] clause
    is a reachability fact ([rc_amb]).

    RESIDUE: [ZrCodesFetchRes] — the per-symbol fetch bridge on an
    accepted CODES build, in exactly [Q6TblChainCore.zr_codes_fetch_bridge]'s
    shape.  Producer: the generic fetch-vs-hdecode instrument or a
    discharge from ZReproQ6K's symbol class at CT_CODES.

    TRUST BOUNDARY: pure Gallina, image-independent. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import
  Base Chunk Bits BwStream ZBitsIn Huff DeflateSpec Inftrees
  InflateFast Inflate InflateThy StepReach ItGTblCover InftreesBridge
  ItGModelExt DynTblOkHolds.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import
  ZReproL0E ZReproQ6A ZReproQ6K Q6HuffResidue Q6TblChainCore
  W2Stream GtBrAlign.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_Q6TblChain () := "I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7ZBitsIn2BR00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4ztblI47Corelib4Init9Datatypes4list00I47Corelib4Init9Datatypes3nat00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4zarrI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItOut00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4ClSt00I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes6option00I47Corelib4Init9Datatypes4prod00I47Corelib7Numbers7BinNums1Z00I47Corelib4Init9Datatypes4bool00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Bits9read_bitsK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproQ6A9br_streamK47Corelib4Init9Datatypes6option01K47Corelib4Init9Datatypes4prod01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7ZBitsIn:br_bits_ofK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7ZBitsIn;br_dropbitsI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2ltC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;DeflateSpec>read_3bit_valsC56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base9arr_eq_onC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5zlensC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;DeflateSpec:scatter_clC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees8it_modelC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees8CT_CODESC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5o_retC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;DeflateSpec<read_lengthsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate5cl_brC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7cl_haveC56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init9Datatypes6lengthC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7cl_lensC46Stdlib5Lists4List2InI47Corelib4Init5Peano2le00C47Corelib4Init5Logic3notC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7CT_LENSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate8codes_wbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5o_tblC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees8CT_DISTSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6o_usedC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;DeflateSpecCread_lengths_lengthC47Corelib4Init3Nat3addK47Corelib4Init5Logic2eq01C46Stdlib9micromega;ZifyClasses;rew_iff_revC56Stdlib6ZArith6BinInt1Z3maxC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC46Stdlib9micromega;ZifyClasses7rew_iffC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00K47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC47Corelib4Init5Logic8eq_ind_rK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega5Tauto8GFormula03C47Corelib4Init3Nat3minC56Stdlib6ZArith6BinInt1Z3minC56Stdlib5Arith8PeanoNat3Nat3minC56Stdlib6ZArith4Znat5Nat2Z7inj_minC56Stdlib6ZArith6BinInt1Z8min_specC47Corelib5Lists7ListDef6firstnC46Stdlib5Lists4List=length_firstnC47Corelib4Init3Nat3subC56Stdlib6ZArith6BinInt1Z3subC56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib6ZArith4Znat5Nat2Z;inj_sub_maxK46Stdlib9micromega7EnvRing5PExpr04C47Corelib5Lists7ListDef5skipnC46Stdlib5Lists4List<length_skipnC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit:Q6TblChain<zlens_firstnC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit:Q6TblChain;zlens_skipnC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;DeflateSpecAscatter_cl_lengthC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;DeflateSpec@scatter_cl_boundC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;DeflateSpecDread_3bit_vals_boundC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit>Q6TblChainCore<accept_validC56Stdlib6ZArith4Znat5Nat2Z6inj_leC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Huff?valid_lengths_bC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit:Q6TblChain9in_firstnC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit:Q6TblChain8in_skipnC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;DeflateSpec?read_cl_lengthsC47Corelib4Init9Datatypes4andbC47Corelib4Init5Logic6eq_indC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;DeflateSpecEdecode_dynamic_tablesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;ItGModelExtAit_model_lens_extK47Corelib4Init5Logic3and01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7MAXBITSC47Corelib5Lists7ListDef3nthC46Stdlib5Lists4List6nth_InC47Corelib4Init5Peano2ltC56Stdlib6ZArith4Znat5Nat2Z6inj_ltK47Corelib4Init5Logic2or02K47Corelib4Init5Logic2or01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5it_wfC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6it_preI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItPre00I47Corelib4Init5Logic2ex00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItCtx00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees4ItSt00K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItPre04K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItPre01C47Corelib4Init5Logic9False_indK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItOut01I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6ItStep00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7it_loopC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6x_rootC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6s_usedC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees9it_finishC47Corelib4Init5Logic7f_equalI47Corelib4Init5Logic5False00K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItPre02C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit>Q6TblChainCoreDit_pre_empty_findmaxC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees:it_findmaxC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees8it_countC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base5zzeroC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit>Q6TblChainCore?it_findmax_zeroC56Stdlib6ZArith6BinInt1Z2geK46Stdlib9micromega=RingMicromega3Op204C56Stdlib6ZArith6BinInt1Z6eq_decI47Corelib4Init6Specif7sumbool00K46Stdlib9micromega5Tauto8GFormula07C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel>InftreesBridgeHcounts_of_it_count_agreeC46Stdlib9micromega;ZifyClasses9and_morphC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel>InftreesBridge7it_cnt0C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Huff9count_lenC47Corelib4Init5Logic5proj1C47Corelib4Init5Peano2gtC46Stdlib5Lists4List9count_occC56Stdlib5Arith8PeanoNat3Nat6eq_decC46Stdlib5Lists4List<count_occ_InC56Stdlib6ZArith6BinInt1Z2gtC56Stdlib6ZArith4Znat5Nat2Z6inj_gtK46Stdlib9micromega=RingMicromega3Op206K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItPre03K47Corelib4Init5Logic2ex01".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   1.  The hand-over payload.
   ========================================================================== *)

(** [db_ok] minus its [amb_ok] clause: both builds accepted with the
    well-formedness the keystone consumers instantiate on.  (A consumer
    holding [ReachSt] recovers full [db_ok] from [rc_amb].) *)
Definition db_acc (d : DynBuild) : Prop :=
  it_wf CT_LENS (db_lens d) (db_nlen d) 9
  /\ it_model CT_LENS (db_lens d) (db_nlen d) 9
       (fun i => db_cs d (0 + i)) = Some (db_o1 d)
  /\ o_ret (db_o1 d) = 0
  /\ it_wf CT_DISTS (fun i => db_lens d (i + db_nlen d)) (db_ndist d) 6
  /\ it_model CT_DISTS (fun i => db_lens d (i + db_nlen d)) (db_ndist d) 6
       (fun i => codes_wb (db_cs d) 0 (o_tbl (db_o1 d))
                   ((0 + o_used (db_o1 d)) + i)) = Some (db_o2 d)
  /\ o_ret (db_o2 d) = 0.

(** The LEN dispatch, reached: the one [inf_step] at [M_TABLE] equals
    [inf_LEN_] at a state [qL] whose tables are the accepted builds of
    the DECODED length lists.  [it_pre = PreGo] is carried for both
    builds so ZReproQ6K's Section hypotheses instantiate directly. *)
Definition zr_len_dispatch (c : InfCtx) (q qL : InfSt)
           (lit dst : list nat) (d : DynBuild) : Prop :=
  inf_step c q = inf_LEN_ qL
  /\ db_acc d
  /\ db_installed d qL
  /\ db_lens d = zlens (lit ++ dst)
  /\ db_nlen d = Z.of_nat (length lit)
  /\ db_ndist d = Z.of_nat (length dst)
  (* The POPULATION bound — machine-only
     (the M_TABLE TOO_MANY guard; it_wf says only <=288/<=32 and the
     declarative decoder is unguarded), so it must be EXPORTED here or the
     legs' marker-uniqueness has an undischargeable premise.  At codes=288
     the builder writes lext junk (203/77) byte-colliding with nothing only
     because this bound holds. *)
  /\ db_nlen d <= 286
  /\ db_ndist d <= 30
  /\ (exists c1 st1, it_pre CT_LENS (db_lens d) (db_nlen d) 9
                       (fun i => db_cs d (0 + i)) = PreGo c1 st1)
  /\ ((exists c2 st2, it_pre CT_DISTS (fun i => db_lens d (i + db_nlen d))
                        (db_ndist d) 6
                        (fun i => codes_wb (db_cs d) 0 (o_tbl (db_o1 d))
                                    ((0 + o_used (db_o1 d)) + i))
                      = PreGo c2 st2)
      \/ (exists t, it_pre CT_DISTS (fun i => db_lens d (i + db_nlen d))
                      (db_ndist d) 6
                      (fun i => codes_wb (db_cs d) 0 (o_tbl (db_o1 d))
                                  ((0 + o_used (db_o1 d)) + i))
                    = PreEmpty t))
  /\ q_ob qL = q_ob q
  /\ h_last (s_hdr (q_st qL)) = h_last (s_hdr (q_st q))
  /\ q_in qL = q_in q
  /\ q_out qL = q_out q
  /\ w_wsize (s_win (q_st qL)) = w_wsize (s_win (q_st q))
  /\ q_ret qL = 0
  (* The composite must thread [zr_blk_frame]'s remaining clauses through
     this handover; writer census (set_wrap/set_flags/set_whave/set_sane:
     ZERO sites in the TABLE->LENLENS->CODELENS arms) makes all four
     frame-riding.  Spellings verbatim from [Q6HuffResidue.zr_blk_frame]. *)
  /\ h_wrap (s_hdr (q_st qL)) = h_wrap (s_hdr (q_st q))
  /\ h_flags (s_hdr (q_st qL)) = h_flags (s_hdr (q_st q))
  (* h_check/h_total frame conjuncts, like the h_flags one *)
  /\ h_check (s_hdr (q_st qL)) = h_check (s_hdr (q_st q))
  /\ h_total (s_hdr (q_st qL)) = h_total (s_hdr (q_st q))
  /\ w_whave (s_win (q_st qL)) = w_whave (s_win (q_st q))
  /\ t_sane (s_tab (q_st qL)) = t_sane (s_tab (q_st q)).

(** THE main result: this half of [ZrHuffDynLeg], arm-for-arm. *)
Definition ZrTableChain : Prop :=
  forall c q,
    zr_cflush_ok c ->
    br_wf (q_br q) ->
    W2Stream.br_haligned (q_br q) ->
    0 <= o_put (q_ob q) ->
    h_mode (s_hdr (q_st q)) = M_TABLE ->
    q_ret q = 0 ->
    (exists lit dst r3 qL d,
        decode_dynamic_tables (br_stream (q_br q)) = Some (lit, dst, r3)
        /\ br_stream (q_br qL) = r3
        /\ br_wf (q_br qL)
        /\ W2Stream.br_haligned (q_br qL)
        /\ zr_len_dispatch c q qL lit dst d)
    \/ (exists k q',
        inf_iter k c q = Some q'
        /\ h_mode (s_hdr (q_st q')) = M_BAD)
    \/ (exists n s,
        inf_loop n c q = Some s
        /\ match s with
           | InfLeave q2 => q_ret q2 = q_ret q
           | InfCont _ => False
           | InfRet _ _ => False
           | InfDead _ => False
           | InfFuel => True
           end).

(** THE residue this walk is hypothesized on: the fetch bridge at an
    accepted (PreGo) CODES build, spelled at the machine's own view. *)
Definition ZrCodesFetchRes : Prop :=
  forall (cl : list nat) (lens : zarr) (cs : ztbl) out,
    length cl = 19%nat ->
    arr_eq_on lens (zlens cl) 0 19 ->
    (forall x, In x cl -> (x <= 7)%nat) ->
    it_model CT_CODES lens 19 7 (fun i => cs (0 + i)) = Some out ->
    o_ret out = 0 ->
    (exists c0 st0, it_pre CT_CODES lens 19 7 (fun i => cs (0 + i))
                    = PreGo c0 st0) ->
    zr_codes_fetch_bridge cl
      (fun i => codes_wb cs 0 (o_tbl out) (0 + i)) (o_bits out).

(* ==========================================================================
   2.  The PreEmpty absorber: an accepted-EMPTY CODES build's table holds
       only the two op-64 markers ([val] 0), so CODELENS writes nothing
       but zeros and the NO-EOB check catches it.
   ========================================================================== *)

Lemma fetch_marker : forall f (t : ztbl) b,
  br_wf b ->
  (forall i, 0 <= i < 2 -> t i = mkCodeT 64 1 0) ->
  match inf_fetch_go f t 1 b with
  | FetchOk h b' => h = mkCodeT 64 1 0 /\ br_wf b' /\ 1 <= br_bits b'
  | FetchLeave _ => True
  | FetchFuel => True
  end.
Proof.
  induction f as [|f IH]; intros t b Hwf Ht; cbn [inf_fetch_go];
    [exact I|].
  assert (Hh : 0 <= br_hold b) by (destruct Hwf as (_ & Hh & _); lia).
  pose proof (br_bits_of_range 1 b ltac:(lia) Hh) as Hr.
  change (Z.shiftl 1 1) with 2 in Hr.
  rewrite (Ht (br_bits_of 1 b) Hr).
  change (c_bits (mkCodeT 64 1 0)) with 1.
  destruct (Z.leb_spec 1 (br_bits b)) as [Hle|Hgt].
  - split; [reflexivity|]. split; [exact Hwf|]. exact Hle.
  - destruct (br_pullbyte b) as [b1|] eqn:EP; [|exact I].
    assert (Hwf1 : br_wf b1)
      by (apply (br_wf_pullbyte b b1); [exact Hwf | lia | exact EP]).
    exact (IH t b1 Hwf1 Ht).
Qed.

Lemma cl_loop_marker_zero : forall n (t : ztbl) tot s,
  br_wf (cl_br s) ->
  (forall i, 0 <= i < 2 -> t i = mkCodeT 64 1 0) ->
  (forall j, 0 <= j < cl_have s -> cl_lens s j = 0) ->
  0 <= cl_have s ->
  match cl_loop n t 1 tot s with
  | Some (ClDone s') =>
      tot <= cl_have s'
      /\ (forall j, 0 <= j < cl_have s' -> cl_lens s' j = 0)
  | _ => True
  end.
Proof.
  induction n as [|n IH]; intros t tot s Hwf Ht Hz Hh; cbn [cl_loop];
    [exact I|].
  unfold cl_step at 1.
  destruct (Z.leb_spec tot (cl_have s)) as [Hle|Hgt].
  { split; [exact Hle | exact Hz]. }
  unfold inf_fetch.
  pose proof (fetch_marker (S (Z.to_nat (br_have (cl_br s)))) t (cl_br s)
                Hwf Ht) as HF.
  destruct (inf_fetch_go (S (Z.to_nat (br_have (cl_br s)))) t 1 (cl_br s))
    as [h b'|b'|]; [| exact I | exact I].
  destruct HF as (-> & Hwfb & Hb1).
  change (c_val (mkCodeT 64 1 0)) with 0.
  change (c_bits (mkCodeT 64 1 0)) with 1.
  cbv beta iota.
  assert (Hwfd : br_wf (br_dropbits 1 b'))
    by (apply br_wf_dropbits; [exact Hwfb | lia]).
  apply (IH t tot
           {| cl_have := cl_have s + 1;
              cl_lens := zset (cl_lens s) (cl_have s) 0;
              cl_br := br_dropbits 1 b' |} Hwfd Ht).
  - cbn [cl_have cl_lens].
    intros j Hj.
    destruct (Z.eq_dec j (cl_have s)) as [->|Hne];
      [apply zset_same | rewrite zset_other by exact Hne; apply Hz; lia].
  - cbn [cl_have]. lia.
Qed.

(* ==========================================================================
   3.  List-window glue for the firstn/skipn split.
   ========================================================================== *)

Lemma zlens_firstn : forall n (l : list nat) i,
  0 <= i < Z.of_nat n ->
  zlens (firstn n l) i = zlens l i.
Proof.
  intros n l i Hi. unfold zlens.
  destruct (Nat.lt_ge_cases (Z.to_nat i) (length l)) as [Hlt|Hge].
  - f_equal.
    rewrite <- (firstn_skipn n l) at 2.
    symmetry. apply app_nth1.
    rewrite length_firstn. lia.
  - rewrite !nth_overflow;
      [reflexivity | lia | rewrite length_firstn; lia].
Qed.

Lemma zlens_skipn : forall n (l : list nat) i,
  0 <= i ->
  zlens (skipn n l) i = zlens l (i + Z.of_nat n).
Proof.
  intros n l i Hi. unfold zlens.
  destruct (Nat.lt_ge_cases (Z.to_nat i) (length (skipn n l))) as [Hlt|Hge].
  - f_equal. symmetry.
    rewrite <- (firstn_skipn n l) at 1.
    rewrite app_nth2 by (rewrite length_firstn, length_skipn in *; lia).
    f_equal.
    rewrite length_firstn.
    rewrite length_skipn in Hlt. lia.
  - rewrite !nth_overflow;
      [reflexivity | rewrite length_skipn in Hge; lia | lia].
Qed.

Lemma in_firstn : forall (x : nat) n l, In x (firstn n l) -> In x l.
Proof.
  intros x n l H.
  rewrite <- (firstn_skipn n l). apply in_or_app. left. exact H.
Qed.

Lemma in_skipn : forall (x : nat) n l, In x (skipn n l) -> In x l.
Proof.
  intros x n l H.
  rewrite <- (firstn_skipn n l). apply in_or_app. right. exact H.
Qed.

Print Assumptions cl_loop_marker_zero.
Print Assumptions zlens_skipn.

(* ==========================================================================
   3b. Reader-alignment threading: [br_haligned]
       through the two loops the GtBrAlign kit does not cover.  Placed
       BEFORE the Strategy block: these proofs cbn/destruct the loop
       bodies, which the stage lemmas later treat as opaque.
   ========================================================================== *)

Lemma ll_go_align : forall f ncode have lens b hv ls b1,
  br_wf b ->
  ll_go f ncode have lens b = LlOk hv ls b1 ->
  br_haligned b -> br_haligned b1.
Proof.
  induction f as [|f IH]; intros ncode have lens b hv ls b1 Hwf H Hal;
    cbn [ll_go] in H.
  - injection H as <- <- <-. exact Hal.
  - destruct (Z.ltb have ncode).
    + destruct (inf_nb 3 b) as [b'|b'] eqn:EN; [|discriminate].
      destruct (inf_nb_ok 3 b b' Hwf ltac:(lia) EN) as (_ & Hwf' & Hb3).
      assert (Hwfd : br_wf (br_dropbits 3 b'))
        by (apply br_wf_dropbits; [exact Hwf' | lia]).
      assert (Hald : br_haligned (br_dropbits 3 b')).
      { apply br_haligned_dropbits; [lia|].
        exact (inf_nb_align 3 b b' Hwf ltac:(lia) EN Hal). }
      exact (IH _ _ _ _ _ _ _ Hwfd H Hald).
    + injection H as <- <- <-. exact Hal.
Qed.

Lemma cl_loop_align : forall (cl : list nat) (T : ztbl) (nb : Z) n tot s,
  zr_codes_fetch_bridge cl T nb ->
  0 < nb <= 15 ->
  (forall i, 0 <= i < 2 ^ nb -> 0 <= c_bits (T i) <= nb) ->
  br_wf (cl_br s) ->
  br_haligned (cl_br s) ->
  match cl_loop n T nb tot s with
  | Some (ClDone s') => br_haligned (cl_br s')
  | _ => True
  end.
Proof.
  intros cl T nb.
  induction n as [|n IH]; intros tot s Hbr Hnb Hbits Hwf Hal;
    cbn [cl_loop]; [exact I|].
  unfold cl_step at 1.
  destruct (Z.leb tot (cl_have s)); [exact Hal|].
  unfold inf_fetch.
  pose proof (Hbr (cl_br s) Hwf) as HB.
  unfold inf_fetch in HB.
  match goal with
  | |- context [inf_fetch_go ?f T nb ?b] =>
      pose proof (zr_fetch_go_align T nb f b) as HFA;
      destruct (inf_fetch_go f T nb b) as [h b'|b'|] eqn:EF
  end; cbv beta iota; [| exact I | exact I].
  destruct HB as (Hsb & Hwf' & Hcb & Hcble & Hval & Hdec).
  specialize (HFA h b' Hwf Hnb Hbits eq_refl).
  destruct HFA as (Halimp & _ & _).
  pose proof (Halimp Hal) as Hal'.
  destruct (Z.ltb (c_val h) 16).
  { apply IH; try assumption.
    - cbn [cl_br]. apply br_wf_dropbits; [exact Hwf' | lia].
    - cbn [cl_br]. apply br_haligned_dropbits; [lia | exact Hal']. }
  cbv zeta.
  match goal with
  | |- context [inf_nb ?need b'] =>
      destruct (inf_nb need b') as [b2|b2] eqn:EN;
      [ destruct (inf_nb_ok need b' b2 Hwf'
                    ltac:(destruct (Z.eqb (c_val h) 16);
                          destruct (Z.eqb (c_val h) 17); lia) EN)
          as (Hsb2 & Hwf2 & Hbn2);
        pose proof (inf_nb_align need b' b2 Hwf'
                      ltac:(destruct (Z.eqb (c_val h) 16);
                            destruct (Z.eqb (c_val h) 17); lia) EN Hal')
          as Hal2
      | exact I ]
  end.
  assert (Hwfd : br_wf (br_dropbits (c_bits h) b2)).
  { apply br_wf_dropbits;
      [exact Hwf2
      | destruct (Z.eqb (c_val h) 16); destruct (Z.eqb (c_val h) 17); lia]. }
  assert (Hald : br_haligned (br_dropbits (c_bits h) b2)).
  { apply br_haligned_dropbits;
      [ destruct (Z.eqb (c_val h) 16); destruct (Z.eqb (c_val h) 17); lia
      | exact Hal2 ]. }
  assert (Hbd : br_bits (br_dropbits (c_bits h) b2)
                = br_bits b2 - c_bits h) by apply dropbits_bits.
  destruct (Z.eqb (c_val h) 16) eqn:E16; cbv beta iota.
  { destruct (Z.eqb (cl_have s) 0); cbv beta iota; [exact I|].
    destruct (Z.ltb tot (cl_have s + (3 + br_bits_of 2 (br_dropbits (c_bits h) b2))));
      cbv beta iota; [exact I|].
    apply IH; try assumption.
    - cbn [cl_br]. apply br_wf_dropbits; [exact Hwfd | apply Z.eqb_eq in E16; lia].
    - cbn [cl_br]. apply br_haligned_dropbits;
        [apply Z.eqb_eq in E16; lia | exact Hald]. }
  destruct (Z.eqb (c_val h) 17) eqn:E17; cbv beta iota.
  { destruct (Z.ltb tot (cl_have s + (3 + br_bits_of 3 (br_dropbits (c_bits h) b2))));
      cbv beta iota; [exact I|].
    apply IH; try assumption.
    - cbn [cl_br]. apply br_wf_dropbits;
        [exact Hwfd | apply Z.eqb_neq in E16; apply Z.eqb_eq in E17; lia].
    - cbn [cl_br]. apply br_haligned_dropbits;
        [apply Z.eqb_neq in E16; apply Z.eqb_eq in E17; lia | exact Hald]. }
  destruct (Z.ltb tot (cl_have s + (11 + br_bits_of 7 (br_dropbits (c_bits h) b2))));
    cbv beta iota; [exact I|].
  apply IH; try assumption.
  - cbn [cl_br]. apply br_wf_dropbits;
      [exact Hwfd | apply Z.eqb_neq in E16; apply Z.eqb_neq in E17; lia].
  - cbn [cl_br]. apply br_haligned_dropbits;
      [apply Z.eqb_neq in E16; apply Z.eqb_neq in E17; lia | exact Hald].
Qed.

(* Kernel-conversion oracle hints: a Qed-time case split over an APPLICATION of one of these
   literal-fuel table constants is slow while the kernel's conversion
   oracle explores its body; [Strategy opaque] makes it fast (a finite
   level 1000 does not).  Constants the
   proofs below explicitly [unfold] stay at a finite level ([Strategy
   opaque] blocks the unfold tactic).  [it_model] is opaque
   for the stage lemmas (which destruct its applications) and drops to
   1000 at section 5, where the pure core unfolds it.  All [#[local]]:
   consumers' conversion oracles are unaffected. *)
#[local] Strategy opaque [it_pre it_model ll_go ll_zero cl_loop inf_fetch_go].
#[local] Strategy 1000 [inf_LENLENS inf_CODELENS inf_table].

(* ==========================================================================
   4.  STAGE LEMMAS (piece-lemma restructure).

       A single endpoint proof's Qed would replay every in-hypothesis
       conversion over the ACCUMULATED composite-step state, which makes the
       Qed conversion re-checking very slow.  So the proof is cut
       at the machine's own named stage boundaries
       (inf_TABLE -> inf_LENLENS -> inf_CODELENS -> inf_LEN_), each stage
       lemma taking the incoming state ABSTRACT plus field equations, so
       projections never reduce into accumulated monsters and each Qed
       replays only its own short conversion chain.  States hand over
       EXISTENTIALLY with field-fact conjunctions; the endpoint chains
       the step equations by rewriting, never by conversion.
   ========================================================================== *)

(** Stage 1 — [M_TABLE]: the 14-bit header read and the TOO_MANY check. *)
Lemma tbl_stage1 : forall c q,
  br_wf (q_br q) ->
  h_mode (s_hdr (q_st q)) = M_TABLE ->
  (exists b, inf_step c q = InfLeave (qset_br q b))
  \/ (exists qb, inf_step c q = InfCont qb /\ h_mode (s_hdr (q_st qb)) = M_BAD)
  \/ (exists b qA,
        inf_nb 14 (q_br q) = NBOk b
        /\ br_bits_of 5 b + 257 <= 286
        /\ br_bits_of 5 (br_dropbits 5 b) + 1 <= 30
        /\ inf_step c q = inf_LENLENS c qA
        /\ q_br qA = br_dropbits 4 (br_dropbits 5 (br_dropbits 5 b))
        /\ b_ncode (s_bld (q_st qA))
           = br_bits_of 4 (br_dropbits 5 (br_dropbits 5 b)) + 4
        /\ b_nlen (s_bld (q_st qA)) = br_bits_of 5 b + 257
        /\ b_ndist (s_bld (q_st qA)) = br_bits_of 5 (br_dropbits 5 b) + 1
        /\ b_have (s_bld (q_st qA)) = 0
        /\ t_codes (s_tab (q_st qA)) = t_codes (s_tab (q_st q))
        /\ q_ob qA = q_ob q
        /\ h_last (s_hdr (q_st qA)) = h_last (s_hdr (q_st q))
        /\ q_in qA = q_in q
        /\ q_out qA = q_out q
        /\ w_wsize (s_win (q_st qA)) = w_wsize (s_win (q_st q))
        /\ h_wrap (s_hdr (q_st qA)) = h_wrap (s_hdr (q_st q))
        /\ h_flags (s_hdr (q_st qA)) = h_flags (s_hdr (q_st q))
        (* h_check/h_total frame conjuncts,
           like the h_flags one *)
        /\ h_check (s_hdr (q_st qA)) = h_check (s_hdr (q_st q))
        /\ h_total (s_hdr (q_st qA)) = h_total (s_hdr (q_st q))
        /\ w_whave (s_win (q_st qA)) = w_whave (s_win (q_st q))
        /\ t_sane (s_tab (q_st qA)) = t_sane (s_tab (q_st q))
        /\ q_ret qA = q_ret q).
Proof.
  intros c q Hwf Hm.
  assert (Hqm : q_mode q = M_TABLE) by (unfold q_mode; exact Hm).
  assert (Hstep : inf_step c q = inf_TABLE c q)
    by (unfold inf_step; rewrite Hqm; reflexivity).
  unfold inf_TABLE in Hstep.
  destruct (inf_nb 14 (q_br q)) as [b|b] eqn:E14; cbv beta iota zeta in Hstep.
  2:{ left. exists b. exact Hstep. }
  match type of Hstep with
  | context [if ?chk then _ else _] => destruct chk eqn:Echk
  end; cbv beta iota in Hstep.
  { right. left. eexists. split; [exact Hstep | reflexivity]. }
  apply orb_false_elim in Echk. destruct Echk as (Echk1 & Echk2).
  apply Z.ltb_ge in Echk1. apply Z.ltb_ge in Echk2.
  right. right.
  match type of Hstep with
  | _ = inf_LENLENS c ?X => exists b, X
  end.
  split; [reflexivity|].
  split; [exact Echk1|].
  split; [exact Echk2|].
  split; [exact Hstep|].
  repeat split; reflexivity.
Qed.

(** Stage 2 — [LENLENS]: the 19 3-bit reads, the zero fill, and the CODES
    build, over an ABSTRACT incoming state (projections of [qA] never
    reduce; the outgoing state's field facts are each one small
    conversion where the state is concrete-over-[qA]). *)
Lemma ll_stage2 : forall c qA,
  br_wf (q_br qA) ->
  br_haligned (q_br qA) ->
  b_have (s_bld (q_st qA)) = 0 ->
  0 <= b_ncode (s_bld (q_st qA)) <= 19 ->
  (exists qX, inf_LENLENS c qA = InfLeave qX /\ q_ret qX = q_ret qA)
  \/ inf_LENLENS c qA = InfFuel
  \/ (exists qb, inf_LENLENS c qA = InfCont qb
        /\ h_mode (s_hdr (q_st qb)) = M_BAD)
  \/ (exists b4 (ls2 : zarr) (vals : list nat) o qB,
        br_wf b4
        /\ br_haligned b4
        /\ read_3bit_vals (Z.to_nat (b_ncode (s_bld (q_st qA))))
             (br_stream (q_br qA)) = Some (vals, br_stream b4)
        /\ arr_eq_on ls2 (zlens (scatter_cl vals)) 0 19
        /\ it_model CT_CODES ls2 19 7
             (fun i => t_codes (s_tab (q_st qA)) (0 + i)) = Some o
        /\ o_ret o = 0
        /\ inf_LENLENS c qA = inf_CODELENS c qB
        /\ q_br qB = b4
        /\ b_have (s_bld (q_st qB)) = 0
        /\ b_nlen (s_bld (q_st qB)) = b_nlen (s_bld (q_st qA))
        /\ b_ndist (s_bld (q_st qB)) = b_ndist (s_bld (q_st qA))
        /\ t_codes (s_tab (q_st qB))
           = codes_wb (t_codes (s_tab (q_st qA))) 0 (o_tbl o)
        /\ t_lencode (s_tab (q_st qB)) = TRcodes 0
        /\ t_lenbits (s_tab (q_st qB)) = o_bits o
        /\ tbl_of (q_st qB) (t_lencode (s_tab (q_st qB)))
           = (fun i => codes_wb (t_codes (s_tab (q_st qA))) 0 (o_tbl o) (0 + i))
        /\ q_ob qB = q_ob qA
        /\ h_last (s_hdr (q_st qB)) = h_last (s_hdr (q_st qA))
        /\ q_in qB = q_in qA
        /\ q_out qB = q_out qA
        /\ w_wsize (s_win (q_st qB)) = w_wsize (s_win (q_st qA))
        /\ h_wrap (s_hdr (q_st qB)) = h_wrap (s_hdr (q_st qA))
        /\ h_flags (s_hdr (q_st qB)) = h_flags (s_hdr (q_st qA))
        (* h_check/h_total frame conjuncts,
           like the h_flags one *)
        /\ h_check (s_hdr (q_st qB)) = h_check (s_hdr (q_st qA))
        /\ h_total (s_hdr (q_st qB)) = h_total (s_hdr (q_st qA))
        /\ w_whave (s_win (q_st qB)) = w_whave (s_win (q_st qA))
        /\ t_sane (s_tab (q_st qB)) = t_sane (s_tab (q_st qA))
        /\ q_ret qB = 0).
Proof.
  intros c qA HwfA HalA Hhv Hnc.
  remember (inf_LENLENS c qA) as RES eqn:Hstep.
  unfold inf_LENLENS in Hstep. cbv beta zeta in Hstep.
  rewrite Hhv in Hstep.
  match type of Hstep with
  | context [ll_go 19 ?nc 0 ?ls ?bb] =>
      pose proof (ll_go_agree 19 nc 0 ls bb HwfA ltac:(lia) ltac:(lia)
                    ltac:(lia)) as HLL;
      destruct (ll_go 19 nc 0 ls bb) as [hv1 ls1 b4|hv1 ls1 b4] eqn:Ell
  end; cbv beta iota in Hstep.
  2:{ left. eexists. split; [exact Hstep | reflexivity]. }
  destruct HLL as (Hhv1 & Hwfb4 & vals & Hrd3 & Hlenv & Hvalk & Hfrv).
  destruct (ll_zero 19 hv1 ls1) as [hv2 ls2] eqn:EZ.
  cbv beta iota in Hstep.
  subst hv1.
  destruct (ll_zero_agree 19 (b_ncode (s_bld (q_st qA))) ls1 hv2 ls2
              ltac:(lia) ltac:(lia) EZ) as (Hhv2 & Hzk & Hzfr).
  replace (b_ncode (s_bld (q_st qA)) - 0)
    with (b_ncode (s_bld (q_st qA))) in Hrd3 by lia.
  replace (b_ncode (s_bld (q_st qA)) - 0)
    with (b_ncode (s_bld (q_st qA))) in Hlenv by lia.
  (* the LENLENS array IS the scattered list *)
  assert (Hwin19 : arr_eq_on ls2 (zlens (scatter_cl vals)) 0 19).
  { intros j Hj.
    apply (scatter_tie vals (b_ncode (s_bld (q_st qA))) ls2
             ltac:(lia)); [| | | lia].
    - exact Hlenv.
    - intros k Hk.
      rewrite (Hzfr (inf_order k))
        by (intros k' Hk' He;
            pose proof (inf_order_inj k k' ltac:(lia) ltac:(lia) He); lia).
      specialize (Hvalk k ltac:(lia)).
      replace (0 + k) with k in Hvalk by lia.
      exact Hvalk.
    - intros k Hk. apply Hzk. lia. }
  assert (Halb4 : br_haligned b4)
    by (exact (ll_go_align 19 _ 0 _ _ _ _ _ HwfA Ell HalA)).
  unfold inf_table in Hstep.
  cbn [set_lens set_have s_tab s_bld q_st] in Hstep.
  match type of Hstep with
  | context [it_model CT_CODES ?l ?cds ?rt ?t0] =>
      destruct (it_model CT_CODES l cds rt t0) as [o|] eqn:EMC
  end; cbv beta iota in Hstep.
  2:{ right. left. exact Hstep. }
  destruct (Z.eqb (o_ret o) 0) eqn:Erc;
    cbn [negb] in Hstep; cbv beta iota in Hstep.
  2:{ right. right. left. eexists. split; [exact Hstep | reflexivity]. }
  apply Z.eqb_eq in Erc.
  right. right. right.
  match type of Hstep with
  | _ = inf_CODELENS c ?X => exists b4, ls2, vals, o, X
  end.
  split; [exact Hwfb4|].
  split; [exact Halb4|].
  split; [exact Hrd3|].
  split; [exact Hwin19|].
  split; [exact EMC|].
  split; [exact Erc|].
  split; [exact Hstep|].
  repeat split. all: first [reflexivity | exact Erc].
Qed.

(** Stage 3a — [CODELENS] over the accepted-EMPTY (two-marker) CODES
    table: every decoded length is zero and the NO-EOB check absorbs. *)
Lemma cdl_stage3_empty : forall c qB (T : ztbl),
  br_wf (q_br qB) ->
  b_have (s_bld (q_st qB)) = 0 ->
  256 < b_nlen (s_bld (q_st qB)) + b_ndist (s_bld (q_st qB)) ->
  t_lenbits (s_tab (q_st qB)) = 1 ->
  tbl_of (q_st qB) (t_lencode (s_tab (q_st qB))) = T ->
  (forall i, 0 <= i < 2 -> T i = mkCodeT 64 1 0) ->
  inf_CODELENS c qB = InfFuel
  \/ (exists qb, inf_CODELENS c qB = InfCont qb
        /\ h_mode (s_hdr (q_st qb)) = M_BAD)
  \/ (exists qX, inf_CODELENS c qB = InfLeave qX /\ q_ret qX = q_ret qB).
Proof.
  intros c qB T HwfB Hhv H256 Hnb HT Hmk.
  remember (inf_CODELENS c qB) as RES eqn:Hstep.
  unfold inf_CODELENS in Hstep. cbv beta zeta in Hstep.
  rewrite HT, Hnb, Hhv in Hstep.
  match type of Hstep with
  | context [cl_loop ?n ?t 1 ?tot ?s0] =>
      pose proof (cl_loop_marker_zero n t tot s0) as HMZ;
      destruct (cl_loop n t 1 tot s0) as [[s'|s'|s' m'|s'|]|] eqn:ECL
  end; cbv beta iota in Hstep.
  - left. exact Hstep.
  - (* ClDone: all-zero lens, NO-EOB *)
    specialize (HMZ ltac:(exact HwfB) Hmk
                  ltac:(intros j Hj; cbn [cl_have] in Hj; lia)
                  ltac:(cbn [cl_have]; lia)).
    destruct HMZ as (Hge & Hz0).
    replace (Z.eqb (cl_lens s' 256) 0) with true in Hstep
      by (symmetry; apply Z.eqb_eq; apply Hz0; lia).
    cbv beta iota in Hstep.
    right. left. eexists. split; [exact Hstep | reflexivity].
  - right. left. eexists. split; [exact Hstep | reflexivity].
  - right. right. eexists. split; [exact Hstep | reflexivity].
  - left. exact Hstep.
  - left. exact Hstep.
Qed.

(** Stage 3b — [CODELENS] over an accepted LIVE CODES table (the fetch
    bridge): the CL walk decodes [read_lengths], the LENS and DISTS
    builds install, and the step falls through into [inf_LEN_].  The
    table function, its root bits, and the codes array come in as
    EQUATION premises ([T]/[nb0]/[cs0]) so every export is spelled at
    the caller's vocabulary. *)
Lemma cdl_stage3 : forall c qB (cs0 T : ztbl) (nb0 : Z) (cl : list nat),
  zr_cflush_ok c ->
  br_wf (q_br qB) ->
  br_haligned (q_br qB) ->
  b_have (s_bld (q_st qB)) = 0 ->
  0 <= b_nlen (s_bld (q_st qB)) + b_ndist (s_bld (q_st qB)) ->
  t_codes (s_tab (q_st qB)) = cs0 ->
  t_lenbits (s_tab (q_st qB)) = nb0 ->
  tbl_of (q_st qB) (t_lencode (s_tab (q_st qB))) = T ->
  0 < nb0 <= 15 ->
  (forall i, 0 <= i < 2 ^ nb0 -> 0 <= c_bits (T i) <= nb0) ->
  zr_codes_fetch_bridge cl T nb0 ->
  inf_CODELENS c qB = InfFuel
  \/ (exists qb, inf_CODELENS c qB = InfCont qb
        /\ h_mode (s_hdr (q_st qb)) = M_BAD)
  \/ (exists qX, inf_CODELENS c qB = InfLeave qX /\ q_ret qX = q_ret qB)
  \/ (exists s' (ls : list nat) o1 o2 qL,
        read_lengths cl
          (Z.to_nat (b_nlen (s_bld (q_st qB)) + b_ndist (s_bld (q_st qB))))
          (br_stream (q_br qB))
        = Some (ls, br_stream (cl_br s'))
        /\ cl_have s' = Z.of_nat (length ls)
        /\ b_nlen (s_bld (q_st qB)) + b_ndist (s_bld (q_st qB)) <= cl_have s'
        /\ arr_eq_on (cl_lens s') (zlens ls) 0 (cl_have s')
        /\ br_wf (cl_br s')
        /\ br_haligned (cl_br s')
        /\ (forall x, In x ls -> (x <= 15)%nat)
        /\ cl_lens s' 256 <> 0
        /\ it_model CT_LENS (cl_lens s') (b_nlen (s_bld (q_st qB))) 9
             (fun i => cs0 (0 + i)) = Some o1
        /\ o_ret o1 = 0
        /\ it_model CT_DISTS
             (fun i => cl_lens s' (i + b_nlen (s_bld (q_st qB))))
             (b_ndist (s_bld (q_st qB))) 6
             (fun i => codes_wb cs0 0 (o_tbl o1) ((0 + o_used o1) + i))
           = Some o2
        /\ o_ret o2 = 0
        /\ inf_CODELENS c qB = inf_LEN_ qL
        /\ t_lencode (s_tab (q_st qL)) = TRcodes 0
        /\ t_lenbits (s_tab (q_st qL)) = o_bits o1
        /\ t_distcode (s_tab (q_st qL)) = TRcodes (0 + o_used o1)
        /\ t_distbits (s_tab (q_st qL)) = o_bits o2
        /\ t_codes (s_tab (q_st qL))
           = codes_wb (codes_wb cs0 0 (o_tbl o1)) (0 + o_used o1) (o_tbl o2)
        /\ q_br qL = cl_br s'
        /\ q_ob qL = q_ob qB
        /\ h_last (s_hdr (q_st qL)) = h_last (s_hdr (q_st qB))
        /\ q_in qL = q_in qB
        /\ q_out qL = q_out qB
        /\ w_wsize (s_win (q_st qL)) = w_wsize (s_win (q_st qB))
        /\ h_wrap (s_hdr (q_st qL)) = h_wrap (s_hdr (q_st qB))
        /\ h_flags (s_hdr (q_st qL)) = h_flags (s_hdr (q_st qB))
        (* h_check/h_total frame conjuncts,
           like the h_flags one *)
        /\ h_check (s_hdr (q_st qL)) = h_check (s_hdr (q_st qB))
        /\ h_total (s_hdr (q_st qL)) = h_total (s_hdr (q_st qB))
        /\ w_whave (s_win (q_st qL)) = w_whave (s_win (q_st qB))
        /\ t_sane (s_tab (q_st qL)) = t_sane (s_tab (q_st qB))
        /\ q_ret qL = o_ret o2).
Proof.
  intros c qB cs0 T nb0 cl Hfl HwfB HalB Hhv Htot0 Hcs Hnb HT Hnbb Hbits Hbr.
  remember (inf_CODELENS c qB) as RES eqn:Hstep.
  unfold inf_CODELENS in Hstep. cbv beta zeta in Hstep.
  rewrite HT, Hnb, Hhv in Hstep.
  match type of Hstep with
  | context [cl_loop ?n ?t ?nb ?tot ?s0] =>
      pose proof (cl_loop_read_lengths cl t nb tot s0 Hbr
                    ltac:(exact HwfB) ltac:(reflexivity) ltac:(lia)) as HCL;
      pose proof (cl_loop_align cl t nb n tot s0 Hbr Hnbb Hbits
                    ltac:(exact HwfB) ltac:(exact HalB)) as HALW;
      destruct (cl_loop n t nb tot s0) as [[s'|s'|s' m'|s'|]|] eqn:ECL
  end; cbv beta iota in Hstep.
  - left. exact Hstep.
  - (* ClDone: the decoded lengths *)
    destruct HCL as (ls & Hrdl & Hhave & Htot & Hwin' & HwfS & Hbnd15).
    cbn [cl_br cl_have cl_lens] in Hrdl.
    destruct (Z.eqb (cl_lens s' 256) 0) eqn:Eeob; cbv beta iota in Hstep.
    { right. left. eexists. split; [exact Hstep | reflexivity]. }
    apply Z.eqb_neq in Eeob.
    unfold inf_table in Hstep.
    cbn [q_st qset_st qset_br qset_ret set_lens set_have set_codes set_next
         set_lenbits set_lencode set_distbits set_distcode s_tab s_bld
         t_codes] in Hstep.
    rewrite Hcs in Hstep.
    match type of Hstep with
    | context [it_model CT_LENS ?l ?cds ?rt ?t0] =>
        destruct (it_model CT_LENS l cds rt t0) as [o1|] eqn:EML
    end; cbv beta iota in Hstep.
    2:{ left. exact Hstep. }
    destruct (Z.eqb (o_ret o1) 0) eqn:Erl;
      cbn [negb] in Hstep; cbv beta iota in Hstep.
    2:{ right. left. eexists. split; [exact Hstep | reflexivity]. }
    apply Z.eqb_eq in Erl.
    match type of Hstep with
    | context [it_model CT_DISTS ?l ?cds ?rt ?t0] =>
        destruct (it_model CT_DISTS l cds rt t0) as [o2|] eqn:EMD
    end; cbv beta iota in Hstep.
    2:{ left. exact Hstep. }
    destruct (Z.eqb (o_ret o2) 0) eqn:Erd;
      cbn [negb] in Hstep; cbv beta iota in Hstep.
    2:{ right. left. eexists. split; [exact Hstep | reflexivity]. }
    apply Z.eqb_eq in Erd.
    rewrite (zr_eqb_nT c Hfl) in Hstep. cbv beta iota in Hstep.
    right. right. right.
    match type of Hstep with
    | _ = inf_LEN_ ?X => exists s', ls, o1, o2, X
    end.
    split; [exact Hrdl|].
    split; [exact Hhave|].
    split; [exact Htot|].
    split; [exact Hwin'|].
    split; [exact HwfS|].
    split; [exact HALW|].
    split; [exact Hbnd15|].
    split; [exact Eeob|].
    split; [exact EML|].
    split; [exact Erl|].
    split; [exact EMD|].
    split; [exact Erd|].
    split; [exact Hstep|].
    repeat split; reflexivity.
  - right. left. eexists. split; [exact Hstep | reflexivity].
  - right. right. left. eexists. split; [exact Hstep | reflexivity].
  - left. exact Hstep.
  - left. exact Hstep.
Qed.

Print Assumptions ll_stage2.
Print Assumptions cdl_stage3.

(* The pure core and endpoint [unfold it_model] (acceptance
   contradictions) and never destruct its applications — re-level. *)
#[local] Strategy 1000 [it_model].

(* ==========================================================================
   5.  THE PURE CORE — the declarative package, state-free: header reads +
       CL decode + acceptance equations IN; [decode_dynamic_tables]
       agreement + wf/lens-ext/pre payloads OUT.  No machine state occurs
       anywhere in this lemma, so its Qed replays only list/arith
       conversions.
   ========================================================================== *)

Lemma tbl_pure_core :
  forall (b0 b b4 : BR) (cs : ztbl) (vals ls : list nat) (ls2 : zarr)
         (o : ItOut) (s' : ClSt) (o1 o2 : ItOut),
  read_bits 5%nat (br_stream b0)
    = Some (br_bits_of 5 b, br_stream (br_dropbits 5 b)) ->
  read_bits 5%nat (br_stream (br_dropbits 5 b))
    = Some (br_bits_of 5 (br_dropbits 5 b),
            br_stream (br_dropbits 5 (br_dropbits 5 b))) ->
  read_bits 4%nat (br_stream (br_dropbits 5 (br_dropbits 5 b)))
    = Some (br_bits_of 4 (br_dropbits 5 (br_dropbits 5 b)),
            br_stream (br_dropbits 4 (br_dropbits 5 (br_dropbits 5 b)))) ->
  0 <= br_bits_of 5 b < 32 ->
  0 <= br_bits_of 5 (br_dropbits 5 b) < 32 ->
  0 <= br_bits_of 4 (br_dropbits 5 (br_dropbits 5 b)) < 16 ->
  read_3bit_vals
    (Z.to_nat (br_bits_of 4 (br_dropbits 5 (br_dropbits 5 b)) + 4))
    (br_stream (br_dropbits 4 (br_dropbits 5 (br_dropbits 5 b))))
    = Some (vals, br_stream b4) ->
  arr_eq_on ls2 (zlens (scatter_cl vals)) 0 19 ->
  it_model CT_CODES ls2 19 7 (fun i => cs (0 + i)) = Some o ->
  o_ret o = 0 ->
  read_lengths (scatter_cl vals)
    (Z.to_nat (br_bits_of 5 b + 257 + (br_bits_of 5 (br_dropbits 5 b) + 1)))
    (br_stream b4)
    = Some (ls, br_stream (cl_br s')) ->
  cl_have s' = Z.of_nat (length ls) ->
  br_bits_of 5 b + 257 + (br_bits_of 5 (br_dropbits 5 b) + 1) <= cl_have s' ->
  arr_eq_on (cl_lens s') (zlens ls) 0 (cl_have s') ->
  (forall x, In x ls -> (x <= 15)%nat) ->
  cl_lens s' 256 <> 0 ->
  it_model CT_LENS (cl_lens s') (br_bits_of 5 b + 257) 9
    (fun i => codes_wb cs 0 (o_tbl o) (0 + i)) = Some o1 ->
  o_ret o1 = 0 ->
  it_model CT_DISTS (fun i => cl_lens s' (i + (br_bits_of 5 b + 257)))
    (br_bits_of 5 (br_dropbits 5 b) + 1) 6
    (fun i => codes_wb (codes_wb cs 0 (o_tbl o)) 0 (o_tbl o1)
                ((0 + o_used o1) + i)) = Some o2 ->
  o_ret o2 = 0 ->
  exists nlit,
    Z.of_nat nlit = br_bits_of 5 b + 257
    /\ decode_dynamic_tables (br_stream b0)
       = Some (firstn nlit ls, skipn nlit ls, br_stream (cl_br s'))
    /\ Z.of_nat (length (firstn nlit ls)) = br_bits_of 5 b + 257
    /\ Z.of_nat (length (skipn nlit ls))
       = br_bits_of 5 (br_dropbits 5 b) + 1
    /\ it_wf CT_LENS (zlens ls) (br_bits_of 5 b + 257) 9
    /\ it_model CT_LENS (zlens ls) (br_bits_of 5 b + 257) 9
         (fun i => codes_wb cs 0 (o_tbl o) (0 + i)) = Some o1
    /\ it_wf CT_DISTS (fun i => zlens ls (i + (br_bits_of 5 b + 257)))
         (br_bits_of 5 (br_dropbits 5 b) + 1) 6
    /\ it_model CT_DISTS (fun i => zlens ls (i + (br_bits_of 5 b + 257)))
         (br_bits_of 5 (br_dropbits 5 b) + 1) 6
         (fun i => codes_wb (codes_wb cs 0 (o_tbl o)) 0 (o_tbl o1)
                     ((0 + o_used o1) + i)) = Some o2
    /\ (exists cL stL,
          it_pre CT_LENS (zlens ls) (br_bits_of 5 b + 257) 9
            (fun i => codes_wb cs 0 (o_tbl o) (0 + i)) = PreGo cL stL)
    /\ ((exists cD stD,
           it_pre CT_DISTS (fun i => zlens ls (i + (br_bits_of 5 b + 257)))
             (br_bits_of 5 (br_dropbits 5 b) + 1) 6
             (fun i => codes_wb (codes_wb cs 0 (o_tbl o)) 0 (o_tbl o1)
                         ((0 + o_used o1) + i)) = PreGo cD stD)
        \/ (exists tD,
           it_pre CT_DISTS (fun i => zlens ls (i + (br_bits_of 5 b + 257)))
             (br_bits_of 5 (br_dropbits 5 b) + 1) 6
             (fun i => codes_wb (codes_wb cs 0 (o_tbl o)) 0 (o_tbl o1)
                         ((0 + o_used o1) + i)) = PreEmpty tD)).
Proof.
  ltac2:(KReplay.run1 (kr_t_Q6TblChain ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp'2p'3p'4g0000S10Q10Q10g001KS11g002cS12g003CS13O1Q12Q13O1g003bg005:S14g006YQ14Q14g0086S15g008PS16g0092S17g009RS18Q12g00:0S19O1O2S1:O1S1;g00:PS1<g00;mS1=Q1=Q1=Q1=Q1=g00<LS1>O1O1S1?O1S1@O1S1AO1S1Bg00<kS1Cf:O1O2g00>?S1DQ1:g00>aS1EQ18Q12Q19O1g00?AS1Fg00@bS1Gg00A@S1Hg00AeS1Ig00BJS1JO1O1S1KO1S1Lf9O2Q1Cg00BoS1MQ1Lf9O2O1O4O2O3Q15Q1;Q1<Q1BQ1CQ1MQ1Lf:O2S1NO1O2Q1DQ1:Q1EQ18Q12Q19O1Q1FQ1LQ1NO2Q1CQ1MQ1LQ1NO2O1O4O2O3Q15Q1;Q1<Q1AQ1CQ1MQ1LQ1MQ1Lf;O2O2S1OO1O2Q1DQ1:Q1EQ18Q12Q19O1Q1FQ1GQ1IQ1IQ1JO1O1S1PO1S1QQ1OO2Q1CQ1MQ1QQ1OO2O1O4O2O3g00DQS1Rg00DlS1Sg00EHS1TQ1FQ1Lf<O2S1UO2g00EfS1VQ1UQ1GQ1IQ1IQ1IQ1PO1S1WO1S1XO1S1YO1S1ZO2O2Q1RQ1SQ1TQ1FQ1LQ1MQ1Lf=O2O2S1[O2Q1VQ1[Q1ZO2O2Q1RQ1SQ1TQ1FQ1QQ1MQ1LQ1MQ1Lf>O2O2O2S1\O2Q1VQ1\Q1GQ1XO1S1]O2O2Q15Q16Q17Q12Q13O1Q12Q19O1O2S1^O1S1_g00FBS1`g00GkS1ag00HKS1bQ1FQ1QQ1MQ1LQ1MQ1Lf?O2O2S1cO2Q1QO2O1Q1CQ1MQ1QQ1cO2O1O2Q1DQ1^Q1EQ12Q13O1Q12Q19O1f<Q1Cf>O1O4O2O3g00HhS1df;g00JES1eg00KbS1ff=O1O1Q1TQ1GQ1HQ1HQ1PO1S1gO1S1hO1S1iO4Q15Q16Q14O1g00MGS1jg00NgS1kf<Q1iQ1GQ1HQ1HQ1JO1O1S1lO1S1mQ18f@Q1bQ1Tf0O2S1nO1i201ipB0120O5Q1DQ14f;O2O3Q15Q18g00PGS1of<O1Q1TO3Q15Q1_g00QdS1pQ1ff@O1Q1aQ1bQ1bQ1FQ1LfCO2Q1GQ1HQ1IQ1IQ1YO1O1S1qO1O1S1rO2Q1bQ1FQ1LQ1MQ1LfCO2O2Q1GQ1JO1O2O2O1Q1CfBO1O3Q1DQ1^Q1EQ12Q13O1Q12Q19O1f?Q1Cg00SKS1sf<O1O1O4O2O3Q15Q18g00TgS1tf=O1g00VES1ug00VeS1vQ13f@O2O1O3Q1SQ1bQ1bQ1FQ1LfEO2Q1rO2Q1bQ1FQ1LQ1MQ1LfEO2O2Q1GQ1JO1O2O2Q1tf>O1O2Q1dg00WES1wf?O1Q1efBO1Q1TQ1tf?O1O4Q13g00XcS1xQ13f0fDO3g00Y:S1yf1Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1BO1S1zO1S1{O1S1|O1S1}O1S1~O1S20O1O1O1O1S21O2S22pB1000i211xpB1121g00YTS23Q15Q18Q1wfAQ1GQ1IQ1qO1O1S24O2Q1TO3O1Q15Q16Q14O1Q1jg00YmS25Q1wfBO1Q1bQ1FQ1LfIO2Q1rO2Q1GQ1gO1S26Q18g00[LS27fHQ1Tg00\kS28fDO1Q1nO4pB0120O5Q1DQ14fAO2O3Q15Q18Q1ofBO1Q1TO3Q15Q16Q14O1Q1jg00^HS29Q18Q1wfEQ1bf0Q1bQ1FQ1LfLO2Q1rO2O2O2pB0120Q1bQ1FQ1LQ1MQ1LfKO2O2Q1GQ1JO1O2Q1GQ1IQ1HQ1JO1O1S2:O1S2;Q18Q27Q27fJQ1TQ28fFO1O3Q1TQ28fDO1Q1bQ1bQ1Tg00_hS2<fDO1O2f0O2O4pB0120O5Q1DQ14fBO2O3Q15Q18Q1ofCO1Q1TO3g00aFQ1ffJO1Q1aQ1bQ1bQ1FQ1LfMO2Q1rO2Q1bQ1FQ1LQ1MQ1LfMO2O2Q1GQ1JO1O2O2O1S2=Q1CfLO1fIQ1CQ1sfFO1O1f9O6Q15Q13Q1vQ13fIO2Q2=O3g00c4S2>Q1aQ1FQ1LfNO2O1Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q21O1O1O1O1S2?O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S2@O1S2AO2Q13g00cKS2BQ13Q2>Q1aQ1FQ1LfOO2S2CO1Q2AO2S2DO2Q15Q13f0Q2DO3S2EeQ2Eg00ceS2FQ15Q18Q1uQ2>Q1aQ1FQ1LfPO2S2GO1S2HQ2AO2S2IO1S2JQ1bQ2GQ1rO2S2KO3Q15Q18Q1bg00dPS2LQ1TQ2GO2S2MQ1rO2S2NQ2KO3g00dmS2OQ18Q18Q15Q18O1Q18f0pB0121Q15Q18O1Q18Q18g00eRS2PQ15Q18f1f0O3O1i221ypB0122pB0121S2QQ2JQ2Ng00f0S2RQ13Q18Q18Q18Q1uQ1uQ18f0pB0121Q18f0pB0121Q13Q2BQ18Q1uf0O1O2pB0121S2SQ2IQ2Ng00fUS2TQ13Q13Q13Q18Q18Q18g00g;S2UQ1uQ1uQ1uQ1bg00g[S2VQ2HQ2MQ2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ18Q2LQ1Tf0O2pB0121S2Wg00h>S2XQ2GQ2GQ2BQ18Q2GO2O<S2YQ2AQ1rQ2BQ18Q1rO2S2ZOBO<Q2KQ2KQ2BQ18Q2KO2O<g00hkS2[Q15Q13f1Q2IO3S2\Q15Q18Q1uf1O1Q2NO3S2]Q2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q13Q13g00iRQ15Q18Q1uf1O1Q1uf0O1O3Q15Q13f1f0O3g00iof1f0O2O3pB0122pB0121S2^f1Q1uf1O1Q2BQ18Q1uf1O1O2Q2IQ1bQ2WQ2GO1S2_Q1rO2Q2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQ2HQ2_Q2YQ2AQ1rQ2ZOBO<f0O4Q2]Q2[Q15Q13Q1vQ13fMO2S2`Q1aQ1bQ1bQ1FQ1LfQO2S2aQ1rO2S2bQ1bQ1FQ1LQ1MQ1LfQO2O2Q1GQ1JO1O2O2S2cO1S2dO3Q15Q18Q1uQ2`O1S2eQ2LQ1TQ2cO2S2fO3S2gQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q2`Q2eQ2BQ18Q2eO2Q2dQ2WQ2cO1Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ2cQ2cQ2BQ18Q2cO2S2hO<S2iO<f3O4Q2gg00jRS2jQ1vQ13fNO2S2kO1Q1SQ1TQ1uQ2kO1S2lO2Q2jf4O1Q1SQ1TQ1uf4O1O2g00k7S2mQ1TQ1FQ1LfTO2S2nO2g00kYS2oQ1RQ1VQ1TQ2nO2Q15Q18Q2LQ1TQ2nO2S2pQ2nO3O2Q1RQ1SQ2nQ1TO2Q15Q18Q2pQ1TO3O2O2Q2LQ1TQ1FQ1LfUO2S2qO2Q18Q2mQ1TQ1bQ1bQ1FQ1LfVO2S2rQ1rO2S2sQ1bQ1FQ1LQ1MQ1LfVO2O2Q1GQ1JO1O2S2tO2S2uO2Q2oQ1RQ1VQ1TQ2uO2Q15Q18Q2LQ1TQ2uO2S2vQ2uO3O2Q1RQ1SQ2uQ1TO2Q15Q18Q2vQ1TO3O2O2Q2LQ1TQ1bQ1bQ1FQ1LfWO2S2wQ1rO2S2xQ1bQ1FQ1LQ1MQ1LfWO2O2Q1GQ1JO1O2S2yO2S2zO2S2{Q18Q1RQ1SQ1TQ1FQ1QQ1MQ1LQ1MQ1LfXO2S2|O2S2}O2S2~O2Q1VQ2~Q1]O2Q15Q18Q1bf3Q1rO2S30Q1bQ1FQ1LfYO2S31Q1rO2S32O3fIQ1SQ1TQ1FQ1QQ1MQ1LQ1MQ1LfZO2S33O2O2O2Q1VQ1FQ1QQ1MQ1LQ1MQ1Lf[O2S34O2O2S35Q1]O2Q1RQ1SQ1TQ1FQ1LQ1MQ1Lf\O2S36O2S37O2Q1VQ37Q1ZO2Q15Q18Q1bf7Q1rO2S38Q1bQ1FQ1Lf]O2S39Q1rO2S3:O3fNQ1SQ1TQ1FQ1LQ1MQ1Lf^O2S3;O2S3<O2Q1VQ1FQ1LQ1MQ1Lf_O2S3=O2S3>Q1ZO2Q1RQ1SQ1TQ1FQ1Lf`O2S3?O2Q1VQ3?Q1ZO2Q15Q18Q1bf;Q1rO2S3@Q1bQ1FQ1LfaO2S3AQ1rO2S3BO3fSQ1SQ1TQ1FQ1LfbO2S3CO2Q1VQ1FQ1LfcO2S3DQ1ZO2Q18Q18Q18g00l3S3Eg00lSS3Fg00m?S3Gg00mkS3HQ18g00nTS3IQ18Q1AO2S3JQ3HQ18g00o=S3KQ18g00ofQ18g010GS3LQ1JO1O2S3MQ3IQ18Q1@O2S3NO3S3OQ3IQ18Q1>O2S3PO3S3QO3g010eS3RO2Q3EQ3FQ3GQ3HQ18Q3NQ3HQ18Q3IQ18Q1=Q1>O1O2S3SQ3PO3S3TO3Q3RO2Q3EQ3FQ3GQ3QQ3RO2g011QS3UQ3FO1O3O3O3Q12Q3FO1g0121S3VQ18g012OS3WQ18f2O2S3Xf1Q3WQ18f3O2S3YO4g012mS3ZQ18O1g013KS3[g013oS3\Q18O1g014ZS3]g0159S3^Q3^g015YS3_g0169S3`Q3\Q18O1Q3]Q3^Q3^Q3_g016]S3aQ3\Q18O1Q3]Q3^Q3^Q3_g017AS3bQ3\Q18O1Q3]Q3^Q3^Q3_g017eS3cQ18g018PS3dQ18Q1TO2S3eg0193S3fg019ZS3gQ18Q1IQ1JO1O2S3hO4g01:=S3iO7S3jQ3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3gQ18Q1JO2S3kg01:]S3lQ3hO4Q3iO7S3mO7Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3hg01;DS3nQ3eO4Q3iO7Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3kQ3lQ3eO4Q3iO7S3oO7O7g01;kS3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3eQ3nQ3gQ18Q1HQ1JO1O2S3qO4Q3iO7S3rQ3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3eQ3nQ3hO4Q3iO7S3sQ3pQ3^O1Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18g01<MS3tQ18Q3kQ3dQ18Q1rO2S3uO3S3vQ3lQ3tQ18Q3hQ3uO3S3wO4Q3iO7O8O8O8g01=0Q3\Q18O1Q3_O2S3xg01=RS3yf0f2Q2BQ19g01>DS3zO2S3{Q15Q19g01>df0f2O2Q3zO3dg01?PQ18Q1Tf1O3S3|O4S3}i234__ffpB2123i248__varmappB2124i255__witpB2125i264__x1pB0126i274__x2pB0127i284__x3pB0128Q18Q18Q18Q2oQ1RQ1VQ1Tf1O2S3~Q15Q18f0f1O3O2Q1RQ1Sf1Q1TO2Q15Q18f0Q1TO3S40O2O2Q1SQ1Tf3O2S41Q41Q15Q18Q30Q1bf4Q1rO2S42O3pB1000pB1000pB1000pB1126pB1127pB1128f0Q1FQ1LQ1MQ1LfeO2S43O2S44Q1FQ1LfeO2S45f?f@f6f2O6i297__arithpB2129i2:2H4pB012:i2;2H3pB012;f1f0O2n2001000000121000000i2<2H2pB012<i2=2H1pB012=f1f0O2n2001000000121000000i2>2H0pB012>i2?1HpB012?f1f0O2n2001000000121000000i2@3z21pB212@i2A3H21pB212Ai2B3z20pB212Bi2C3H20pB212Ci2D5cstr0pB212Di2E4cstrpB212Ei2F5Hlsl0pB212Fi2G9heq_nlit0pB212GO4i2H8heq_nlitpB212HQ15Q18Q1uf0O1Q1bQ2CQ1rO2O3S46eQ46g01?oS47Q13Q1aQ1bQ2KQ1bQ1FQ1LQ1MQ1LfPO2O2Q1GQ1JO1O2O2S48O1Q13Q15Q18Q1uf0O1Q2cO3i2I1npB012IQ2BQ13Q2IO2Q2\eQ2\Q2FQ15Q18Q1uQ2dO1S49Q2cO3Q15Q18Q2fQ2cO3Q2OQ18Q18Q15Q18O1Q18f0pB0121Q15Q18O1Q2QQ49Q2fQ2RQ13Q18Q18Q18Q1uQ1uQ18f0pB0121Q18f0pB0121Q2SQ2dQ2fQ2iO<Q2cQ2cQ2hO<Q2[Q15Q13f2Q2>Q1aQ2aO1S4:Q2AO2S4;O3S4<Q15Q18Q1uf2O1Q1bQ2LQ1TQ2aO2Q1rO2O3S4=Q2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^f2Q1uf2O1Q2BQ18Q1uf2O1O2Q4;Q1bQ2WQ2aO1S4>Q1rO2Q2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQ4:Q4>Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ2aQ2aQ2BQ18Q2aO2O<Q2AQ1rQ2ZOBO<f0O4Q4=Q2[Q15Q13Q2kQ1aQ1bQ1bQ1FQ1LfRO2S4?Q1rO2S4@Q1bQ1FQ1LQ1MQ1LfRO2O2Q1GQ1JO1O2S4AO2S4BO1S4CO3Q15Q18Q2lQ2LQ1TQ4BO2O3S4DQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q2kQ2lQ2BQ18Q2lO2S4EQ4CQ2WQ4BO1Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ4BQ4BQ2BQ18Q4BO2O<O<f4O4Q4DQ2jQ1vQ13fOO2S4FO1Q1SQ1TQ1uQ4FO1S4GO2Q2jf5O1Q1SQ1TQ1uf5O1O2Q2mQ1TQ1bQ1bQ2qQ1rO2S4HQ1bQ1FQ1LQ1MQ1LfUO2O2Q1GQ1JO1O2S4IO2S4JO2Q2oQ1RQ1VQ1TQ4JO2Q15Q18Q2LQ1TQ4JO2S4KQ4JO3O2Q1RQ1SQ4JQ1TO2Q15Q18Q4KQ1TO3O2O2Q2vQ18Q2mQ1TQ2wO2Q2oQ1RQ1VQ1TQ2wO2Q15Q18Q2LQ1TQ2wO2S4LQ2wO3O2Q1RQ1SQ2wQ1TO2Q15Q18Q4LQ1TO3O2O2Q2LQ1TQ1FQ1LfXO2S4MO2S4NQ18Q1RQ1SQ1TQ1FQ1QQ1MQ1LQ1MQ1LfYO2S4OO2O2S4PO2Q1VQ4PQ1]O2Q15Q18f3Q1bQ1bQ1FQ1LfZO2S4QQ1rO2S4RQ1bQ1FQ1LQ33O2Q1GQ1JO1O2O2S4SO3fJQ1SQ1TQ35O2Q1VQ1FQ1QQ1MQ1LQ36O2S4TO2S4UQ1]O2S4VQ1RQ1SQ1TQ1FQ1LQ1MQ1Lf]O2S4WO2S4XO2Q1VQ4XQ1ZO2Q15Q18f7Q1bQ1bQ1FQ1Lf^O2S4YQ1rO2Q1bQ3<Q1GQ1JO1O2S4ZO2S4[O3fOQ1SQ1TQ3>O2Q1VQ1FQ1LQ1MQ1Lf`O2S4\O2S4]Q1ZO2S4^Q1RQ1SQ1TQ3AO2Q1VQ3AQ1ZO2Q15Q18f;Q1bQ1bQ3CQ1rO2S4_Q1bQ1FQ1LQ1MQ1LfbO2S4`O2S4aQ1GQ1JO1O2O2S4bO3fTQ1SQ1TQ3DO2Q1VQ1FQ1LfdO2S4cQ1ZO2S4dp-0p-0p-0Q18Q18Q18Q18Q18Q3EQ3FQ3GQ3HQ18Q3KQ18Q3MQ3IQ18Q1zO2S4eO3S4fQ3HQ18Q3JQ3HQ18Q3OQ3HQ18Q3IQ18Q1?O2S4gQ3TO3S4hO3O3O3Q3RO2Q3EQ3FQ3GQ3HQ18Q4fQ3HQ18Q3IQ18Q1BO2S4iQ3HQ18Q3OQ3HQ18Q4gQ3SO3S4jO3S4kO3O3Q3RO2Q3EQ3FQ3GQ3HQ18Q3KQ18Q3MQ3JO3S4lQ3PO3Q3RO2S4mQ3EQ3FQ4mQ3EQ3FQ3GQ3HQ18Q4eQ3HQ18Q4iQ3SO3O3Q3RO2Q3EQ3FQ3GQ3HQ18Q4eQ3HQ18Q3JQ3TO3S4nO3Q3RO2Q3UQ3FO1O3O3O3O3O3O3Q12Q3FO1Q3VQ18Q3VQ18Q3VQ18g01@MS4oQ18O1f5Q3WQ18f5O2S4pO4f2Q4oQ18O1O4f1Q3VQ18Q4oQ18O1f3Q3VQ18Q3WQ18f4O2S4qf5Q4oQ18O1O4O4O4Q3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q3jg01@kS4rQ3\Q18O1Q3]Q3^Q3^Q3_f7O6O7Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q4rQ3\Q18O1Q3]Q3^Q3^Q3_f8O6Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3gQ18Q1IQ2:O1O2S4sQ3lQ3eO4Q3iO7S4tO7O7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q4rQ3\Q18O1Q3]Q3^Q3^Q3_f9O6S4uQ3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3kQ3lQ3tQ18Q3wQ3tQ18Q3qQ3dQ18Q1GQ1JO1O2S4vO3S4wO3S4xO4Q3iO7S4yO7Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q4xQ3nQ3eO4Q3iO7Q3oO7O7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3gQ18Q1HQ1KO1S4zO2S4{Q3lQ3tQ18Q4sQ3uO3O4Q3iO7S4|Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q4{Q3lQ3wO4Q3iO7S4}Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3rQ3pQ3^O1Q4yO8O8O8O8O8Q3xQ3}pB2123pB2124pB2125pB0126pB0127pB0128i2J4__x4pB012Ji2K4__x5pB012Ki2L4__p1pB012Li2M4__p2pB012Mi2N4__p3pB012Np-0p-0p-0Q18Q18Q18Q18Q18Q2oQ1RQ3~f5O2Q1Rf6Q15Q18f4Q1TO3S4~O2O2Q2oQ1Rf8Q15Q18f1Q1bQ1bf2Q1rO2S50Q1bf3Q1GQ1JO1O2S51O2S52O3O2Q1RQ1SQ52Q1TO2Q15Q18f1Q1TO3S53O2O2Q15Q18f5Q1bf6Q1rO2S54O3Q15Q18f6Q42O3Q1SQ1Tf6O2S55Q15Q18f5Q1bQ54Q1bf7Q1GQ1JO1O2S56O2S57O3pB1000pB1000pB1000pB1000pB1000pB1126pB1127pB1128pB112JpB112KpB112LpB112MpB112Nf0Q1VQ1TQ1bQ1bQ1FQ1LffO2S58Q1rO2S59Q1bQ1FQ1LQ1MQ1LffO2S5:O2S5;Q1GQ1JO1O2S5<O2S5=O2S5>Q1SQ58Q1TO2S5?Q15Q18f=Q58O3f=Q1ufGO1Q5;Q58f?f>f@fDfFf6O=pB2129pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GO4pB212HQ1vQ13fLO2S5@f2O6Q15Q18Q1uQ5@O1Q48O3Q47Q13g01AOS5Af2Q2`O2Q13Q15Q18Q1uf0O1Q4@O3pB012IQ2BQ13Q4;O2Q4<eQ4<Q2FQ15Q18Q1uQ5Af3Q2kO2S5BO1S5CQ4@O3Q15Q18g01AfS5DQ1uf3O1Q2lO2S5EQ4@O3Q2OQ18Q18Q15Q18O1Q18f0pB0121Q15Q18O1Q2QQ5CQ5EQ2RQ13Q18Q18Q18Q1uQ1uQ18f0pB0121Q18f0pB0121Q2SQ5BQ5EQ2TQ13Q13Q13Q18Q18Q18g01BCS5FQ1uQ1uQ1uQ5Dg01BcS5Gf3Q1uf3O1Q2BQ18Q1uf3O1O2S5HQ2kQ2lQ4EOBO<Q4@Q4@Q2BQ18Q4@O2O<Q2[Q15Q13f3Q2>Q1aQ4?O1S5IQ2AO2S5JO3S5KQ15Q18Q1uf3O1Q1bQ2LQ1TQ4?O2Q1rO2O3S5LQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^f3Q1uf3O1Q5HQ5JQ1bQ2WQ4?O1S5MQ1rO2Q2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQ5IQ5MQ2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ4?Q4?Q2BQ18Q4?O2O<Q2AQ1rQ2ZOBO<f0O4Q5LQ2[Q15Q13Q4FQ1aQ1bQ1bQ1FQ1LfSO2S5NQ1rO2S5OQ1bQ1FQ1LQ1MQ1LfSO2O2Q1GQ1JO1O2S5PO2S5QO1S5RO3Q15Q18Q4GQ2LQ1TQ5QO2O3S5SQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q4FQ4GQ2BQ18Q4GO2S5TQ5RQ2WQ5QO1Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ5QQ5QQ2BQ18Q5QO2O<O<f5O4Q5SQ2jQ1vQ13fPO2S5UO1Q1SQ1TQ1uQ5UO1S5VO2Q2jf6O1Q1SQ1TQ1uf6O1O2g01CFS5WQ1uf7O1Q1uQ1vQ13fRO2O1S5XO2Q2oQ1RQ1VQ1uf7O1Q5XO2Q15Q18Q5DQ1uf7O1Q5XO2S5YQ1uf7O1O3O2Q1RQ1SQ5XQ1uf7O1O2Q15Q18Q5YQ5XO3O2O2Q5DQ1uf8O1Q1uQ1vQ13fSO2S5ZO1S5[O2Q18Q2mQ1TQ1bQ1bQ4MQ1rO2S5\Q1bQ1FQ1LQ2|O2Q1GQ1JO1O2O2S5]O2Q2oQ1RQ1VQ1TQ5]O2Q15Q18Q2LQ1TQ5]O2S5^Q5]O3O2Q1RQ1SQ5]Q1TO2Q15Q18Q5^Q1TO3O2O2Q2LQ1TQ1bQ32Q1bQ1FQ1LQ4OO2Q1GQ1JO1O2O2S5_O2S5`Q18Q2mQ1TQ4QO2Q2oQ1RQ1VQ1TQ4QO2Q15Q18Q2LQ1TQ4QO2S5aQ4QO3O2Q1RQ1SQ4QQ1TO2Q15Q18Q5aQ1TO3O2O2Q2LQ1TQ1FQ1Lf[O2S5bO2S5cQ18Q1RQ1SQ1TQ4UO2Q4VQ15Q18f5Q3:O3fMQ1SQ1TQ1FQ1QQ1MQ1LQ3;O2S5dO2S5eO2S5fQ1VQ1FQ1QQ1MQ1LQ3=O2O2Q1]O2Q1RQ1SQ1TQ4]O2Q4^Q15Q18f9Q3BO3fRQ1SQ1TQ4aO2S5gQ1VQ1FQ1LQ1MQ1LfcO2S5hO2S5iQ1ZO2Q1RQ1SQ1TQ4cO2Q4dQ15Q18f=Q1bQ45Q1rO2S5jO3fWQ1SQ1TQ58O2S5kQ1VQ1FQ1LfgO2S5lQ1ZO2S5mp-0p-0p-0p-0Q18Q18Q18Q18Q18Q18Q18Q3EQ3FQ3GQ3HQ18Q3KQ18Q3MQ3IQ18Q1}O2S5nO3S5oQ3HQ18Q3IQ18Q1|O2S5pQ3HQ18Q4iQ3HQ18Q4lQ4kO3O3S5qO3O3Q3RO2S5rQ3EQ3FQ5rQ3EQ3FQ3GQ3HQ18Q3KQ18Q3MQ5pO3S5sQ3HQ18Q3IQ18Q1{O2S5tQ5qO3O3Q3RO2S5uQ3EQ3FQ5uQ3EQ3FQ3GQ3HQ18Q4eQ3HQ18Q4gQ3PO3S5vO3Q3RO2S5wQ3EQ3FQ3GQ3HQ18Q4fQ3HQ18Q3KQ18Q3MQ4gO3S5xQ3PO3S5yO3Q3RO2S5zQ3EQ3FQ3GQ3HQ18Q5sQ3HQ18Q5tQ3HQ18Q3KQ18Q3MQ4iO3S5{Q4jO3O3O3Q3RO2S5|Q3EQ3FQ5|Q3EQ3FQ5|Q3EQ3FQ5|Q3EQ3FQ5zQ3EQ3FQ5wQ3EQ3FQ5wQ3EQ3FQ5zQ3EQ3FQ3GQ3HQ18Q3IQ18Q1~O2S5}Q3HQ18Q5pQ3HQ18Q4iQ3HQ18Q3OQ3SO3S5~O3S60O3O3Q3RO2S61Q3EQ3FQ61Q3UQ3FO1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q12Q3FO1Q3VQ18Q3VQ18Q3VQ18Q4oQ18O1f7Q3WQ18f6O2S62O4S63f2Q4oQ18O1O4f1Q3VQ18Q3VQ18Q4oQ18O1f7Q3WQ18f7O2S64O4S65f3Q3VQ18Q4pf4Q4oQ18O1O4S66O4O4Q3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q3jQ3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q4sQ3lQ3hO4Q3iO7O7Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q4uQ4tO7O7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q4rQ3\Q18O1Q3]Q3^Q3^Q3_f:O6S67Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3gQ18Q1HQ2:O1O2S68Q3lQ4xO4Q3iO7O7Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q4rQ3\Q18O1Q3]Q3^Q3^Q3_f;O6S69Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q68Q3lQ3eO4Q3iO7S6:O7O7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q4rQ3\Q18O1Q3]Q3^Q3^Q3_f<O6S6;Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3kQ3lQ4{O4Q3iO7S6<O7Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3gQ18Q1lO2S6=Q3nQ4{O4Q3iO7Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3kQ3lQ6=O4Q3iO7S6>O7O7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q6=Q3lQ68O4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q4|Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q6=Q3lQ4xO4Q3iO7S6?Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q4}Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3rQ3pQ3^O1Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3kQ3lQ3wO4Q3iO7S6@O8O8O8O8O8O8O8O8Q3xQ3}pB2123pB2124pB2125pB0126pB0127pB0128pB012JpB012Ki2O4__x6pB012Oi2P4__x7pB012PpB012LpB012MpB012Ni2Q4__p4pB012Qp-0p-0p-0p-0Q18Q18Q18Q18Q18Q18Q18Q2oQ1RQ3~Q15Q18f5f1O3O2Q1Rf7Q15Q18f5Q1TO3S6AO2S6BO2S6CQ2oQ1Rf9Q15Q18f7Q52O3S6DO2Q1Rf:Q15Q18f7Q1TO3S6EO2S6FO2Q2oQ1Rf<Q15Q18f2f6O3S6GO2Q1RQ1Sf5f6O2Q15Q18f2f5O3S6HO2O2Q15Q18f6f9O3S6IQ15Q18f8Q1bf9Q1rO2S6JO3S6KQ15Q18f8Q57O3S6LQ15Q18f:Q38O3Q1SQ1Tf9O2S6MQ6KpB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1126pB1127pB1128pB112JpB112KpB112OpB112PpB112LpB112MpB112NpB112Qf0Q1VQ1ufJO1Q1uQ1vQ13feO2O1S6NO2Q1SQ1bQ1bQ1FQ1LfiO2S6OQ1rO2S6PQ1bQ1FQ1LQ1MQ1LfiO2S6QO2S6RQ1GQ1JO1O2S6SO2S6TQ1TO2S6UQ1VQ1TQ6TO2S6VQ1SQ6OQ1TO2S6Wf?f=Q1ufJO1Q6NQ6RQ6OfAf>f@fBfEfFfHfIf6OCpB2129pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000i2R3z22pB212Ri2S3H22pB212SpB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GO4pB212HQ1vQ13g01ChS6XQ13f2fMO3O2S6Yg01DGS6ZQ13f2fMO3O6Q15Q18Q1uQ6YO1Q2bO3Q47Q13g01DiS6[Q2kf3O2Q13Q15Q18Q1uf0O1Q5PO3pB012IQ2BQ13Q5JO2Q5KeQ5KQ2FQ15Q18Q1uQ6[Q4Ff4O2S6\O1S6]Q5PO3Q15Q18Q2LQ1Tg01E@S6^Q4GQ1uf4O1O2O2S6_Q5PO3Q2OQ18Q18Q15Q18O1Q18f0pB0121Q15Q18O1Q2QQ6]Q6_Q2RQ13Q18Q18Q18Q1uQ1uQ18f0pB0121Q18f0pB0121Q2SQ6\Q6_Q2TQ13Q13Q13Q18Q18Q18g01E]Q1uQ1uQ1uQ18Q18Q2LQ1TQ6^f1f0O2O2i2T1mpB012TpB012Ig01F=Q4FQ4GQ5Tf4Q1uf4O1Q2BQ18Q1uf4O1O2S6`OBO<Q5PQ5PQ2BQ18Q5PO2O<Q2[Q15Q13f4Q2>Q1aQ5NO1S6aQ2AO2S6bO3Q15Q18Q1uf4O1Q1bQ2LQ1TQ5NO2Q1rO2O3S6cQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^f4Q1uf4O1Q6`Q6bQ1bQ2WQ5NO1S6dQ1rO2Q2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQ6aQ6dQ2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ5NQ5NQ2BQ18Q5NO2O<Q2AQ1rQ2ZOBO<f0O4Q6cQ2[Q15Q13Q5UQ1aQ1bQ1bQ2nQ1rO2S6eQ1bQ1FQ1LQ1MQ1LfTO2O2Q1GQ1JO1O2S6fO2S6gO1S6hO3Q15Q18Q5VQ2LQ1TQ6gO2O3S6iQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q5UQ5VQ2BQ18Q5VO2Q6hQ2WQ6gO1Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ6gQ6gQ2BQ18Q6gO2O<O<f6O4Q6iQ2jQ1vQ13fQO2S6jO1Q1SQ1TQ1uQ6jO1O2Q2jQ1vQ13Q6XQ13f7fRO3O2S6kO1Q1SQ1TQ1uQ6kO1O2Q2jf8O1Q1SQ1TQ1uf8O1O2Q2mQ1TQ6^Q1uQ1vQ13fTO2S6lO1S6mQ1uf9O1O2S6nO2Q2oQ1RQ1VQ1TQ6nO2Q15Q18Q2LQ1TQ6nO2S6oQ6nO3O2Q1RQ1SQ6nQ1TO2Q15Q18Q6oQ1TO3O2O2Q2LQ1TQ6^Q1uQ1vQ13fUO2S6pO1S6qQ1uf:O1O2O2Q18Q2mQ1TQ4SO2Q2oQ1RQ1VQ1TQ4SO2Q15Q18Q2LQ1TQ4SO2S6rQ4SO3O2Q1RQ1SQ4SQ1TO2Q15Q18Q6rQ1TO3O2O2Q2LQ1TQ1bQ1bQ5bQ1rO2Q1bQ1FQ1LQ34O2Q1GQ1JO1O2S6sO2O2Q18Q2mQ1TQ1FQ1Lf\O2S6tO2Q2oQ1RQ1VQ1TQ6tO2Q15Q18Q2LQ1TQ6tO2S6uQ6tO3O2Q1RQ1SQ6tQ1TO2Q15Q18Q6uQ1TO3O2O2Q2LQ1TQ39O2S6vQ18Q1RQ5fQ1VQ5eQ1]O2Q15Q18f5Q1bQ3>Q1GQ1JO1O2S6wO3fOQ1SQ1TQ1FQ1QQ1MQ1LQ4\O2O2O2Q1VQ1FQ1QQ1MQ1LQ1MQ1LfaO2S6xO2O2Q1]O2Q1RQ5gQ1VQ4aQ1ZO2Q15Q18f9Q1bQ5iQ1GQ1JO1O2S6yO3fTQ1SQ1TQ1FQ1LQ1MQ1LfdO2S6zO2S6{O2S6|Q1VQ44Q1ZO2S6}Q1RQ5kQ1VQ58Q1ZO2S6~Q15Q18f=Q1bQ1FQ1LQ1MQ1LfgO2S70O2S71Q1GQ1JO1O2S72O3fYQ1SQ1TQ1FQ1LfhO2S73O2Q1VQ6OQ1ZO2p-0p-0p-0p-0Q18Q18Q18Q18Q18Q18Q18Q3EQ3FQ5rQ3EQ3FQ5rQ3EQ3FQ5uQ3EQ3FQ5uQ3EQ3FQ3GQ3HQ18Q5tQ3HQ18Q4eQ3HQ18Q4iQ5yO3S74O3O3Q3RO2S75Q3EQ3FQ3GQ3HQ18Q3KQ18Q3MQ5tO3S76Q3HQ18Q4fQ3HQ18Q5{Q5vO3O3O3Q3RO2S77Q3EQ3FQ5|Q3EQ3FQ3GQ3HQ18Q4eQ3TO3S78Q3RO2S79Q3EQ3FQ79Q3EQ3FQ5|Q3EQ3FQ77Q3EQ3FQ75Q3EQ3FQ3GQ3HQ18Q5nQ3HQ18Q5tQ60O3O3Q3RO2S7:Q3EQ3FQ7:Q3EQ3FQ61Q3EQ3FQ79Q3UQ3FO1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q12Q3FO1Q3VQ18Q3VQ18Q4oQ18O1f2Q65O4f1Q3VQ18Q63f3Q66O4O4Q3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3eQ3fQ3qO4Q3iO7S7;Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q68Q3lQ3qO4Q3iO7O7Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q4uQ6:O7O7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q67Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3gQ18Q1IQ1lO1O2S7<Q3lQ3tQ18Q3tQ18Q3qQ3uO3S7=Q3tQ18Q3hQ4vO3S7>O3S7?O4Q3iO7O7Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q69Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q7<Q3lQ3eO4Q3iO7S7@O7S7AO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q6;Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3kQ3lg01FdQ18Q6=Q4{O3S7BO4Q3iO7O7Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q7BQ3nQ3eO4Q3iO7Q3oO7O7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q6=Q3lQ7<O4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q4{Q3lQ3tQ18Q68Q3uO3S7CO4Q3iO7S7DQ3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q6=Q3lQ7?O4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q4{Q3lQ7=O4Q3iO7S7EQ3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3sQ3pQ3^O1Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3kQ3lQ7>O4Q3iO7O8O8O8O8O8O8O8O8Q3xQ3}pB2123pB2124pB2125pB0126pB0127pB0128pB012JpB012KpB012OpB012PpB012LpB012MpB012NpB012Qp-0p-0p-0p-0Q18Q18Q18Q18Q18Q18Q18Q2oQ1RQ1VQ1Tf2O2S7FQ15Q18f5f2O3O2Q6BO2S7GQ2oQ1Rf9Q15Q18f7Q1bQ30Q1bf2Q1GQ1JO1O2O2O3O2Q6FO2Q2oQ1Rf<Q15Q18f2Q6^f5f6O2S7HO3O2Q1RQ1SQ7HQ1TO2Q15Q18f2Q1TO3S7IO2O2Q6IQ6KQ15Q18f8Q1bQ38Q1bf6Q1GQ1JO1O2S7JO2O3Q15Q18f:Q1bf8Q1rO2S7KO3Q1SQ1Tf8O2S7LQ15Q18f8Q1bf9Q1GQ1JO1O2S7MO3pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1126pB1127pB1128pB112JpB112KpB112OpB112PpB112LpB112MpB112NpB112Qf0Q1VQ1TQ6^Q1uQ1vQ13fgO2S7NO1S7OQ1ufLO1O2O2Q1SQ1bQ1bQ1FQ1LfkO2S7PQ1rO2S7QQ1bQ1FQ1LQ1MQ1LfkO2S7RO2S7SQ1GQ1JO1O2O2S7TQ1TO2S7UQ1VQ1TQ7TO2S7VQ1SQ7PQ1TO2S7Wf?f=Q1ufLO1Q7OQ7PQ7SfAf>f@fBfFfGfJfKf6OCpB2129pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212RpB212SpB212@pB212ApB212BpB212Ci2U5cstr1pB212UpB212DpB212EpB212FpB212GO4pB212HQ1vQ13g01GGS7XQ13f3fNO3O2S7Yg01GeQ13f3fNO3O6Q15Q18Q1uQ7YO1Q4AO3Q18Q1RQ1SQ1Tf0O2S7ZQ1Vf0Q6eO2O2Q47Q18Q1efQf1O2Q18Q15Q18Q1wfOf2O2f0O3i2V1zpB012Vf>f1Q2BQ13Q2>Q1aQ2qO1Q2AO2S7[O2S7\Q15Q13f6Q7[O3S7]eQ7]Q2[Q15Q13f7Q2>Q1aQ2rO1S7^Q2AO2S7_O3S7`Q15Q18Q1uf7O1Q1bQ2LQ1TQ2rO2S7aQ1rO2S7bO3S7cQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^f7Q1uf7O1Q2BQ18Q1uf7O1O2S7dQ7_Q1bQ2WQ2rO1S7eQ1rO2Q2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQ7^Q7eQ2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ2rQ2rQ2BQ18Q2rO2O<S7fQ2AQ1rQ2ZOBO<f0O4Q7cQ2[Q15Q13Q5ZQ1aQ2zO1S7gO3S7hQ15Q18Q5[Q2{O3S7iQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q5ZQ5[Q2BQ18Q5[O2S7jQ7gQ2WQ2zO1Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ2zQ2zQ2BQ18Q2zO2O<S7kO<f9O4Q7iQ2jQ6lO1S7lQ1SQ1TQ6mO2S7mQ2jQ1vQ13Q6XQ13f:fUO3O2S7nO1S7oQ1SQ1TQ1uQ7nO1O2S7pQ2jf;O1Q1SQ1TQ1uf;O1O2S7qQ2jQ1vQ13Q7XQ13f<fWO3S7rO2S7sO1S7tQ1SQ1TQ1uQ7sO1O2S7uQ2mQ1TQ1bQ1bQ6tQ1rO2S7vQ1bQ37Q1GQ1JO1O2O2S7wO2S7xQ2oQ1RQ1VQ1TQ7wO2Q15Q18Q2LQ1TQ7wO2S7yQ7wO3O2Q1RQ1SQ7wQ1TO2Q15Q18Q7yQ1TO3O2O2S7zQ2LQ1TQ1bQ3:Q1bQ4XQ1GQ1JO1O2O2S7{O2S7|Q18Q2mQ1TQ4YO2S7}Q2oQ1RQ1VQ1TQ4YO2Q15Q18Q2LQ1TQ4YO2S7~Q4YO3O2Q1RQ1SQ4YQ1TO2Q15Q18Q7~Q1TO3O2O2S80Q2LQ1TQ1FQ1Lf_O2S81O2S82Q18Q1RQ1SQ1Tf<O2S83Q1Vf<Q1bQ3?Q1rO2S84O2S85Q1RQ1SQ1Tf=O2S86Q1Vf=Q1tfZO1O2O2f;Q1SQ1Tf>O2S87Q1Vf?Q1bQ3DQ1rO2S88O2Q1RQ1SQ1TQ1FQ1QQ1MQ1LQ6zO2O2S89O2Q1VQ89Q1]O2Q1RQ1SQ1TfAO2S8:Q1VfAQ1tf^O1O2O2fUQ1SQ1TQ1FQ1QQ1MQ1LQ5:O2O2S8;O2S8<Q1VQ1FQ1QQ1MQ1LQ70O2O2S8=Q1]O2S8>Q1RQ1SQ1TQ1FQ1LQ1MQ1LfhO2S8?O2S8@O2Q1VQ8@Q1ZO2Q1RQ1SQ1TfEO2S8AQ1VfEQ1tfbO1O2O2fZQ1SQ1TQ1FQ1LQ1MQ1LfjO2S8BO2S8CO2S8DQ1VQ7SQ1ZO2S8EQ1RQ1SQ1TQ1FQ1LflO2S8FO2Q1VQ8FQ1ZO2Q1RQ1SQ1TfIO2S8GQ1VfIQ1tffO1O2O2f_Q1SQ1TQ1FQ1LfnO2S8HO2S8IQ1VQ1FQ1LfoO2S8JQ1ZO2S8Kp-0p-0p-0p-0Q18Q18Q18Q18Q18Q18Q18Q18Q3EQ3FQ3GQ3HQ18Q3KQ18Q3MQ5}O3S8LQ3HQ18Q5nQ3HQ18Q5pQ3HQ18Q76Q3HQ18Q4lQ3HQ18Q3NQ3SO3O3S8MO3O3O3O3Q3RO2S8NQ3EQ3FQ3GQ3HQ18Q5oQ3HQ18Q5sQ3HQ18Q4eQ3HQ18Q5xQ3TO3S8OO3O3O3Q3RO2S8PQ3EQ3FQ8PQ3EQ3FQ3GQ3HQ18Q5}Q3HQ18Q5nQ3HQ18Q5pQ3HQ18Q4lQ3SO3S8QO3O3O3Q3RO2S8RQ3UQ3FO1O3O3O3O3Q12Q3FO1Q3VQ18Q3VQ18Q4qf2Q3VQ18Q4oQ18O1f8Q64O4O4f1Q3VQ18Q4oQ18O1f3Q3VQ18Q62f5Q3WQ18f8O2S8SO4O4O4S8TQ3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q7;Q67O7S8UQ7AO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q6;Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3gQ18Q1HQ1lO1S8VO2S8WQ3lQ3tQ18Q7=Q3tQ18Q3gQ18Q1PO2S8XQ4vO3S8YO3S8ZO4Q3iO7O7Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q4rQ3\Q18O1Q3]Q3^Q3^Q3_f=O6S8[Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q8WQ3lQ3eO4Q3iO7S8\O7S8]O7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q6=Q3lQ8WO4Q3iO7S8^Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q4{Q3lQ3tQ18Q7<Q3uO3S8_O4Q3iO7S8`Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3kQ3fQ7=O4Q3iO7S8aQ3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3eQ3nQ3kO4Q3iO7S8bQ3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q6=Q3lQ8ZO4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q7EQ3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3hQ3lQ6=O4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3eQ3nQ8XO4Q3iO7S8cQ3pQ3^O1Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q8bQ3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3kQ3fQ3hO4Q3iO7S8dO7O8S8eO8O8O8O8O8O8O8O8O8Q3xQ3}pB2123pB2124pB2125pB0126pB0127pB0128pB012JpB012KpB012OpB012Pi2W4__x8pB012WpB012LpB012MpB012NpB012QS8fp-0p-0p-0p-0Q18Q18Q18Q18Q18Q18Q18Q18Q2oQ1RQ7Ff8O2Q1Rf9Q15Q18f6Q1TO3S8gO2S8hO2S8iQ2oQ1Rf;Q15Q18f8Q1bQ30Q1bf4Q1GQ1JO1O2S8jO2S8kO3O2Q1Rf<Q15Q18f8Q1TO3S8lO2S8mO2S8nQ6IQ6KQ1Vf4Q54O2Q1SQ1Tf5O2S8oQ15Q18f:Q1bQ7KQ7MO2S8pO3S8qQ15Q18f<Q6JO3S8rQ15Q18f9f<O3Q83Q1RQ1SQ1Tf:O2S8sQ1Vf:f;O2S8tO2pB1000S8upB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1126pB1127pB1128pB112JpB112KpB112OpB112PpB112WpB112LpB112MpB112NpB112QS8vf0Q1SQ1bQ1bQ1FQ1LfqO2S8wQ1rO2S8xQ1bQ1FQ1LQ1MQ1LfqO2O2S8yQ1GQ1JO1O2S8zO2S8{Q1TO2S8|Q1VQ1TQ8{O2S8}Q1SQ8wQ1TO2S8~Q15Q18fAQ8wO3fCfAQ1ufRO1Q1uQ1vQ13fmO2O1S90Q8yQ8wQ1tfjO1fMfBfDfIfJf=f>fPfQf\f6OFpB2129i2X2H6pB012Xi2Y2H5pB012Yf1f0O2n2001000000121000000pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212@pB212ApB212BpB212Ci2Z5cstr2pB212ZpB212UpB212DpB212EpB212FpB212GpB212HO2Q1eQ6XQ13f6fQO3f1O2g01HFS91f6fQf1Q7\Q7]Q2[Q7`Q7cQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^f7Q1uf7O1Q7dQ7_Q7bQ2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQ7^Q7aQ7fQ2AQ1rQ2ZOBO<f0O4Q7cQ2[Q7hQ7iQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q5ZQ5[Q7jQ7gQ2{Q7kO<f9O4Q7iQ7lQ7mQ7oQ7pQ2jf;O1Q7qQ7tQ7uQ7xQ7zQ7|Q18Q7}Q80Q82Q18Q1RQ83Q85Q1RQ86Q1Vf=Q1ufBO1O2O2f;Q1RQ1SQ1TQ1FQ1QQ1MQ1LQ4`O2O2S92O2Q1VQ92Q1]O2Q1RQ1SQ1Tf?O2S93Q1Vf?Q1ufDO1O2O2fSQ1RQ6|Q1VQ6{Q1ZO2Q1RQ8:Q1VfAQ1ufFO1O2O2fVQ1RQ5kQ6~Q1RQ1SQ1TfCO2S94Q1VfCQ1ufHO1O2O2fYp-0Q18Q18Q18Q18Q18Q18Q18Q3EQ3FQ3GQ74Q3RO2S95Q3EQ3FQ95Q3UQ3FO1O3O3Q12Q3FO1Q3VQ18Q3VQ18Q66f2Q63O4f1Q3VQ18Q4oQ18O1f3Q65O4O4Q3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q7;Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q7<Q3lQ3qO4Q3iO7O7Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q4uQ7@O7O7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3gQ18Q1WO2S96Q3lQ8WO4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3hQ3lQ8_O4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q8aQ3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q8bQ3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q96Q3lQ8ZO4Q3iO7S97Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3hQ3lQ7=O4Q3iO7Q3pQ3^O1Q8eO8O8S98O8O8O8O8O8Q3xQ3yf0f2Q3{Q3|O4S99pB2123pB2124pB2125pB0126pB0127pB0128pB012JpB012KpB012OpB012PpB012Lp-0Q18Q18Q18Q18Q18Q18Q18Q7GQ15Q18f5f7O3Q15Q18f3Q38O3Q1Vf3Q1bf5Q1rO2S9:O2S9;Q1SQ1Tf4O2S9<Q15Q18f9Q1bQ38Q1bf8Q1GQ1JO1O2S9=O2S9>O3S9?Q15Q18f7Q7KO3S9@Q8sQ1RQ7LQ1Vf8f9O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1126pB1127pB1128pB112JpB112KpB112OpB112PpB112Lf0Q6Wf;f9Q6NQ6RQ6OQ1ufJO1fEf:fAfBf7f8fHfIf4O@pB2129n2001000000121000000n2001000000121000000n2001000000121000000n2001000000121000000pB212@pB212ApB212BpB212CpB212ZpB212UpB212DpB212EpB212FpB212GpB212HO4O6i2[2HipB012[pB0120Q1dQ1wfLO1Q1eQ6XQ13f4fOO3O1Q1TQ5OO4S9AeQ9AQ18Q1RQ7ZQ1Vf0Q4IO2O2Q47Q18Q1efRQ1bf1Q1uf7O1O2O2Q18Q15Q18Q1wfPQ1bf2Q2xO2O2S9Bf0O3pB012VQ47Q18Q2sQ18Q15Q18Q9BQ1efSQ1bf2f0O2O2O3pB012Vf?Q1bf1Q2sO2S9CQ2BQ13Q7_O2S9DQ7`eQ7`Q2[Q15Q13f8Q2>Q1aQ2wO1S9EQ2AO2S9FO3S9GQ15Q18Q1uf8O1Q1bQ4LQ1rO2S9HO3S9IQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^f8Q1uf8O1Q2BQ18Q1uf8O1O2S9JQ9FQ1bQ2WQ2wO1S9KQ1rO2Q2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQ9EQ9KQ2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ2wQ2wQ2BQ18Q2wO2O<S9LQ2AQ1rQ2ZOBO<f0O4Q9IQ2[Q15Q13Q6lQ1aQ5]O1S9MO3S9NQ15Q18Q6mQ5^O3S9OQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q6lQ6mQ2BQ18Q6mO2S9PQ9MQ2WQ5]O1Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ5]Q5]Q2BQ18Q5]O2O<S9QO<f:O4Q9OQ2jQ6pO1S9RQ1SQ1TQ6qO2S9SQ2jQ1vQ13Q6XQ13f;fVO3S9TO2S9UO1S9VQ1SQ1TQ1uQ9UO1O2S9WQ2jf<O1Q1SQ1TQ1uf<O1O2S9XQ2jQ1vQ13Q7XQ13f=fXO3S9YO2S9ZO1S9[Q1SQ1TQ1uQ9ZO1O2S9\Q2mQ1TQ7{O2S9]Q2oQ1RQ1VQ1TQ7{O2Q15Q18Q7|Q7{O3O2Q1RQ1SQ7{Q1TO2Q15Q18Q7|Q1TO3O2O2S9^Q2LQ1TQ4[O2S9_Q18Q2mQ1TQ81O2S9`Q2oQ1RQ1VQ1TQ81O2Q15Q18Q82Q81O3O2Q1RQ1SQ81Q1TO2Q15Q18Q82Q1TO3O2O2S9aQ2LQ1TQ3?O2S9bQ18Q1RQ83Q1Vf<Q1bQ1FQ1LQ6xO2S9cQ1GQ1JO1O2S9dO2S9eQ1RQ1SQ1TQ1bf=Q4_O2S9fO2Q1VQ9fQ1tf[O1O2O2f;Q87Q1Vf?Q1bQ6{Q1GQ1JO1O2S9gO2Q1RQ1SQ1TQ1FQ1QQ1MQ1LQ43O2O2S9hO2Q1VQ9hQ1]O2Q1RQ1SQ1TQ1bfAQ59O2S9iO2Q1VQ9iQ1tf_O1O2O2fVQ1SQ1TQ8=O2S9jQ1VQ1FQ1QQ1MQ1LQ8?O2O2S9kQ1]O2S9lQ1RQ1SQ1TQ6RO2Q1VQ6RQ1ZO2Q1RQ1SQ1TQ1bfEQ1bQ1FQ1LfjO2S9mQ1rO2S9nO2S9oO2Q1VQ9oQ1tfcO1O2O2f[Q1SQ1TQ7SO2S9pQ1VQ1FQ1LQ1MQ1LflO2S9qO2S9rQ1ZO2S9sQ1RQ1SQ1TQ1FQ1LfmO2S9tO2Q1VQ9tQ1ZO2Q1RQ1SQ1TQ1bfIQ1bQ8HQ1rO2S9uO2S9vO2Q1VQ9vQ1tfgO1O2O2f`Q1SQ1TQ8JO2S9wQ1VQ1FQ1LfpO2S9xQ1ZO2S9yp-0p-0p-0p-0Q18Q18Q18Q18Q18Q18Q18Q18Q3EQ3FQ8NQ3EQ3FQ8NQ3EQ3FQ3GQ3HQ18Q5oQ3HQ18Q5sQ3HQ18Q4eQ5yO3O3O3Q3RO2S9zQ3EQ3FQ3GQ3HQ18Q8LQ3HQ18Q76Q3HQ18Q4iQ3HQ18Q3NQ3PO3O3O3O3Q3RO2Q3EQ3FQ3GQ3HQ18Q5}Q3HQ18Q4iQ3PO3O3Q3RO2S9{Q3EQ3FQ9zQ3EQ3FQ8RQ3EQ3FQ9{Q3UQ3FO1O3O3O3O3O3O3O3O3Q12Q3FO1Q8TQ3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q3jQ67O7Q7AO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q6;Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q8WQ3lQ3tQ18Q3wQ8YO3S9|O4Q3iO7O7Q8]O7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q8^Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q8`Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3kQ3fQ8YO4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q8bQ3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q6=Q3lQ9|O4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q4}Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3qQ3lQ6=O4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q8cQ3pQ3^O1Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3eQ3nQ3tQ18Q3kQ3wO3S9}O4Q3iO7Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q9}Q3fQ3qO4Q3iO7O7O8O8O8O8O8O8O8O8O8O8Q3xQ3}pB2123pB2124pB2125pB0126pB0127pB0128pB012JpB012KpB012OpB012PpB012WpB012LpB012MpB012NpB012QS9~p-0p-0p-0p-0Q18Q18Q18Q18Q18Q18Q18Q18Q2oQ1RQ3~f8O2Q8hO2Q2oQ1Rf;Q15Q18f8Q1bQ50Q8jO2O3O2Q8mO2Q6IQ6KQ1Vf4Q56O2Q8oQ15Q18f:Q1bQ38Q7MO2S:0O3Q15Q18f<Q7KO3S:1Q15Q18f:f<O3Q83Q1RQ1SQ1TQ1bf:Q3@O2S:2O2Q1VQ:2f<O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1126pB1127pB1128pB112JpB112KpB112OpB112PpB112WpB112LpB112MpB112NpB112QS:3f0Q1SQ1bQ1bQ1FQ1LfrO2S:4Q1rO2S:5Q1bQ1FQ1LQ1MQ1LfrO2O2S:6Q1GQ1JO1O2S:7O2S:8Q1TO2S:9Q1VQ1TQ:8O2S::Q1SQ:4Q1TO2Q15Q18fAQ:4O3fCfAQ1ufSO1Q1uQ1vQ13fnO2S:;O1S:<Q:6Q1tfkO1Q:4fMfBfDfIfJf=f>fQfRf]f6OFpB2129pB012XpB012Yf1f0O2n2001000010121000000pB012:pB012;f1f0O2n2001000010121000000pB012<pB012=f1f0O2n2001000010121000000pB012>pB012?f1f0O2n2001000010121000000pB212@pB212ApB212BpB212CpB212ZpB212UpB212DpB212EpB212FpB212GpB212HO2Q1uf7O1f6O6Q1eQ7XQ13f7fRO3f1O2S:=g01I^f7fRf1Q9DQ7`Q2[Q9GQ9IQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^f8Q1uf8O1Q9JQ9FQ9HQ2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQ9EQ4LQ9LQ2AQ1rQ2ZOBO<f0O4Q9IQ2[Q9NQ9OQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q6lQ6mQ9PQ9MQ5^Q9QO<f:O4Q9OQ9RQ9SQ9VQ9WQ2jf<O1Q9XQ9[Q9\Q9]Q9^Q9_Q18Q9`Q9aQ9bQ18Q1RQ83Q9eQ86f;Q1RQ1SQ1TQ1FQ1QQ1MQ1LQ5hO2O2S:>O2Q1VQ:>Q1]O2Q93fTQ1RQ1SQ1TQ44O2Q6}Q8:fWQ1RQ1SQ1TQ5lO2Q5mQ94fZQ18Q3UQ3FO1Q12Q3FO1Q3WQ18f1O2S:?Q3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q8bQ3pQ3^O1Q8bO8S:@Q3xQ99pB2123pB2124pB2125pB0126Q18Q7ZQ1SQ1Tf1O2pB1000pB1126S:Af0fEf8O2pB2129n2001000000121000000n2001000000121000000n2001000000121000000n2001000000121000000pB212@pB212ApB212BpB212CpB212ZpB212UpB212DpB212EpB212FpB212GpB212HO4O6Q15Q18Q1wfOQ9CO2Q:=O3epB012[pB0120Q1dQ18Q1wfNQ1bf0Q4HO2O2pB0120Q1eQ7XQ13f5fPO3O1Q1TQ6fO4S:BeQ:BQ18Q1RQ7ZQ1Vf0Q2sO2O2f@f1Q2BQ13Q9FO2Q9GeQ9GQ2[Q15Q13f9Q2>Q1aQ4MO1S:CQ2AO2S:DO3S:EQ15Q18Q1uf9O1Q1bQ4NQ1rO2O3S:FQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^f9Q1uf9O1Q2BQ18Q1uf9O1O2S:GQ:DQ1bQ2WQ4MO1S:HQ1rO2Q2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQ:CQ:HQ2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ4MQ4MQ2BQ18Q4MO2O<Q2AQ1rQ2ZOBO<f0O4Q:FQ2[Q15Q13Q6pQ1aQ5_O1S:IO3Q15Q18Q6qQ5`O3S:JQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q6pQ6qQ2BQ18Q6qO2Q:IQ2WQ5_O1Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ5_Q5_Q2BQ18Q5_O2O<O<f;O4Q:JQ2jQ1vQ13fVO2S:KO1Q1SQ1TQ1uQ:KO1S:LO2Q2jQ1vQ13Q6XQ13f<fWO3S:MO2S:NO1Q1SQ1TQ1uQ:NO1O2Q2jf=O1Q1SQ1TQ1uf=O1O2S:OQ2jQ1vQ13Q7XQ13f>fYO3S:PO2S:QO1Q1SQ1TQ1uQ:QO1O2Q2mQ1TQ4[O2Q2oQ1RQ1VQ1TQ4[O2Q15Q18Q9_Q4[O3O2Q1RQ1SQ4[Q1TO2Q15Q18Q9_Q1TO3O2O2Q2LQ1TQ1bQ1bQ81Q1rO2S:RQ6wO2S:SO2S:TQ18Q2mQ1TQ3?O2Q2oQ1RQ1VQ1TQ3?O2Q15Q18Q9bQ3?O3O2Q1RQ1SQ3?Q1TO2Q15Q18Q9bQ1TO3O2O2Q2LQ1TQ3AO2S:UQ18Q1RQ83Q1Vf<Q4_O2Q1RQ86Q1Vf=Q1tf\O1O2O2f;Q87Q1Vf?Q5jO2Q1RQ8<Q1VQ8;Q1]O2S:VQ1RQ8:Q1VfAQ1tf`O1O2O2fWQ1SQ1TQ9kO2S:WQ1VQ1FQ1QQ1MQ1LQ6QO2O2S:XQ1]O2S:YQ1RQ8DQ1VQ8CQ1ZO2S:ZQ1RQ8AQ1VfEQ1tfdO1O2O2f\Q1SQ1TQ9rO2S:[Q1VQ1FQ1LQ1MQ1LfmO2S:\O2S:]Q1ZO2S:^Q1RQ8IQ1VQ8HQ1ZO2S:_Q1RQ8GQ1VfIQ1tfhO1O2O2faQ1SQ1TQ9xO2S:`Q1VQ8wQ1ZO2S:aQ8fQ8vf0Q1SQ1bQ1bQ1FQ1LfsO2S:bQ1rO2S:cQ1bQ1FQ1LQ1MQ1LfsO2S:dO2S:eQ1GQ1JO1O2S:fO2S:gQ1TO2S:hQ1VQ1TQ:gO2S:iQ1SQ:bQ1TO2S:jQ15Q18fAQ:bO3fCfAQ1ufTO1Q1uQ1vQ13foO2S:kO1S:lQ:eQ:bQ1tflO1fMfBfDfIfJf=f>fRfSf^f6OFpB2129pB012XpB012Yf1f0O2n2001000000121000000pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212@pB212ApB212BpB212CpB212ZpB212UpB212DpB212EpB212FpB212GpB212HO2pB012[pB0120Q1dQ1wfNO1Q1efQO1Q1TQ4HO4S:meQ:mQ18Q1RQ7ZQ1Vf0Q2yO2O2fAQ1bf1Q5\O2S:nQ2BQ13Q:DO2Q:EeQ:EQ2[Q15Q13f:Q2>Q1aQ31O1S:oQ2AO2S:pO3S:qQ15Q18Q1uf:O1Q1bQ2LQ1TQ31O2Q1rO2O3S:rQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^f:Q1uf:O1Q2BQ18Q1uf:O1O2S:sQ:pQ1bQ2WQ31O1S:tQ1rO2Q2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQ:oQ:tQ2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ31Q31Q2BQ18Q31O2O<Q2AQ1rQ2ZOBO<f0O4Q:rQ2[Q15Q13Q:KQ1aQ4SO1S:uO3Q15Q18Q:LQ6rO3S:vQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q:KQ:LQ2BQ18Q:LO2Q:uQ2WQ4SO1Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ4SQ4SQ2BQ18Q4SO2O<O<f<O4Q:vQ2jQ1vQ13fWO2S:wO1Q1SQ1TQ1uQ:wO1O2Q2jQ1vQ13Q6XQ13f=fXO3S:xO2S:yO1Q1SQ1TQ1uQ:yO1O2Q2jf>O1Q1SQ1TQ1uf>O1O2Q2jQ1vQ13Q7XQ13f?fZO3S:zO2S:{O1Q1SQ1TQ1uQ:{O1O2Q2mQ1TQ:SO2Q2oQ1RQ1VQ1TQ:SO2Q15Q18Q:TQ:SO3O2Q1RQ1SQ:SQ1TO2Q15Q18Q:TQ1TO3O2O2Q2LQ1TQ1bQ84Q1bQ4]Q1GQ1JO1O2S:|O2S:}O2S:~Q18Q2mQ1TQ3AO2Q2oQ1RQ1VQ1TQ3AO2Q15Q18Q:UQ3AO3O2Q1RQ1SQ3AQ1TO2Q15Q18Q:UQ1TO3O2O2Q2LQ1TQ3CO2S;0Q18Q1RQ83Q1Vf<Q6yO2Q1RQ1SQ1TQ1bf=Q1bQ4cQ1rO2S;1O2S;2O2Q1VQ;2Q1tf]O1O2O2f;Q87Q1Vf?Q5<O2Q1RQ9jQ8>Q1RQ1SQ1TQ1bfAQ1bQ73Q1rO2S;3O2S;4O2Q1VQ;4Q1tfaO1O2O2fXQ1SQ1TQ:XO2S;5Q1VQ1FQ1QQ1MQ1LQ8BO2O2S;6Q1]O2S;7Q1RQ9pQ8EQ1RQ1SQ1TQ1bfEQ1bQ8FQ1rO2S;8O2S;9O2Q1VQ;9Q1tfeO1O2O2f]Q1SQ1TQ:]O2S;:Q1VQ1FQ1LQ1MQ1LfnO2S;;O2S;<Q1ZO2S;=Q1RQ9wQ8KQ1RQ1SQ1TQ1bfIQ1bQ9xQ1rO2S;>O2S;?O2Q1VQ;?Q1tfiO1O2O2fbQ1SQ1TQ8wO2S;@Q1VQ:4Q1ZO2S;AQ9~Q:3f0Q1SQ1bQ1bQ1FQ1LftO2S;BQ1rO2S;CQ1bQ1FQ1LQ1MQ1LftO2S;DO2S;EQ1GQ1JO1O2S;FO2S;GQ1TO2Q1VQ1TQ;GO2Q1SQ;BQ1TO2S;HQ15Q18fAQ;BO3fCfAQ1ufUO1Q1uQ1vQ13fpO2O1S;IQ;EQ1tfmO1Q;BfMfBfDfIfJf=f>fSfTf_f6OFpB2129pB012XpB012Yf1f0O2n2001000010121000000pB012:pB012;f1f0O2n2001000010121000000pB012<pB012=f1f0O2n2001000010121000000pB012>pB012?f1f0O2n2001000010121000000pB212@pB212ApB212BpB212CpB212ZpB212UpB212DpB212EpB212FpB212GpB212HO2Q15Q18Q1wfQQ:nO2Q1efTQ:nO2O3epB012[pB0120Q1dQ18Q1wfPQ1bf0Q2xO2S;JO2pB0120Q18Q1efSQ;JO2pB0120Q1TQ2tO4S;KeQ;Kg01K5fTO1Q15Q13Q1vQ13Q1ffTO1O2Q2?O3g01LafUg01NLQ1aQ1bQ2~Q1QO2O1Q1CQ1MQ1QQ2}O2O1fUQ1CfWO1fHO5O2Q13Q1xQ13f0Q1ffVO1O3Q1yf1Q1{O2pB1000pB1121g01P;S;LQ1kfTQ1ffVO1Q1iQ1mQ18fXQ1nO1pB0120fSQ1{Q47Q13Q2?Q13Q15Q18Q1iQ1uf0O1O3pB012IQ2BQ18Q1uQ2?O1O2Q1vQ13Q1ffVO1O2f1O6fHf0Q2BQ13Q:pO2Q:qeQ:qQ2FQ1yQ1{Q21O2Q1SQ1mQ1GQ8VO1S;MO2S;NQ2OQ13Q18Q1yQ1uQ1Sg01QWS;OQ1{Q1mQ2BQ18Q1mO2Q21Q;MQ2BQ18Q;MO2S;PO<Q2[Q15Q13f;Q2>Q1aQ4QO1S;QQ2AO2S;RO3S;SQ15Q18Q1uf;O1Q1bQ5aQ1rO2O3S;TQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^f;Q1uf;O1Q2BQ18Q1uf;O1O2S;UQ;RQ1bQ2WQ4QO1S;VQ1rO2Q2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQ;QQ;VQ2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ4QQ4QQ2BQ18Q4QO2O<Q2AQ1rQ2ZOBO<f0O4Q;TQ2[Q15Q13Q1vQ13Q1ffXO1O2S;WQ2?O3Q15Q18Q1uQ;WO1S;XQ1iO3S;YQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q;WQ;XQ2BQ18Q;XO2Q2?Q1iQ2BQ18Q1iO2S;ZO<f3O4Q;YQ2[Q15Q13Q1vQ13fXO2S;[Q1aQ7wO1S;\O3Q15Q18Q1uQ;[O1S;]Q7yO3S;^Q2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q;[Q;]Q2BQ18Q;]O2Q;\Q2WQ7wO1Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ7wQ7wQ2BQ18Q7wO2O<O<f>O4Q;^Q2jQ1vQ13fYO2S;_O1Q1SQ1TQ1uQ;_O1S;`O2Q2jQ1vQ13Q6XQ13f?fZO3S;aO2S;bO1Q1SQ1TQ1uQ;bO1O2Q2jf@O1Q1SQ1TQ1uf@O1O2S;cQ2jQ1vQ13Q1ff]O1O2S;dO1Q1SQ1TQ1uQ;dO1S;eO2Q2jQ1vQ13Q7XQ13fBf]O3O2S;fO1S;gQ1SQ1TQ1uQ;fO1O2S;hQ2mQ1TQ4bO2Q2oQ1RQ1VQ1TQ4bO2Q15Q18Q2LQ1TQ4bO2S;iQ4bO3O2Q1RQ1SQ4bQ1TO2Q15Q18Q;iQ1TO3O2O2Q2LQ1TQ1bQ88Q6yO2S;jO2S;kQ18Q2mQ1TQ4cO2Q2oQ1RQ1VQ1TQ4cO2Q15Q18Q2LQ1TQ4cO2S;lQ4cO3O2Q1RQ1SQ4cQ1TO2Q15Q18Q;lQ1TO3O2O2Q2LQ1TQ45O2S;mQ18Q1RQ8<Q:VQ;NfWQ:WQ:YQ1RQ8DQ:ZQ;Nf\Q:[Q:^Q1RQ8IQ:_Q;NfaQ:`Q:aQ3UQ3FO1Q12Q3FO1Q4oQ18O1Q3ZQ18O1Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3dQ18Q1mO2Q3nQ3dQ18Q;MO2S;nO4Q3iO7Q3xQ3}pB2123pB2124pB2125Q;Nf0pB2129pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212@pB212ApB212BpB212Ci2\5cstr3pB212\pB212ZpB212UpB212DpB212EpB212Fi2]8Hcl_len0pB212]pB212GO4pB212HfGfFO>Q15Q19g01R9S;oQ1ffVO1Q1{O2Q3zO3Q;LQ25Q1wfSO1Q9TQ4RQ26Q18Q27fYQ1TQ28fUO1Q1nO4pB0120fRQ21Q2BQ13Q;RO2Q;SeS;pQ;SQ2[Q15Q13f<Q2>Q1aQ5bO1S;qQ2AO2S;rO3S;sQ15Q18Q1uf<O1Q1bQ5cQ1rO2O3S;tQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^f<Q1uf<O1Q2BQ18Q1uf<O1O2S;uQ;rQ1bQ2WQ5bO1S;vQ1rO2Q2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQ;qQ;vQ2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ5bQ5bQ2BQ18Q5bO2O<Q2AQ1rQ2ZOBO<f0O4S;wQ;tQ2[Q15Q13Q1vQ13Q1ffYO1O2S;xQ2?O3Q15Q18Q1uQ;xO1S;yQ1iO3S;zQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q;xQ;yQ2BQ18Q;yO2Q2?Q1iQ;ZO<f4O4S;{Q;zQ2[Q15Q13Q;_Q1aQ7{O1S;|O3Q15Q18Q;`Q7|O3S;}Q2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q;_Q;`Q2BQ18Q;`O2Q;|Q2WQ7{O1Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ7{Q7{Q2BQ18Q7{O2O<O<f?O4S;~Q;}Q2jQ1vQ13fZO2S<0O1S<1Q1SQ1TQ1uQ<0O1S<2O2S<3Q2jQ1vQ13Q6XQ13f@f[O3S<4O2S<5O1S<6Q1SQ1TQ1uQ<5O1O2S<7Q2jfAO1Q1SQ1TQ1ufAO1O2S<8Q2jQ1vQ13Q1ff^O1O2S<9O1S<:Q1SQ1TQ1uQ<9O1S<;O2S<<Q2jQ1vQ13Q7XQ13fCf^O3O2S<=O1S<>Q1SQ1TQ1uQ<=O1O2S<?Q2mQ1TQ;jO2S<@Q2oQ1RQ1VQ1TQ;jO2Q15Q18Q;kQ;jO3O2Q1RQ1SQ;jQ1TO2Q15Q18Q;kQ1TO3O2O2S<AQ2LQ1TQ1bQ;1Q9gO2S<BO2S<CQ18Q2mQ1TQ45O2S<DQ2oQ1RQ1VQ1TQ45O2Q15Q18Q;mQ45O3O2Q1RQ1SQ45Q1TO2Q15Q18Q;mQ1TO3O2O2S<EQ2LQ1TQ58O2S<FQ18Q1RQ9jQ8>Q15Q18Q;3Q1uQ1vQ13Q6XQ13fIfdO3O2S<GO1S<HO3fXQ;5Q;7Q1RQ9pQ8EQ15Q18Q;8Q1uQ1vQ13Q6XQ13fMfhO3O2O1O3f]Q;:Q;=Q1RQ9wQ8KQ15Q18Q;>Q1uQ1vQ13Q6XQ13fQflO3S<IO2O1O3fbQ;@Q;Ap-0p-0Q18Q18Q18Q18Q18Q18Q18Q3EQ3FQ4mQ3EQ3FQ4mQ3UQ3FO1O3O3S<JQ12Q3FO1Q3VQ18Q3Xf1Q3VQ18Q63f3Q3VQ18Q4pf4Q64O4O4O4S<KQ3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3eQ3fQ3kO4Q3iO7S<LQ4uO7S<MQ3aQ3\Q18O1Q3]Q3^Q3^Q3_Q67Q6:O7S<NO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q8^Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q7DQ3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3hQ3lQ3vO4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q6=Q3lQ3tQ18Q3vQ4wO3O4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q4{Q3lQ3vO4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3rQ3pQ3^O1Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3vQ3lQ3hO4Q3iO7O8O8O8O8S<OO8O8O8Q3xQ3}pB2123pB2124pB2125pB0126pB0127pB0128pB012JpB012KpB012OpB012PpB012LpB012Mp-0p-0Q18Q18Q18Q18Q18Q18Q18Q2oQ1RQ1VQ1Tf0O2S<Pf7O2Q1Rf8Q6AO2S<QO2S<RQ15Q18f4f7O3S<SQ15Q18f6Q38O3S<TQ15Q18f4Q30O3Q15Q18f7Q1bQ42Q7JO2O3Q15Q18f9Q9:O3Q7LQ15Q18Q38f8O3pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1126pB1127pB1128pB112JpB112KpB112OpB112PpB112LpB112Mf0Q;HQ15Q18f=Q;BO3f?f=Q1ufUO1Q;IQ;EQ1uQ1vQ13Q6XQ13fUfpO3S<UO2S<VO1S<WQ;Bf>fFfHfRfSfTf6O@pB2129pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212@pB212ApB212BpB212CpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB212GpB212Hf6Q13Q1xQ13f0Q:MO3fDf1g01S\f1f=fXf0O4O2i2^2HxpB012^pB0121Q;pQ;SQ2FQ1yQ21Q21O2S<XQ1SQ;MQ;MO2S<YQ2OQ13Q18Q1yQ1uQ1SQ;OQ21Q;MQ;PQ21Q;MQ;PO<S<ZQ;wQ;tQ;{Q;zQ;~Q;}Q<1Q<3Q<6Q<7Q2jfAO1Q<8Q<:Q<<Q<>Q<?Q<@Q<AQ<CQ18Q<DQ<EQ<FQ18Q1RQ9jQ8>Q<YfXQ;5Q;7Q1RQ9pQ8EQ<Yf]Q;:Q;=Q1RQ9wQ8KQ<YfbQ;@Q;AQ3UQ3FO1Q12Q3FO1Q4oQ18O1Q3ZQ18O1Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q;nQ3nQ;nO4Q3iO7Q3xQ3}pB2123pB2124pB2125Q<Yf0pB2129S<[pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212@pB212ApB212BpB212CpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB212GO4pB212Hf@f?O>Q15Q19Q;oQ9TQ21O2Q3zO3Q;LQ29Q18Q1wfUQ1bf0Q7vO2O2pB0120Q7rQ6sQ2;Q18Q27Q27fZQ1TQ28fVO1O3Q1TQ28fTO1Q1bQ1bQ1TQ2<fTO1O2f0O2O4pB0120fRQ21Q2BQ13Q;rO2Q;seS<\Q;sQ2[Q15Q13f=Q2>Q1aQ6tO1S<]Q2AO2S<^O3S<_Q15Q18Q1uf=O1Q1bQ6uQ1rO2O3S<`Q2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^f=Q1uf=O1Q2BQ18Q1uf=O1O2S<aQ<^Q1bQ2WQ6tO1S<bQ1rO2Q2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQ<]Q<bQ2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ6tQ6tQ2BQ18Q6tO2O<Q2AQ1rQ2ZOBO<f0O4S<cQ<`Q2[Q15Q13Q1vQ13Q1ffZO1O2S<dQ2?O3Q15Q18Q1uQ<dO1S<eQ1iO3S<fQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q<dQ<eQ2BQ18Q<eO2Q2?Q1iQ;ZO<f5O4S<gQ<fQ2[Q15Q13Q<0Q1aQ4[O1S<hO3Q15Q18Q<2Q9_O3S<iQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q<0Q<2Q2BQ18Q<2O2Q<hQ2WQ4[O1Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ4[Q4[Q2BQ18Q4[O2O<S<jO<f@O4S<kQ<iQ2jQ1vQ13f[O2S<lO1S<mQ1SQ1TQ1uQ<lO1S<nO2S<oQ2jQ1vQ13Q6XQ13fAf\O3O2S<pO1S<qQ1SQ1TQ1uQ<pO1O2S<rQ;gQ;hQ2jfCO1Q1SQ1TQ1ufCO1O2S<sQ2jQ1vQ13Q1ff`O1O2S<tO1S<uQ1SQ1TQ1uQ<tO1S<vO2S<wQ2mQ1TQ<BO2S<xQ2oQ1RQ1VQ1TQ<BO2Q15Q18Q<CQ<BO3O2Q1RQ1SQ<BQ1TO2Q15Q18Q<CQ1TO3O2O2S<yQ2LQ1TQ1bQ5jQ1bQ44Q1GQ1JO1O2S<zO2S<{O2S<|Q18Q2mQ1TQ58O2S<}Q2oQ1RQ1VQ1TQ58O2Q15Q18Q<FQ58O3O2Q1RQ5?Q15Q18Q<FQ1TO3O2O2S<~Q2LQ1TQ5lO2S=0Q18Q1RQ:WQ9lQ15Q18Q6SQ1uQ1vQ13Q7XQ13fJfeO3O2S=1O1S=2O3fYQ1SQ1TQ;6O2S=3Q1VQ1FQ1QQ1MQ1LQ7RO2O2S=4Q1]O2S=5Q1RQ:[Q9sQ15Q18Q1bQ:]Q1GQ1JO1O2S=6Q1uQ1vQ13Q7XQ13fNfiO3O2S=7O1S=8O3f^Q1SQ1TQ;<O2S=9Q1VQ1FQ1LQ1MQ1LfoO2S=:O2S=;Q1ZO2S=<Q1RQ:`Q9yQ15Q18Q8zQ1uQ1vQ13Q7XQ13fRfmO3O2S==O1S=>O3fcQ1SQ1TQ:4O2S=?Q1VQ:bQ1ZO2S=@p-0p-0Q18Q18Q18Q18Q18Q18Q18Q<JQ12Q3FO1Q<KQ3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q7;Q4uO7Q<NO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q8^Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q7DQ3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3hQ3lQ3tQ18Q3kQ4vO3S=AO4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q6=Q3lQ3tQ18Q7=Q=AO3O4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q7EQ3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q8bQ3pQ3^O1Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q=AQ3lQ3hO4Q3iO7O8O8O8O8O8O8O8Q3xQ3}pB2123pB2124pB2125pB0126pB0127pB0128pB012JpB012KpB012OpB012PpB012LpB012Mp-0p-0Q18Q18Q18Q18Q18Q18Q18Q2oQ1RQ7Ff7O2Q<QO2Q<SQ<TQ15Q18f4Q51O3Q15Q18f7Q1bQ54Q8jO2O3Q15Q18f9Q38O3Q55Q15Q18Q56f8O3pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1126pB1127pB1128pB112JpB112KpB112OpB112PpB112LpB112Mf0Q1SQ1FQ1LfuO2S=BQ1TO2S=CQ15Q18f=Q=BO3f?f=Q1ufVO1Q1uQ1vQ13fqO2S=DO1S=EQ=BQ1uQ1vQ13Q7XQ13fVfqO3O2O1Q1FQ1LQ1MQ1LfuO2S=FO2S=Gf>fFfHfRfTfUf6O@pB2129pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212@pB212ApB212BpB212CpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB212GpB212Hf6Q13Q1xQ13f0Q9YO3fEf1g01U1f1f>fYf0O4O2pB012^pB0121Q<\Q;sQ2FQ<XQ<YQ<ZQ<cQ<`Q<gQ<fQ<kQ<iQ<mQ<oQ<qQ<rQ2jfBO1Q1SQ1TQ1ufBO1O2Q2jQ1vQ13Q1ff_O1O2S=HO1Q1SQ1TQ1uQ=HO1S=IO2Q2jQ1vQ13Q7XQ13fDf_O3O2S=JO1Q1SQ1TQ1uQ=JO1O2Q<xQ<yQ<|Q18Q<}Q<~Q=0Q18Q1RQ:WQ9lQ<YfYQ=3Q=5Q1RQ:[Q9sQ<Yf^Q=9Q=<Q1RQ:`Q9yQ<YfcQ=?Q=@Q<[pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212@pB212ApB212BpB212CpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB212GO4pB212Hf?f>O>Q15Q19Q;oQ7rQ21O2Q3zO3Q47Q1;Q1DQ1:Q1EQ18Q12Q19O1Q6tQ1CQ36O1S=KO4O2Q1;Q15Q16Q17Q17Q12Q13O1Q12Q13O1O2S=LQ12Q19O1O2S=MO1S=NQ16Q1:Q=Nf0Q17Q18Q12Q19O1Q=Nf0Q16Q1:Q=NQ1<Q1Bf0O2Q17Q18Q12Q19O1Q=Nf0Q16Q1:Q=NQ1<Q1Af0O2S=OQ17Q18Q12Q19O1Q=Nf0Q16Q1^Q=Ng01VES=PQ2>Q1af1O1Q1AO2f0O2S=QQ17Q12Q13O1Q12Q19O1Q=Nf0Q19Q=NQ;of1Q1{O2S=RQ16Q1^Q=NQ1pf1Q2>Q2>Q1af:O1Q2AO2Q2>Q1af7O1Q1=Q1>O1O2S=SO2f0O3Q17Q12Q13O1Q12Q19O1Q=Nf0Q19Q=Ng01WoS=TQ;oQ6XQ13Q2>Q1af=O1Q2AO2S=Uf1O3S=VQ21O2Q;oQ7XQ13Q=Uf1O3S=WQ21O2O2Q1DQ=MQ1EQ=LQ12Q19O1Q1EQ12Q13O1Q12Q13O1Q=VQ=WO4f0O4O2Q3pQ=MO1S=Xn0100000020100i2_1pi2`2lsi2a2r5n200112_00012112`12aQ=Xn10112100021112_00Q=Xn0100000020100i2b2cli2c2r4n200112_00012112b12cQ=Xn10112100021112_00i2d5hcleni2e2r3n200112_00012112d12eQ=Xn10112100021112_00i2f5hdisti2g2r2n200112_00012112f12gQ=Xn10112100021112_00i2h4hliti2i2r1n200112_00012112h12iQ=Xn10112100021112_00Q1DQ=MQ1EQ=LQ12Q19O1Q1EQ12Q13O1Q12Q13O1Q6XQ13f>fYO3Q:PO4Q1CQ1sfVO1O1O4O2S=YO3i2j1opB012jQ47Q1;Q1DQ1:Q1EQ18Q12Q19O1Q37Q1CQ4TO1S=ZO4O2Q1;Q15Q=NQ16Q1:Q=Nf0Q17Q18Q12Q19O1Q=Nf0Q16Q1:Q=NQ=OQ17Q18Q12Q19O1Q=Nf0Q16Q1^Q=NQ=QQ17Q12Q13O1Q12Q19O1Q=Nf0Q19Q=NQ=RQ16Q1^Q=NQ1pf1Q2>Q2>Q1aQ58O1Q2AO2S=[Q=SO2f0O3Q17Q12Q13O1Q12Q19O1Q=Nf0Q19Q=NQ=TQ;oQ6XQ13Q2>Q1aQ6OO1S=\Q2AO2S=]f1O3S=^Q21O2Q;oQ7XQ13Q=]f1O3S=_Q21O2O2Q1DQ=MQ1EQ=LQ12Q19O1Q1EQ12Q13O1Q12Q13O1Q=^Q=_O4f0O4O2Q=Xn0100000020100n200112_00012112`12aQ=Xn10112100021112_00Q=Xn0100000020100n200112_00012112b12cQ=Xn10112100021112_00n200112_00012112d12eQ=Xn10112100021112_00n200112_00012112f12gQ=Xn10112100021112_00Q=YO3pB012jQ47Q1;Q1DQ1:Q1EQ18Q12Q19O1Q4UQ1CQ1MQ1QQ4TO2O1S=`O4O2Q1;Q15Q=NQ16Q1:Q=Nf0Q17Q18Q12Q19O1Q=Nf0Q16Q1^Q=NQ=QQ17Q12Q13O1Q12Q19O1Q=Nf0Q19Q=NQ=RQ16Q1^Q=NQ1pf1Q2>Q2>Q1aQ3DO1S=aQ2AO2S=bQ2>Q1aQ5iO1Q1=Q1>O1O2O2f0O3Q17Q12Q13O1Q12Q19O1Q=Nf0Q19Q=NQ=TQ;oQ6XQ13Q=[f1O3S=cQ21O2Q;oQ7XQ13Q=[f1O3S=dQ21O2O2Q1DQ=MQ1EQ=LQ12Q19O1Q1EQ12Q13O1Q12Q13O1Q=cQ=dO4f0O4O2Q=Xn0100000020100n200112_00012112`12aQ=Xn10112100021112_00Q=Xn0100000020100n200112_00012112b12cQ=Xn10112100021112_00n200112_00012112d12eQ=Xn10112100021112_00Q=YO3pB012jQ2BQ13Q<^O2Q<_eQ<_Q2FQ15Q13Q1aQ1bQ1FQ1QQ1MQ1LQ4WO2S=eO2S=fQ1QO2S=gO1S=hQ2>Q1aQ=fO1S=iQ1AO2S=jO3Q15Q18Q2LQ1TQ=gO2S=kQ1bQ2LQ1TQ=fO2S=lQ1QO2S=mO3Q2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q=hQ=kQ2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ=gQ=gQ2BQ18Q=gO2O<Q=jQ=mQ2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQ=iQ=lQ2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ=fQ=fQ2BQ18Q=fO2O<Q1AQ1QQ2BQ18Q1QO2OBO<Q2[Q15Q13f>Q2>Q1aQ39O1S=nQ2AO2S=oO3S=pQ15Q18Q1uf>O1Q1bQ6vQ1rO2O3S=qQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^f>Q1uf>O1Q2BQ18Q1uf>O1O2Q=oQ1bQ2WQ39O1S=rQ1rO2Q2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQ=nQ=rQ2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ39Q39Q2BQ18Q39O2O<Q2AQ1rQ2ZOBO<f0O4Q=qQ2[Q15Q13Q1vQ13Q1ff[O1O2S=sQ2?O3Q15Q18Q1uQ=sO1S=tQ1iO3S=uQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q=sQ=tQ2BQ18Q=tO2Q2?Q1iQ;ZO<f6O4Q=uQ2[Q15Q13Q<lQ1aQ:SO1S=vO3Q15Q18Q<nQ:TO3S=wQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q<lQ<nQ2BQ18Q<nO2Q=vQ2WQ:SO1Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ:SQ:SQ2BQ18Q:SO2O<O<fAO4Q=wQ2jQ1vQ13f\O2S=xO1Q1SQ1TQ1uQ=xO1S=yO2Q2jQ1vQ13Q6XQ13fBf]O3O2S=zO1Q1SQ1TQ1uQ=zO1O2Q2jfCO1Q<sQ<uQ<wQ2jQ1vQ13Q7XQ13fEf`O3S={O2S=|O1Q1SQ1TQ1uQ=|O1S=}O2Q2mQ1TQ9hO2Q2oQ1RQ1VQ1TQ9hO2Q15Q18Q2LQ1TQ9hO2S=~Q9hO3O2Q1RQ1SQ9hQ1TO2Q15Q18Q=~Q1TO3O2O2Q2LQ1TQ8;O2Q18Q2mQ1TQ1bQ8=Q1QO2S>0O2Q2oQ1RQ1VQ1TQ>0O2Q15Q18Q2LQ1TQ>0O2S>1Q>0O3O2Q1RQ1SQ>0Q1TO2Q15Q18Q>1Q1TO3O2O2Q2LQ1TQ1bQ9kQ1QO2O2Q18Q2mQ1TQ6TO2S>2Q2oQ1RQ6VQ15Q18Q2LQ1TQ6TO2S>3Q6TO3O2Q1RQ6UQ15Q18Q>3Q1TO3O2O2S>4Q2LQ1TQ1bQ9nQ1bQ8CQ1GQ1JO1O2S>5O2S>6O2S>7Q18Q2mQ1TQ7PO2S>8Q2oQ1RQ1VQ1TQ7PO2Q15Q18Q2LQ1TQ7PO2S>9Q7PO3O2Q1RQ7WQ15Q18Q>9Q1TO3O2O2S>:Q2LQ1TQ8FO2S>;Q18Q1RQ1SQ1TQ1FQ1QQ1MQ1LQ:\O2O2S><O2S>=Q1VQ><Q1]O2S>>Q15Q18f5Q1bf7Q1QO2O3f^Q1SQ1TQ1FQ1QQ1MQ1LQ=:O2O2S>?O2S>@Q1VQ1FQ1QQ1MQ1LQ1MQ1LfpO2S>AO2O2Q1]O2S>BQ1RQ1SQ1TQ8yO2S>CQ1VQ8yQ1ZO2S>DQ15Q18f9Q1bf;Q1QO2O3fcQ1SQ1TQ:eO2S>EQ1VQ;EQ1ZO2S>FQ1RQ1SQ1TQ=BO2S>GQ1VQ=BQ1ZO2S>HQ15Q18f=Q1bf?Q1QO2O3fhQ1SQ1TQ1FQ1LfwO2S>IO2S>JQ1VQ1FQ1LfxO2S>KQ1ZO2S>Lp-0p-0p-0p-0p-0Q18Q18Q18Q18Q18Q18Q18Q18Q18Q3EQ3FQ3GQ3HQ18Q5sQ3HQ18Q5tQ3PO3O3Q3RO2S>MQ3EQ3FQ3GQ3HQ18Q5pQ3HQ18Q76Q3PO3O3S>NQ3RO2S>OQ3EQ3FQ3GQ3HQ18Q5nQ>NO3Q3RO2S>PQ3EQ3FQ3GQ3HQ18Q5oQ3HQ18Q5tQ5vO3O3Q3RO2S>QQ3EQ3FQ>QQ3EQ3FQ>PQ3EQ3FQ>OQ3EQ3FQ>MQ3UQ3FO1O3O3O3O3O3O3O3O3Q12Q3FO1Q3VQ18Q3VQ18Q3VQ18Q62f4Q64O4f2Q4oQ18O1O4f1Q3VQ18Q3VQ18Q3VQ18Q3WQ18f9O2f9Q4oQ18O1O4S>Rf5Q4oQ18O1O4f3Q3VQ18Q4oQ18O1f9Q8SO4O4O4Q3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q7;Q69O7S>SQ3aQ3\Q18O1Q3]Q3^Q3^Q3_Q6;Q8\O7S>TO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q8[Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3kQ3lQ3tQ18Q3gQ18Q1KO2S>UQ3dQ18Q1QO2S>VO3S>WO4Q3iO7O7Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q>WQ3nQ3eO4Q3iO7Q4rQ3\Q18O1Q3]Q3^Q3^Q3_f>O6S>XO7O7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q4rQ3\Q18O1Q3]Q3^Q3^Q3_f?O6S>YQ3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3hQ3lQ>UO4Q3iO7O7Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q>UQ3nQ3eO4Q3iO7S>ZQ3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3hQ3lQ3eO4Q3iO7S>[O7O7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q96Q3lQ3gQ18Q1HQ1WO1O2S>\O4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q4sQ3lQ3tQ18Q8WQ3uO3S>]O4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q97Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q4sQ3lQ7=O4Q3iO7S>^Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3eQ3nQ>UO4Q3iO7S>_Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q8cQ3pQ3^O1Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3kQ3lQ3tQ18Q3hQ>VO3O4Q3iO7O8O8O8O8O8O8O8O8O8Q3xQ3}pB2123pB2124pB2125pB0126pB0127pB0128pB012JpB012KpB012OpB012PpB012Wi2k4__x9pB012kpB012LpB012MpB012NpB012Qi2l4__p5pB012lp-0p-0p-0p-0p-0Q18Q18Q18Q18Q18Q18Q18Q18Q18Q2oQ1RQ7Ff9O2Q6FO2S>`Q2oQ1Rf<Q15Q18f1Q1bf5Q1QO2S>aO3O2Q1RQ1SQ>aQ1TO2f=O2O2Q2oQ1Rf?Q15Q18f3f6O3O2Q1RQ1Sf6Q1TO2S>bQ15Q18f3Q1TO3S>cO2O2Q15Q18f8f;O3Q15Q18f:Q3@O3Q15Q18f:Q9>O3Q:1Q1SQ1Tf;O2S>dQ>dQ15Q18f9Q1bf:Q1QO2O3pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1126pB1127pB1128pB112JpB112KpB112OpB112PpB112WpB112kpB112LpB112MpB112NpB112QpB112lf0Q1VQ1TQ1FQ1QQ1MQ1LQ1MQ1LfzO2S>eO2O2S>fO2Q15Q18fAQ1TO3S>gQ1VQ1TQ1bQ>fQ1QO2O2Q1SQ1FQ1LfzO2S>hQ1TO2Q15Q18f=Q>hO3f?f=Q1uf[O1Q1uQ1vQ13fvO2S>iO1S>jQ>fQ1FQ1LQ>eO2S>kQ>hfCfAf>fBfDfJfLfYfZf:f6OGpB2129pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000i2m3z23pB212mi2n3H23pB212npB212RpB212SpB212@pB212ApB212BpB212CpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB212GO4pB212HQ15Q13Q1aQ1bQ4UQ1QO2O1Q2>Q1aQ4UO1Q1AO2S>lO3g01XMS>mQ13Q=hQ13Q15Q=NQ16Q1^Q=NQ16Q1^Q1_Q1`f0Q1CQ1MQ1QQ5dO2O1O2Q17Q12Q13O1Q12Q19O1Q1_f0Q1DQ1^Q1EQ12Q13O1Q12Q19O1Q1ff1O1f0O4O2i2o4valsi2p1rn200112_00012012o12pS>nQ3pQ1^O1S>on10112100021012_00Q17Q12Q13O1Q12Q19O1Q=Nf0Q19Q=NQ=RQ16Q1^Q=NQ1pf1Q2>Q2>Q1aQ3AO1S>pQ2AO2S>qQ2>Q1aQ9cO1Q1=Q1>O1O2O2f0O3Q17Q12Q13O1Q12Q19O1Q=Nf0Q19Q=NQ=TQ;oQ6XQ13Q2>Q1aQ4cO1S>rQ2AO2S>sf1O3S>tQ21O2Q;oQ7XQ13Q>sf1O3S>uQ21O2O2Q1DQ=MQ1EQ=LQ12Q19O1Q1EQ12Q13O1Q12Q13O1Q>tQ>uO4f0O4O2Q=Xn0100000020100n200112_00012112`12aQ=Xn10112100021112_00Q=Xn0100000020100n200112_00012112b12cS>vQ=Xn10112100021112_00Q1DQ=MQ1EQ=LQ12Q19O1Q1EQ12Q13O1Q12Q13O1Q;aQ:zO4Q1CQ1sfWO1O1S>wO4O2S>xO3pB012IQ47Q1_Q1DQ1^Q1EQ12Q13O1Q12Q19O1fZQ1Cf\O1O4O2Q1_Q15Q=NQ16Q1^Q=NQ16Q1^Q1_f0Q>nQ>on10112100021012_00Q>vQ=Xn10112100021112_00Q>xO3pB012jQ47Q19Q3zQ19Q15Q=NQ19Q=Nf0Q16Q1^Q=NQ1pQ1ff[O1Q2>Q2>Q1aQ4YO1S>yQ2AO2S>zQ2>Q1aQ3<O1S>{Q1=Q1>O1O2S>|O2S>}Q1Cf]O1O3Q17Q12Q13O1Q12Q19O1Q=Nf0Q19Q=NQ=TQ;oQ6XQ13Q>qf1O3S>~Q21O2Q;oQ7XQ13Q>qf1O3S?0Q21O2O2Q1DQ=MQ1EQ=LQ12Q19O1Q1EQ12Q13O1Q12Q13O1Q>~Q?0O4f0O4O2Q=Xn0100000020100n200112_00012112`12aQ=Xn10112100021112_00Q=Xn0100000020100Q>xO3i2q1bpB012qQ2BQ13Q=oO2S?1Q=peQ=pQ2FQ15Q13Q<hQ>}O3Q15Q18Q9_Q1bQ1bQ7~Q1rO2S?2Q1bQ2LQ1TQ3<O2S?3Q1GQ1JO1O2S?4O2S?5O3Q2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q<hQ9_Q<jQ>}Q?5Q2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQ>zQ?2Q2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQ>yQ7~Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ4YQ4YQ2BQ18Q4YO2O<S?6Q2AQ1rQ2ZOBS?7Q>|Q?4Q2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQ>{Q?3Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ3<Q3<Q2BQ18Q3<O2O<Q1=Q1>O1Q1GQ1JO1Q2BQ18Q1GQ1JO1O2S?8OBOBO<Q2[Q15Q13f?Q>zO3S?9Q15Q18Q1uf?O1Q?2O3S?:Q2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^f?Q1uf?O1Q2BQ18Q1uf?O1O2S?;Q>zQ1bQ2WQ4YO1S?<Q1rO2Q2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQ>yQ?<Q?6Q2AQ1rQ2ZOBO<f0O4Q?:Q2[Q15Q13Q1vQ13Q1ff\O1O2S?=Q2?O3Q15Q18Q1uQ?=O1S?>Q1iO3S??Q2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q?=Q?>Q2BQ18Q?>O2Q2?Q1iQ;ZO<f7O4S?@Q??Q2[Q15Q13Q=xQ1aQ:}O1S?AO3S?BQ15Q18Q=yQ:~O3S?CQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q=xQ=yQ2BQ18Q=yO2S?DQ?AQ2WQ:}O1Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ:}Q:}Q2BQ18Q:}O2O<S?EO<fBO4Q?CQ2jQ1vQ13f]O2S?FO1S?GQ1SQ1TQ1uQ?FO1S?HO2S?IQ2jQ1vQ13Q6XQ13fCf^O3O2S?JO1S?KQ1SQ1TQ1uQ?JO1O2S?LQ2jfDO1Q1SQ1TQ1ufDO1O2S?MQ2jQ1vQ13Q1ffaO1O2S?NO1S?OQ1SQ1TQ1uQ?NO1S?PO2S?QQ2jQ1vQ13Q7XQ13fFfaO3O2S?RO1S?SQ1SQ1TQ1uQ?RO1O2S?TQ2mQ1TQ5;O2Q2oQ1RQ1VQ1TQ5;O2Q15Q18Q2LQ1TQ5;O2S?UQ5;O3O2Q1RQ1SQ5;Q1TO2Q15Q18Q?UQ1TO3O2O2Q2LQ1TQ71O2Q18Q2mQ1TQ73O2S?VQ2oQ1RQ1VQ1TQ73O2Q15Q18Q2LQ1TQ73O2S?WQ73O3O2Q1RQ1SQ73Q1TO2Q15Q18Q?WQ1TO3O2O2S?XQ2LQ1TQ6OO2S?YQ18Q2mQ1TQ>6O2S?ZQ2oQ1RQ1VQ1TQ>6O2Q15Q18Q>7Q>6O3O2Q1RQ1SQ>6Q1TO2Q15Q18Q>7Q1TO3O2O2S?[Q2LQ1TQ7TO2S?\Q18Q1RQ1SQ1TQ1FQ1QQ1MQ1LQ9qO2O2S?]O2S?^Q1VQ?]Q1]O2S?_Q15Q18f1Q1bQ30Q1bf5Q1GQ1JO1O2O2O3f]Q1SQ1TQ1FQ1QQ1MQ1LQ;;O2O2S?`O2S?aQ1VQ>?Q1]O2S?bQ1RQ1SQ1TQ1FQ1LQ>AO2S?cO2S?dQ1VQ?cQ1ZO2S?eQ15Q18f5Q:0O3fbQ1SQ1TQ:6O2S?fQ1VQ:eQ1ZO2S?gQ1RQ1SQ1TQ;BO2S?hQ1VQ;BQ1ZO2S?iQ15Q18f9Q1bQ3@Q1bf=Q1GQ1JO1O2O2O3fgQ1SQ1TQ1FQ1LfvO2S?jO2S?kQ1VQ>IQ1ZO2S?lp-0p-0p-0Q18Q18Q18Q18Q18Q18Q18Q3EQ3FQ3GQ3HQ18Q5nQ3HQ18Q5sQ3HQ18Q4fQ3PO3S?mO3S?nO3S?oQ3RO2S?pQ3EQ3FQ3GQ3HQ18Q5nQ3HQ18Q5sQ5qO3O3Q3RO2S?qQ3EQ3FQ?qQ3EQ3FQ?qQ3EQ3FQ3GQ3HQ18Q5}Q3HQ18Q5nQ3HQ18Q5tQ3HQ18Q4iQ3OO3O3O3O3Q3RO2S?rQ3EQ3FQ?rQ3EQ3FQ3GQ3HQ18Q5}Q3HQ18Q5nQ60O3O3Q3RO2Q3EQ3FQ3GQ3HQ18Q5}Q?oO3Q3RO2Q3EQ3FQ3GQ3HQ18Q5}Q3HQ18Q5sQ3HQ18Q5tQ?mO3O3O3Q3RO2Q3EQ3FQ3GQ3HQ18Q8LQ3HQ18Q5pQ78O3O3Q3RO2Q3EQ3FQ3GQ3HQ18Q8LQ3HQ18Q5pQ3HQ18Q4eQ3PO3O3O3Q3RO2Q3EQ3FQ3GQ3HQ18Q5}Q?nO3Q3RO2Q3EQ3FQ3GQ3HQ18Q5nQ3HQ18Q4fQ3HQ18Q3JQ5yO3O3S?sO3Q3RO2Q3EQ3FQ3GQ3HQ18Q5oQ3HQ18Q4eQ3HQ18Q4lQ5vO3O3O3Q3RO2Q3EQ3FQ3GQ3HQ18Q5oQ3HQ18Q4eQ3HQ18Q4lQ4hO3O3O3Q3RO2Q3EQ3FQ3GQ3HQ18Q5nQ3HQ18Q5tQ?sO3O3Q3RO2Q3UQ3FO1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q12Q3FO1Q3VQ18Q3VQ18Q4qf2Q4oQ18O1O4f1Q3VQ18Q3VQ18Q62f5Q64O4f3Q4oQ18O1O4O4Q3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q4uQ3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3kQ3lQ3tQ18Q3tQ18Q8XQ3uO3S?tQ3tQ18Q>UQ4vO3O3S?uO4Q3iO7O7Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q67Q3oO7O7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3eQ3fQ8XO4Q3iO7Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3hQ3lQ8XO4Q3iO7O7Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q69Q>[O7O7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3eQ3fQ>UO4Q3iO7Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3qQ3lQ>UO4Q3iO7O7Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q>ZQ3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3qQ3lQ3eO4Q3iO7O7O7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3gQ18Q1gO2S?vQ3lQ3kO4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q68Q3lQ3wO4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q?vQ3lQ?uO4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q68Q3lQ?tO4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q>_Q3pQ3^O1Q4yO8O8O8O8O8O8O8O8Q3xQ3}pB2123pB2124pB2125pB0126pB0127pB0128pB012JpB012KpB012OpB012PpB012LpB012MpB012Np-0p-0p-0Q18Q18Q18Q18Q18Q18Q18Q2oQ1Rf7Q15Q18f0Q8kO3O2Q1Rf8Q40O2O2Q2oQ1RQ1VQ1Tf4O2S?wQ15Q18f2f4O3O2Q1Rf:Q7IO2O2Q2oQ1RQ1VQ1Tf6O2Q15Q18f4f6O3O2Q1RQ>bQ4~O2O2Q15Q18f8f3O3Q15Q18f:Q9:O3Q8qQ8rQ>dQ15Q18f8Q1bQ6JQ1bf:Q1GQ1JO1O2O2S?xO3S?ypB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1126pB1127pB1128pB112JpB112KpB112OpB112PpB112LpB112MpB112Nf0Q1SQ1FQ1LfyO2S?zQ1TO2Q1SQ1bQ1bQ?zQ1rO2S?{Q1bQ1FQ1LQ1MQ1LfyO2S?|O2S?}Q1GQ1JO1O2O2S?~Q1TO2Q1VQ1TQ?~O2Q1ufZO1Q1uQ1vQ13fuO2S@0O1S@1Q?}Q?zfAf?f=f>f@fBfHfJfXfYf6OBpB2129pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212RpB212SpB212@pB212ApB212BpB212CpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB212GO4pB212HQ15Q13Q;|Q2>Q=oQ2>Q1aQ4XO1Q1=Q1>O1O2O2S@2O3Q>mQ13Q<hQ13Q15Q=NQ16Q1^Q=NQ1pQ1ff\O1f0Q1Cf^O1O3Q17Q12Q13O1Q12Q19O1Q=Nf0Q19Q=NQ=TQ;oQ6XQ13Q2>Q1aQ3CO1S@3Q2AO2S@4f1O3S@5Q21O2Q;oQ7XQ13Q@4f1O3S@6Q21O2O2Q1DQ=MQ1EQ=LQ12Q19O1Q1EQ12Q13O1Q12Q13O1Q@5Q@6O4f0O4O2Q=Xn0100000020100n200112_00012112`12aS@7Q=Xn10112100021112_00Q1DQ=MQ1EQ=LQ12Q19O1Q1EQ12Q13O1Q12Q13O1Q<4Q7XQ13f@f[O3S@8O4Q1CQ1sfXO1O1O4O2S@9O3pB012IQ47Q1_Q1DQ1^Q1EQ12Q13O1Q12Q19O1fZQ>wO4O2Q1_Q15Q=NQ16Q1^Q=Nf0Q@7Q=Xn10112100021112_00Q@9O3pB012jQ47Q19Q3zQ19Q15Q=NQ19Q=NQ=Tf0Q;oQ@8Q21O2O2Q@9Q=Xn0100000020000Q@9O3pB012qQ47Q19Q3zQ19Q15Q=NQ19Q=NQ=TQ3zf0O2Q@9Q=Xn0100000020000Q@9O3pB012qQ2BQ=NQ>xO2Q15Q=NQ>xQ>xO3eQ15Q=NQ19Q=NQ=TQ3zQ3zO2Q>xQ=Xn0100000020000Q>xO3eQ;oQ:zQ21O2f2O6Q;oQ;aQ21O2f3O6Q15Q=NQ19Q=NQ=TQ;oQ6XQ13Q>zfZO3S@:Q21O2Q;oQ7XQ13Q>zfZO3S@;Q21O2O2Q1DQ=MQ1EQ=LQ12Q19O1Q1EQ12Q13O1Q12Q13O1Q@:Q@;O4Q>wO4O2Q=Xn0100000020100Q>xO3S@<eQ@<eQ1pQ1ff[O1Q<hQ1Cf]O1O3fJO6Q>}f0O6pB212?Q15Q=NQ16Q1^Q=NQ1pQ1ffZO1Q@2Q1Cf\O1O3Q17Q12Q13O1Q12Q19O1Q=Nf0Q19Q=NQ=TQ;oQ6XQ13Q2>Q1aQ3?O1S@=Q2AO2S@>f1O3S@?Q21O2Q;oQ7XQ13Q@>f1O3S@@Q21O2O2Q1DQ=MQ1EQ=LQ12Q19O1Q1EQ12Q13O1Q12Q13O1Q@?Q@@O4f0O4O2Q=Xn0100000020100n200112_00012112`12aQ=Xn10112100021112_00S@AQ=YO3eQ;oQ1ffZO1Q1{O2S@Bf3O6Q15Q=NQ19Q=NQ@BQ@AQ=Xn0100000020100Q=YO3eQ1`Q=hQ1CQ1MQ1QQ=eO2O1O2fMO6Q=jf0O6pB212?Q15Q=NQ16Q1^Q=NQ=PQ>lQ=`O2Q17Q12Q13O1Q12Q19O1Q=Nf0Q19Q=NQ=RQ16Q1^Q=NQ1pf1Q2>Q2>Q1aQ81O1S@CQ2AO2S@DQ2>Q1aQ3>O1Q1=Q1>O1O2O2f0O3Q@7Q=Xn10112100021112_00Q=Xn0100000020100n200112_00012112b12cQ=Xn10112100021112_00Q1DQ=MQ1EQ=LQ12Q19O1Q1EQ12Q13O1Q12Q13O1Q:xQ9YO4Q1CQ1sfUO1O1O4O2S@EO3S@FeQ@FeQ1<Q1AQ=ZO2S@GfPO6Q15Q=NQ16Q1:Q=NQ@GQ17Q18Q12Q19O1Q=Nf0Q16Q1^Q=NQ=QQ17Q12Q13O1Q12Q19O1Q=Nf0Q19Q=NQ=RQ16Q1^Q=NQ1pf1Q2>Q@4Q2>Q1aQ4aO1Q1=Q1>O1O2O2f0O3Q17Q12Q13O1Q12Q19O1Q=Nf0Q19Q=NQ=TQ;oQ6XQ13Q2>Q1aQ45O1S@HQ2AO2S@If1O3S@JQ21O2Q;oQ7XQ13Q@If1O3S@KQ21O2O2Q1DQ=MQ1EQ=LQ12Q19O1Q1EQ12Q13O1Q12Q13O1Q@JQ@KO4f0O4O2Q=Xn0100000020100n200112_00012112`12aQ=Xn10112100021112_00Q=Xn0100000020100n200112_00012112b12cQ=Xn10112100021112_00n200112_00012112d12eQ=Xn10112100021112_00Q@EO3eQ1<Q1BQ=KO2S@LfQO6Q15Q=NQ16Q1:Q=NQ@LQ17Q18Q12Q19O1Q=Nf0Q16Q1:Q=NQ=OQ17Q18Q12Q19O1Q=Nf0Q16Q1^Q=NQ=QQ17Q12Q13O1Q12Q19O1Q=Nf0Q19Q=NQ=RQ16Q1^Q=NQ1pf1Q2>Q@IQ=SO2f0O3Q17Q12Q13O1Q12Q19O1Q=Nf0Q19Q=NQ=TQ;oQ6XQ13Q2>Q1aQ73O1Q2AO2S@Mf1O3S@NQ21O2Q;oQ7XQ13Q@Mf1O3S@OQ21O2O2Q1DQ=MQ1EQ=LQ12Q19O1Q1EQ12Q13O1Q12Q13O1Q@NQ@OO4f0O4O2Q=Xn0100000020100n200112_00012112`12aQ=Xn10112100021112_00Q=Xn0100000020100n200112_00012112b12cQ=Xn10112100021112_00n200112_00012112d12eQ=Xn10112100021112_00n200112_00012112f12gQ=Xn10112100021112_00Q@EO3eQ1<Q1BQ1Cf]O1O2fRO6Q15Q=Ng01XiS@PQ1Cf]O1O1Q@EO3S@QeQ@QQ>mQ16Q14O1Q1jQ25Q1wfVO1Q3:Q26Q18Q27f\Q1TQ28fXO1Q1nO4pB0120S@RO5Q16Q14O1Q15Q16Q14O1f0Q1DQ14fVO2O3pB012jS@SfCQ1jQ25Q1efYO1Q3:Q26Q@RO5S@Tg01ZYS@UQ25Q1wfVO1Q1efYO1Q3:Q26Q@RQ?1Q=pQ2[Q?9Q?:Q2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^f?Q1uf?O1Q?;Q>zQ?2Q?7O<f0O4Q?:Q?@Q??Q2[Q?BQ?CQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q=xQ=yQ?DQ?AQ:~Q?EO<fBO4Q?CQ?GQ?IQ?KQ?LQ2jfDO1Q?MQ?OQ?QQ?SQ?TQ2mQ1TQ5=O2Q2oQ1RQ5>Q15Q18Q2LQ1TQ5=O2S@VQ5=O3O2Q1RQ1SQ5=Q1TO2Q15Q18Q@VQ1TO3O2O2Q2LQ1TQ1bQ1bQ5lQ1rO2S@WQ72O2S@XO2S@YQ18Q?VQ?XQ?YQ18Q1RQ=3Q;7Q1VQ1TQ7QO2f[Q1RQ:[Q9sQ1VQ1TQ1bQ9tQ1rO2S@ZO2S@[f^Q1RQ8IQ:_Q1VQ1TQ1bQ8JQ1rO2S@\O2faQ18Q3UQ3FO1Q12Q3FO1Q:?Q3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q8bQ3pQ3^O1Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3eQ3fQ3vO4Q3iO7O8S@]Q3xQ99pB2123pB2124pB2125pB0126Q18Q7ZQ1VQ1TQ1bf1Q1rO2S@^O2pB1000pB1126S@_f0Q8wf2O2pB2129n2001000000121000000n2001000000121000000n2001000000121000000pB212@pB212ApB212BpB212CpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB212GpB212Hf7O8O6Q15Q16Q14O1Q@TQ1DQ14fUO2S@`O3Q>mQ16Q14O1Q1jQ29Q18Q1wfXQ1bf0Q:RO2S@aO2pB0120S@bQ4ZQ2;Q18Q27Q27f]Q1TQ28fYO1O3Q1TQ28fWO1Q1bQ1bQ1TQ2<fWO1O2f0O2O4pB0120S@cO5Q@SfBQ1jQ29Q18Q1ef[Q@aO2pB0120S@dQ4ZQ2;Q@cO5S@eQ@UQ29Q@bQ@dQ4ZQ2;Q@cQ2BQ13Q>zO2Q?9Q2[Q15Q13f@Q@DO3S@fQ15Q18Q1uf@O1Q1bQ82Q1rO2S@gO3S@hQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^f@Q1uf@O1Q2BQ18Q1uf@O1O2Q@DQ@gQ2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQ@CQ82Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ81Q81Q2BQ18Q81O2O<Q2AQ1rQ2ZOBO<f0O4Q@hQ2[Q15Q13Q;dQ2?O3Q15Q18Q;eQ1iO3S@iQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q;dQ;eQ2BQ18Q;eO2Q2?Q1iQ;ZO<f8O4Q@iQ2[Q15Q13Q?FQ1aQ1bQ3BQ9dO2S@jO1S@kO3Q15Q18Q?HQ2LQ1TQ@jO2S@lO3S@mQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q?FQ?HQ2BQ18Q?HO2Q@kQ@lQ2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ@jQ@jQ2BQ18Q@jO2O<O<fCO4Q@mQ2jQ1vQ13f^O2S@nO1Q1SQ1TQ1uQ@nO1S@oO2Q2jQ1vQ13Q6XQ13fDf_O3O2S@pO1Q1SQ1TQ1uQ@pO1O2Q2jfEO1Q1SQ1TQ1ufEO1O2S@qQ2jQ1vQ13Q1ffbO1O2S@rO1Q1SQ1TQ1uQ@rO1O2Q2jQ1vQ13Q7XQ13fGfbO3O2S@sO1Q1SQ1TQ1uQ@sO1O2Q2mQ1TQ@XO2Q2oQ1RQ1VQ1TQ@XO2Q15Q18Q@YQ@XO3O2Q1RQ1SQ@XQ1TO2Q15Q18Q@YQ1TO3O2O2Q2LQ1TQ1bQ;3Q1bQ8@Q1GQ1JO1O2O2S@tO2S@uQ18Q2mQ1TQ6OO2Q2oQ1RQ1VQ1TQ6OO2Q15Q18Q?YQ6OO3O2Q1RQ6WQ15Q18Q?YQ1TO3O2O2Q2LQ1TQ9mO2S@vQ18Q1RQ1SQ1TQ=4O2Q=5Q1VQ1TQ1bQ9rQ1GQ1JO1O2S@wO2f\Q1RQ;:Q:^Q1VQ1TQ1bQ;<Q1GQ1JO1O2S@xO2S@yf_Q1RQ9wQ8KQ1VQ1TQ1bQ?cQ1GQ1JO1O2S@zO2fbQ18Q3UQ3FO1Q12Q3FO1Q:?Q3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q8bQ3pQ3^O1Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3eQ3fQ=AO4Q3iO7O8S@{Q3xQ99pB2123pB2124pB2125pB0126Q18Q7ZQ1VQ1TQ1bf1Q1GQ1JO1O2S@|O2pB1000pB1126S@}f0Q:6f4O2pB2129n2001000000121000000n2001000000121000000n2001000000121000000pB212@pB212ApB212BpB212CpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB212GpB212Hf7O8O6Q15Q16Q14O1Q@eQ@`O3g01\ES@~Q1VQ1TQ:RO2Q1RQ18Q1RQ7ZQ1Vf0Q84O2O2SA0Q1RQ1SQ1TQ1ef]f1O2SA1O2Q1SQA1g01\`SA2O2O2SA3pB1000pB1120SA4Q1RQ1RQ1SQ1GQ1JO1Q26O2SA5Q1SQ26QA2O2O2SA6Q2oQ1RQ15Q18Q25Q1kO3Q1SQ:RQ1iO2O2SA7Q2oQ1RQ15Q18Q25Q25O3SA8Q1SQ:RQ1GQ1IQ1IQ1IQ1IQ1IQ1gO1SA9O1O1O1O1O1SA:O2SA;O2SA<Q1RQ15Q18Q25Q29O3Q1SQ:RQ1ZO2O2SA=O2SA>O2SA?O2SA@O2Q2BQ13Q@DO2Q@feSAAQ@fQ2[Q15Q13fAQ@>O3SABQ15Q18Q1ufAO1Q1bQ9bQ1rO2O3SACQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^fAQ1ufAO1Q2BQ18Q1ufAO1O2Q@>Q1bQ2WQ3?O1SADQ1rO2Q2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQ@=QADQ2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ3?Q3?Q2BQ18Q3?O2O<Q2AQ1rQ2ZOBO<f0O4SAEQACQ2[Q15Q13Q<9Q2?O3Q15Q18Q<;Q1iO3SAFQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q<9Q<;Q2BQ18Q<;O2Q2?Q1iQ;ZO<f9O4SAGQAFQ2[Q15Q13Q@nQ1aQ4bO1SAHO3Q15Q18Q@oQ;iO3SAIQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q@nQ@oQ2BQ18Q@oO2SAJQAHQ2WQ4bO1Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ4bQ4bQ2BQ18Q4bO2O<O<fDO4SAKQAIQ2jQ1vQ13f_O2SALO1SAMQ1SQ1TQ1uQALO1SANO2SAOQ2jQ1vQ13Q6XQ13fEf`O3SAPO2SAQO1SARQ1SQ1TQ1uQAQO1SASO2SATQ2jfFO1Q1SQ1TQ1ufFO1O2SAUQ2jQ1vQ13Q1ffcO1O2SAVO1SAWQ1SQ1TQ1uQAVO1SAXO2SAYQ2jQ1vQ13Q7XQ13fHfcO3O2SAZO1SA[Q1SQ1TQ1uQAZO1O2SA\Q2mQ1TQ@tO2SA]Q2oQ1RQ1VQ1TQ@tO2Q15Q18Q@uQ@tO3O2Q1RQ1SQ@tQ1TO2Q15Q18Q@uQ1TO3O2O2SA^Q>3Q18Q2mQ1TQ9mO2SA_Q2oQ1RQ1VQ1TQ9mO2Q15Q18Q@vQ9mO3O2Q1RQ1SQ9mQ1TO2Q15Q18Q@vQ1TO3O2O2SA`Q>9Q18Q1RQ?^Q?_Q@[f]Q?aQ?bQ1RQ?dQ?eQ1VQ1TQ8xO2fbQ?fQ?gQ1RQ?hQ?iQ1VQ1TQ1bQ=BQ1rO2SAaO2fgQ?kQ?lQ18Q3UQ3FO1Q12Q3FO1Q:?Q3ZQ18O1Q@]Q3xQ3}pB2123pB2124pB2125pB0126Q@_f0Q?zf2O2pB2129pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212@pB212ApB212BpB212CpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB212GpB212HQ@~QA4QA@Q18QA0Q@~Q1SQ1TQ1ug01^?SAbQ13Q1af1O1f]Q1>O4SAcO1SAdO2Q1SQAdQA2O2Q2BQ13Q>qO2SAeQ15Q13fBQ>qO3SAfeSAgQAfQ2[Q15Q13fCQ@4O3SAhQ15Q18Q1ufCO1Q1bQ;0Q1rO2SAiO3SAjQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^fCQ1ufCO1Q2BQ18Q1ufCO1O2SAkQ@4Q1bQ2WQ3CO1SAlQ1rO2Q2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQ@3QAlQ2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ3CQ3CQ2BQ18Q3CO2O<SAmQ2AQ1rQ2ZOBO<f0O4SAnQAjQ2[Q15Q13Q<tQ2?O3Q15Q18Q<vQ1iO3SAoQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q<tQ<vQ2BQ18Q<vO2Q2?Q1iQ;ZO<f;O4SApQAoQ2[Q15Q13Q1vQ13f`O2SAqQ1aQ<BO1SArO3SAsQ15Q18Q1uQAqO1SAtQ<CO3SAuQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^QAqQAtQ2BQ18QAtO2SAvQArQ2WQ<BO1Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ<BQ<BQ2BQ18Q<BO2O<SAwO<fFO4SAxQAuQ2jQ1vQ13faO2SAyO1SAzQ1SQ1TQ1uQAyO1SA{O2SA|Q2jQAbQ13Q1af6O1fbQ1>O4SA}O1Q1SQ1TQ1uQA}O1O2Q2jQ1vQ13Q6XQ13fHfcO3O2SA~O1SB0Q1SQ1TQ1uQA~O1O2SB1Q2jfIO1Q1SQ1TQ1ufIO1O2SB2Q2jQ1vQ13Q1fffO1O2SB3O1SB4Q1SQ1TQ1uQB3O1O2SB5Q2jQ1vQ13Q7XQ13fKffO3O2SB6O1SB7Q1SQ1TQ1uQB6O1O2SB8Q2mQ1TQ7TO2Q2oQ1RQ7VQ15Q18Q?\Q7TO3O2Q1RQ7UQ15Q18Q?\Q1TO3O2O2Q2LQ1TQ1bQ;8Q@wO2SB9O2SB:Q18Q2mQ1TQ9tO2Q2oQ1RQ1VQ1TQ9tO2Q15Q18Q2LQ1TQ9tO2SB;Q9tO3O2Q1RQ1SQ9tQ1TO2Q15Q18QB;Q1TO3O2O2Q2LQ1TQ8HO2SB<Q18Q1RQ93Q1Vf?Q@\O2Q1SQ1TQ1uQAbQ13Q1af@O1flQ1>O4O1O2f>Q8:Q1VfBQ:5O2SB=Q1RQ1SQ1TQ1FQ1QQ1MQ1LQ:dO2O2SB>O2Q1VQB>Q1]O2Q1SQ1TQ1uQAbQ13Q1afDO1fpQ1>O4O1O2fdQ1SQ1TQ1FQ1QQ1MQ1LQ=FO2O2SB?O2SB@Q1VQ1FQ1QQ1MQ1LQ1MQ1LfvO2SBAO2O2SBBQ1]O2SBCQ1RQ1SQ1TQ1FQ1LQ1MQ1LfwO2SBDO2SBEO2Q1VQBEQ1ZO2Q1SQ1TQ1uQAbQ13Q1afHO1ftQ1>O4O1O2fiQ1SQ1TQ?}O2SBFQ1VQ>kQ1ZO2SBGQ1RQ1SQ1TQ1FQ1Lf{O2SBHO2Q1VQBHQ1ZO2Q1SQ1TQ1uQAbQ13Q1afLO1fxQ1>O4O1O2fnQ1SQ1TQ1FQ1Lf}O2SBIO2SBJQ1VQ1FQ1Lf~O2SBKQ1ZO2SBLQ18Q3UQ3FO1Q12Q3FO1Q:?Q3ZQ18O1Q:@Q3xQ3}pB2123pB2124pB2125pB0126SBMQ:Af0Q1uQAbQ13Q1afPO1f|Q1>O4O1fIO2pB2129pB012XpB012Yf1f0O2n2001000000121000000pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212@pB212ApB212BpB212Ci2r5cstr4pB212rpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB212GpB212Hg01^[SBNQ13Q1af1O1f]Q1>QAgQAfQ2Fg01_6SBOQ1af2O1Q@nO2Q1VQ2LQ1Tf2O2SBPQ@oO2Q2OQ13Q18QBOQ1uQ1Vg01_NSBQQ1af2O1QBPQ2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2Xf2f2Q2BQ18f2O2O<Q@nQ@oQAJO<QAnQAjQApQAoQAxQAuQAzQA|Q2jQ1vQ13Q6XQ13fGfbO3O2SBRO1SBSQ1SQ1TQ1uQBRO1O2SBTQ2jfHO1Q1SQ1TQ1ufHO1O2SBUQ2jQ1vQ13Q1ffeO1O2SBVO1SBWQ1SQ1TQ1uQBVO1O2SBXQ2jQ=1O1SBYQ1SQ1TQ=2O2SBZQ2mQ1Tf:O2Q2oQ1RQ1VQ1Tf:O2Q15Q18Q2LQ1Tf:O2SB[f:O3O2Q1RQ1Sf:Q1TO2Q15Q18QB[Q1TO3O2O2Q2LQ1Tf;O2Q18Q2mQ1TQB9O2SB\Q2oQ1RQ1VQ1TQB9O2Q15Q18QB:QB9O3O2Q1RQ1SQB9Q1TO2Q15Q18QB:Q1TO3O2O2SB]Q2LQ1TQ1bQ@ZQ=6O2SB^O2SB_Q18Q2mQ1TQ8HO2SB`Q2oQ1RQ1VQ1TQ8HO2Q15Q18QB<Q8HO3O2Q1RQ1SQ8HQ1TO2Q15Q18QB<Q1TO3O2O2SBaQ2LQ1TQ8JO2SBbQ18Q1RQ1SQ1Tf@O2SBcQ1Vf@Q;>O2Q1Vf5Q90O2f?Q1SQ1TfBO2SBdQ1VfCQ:cO2Q1RQ1SQ1TQ1FQ1QQ1MQ1LQ;DO2O2SBeO2SBfQ1VQBeQ1]O2SBgQ1Vf9Q=EO2feQ1SQ1TQBBO2SBhQ1VQ1FQ1QQ1MQ1LQBDO2O2SBiQ1]O2SBjQ1RQ1SQ1TQ1FQ1LQ1MQ1LfxO2SBkO2SBlO2SBmQ1VQBlQ1ZO2SBnQ1Vf=Q@1O2fjQ1SQ1TQ>kO2SBoQ1VQ1FQ1LQ1MQ1Lf{O2O2SBpQ1ZO2SBqQ1RQ1SQ1TQ1FQ1Lf|O2SBrO2SBsQ1VQBrQ1ZO2SBtQ1VfAQ1uQ1vQ13fyO2SBuO1SBvO2foQ1SQ1TQBKO2SBwQ1VQ1FQ1Lp+01@O2SBxQ1ZO2SByp-0p-0p-0p-0p-0p-0Q18Q18Q18Q18Q18Q18Q18Q18Q3EQ3FQ3GQ3HQ18Q5oQ3HQ18Q5pQ3HQ18Q4eQ3HQ18Q5{Q4kO3O3O3O3Q3RO2SBzQ3EQ3FQBzQ3EQ3FQ3GQ3HQ18Q5sQ3HQ18Q5tQ3HQ18Q4fQ4nO3O3O3Q3RO2SB{Q3EQ3FQ3GQ3HQ18Q5oQ3HQ18Q5sQ3HQ18Q5tQ3HQ18Q4fQ3HQ18Q5{Q4hO3O3O3O3O3Q3RO2SB|Q3EQ3FQ3GQ3HQ18Q5nQ3HQ18Q5sQ3HQ18Q5tQ3HQ18Q4fQ3TO3O3O3O3Q3RO2SB}Q3EQ3FQB{Q3EQ3FQ3GQ3HQ18Q5nQ3HQ18Q5pQ3HQ18Q4eQ5~O3O3O3Q3RO2SB~Q3EQ3FQB~Q3UQ3FO1O3O3SC0O3O3O3O3O3O3Q12Q3FO1Q3VQ18Q3VQ18Q4qf2Q3VQ18Q4oQ18O1f8Q62O4SC1O4f1Q3VQ18Q3VQ18Q3VQ18Q8Sf8Q4oQ18O1O4SC2f8Q4oQ18O1O4f3Q3VQ18Q4pf8Q64O4O4O4SC3Q3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q8UQ3aQ3\Q18O1Q3]Q3^Q3^Q3_Q69Q8\O7SC4O7SC5Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q6;Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q>\Q3lQ8ZO4Q3iO7O7Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q8[Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q>\Q3lQ3eO4Q3iO7SC6O7O7SC7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q>XQ3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3kQ3lQ7<O4Q3iO7O7Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q>YQ3oO7SC8O7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3hQ3lQ>\O4Q3iO7SC9Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q4{Q3lQ>]O4Q3iO7SC:Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q7<Q3fQ7=O4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3hQ3lQ8ZO4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q7EQ3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q8cQ3pQ3^O1Q8dO8O8O8SC;O8O8O8O8O8O8Q3xQ3}pB2123pB2124pB2125pB0126pB0127pB0128pB012JpB012KpB012OpB012PpB012WpB012LpB012MpB012NpB012QpB012li2s4__p6pB012sp-0p-0p-0p-0p-0p-0Q18Q18Q18Q18Q18Q18Q18Q18Q8iQ8nQ2oQ1Rf>Q15Q18f2f7O3O2Q1Rf?Q7IO2SC<O2Q15Q18f4f:O3SC=Q15Q18f8Q1bf:Q1rO2SC>O3SC?Q1Vf:Q38O2Q15Q18f7Q8pO3Q15Q18f;Q6JO3Q>dQ1Vf9f:O2pB1000pB1000pB1000SC@pB1000pB1000pB1000pB1000pB1000pB1000pB1126pB1127pB1128pB112JpB112KpB112OpB112PpB112WpB112LpB112MpB112NpB112QpB112lpB112sf0Q1SfQQ1TO2Q1VQ1TfQO2Q1SQ1bQ1bQ1FQ1Lp+01BO2SCAQ1rO2SCBQ1bQ1FQ1LQ1MQ1Lp+01BO2SCCO2SCDQ1GQ1JO1O2O2SCEQ1TO2SCFQ1VQ1TQCEO2SCGQ1SQCAQ1TO2SCHQ15Q18fAQCAO3fCfAfQQ1ufbO1QCDQCAQ1uQ1vQ13f}O2O1SCIfEfBfDfFfLfNf=f`faf6OGpB2129pB012XpB012Yf1f0O2n2001000000121000000pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212RpB212SpB212@pB212ApB212BpB212CpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB212GO4pB212HO5Q1xQ13QAcf]O3fJQAbQ13Q1af2O1f^Q1>O4SCJf0O2Q1yQCJQ21O2Q2BQ13Q=bO2Q15Q13fDQ=bO3SCKeQCKQ2[Q15Q13fEQ>sO3SCLQ15Q18Q1ufEO1Q1bQ;lQ1rO2O3SCMQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^fEQ1ufEO1Q2BQ18Q1ufEO1O2Q>sQ1bQ2WQ4cO1SCNQ1rO2Q2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQ>rQCNQ2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ4cQ4cQ2BQ18Q4cO2O<Q2AQ1rQ2ZOBO<f0O4QCMQ2[Q1yQAbQ13Q1af5O1faQ1>O4SCOQ21O2Q1SQ1uQCOO1SCPQ;MO2SCQQ2OQ13Q18Q1yQ1uQ1SQ;OQCOQCPQ2BQ18QCPO2Q21Q;MQ;PO<f2O4QCQQ2[Q15Q13QAVQ2?O3Q15Q18QAXQ1iO3SCRQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^QAVQAXQ2BQ18QAXO2Q2?Q1iQ;ZO<f>O4QCRQ2[Q15Q13Q1vQ13fcO2SCSQ1aQ@XO1SCTO3Q15Q18Q1uQCSO1SCUQ@YO3SCVQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^QCSQCUQ2BQ18QCUO2QCTQ2WQ@XO1Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ@XQ@XQ2BQ18Q@XO2O<O<fIO4QCVQ2jQ1vQ13fdO2SCWO1Q1SQ1TQ1uQCWO1SCXO2Q2jQAbQ13Q1af9O1feQ1>O4SCYO1Q1SQ1TQ1uQCYO1O2Q2jQ1vQ13Q6XQ13fKffO3O2SCZO1Q1SQ1TQ1uQCZO1O2Q2jfLO1Q1SQ1TQ1ufLO1O2Q2jQ1vQ13Q1ffiO1O2SC[O1Q1SQ1TQ1uQC[O1SC\O2Q2jQ=7O1Q1SQ1TQ=8O2Q2mQ1TQ1bQ9uQ@xO2SC]O2Q2oQ1RQ1VQ1TQC]O2Q15Q18Q2LQ1TQC]O2SC^QC]O3O2Q1RQ1SQC]Q1TO2Q15Q18QC^Q1TO3O2O2Q2LQ1TQ1bQ@\Q1bQ=;Q1GQ1JO1O2O2SC_O2SC`Q18Q2mQ1TQ9xO2Q2oQ1RQ1VQ1TQ9xO2Q15Q18Q2LQ1TQ9xO2SCaQ9xO3O2Q1RQ1SQ9xQ1TO2Q15Q18QCaQ1TO3O2O2Q2LQ1TQ8wO2SCbQ18Q1RQBdQB=Q1SQ1uQAbQ13Q1afCO1foQ1>O4O1Q;MO2fAQ1SQ1TfDO2SCcQ1VfEQAaO2Q1RQBhQBCQ1SQ1uQAbQ13Q1afGO1fsQ1>O4O1Q;MO2fgQ1SQ1TQ1FQ1QQ1MQ1LQBkO2O2SCdO2SCeQ1VQ1FQ1QQ1MQ1LQ?|O2O2SCfQ1]O2SCgQ1RQBoQBGQ1SQ1uQAbQ13Q1afKO1fwQ1>O4O1Q;MO2flQ1SQ1TQ1FQ1LQ1MQ1Lf|O2O2SChO2SCiQ1VQ1FQ1LQ1MQ1Lf}O2O2SCjQ1ZO2SCkQ1RQBwQBLQ1SQ1uQAbQ13Q1afOO1f{Q1>O4O1Q;MO2fqQ1SQ1TQ1FQ1Lp+01AO2SClO2SCmQ1VQCAQ1ZO2SCnQ18Q3UQ3FO1Q12Q3FO1Q:?Q3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3kQ3nQ;nO4Q3iO7SCoQ3pQ3^O1QCoO8Q3xQ3}pB2123pB2124pB2125pB0126SCpQ18Q1Sf0Q;MO2SCqQ1Sf1Q;MO2pB1000pB1126SCrf0Q1uQAbQ13Q1afSO1p+01@Q1>O4O1fMO2pB2129i2t2H7pB012tpB012Xf1f0O2n2001000000121000000pB012YpB012:f1f0O2n2001000000121000000pB012;pB012<f1f0O2n2001000000121000000pB012=pB012>f1f0O2n2001000000121000000pB212@pB212ApB212BpB212CpB212rpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB212>pB212GpB212HQ1SQ1uQAbQ13Q1af3O1f_Q1>O4O1QA2O2epB212?i2u3HinpB212uO4QA3epB012[pB0120Q@~QA6QA?QAAQ@fQAEQACQAGQAFQAKQAIQAMQAOQARQATQ2jfFO1QAUQAWQAYQA[QA\QA]QA^Q>3Q18QA_QA`Q>9Q18Q1RQ?^Q?_Q1RQA5Q1SQ26Q;MO2O2SCsf]Q?aQ?bQ1RQ?dQ?eQCsfbQ?fQ?gQ1RQ?hQ?iQCsfgQ?kQ?lQ3UQ3FO1Q12Q3FO1Q4oQ18O1Q3ZQ18O1Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q4vQ3nQ3dQ18Q26O2SCtO4Q3iO7Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18QCtQ3nQ;nO4Q3iO7O7Q3xQ3}pB2123pB2124pB2125QCsf0pB2129pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212@pB212ApB212BpB212CpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB212GpB212HQA6eg01`0SCuQA7QA>g01`JSCvQA<QA=Q@~QA8QA;Q2BQ18Q25O2QAAQ@fQAEQACQAGQAFQAKQAIQAMQAOQARQATQ2jfFO1QAUQAWQAYQA[QA\QA]QA^Q>3Q18QA_QA`Q>9Q18Q1RQ?^Q?_Q1SQ@ZQA:O2f]Q?aQ?bQ1RQ?dQ?eQ1SQ8xQA:O2fbQ?fQ?gQ1RQ?hQ?iQ1SQAaQA:O2fgQ?kQ?lQ18Q3UQ3FO1Q12Q3FO1Q:?Q3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3kQ3fQ3dQ18Q1ZO2SCwO4Q3iO7SCxQ3pQ3^O1Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3vQ3nQ3dQ18QA:O2O4Q3iO7O8Q3xQ3}pB2123pB2124pB2125pB0126Q18Q1Vf0Q1ZO2SCyQ1SQ@^QA:O2pB1000pB1126f0Q?zf1O2pB2129pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212@pB212ApB212BpB212CpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB212GpB212HO4O3O3O4O4O4g01`dSCzQ25Q1ef[O1Q:RQ26O4Q@~Q1VQ1TQ:|O2Q1RQ18Q1RQ7ZQ1Vf0Q9dO2O2SC{Q1RQ1SQ1TQ1ef^Q1bf1Q4_O2SC|O2SC}O2Q1SQC}QA2O2O2SC~pB1000pB1120SD0Q1RQ1RQ1SQ1GQ1JO1Q2;O2SD1Q1SQ2;QA2O2O2SD2Q2oQ1RQ15Q18Q29Q1kO3Q1SQ:|Q1iO2O2SD3Q2oQ1RQ15Q18Q29Q25O3Q1SQ:|QA:O2O2SD4Q1RQ15Q18Q29Q29O3SD5Q1SQ:|Q1ZO2SD6O2SD7O2SD8O2SD9O2SD:O2Q2BQ13Q@>O2QABeSD;QABQ2[QAfQ15Q18Q1ufBO1Q1bQ:UQ1rO2O3SD<Q2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^fBQ1ufBO1Q2BQ18Q1ufBO1O2Q>qQ1bQ2WQ3AO1SD=Q1rO2Q2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQ>pQD=Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ3AQ3AQ2BQ18Q3AO2O<Q2AQ1rQ2ZOBO<f0O4SD>QD<Q2[Q15Q13Q=HQ2?O3Q15Q18Q=IQ1iO3SD?Q2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q=HQ=IQ2BQ18Q=IO2Q2?Q1iQ;ZO<f:O4SD@QD?Q2[Q15Q13QALQ1aQ;jO1SDAO3Q15Q18QANQ;kO3SDBQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^QALQANQ2BQ18QANO2SDCQDAQ2WQ;jO1Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ;jQ;jQ2BQ18Q;jO2O<O<fEO4SDDQDBQ2jQAqO1SDEQ1SQ1TQAtO2SDFQ2jQ1vQ13Q6XQ13fFfaO3O2SDGO1SDHQ1SQ1TQ1uQDGO1O2SDIQ2jfGO1Q1SQ1TQ1ufGO1O2SDJQ2jQ1vQ13Q1ffdO1O2SDKO1SDLQ1SQ1TQ1uQDKO1SDMO2SDNQ2jQ1vQ13Q7XQ13fIfdO3O2SDOO1SDPQ1SQ1TQ1uQDOO1O2SDQQ>2Q>4Q>7Q18Q>8Q>:Q>;Q18Q1RQ>=Q>>Q@yf^Q>@Q>BQ1RQ>CQ>DQ1VQ1TQ:7O2fcQ>EQ>FQ1RQ>GQ>HQ1VQ1TQ1bQ1FQ1LQBAO2Q1GQ1JO1O2SDRO2fhQ>JQ>LQ18Q3UQ3FO1Q12Q3FO1Q:?Q3ZQ18O1Q@{Q3xQ3}pB2123pB2124pB2125pB0126Q@}f0Q>kf6O2pB2129pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212@pB212ApB212BpB212CpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB212GpB212HQ@~QD0QD:Q18QC{Q@~Q1SQ1TQ1uQAbQ13Q1aQC|O1SDSf^Q1>O4SDTO1SDUO2Q1SQDUQA2O2Q2BQ13Q@4O2QAheSDVQAhQ2[QCKQ15Q18Q1ufDO1Q1bQ2LQ1TQ3DO2Q1rO2O3SDWQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^fDQ1ufDO1Q2BQ18Q1ufDO1O2Q=bQ1bQ2WQ3DO1SDXQ1rO2Q2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQ=aQDXQ2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ3DQ3DQ2BQ18Q3DO2O<Q2AQ1rQ2ZOBO<f0O4SDYQDWQ2[Q15Q13Q?NQ2?O3Q15Q18Q?PQ1iO3SDZQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q?NQ?PQ2BQ18Q?PO2Q2?Q1iQ;ZO<f<O4SD[QDZQ2[Q15Q13QAyQ1aQ<{O1SD\O3Q15Q18QA{Q<|O3SD]Q2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^QAyQA{Q2BQ18QA{O2QD\Q2WQ<{O1Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ<{Q<{Q2BQ18Q<{O2O<O<fGO4SD^QD]Q2jQ1vQ13fbO2SD_O1SD`Q1SQ1TQ1uQD_O1O2SDaQ2jQAbQ13Q1aQ1bf6Q@WO2O1fcQ1>O4SDbO1Q1SQ1TQ1uQDbO1O2Q2jQ<GO1Q1SQ1TQ<HO2Q2jfJO1Q1SQ1TQ1ufJO1O2Q2jQ1vQ13Q1ffgO1O2SDcO1Q1SQ1TQ1uQDcO1SDdO2Q2jQ1vQ13Q7XQ13fLfgO3O2SDeO1Q1SQ1TQ1uQDeO1O2QB\QB]QB_Q18QB`QBaQBbQ18Q1RQ93Q1Vf?Q@zO2Q1SQ1TQ1uQAbQ13Q1aQ1bf@Q8xO2O1fmQ1>O4O1O2f>Q8:Q1VfBQ:fO2SDfQ1RQBfQBgQ1SQ1TQ1uQAbQ13Q1aQ1bfDQAaO2O1fqQ1>O4O1O2feQBhQBjQ1RQBmQBnQ1SQ1TQ1uQAbQ13Q1aQ1bfHQ?{O2O1fuQ1>O4O1O2fjQBoQBqQ1RQBsQBtQ1SQ1TQ1uQAbQ13Q1aQ1bfLQ1bQBIQ1rO2SDgO2O1fyQ1>O4O1O2foQBwQByQBMQ:Af0Q1uQAbQ13Q1aQ1bfPQCBO2O1f}Q1>O4O1fIO2pB2129pB012XpB012Yf1f0O2n2001000000121000000pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212@pB212ApB212BpB212CpB212rpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB212GpB212HQBNQ13QDSf^Q1>QDVQAhQ2FQBOQ1aQ1bf2Q88O2SDhO1SDiQALO2Q1VQ2LQ1TQDhO2SDjQANO2Q2OQ13Q18QBOQ1uQ1VQBQQDiQDjQ2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQDhQDhQ2BQ18QDhO2O<QALQANQDCO<QDYQDWQD[QDZQD^QD]QD`QDaQB0QB1Q2jfIO1QB2QB4QB5QB7QB8Q2mQ1TQ1bf:Q7QO2SDkO2Q2oQ1RQ1VQ1TQDkO2Q15Q18Q2LQ1TQDkO2SDlQDkO3O2Q1RQ1SQDkQ1TO2Q15Q18QDlQ1TO3O2O2Q2LQ1TQ1bf;Q;8O2O2Q18Q2mQ1TQB^O2Q2oQ1RQ1VQ1TQB^O2Q15Q18QB_QB^O3O2Q1RQ1SQB^Q1TO2Q15Q18QB_Q1TO3O2O2QC^Q18Q2mQ1TQ8JO2Q2oQ1RQ1VQ1TQ8JO2Q15Q18QBbQ8JO3O2Q1RQ1SQ8JQ1TO2Q15Q18QBbQ1TO3O2O2QCaQ18Q1RQBcQ1Vf@Q8zO2Q1Vf5Q:<O2f?QBdQ1VfCQ;FO2Q1RQB@Q1VQB?Q1]O2SDmQ1Vf9Q1uQ1vQ13frO2SDnO1SDoO2ffQ1SQ1TQBiO2SDpQ1VQCdQ1]O2SDqQ1RQBFQ1VQ?}Q1ZO2SDrQ1Vf=Q>jO2fkQ1SQ1TQBpO2SDsQ1VQChQ1ZO2SDtQ1RQBJQ1VQBIQ1ZO2SDuQ1VfAQ1uQ1vQ13fzO2O1O2fpQ1SQ1TQBxO2SDvQ1VQClQ1ZO2SDwp-0p-0p-0p-0p-0p-0Q18Q18Q18Q18Q18Q18Q18Q18Q3EQ3FQBzQ3EQ3FQBzQ3EQ3FQ3GQ3HQ18Q5sQ3HQ18Q5tQ3HQ18Q4fQ3HQ18Q3JQ3PO3O3O3O3Q3RO2SDxQ3EQ3FQB|Q3EQ3FQB}Q3EQ3FQDxQC0O3O3O3O3O3O3Q12Q3FO1QC3Q3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_QC5Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_QC7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q>XQ3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3kQ3lQ3tQ18Q7<Q7=O3O4Q3iO7O7QC8O7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_QC9Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_QC:Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q7<Q3fQ8YO4Q3iO7Q3pQ3^O1QC;O8O8O8O8O8O8Q3xQ3}pB2123pB2124pB2125pB0126pB0127pB0128pB012JpB012KpB012OpB012PpB012WpB012LpB012MpB012NpB012QpB012lpB012sp-0p-0p-0p-0p-0p-0Q18Q18Q18Q18Q18Q18Q18Q18Q8iQ8nQ2oQ1Rf>Q15Q18f2Q1bf7Q42O2O3O2QC<O2QC=QC?Q1Vf:Q9=O2QC@pB1000pB1000pB1000pB1000pB1000pB1000pB1126pB1127pB1128pB112JpB112KpB112OpB112PpB112WpB112LpB112MpB112NpB112QpB112lpB112sf0Q1SQ1bfQQ1bQ1FQ1Lp+01CO2SDyQ1rO2SDzO2SD{Q1TO2Q1VQ1TQD{O2Q1SQ1bQDzQ1bQ1FQ1LQ1MQ1Lp+01CO2SD|O2SD}Q1GQ1JO1O2O2SD~Q1TO2SE0Q1VQ1TQD~O2SE1Q1SQDyQ1TO2Q15Q18fAQDyO3fCfAfQQ1ufcO1QD}QDyQ1uQ1vQ13f~O2O1fEfBfDfFfLfNf=fafbf6OGpB2129pB012XpB012Yf1f0O2n2001000000121000000pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212RpB212SpB212@pB212ApB212BpB212CpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB212GO4pB212HO5Q1xQ13QDTf^O3fKQAbQ13QDif_Q1>O4SE2f0O2Q1yQE2Q21O2Q2BQ13Q>sO2QCLeQCLQ2[Q15Q13fFQ@IO3Q15Q18Q1ufFO1Q1bQ;mQ1rO2O3SE3Q2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^fFQ1ufFO1Q2BQ18Q1ufFO1O2Q@IQ1bQ2WQ45O1SE4Q1rO2Q2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQ@HQE4Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ45Q45Q2BQ18Q45O2O<Q2AQ1rQ2ZOBO<f0O4QE3Q2[Q1yQAbQ13Q1aQ1bf5Q59O2O1fbQ1>O4SE5Q21O2Q1SQ1uQE5O1SE6Q;MO2SE7Q2OQ13Q18Q1yQ1uQ1SQ;OQE5QE6Q2BQ18QE6O2Q21Q;MQ;PO<f2O4QE7Q2[Q15Q13QDKQ2?O3Q15Q18QDMQ1iO3SE8Q2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^QDKQDMQ2BQ18QDMO2Q2?Q1iQ;ZO<f?O4QE8Q2[Q15Q13QCWQ1aQ@tO1SE9O3Q15Q18QCXQ@uO3SE:Q2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^QCWQCXQ2BQ18QCXO2QE9Q2WQ@tO1Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ@tQ@tQ2BQ18Q@tO2O<O<fJO4QE:Q2jQAbQ13Q1aQ1bf8Q6PO2O1feQ1>O4SE;O1Q1SQ1TQ1uQE;O1O2Q2jQ1vQ13ffO2SE<O1Q1SQ1TQ1uQE<O1O2Q2jQ1vQ13Q6XQ13fLfgO3O2SE=O1Q1SQ1TQ1uQE=O1O2Q2jfMO1Q1SQ1TQ1ufMO1O2Q2jQ1vQ13Q1ffjO1O2SE>O1Q1SQ1TQ1uQE>O1O2Q2jQ1vQ13Q7XQ13fOfjO3O2SE?O1Q1SQ1TQ1uQE?O1O2Q2mQ1TQC_O2Q2oQ1RQ1VQ1TQC_O2Q15Q18QC`QC_O3O2Q1RQ1SQC_Q1TO2Q15Q18QC`Q1TO3O2O2Q2LQ1TQ1bQ;>Q@zO2O2Q18Q2mQ1TQ8wO2Q2oQ1RQ1VQ1TQ8wO2Q15Q18QCbQ8wO3O2Q1RQ8~Q15Q18QCbQ1TO3O2O2Q2LQ1TQ:4O2SE@Q18Q1RQBdQDfQ1SQ1uQAbQ13Q1aQ1bfCQ;CO2O1fpQ1>O4O1Q;MO2fAQCcQ1VfEQDRO2Q1RQDpQBjQ1SQ1uQAbQ13Q1aQ1bfGQ1bQ>KQ1rO2SEAO2O1ftQ1>O4O1Q;MO2fhQ1SQ1TQCfO2SEBQ1VQ>fQ1]O2SECQ1RQDsQBqQ1SQ1uQAbQ13Q1aQ1bfKQ1bQBrQ1rO2SEDO2O1fxQ1>O4O1Q;MO2fmQ1SQ1TQCjO2SEEQ1VQ1FQ1LQ1MQ1Lf~O2O2SEFQ1ZO2SEGQ1RQDvQByQ1SQ1uQAbQ13Q1aQ1bfOQ1bQClQ1rO2SEHO2O1f|Q1>O4O1Q;MO2frQ1SQ1TQCAO2SEIQ1VQDyQ1ZO2SEJQCpQCrf0Q1uQAbQ13Q1aQ1bfSQ1bQ1FQ1Lp+01EO2SEKQ1rO2SELO2O1p+01AQ1>O4O1fMO2pB2129pB012tpB012Xf1f0O2n2001000000121000000pB012YpB012:f1f0O2n2001000000121000000pB012;pB012<f1f0O2n2001000000121000000pB012=pB012>f1f0O2n2001000000121000000pB212@pB212ApB212BpB212CpB212rpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB212>pB212GpB212HQ1SQ1uQAbQ13Q1aQ1bf3Q;1O2O1f`Q1>O4O1QA2O2epB212?pB212uO4QC~eQC~epB012[pB0120Q@~QD2QD9QD;QABQD>QD<QD@QD?QDDQDBQDEQDFQDHQDIQ2jfGO1QDJQDLQDNQDPQDQQ>2Q>4Q>7Q18Q>8Q>:Q>;Q18Q1RQ>=Q>>Q1RQD1Q1SQ2;Q;MO2O2SEMf^Q>@Q>BQ1RQ>CQ>DQEMfcQ>EQ>FQ1RQ>GQ>HQEMfhQ>JQ>LQ3UQ3FO1Q12Q3FO1Q4oQ18O1Q3ZQ18O1Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q4vQ3nQ3dQ18Q2;O2SENO4Q3iO7Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18QENQ3nQ;nO4Q3iO7O7Q3xQ3}pB2123pB2124pB2125QEMf0pB2129pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212@pB212ApB212BpB212CpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB212GpB212HQD2eQCuQD3QD8QCuQD4QD7Q@~QD5QD6Q2BQ18Q29O2QD;QABQD>QD<QD@QD?QDDQDBQDEQDFQDHQDIQ2jfGO1QDJQDLQDNQDPQDQQ>2Q>4Q>7Q18Q>8Q>:Q>;Q18Q1RQ>=Q>>Q1SQ@xQ1ZO2f^Q>@Q>BQ1RQ>CQ>DQ1SQ:7Q1ZO2fcQ>EQ>FQ1RQ>GQ>HQ1SQDRQ1ZO2fhQ>JQ>LQ18Q3UQ3FO1Q12Q3FO1Q:?Q3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_QCxQ3pQ3^O1Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q=AQ3nQCwO4Q3iO7O8Q3xQ3}pB2123pB2124pB2125pB0126Q18QCyQ1SQ@|Q1ZO2pB1000pB1126f0Q>kf5O2pB2129pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212@pB212ApB212BpB212CpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB212GpB212HO4O3O3O4O4O4QCzQ29Q18Q1ef]Q1bf0Q3BO2O2pB0120Q:|Q2;O4Q>mQ18Q1wfZQ24O2Q18Q23Q40O1pB012VfHQ1ef]Q24O2SEOfJQ24QAeQAfQ2[QAhQAjQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^fCQ1ufCO1QAkQ@4QAiQ2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQ@3Q;0QAmQ2AQ1rQ2ZOBO<f0O4QAjQApQAoQ2[QAsQAuQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^QAqQAtQAvQArQ<CQAwO<fFO4QAuQAzQA|QBSQBTQ2jfHO1QBUQBWQBXQBYQBZQ?ZQ?[Q?\Q18Q2mQ1TQ8FO2Q2oQ1RQ1VQ1TQ8FO2Q15Q18Q>;Q8FO3O2Q1RQ1SQ8FQ1TO2Q15Q18Q>;Q1TO3O2O2QB;Q18Q1RQ?aQ1VQ?`Q1]O2Q1RQ1SQ1TQ24O2SEPQ1VQ24Q1tfhO1O2O2f_Q1RQ?dQ?eQ1RQEPQ1VQ24Q1tfjO1O2O2fbQ1RQ=?Q;AQ1RQEPQ1VQ24Q1tflO1O2O2fep-0p-0p-0p-0Q18Q18Q18Q18Q18Q18Q18Q3EQ3FQ3GQ3HQ18Q5sQ3HQ18Q5tQ3HQ18Q4eQ3HQ18Q5{Q8MO3O3O3O3Q3RO2Q3EQ3FQ3GQ3HQ18Q5sQ3HQ18Q76Q3HQ18Q4fQ3HQ18Q5{Q3HQ18Q3NQ8OO3O3O3O3O3Q3RO2Q3EQ3FQ3GQ3HQ18Q5pQ3HQ18Q76Q3HQ18Q4fQ8OO3O3O3Q3RO2Q3EQ3FQ3GQ3HQ18Q5pQ3HQ18Q5tQ3HQ18Q4eQ8QO3O3O3Q3RO2Q3UQ3FO1O3O3O3O3Q12Q3FO1Q3VQ18Q3VQ18Q4oQ18O1f2Q66O4f1Q3VQ18Q63f3Q65O4O4Q3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q3jQ4uO7Q<NO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q69Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q8WQ3lQ4xO4Q3iO7O7Q>TO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3gQ18Q2:O2SEQQ3lQ8WO4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3gQ18Q1IQ1KO1SERO2SESQ3lQ7CO4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18QEQQ3lQ4xO4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18QESQ3lQ3wO4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3kQ3lQEQO4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3rQ3pQ3^O1Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3eQ3nQ3dQ18Q24O2SETO4Q3iO7Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18QETQ3fQ3kO4Q3iO7SEUO7O8SEVO8O8O8O8O8O8O8Q3xQ99pB2123pB2124pB2125pB0126pB0127pB0128pB012JpB012KpB012OpB012PpB012LpB012MpB012NpB012Qp-0p-0p-0p-0Q18Q18Q18Q18Q18Q18Q18Q2oQ1RQ3~f7O2Q<QO2Q2oQ1Rf:Q6DO2Q1Rf;Q6EO2O2Q15Q18f5f8O3SEWQ9@Q15Q18f7Q1bQ9:Q7JO2O3SEXQ15Q18f9Q54O3SEYQ6IQ6MQ1RQEPQ1VQ24f8O2O2pB1000SEZpB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1126pB1127pB1128pB112JpB112KpB112OpB112PpB112LpB112MpB112NpB112Qf0Q1SQ1bQAaQ1bQ=GQ1GQ1JO1O2O2SE[Q1TO2Q1VQ1TQE[O2Q=CQ15Q18f7Q=BO3f9f7Q1ufVO1Q=EQ=GQ=BQ1tfnO1f8f:f@fBfTfUf`f4OCpB2129n2001000000121000000n2001000000121000000n2001000000121000000pB212@pB212ApB212BpB212CpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB212GpB212HO2O6Q23Q15Q18QEOQ1TO3O1g01bASE\Q25Q1ef^O1Q4_Q26Q18Q27faQ1TQ28f]O1Q1nO4pB0120O5g01c_SE]Q2BQE]f0O2SE^Q15QE]QE\Q25Q1ef_O1Q88Q26Q18Q27fbQ1TQ28f^O1Q1nO4pB0120O5f0O3QE]Q15QE]QE\Q25Q1efaO1Q5jQ26Q18Q27fdQ1TQ28f`O1Q1nO4pB0120SE_O5SE`f0O3g01e>SEag01eXSEbQEbQEag01g7SEcQEcQ15QE]f3g01hUSEdf1f0O2SEeO3SEfi2v3stLpB012vO2i2w2cLpB012wO2i2x3EPLpB112xf1Q15QE]QE\Q25Q1ef`O1Q;1Q26Q18Q27fcQ1TQ28f_O1Q1nO4pB0120SEgO5SEhg01j4SEiO3g01kSSEjQEaQEbQEbQEaQEcQEcQ15QE]QEiQEeO3SEkpB012vO2pB012wO2Q>mQE]QE`QE]Q15Q16Q14O1QE]Q16Q14O1f0Q1DQ14g01l2SElQ3LQ1JO1Q26Q1TQ18Q27feQ1TQ28faO1Q1nO4pB0120SEmO4SEnO2SEoQ1DQ14QElQ1TQ1GQ1JO1Q1GQ1IQ1JO1O1f0O4O2SEpQ1DQ14QElQ1GQ1JO1Q26Q1TQEmO4SEqO2SErQ16g01mQSEsQ16Q14O1g01o1SEtQ1=Q1aQ;3O1SEuO1f1f0O3QEsQ16Q14O1f0Q3pQ14O1Q1DQ14QElQ1Tg020Pf3O1g021nf0O1g023Lf0O1O4O2SEvQ1DQ14QElQ1GQ1JO1Q26Q1Tf0O4O2i2y3st0i2z3st'i2{1tn0112000031012y1012z1012{Q3pQ14O1n10112100021012000i2|1ci2}2stn011210004001012{002112|12}Q1DQ14f^O2SEwO3pB0120SExf7QEif0O6Q15Q16Q14O1Q1DQ14QElQ3LQ1JO1Q26Q1TQE_O4O2Q1DQ14f]O2SEyO3g024mSEzQ16Q14O1Q14Q16Q14O1Q16Q14Q14f0f0QElQ3LQ1JO1Q26Q1TQ18Q27ffQ1TQ28fbO1Q1nO4pB0120SE{O4SE|n10112j00021012000i2~1epB012~QEoQEwf0O6Q15Q14QEnf^O3Q15Q14QE|f_O3Q>mQ14QElQ3LQ1JO1Q26Q1TQ18Q27fgQ1TQ28fcO1Q1nO4pB0120SE}O4SE~Q14Q15Q18Q1of0O1Q1TO3SF0Q15Q16Q14O1Q1jQ29Q18Q1efgQ1bf0Q7QO2O2pB0120Q>5Q2;Q18Q27Q27fiQ1TQ28feO1O3Q1TQ28f2O1Q1bQ1bQ1TQ2<f2O1O2f0O2O4pB0120O5Q1DQ14faO2O3g025JSF1i303EMDpB1130i313ErlpB1131i322o1pB0132SF2Q15Q18Q1oQE~O1Q1TO3Q15Q16Q14O1Q1jQ29Q18Q1effQ1bf0Q9nO2O2pB0120SF3Q6SQ2;Q18Q27Q27fhQ1TQ28fdO1O3SF4Q1TQ28QElQ3LQ1JO1Q26Q1TQ18Q27fiQ1TQ28feO1Q1nO4pB0120SF5O4SF6O1Q1bQ1bQ1TQ2<QF6O1O2f0O2O4pB0120O5Q1DQ14f`O2SF7O3Q2BQ13Q2>Q1aQ9mO1SF8Q2AO2SF9O2Q15Q13fKQF9O3SF:eSF;QF:Q2[Q15Q13fLQ2>Q1aQ7PO1SF<Q2AO2SF=O3Q15Q18Q1ufLO1Q1bQ>9Q1rO2O3SF>Q2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^fLQ1ufLO1Q2BQ18Q1ufLO1O2QF=Q1bQ2WQ7PO1SF?Q1rO2Q2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQF<QF?Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ7PQ7PQ2BQ18Q7PO2O<Q2AQ1rQ2ZOBO<f0O4SF@QF>Q2[Q15Q13QC[Q2?O3Q15Q18QC\Q1iO3SFAQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^QC[QC\Q2BQ18QC\O2Q2?Q1iQ;ZO<fDO4SFBQFAQ2[Q15Q13Q1vQ13fiO2SFCQ1aQB^O1SFDO3Q15Q18Q1uQFCO1SFEQB_O3SFFQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^QFCQFEQ2BQ18QFEO2QFDQ2WQB^O1Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQB^QB^Q2BQ18QB^O2O<O<fOO4SFGQFFQ2jQ1vQ13fjO2SFHO1SFIQ1SQ1TQ1uQFHO1O2SFJQ2jQ1vQ13Q6XQ13fPfkO3O2SFKO1SFLQ1SQ1TQ1uQFKO1O2SFMQ2jfQO1Q1SQ1TQ1ufQO1O2SFNQ2jQ1vQ13Q1ffnO1O2SFOO1SFPQ1SQ1TQ1uQFOO1SFQO2SFRQ2jQ1vQ13Q7XQ13fSfnO3O2SFSO1SFTQ1SQ1TQ1uQFSO1O2SFUQ2mQ1TQ:gO2SFVQ2oQ1RQ:iQ15Q18Q2LQ1TQ:gO2SFWQ:gO3O2Q1RQ:hQ15Q18QFWQ1TO3O2O2SFXQ2LQ1TQ;GO2SFYQ18Q2mQ1TQ=BO2SFZQ2oQ1RQ1VQ1TQ=BO2Q15Q18Q2LQ1TQ=BO2SF[Q=BO3O2Q1RQ=CQ15Q18QF[Q1TO3O2O2SF\Q2LQ1TQ?jO2SF]Q18Q1RQDpQBjQF1fhQEBQECQ1RQDsQBqQF1fmQEEQEGQ1RQDvQByQF1frQEIQEJp-0Q3UQ3FO1Q12Q3FO1Q4oQ18O1Q3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3dQ18Q3LQ1JO1O2Q3lQ3eO4Q3iO7Q3pQ3^O1Q4rQ3\Q18O1Q3]Q3^Q3^Q3_f2O6SF^O8Q3xQ3}pB2123pB2124pB2125pB012LSF_p-0Q15Q18Q3LQ1JO1Q1TO3f1pB1000pB112LSF`f0QF1fKO2SFapB2129pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212@pB212ApB212BpB212CpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB212GpB212HpB0130pB0131f`f0fMf9O8pB012?f0O1pB212?i333EMLpB2133O2pB012xQ11Q15QE]QE\Q25Q1efbO1Q59Q26QEmO5SFbg025gSFcf0O1O3QEjQEaQEbQEbQEaQEcQEcQ15QE]QFcf3O1QEeO3SFdpB012vO2pB012wO2g027FQ25Q1efcO1Q@WQ26QE{f1f0O7Q15Q18g028jQ21QA2g02:LSFeQ1aQ@WO1Q1TQ1efcO1g02;lSFfO4O3Q1TO3g02=EQ21QA2QFeQEuQ1TQ1efdO1QFfO4Q2BQ13Q@MO2Q15Q13fIQ@MO3SFgeSFhQFgQ2[Q15Q13fJQ=]O3SFiQ15Q18Q1ufJO1Q1bQ?YQ1rO2O3SFjQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^fJQ1ufJO1Q2BQ18Q1ufJO1O2Q=]Q1bQ2WQ6OO1SFkQ1rO2Q2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQ=\QFkQ2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ6OQ6OQ2BQ18Q6OO2O<Q2AQ1rQ2ZOBO<f0O4SFlQFjQ2[Q15Q13QDcQ2?O3Q15Q18QDdQ1iO3SFmQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^QDcQDdQ2BQ18QDdO2Q2?Q1iQ;ZO<fBO4SFnQFmQ2[Q15Q13Q7NQ1aQ7TO1SFoO3Q15Q18Q7OQ?\O3SFpQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q7NQ7OQ2BQ18Q7OO2QFoQ2WQ7TO1Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ7TQ7TQ2BQ18Q7TO2O<O<fMO4SFqQFpQ2jQ1vQ13fhO2SFrO1SFsQ1SQ1TQ1uQFrO1SFtO2SFuQ2jQ1vQ13Q6XQ13fNfiO3O2SFvO1SFwQ1SQ1TQ1uQFvO1O2SFxQ2jfOO1Q1SQ1TQ1ufOO1O2SFyQ2jQ1vQ13Q1fflO1O2SFzO1SF{Q1SQ1TQ1uQFzO1O2SF|Q2jQ1vQ13Q7XQ13fQflO3O2SF}O1SF~Q1SQ1TQ1uQF}O1O2SG0Q2mQ1TQ8{O2SG1Q2oQ1RQ8}Q15Q18Q2LQ1TQ8{O2SG2Q8{O3O2Q1RQ8|Q15Q18QG2Q1TO3O2O2SG3Q2LQ1TQ:8O2SG4Q18Q2mQ1TQ:bO2SG5Q2oQ1RQ1VQ1TQ:bO2Q15Q18Q2LQ1TQ:bO2SG6Q:bO3O2Q1RQ:jQ15Q18QG6Q1TO3O2O2SG7Q2LQ1TQ;BO2SG8Q18Q1RQB@QDmQ1SQ1TQ;MO2SG9ffQDpQDqQ1RQBFQDrQG9fkQDsQDtQ1RQBJQDuQG9fpQDvQDwQ3UQ3FO1Q12Q3FO1Q4oQ18O1Q3ZQ18O1Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3eQ3nQ;nO4Q3iO7Q3xQ3}pB2123pB2124pB2125QG9f0pB2129pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212@pB212ApB212BpB212CpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB212GpB212HQ1SQ1TQA2O2eQFhQFgQ2Fg02>dSG:Q1uQ21O1SG;Q;MO2QG:Q;MQ;MO2SG<Q2OQ18Q18QG:Q18f0pB0121QG:Q18Q18Q2PQG:f1f0O2O1pB0122pB0121QG;Q;MQ2RQ13Q18Q18Q18Q1uQ1uQ18f0pB0121Q18f0pB0121Q2SQ21Q;MQ;PO<Q;MQ;MQ;PO<QFlQFjQFnQFmQFqQFpQFsQFuQFwQFxQ2jfOO1QFyQF{QF|QF~QG0QG1QG3QG4Q18QG5QG7QG8Q18Q1RQB@QDmQG<ffQDpQDqQ1RQBFQDrQG<fkQDsQDtQ1RQBJQDuQG<fpQDvQDwQ3UQ3FO1Q12Q3FO1Q4oQ18O1Q3ZQ18O1Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q;ng02?@Q;nO4Q3iO7Q3xQ3}pB2123pB2124pB2125QG<f0pB2129pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212@pB212ApB212BpB212CpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB212GO4pB212HQG:QG;QA2O2ef0O6Q18Q1RQ<PQ1Sf0QA2O2O2Q15Q18QFeQ1aQ9nO1Q1TQ1effO1QFff1O5Q1TO3pB1000i341lpB1134g02?gQ1efeQ24O2SG=Q1TO2g02@GSG>Q15Q18QG=Q1TO3SG?Q23QG?O1O2QG>Q15Q18Q1effQ24O2Q1TO3SG@Q23QG@O1Q15Q18Q1efgQ24O2Q1TO3SGAf0QGAf0i352HepB0135f0O1Q23QGAO1QEjQ15Q18Q1efhQ24O2Q1TO3QAbQ13Q1aQ24O1SGBfhQ1>O4Q13QBNQ13QGBfiQ1>Q2BQ13QAbQ13QGBfiQ1>O4SGCO2Q15Q13f0QGCO3SGDeQGDQ2BQ13Q2>Q1aQ8HO1Q2AO2SGEO2Q15Q13fOQGEO3SGFeQGFQ2FQBOQGBQ1vQ13fkO2SGGO2Q1VQ2LQ1TQ24O2SGHQ1uQGGO1SGIO2Q2OQ13Q18QBOQ1uQ1VQBQQGBQGHQ2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ24Q24Q2BQ18Q24O2SGJO<QGGQGIQ2BQ18QGIO2O<Q2[Q15Q13fPQ2>Q1aQ8JO1SGKQ2AO2SGLO3Q15Q18Q1ufPO1Q1bQBbQ1rO2O3SGMQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^fPQ1ufPO1Q2BQ18Q1ufPO1O2QGLQ1bQ2WQ8JO1SGNQ1rO2Q2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQGKQGNQ2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ8JQ8JQ2BQ18Q8JO2O<Q2AQ1rQ2ZOBO<f0O4QGMQ2[Q15Q13f3QAbQ13QGBflQ1>O4SGOO3SGPQ15Q18Q1uf3O1Q1uQGOO1SGQO3SGRQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^f3Q1uf3O1Q5HQGOQGQQ2BQ18QGQO2O<f2O4QGRQ2[Q15Q13QFOQ2?O3Q15Q18QFQQ1iO3SGSQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^QFOQFQQ2BQ18QFQO2Q2?Q1iQ;ZO<fIO4QGSQ2[Q15Q13Q:;Q1aQ:8O1SGTO3Q15Q18Q:<QG4O3SGUQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q:;Q:<Q2BQ18Q:<O2QGTQ2WQ:8O1Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ:8Q:8Q2BQ18Q:8O2O<O<fTO4QGUQ2jQ:kO1Q1SQ1TQ:lO2Q2jQ<VO1Q1SQ1TQ<WO2Q2jQAbQ13QGBfqQ1>O4SGVO1Q1SQ1TQ1uQGVO1SGWO2Q2jfWO1Q1SQ1TQ1ufWO1O2Q2jf:O1Q1SQ1TQ1uf:O1O2Q2jQ1vQ13Q1ffuO1O2SGXO1Q1SQ1TQ1uQGXO1SGYO2Q2jQ1vQ13Q7XQ13fZfuO3O2SGZO1Q1SQ1TQ1uQGZO1O2Q2mQ1TQ24O2Q2oQ1RQ1VQ1TQ24O2SG[Q15Q18QGHQ24O3O2Q1RQ1SQ24Q1TO2SG\Q15Q18QGHQ1TO3O2O2QGHQ18Q2mQ1TQ1bQEDQ1bQChQ1GQ1JO1O2O2SG]O2Q2oQ1RQ1VQ1TQG]O2Q15Q18Q2LQ1TQG]O2SG^QG]O3O2Q1RQ1SQG]Q1TO2Q15Q18QG^Q1TO3O2O2Q2LQ1TQ1bQDgQ1bQCjQ1GQ1JO1O2O2SG_O2SG`Q18Q2mQ1TQBKO2Q2oQ1RQ1VQ1TQBKO2Q15Q18Q2LQ1TQBKO2SGaQBKO3O2Q1RQ1SQBKQ1TO2Q15Q18QGaQ1TO3O2O2Q2LQ1TQBxO2SGbQ18Q1RQ1SQ1TQ1FQ1QQ1MQ1LQ1MQ1Lp+01AO2SGcO2O2SGdO2Q1VQGdQ1]O2Q1Vf5QCIO2fqQ1SQ1TQ1FQ1QQ1MQ1LQD|O2O2O2Q1VQ1FQ1QQ1MQ1LQ1MQ1Lp+01DO2SGeO2O2SGfQ1]O2SGgQ1RQ1SQ1TQ1FQ1LQ1MQ1Lp+01EO2SGhO2SGiO2Q1VQGiQ1ZO2Q1Vf9Q1uQ1vQ13p+01BO2O1SGjO2fvQ1SQ1TQ1FQ1LQ1MQ1Lp+01GO2SGkO2SGlO2Q1VQ1FQ1LQ1MQ1Lp+01HO2SGmO2SGnQ1ZO2SGoQ1RQ1SQ1TQ1FQ1Lp+01IO2SGpO2Q1VQGpQ1ZO2Q1Vf=Q1uQ1vQ13p+01FO2O1O2f{Q1SQ1TQ1FQ1Lp+01KO2SGqO2Q1VQ1FQ1Lp+01LO2SGrQ1ZO2SGsp-0p-0p-0p-0p-0p-0Q18Q18Q18Q18Q18Q18Q18Q18Q3EQ3FQ3GQ3HQ18Q8LQ3HQ18Q5nQ3HQ18Q5tQ3HQ18Q4fQ4kO3O3O3O3Q3RO2SGtQ3EQ3FQGtQ3EQ3FQ3GQ3HQ18Q8LQ3HQ18Q5oQ3HQ18Q5pQ3HQ18Q76Q3HQ18Q4fQ4hO3O3SGuO3O3O3Q3RO2SGvQ3EQ3FQGvQ3EQ3FQ3GQ3HQ18Q5}Q3HQ18Q5oQ3HQ18Q5pQ3HQ18Q76Q3TO3SGwO3O3O3Q3RO2SGxQ3EQ3FQGxQ3EQ3FQ3GQ3HQ18Q5}Q3HQ18Q5nQ3HQ18Q5tQ5~O3O3SGyO3Q3RO2SGzQ3EQ3FQGzQ3UQ3FO1O3O3O3O3O3O3O3O3Q12Q3FO1Q3VQ18Q3VQ18Q3VQ18Q3VQ18Q64f8Q4oQ18O1O4SG{f4QC2O4f2QC1O4f1Q3VQ18Q4oQ18O1f3Q3VQ18Q4pf8Q4oQ18O1O4O4O4Q3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q8UQ3aQ3\Q18O1Q3]Q3^Q3^Q3_Q69Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3gQ18Q1XO2SG|Q3lQ3eO4Q3iO7SG}O7SG~O7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q6;Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3gQ18Q1IQERO1O2SH0Q3lQ8ZO4Q3iO7O7Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q8[Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18QH0Q3lQ3eO4Q3iO7O7O7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q>XQ3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3kQ3lQETO4Q3iO7O7Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18QETQ3nQ3eO4Q3iO7Q>YO7O7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3hQ3lQH0O4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q4{Q3lQ3tQ18QG|Q3uO3SH1O4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_g02@gSH2Q3\Q18O1Q3]Q3^Q3^Q3_Q7@O6SH3Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_QH3Q3pQ3^O1QC;O8O8O8O8O8O8O8Q3xQ3}pB2123pB2124pB2125pB0126pB0127pB0128pB012JpB012KpB012OpB012PpB012WpB012LpB012MpB012NpB012QpB012lpB012sp-0p-0p-0p-0p-0p-0Q18Q18Q18Q18Q18Q18Q18Q18Q8iQ8nQ2oQ1Rf>Q15Q18f2Q24O3O2Q1RQG\f?O2O2QC=QC?Q15Q18f:Q1TO3QF1pB1000SH4Q15Q18f;Q1TO3QF1pB1000SH5Q?yQ15Q18f<QC>O3Q83Q8tpB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1126pB1127pB1128pB112JpB112KpB112OpB112PpB112WpB112LpB112MpB112NpB112QpB112lpB112sf0Q>gQG[Q1SQ1bQ1bQ1FQ1Lp+01NO2SH6Q1rO2Q1bQ1FQ1LQ1MQ1Lp+01NO2SH7O2SH8Q1GQ1JO1O2O2SH9Q1TO2Q1VQ1TQH9O2Q1SQH6Q1TO2Q15Q18f=QH6O3f?f=Q1ep+01JQ24O2Q1ufnO1QH8QH6Q1uQ1vQ13p+01JO2O1fAf>f@fBfJfMfQf[flfmf6OHpB2129pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212RpB212SpB212@pB212ApB212BpB212Ci365cstr5pB2136pB212rpB212\pB212ZpB212UpB212DpB212EpB212FpB212]i376heq_v0pB2137pB212GO4pB212Hi385heq_vpB2138QBOQGBQFCO2eO5Q1xQ13f0fiO3fVf1f0O2Q22Q2BQ13QAbQ13QGBfkQ1>O4SH:O2Q15Q13f2QH:O3SH;eQH;Q2BQ13Q2>Q1aQ9xO1Q2AO2SH<O2Q15Q13fQQH<O3SH=eQH=Q2FQBOQ1>f4O2Q1VQ1TQ1uf4O1O2Q2OQ13Q18QBOQ1uQ1VQBQQ1>Q1TQ2BQ18Q1TO2SH>f4Q1uf4O1Q6`O<Q2[Q15Q13fRQ2>Q1aQ8wO1SH?Q2AO2SH@O3SHAQ15Q18Q1ufRO1Q1bQCbQ1rO2O3SHBQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^fRQ1ufRO1Q2BQ18Q1ufRO1O2QH@Q1bQ2WQ8wO1SHCQ1rO2Q2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQH?QHCQ2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ8wQ8wQ2BQ18Q8wO2O<Q2AQ1rQ2ZOBO<f0O4QHBQ2[Q15Q13f5QAbQ13QGBfnQ1>O4SHDO3SHEQ15Q18Q1uf5O1Q1uQHDO1SHFO3SHGQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^f5Q1uf5O1Q2BQ18Q1uf5O1O2SHHQHDQHFQ2BQ18QHFO2O<f2O4QHGQ2[Q1yf6Q21O2Q1SQ1uf6O1Q;MO2SHIQ2OQ13Q18Q1yQ1uQ1SQ;Of6Q1uf6O1Q2BQ18Q1uf6O1O2SHJQ21Q;MQ;PO<f4O4QHIQ2[Q15Q13Q1vQ13Q1ffqO1O2SHKQ2?O3Q15Q18Q1uQHKO1SHLQ1iO3SHMQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^QHKQHLQ2BQ18QHLO2Q2?Q1iQ;ZO<fLO4QHMQ2[Q15Q13Q=DQ1aQE[O1SHNO3Q15Q18Q=EQ2LQ1TQE[O2O3SHOQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q=DQ=EQ2BQ18Q=EO2SHPQHNQ2WQE[O1Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQE[QE[Q2BQ18QE[O2O<O<fWO4QHOQ2jQDnO1Q1SQ1TQDoO2Q2jQ1vQ13Q6XQ13fXfsO3SHQO2SHRO1Q1SQ1TQ1uQHRO1O2Q2jQAbQ13QGBftQ1>O4SHSO1Q1SQ1TQ1uQHSO1O2Q2jfZO1Q1SQ1TQ1ufZO1O2Q2jf=O1Q:OQ2jQ1vQ13Q1ffxO1O2SHTO1Q1SQ1TQ1uQHTO1SHUO2Q2jQ1vQ13Q7XQ13f]fxO3O2SHVO1Q1SQ1TQ1uQHVO1O2Q2mQ1TQG_O2Q2oQ1RQ1VQ1TQG_O2Q15Q18QG`QG_O3O2Q1RQ1SQG_Q1TO2Q15Q18QG`Q1TO3O2O2Q2LQ1TQ1bQ1bQBKQ1rO2Q1bQEFQ1GQ1JO1O2O2O2Q18Q2mQ1TQBxO2Q2oQ1RQ1VQ1TQBxO2Q15Q18QGbQBxO3O2Q1RQ1SQBxQ1TO2Q15Q18QGbQ1TO3O2O2Q2LQ1TQClO2Q18Q1RQ1SQ1TQ1FQ1QQ1MQ1LQCCO2O2SHWO2Q1VQHWQ1]O2Q1VQ1TQ1ufEO1O2frQ1SQ1TQGfO2SHXQ1VQ1FQ1QQ1MQ1LQGhO2O2Q1]O2Q1RQ1SQ1TQ1FQ1LQ1MQ1Lp+01FO2SHYO2SHZO2Q1VQHZQ1ZO2Q1VQ1TQ1ufIO1O2SH[fwQ1SQ1TQGnO2SH\Q1VQ1FQ1LQ1MQ1Lp+01IO2SH]O2SH^Q1ZO2Q1RQ1SQ1TQ1FQ1Lp+01JO2SH_O2SH`Q1VQH_Q1ZO2SHaQ1VQ1TQ1ufMO1O2SHbf|Q1SQ1TQGrO2SHcQ1VQ1FQ1Lp+01MO2SHdQ1ZO2Q18Q3UQ3FO1Q12Q3FO1Q:?Q3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q8bQ3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_QH2Q3\Q18O1Q3]Q3^Q3^Q3_Q3oO6Q3pQ3^O1Q<LO8O8Q3xQ3}pB2123pB2124pB2125pB0126Q18Q7ZQ53QF1pB1000Q7FpB1000pB1000pB1126f0Q1ufQO1fCfRO3pB2129pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212@pB212ApB212BpB212CpB2136pB212rpB212\pB212ZpB212UpB212DpB212EpB212FpB212]i393Hv0pB2139pB2137pB212GO4pB212HpB2138QBOQ1>f2O2g02AKQ1eflO1Q;>Q<IQ21Q2BQ13QGOO2QGPeSHeQGPQ2BQ13QH@O2QHAeSHfQHAQ2[Q15Q13fSQ2>Q1aQ:4O1SHgQ2AO2SHhO3SHiQ15Q18Q1ufSO1Q1bQE@Q1rO2O3SHjQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^fSQ1ufSO1Q2BQ18Q1ufSO1O2QHhQ1bQ2WQ:4O1SHkQ1rO2Q2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQHgQHkQ2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ:4Q:4Q2BQ18Q:4O2O<Q2AQ1rQ2ZOBO<f0O4SHlQHjQ2[Q15Q13f6QAbQ13QGBfoQ1>O4SHmO3SHnQ15Q18Q1uf6O1Q1uQHmO1SHoO3SHpQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^f6Q1uf6O1QHJQHmQHoQ2BQ18QHoO2O<f2O4SHqQHpQ2[QBOQ1>f7O2Q1VQ1TQ1uf7O1O2SHrQ2OQ13Q18QBOQ1uQ1VQBQQ1>Q1TQH>f7Q1uf7O1Q7dO<f4O4SHsQHrQ2[Q1yf8Q21O2Q1SQ1uf8O1Q;MO2SHtQ2OQ13Q18Q1yQ1uQ1SQ;Of8Q1uf8O1Q9JQ21Q;MQ;PO<f6O4SHuQHtQ2[Q15Q13Q1vQ13Q1ffsO1O2SHvQ2?O3Q15Q18Q1uQHvO1SHwQ1iO3SHxQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^QHvQHwQ2BQ18QHwO2Q2?Q1iQ;ZO<fNO4SHyQHxQ2[Q15Q13Q1vQ13fsO2SHzQ1aQ1bQ1bQ>IQ1rO2Q1bQBEQ1GQ1JO1O2O2SH{O1SH|O3Q15Q18Q1uQHzO1SH}Q2LQ1TQH{O2O3SH~Q2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^QHzQH}Q2BQ18QH}O2QH|Q2WQH{O1Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQH{QH{Q2BQ18QH{O2O<O<fYO4SI0QH~Q2jQ1vQ13ftO2SI1O1SI2Q1SQ1TQ1uQI1O1SI3O2SI4Q2jQ1vQ13Q6XQ13fZfuO3O2SI5O1SI6Q1SQ1TQ1uQI5O1O2SI7Q2jQAbQ13QGBfvQ1>O4SI8O1SI9Q1SQ1TQ1uQI8O1O2SI:Q2jf\O1Q1SQ1TQ1uf\O1O2SI;Q2jf?O1Q1SQ1TQ1uf?O1O2SI<Q2jQ1vQ13Q1ffzO1O2SI=O1SI>Q1SQ1TQ1uQI=O1O2SI?Q2jQ1vQ13Q7XQ13f_fzO3O2SI@O1SIAQ1SQ1TQ1uQI@O1O2SIBQ2mQ1TQ1bQ1bQBxQ1rO2Q1bQ1FQ1LQ1MQ1Lp+01@O2O2Q1GQ1JO1O2O2SICO2SIDQ2oQ1RQ1VQ1TQICO2Q15Q18Q2LQ1TQICO2SIEQICO3O2Q1RQ1SQICQ1TO2Q15Q18QIEQ1TO3O2O2SIFQ2LQ1TQ1bQEHQ1bQ1FQ1LQGcO2Q1GQ1JO1O2O2O2SIGQ18Q2mQ1TQCAO2SIHQ2oQ1RQ1VQ1TQCAO2Q15Q18Q2LQ1TQCAO2SIIQCAO3O2Q1RQCHQ15Q18QIIQ1TO3O2O2SIJQ2LQ1TQDyO2SIKQ18Q1RQHXQGgQ15Q18QELQ1uQ1vQ13Q6XQ13fep+01AO3SILO2O1O3ftQ1SQ1TQ1FQ1QQ1MQ1LQHYO2O2SIMO2SINQ1VQ1FQ1QQ1MQ1LQGkO2O2SIOQ1]O2SIPQ1RQH\QGoQ15Q18Q1bQGpQ1rO2SIQQ1uQ1vQ13Q6XQ13fip+01EO3O2O1O3fyQ1SQ1TQ1FQ1LQ1MQ1Lp+01JO2SIRO2SISO2SITQ1VQ1FQ1LQ1MQ1Lp+01KO2O2SIUQ1ZO2SIVQ1RQHcQGsQ15Q18Q1bQHdQ1rO2Q1uQ1vQ13Q6XQ13fmp+01IO3O2O1O3f~Q1SQ1TQH6O2SIWQ1VQ1FQ1Lp+01OO2SIXQ1ZO2SIYp-0p-0Q18Q18Q18Q18Q18Q18Q18Q18Q3EQ3FQ4mQ3EQ3FQ4mQ<JO3O3Q12Q3FO1Q3VQ18Q3Xf1Q3VQ18QC1f3Q3VQ18Q3VQ18Q8Sf5Q4oQ18O1O4f4Q64O4O4O4Q3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q<LQ67O7SIZQC4O7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q6=Q3lQ3gQ18Q1hO2O4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_QC:Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_QH2Q3\Q18O1Q3]Q3^Q3^Q3_Q6:O6SI[Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_QI[Q3pQ3^O1Q<OO8O8O8O8O8Q3xQ3}pB2123pB2124pB2125pB0126pB0127pB0128pB012JpB012KpB012OpB012PpB012WpB012LpB012Mp-0p-0Q18Q18Q18Q18Q18Q18Q18Q18Q2oQ1RQ<Pf8O2Q8hO2SI\Q15Q18f4f8O3Q15Q18f6Q7KO3Q8lQF1pB1000SI]Q15Q18f9Q1TO3QF1pB1000SI^Q15Q18f6Q9:O3Q15Q18f9Q1bQ54Q9=O2O3Q15Q18f;Q38O3Q8sQ15Q18Q6Jf:O3pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1126pB1127pB1128pB112JpB112KpB112OpB112PpB112WpB112LpB112Mf0Q1SQ1FQ1Lp+01QO2SI_Q1TO2Q15Q18f=QI_O3f?f=Q1ep+01MQ24O2SI`Q1ufqO1Q1uQ1vQ13p+01MO2O1Q1FQ1LQ1MQ1Lp+01QO2O2SIaQ1uQ1vQ13Q6XQ13fqp+01MO3O2O1QI_f>fHfMfTf^fnfofpf6OCpB2129pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212@pB212ApB212BpB212CpB2136pB212rpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB2139i3:6Hvpos0pB213:pB2137pB212GpB212HpB2138Q18Q1RQ7ZQ1Vf0Q8xO2O2Q47Q18Q1efnf1O2SIbQ18Q15Q18Q1efof2O2f0O3pB012VQ2BQ18QIbO2Q1eQ6XQ13fSfnO3SIcf1O2Q91fSfnf1Q2BQ13QHDO2SIdQHEQ2BQ13Q2>Q1aQ:bO1SIeQ2AO2SIfO2SIgQ15Q13fTQIfO3SIhQ2[Q15Q13fUQ2>Q1aQ;BO1SIiQ2AO2SIjO3SIkQ15Q18Q1ufUO1Q1bQG8Q1rO2SIlO3SImQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^fUQ1ufUO1Q2BQ18Q1ufUO1O2SInQIjQIlQ2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQIiQG8Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ;BQ;BQ2BQ18Q;BO2O<SIoQ2AQ1rQ2ZOBO<f0O4QImQ2[Q15Q13f8QGVO3Q15Q18Q1uf8O1QGWO3SIpQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^f8Q1uf8O1Q9JQGVQGWQ2BQ18QGWO2O<f2O4SIqQIpQ2[QBOQ1>f9O2Q1VQ1TQ1uf9O1O2SIrQ2OQ13Q18QBOQ1uQ1VQBQQ1>Q1TQH>f9Q1uf9O1Q:GO<f6O4SIsQIrQ2[Q1yf:Q21O2Q1SQ1uf:O1Q;MO2SItQ2OQ13Q18Q1yQ1uQ1SQ;Of:Q1uf:O1Q:sQ21Q;MQ;PO<f8O4SIuQItQ2[Q15Q13QGXQ2?O3Q15Q18QGYQ1iO3SIvQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^QGXQGYQ2BQ18QGYO2Q2?Q1iQ;ZO<fPO4SIwQIvQ2[Q15Q13Q@0Q1aQ?~O1SIxO3SIyQ15Q18Q@1Q2LQ1TQ?~O2SIzO3SI{Q2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q@0Q@1Q2BQ18Q@1O2SI|QIxQIzQ2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ?~Q?~Q2BQ18Q?~O2O<SI}O<f[O4QI{Q2jQ>iO1SI~Q1SQ1TQ>jO2SJ0Q2jQ1vQ13Q6XQ13f\fwO3O2SJ1O1SJ2Q1SQ1TQ1uQJ1O1O2SJ3Q2jQAbQ13QGBfxQ1>O4SJ4O1SJ5Q1SQ1TQ1uQJ4O1O2SJ6Q2jf^O1Q1SQ1TQ1uf^O1O2SJ7Q2jfAO1Q<8Q2jQ1vQ13Q1ff|O1O2SJ8O1SJ9Q1SQ1TQ1uQJ8O1O2SJ:Q2jQ1vQ13Q7XQ13faf|O3O2SJ;O1SJ<Q1SQ1TQ1uQJ;O1O2SJ=Q2mQ1TQCEO2SJ>Q2oQ1RQCGQ15Q18Q2LQ1TQCEO2SJ?QCEO3O2Q1RQCFQ15Q18QJ?Q1TO3O2O2SJ@Q2LQ1TQD~O2SJAQ18Q2mQ1TQ1FQ1Lp+01DO2SJBO2SJCQ2oQ1RQ1VQ1TQJBO2Q15Q18Q2LQ1TQJBO2SJDQJBO3O2Q1RQ1SQJBQ1TO2SJEQ15Q18QJDQ1TO3O2O2SJFQ2LQ1TQEKO2SJGQ18Q1RQCcQ1VfDQ1bQ1FQ1Lp+01FO2SJHQ1rO2SJIO2Q1RQ8AQ1VfEQ1ufgO1O2O2fCQ1RQ1SQ1TQ1FQ1QQ1MQ1LQGmO2O2SJJO2Q1VQJJQ1]O2Q1RQ1SQ1TfGO2Q1VfGQ1ufiO1O2O2fxQ1RQITQ1VQISQ1ZO2Q1RQ8GQ1VfIQ1ufkO1O2O2f{Q1RQHcQGsQ1RQ1SQ1TfKO2Q1VfKQ1ufmO1O2O2f~p-0Q18Q18Q18Q18Q18Q18Q18Q18Q3EQ3FQ3GQ3HQ18Q5tQ5yO3Q3RO2SJKQ3EQ3FQJKQ3EQ3FQJKQ3EQ3FQJKQ3UQ3FO1O3O3O3O3Q12Q3FO1Q3VQ18Q3VQ18Q3VQ18Q3VQ18Q64f5Q4oQ18O1O4f4QC2O4f2QC1O4f1Q3YO4Q3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q7;Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18QG|Q3lQ3qO4Q3iO7O7Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q67QG}O7O7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q96Q3lQH0O4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3hQ3lQH1O4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q8aQ3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q8bQ3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_QH3Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_QH3Q3pQ3^O1Q98O8O8O8O8O8O8O8Q3xQ99pB2123pB2124pB2125pB0126pB0127pB0128pB012JpB012KpB012OpB012PpB012WpB012Lp-0Q18Q18Q18Q18Q18Q18Q18Q18Q2oQ1RQ7FQ15Q18f6f2O3O2Q1Rf8Q8gO2SJLO2QEWQ15Q18f3Q7KO3Q9;Q9<QH4QH5Q15Q18f;Q?xO3Q15Q18f9QC>O3Q8upB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1126pB1127pB1128pB112JpB112KpB112OpB112PpB112WpB112Lf0Q1SQIXQ1TO2f;f9Q1ep+01KQ24O2Q1uQ1vQ13p+01KO2O1Q1FQ1LQ1MQ1Lp+01OO2SJMO2QIXQ1ufoO1fMf:fDfIf7f8fRf\fmfnf4OCpB2129n2001000000121000000n2001000000121000000n2001000000121000000n2001000000121000000pB212@pB212ApB212BpB212CpB2136pB212rpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB2139pB213:pB2137pB212GpB212HpB2138O4O6pB012[pB0120Q1dQ1eflO1Q1eQ<IO1Q1TQ;>O4ef3QHeQGPQHfQHAQ2FQ1RQ1yQ1=Q1>O1f5O2SJNQ1yf5Q21O2SJOO2Q1RQ1SQ1GQ1JO1Q1uf5O1O2SJPQ1SQ1uf5O1Q;MO2SJQO2g02CAQJNQJOQJPQJQQ2OQ13Q18Q1yQ1uQ1SQ;OQ1=Q1>O1Q1GQ1JO1Q?8f5Q1uf5O1QHHO<Q2OQ13Q18Q1yQ1uQ1SQ;Of5Q1uf5O1QHHQ21Q;MQ;PO<O6QHlQHjQHqQHpQHsQHrQHuQHtQHyQHxQI0QH~QI2QI4QI6QI7QI9QI:Q2jf\O1QI;Q2jf?O1QI<QI>QI?QIAQIBQIDQIFQIGQ18QIHQIJQIKQ18Q1RQHXQGgQ1RQ1SQ1GQ1JO1Q1ufGO1O2Q1SQ1ufGO1Q;MO2O2ftQINQIPQ1RQH\QGoQ1RQ1SQ1GQ1JO1Q1ufKO1O2Q1SQ1ufKO1Q;MO2SJRO2fyQITQIVQ1RQHcQGsQ1RQ1SQ1GQ1JO1Q1ufOO1O2Q1SQ1ufOO1Q;MO2O2f~QIWQIYQ18Q18Q3UQ3FO1Q12Q3FO1Q3VQ18Q3VQ18Q4oQ18O1f2Q3VQ18Q4oQ18O1f2Q3XO4O4f1Q4oQ18O1O4SJSQ3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_QCoQ3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q<LQ3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_QH3Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_QH3Q3pQ3^O1Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q4vQ3nQ3kO4Q3iO7QCoO7O8O8O8O8Q3xQ3}pB2123pB2124pB2125pB0126pB0127Q18Q18QCqQ3~Q>cQF1pB1000SJTQ4~QF1pB1000SJUQ1RQ1SQ1GQ1JO1f4O2Q1Sf4Q;MO2SJVO2pB1000pB1000pB1000pB1000pB1126pB1127f0QI`Q1ufSO1fJfKfTf^O6pB2129pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212@pB212ApB212BpB212CpB2136pB212rpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB2139pB213:pB2137pB212GO4pB212HpB2138O8Q15Q18g02CjQ1eflO1Q;>Q1uf3O1O3Q1ug02EOSJWQ<If3O2O1O3Q>mQ18QFeQ1aQ8xO1Q1TQ1efmO1QFfQ1uf4O1O5Q18Q15Q18f0Q1uQJWQIcf5O2O1O3pB012Vf0Q1Tf8Q1uf4O1Q2BQ13QAbQ13QGBfmQ1>O4SJXO2Q15Q13f4QJXO3Q2BQ13QHhO2QHiQ2[QIhQ15Q18Q1ufTO1Q1bQG6Q1rO2SJYO3SJZQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^fTQ1ufTO1Q2BQ18Q1ufTO1O2QIfQJYQ2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQIeQG6Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ:bQ:bQ2BQ18Q:bO2O<Q2AQ1rQ2ZOBO<f0O4QJZQ2[Q15Q13f7QAbQ13QGBfpQ1>O4SJ[O3SJ\Q15Q18Q1uf7O1Q1uQJ[O1SJ]O3SJ^Q2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^f7Q1uf7O1Q7dQJ[QJ]Q2BQ18QJ]O2O<f2O4QJ^Q2[QBOQ1>f8O2Q1VQ1TQ1uf8O1O2SJ_Q2OQ13Q18QBOQ1uQ1VQBQQ1>Q1TQH>f8Q1uf8O1Q9JO<f5O4QJ_Q2[Q1yf9Q21O2Q1SQ1uf9O1Q;MO2SJ`Q2OQ13Q18Q1yQ1uQ1SQ;Of9Q1uf9O1Q:GQ21Q;MQ;PO<f7O4QJ`Q2[Q15Q13Q1vQ13Q1fftO1O2SJaQ2?O3Q15Q18Q1uQJaO1SJbQ1iO3SJcQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^QJaQJbQ2BQ18QJbO2Q2?Q1iQ;ZO<fOO4QJcQ2[Q15Q13QI1Q1aQ1bQEAQ1bQBlQ1GQ1JO1O2O2SJdO1SJeO3Q15Q18QI3Q2LQ1TQJdO2SJfO3SJgQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^QI1QI3Q2BQ18QI3O2QJeQJfQ2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQJdQJdQ2BQ18QJdO2O<O<fZO4QJgQ2jQ@0O1Q1SQ1TQ@1O2Q2jQ1vQ13Q6XQ13f[fvO3O2SJhO1Q1SQ1TQ1uQJhO1O2Q2jQAbQ13QGBfwQ1>O4SJiO1Q1SQ1TQ1uQJiO1O2Q2jf]O1Q1SQ1TQ1uf]O1O2Q2jf@O1Q;cQ2jQ1vQ13Q1ff{O1O2SJjO1Q1SQ1TQ1uQJjO1O2Q2jQ1vQ13Q7XQ13f`f{O3O2SJkO1Q1SQ1TQ1uQJkO1O2Q2jQJWQ6XQ13faf|O3fCO2SJlO1Q1SQ1TQ1uQJlO1O2QJ>QJ@QJAQ18QJCQJFQJGQ18Q1RQINQ1VQIMQ1]O2Q1RQH[Q1SQ1ufIO1Q;MO2O2fvQ1RQH\QGoQ1RQ1VQ1TQ1ufKO1O2QJRO2fyQ1RQH`QHaQ1RQHbQ1SQ1ufMO1Q;MO2O2f|Q18Q18Q3UQ3FO1Q12Q3FO1QJSQ3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_QCoQ3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q<LQ3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_QH3Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_QH3Q3pQ3^O1Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q<LQCoO7O8O8O8O8Q3xQ99pB2123pB2124pB2125pB0126pB0127Q18Q18QCqQ3~QJTQJUQ1RQ?wQJVO2pB1000pB1000pB1000pB1000pB1126pB1127f0Q1ep+01IQ24O2Q1ufOO1fEfFfPfZO6pB2129n2001000000121000000n2001000000121000000n2001000000121000000pB212@pB212ApB212BpB212Ci3;5cstr6pB213;pB2136pB212rpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB2139pB213:pB2137pB212GpB212HpB2138O2O6Q15Q18Q1TQ1uQJWQ6XQ13fRfmO3f4O2O1O3Q91fSfnQ24QIdQHEeQHEQIgQIheQIhQ2[QIkQImQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^fUQ1ufUO1QInQIjQ1bQ2WQ;BO1SJmQ1rO2Q2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQIiQJmQIoQ2AQ1rQ2ZOBO<f0O4QImQIqQIpQIsQIrQIuQItQIwQIvQ2[QIyQI{Q2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q@0Q@1QI|QIxQ2WQ?~O1QI}O<f[O4QI{QI~QJ0QJ2QJ3QJ5QJ6Q2jf^O1QJ7Q2jfAO1Q<8QJ9QJ:QJ<QJ=Q2jQJWQ6XQ13fbf}O3fDO2SJnO1Q1SQ1TQ1uQJnO1O2Q2mQ1TQD~O2Q2oQ1RQE1Q15Q18QJAQD~O3O2Q1RQE0Q15Q18QJAQ1TO3O2O2Q2LQ1TQ1bQ1bQJBQ1rO2Q1bQ1FQ1LQGeO2SJoQ1GQ1JO1O2O2O2Q18Q2mQ1TQEKO2Q2oQ1RQ1VQ1TQEKO2Q15Q18QJGQEKO3O2Q1RQ1SQEKQ1TO2Q15Q18QJGQ1TO3O2O2Q2LQ1TQJHO2Q18Q1RQ1SQ1TQIOO2QIPQ1RQEPQ1VQ24Q1ufhO1O2O2fwQ1SQ1TQ1FQ1QQ1MQ1LQH]O2O2O2Q1VQ1FQ1QQ1MQ1LQIRO2O2SJpQ1]O2SJqQ1RQ1SQ1TQIUO2QIVQ1RQEPQ1VQ24Q1uflO1O2O2f|Q1SQ1TQ1FQ1LQ1MQ1Lp+01MO2SJrO2O2Q1VQH8Q1ZO2SJsQ1RQ1SQ1TQIXO2QIYQ1RQEPQ1VQ24Q1ufpO1O2O2p+01BQ1SQ1TQI_O2Q1VQ1FQ1Lp+01RO2SJtQ1ZO2SJup-0Q18Q18Q18Q18Q18Q18Q18Q3EQ3FQ3GQ?nQ3RO2SJvQ3EQ3FQJvQ3EQ3FQ?pQ3EQ3FQ?pQ3UQ3FO1O3O3O3O3Q12Q3FO1Q3VQ18Q3VQ18Q3VQ18Q3VQ18Q62f7Q4oQ18O1O4f7Q3VQ18Q64f7Q4oQ18O1O4SJwO4f2Q4oQ18O1O4f1Q3VQ18Q3VQ18Q4oQ18O1f7Q4pO4f3Q4qO4O4Q3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q3jQ3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18QG|Q3lQ3hO4Q3iO7O7Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q4uQG}O7O7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q6=Q3lQH0O4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3kQ3lQH1O4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_QI[Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_QI[Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q6?Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q6@Q3pQ3^O1QEVO8O8O8O8O8O8O8Q3xQ3}pB2123pB2124pB2125pB0126pB0127pB0128pB012JpB012KpB012OpB012PpB012Lp-0Q18Q18Q18Q18Q18Q18Q18Q6CQ<SQ15Q18f2Q38O3Q6EQF1pB1000QI]Q6LQ<TQEZpB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1126pB1127pB1128pB112JpB112KpB112OpB112PpB112Lf0Q1SQ1FQ1Lp+01TO2SJxQ1TO2f?f=Q1ep+01PQ24O2Q1uQ1vQ13p+01PO2O1Q1FQ1LQ1MQ1Lp+01TO2O2QJxQ1uftO1f>fIfNfWfafrfsf6O@pB2129pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212@pB212ApB212BpB212CpB213;pB2136pB212rpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB2139pB213:pB2137pB212GpB212HpB2138O4Q15Q18Q1eQIcQ24O2Q1efnQ24O2O3Q2BQ13QHmO2QHneSJyQHnQ2BQ13QIjO2QIkeSJzQIkQ2FQ15Q13QAbQ13Q2@Q6XQ13fVfqO3Q1>O4SJ{QAbQ13Q2@fqQ1>O4SJ|O3Q15Q18Q1uQJ{O1SJ}Q1uQJ|O1SJ~O3Q2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^QJ{QJ}Q2BQ18QJ}O2QJ|QJ~Q2BQ18QJ~O2O<Q2[Q15Q13fVQ2>Q1aQ=BO1SK0Q2AO2SK1O3SK2Q15Q18Q1ufVO1Q1bQF[Q1rO2O3SK3Q2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^fVQ1ufVO1Q2BQ18Q1ufVO1O2SK4QK1Q1bQ2WQ=BO1SK5Q1rO2Q2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQK0QK5Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ=BQ=BQ2BQ18Q=BO2O<Q2AQ1rQ2ZOBO<f0O4SK6QK3Q2[Q15Q13f9QAbQ13QGBfrQ1>O4SK7O3Q15Q18Q1uf9O1Q1uQK7O1SK8O3SK9Q2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^f9Q1uf9O1Q:GQK7QK8Q2BQ18QK8O2O<f2O4SK:QK9Q2[QBOQ1>f:O2Q1VQ1TQ1uf:O1O2SK;Q2OQ13Q18QBOQ1uQ1VQBQQ1>Q1TQH>f:Q1uf:O1Q:sO<f7O4QK;Q2[Q1yf;Q21O2Q1SQ1uf;O1Q;MO2SK<Q2OQ13Q18Q1yQ1uQ1SQ;Of;Q1uf;O1Q;UQ21Q;MQ;PO<f9O4QK<Q2[Q15Q13Q1vQ13Q1ffvO1O2SK=Q2?O3Q15Q18Q1uQK=O1SK>Q1iO3SK?Q2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^QK=QK>Q2BQ18QK>O2Q2?Q1iQ;ZO<fQO4QK?Q2[Q15Q13Q>iQ1aQ1bQ1bQ>hQ1rO2Q1bQ>kQ1GQ1JO1O2O2SK@O1SKAO3Q15Q18Q>jQ2LQ1TQK@O2O3SKBQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^Q>iQ>jQ2BQ18Q>jO2QKAQ2WQK@O1Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQK@QK@Q2BQ18QK@O2O<O<f\O4QKBQ2jQ1vQ13fwO2SKCO1Q1SQ1TQ1uQKCO1SKDO2Q2jQAbQ13Q2@fxQ1>O4SKEO1Q1SQ1TQ1uQKEO1O2Q2jQ1vQ13Q6XQ13f^fyO3O2SKFO1SKGQ1SQ1TQ1uQKFO1O2SKHQ2jQAbQ13Q2@Q6XQ13f_fzO3SKIQ1>O4SKJO1SKKQ1SQ1TQ1uQKJO1O2SKLQ2jQAbQ13QGBf{Q1>O4SKMO1SKNQ1SQ1TQ1uQKMO1O2SKOQ2jfaO1Q1SQ1TQ1ufaO1O2SKPQ2jfDO1Q?MQ2jQ1vQ13Q1fp+01@O1O2SKQO1SKRQ1SQ1TQ1uQKQO1O2SKSQ2jQ1vQ13Q7XQ13fdp+01@O3O2SKTO1SKUQ1SQ1TQ1uQKTO1O2SKVQ2jQJWQILfGO2SKWO1SKXQ1SQ1TQ1uQKWO1O2SKYQ2mQ1TQ1bQJIQ1bQHZQ1GQ1JO1O2O2SKZO2SK[Q2oQ1RQ1VQ1TQKZO2Q15Q18Q2LQ1TQKZO2SK\QKZO3O2Q1RQ1SQKZQ1TO2Q15Q18QK\Q1TO3O2O2SK]Q2LQ1TQ1bQ1bQ1FQ1Lp+01GO2Q1rO2Q1bQGlQ1GQ1JO1O2O2O2SK^Q18Q2mQ1TQ1FQ1Lp+01HO2SK_O2SK`Q2oQ1RQ1VQ1TQK_O2Q15Q18Q2LQ1TQK_O2SKaQK_O3O2Q1RQ1SQK_Q1TO2Q15Q18QKaQ1TO3O2O2SKbQ2LQ1TQGpO2SKcQ18Q1RQ1SQ1TQJpO2SKdQJqQ15Q18Q1uQAbQ13Q2@Q6XQ13fkp+01GO3Q1>O4O1Q1uQAbQ13Q2@p+01GQ1>O4O1O3fzQ1SQ1TQ1FQ1QQ1MQ1LQ1MQ1Lp+01LO2O2O2SKeO2SKfQ1VQ1FQ1QQ1MQ1LQJrO2O2Q1]O2SKgQ1RQ1SQ1TQH8O2SKhQJsQ15Q18Q1uQAbQ13Q2@Q6XQ13fop+01KO3Q1>O4O1Q1uQAbQ13Q2@p+01KQ1>O4O1O3p+01@Q1SQ1TQ1FQ1LQ1MQ1Lp+01PO2O2SKiO2SKjQ1VQIaQ1ZO2SKkQ1RQ1SQ1TQJtO2SKlQJuQ15Q18Q1uQAbQ13Q2@Q6XQ13fsp+01OO3Q1>O4O1Q1uQAbQ13Q2@p+01OQ1>O4O1O3p+01EQ1SQ1TQJxO2SKmQ1VQ1FQ1Lp+01UO2Q1ZO2SKnp-0p-0Q18Q18Q18Q18Q18Q18Q18Q18Q18Q3EQ3FQ3GQ?mQ3RO2SKoQ3EQ3FQKoQ3EQ3FQKoQ3EQ3FQKoQ3UQ3FO1O3O3O3O3Q12Q3FO1Q3VQ18Q3VQ18Q3VQ18Q4pf4Q62O4f2Q3VQ18Q3VQ18Q8Sf9Q4oQ18O1O4f9Q>RO4O4f1Q3VQ18Q4oQ18O1f3Q3VQ18Q4oQ18O1f9Q64O4O4O4Q3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q>SQ3aQ3\Q18O1Q3]Q3^Q3^Q3_Q6;Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3gQ18QA9O2SKpQ3lQ3eO4Q3iO7O7O7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q96Q3lQ3gQ18Q1IQ4zO1O2SKqO4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q4sQ3lQ3tQ18QKpQ3uO3O4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3mQ3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_QH2Q3\Q18O1Q3]Q3^Q3^Q3_Q8\O6SKrQ3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_QKrQ3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q97Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q>^Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q8cQ3pQ3^O1Q3mO8O8O8O8O8O8O8O8O8Q3xQ3}pB2123pB2124pB2125pB0126pB0127pB0128pB012JpB012KpB012OpB012PpB012WpB012kpB012LpB012Mp-0p-0Q18Q18Q18Q18Q18Q18Q18Q18Q18Q>`Q15Q18f5f9O3Q15Q18f7Q6JO3Q15Q18f3f4O3QH4QH5Q8qQ8rQ>dQ15Q18f9f:O3pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1126pB1127pB1128pB112JpB112KpB112OpB112PpB112WpB112kpB112LpB112Mf0Q1SQ1FQ1Lp+01WO2SKsQ1TO2SKtQ15Q18f=QKsO3SKuf?f=Q1ep+01SQ24O2SKvQ1ufwO1Q1uQ1vQ13p+01SO2O1SKwQ1FQ1LQ1MQ1Lp+01WO2O2SKxQKsQ1uQAbQ13Q2@p+01SQ1>O4O1Q1uQAbQ13Q2@Q6XQ13fwp+01SO3SKyQ1>O4O1f>fKfPfSfZfdfufvf6ODpB2129pB012:pB012;f1f0O2n2001000010121000000pB012<pB012=f1f0O2n2001000010121000000pB012>pB012?f1f0O2n2001000010121000000pB212@pB212ApB212BpB212Ci3<5cstr8pB213<i3=5cstr7pB213=pB213;pB2136pB212rpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB2139pB213:pB2137pB212GO4pB212HpB2138Q15Q13QAbQ13Q2@Q6XQ13fTfoO3SKzQ1>O4SK{f6O3ei3>3HzfpB213>Q15Q13QAbQ13Q2@QIcQ1>O4f5O3Q>mQ13QK{Q13Q1xQ13f0Q<UO3i3?1vpB013?QBNQ13Q2@QKzQ1>Q47Q13Q5AfTQ:kO2Q13QBOQ2@f0O2pB012IQJyQHnQJzQIkQ2FQBOQ2@Q5AfVQ=DO2SK|O2Q1VQ24Q5DQ1ufVO1Q=EO2SK}O2Q2OQ13Q18QBOQ1uQ1VQBQQ2@Q24QGJQK|QK}Q2TQ13Q13Q13Q18Q18Q18Q5FQ1uQ1uQ1uQ5DQ5GfVQ1ufVO1QK4Q=DQ=EQHPOBO<QK6QK3QK:QK9Q2[Q15Q13QAbQ13Q2@QHQQ1>O4SK~f:O3Q15Q18Q1uQK~O1SL0Q1uf:O1O3SL1Q2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^QK~QL0Q2BQ18QL0O2f:Q1uf:O1Q:sO<f4O4QL1Q2[QBOQ1>f;O2Q1VQ1TQ1uf;O1O2SL2Q2OQ13Q18QBOQ1uQ1VQBQQ1>Q1TQH>f;Q1uf;O1Q;UO<f8O4QL2Q2[Q1yf<Q21O2Q1SQ1uf<O1Q;MO2SL3Q2OQ13Q18Q1yQ1uQ1SQ;Of<Q1uf<O1Q;uQ21Q;MQ;PO<f:O4QL3Q2[Q15Q13Q1vQ13Q1ffwO1O2SL4Q2?O3Q15Q18Q1uQL4O1SL5Q1iO3SL6Q2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^QL4QL5Q2BQ18QL5O2Q2?Q1iQ;ZO<fRO4QL6Q2[Q15Q13QKCQ1aQ1bQ1bQBHQ1rO2Q1bQBpQ1GQ1JO1O2O2SL7O1SL8O3Q15Q18QKDQ2LQ1TQL7O2O3SL9Q2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^QKCQKDQ2BQ18QKDO2QL8Q2WQL7O1Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQL7QL7Q2BQ18QL7O2O<O<f]O4QL9Q2jQ1vQ13fxO2SL:O1Q1SQ1TQ1uQL:O1SL;O2QKGQKHQKKQKLQKNQKOQ2jfaO1QKPQ2jfDO1Q?MQKRQKSQKUQKVQKXQKYQ5WQ1uffO1QGjO2Q2oQ1RQ1VQ1uffO1QGjO2Q15Q18Q5DQ1uffO1QGjO2SL<Q1uffO1O3O2Q1RQ1SQGjQ1uffO1O2Q15Q18QL<QGjO3O2O2Q5DQ1ufgO1Q1uQ1vQ13p+01CO2O1O2Q18Q2mQ1TQ1bQ1bQK_Q1rO2Q1bQGnQ1GQ1JO1O2O2SL=O2Q2oQ1RQ1VQ1TQL=O2Q15Q18Q2LQ1TQL=O2SL>QL=O3O2Q1RQ1SQL=Q1TO2Q15Q18QL>Q1TO3O2O2Q2LQ1TQ1bQIQQ1bQH^Q1GQ1JO1O2O2O2Q18Q2mQ1TQH_O2Q2oQ1RQ1VQ1TQH_O2Q15Q18Q2LQ1TQH_O2SL?QH_O3O2Q1RQ1SQH_Q1TO2Q15Q18QL?Q1TO3O2O2Q2LQ1TQGqO2Q18Q1RQKfQ1VQKeQ1]O2Q1VQ24f5O2f|Q1SQ1TQ1FQ1QQ1MQ1LQH7O2O2O2Q1VQ1FQ1QQ1MQ1LQJMO2O2Q1]O2Q1RQKjQ1VQKiQ1ZO2Q1VQ24f9O2p+01BQ1SQ1TQ1FQ1LQ1MQ1Lp+01RO2O2O2Q1VQ1FQ1LQ1MQ1Lp+01SO2O2Q1ZO2Q1RQKmQ1VQJxQ1ZO2Q1VQ24f=O2p+01GQ1SQ1TQ1FQ1Lp+01VO2O2Q1VQKsQ1ZO2p-0p-0p-0p-0p-0Q18Q18Q18Q18Q18Q18Q18Q18Q3EQ3FQGtQ3EQ3FQGtQ3EQ3FQGtQ3EQ3FQGtQ3EQ3FQ3GQ3HQ18Q8LQ?nO3SL@Q3RO2SLAQ3EQ3FQLAQ3EQ3FQ3GQ3HQ18Q8LQ3HQ18Q5oQ3HQ18Q5sQGuO3O3O3Q3RO2SLBQ3EQ3FQLBQ3EQ3FQ3GQ3HQ18Q3IQ18Q20O2SLCQ3HQ18Q5oQ3HQ18Q5sQGwO3O3O3Q3RO2SLDQ3EQ3FQLDQ3EQ3FQ3GQ3HQ18QLCQL@O3Q3RO2SLEQ3EQ3FQLEQ3EQ3FQLEQ3EQ3FQLEQ3EQ3FQ3GQ3HQ18QLCQGyO3Q3RO2SLFQ3EQ3FQLFQ3UQ3FO1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q12Q3FO1Q3VQ18Q3VQ18Q4oQ18O1f2Q3VQ18Q4oQ18O1f8Q3VQ18Q8Sf6Q4oQ18O1O4O4O4f1Q3VQ18Q3VQ18QG{f8Q4oQ18O1O4f3Q66O4O4Q3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q3jQ3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q>\Q3lQ3hO4Q3iO7O7Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q67QC6O7O7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q69Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18QKqQ3lQ4xO4Q3iO7O7Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q6;Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18QKqQ3lQ3eO4Q3iO7O7O7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q8[Q6<O7Q3aQ3\Q18O1Q3]Q3^Q3^Q3_Q>XQ6>O7O7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q6=Q3lQKqO4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q4{Q3lQ3tQ18Q>\Q3uO3O4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_QH3Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_QH3Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q6?Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q4}Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3rQ3pQ3^O1QEUO8O8O8O8O8O8O8O8O8O8Q3xQ3}pB2123pB2124pB2125pB0126pB0127pB0128pB012JpB012KpB012OpB012PpB012WpB012LpB012MpB012NpB012QpB012lp-0p-0p-0p-0p-0Q18Q18Q18Q18Q18Q18Q18Q18Q2oQ1RQ3~Q15Q18f6f1O3O2QJLO2Q2oQ1Rf:Q15Q18f8Q52O3O2Q1Rf;Q8lO2O2Q2oQ1Rf=Q6GO2Q1Rf>Q6HO2O2Q15Q18f6f:O3QC?QH4QH5Q8qQ8rQ>dQ1VQ24f:O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1126pB1127pB1128pB112JpB112KpB112OpB112PpB112WpB112LpB112MpB112NpB112QpB112lf0Q1SQ1uQ1vQ13p+01UO2O1SLGQ1ufyO1O2Q1VQ1ufyO1QLGO2Q1SQ1bQ1bQ1FQ1Lp+01YO2SLHQ1rO2Q1bQ1FQ1LQ1MQ1Lp+01YO2O2SLIQ1GQ1JO1O2O2SLJQ1TO2Q1VQ1TQLJO2Q1SQLHQ1TO2f?f=Q1ep+01UQ24O2Q1ufyO1QLGQLIQLHfAf>f@fBfLfRf\fffwfxf6OGpB2129pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000i3@4z259pB213@i3A4H259pB213Ai3B4z258pB213Bi3C4H258pB213Ci3D4z257pB213Di3E4H257pB213EpB213=pB213;pB2136pB212rpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB2139pB213:pB212>pB2137pB212GO4pB212HpB2138Q1vQ13QKzO2Q6ZQ13fTfoO3O6O5f6f0O6i3F4H256pB213FQ1xQ13f5QIcO3g02FlQ1xQ13f6QKzO3g02GGSLKg02G_SLLQ13g02H=SLMQ<Uf7O4Q1>O2pB1000QLKQLLQ13QLMQKzf6O4Q1>O2SLNQ1xQ13f7Q<UO3pB1000g02H`Q13QLMQKzf6O4f0O4QLNQ2BQ13QJ[O2QJ\eQJ\Q2BQ13QK1O2QK2eQK2Q2[Q15Q13fWQ2>Q1aQ?jO1SLOQ2AO2SLPO3Q15Q18Q1ufWO1Q1bQF]Q1rO2O3SLQQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^fWQ1ufWO1Q2BQ18Q1ufWO1O2QLPQ1bQ2WQ?jO1SLRQ1rO2Q2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQLOQLRQ2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ?jQ?jQ2BQ18Q?jO2O<Q2AQ1rQ2ZOBO<f0O4QLQQ2[Q15Q13f:QAbQ13QGBfsQ1>O4SLSO3Q15Q18Q1uf:O1Q1uQLSO1SLTO3SLUQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^f:Q1uf:O1Q:sQLSQLTQ2BQ18QLTO2O<f2O4QLUQ2[QLKQLLQ13QLMQ6XQ13fYftO3f;O4SLVQ1>O2g02IASLWQ1uQLVO1SLXQ1TO2SLYQ2OQ13Q18QLKQ1uQLWg02I]QLVQLXQ2BQ18QLXO2Q1>Q1TQH>O<f4O4QLYQ2[QBOQ1>f<O2Q1VQ1TQ1uf<O1O2SLZQ2OQ13Q18QBOQ1uQ1VQBQQ1>Q1TQH>f<Q1uf<O1Q;uO<f9O4QLZQ2[Q1yf=Q21O2Q1SQ1uf=O1Q;MO2SL[Q2OQ13Q18Q1yQ1uQ1SQ;Of=Q1uf=O1Q<aQ21Q;MQ;PO<f;O4QL[Q2[Q15Q13QHTQ2?O3Q15Q18QHUQ1iO3SL\Q2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^QHTQHUQ2BQ18QHUO2Q2?Q1iQ;ZO<fSO4QL\Q2[Q15Q13QL:Q1aQG]O1SL]O3Q15Q18QL;QG^O3SL^Q2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^QL:QL;Q2BQ18QL;O2QL]Q2WQG]O1Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQG]QG]Q2BQ18QG]O2O<O<f^O4QL^Q2jQBuO1Q1SQ1TQBvO2Q2jQLLQ13QLMQKIfAO4SL_O1Q1SQ1TQ1uQL_O1O2Q2jQ1vQ13Q6XQ13f`f{O3O2SL`O1Q1SQ1TQ1uQL`O1O2Q2jQAbQ13QGBf|Q1>O4SLaO1Q1SQ1TQ1uQLaO1O2Q2jfbO1Q1SQ1TQ1ufbO1O2Q2jfEO1Q@qQ2jQ1vQ13Q1fp+01AO1O2SLbO1Q1SQ1TQ1uQLbO1O2Q2jQ1vQ13Q7XQ13fep+01AO3O2SLcO1Q1SQ1TQ1uQLcO1O2QK[QK]QK^Q18QK`QKbQKcQ18Q1RQKdQJqQF1fzQKfQKgQ1RQKhQJsQF1p+01@QKjQKkQ1RQKlQJuQF1p+01EQKmQKnp-0p-0p-0Q18Q18Q18Q18Q18Q18Q18Q18Q3EQ3FQ3GQ3HQ18Q5tQ5{O3Q3RO2SLdQ3EQ3FQLdQ3EQ3FQLdQ3EQ3FQLdQ3UQ3FO1O3O3O3O3Q12Q3FO1Q3VQ18Q3VQ18Q3VQ18QG{f8QC2O4f2Q3VQ18Q4qf3Q4oQ18O1O4SLeO4f1Q3VQ18Q3VQ18Q4oQ18O1f8Q4pO4f8QC1O4O4Q3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_QIZQG~O7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18QEQQ3lQH0O4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q8Wg02J?Q3eO4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18QESQ3lQH1O4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q3eQ3lQ8WO4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_QI[Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_QI[Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18QEQQ3lQ3tQ18Q3vQ7>O3O4Q3iO7SLfQ3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18QESQ3lQ3vO4Q3iO7SLgQ3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3sQ3pQ3^O1Q6;O8O8O8O8O8O8O8O8O8O8Q3xQ3}pB2123pB2124pB2125pB0126pB0127pB0128pB012JpB012KpB012OpB012PpB012WpB012LpB012MpB012Np-0p-0p-0Q18Q18Q18Q18Q18Q18Q18Q18QI\Q15Q18f3f8O3QLWf7Q1TO2Q15Q18f6Q6JO3Q15Q18Q1Tf9O3QI^QH4Q9?Q15Q18f;Q7KO3Q8sfDpB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1126pB1127pB1128pB112JpB112KpB112OpB112PpB112WpB112LpB112MpB112Nf0QF1QKtQKuf?f=Q1uQLLQ13QLMQKyfYO4O1QKvQ1ufwO1QKwQKxQKsf>fIfMfOfTfZfdfufvf6OEpB2129pB012YpB012:f1f0O2n2001000000121000000pB012;pB012<f1f0O2n2001000000121000000pB012=pB012>f1f0O2n2001000000121000000pB212@pB212ApB212BpB212CpB213;pB2136pB212rpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB2139pB213:pB212>pB2137pB212GpB212HpB2138pB212?i3G5Hvin'pB213Gi3H3HcvpB213HpB213Hi3I5HvpospB213Ii3J4Hv15pB213Ji3K4HvinpB213KpB213?O2i3L3HnepB013Lf0O1i3M1sn200113M00021012~1112IpB213Mi3N3HczpB213NQ15Q18Q1efdQ24O2Q1TO3Q2BQ13Q=]O2QFieQFiQ2[QF:Q15Q18Q1ufKO1Q1bQ@vQ1rO2O3SLhQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^fKQ1ufKO1Q2BQ18Q1ufKO1O2QF9Q1bQ2WQ9mO1SLiQ1rO2Q2TQ13Q13Q13Q18Q18Q18Q2UQ1uQ1uQ1uQ1bQ2VQF8QLiQ2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQ9mQ9mQ2BQ18Q9mO2O<Q2AQ1rQ2ZOBO<f0O4QLhQ2[Q15Q13Q1vQ13Q1ffhO1O2SLjQ2?O3Q15Q18Q1uQLjO1SLkQ1iO3SLlQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^QLjQLkQ2BQ18QLkO2Q2?Q1iQ;ZO<fCO4QLlQ2[Q15Q13QFrQ1aQB9O1SLmO3Q15Q18QFtQB:O3SLnQ2OQ13Q18Q15Q13O1Q1uQ15Q18O1Q2^QFrQFtQ2BQ18QFtO2QLmQ2WQB9O1Q2RQ18Q13Q18Q18Q1aQ18f0pB0121Q1uQ2WQ2XQB9QB9Q2BQ18QB9O2O<O<fNO4QLnQ2jQFCO1Q1SQ1TQFEO2Q2jQ1vQ13Q6XQ13fOfjO3O2SLoO1Q1SQ1TQ1uQLoO1O2Q2jfPO1Q1SQ1TQ1ufPO1O2Q2jQ1vQ13Q1ffmO1O2SLpO1Q1SQ1TQ1uQLpO1O2Q2jQ==O1Q1SQ1TQ=>O2Q2mQ1TQ:8O2Q2oQ1RQ::Q15Q18QG4Q:8O3O2Q1RQ:9Q15Q18QG4Q1TO3O2O2QFWQ18Q2mQ1TQ;BO2Q2oQ1RQ1VQ1TQ;BO2Q15Q18QG8Q;BO3O2Q1RQ;HQ15Q18QG8Q1TO3O2O2QF[Q18Q1RQBhQBCQF1fgQCeQCgQ1RQBoQBGQF1flQCiQCkQ1RQBwQBLQF1fqQCmQCnp-0p-0p-0Q18Q18Q18Q18Q18Q18Q18Q3EQ3FQ3GQ3HQ18Q4lQ3NO3Q3RO2SLqQ3EQ3FQLqQ3UQ3FO1O3O3Q12Q3FO1Q3VQ18Q3VQ18Q4oQ18O1f2QLeO4f1Q3VQ18Q3VQ18QJwf7Q4pO4f7Q63O4O4Q3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3`Q3\Q18O1Q3]Q3^Q3^Q3_Q<MQ3aQ3\Q18O1Q3]Q3^Q3^Q3_Q67Q8\O7O7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18QEQQ3lQ>\O4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18QESQ3lQ>]O4Q3iO7Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q6:Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_QI[Q3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_QLfQ3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_QLgQ3pQ3^O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3sQ3pQ3^O1Q69O8O8O8O8O8O8O8O8Q3xQ3}pB2123pB2124pB2125pB0126pB0127pB0128pB012JpB012KpB012OpB012PpB012LpB012MpB012Np-0p-0p-0Q18Q18Q18Q18Q18Q18Q18Q<RQ15Q18f3f7O3Q15Q18f5Q38O3Q6EQI]QEXQEYQ7LfApB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1126pB1127pB1128pB112JpB112KpB112OpB112PpB112LpB112MpB112Nf0QF1QJEQ15Q18f=QJBO3f?f=Q1ep+01@Q24O2Q1ufdO1Q1uQ1vQ13p+01@O2O1QJoQJBf>fFfHfJfQfbfcf6OBpB2129pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB213BpB213CpB213DpB213EpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB212GpB212Hi3O5Hz256pB213Oi3P3HfzpB213PO2pB012xi3Q2tEpB013Qf0O1Q15QE]QEhg02JfSLrO3QEjQEaQEbQEbQEaQEcQEcQ15QE]QLrQEeO3SLspB012vO2pB012wO2Q>mQE]QE`QExf7QLrf0O6Q15Q16Q14O1Q1DQ14QElQ1GQ1JO1Q26Q1TQE_O4O2QEyO3QEzQ16Q14O1Q14Q16Q14O1Q16Q14Q14f0f0QElQ1GQ1JO1Q26Q1TQE{O4SLtn10112j00021012000pB012~QErQEwf0O6Q15Q14QEqf^O3Q15Q14QLtf_O3Q>mQ14QElQ1GQ1JO1Q26Q1TQE}O4SLuQF2Q15Q18Q1oQLuO1Q1TO3Q15Q16Q14O1Q1jQ29QF3Q6SQ2;Q18Q27QF4Q1TQ28QElQ1GQ1JO1Q26Q1TQF5O4SLvO1Q1bQ1bQ1TQ2<QLvO1O2f0O2O4pB0120O5QF7O3QF;QF:QF@QF>QFBQFAQFGQFFQFIQFJQFLQFMQ2jfQO1QFNQFPQFRQFTQFUQFVQFXQFYQ18QFZQF\QF]Q18Q1RQDpQBjQF1fhQEBQECQ1RQDsQBqQF1fmQEEQEGQ1RQDvQByQF1frQEIQEJp-0Q3UQ3FO1Q12Q3FO1Q4oQ18O1Q3ZQ18O1Q3[Q3\Q18O1Q3]Q3^Q3^Q3_Q3bQ3\Q18O1Q3]Q3^Q3^Q3_Q3cQ18Q4vQ3lQ3eO4Q3iO7Q3pQ3^O1QF^O8Q3xQ3}pB2123pB2124pB2125pB012LSLwp-0Q15Q18Q1GQ1JO1Q1TO3f1pB1000pB112LSLxQFapB2129pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212@pB212ApB212BpB212CpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB212GpB212HpB0130pB0131f`f0fMf9O8pB012?f0O1pB212?pB2133O2pB012xQEbQEcQ15QE]QE\Q25Q1efdO1Q;3Q26QE}O5QEeO3g02LESLyQEbQEbQEaQEcQEcQ15QE]QEdf4f3O2QEeO3SLzpB012vO2pB012wf2QLyQEcQEcQ15QE]QEdf3f2O2SL{QEdf3f0O2O3SL|pB012vf1Q2BQE]QEdf2f1O2O2SL}O4O4pB012xpB012vpB012wf1f0O2n011200104011112{012112|12}f0O1pB212xpB2120QEaQEbQEbQEaQEcQEcQ15QE]QEhQEeO3pB012vO2pB012wO2QE\Q29Q18Q1ef`Q1bf0Q;1O2O2pB0120Q6yQ2;Q18Q27Q27fbQ1TQ28f^O1O3Q1TQ28f\O1Q1bQ1bQ1TQ2<f\O1O2f0O2O4pB0120O5QE]QE^Q15QE]QE\Q29Q18Q1efaQ1bf0Q5jO2O2pB0120SL~Q9gQ2;Q18Q27Q27fcQ1TQ28f_O1O3Q1TQ28f]O1Q1bQ1bQ1TQ2<f]O1O2f0O2O4pB0120SM0O5SM1f0O3QE]Q15QE]QE\Q29Q18Q1efcQ1bf0Q@WO2O2pB0120Q5<Q2;Q18Q27Q27feQ1TQ28faO1O3Q1TQ28f_O1Q1bQ1bQ1TQ2<f_O1O2f0O2O4pB0120SM2O5SM3f0O3Q2oQEaQEbQEbQEaQEcQEcQEfi3R3stDpB013RO2i3S2cDpB013SO2QEaQ11Q11Q15QE]f2QFcf0O1O3i3T2tDpB013TO2O2i3U3EPDpB113Uf1Q15QE]QE\Q29Q18Q1efbQ1bf0Q59O2O2pB0120SM4Q<zQ2;Q18Q27Q27fdQ1TQ28f`O1O3Q1TQ28f^O1Q1bQ1bQ1TQ2<f^O1O2f0O2O4pB0120SM5O5SM6QEiO3QEjQ2oQEaQEbQEbQEaQEcQEcQEkpB013RO2pB013SO2QEaQ11Q11Q15QE]QEiQFcf0O1O3pB013TO2O2Q>mQE]QM3QE]Q15Q16Q14O1QE]Q16Q14O1f0Q1DQ14QElQ3LQ1JO1Q2;Q1TQ18Q27Q27ffQ1TQ28fbO1O3Q1TQ28f`O1Q1bQ1bQ1TQ2<f`O1O2f0O2O4pB0120SM7O4SM8O2SM9QEpQ1DQ14QElQ1GQ1JO1Q2;Q1TQM7O4SM:O2SM;Q16QEsQ16Q14O1QEtQ1=Q1aQ6SO1O1f1f0O3QEsQ16Q14O1f0Q3pQ14O1QEvQ1DQ14QElQ1GQ1JO1Q2;Q1Tf0O4O2n0112000031012y1012z1012{Q3pQ14O1n10112100021012000n011210004001012{002112|12}QEwO3pB0120SM<f7QEif0O6Q15Q16Q14O1Q1DQ14QElQ3LQ1JO1Q2;Q1TQM2O4O2QEyO3QEzQ16Q14O1Q14Q16Q14O1Q16Q14Q14f0f0QElQ3LQ1JO1Q2;Q1TQ18Q27Q27fgQ1TQ28fcO1O3Q1TQ28faO1Q1bQ1bQ1TQ2<faO1O2f0O2O4pB0120SM=O4SM>n10112j00021012000pB012~QM9QEwf0O6Q15Q14QM8f^O3Q15Q14QM>f_O3Q>mQ14QElQ3LQ1JO1Q2;Q1TQ18Q27QF4Q1TQ28fbO1Q1bQ1bQ1TQ2<fbO1O2f0O2O4pB0120SM?O4SM@Q14QF0QF1i3V3ErdpB113Vi3W2o2pB013WSMAQ15Q18Q1oQM@O1Q1TO3QF;QF:QF@QF>QFBQFAQFGQFFQFIQFJQFLQFMQ2jfQO1QFNQFPQFRQFTQFUQFVQFXQFYQ18QFZQF\QF]Q18Q1RQDpQBjQF1fhQEBQECQ1RQDsQBqQF1fmQEEQEGQ1RQDvQByQF1frQEIQEJQF_QF`f0QF1fJO2SMBpB2129pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212@pB212ApB212BpB212CpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB212GpB212HpB013Vf`f0fLO7pB012?f0O1pB212?pB2130O2pB013UQ11Q15QE]QE\Q29Q18Q1efdQ1bf0Q;3O2O2pB0120Q72Q2;QM7O5SMCQFcf0O1O3QCuQEaQEbQEbQEaQEcQEcQFdpB013RO2pB013SO2QEaQ11Q11Q15QE]QFcf2O1QFcf0O1O3pB013TSMDO2QLyQ11QMDf1Q2BQE]QFcf1O1O2O4O3pB013UpB013Tf0O1Q15QE]QM6QLrO3QEjQ2oQEaQEbQEbQEaQEcQEcQLspB013RO2pB013SO2QEaQ11Q11Q15QE]QLrQFcf0O1O3pB013TO2O2Q>mQE]QM3QM<f7QLrf0O6Q15Q16Q14O1Q1DQ14QElQ1GQ1JO1Q2;Q1TQM2O4O2QEyO3QEzQ16Q14O1Q14Q16Q14O1Q16Q14Q14f0f0QElQ1GQ1JO1Q2;Q1TQM=O4SMEn10112j00021012000pB012~QM;QEwf0O6Q15Q14QM:f^O3Q15Q14QMEf_O3Q>mQ14QElQ1GQ1JO1Q2;Q1TQM?O4SMFQMAQ15Q18Q1oQMFO1Q1TO3QF;QF:QF@QF>QFBQFAQFGQFFQFIQFJQFLQFMQ2jfQO1QFNQFPQFRQFTQFUQFVQFXQFYQ18QFZQF\QF]Q18Q1RQDpQBjQF1fhQEBQECQ1RQDsQBqQF1fmQEEQEGQ1RQDvQByQF1frQEIQEJQLwQLxQMBpB2129pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212@pB212ApB212BpB212CpB212\pB212ZpB212UpB212DpB212EpB212FpB212]pB212GpB212HpB013Vf`f0fLO7pB012?f0O1pB212?pB2130O2pB013UQEbQEcQ15QE]QE\Q29QF3Q6SQ2;QM?O5QEeO3QCvQEaQEbQEbQEaQEcQEcQLzpB013RO2pB013SSMGO2QEaQ11Q11Q15QE]QL{QFcf0O1O3pB013TO2QLyQEbQMGf2QLyQEcQEcQL|pB013Rf1QL}O4O4O3pB013UpB013RpB013Sf1f0O2n011200104011112{012112|12}f0O1pB213UpB2120Q2oQEaQEbQEbQEaQEcQEcQ15QE]QM6QEeO3pB013RO2pB013SO2QEaQ11Q11Q15QE]QM1QFcf0O1O3pB013TO2O2QLyQ13Q13Q1RQ15Q18Q1uf0O1Q5jO3Q1RQ15Q=NQ@PQ1CffO1O1Q1DQ=MQ1EQ=LQ12Q19O1Q1EQ12Q13O1Q12Q13O1Q6XQ13f0faO3SMHQ7XQ13f0faO3SMIO4Q1CQ1sf^O1O1O4O2O3Q1RQ15Q18Q1uQ1vQ13QMHO2O1Q5jO3Q1RQ15Q18Q1uQ1vQ13QMIO2O1Q<zO3Q1RQCzQ25Q1efaO1Q5jQ26O4Q1RQ15Q16Q14O1Q1jQ25Q1efaO1Q5jQ26QE_O5QEyO3Q1RQCzQ29QM4Q<zQ2;O4Q1RQ15Q16Q14O1Q1jQ29QM4Q<zQ2;QM5O5Q1DQ14f\O2SMJO3Q1RQEaQEbQEbQEaQEcQEcQ15QE]QE\Q25Q1efcO1Q@WQ26QE{O5QEeO3pB012vO2pB012wO2Q2oQEaQEbQEbQEaQEcQEcQ15QE]QMCQEeO3pB013RO2pB013SO2QEaQ11Q11Q15QE]QM3QFcf0O1O3pB013TO2O2O2O2O2O2O2O2O2O2O2i3X4nlitpB013XfEQ@~Q15Q18Q1ufEO1Q;1O3Q1RQ15Q=NQ@PQ1CfeO1O1Q1DQ=MQ1EQ=LQ12Q19O1Q1EQ12Q13O1Q12Q13O1QAPQ={O4Q1CQ1sf]O1O1O4O2O3SMKQ1RQ15Q18QASQ;1O3SMLQ1RQ15Q18Q=}Q9gO3SMMQ1RQCzQ25Q1ef`O1Q;1Q26O4SMNQ1RQ15Q16Q14O1Q1jQ25Q1ef`O1Q;1Q26QEgO5QMJO3SMOQ1RQCzQ29QL~Q9gQ2;O4SMPQ1RQ15Q16Q14O1Q1jQ29QL~Q9gQ2;QM0O5Q1DQ14f[O2O3SMQQ1RQEaQEbQEbQEaQEcQEcQ15QE]QFbQEeO3pB012vO2pB012wO2SMRQ2oQEaQEbQEbQEaQEcQEcQ15QE]QM3QEeO3pB013RO2pB013SO2QEaQ11Q11Q15QE]QM6QFcf0O1O3pB013TO2O2SMSO2SMTO2SMUO2SMVO2SMWO2SMXO2SMYO2SMZO2fDQ@~QMKQMZf7Q@~QMLQMYfBQ@~QMMQMXfAQ@~QMNQMWf4Q@~QMOQMVf6Q@~QMPQMUf3Q@~QMQQMTf5Q@~QMRQMSf1f0O4O4O4O4O4O4O4O4O4O4i3Y5HpreDpB213Yi3Z5HpreLpB213Zi3[6HeoblspB213[i3\4HwfDpB213\i3]4HwfLpB213]pB2130pB2133i3^4HdecpB213^i3_3HvDpB213_i3`3HvLpB213`i3a3Hv7pB213ai3b7Hcl_bndpB213bi3c7Hcl_lenpB213ci3d6HwinFDpB213di3e5HwinFpB213ei3f5HwinDpB213fi3g5HwinLpB213gi3h7HdstlenpB213hi3i7HlitlenpB213ii3j6HlenlspB213ji3k5HnlitpB213kpB213Xi3l4HlslpB213lpB013VpB0130pB0131pB0133i3m4EeobpB013mi3n6Hbnd15pB013ni3o5Hwin'pB013oi3p4HtotpB013pi3q5HhavepB013qi3r4HrdlpB013ri3s3ErcpB013si3t3EMCpB013ti3u6Hwin19pB013ui3v4Hrd3pB013vi3w3Hh3pB013wi3x3Hh2pB013xi3y3Hh1pB013yi3z4HrdCpB013zi3{4HrdBpB013{i3|4HrdApB013|pB013WpB0132i3}2s'pB013}pB012ji3~3ls2pB013~pB012`pB012oi402cspB0140i412b4pB0141pB012qi422b0pB0142o").
Qed.

(* ==========================================================================
   6.  THE ENDPOINT — thin assembly: stage equations chained by rewriting,
       declarative payload from the pure core.  No conversion here ever
       touches a composite state.
   ========================================================================== *)

Theorem zr_table_chain_holds : ZrCodesFetchRes -> ZrTableChain.
Proof.
  intros Hres c q Hfl Hwf Hal Hput Hm Hq0.
  destruct (tbl_stage1 c q Hwf Hm) as
    [ (b & HL1)
    | [ (qb & HB1 & HBm1)
    | (b & qA & E14 & Hch1 & Hch2 & Hstep1 & HqbrA & Hbnc & Hbnl & Hbnd
       & HbhvA & HtcA & HobA & HhlA & HinA & HoutA & HwszA
       & HwrA & HfgA & HckA & HtoA & HwvA & HsnA & HretA) ] ].
  { right. right. exists 1%nat, (InfLeave (qset_br q b)).
    split; [cbn [inf_loop]; rewrite HL1; reflexivity | reflexivity]. }
  { right. left. exists 1%nat, qb.
    split; [cbn [inf_iter]; rewrite HB1; reflexivity | exact HBm1]. }
  destruct (zr_table_reads (q_br q) b Hwf E14)
    as (HrdA & HrdB & HrdC & Hwf3 & Hbits3 & Hh1 & Hh2 & Hh3).
  destruct (inf_nb_ok 14 (q_br q) b Hwf ltac:(lia) E14)
    as (Hsb & Hwfb & Hb14).
  assert (HwfA : br_wf (q_br qA)) by (rewrite HqbrA; exact Hwf3).
  assert (HalA : br_haligned (q_br qA)).
  { rewrite HqbrA.
    assert (Hd1 : br_bits (br_dropbits 5 b) = br_bits b - 5)
      by apply dropbits_bits.
    assert (Hd2 : br_bits (br_dropbits 5 (br_dropbits 5 b))
                  = br_bits b - 10)
      by (rewrite dropbits_bits, Hd1; lia).
    apply br_haligned_dropbits; [lia|].
    apply br_haligned_dropbits; [lia|].
    apply br_haligned_dropbits; [lia|].
    exact (inf_nb_align 14 (q_br q) b Hwf ltac:(lia) E14 Hal). }
  assert (HncA : 0 <= b_ncode (s_bld (q_st qA)) <= 19) by (rewrite Hbnc; lia).
  destruct (ll_stage2 c qA HwfA HalA HbhvA HncA) as
    [ (qX & HL2 & HXret)
    | [ HF2
    | [ (qb & HB2 & HBm2)
    | (b4 & ls2 & vals & o & qB & Hwfb4 & Halb4 & Hrd3 & Hwin19 & EMC & Erc
       & Hstep2 & HqbrB & HbhvB & HbnlB & HbndB & HtcB & HlcB & HnbB & HtblB
       & HobB & HhlB & HinB & HoutB & HwszB
       & HwrB & HfgB & HckB & HtoB & HwvB & HsnB & HretB) ] ] ].
  { right. right. exists 1%nat, (InfLeave qX).
    split; [cbn [inf_loop]; rewrite Hstep1, HL2; reflexivity
           | cbv beta iota; rewrite HXret; exact HretA]. }
  { right. right. exists 1%nat, InfFuel.
    split; [cbn [inf_loop]; rewrite Hstep1, HF2; reflexivity | exact I]. }
  { right. left. exists 1%nat, qb.
    split; [cbn [inf_iter]; rewrite Hstep1, HB2; reflexivity | exact HBm2]. }
  (* rebase the stage-2 exports onto q's spellings *)
  rewrite Hbnc in Hrd3. rewrite HqbrA in Hrd3.
  rewrite HtcA in EMC, HtcB, HtblB.
  rewrite Hbnl in HbnlB. rewrite Hbnd in HbndB.
  assert (HwfB2 : br_wf (q_br qB)) by (rewrite HqbrB; exact Hwfb4).
  (* the CODES pre-state decides the CODELENS table shape *)
  destruct (it_pre CT_CODES ls2 19 7
              (fun i => t_codes (s_tab (q_st q)) (0 + i)))
    as [ |temp| |c0 st0] eqn:EPC.
  { exfalso. unfold it_model in EMC. rewrite EPC in EMC.
    injection EMC as <-. cbn [o_ret] in Erc. lia. }
  { (* PreEmpty: the two-marker table; the CL walk absorbs at NO-EOB *)
    unfold it_model in EMC. rewrite EPC in EMC.
    injection EMC as <-.
    cbn [o_ret o_bits o_used o_tbl] in Erc, HnbB, HtblB.
    pose proof (it_pre_empty_shape _ _ _ _ _ _ EPC) as Htemp.
    subst temp.
    assert (H256B : 256 < b_nlen (s_bld (q_st qB)) + b_ndist (s_bld (q_st qB)))
      by (rewrite HbnlB, HbndB; lia).
    match type of HtblB with
    | _ = ?TT =>
        assert (Hmk3 : forall i, 0 <= i < 2 -> TT i = mkCodeT 64 1 0)
    end.
    { intros i Hi.
      cbv beta.
      unfold codes_wb.
      replace (Z.leb 0 (0 + i)) with true
        by (symmetry; apply Z.leb_le; lia).
      replace (0 + i - 0) with i by lia.
      destruct (Z.eq_dec i 1) as [->|Hne1];
        [ apply tset_same
        | rewrite tset_other by exact Hne1;
          replace i with 0 by lia; apply tset_same ]. }
    destruct (cdl_stage3_empty c qB _ HwfB2 HbhvB H256B HnbB HtblB Hmk3) as
      [ HF3 | [ (qb & HB3 & HBm3) | (qX & HL3 & HXret3) ] ].
    - right. right. exists 1%nat, InfFuel.
      split; [cbn [inf_loop]; rewrite Hstep1, Hstep2, HF3; reflexivity
             | exact I].
    - right. left. exists 1%nat, qb.
      split; [cbn [inf_iter]; rewrite Hstep1, Hstep2, HB3; reflexivity
             | exact HBm3].
    - right. right. exists 1%nat, (InfLeave qX).
      split; [cbn [inf_loop]; rewrite Hstep1, Hstep2, HL3; reflexivity
             | cbv beta iota; rewrite HXret3, HretB; symmetry; exact Hq0]. }
  { exfalso. unfold it_model in EMC. rewrite EPC in EMC.
    injection EMC as <-. cbn [o_ret] in Erc. lia. }
  (* PreGo: the live path — the residue gives the per-symbol bridge *)
  assert (Hcl_len : length (scatter_cl vals) = 19%nat)
    by apply scatter_cl_length.
  assert (Hcl_bnd : forall x, In x (scatter_cl vals) -> (x <= 7)%nat).
  { apply scatter_cl_bound.
    exact (read_3bit_vals_bound _ _ _ _ Hrd3). }
  pose proof (Hres (scatter_cl vals) ls2 (t_codes (s_tab (q_st q))) o
                Hcl_len Hwin19 Hcl_bnd EMC Erc
                (ex_intro _ c0 (ex_intro _ st0 EPC))) as Hbr.
  assert (Htot0 : 0 <= b_nlen (s_bld (q_st qB)) + b_ndist (s_bld (q_st qB)))
    by (rewrite HbnlB, HbndB; lia).
  assert (HalB : br_haligned (q_br qB)) by (rewrite HqbrB; exact Halb4).
  assert (Hls2b : forall i, 0 <= i < 19 -> 0 <= ls2 i <= 15).
  { intros i Hi. rewrite (Hwin19 i Hi). unfold zlens.
    split; [lia|].
    assert (Hin : In (nth (Z.to_nat i) (scatter_cl vals) 0%nat)
                    (scatter_cl vals))
      by (apply nth_In; rewrite Hcl_len; lia).
    pose proof (Hcl_bnd _ Hin). lia. }
  assert (Hnbb : 0 < o_bits o <= 15).
  { pose proof (it_model_bits_range CT_CODES ls2 19 7 _ o
                  ltac:(lia) Hls2b ltac:(lia) EMC Erc). lia. }
  assert (Hbits : forall i, 0 <= i < 2 ^ (o_bits o) ->
            0 <= c_bits (codes_wb (t_codes (s_tab (q_st q))) 0 (o_tbl o)
                           (0 + i)) <= o_bits o).
  { intros i Hi.
    pose proof (it_covers_root_pos CT_CODES ls2 19 7 _ o
                  ltac:(lia) Hls2b ltac:(lia) EMC Erc i Hi) as Hc.
    unfold codes_wb.
    replace (Z.leb 0 (0 + i)) with true
      by (symmetry; apply Z.leb_le; lia).
    replace (0 + i - 0) with i by lia.
    cbv beta iota. lia. }
  destruct (cdl_stage3 c qB _ _ _ (scatter_cl vals) Hfl HwfB2 HalB HbhvB
              Htot0 HtcB HnbB HtblB Hnbb Hbits Hbr) as
    [ HF3
    | [ (qb & HB3 & HBm3)
    | [ (qX & HL3 & HXret3)
    | (s' & ls & o1 & o2 & qL & Hrdl & Hhave & Htot & Hwin' & HwfS & HalS
       & Hbnd15 & Eeob & EML & Erl & EMD & Erd & Hstep3 & HlcL & HnbL & HdcL
       & HdbL & HtcL & HqbrL & HobL & HhlL & HinL & HoutL & HwszL
       & HwrL & HfgL & HckL & HtoL & HwvL & HsnL & HretL) ] ] ].
  { right. right. exists 1%nat, InfFuel.
    split; [cbn [inf_loop]; rewrite Hstep1, Hstep2, HF3; reflexivity
           | exact I]. }
  { right. left. exists 1%nat, qb.
    split; [cbn [inf_iter]; rewrite Hstep1, Hstep2, HB3; reflexivity
           | exact HBm3]. }
  { right. right. exists 1%nat, (InfLeave qX).
    split; [cbn [inf_loop]; rewrite Hstep1, Hstep2, HL3; reflexivity
           | cbv beta iota; rewrite HXret3, HretB; symmetry; exact Hq0]. }
  (* THE AGREEMENT ARM *)
  rewrite HqbrB in Hrdl.
  rewrite HbnlB in Hrdl, Htot, EML, EMD.
  rewrite HbndB in Hrdl, Htot, EMD.
  destruct (tbl_pure_core (q_br q) b b4 (t_codes (s_tab (q_st q))) vals ls ls2
              o s' o1 o2 HrdA HrdB HrdC Hh1 Hh2 Hh3 Hrd3 Hwin19 EMC Erc
              Hrdl Hhave Htot Hwin' Hbnd15 Eeob EML Erl EMD Erd) as
    (nlit & Hnlit & Hdec & Hlitlen & Hdstlen & HwfL & EML' & HwfD & EMD'
     & HpreL & HpreD).
  left.
  exists (firstn nlit ls), (skipn nlit ls), (br_stream (cl_br s')), qL,
    (mkDynBuild (codes_wb (t_codes (s_tab (q_st q))) 0 (o_tbl o))
       (zlens ls) (br_bits_of 5 b + 257)
       (br_bits_of 5 (br_dropbits 5 b) + 1) o1 o2).
  split; [exact Hdec|].
  split; [rewrite HqbrL; reflexivity|].
  split; [rewrite HqbrL; exact HwfS|].
  split; [rewrite HqbrL; exact HalS|].
  unfold zr_len_dispatch, db_acc.
  cbn [db_cs db_lens db_nlen db_ndist db_o1 db_o2].
  split.
  { rewrite Hstep1, Hstep2. exact Hstep3. }
  split.
  { split; [exact HwfL|].
    split; [exact EML'|].
    split; [exact Erl|].
    split; [exact HwfD|].
    split; [exact EMD'|].
    exact Erd. }
  split.
  { unfold db_installed.
    cbn [db_cs db_lens db_nlen db_ndist db_o1 db_o2].
    split; [exact HlcL|].
    split; [exact HnbL|].
    split; [exact HdcL|].
    split; [exact HdbL|].
    exact HtcL. }
  split.
  { rewrite (firstn_skipn nlit ls). reflexivity. }
  split; [lia|].
  split; [lia|].
  split; [exact Hch1|].
  split; [exact Hch2|].
  split; [exact HpreL|].
  split; [exact HpreD|].
  split; [rewrite HobL, HobB; exact HobA|].
  split; [rewrite HhlL, HhlB; exact HhlA|].
  split; [rewrite HinL, HinB; exact HinA|].
  split; [rewrite HoutL, HoutB; exact HoutA|].
  split; [rewrite HwszL, HwszB; exact HwszA|].
  split; [rewrite HretL; exact Erd|].
  split; [rewrite HwrL, HwrB; exact HwrA|].
  split; [rewrite HfgL, HfgB; exact HfgA|].
  split; [rewrite HckL, HckB; exact HckA|].
  split; [rewrite HtoL, HtoB; exact HtoA|].
  split; [rewrite HwvL, HwvB; exact HwvA|].
  rewrite HsnL, HsnB. exact HsnA.
Qed.

Print Assumptions zr_table_chain_holds.
