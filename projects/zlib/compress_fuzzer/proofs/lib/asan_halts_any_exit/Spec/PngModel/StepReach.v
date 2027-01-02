(* SPDX-License-Identifier: MIT *)
(** * Spec.PngModel.StepReach — the premise-discharge layer for [step_ok].

    Turns [InflateThy.step_ok_covered]'s named side conditions into
    theorems at reachable states:

    - the FIXED-table half of the live-table contract is proved outright
      ([vm_compute] over [lenfix]/[distfix] + the [tbl_of_list] default
      analysis) — [fixed_len_tbl_side] closes the fixed-block path;
    - [ReachSt] is the reachability invariant (unconditional core +
      mode-conditioned block), and [step_ok_reachable] is the dispatch:
      it discharges EVERY premise of [step_ok_covered] except the two
      in-call tail obligations of the TABLE chain, which are carried
      through as premises.  Their elimination is the knot proof (the
      TABLE-chain arms re-proved with THREADED callee premises, fed by
      the it_model output contracts); the dynamic-table instances of
      [LenTblSide] are the same proof's other half
      for the exact residual surface (sub-table coverage, the DISTS
      analogues of the LENS ptr/prov program, chain-fit assembly). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import Base.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import ZBitsIn.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import InflateFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import Checksum.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import Inflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import InflateThy.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import GtItTotal.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import GtLenProv.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import CfgBitsTblLeaf.
(* The leaf-positivity theory for [rc_leafpos] -- ItGTblLeafPos (LeafPosE/LeafPosT,
   it_model_leafpos for DISTS) and its generalisation ItGTblLeafPosX (LENS / CODES / any type, codes_wb, fixed tables). *)
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import ItGTblLeafPos ItGTblLeafPosX.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require ItGSubCover.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require ItGTblSortWin.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_StepReach () := "I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6InfCtx00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate5InfSt00I47Corelib4Init5Logic2eq00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4Mode00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6q_modeK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4Mode0CC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach9CoreFactsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel:InflateThy7lens_okC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6b_lensC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate5s_bldC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4q_stC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6b_haveI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2ltC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6b_nlenK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7b_ndistC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel:InflateThy7TblSideC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6tbl_ofC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate9t_lencodeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate5s_tabC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel:InflateThy5q_posC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7ZBitsIn7br_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4q_brI47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7ZBitsIn5br_inC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate5w_winC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate5s_winC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7w_wnextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7w_wsizeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7w_whaveC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6t_saneC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3mulC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7ZBitsIn7br_haveC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6o_leftC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4q_obC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7ZBitsIn7br_holdC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel:InflateThy6amb_okC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7t_codesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel:InflateThy6arm_okC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate<inf_CODELENSK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega5Tauto8GFormula03K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel:InflateThyHcl_loop_at_codelens_fuelC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate9t_lenbitsK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4ClSt01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate5cl_brC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7cl_haveI47Corelib4Init5Logic2ex00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6ClStep00I47Corelib4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7cl_loopK47Corelib4Init9Datatypes3nat02C56Stdlib6ZArith6BinInt1Z6to_natK47Corelib4Init9Datatypes6option01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel:InflateThy7cl_exitI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7InfStep00K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7InfStep05C56Stdlib6ZArith6BinInt1Z3eqbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7cl_lensK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7InfStep01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4qbadC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7qset_brC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7qset_stC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate8set_lensC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate8set_haveC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;InflateFast:MSG_NO_EOBI47Corelib4Init9Datatypes4prod00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4ztblC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate9inf_tableC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7CT_LENSC47Corelib4Init9Datatypes4negbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate8qset_retC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate9set_codesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate8set_nextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate;set_lenbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate;set_lencodeK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6TblRef01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;InflateFast?MSG_LIT_LEN_SETC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees8CT_DISTSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate<set_distbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate<set_distcodeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;InflateFast<MSG_DIST_SETC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7n_flushC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7Z_TREESK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7InfStep02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate5qmodeK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4Mode0DC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate8inf_LEN_C47Corelib4Init5Logic8eq_ind_rC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel:InflateThy<cl_loop_walkI47Corelib4Init5Logic4True00I47Corelib4Init5Logic5False00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach;cl_loop_envC47Corelib4Init5Logic5proj1C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach6br_envC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReachAcl_loop_have_monoC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach=cl_loop_inbudC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base6c_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base5c_valI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4ClSt00K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6ClStep01C47Corelib4Init5Logic9False_indK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6ClStep02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4zarrK47Corelib4Init5Logic3and01C47Corelib4Init5Peano2ltC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel:InflateThy9inf_rank2C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel:InflateThy9rank2_lt'K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4Mode0NC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel:InflateThy9q_pos_budK47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr04C56Stdlib6ZArith6BinInt1Z3subC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate:inf_budgetC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel:InflateThy9inf_mrankC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9GtItTotal;LensBoundedC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees8it_modelI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItOut00K47Corelib4Init9Datatypes4prod01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5o_retC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6o_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6o_usedC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate8codes_wbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5o_tblK47Corelib4Init9Datatypes4bool02C46Stdlib4Bool4Bool>negb_false_iffC56Stdlib6ZArith6BinInt1Z6eqb_eqK47Corelib4Init5Logic4True01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7MAXBITSI47Corelib4Init5Logic2or00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees8CT_CODESK47Corelib4Init5Logic2or02K47Corelib4Init5Logic2or01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5it_wfK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach8DynBuild01I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach8DynBuild00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach5db_csC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach7db_lensC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach7db_nlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach5db_o1C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach8db_ndistC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach5db_o2C47Corelib4Init5Logic6eq_symC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach5db_okI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6TblRef00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate:t_distcodeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate:t_distbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach<db_installedC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel:InflateThy;arm_ok_monoC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel:InflateThy9rank2_le'C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach;tail_LEN_okC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach:dyn_amb_wbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach@ct_lens_ne_codesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReachAct_dists_ne_codesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel:InflateThy9if_wf_tblC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel:InflateThy8len_argsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel:InflateThy6LcSideC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;InflateFast?lcode_two_levelC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;InflateFast6if_ctxC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;InflateFast?dcode_two_levelC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;InflateFastAlcode_len_boundedC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReachBlcode_root_opshapeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach:dyn_wf_tblC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach:dyn_lcsideC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach=dyn_tblside_dC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach9dyn_two_lC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach9dyn_two_dC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReachBwf_tbl_len_boundedC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach;dyn_lenbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach<dyn_distbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach@dyn_root_opshapeC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9GtItTotal>it_model_totalK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6ClStep03K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6ClStep04K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6ClStep05K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4Mode0AC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate9inf_TABLEC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6inf_nbI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate2NB00C47Corelib4Init9Datatypes3orbC56Stdlib6ZArith6BinInt1Z3ltbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7ZBitsIn:br_bits_ofC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7ZBitsIn;br_dropbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate9set_ncodeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate9set_ndistC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate8set_nlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;InflateFast<MSG_TOO_MANYC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate;inf_LENLENSK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4Mode0BI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7ZBitsIn2BR00K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate2NB01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel:InflateThy9inf_nb_okC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach:inf_nb_envC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach@inf_nb_have_monoC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel:InflateThy:inf_nb_budC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel:InflateThy=bits_of_rangeC56Stdlib6ZArith6BinInt1Z3powK46Stdlib9micromega=RingMicromega3Op201C;9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach4Knot=reach_LENLENSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReachDdropbits_hold_nonnegK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4IBld01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7b_ncodeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6b_workC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate9inf_orderK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate2NB02I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItCtx00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees4ItSt00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItPre00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6it_preK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItPre04C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees8it_countC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base5zzeroC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees:it_findmaxC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel=ItGTblSortWin=findmax_rangeC56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z;le_gt_casesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReachCit_count_zero_aboveC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith4Znat5Z2Nat2idC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith6BinInt1Z3maxC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses6eq_iffC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses5mkappI47Corelib4Init9Datatypes3nat00C46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega8ZifyInst7Inj_Z_ZC56Stdlib6ZArith6BinInt1Z8max_specC56Stdlib6ZArith6BinInt1Z8eqb_specI47Corelib4Init9Datatypes7reflect00K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItPre02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4tsetC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base7mkCodeTC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees8it_kraftC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees=it_incompleteK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItPre01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees9it_enoughC56Stdlib6ZArith6BinInt1Z6shiftlC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees:it_findminK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItPre03K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItCtx01C47Corelib4Init9Datatypes3sndC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7it_sortC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7it_offsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4zsetC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5lbaseC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5dbaseC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees4lextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees4dextK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees4ItSt01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6x_rootI47Corelib4Init9Datatypes:comparison00C56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init9Datatypes:comparison03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel=ItGTblSortWin:findmin_leK46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula07C47Corelib4Init5Logic7f_equal".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

(** * The fixed-table half of the live-table contract

    [inflate.c:245-290] [fixedtables] installs [lenfix]/[distfix] with
    [lenbits = 9] / [distbits = 5].  Every clause of [if_wf_tbl] +
    [LcSide] + [TblSide] is DECIDABLE over the two literal tables, so this
    half of the discharge is a [vm_compute] over the 512 + 32 entries plus
    one analysis of [tbl_of_list]'s out-of-range default ([mkCode 0 0 0]:
    its [op] is literal-shaped, so every conditional clause is exempt; the
    one clause it genuinely participates in — [dc_chains 0 = true] — jumps
    to index 0, whose entry is a distance base, and the pair fits). *)

Definition code_of3 (t : Z * Z * Z) : Code :=
  let '(op, b, v) := t in mkCode op b v.

Lemma tbl_of_list_eq : forall l i,
  tbl_of_list l i = code_of3 (nth (Z.to_nat i) l (0, 0, 0)).
Proof. reflexivity. Qed.

(** Scoped transport: a boolean check that holds on every LIST entry holds
    at every in-range index of the table function. *)
Lemma tbl_of_list_below :
  forall (Pb : Code -> bool) l,
    forallb (fun t => Pb (code_of3 t)) l = true ->
    forall i, 0 <= i < Z.of_nat (length l) -> Pb (tbl_of_list l i) = true.
Proof.
  intros Pb l Hall i Hi. rewrite tbl_of_list_eq.
  apply (proj1 (forallb_forall _ _) Hall).
  apply nth_In. lia.
Qed.

(** Unscoped transport, when the default passes the check too. *)
Lemma tbl_of_list_all :
  forall (Pb : Code -> bool) l,
    forallb (fun t => Pb (code_of3 t)) l = true ->
    Pb (code_of3 (0, 0, 0)) = true ->
    forall i, Pb (tbl_of_list l i) = true.
Proof.
  intros Pb l Hall Hd i. rewrite tbl_of_list_eq.
  destruct (Nat.lt_ge_cases (Z.to_nat i) (length l)) as [Hlt|Hge].
  - apply (proj1 (forallb_forall _ _) Hall). apply nth_In. exact Hlt.
  - rewrite nth_overflow by exact Hge. exact Hd.
Qed.

(** ** The boolean checkers, with their soundness bridges *)

Definition chk_wid115 (e : Code) : bool :=
  (1 <=? c_bits e) && (c_bits e <=? 15).
Lemma chk_wid115_sound : forall e, chk_wid115 e = true -> 1 <= c_bits e <= 15.
Proof.
  intros e H. apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. lia.
Qed.

Definition chk_wid015 (e : Code) : bool :=
  (0 <=? c_bits e) && (c_bits e <=? 15).
Lemma chk_wid015_sound : forall e, chk_wid015 e = true -> 0 <= c_bits e <= 15.
Proof.
  intros e H. apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. lia.
Qed.

Definition chk_lext5 (e : Code) : bool :=
  if Z.eqb (Z.land (c_op e) 16) 0 then true else Z.land (c_op e) 15 <=? 5.
Lemma chk_lext5_sound : forall e, chk_lext5 e = true ->
  Z.land (c_op e) 16 <> 0 -> Z.land (c_op e) 15 <= 5.
Proof.
  intros e H Hne. unfold chk_lext5 in H.
  destruct (Z.eqb (Z.land (c_op e) 16) 0) eqn:E.
  - apply Z.eqb_eq in E. contradiction.
  - apply Z.leb_le in H. exact H.
Qed.

Definition chk_dext13 (e : Code) : bool :=
  if Z.eqb (Z.land (c_op e) 16) 0 then true else Z.land (c_op e) 15 <=? 13.
Lemma chk_dext13_sound : forall e, chk_dext13 e = true ->
  Z.land (c_op e) 16 <> 0 -> Z.land (c_op e) 15 <= 13.
Proof.
  intros e H Hne. unfold chk_dext13 in H.
  destruct (Z.eqb (Z.land (c_op e) 16) 0) eqn:E.
  - apply Z.eqb_eq in E. contradiction.
  - apply Z.leb_le in H. exact H.
Qed.

Definition chk_tblside (e : Code) : bool :=
  (0 <=? c_bits e) && (c_bits e <=? 15)
  && (0 <=? c_val e) && (c_val e <? 65536).
Lemma chk_tblside_sound : forall e, chk_tblside e = true ->
  (0 <= c_bits e <= 15) /\ (0 <= c_val e < 65536).
Proof.
  intros e H.
  apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3].
  apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. apply Z.leb_le in H3.
  apply Z.ltb_lt in H4. lia.
Qed.

Definition chk_lcside (e : Code) : bool :=
  (0 <=? c_bits e)
  && (if Z.eqb (Z.land (c_op e) 32) 0 then true else 1 <=? c_bits e)
  && (if Z.eqb (c_op e) 0 then true
      else if negb (Z.eqb (Z.land (c_op e) 32) 0) then true
      else if negb (Z.eqb (Z.land (c_op e) 64) 0) then true
      else 1 <=? c_val e).
Lemma chk_lcside_sound : forall e, chk_lcside e = true ->
  (0 <= c_bits e)
  /\ (Z.land (c_op e) 32 <> 0 -> 1 <= c_bits e)
  /\ (c_op e <> 0 -> Z.land (c_op e) 32 = 0 -> Z.land (c_op e) 64 = 0 ->
        1 <= c_val e).
Proof.
  intros e H.
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1.
  split; [lia|]. split.
  - intros Hne.
    destruct (Z.eqb (Z.land (c_op e) 32) 0) eqn:E;
      [apply Z.eqb_eq in E; contradiction|].
    apply Z.leb_le in H2. lia.
  - intros Hop H32 H64.
    destruct (Z.eqb (c_op e) 0) eqn:E0;
      [apply Z.eqb_eq in E0; contradiction|].
    rewrite H32, H64 in H3. cbn in H3.
    apply Z.leb_le in H3. lia.
Qed.

Definition chk_nochain_l (e : Code) : bool := negb (lc_chains (c_op e)).
Definition chk_nochain_d (e : Code) : bool := negb (dc_chains (c_op e)).

(** ** The list-level facts, one [vm_compute] each *)

Lemma lenfix_len : Z.of_nat (length lenfix_list) = 512.
Proof. vm_compute. reflexivity. Qed.
Lemma distfix_len : Z.of_nat (length distfix_list) = 32.
Proof. vm_compute. reflexivity. Qed.

Lemma lenfix_chk_wid : forallb (fun t => chk_wid115 (code_of3 t)) lenfix_list = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lenfix_chk_lext : forallb (fun t => chk_lext5 (code_of3 t)) lenfix_list = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lenfix_chk_lenok : forallb (fun t => lc_len_okb (code_of3 t)) lenfix_list = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lenfix_chk_nochain : forallb (fun t => chk_nochain_l (code_of3 t)) lenfix_list = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lenfix_chk_lcside : forallb (fun t => chk_lcside (code_of3 t)) lenfix_list = true.
Proof. vm_compute. reflexivity. Qed.

Lemma distfix_chk_wid : forallb (fun t => chk_wid015 (code_of3 t)) distfix_list = true.
Proof. vm_compute. reflexivity. Qed.
Lemma distfix_chk_dext : forallb (fun t => chk_dext13 (code_of3 t)) distfix_list = true.
Proof. vm_compute. reflexivity. Qed.
Lemma distfix_chk_nochain : forallb (fun t => chk_nochain_d (code_of3 t)) distfix_list = true.
Proof. vm_compute. reflexivity. Qed.
Lemma distfix_chk_tblside : forallb (fun t => chk_tblside (code_of3 t)) distfix_list = true.
Proof. vm_compute. reflexivity. Qed.

(** the default passes the unscoped checks *)
Lemma default_wid015 : chk_wid015 (code_of3 (0,0,0)) = true.
Proof. reflexivity. Qed.
Lemma default_dext : chk_dext13 (code_of3 (0,0,0)) = true.
Proof. reflexivity. Qed.
Lemma default_tblside : chk_tblside (code_of3 (0,0,0)) = true.
Proof. reflexivity. Qed.
Lemma default_lcside : chk_lcside (code_of3 (0,0,0)) = true.
Proof. reflexivity. Qed.
Lemma default_nochain_l : chk_nochain_l (code_of3 (0,0,0)) = true.
Proof. reflexivity. Qed.

(** ** Table-level facts *)

Lemma lenfix_wid_below : forall i, 0 <= i < 512 -> 1 <= c_bits (lenfix i) <= 15.
Proof.
  intros i Hi. apply chk_wid115_sound.
  apply (tbl_of_list_below _ _ lenfix_chk_wid). rewrite lenfix_len. lia.
Qed.

Lemma lenfix_lext_below : forall i, 0 <= i < 512 ->
  Z.land (c_op (lenfix i)) 16 <> 0 -> Z.land (c_op (lenfix i)) 15 <= 5.
Proof.
  intros i Hi. apply chk_lext5_sound.
  apply (tbl_of_list_below _ _ lenfix_chk_lext). rewrite lenfix_len. lia.
Qed.

Lemma lenfix_lenok_below : forall i, 0 <= i < 512 -> lc_len_ok (lenfix i).
Proof.
  intros i Hi. apply lc_len_okb_sound.
  apply (tbl_of_list_below _ _ lenfix_chk_lenok). rewrite lenfix_len. lia.
Qed.

Lemma lenfix_nochain : forall i, lc_chains (c_op (lenfix i)) = false.
Proof.
  intros i.
  pose proof (tbl_of_list_all _ _ lenfix_chk_nochain default_nochain_l i) as H.
  unfold chk_nochain_l in H. apply negb_true_iff in H. exact H.
Qed.

Lemma lenfix_lcside_all : forall i,
  (0 <= c_bits (lenfix i))
  /\ (Z.land (c_op (lenfix i)) 32 <> 0 -> 1 <= c_bits (lenfix i))
  /\ (c_op (lenfix i) <> 0 -> Z.land (c_op (lenfix i)) 32 = 0 ->
        Z.land (c_op (lenfix i)) 64 = 0 -> 1 <= c_val (lenfix i)).
Proof.
  intros i. apply chk_lcside_sound.
  apply (tbl_of_list_all _ _ lenfix_chk_lcside default_lcside).
Qed.

Lemma distfix_wid_all : forall i, 0 <= c_bits (distfix i) <= 15.
Proof.
  intros i. apply chk_wid015_sound.
  apply (tbl_of_list_all _ _ distfix_chk_wid default_wid015).
Qed.

Lemma distfix_dext_all : forall i,
  Z.land (c_op (distfix i)) 16 <> 0 -> Z.land (c_op (distfix i)) 15 <= 13.
Proof.
  intros i. apply chk_dext13_sound.
  apply (tbl_of_list_all _ _ distfix_chk_dext default_dext).
Qed.

Lemma distfix_tblside : TblSide distfix.
Proof.
  intros i. apply chk_tblside_sound.
  apply (tbl_of_list_all _ _ distfix_chk_tblside default_tblside).
Qed.

(** [distfix]'s in-range entries never chain; the OUT-OF-RANGE default
    ([op = 0]) IS [dc_chains]-shaped, and its jump target is index 0
    ([c_val 0 + if_low 0 s = 0]), whose entry is a distance base — so the
    two-level and fit facts hold THROUGH the default rather than despite
    it. *)
Lemma if_low_0 : forall s, if_low 0 s = 0.
Proof.
  intros s. unfold if_low. cbn. apply Z.land_0_r.
Qed.

Lemma distfix_inrange_nochain : forall i, 0 <= i < 32 ->
  dc_chains (c_op (distfix i)) = false.
Proof.
  intros i Hi.
  pose proof (tbl_of_list_below _ _ distfix_chk_nochain i
                ltac:(rewrite distfix_len; lia)) as H.
  unfold chk_nochain_d in H. apply negb_true_iff in H. exact H.
Qed.

(** For an ARBITRARY index (negatives clamp to entry 0 via [Z.to_nat]),
    every [distfix] read is either a checked in-list entry (never
    [dc_chains]-shaped) or the out-of-range default. *)
Lemma distfix_nochain_or_default : forall i,
  dc_chains (c_op (distfix i)) = false \/ distfix i = mkCode 0 0 0.
Proof.
  intros i. unfold distfix. rewrite tbl_of_list_eq.
  destruct (Nat.lt_ge_cases (Z.to_nat i) (length distfix_list)) as [Hlt|Hge].
  - left.
    pose proof (proj1 (forallb_forall _ _) distfix_chk_nochain
                  (nth (Z.to_nat i) distfix_list (0,0,0))
                  (nth_In _ _ Hlt)) as H.
    unfold chk_nochain_d in H. apply negb_true_iff in H.
    exact H.
  - right. rewrite nth_overflow by exact Hge. reflexivity.
Qed.

Lemma lenfix_nochain_all : forall i,
  lc_chains (c_op (lenfix i)) = false.
Proof. exact lenfix_nochain. Qed.

Lemma distfix_chain_fit : chain_fit dc_chains distfix 31.
Proof.
  intros v x s _ Hch.
  destruct (distfix_nochain_or_default v) as [Hnc|Hd].
  - rewrite Hnc in Hch. discriminate.
  - rewrite Hd. cbn [c_bits c_op c_val].
    rewrite if_low_0.
    assert (H0 : c_bits (distfix (0 + 0)) = 5) by (vm_compute; reflexivity).
    rewrite H0. lia.
Qed.

Lemma distfix_two_level_gen : forall v s,
  dc_chains (c_op (distfix v)) = true ->
  dc_chains (c_op (distfix (c_val (distfix v)
                            + if_low (c_op (distfix v)) s))) = false.
Proof.
  intros v s Hch.
  destruct (distfix_nochain_or_default v) as [Hnc|Hd].
  - rewrite Hnc in Hch. discriminate.
  - rewrite Hd. cbn [c_op c_val].
    rewrite if_low_0.
    vm_compute (dc_chains (c_op (distfix (0 + 0)))). reflexivity.
Qed.

Lemma lenfix_chain_fit : chain_fit lc_chains lenfix 511.
Proof.
  intros v x s _ Hch. rewrite lenfix_nochain in Hch. discriminate.
Qed.

(** ** The state-level bundle at the fixed configuration

    [fixedtables] ([inflate.c:245-290], transcribed at [Inflate.v]) writes
    exactly this configuration; TYPEDO's fixed arm is its only producer. *)
Definition fixed_cfg (st : IState) : Prop :=
  t_lencode (s_tab st) = TRlenfix
  /\ t_lenbits (s_tab st) = 9
  /\ t_distcode (s_tab st) = TRdistfix
  /\ t_distbits (s_tab st) = 5.

Lemma fixed_lcode_eq : forall q, t_lencode (s_tab (q_st q)) = TRlenfix ->
  a_lcode (len_args q) = lenfix.
Proof.
  intros q H. cbn [len_args a_lcode]. rewrite H. reflexivity.
Qed.

Lemma fixed_dcode_eq : forall q, t_distcode (s_tab (q_st q)) = TRdistfix ->
  a_dcode (len_args q) = distfix.
Proof.
  intros q H. cbn [len_args a_dcode]. rewrite H. reflexivity.
Qed.

Lemma fixed_lcode_index_range :
  forall q, fixed_cfg (q_st q) -> lcode_index_range 512 (if_ctx (len_args q)).
Proof.
  intros q (Hlc & Hlb & Hdc & Hdb). split.
  - intros s. cbn [if_ctx f_lmask len_args a_lenbits]. rewrite Hlb.
    pose proof (land_ones_range (f_hold s) 9 ltac:(lia)) as H.
    change (2 ^ 9) with 512 in H. exact H.
  - intros v s Hv Hch. exfalso.
    revert Hch. cbn [if_ctx f_lcode]. rewrite (fixed_lcode_eq q Hlc).
    rewrite lenfix_nochain. discriminate.
Qed.

Lemma fixed_lcode_upto :
  forall q, fixed_cfg (q_st q) ->
    lcode_len_bounded_upto (if_ctx (len_args q)) 512.
Proof.
  intros q (Hlc & Hlb & Hdc & Hdb) v Hv.
  cbn [if_ctx f_lcode]. rewrite (fixed_lcode_eq q Hlc).
  apply lenfix_lenok_below. exact Hv.
Qed.

Theorem fixed_if_wf_tbl :
  forall q, fixed_cfg (q_st q) -> if_wf_tbl (len_args q).
Proof.
  intros q Hcfg. pose proof Hcfg as (Hlc & Hlb & Hdc & Hdb).
  pose proof (fixed_lcode_eq q Hlc) as EL.
  pose proof (fixed_dcode_eq q Hdc) as ED.
  split.
  { exists 512.
    split; [exact (fixed_lcode_upto q Hcfg)|].
    split; [exact (fixed_lcode_index_range q Hcfg)|].
    split.
    - rewrite EL. exact lenfix_wid_below.
    - rewrite EL. exact lenfix_lext_below. }
  split; [rewrite ED; exact distfix_wid_all|].
  split.
  { rewrite EL.
    replace (f_lmask (if_ctx (len_args q))) with 511;
      [exact lenfix_chain_fit|].
    cbn [if_ctx f_lmask len_args a_lenbits]. rewrite Hlb. reflexivity. }
  split.
  { rewrite ED.
    replace (f_dmask (if_ctx (len_args q))) with 31;
      [exact distfix_chain_fit|].
    cbn [if_ctx f_dmask len_args a_distbits]. rewrite Hdb. reflexivity. }
  rewrite ED. exact distfix_dext_all.
Qed.

Theorem fixed_lcside :
  forall q, fixed_cfg (q_st q) ->
    LcSide (tbl_of (q_st q) (t_lencode (s_tab (q_st q)))).
Proof.
  intros q (Hlc & _ & _ & _).
  rewrite Hlc.
  assert (E : tbl_of (q_st q) TRlenfix = lenfix) by reflexivity.
  rewrite E.
  split; [intros i; exact (proj1 (lenfix_lcside_all i))|].
  split; [intros i; exact (proj1 (proj2 (lenfix_lcside_all i)))|].
  intros i. exact (proj2 (proj2 (lenfix_lcside_all i))).
Qed.

Theorem fixed_tblside_d :
  forall q, fixed_cfg (q_st q) ->
    TblSide (tbl_of (q_st q) (t_distcode (s_tab (q_st q)))).
Proof.
  intros q (_ & _ & Hdc & _). rewrite Hdc.
  assert (E : tbl_of (q_st q) TRdistfix = distfix) by reflexivity.
  rewrite E. exact distfix_tblside.
Qed.

Theorem fixed_two_levels :
  forall q, fixed_cfg (q_st q) ->
    lcode_two_level (if_ctx (len_args q))
    /\ dcode_two_level (if_ctx (len_args q)).
Proof.
  intros q (Hlc & Hlb & Hdc & Hdb).
  pose proof (fixed_lcode_eq q Hlc) as EL.
  pose proof (fixed_dcode_eq q Hdc) as ED.
  split.
  - intros v x s _ Hch. exfalso. revert Hch.
    cbn [if_ctx f_lcode]. rewrite EL. rewrite lenfix_nochain. discriminate.
  - intros v x s _ Hch. revert Hch.
    cbn [if_ctx f_dcode]. rewrite ED.
    apply distfix_two_level_gen.
Qed.

Theorem fixed_lcode_len_bounded :
  forall q, fixed_cfg (q_st q) -> lcode_len_bounded (if_ctx (len_args q)).
Proof.
  intros q Hcfg. exists 512.
  split; [exact (fixed_lcode_upto q Hcfg)|].
  exact (fixed_lcode_index_range q Hcfg).
Qed.

(** ** The masked-root op-shape discrimination clause.  Text identical to [GtDecHsel.lcode_root_opshape]
    (the consumer's spelling; convertible constants). *)

Definition lcode_root_opshape (t : ztbl) (rb : Z) : Prop :=
  forall x,
    c_op (t (Z.land x (Z.shiftl 1 rb - 1))) <> 0 ->
    Z.land (c_op (t (Z.land x (Z.shiftl 1 rb - 1)))) 240 <> 0 ->
    Z.land (c_op (t (Z.land x (Z.shiftl 1 rb - 1)))) 32 = 0 ->
    Z.land (c_op (t (Z.land x (Z.shiftl 1 rb - 1)))) 64 = 0 ->
    Z.land (c_op (t (Z.land x (Z.shiftl 1 rb - 1)))) 16 <> 0.

(** Reflective fixed-table arm (copy of the GtDecHsel family). *)
Definition chk_root_opshape (e : Code) : bool :=
  (c_op e =? 0) || (Z.land (c_op e) 240 =? 0)
  || negb (Z.land (c_op e) 32 =? 0) || negb (Z.land (c_op e) 64 =? 0)
  || negb (Z.land (c_op e) 16 =? 0).

Lemma chk_root_opshape_sound : forall e, chk_root_opshape e = true ->
  c_op e <> 0 -> Z.land (c_op e) 240 <> 0 -> Z.land (c_op e) 32 = 0 ->
  Z.land (c_op e) 64 = 0 -> Z.land (c_op e) 16 <> 0.
Proof.
  intros e H Hop H240 H32 H64. unfold chk_root_opshape in H.
  repeat (apply orb_prop in H; destruct H as [H|H]).
  - apply Z.eqb_eq in H. contradiction.
  - apply Z.eqb_eq in H. contradiction.
  - rewrite negb_true_iff in H. apply Z.eqb_neq in H. congruence.
  - rewrite negb_true_iff in H. apply Z.eqb_neq in H. congruence.
  - rewrite negb_true_iff in H. apply Z.eqb_neq in H. exact H.
Qed.

Lemma lenfix_root_chk :
  forallb (fun t => chk_root_opshape (code_of3 t)) lenfix_list = true.
Proof. vm_compute. reflexivity. Qed.

Lemma default_root_opshape : chk_root_opshape (code_of3 (0, 0, 0)) = true.
Proof. reflexivity. Qed.

Lemma lenfix_root_opshape : lcode_root_opshape lenfix 9.
Proof.
  intros x. apply chk_root_opshape_sound.
  unfold lenfix.
  apply (tbl_of_list_all _ _ lenfix_root_chk default_root_opshape).
Qed.

Theorem fixed_root_opshape :
  forall q, fixed_cfg (q_st q) ->
    lcode_root_opshape (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
                       (t_lenbits (s_tab (q_st q))).
Proof.
  intros q (Hlc & Hlb & _ & _).
  rewrite Hlc, Hlb.
  assert (E : tbl_of (q_st q) TRlenfix = lenfix) by reflexivity.
  rewrite E. exact lenfix_root_opshape.
Qed.

(** * The reachability layer: [ReachSt] and the dispatch

    [ReachSt] is the state invariant the discharge carries; its clauses
    are exactly the named side conditions of [step_ok_covered], grouped as
    an unconditional core plus the mode-conditioned block.  The live-table
    bundle [LenTblSide] appears mode-conditioned on the five LEN-side
    modes: unconditionally it would be UNINHABITABLE at header-time states
    (the initial codes array is all-zero, so the bundle fails
    there), and no mode outside the five reads the
    tables. *)

Definition LenTblSide (q : InfSt) : Prop :=
  if_wf_tbl (len_args q)
  /\ LcSide (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
  /\ TblSide (tbl_of (q_st q) (t_distcode (s_tab (q_st q))))
  /\ lcode_two_level (if_ctx (len_args q))
  /\ dcode_two_level (if_ctx (len_args q))
  /\ lcode_len_bounded (if_ctx (len_args q))
  /\ 1 <= t_lenbits (s_tab (q_st q)) <= 15
  /\ 1 <= t_distbits (s_tab (q_st q)) <= 15
  /\ lcode_root_opshape (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
       (t_lenbits (s_tab (q_st q))).

(** The fixed configuration inhabits the whole bundle — closing the
    fixed-block path of the discharge outright. *)
Theorem fixed_len_tbl_side :
  forall q, fixed_cfg (q_st q) -> LenTblSide q.
Proof.
  intros q Hcfg. pose proof Hcfg as (Hlc & Hlb & Hdc & Hdb).
  split; [exact (fixed_if_wf_tbl q Hcfg)|].
  split; [exact (fixed_lcside q Hcfg)|].
  split; [exact (fixed_tblside_d q Hcfg)|].
  split; [exact (proj1 (fixed_two_levels q Hcfg))|].
  split; [exact (proj2 (fixed_two_levels q Hcfg))|].
  split; [exact (fixed_lcode_len_bounded q Hcfg)|].
  split; [rewrite Hlb; lia|].
  split; [rewrite Hdb; lia|].
  exact (fixed_root_opshape q Hcfg).
Qed.

(** The unconditional core. *)
Record ReachCore (q : InfSt) : Prop := mkReachCore {
  rc_pos    : q_pos q;
  rc_bits39 : br_bits (q_br q) <= 39;
  rc_bytes  : forall j, 0 <= br_in (q_br q) j < 256;
  rc_hold   : 0 <= br_hold (q_br q);
  rc_win    : forall j, 0 <= w_win (s_win (q_st q)) j < 256;
  rc_wnext  : 0 <= w_wnext (s_win (q_st q)) <= w_wsize (s_win (q_st q));
  rc_whave  : 0 <= w_whave (s_win (q_st q)) <= w_wsize (s_win (q_st q));
  rc_sane   : t_sane (s_tab (q_st q)) = 1;
  rc_len0   : 0 <= u_length (s_cur (q_st q));
  (* The plain [br_have] cap is NOT
     step-closed -- [if_finish] returns whole accumulator bytes to
     [avail_in] (the +5 in-overshoot), so only the input-BIT budget
     survives a fast-path trip; the plain cap is recovered at each
     consuming site from [q_pos]'s [0 <= br_bits].  Bound = 8x the u32
     give-back ceiling 2^32 - 6 (the [avail_in] ceiling of
     ZRepro's CAP CEILINGS). *)
  rc_inbud  : 8 * br_have (q_br q) + br_bits (q_br q) <= 34359738320;
  rc_leftu32 : o_left (q_ob q) <= 4294967295;
  rc_lens   : lens_ok (b_lens (s_bld (q_st q)));
  rc_bhave  : 0 <= b_have (s_bld (q_st q));
  rc_bnlen  : 0 <= b_nlen (s_bld (q_st q));
  rc_bndist : 0 <= b_ndist (s_bld (q_st q));
  (* The pointwise ambient invariant of the codes
     array — what the build-record contracts assume of unwritten slots.
     Discharge: the per-write preservation lemmas. *)
  rc_amb    : amb_ok (t_codes (s_tab (q_st q)));
  (* re-entry: [uw] copies OUTPUT
     bytes into the window at [inf_leave], so [rc_win] transfers across a
     leave only if the output surface is itself byte-bounded.  Table-wide
     over the zarr: within-call preservation is frame + the writer walks;
     the driver supplies fresh-buffer bytes at init and each re-entry. *)
  rc_outb   : forall j, 0 <= o_buf (q_ob q) j < 256;
  (* re-entry: [uw]'s contiguous branch needs
     [whave + copy <= wsize] to re-derive [rc_whave]; the saturation
     disjunction (window full, or fill-aligned) is the invariant zlib
     maintains — established at reset (0 = 0), frame within a call
     ([set_whave]/[set_wnext] appear only in [uw] and reset). *)
  rc_wcoup  : w_whave (s_win (q_st q)) = w_wsize (s_win (q_st q))
              \/ w_whave (s_win (q_st q)) = w_wnext (s_win (q_st q));
  (* re-entry: [inf_leave]'s writeback
     copies the WRITTEN region [q_out - o_left] into the window ([uw]),
     and its [u32 (copy - dist)] is exact only under a u32 bound on the
     written count.  [q_out] is written only at CHECK's snapshot restart
     ([qset_out _ (o_left _)]) and at LOAD/init, so both clauses are
     frame almost everywhere. *)
  rc_out0   : o_left (q_ob q) <= q_out q;
  rc_outcap : q_out q <= 4294967295;
  (* Shape (B): buffered bits are bounded by
     8 x the bytes consumed THIS call ([q_in q - br_have (q_br q)] is
     [inf_leave_tail]'s own [consumed], Inflate.v:1807) plus the carried
     ceiling 39 ([rc_bits39] at the previous leave).  Preserved by PULLBYTE
     (+8 bits, -1 have), DROPBITS/INITBITS (bits down) and the fast path's
     give-back (both sides move by 8*(bits>>3)); at every entry [consumed = 0]
     so the row is [s_bits st0 <= 39] -- 0 at reset, <= 39 at re-entry by
     [leave_boundary].  LAST field: the 16-name prefix destructs in GtDecHsel /
     GtDecCost stay valid. *)
  rc_next_bits : br_bits (q_br q) <= 8 * (q_in q - br_have (q_br q)) + 39;
  rc_holdclean : br_hold (q_br q) < 2 ^ br_bits (q_br q);
  (* rc_leafpos (the rm_off1 supplier):
     every LEAF of the codes array
     (op & 240 <> 0) that is not an invalid marker (op & 64 = 0) has a positive value -- the
     fact the DIST arm's [set_offset] needs (1 <= new offset).  Spelled over the WHOLE array
     ([ItGTblLeafPos.LeafPosT], the tree's own predicate) because [inf_decode_ok_facts] yields
     an unbounded index.  Established: init [tnone] ([leafpos_tnone]); the three [set_codes]
     writers (CODELENS LENS/DISTS, LENLENS CODES) by [it_model_leafpos_wf] + [leafpos_codes_wb]
     over the predecessor's row; frame everywhere else.  Supply = [StepPres.lp_close] (reached
     through [hc_close]) at every [reach_core_build] site.  Position: right
     after rc_holdclean. *)
  rc_leafpos : LeafPosT (t_codes (s_tab (q_st q)));
  (* rc_walloc0 (for the LEN fast-noalloc leg): a window that was never allocated has size 0 -- true at every ReachSt constructor
     (gzctl_state0 :2472; inflateReset zeroes wsize :1954), FRAME at every inf_step arm (only
     [set_wbits] touches [s_win] in a call), vacuous after [uw] (alloc := true, [uw_alloc_true]).
     Read at M_LEN via ReachSt for [len_args]'s [a_wsize := w_wsize] under the IFPRE floor guard.
     Position: LAST. *)
  rc_walloc0 : w_alloc (s_win (q_st q)) = false -> w_wsize (s_win (q_st q)) = 0
}.
(* NOTE: a ReachCore row
   [rc_next_bits : br_bits (q_br q) <= 8 * br_next (q_br q)] is NOT cut here.
   FALSE at the library's own re-entry states: [StepPres.reach_reenter_ask1]
   re-enters with [g_next_in := 0] on a fresh buffer while [s_bits] carries up to
   39 leave bits, so [bits <= 8 * next] fails whenever carried bits > 0.
   Within one call it IS preserved (pull +8/+1, drop, INITBITS, if_finish
   give-back); the honest form needs a driver entry premise.
   UPDATE: the call-relative shape (B)
   IS cut as the LAST [ReachCore] field [rc_next_bits] above. *)

(** The mode-conditioned block (each clause = a [step_ok_covered]
    premise's source; the LEN-side table bundle covers the five modes
    that read the live tables). *)
(** What the LEN/DIST decode sites need beyond [TblPD] --
    every level-2 pointer has a POSITIVE width ([SubGuardGen] for [inf_decode_le14]) and root + sub widths total <= 15 (the
    level-2 FetchLeave bound); the dist table has no [op = 0] root entry.  WIDTH SOURCE OF RECORD: ItGSubCover.SubEntry
    ([1 <= c_bits e <= 15 - root]) + RootPtr ([c_bits e = root], [1 <= c_op e]) via [it_covers_all] at the CODELENS install
    ([tblwid_installed] below), vm_compute on lenfix / distfix at TYPEDO ([fix_tblwid]). *)
Definition TblWid (t : ztbl) (rb : Z) : Prop :=
  forall i, 0 <= i < 2 ^ rb -> Z.land (c_op (t i)) 240 = 0 -> c_op (t i) <> 0 ->
    0 < c_op (t i) /\ (forall j, 0 <= j < 2 ^ c_op (t i) -> c_bits (t i) + c_bits (t (c_val (t i) + j)) <= 15).
Definition TblWidSide (q : InfSt) : Prop :=
  TblWid (tbl_of (q_st q) (t_lencode (s_tab (q_st q)))) (t_lenbits (s_tab (q_st q)))
  /\ TblWid (tbl_of (q_st q) (t_distcode (s_tab (q_st q)))) (t_distbits (s_tab (q_st q)))
  /\ (forall i, 0 <= i < 2 ^ t_distbits (s_tab (q_st q)) ->
        c_op (tbl_of (q_st q) (t_distcode (s_tab (q_st q))) i) <> 0).

(** For [rm_off1] and [rc_leafpos]: every level-2 entry reachable from a pointer-shaped root entry
    of the DIST table is LEAF-shaped ([op & 0xf0 <> 0]).  Source of truth = [ItGSubCover.it_covers_all]: every written sub entry is
    [SubEntry ty root e] whose [LeafShape] conj 1-2 give, for CT_DISTS, [c_op e <> 0 /\ (c_op e = 0 \/ land 16 <> 0 \/ land 64 <> 0)];
    established at the CODELENS install ([dsub_installed] below) and by evaluation on distfix at TYPEDO ([fix_dsub]); framed
    everywhere else ([StepPres.dist_sub_frame]).  Consumed by [inf_decode_dist_leaf240] (below): a successful dist decode returns a
    LEAF, hence with [rc_leafpos] the non-BAD branch has [1 <= c_val h] — the DIST-side supply of [rm_off1]. *)
Definition DistSubLeaf (t : ztbl) (rb : Z) : Prop :=
  forall i, 0 <= i < 2 ^ rb -> Z.land (c_op (t i)) 240 = 0 -> 0 < c_op (t i) ->
    forall j, 0 <= j < 2 ^ (c_op (t i)) -> Z.land (c_op (t (c_val (t i) + j))) 240 <> 0.
Definition DistSubSide (q : InfSt) : Prop :=
  DistSubLeaf (tbl_of (q_st q) (t_distcode (s_tab (q_st q)))) (t_distbits (s_tab (q_st q))).

Record ReachMode (q : InfSt) : Prop := mkReachMode {
  rm_match  : q_mode q = M_MATCH -> match_side q;
  rm_len1   : q_mode q = M_LENEXT \/ q_mode q = M_DIST \/ q_mode q = M_DISTEXT ->
              1 <= u_length (s_cur (q_st q));
  rm_extra  : q_mode q = M_LENEXT \/ q_mode q = M_DISTEXT ->
              0 <= u_extra (s_cur (q_st q)) <= 15;
  rm_offext : q_mode q = M_DISTEXT ->
              0 <= u_offset (s_cur (q_st q))
              /\ u_offset (s_cur (q_st q))
                 + Z.shiftl 1 (u_extra (s_cur (q_st q))) <= 4294967296;
  (* MATCH's successor length is
     [u32 (length - cw3)], so keeping [1 <= length] across MATCH->MATCH
     needs an upper bound.  Two tiers: at LENEXT the bound is the table
     value cap (65535); LENEXT's own add of [bits_of u_extra] < 2^15
     (under [rm_extra]) lands below 98304. *)
  rm_lenub  : (q_mode q = M_LENEXT -> u_length (s_cur (q_st q)) <= 65535)
              /\ (q_mode q = M_DIST \/ q_mode q = M_DISTEXT
                  \/ q_mode q = M_MATCH ->
                  u_length (s_cur (q_st q)) <= 98303);
  (* The antecedent is not just the five consuming modes:
     it is the whole
     LEN-loop SCC -- MATCH and LIT re-enter M_LEN with tables untouched,
     so step-closure needs the clause at those modes too. *)
  rm_tblL   : q_mode q = M_LEN \/ q_mode q = M_LEN_
              \/ q_mode q = M_LENEXT \/ q_mode q = M_DIST
              \/ q_mode q = M_DISTEXT \/ q_mode q = M_MATCH
              \/ q_mode q = M_LIT ->
              LenTblSide q;
  rm_tblCL  : q_mode q = M_CODELENS ->
              TblSide (tbl_of (q_st q) (t_lencode (s_tab (q_st q))));
  (* Where nlen/ndist live in [1,288]/[1,32]: written by TABLE's own
     5-bit reads (+257/+1, gated at 286/30), read by the two build arms.
     TABLE itself needs no bound — [reach_TABLE] constructs it. *)
  rm_bldrng : q_mode q = M_LENLENS \/ q_mode q = M_CODELENS ->
              0 < b_nlen (s_bld (q_st q)) <= 288
              /\ 0 < b_ndist (s_bld (q_st q)) <= 32;
  (* The CODES build's
     guard needs the lenlens scratch <= 7 below 19, and multi-block
     streams leave the PREVIOUS block's code lengths (up to 15) in those
     slots — so carry the WRITTEN-PREFIX form: 3-bit-valued up to
     [b_have].  Cross-call honest (a mid-LENLENS leave stores exactly the
     written prefix); vacuous at the in-call TABLE entry (b_have = 0). *)
  rm_lens7  : q_mode q = M_LENLENS ->
              forall h, 0 <= h < b_have (s_bld (q_st q)) ->
              0 <= b_lens (s_bld (q_st q)) (inf_order h) <= 7;
  (* [u_back] bounds:
     the home of the [u_back] bounds the LENEXT and DIST body statements
     (<= 30 and <= 45) carried as premises.  Measured at
     [Inflate.v]: LEN sets back := 0 then += nb (one or two table entries,
     each [c_bits <= 15] by [TblSide], so nb <= 30); LENEXT += extra (<= 15);
     DIST += nb (<= 30); DISTEXT += extra.  Tightest bounds the proved table
     contracts support: 30 / 45 / 75 (a root+sub <= 15 total is NOT a row of
     [LenTblSide], so 15/30/45 is not provable from the packs).  Lower bound
     0 from [inf_decode_ok_facts] ([0 <= nb]) and [rm_extra]. *)
  rm_back   : (q_mode q = M_LENEXT -> 0 <= u_back (s_cur (q_st q)) <= 30)
              /\ (q_mode q = M_DIST -> 0 <= u_back (s_cur (q_st q)) <= 45)
              /\ (q_mode q = M_DISTEXT -> 0 <= u_back (s_cur (q_st q)) <= 75);
  (* the TABLE arm's
     own reads -- [Inflate.v] [inf_TABLE] :1358-1366: nlen = 5 bits + 257,
     ndist = 5 bits + 1, TOO_MANY rejects 286 < nlen || 30 < ndist -- give the
     tight bounds at every LENLENS/CODELENS state.  [b_nlen]/[b_ndist] are
     written only there (:1364) and at reset (zeros, mode HEAD); LENLENS and
     CODELENS write [b_have]/[b_lens] only; a leave carries [s_bld] into the
     re-entry ([inf_st0] keeps [g_st]).  [rm_bldrng] (loose 0..288 / 0..32)
     STAYS as proved; this field is the tightening the tie ladders carried
     internally.  LAST field: appended after [rm_back]; positional prefix
     patterns over [ReachMode] stay valid. *)
  rm_nlen257 : q_mode q = M_LENLENS \/ q_mode q = M_CODELENS ->
              257 <= b_nlen (s_bld (q_st q)) <= 286
              /\ 1 <= b_ndist (s_bld (q_st q)) <= 30;
  rm_tblpd : q_mode q = M_LEN \/ q_mode q = M_LEN_ \/ q_mode q = M_LENEXT \/ q_mode q = M_DIST \/ q_mode q = M_DISTEXT
             \/ q_mode q = M_MATCH \/ q_mode q = M_LIT ->
             TblPD (tbl_of (q_st q) (t_lencode (s_tab (q_st q)))) (t_lenbits (s_tab (q_st q)))
             /\ TblPD (tbl_of (q_st q) (t_distcode (s_tab (q_st q)))) (t_distbits (s_tab (q_st q)));
  (* the codes table at CODELENS (same [tbl_of] expression as [rm_tblCL]) *)
  rm_tblpdCL : q_mode q = M_CODELENS ->
               TblPD (tbl_of (q_st q) (t_lencode (s_tab (q_st q)))) (t_lenbits (s_tab (q_st q)))
               (* the CODES root bound belongs with the CODELENS table row (it_model root <= root0 = 7) *)
               /\ t_lenbits (s_tab (q_st q)) <= 7;
  (* the bit-count row, 12-mode antecedent = the minimal step-closed set (LIT->LEN
     and MATCH->LEN copy [q_br]; TYPE..CODELENS feed LEN_ with unchanged or dropped bits); one row for all
     twelve modes.  Decode side: [inf_decode_le14] (entry <= 14 -> post <= 13 over TblPD + SubGuardGen);
     NEEDBITS side: [inf_nb_ok_le] (no pull keeps the count, a pull ends below n + 8); fast path: if_finish's
     [bits mod 8] ([if_model_pres]'s 0 <= y_bits <= 7).  LAST field (order: rm_tblpd, rm_tblpdCL, rm_bits14). *)
  rm_bits14 : q_mode q = M_TYPE \/ q_mode q = M_TYPEDO \/ q_mode q = M_TABLE \/ q_mode q = M_LENLENS \/ q_mode q = M_CODELENS
              \/ q_mode q = M_LEN_ \/ q_mode q = M_LEN \/ q_mode q = M_LENEXT \/ q_mode q = M_DIST \/ q_mode q = M_DISTEXT
              \/ q_mode q = M_MATCH \/ q_mode q = M_LIT ->
              br_bits (q_br q) <= 14;
  (* The entry arms into rm_bits14's set -- HEAD (wrap = 0) -> TYPEDO, DICT ->
     TYPE, HCRC (flags & 0x200 = 0) -> TYPE, COPY_/COPY (length = 0) -> TYPE, and the gzip chain EXLEN -> EXTRA -> NAME -> COMMENT
     -> HCRC -- copy a bit count established by the INITBITS/BYTEBITS of a PREVIOUS step, so it is a reachability row, not an
     arm fact.  The flag-conditioned guards are
     exactly the pulling arms' branch conditions, so `= 0` is spelled only where the machine holds 0 (all five conjuncts pass; HEAD/EXLEN/HCRC re-entries after a partial NEEDBITS(16) pull hold 8 bits and are excluded
     by their guards).  Established by the INITBITS before each mode; preserved by br_consume / the whole-byte pulls. *)
  rm_bits0 : (q_mode q = M_HEAD -> h_wrap (s_hdr (q_st q)) = 0 -> br_bits (q_br q) = 0)
           /\ (q_mode q = M_EXLEN -> Z.land (h_flags (s_hdr (q_st q))) 1024 = 0 -> br_bits (q_br q) = 0)
           /\ (q_mode q = M_EXTRA \/ q_mode q = M_NAME \/ q_mode q = M_COMMENT -> br_bits (q_br q) = 0)
           /\ (q_mode q = M_HCRC -> Z.land (h_flags (s_hdr (q_st q))) 512 = 0 -> br_bits (q_br q) = 0)
           /\ (q_mode q = M_DICT \/ q_mode q = M_COPY_ \/ q_mode q = M_COPY -> br_bits (q_br q) = 0);
  (* The width row over rm_tblpd's antecedent (the LEN-SCC); LAST field. *)
  rm_tblwid : q_mode q = M_LEN \/ q_mode q = M_LEN_ \/ q_mode q = M_LENEXT \/ q_mode q = M_DIST \/ q_mode q = M_DISTEXT
              \/ q_mode q = M_MATCH \/ q_mode q = M_LIT ->
              TblWidSide q;
  (* off16 (cross-call re-entry at DISTEXT must supply
     `u_offset < 65536`).  SUPPLY: the only way a state with q_mode = M_DISTEXT is REACHED is DIST's non-BAD branch
     (Inflate.v inf_DIST: offset := c_val h, then fallthrough into inf_DISTEXT whose NEEDBITS(extra) may LEAVE with offset
     unchanged) -- pres_DIST's Hval : 0 <= c_val h < 65536 (LenTblSide's TblSide on the dist table via inf_decode_ok_facts);
     inf_DISTEXT's NBOk path leaves the mode (MATCH), its NBLeave keeps offset; InflateFast has no M_DISTEXT state; reset is HEAD;
     cross-call re-entry frames s_cur (reach_mode_st_any).  LAST field.  Statements gaining the
     premise: StepPres.reach_mode_distext and StepPres.pres_DISTEXT (LAST binder each). *)
  rm_off16 : q_mode q = M_DISTEXT -> u_offset (s_cur (q_st q)) < 65536;
  (* rm_dsub: the DIST table's level-2 entries are leaf-shaped (antecedent = rm_tblL / rm_tblpd /
     rm_tblwid's LEN-SCC set; the guard [0 < c_op] matches TblWid's conclusion for pointer-shaped root entries and is what
     [inf_decode_dist_leaf240] consumes).  rm_off1: the offset is positive at DISTEXT and MATCH — DIST's non-BAD branch sets
     [offset := c_val h] with [1 <= c_val h] ([dist_offset_pos]: rc_leafpos + rm_dsub + the branch's [land 64 = 0]); DISTEXT adds
     [bits_of extra >= 0]; MATCH's partial copies keep the offset; every other mode is vacuous; leaves / re-entries frame [s_cur].
     BOTH conjuncts: a leave at DISTEXT re-enters at DISTEXT, so the MATCH conjunct alone is not
     step-closed.  Discharges the MATCH offset premise via [StepPres.match_off1_of_reach].  LAST fields.
     rm_wrote0: at
     HEAD nothing has been written in this call -- [q_out] is re-seated to [avail_out] at every entry ([inf_st0]) and the HEAD arm
     writes no output; the row-12 HEAD leaves consume it through [StepPres.reach_mode_hdr0]'s LAST binder.  LAST field. *)
  rm_dsub   : q_mode q = M_LEN \/ q_mode q = M_LEN_ \/ q_mode q = M_LENEXT \/ q_mode q = M_DIST \/ q_mode q = M_DISTEXT
              \/ q_mode q = M_MATCH \/ q_mode q = M_LIT ->
              DistSubLeaf (tbl_of (q_st q) (t_distcode (s_tab (q_st q)))) (t_distbits (s_tab (q_st q)));
  rm_off1   : (q_mode q = M_DISTEXT -> 1 <= u_offset (s_cur (q_st q)))
              /\ (q_mode q = M_MATCH -> 1 <= u_offset (s_cur (q_st q)));
  rm_wrote0 : q_mode q = M_HEAD -> q_out q - o_left (q_ob q) = 0;
  (* the four CODES-table rows at M_CODELENS, rm_tblCL0..3, appended LAST after rm_wrote0 (the LAST law); suppliers at a CODES build = Spec/PngModel/CodesBuildRows.codes_build_rows. *)
  rm_tblCL0 : q_mode q = M_CODELENS -> t_lencode (s_tab (q_st q)) = TRcodes 0;
  rm_tblCL1 : q_mode q = M_CODELENS -> 1 <= t_lenbits (s_tab (q_st q));
  rm_tblCL2 : q_mode q = M_CODELENS -> 2 ^ t_lenbits (s_tab (q_st q)) <= t_next (s_tab (q_st q));
  rm_tblCL3 : q_mode q = M_CODELENS -> forall i, 0 <= i < 2 ^ t_lenbits (s_tab (q_st q)) -> 0 <= c_op (t_codes (s_tab (q_st q)) i) < 256
}.

Definition ReachSt (q : InfSt) : Prop := ReachCore q /\ ReachMode q.

(** ** The dispatch: [ReachSt] discharges every [step_ok_covered] premise
    except the two in-call tail obligations of the TABLE chain, which are
    carried through (their elimination is the knot proof: the TABLE-chain
    arms re-proved with THREADED callee premises, fed by the it_model
    output contracts). *)
Theorem step_ok_reachable :
  forall c q,
    ReachSt q ->
    (q_mode q = M_TABLE \/ q_mode q = M_LENLENS ->
       forall q', q_mode q' = M_CODELENS -> q_pos q' ->
         arm_ok q' (inf_CODELENS c q')) ->
    (q_mode q = M_CODELENS ->
       forall q', q_mode q' = M_LEN_ -> q_pos q' ->
         arm_ok q' (inf_LEN_ q')) ->
    step_ok c q.
Proof.
  intros c q (Hcore & Hmode) HCL HLEN.
  destruct Hcore as [Hpos Hbits Hbytes Hhold Hwin Hwnext Hwhave Hsane
                     Hlen0 Hinbud Hleft24 Hlens Hbhave Hbnlen Hbndist
                     Hamb].
  destruct Hmode as [Hmatch Hlen1 Hextra Hoffext Hlenub HtblL HtblCL
                     Hbldrng Hlens7].
  assert (Hhave24 : br_have (q_br q) <= 4294967290)
    by (destruct Hpos as (_ & Hb0 & _); lia).
  apply step_ok_covered.
  - exact Hpos.
  - exact Hlen0.
  - exact Hmatch.
  - intros _. split; [intros j; exact (proj1 (Hbytes j)) | exact Hhold].
  - intros Hm. split; [exact (Hlen1 Hm) | exact (proj1 Hwnext)].
  - exact Hextra.
  - intros Hm.
    assert (HL : LenTblSide q).
    { apply HtblL.
      destruct Hm as [Hm|Hm]; [right; right; left; exact Hm
                              | right; right; right; left; exact Hm]. }
    exact (proj1 (proj2 (proj2 HL))).
  - exact Hoffext.
  - intros Hm.
    assert (HL : LenTblSide q).
    { apply HtblL.
      destruct Hm as [Hm|Hm]; [left; exact Hm | right; left; exact Hm]. }
    destruct HL as (Htbl & Hlcs & Htds & Hlt & Hdt & Hlbnd & Hlb & Hdb & Hroot0).
    split.
    { intros Hgate.
      apply andb_prop in Hgate as [G1 G2].
      apply Z.leb_le in G1. apply Z.leb_le in G2.
      pose proof Hpos as (Hh & Hb & Hl).
      assert (Hb40 : 0 <= a_bits (len_args q) <= 40)
        by (cbn [len_args a_bits]; lia).
      split.
      { split; [exact G1|]. split; [exact G2|].
        split; [exact Hb40|].
        split; [exact Hlb|]. split; [exact Hdb|].
        split; [exact Hsane|].
        split; [exact Hwhave|]. split; [exact Hwnext|].
        split; [exact Hbytes|]. split; [exact Hwin|].
        split; [exact Hlt|]. split; [exact Hdt|]. exact Hlbnd. }
      split; [exact Htbl|].
      split; [exact Hhave24 | exact Hleft24]. }
    split; [exact Hlcs|]. split; [exact Htds|]. exact (proj1 Hwnext).
  - intros _. exact Hlens.
  - exact HCL.
  - intros Hm.
    split; [exact (HtblCL Hm)|].
    split; [exact Hbhave|]. split; [exact Hbnlen|].
    split; [exact Hbndist|].
    exact (HLEN Hm).
Qed.

(** * Environment walks for the knot proof

    The proved cl/ll walks state budget/lens facts; the knot's threading
    additionally needs, through the same loops: [br_in] constancy, the
    accumulator's nonnegativity, and the 39-bit reader cap.  All three are
    routine inductions over the same skeletons. *)

(** ** [inf_nb] *)

Lemma inf_nb_go_bits39 :
  forall f n b b',
    n <= 32 -> br_bits b <= 39 ->
    inf_nb_go f n b = NBOk b' -> br_bits b' <= 39.
Proof.
  induction f as [|f IH]; intros n b b' Hn Hb H; cbn [inf_nb_go] in H.
  - destruct (Z.ltb (br_bits b) n); [discriminate|].
    injection H as <-. exact Hb.
  - destruct (Z.ltb (br_bits b) n) eqn:E; [|injection H as <-; exact Hb].
    apply Z.ltb_lt in E.
    unfold br_pullbyte in H.
    destruct (Z.eqb (br_have b) 0); [discriminate|].
    apply IH in H; [exact H | exact Hn |].
    cbn [br_bits]. lia.
Qed.

Lemma inf_nb_bits39 :
  forall n b b',
    n <= 32 -> br_bits b <= 39 ->
    inf_nb n b = NBOk b' -> br_bits b' <= 39.
Proof. intros n b b'; apply inf_nb_go_bits39. Qed.

(** ** [inf_fetch] / [inf_fetch2] *)

Lemma inf_fetch_go_in :
  forall f t nb b h b',
    inf_fetch_go f t nb b = FetchOk h b' -> br_in b' = br_in b.
Proof.
  induction f as [|f IH]; intros t nb b h b' H; cbn [inf_fetch_go] in H;
    [discriminate|].
  destruct (Z.leb (c_bits (t (br_bits_of nb b))) (br_bits b));
    [now injection H as <- <-|].
  unfold br_pullbyte in H.
  destruct (Z.eqb (br_have b) 0); [discriminate|].
  apply IH in H. rewrite H. reflexivity.
Qed.

Lemma inf_fetch_in :
  forall t nb b h b',
    inf_fetch t nb b = FetchOk h b' -> br_in b' = br_in b.
Proof. intros t nb b h b'; apply inf_fetch_go_in. Qed.

Lemma inf_fetch_go_hold :
  forall f t nb b h b',
    0 <= br_hold b -> 0 <= br_bits b -> (forall j, 0 <= br_in b j) ->
    inf_fetch_go f t nb b = FetchOk h b' -> 0 <= br_hold b'.
Proof.
  induction f as [|f IH]; intros t nb b h b' Hh Hb Hin H;
    cbn [inf_fetch_go] in H; [discriminate|].
  destruct (Z.leb (c_bits (t (br_bits_of nb b))) (br_bits b));
    [now injection H as <- <-|].
  unfold br_pullbyte in H.
  destruct (Z.eqb (br_have b) 0); [discriminate|].
  apply IH in H; [exact H| | |].
  - cbn [br_hold]. pose proof (Hin (br_next b)).
    pose proof (Z.shiftl_nonneg (br_in b (br_next b)) (br_bits b)). lia.
  - cbn [br_bits]. lia.
  - cbn [br_in]. exact Hin.
Qed.

Lemma inf_fetch_hold :
  forall t nb b h b',
    0 <= br_hold b -> 0 <= br_bits b -> (forall j, 0 <= br_in b j) ->
    inf_fetch t nb b = FetchOk h b' -> 0 <= br_hold b'.
Proof. intros t nb b h b'; apply inf_fetch_go_hold. Qed.

Lemma inf_fetch_go_bits39 :
  forall f t nb b h b',
    (forall i, c_bits (t i) <= 15) ->
    br_bits b <= 39 ->
    inf_fetch_go f t nb b = FetchOk h b' -> br_bits b' <= 39.
Proof.
  induction f as [|f IH]; intros t nb b h b' Ht Hb H;
    cbn [inf_fetch_go] in H; [discriminate|].
  destruct (Z.leb (c_bits (t (br_bits_of nb b))) (br_bits b)) eqn:E;
    [now injection H as <- <-|].
  apply Z.leb_gt in E.
  pose proof (Ht (br_bits_of nb b)).
  unfold br_pullbyte in H.
  destruct (Z.eqb (br_have b) 0); [discriminate|].
  apply IH in H; [exact H | exact Ht |].
  cbn [br_bits]. lia.
Qed.

Lemma inf_fetch_bits39 :
  forall t nb b h b',
    (forall i, c_bits (t i) <= 15) ->
    br_bits b <= 39 ->
    inf_fetch t nb b = FetchOk h b' -> br_bits b' <= 39.
Proof. intros t nb b h b'; apply inf_fetch_go_bits39. Qed.

Lemma inf_fetch2_go_in :
  forall f t lst b h b',
    inf_fetch2_go f t lst b = FetchOk h b' -> br_in b' = br_in b.
Proof.
  induction f as [|f IH]; intros t lst b h b' H; cbn [inf_fetch2_go] in H;
    [discriminate|].
  match type of H with
  | context[Z.leb ?a ?bb] => destruct (Z.leb a bb)
  end; [now injection H as <- <-|].
  unfold br_pullbyte in H.
  destruct (Z.eqb (br_have b) 0); [discriminate|].
  apply IH in H. rewrite H. reflexivity.
Qed.

Lemma inf_fetch2_in :
  forall t lst b h b',
    inf_fetch2 t lst b = FetchOk h b' -> br_in b' = br_in b.
Proof. intros t lst b h b'; apply inf_fetch2_go_in. Qed.

Lemma inf_fetch2_go_hold :
  forall f t lst b h b',
    0 <= br_hold b -> 0 <= br_bits b -> (forall j, 0 <= br_in b j) ->
    inf_fetch2_go f t lst b = FetchOk h b' -> 0 <= br_hold b'.
Proof.
  induction f as [|f IH]; intros t lst b h b' Hh Hb Hin H;
    cbn [inf_fetch2_go] in H; [discriminate|].
  match type of H with
  | context[Z.leb ?a ?bb] => destruct (Z.leb a bb)
  end; [now injection H as <- <-|].
  unfold br_pullbyte in H.
  destruct (Z.eqb (br_have b) 0); [discriminate|].
  apply IH in H; [exact H| | |].
  - cbn [br_hold]. pose proof (Hin (br_next b)).
    pose proof (Z.shiftl_nonneg (br_in b (br_next b)) (br_bits b)). lia.
  - cbn [br_bits]. lia.
  - cbn [br_in]. exact Hin.
Qed.

Lemma inf_fetch2_hold :
  forall t lst b h b',
    0 <= br_hold b -> 0 <= br_bits b -> (forall j, 0 <= br_in b j) ->
    inf_fetch2 t lst b = FetchOk h b' -> 0 <= br_hold b'.
Proof. intros t lst b h b'; apply inf_fetch2_go_hold. Qed.

Lemma inf_fetch2_go_bits39 :
  forall f t lst b h b',
    c_bits lst <= 15 ->
    (forall i, c_bits (t i) <= 15) ->
    br_bits b <= 39 ->
    inf_fetch2_go f t lst b = FetchOk h b' -> br_bits b' <= 39.
Proof.
  induction f as [|f IH]; intros t lst b h b' Hl Ht Hb H;
    cbn [inf_fetch2_go] in H; [discriminate|].
  match type of H with
  | context[Z.leb ?a ?bb] => destruct (Z.leb a bb) eqn:E
  end; [now injection H as <- <-|].
  apply Z.leb_gt in E.
  pose proof (Ht (c_val lst
                  + Z.shiftr (br_bits_of (c_bits lst + c_op lst) b)
                      (c_bits lst))) as Hix.
  unfold br_pullbyte in H.
  destruct (Z.eqb (br_have b) 0); [discriminate|].
  apply IH in H; [exact H | exact Hl | exact Ht |].
  cbn [br_bits]. lia.
Qed.

Lemma inf_fetch2_bits39 :
  forall t lst b h b',
    c_bits lst <= 15 ->
    (forall i, c_bits (t i) <= 15) ->
    br_bits b <= 39 ->
    inf_fetch2 t lst b = FetchOk h b' -> br_bits b' <= 39.
Proof. intros t lst b h b'; apply inf_fetch2_go_bits39. Qed.

(** ** [inf_decode]: composition of the two fetches and two drops *)

Lemma dropbits_in : forall n b, br_in (br_dropbits n b) = br_in b.
Proof. reflexivity. Qed.

Lemma dropbits_hold_nonneg : forall n b,
  0 <= br_hold b -> 0 <= br_hold (br_dropbits n b).
Proof.
  intros n b H. cbn [br_dropbits br_hold]. apply Z.shiftr_nonneg. exact H.
Qed.

Lemma inf_decode_env :
  forall sub t rb b h b2 nb,
    (forall i, 0 <= c_bits (t i) <= 15) ->
    0 <= br_hold b -> 0 <= br_bits b -> (forall j, 0 <= br_in b j) ->
    br_bits b <= 39 ->
    inf_decode sub t rb b = DecOk h b2 nb ->
    br_in b2 = br_in b /\ 0 <= br_hold b2 /\ br_bits b2 <= 39.
Proof.
  intros sub t rb b h b2 nb Ht Hh Hb Hin H39 H. unfold inf_decode in H.
  assert (Htu : forall i, c_bits (t i) <= 15)
    by (intros i; exact (proj2 (Ht i))).
  destruct (inf_fetch t rb b) as [h0 b0|b0|] eqn:Ef;
    [|discriminate|discriminate].
  pose proof (inf_fetch_in _ _ _ _ _ Ef) as Fin.
  pose proof (inf_fetch_hold _ _ _ _ _ Hh Hb Hin Ef) as Fh.
  pose proof (inf_fetch_bits39 _ _ _ _ _ Htu H39 Ef) as F39.
  pose proof (inf_fetch_ok_bits _ _ _ _ _ Ef) as Fcov.
  destruct (inf_fetch_go_entry _ _ _ _ _ _ Ef) as (i0 & ->).
  destruct (sub (t i0)).
  - destruct (inf_fetch2 t (t i0) b0) as [h1 b1|b1|] eqn:Ef2;
      [|discriminate|discriminate].
    pose proof (inf_fetch2_in _ _ _ _ _ Ef2) as F2in.
    assert (Hin0 : forall j, 0 <= br_in b0 j)
      by (intros j; rewrite Fin; apply Hin).
    assert (Hb0 : 0 <= br_bits b0)
      by (pose proof (proj1 (Ht i0)); lia).
    pose proof (inf_fetch2_hold _ _ _ _ _ Fh Hb0 Hin0 Ef2) as F2h.
    pose proof (inf_fetch2_bits39 _ _ _ _ _ (Htu i0) Htu F39 Ef2) as F239.
    destruct (inf_fetch2_go_entry _ _ _ _ _ _ Ef2) as (i1 & ->).
    pose proof (proj1 (Ht i0)) as W0. pose proof (proj1 (Ht i1)) as W1.
    injection H as <- <- <-.
    cbn [br_dropbits br_in br_hold br_bits].
    split; [rewrite F2in; exact Fin|].
    split; [do 2 apply Z.shiftr_nonneg; exact F2h|].
    lia.
  - pose proof (proj1 (Ht i0)) as W0.
    injection H as <- <- <-.
    cbn [br_dropbits br_in br_hold br_bits].
    split; [exact Fin|].
    split; [apply Z.shiftr_nonneg; exact Fh|].
    lia.
Qed.

(** ** [cl_step] / [cl_loop] / [ll_go]: the same three clauses *)

Lemma inf_nb_env :
  forall n b b',
    n <= 32 ->
    0 <= br_hold b -> 0 <= br_bits b -> (forall j, 0 <= br_in b j) ->
    br_bits b <= 39 ->
    inf_nb n b = NBOk b' ->
    br_in b' = br_in b /\ 0 <= br_hold b' /\ br_bits b' <= 39.
Proof.
  intros n b b' Hn Hh Hb Hin H39 H.
  split; [exact (inf_nb_in _ _ _ H)|].
  split; [exact (inf_nb_hold _ _ _ Hh Hb Hin H)|].
  exact (inf_nb_bits39 _ _ _ Hn H39 H).
Qed.

Definition br_env (b b' : BR) : Prop :=
  br_in b' = br_in b /\ 0 <= br_hold b' /\ br_bits b' <= 39
  /\ 0 <= br_bits b'.

Lemma cl_step_env :
  forall t nb tot s,
    TblSide t ->
    0 <= br_have (cl_br s) -> 0 <= br_bits (cl_br s) ->
    0 <= br_hold (cl_br s) -> (forall j, 0 <= br_in (cl_br s) j) ->
    br_bits (cl_br s) <= 39 ->
    match cl_step t nb tot s with
    | ClCont s' | ClDone s' | ClBad s' _ =>
        br_env (cl_br s) (cl_br s')
    | ClLeave _ => True
    | ClFuel => False
    end.
Proof.
  intros t nb tot s Htbl Hh Hb Hhold Hin H39. unfold br_env. unfold cl_step.
  assert (Ht2 : forall i, 0 <= c_bits (t i) <= 15)
    by (intros i; exact (proj1 (Htbl i))).
  assert (Htu : forall i, c_bits (t i) <= 15)
    by (intros i; exact (proj2 (Ht2 i))).
  destruct (Z.leb tot (cl_have s)); cbv beta iota.
  { repeat split; try assumption; lia. }
  destruct (inf_fetch t nb (cl_br s)) as [h b|b|] eqn:Ef; cbv beta iota.
  2:{ exact I. }
  2:{ exfalso. exact (inf_fetch_no_fuel _ _ _ Hh Ef). }
  destruct (inf_fetch_go_entry _ _ _ _ _ _ Ef) as (i0 & Hhe).
  assert (Hcb : 0 <= c_bits h <= 15) by (rewrite Hhe; exact (Ht2 i0)).
  pose proof (inf_fetch_ok_bits _ _ _ _ _ Ef) as Hble.
  pose proof (inf_fetch_in _ _ _ _ _ Ef) as Fin.
  pose proof (inf_fetch_hold _ _ _ _ _ Hhold Hb Hin Ef) as Fh.
  pose proof (inf_fetch_bits39 _ _ _ _ _ Htu H39 Ef) as F39.
  destruct (Z.ltb (c_val h) 16) eqn:Ev16.
  { cbn [cl_br cl_lens cl_have].
    rewrite dropbits_in, dropbits_bits.
    split; [exact Fin|].
    split; [apply dropbits_hold_nonneg; exact Fh|].
    split; lia. }
  destruct (inf_nb (if Z.eqb (c_val h) 16 then c_bits h + 2
                    else if Z.eqb (c_val h) 17 then c_bits h + 3
                    else c_bits h + 7) b) as [b'|b'] eqn:Enb; [|exact I].
  assert (Hneed : (if Z.eqb (c_val h) 16 then c_bits h + 2
                   else if Z.eqb (c_val h) 17 then c_bits h + 3
                   else c_bits h + 7) <= 32)
    by (destruct (Z.eqb (c_val h) 16); destruct (Z.eqb (c_val h) 17); lia).
  assert (Hinb : forall j, 0 <= br_in b j)
    by (intros j; rewrite Fin; apply Hin).
  destruct (inf_nb_env _ _ _ Hneed Fh ltac:(lia) Hinb F39 Enb)
    as (Nin & Nh & N39).
  pose proof (inf_nb_ok _ _ _ Enb) as Nok.
  cbv zeta.
  destruct (Z.eqb (c_val h) 16) eqn:E16v; cbv beta iota.
  { destruct (Z.eqb (cl_have s) 0); cbv beta iota.
    { cbn [cl_br cl_lens cl_have].
      rewrite dropbits_in, dropbits_bits.
      repeat split; try lia.
      - rewrite Nin. exact Fin.
      - apply dropbits_hold_nonneg. exact Nh. }
    destruct (Z.ltb tot (cl_have s
                + (3 + br_bits_of 2 (br_dropbits (c_bits h) b'))));
      cbv beta iota;
      cbn [cl_br cl_lens cl_have];
      rewrite !dropbits_in, !dropbits_bits;
      (repeat split; try lia);
      [ rewrite Nin; exact Fin
      | do 2 apply dropbits_hold_nonneg; exact Nh
      | rewrite Nin; exact Fin
      | do 2 apply dropbits_hold_nonneg; exact Nh ]. }
  destruct (Z.eqb (c_val h) 17) eqn:E17v; cbv beta iota.
  { destruct (Z.ltb tot (cl_have s
                + (3 + br_bits_of 3 (br_dropbits (c_bits h) b'))));
      cbv beta iota;
      cbn [cl_br cl_lens cl_have];
      rewrite !dropbits_in, !dropbits_bits;
      (repeat split; try lia);
      [ rewrite Nin; exact Fin
      | do 2 apply dropbits_hold_nonneg; exact Nh
      | rewrite Nin; exact Fin
      | do 2 apply dropbits_hold_nonneg; exact Nh ]. }
  destruct (Z.ltb tot (cl_have s
              + (11 + br_bits_of 7 (br_dropbits (c_bits h) b'))));
    cbv beta iota;
    cbn [cl_br cl_lens cl_have];
    rewrite !dropbits_in, !dropbits_bits;
    (repeat split; try lia);
    [ rewrite Nin; exact Fin
    | do 2 apply dropbits_hold_nonneg; exact Nh
    | rewrite Nin; exact Fin
    | do 2 apply dropbits_hold_nonneg; exact Nh ].
Qed.

Lemma br_env_trans : forall b0 b1 b2,
  br_env b0 b1 -> br_env b1 b2 -> br_env b0 b2.
Proof.
  intros b0 b1 b2 (I1 & H1 & B1 & N1) (I2 & H2 & B2 & N2).
  split; [rewrite I2; exact I1|]. split; [exact H2|].
  split; [exact B2 | exact N2].
Qed.

Lemma cl_loop_env :
  forall m t nb tot s r,
    TblSide t ->
    0 <= br_have (cl_br s) -> 0 <= br_bits (cl_br s) ->
    0 <= br_hold (cl_br s) -> (forall j, 0 <= br_in (cl_br s) j) ->
    br_bits (cl_br s) <= 39 ->
    lens_ok (cl_lens s) ->
    cl_loop m t nb tot s = Some r ->
    match r with
    | ClDone s' | ClBad s' _ => br_env (cl_br s) (cl_br s')
    | _ => True
    end.
Proof.
  induction m as [|m IH]; intros t nb tot s r Htbl Hh Hb Hhold Hin H39 Hlens H;
    [cbn [cl_loop] in H; discriminate|].
  rewrite cl_loop_S in H.
  pose proof (cl_step_env t nb tot s Htbl Hh Hb Hhold Hin H39) as HE.
  pose proof (cl_step_walk t nb tot s Htbl Hh Hb Hlens) as HW.
  destruct (cl_step t nb tot s) as [s1|s1|s1 m1|s1|] eqn:ES.
  - destruct HE as (E1 & E2 & E3 & E4).
    destruct HW as (W1 & W2 & W3 & W4).
    assert (Hin1 : forall j, 0 <= br_in (cl_br s1) j)
      by (intros j; rewrite E1; apply Hin).
    pose proof (IH t nb tot s1 r Htbl W2 W3 E2 Hin1 E3 W4 H) as HR.
    destruct r as [s'|s'|s' m2|s'|]; try exact HR.
    + refine (br_env_trans _ _ _ _ HR).
      split; [exact E1|]. split; [exact E2|]. split; [exact E3 | exact E4].
    + refine (br_env_trans _ _ _ _ HR).
      split; [exact E1|]. split; [exact E2|]. split; [exact E3 | exact E4].
  - injection H as H; subst r. cbv beta iota. exact HE.
  - injection H as H; subst r. cbv beta iota. exact HE.
  - injection H as H; subst r. cbv beta iota. exact I.
  - contradiction HE.
Qed.

Lemma ll_go_env :
  forall f ncode have lens b,
    0 <= br_have b -> 0 <= br_bits b -> 0 <= br_hold b ->
    (forall j, 0 <= br_in b j) -> br_bits b <= 39 ->
    match ll_go f ncode have lens b with
    | LlOk _ _ b' => br_env b b'
    | LlLeave _ _ _ => True
    end.
Proof.
  induction f as [|f IH]; intros ncode have lens b Hh Hb Hhold Hin H39;
    cbn [ll_go].
  - repeat split; try assumption; lia.
  - destruct (Z.ltb have ncode); cbv beta iota;
      [|repeat split; try assumption; lia].
    destruct (inf_nb 3 b) as [b'|b'] eqn:Enb; cbv beta iota; [|exact I].
    destruct (inf_nb_env 3 b b' ltac:(lia) Hhold Hb Hin H39 Enb)
      as (Nin & Nh & N39).
    pose proof (inf_nb_ok _ _ _ Enb) as N3.
    pose proof (inf_nb_bud _ _ _ Enb) as (NB & NBmono & NHave).
    specialize (NHave Hh).
    assert (Hin' : forall j, 0 <= br_in (br_dropbits 3 b') j)
      by (intros j; rewrite dropbits_in, Nin; apply Hin).
    pose proof (IH ncode (have + 1)
                  (zset lens (inf_order have) (br_bits_of 3 b'))
                  (br_dropbits 3 b')
                  ltac:(rewrite dropbits_have; lia)
                  ltac:(rewrite dropbits_bits; lia)
                  ltac:(apply dropbits_hold_nonneg; exact Nh)
                  Hin'
                  ltac:(rewrite dropbits_bits; lia)) as HR.
    destruct (ll_go f ncode (have + 1)
                (zset lens (inf_order have) (br_bits_of 3 b'))
                (br_dropbits 3 b')) as [hv ls b2|hv ls b2]; [|exact I].
    refine (br_env_trans _ _ _ _ HR).
    unfold br_env. rewrite dropbits_in, dropbits_bits.
    split; [exact Nin|].
    split; [apply dropbits_hold_nonneg; exact Nh|].
    split; lia.
Qed.

(** * HOLDCLEAN support

    The reader-side supply for [rc_holdclean]: every primitive that writes the accumulator keeps
    [br_hold < 2 ^ br_bits] -- INITBITS re-establishes it, PULLBYTE
    preserves it for a byte < 256, DROPBITS(n) preserves it iff [n <= bits]
    (the premise Inflate.v's drop sites get from [inf_nb_ok] / the fetch
    guards / BYTEBITS's [n = bits & 7]) -- so the reader loops ([inf_nb],
    the fetches, [inf_decode]) and the two table walks ([cl_loop], [ll_go])
    transport it.  [br_hc] pairs the row with the [0 <= bits] every pull
    needs ([q_pos]'s second clause); the byte bound rides along because a
    pull reads [br_in]. *)

Definition br_hc (b : BR) : Prop :=
  0 <= br_bits b /\ br_hold b < 2 ^ br_bits b.

(** The ONE spelling bridge to [ZBitsIn.br_wf]'s row 2 (ZBitsIn.v:120),
    which spells the same fact as [br_hold b < Z.shiftl 1 (br_bits b)]. *)
Lemma holdclean_shiftl :
  forall b, br_hold b < 2 ^ br_bits b <-> br_hold b < Z.shiftl 1 (br_bits b).
Proof. intros b. rewrite Z.shiftl_1_l. reflexivity. Qed.

Lemma br_wf_hc : forall b, br_wf b -> br_hc b.
Proof.
  intros b (Hbits & Hhold & _ & _). split; [lia|].
  apply holdclean_shiftl. exact (proj2 Hhold).
Qed.

Lemma hc_of : forall b, br_hc b -> br_hold b < 2 ^ br_bits b.
Proof. intros b [_ H]. exact H. Qed.

Lemma hc_of_core : forall q, ReachCore q -> br_hc (q_br q).
Proof.
  intros q HC. split.
  - exact (proj1 (proj2 (rc_pos q HC))).
  - exact (rc_holdclean q HC).
Qed.

Lemma shiftr_lt_pow2 :
  forall h w n, h < 2 ^ w -> 0 <= n <= w -> Z.shiftr h n < 2 ^ (w - n).
Proof.
  intros h w n Hh Hn. rewrite Z.shiftr_div_pow2 by lia.
  apply Z.div_lt_upper_bound; [apply Z.pow_pos_nonneg; lia|].
  rewrite <- Z.pow_add_r by lia. replace (n + (w - n)) with w by lia.
  exact Hh.
Qed.

Lemma land7_range_hc : forall x, 0 <= x -> 0 <= Z.land x 7 <= x.
Proof.
  intros x Hx.
  replace (Z.land x 7) with (x mod 8)
    by (replace 7 with (Z.ones 3) by reflexivity;
        symmetry; apply Z.land_ones; lia).
  pose proof (Z.mod_pos_bound x 8 ltac:(lia)).
  pose proof (Z.div_mod x 8 ltac:(lia)).
  pose proof (Z.div_pos x 8 Hx ltac:(lia)).
  lia.
Qed.

Lemma initbits_hc : forall b, br_hc (br_initbits b).
Proof.
  intros b. split; cbn [br_initbits br_bits br_hold]; [lia | reflexivity].
Qed.

Lemma dropbits_hc :
  forall n b, br_hc b -> 0 <= n <= br_bits b -> br_hc (br_dropbits n b).
Proof.
  intros n b [Hb Hh] Hn. split; cbn [br_dropbits br_bits br_hold].
  - lia.
  - apply shiftr_lt_pow2; [exact Hh | lia].
Qed.

Lemma bytebits_hc : forall b, br_hc b -> br_hc (br_bytebits b).
Proof.
  intros b Hhc. unfold br_bytebits. apply dropbits_hc; [exact Hhc|].
  destruct Hhc as [Hb _]. exact (land7_range_hc (br_bits b) Hb).
Qed.

Lemma pullbyte_hc :
  forall b b', (forall j, 0 <= br_in b j < 256) -> br_hc b ->
    br_pullbyte b = Some b' ->
    br_hc b' /\ (forall j, 0 <= br_in b' j < 256).
Proof.
  intros b b' Hin [Hb Hh] Hp. unfold br_pullbyte in Hp.
  destruct (Z.eqb (br_have b) 0); [discriminate|]. injection Hp as <-.
  unfold br_hc. cbn [br_bits br_hold br_in]. split; [split; [lia|] | exact Hin].
  rewrite Z.shiftl_mul_pow2 by exact Hb. rewrite Z.pow_add_r by lia.
  change (2 ^ 8) with 256.
  pose proof (Z.pow_pos_nonneg 2 (br_bits b) ltac:(lia) Hb) as Hpos.
  pose proof (Hin (br_next b)) as Hbyte.
  assert (Hm : br_in b (br_next b) * 2 ^ br_bits b <= 255 * 2 ^ br_bits b)
    by (apply Z.mul_le_mono_nonneg_r; lia).
  lia.
Qed.

(** ** [inf_nb] *)
Definition nb_br (r : NB) : BR := match r with NBOk b | NBLeave b => b end.

Lemma inf_nb_go_hc :
  forall f n b r, (forall j, 0 <= br_in b j < 256) -> br_hc b ->
    inf_nb_go f n b = r ->
    br_hc (nb_br r) /\ (forall j, 0 <= br_in (nb_br r) j < 256).
Proof.
  induction f as [|f IH]; intros n b r Hin Hhc H; cbn [inf_nb_go] in H.
  - destruct (Z.ltb (br_bits b) n); subst r; exact (conj Hhc Hin).
  - destruct (Z.ltb (br_bits b) n); [|subst r; exact (conj Hhc Hin)].
    destruct (br_pullbyte b) as [b1|] eqn:Ep; [|subst r; exact (conj Hhc Hin)].
    destruct (pullbyte_hc b b1 Hin Hhc Ep) as (H1 & In1).
    exact (IH n b1 r In1 H1 H).
Qed.

Lemma inf_nb_hc :
  forall n b r, (forall j, 0 <= br_in b j < 256) -> br_hc b ->
    inf_nb n b = r -> br_hc (nb_br r).
Proof.
  intros n b r Hin Hhc H. exact (proj1 (inf_nb_go_hc _ _ _ _ Hin Hhc H)).
Qed.

(** ** [inf_fetch] / [inf_fetch2] *)
Definition fetch_br (r : Fetch) : option BR :=
  match r with FetchOk _ b | FetchLeave b => Some b | FetchFuel => None end.

Lemma inf_fetch_go_hc :
  forall f t nb b r, (forall j, 0 <= br_in b j < 256) -> br_hc b ->
    inf_fetch_go f t nb b = r ->
    forall b', fetch_br r = Some b' ->
    br_hc b' /\ (forall j, 0 <= br_in b' j < 256).
Proof.
  induction f as [|f IH]; intros t nb b r Hin Hhc H b' Hr;
    cbn [inf_fetch_go] in H.
  - subst r. discriminate.
  - destruct (Z.leb (c_bits (t (br_bits_of nb b))) (br_bits b)).
    + subst r. cbn [fetch_br] in Hr. injection Hr as <-. exact (conj Hhc Hin).
    + destruct (br_pullbyte b) as [b1|] eqn:Ep.
      * destruct (pullbyte_hc b b1 Hin Hhc Ep) as (H1 & In1).
        exact (IH t nb b1 r In1 H1 H b' Hr).
      * subst r. cbn [fetch_br] in Hr. injection Hr as <-. exact (conj Hhc Hin).
Qed.

Lemma inf_fetch2_go_hc :
  forall f t lst b r, (forall j, 0 <= br_in b j < 256) -> br_hc b ->
    inf_fetch2_go f t lst b = r ->
    forall b', fetch_br r = Some b' ->
    br_hc b' /\ (forall j, 0 <= br_in b' j < 256).
Proof.
  induction f as [|f IH]; intros t lst b r Hin Hhc H b' Hr;
    cbn [inf_fetch2_go] in H.
  - subst r. discriminate.
  - match type of H with
    | context[Z.leb ?a ?bb] => destruct (Z.leb a bb)
    end.
    + subst r. cbn [fetch_br] in Hr. injection Hr as <-. exact (conj Hhc Hin).
    + destruct (br_pullbyte b) as [b1|] eqn:Ep.
      * destruct (pullbyte_hc b b1 Hin Hhc Ep) as (H1 & In1).
        exact (IH t lst b1 r In1 H1 H b' Hr).
      * subst r. cbn [fetch_br] in Hr. injection Hr as <-. exact (conj Hhc Hin).
Qed.

(** ** [inf_decode] *)
Definition dec_br (r : Dec) : option BR :=
  match r with DecOk _ b _ | DecLeave b => Some b | DecFuel => None end.

Lemma inf_decode_hc :
  forall sub t rb b r,
    (forall i, 0 <= c_bits (t i)) ->
    (forall j, 0 <= br_in b j < 256) -> br_hc b ->
    inf_decode sub t rb b = r ->
    forall b', dec_br r = Some b' -> br_hc b'.
Proof.
  intros sub t rb b r Ht Hin Hhc H b' Hr. unfold inf_decode in H.
  destruct (inf_fetch t rb b) as [h0 b0|b0|] eqn:Ef; cbv beta iota in H.
  - destruct (inf_fetch_go_hc _ _ _ _ _ Hin Hhc Ef b0 eq_refl) as (H0 & In0).
    pose proof (inf_fetch_ok_bits _ _ _ _ _ Ef) as Hle0.
    destruct (inf_fetch_go_entry _ _ _ _ _ _ Ef) as (i0 & Hhe0).
    assert (Hc0 : 0 <= c_bits h0) by (rewrite Hhe0; apply Ht).
    destruct (sub h0); cbv beta iota in H.
    + destruct (inf_fetch2 t h0 b0) as [h1 b1|b1|] eqn:Ef2; cbv beta iota in H.
      * destruct (inf_fetch2_go_hc _ _ _ _ _ In0 H0 Ef2 b1 eq_refl) as (H1 & In1).
        pose proof (inf_fetch2_ok_bits _ _ _ _ _ Ef2) as Hle1.
        destruct (inf_fetch2_go_entry _ _ _ _ _ _ Ef2) as (i1 & Hhe1).
        assert (Hc1 : 0 <= c_bits h1) by (rewrite Hhe1; apply Ht).
        subst r. cbn [dec_br] in Hr. injection Hr as <-.
        apply dropbits_hc; [apply dropbits_hc; [exact H1 | lia] |].
        rewrite dropbits_bits. lia.
      * subst r. cbn [dec_br] in Hr. injection Hr as <-.
        exact (proj1 (inf_fetch2_go_hc _ _ _ _ _ In0 H0 Ef2 b1 eq_refl)).
      * subst r. discriminate.
    + subst r. cbn [dec_br] in Hr. injection Hr as <-.
      apply dropbits_hc; [exact H0 | lia].
  - subst r. cbn [dec_br] in Hr. injection Hr as <-.
    exact (proj1 (inf_fetch_go_hc _ _ _ _ _ Hin Hhc Ef b0 eq_refl)).
  - subst r. discriminate.
Qed.

(** ** [cl_step] / [cl_loop] *)
Definition cl_br_of (r : ClStep) : option BR :=
  match r with
  | ClCont s | ClDone s | ClBad s _ | ClLeave s => Some (cl_br s)
  | ClFuel => None
  end.

Lemma cl_step_hc :
  forall t nb tot s,
    (forall i, 0 <= c_bits (t i)) ->
    (forall j, 0 <= br_in (cl_br s) j < 256) -> br_hc (cl_br s) ->
    forall b', cl_br_of (cl_step t nb tot s) = Some b' ->
    br_hc b' /\ (forall j, 0 <= br_in b' j < 256).
Proof.
  intros t nb tot s Ht Hin Hhc b' Hr. unfold cl_step in Hr.
  destruct (Z.leb tot (cl_have s)); cbv beta iota in Hr.
  { cbn [cl_br_of] in Hr. injection Hr as <-. exact (conj Hhc Hin). }
  destruct (inf_fetch t nb (cl_br s)) as [h b|b|] eqn:Ef; cbv beta iota in Hr;
    [ | cbn [cl_br_of cl_br] in Hr; injection Hr as <-;
        exact (inf_fetch_go_hc _ _ _ _ _ Hin Hhc Ef b eq_refl)
      | discriminate ].
  destruct (inf_fetch_go_hc _ _ _ _ _ Hin Hhc Ef b eq_refl) as (Hb & Inb).
  pose proof (inf_fetch_ok_bits _ _ _ _ _ Ef) as Hle.
  destruct (inf_fetch_go_entry _ _ _ _ _ _ Ef) as (i0 & Hhe).
  assert (Hc0 : 0 <= c_bits h) by (rewrite Hhe; apply Ht).
  destruct (Z.ltb (c_val h) 16); cbv beta iota in Hr.
  { cbn [cl_br_of cl_br] in Hr. injection Hr as <-.
    split; [apply dropbits_hc; [exact Hb | lia] | exact Inb]. }
  cbv zeta in Hr.
  destruct (inf_nb (if Z.eqb (c_val h) 16 then c_bits h + 2
                    else if Z.eqb (c_val h) 17 then c_bits h + 3
                    else c_bits h + 7) b) as [b1|b1] eqn:Enb; cbv beta iota in Hr.
  2:{ cbn [cl_br_of cl_br] in Hr. injection Hr as <-.
      exact (inf_nb_go_hc _ _ _ _ Inb Hb Enb). }
  destruct (inf_nb_go_hc _ _ _ _ Inb Hb Enb) as (H1 & In1).
  cbn [nb_br] in H1, In1.
  pose proof (inf_nb_ok _ _ _ Enb) as Nok.
  assert (Hb2 : br_hc (br_dropbits (c_bits h) b1)).
  { apply dropbits_hc; [exact H1|]. split; [exact Hc0|].
    destruct (Z.eqb (c_val h) 16); [lia|].
    destruct (Z.eqb (c_val h) 17); lia. }
  assert (In2 : forall j, 0 <= br_in (br_dropbits (c_bits h) b1) j < 256)
    by (intros j; rewrite dropbits_in; apply In1).
  destruct (Z.eqb (c_val h) 16) eqn:E16; cbv beta iota in Hr.
  { destruct (Z.eqb (cl_have s) 0); cbv beta iota in Hr.
    { cbn [cl_br_of cl_br] in Hr. injection Hr as <-. exact (conj Hb2 In2). }
    match type of Hr with
    | context[Z.ltb ?a ?bb] => destruct (Z.ltb a bb)
    end; cbv beta iota in Hr; cbn [cl_br_of cl_br] in Hr; injection Hr as <-;
      (split; [apply dropbits_hc; [exact Hb2 | rewrite dropbits_bits; lia]
             | intros j; rewrite dropbits_in; apply In2]). }
  destruct (Z.eqb (c_val h) 17) eqn:E17; cbv beta iota in Hr.
  { match type of Hr with
    | context[Z.ltb ?a ?bb] => destruct (Z.ltb a bb)
    end; cbv beta iota in Hr; cbn [cl_br_of cl_br] in Hr; injection Hr as <-;
      (split; [apply dropbits_hc; [exact Hb2 | rewrite dropbits_bits; lia]
             | intros j; rewrite dropbits_in; apply In2]). }
  match type of Hr with
  | context[Z.ltb ?a ?bb] => destruct (Z.ltb a bb)
  end; cbv beta iota in Hr; cbn [cl_br_of cl_br] in Hr; injection Hr as <-;
    (split; [apply dropbits_hc; [exact Hb2 | rewrite dropbits_bits; lia]
           | intros j; rewrite dropbits_in; apply In2]).
Qed.

Lemma cl_loop_hc :
  forall m t nb tot s r,
    (forall i, 0 <= c_bits (t i)) ->
    (forall j, 0 <= br_in (cl_br s) j < 256) -> br_hc (cl_br s) ->
    cl_loop m t nb tot s = Some r ->
    forall b', cl_br_of r = Some b' -> br_hc b'.
Proof.
  induction m as [|m IH]; intros t nb tot s r Ht Hin Hhc H b' Hr;
    [cbn [cl_loop] in H; discriminate|].
  rewrite cl_loop_S in H.
  destruct (cl_step t nb tot s) as [s1|s1|s1 m1|s1|] eqn:ES.
  - destruct (cl_step_hc t nb tot s Ht Hin Hhc (cl_br s1)) as (H1 & In1);
      [rewrite ES; reflexivity|].
    exact (IH t nb tot s1 r Ht In1 H1 H b' Hr).
  - injection H as H; subst r. cbn [cl_br_of] in Hr. injection Hr as <-.
    exact (proj1 (cl_step_hc t nb tot s Ht Hin Hhc (cl_br s1)
                    ltac:(rewrite ES; reflexivity))).
  - injection H as H; subst r. cbn [cl_br_of] in Hr. injection Hr as <-.
    exact (proj1 (cl_step_hc t nb tot s Ht Hin Hhc (cl_br s1)
                    ltac:(rewrite ES; reflexivity))).
  - injection H as H; subst r. cbn [cl_br_of] in Hr. injection Hr as <-.
    exact (proj1 (cl_step_hc t nb tot s Ht Hin Hhc (cl_br s1)
                    ltac:(rewrite ES; reflexivity))).
  - injection H as H; subst r. discriminate.
Qed.

(** ** [ll_go] *)
Definition ll_br (r : LlRes) : BR :=
  match r with LlOk _ _ b | LlLeave _ _ b => b end.

Lemma ll_go_hc :
  forall f ncode have lens b,
    (forall j, 0 <= br_in b j < 256) -> br_hc b ->
    br_hc (ll_br (ll_go f ncode have lens b)).
Proof.
  induction f as [|f IH]; intros ncode have lens b Hin Hhc; cbn [ll_go].
  - exact Hhc.
  - destruct (Z.ltb have ncode); cbv beta iota; [|exact Hhc].
    destruct (inf_nb 3 b) as [b'|b'] eqn:Enb; cbv beta iota.
    2:{ exact (proj1 (inf_nb_go_hc _ _ _ _ Hin Hhc Enb)). }
    destruct (inf_nb_go_hc _ _ _ _ Hin Hhc Enb) as (H1 & In1).
    cbn [nb_br] in H1, In1.
    pose proof (inf_nb_ok _ _ _ Enb) as N3.
    apply IH; [intros j; rewrite dropbits_in; apply In1
              | apply dropbits_hc; [exact H1 | lia]].
Qed.

(** ** [br_have] monotonicity (pullbyte-only loops never grow [have]) *)

Lemma inf_nb_have_mono :
  forall n b b', inf_nb n b = NBOk b' -> br_have b' <= br_have b.
Proof.
  intros n b b' H. unfold inf_nb in H.
  revert b H. generalize (Z.to_nat n) as f. induction f as [|f IH];
    intros b H; cbn [inf_nb_go] in H.
  - destruct (Z.ltb (br_bits b) n); [discriminate|].
    injection H as <-. lia.
  - destruct (Z.ltb (br_bits b) n); [|injection H as <-; lia].
    unfold br_pullbyte in H.
    destruct (Z.eqb (br_have b) 0); [discriminate|].
    apply IH in H. cbn [br_have] in H. lia.
Qed.

Lemma inf_fetch_go_have_mono :
  forall f t nb b h b',
    inf_fetch_go f t nb b = FetchOk h b' -> br_have b' <= br_have b.
Proof.
  induction f as [|f IH]; intros t nb b h b' H; cbn [inf_fetch_go] in H;
    [discriminate|].
  destruct (Z.leb (c_bits (t (br_bits_of nb b))) (br_bits b));
    [injection H as <- <-; lia|].
  unfold br_pullbyte in H.
  destruct (Z.eqb (br_have b) 0); [discriminate|].
  apply IH in H. cbn [br_have] in H. lia.
Qed.

Lemma inf_fetch_have_mono :
  forall t nb b h b',
    inf_fetch t nb b = FetchOk h b' -> br_have b' <= br_have b.
Proof. intros t nb b h b'; apply inf_fetch_go_have_mono. Qed.

Lemma cl_step_have_mono :
  forall t nb tot s,
    match cl_step t nb tot s with
    | ClCont s' | ClDone s' | ClBad s' _ =>
        br_have (cl_br s') <= br_have (cl_br s)
    | _ => True
    end.
Proof.
  intros t nb tot s. unfold cl_step.
  destruct (Z.leb tot (cl_have s)); cbv beta iota; [lia|].
  destruct (inf_fetch t nb (cl_br s)) as [h b|b|] eqn:Ef; cbv beta iota;
    [|exact I|exact I].
  pose proof (inf_fetch_have_mono _ _ _ _ _ Ef) as Fm.
  destruct (Z.ltb (c_val h) 16).
  { cbn [cl_br]. rewrite dropbits_have. lia. }
  destruct (inf_nb (if Z.eqb (c_val h) 16 then c_bits h + 2
                    else if Z.eqb (c_val h) 17 then c_bits h + 3
                    else c_bits h + 7) b) as [b'|b'] eqn:Enb; [|exact I].
  pose proof (inf_nb_have_mono _ _ _ Enb) as Nm.
  cbv zeta.
  destruct (Z.eqb (c_val h) 16); cbv beta iota.
  { destruct (Z.eqb (cl_have s) 0); cbv beta iota.
    { cbn [cl_br]. rewrite dropbits_have. lia. }
    destruct (Z.ltb tot (cl_have s
                + (3 + br_bits_of 2 (br_dropbits (c_bits h) b'))));
      cbv beta iota; cbn [cl_br]; rewrite !dropbits_have; lia. }
  destruct (Z.eqb (c_val h) 17); cbv beta iota.
  { destruct (Z.ltb tot (cl_have s
                + (3 + br_bits_of 3 (br_dropbits (c_bits h) b'))));
      cbv beta iota; cbn [cl_br]; rewrite !dropbits_have; lia. }
  destruct (Z.ltb tot (cl_have s
              + (11 + br_bits_of 7 (br_dropbits (c_bits h) b'))));
    cbv beta iota; cbn [cl_br]; rewrite !dropbits_have; lia.
Qed.

Lemma cl_loop_have_mono :
  forall m t nb tot s r,
    cl_loop m t nb tot s = Some r ->
    match r with
    | ClDone s' | ClBad s' _ =>
        br_have (cl_br s') <= br_have (cl_br s)
    | _ => True
    end.
Proof.
  induction m as [|m IH]; intros t nb tot s r H;
    [cbn [cl_loop] in H; discriminate|].
  rewrite cl_loop_S in H.
  pose proof (cl_step_have_mono t nb tot s) as HS.
  destruct (cl_step t nb tot s) as [s1|s1|s1 m1|s1|] eqn:ES.
  - pose proof (IH t nb tot s1 r H) as HR.
    destruct r as [s'|s'|s' m2|s'|]; try exact I; lia.
  - injection H as H; subst r. cbv beta iota. exact HS.
  - injection H as H; subst r. cbv beta iota. exact HS.
  - injection H as H; subst r. cbv beta iota. exact I.
  - injection H as H; subst r. cbv beta iota. exact I.
Qed.

Lemma ll_go_have_mono :
  forall f ncode have lens b,
    match ll_go f ncode have lens b with
    | LlOk _ _ b' => br_have b' <= br_have b
    | LlLeave _ _ _ => True
    end.
Proof.
  induction f as [|f IH]; intros ncode have lens b; cbn [ll_go]; [lia|].
  destruct (Z.ltb have ncode); cbv beta iota; [|lia].
  destruct (inf_nb 3 b) as [b'|b'] eqn:Enb; cbv beta iota; [|exact I].
  pose proof (inf_nb_have_mono _ _ _ Enb) as Nm.
  pose proof (IH ncode (have + 1)
                (zset lens (inf_order have) (br_bits_of 3 b'))
                (br_dropbits 3 b')) as HR.
  destruct (ll_go f ncode (have + 1)
              (zset lens (inf_order have) (br_bits_of 3 b'))
              (br_dropbits 3 b')) as [hv ls b2|hv ls b2]; [|exact I].
  rewrite dropbits_have in HR. lia.
Qed.

(** ** The input-bit budget [8*have + bits]

    [br_pullbyte] conserves it and every drop shrinks it, so the two
    LENLENS/CODELENS loops never create input bits -- the walk facts
    [rc_inbud]'s preservation reads.  Crib: the [_have_mono] family
    above; the BR-level halves ([inf_nb_bud]/[inf_fetch_bud]) are
    proved in [InflateThy]. *)

Lemma cl_step_inbud :
  forall t nb tot s,
    (forall i, 0 <= c_bits (t i)) ->
    match cl_step t nb tot s with
    | ClCont s' | ClDone s' | ClBad s' _ =>
        8 * br_have (cl_br s') + br_bits (cl_br s')
          <= 8 * br_have (cl_br s) + br_bits (cl_br s)
    | _ => True
    end.
Proof.
  intros t nb tot s Hw. unfold cl_step.
  destruct (Z.leb tot (cl_have s)); cbv beta iota; [lia|].
  destruct (inf_fetch t nb (cl_br s)) as [h b|b|] eqn:Ef; cbv beta iota;
    [|exact I|exact I].
  destruct (inf_fetch_go_entry _ _ _ _ _ _ Ef) as (i0 & Hhe).
  assert (Hcb : 0 <= c_bits h) by (rewrite Hhe; exact (Hw i0)).
  apply inf_fetch_bud in Ef as (E0 & _).
  destruct (Z.ltb (c_val h) 16).
  { cbn [cl_br]. rewrite dropbits_have, dropbits_bits. lia. }
  destruct (inf_nb (if Z.eqb (c_val h) 16 then c_bits h + 2
                    else if Z.eqb (c_val h) 17 then c_bits h + 3
                    else c_bits h + 7) b) as [b'|b'] eqn:Enb; [|exact I].
  apply inf_nb_bud in Enb as (E1 & _ & _).
  cbv zeta.
  destruct (Z.eqb (c_val h) 16); cbv beta iota.
  { destruct (Z.eqb (cl_have s) 0); cbv beta iota.
    { cbn [cl_br]. rewrite !dropbits_have, !dropbits_bits. lia. }
    destruct (Z.ltb tot (cl_have s
                + (3 + br_bits_of 2 (br_dropbits (c_bits h) b'))));
      cbv beta iota; cbn [cl_br]; rewrite !dropbits_have, !dropbits_bits;
      lia. }
  destruct (Z.eqb (c_val h) 17); cbv beta iota.
  { destruct (Z.ltb tot (cl_have s
                + (3 + br_bits_of 3 (br_dropbits (c_bits h) b'))));
      cbv beta iota; cbn [cl_br]; rewrite !dropbits_have, !dropbits_bits;
      lia. }
  destruct (Z.ltb tot (cl_have s
              + (11 + br_bits_of 7 (br_dropbits (c_bits h) b'))));
    cbv beta iota; cbn [cl_br]; rewrite !dropbits_have, !dropbits_bits;
    lia.
Qed.

Lemma cl_loop_inbud :
  forall m t nb tot s r,
    (forall i, 0 <= c_bits (t i)) ->
    cl_loop m t nb tot s = Some r ->
    match r with
    | ClDone s' | ClBad s' _ =>
        8 * br_have (cl_br s') + br_bits (cl_br s')
          <= 8 * br_have (cl_br s) + br_bits (cl_br s)
    | _ => True
    end.
Proof.
  induction m as [|m IH]; intros t nb tot s r Hw H;
    [cbn [cl_loop] in H; discriminate|].
  rewrite cl_loop_S in H.
  pose proof (cl_step_inbud t nb tot s Hw) as HS.
  destruct (cl_step t nb tot s) as [s1|s1|s1 m1|s1|] eqn:ES.
  - pose proof (IH t nb tot s1 r Hw H) as HR.
    destruct r as [s'|s'|s' m2|s'|]; try exact I; lia.
  - injection H as H; subst r. cbv beta iota. exact HS.
  - injection H as H; subst r. cbv beta iota. exact HS.
  - injection H as H; subst r. cbv beta iota. exact I.
  - injection H as H; subst r. cbv beta iota. exact I.
Qed.

Lemma ll_go_inbud :
  forall f ncode have lens b,
    match ll_go f ncode have lens b with
    | LlOk _ _ b' =>
        8 * br_have b' + br_bits b' <= 8 * br_have b + br_bits b
    | LlLeave _ _ _ => True
    end.
Proof.
  induction f as [|f IH]; intros ncode have lens b; cbn [ll_go]; [lia|].
  destruct (Z.ltb have ncode); cbv beta iota; [|lia].
  destruct (inf_nb 3 b) as [b'|b'] eqn:Enb; cbv beta iota; [|exact I].
  apply inf_nb_bud in Enb as (E1 & _ & _).
  pose proof (IH ncode (have + 1)
                (zset lens (inf_order have) (br_bits_of 3 b'))
                (br_dropbits 3 b')) as HR.
  destruct (ll_go f ncode (have + 1)
              (zset lens (inf_order have) (br_bits_of 3 b'))
              (br_dropbits 3 b')) as [hv ls b2|hv ls b2]; [|exact I].
  rewrite dropbits_have, dropbits_bits in HR. lia.
Qed.

(** ** The lenlens scratch is 3-bit-valued on its written prefix:
    what discharges [dyn_amb_wb]'s CODES guard.  [zset] is
    pointwise and every write is in [0,7], so NO injectivity of
    [inf_order] is needed for preservation — only coverage of [0,19)
    at the end (one [vm_compute] over the literal permutation). *)

Lemma ct_lens_ne_codes : CT_LENS = CT_CODES -> False.
Proof. discriminate. Qed.
Lemma ct_dists_ne_codes : CT_DISTS = CT_CODES -> False.
Proof. discriminate. Qed.

Definition inf_order_cover_chk : bool :=
  forallb (fun i => existsb
                      (fun h => Z.eqb (inf_order (Z.of_nat h)) (Z.of_nat i))
                      (seq 0 19))
          (seq 0 19).

Lemma inf_order_cover_chk_true : inf_order_cover_chk = true.
Proof. vm_compute. reflexivity. Qed.

Lemma inf_order_covers :
  forall i, 0 <= i < 19 -> exists h, 0 <= h < 19 /\ inf_order h = i.
Proof.
  intros i Hi.
  pose proof inf_order_cover_chk_true as Hc.
  unfold inf_order_cover_chk in Hc.
  rewrite forallb_forall in Hc.
  specialize (Hc (Z.to_nat i) ltac:(apply in_seq; lia)).
  apply existsb_exists in Hc as (h & Hhin & Hb).
  apply in_seq in Hhin. apply Z.eqb_eq in Hb.
  rewrite Z2Nat.id in Hb by lia.
  exists (Z.of_nat h). split; [lia | exact Hb].
Qed.

Lemma ll_go_le7 :
  forall f ncode have lens b,
    (forall h, 0 <= h < have -> 0 <= lens (inf_order h) <= 7) ->
    match ll_go f ncode have lens b with
    | LlOk hv ls _ =>
        have <= hv
        /\ (forall h, 0 <= h < hv -> 0 <= ls (inf_order h) <= 7)
    | LlLeave _ _ _ => True
    end.
Proof.
  induction f as [|f IH]; intros ncode have lens b Hpre; cbn [ll_go].
  - split; [lia | exact Hpre].
  - destruct (Z.ltb have ncode); cbv beta iota;
      [|split; [lia | exact Hpre]].
    destruct (inf_nb 3 b) as [b'|b'] eqn:Enb; cbv beta iota; [|exact I].
    pose proof (bits_of_range 3 b' ltac:(lia)) as Hb3.
    change (2 ^ 3) with 8 in Hb3.
    pose proof (IH ncode (have + 1)
                  (zset lens (inf_order have) (br_bits_of 3 b'))
                  (br_dropbits 3 b')) as HR.
    lapply HR.
    2:{ intros h Hh. unfold zset.
        destruct (Z.eqb_spec (inf_order h) (inf_order have)) as [E|NE];
          [lia|].
        apply Hpre.
        assert (h <> have) by (intro; subst; congruence).
        lia. }
    clear HR; intros HR.
    destruct (ll_go f ncode (have + 1)
                (zset lens (inf_order have) (br_bits_of 3 b'))
                (br_dropbits 3 b')) as [hv ls b2|hv ls b2]; [|exact I].
    destruct HR as (Hge & Hp). split; [lia | exact Hp].
Qed.

Lemma ll_zero_le7 :
  forall f have lens,
    (forall h, 0 <= h < have -> 0 <= lens (inf_order h) <= 7) ->
    19 - have <= Z.of_nat f ->
    forall h, 0 <= h < 19 ->
      0 <= snd (ll_zero f have lens) (inf_order h) <= 7.
Proof.
  induction f as [|f IH]; intros have lens Hpre Hf h Hh;
    cbn [ll_zero snd].
  - apply Hpre. cbn [Z.of_nat] in Hf. lia.
  - destruct (Z.ltb_spec have 19) as [Hlt|Hge]; cbv beta iota.
    + apply IH; [| lia | exact Hh].
      intros h' Hh'. unfold zset.
      destruct (Z.eqb_spec (inf_order h') (inf_order have)) as [E|NE];
        [lia|].
      apply Hpre.
      assert (h' <> have) by (intro; subst; congruence).
      lia.
    + cbn [snd]. apply Hpre. lia.
Qed.

(** * The knot: TABLE -> LENLENS -> CODELENS -> LEN_ with discharged tails.

    THE ONE RESIDUAL: [DynTblOk] below — a record, one field per
    consumer-facing conjunct of the dynamic live-table contract, so the
    inhabitation proof can discharge the fields individually;
    [DynTblOkHolds.DynTblOk_holds] proves it. *)

(** The two accepted builds of one CODELENS trip, as data + equations.
    [db_cs] is the codes array BEFORE the builds; the LENS build lands at
    offset 0, the DISTS build at [o_used] of the first. *)
Record DynBuild : Type := mkDynBuild {
  db_cs    : ztbl;
  db_lens  : zarr;
  db_nlen  : Z;
  db_ndist : Z;
  db_o1    : ItOut;
  db_o2    : ItOut
}.

Definition db_ok (d : DynBuild) : Prop :=
  amb_ok (db_cs d)
  /\ it_wf CT_LENS (db_lens d) (db_nlen d) 9
  /\ it_model CT_LENS (db_lens d) (db_nlen d) 9
       (fun i => db_cs d (0 + i)) = Some (db_o1 d)
  /\ o_ret (db_o1 d) = 0
  /\ it_wf CT_DISTS (fun i => db_lens d (i + db_nlen d)) (db_ndist d) 6
  /\ it_model CT_DISTS (fun i => db_lens d (i + db_nlen d)) (db_ndist d) 6
       (fun i => codes_wb (db_cs d) 0 (o_tbl (db_o1 d))
                   ((0 + o_used (db_o1 d)) + i)) = Some (db_o2 d)
  /\ o_ret (db_o2 d) = 0.

(** The state shape CODELENS installs from an accepted pair. *)
Definition db_installed (d : DynBuild) (q' : InfSt) : Prop :=
  t_lencode (s_tab (q_st q')) = TRcodes 0
  /\ t_lenbits (s_tab (q_st q')) = o_bits (db_o1 d)
  /\ t_distcode (s_tab (q_st q')) = TRcodes (0 + o_used (db_o1 d))
  /\ t_distbits (s_tab (q_st q')) = o_bits (db_o2 d)
  /\ t_codes (s_tab (q_st q'))
     = codes_wb (codes_wb (db_cs d) 0 (o_tbl (db_o1 d)))
         (0 + o_used (db_o1 d)) (o_tbl (db_o2 d)).

(** THE residual record. *)
Record DynTblOk : Prop := mkDynTblOk {
  dyn_codes_tblside :
    forall lens codes root0 cs o,
      amb_ok cs ->
      it_wf CT_CODES lens codes root0 ->
      it_model CT_CODES lens codes root0 (fun i => cs (0 + i)) = Some o ->
      o_ret o = 0 ->
      TblSide (fun i => codes_wb cs 0 (o_tbl o) (0 + i));
  (* amb_ok preservation through ONE build (any ctype, offset k): the
     written region by entry-shape provenance, the rest by [amb_ok cs]
     and the o_tbl/t0 frame fact of the fill.  NO acceptance premise:
     CODELENS/LENLENS install [codes_wb]
     BEFORE testing the build's return, so the qbad successors of
     REJECTED builds consume this too. *)
  dyn_amb_wb :
    forall ty lens codes root0 cs k o,
      amb_ok cs ->
      it_wf ty lens codes root0 ->
      (* guard: it_enough never caps CT_CODES, so an
         it_wf-legal CODES call with root0 below the max length opens
         unbounded sub-table windows and a u16-wrapped pointer val can be
         0 while op-live, breaking [amb_ok]'s val-positivity in the
         WRITTEN table.  The cap makes CODES open no windows at all;
         the real LENLENS call discharges it from the 3-bit write walk. *)
      (ty = CT_CODES -> forall i, 0 <= i < codes -> lens i <= root0) ->
      it_model ty lens codes root0 (fun i => cs (k + i)) = Some o ->
      amb_ok (codes_wb cs k (o_tbl o));
  dyn_wf_tbl :
    forall d q', db_ok d -> db_installed d q' -> if_wf_tbl (len_args q');
  dyn_lcside :
    forall d q', db_ok d -> db_installed d q' ->
      LcSide (tbl_of (q_st q') (t_lencode (s_tab (q_st q'))));
  dyn_tblside_d :
    forall d q', db_ok d -> db_installed d q' ->
      TblSide (tbl_of (q_st q') (t_distcode (s_tab (q_st q'))));
  dyn_two_l :
    forall d q', db_ok d -> db_installed d q' ->
      lcode_two_level (if_ctx (len_args q'));
  dyn_two_d :
    forall d q', db_ok d -> db_installed d q' ->
      dcode_two_level (if_ctx (len_args q'));
  dyn_lenbits : forall d, db_ok d -> 1 <= o_bits (db_o1 d) <= 15;
  dyn_distbits : forall d, db_ok d -> 1 <= o_bits (db_o2 d) <= 15;
  (* the masked-root op-shape clause at the
     installed LEN view; inhabitation = RootEntry projection of the
     proved coverage (DynTblOkHolds). *)
  dyn_root_opshape :
    forall d q', db_ok d -> db_installed d q' ->
      lcode_root_opshape (tbl_of (q_st q') (t_lencode (s_tab (q_st q'))))
        (t_lenbits (s_tab (q_st q')))
}.

(** [if_wf_tbl]'s bundled package IS the length bound. *)
Lemma wf_tbl_len_bounded :
  forall a, if_wf_tbl a -> lcode_len_bounded (if_ctx a).
Proof.
  intros a ((n & Hup & Hir & _ & _) & _).
  exists n. split; [exact Hup | exact Hir].
Qed.

(** The unconditional core the knot threads (a projection of [ReachCore]
    that the constructed tail states can carry). *)
Definition CoreFacts (q : InfSt) : Prop :=
  q_pos q
  /\ br_bits (q_br q) <= 39
  /\ (forall j, 0 <= br_in (q_br q) j < 256)
  /\ (forall j, 0 <= w_win (s_win (q_st q)) j < 256)
  /\ 0 <= w_wnext (s_win (q_st q)) <= w_wsize (s_win (q_st q))
  /\ 0 <= w_whave (s_win (q_st q)) <= w_wsize (s_win (q_st q))
  /\ t_sane (s_tab (q_st q)) = 1
  /\ 8 * br_have (q_br q) + br_bits (q_br q) <= 34359738320
  /\ o_left (q_ob q) <= 4294967295
  /\ 0 <= br_hold (q_br q)
  /\ amb_ok (t_codes (s_tab (q_st q))).

Lemma core_of_reach : forall q, ReachCore q -> CoreFacts q.
Proof.
  intros q [Hpos Hbits Hbytes Hhold Hwin Hwnext Hwhave Hsane Hlen0 Hh24
            Hl24 Hlens Hbh Hbn Hbd Hamb].
  split; [exact Hpos|]. split; [exact Hbits|]. split; [exact Hbytes|].
  split; [exact Hwin|]. split; [exact Hwnext|]. split; [exact Hwhave|].
  split; [exact Hsane|]. split; [exact Hh24|]. split; [exact Hl24|].
  split; [exact Hhold|]. exact Hamb.
Qed.

(** The discharged bottom of the chain: LEN_ from the threaded facts. *)
Lemma tail_LEN_ok :
  forall q', q_mode q' = M_LEN_ -> CoreFacts q' -> LenTblSide q' ->
    arm_ok q' (inf_LEN_ q').
Proof.
  intros q' Hm (Hpos & Hbits & Hbytes & Hwin & Hwnext & Hwhave & Hsane
                & Hh24 & Hl24 & Hhold & Hamb) HL.
  destruct HL as (Htbl & Hlcs & Htds & Hlt & Hdt & Hlbnd & Hlb & Hdb & Hroot0).
  apply arm_LEN_; try assumption.
  2:{ exact (proj1 Hwnext). }
  - intros Hgate.
    apply andb_prop in Hgate as [G1 G2].
    apply Z.leb_le in G1. apply Z.leb_le in G2.
    pose proof Hpos as (Hh & Hb & Hl).
    assert (Hb40 : 0 <= a_bits (len_args q') <= 40)
      by (cbn [len_args a_bits]; lia).
    split.
    { split; [exact G1|]. split; [exact G2|].
      split; [exact Hb40|].
      split; [exact Hlb|]. split; [exact Hdb|].
      split; [exact Hsane|].
      split; [exact Hwhave|]. split; [exact Hwnext|].
      split; [exact Hbytes|]. split; [exact Hwin|].
      split; [exact Hlt|]. split; [exact Hdt|]. exact Hlbnd. }
    split; [exact Htbl|].
    split; [lia | exact Hl24].
Qed.

(** [bsimp] plus the table/build projections the tail states read. *)
Ltac ksimp :=
  bsimp;
  cbn [t_sane t_lencode t_lenbits t_distcode t_distbits t_codes t_next
       b_lens b_have b_nlen b_ndist].

Section Knot.

Variable Hdyn : DynTblOk.

(** [inf_CODELENS] with the LEN_ tail DISCHARGED: where the proved
    [arm_CODELENS] carries the tail as a quantified premise (the coverage
    ledger), this one hands the constructed state to
    [tail_LEN_ok], with the table bundle produced by [Hdyn] at the
    [DynBuild] the arm itself just accepted. *)
(* The two CoreFacts conjuncts whose goal projects the
   constructed state's TABLE (t_sane / t_codes through eight nested set_* on s_tab) are closed by the bare `exact` (lazy conversion), not by `ksimp`, whose
   cbn refolds the setter chain at a far higher cost. *)
Lemma reach_CODELENS :
  forall c q,
    q_mode q = M_CODELENS ->
    CoreFacts q ->
    lens_ok (b_lens (s_bld (q_st q))) ->
    0 <= b_have (s_bld (q_st q)) ->
    0 < b_nlen (s_bld (q_st q)) <= 288 ->
    0 < b_ndist (s_bld (q_st q)) <= 32 ->
    TblSide (tbl_of (q_st q) (t_lencode (s_tab (q_st q)))) ->
    arm_ok q (inf_CODELENS c q).
Proof.
  ltac2:(KReplay.run1 (kr_t_StepReach ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000g001Og002mS10g003GS11g004dS12f0O1g006AS13O3g007^S14f1O1g009@S15g00:aS16g00<>S17g00=ZS18f2O1O1O1O1g00?5S19g00?QS1:g00?oS1;Q17Q18f3O1O1O1O2g00ALS1<g00AgS1=Q1:g00BCS1>Q17Q18f4O1O1O1S1?O2Q19Q1?g00C`S1@g00D>S1AQ1AQ1AQ1AQ1Ag00DcS1BQ1AQ1Ag00EHS1CO1O1S1DO1S1EO1O1O1O1O1O1S1FO2O2Q1<Q1=Q1:g00EmS1GQ17Q18f5O1O1O1S1HO2Q19Q1HQ1@Q1AQ1AQ1AQ1DO1S1IO1S1JO1S1KO1S1LO2O2g00GKS1Mg00HlS1NQ18f6O1g00JIS1Og00KiS1PQ18f6O1O1O1O2O1f5Q14f7O1Q1<g00MES1Qf8O1Q1<Q19g00NdS1Rg00PBS1Sf8O1O1S1TQ1@Q1BQ1BQ1EO1S1UO1O1S1VO2Q1<g00Q]S1WQ1<Q19Q1:g00R;S1XQ1Sf9O1f0O2S1YO2Q1=Q1YQ1@Q1AQ1AQ1AQ1KO1O1O1S1ZO1S1[O2O2i201jpB1120Q1<Q1WQ1<Q19Q1:g00SWS1\g00U3S1]Q18f9O1O1f0O2S1^O2Q1=Q1^Q1[O2O2pB1120Q1<Q1<Q19Q1:g00VOS1_Q1]Q18f8O1O1S1`O1S1aO2Q19Q1ag00WmS1bQ1`O1S1cO2O2Q1<Q1<Q19Q1:g00YKS1dQ1`O1S1eO2Q19Q1eQ1cO2O2Q1<Q10Q1Wg00ZiS1fQ1PQ18f8O1O1S1gO1Q1@Q1CO1O3Q1<Q19g00\FS1hg00\cS1iQ1@Q1IO1S1jg00]@S1kQ1Sf8O1O1O2Q1TO2Q1@Q1AQ1AQ1AQ1AQ1BQ1AQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1CO1O1O1S1lO1O1S1mO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1nO1O1O1O1O1O1O1S1oO2Q1<Q19g00^^S1pg00`;S1qf8O1O1Q1@Q1BQ1BQ1BQ1nO1O1O1O1S1rO2Q1<Q19Q1:g00aVS1sQ1Sf8O1O1O2g00c4S1tg00dTS1uQ1gO1O1O2O2O2O2O2O2O2O2O2g00f2S1vf9g00gRS1wf:f9O2O2f0Q1Qf:O1Q1<Q19Q1RQ1Sf;O1O1S1xQ1VO2Q1<Q1WQ1<Q19Q1:Q1XQ1Sf<O1f0O2S1yO2Q1=Q1yQ1[O2O2pB1120Q1<Q1WQ1<Q19Q1:Q1\Q1]Q18f<O1O1S1zf0O2S1{O2Q1=Q1{Q1[O2O2pB1120Q1<Q1<Q19Q1:Q1_Q1]Q18f;O1O1S1|O1S1}O2Q19Q1}Q1bQ1|O1S1~O2O2Q1<Q1<Q19Q1:Q1dQ1|O1S20O2Q19Q20Q1~O2O2Q1<Q10Q1WQ1fQ1PQ18f;O1O1S21O1Q1@Q1CO1O3Q1<Q19Q1hQ1iQ1jQ1kQ1Sf;O1O1O2Q1xO2Q1oO2Q1<Q19Q1pQ1qf;O1O1Q1rO2Q1<Q19Q1:Q1sQ1Sf;O1O1O2Q1tQ1uQ21O1O1O2O2O2O2O2O2O2O2O2Q1<Q19Q1RQ1Sf<O1O1S22Q1VO2Q1<Q1WQ1<Q19Q1:Q1XQ1Sf=O1f0O2S23O2Q1=Q23Q1[O2O2pB1120Q1<Q1WQ1<Q19Q1:Q1\Q1]Q18f=O1O1f0O2S24O2Q1=Q24Q1[O2O2pB1120Q1<Q1<Q19Q1:Q1_Q1zO1S25O2Q19Q25Q1bQ1zO1S26O2O2Q1<Q1<Q19Q1:Q1dQ1zO1S27O2Q19Q27Q26O2O2Q1<Q10Q1WQ1fQ1PQ18f<O1O1S28O1Q1@Q1CO1O3Q1<Q19Q1hQ1iQ1jQ1kQ1Sf<O1O1O2Q22O2Q1oO2Q1<Q19Q1pQ1qf<O1O1Q1rO2Q1<Q19Q1:Q1sQ1Sf<O1O1O2Q1tQ1uQ28O1O1O2O2O2O2O2O2O2O2Q1vf=Q1wf>f=O2O2f0Q19Q1RQ1Sf>O1O1Q1VO2Q1<Q1WQ1<Q19Q1:Q1XQ1Sf@O1f0O2S29O2Q1=Q29Q1[O2O2pB1120Q1<Q1WQ1<Q19Q1:Q1\Q1]Q18f@O1O1S2:f0O2S2;O2Q1=Q2;Q1[O2O2pB1120Q1<Q1<Q19Q1:Q1_Q1]Q18f?O1O1S2<O1S2=O2Q19Q2=Q1bQ2<O1S2>O2O2Q1<Q1<Q19Q1:Q1dQ2<O1S2?O2Q19Q2?Q2>O2O2Q1<Q10Q1WQ1fQ1PQ18f?O1O1S2@O1Q1@Q1CO1O3Q1<Q19Q1hQ1iQ1jQ1kQ1Sf?O1O1O2Q1RQ1Sf?O1O1O2Q1oO2Q1<Q19Q1pQ1qf?O1O1Q1rO2Q1<Q19Q1:Q1sQ1Sf?O1O1O2Q1tQ1uQ2@O1O1O2O2O2O2O2O2O2O2Q1<Q1WQ1<Q19Q1:Q1XQ1SfAO1f0O2S2AO2Q1=Q2AQ1[O2O2pB1120Q1<Q1WQ1<Q19Q1:Q1\Q1]Q18fAO1O1f0O2S2BO2Q1=Q2BQ1[O2O2pB1120Q1<Q1<Q19Q1:Q1_Q2:O1S2CO2Q19Q2CQ1bQ2:O1S2DO2O2Q1<Q1<Q19Q1:Q1dQ2:O1S2EO2Q19Q2EQ2DO2O2Q1<Q10Q1WQ1fQ1PQ18f@O1O1S2FO1Q1@Q1CO1O3Q1<Q19Q1hQ1iQ1jQ1kQ1Sf@O1O1O2Q1RQ1Sf@O1O1O2Q1oO2Q1<Q19Q1pQ1qf@O1O1Q1rO2Q1<Q19Q1:Q1sQ1Sf@O1O1O2Q1tQ1uQ2FO1O1O2O2O2O2O2O2O2Q1vfAQ1wfBfAO2O2f0Q1WQ1<Q19Q1:Q1XQ1SfCO1f0O2S2GO2Q1=Q2GQ1[O2O2pB1120Q1<Q1WQ1<Q19Q1:Q1\Q1]Q18fDO1O1S2Hf0O2S2IO2Q1=Q2IQ1[O2O2pB1120Q1<Q1<Q19Q1:Q1_Q1]Q18fCO1O1S2JO1S2KO2Q19Q2KQ1bQ2JO1S2LO2O2Q1<Q1<Q19Q1:Q1dQ2JO1S2MO2Q19Q2MQ2LO2O2Q1<Q10Q1WQ1fQ1PQ18fCO1O1S2NO1Q1@Q1CO1O3Q1<Q19Q1hQ1iQ1jQ1kQ1SfCO1O1O2Q1RQ1SfCO1O1O2Q1oO2Q1<Q19Q1pQ1qfCO1O1Q1rO2Q1<Q19Q1:Q1sQ1SfCO1O1O2Q1tQ1uQ2NO1O1O2O2O2O2O2O2O2Q1<Q1WQ1<Q19Q1:Q1\Q1]Q18fEO1O1f0O2S2OO2Q1=Q2OQ1[O2O2pB1120Q1<Q1<Q19Q1:Q1_Q2HO1S2PO2Q19Q2PQ1bQ2HO1S2QO2O2Q1<Q1<Q19Q1:Q1dQ2HO1S2RO2Q19Q2RQ2QO2O2Q1<Q10Q1WQ1fQ1PQ18fDO1O1S2SO1Q1@Q1CO1O3Q1<Q19Q1hQ1iQ1jQ1kQ1SfDO1O1O2Q1RQ1SfDO1O1O2Q1oO2Q1<Q19Q1pQ1qfDO1O1Q1rO2Q1<Q19Q1:Q1sQ1SfDO1O1O2Q1tQ1uQ2SO1O1O2O2O2O2O2O2Q1vfEQ1wfFfEO2O2f0Q1WQ1<Q19Q1:Q1\Q1]Q18fGO1O1S2Tf0O2S2UO2Q1=Q2UQ1[O2O2pB1120Q1<Q1<Q19Q1:Q1_Q2TO1S2VO2Q19Q2VQ1bQ2TO1S2WO2O2Q1<Q1<Q19Q1:Q1dQ2TO1S2XO2Q19Q2XQ2WO2O2Q1<Q10Q1WQ1fQ1PQ18fGO1O1S2YO1Q1@Q1CO1O3Q1<Q19Q1hQ1iQ1jQ1kQ1SfGO1O1O2Q1RQ1SfGO1O1O2Q1oO2Q1<Q19Q1pQ1qfGO1O1Q1rO2Q1<Q19Q1:Q1sQ1SfGO1O1O2Q1tQ1uQ2YO1O1O2O2O2O2O2O2Q1<Q1<Q19Q1:Q1_Q1]Q18fHO1O1S2ZO1S2[O2Q19Q2[Q1bQ2ZO1S2\O2O2Q1<Q1<Q19Q1:Q1dQ2ZO1S2]O2Q19Q2]Q2\O2O2Q1<Q10Q1WQ1fQ1PQ18fHO1O1S2^O1Q1@Q1CO1O3Q1<Q19Q1hQ1iQ1jQ1kQ1SfHO1O1O2Q1RQ1SfHO1O1O2Q1oO2Q1<Q19Q1pQ1qfHO1O1Q1rO2Q1<Q19Q1:Q1sQ1SfHO1O1O2Q1tQ1uQ2^O1O1O2O2O2O2O2Q1vfIQ1wfJfIO2O2f0Q1<Q19Q1:Q1_Q1]Q18fJO1O1S2_O1S2`O2Q19Q2`Q1bQ2_O1O2O2Q1<Q1<Q19Q1:Q1dQ1]Q18fKO1O1S2aO1S2bO2Q19Q2bQ1bQ2aO1O2O2Q1<Q10Q1WQ1fQ1PQ18fKO1O1S2cO1Q1@Q1CO1O3Q1<Q19Q1hQ1iQ1jQ1kQ1SfKO1O1O2Q1RQ1SfKO1O1O2Q1oO2Q1<Q19Q1pQ1qfKO1O1Q1rO2Q1<Q19Q1:Q1sQ1SfKO1O1O2Q1tQ1uQ2cO1O1O2O2O2O2O2Q1<Q1<Q19Q1:Q1dQ1]Q18fLO1O1S2dO1S2eO2Q19Q2eQ1bQ2dO1O2O2Q1<Q10Q1WQ1fQ1PQ18fLO1O1S2fO1Q1@Q1CO1O3Q1<Q19Q1hQ1iQ1jQ1kQ1SfLO1O1O2Q1RQ1SfLO1O1O2Q1oO2Q1<Q19Q1pQ1qfLO1O1Q1rO2Q1<Q19Q1:Q1sQ1SfLO1O1O2Q1tQ1uQ2fO1O1O2O2O2O2Q1vfMQ1wfNfMO2O2f0Q1<Q19Q1:Q1dQ1]Q18fNO1O1S2gO1S2hO2Q19Q2hQ1bQ2gO1O2O2Q1<Q10Q1WQ1fQ1PQ18fOO1O1S2iO1Q1@Q1CO1O3Q1<Q19Q1hQ1iQ1jQ1kQ1SfOO1O1O2Q1RQ1SfOO1O1O2Q1oO2Q1<Q19Q1pQ1qfOO1O1Q1rO2Q1<Q19Q1:Q1sQ1SfOO1O1O2Q1tQ1uQ2iO1O1O2O2O2O2Q1<Q10Q1WQ1fQ1PQ18fPO1O1S2jO1Q1@Q1CO1O3Q1<Q19Q1hQ1iQ1jQ1kQ1SfPO1O1O2Q1RQ1SfPO1O1O2Q1oO2Q1<Q19Q1pQ1qfPO1O1Q1rO2Q1<Q19Q1:Q1sQ1SfPO1O1O2Q1tQ1uQ2jO1O1O2O2O2Q1vfQQ1wfRfQO2O2f0Q10Q1WQ1fQ1PQ18fRO1O1O1Q1@Q1CO1O3Q1<Q19Q1hQ1iQ1jQ1kQ1SfSO1O1O2Q1RQ1SfSO1O1O2Q1oO2Q1<Q19Q1pQ1qfSO1O1Q1rO2Q1<Q19Q1:Q1sQ1SfSO1O1O2Q1tQ1uQ1PQ18fSO1O1O1O1O2O2O2Q1<Q19Q1hQ1iQ1jQ1kQ1SfTO1O1O2Q1RQ1SfTO1O1O2Q1oO2Q1<Q19Q1pQ1qfTO1O1Q1rO2Q1<Q19Q1:Q1sQ1SfTO1O1O2Q1tQ1uQ1PQ18fTO1O1O1O1O2O2Q1vfUQ1wfVfUO2O2f0Q19Q1hQ1iQ1jQ1kQ1SfVO1O1O2Q1RQ1SfVO1O1O2Q1oO2Q1<Q19Q1pQ1qfWO1O1Q1rO2Q1<Q19Q1:Q1sQ1SfWO1O1O2Q1tQ1uQ1PQ18fWO1O1O1O1O2O2Q1<Q19Q1pQ1qfXO1O1Q1rO2Q1<Q19Q1:Q1sQ1SfXO1O1O2Q1tQ1uQ1PQ18fXO1O1O1O1O2Q1vfYQ1wfZfYO2O2f0Q19Q1pQ1qfZO1O1Q1rO2Q1<Q19Q1:Q1sQ1Sf[O1O1O2Q1tQ1uQ1PQ18f[O1O1O1O1O2Q1<Q19Q1:Q1sQ1Sf\O1O1O2Q1tQ1uQ1PQ18f\O1O1O1O1Q1vf]Q1wf^f]O2O2f0Q19Q1:Q1sQ1Sf^O1O1O2Q1tQ1uQ1PQ18f_O1O1O1O1fUQ1Qf`O1Q1<Q19Q1:Q1kQ1SfaO1O1O2Q1<Q19Q1:Q1RQ1SfaO1O1O2Q19Q1:Q1pQ1qfaO1O1O2O2Q1vfbQ1wfcfbO2O2f0Q19Q1:Q1kQ1SfcO1O1O2Q1<Q19Q1:Q1RQ1SfdO1O1O2Q19Q1:Q1pQ1qfdO1O1O2O2Q1<Q19Q1:Q1RQ1SfeO1O1O2Q19Q1:Q1pQ1qfeO1O1O2Q1vffQ1wfgffO2O2f0Q19Q1:Q1RQ1SfgO1O1O2Q19Q1:Q1pQ1qfhO1O1O2p-0Q1Wg00i5S2kg00iUS2lO1g00jAS2mQ2lO1g00jaS2nQ1Wf1O2S2og00k?S2pQ1WO1g00k]S2qg00lAS2rQ1WO1g00llS2sg00mKS2tQ2tg00mkS2ug00nKS2vQ2rQ1WO1Q2sQ2tQ2tQ2ug00noS2wQ2rQ1WO1Q2sQ2tQ2tQ2ug00oSS2xQ1Wg010>S2yQ1WQ1:O2S2zg010aS2{g011HS2|Q1WQ1CO2S2}O4g011kS2~O7S30g012KQ2rQ1WO1Q2sQ2tQ2tQ2uf3O6S31O7S32g012oS33Q2tO1Q2wQ2rQ1WO1Q2sQ2tQ2tQ2uQ2xQ1WQ2zg013QS34Q2}O4Q2~O7S35O8g0148Q2rQ1WO1Q2uO2S36g014Zf0f2g015LS37g015fS38g016FS39O2Q10Q38g016ff0f2O2Q39O3dg017RQ1WQ1:f1O3O4S3:i214__ffpB2121i228__varmappB2122i235__witpB2123i244__x1pB0124i254__p1pB0125S3;p-0Q1WQ1<Q1=Q1:f0O2f1O2S3<Q19Q1:f1O2S3=pB1000pB1124pB1125S3>f0Q19Q1>Q17Q18fjO1O1S3?O1S3@Q1FO2Q3@feO3i267__arithpB2126Q19Q1:Q1>Q17Q18fiO1O1O1O2Q3;Q3>f0Q19Q1GQ17Q18fkO1O1S3AO1S3BQ1LO2Q3BfeO3pB2126Q19Q1:Q1GQ3?O1O2g0181Q1NQ18fkO1Q1OQ1PQ18fkO1O1S3CO1O2S3Dg019cS3EQ3CO1S3FQ1hQ1>Q3AO1Q3BO2S3Gg01;CS3HQ1;Q3AO1Q16Q3AO1Q1SfkO1O3S3IQ1WQ2kQ2lO1Q2mQ2lO1Q2oQ2pQ1WO1Q2qQ2rQ1WO1Q2sQ2tQ2tQ2uQ35Q33Q2tO1Q35O8Q36Q3:pB2121pB2122pB2123pB0124S3JQ1WQ19Q1:f0O2S3KQ3=pB1000pB1124S3Lf0Q1kQ1SflO1O1f8O2pB2126Q19Q1:Q1kg01<`S3MQ3IO1O1O2eQ3JQ3Lf0Q1;Q17Q18flO1O1S3NO1S3OfhO2pB2126Q19Q1:g01><S3PQ3IO1O2eO6g01?ZS3Qg01@4S3RQ3RQ1<Q10g01ASS3SQ3RO1g01B5S3Tg01CSS3Ug01D2S3VQ1hQ1>Q3NO1Q1GQ3NO1O2S3WO1O1Q1NQ18flO1Q1OQ1PQ18flO1O1S3XO1O2Q3EQ3XO1Q3WQ3HQ3OQ16Q3NO1Q1SflO1O3O5g01DRS3YQ3Rf0O2S3ZO3g01E4S3[f0O1O2i271rpB0127O2Q3QQ3RQ3RQ1<Q10Q3SQ3RO1Q3TQ3UQ3VQ1hQ1>Q17Q18fmO1O1S3\O1S3]Q1GQ3\O1O2S3^O1O1Q1NQ18fmO1Q1OQ1PQ18fmO1O1S3_O1O2Q3EQ3_O1Q3^Q3HQ1;Q3\O1Q16Q3\O1Q1SfmO1O3O5S3`Q3ZO3Q3[f0O1O2pB0127Q1vfmQ3SQ3Rg01FUS3aQ3`Q3RQ3af0g01H5S3bQ38Q3ag01IUS3cg01J2S3df0Q1[O2Q1:O2S3eg01KPS3fg01M0S3gg01NKS3hg01OiS3ifog01QGS3jg01RfS3kQ18foO1Q3Pf0O1O2Q3df0O1O2O2Q3Mf0O1O2S3lg01TES3mO2O1Q3Sg01UjS3nQ3nQ3nQ1WQ1WO2S3oQ1WO2S3pg01VJS3qO2S3rQ3ag01WbS3sQ18Q3lO1g01YBS3tQ3df0O1Q1>Q17Q18foO1O1S3uO1S3vQ1@Q1EO1S3wQ1:O6Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3ag01ZaS3xQ3cf1Q1:O2O1S3yQ3fQ3gg01[?S3zQ3iQ3hQ3ifvQ3jQ3kQ18fvO1Q3Pf7O1O2Q3df7O1O2O2Q3Mf7O1O2S3{g01\^S3|g01^>S3}g01_]S3~g01a?S40Q18Q3{O1g01baS41Q1:O1O2f0O2f2O2f4O2S42O2f1O2g01d@S43O2O1Q3SQ3rQ3aQ3sQ42g01ejS44Q1WQ3df8Q1hf0Q1>Q17Q18fwO1O1S45O1S46O2O2i281ipB0128Q1GQ17Q18fvO1O1S47O1S48Q1@Q1AQ1BQ1CO1O1S49O1S4:f2O6Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ3zQ3iQ3hQ3if}Q3jQ3kQ18f}O1Q3Pf>O1O2Q3df>O1O2O2Q3Mf>O1O2S4;Q3|Q3}Q3~Q40Q18Q4;O1Q41Q1:O1O2f7O2f9O2f;O2S4<O2f8O2Q3|Q3}g01gJS4=g01hmS4>Q4<Q41f9O1O2f0O2f2O2f4O2O2f1O2S4?g01jPS4@O2O1Q38Q3aQ3cg01l7S4Af~O1g01mUS4BO2g01o3S4Cg020SS4DQ4?g021oS4EO2S4FO1g023LS4GQ4FO1n0100000020101n0100000020101i292p1i2:2rdi2;4bdstn200112900012112:12;i2<2p0i2=3nx2n200112<00012112912=i2>1pi2?3cd2n200112>00012112<12?Q3bi2@1xn10112@00021112>00n0100000020101i2A2rli2B2bln200112900012112A12Bi2C2nxn200112<00012112912Ci2D2cdn200112>00012112<12DQ3bn10112@00021112>00n0100000020001Q3fQ3gQ3hQ3ifpQ3jQ3kQ18fpO1Q3Pf1O1O2Q3df1O1O2O2Q3Mf1O1O2f0O2O1Q4CQ3lO1Q3bi2E2c0i2F1si2G1mn0112E00051012F1112F2012F12G1012F00Q3bn10112@00021112E00O2f0Q3RQ1<Q10Q3SQ3RO1Q3TQ3UQ3VQ1hQ3vQ1GQ3uO1O2S4HO1O1Q1NQ18foO1Q1OQ1PQ18foO1O1S4IO1O2Q3EQ4IO1Q4HQ3HQ1;Q3uO1Q16Q3uO1Q1SfoO1O3O5Q3ZO3Q3[f0O1O2Q1<Q10Q3SQ3RO1Q3TQ3UQ3VQ1hQ1>Q17Q18fpO1O1S4JO1Q1GQ4JO1O2S4KO1O1Q1NQ18fpO1Q1OQ1PQ18fpO1O1S4LO1O2Q3EQ4LO1Q4KQ3HQ1;Q4JO1Q16Q4JO1Q1SfpO1O3O5Q3YQ3Rf1O2O3Q3[f1O1Q1vfqQ3SQ3RQ3aQ3TQ3UQ3VQ1hQ1>Q17Q18fqO1O1S4MO1Q1GQ4MO1O2S4NO1O1Q1NQ18fqO1Q1OQ1PQ18fqO1O1S4OO1O2Q3EQ4OO1Q4NQ3HQ1;Q4MO1Q16Q4MO1Q1SfqO1O3O5Q3RQ3af0Q3bQ38Q3aQ3eQ3fQ3gQ3hQ3ifsQ3jQ3kQ18fsO1Q3Pf0O1O2Q3df0O1O2O2Q3Mf0O1O2S4PQ3mO2O1Q3SQ3rQ3aQ3sQ18Q4PO1Q3tQ3df0O1Q1>Q17Q18fsO1O1O1Q3wQ1:O6Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ3hQ3ifzQ3jQ3kQ18fzO1Q3Pf7O1O2Q3df7O1O2O2Q3Mf7O1O2S4QQ3|Q3}Q3~Q40Q18Q4QO1Q41Q1:O1O2f0O2f2O2f4O2S4RO2f1O2Q43O2O1Q3SQ3rQ3aQ3sQ4RQ44Q1WQ3df8Q1hf0Q1>Q17Q18f{O1O1O1O2O2pB0128Q1GQ17Q18fzO1O1S4SO1S4TQ4:f2O6Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ3zQ3iQ3hQ3ip+01BQ3jQ3kQ18p+01BO1Q3Pf>O1O2Q3df>O1O2O2Q3Mf>O1O2S4UQ3|Q3}Q3~Q40Q18Q4UO1Q41Q1:O1O2f7O2f9O2f;O2S4VO2f8O2Q3|Q3}Q4=Q4>Q4VQ41f9O1O2f0O2f2O2f4O2O2f1O2S4WQ4@O2O1Q38Q3aQ3cQ4Ap+01CO1Q4BO2Q4CQ4DQ4WQ4EO2S4XO1Q4GQ4XO1n0100000020101n0100000020101n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3bn10112@00021112>00n0100000020101n200112900012112A12Bn200112<00012112912Cn200112>00012112<12DQ3bn10112@00021112>00n0100000020001Q3fQ3gQ3hQ3iftQ3jQ3kQ18ftO1Q3Pf1O1O2Q3df1O1O2O2Q3Mf1O1O2f0O2O1Q4CQ4PO1Q3bn0112E00051012F1112F2012F12G1012F00Q3bn10112@00021112E00O2f0Q10Q3SQ3RO1Q3TQ3UQ3VQ1hQ1>Q17Q18frO1O1S4YO1Q1GQ4YO1O2S4ZO1O1Q1NQ18frO1Q1OQ1PQ18frO1O1S4[O1O2Q3EQ4[O1Q4ZQ3HQ1;Q4YO1Q16Q4YO1Q1SfrO1O3O5Q3YQ3Rf3O2O3Q3[f4O1g024kS4\Q3SQ3RO1Q3YQ3Rf5O2Q3SQ3RO1Q1vfuQ3SQ3RQ3af0Q3RQ3af0Q3bQ38Q3aQ3eQ3fQ3gQ3hQ3ifwQ3jQ3kQ18fwO1Q3Pf0O1O2Q3df0O1O2O2Q3Mf0O1O2S4]Q3mO2O1Q3SQ3rQ3aQ3sQ18Q4]O1Q3tQ3df0O1Q46Q3wQ1:O6Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ3hQ3if~Q3jQ3kQ18f~O1Q3Pf7O1O2Q3df7O1O2O2Q3Mf7O1O2S4^Q3|Q3}Q3~Q40Q18Q4^O1Q41Q1:O1O2f0O2f2O2f4O2S4_O2f1O2Q43O2O1Q3SQ3rQ3aQ3sQ4_Q44Q1WQ3df8Q1hf0Q1>Q17Q18p+01@O1O1O1O2O2pB0128Q1GQ17Q18f~O1O1O1Q4:f2O6Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ3zQ3iQ3hQ3ip+01FQ3jQ3kQ18p+01FO1Q3Pf>O1O2Q3df>O1O2O2Q3Mf>O1O2S4`Q3|Q3}Q3~Q40Q18Q4`O1Q41Q1:O1O2f7O2f9O2f;O2S4aO2f8O2Q3|Q3}Q4=Q4>Q4aQ41f9O1O2f0O2f2O2f4O2O2f1O2S4bQ4@O2O1Q38Q3aQ3cQ4Ap+01GO1Q4BO2Q4CQ4DQ4bQ4EO2S4cO1Q4GQ4cO1n0100000020101n0100000020101n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3bn10112@00021112>00n0100000020101n200112900012112A12Bn200112<00012112912Cn200112>00012112<12DQ3bn10112@00021112>00n0100000020001Q3fQ3gQ3hQ3ifxQ3jQ3kQ18fxO1Q3Pf1O1O2Q3df1O1O2O2Q3Mf1O1O2f0O2O1Q4CQ4]O1Q3bn0112E00051012F1112F2012F12G1012F00Q3bn10112@00021112E00O2i2H1opB012Hg025IQ3UQ3VQ1hQ1>Q17Q18ftO1O1S4dO1Q1GQ4dO1S4eO2S4fO1O1S4gQ1NQ18ftO1Q1OQ1PQ18ftO1O1S4hO1O2S4iQ3EQ4hO1S4jQ4fQ3HQ1;Q4dO1Q16Q4dO1Q1SftO1O3S4kf5fmf@f<fqf1O;Q3Rp-0f5g026oS4lQ1<Q19Q1hQ1iQ1jQ1kQ3Mf0O1O1S4mO2Q1RQ3Mf0O1O1S4nO2S4oQ1hQ1iQ1jQ1kQ3MQ3HQ1;Q17Q18fuO1O1S4pO1Q16Q4pO1Q1SfuO1O3S4qO1S4rO1O2Q1RQ4rO1O2O2Q1<Q19Q1:Q4mO2Q1<Q19Q1:Q4nO2Q15Q3df0O1O1O2O2S4sO2Q1<Q19Q1hQ1iQ1jQ1kQ3Mf1O1O1S4tO2Q1RQ3Mf1O1O1S4uO2S4vQ1hQ1iQ1jQ1kQ3MQ3HQ1;Q47O1Q16Q47O1Q1SfvO1O3S4wO1S4xO1O2Q1RQ4xO1O2O2Q1<Q19Q1:Q4tO2Q1<Q19Q1:Q4uO2Q15Q3df1O1O1O2O2S4yO2Q4lg027KS4zi2I2s0i2J2s'i2K2m0n0112700051012I1112J2112J12K1012I00g027hQ3UQ3VQ1hQ1>Q4pO1S4{Q1GQ4pO1O2S4|O1O1Q1NQ18fuO1Q1OQ1PQ18fuO1O1S4}O1O2Q3EQ4}O1Q4|Q4qf6fnfAf=fFQ1Wg029LS4~Q19Q1:Q1XQ1SfvO1f0O2S50O2Q1=Q50Q1[O2fcf0O1O3pB0120fffrf2O>Q3Rp-0f6Q4lg029gS51Q4xQ3Mf0O1O2Q51Q3MQ3HQ1;Q45O1Q16Q45O1Q1SfwO1O3S52O1S53Q3Mf1O1O2Q4lQ4ln0112700051012I1012J2012J12K1012I00g02;FQ3UQ3VQ1hQ1>Q47O1Q48O2S54O1O1Q1NQ18fvO1Q1OQ1PQ18fvO1O1S55O1O2Q3EQ55O1Q54Q4wf7f3O7Q3Rp-0f7Q4lQ19Q4mQ1kQ53O1O2Q19Q4tQ1kQ3MQ3HQ1;Q17Q18fxO1O1S56O1Q16Q56O1Q1SfxO1O3S57O1S58O1S59O2Q4lQ4ln0112700051012I1012J2012J12K1012I00g02=0Q3UQ3VQ1hQ46Q1GQ45O1O2S5:O1O1Q1NQ18fwO1Q1OQ1PQ18fwO1O1S5;O1O2Q3EQ5;O1Q5:Q52f8Q1WQ4~Q19Q1:g02>VQ1NQ18fxO1Q1OQ1PQ18fxO1O1S5<O1S5=f0O3S5>O1S5?O2S5@Q19Q5?Q1@Q1lO1S5AO2S5BQ4~Q1<Q5@Q5BO2Q1<Q19Q1:g02@0Q5>O1S5CO2Q1=Q5CQ1@Q1AQ1AQ1AQ1AQ1AQ1AQ1AQ1AQ1ZO1O1O1O1O1O1O1O1O1O2O2fqf0O1O3O3pB0128f4O8Q3Rp-0f8Q4lQ19Q4oQ1hQ1iQ1jQ59O2Q1RQ58O1O2O2Q19Q4vQ1hQ1iQ1jQ1kQ3MQ3HQ1;Q17Q18fyO1O1S5DO1Q16Q5DO1Q1SfyO1O3S5EO1S5FO1O2Q1RQ5FO1O2O2Q4lQ4ln0112700051012I1112J2112J12K1012I00Q3RQ10Q3SQ3RO1Q3TQ3UQ3VQ1hQ1>Q5DO1Q1GQ5DO1O2S5GO1O1Q1NQ18fyO1Q1OQ1PQ18fyO1O1S5HO1O2Q3EQ5HO1Q5GQ5EO5Q3ZO3Q3[f1O1Q3Rp-0f2Q4lQ1<Q19Q4oQ1hQ1iQ1jQ1kQ1Sf|O1O1O2Q1RQ1Sf|O1O1O2S5IO2Q4sO2Q1<Q19Q4vQ1hQ1iQ1jQ1kQ1Sf}O1O1O2Q1RQ1Sf}O1O1O2O2Q4yO2Q4lQ4zn0112700051012I1112J2112J12K1012I00Q3Rp-0f3Q4lQ51Q1Sf}O1Q3Mf0O1O2Q51Q1Sf~O1Q3Mf1O1O2Q4lQ4ln0112700051012I1012J2012J12K1012I00Q3Rp-0f4Q4lQ19Q4mQ1kQ1Sf~O1O1S5JO2Q19Q4tQ1kQ1Sp+01@O1O1S5KO2Q4lQ4ln0112700051012I1012J2012J12K1012I00Q3Rp-0f5Q4lQ19Q4oQ1hQ1iQ1jQ5KO2Q1RQ1Sp+01@O1O1O2S5LO2Q19Q4vQ1hQ1iQ1jQ1kQ1Sp+01AO1O1S5MO2Q1RQ1Sp+01AO1O1O2S5NO2Q4lQ4ln0112700051012I1012J2012J12K1012I00Q1vp+01@Q3RQ3af6Q3bQ38Q3aQ3eQ3fQ3gQ3hQ3ip+01AQ3jQ3kQ18p+01AO1Q3Pf0O1O2Q3df0O1O2O2Q3Mf0O1O2S5OQ3mO2O1Q3SQ3rQ3aQ3sQ18Q5OO1Q3tQ3df0O1Q1>Q17Q18p+01AO1O1O1Q3wQ1:O6Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ3hQ3ip+01HQ3jQ3kQ18p+01HO1Q3Pf7O1O2Q3df7O1O2O2Q3Mf7O1O2S5PQ3|Q3}Q3~Q40Q18Q5PO1Q41Q1:O1O2f0O2f2O2f4O2S5QO2f1O2Q43O2O1Q3SQ3rQ3aQ3sQ5QQ44Q1WQ3df8Q1hf0Q1>Q17Q18p+01IO1O1S5RO1O2O2pB0128Q1GQ17Q18p+01HO1O1O1Q4:f2O6Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ3zQ3iQ3hQ3ip+01OQ3jQ3kQ18p+01OO1Q3Pf>O1O2Q3df>O1O2O2Q3Mf>O1O2S5SQ3|Q3}Q3~Q40Q18Q5SO1Q41Q1:O1O2f7O2f9O2f;O2S5TO2f8O2Q3|Q3}Q4=Q4>Q5TQ41f9O1O2f0O2f2O2f4O2O2f1O2S5UQ4@O2O1Q38Q3aQ3cQ4Ap+01PO1Q4BO2Q4CQ4DQ5UQ4EO2S5VO1Q4GQ5VO1n0100000020101n0100000020101n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3bn10112@00021112>00n0100000020101n200112900012112A12Bn200112<00012112912Cn200112>00012112<12DQ3bn10112@00021112>00n0100000020001Q3fQ3gQ3hQ3ip+01BQ3jQ3kQ18p+01BO1Q3Pf1O1O2Q3df1O1O2O2Q3Mf1O1O2f0O2O1Q4CQ5OO1Q3bn0112E00051012F1112F2012F12G1012F00O2i2L4HBgtpB112Li2M2HMpB112Mi2N2HEpB112Ni2O2HWpB112Oi2P5HexitpB112Pi2Q2HrpB112Qf9g02AIS5WQ10Q3SQ3RO1Q3TQ3UQ3VQ1hQ1>Q4SO1Q4TO2S5XO1O1Q1NQ18fzO1Q1OQ1PQ18fzO1O1S5YO1O2Q3EQ5YO1Q5XQ3HQ1;Q4SO1Q16Q4SO1Q1SfzO1O3O5S5ZQ3YQ3Rg02BfS5[f0O1O2O3Q3[Q5[f1O1O1Q4lQ4lQ4lQ4lg02DES5\Q1vp+01AQ3bO2f4O2pB012LpB012MpB012NpB012OpB012PpB012Qi2R2s1pB012Rf0O1Q5WQ10Q3SQ3RO1Q5ZQ3YQ3Rg02DdS5]f0O1O2O3Q3[Q5]f1O1O1Q1<Q19Q1hQ1iQ1jQ1kQ3Mf2O1O1S5^O2Q1RQ3Mf2O1O1S5_O2Q5IO2Q1<Q19Q1:Q5^O2Q1<Q19Q1:Q5_O2Q15Q3df2O1O1O2O2O2Q51Q1Sf}O1Q3Mf3O1O2Q19Q1kQ3Mf4O1O1Q5JO2Q19Q1hQ1iQ1jQ1kQ3Mf5O1O1S5`O2Q1RQ3Mf5O1O1O2Q5LO2Q1<Q19Q1hQ1iQ1jQ1kQ3Mf6O1O1S5aO2Q1RQ3Mf6O1O1S5bO2S5cQ5NO2Q1<Q19Q1:Q5aO2Q1<Q19Q1:Q5bO2Q15Q3df6O1O1O2O2Q1vp+01BQ38Q3aQ3cQ3df7Q1[O2Q1:O2Q3fQ3gQ3hQ3ip+01BQ3jQ3kQ18p+01BO1Q3Pf7O1O2Q3df7O1O2O2Q3Mf7O1O2S5dQ3mO2O1Q3SQ3rQ3aQ3sQ18Q5dO1Q3tQ3df7O1Q1>Q17Q18p+01BO1O1O1Q3wQ1:O6Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ3hQ3ip+01IQ3jQ3kQ18p+01IO1Q3Pf>O1O2Q3df>O1O2O2Q3Mf>O1O2S5eQ3|Q3}Q3~Q40Q18Q5eO1Q41Q1:O1O2f0O2f2O2f4O2S5fO2f1O2Q43O2O1Q3SQ3rQ3aQ3sQ5fQ44Q1WQ3df?Q1hf0Q1>Q17Q18p+01JO1O1O1S5gO2O2pB0128Q1GQ5RO1Q4:f2O6Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ3zQ3iQ3hQ3ip+01PQ3jQ3kQ18p+01PO1Q3PfEO1O2Q3dfEO1O2O2Q3MfEO1O2S5hQ3|Q3}Q3~Q40Q18Q5hO1Q41Q1:O1O2f7O2f9O2f;O2S5iO2f8O2Q3|Q3}Q4=Q4>Q5iQ41f9O1O2f0O2f2O2f4O2O2f1O2S5jQ4@O2O1Q38Q3aQ3cQ4Ap+01QO1Q4BO2Q4CQ4DQ5jQ4EO2S5kO1Q4GQ5kO1n0100000020101n0100000020101n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3bn10112@00021112>00n0100000020101n200112900012112A12Bn200112<00012112912Cn200112>00012112<12DQ3bn10112@00021112>00n0100000020001O2f3Q19Q1hQ1iQ1jQ1kQ3Mf8O1O1O2Q1RQ3Mf8O1O1O2Q1hQ1iQ1jQ1kQ1Sp+01CO1O1O2Q1RQ1Sp+01CO1O1O2S5lO2Q1<Q19Q1:Q1kQ3Mf9O1O1S5mO2Q1<Q19Q1:Q1RQ3Mf9O1O1S5nO2Q15Q3df9O1O1O2O2Q1<Q19Q1:Q1kQ3Mf:O1O1O2S5oQ1<Q19Q1:Q1RQ3Mf:O1O1O2Q15Q3df:O1O1O2S5pQ1vp+01FQ38Q3aQ3cQ3df;Q1[O2Q1:O2Q3fQ3gQ3hQ3ip+01FQ3jQ3kQ18p+01FO1Q3Pf;O1O2Q3df;O1O2O2Q3Mf;O1O2S5qQ3mO2O1Q3SQ3rQ3aQ3sQ18Q5qO1Q3tQ3df;O1Q1>Q17Q18p+01FO1O1O1Q3wQ1:O6Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ3hQ3ip+01MQ3jQ3kQ18p+01MO1Q3PfBO1O2Q3dfBO1O2O2Q3MfBO1O2S5rQ3|Q3}Q3~Q40Q18Q5rO1Q41Q1:O1O2f0O2f2O2f4O2S5sO2f1O2Q43O2O1Q3SQ3rQ3aQ3sQ5sQ44Q1WQ3dfCQ1hf0Q1>Q17Q18p+01NO1O1O1S5tO2O2pB0128Q1GQ17Q18p+01MO1O1O1Q4:f2O6Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ3zQ3iQ3hQ3ip+01TQ3jQ3kQ18p+01TO1Q3PfIO1O2Q3dfIO1O2O2Q3MfIO1O2S5uQ3|Q3}Q3~Q40Q18Q5uO1Q41Q1:O1O2f7O2f9O2f;O2S5vO2f8O2Q3|Q3}Q4=Q4>Q5vQ41f9O1O2f0O2f2O2f4O2O2f1O2S5wQ4@O2O1Q38Q3aQ3cQ4Ap+01UO1Q4BO2Q4CQ4DQ5wQ4EO2S5xO1Q4GQ5xO1n0100000020101n0100000020101n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3bn10112@00021112>00n0100000020101n200112900012112A12Bn200112<00012112912Cn200112>00012112<12DQ3bn10112@00021112>00n0100000020001O2f0Q19Q1:Q1kQ3Mf<O1O1O2Q1<Q19Q1:Q1RQ3Mf=O1O1O2Q15Q3df=O1O1O2Q1<Q19Q1:Q1RQ3Mf>O1O1O2S5yQ15Q3df>O1O1S5zQ1vp+01JQ38Q3aQ3cQ3df?Q1[O2Q1:O2Q3fQ3gQ3hQ3ip+01JQ3jQ3kQ18p+01JO1Q3Pf?O1O2Q3df?O1O2O2Q3Mf?O1O2S5{Q3mO2O1Q3SQ3rQ3aQ3sQ18Q5{O1Q3tQ3df?O1Q5gQ3wQ1:O6Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ3hQ3ip+01QQ3jQ3kQ18p+01QO1Q3PfFO1O2Q3dfFO1O2O2Q3MfFO1O2S5|Q3|Q3}Q3~Q40Q18Q5|O1Q41Q1:O1O2f0O2f2O2f4O2S5}O2f1O2Q43O2O1Q3SQ3rQ3aQ3sQ5}Q44Q1WQ3dfGQ1hf0Q1>Q17Q18p+01RO1O1O1S5~O2O2pB0128Q1GQ17Q18p+01QO1O1O1Q4:f2O6Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ3zQ3iQ3hQ3ip+01XQ3jQ3kQ18p+01XO1Q3PfMO1O2Q3dfMO1O2O2Q3MfMO1O2S60Q3|Q3}Q3~Q40Q18Q60O1Q41Q1:O1O2f7O2f9O2f;O2S61O2f8O2Q3|Q3}Q4=Q4>Q61Q41f9O1O2f0O2f2O2f4O2O2f1O2S62Q4@O2O1Q38Q3aQ3cQ4Ap+01YO1Q4BO2Q4CQ4DQ62Q4EO2S63O1Q4GQ63O1n0100000020101n0100000020101n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3bn10112@00021112>00n0100000020101n200112900012112A12Bn200112<00012112912Cn200112>00012112<12DQ3bn10112@00021112>00n0100000020001O2f0Q19Q1:Q1RQ3Mf@O1O1O2Q15Q3dfAO1O1Q1<Q10g02FCS64Q1XQ3MfBO1O1Q1XQ1Sp+01MO1O1O3Q1<Q19Q1:Q1sQ3MfBO1O1O2Q1<Q19Q1RQ3MfBO1O1S65Q1VO2Q19Q1:Q65O2O2O2Q1vp+01NQ38Q3aQ3cQ3dfCQ1[O2Q1:O2Q3fQ3gQ3hQ3ip+01NQ3jQ3kQ18p+01NO1Q3PfCO1O2Q3dfCO1O2O2Q3MfCO1O2S66Q3mO2O1Q3SQ3rQ3aQ3sQ18Q66O1Q3tQ3dfCO1Q5tQ3wQ1:O6Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ3hQ3ip+01UQ3jQ3kQ18p+01UO1Q3PfJO1O2Q3dfJO1O2O2Q3MfJO1O2S67Q3|Q3}Q3~Q40Q18Q67O1Q41Q1:O1O2f0O2f2O2f4O2S68O2f1O2Q43O2O1Q3SQ3rQ3aQ3sQ68Q44Q1WQ3dfKQ1hf0Q1>Q17Q18p+01VO1O1O1S69O2O2pB0128Q1GQ17Q18p+01UO1O1O1Q4:f2O6Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ3zQ3iQ3hQ3ip+01\Q3jQ3kQ18p+01\O1Q3PfQO1O2Q3dfQO1O2O2Q3MfQO1O2S6:Q3|Q3}Q3~Q40Q18Q6:O1S6;Q41Q1:O1O2f7O2f9O2f;O2S6<O2f8O2Q3|Q3}Q4=Q4>Q6<Q41f9O1O2f0O2f2O2f4O2O2f1O2S6=Q4@O2O1Q38Q3aQ3cQ4Ap+01]O1Q4BO2Q4CQ4DQ6=Q4EO2S6>O1Q4GQ6>O1n0100000020101n0100000020101n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3bn10112@00021112>00n0100000020101n200112900012112A12Bn200112<00012112912Cn200112>00012112<12DQ3bn10112@00021112>00n0100000020001O2f>Q10Q64Q1XQ3MfDO1O1Q1XQ1Sp+01OO1O1O3Q1<Q19Q1:Q1sQ3MfEO1O1O2Q1<Q19Q1RQ3MfEO1O1S6?Q1VO2Q19Q1:Q6?O2O2O2Q1<Q19Q1:Q1sQ3MfFO1O1O2Q1<Q19Q1RQ3MfFO1O1S6@Q1VO2Q19Q1:Q6@O2O2Q1vp+01RQ38Q3aQ3cQ3dfGQ1[O2Q1:O2Q3fQ3gQ3hQ3ip+01RQ3jQ3kQ18p+01RO1Q3PfGO1O2Q3dfGO1O2O2Q3MfGO1O2S6AQ3mO2O1Q3SQ3rQ3aQ3sQ18Q6AO1Q3tQ3dfGO1Q5~Q3wQ1:O6Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ3hQ3ip+01YQ3jQ3kQ18p+01YO1Q3PfNO1O2Q3dfNO1O2O2Q3MfNO1O2S6BQ3|Q3}Q3~Q40Q18Q6BO1Q41Q1:O1O2f0O2f2O2f4O2S6CO2f1O2Q43O2O1Q3SQ3rQ3aQ3sQ6CQ44Q1WQ3dfOQ1hf0Q1>Q17Q18p+01ZO1O1O1S6DO2O2pB0128Q1GQ17Q18p+01YO1O1O1Q4:f2O6Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ3zQ3iQ3hQ3ip+01`Q3jQ3kQ18p+01`O1Q3PfUO1O2Q3dfUO1O2O2Q3MfUO1O2S6EQ3|Q3}Q3~Q40Q18Q6EO1S6FQ41Q1:O1O2S6Gf7O2f9O2f;O2S6HO2f8O2Q3|Q3}Q4=Q4>Q6HQ41f9O1O2f0O2f2O2f4O2O2f1O2S6IQ4@O2O1Q38Q3aQ3cQ4Ap+01aO1Q4BO2Q4CQ4DQ6IQ4EO2S6JO1Q4GQ6JO1n0100000020101n0100000020101n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3bn10112@00021112>00n0100000020101n200112900012112A12Bn200112<00012112912Cn200112>00012112<12DQ3bn10112@00021112>00n0100000020001O2f0Q19Q1:Q1sQ3MfHO1O1O2Q1<Q19Q1RQ3MfIO1O1S6KQ1VO2Q19Q1:Q6KO2O2Q1<Q19Q1RQ3MfJO1O1S6LQ1VO2Q19Q1:Q6LO2Q1vp+01VQ38Q3aQ3cQ3dfKQ1[O2Q1:O2Q3fQ3gQ3hQ3ip+01VQ3jQ3kQ18p+01VO1Q3PfKO1O2Q3dfKO1O2O2Q3MfKO1O2S6MQ3mO2O1Q3SQ3rQ3aQ3sQ18Q6MO1Q3tQ3dfKO1Q69Q3wQ1:O6Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ3hQ3ip+01]Q3jQ3kQ18p+01]O1Q3PfRO1O2Q3dfRO1O2O2Q3MfRO1O2S6NQ3|Q3}Q3~Q40Q18Q6NO1S6OQ41Q1:O1O2f0O2f2O2f4O2S6PO2f1O2Q43O2O1Q3SQ3rQ3aQ3sQ6PQ44Q1WQ3dfSQ1hf0Q1>Q17Q18p+01^O1O1O1S6QO2O2pB0128Q1GQ17Q18p+01]O1O1S6RO1Q4:f2O6Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ3zQ3iQ3hQ3ip+01dQ3jQ3kQ18p+01dO1Q3PfYO1O2Q3dfYO1O2O2Q3MfYO1O2S6SQ3|Q3}Q3~Q40Q18Q6SO1S6TQ41Q1:O1O2S6Uf7O2f9O2f;O2S6VO2f8O2Q3|Q3}Q4=Q4>Q6VQ41f9O1O2f0O2f2O2f4O2O2f1O2S6WQ4@O2O1Q38Q3aQ3cQ4Ap+01eO1Q4BO2Q4CQ4DQ6WQ4EO2S6XO1Q4GQ6XO1n0100000020101n0100000020101n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3bn10112@00021112>00n0100000020101n200112900012112A12Bn200112<00012112912Cn200112>00012112<12DQ3bn10112@00021112>00n0100000020001O2f0Q19Q1RQ3MfLO1O1Q1VO2Q19Q1:Q1RQ3MfMO1O1O2Q3cQ3dfNQ1[O2Q1:O2Q38Q38Q1vp+01[Q38Q3af0Q3fQ3gQ3hQ3ip+01[Q3jQ3kQ18p+01[O1Q3PfPO1O2Q3dfPO1O2O2Q3MfPO1O2S6YQ3mO2O1Q3SQ3rQ3aQ3sQ18Q6YO1Q3tQ3dfPO1Q1>Q17Q18p+01[O1O1O1S6ZQ3wQ1:O6Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ3hQ3ip+01bQ3jQ3kQ18p+01bO1Q3PfWO1O2Q3dfWO1O2O2Q3MfWO1O2S6[Q3|Q3}Q3~Q40Q18Q6[O1Q41Q1:O1O2f0O2f2O2f4O2S6\O2f1O2Q43O2O1Q3SQ3rQ3aQ3sQ6\Q44Q1WQ3dfXQ1hf0Q1>Q17Q18p+01cO1O1O1O2O2pB0128Q1GQ17Q18p+01bO1O1S6]O1Q4:f2O6Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ3zQ3iQ3hQ3ip+01iQ3jQ3kQ18p+01iO1Q3Pf^O1O2Q3df^O1O2O2Q3Mf^O1O2S6^Q3|Q3}Q3~Q40Q18Q6^O1S6_Q41Q1:O1O2S6`f7O2f9O2f;O2S6aO2f8O2Q3|Q3}Q4=Q4>Q6aQ41f9O1O2f0O2f2O2f4O2O2f1O2S6bQ4@O2O1Q38Q3aQ3cQ4Ap+01jO1Q4BO2Q4CQ4DQ6bQ4EO2S6cO1Q4GQ6cO1n0100000020101n0100000020101n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3bn10112@00021112>00n0100000020101n200112900012112A12Bn200112<00012112912Cn200112>00012112<12DQ3bn10112@00021112>00n0100000020001O2f0g02G[S6dQ1QQ3gQ3hQ3ip+01ZQ3jQ3kQ18p+01ZO1Q3PfOO1O2Q3dfOO1O2O2Q3MfOO1O2S6eQ3mO2S6fO1S6gg02H6S6hg02HNS6iQ6fO1Q6ip+01ZO1O2Q6dQ19Q1:Q1kQ3MfOO1O1O2Q1<Q19Q1:Q1RQ3MfOO1O1O2S6jQ19Q1:Q1pQ1qp+01ZO1O1S6kO2S6lO2Q3JQ3Lf0Q1kQ3MfPO1O1S6mfCO2pB2126Q6dQ6jQ6lQ3JQ3Lf0Q1RQ3MfPO1O1S6nf?O2pB2126Q3JQ3Lf0Q1pQ1qp+01[O1O1S6ofaO2pB2126O4O4Q1<Q19Q1:Q1kQ1SQ6fO1S6pO1S6qO2Q1<Q19Q1:Q1RQ6pO1S6rO2Q19Q1:Q1pQ1qQ6fO1O1S6sO2O2O2eQ6geg02J1S6tp+01ZQ6fQ13g02KTS6up+01YQ37Q11Q6uO2S6vQ10Q11Q12Q6fO1Q6uO3eg02M1S6wp+01Zp+01OO2Q1WQ1WQ1WQ1WQ1Wg02NTS6xQ2lg02O4g02O`S6yQ1Wg02PIS6zO2S6{g02PhS6|g02QTS6}Q1WQ6{Q6yQ1WQ3UQ3UQ6zO1O1O2S6~O3g02R=S70O2O2Q2kQ2lO1O3S71Q2mQ2lO1g02RiS72Q1WQ72Q1WQ2nQ1Wf4O2S73f2g02SGS74Q1WO1O4f1Q72Q1WQ2nQ1Wf5O2f3Q74Q1WO1O4O4S75Q2pQ1WO1Q2qQ2rQ1WO1Q2sQ2tQ2tQ2uQ2wQ2rQ1WO1Q2sQ2tQ2tQ2uQ2xQ1Wg02SeS76Q1Wg02THS77Q1WQ2yQ1WQ1jO2S78Q2}O3Q2|Q1WQ1AQ1CO1O2S79O3S7:Q34Q76Q1WQ77Q1WQ78Q2|Q1WQ1DO2O3Q2|Q1WQ1BQ1AQ1CO1O1S7;O2O3S7<O4Q2~O7S7=Q33Q2tO1Q2wQ2rQ1WO1Q2sQ2tQ2tQ2uQ2xQ1WQ76Q1WQ77Q1WQ2yQ1WQ1@Q1BQ1JO1O1S7>O2S7?Q76Q1WQ7:Q2|Q1WQ1BQ1CO1O2S7@O3O3S7Ag02TkS7BQ1WQ2yQ1WQ1@Q1AQ1AQ1BQ1AQ1BQ1AQ1BQ1AQ1mO1O1O1S7CO1O1S7DO1O1O1O1S7EO2S7FQ2yQ1WQ1@Q1BQ1AQ1AQ7DO1O1O1O1S7GO2O3O3Q2{Q76Q1WQ77Q1WQ7?Q76Q1WQ7<Q7@O3O3Q7BQ1WQ7FQ2yQ1WQ1@Q1AQ1BQ1BQ1AQ1AQ7CO1O1O1O1S7HO1O1S7IO2O3O3S7JO4Q2~O7O8Q36Q3:pB2121pB2122pB2123pB0124i2S4__x2pB012Si2T4__x3pB012Ti2U4__x4pB012Ui2V4__x5pB012VS7KQ1WQ1WQ1WQ1WQ1WQ19Q1hQ1iQ1jf0O2f1O2S7LQ1hQ1iQ1jf3O2S7Mf4O2O2S7NQ1=Q1hQ1iQ7>Q1hQ1hQ1iQ1jf1O2f2O2f3O2O2S7Og02UNS7PQ7EQ7GO2S7QO2Q1hQ1iQ7>Q1hQ1hQ1iQ1jf4O2S7Rf5O2f3O2O2Q7PQ7EQ7IO2S7SO2S7TO2pB1000pB1124pB112SpB112TpB112UpB112VS7Uf0Q1RQ1Sp+01[O1O1Q1kQ1Sp+01[O1O1Q6oQ6nQ6mfJO6pB2126Q1=Q1hQ1iQ7>Q1hQ1hQ1iQ1jQ6qO2Q6rO2Q6sO2O2Q7QO2Q1hQ1iQ7>Q1hQ1hQ1iQ1jQ1kQ1Sp+01ZO1O1O2Q1RQ1Sp+01ZO1O1O2Q6kO2O2Q7SO2O2eQ1=Q1hQ1iQ7>g02UkS7VQ6fO1O2S7WQ7QO2Q1hQ1iQ7>Q7Vp+01ZO1O2S7XQ7SO2O2eQ1=Q1hQ7WQ7PQ7Eg02WLS7YQ6uO1O2S7ZO2Q1hQ7XQ7PQ7EQ7YQ13O1O2S7[O2O2eO8O4Q1vp+01ZQ3fQ6fO1O2eQ1WQ1<Q3KQ1=f0Q6ZO2O2f?f1O1i2W2_HpB012WpB0128g02XoS7\Q3dfOO1Q6DO2S7]eQ7]g02ZES7^Q3tQ3dfPO1Q6ZQ3wQ1WQ1uQ1PQ6;O1Q1hQ1:f0O2S7_O2pB0128O5Q3Sg02[eS7`O1Q37Q3SQ7`O1f0O2S7aQ10Q3SQ7`O1f0Q7^Q3tQ3dfQO1Q1>Q17Q18p+01\O1O1O1Q3wQ1WQ1uQ1PQ6OO1Q7_O2pB0128O5O3Q3SQ7`Q10Q3SQ7`O1f0Q7^Q3tQ3dfSO1Q6QQ3wQ1WQ1uQ1PQ18Q3hQ3ip+01_Q3jQ3kQ18p+01_O1Q3PfTO1O2Q3dfTO1O2O2Q3MfTO1O2O1O1Q7_O2pB0128S7bO5S7cO3Q1vp+01_Q3SQ3rQ3aQ3SQ7`Q3SQ3rO1S7df1Q3YQ3rg02]DS7eQ3pQ3qQ7eQ3oQ1WQ7eQ1WQ1Wg02]dS7ff0O1g02_AS7gf0O1O4S7hQ1hQ1:g02`_S7if0O1O2O4g02b=S7jQ1uQ1PQ6FO1S7kO1S7lQ1:g02c\S7mf0O1O3O4O2Q33Q3rO1S7nn10112@00021112H00Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ3hQ3ip+01fQ3jQ3kQ18p+01fO1Q3Pf[O1O2Q3df[O1O2O2Q3Mf[O1O2S7oQ3|Q3}Q3~Q40Q18Q7oO1Q41Q1:O1O2f0O2f2O2f4O2O2f1O2Q43O2O1Q3SQ3rQ3aQ3SQ7`Q7dQ7^Q44Q1WQ3df\Q1hf0Q1>Q17Q18p+01gO1O1S7pO1O2O2pB0128Q1GQ17Q18p+01fO1O1O1Q4:Q1WQ1uQ1PQ3|Q3}Q3~Q40Q18Q3hQ3ip+01gQ3jQ3kQ18p+01gO1Q3Pf\O1O2Q3df\O1O2O2Q3Mf\O1O2S7qO1S7rQ41Q1:O1O2S7sf1O2f3O2f5O2O1S7tQ1hf3f0O2O2pB0128O5Q3YQ3rQ7eQ3pQ3qQ7eQ3oQ1WQ7hQ1hf3Q7if0O1O2O4Q7jQ1uQ7tO1f3Q7mf0O1O3O4O2Q7nn10112@00021112H00Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ3zQ3iQ3hQ3ip+01mQ3jQ3kQ18p+01mO1Q3PfbO1O2Q3dfbO1O2O2Q3MfbO1O2S7uQ3|Q3}Q3~Q40Q18Q7uO1S7vQ41Q1:O1O2S7wf7O2f9O2f;O2S7xO2f8O2Q3|Q3}Q4=Q4>Q7xQ41f9O1O2f0O2f2O2f4O2O2f1O2S7yQ4@O2O1Q38Q3aQ3cQ4Ap+01nO1Q4BO2S7zQ4CQ4DQ7yQ4EO2S7{O1Q4GQ7{O1n0100000020101n0100000020101n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3bn10112@00021112>00n0100000020101n200112900012112A12Bn200112<00012112912Cn200112>00012112<12DQ3bn10112@00021112>00O2i2X3EI1pB112Xf1Q7`Q10Q3SQ7`O1Q3YQ7`f0O2S7|Q7^Q3tQ3dfTO1Q1>Q17Q18p+01_O1O1O1Q3wQ1WQ1uQ7kQ7_O2pB0128O5O3Q3xQ3cQ7ff1O1Q1:O2O1S7}Q38Q37Q38f0O2S7~Q10Q38Q3xQ3cQ7ff2O1Q1:O2O1f0O3S80Q38Q10Q38Q3xQ3cQ7ff4O1Q1:O2O1f0O3S81Q1vp+01dQ38Q3af1Q3fQ3gQ3zQ3iQ6SQ3|Q3}Q3~Q6UQ7gf5O1O2Q1hQ1:Q7if5O1O2O2Q7jQ1uQ1PQ6TO1O1Q1:Q7mf5O1O3O2O2Q7ff5O1O2Q43O2O1Q3SQ3rQ3aQ3SQ7`Q7dQ7^Q44Q1WQ3dfZQ1hf0Q1>Q17Q18p+01eO1O1O1O2O2pB0128Q1GQ17Q18p+01dO1O1O1Q4:Q1WQ1uQ1PQ3|Q3}Q3~Q40Q18Q3hQ3ip+01eQ3jQ3kQ18p+01eO1Q3PfZO1O2Q3dfZO1O2O2Q3MfZO1O2O1S82Q41Q1:O1O2Q7gf6O1O2Q1hQ1:Q7if6O1O2S83O2Q7jQ1uQ1PQ82O1O1Q1:Q7mf6O1O3O2O1S84Q1hQ83f0O2O2pB0128O5Q3YQ3rQ7eQ3pQ3qQ7eQ3oQ1WQ7hQ1hQ83Q7if0O1O2O4Q7jQ1uQ84O1Q83Q7mf0O1O3O4O2Q7nn10112@00021112H00Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ3zQ3iQ3hQ3ip+01kQ3jQ3kQ18p+01kO1Q3Pf`O1O2Q3df`O1O2O2Q3Mf`O1O2S85Q3|Q3}Q3~Q40Q18Q85O1S86Q41Q1:O1O2Q7gf<O1O2Q1hQ1:Q7if<O1O2S87O2Q7jQ1uQ1PQ86O1O1Q1:Q7mf<O1O3O2S88O2Q7ff<O1O2Q3|Q3}Q4=Q4>Q88Q41Q87O1O2f0O2f2O2f4O2O2f1O2S89Q4@O2O1Q38Q3aQ3cQ4Ap+01lO1Q4BO2Q4CQ4DQ89Q4EO2S8:O1Q4GQ8:O1n0100000020101n0100000020101n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3bn10112@00021112>00n0100000020101O2i2Y3Er1pB112Yf1Q10Q38Q3xQ3cQ7ff3O1Q1:O2O1S8;Q39O3S8<Q6dQ1QQ3gQ3zQ3iQ3hQ3ip+01cQ3jQ3kQ18p+01cO1Q3PfXO1O2Q3dfXO1O2O2Q3MfXO1O2S8=Q3|Q3}Q3~Q40Q18Q8=O1S8>Q41Q1:O1O2Q7gf4O1O2Q1hQ1:Q7if4O1O2O2Q7jQ1uQ1PQ8>O1O1Q1:Q7mf4O1O3O2O2Q7ff4O1O2Q43O2S8?O1S8@Q6hQ6iQ8?O1Q6ip+01cO1O2Q6dQ19Q1:Q1kQ3MfXO1O1O2Q1<Q19Q1:Q1RQ3MfXO1O1O2S8AQ19Q1:Q1pQ1qp+01cO1O1S8BO2S8CO2Q3JQ3Lf0Q1kQ3MfYO1O1S8DfLO2pB2126Q6dQ8AQ8CQ3JQ3Lf0Q1RQ3MfYO1O1S8EfHO2pB2126Q3JQ3Lf0Q1pQ1qp+01dO1O1S8FfjO2pB2126O4O4Q1<Q19Q1:Q1kQ1SQ8?O1S8GO1S8HO2Q1<Q19Q1:Q1RQ8GO1S8IO2Q19Q1:Q1pQ1qQ8?O1O1S8JO2O2O2eQ8@eQ6tp+01cQ8?Q13Q6up+01bQ6vQ10Q11Q12Q8?O1Q6uO3eQ6wp+01cp+01XO2Q7KQ7Uf0Q1RQ1Sp+01dO1O1Q1kQ1Sp+01dO1O1Q8FQ8EQ8DfSO6pB2126Q1=Q1hQ1iQ7>Q1hQ1hQ1iQ1jQ8HO2Q8IO2Q8JO2O2Q7QO2Q1hQ1iQ7>Q1hQ1hQ1iQ1jQ1kQ1Sp+01cO1O1O2Q1RQ1Sp+01cO1O1O2Q8BO2O2Q7SO2O2eQ1=Q1hQ1iQ7>Q7VQ8?O1O2S8KQ7QO2Q1hQ1iQ7>Q7Vp+01cO1O2S8LQ7SO2O2eQ1=Q1hQ8KQ7ZO2Q1hQ8LQ7[O2O2eO8O4Q1vp+01cQ3fQ8?O1O2epB012YQ10Q38Q8;g02e9S8MO3S8NQ38Q1<Q10Q38Q3xf0O1Q8MO3Q10Q38f1Q39O3pB1000S8OQ10Q38f0Q39O3Q10Q38Q3xf1O1Q8MO3S8PpB1000Q8PQ10Q38f2Q39O3pB1000g02eYf0O1f1n2001000000120000000i2Z1bpB012ZS8QQ38Q8OpB112ZS8Rf0Q3cQ7ff5O1Q1:O2S8Sf1O2S8TQ10Q38Q8SQ39O3S8UQ1WQ1WQ1<Q10Q38Q3cf1f0O2Q39O3Q10Q1Wf2f1O3pB1000S8VQ10Q1Wf1f0O3Q10Q38Q3cf2f1O2Q39O3S8WpB1000Q8WQ10Q1Wf3f2O3pB1000g02f;f1f0O2f1n2001000000120000000pB012Gi2[1npB012[S8XQ1WQ1WQ8VpB112GpB112[S8Yf0Q7ff7O1Q1:f1O3S8ZQ10Q1WQ7ff7O1Q1:O3S8[Q1WQ1<Q3KQ1=f0Q1GQ17Q18p+01hO1O1S8\O1S8]O2O2fLQ1hf1Q1>Q17Q18p+01iO1O1S8^O1S8_O2S8`O1Q1<Q19Q1:Q3df^Q8`O2S8aO2Q19Q8aQ5AO2O2epB012WpB0128Q7\Q1WQ3df]Q1hf0Q1>Q8\O1O2O2pB0128Q1GQ7pO1O2S8beQ8bQ7^Q44Q1WQ3df^Q1hf0Q8_O2O2pB0128Q8]Q4:Q1WQ1uQ1PQ3|Q3}Q3~Q6`Q7gf:O1O2Q1hQ1:Q7if:O1O2S8cO2Q7jQ1uQ1PQ6_O1O1Q1:Q7mf:O1O3O2O1Q1hQ8cf0O2O2pB0128O5Q3SQ7`O1Q7aQ10Q3SQ7`O1f0Q7^Q44Q1WQ3df_Q1hf0Q1>Q17Q18p+01jO1O1S8dO1O2O2pB0128Q1GQ8^O1Q4:Q1WQ1uQ1PQ3|Q3}Q3~Q40Q18Q3hQ3ip+01jQ3jQ3kQ18p+01jO1Q3Pf_O1O2Q3df_O1O2O2Q3Mf_O1O2O1S8eQ41Q1:O1O2Q7gf;O1O2Q1hQ1:Q7if;O1O2S8fO2Q7jQ1uQ1PQ8eO1O1Q1:Q7mf;O1O3O2O1Q1hQ8ff0O2O2pB0128O5O3Q3SQ7`Q10Q3SQ7`O1f0Q7^Q44Q1WQ3dfaQ1hf0Q1>Q17Q18p+01lO1O1S8gO1O2O2pB0128S8hQ1GQ17Q18p+01kO1O1S8iO1S8jQ4:Q1WQ1uQ1PQ3|Q3}Q3~Q40Q18Q3hQ3ip+01lQ3jQ3kQ18p+01lO1Q3PfaO1O2Q3dfaO1O2O2Q3MfaO1O2O1S8kQ41Q1:O1O2Q7gf=O1O2Q1hQ1:Q7if=O1O2S8lO2Q7jQ1uQ1PQ8kO1O1Q1:Q7mf=O1O3O2O1Q1hQ8lf0O2O2pB0128S8mO5S8nO3Q1vp+01lQ3SQ3rQ3aQ3SQ7`Q7df1Q3YQ3rQ7eQ3pQ3qQ7eQ3oQ1WQ7hQ1hQ1hQ1:Q7if>O1O2S8oQ7if0O1O2O4Q7jQ1uQ1PQ3|Q3}Q3~Q7wQ7gf>O1O2Q8oO2Q7jQ1uQ1PQ7vO1O1Q1:Q7mf>O1O3O2S8pO1S8qO1S8rQ8oQ7mf0O1O3O4O2Q7nn10112@00021112H00Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ3zQ3iQ3hQ3ip+023Q3jQ3kQ18p+023O1Q3PfhO1O2Q3dfhO1O2O2Q3MfhO1O2S8sQ3|Q3}Q3~Q40Q18Q8sO1S8tQ41Q1:O1O2Q7gfDO1O2Q1hQ1:Q7ifDO1O2S8uO2Q7jQ1uQ1PQ8tO1O1Q1:Q7mfDO1O3O2S8vO2Q7ffDO1O2Q3|Q3}Q4=Q4>Q8vQ41Q8uO1O2f0O2f2O2f4O2O2f1O2S8wQ4@O2O1Q38Q3aQ3cQ4Ap+024O1Q4BO2Q4CQ4DQ8wQ4EO2S8xO1Q4GQ8xO1n0100000020101n0100000020101n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3bn10112@00021112>00O2i2\3EI2pB112\f1Q7`Q10Q3SQ7`O1Q7|Q7^Q44Q1WQ3dfbQ1hf0Q1>Q17Q18p+01mO1O1O1O2O2pB0128Q1GQ8gO1Q4:Q1WQ1uQ8qQ1hQ8of0O2O2pB0128O5O3Q7}Q38Q7~Q80Q38Q81Q1vp+021Q38Q3af1Q3fQ3gQ3zQ3iQ3zQ3iQ3hQ3ip+021Q3jQ3kQ18p+021O1Q3PffO1O2Q3dffO1O2O2Q3MffO1O2S8yQ3|Q3}Q3~Q40Q18Q8yO1S8zQ41Q1:O1O2Q7gfBO1O2Q1hQ1:Q7ifBO1O2S8{O2Q7jQ1uQ1PQ8zO1O1Q1:Q7mfBO1O3O2S8|O2Q7ffBO1O2Q3|Q3}Q4=Q4>Q8|Q41Q8{O1O2Q7gf5O1O2Q1hQ8{Q7if5O1O2O2Q7jQ1uQ1PQ8|O1O1Q8{Q7mf5O1O3O2O2Q7ff5O1O2S8}Q4@O2O1Q38Q3aQ3cQ4Ap+022O1Q4BO2Q4CQ4DQ8}Q4EO2S8~O1Q4GQ8~O1n0100000020101n0100000020101O2i2]3Er2pB112]f1Q8<Q6dQ1QQ3gQ3zQ3iQ3zQ3iQ3hQ3ip+020Q3jQ3kQ18p+020O1Q3PfeO1O2Q3dfeO1O2O2Q3MfeO1O2S90Q3|Q3}Q3~Q40Q18Q90O1S91Q41Q1:O1O2Q7gfAO1O2Q1hQ1:Q7ifAO1O2S92O2Q7jQ1uQ1PQ91O1O1Q1:Q7mfAO1O3O2S93O2Q7ffAO1O2Q3|Q3}Q4=Q4>Q93Q41Q92O1O2Q7gf4O1O2Q1hQ92Q7if4O1O2O2Q7jQ1uQ1PQ93O1O1Q92Q7mf4O1O3O2O2Q7ff4O1O2Q4@O2S94O1S95Q6hQ6iQ94O1Q6ip+020O1O2Q6dQ19Q1:Q1kQ3MfeO1O1O2Q1<Q19Q1:Q1RQ3MfeO1O1O2S96Q19Q1:Q1pQ1qp+020O1O1S97O2S98O2Q3JQ3Lf0Q1kQ3MffO1O1S99fYO2pB2126Q6dQ96Q98Q3JQ3Lf0Q1RQ3MffO1O1S9:fUO2pB2126Q3JQ3Lf0Q1pQ1qp+021O1O1S9;fwO2pB2126O4O4Q1<Q19Q1:Q1kQ1SQ94O1S9<O1S9=O2Q1<Q19Q1:Q1RQ9<O1S9>O2Q19Q1:Q1pQ1qQ94O1O1S9?O2O2O2eQ95eQ6tp+020Q94Q13Q6up+01oQ6vQ10Q11Q12Q94O1Q6uO3eQ6wp+020p+01eO2Q7KQ7Uf0Q1RQ1Sp+021O1O1Q1kQ1Sp+021O1O1Q9;Q9:Q99f`O6pB2126Q1=Q1hQ1iQ7>Q1hQ1hQ1iQ1jQ9=O2Q9>O2Q9?O2O2Q7QO2Q1hQ1iQ7>Q1hQ1hQ1iQ1jQ1kQ1Sp+020O1O1O2Q1RQ1Sp+020O1O1O2Q97O2O2Q7SO2O2eQ1=Q1hQ1iQ7>Q7VQ94O1O2S9@Q7QO2Q1hQ1iQ7>Q7Vp+020O1O2S9AQ7SO2O2eQ1=Q1hQ9@Q7ZO2Q1hQ9AQ7[O2O2eO8O4Q1vp+020Q3fQ94O1O2epB012]Q8NQ8QQ8RQ8TQ8UQ8XQ8YQ8ZQ8[Q3cQ4Ap+025O1Q4BO2Q38Q38Q1vp+026Q38Q3af0Q4CQ4DQ3zQ3iQ3zQ3iQ3hQ3ip+026Q3jQ3kQ18p+026O1Q3PfkO1O2Q3dfkO1O2O2Q3MfkO1O2S9BQ3|Q3}Q3~Q40Q18Q9BO1S9CQ41Q1:O1O2Q7gfGO1O2Q1hQ1:Q7ifGO1O2S9DO2Q7jQ1uQ1PQ9CO1O1Q1:Q7mfGO1O3O2S9EO2Q7ffGO1O2Q3|Q3}Q4=Q4>Q9EQ41Q9DO1O2Q7gf:O1O2Q1hQ9DQ7if:O1O2O2Q7jQ1uQ1PQ9EO1O1Q9DQ7mf:O1O3O2O2Q7ff:O1O2Q4EO2S9FO1Q4GQ9FO1n0100000020101O2f0g02f[S9GQ6dQ1=Q1:Q1>Q17Q18p+025O1O1O1S9HO2Q1<Q1WQ1<Q3KQ1=f0Q1>Q17Q18p+026O1O1S9IO1S9JO2O2S9KQ1<Q19Q1:Q3dflf1O2S9LO2Q19Q9Lg02g7S9MO2O2pB1000pB1128S9NQ1<Q1<Q19Q1@Q1CO1Q3wO2S9OQ19Q3wQ9MO2O2S9Pg02hVS9QQ1<Q10Q1WQ3tg02i0S9RO3S9SQ19Q9HQ1@Q1UO1S9TO2O2S9UQ9QQ1<Q10Q1WQ3tQ3tO3S9VQ19Q9HQ1FO2S9WO2S9XQ1<Q10Q1WQ3tQ44O3Q19Q9HQ1LO2O2S9YO2S9ZO2S9[O2S9\O2p-0Q1WQ2kQ2lO1Q2mQ2lO1Q2oQ2pQ1WO1Q2qQ2rQ1WO1Q2sQ2tQ2tQ2uQ32Q33Q2tO1Q30O8Q36Q3:pB2121pB2122pB2123pB0124pB0125S9]p-0Q1WQ3<Q1=Q1:f1O2pB1000pB1124pB1125S9^f0Q19Q9JQ1FO2Q9Jp+021O3pB2126Q6dQ9NQ9\Q1WQ9KfZf1O1pB012WpB0128Q6dQ9PQ9[Q2kQ2lO1Q2mQ2lO1Q74Q1WO1Q2pQ1WO1Q2vQ2rQ1WO1Q2sQ2tQ2tQ2uQ2wQ2rQ1WO1Q2sQ2tQ2tQ2uQ2xQ1WQ2yQ1WQ1@Q1CO1O2S9_Q34Q2yQ1WQ3wO2S9`O4Q2~O7Q2wQ2rQ1WO1Q2sQ2tQ2tQ2uQ2xQ1WQ9`Q34Q2yQ1WQ5AO2S9aO4Q2~O7O7Q36Q3:pB2121pB2122pB2123Q1<Q9OQ19Q3wQ5AO2O2f0pB2126Q9Peg02jPS9bQ9UQ9Zg02jjQ9XQ9YQ6dQ9VQ9WQ37Q1WQ3tO2p-0Q1WQ2kQ2lO1Q2mQ2lO1Q2oQ2pQ1WO1Q2qQ2rQ1WO1Q2sQ2tQ2tQ2uQ2vQ2rQ1WO1Q2sQ2tQ2tQ2uQ31Q2wQ2rQ1WO1Q2sQ2tQ2tQ2uQ2xQ1WQ2}Q34Q2yQ1WQ1FO2O4Q2~O7S9cO7Q33Q2tO1Q9cO8Q36Q3:pB2121pB2122pB2123pB0124pB0125p-0Q1WQ1<f1Q19f0Q1FO2O2Q19f1Q1FO2pB1000pB1124pB1125f0Q1=Q1:Q9JO2Q9Jp+021O3pB2126O4O3O3O4O4O4g02kDS9dQ3tQ3dfjO1Q9HQ3wO4Q6dQ1=Q1:Q1GQ9IO1S9eO2Q1<Q1WQ1<Q3KQ1=f0Q1GQ17Q18p+027O1O1S9fO1S9gO2O2S9hQ1<Q19Q1:Q3dfmQ1hf1Q1>Q17Q18p+028O1O1S9iO1S9jO2S9kO2S9lO2Q19Q9lQ9MO2O2S9mpB1000pB1128S9nQ1<Q1<Q19Q1@Q1CO1Q4:O2S9oQ19Q4:Q9MO2O2S9pQ9QQ1<Q10Q1WQ44Q9RO3S9qQ19Q9eQ9TO2O2S9rQ9QQ1<Q10Q1WQ44Q3tO3Q19Q9eQ1FO2O2S9sQ1<Q10Q1WQ44Q44O3S9tQ19Q9eQ1LO2S9uO2S9vO2S9wO2S9xO2S9yO2Q9]Q9^f0Q19Q9gQ1LO2Q9gp+021O3pB2126Q6dQ9nQ9yQ1WQ9hf[Q9kO1Q9mepB012WpB0128Q6dQ9pQ9xQ2kQ2lO1Q2mQ2lO1Q74Q1WO1Q2pQ1WO1Q2vQ2rQ1WO1Q2sQ2tQ2tQ2uQ2wQ2rQ1WO1Q2sQ2tQ2tQ2uQ2xQ1WQ9_Q34Q2yQ1WQ4:O2S9zO4Q2~O7Q2wQ2rQ1WO1Q2sQ2tQ2tQ2uQ2xQ1WQ9zQ34Q9aO4Q2~O7O7Q36Q3:pB2121pB2122pB2123Q1<Q9oQ19Q4:Q5AO2O2f0pB2126Q9peQ9bQ9rQ9wQ9bQ9sQ9vQ6dQ9tQ9uQ37Q1WQ44O2p-0Q1WQ2kQ2lO1Q2mQ2lO1Q2oQ2pQ1WO1Q2qQ2rQ1WO1Q2sQ2tQ2tQ2uQ2vQ2rQ1WO1Q2sQ2tQ2tQ2uQ31Q2wQ2rQ1WO1Q2sQ2tQ2tQ2uQ2xQ1WQ2}Q34Q2yQ1WQ1LO2O4Q2~O7S9{O7Q33Q2tO1Q9{O8Q36Q3:pB2121pB2122pB2123pB0124pB0125p-0Q1WQ1<f1Q19f0Q1LO2O2Q19f1Q1LO2pB1000pB1124pB1125f0Q1=Q1:Q9gO2Q9gp+021O3pB2126O4O3O3O4O4O4Q9dQ44Q1WQ3dflQ1hf0Q1>Q9fO1S9|O2O2pB0128Q9eQ4:O4g02laQ1uQ1PQ18p+027O1O1O1Q3dflO1Q9|Q9gfHf;O6g02nDQ6dQ1tg02ogS9}f0O1O1Q1<Q9dQ3tg031ES9~f0O1g032eS:0f0O1Q3wO4S:1Q1<Q10Q3SQ7`O1Q7^Q3tQ9~f0O1Q:0f0O1Q3wQ1WQ9}f1Q7_O2pB0128O5Q3YQ7`g034ES:2f0O1O2O3S:3Q1<Q10Q1WQ7fQ:2f0O1O1Q1:O3S:4Q1<Q9dQ44Q1WQ9~f1Q1hf0Q:0f1O1O2O2pB0128S:5g035cS:6f0O1Q4:O4S:7Q1<Q10Q3SQ7`O1Q7^Q44Q:5Q:6f0O1Q4:Q1WQ7jQ9}f1O1Q1:Q7mQ:2f1O1O1S:8Q1hQ1hQ1:Q7iQ:2f1O1O1O2S:9f0O2O4pB0128O5Q3YQ7`g037DS::f0O1O2O3S:;Q10Q1WQ7fQ::f0O1O1Q1:O3S:<O2S:=O2S:>O2S:?O2S:@O2p+01HQ6dQ:1Q:@f2Q6dQ:3Q:?g038bS:AQ3SQ7`O1Q3YQ7`fIO2Q7^Q3tQ3dfmO1Q9jQ3wQ1WQ1uQ1PQ18Q3hQ3ip+029Q3jQ3kQ18p+029O1Q3PfnO1O2Q3dfnO1O2O2Q3MfnO1O2S:BO1S:CO1S:DQ7_O2pB0128O5fHO4Q6dQ:4Q:>fAQ6dQ:7Q:=f1Q6dQ:;Q:<Q:AQ3SQ7`O1Q3YQ7`f<O2Q7^Q44Q1WQ3dfnQ1hf0Q1>Q17Q18p+029O1O1O1O2O2pB0128Q1GQ9iO1Q4:Q1WQ1uQ1PQ3|Q3}Q3~Q40Q:CQ41Q1:O1O2Q7gfJO1O2Q1hQ1:Q7ifJO1O2S:EO2Q7jQ1uQ:DO1Q1:Q7mfJO1O3O2S:FO1S:GQ1hQ:Ef0O2O2pB0128O5f;O4f4O4O4O4O4O4O4g039>f0O1Q6dQ10g03:\S:HQ1OQ1PQ18Q4DQ3zQ3iQ3zQ3iQ:BQ:FO2Q7ffJO1O2Q3|Q3}Q4=Q4>Q:FQ41Q:EO1O2Q7gf=O1O2Q1hQ:EQ7if=O1O2O2Q7jQ1uQ:GO1Q:EQ7mf=O1O3O2O2Q7ff=O1O2Q4EO2S:IO1O1S:JO1Q41Q1:O1O3Q1<Q10Q1WQ3EQ:JO1Q7gQ:2f1O1O1S:KO3S:LQ1<Q10Q:Hg03<;S:MQ:JO1Q41Q:9O1S:NO3S:OQ1<Q10Q1Wg03=\S:PQ:JO1Q7gQ::f1O1O1S:QO3S:RQ10Q3qQ1uQ:JO1Q7jQ7jQ9}f1O1Q1:Q:8O3Q:9Q7mQ::f1O1O1O3S:SO3S:TO2S:UO2S:VO2Q37Q:HQ41Q1:O1O2Q6dQ:LQ:VQ37Q1WQ:KO2Q6dQ:OQ:UQ37Q:HQ:NO2Q6dQ:RQ:TQ37Q1WQ:QO2Q37Q3qQ:SO2O4O4O4O4g03?=f1Q:IO2g03@bQ4DQ3zQ3iQ3zQ3iQ3hQ3ip+02:Q3jQ3kQ18p+02:O1Q3PfoO1O2Q3dfoO1O2O2Q3MfoO1O2S:WQ3|Q3}Q3~Q40Q18Q:WO1S:XQ41Q1:O1O2Q7gfKO1O2Q1hQ1:Q7ifKO1O2S:YO2Q7jQ1uQ1PQ:XO1O1Q1:Q7mfKO1O3O2S:ZO2Q7ffKO1O2Q3|Q3}Q4=Q4>Q:ZQ41Q:YO1O2Q7gf>O1O2Q1hQ:YQ7if>O1O2O2Q7jQ1uQ1PQ:ZO1O1Q:YQ7mf>O1O3O2O2Q7ff>O1O2Q4EO2S:[p+02:Q4GQ:[O1g03BGp+02:Q:[Q13Q4Ep+029Q37Q11Q4EO2Q10Q11Q12Q:[O1Q4EO3eS:\Q1WQ1WQ1WQ1WQ1WQ71Q2mQ2lO1Q75Q2pQ1WO1Q2qQ2rQ1WO1Q2sQ2tQ2tQ2uQ7=Q33Q2tO1Q2wQ2rQ1WO1Q2sQ2tQ2tQ2uQ2xQ1WQ76Q1WQ7AQ7BQ1WQ7FQ2yQ1WQ1@Q1BQ7HO1O1S:]O2O3O3Q34Q7JO4Q2~O7O8Q36Q3:pB2121pB2122pB2123pB0124pB012SpB012TpB012UpB012VQ1WQ1WQ1WQ1WQ1WQ7NQ19Q1hQ7OQ7PQ7EQ:]O2S:^O2Q7TO2pB1000pB1124pB112SpB112TpB112UpB112Vf0Q1RQ1Sp+02;O1O1S:_Q1kQ1Sp+02;O1O1S:`Q1pQ1qp+02;O1O1S:aQ1RQ3MfpO1O1S:bQ1kQ3MfpO1O1S:cfjO6pB2126Q19Q1hQ1iQ7>Q1hQ1hQ1iQ1jQ1kQ1SQ:[O1S:dO1S:eO2Q1RQ:dO1S:fO2S:gQ1pQ1qQ:[O1O1S:hO2O2Q:^O2Q1hQ1iQ7>Q1hQ1hQ1iQ1jQ1kQ1Sp+02:O1O1O2Q1RQ1Sp+02:O1O1O2Q1pQ1qp+02:O1O1S:iO2O2Q7SO2O2eQ19Q1hQ1iQ7>Q7VQ:[O1O2S:jQ:^O2Q1hQ1iQ7>Q7Vp+02:O1O2S:kQ7SO2O2eQ19Q1hQ:jQ7PQ7EQ7YQ4EO1O2O2Q1hQ:kQ7[O2O2eO7g03CjQ:[Q:\Q6dQ1QQ:[O1S:lQ1<Q19Q:fQ1VO2S:mQ1<Q1WQ1<Q19Q1:Q1XQ1SQ4DQ3zQ3iQ3zQ3iQ3hQ3ip+02;Q3jQ3kQ18p+02;O1Q3PfpO1O2Q3dfpO1O2O2Q3MfpO1O2S:nQ3|Q3}Q3~Q40Q18Q:nO1S:oQ41Q1:O1O2Q7gfLO1O2Q1hQ1:Q7ifLO1O2S:pO2Q7jQ1uQ1PQ:oO1S:qO1Q1:Q7mfLO1O3O2S:rO2Q7ffLO1O2Q3|Q3}Q4=Q4>Q:rQ41Q:pO1O2Q7gf?O1O2Q1hQ:pQ7if?O1O2O2Q7jQ1uQ1PQ:rO1S:sO1Q:pQ7mf?O1O3O2O2Q7ff?O1O2Q4EO2S:tO1f0O2S:uO2Q1=Q:uQ1[O2O2S:vpB1120S:wQ1<Q1WQ1<Q19Q1:Q1\Q1]Q18Q:tO1O1f0O2S:xO2Q1=Q:xQ1[O2O2S:ypB1120S:zQ1<Q1<Q19Q1:Q1_Q1]Q18Q:[O1S:{O1S:|O1S:}O2Q19Q:}Q1bQ:|O1S:~O2O2S;0Q1<Q1<Q19Q1:Q1dQ:|O1S;1O2Q19Q;1Q:~O2O2S;2Q1<Q10Q1WQ1fQ1PQ:{O1S;3O1Q1@Q1CO1O3S;4Q1<Q19Q:gQ1oO2S;5Q1<Q19Q:hQ1rO2S;6Q1<Q19Q1:Q1sQ:dO1O2S;7Q1tQ1uQ;3O1O1S;8O2S;9O2S;:O2S;;O2S;<O2S;=O2S;>O2S;?O2S;@O2Q6dQ19Q1:Q1kQ3MfoO1O1S;AO2S;BQ1<Q19Q1:Q1RQ3MfoO1O1S;CO2S;DQ19Q1:Q:iO2S;EO2S;FQ3JQ3Lf0Q:cfcO2pB2126Q6dQ;DQ;EQ3JQ3Lf0Q:bf_O2pB2126Q3JQ3Lf0Q:ap+01BO2pB2126O4O4Q1<Q;BQ;FO2eQ1<Q19Q1:Q:eO2Q1<Q19Q1:Q:fO2Q19Q1:Q:hO2O2O2eQ:leQ6dQ:mQ;@Q1WQ2kQ2lO1Q2mQ2lO1Q2oQ2pQ1WO1Q2qQ2rQ1WO1Q2sQ2tQ2tQ2uQ2wQ2rQ1WO1Q2sQ2tQ2tQ2uQ2xQ1WQ2}Q34Q2yQ1WQ1VO2O4Q2~O7S;GQ33Q2tO1Q;GO8Q36Q3:pB2121pB2122pB2123pB0124Q1WQ19f0Q1VO2Q19f1Q1VO2pB1000pB1124f0Q:bfSO2pB2126Q19Q;CQ1VO2eQ:meQ6dQ:wQ;?Q1WQ4\Q64Q1XQ1Sp+02;O1O1Q64Q1<Q19Q1:f0f1O1O2Q1=f0f1O1Q1[O2O2i2^1zpB012^p+01hf0O1Q1XQ3MfpO1O1f[O6Q1<Q19Q1:Q1XQ3MfpO1f0O2S;HO2Q1=Q;HQ1[O2O2eQ:vepB0120Q6dQ:zQ;>Q1Wp+01df0O1Q1<Q19Q1:Q1\Q1]Q18p+02;O1O1S;If0O2S;JO2Q1=Q;JQ1[O2O2eQ:yepB0120Q6dQ;0Q;=Q1WQ1WQ2kQ2lO1Q2mQ2lO1Q72Q1WQ2nQ1Wf2O2f1Q74Q1WO1O4Q2pQ1WO1Q2qQ2rQ1WO1Q2sQ2tQ2tQ2uQ2vQ2rQ1WO1Q2sQ2tQ2tQ2uQ35Q2wQ2rQ1WO1Q2sQ2tQ2tQ2uQ2xQ1WQ2}Q34Q79O4Q2~O7O7S;KQ33Q2tO1Q;KO8Q36Q3:pB2121pB2122pB2123pB0124pB012SS;LQ1WQ1WQ1<Q3KQ19f0f1O2O2Q1<Q3=Q19f1f2O2O2pB1000pB1124pB112SS;Mf0Q1bQ;IO1S;NQ1_Q;IO1p+01`O3pB2126Q1<Q19Q1:Q1_Q1]Q18p+02:O1O1S;OO1S;PO2Q19Q;PQ1bQ;OO1S;QO2O2eQ;0eQ6dQ;2Q;<Q;LQ;Mf0Q;NQ1dQ;IO1p+01\O3pB2126Q1<Q19Q1:Q1dQ;OO1S;RO2Q19Q;RQ;QO2O2eQ;2eQ6dQ;4Q;;p+01WQ6dQ;5Q;:Q1WQ1WQ1WQ1WQ6xQ2lQ6|Q6}Q1WQ6~Q6}Q1WQ6yQ1WQ3UQ6zO1O2Q6{O3O3Q70O2Q2kQ2lO1O3Q2mQ2lO1Q72Q1WQ72Q1WQ74Q1WO1f2Q2nQ1Wf3O2O4f1Q72Q1WQ74Q1WO1f4Q72Q1WQ73f4Q74Q1WO1O4O4O4Q2pQ1WO1Q2qQ2rQ1WO1Q2sQ2tQ2tQ2uQ2wQ2rQ1WO1Q2sQ2tQ2tQ2uQ2xQ1WQ7:Q34Q76Q1WQ77Q1WQ78Q2|Q1WQ1BQ7;O1O2O3Q2|Q1WQ49O2O3S;SO4Q2~O7Q33Q2tO1Q2qQ2rQ1WO1Q2sQ2tQ2tQ2uQ2wQ2rQ1WO1Q2sQ2tQ2tQ2uQ2xQ1WQ;SQ34Q2yQ1WQ1oO2S;TO4Q2~O7Q33Q2tO1Q2wQ2rQ1WO1Q2sQ2tQ2tQ2uQ2xQ1WQ7:Q34Q;TO4Q2~O7O8O8Q36Q3:pB2121pB2122pB2123pB0124pB012SpB012TpB012UQ1WQ1WQ1WQ1WQ19Q7LQ1hQ7Mf2O2O2Q19Q1hQ7Rf3O2Q1oO2Q19Q1hQ1iQ1jf2O2f3O2Q1oO2pB1000pB1000pB1124pB112SpB112TpB112Uf0Q:`Q:_Q:bQ:cfjp+01TO6pB2126Q19Q1hQ1iQ1jQ;AO2Q;CO2Q1oO2eQ;5eQ6dQ;6Q;9Q1WQ2kQ2lO1Q2mQ2lO1Q2oQ2pQ1WO1Q2qQ2rQ1WO1Q2sQ2tQ2tQ2uQ2wQ2rQ1WO1Q2sQ2tQ2tQ2uQ2xQ1WQ2}Q34Q2yQ1WQ1rO2O4Q2~O7S;UQ33Q2tO1Q;UO8Q36Q3:pB2121pB2122pB2123pB0124Q1WQ19f0Q1rO2Q19f1Q1rO2pB1000pB1124f0Q:ap+01PO2pB2126Q19Q:iQ1rO2eQ;6eQ6dQ;7Q;8fVQ19Q1:Q1sQ3MfoO1O1O2eQ;7eg03ENS;Vp,4HdynQ44Q1WQ3dfpQ1hf0Q1>Q17Q18p+02;O1O1O1O2O2pB0128S;WQ1GQ17Q18p+02:O1O1S;XO1S;YQ4:Q7jQ1uQ1PQ18p+02:O1O1O1S;ZQ1:Q7mfKO1O3Q:Yf>Q;Vp,4HdynQ3tQ3dfoO1Q1>Q;XO1S;[Q3wQ;ZQ1:fKp+01Jf4Q9SQ5\Q1WQ1<Q3KQ1=f0Q1>Q17Q18p+02<O1O1S;\O1O2O2Q19Q3dfrf1O2Q3wO2pB1000pB1128g03G1f0O1O2i2_3HtypB012_Q:AQ3SQ7`O1Q3YQ7`fKO2Q7^Q3tQ3dfoO1Q;[Q3wQ1WQ1uQ:qQ7_O2pB0128O5fJO4O<f3Q9qQ5\Q1WQ1<Q3KQ1=f0Q1GQ;\O1O2O2Q19Q1WQ3dfsQ1hf0Q1>Q17Q18p+02>O1O1O1O2O2pB0128f1O1Q4:O2pB1000pB1128g03HZf0O1O2pB012_Q:AQ3SQ7`O1Q3YQ7`f>O2Q7^Q44Q;WQ;YQ4:Q1WQ1uQ:sQ1hQ:pf0O2O2pB0128O5f=O4O<O4O4O4O4O4O4O4O4O4O4Q6dg03JDg03KgQ:[O1S;]O1Q1<g03MIQ1NQ:{Q1OQ;3O1O2S;^O1S;_Q1<Q1MQ1NQ:{Q:MQ;3O1O2O1S;`Q1<g03Nig03PSQ;]O1S;aO1S;bQ1<g03R4Q;aO1S;cQ1<g03S^Q;aO1S;dQ1<Q1<Q19Q1@Q1CO1Q3EQ;3O1S;eO2Q19Q;eQ5AO2O2S;fQ1<Q1<Q19Q1@Q1CO1Q:PQ;3O1S;gO2Q19Q;gQ5AO2O2S;hg03UJQ;^Q;eO2S;iO2S;jO2S;kO2S;lO2S;mO2S;nO2S;oO2g03W5p,4Hdynf2Q:[f1f0O5S;pQ6dQ;_Q;og03XXp,4Hdynf2Q:[f1f0O5Q6dQ;`Q;ng03Z;p,4Hdynf2Q:[f1f0O5Q6dQ;bQ;mg03[ap,4Hdynf2Q:[f1f0O5Q6dQ;cQ;lg03]Cp,4Hdynf2Q:[f1f0O5Q6dQ;dQ;kg03^eQ;]Q;pO2Q6dQ;fQ;jg03`Pp,4Hdynf2f1O3Q6dQ;hQ;ig03b4p,4Hdynf2f1O3g03cYp,4Hdynf2Q:[f1f0O5O4O4O4O4O4O4O4O4O4O5i2`5HinstpB212`i2a4HdokpB212ai2b1dpB212bi2c4HWF2pB212ci2d4HWF1pB212dn0112Z01020001pB212ZpB212]i2e1HpB212epB212]pB212epB012]n0112Z01020101f0O1pB212]pB212ZQ1vp+01mQ38Q3aQ7}Q3fQ3gQ3zQ3iQ3zQ3iQ7uQ8pO2Q7ff>O1O2Q3|Q3}Q4=Q4>Q8pQ41Q8oO1O2Q7gf1O1O2Q1hQ8oQ7if1O1O2O2Q7jQ8rQ8oQ7mf1O1O3O2O2Q7ff1O1O2S;qQ4@O2O1Q38Q3aQ7zQ4CQ4DQ;qQ4EO2S;rO1Q4GQ;rO1n0100000020101n0100000020101O2epB012\i2f2o2pB012ff0O1Q10Q3SQ7`O1Q33Q7`O1Q7^Q44Q1WQ3df`Q1hf0Q1>Q8iO1O2O2pB0128Q1GQ8dO1Q4:Q1WQ1uQ1PQ88O1Q1hQ87f0O2O2pB0128O5O3Q5\Q1vp+01kQ3bO2g03eBS;sQ44Q8hQ8jQ4:Q8mfof3Q:AQ3SQ7`O1Q33Q7`O1Q8nf0O4O8O2pB012\n10112H01021112801f0O1pB212\i2g2R2pB212gi2h4HLB2pB212hpB212YpB212epB212YpB212epB012Yn0112Z01020101f0O1pB212YpB212ZQ1vp+01`Q38Q3aQ7}Q3fQ3gQ3zQ3iQ6EQ3|Q3}Q3~Q6GQ7gf1O1O2Q1hQ1:Q7if1O1O2O2Q7jQ7lQ1:Q7mf1O1O3O2O2Q7ff1O1O2Q43O2O1Q3SQ3rQ3aQ3SQ7`Q7dQ7^Q44Q1WQ3dfVQ1hf0Q1>Q17Q18p+01aO1O1S;tO1O2O2pB0128Q1GQ17Q18p+01`O1O1O1Q4:Q1WQ1uQ1PQ3|Q3}Q3~Q40Q18Q3hQ3ip+01aQ3jQ3kQ18p+01aO1Q3PfVO1O2Q3dfVO1O2O2Q3MfVO1O2S;uO1S;vQ41Q1:O1O2S;wQ7gf2O1O2Q1hQ1:Q7if2O1O2S;xO2Q7jQ1uQ1PQ;vO1O1Q1:Q7mf2O1O3O2O1S;yQ1hQ;xf0O2O2pB0128O5Q3YQ3rQ7eQ3pQ3qQ7eQ3oQ1WQ7hQ1hQ;xQ7if0O1O2O4Q7jQ1uQ;yO1Q;xQ7mf0O1O3O4O2Q7nn10112@00021112H00Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ3zQ3iQ7qQ3|Q3}Q3~Q7sQ7gf8O1O2Q1hQ1:Q7if8O1O2S;zO2Q7jQ1uQ1PQ7rO1O1Q1:Q7mf8O1O3O2S;{O2Q7ff8O1O2Q3|Q3}Q4=Q4>Q;{Q41Q;zO1O2f0O2f2O2f4O2O2f1O2S;|Q4@O2O1Q38Q3aQ3cQ4Ap+01hO1Q4BO2Q4CQ4DQ;|Q4EO2S;}O1Q4GQ;}O1n0100000020101n0100000020101n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3bn10112@00021112>00n0100000020101O2epB012Xi2i2o1pB012if0O1Q10Q3SQ7`O1Q33Q7`O1Q7^Q3tQ3dfRO1Q1>Q6RO1Q3wQ1WQ1uQ1PQ18Q3hQ3ip+01^Q3jQ3kQ18p+01^O1Q3PfSO1O2Q3dfSO1O2O2Q3MfSO1O2O1O1Q7_O2pB0128O5O3Q5\Q1vp+01^Q3bO2Q;sQ3tQ3dfSO1Q6QQ3wQ7bfcf3Q:AQ3SQ7`O1Q33Q7`O1Q7cf0O4O8O2pB012Xn10112H01021112801f0O1pB212Xi2j2R1pB212ji2k4HLB1pB212kQ1vp+01ZQ3SQ3rQ3aQ3sQ18Q6eO1Q3tQ3dfOO1Q6DQ3wQ1:O6Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ;uQ3|Q3}Q3~Q;wf0O2f2O2f4O2S;~O2f1O2Q43O2O1Q3SQ3rQ3aQ3sQ;~Q44Q1WQ3dfWQ1hf0Q1>Q6]O1O2O2pB0128Q1GQ;tO1Q4:f2O6Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ3zQ3iQ3hQ3ip+01hQ3jQ3kQ18p+01hO1Q3Pf]O1O2Q3df]O1O2O2Q3Mf]O1O2S<0Q3|Q3}Q3~Q40Q18Q<0O1Q41Q1:O1O2f7O2f9O2f;O2S<1O2f8O2Q3|Q3}Q4=Q4>Q<1Q41f9O1O2f0O2f2O2f4O2O2f1O2S<2Q4@O2O1Q38Q3aQ3cQ4Ap+01iO1Q4BO2Q4CQ4DQ<2Q4EO2S<3O1Q4GQ<3O1n0100000020101n0100000020101n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3bn10112@00021112>00n0100000020101n200112900012112A12Bn200112<00012112912Cn200112>00012112<12DQ3bn10112@00021112>00O2en0112Z01020101pB212Zi2l3E0bpB012li2m3E39pB012mf1f0O2n2001000010121000000pB012ei2n5EholdpB012nf1f0O2n2001000010121000000pB012ei2o3EinpB012of1f0O2n2001000010121000000i2p2W4pB012pi2q2W3pB012qf1f0O2n2001000010121000000pB012ei2r2W2pB012rf1f0O2n2001000010121000000pB012ei2s2W1pB012sf1f0O2n2001000010121000000pB012LpB012MpB012NpB012OpB012PpB012QpB012Rf0O1Q5WQ1WQ10Q3SQ3RO1Q3TQ3UQ3VQ1hQ1>Q17Q18f|O1O1S<4O1Q1GQ<4O1S<5O2S<6O1O1Q1NQ18f|O1Q1OQ1PQ18f|O1O1S<7O1O2Q3EQ<7O1Q<6Q3HQ1;Q<4O1Q16Q<4O1Q1Sf|O1O3O5Q3YQ3Rg03f[S<8f1f0O2O2O3Q3[Q<8f2f1O2O1Q1<Q19Q1hQ1iQ1jQ1kQ3Mf3O1O1S<9O2Q1RQ3Mf3O1O1S<:O2Q1hQ1iQ1jQ5JO2Q1RQ1Sf~O1O1O2O2Q1<Q19Q1:Q<9O2Q1<Q19Q1:Q<:O2Q15Q3df3O1O1O2O2O2Q51Q1Sp+01@O1Q3Mf4O1O2Q19Q5`Q5MO2Q19Q5cQ1hQ1iQ1jQ1kQ1Sp+01BO1O1O2Q1RQ1Sp+01BO1O1O2O2Q1<Q19Q1hQ1iQ1jQ1kQ3Mf7O1O1S<;O2Q1RQ3Mf7O1O1S<<O2Q5lO2Q1<Q19Q1:Q<;O2Q1<Q19Q1:Q<<O2Q15Q3df7O1O1O2O2Q1vp+01DQ3fQ3gQ3hQ3ip+01DQ3jQ3kQ18p+01DO1Q3Pf8O1O2Q3df8O1O2O2Q3Mf8O1O2f7O2O1O2f3Q19Q1hQ1iQ1jQ5mO2Q5nO2Q1hQ1iQ1jQ1kQ1Sp+01EO1O1O2Q1RQ1Sp+01EO1O1O2O2Q1<Q5oQ5pO2Q1<Q19Q1:Q1kQ3Mf;O1O1O2Q1<Q19Q1:Q1RQ3Mf;O1O1O2Q15Q3df;O1O1O2Q1vp+01HQ3fQ3gQ3hQ3ip+01HQ3jQ3kQ18p+01HO1Q3Pf<O1O2Q3df<O1O2O2Q3Mf<O1O2f;O2O1O2f0Q19Q1:Q1kQ3Mf=O1O1O2Q1<Q5yQ5zO2Q1<Q19Q1:Q1RQ3Mf?O1O1O2Q15Q3df?O1O1Q1vp+01LQ3fQ3gQ3hQ3ip+01LQ3jQ3kQ18p+01LO1Q3Pf@O1O2Q3df@O1O2O2Q3Mf@O1O2f?O2O1O2f0Q19Q1:Q1RQ3MfAO1O1O2Q15Q3dfBO1O1Q6dQ1QQ3gQ3hQ3ip+01OQ3jQ3kQ18p+01OO1Q3PfCO1O2Q3dfCO1O2O2Q3MfCO1O2fBO2S<=O1S<>Q6hQ6iQ<=O1Q6ip+01OO1O2Q6dQ19Q1:Q1kQ3MfCO1O1O2Q1<Q19Q1:Q1RQ3MfCO1O1O2S<?Q19Q1:Q1pQ1qp+01OO1O1S<@O2S<AO2Q3JQ3Lf0Q1kQ3MfDO1O1S<Bf6O2pB2126Q6dQ<?Q<AQ3JQ3Lf0Q1RQ3MfDO1O1S<Cf2O2pB2126Q3JQ3Lf0Q1pQ1qp+01PO1O1S<DfVO2pB2126O4O4Q1<Q19Q1:Q1kQ1SQ<=O1S<EO1S<FO2Q1<Q19Q1:Q1RQ<EO1S<GO2Q19Q1:Q1pQ1qQ<=O1O1S<HO2O2O2eQ<>eQ6tp+01OQ<=Q13Q6up+01NQ6vQ10Q11Q12Q<=O1Q6uO3eQ6wp+01Op+01DO2Q7KQ7Uf0Q1RQ1Sp+01PO1O1Q1kQ1Sp+01PO1O1Q<DQ<CQ<Bf=O6pB2126Q1=Q1hQ1iQ7>Q1hQ1hQ1iQ1jQ<FO2Q<GO2Q<HO2O2Q7QO2Q1hQ1iQ7>Q1hQ1hQ1iQ1jQ1kQ1Sp+01OO1O1O2Q1RQ1Sp+01OO1O1O2Q<@O2O2Q7SO2O2eQ1=Q1hQ1iQ7>Q7VQ<=O1O2S<IQ7QO2Q1hQ1iQ7>Q7Vp+01OO1O2S<JQ7SO2O2eQ1=Q1hQ<IQ7ZO2Q1hQ<JQ7[O2O2eO8O4Q1vp+01OQ3fQ<=O1O2epB012ppB012qf1f0O2n2001000000121000000pB012epB012rf1f0O2n2001000000121000000pB012epB012sf1f0O2n2001000000121000000pB012LpB012MpB012NpB012OpB012PpB012Qi2t2m1pB012tpB012Rf1f0O2Q5WQ10Q3SQ3RO1Q5ZQ3YQ3Rg03h:S<Kf0O1O2O3Q3[Q<Kf1O1O1Q4lQ4lQ4lQ4lQ9GpB012LpB012MpB012NpB012OpB012PpB012QpB012Rf0O1Q10Q3SQ3RO1Q3TQ3UQ3VQ1hQ1>Q56O1Q1GQ56O1O2S<LO1O1Q1NQ18fxO1Q5=O2Q3EQ5<O1Q<LQ57O5Q3YQ3Rg03iYS<MO2O3Q3[Q<MO1Q4zQ4lQ4lQ4lQ5\Q1vf~Q3bO2f3O2pB012LpB012MpB012NpB012OpB012PpB012Qi2u1cn0112u01051112F1112F2112F12G1112F01f5f4f3f2f1f0O6pB212LpB212MpB212NpB212OQ1vftQ3RQ3af5Q3bQ38Q3aQ3eQ3fQ3gQ3hQ3ifuQ3jQ3kQ18fuO1Q3Pf0O1O2Q3df0O1O2O2Q3Mf0O1O2S<NQ3mO2O1Q3SQ3rQ3aQ3sQ18Q<NO1Q3tQ3df0O1Q4{Q3wQ1:O6Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ3hQ3if|Q3jQ3kQ18f|O1Q3Pf7O1O2Q3df7O1O2O2Q3Mf7O1O2S<OQ3|Q3}Q3~Q40Q18Q<OO1Q41Q1:O1O2f0O2f2O2f4O2S<PO2f1O2Q43O2O1Q3SQ3rQ3aQ3sQ<PQ44Q1WQ3df8Q1hf0Q1>Q17Q18f}O1O1O1O2O2pB0128Q<5Q4:f2O6Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ3zQ3iQ3hQ3ip+01DQ3jQ3kQ18p+01DO1Q3Pf>O1O2Q3df>O1O2O2Q3Mf>O1O2S<QQ3|Q3}Q3~Q40Q18Q<QO1Q41Q1:O1O2f7O2f9O2f;O2S<RO2f8O2Q3|Q3}Q4=Q4>Q<RQ41f9O1O2f0O2f2O2f4O2O2f1O2S<SQ4@O2O1Q38Q3aQ3cQ4Ap+01EO1Q4BO2Q4CQ4DQ<SQ4EO2S<TO1Q4GQ<TO1n0100000020101n0100000020101n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3bn10112@00021112>00n0100000020101n200112900012112A12Bn200112<00012112912Cn200112>00012112<12DQ3bn10112@00021112>00n0100000020001Q3fQ3gQ3hQ3ifvQ3jQ3kQ18fvO1Q3Pf1O1O2Q3df1O1O2O2Q3Mf1O1O2f0O2O1Q4CQ<NO1Q3bn0112E00051012F1112F2012F12G1012F00O2eQ3TQ4gQ4iQ4jQ4fQ4kO5f1O6pB012PpB012Qf1f0O2n2101000010121000000pB012epB0127f1f0O2n201100001012112@000i2v1epB212vQ1vfkQ3SQ3RQ3aQ3TQ3UQ3VQ3GO1O1Q3DQ3FQ3GQ3IO5Q3RQ3af0Q3bQ38Q3aQ3eQ3fQ3gQ3hQ3ifmQ3jQ3kQ18fmO1Q3Pf0O1O2Q3df0O1O2O2Q3Mf0O1O2S<UQ3mO2O1Q3SQ3rQ3aQ3sQ18Q<UO1Q3tQ3df0O1Q3]Q3wQ1:O6Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ3hQ3iftQ3jQ3kQ18ftO1Q3Pf7O1O2Q3df7O1O2O2Q3Mf7O1O2S<VQ3|Q3}Q3~Q40Q18Q<VO1Q41Q1:O1O2f0O2f2O2f4O2S<WO2f1O2Q43O2O1Q3SQ3rQ3aQ3sQ<WQ44Q1WQ3df8Q1hf0Q4{O2O2pB0128Q4eQ4:f2O6Q3nQ3pQ3qQ3af0Q3nQ3oQ1WQ3af1Q3nQ1WQ1WQ3af1Q38Q3aQ3yQ3fQ3gQ3zQ3iQ3zQ3iQ3hQ3if{Q3jQ3kQ18f{O1Q3Pf>O1O2Q3df>O1O2O2Q3Mf>O1O2S<XQ3|Q3}Q3~Q40Q18Q<XO1Q41Q1:O1O2f7O2f9O2f;O2S<YO2f8O2Q3|Q3}Q4=Q4>Q<YQ41f9O1O2f0O2f2O2f4O2O2f1O2S<ZQ4@O2O1Q38Q3aQ3cQ4Af|O1Q4BO2Q4CQ4DQ<ZQ4EO2S<[O1Q4GQ<[O1n0100000020101n0100000020101n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3bn10112@00021112>00n0100000020101n200112900012112A12Bn200112<00012112912Cn200112>00012112<12DQ3bn10112@00021112>00n0100000020001Q3fQ3gQ3hQ3ifnQ3jQ3kQ18fnO1Q3Pf1O1O2Q3df1O1O2O2Q3Mf1O1O2f0O2O1Q4CQ<UO1Q3bn0112E00051012F1112F2012F12G1012F00Q3bn10112@00021112E00O2eQ1vfkQ1wflfkO2O2ei2w7Hndist0pB212wi2x6Hnlen0pB212xi2y2HlpB012yi2z2HbpB012zf1f0O2n2001000000121000000pB012ei2{2HhpB012{f1f0O2n2001000000121000000pB212ei2|4HambpB012|i2}5HholdpB012}f1f0O2n2001000000121000000pB012ei2~4Hl24pB012~f1f0O2n2101000000121000000pB012ei304Hh24pB0130f1f0O2n2111000000121000000pB012ei315HsanepB0131f1f0O2n2011000000121000000pB012ei326HwhavepB0132f1f0O2n2011000000121000000pB012ei336HwnextpB0133f1f0O2n2011000000121000000pB012ei345HwinbpB0134f1f0O2n2011000000121000000pB012ei356HbytespB0135f1f0O2n2011000000121000000pB012ei363H39pB0136f1f0O2n2011000000121000000pB012ei372HppB0137f1f0O2n2011000000121000000pB212ei383HtlpB0138i396HndistpB0139i3:5HnlenpB013:i3;5HhavepB013;i3<5HlenspB013<i3=5HcorepB013=i3>2HmpB013>i3?1qpB013?pB012uo").
Qed.

(** [inf_LENLENS] with the CODELENS tail discharged: the freshly built
    CODES table's [TblSide] is [dyn_codes_tblside] at the accepted
    [it_model CT_CODES] output; everything else threads. *)
Lemma reach_LENLENS :
  forall c q,
    q_mode q = M_LENLENS ->
    CoreFacts q ->
    lens_ok (b_lens (s_bld (q_st q))) ->
    (forall h, 0 <= h < b_have (s_bld (q_st q)) ->
       0 <= b_lens (s_bld (q_st q)) (inf_order h) <= 7) ->
    0 <= b_have (s_bld (q_st q)) ->
    0 < b_nlen (s_bld (q_st q)) <= 288 ->
    0 < b_ndist (s_bld (q_st q)) <= 32 ->
    arm_ok q (inf_LENLENS c q).
Proof.
  intros c q Hm Hcore Hlens Hpre7 Hbh0 Hnlen Hndist.
  pose proof Hcore as (Hp & H39 & Hbytes & Hwinb & Hwnext & Hwhave & Hsane
                       & Hh24 & Hl24 & Hhold & Hamb).
  pose proof Hp as (Hh & Hb & Hl).
  unfold inf_LENLENS. cbv zeta.
  pose proof (ll_go_walk 19 (b_ncode (s_bld (q_st q)))
                (b_have (s_bld (q_st q))) (b_lens (s_bld (q_st q)))
                (q_br q) Hh Hb Hlens) as HW.
  pose proof (ll_go_env 19 (b_ncode (s_bld (q_st q)))
                (b_have (s_bld (q_st q))) (b_lens (s_bld (q_st q)))
                (q_br q) Hh Hb Hhold (fun j => proj1 (Hbytes j)) H39) as HE.
  pose proof (ll_go_have_mono 19 (b_ncode (s_bld (q_st q)))
                (b_have (s_bld (q_st q))) (b_lens (s_bld (q_st q)))
                (q_br q)) as HM.
  pose proof (ll_go_inbud 19 (b_ncode (s_bld (q_st q)))
                (b_have (s_bld (q_st q))) (b_lens (s_bld (q_st q)))
                (q_br q)) as HBgt.
  pose proof (ll_go_le7 19 (b_ncode (s_bld (q_st q)))
                (b_have (s_bld (q_st q))) (b_lens (s_bld (q_st q)))
                (q_br q) Hpre7) as HL7.
  match goal with
  | |- context [ll_go ?f ?nc ?hv0 ?ls0 ?b0] =>
      remember (ll_go f nc hv0 ls0 b0) as LG eqn:ELG
  end.
  destruct LG as [hv ls b|hv ls b]; [|exact I].
  destruct HW as (W1 & W2 & W3 & W4).
  destruct HE as (Ein & Ehold & E39 & E0b).
  cbv beta iota in HM.
  remember (ll_zero 19 hv ls) as LZ eqn:EZ.
  destruct LZ as [hv1 ls1]. cbv beta iota.
  assert (Hls1 : lens_ok ls1).
  { pose proof (ll_zero_walk 19 hv ls W4) as HZ. rewrite <- EZ in HZ.
    exact HZ. }
  cbv beta iota in HL7. destruct HL7 as (Hhvge & Hp7).
  assert (Hg7 : forall h, 0 <= h < 19 -> 0 <= ls1 (inf_order h) <= 7).
  { intros h Hh19.
    pose proof (ll_zero_le7 19 hv ls Hp7
                  ltac:(cbn [Z.of_nat]; lia) h Hh19) as HZ7.
    rewrite <- EZ in HZ7. cbn [snd] in HZ7. exact HZ7. }
  assert (Hguard : CT_CODES = CT_CODES ->
                   forall i, 0 <= i < 19 -> ls1 i <= 7).
  { intros _ i Hi.
    destruct (inf_order_covers i Hi) as (h & Hh19 & E).
    rewrite <- E. exact (proj2 (Hg7 h Hh19)). }
  unfold inf_table.
  assert (HLB : GtItTotal.LensBounded ls1 19) by (intros i _; apply Hls1).
  match goal with
  | |- context [it_model CT_CODES ?l ?cs ?rt ?t0] =>
      remember (it_model CT_CODES l cs rt t0) as R1 eqn:EI1
  end.
  destruct R1 as [o1|].
  2:{ exfalso.
      assert (Hc19 : 0 <= 19) by lia.
      exact (it_model_total _ _ _ _ _ Hc19 HLB (eq_sym EI1)). }
  cbv beta iota zeta.
  destruct (negb (Z.eqb (o_ret o1) 0)) eqn:Er1.
  { cbn [arm_ok]. split.
    - unfold q_pos. bsimp. repeat split; lia.
    - apply rank2_lt' with (m := M_LENLENS) (m' := M_BAD);
        [exact Hm | bsimp; reflexivity | apply q_pos_bud, Hp |].
      cbn [inf_mrank]. unfold inf_budget. bsimp. lia. }
  apply Bool.negb_false_iff in Er1. apply Z.eqb_eq in Er1.
  assert (HWFC : it_wf CT_CODES ls1 19 7).
  { split; [lia|]. split; [intros i _; apply Hls1|].
    split; [unfold MAXBITS; lia|].
    left; split; [reflexivity | lia]. }
  eapply (arm_ok_mono _ q).
  2:{ apply reach_CODELENS.
      - bsimp; reflexivity.
      - (* CoreFacts at the constructed tail *)
        split. { unfold q_pos. ksimp. repeat split; lia. }
        split. { ksimp. lia. }
        split. { intros j. ksimp. rewrite Ein. exact (Hbytes j). }
        split. { intros j. ksimp. exact (Hwinb j). }
        split. { ksimp. lia. }
        split. { ksimp. lia. }
        split. { ksimp. exact Hsane. }
        split. { ksimp. lia. }
        split. { ksimp. lia. }
        split. { ksimp. exact Ehold. }
        ksimp.
        exact (dyn_amb_wb Hdyn CT_CODES ls1 19 7
                 (t_codes (s_tab (q_st q))) 0 o1
                 Hamb HWFC Hguard (eq_sym EI1)).
      - ksimp. exact Hls1.
      - ksimp. lia.
      - ksimp. lia.
      - ksimp. lia.
      - (* TblSide at the freshly built CODES table *)
        exact (dyn_codes_tblside Hdyn ls1 19 7
                 (t_codes (s_tab (q_st q))) o1 Hamb HWFC (eq_sym EI1)
                 Er1). }
  apply rank2_le' with (m := M_LENLENS) (m' := M_CODELENS);
    [exact Hm | bsimp; reflexivity |].
  cbn [inf_mrank]. unfold inf_budget. bsimp. lia.
Qed.

(** [inf_TABLE] with the LENLENS tail discharged.  The b_nlen/b_ndist
    bounds at the tail are CONSTRUCTED here ([bits_of_range 5] on the two
    5-bit reads), not carried — TABLE is where they are born. *)
Lemma reach_TABLE :
  forall c q,
    q_mode q = M_TABLE ->
    CoreFacts q ->
    lens_ok (b_lens (s_bld (q_st q))) ->
    arm_ok q (inf_TABLE c q).
Proof.
  ltac2:(KReplay.run1 (kr_t_StepReach ()) [] "p%1p%2p%3p%4p%5p%6p'2g0000g001Og002mS10g003GS11g004dS12f0O1g03k8S13O3g007^S14f1O1g009@S15g00:aS16g00<>S17g00=ZS18f2O1O1O1O1f1Q14f3O1g00ALS19g00MES1:f4O1Q19g00?5S1;g00NdS1<g00PBS1=f4O1O1S1>g00C`S1?g00DcS1@Q1@Q1@g00D>S1AQ1Ag00EHS1BO1O1S1CO1S1DO1O1O1S1EO2Q19g00Q]S1FQ19Q1;g00?QS1Gg00R;S1HQ1=f5O1f0O2S1IO2g00AgS1JQ1IQ1?Q1AQ1AQ1AQ1AQ1AQ1AQ1CO1S1KO1S1LO1S1MO1O1S1NO1O1S1OO2O2i201jpB1120Q19Q1FQ19Q1;Q1Gg00SWS1Pg00U3S1QQ18f5O1O1f0O2S1RO2Q1JQ1RQ1OO2O2pB1120Q19Q19Q1;Q1Gg00VOS1SQ1QQ18f4O1O1S1TO1S1UO2Q1;Q1Ug00WmS1VQ1TO1S1WO2O2Q19Q19Q1;Q1Gg00YKS1XQ1TO1S1YO2Q1;Q1YQ1WO2O2Q19Q10Q1Fg00ZiS1Zg00KiS1[Q18f4O1O1S1\O1Q1?Q1BO1O3Q19Q1;g00\FS1]g00\cS1^Q1?Q1KO1S1_g00]@S1`Q1=f4O1O1O2Q1>O2Q1?Q1AQ1AQ1AQ1AQ1@Q1AQ1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1BO1O1S1aO1S1bO1O1S1cO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1dO1O1O1O1O1O1O1S1eO2Q19Q1;g00^^S1fg00`;S1gf4O1O1Q1?Q1@Q1@Q1@Q1dO1O1O1O1S1hO2Q19Q1;Q1Gg00aVS1iQ1=f4O1O1O2g00c4S1jg00dTS1kQ1\O1O1O2O2O2O2O2O2O2O2O2g00f2S1lf5g03lUS1mf6f5O2O2f0Q1:f6O1Q19Q1;Q1<Q1=f7O1O1S1nQ1EO2Q19Q1FQ19Q1;Q1GQ1HQ1=f8O1f0O2S1oO2Q1JQ1oQ1OO2O2pB1120Q19Q1FQ19Q1;Q1GQ1PQ1QQ18f8O1O1S1pf0O2S1qO2Q1JQ1qQ1OO2O2pB1120Q19Q19Q1;Q1GQ1SQ1QQ18f7O1O1S1rO1S1sO2Q1;Q1sQ1VQ1rO1S1tO2O2Q19Q19Q1;Q1GQ1XQ1rO1S1uO2Q1;Q1uQ1tO2O2Q19Q10Q1FQ1ZQ1[Q18f7O1O1S1vO1Q1?Q1BO1O3Q19Q1;Q1]Q1^Q1_Q1`Q1=f7O1O1O2Q1nO2Q1eO2Q19Q1;Q1fQ1gf7O1O1Q1hO2Q19Q1;Q1GQ1iQ1=f7O1O1O2Q1jQ1kQ1vO1O1O2O2O2O2O2O2O2O2O2Q19Q1;Q1<Q1=f8O1O1S1wQ1EO2Q19Q1FQ19Q1;Q1GQ1HQ1=f9O1f0O2S1xO2Q1JQ1xQ1OO2O2pB1120Q19Q1FQ19Q1;Q1GQ1PQ1QQ18f9O1O1f0O2S1yO2Q1JQ1yQ1OO2O2pB1120Q19Q19Q1;Q1GQ1SQ1pO1S1zO2Q1;Q1zQ1VQ1pO1S1{O2O2Q19Q19Q1;Q1GQ1XQ1pO1S1|O2Q1;Q1|Q1{O2O2Q19Q10Q1FQ1ZQ1[Q18f8O1O1S1}O1Q1?Q1BO1O3Q19Q1;Q1]Q1^Q1_Q1`Q1=f8O1O1O2Q1wO2Q1eO2Q19Q1;Q1fQ1gf8O1O1Q1hO2Q19Q1;Q1GQ1iQ1=f8O1O1O2Q1jQ1kQ1}O1O1O2O2O2O2O2O2O2O2Q1lf9Q1mf:f9O2O2f0Q1;Q1<Q1=f:O1O1Q1EO2Q19Q1FQ19Q1;Q1GQ1HQ1=f<O1f0O2S1~O2Q1JQ1~Q1OO2O2pB1120Q19Q1FQ19Q1;Q1GQ1PQ1QQ18f<O1O1S20f0O2S21O2Q1JQ21Q1OO2O2pB1120Q19Q19Q1;Q1GQ1SQ1QQ18f;O1O1S22O1S23O2Q1;Q23Q1VQ22O1S24O2O2Q19Q19Q1;Q1GQ1XQ22O1S25O2Q1;Q25Q24O2O2Q19Q10Q1FQ1ZQ1[Q18f;O1O1S26O1Q1?Q1BO1O3Q19Q1;Q1]Q1^Q1_Q1`Q1=f;O1O1O2Q1<Q1=f;O1O1O2Q1eO2Q19Q1;Q1fQ1gf;O1O1Q1hO2Q19Q1;Q1GQ1iQ1=f;O1O1O2Q1jQ1kQ26O1O1O2O2O2O2O2O2O2O2Q19Q1FQ19Q1;Q1GQ1HQ1=f=O1f0O2S27O2Q1JQ27Q1OO2O2pB1120Q19Q1FQ19Q1;Q1GQ1PQ1QQ18f=O1O1f0O2S28O2Q1JQ28Q1OO2O2pB1120Q19Q19Q1;Q1GQ1SQ20O1S29O2Q1;Q29Q1VQ20O1S2:O2O2Q19Q19Q1;Q1GQ1XQ20O1S2;O2Q1;Q2;Q2:O2O2Q19Q10Q1FQ1ZQ1[Q18f<O1O1S2<O1Q1?Q1BO1O3Q19Q1;Q1]Q1^Q1_Q1`Q1=f<O1O1O2Q1<Q1=f<O1O1O2Q1eO2Q19Q1;Q1fQ1gf<O1O1Q1hO2Q19Q1;Q1GQ1iQ1=f<O1O1O2Q1jQ1kQ2<O1O1O2O2O2O2O2O2O2Q1lf=Q1mf>f=O2O2f0Q1FQ19Q1;Q1GQ1HQ1=f?O1f0O2S2=O2Q1JQ2=Q1OO2O2pB1120Q19Q1FQ19Q1;Q1GQ1PQ1QQ18f@O1O1S2>f0O2S2?O2Q1JQ2?Q1OO2O2pB1120Q19Q19Q1;Q1GQ1SQ1QQ18f?O1O1S2@O1S2AO2Q1;Q2AQ1VQ2@O1S2BO2O2Q19Q19Q1;Q1GQ1XQ2@O1S2CO2Q1;Q2CQ2BO2O2Q19Q10Q1FQ1ZQ1[Q18f?O1O1S2DO1Q1?Q1BO1O3Q19Q1;Q1]Q1^Q1_Q1`Q1=f?O1O1O2Q1<Q1=f?O1O1O2Q1eO2Q19Q1;Q1fQ1gf?O1O1Q1hO2Q19Q1;Q1GQ1iQ1=f?O1O1O2Q1jQ1kQ2DO1O1O2O2O2O2O2O2O2Q19Q1FQ19Q1;Q1GQ1PQ1QQ18fAO1O1f0O2S2EO2Q1JQ2EQ1OO2O2pB1120Q19Q19Q1;Q1GQ1SQ2>O1S2FO2Q1;Q2FQ1VQ2>O1S2GO2O2Q19Q19Q1;Q1GQ1XQ2>O1S2HO2Q1;Q2HQ2GO2O2Q19Q10Q1FQ1ZQ1[Q18f@O1O1S2IO1Q1?Q1BO1O3Q19Q1;Q1]Q1^Q1_Q1`Q1=f@O1O1O2Q1<Q1=f@O1O1O2Q1eO2Q19Q1;Q1fQ1gf@O1O1Q1hO2Q19Q1;Q1GQ1iQ1=f@O1O1O2Q1jQ1kQ2IO1O1O2O2O2O2O2O2Q1lfAQ1mfBfAO2O2f0Q1FQ19Q1;Q1GQ1PQ1QQ18fCO1O1S2Jf0O2S2KO2Q1JQ2KQ1OO2O2pB1120Q19Q19Q1;Q1GQ1SQ2JO1S2LO2Q1;Q2LQ1VQ2JO1S2MO2O2Q19Q19Q1;Q1GQ1XQ2JO1S2NO2Q1;Q2NQ2MO2O2Q19Q10Q1FQ1ZQ1[Q18fCO1O1S2OO1Q1?Q1BO1O3Q19Q1;Q1]Q1^Q1_Q1`Q1=fCO1O1O2Q1<Q1=fCO1O1O2Q1eO2Q19Q1;Q1fQ1gfCO1O1Q1hO2Q19Q1;Q1GQ1iQ1=fCO1O1O2Q1jQ1kQ2OO1O1O2O2O2O2O2O2Q19Q19Q1;Q1GQ1SQ1QQ18fDO1O1S2PO1S2QO2Q1;Q2QQ1VQ2PO1S2RO2O2Q19Q19Q1;Q1GQ1XQ2PO1S2SO2Q1;Q2SQ2RO2O2Q19Q10Q1FQ1ZQ1[Q18fDO1O1S2TO1Q1?Q1BO1O3Q19Q1;Q1]Q1^Q1_Q1`Q1=fDO1O1O2Q1<Q1=fDO1O1O2Q1eO2Q19Q1;Q1fQ1gfDO1O1Q1hO2Q19Q1;Q1GQ1iQ1=fDO1O1O2Q1jQ1kQ2TO1O1O2O2O2O2O2Q1lfEQ1mfFfEO2O2f0Q19Q1;Q1GQ1SQ1QQ18fFO1O1S2UO1S2VO2Q1;Q2VQ1VQ2UO1O2O2Q19Q19Q1;Q1GQ1XQ1QQ18fGO1O1S2WO1S2XO2Q1;Q2XQ1VQ2WO1O2O2Q19Q10Q1FQ1ZQ1[Q18fGO1O1S2YO1Q1?Q1BO1O3Q19Q1;Q1]Q1^Q1_Q1`Q1=fGO1O1O2Q1<Q1=fGO1O1O2Q1eO2Q19Q1;Q1fQ1gfGO1O1Q1hO2Q19Q1;Q1GQ1iQ1=fGO1O1O2Q1jQ1kQ2YO1O1O2O2O2O2O2Q19Q19Q1;Q1GQ1XQ1QQ18fHO1O1S2ZO1S2[O2Q1;Q2[Q1VQ2ZO1O2O2Q19Q10Q1FQ1ZQ1[Q18fHO1O1S2\O1Q1?Q1BO1O3Q19Q1;Q1]Q1^Q1_Q1`Q1=fHO1O1O2Q1<Q1=fHO1O1O2Q1eO2Q19Q1;Q1fQ1gfHO1O1Q1hO2Q19Q1;Q1GQ1iQ1=fHO1O1O2Q1jQ1kQ2\O1O1O2O2O2O2Q1lfIQ1mfJfIO2O2f0Q19Q1;Q1GQ1XQ1QQ18fJO1O1S2]O1S2^O2Q1;Q2^Q1VQ2]O1O2O2Q19Q10Q1FQ1ZQ1[Q18fKO1O1S2_O1Q1?Q1BO1O3Q19Q1;Q1]Q1^Q1_Q1`Q1=fKO1O1O2Q1<Q1=fKO1O1O2Q1eO2Q19Q1;Q1fQ1gfKO1O1Q1hO2Q19Q1;Q1GQ1iQ1=fKO1O1O2Q1jQ1kQ2_O1O1O2O2O2O2Q19Q10Q1FQ1ZQ1[Q18fLO1O1S2`O1Q1?Q1BO1O3Q19Q1;Q1]Q1^Q1_Q1`Q1=fLO1O1O2Q1<Q1=fLO1O1O2Q1eO2Q19Q1;Q1fQ1gfLO1O1Q1hO2Q19Q1;Q1GQ1iQ1=fLO1O1O2Q1jQ1kQ2`O1O1O2O2O2Q1lfMQ1mfNfMO2O2f0Q10Q1FQ1ZQ1[Q18fNO1O1O1Q1?Q1BO1O3Q19Q1;Q1]Q1^Q1_Q1`Q1=fOO1O1O2Q1<Q1=fOO1O1O2Q1eO2Q19Q1;Q1fQ1gfOO1O1Q1hO2Q19Q1;Q1GQ1iQ1=fOO1O1O2Q1jQ1kQ1[Q18fOO1O1O1O1O2O2O2Q19Q1;Q1]Q1^Q1_Q1`Q1=fPO1O1O2Q1<Q1=fPO1O1O2Q1eO2Q19Q1;Q1fQ1gfPO1O1Q1hO2Q19Q1;Q1GQ1iQ1=fPO1O1O2Q1jQ1kQ1[Q18fPO1O1O1O1O2O2Q1lfQQ1mfRfQO2O2f0Q1;Q1]Q1^Q1_Q1`Q1=fRO1O1O2Q1<Q1=fRO1O1O2Q1eO2Q19Q1;Q1fQ1gfSO1O1Q1hO2Q19Q1;Q1GQ1iQ1=fSO1O1O2Q1jQ1kQ1[Q18fSO1O1O1O1O2O2Q19Q1;Q1fQ1gfTO1O1Q1hO2Q19Q1;Q1GQ1iQ1=fTO1O1O2Q1jQ1kQ1[Q18fTO1O1O1O1O2Q1lfUQ1mfVfUO2O2f0Q1;Q1fQ1gfVO1O1Q1hO2Q19Q1;Q1GQ1iQ1=fWO1O1O2Q1jQ1kQ1[Q18fWO1O1O1O1O2Q19Q1;Q1GQ1iQ1=fXO1O1O2Q1jQ1kQ1[Q18fXO1O1O1O1Q1lfYQ1mfZfYO2O2f0Q1;Q1GQ1iQ1=fZO1O1O2Q1jQ1kQ1[Q18f[O1O1O1O1fUQ1:f\O1Q19Q1;Q1GQ1`Q1=f]O1O1O2Q19Q1;Q1GQ1<Q1=f]O1O1O2Q1;Q1GQ1fQ1gf]O1O1O2O2Q1lf^Q1mf_f^O2O2f0Q1;Q1GQ1`Q1=f_O1O1O2Q19Q1;Q1GQ1<Q1=f`O1O1O2Q1;Q1GQ1fQ1gf`O1O1O2O2Q19Q1;Q1GQ1<Q1=faO1O1O2Q1;Q1GQ1fQ1gfaO1O1O2Q1lfbQ1mfcfbO2O2f0Q1;Q1GQ1<Q1=fcO1O1O2Q1;Q1GQ1fQ1gfdO1O1O2g03n5S2aQ1?Q1AQ1aO1O1S2bQ1=feO1O2g03oRS2cg015LS2dQ2cf0O2Q10Q2cQ2aQ2bQ1=ffO1O2f0O3Q2cQ10Q2cQ2aQ2bQ1=fhO1O2f0O3Q1lfiQ2cg01FUS2ef1g015fS2fQ2eg040mS2gg041JS2hQ1?Q1AQ1@Q1@Q1@Q1@Q1KO1O1O1O1O1O1S2iQ1]g041gS2jQ1?Q1@Q1AQ1BO1O1S2kO1S2lf0O2Q1?Q1@Q1NO1O1S2mO2S2nO2Q2hQ1?Q1AQ1bO1O1S2oQ1]Q2jQ2lg043HS2pQ2lf0O2S2qO2Q1?Q1BO1O2S2rO2O2g01KPS2sg01M0S2tg01NKS2ug01OiS2vfjg044jS2wg046JS2xg047jS2yQ18fjO1Q2nO2Q2rO2Q1]Q2jQ1?Q1CO1S2zQ2pQ2lQ2qO2S2{O2Q2zO2O2O2Q2pQ2zQ2{O2O2S2|g049IS2}O2O1g04;0S2~fkg020SS30Q2vQ2|g01RfS31Q18Q2|O1Q1GO2O2g04<RS32O2O2n0100000020101g01o3Q2ufjf0O2O1i211xi221bn0112100021112210122O2i233EnbpB1123f1g04=oS33Q10Q2cQ2aQ2bQ1=fiO1O2S34g04?Jf0O1O3g04@eQ2bQ1=fjO1f1f0O4Q1;Q2bQ1<f1O1O2g04BHQ2bQ1=fkO1f2g00i5S35g00iUS36O1g00jAS37Q36O1g02SGS38Q1FO1g00k?S39Q1FO1g00noS3:g00lAS3;Q1FO1g00llS3<g00mKS3=Q3=g00mkS3>g00oSS3?Q1Fg010>S3@Q1FQ2bO2S3Ag013QS3BQ3@Q1FQ1?Q1MO1S3CO2S3DO4g011kS3EO7g0148Q3;Q1FO1Q3>O2S3Fg014Zf0f2Q2dQ2fg016FS3GO2Q10Q2fg016ff0f2O2Q3GO3dg017RQ1FQ1Gf1O3O4S3Hi244__ffpB2124i258__varmappB2125i265__witpB2126Q1;Q2bQ3CO2f0i277__arithpB2127f@f7Q1Fg029LQ1;Q1GQ1HQ1=flO1f0O2S3IO2Q1JQ3IQ1OO2f]f0O1O3pB0120f`f1O9Q19Q10g02FCS3JQ1Hf2O1Q1HQ1=fkO1O1O3Q19Q1;Q1GQ1if2O1O2Q1;Q1<f2O1Q1EO2O2O2Q19Q10Q3JQ1Hf3O1Q1HQ1=flO1O1O3Q19Q1;Q1GQ1if3O1O2Q1;Q1<f3O1Q1EO2O2Q1lfmQ2fQ2eQ2gQ2hQ2iQ1]Q2jQ2lf4O2Q2mO2S3KO2Q2hQ2oQ1]Q2jQ2lQ2pQ2lf4O2S3LO2Q1?Q1BO1O2S3MO2O2Q2sQ2tQ2uQ2vfmQ2wQ2xQ2yQ18fmO1Q3KO2Q3MO2Q1]Q2jQ2zQ2pQ2lQ3LO2S3NO2Q2zO2O2O2Q2pQ2zQ3NO2O2S3OQ2}O2O1Q2~fnQ30Q2vQ3OQ31Q18Q3OO1Q1GO2O2Q32O2O2n0100000020101O2f0Q10Q3JQ1Hf5O1Q1HQ1=fnO1O1O3Q19Q1;Q1GQ1if6O1O2Q1;Q1<f6O1Q1EO2O2Q19Q1;Q1GQ1if7O1O2Q1;Q1<f7O1Q1EO2Q1lfqQ2fQ2eQ2gQ2hQ2iQ1]Q2jQ2lf8O2Q2mO2S3PO2Q2hQ2oQ1]Q2jQ2lQ2pQ2lf8O2S3QO2Q1?Q1BO1O2S3RO2O2Q2sQ2tQ2uQ2vfqQ2wQ2xQ2yQ18fqO1Q3PO2Q3RO2Q1]Q2jQ2zQ2pQ2lQ3QO2S3SO2Q2zO2O2O2Q2pQ2zQ3SO2O2S3TQ2}O2O1Q2~frQ30Q2vQ3TQ31Q18Q3TO1Q1GO2O2Q32O2O2n0100000020101O2f0Q1;Q1GQ1if9O1O2Q1;Q1<f:O1Q1EO2g04CkQ2bQ1=ftO1f;f:O4Q1;Q1`f;O1Q1`Q1=ftO1O1O2g04ETQ2bQ1=fuO1f<f;O4Q19Q10Q1FQ1]Q1^Q1_Q1`f<O1O2Q1<f<O1O2Q1]Q1^Q1_Q1`Q1=fuO1O1S3UO2Q1<Q1=fuO1O1S3VO2O3Q19Q1;Q3VQ1<f<O1O2Q1;Q1GQ3UO2Q1;Q1GQ1`f=O1O2pB1000O2O2Q19Q10Q1FQ1]Q1^Q1_Q1`f=O1O2Q1<f=O1O2Q1]Q1^Q1_Q1`Q1=fvO1O1S3WO2Q1<Q1=fvO1O1S3XO2O3Q19Q1;Q3XQ1<f=O1O2Q1;Q1GQ3WO2Q1;Q1GQ1`f>O1O2pB1000O2Q1lfwQ2fQ2eQ2gQ2hQ2iQ1]Q2jQ2lf>O2Q2mO2S3YO2Q2hQ2oQ1]Q2jQ2lQ2pQ2lf>O2S3ZO2Q1?Q1BO1O2S3[O2O2Q2sQ2tQ2uQ2vfwQ2wQ2xQ2yQ18fwO1Q3YO2Q3[O2Q1]Q2jQ2zQ2pQ2lQ3ZO2S3\O2Q2zO2O2O2Q2pQ2zQ3\O2O2S3]Q2}O2O1Q2~fxQ30Q2vQ3]Q31Q18Q3]O1Q1GO2O2Q32O2O2n0100000020101O2f0Q10Q1FQ1]Q1^Q1_Q1`f?O1O2Q1<f?O1O2Q1]Q1^Q1_Q1`Q1=fxO1O1O2Q1<Q1=fxO1O1O2O3Q19Q1;Q1<Q1=fyO1O1Q1<f@O1O2Q1;Q1GQ1`Q1=fyO1O1O2Q1;Q1GQ1`fAO1O2pB1000O2Q19Q1;Q1<Q1=fzO1O1Q1<fAO1O2Q1;Q1GQ1`Q1=fzO1O1O2Q1;Q1GQ1`fBO1O2pB1000Q1lf{Q2fQ2eQ2gQ2hQ2iQ1]Q2jQ2lfBO2Q2mO2S3^O2Q2hQ2oQ1]Q2jQ2lQ2pQ2lfBO2S3_O2Q1?Q1BO1O2S3`O2O2Q2sQ2tQ2uQ2vf{Q2wQ2xQ2yQ18f{O1Q3^O2Q3`O2Q1]Q2jQ2zQ2pQ2lQ3_O2S3aO2Q2zO2O2O2Q2pQ2zQ3aO2O2S3bQ2}O2O1Q2~f|Q30Q2vQ3bQ31Q18Q3bO1Q1GO2O2Q32O2O2n0100000020101O2f0Q1;Q1<Q1=f|O1O1Q1<fCO1O2Q1;Q1GQ1`Q1=f}O1O1O2Q1;Q1GQ1`fEO1O2S3cpB1000f0fNO1Q3cg04G8S3dQ2lfFQ35Q36O1Q37Q36O1Q38Q1FO1Q39Q1FO1Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ3@Q1FQ1GO2S3eQ3BQ3@Q1FQ2lO2S3fO4Q3EO7Q3FQ3HpB2124pB2125pB2126Q1;Q1GQ2lO2f0pB2127S3gO3Q19Q1;Q1GQ2jQ2lfFO2S3hO2Q1JQ3hg04H_Q1?Q1AQ1BO1O1Q2lO2S3iO2O2Q3dQ2lQ2pQ2lfGO2S3jQ3gO3Q19Q1;Q1GQ2jQ2lQ3jO2S3kO2Q1JQ3kQ3iO2O2Q2gQ2hQ2iQ1]Q2jQ2lfHO2Q2mO2S3lO2Q2hQ2oQ1]Q2jQ2lQ2pQ2lfHO2S3mO2Q1?Q1BO1O2S3nO2O2S3oQ2fQ2fQ1lp+01DQ2fQ2ef0Q2sQ2tQ2uQ2vp+01DQ2wQ2xQ2yQ18p+01DO1Q1]Q2jQ2lfJO2S3pQ2mO2S3qO2Q1]Q2jQ2lQ2pQ2lfJO2S3rO2S3sQ1?Q1BO1O2S3tO2Q1]Q2jQ2zQ2pQ2lQ3rO2S3uO2Q2zO2S3vO2O2Q2pQ2zQ3uO2O2S3wQ2}O2O1Q2~p+01EQ30Q2vQ3wQ31Q18Q3wO1Q1GO2O2Q32O2S3xO2n0100000020101O2f0g02G[S3yQ1:Q2tQ2uQ2vp+01CQ2wQ2xQ2yQ18p+01CO1Q1]Q2jQ2lfIO2Q2mO2S3zO2Q1]Q2jQ2lQ2pQ2lfIO2S3{O2Q1?Q1BO1O2S3|O2Q1]Q2jQ2zQ2pQ2lQ3{O2S3}O2Q2zO2S3~O2O2Q2pQ2zQ3}O2O2S40Q2}O2S41O1S42g02H6g02HNS43Q41O1Q43p+01CO1O2Q3yQ1;Q1GQ1`fIO1O2Q19Q1;Q1Gg02UNS44Q44Q44Q1<fIO1Q2lO2Q2lO2Q2zO2O2S45Q1;Q1GQ1fQ1gp+01CO1O1S46O2S47O2Q1FQ35Q36O1Q37Q36O1g00jaS48Q1Ff1O2S49Q39Q1FO1g00k]S4:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ3eQ3Bg011HS4;Q1FQ1BO2S4<O4Q3EO7S4=g012oS4>Q3=O1Q4=O8Q3FQ3HpB2124pB2125pB2126i284__x1pB0128S4?Q1FQ1;Q1Gf0O2S4@Q1;Q1Gf1O2S4ApB1000pB1128S4Bf0Q1`fJO1f4O2pB2127Q3yQ45Q47Q1FQ35Q36O1Q37Q36O1Q49Q39Q1FO1Q4:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ3AQ3BQ4<O4Q3EO7Q4>Q3=O1Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ3eQ3Bg02TkS4CQ1FQ4CQ1FQ4CQ1FQ4<Q3fO3Q3fO3Q3@Q1FQ2zO2S4DO3S4EO4Q3EO7O8Q3FQ3HpB2124pB2125pB2126pB0128Q1FQ1;Q2bf0O2Q1;Q1GQ44Q44Q44f1Q2lO2Q2lO2Q2zO2S4FO2pB1000pB1128f0Q1<fJO1fHO2pB2127Q4?Q4Bf0Q1fQ1gp+01DO1O1S4GfNO2pB2127O4O4S4HQ19Q1;Q1GQ1`Q1=Q41O1S4IO1S4JO2Q19Q1;Q1GQ1<Q4IO1S4KO2Q1;Q1GQ1fQ1gQ41O1O1S4LO2O2O2eQ42eg02J1p+01CQ41Q13g02KTS4Mp+01BQ2dQ11Q4MO2Q10Q11Q12Q41O1Q4MO3eg02M1p+01Cf{O2Q1FQ1FQ1FQ1FQ1Fg02NTS4NQ36g02O4g02O`S4OQ1Fg02PIS4PO2S4Qg02PhS4Rg02QTS4SQ1FQ4QQ4OQ1Fg01CSS4TQ4TQ4PO1O1O2S4UO3g02R=S4VO2O2Q35Q36O1O3S4WQ37Q36O1g02RiS4XQ1FQ4XQ1FQ48Q1Ff4O2S4Yf2Q38Q1FO1O4f1Q4XQ1FQ48Q1Ff5O2f3Q38Q1FO1O4O4S4ZQ39Q1FO1Q4:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1Fg02SeS4[Q1Fg02THS4\Q1FQ3@Q1FQ1_O2S4]Q4<O3S4^Q4;Q1FQ1AQ1BO1O2S4_O3S4`g04I<S4aQ4[Q1FQ4\Q1FQ4]Q4;Q1FQ1CO2O3Q4;Q1FQ2kO2O3S4bO4Q3EO7S4cQ4>Q3=O1Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ4[Q1FQ4\Q1FQ3@Q1FQ1?Q1@Q1LO1O1S4dO2S4eQ4[Q1FQ4[Q1FQ4^Q4CQ1FQ4CQ1FQ4CQ1FQ4_Q3fO3Q3fO3Q4DO3O3S4fQ4;Q1FQ1@Q1BO1O2S4gO3O3S4hQ4CQ1FQ3@Q1FQ1?Q1AQ1AQ1@Q1AQ1@Q1AQ1@Q1AQ1cO1O1O1S4iO1O1S4jO1O1O1O1S4kO2S4lQ3@Q1FQ1?Q1@Q1AQ1AQ4jO1O1O1O1S4mO2O3O3g010aS4nQ4[Q1FQ4\Q1FQ4eQ4[Q1FQ4bQ4gO3O3Q4CQ1FQ4lQ3@Q1FQ1?Q1AQ1AQ1@Q1AQ1AQ4iO1O1O1O1S4oO1O1S4pO2O3O3S4qO4Q3EO7O8Q3FQ3HpB2124pB2125pB2126pB0128i294__x2pB0129i2:4__x3pB012:i2;4__x4pB012;i2<4__x5pB012<Q1FQ1FQ1FQ1FQ1FQ10Q1FQ1]Q1^Q1_f0O2f1O2S4rQ1]Q1^Q1_f3O2S4sf4O2O3S4tQ1JQ1]Q1^Q4dQ1]Q1]Q1^Q1_f1O2Q44Q44Q44f2Q2lO2Q2lO2Q2zO2O2f3O2O2S4uQ44Q4kQ4mO2S4vO2Q1]Q1^Q4dQ1]Q1]Q1^Q1_f4O2S4wf5O2f3O2O2Q44Q4kQ4pO2S4xO2S4yO2pB1000pB1128pB1129pB112:pB112;pB112<f0Q1<Q1=p+01DO1O1S4zQ1`Q1=p+01DO1O1S4{Q4GQ1<fJO1Q1`fJO1f:O6S4|pB2127Q1JQ1]Q1^Q4dQ1]Q1]Q1^Q1_Q4JO2Q4KO2Q4LO2O2Q4vO2Q1]Q1^Q4dQ1]Q1]Q1^Q1_Q1`Q1=p+01CO1O1O2Q1<Q1=p+01CO1O1O2Q46O2O2Q4xO2S4}O2eQ1JQ1]Q1^Q4dg02UkS4~Q41O1O2S50Q4vO2Q1]Q1^Q4dQ4~p+01CO1O2S51Q4xO2S52O2eQ1JQ1]Q50Q44Q4kg02WLS53Q4MO1O2O2Q1]Q51Q44Q4kQ53Q13O1O2O2S54O2eO8O4Q1lp+01CQ2sQ41O1O2eg03@bQ30Q2vQ40Q31Q18Q40O1Q1GO2O2Q32O2S55p+01CQ2~p+01DQ55O2g03BGp+01CQ55Q13Q32p+01BQ2dQ11Q32O2Q10Q11Q12Q55O1Q32O3eS56Q1FQ1FQ1FQ1FQ1FQ4WQ37Q36O1Q4ZQ39Q1FO1Q4:Q3;Q1FO1Q3<Q3=Q3=Q3>Q4cQ4>Q3=O1Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ4[Q1FQ4hQ4CQ1FQ4lQ3@Q1FQ1?Q1@Q4oO1O1S57O2O3O3Q3BQ4qO4Q3EO7O8Q3FQ3HpB2124pB2125pB2126pB0128pB0129pB012:pB012;pB012<Q1FQ1FQ1FQ1FQ1FQ4tQ1;Q1]Q4uQ44Q4kQ57O2S58O2Q4yO2pB1000pB1128pB1129pB112:pB112;pB112<Q4|pB2127Q1;Q1]Q1^Q4dQ1]Q1]Q1^Q1_Q1`Q1=Q55O1S59O1S5:O2Q1<Q59O1S5;O2S5<Q1fQ1gQ55O1O1S5=O2O2Q58O2Q4}O2eQ1;Q1]Q1^Q4dQ4~Q55O1O2S5>Q58O2Q52O2eQ1;Q1]Q5>Q44Q4kQ53Q32O1O2O2Q54O2eO7g04Icp+01DQ55Q56Q3yQ1:Q55O1S5?Q19Q1;Q5;Q1EO2S5@Q19Q1FQ19Q1;Q1GQ1HQ1=Q3xO1f0O2S5AO2Q1JQ5AQ1OO2O2S5BpB1120S5CQ19Q1FQ19Q1;Q1GQ1PQ1QQ18Q3xO1S5DO1f0O2S5EO2Q1JQ5EQ1OO2O2S5FpB1120S5GQ19Q19Q1;Q1GQ1SQ1QQ18Q55O1S5HO1S5IO1S5JO2Q1;Q5JQ1VQ5IO1S5KO2O2S5LQ19Q19Q1;Q1GQ1XQ5IO1S5MO2Q1;Q5MQ5KO2O2S5NQ19Q10Q1FQ1ZQ1[Q5HO1S5OO1Q1?Q1BO1O3S5PQ19Q1;Q5<Q1eO2S5QQ19Q1;Q5=Q1hO2S5RQ19Q1;Q1GQ1iQ59O1O2S5SQ1jQ1kQ5OO1O1S5TO2S5UO2S5VO2S5WO2S5XO2S5YO2S5ZO2S5[O2S5\O2Q4HQ19Q1;Q1GQ5:O2Q19Q1;Q1GQ5;O2Q1;Q1GQ5=O2O2O2eQ5?eQ3yQ5@Q5\Q1FQ35Q36O1Q37Q36O1Q49Q39Q1FO1Q4:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ4<Q3BQ3@Q1FQ1EO2S5]O4Q3EO7Q4>Q3=O1Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ4EQ3BQ5]O4Q3EO7O8Q3FQ3HpB2124pB2125pB2126pB0128Q1FQ1;f0Q1EO2Q1;Q4FQ1EO2pB1000pB1128f0Q1<fJO1f?O2pB2127Q5@eQ3yQ5CQ5[Q1Fg024kQ3JQ1HQ1=p+01DO1O1Q3JQ19Q1;Q1Gf0f1O1O2Q1Jf0f1O1Q1OO2O2i2=1zpB012=ftf0O1Q1HfJO1fDO6Q5BepB0120Q3yQ5GQ5ZQ1Ffpf0O1Q5FepB0120Q3yQ5LQ5YQ1FQ1FQ35Q36O1Q37Q36O1Q4XQ1FQ48Q1Ff2O2f1Q38Q1FO1O4Q39Q1FO1Q4:Q3;Q1FO1Q3<Q3=Q3=Q3>g00nKS5^Q3;Q1FO1Q3<Q3=Q3=Q3>Q4=Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ4<Q3BQ4_O4Q3EO7O7S5_Q4>Q3=O1Q5_O8Q3FQ3HpB2124pB2125pB2126pB0128pB0129S5`Q1FQ1FQ19Q4@Q1;f0f1O2O2Q19Q4AQ1;f1f2O2O2pB1000pB1128pB1129S5af0Q1VQ1QQ18p+01DO1O1S5bO1S5cQ1SQ5bO1flO3pB2127Q5LeQ3yQ5NQ5XQ5`Q5af0Q5cQ1XQ5bO1fhO3pB2127Q5NeQ3yQ5PQ5WfcQ10Q1FQ1ZQ1[Q18p+01CO1O1S5dO1Q1?Q1BO1O3eQ5PeQ3yQ5QQ5VQ1FQ1FQ1FQ1FQ4NQ36Q4RQ4SQ1FQ4UQ4SQ1FQ4OQ1FQ4TQ4PO1O2Q4QO3O3Q4VO2Q35Q36O1O3Q37Q36O1Q4XQ1FQ4XQ1FQ4XQ1FQ4Yf4Q38Q1FO1O4f2Q38Q1FO1O4f1Q48Q1Ff3O2O4Q39Q1FO1Q4:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ4`Q4aQ4[Q1FQ4\Q1FQ4]Q4;Q1FQ1KO2O3Q4gO3S5eO4Q3EO7Q4>Q3=O1Q4:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ5eQ3BQ3@Q1FQ1eO2S5fO4Q3EO7Q4>Q3=O1Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ4fQ3BQ5fO4Q3EO7O8O8Q3FQ3HpB2124pB2125pB2126pB0128pB0129pB012:pB012;Q1FQ1FQ1FQ1FQ10Q1FQ4rQ1]Q4sf2O2O3Q1;Q1]Q4wf3O2Q1eO2Q1;Q1]Q1^Q1_f2O2Q44Q44Q44f3Q2lO2Q2lO2Q2zO2O2Q1eO2pB1000pB1000pB1128pB1129pB112:pB112;f0Q4{Q4zQ1<fJO1Q1`fJO1f:f`O6pB2127Q5QeQ3yQ5RQ5UQ1FQ35Q36O1Q37Q36O1Q49Q39Q1FO1Q4:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ4<Q3BQ3@Q1FQ1hO2O4Q3EO7S5gQ4>Q3=O1Q5gO8Q3FQ3HpB2124pB2125pB2126pB0128Q1FQ1;f0Q1hO2Q1;f1Q1hO2pB1000pB1128f0Q4Gf\O2pB2127Q5ReQ3yQ5SQ5Tg04KNS5hQ2zQ3}Q5hQ2lQ3{Q5hQ2lfIf?O3O3O3fVQ1jQ1kQ5dO1O1eQ5TeO4O4O4O4O4O4O4O4O4O4p+01@Q15Q16g04M;S5ig04NXS5jQ5iQ3~g00BCS5kQ5iQ5jQ5iQ5jQ17Q18p+01CO1O1S5lO1Q3zg00EmS5mQ5lO1g00?oS5nQ5lO1Q16Q5lO1g04P6S5oQ5lO1O6S5pO1Q5kQ5pO1Q3|Q5nQ5pO1Q16Q5pO1Q5oQ5pO1O6S5qO1Q5mQ5qO1Q5nQ5qO1Q16Q5qO1Q5oQ5qO1O6S5rO1Q5kQ5rO1Q5mQ5rO1Q1GQ16Q5rO1Q5oQ5rO1O6S5sO1O1eQ15Q16Q17Q5HO1S5tO1O1eQ1FQ19Q4@Q1Jf0Q1GO2O2S5up-0Q1FQ35Q36O1Q37Q36O1Q4XQ1FQ38Q1FO1f1Q4XQ1FQ38Q1FO1f1Q4XQ1FQ38Q1FO1f1Q49O4O4O4Q39Q1FO1Q4:Q3;Q1FO1Q3<Q3=Q3=Q3>Q5^Q3;Q1FO1Q3<Q3=Q3=Q3>Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ3eQ3BQ4;Q1FQ1bO2S5vO4Q3EO7Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ5vQ4nQ3eO4Q3EO7O7Q4>Q3=O1g012KQ3;Q1FO1Q3<Q3=Q3=Q3>f3O6O8Q3FQ3HpB2124pB2125pB2126pB0128i2>4__p1pB012>p-0Q1FQ5uf2pB1000pB1128pB112>f0Q19Q1;Q1GQ16Q17Q18p+01FO1O1g04QSS5wf2O1O2S5xO2Q1;Q5xQ1?Q1aO1S5yO2O2f2f1O3pB2127i2?3Hh0pB012?i2@1hpB012@Q1FQ19Q4@Q1Jf0Q5nQ5iQ5jQ5iQ3vQ5kQ5iQ5jQ5iQ5jQ17Q18p+01DO1O1S5zO1Q3qQ5mQ5zO1Q5nQ5zO1Q16Q5zO1Q5oQ5zO1O6S5{O1Q5kQ5{O1Q3tQ5nQ5{O1Q16Q5{O1Q5oQ5{O1O6S5|O1Q5mQ5|O1Q5nQ5|O1Q16Q5|O1Q5oQ5|O1O6S5}O1Q5kQ5}O1Q5mQ5}O1Q1GQ16Q5}O1Q5oQ5}O1O6O1O2O2Q19Q1;Q1GQ16Q5iQ5jQ5iQ1]Q2jQ2zQ2pQ2lQ2pQ2lfKO2S5~O2S60O2Q2zO2S61Q5kQ5iQ5jQ5iQ5jQ17Q18p+01EO1O1S62O1Q1]Q2jQ2lfKO2Q2mO2S63Q5mQ62O1Q5nQ62O1Q16Q62O1Q5oQ62O1O6S64O1Q5kQ64O1Q1]Q2jQ2lQ5~O2Q1?Q1BO1O2S65Q5nQ64O1Q16Q64O1Q5oQ64O1O6S66O1Q5mQ66O1Q5nQ66O1Q16Q66O1Q5oQ66O1O6S67O1Q5kQ67O1Q5mQ67O1Q1GQ16Q67O1Q5oQ67O1O6Q5wf1O1O2S68O2Q1;Q68Q5yO2O2pB1000pB112@eQ1FQ19Q4@Q1Jf0Q5nQ17Q5DO1O1O2O2Q19Q1;Q1GQ16Q17Q18Q30Q2vQ2uQ2vp+01EQ2wQ2xQ2yQ18p+01EO1Q63O2Q65O2Q61O2O2Q2pQ2zQ60O2O2S69Q31Q18Q69O1Q1GO2O2Q32O2O1O1Q5wf1O1O2S6:O2Q1;Q6:Q5yO2O2pB1000pB112@eQ35Q36O1Q37Q36O1Q38Q1FO1Q39Q1FO1Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ3eQ3BQ3eO4Q3EO7Q3FQ3HpB2124pB2125pB2126Q1;Q1GQ1GO2f0pB2127Q1;Q1GQ5nQ5sO1O2eQ1;Q1GQ5nQ5tO1O2eQ1FQ35Q36O1Q37Q36O1Q49Q39Q1FO1Q4:Q3;Q1FO1Q3<Q3=Q3=Q3>Q5^Q3;Q1FO1Q3<Q3=Q3=Q3>Q4=Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ4<Q4nQ3DO4Q3EO7O7S6;Q4>Q3=O1Q5^Q3;Q1FO1Q3<Q3=Q3=Q3>Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ3eQ4nQ4[Q1FQ4<Q3@Q1FQ2mO2O3S6<O4Q3EO7Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ6<Q3BQ3@Q1FQ1?Q1AQ1AQ1AQ1AQ1AQ1DO1O1O1O1O1O1S6=O2O4Q3EO7O7O8Q3FQ3HpB2124pB2125pB2126pB0128Q1FQ19Q4@Q1Jf0Q3CO2O2S6>Q19Q1JQ1GQ1]f1Q2mO2S6?O2Q1;Q6?Q6=O2O2pB1000pB1128f0Q3pf3O2pB2127Q19Q1JQ1GQ5kQ5sO1S6@O2Q1;Q6@Q6=O2O2eQ19Q1JQ1GQ5kQ5tO1S6AO2Q1;Q6AQ6=O2O2eQ1FQ35Q36O1Q37Q36O1Q49Q39Q1FO1Q4:Q3;Q1FO1Q3<Q3=Q3=Q3>Q6;Q4>Q3=O1Q5^Q3;Q1FO1Q3<Q3=Q3=Q3>Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ3eQ4nQ4[Q1FQ4<Q3@Q1FQ1?Q1BO1O2O3S6BO4Q3EO7Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ6BQ3BQ3DO4Q3EO7O7O8Q3FQ3HpB2124pB2125pB2126pB0128Q1FQ6>Q19Q1JQ1GQ1]f1Q1?Q1BO1O2S6CO2Q1;Q6CQ3CO2O2pB1000pB1128f0Q3sf2O2pB2127Q19Q1JQ1GQ5mQ5sO1S6DO2Q1;Q6DQ3CO2O2eQ19Q1JQ1GQ5mQ5tO1S6EO2Q1;Q6EQ3CO2O2eO9O5n0112201020101i2A2b0pB212AQ1lp+01BQ2fQ2eQ3oQ2sQ2tQ2uQ2vp+01BQ2wQ2xQ2yQ18p+01BO1Q3lO2Q3nO2Q1]Q2jQ2zQ2pQ2lQ3mO2S6FO2Q2zO2O2O2Q2pQ2zQ6FO2O2S6GQ2}O2O1Q2~p+01CQ30Q2vQ6GQ31Q18Q6GO1Q1GO2O2Q32O2O2n0100000020101O2ei2B2B2pB212Bi2C2B1pB212Ci2D2E3pB212DpB012Di2E2E2pB012Ef1f0O2n2001000010121000000i2F1HpB012Fi2G2E1pB012Gf1f0O2n2001000010121000000pB2123i2H2NMpB212Hi2I3N39pB012Ii2J5NholdpB012Jf1f0O2n2001000010121000000pB012Fi2K3NinpB012Kf1f0O2n2001000010121000000pB212Fi2L3E14pB212LpB0123pB0122f0O1Q33Q10Q2cQ34g04S3f0O1O3g02f[pB0123pB0122f0O1i2M1nn0112M01021112210122f0O1pB2123pB212MQ1lfeQ1mfffeO2O2ei2N2HlpB012Ni2O2HbpB012Of1f0O2n2001000000121000000pB012Fi2P2HhpB012Pf1f0O2n2001000000121000000pB212Fi2Q4HambpB012Qi2R5HholdpB012Rf1f0O2n2001000000121000000pB012Fi2S4Hl24pB012Sf1f0O2n2101000000121000000pB012Fi2T4Hh24pB012Tf1f0O2n2111000000121000000pB012Fi2U5HsanepB012Uf1f0O2n2011000000121000000pB012Fi2V6HwhavepB012Vf1f0O2n2011000000121000000pB012Fi2W6HwnextpB012Wf1f0O2n2011000000121000000pB012Fi2X5HwinbpB012Xf1f0O2n2011000000121000000pB012Fi2Y6HbytespB012Yf1f0O2n2011000000121000000pB012Fi2Z3H39pB012Zf1f0O2n2011000000121000000pB012Fi2[2HppB012[f1f0O2n2011000000121000000pB212Fi2\5HlenspB012\i2]5HcorepB012]i2^2HmpB012^i2_1qpB012_i2`1cpB012`o").
Qed.

(** ** The main result: [step_ok] at every reachable state, ONE residual
    ([DynTblOk] — see its header).  The 29 non-TABLE-chain modes route
    through [step_ok_reachable], whose two carried callee obligations are
    vacuous off the chain (congruence on the mode); TABLE / LENLENS /
    CODELENS take the discharged arms above. *)
Theorem step_ok_reach :
  forall c q, ReachSt q -> step_ok c q.
Proof.
  intros c q HR.
  pose proof HR as (Hcore & Hmode).
  pose proof (core_of_reach q Hcore) as HCF.
  pose proof (rc_lens q Hcore) as Hlens.
  pose proof (rc_bhave q Hcore) as Hbh.
  pose proof (rm_bldrng q Hmode) as Hbld.
  pose proof (rm_tblCL q Hmode) as HtblCL.
  pose proof (rm_lens7 q Hmode) as Hl7.
  destruct (q_mode q) eqn:Hm;
    try (apply (step_ok_reachable c q HR);
         [ intros [F|F]; exfalso; congruence
         | intros F; exfalso; congruence ]).
  - (* M_TABLE *)
    unfold step_ok, inf_step. rewrite Hm. cbv beta iota.
    exact (reach_TABLE c q Hm HCF Hlens).
  - (* M_LENLENS *)
    unfold step_ok, inf_step. rewrite Hm. cbv beta iota.
    destruct (Hbld (or_introl eq_refl)) as [Hnl Hnd].
    exact (reach_LENLENS c q Hm HCF Hlens (Hl7 eq_refl) Hbh Hnl Hnd).
  - (* M_CODELENS *)
    unfold step_ok, inf_step. rewrite Hm. cbv beta iota.
    destruct (Hbld (or_intror eq_refl)) as [Hnl Hnd].
    exact (reach_CODELENS c q Hm HCF Hlens Hbh Hnl Hnd (HtblCL eq_refl)).
Qed.

End Knot.


(** ** [rm_back] support *)
Lemma uback_set_back : forall st v, u_back (s_cur (set_back st v)) = v.
Proof. reflexivity. Qed.
Lemma uback_set_length : forall st v,
  u_back (s_cur (set_length st v)) = u_back (s_cur st).
Proof. reflexivity. Qed.
Lemma uback_set_offset : forall st v,
  u_back (s_cur (set_offset st v)) = u_back (s_cur st).
Proof. reflexivity. Qed.
Lemma uback_set_extra : forall st v,
  u_back (s_cur (set_extra st v)) = u_back (s_cur st).
Proof. reflexivity. Qed.
Lemma uback_set_was : forall st v,
  u_back (s_cur (set_was st v)) = u_back (s_cur st).
Proof. reflexivity. Qed.
Lemma uback_set_mode : forall st m,
  u_back (s_cur (set_mode st m)) = u_back (s_cur st).
Proof. reflexivity. Qed.

(** Reduce a [u_back] read through the cursor setters and the [q_st] wrappers. *)
#[local] Ltac ubk :=
  cbn [q_st qset_st qset_br qset_ob qmode qbad];
  repeat first [ rewrite uback_set_back | rewrite uback_set_length
               | rewrite uback_set_offset | rewrite uback_set_extra
               | rewrite uback_set_was | rewrite uback_set_mode ].

(** The two-level decode adds at most two table entries' [c_bits] to [back]. *)
Lemma inf_decode_nb_le30 :
  forall sub t rb b h b2 nb,
    (forall i, c_bits (t i) <= 15) ->
    inf_decode sub t rb b = DecOk h b2 nb ->
    nb <= 30.
Proof.
  intros sub t rb b h b2 nb Ht H. unfold inf_decode in H.
  destruct (inf_fetch t rb b) as [h0 b0|b0|] eqn:Ef; [|discriminate|discriminate].
  destruct (inf_fetch_go_entry _ _ _ _ _ _ Ef) as (i0 & ->).
  destruct (sub (t i0)).
  - destruct (inf_fetch2 t (t i0) b0) as [h1 b1|b1|] eqn:Ef2;
      [|discriminate|discriminate].
    destruct (inf_fetch2_go_entry _ _ _ _ _ _ Ef2) as (i1 & ->).
    injection H as _ _ Hnb. subst nb.
    pose proof (Ht i0). pose proof (Ht i1). lia.
  - injection H as _ _ Hnb. subst nb. pose proof (Ht i0). lia.
Qed.


(** ** Support: the decode / NEEDBITS / loop bit bounds and the TblPD transport
    three of the [ReachMode] rows consume in StepPres. *)
(* ===== support lemmas ===== *)
(** Root fetch from an arbitrary bit count. *)
Lemma fetch_root_le : forall t rb b h b', TblPD t rb -> inf_fetch t rb b = FetchOk h b' ->
  (exists i, 0 <= i < 2 ^ rb /\ t i = h) /\ c_bits h <= br_bits b' /\
  (br_bits b' = br_bits b \/ br_bits b' < c_bits h + 8).
Proof.
  intros t rb b h b' Hpd Hf.
  destruct (Z.leb (c_bits (t (br_bits_of rb b))) (br_bits b)) eqn:Hle.
  - unfold inf_fetch in Hf. cbn [inf_fetch_go] in Hf. cbv zeta in Hf. rewrite Hle in Hf.
    injection Hf as Hh Hb. subst h b'.
    split; [exists (br_bits_of rb b); split; [apply (cbt_idx_range t rb Hpd) | reflexivity] |].
    split; [apply Z.leb_le, Hle |]. left; reflexivity.
  - apply Z.leb_gt in Hle.
    assert (Hinv : FInv t rb b) by (unfold FInv; right; lia).
    destruct (fetch_go_lt8 t rb Hpd _ b h b' Hinv Hf) as (Hex & Hlo & Hhi).
    split; [exact Hex |]. split; [exact Hlo |]. right; exact Hhi.
Qed.

(** Second-level fetch from an arbitrary bit count (>= the root entry's width). *)
Lemma fetch2_root_le : forall t rb lst b h b', TblPD t rb -> (exists i, 0 <= i < 2 ^ rb /\ t i = lst) ->
  Z.land (c_op lst) 240 = 0 -> 0 <= c_op lst -> (c_op lst = 0 -> 0 <= c_bits (t (c_val lst))) ->
  c_bits lst <= br_bits b -> inf_fetch2 t lst b = FetchOk h b' ->
  c_bits lst + c_bits h <= br_bits b' /\
  ((br_bits b' = br_bits b /\ 0 <= c_bits h) \/ br_bits b' < c_bits lst + c_bits h + 8).
Proof.
  intros t rb lst b h b' Hpd Hroot H240 Hnn H0 Hcb Hf.
  pose proof (cbt_entry_nonneg t rb lst Hpd Hroot H240 Hnn H0 b) as Hnn1.
  destruct (Z.leb (c_bits lst + c_bits (t (c_val lst + Z.shiftr (br_bits_of (c_bits lst + c_op lst) b) (c_bits lst))))
                  (br_bits b)) eqn:Hle.
  - unfold inf_fetch2 in Hf. cbn [inf_fetch2_go] in Hf. cbv zeta in Hf. rewrite Hle in Hf.
    injection Hf as Hh Hb. subst h b'. apply Z.leb_le in Hle.
    split; [exact Hle |]. left; split; [reflexivity | exact Hnn1].
  - apply Z.leb_gt in Hle.
    assert (Hinv : F2Inv t lst b) by (unfold F2Inv; split; [exact Hcb | right; lia]).
    destruct (fetch2_go_lt8 t rb lst Hpd Hroot H240 Hnn H0 _ b h b' Hinv Hf) as (Hlo & Hhi).
    split; [exact Hlo |]. right; exact Hhi.
Qed.

(** THE decode bound: post <= max (pre - 1) 7, for any entry bit count. *)
Lemma inf_decode_le : forall sub t rb b h b' nb, TblPD t rb -> SubGuardGen sub t rb ->
  inf_decode sub t rb b = DecOk h b' nb -> br_bits b' <= br_bits b - 1 \/ br_bits b' < 8.
Proof.
  intros sub t rb b h b' nb Hpd Hg Hd. unfold inf_decode in Hd.
  destruct (inf_fetch t rb b) as [h0 b0 | b0 |] eqn:Hf; try discriminate.
  destruct (fetch_root_le t rb b h0 b0 Hpd Hf) as ((i & Hi & Hti) & Hlo0 & Hc0).
  assert (Hw0 : 1 <= c_bits h0).
  { destruct Hpd as (_ & _ & Hw & _). specialize (Hw i Hi). rewrite Hti in Hw. lia. }
  destruct (sub h0) eqn:Hs.
  - destruct (inf_fetch2 t h0 b0) as [h1 b1 | b1 |] eqn:Hf2; try discriminate.
    injection Hd as Hh Hb Hn. subst b' nb.
    assert (Hs' : sub (t i) = true) by (rewrite Hti; exact Hs).
    destruct (Hg i Hi Hs') as (H240 & Hnn & H0). rewrite Hti in H240, Hnn, H0.
    destruct (fetch2_root_le t rb h0 b0 h1 b1 Hpd (ex_intro _ i (conj Hi Hti)) H240 Hnn H0 Hlo0 Hf2)
      as (Hlo1 & Hc1).
    rewrite !br_dropbits_bits. lia.
  - injection Hd as Hh Hb Hn. subst b' nb. rewrite br_dropbits_bits. lia.
Qed.

(** The shape the bit-count row [rm_bits14] needs: entry <= 14 gives post <= 13 (so <= 14). *)
Corollary inf_decode_le14 : forall sub t rb b h b' nb, TblPD t rb -> SubGuardGen sub t rb ->
  br_bits b <= 14 -> inf_decode sub t rb b = DecOk h b' nb -> br_bits b' <= 13.
Proof. intros sub t rb b h b' nb Hpd Hg Hb Hd. destruct (inf_decode_le sub t rb b h b' nb Hpd Hg Hd) as [Hx|Hx]; lia. Qed.

Corollary inf_decode_le14_ptr : forall sub t rb b h b' nb, TblPD t rb -> SubGuardPtr sub t rb ->
  br_bits b <= 14 -> inf_decode sub t rb b = DecOk h b' nb -> br_bits b' <= 14.
Proof. intros sub t rb b h b' nb Hpd Hg Hb Hd. pose proof (inf_decode_le14 sub t rb b h b' nb Hpd (subguard_ptr_gen _ _ _ Hg) Hb Hd); lia. Qed.
(* ===== a dist decode returns a leaf ===== *)
(** (A) root fetch: the entry is [t (br_bits_of rb bk)] for the reader [bk] of the successful trip *)
Lemma inf_fetch_go_entry_idx :
  forall f t nb b h b', inf_fetch_go f t nb b = FetchOk h b' ->
    exists bk, h = t (br_bits_of nb bk).
Proof.
  induction f as [|f IH]; intros t nb b h b' H; cbn [inf_fetch_go] in H; [discriminate|].
  destruct (Z.leb (c_bits (t (br_bits_of nb b))) (br_bits b)).
  - injection H as <- _. exists b. reflexivity.
  - destruct (br_pullbyte b) as [b1|]; [exact (IH _ _ _ _ _ H) | discriminate].
Qed.

(** (A) sub fetch: the entry is [t (c_val lst + shiftr (br_bits_of (c_bits lst + c_op lst) bk) (c_bits lst))] *)
Lemma inf_fetch2_go_entry_idx :
  forall f t lst b h b', inf_fetch2_go f t lst b = FetchOk h b' ->
    exists bk, h = t (c_val lst + Z.shiftr (br_bits_of (c_bits lst + c_op lst) bk) (c_bits lst)).
Proof.
  induction f as [|f IH]; intros t lst b h b' H; cbn [inf_fetch2_go] in H; [discriminate|].
  match type of H with
  | context[Z.leb ?a ?bb] => destruct (Z.leb a bb)
  end.
  - injection H as <- _. exists b. reflexivity.
  - destruct (br_pullbyte b) as [b1|]; [exact (IH _ _ _ _ _ H) | discriminate].
Qed.

(** the sub index lies inside the pointer's window [0, 2^op) *)
Lemma sub_index_range :
  forall cb op x, 0 <= cb -> 0 <= op -> 0 <= x < 2 ^ (cb + op) ->
    0 <= Z.shiftr x cb < 2 ^ op.
Proof.
  intros cb op x Hcb Hop Hx.
  rewrite Z.shiftr_div_pow2 by exact Hcb.
  assert (Hp : 0 < 2 ^ cb) by (apply Z.pow_pos_nonneg; lia).
  split.
  - apply Z.div_pos; lia.
  - apply Z.div_lt_upper_bound; [exact Hp|].
    rewrite <- Z.pow_add_r by lia. lia.
Qed.

(** (B) a successful dist decode returns a LEAF entry *)
Lemma inf_decode_dist_leaf240 :
  forall t rb b h b2 nb,
    0 <= rb ->
    (forall i, 0 <= c_bits (t i)) ->
    (forall i, 0 <= i < 2 ^ rb -> Z.land (c_op (t i)) 240 = 0 -> 0 < c_op (t i)) ->
    DistSubLeaf t rb ->
    inf_decode sub_dist t rb b = DecOk h b2 nb ->
    Z.land (c_op h) 240 <> 0.
Proof.
  intros t rb b h b2 nb Hrb Hbits Hptr Hds H.
  unfold inf_decode in H.
  destruct (inf_fetch t rb b) as [h0 b0|b0|] eqn:Ef; [|discriminate|discriminate].
  unfold inf_fetch in Ef.
  destruct (inf_fetch_go_entry_idx _ _ _ _ _ _ Ef) as (bk & Eh0).
  destruct (sub_dist h0) eqn:Es; cbv iota zeta in H.
  - (* level 2: h0 is a pointer, h is one of its sub-table entries *)
    destruct (inf_fetch2 t h0 b0) as [h1 b1|b1|] eqn:Ef2; cbv iota zeta in H; [|discriminate|discriminate].
    injection H as <- _ _.
    unfold inf_fetch2 in Ef2.
    destruct (inf_fetch2_go_entry_idx _ _ _ _ _ _ Ef2) as (bk2 & Eh1).
    unfold sub_dist in Es. apply Z.eqb_eq in Es.
    pose proof (bits_of_range rb bk Hrb) as Hi0.
    set (i0 := br_bits_of rb bk) in *.
    rewrite Eh0 in Es.
    pose proof (Hptr i0 Hi0 Es) as Hop.
    pose proof (Hbits i0) as Hcb.
    pose proof (bits_of_range (c_bits (t i0) + c_op (t i0)) bk2 ltac:(lia)) as Hx.
    pose proof (sub_index_range (c_bits (t i0)) (c_op (t i0)) _ Hcb ltac:(lia) Hx) as Hj.
    rewrite Eh1, Eh0.
    exact (Hds i0 Hi0 Es Hop _ Hj).
  - (* root leaf: sub_dist h0 = false is exactly land 240 <> 0 *)
    injection H as <- _ _.
    unfold sub_dist in Es. apply Z.eqb_neq in Es. exact Es.
Qed.

(** (C) the positive value: LeafPosT (rc_leafpos, shifted / distfix) at the decoded entry on the non-BAD branch *)
Lemma dist_val_pos :
  forall t rb b h b2 nb,
    LeafPosT t ->
    (forall i, 0 <= c_bits (t i)) ->
    inf_decode sub_dist t rb b = DecOk h b2 nb ->
    Z.land (c_op h) 240 <> 0 -> Z.land (c_op h) 64 = 0 ->
    1 <= c_val h.
Proof.
  intros t rb b h b2 nb HL Hbits H H240 H64.
  destruct (inf_decode_ok_facts _ _ _ _ _ _ _ Hbits H) as ((i & ->) & _).
  exact (HL i H240 H64).
Qed.

(** the DIST arm's supply, assembled: what pres_DIST hands to pres_DISTEXT's [1 <= u_offset] premise *)
Corollary dist_offset_pos :
  forall t rb b h b2 nb,
    0 <= rb ->
    LeafPosT t ->
    (forall i, 0 <= c_bits (t i)) ->
    (forall i, 0 <= i < 2 ^ rb -> Z.land (c_op (t i)) 240 = 0 -> 0 < c_op (t i)) ->
    DistSubLeaf t rb ->
    inf_decode sub_dist t rb b = DecOk h b2 nb ->
    Z.land (c_op h) 64 = 0 ->
    1 <= c_val h.
Proof.
  intros t rb b h b2 nb Hrb HL Hbits Hptr Hds H H64.
  exact (dist_val_pos t rb b h b2 nb HL Hbits H (inf_decode_dist_leaf240 t rb b h b2 nb Hrb Hbits Hptr Hds H) H64).
Qed.
(* ===== end of the copy ===== *)

(** [op & 0xf0 = 0] clears bits 4 and 6 — a pointer shape is never a leaf shape. *)
Lemma land240_16 : forall op, Z.land op 240 = 0 -> Z.land op 16 = 0.
Proof. intros op H. replace 16 with (Z.land 240 16) by reflexivity. rewrite Z.land_assoc, H. reflexivity. Qed.
Lemma land240_64 : forall op, Z.land op 240 = 0 -> Z.land op 64 = 0.
Proof. intros op H. replace 64 with (Z.land 240 64) by reflexivity. rewrite Z.land_assoc, H. reflexivity. Qed.

(** NEEDBITS(n) from ANY count: no pull keeps the count, a pull ends below n + 8. *)
Lemma inf_nb_go_le : forall f n b b', inf_nb_go f n b = NBOk b' ->
  br_bits b' = br_bits b \/ br_bits b' < n + 8.
Proof.
  induction f as [|f IH]; intros n b b' H; cbn [inf_nb_go] in H.
  - destruct (Z.ltb (br_bits b) n); [discriminate|]. injection H as <-. left; reflexivity.
  - destruct (Z.ltb (br_bits b) n) eqn:Hlt.
    + destruct (br_pullbyte b) as [b1|] eqn:Hp; [|discriminate].
      apply Z.ltb_lt in Hlt.
      destruct (br_pullbyte_step b b1 Hp) as (_ & _ & Hb1 & _).
      destruct (IH n b1 b' H) as [E|E]; right; lia.
    + injection H as <-. left; reflexivity.
Qed.
Lemma inf_nb_ok_le : forall n b b', inf_nb n b = NBOk b' -> br_bits b' = br_bits b \/ br_bits b' < n + 8.
Proof. intros n b b' H. exact (inf_nb_go_le _ _ _ _ H). Qed.

(** TblPD reads a table only at [0, 2^rb) and inside each pointer's window: transport along agreement there. *)
Lemma tblpd_ext : forall t t' rb,
  TblPD t rb ->
  (forall i, 0 <= i < 2 ^ rb -> t' i = t i) ->
  (forall i, 0 <= i < 2 ^ rb -> Z.land (c_op (t i)) 240 = 0 -> c_op (t i) <> 0 ->
     forall j, 0 <= j < 2 ^ c_op (t i) -> t' (c_val (t i) + j) = t (c_val (t i) + j)) ->
  TblPD t' rb.
Proof.
  intros t t' rb (Hrb & Hpd & Hw & Hsub) Hroot Hwin.
  split; [exact Hrb|]. split.
  - intros i j k Hi Hj Hk Hle Hm.
    rewrite (Hroot i Hi) in Hle. rewrite (Hroot i Hi), (Hroot j Hj).
    exact (Hpd i j k Hi Hj Hk Hle Hm).
  - split.
    + intros i Hi. rewrite (Hroot i Hi). exact (Hw i Hi).
    + intros i Hi H240 Hnz. rewrite (Hroot i Hi) in H240, Hnz. rewrite (Hroot i Hi).
      destruct (Hsub i Hi H240 Hnz) as (Hspd & Hsw).
      pose proof (Hwin i Hi H240 Hnz) as Hw'.
      split.
      * intros a b k Ha Hb Hk Hle Hm. cbv beta in Hle |- *.
        rewrite (Hw' a Ha) in Hle. rewrite (Hw' a Ha), (Hw' b Hb).
        exact (Hspd a b k Ha Hb Hk Hle Hm).
      * intros j Hj. cbv beta. rewrite (Hw' j Hj). exact (Hsw j Hj).
Qed.

(** The CODELENS loop keeps [bits <= 14] over a TblPD codes table: root fetch, NEEDBITS(bits + {2,3,7}), drops. *)
Lemma cl_step_bits14 : forall t nb tot s,
  TblPD t nb -> br_bits (cl_br s) <= 14 ->
  match cl_step t nb tot s with
  | ClCont s' | ClDone s' | ClBad s' _ => br_bits (cl_br s') <= 14
  | _ => True
  end.
Proof.
  intros t nb tot s Hpd Hb. unfold cl_step.
  destruct (Z.leb tot (cl_have s)); cbv beta iota; [exact Hb|].
  destruct (inf_fetch t nb (cl_br s)) as [h b|b|] eqn:Ef; cbv beta iota; [|exact I|exact I].
  destruct (fetch_root_le t nb (cl_br s) h b Hpd Ef) as ((i & Hi & Hti) & Hlo & Hc).
  assert (Hw : 1 <= c_bits h).
  { destruct Hpd as (_ & _ & Hw & _). specialize (Hw i Hi). rewrite Hti in Hw. lia. }
  destruct (Z.ltb (c_val h) 16).
  { cbn [cl_br]. rewrite br_dropbits_bits. lia. }
  destruct (inf_nb (if Z.eqb (c_val h) 16 then c_bits h + 2
                    else if Z.eqb (c_val h) 17 then c_bits h + 3
                    else c_bits h + 7) b) as [b'|b'] eqn:Enb; [|exact I].
  apply inf_nb_ok_le in Enb.
  (* the NEEDBITS count is at most c_bits h + 7, whichever repeat code fired *)
  assert (Hneed : (if Z.eqb (c_val h) 16 then c_bits h + 2
                   else if Z.eqb (c_val h) 17 then c_bits h + 3
                   else c_bits h + 7) <= c_bits h + 7)
    by (destruct (Z.eqb (c_val h) 16); [lia|]; destruct (Z.eqb (c_val h) 17); lia).
  assert (Hb' : br_bits b' <= 14 \/ br_bits b' < c_bits h + 15) by lia.
  clear Enb Hneed.
  cbv zeta.
  destruct (Z.eqb (c_val h) 16); cbv beta iota.
  { destruct (Z.eqb (cl_have s) 0); cbv beta iota; [cbn [cl_br]; rewrite br_dropbits_bits; lia|].
    destruct (Z.ltb tot (cl_have s + (3 + br_bits_of 2 (br_dropbits (c_bits h) b'))));
      cbv beta iota; cbn [cl_br]; rewrite !br_dropbits_bits; lia. }
  destruct (Z.eqb (c_val h) 17); cbv beta iota.
  { destruct (Z.ltb tot (cl_have s + (3 + br_bits_of 3 (br_dropbits (c_bits h) b'))));
      cbv beta iota; cbn [cl_br]; rewrite !br_dropbits_bits; lia. }
  destruct (Z.ltb tot (cl_have s + (11 + br_bits_of 7 (br_dropbits (c_bits h) b'))));
    cbv beta iota; cbn [cl_br]; rewrite !br_dropbits_bits; lia.
Qed.

Lemma cl_loop_bits14 : forall m t nb tot s r,
  TblPD t nb -> br_bits (cl_br s) <= 14 ->
  cl_loop m t nb tot s = Some r ->
  match r with
  | ClDone s' | ClBad s' _ => br_bits (cl_br s') <= 14
  | _ => True
  end.
Proof.
  induction m as [|m IH]; intros t nb tot s r Hpd Hb H; [cbn [cl_loop] in H; discriminate|].
  rewrite cl_loop_S in H.
  pose proof (cl_step_bits14 t nb tot s Hpd Hb) as HS.
  destruct (cl_step t nb tot s) as [s1|s1|s1 m1|s1|] eqn:ES.
  - exact (IH t nb tot s1 r Hpd HS H).
  - injection H as H; subst r. exact HS.
  - injection H as H; subst r. exact HS.
  - injection H as H; subst r. exact I.
  - injection H as H; subst r. exact I.
Qed.

Corollary codelens_exit_bits14 : forall m t nb tot s s',
  TblPD t nb -> br_bits (cl_br s) <= 14 -> cl_loop m t nb tot s = Some (ClDone s') -> br_bits (cl_br s') <= 14.
Proof. intros m t nb tot s s' Hpd Hb H. exact (cl_loop_bits14 m t nb tot s (ClDone s') Hpd Hb H). Qed.

(** The LENLENS loop keeps [bits <= 14] (NEEDBITS(3) + DROPBITS(3) per code length). *)
Lemma ll_go_bits14 : forall f ncode have lens b,
  br_bits b <= 14 ->
  match ll_go f ncode have lens b with
  | LlOk _ _ b' => br_bits b' <= 14
  | LlLeave _ _ _ => True
  end.
Proof.
  induction f as [|f IH]; intros ncode have lens b Hb; cbn [ll_go]; [exact Hb|].
  destruct (Z.ltb have ncode); [|exact Hb].
  destruct (inf_nb 3 b) as [b'|b'] eqn:Enb; [|exact I].
  apply inf_nb_ok_le in Enb.
  apply IH. rewrite br_dropbits_bits. lia.
Qed.

(** The installed CODES view (LENLENS: [codes_wb cs 0 (o_tbl o)] read at offset 0) inherits the build's TblPD;
    the window indices are nonnegative by the installed array's own [amb_ok]. *)
Lemma tblpd_codes_wb0 : forall cs o rb,
  TblPD (o_tbl o) rb ->
  amb_ok (codes_wb cs 0 (o_tbl o)) ->
  TblPD (fun i => codes_wb cs 0 (o_tbl o) (0 + i)) rb.
Proof.
  intros cs o rb Hpd Hamb.
  apply (tblpd_ext (o_tbl o) _ rb Hpd).
  - intros i Hi. cbv beta. unfold codes_wb.
    destruct (Z.leb 0 (0 + i)) eqn:E; [replace (0 + i - 0) with i by lia; reflexivity | apply Z.leb_gt in E; lia].
  - intros i Hi H240 Hnz j Hj. cbv beta.
    assert (Hv : 0 <= c_val (o_tbl o i)).
    { destruct (Hamb (0 + i)) as (_ & Hv & _). unfold codes_wb in Hv.
      destruct (Z.leb 0 (0 + i)) eqn:E; cbv beta iota in Hv; [|apply Z.leb_gt in E; lia].
      replace (0 + i - 0) with i in Hv by lia. lia. }
    unfold codes_wb.
    destruct (Z.leb 0 (0 + (c_val (o_tbl o i) + j))) eqn:E;
      [replace (0 + (c_val (o_tbl o i) + j) - 0) with (c_val (o_tbl o i) + j) by lia; reflexivity
      | apply Z.leb_gt in E; lia].
Qed.

(** The two installed dynamic tables (CODELENS's [db_installed] view) carry TblPD: [it_tblpd_wf] on each build, transported
    through [codes_wb] by [it_covers_all]'s RootEntry (pointer windows sit inside the used extent; leaves are never pointers). *)
Lemma tblpd_installed_len : forall d q', db_ok d -> db_installed d q' ->
  TblPD (tbl_of (q_st q') (t_lencode (s_tab (q_st q')))) (t_lenbits (s_tab (q_st q'))).
Proof.
  intros d q' Hok Hin.
  pose proof Hok as (Hamb & Hwf1 & Hm1 & Hr1 & _).
  destruct (ItGSubCover.it_covers_all CT_LENS (db_lens d) (db_nlen d) 9 _ (db_o1 d)
              (or_introl eq_refl) Hwf1 Hm1 Hr1) as (Hcov & Hroot & _).
  pose proof Hwf1 as (Hc0 & Hlens & Hroot0 & Hty).
  assert (Hpd : TblPD (o_tbl (db_o1 d)) (o_bits (db_o1 d))).
  { apply (it_tblpd_wf CT_LENS (db_lens d) (db_nlen d) 9 (fun i => db_cs d (0 + i)) (db_o1 d));
      [lia | | lia | exact Hty | exact Hm1 | exact Hr1].
    intros i Hi. specialize (Hlens i Hi). unfold MAXBITS in Hlens. lia. }
  destruct Hin as (Hlc & Hlb & _ & _ & Hcs).
  rewrite Hlc, Hlb. unfold tbl_of. rewrite Hcs.
  apply (tblpd_ext (o_tbl (db_o1 d)) _ (o_bits (db_o1 d)) Hpd).
  - intros i Hi. cbv beta. unfold codes_wb.
    destruct (Z.leb (0 + o_used (db_o1 d)) (0 + i)) eqn:E1; [apply Z.leb_le in E1; lia|].
    destruct (Z.leb 0 (0 + i)) eqn:E2; [replace (0 + i - 0) with i by lia; reflexivity | apply Z.leb_gt in E2; lia].
  - intros i Hi H240 Hnz j Hj. cbv beta.
    destruct (Hroot i Hi) as [(Hleaf & _) | (_ & Hop & Hv & _ & Hvu)].
    + exfalso. destruct Hleaf as ([H0|[H16|H64]] & _);
        [exact (Hnz H0) | exact (H16 (land240_16 _ H240)) | exact (H64 (land240_64 _ H240))].
    + unfold codes_wb.
      destruct (Z.leb (0 + o_used (db_o1 d)) (0 + (c_val (o_tbl (db_o1 d) i) + j))) eqn:E1; [apply Z.leb_le in E1; lia|].
      destruct (Z.leb 0 (0 + (c_val (o_tbl (db_o1 d) i) + j))) eqn:E2;
        [replace (0 + (c_val (o_tbl (db_o1 d) i) + j) - 0) with (c_val (o_tbl (db_o1 d) i) + j) by lia; reflexivity
        | apply Z.leb_gt in E2; lia].
Qed.

Lemma tblpd_installed_dist : forall d q', db_ok d -> db_installed d q' ->
  TblPD (tbl_of (q_st q') (t_distcode (s_tab (q_st q')))) (t_distbits (s_tab (q_st q'))).
Proof.
  intros d q' Hok Hin.
  pose proof Hok as (Hamb & Hwf1 & Hm1 & Hr1 & Hwf2 & Hm2 & Hr2).
  destruct (ItGSubCover.it_covers_all CT_DISTS _ (db_ndist d) 6 _ (db_o2 d)
              (or_intror eq_refl) Hwf2 Hm2 Hr2) as (Hcov & Hroot & _).
  pose proof Hwf2 as (Hc0 & Hlens & Hroot0 & Hty).
  assert (Hpd : TblPD (o_tbl (db_o2 d)) (o_bits (db_o2 d))).
  { apply (it_tblpd_wf CT_DISTS (fun i => db_lens d (i + db_nlen d)) (db_ndist d) 6
             (fun i => codes_wb (db_cs d) 0 (o_tbl (db_o1 d)) ((0 + o_used (db_o1 d)) + i)) (db_o2 d));
      [lia | | lia | exact Hty | exact Hm2 | exact Hr2].
    intros i Hi. specialize (Hlens i Hi). unfold MAXBITS in Hlens. lia. }
  destruct Hin as (_ & _ & Hdc & Hdb & Hcs).
  rewrite Hdc, Hdb. unfold tbl_of. rewrite Hcs.
  apply (tblpd_ext (o_tbl (db_o2 d)) _ (o_bits (db_o2 d)) Hpd).
  - intros i Hi. cbv beta. unfold codes_wb.
    destruct (Z.leb (0 + o_used (db_o1 d)) (0 + o_used (db_o1 d) + i)) eqn:E1;
      [replace (0 + o_used (db_o1 d) + i - (0 + o_used (db_o1 d))) with i by lia; reflexivity
      | apply Z.leb_gt in E1; lia].
  - intros i Hi H240 Hnz j Hj. cbv beta.
    destruct (Hroot i Hi) as [(Hleaf & _) | (_ & Hop & Hv & _ & Hvu)].
    + exfalso. destruct Hleaf as ([H0|[H16|H64]] & _);
        [exact (Hnz H0) | exact (H16 (land240_16 _ H240)) | exact (H64 (land240_64 _ H240))].
    + unfold codes_wb.
      destruct (Z.leb (0 + o_used (db_o1 d)) (0 + o_used (db_o1 d) + (c_val (o_tbl (db_o2 d) i) + j))) eqn:E1;
        [replace (0 + o_used (db_o1 d) + (c_val (o_tbl (db_o2 d) i) + j) - (0 + o_used (db_o1 d)))
           with (c_val (o_tbl (db_o2 d) i) + j) by lia; reflexivity
        | apply Z.leb_gt in E1; lia].
Qed.

(* ==========================================================================
   Support for the decode-site width facts: the TblWid sources and the CODES root bound.
   ========================================================================== *)

(** [TblWid] reads [t] only at the root window and inside each pointer's window (same footprint as [tblpd_ext]). *)
Lemma tblwid_ext : forall t t' rb,
  TblWid t rb ->
  (forall i, 0 <= i < 2 ^ rb -> t' i = t i) ->
  (forall i, 0 <= i < 2 ^ rb -> Z.land (c_op (t i)) 240 = 0 -> c_op (t i) <> 0 ->
     forall j, 0 <= j < 2 ^ c_op (t i) -> t' (c_val (t i) + j) = t (c_val (t i) + j)) ->
  TblWid t' rb.
Proof.
  intros t t' rb Hw E1 E2 i Hi H240 Hnz.
  rewrite (E1 i Hi) in H240, Hnz |- *.
  destruct (Hw i Hi H240 Hnz) as (Hpos & Hs).
  split; [exact Hpos|]. intros j Hj. rewrite (E2 i Hi H240 Hnz j Hj). exact (Hs j Hj).
Qed.

(** the it_covers_all shape gives TblWid directly: a root pointer has width [root] and a positive [op], and every entry of its
    window is a SubEntry of width <= 15 - root. *)
Lemma tblwid_of_cover : forall ty o,
  2 ^ o_bits o <= o_used o ->
  (forall j, 0 <= j < 2 ^ o_bits o -> ItGSubCover.RootEntry ty (o_bits o) (o_used o) (o_tbl o j)) ->
  (forall i, 2 ^ o_bits o <= i < o_used o -> ItGSubCover.SubEntry ty (o_bits o) (o_tbl o i)) ->
  TblWid (o_tbl o) (o_bits o).
Proof.
  intros ty o Hcov Hroot Hsub i Hi H240 Hnz.
  destruct (Hroot i Hi) as [(Hleaf & _) | (Hb & Hop & Hv & Hlo & Hhi)].
  - exfalso. destruct Hleaf as ([H0|[H16|H64]] & _);
      [exact (Hnz H0) | exact (H16 (land240_16 _ H240)) | exact (H64 (land240_64 _ H240))].
  - split; [lia|]. intros j Hj.
    destruct (Hsub (c_val (o_tbl o i) + j) ltac:(lia)) as (_ & Hsb).
    lia.
Qed.

(** the dist table's root entries are never [op = 0] ([LeafShape]: [ty = CT_DISTS -> c_op e <> 0]; a pointer has [1 <= c_op]). *)
Lemma dist_root_nz_of_cover : forall o,
  (forall j, 0 <= j < 2 ^ o_bits o -> ItGSubCover.RootEntry CT_DISTS (o_bits o) (o_used o) (o_tbl o j)) ->
  forall i, 0 <= i < 2 ^ o_bits o -> c_op (o_tbl o i) <> 0.
Proof.
  intros o Hroot i Hi.
  destruct (Hroot i Hi) as [((_ & Hd & _) & _) | (_ & Hop & _)]; [exact (Hd eq_refl) | lia].
Qed.

(** The installed dynamic pair carries [TblWidSide] (established at the CODELENS install). *)
Lemma tblwid_installed : forall d q', db_ok d -> db_installed d q' -> TblWidSide q'.
Proof.
  intros d q' Hok Hin.
  pose proof Hok as (Hamb & Hwf1 & Hm1 & Hr1 & Hwf2 & Hm2 & Hr2).
  destruct (ItGSubCover.it_covers_all CT_LENS (db_lens d) (db_nlen d) 9 _ (db_o1 d)
              (or_introl eq_refl) Hwf1 Hm1 Hr1) as (Hcov1 & Hroot1 & Hsub1).
  destruct (ItGSubCover.it_covers_all CT_DISTS _ (db_ndist d) 6 _ (db_o2 d)
              (or_intror eq_refl) Hwf2 Hm2 Hr2) as (Hcov2 & Hroot2 & Hsub2).
  pose proof (tblwid_of_cover CT_LENS (db_o1 d) Hcov1 Hroot1 Hsub1) as Hw1.
  pose proof (tblwid_of_cover CT_DISTS (db_o2 d) Hcov2 Hroot2 Hsub2) as Hw2.
  pose proof (dist_root_nz_of_cover (db_o2 d) Hroot2) as Hnz2.
  destruct Hin as (Hlc & Hlb & Hdc & Hdb & Hcs).
  unfold TblWidSide. rewrite Hlc, Hlb, Hdc, Hdb. unfold tbl_of. rewrite Hcs.
  (* the two view equations, as in tblpd_installed_len/dist *)
  assert (V1 : forall i, 0 <= i < o_used (db_o1 d) ->
            codes_wb (codes_wb (db_cs d) 0 (o_tbl (db_o1 d))) (0 + o_used (db_o1 d)) (o_tbl (db_o2 d)) (0 + i)
            = o_tbl (db_o1 d) i).
  { intros i Hi. unfold codes_wb.
    destruct (Z.leb (0 + o_used (db_o1 d)) (0 + i)) eqn:E1; [apply Z.leb_le in E1; lia|].
    destruct (Z.leb 0 (0 + i)) eqn:E2; [replace (0 + i - 0) with i by lia; reflexivity | apply Z.leb_gt in E2; lia]. }
  assert (V2 : forall i, 0 <= i ->
            codes_wb (codes_wb (db_cs d) 0 (o_tbl (db_o1 d))) (0 + o_used (db_o1 d)) (o_tbl (db_o2 d))
              (0 + o_used (db_o1 d) + i)
            = o_tbl (db_o2 d) i).
  { intros i Hi. unfold codes_wb.
    destruct (Z.leb (0 + o_used (db_o1 d)) (0 + o_used (db_o1 d) + i)) eqn:E1;
      [replace (0 + o_used (db_o1 d) + i - (0 + o_used (db_o1 d))) with i by lia; reflexivity
      | apply Z.leb_gt in E1; lia]. }
  split; [|split].
  - apply (tblwid_ext (o_tbl (db_o1 d)) _ (o_bits (db_o1 d)) Hw1).
    + intros i Hi. cbv beta. apply V1. lia.
    + intros i Hi H240 Hnz j Hj. cbv beta.
      destruct (Hroot1 i Hi) as [(Hleaf & _) | (_ & Hop & Hv & Hlo & Hhi)].
      * exfalso. destruct Hleaf as ([H0|[H16|H64]] & _);
          [exact (Hnz H0) | exact (H16 (land240_16 _ H240)) | exact (H64 (land240_64 _ H240))].
      * apply V1. lia.
  - apply (tblwid_ext (o_tbl (db_o2 d)) _ (o_bits (db_o2 d)) Hw2).
    + intros i Hi. cbv beta. apply V2. lia.
    + intros i Hi H240 Hnz j Hj. cbv beta.
      destruct (Hroot2 i Hi) as [(Hleaf & _) | (_ & Hop & Hv & Hlo & Hhi)].
      * exfalso. destruct Hleaf as ([H0|[H16|H64]] & _);
          [exact (Hnz H0) | exact (H16 (land240_16 _ H240)) | exact (H64 (land240_64 _ H240))].
      * apply V2. lia.
  - intros i Hi. cbv beta. rewrite V2 by lia. exact (Hnz2 i Hi).
Qed.

(** TYPEDO's fixed tables: no entry has [0 < op < 16] (a level-2 pointer), so [TblWid] is vacuous; every distfix root entry has
    [op <> 0].  Decided by evaluation over the finite root windows (the leaf's [cbt_zseq] enumerator). *)
Definition nowid_b (t : ztbl) (rb : Z) : bool :=
  forallb (fun i => negb (Z.eqb (Z.land (c_op (t i)) 240) 0) || Z.eqb (c_op (t i)) 0) (cbt_zseq (2 ^ rb)).
Definition opnz_b (t : ztbl) (rb : Z) : bool :=
  forallb (fun i => negb (Z.eqb (c_op (t i)) 0)) (cbt_zseq (2 ^ rb)).
Lemma nowid_sound : forall t rb, nowid_b t rb = true -> TblWid t rb.
Proof.
  intros t rb H i Hi H240 Hnz.
  pose proof (proj1 (forallb_forall _ _) H i (cbt_zseq_in _ _ Hi)) as Hb. cbv beta in Hb.
  apply Bool.orb_true_iff in Hb. destruct Hb as [Hb|Hb].
  - apply Bool.negb_true_iff in Hb. apply Z.eqb_neq in Hb. contradiction.
  - apply Z.eqb_eq in Hb. contradiction.
Qed.
Lemma opnz_sound : forall t rb, opnz_b t rb = true -> forall i, 0 <= i < 2 ^ rb -> c_op (t i) <> 0.
Proof.
  intros t rb H i Hi.
  pose proof (proj1 (forallb_forall _ _) H i (cbt_zseq_in _ _ Hi)) as Hb. cbv beta in Hb.
  apply Bool.negb_true_iff in Hb. apply Z.eqb_neq in Hb. exact Hb.
Qed.
Lemma fix_tblwid : TblWid lenfix 9 /\ TblWid distfix 5 /\ (forall i, 0 <= i < 2 ^ 5 -> c_op (distfix i) <> 0).
Proof.
  split; [|split].
  - apply nowid_sound. vm_compute. reflexivity.
  - apply nowid_sound. vm_compute. reflexivity.
  - apply opnz_sound. vm_compute. reflexivity.
Qed.

(** ** [DistSubLeaf] — view transport, the cover shape, the CODELENS install, the fixed table *)

(** the contrapositives of [land240_16] / [land240_64] *)
Lemma land16_240 : forall op, Z.land op 16 <> 0 -> Z.land op 240 <> 0.
Proof. intros op H16 H240. exact (H16 (land240_16 op H240)). Qed.
Lemma land64_240 : forall op, Z.land op 64 <> 0 -> Z.land op 240 <> 0.
Proof. intros op H64 H240. exact (H64 (land240_64 op H240)). Qed.

(** the row reads the root window and every pointer's sub-window: agreement there transfers it (the [tblwid_ext] shape) *)
Lemma dsub_ext : forall t t' rb,
  DistSubLeaf t rb ->
  (forall i, 0 <= i < 2 ^ rb -> t' i = t i) ->
  (forall i, 0 <= i < 2 ^ rb -> Z.land (c_op (t i)) 240 = 0 -> c_op (t i) <> 0 ->
     forall j, 0 <= j < 2 ^ c_op (t i) -> t' (c_val (t i) + j) = t (c_val (t i) + j)) ->
  DistSubLeaf t' rb.
Proof.
  intros t t' rb Hd E1 E2 i Hi H240 Hpos.
  rewrite (E1 i Hi) in H240, Hpos |- *.
  intros j Hj. rewrite (E2 i Hi H240 ltac:(lia) j Hj). exact (Hd i Hi H240 Hpos j Hj).
Qed.

(** the it_covers_all shape gives [DistSubLeaf] for the DIST table: a pointer-shaped root entry is a [RootPtr] (its [RootLeaf]
    alternative contradicts [land 240 = 0]), its window [c_val, c_val + 2^op) lies in [2^root, used), and every entry there is a
    [SubEntry] whose [LeafShape] conj 1-2 for CT_DISTS exclude [op = 0], leaving [land 16 <> 0] or [land 64 <> 0] — a leaf. *)
Lemma dsub_of_cover : forall o,
  2 ^ o_bits o <= o_used o ->
  (forall j, 0 <= j < 2 ^ o_bits o -> ItGSubCover.RootEntry CT_DISTS (o_bits o) (o_used o) (o_tbl o j)) ->
  (forall i, 2 ^ o_bits o <= i < o_used o -> ItGSubCover.SubEntry CT_DISTS (o_bits o) (o_tbl o i)) ->
  DistSubLeaf (o_tbl o) (o_bits o).
Proof.
  intros o Hcov Hroot Hsub i Hi H240 Hpos j Hj.
  destruct (Hroot i Hi) as [(Hleaf & _) | (Hb & Hop & Hv & Hlo & Hhi)].
  - exfalso. destruct Hleaf as ([H0|[H16|H64]] & _);
      [lia | exact (H16 (land240_16 _ H240)) | exact (H64 (land240_64 _ H240))].
  - destruct (Hsub (c_val (o_tbl o i) + j) ltac:(lia)) as (Hls & _).
    destruct Hls as ([H0|[H16|H64]] & Hnz & _).
    + exfalso. exact (Hnz eq_refl H0).
    + exact (land16_240 _ H16).
    + exact (land64_240 _ H64).
Qed.

(** The installed dynamic pair carries [DistSubSide] (the CODELENS install; the same it_covers_all instance [tblwid_installed] uses). *)
Lemma dsub_installed : forall d q', db_ok d -> db_installed d q' -> DistSubSide q'.
Proof.
  intros d q' Hok Hin.
  pose proof Hok as (Hamb & Hwf1 & Hm1 & Hr1 & Hwf2 & Hm2 & Hr2).
  destruct (ItGSubCover.it_covers_all CT_DISTS _ (db_ndist d) 6 _ (db_o2 d)
              (or_intror eq_refl) Hwf2 Hm2 Hr2) as (Hcov2 & Hroot2 & Hsub2).
  pose proof (dsub_of_cover (db_o2 d) Hcov2 Hroot2 Hsub2) as Hd2.
  destruct Hin as (Hlc & Hlb & Hdc & Hdb & Hcs).
  unfold DistSubSide. rewrite Hdc, Hdb. unfold tbl_of. rewrite Hcs.
  assert (V2 : forall i, 0 <= i ->
            codes_wb (codes_wb (db_cs d) 0 (o_tbl (db_o1 d))) (0 + o_used (db_o1 d)) (o_tbl (db_o2 d))
              (0 + o_used (db_o1 d) + i)
            = o_tbl (db_o2 d) i).
  { intros i Hi. unfold codes_wb.
    destruct (Z.leb (0 + o_used (db_o1 d)) (0 + o_used (db_o1 d) + i)) eqn:E1;
      [replace (0 + o_used (db_o1 d) + i - (0 + o_used (db_o1 d))) with i by lia; reflexivity
      | apply Z.leb_gt in E1; lia]. }
  apply (dsub_ext (o_tbl (db_o2 d)) _ (o_bits (db_o2 d)) Hd2).
  - intros i Hi. cbv beta. apply V2. lia.
  - intros i Hi H240 Hnz j Hj. cbv beta.
    destruct (Hroot2 i Hi) as [(Hleaf & _) | (_ & Hop & Hv & Hlo & Hhi)].
    + exfalso. destruct Hleaf as ([H0|[H16|H64]] & _);
        [exact (Hnz H0) | exact (H16 (land240_16 _ H240)) | exact (H64 (land240_64 _ H240))].
    + apply V2. lia.
Qed.

(** TYPEDO's fixed dist table has no pointer entries, so [DistSubLeaf distfix 5] is vacuous — decided by computation. *)
Lemma distfix_no_ptr : forall i, 0 <= i < 2 ^ 5 -> Z.land (c_op (distfix i)) 240 = 0 -> 0 < c_op (distfix i) -> False.
Proof.
  intros i Hi H240 Hop.
  assert (Hb : forallb (fun k => orb (negb (Z.eqb (Z.land (c_op (distfix (Z.of_nat k))) 240) 0)) (Z.leb (c_op (distfix (Z.of_nat k))) 0))
                       (seq 0 32) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Hb.
  specialize (Hb (Z.to_nat i) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in Hb by lia.
  rewrite H240 in Hb. cbn in Hb.
  apply Z.leb_le in Hb. lia.
Qed.
Corollary fix_dsub : DistSubLeaf distfix 5.
Proof. intros i Hi H240 Hop. exfalso. exact (distfix_no_ptr i Hi H240 Hop). Qed.

(** The build-side root fact: [inflate_table]'s root is [min root0 (max code length)] raised to the min code length, so with
    every length <= 7 and root0 = 7 the accepted CODES build has [o_bits <= 7]. *)
Lemma it_count_zero_above : forall n i lens cnt l,
  (forall k, 0 <= k < Z.of_nat n -> lens (i + k) < l) -> cnt l = 0 ->
  it_count n i lens cnt l = 0.
Proof.
  induction n as [|n IH]; intros i lens cnt l Hl Hc; cbn [it_count]; [exact Hc|].
  apply IH.
  - intros k Hk. replace (i + 1 + k) with (i + (k + 1)) by lia. apply Hl. rewrite Nat2Z.inj_succ in *. lia.
  - unfold zset. pose proof (Hl 0 ltac:(rewrite Nat2Z.inj_succ; lia)) as H0. replace (i + 0) with i in H0 by lia.
    destruct (Z.eqb_spec l (lens i)) as [E|E]; [lia | exact Hc].
Qed.

Lemma it_pre_root_le7 : forall ty lens codes root0 t0 c st,
  0 <= codes -> 1 <= root0 <= 7 ->
  (forall i, 0 <= i < codes -> lens i <= 7) ->
  it_pre ty lens codes root0 t0 = PreGo c st ->
  x_root c <= 7.
Proof.
  ltac2:(KReplay.run1 (kr_t_StepReach ()) [] "p%1p%2p%3p%4p%5p'2g00Q]S10Q10Q10i201xpB1120Q10Q10g01VJg04TNS11g04UmS12g00?5S13g00?QS14f4O2g00ALS15Q13g00C`S16g00EHS17O1f4O2Q13f4Q16g00DcS18Q18Q17O1O1S19O1S1:O2S1;O2Q10Q15Q13Q14f0O2S1<g00AgS1=f0f7O2O2Q13f9f1O1Q1:O2pB1000i211ipB1121g002mS1>g04WKS1?g04Xjf9f8f7f6f5O5g04ZHS1@f4f3O2O3g04[gg01D2S1Af8O1Q14f9g04]GS1BO4g02FCS1Cg04^`S1Dg01CSS1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1Eg02PIS1FO1O1S1GO1S1HO1S1IO1O1O1O1O1O1O1O1O1O1S1JO1S1Kg02g7S1Lf0O3Q10g04`BQ1KQ1Lf1O3g02hVS1MQ1>Q10Q1DQ1KQ1Lf1O3S1NQ14O3Q15Q15Q1=g02UNS1OQ1Lg04alS1PQ1KO1S1QO2S1RQ1NO2Q13Q1NQ1LO2O2g04bLS1SQ1>Q10f1Q1NO1Q14O3O1O2O2Q1MQ1>Q10Q1DQ1KQ1Lf2O3S1TQ14O3Q15Q15Q1=Q1RQ1TO2Q13Q1TQ1LO2O2Q1SQ1>Q10f2Q1TO1Q14O3O1O2Q13f2Q1:O2f0Q1>Q10Q1DQ1KQ1Lf3O3S1UQ14O3g015LS1VQ10Q1DQ1KQ1Lf4O3S1WO2Q1>Q10f3Q1WO3S1XeQ1XQ10g00i5S1Yg00iUS1ZO1g00jAS1[Q1ZO1g00jaS1\Q10f1O2S1]g00k?S1^Q10O1g00k]S1_g00lAS1`Q10O1g00llS1ag00mKS1bQ1bg00mkS1cg00noS1dQ1`Q10O1Q1aQ1bQ1bQ1cg00oSS1eQ10g011HS1fQ10Q17O2S1gg04I<S1hg010>S1iQ10Q14O2S1jO4g011kS1kO7g012oS1lQ1bO1Q1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q1gg013QS1mQ1iQ10Q1:O2S1nO4Q1kO7S1oO8g0148Q1`Q10O1Q1cO2S1pg014Zf0f2Q1Vg015fS1qg016FS1rO2Q1>Q1qg016ff0f2O2Q1rO3dg017RQ10Q14f1O3O4S1si224__ffpB2122i238__varmappB2123i245__witpB2124i254__x1pB0125Q10Q1>Q10f0Q14O3Q13f1Q1:O2S1tpB1000pB1125f0f5f2O2i267__arithpB2126i276heq_mxpB2127i282HzpB0128f0O1Q15Q15Q1=Q1RQ1UO2Q13Q1UQ1LO2O2Q1SQ1>Q10f3Q1UO1Q14O3O1O2Q15Q15Q1=Q1RQ1WO2Q13Q1WQ1LO2O2Q1SQ1>Q10f4Q1WO1Q14O3O1Q1;f0Q15Q1=Q1RQ1DQ1KQ1Lf6O3S1uO2Q13Q1uQ1LO2O2Q1SQ1>Q10f7Q1DQ1KQ1Lf7O3O1Q14O3O1g04bef7Q1:O2Q1MQ13f7Q1:O2Q1=Q1:f7O2O2Q1MQ13f8Q1:O2Q1=Q1:f8O2Q13f9Q1:O2S1vf0Q1vf0i293HlepB0129f0O1Q1=Q1:f9O2g02DES1wQ13f:Q1:O2f3g04cJQ1AfDO1Q14fEQ1Bf:Q10Q15Q1<Q1=f0Q1PQ1AfEO1O1O2O2g04e6S1xQ10Q1PQ1AfFO1O1Q10Q15Q13Q14f2O2S1yQ1=f2f0O2O2i2:1zpB012:f0fFg04eRfFQ1VQ10Q1DQ1KQ1Lf=O3S1zO2Q1>Q10f<Q1zO3S1{eQ1{g04f0S1|Q15Q1yQ1=f2Q1PQ1AfGO1O1S1}O2S1~O2Q15Q1yQ1=f2g04fWS20Q14fGO2O2O2S21g04g4S22Q1yQ1~Q1yQ1=f2Q10f0pB0120Q10Q20Q14f0O2pB0120S23fGO1S24O1S25O2g04g]Q1yQ1yQ1Vp-0Q1yO2Q1>p-0Q1yQ1yO3eO3g04hCS26Q10Q10Q1=Q10f0pB0120Q1=Q10Q10g04hhS27Q1=f1f0O2O1i2;1ypB012;pB0120S28f2f2Q1VQ10f2O2Q1}Q25g04iFS29g04ikS2:Q10Q10Q10Q1PQ1PQ10f0pB0120Q10f0pB0120Q2:Q1VQ10Q1Pf0O1O2pB0120S2;Q1AfGO1Q24Q29Q10Q2:Q10Q10Q1AQ10f0pB0120Q1PQ23g04jJfGfGQ1VQ10fGO2O<O<O<O6f1O4Q21Q1|Q15Q1=Q1Rf>O2S2<Q13f>Q1LO2S2=O2Q15Q1=Q1OQ1LQ16Q18Q19O1S2>O1S2?O2S2@f>O2Q2=O2S2AQ22Q2<Q2=Q1=Q1OQ1LQ10f0pB0120Q2?O1S2BO2S2Cf>O2Q2=Q26Q10Q10Q1=Q10f0pB0120Q1=Q28Q1RQ2Cg04k7Q10Q10Q10Q10Q10Q10Q1OQ10f0pB0120Q10f0pB0120Q10f0pB0120Q1OQ10Q10Q1VQ10g04k]Q10Q10g04l@Q1Of1f0O2O4O2i2<1mpB012<i2=1npB012=Q1LQ1LQ1VQ10Q1LO2Q1QQ2BQ29Q2:Q10Q10Q10Q1PQ1PQ10f0pB0120Q10f0pB0120Q2;Q1KQ2?Q1VQ10Q2?O2O<OBS2Df>f>Q1VQ10f>O2O<Q27Q2=O1O6f8O4S2EQ2Ag04ldS2FQ14fIO2Q1MQ15Q1=Q14fIO2Q1>Q10Q20Q14fIO2S2GfIO3O2Q15Q13fIQ14O2Q1>Q10Q2GQ14O3O2O2Q20Q14fJO2Q10Q10Q1YQ1ZO1Q1[Q1ZO1Q1]Q1^Q10O1Q1_Q1`Q10O1Q1aQ1bQ1bQ1cQ1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q1jQ1mQ1gO4Q1kO7S2HQ1lQ1bO1Q2HO8Q1pQ1spB2122pB2123pB2124pB0125Q10Q1<Q13Q14f1O2S2IpB1000pB1125f0fLfGO2pB2126i2>2z1pB212>i2?2H1pB212?i2@5Hrng0pB212@i2A3Hk0pB212ApB2127O2O6Q15Q2IQ1=f1fFO2O2f@g00\FS2JQ14f2O2S2KQ1VQ10Q1DQ1KQ1Lf>O3S2LO2Q1>Q10f=Q2LO3S2MeQ2MQ2EQ2AQ10Q10Q1YQ1ZO1Q1[Q1ZO1g02RiS2NQ10Q1\Q10f2O2S2Of1g02SGS2PQ10O1O4S2QQ1^Q10O1Q1_Q1`Q10O1Q1aQ1bQ1bQ1cg00nKS2RQ1`Q10O1Q1aQ1bQ1bQ1cQ2HQ1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q1gg010aS2SQ1fQ10g00D>S2TQ17O1O2S2UO4Q1kO7S2VO7Q1lQ1bO1Q2RQ1`Q10O1Q1aQ1bQ1bQ1cQ1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q1jQ1mg02SeQ10Q1jQ1gO3S2WO4Q1kO7Q1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q2WQ2SQ2UO4Q1kO7O7O8Q1pQ1spB2122pB2123pB2124pB0125i2B4__x2pB012BQ10Q10Q15Q1<Q1=f0f1O2O2Q15Q13Q14Q2JQ14f1O2S2XO2Q1=Q2Xf2O2O2pB1000pB1125pB112Bf0fJf5f3O3pB2126pB212@pB2127O2Q13fHQ2KO1Q1:O2Q1VQ10Q1DQ1KQ1Lf?O3S2YO2Q1>Q10f>Q2YO3S2ZeQ2ZQ1|Q15Q1=Q1Rf?O2S2[Q13f?Q1LO2S2\O2Q15Q1=Q2@f?O2Q2\O2S2]Q22Q2[Q2\Q1=Q2Cf?O2Q2\Q26Q10Q10Q1=Q10f0pB0120Q1=Q28Q1RQ2CQ2Df?f?Q1VQ10f?O2O<Q27Q2\O1O6f9O4Q2]Q10Q10g02NTS2^Q1Zg02PhS2_g02QTS2`Q10g02O`S2aQ10Q1GO2Q2`Q10Q2aQ10Q1EQ1FO1O2Q2aQ10Q1FO2S2bO3S2cO3g02R=S2dO2Q1YQ1ZO1O3Q1[Q1ZO1Q2QQ1^Q10O1Q1_Q1`Q10O1Q1aQ1bQ1bQ1cQ1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q1nQ2SQ2UO4Q1kO7Q1lQ1bO1Q1_Q1`Q10O1Q1aQ1bQ1bQ1cQ1oQ1lQ1bO1Q2VO8O8Q1pQ1spB2122pB2123pB2124pB0125pB012BQ10Q10Q1=Q1:f1O2Q1tQ1=f2f3O2pB1000pB1000pB1125pB112Bf0fAfLQ2JQ14f6O2O1f7f3O4pB2126pB212@pB2127i2C2HlpB212Ci2D2HkpB212DpB012Di2E1kpB012EQ1VQ10Q14O2O7Q1>Q10f;f:O1Q14O3eO1O2i2F3HgtpB012Ff0O1n200100000021000011000i2G1opB212Gi2H3HnzpB012Hi2I4HrngpB012If1f0O2n2101000000121000000i2J2H0pB012Jf0O1n201100000021100011000pB212GQ13f0Q1:O2S2eg04mFf1Q14O2g04mhS2fQ1>Q10f1Q14O3g01IUS2gf1Q14O2O2Q2gf2Q14O2Q1qQ2fQ1>Q10f3Q14O3S2hQ1>Q1?Q1qQ1?f1g04nKS2ig04ojS2jQ2jf=Q14g051BQ16Q2TQ2TQ2TQ2TQ2TQ2TQ17O1O1S2kO1S2lO1O1O1S2mO1Q16Q17O1Q14O3S2nO3Q16Q17O1Q2nO3O1S2og01ASS2pQ10Q1?g052]S2qQ1KQ16Q17O1Q16Q17O1f6O4Q1qQ1?g054=S2rfBf0f6O3g055bS2sQ1qQ1?g057AS2tfBg058bS2uQ16Q17O1Q1qQ10g041JS2vQ1qQ10Q2vf6f?O2f6f?n0100000020000S2wg059BS2xQ1EQ1KO1S2yQ16Q17O1f6f7O4S2zO2Q2zQ2wn0100000020000S2{O2S2|O2g05:dS2}Q1@g05<CS2~fBf@fAQ2{f6Q1OQ2|Q16Q17O1O2g05=bS30Q1CQ1Cg05>?S31Q1Af@O1Q14fAg05?^S32Q1JQ16Q17O1f7g05A=S33Q1BQ16Q17O1Q14O3S34O4Q1BO5O3S35Q1qQ1CQ2gfBg01YBS36O2S37g05BUS38Q1qQ1CQ2gfBg01ejS39O2S3:g05D2S3;Q35n0100000020000n0100000020000Q1qQ1CQ37g05EOS3<Q1qQ1CQ3:g05FkS3=Q35n0100000020000n0100000020000Q1qQ10Q37Q16Q18Q2TQ2mO1O1O1S3>Q1qQ10Q3:Q14Q16Q2TQ2TQ18Q2TQ17O1O1S3?O1S3@O1O1S3An0100000020000n0100000020000O:g05HGS3BQ14Q14Q2zQ14Q2{Q14Q16Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q2>O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S3CQ2|Q2zf7f>O;O2n0100000020001n0100000020001Q2si2K3lftn10112000021112K00S3Dn0100000020001Q1@f<f;O2S3EO3Q13g05IeS3Ff=O1Q1:O2S3Gi2L1HpB112Lf1Q1>Q10f4Q14O3S3HQ1>Q1?Q2oQ3EO3Q1>g05KCS3Ig05KiS3JQ3Ff=O1Q1:O2g05LJS3KO3Q1xQ1?Q2iQ2jQ2jf?Q14Q2nO3Q16Q17O1Q2nO3O1Q1?Q1?p-0f0g027KS3Lg026oS3MQ3LQ3Li2M1ti2N1ci2O2stn011210004001012M002012N12Oi2P1epB012Pg02f[S3NQ1@f>f=O2f1O6Q3LQ1wQ3Lf0O2S3OpB212?pB012JQ3GepB012LpB0128f0O1Q1SQ3HO1Q1>Q1?Q3DQ3EO3Q2zQ10g05M0Q2yQ16Q17O1f7f8O4Q13Q2xQ2yQ16Q17O1f7f8O4Q20Q16Q17O1f7O2O2Q1VQ10Q2xQ2yQ16Q17O1f8f9O4S3PO2Q1>Q10f1Q3PO3S3QeQ3QQ1VQ10Q1DQ1KQ1Lf:O3S3RO2Q1>Q10f9Q3RO3S3SeQ3SQ2FQ16Q17O1f:O2Q1MQ15Q1=Q16Q17O1f:O2Q1>Q10Q20Q16Q17O1f:O2S3Tf:O3O2Q15Q13f:Q16Q17O1O2Q1>Q10Q3TQ16Q17O1O3O2O2Q20Q16Q17O1f;O2Q10p-0Q10Q10Q10Q2^Q1ZQ2_Q2`Q10Q2aQ10Q1IO2S3UQ2`Q10Q2aQ10Q1HO2S3VQ2bO3O3Q2dO2S3WQ2^Q1ZQ3WQ2^Q1ZQ2_Q2`Q10Q3UQ2`Q10Q3VQ2cO3O3Q2dO2Q1YQ1ZO1O3O3O3Q1[Q1ZO1Q2NQ10Q2NQ10Q2Of3Q2PQ10O1O4f1Q2NQ10Q1\Q10f3O2f3Q2PQ10O1O4O4Q1^Q10O1Q1_Q1`Q10O1Q1aQ1bQ1bQ1cg05NWQ1`Q10O1Q1aQ1bQ1bQ1cQ2RQ1`Q10O1Q1aQ1bQ1bQ1cQ1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q1iQ10Q16Q17O1O2S3XQ2SQ1fQ10Q2kO2S3YO4Q1kO7Q1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q1fQ10Q3?O2S3ZQ1hQ3YO4Q1kO7O7Q2RQ1`Q10O1Q1aQ1bQ1bQ1cg012KS3[Q1`Q10O1Q1aQ1bQ1bQ1cf5O6Q1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q3ZQ1hQ3XO4Q1kO7O7O7Q1lQ1bO1Q1_Q1`Q10O1Q1aQ1bQ1bQ1cQ1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q1gQ1mQ3ZO4Q1kO7Q1lQ1bO1Q1_Q1`Q10O1Q1aQ1bQ1bQ1cg05O;Q1`Q10O1Q1aQ1bQ1bQ1cQ1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q3YQ1hQ1jO4Q1kO7O6Q1lQ1bO1Q1_Q1`Q10O1Q1aQ1bQ1bQ1cQ1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q3YQ1mQ1nO4Q1kO7Q1lQ1bO1Q1oO8O8O8O8Q1pQ1spB2122pB2123pB2124pB0125pB012Bi2Q4__x3pB012Qi2R4__p1pB012Rp-0Q10Q10Q10Q1MQ15Q1=Q16Q17O1f1O2Q1>Q10f2f1O3O2Q15f3Q1>Q10f2Q16Q17O1O3O2O2Q13f1f3O2Q2hQ3LpB1000Q1;Q1;pB1000pB1000pB1000pB1000pB1125pB112BpB112QpB112Rf0Q13f=Q16Q17O1O2f1f=f6f2f5f8f<O8pB2126i2S2z8pB212Si2T2H8pB212TpB2127i2U6heq_mnpB212Ui2V2HfpB212VQ2eQ2qQ1KQ16Q17O1Q16Q17O1f9O4Q2pQ10O1Q1VQ2pQ10O1f0O2Q1>Q2pQ10O1Q2qQ1KQ16Q17O1Q16Q17O1f:O4f0O3Q2pQ10Q1>Q2pQ10O1Q2qQ1KQ16Q17O1Q16Q17O1f<O4f0O3Q1>Q1?Q2pQ10Q1?f1Q1qQ1?Q2rfIf0f=O3Q2sQ1qQ1?Q2tfIQ2uQ16Q17O1Q1qQ10Q2vQ1qQ10Q2vf=fFO2f=fFn0100000020000S3\f6O2f6Q3\n0100000020000S3]O2S3^O2Q2}Q1@Q2~fIfGfHQ3]f=Q1OQ3^Q16Q17O1O2Q30Q1CQ1CQ31Q1AfGO1Q14fHQ32Q1JQ16Q17O1f>Q34O4Q1BO5O3S3_Q1qQ1CQ2gfIQ36O2S3`Q38Q1qQ1CQ2gfIQ39O2S3aQ3;Q3_n0100000020000n0100000020000Q1qQ1CQ3`Q3<Q1qQ1CQ3aQ3=Q3_n0100000020000n0100000020000Q1qQ10Q3`Q3>Q1qQ10Q3aQ14Q3An0100000020000n0100000020000O:Q3BQ14Q14f6Q14Q3]Q14Q3CQ3^f6f>fEO;O2n0100000020001S3bn0100000020001Q2sn10112000021112K00Q1@fCfBO2O3Q13Q3FfDO1Q1:O2pB112LpB112Df1Q10Q1>Q2pQ10O1Q2qQ1KQ16Q17O1Q16Q17O1f=O4g01DRQ10f0O2O3Q1>Q1?Q1qQ1?Q2rfIf1f=O3Q2sQ3bn0100000020001Q1@fDfCO2S3cO3Q2rfJf2f>O3Q1qQ1VQ1qf0O2S3dQ1>Q1qQ2rfKf3f?O3f0O3Q1qQ1>Q1qQ2rfMf5fAO3f0O3Q1>Q1?Q1qQ1?f1Q2sQ1qQ1?Q2tfNQ2uQ16Q17O1Q1qQ10Q2vQ1qQ10Q2vfBfKO2fBfKn0100000020000S3ef;O2f;Q3en0100000020000S3fO2S3gO2S3hQ2}Q1@Q2~fNfLfMQ3ffBQ1OQ3gQ16Q17O1O2Q30Q1CQ1CQ31Q1AfLO1Q14fMQ32Q1JQ16Q17O1fCQ34O4Q1BO5O3S3iQ1qQ1CQ2gfNQ36O2S3jQ38Q1qQ1CQ2gfNQ39O2S3kQ3;Q3in0100000020000n0100000020000Q1qQ1CQ3jQ3<Q1qQ1CQ3kQ3=Q3in0100000020000n0100000020000Q1qQ10Q3jQ3>Q1qQ10Q3kQ14Q3An0100000020000n0100000020000O:Q3BQ14Q14f;Q14Q3fQ14Q3CQ3gf;fCfJO;O2n0100000020001n0100000020001Q1@fIfHO2O3Q13Q3FfJO1Q1:O2pB112Li2W2HipB112Wf1Q1>Q1qQ2rfLf4f@O3S3lQ1rO3Q1>Q1?Q2sQ1@fHfGO2S3mO3Q1>Q3IQ3JQ3FfIO1Q1:O2Q3KO3Q1xQ1?Q2sQ1?Q1?p-0f0Q3MQ3LQ3LQ3Ln011210004001012M002012N12OpB012PS3nQ3NQ1@fJfIO2f1O6Q3LQ3OpB212?pB012JQ13Q3FfIO1Q1:O2epB012LpB012WQ1>Q1qQ3lg02e9S3oO3Q1>Q1?Q1qQ1?Q2tfMQ2uQ16Q17O1Q1qQ10Q2vQ1qQ10Q2vfAfJO2fAfJn0100000020000S3pf:O2f:Q3pn0100000020000S3qO2S3rO2Q2}Q1@Q2~fMfKfLQ3qfAQ1OQ3rQ16Q17O1O2Q30Q1CQ1CQ31Q1AfKO1Q14fLQ32Q1JQ16Q17O1fBQ34O4Q1BO5O3S3sQ1qQ1CQ2gfMQ36O2S3tQ38Q1qQ1CQ2gfMQ39O2S3uQ3;Q3sn0100000020000n0100000020000Q1qQ1CQ3tQ3<Q1qQ1CQ3uQ3=Q3sn0100000020000n0100000020000Q1qQ10Q3tQ3>Q1qQ10Q3uQ14Q3An0100000020000n0100000020000O:Q3BQ14Q14f:Q14Q3qQ14Q3CQ3rf:fBfIO;O2n0100000020001Q3mO3Q3hQ1qQ3dQ1>Q1qQ2tfOQ2uQ16Q17O1Q1qQ10Q2vQ1qQ10Q2vfCfLO2fCfLn0100000020000S3vf<O2f<Q3vn0100000020000O2O2f0O3Q1qQ1>Q1qQ2tfQQ2uQ16Q17O1Q1qQ10Q2vQ1qQ10Q2vfEfNO2fEfNn0100000020000S3wf>O2f>Q3wn0100000020000S3xO2S3yO2f0O3Q1>Q1?Q1qQ1?f1Q2}Q1@Q2~fRfPfQQ1qQ10Q2vQ1qQ10Q2vfFfOO2fFfOn0100000020000S3zf?O2f?Q3zn0100000020000S3{fFQ1OQ2uQ16Q17O1Q3{O2S3|Q16Q17O1O2Q30Q1CQ1CQ31Q1AfPO1Q14fQQ32Q1JQ16Q17O1fGQ34O4Q1BO5O3S3}Q1qQ1CQ2gfRQ36O2S3~Q38Q1qQ1CQ2gfRQ39O2S40Q3;Q3}n0100000020000n0100000020000Q1qQ1CQ3~Q3<Q1qQ1CQ40Q3=Q3}n0100000020000n0100000020000Q1qQ10Q3~Q3>Q1qQ10Q40Q14Q3An0100000020000n0100000020000O:Q3BQ14Q14f?Q14Q3{Q14Q3CQ3|f?fGfNO;S41O2S42n0100000020001Q1@fMfLO2S43O3Q13Q3FfNO1Q1:O2pB112Li2X2HepB112Xf1Q1>Q1qQ2tfPQ2uQ16Q17O1Q1qQ10Q2vQ1qQ10Q2vfDfMO2fDfMn0100000020000S44f=O2f=Q44n0100000020000O2O2S45Q1rO3Q1>Q1?Q2}Q1@fLfKO2S46O3Q1>Q3IQ3JQ3FfMO1Q1:O2Q3KO3Q1xQ1?Q2}Q1?Q1?p-0f0Q3LQ3LQ3MQ3Ln011210004001012M002012N12OpB012PQ3NQ1@fNfMO2S47f1O6Q3LQ3OpB212?pB012JQ13Q3FfMO1Q1:O2epB012LpB012XQ1>Q1qQ45Q3oO3Q1>Q1?Q1@Q2~fQfOfPQ3xfEQ1OQ3yQ16Q17O1O2Q30Q1CQ1CQ31Q1AfOO1Q14fPQ32Q1JQ16Q17O1fFQ34O4Q1BO5O3S48Q1qQ1CQ2gfQQ36O2S49Q38Q1qQ1CQ2gfQQ39O2S4:Q3;Q48n0100000020000n0100000020000Q1qQ1CQ49Q3<Q1qQ1CQ4:Q3=Q48n0100000020000n0100000020000Q1qQ10Q49Q3>Q1qQ10Q4:Q14Q3An0100000020000n0100000020000O:Q3BQ14Q14f>Q14Q3xQ14Q3CQ3yf>fFfMO;O2Q46O3g05O_S4;Q1?Q12Q1?Q1?Q12f0Q3BQ14Q14f@Q14Q1qQ10Q2vQ1qQ10Q2vfGfPO2fGfPn0100000020000S4<f@O2f@Q4<n0100000020000S4=Q14Q3CQ2uQ16Q17O1Q4=O2S4>f@fHfOO;S4?Q3BQ14Q14fAQ14Q1qQ10Q2vQ1qQ10Q2vfHfQO2fHfQn0100000020000S4@fAO2fAQ4@n0100000020000S4AQ14Q3CQ2uQ16Q17O1Q4AO2S4BfAfIfPO;Q4?f0n011210004011112M012012N12OpB012PQ42Q43f0O6Q1>Q12Q41fLO3Q4;Q1?Q11Q1?Q1?Q11f0Q2~fTfRfSQ4AfHQ1OQ4BQ16Q17O1O2S4CQ30Q1CQ1CQ31Q1AfRO1Q14fSQ32Q1JQ16Q17O1fIQ34O4Q1BO5O3S4DQ1qQ1CQ2gfTQ36O2S4EQ38Q1qQ1CQ2gfTQ39O2S4FQ3;Q4Dn0100000020000n0100000020000Q1qQ1CQ4EQ3<Q1qQ1CQ4FQ3=Q4Dn0100000020000n0100000020000Q1qQ10Q4EQ3>Q1qQ10Q4FQ14Q3An0100000020000n0100000020000S4GO:S4HQ2~fUfSfTQ1qQ10Q2vQ1qQ10Q2vfIfRO2fIfRn0100000020000S4IfBO2fBQ4In0100000020000S4JfIQ1OQ2uQ16Q17O1Q4JO2S4KQ16Q17O1O2Q30Q1CQ1CQ31Q1AfSO1Q14fTQ32Q1JQ16Q17O1fJQ34O4Q1BO5O3S4LQ1qQ1CQ2gfUQ36O2S4MQ38Q1qQ1CQ2gfUQ39O2S4NQ3;Q4Ln0100000020000n0100000020000Q1qQ1CQ4MQ3<Q1qQ1CQ4NQ3=Q4Ln0100000020000n0100000020000Q1qQ10Q4MQ3>Q1qQ10Q4NQ14Q3An0100000020000n0100000020000O:Q4Hf1n011210004011112M012012N12OpB012PQ1@Q2~fSfQfRQ4=fGQ1OQ4>Q16Q17O1O2S4OQ30Q1CQ1CQ31Q1AfQO1Q14fRQ32Q1JQ16Q17O1fHQ34O4Q1BO5O3S4PQ1qQ1CQ2gfSQ36O2S4QQ38Q1qQ1CQ2gfSQ39O2S4RQ3;Q4Pn0100000020000n0100000020000Q1qQ1CQ4QQ3<Q1qQ1CQ4RQ3=Q4Pn0100000020000n0100000020000Q1qQ10Q4QQ3>Q1qQ10Q4RQ14Q3An0100000020000n0100000020000S4SO:Q4?O2Q47f1O6Q1>Q11Q2~fSfQfRQ4=fGQ4OQ30Q1CQ1CQ31Q1AfQO1Q14fRQ33Q33Q33Q33Q33Q33Q33Q33Q33Q33Q33Q33Q33Q33Q34Q16Q2TQ17O1O1S4TfHQ16Q17O1O1S4UO3S4VQ16Q18Q17O1O1S4WQ2JQ33Q34Q4TQ4UQ4TO4fHQ4TO1O2S4XO3S4YQ16Q2kO1S4ZQ2JQ33Q4VQ4WQ4XQ4WO4fHQ4WO1O2S4[O3S4\Q16Q3?O1S4]Q2JQ33Q4YQ4ZQ4[Q4ZO4fHQ4ZO1O2S4^O3S4_Q16Q2TQ18Q17O1O1S4`O1S4aQ2JQ33Q4\Q4]Q4^Q4]O4fHQ4]O1O2S4bO3S4cQ1:Q2JQ33Q4_Q4aQ4bQ4aO4fHQ4aO1O2S4dO3S4eQ16Q2lO1S4fQ2JQ33Q4cQ1:Q4dQ1:O4fHQ1:O1O2S4gO3S4hQ16Q18Q2kO1O1S4iQ2JQ33Q4eQ4fQ4gQ4fO4fHQ4fO1O2S4jO3S4kQ16Q3@O1S4lQ2JQ33Q4hQ4iQ4jQ4iO4fHQ4iO1O2S4mO3S4nQ16Q18Q3?O1O1S4oQ2JQ33Q4kQ4lQ4mQ4lO4fHQ4lO1O2S4pO3S4qQ16Q2TQ4`O1O1S4rQ2JQ33Q4nQ4oQ4pQ4oO4fHQ4oO1O2S4sO3S4tQ16Q18Q4`O1O1S4uQ2JQ33Q4qQ4rQ4sQ4rO4fHQ4rO1O2S4vO3S4wQ16Q2TQ19O1O1S4xQ2JQ33Q4tQ4uQ4vQ4uO4fHQ4uO1O2S4yO3Q2?Q2JQ33Q4wQ4xQ4yQ4xO4fHQ4xO1O2O3Q1BO5O3S4zQ1qQ1CQ4QQ38Q1qQ1CQ4RQ3;Q4zn0100000020001n0100000020001Q1qQ1CQ4QQ3<Q1qQ1CQ4RQ3=Q4zn0100000020001n0100000020001Q4SO:fNO3Q1>Q11Q2~fTfRfSQ4AfHQ4CQ30Q1CQ1CQ31Q1AfRO1Q14fSQ33Q33Q33Q33Q33Q33Q33Q33Q33Q33Q33Q33Q33Q33Q34Q4TfIQ16Q17O1O1S4{O3S4|Q4WQ2JQ33Q34Q4TQ4{Q4TO4fIQ4TO1O2S4}O3S4~Q4ZQ2JQ33Q4|Q4WQ4}Q4WO4fIQ4WO1O2S50O3S51Q4]Q2JQ33Q4~Q4ZQ50Q4ZO4fIQ4ZO1O2S52O3S53Q4aQ2JQ33Q51Q4]Q52Q4]O4fIQ4]O1O2S54O3S55Q1:Q2JQ33Q53Q4aQ54Q4aO4fIQ4aO1O2S56O3S57Q4fQ2JQ33Q55Q1:Q56Q1:O4fIQ1:O1O2S58O3S59Q4iQ2JQ33Q57Q4fQ58Q4fO4fIQ4fO1O2S5:O3S5;Q4lQ2JQ33Q59Q4iQ5:Q4iO4fIQ4iO1O2S5<O3S5=Q4oQ2JQ33Q5;Q4lQ5<Q4lO4fIQ4lO1O2S5>O3S5?Q4rQ2JQ33Q5=Q4oQ5>Q4oO4fIQ4oO1O2S5@O3S5AQ4uQ2JQ33Q5?Q4rQ5@Q4rO4fIQ4rO1O2S5BO3S5CQ4xQ2JQ33Q5AQ4uQ5BQ4uO4fIQ4uO1O2S5DO3Q2?Q2JQ33Q5CQ4xQ5DQ4xO4fIQ4xO1O2O3Q1BO5O3S5EQ1qQ1CQ4EQ38Q1qQ1CQ4FQ3;Q5En0100000020001n0100000020001Q1qQ1CQ4EQ3<Q1qQ1CQ4FQ3=Q5En0100000020001n0100000020001Q4GO:fOO3Q1>Q12Q3BQ14Q14fBQ14Q4JQ14Q3CQ4KfBfJfQO;fOO3Q1xQ11Q2~fVfTfUQ1qQ10Q2vQ1qQ10Q2vfJfSO2fJfSn0100000020000S5FfCO2S5GfCQ5Fn0100000020000S5HfJQ1OQ2uQ16Q17O1Q5HO2Q16Q17O1O2Q30Q1CQ1CQ31Q1AfTO1Q14fUQ33Q33Q33Q33Q33Q33Q33Q33Q33Q33Q33Q33Q33Q33Q34Q4TfKQ16Q17O1O1S5IO3S5JQ4WQ2JQ33Q34Q4TQ5IQ4TO4fKQ4TO1O2S5KO3S5LQ4ZQ2JQ33Q5JQ4WQ5KQ4WO4fKQ4WO1O2S5MO3S5NQ4]Q2JQ33Q5LQ4ZQ5MQ4ZO4fKQ4ZO1O2S5OO3S5PQ4aQ2JQ33Q5NQ4]Q5OQ4]O4fKQ4]O1O2S5QO3S5RQ1:Q2JQ33Q5PQ4aQ5QQ4aO4fKQ4aO1O2S5SO3S5TQ4fQ2JQ33Q5RQ1:Q5SQ1:O4fKQ1:O1O2S5UO3S5VQ4iQ2JQ33Q5TQ4fQ5UQ4fO4fKQ4fO1O2S5WO3S5XQ4lQ2JQ33Q5VQ4iQ5WQ4iO4fKQ4iO1O2S5YO3S5ZQ4oQ2JQ33Q5XQ4lQ5YQ4lO4fKQ4lO1O2S5[O3S5\Q4rQ2JQ33Q5ZQ4oQ5[Q4oO4fKQ4oO1O2S5]O3S5^Q4uQ2JQ33Q5\Q4rQ5]Q4rO4fKQ4rO1O2S5_O3S5`Q4xQ2JQ33Q5^Q4uQ5_Q4uO4fKQ4uO1O2S5aO3Q2?Q2JQ33Q5`Q4xQ5aQ4xO4fKQ4xO1O2O3Q1BO5O3S5bQ1qQ1CQ2gfVQ36O2S5cQ38Q1qQ1CQ2gfVQ39O2S5dQ3;Q5bn0100000020001n0100000020001Q1qQ1CQ5cQ3<Q1qQ1CQ5dQ3=Q5bn0100000020001n0100000020001Q1qQ10Q5cQ3>Q1qQ10Q5dQ14Q3An0100000020000n0100000020000O:S5eQ11Q13Q3Ff0O1Q1:O2pB012NQ5GQ1qQ1qQ1>Q1qQ2tfXQ2uQ16Q17O1Q1qQ10f0fEQ1qQ10Q2vfLfUO2S5ffLfUn0100000020000n0100000020000O2O2Q3oO3Q13Q1qQ10f1fFQ1qQ10Q2vfMfVO2fMfVn0100000020000n0100000020000Q1:O2pB112Xf0Q1>Q1qQ2tfWQ2uQ16Q17O1fDO2O2Q3oO3Q5fQ1qQ1qQ13fGQ1:O2f0Q1VQ10Q2xQ2yQ16Q17O1fMfNO4S5gO2Q1>Q10fFQ5gO3S5heQ5hQ1VQ10Q1DQ1KQ1LfOO3S5iO2Q1>Q10fNQ5iO3S5jeQ5jQ10Q1YQ1ZO1Q1[Q1ZO1Q1]Q1^Q10O1Q1_Q1`Q10O1Q1aQ1bQ1bQ1cQ1oQ1lQ1bO1Q1oO8Q1pQ1spB2122pB2123pB2124pB0125S5kQ10Q2eQ1tpB1000pB1125S5lf0fIfHO2pB2126pB2127pB212US5mQ5mi2Y1bn0112Y00020101pB212YpB012XQ1>Q1qQ2tfWQ2uQ16Q17O1Q1qQ10Q2vfKfTO2fKfTn0100000020000O2O2Q3oO3Q5fQ1qQ1qQ1>Q1qQ2tfZQ2uQ16Q17O1Q1qQ10f0fNfWn0100000020000O2O2Q3oO3Q13Q1qQ10f1fOfXn0100000020000Q1:O2pB112Xf0Q1>Q1qQ2tfYQ2uQ16Q17O1fMO2O2Q3oO3Q1VQ10Q2xQ2yQ16Q17O1fNfOO4S5nO2Q1>Q10fGQ5nO3S5oeS5pQ5oQ1VQ10Q1DQ1KQ1LfPO3S5qO2Q1>Q10fOQ5qO3S5reS5sQ5rQ5kQ5lf0fQfPO2pB2126pB2127pB212UpB012XQ1>Q1qQ2tfYQ2uQ16Q17O1fVO2O2Q3oO3Q5pQ5oQ5sQ5rp-0Q10Q1YQ1ZO1Q1[Q1ZO1Q1]Q1^Q10O1Q1_Q1`Q10O1Q1aQ1bQ1bQ1cQ2RQ1`Q10O1Q1aQ1bQ1bQ1cQ3[Q1`Q10O1Q1aQ1bQ1bQ1cf3O6Q1oO7Q1lQ1bO1Q1oO8Q1pQ1spB2122pB2123pB2124pB0125pB012Rp-0Q10Q15f1Q2eO2Q1tpB1000pB1125pB112Rf0Q13Q16Q17O1fZO2fZfUO3pB2126pB2127pB212UpB012Xn0112Y00020101f1O1pB212YpB012Xn0112Y00020101f6O1pB212YQ13Q3FQ5eO1Q1:O2efQf1O6i2Z2_HpB012Zi2[3Hc'pB012[f0O1pB212Jf0O1pB212JpB012LpB012Xn0112Y01020101f0f2O2pB212XpB212YpB012LpB012Wn0112Y01020101f0f2O2pB212WpB212YpB012LpB012DpB012Kf0O1Q1>Q2pQ10O1Q2qQ1KQ16Q17O1Q16Q17O1f;O4Q1lQ10O1O3Q1>Q1?Q2sQ1@fBfAO2O3Q1>Q3IQ3JQ3FfCO1Q1:O2Q3KO3Q1xQ1?Q2sQ3nQ3NQ3cf1O6Q3LQ3OpB212?pB012JQ13Q3FfCO1Q1:O2epB012LpB012Dn10112G01021112:01f0f4O2pB212DpB212Gi2\3HmnpB212\i2]2mnpB212]pB012LpB0128f0O1i2^1rn10212Y12^01021112P1112=f5O1pB212YpB212^i2_4Hmx7pB212_i2`2mxpB212`i2a4cnt0pB212apB012LpB012Ci2b2HrpB012bi2c2HcpB012cpB012OpB012Ni2d2t0pB012di2e5root0pB012ei2f5codespB012fi2g4lenspB012gi2h2typB012ho").
Qed.

(* stated over abstract [codes] / [root0]: with the literals 19 / 7 in the statement the kernel's Qed check of the it_model case
   analysis is very slow -- the fuel [S (Z.to_nat 19)] invites conversion into it_loop; the
   abstract form checks like DynTblOkHolds.it_model_bits_range, and the 19/7 instance is an application. *)
Lemma codes_build_root7_gen : forall ty lens codes root0 t0 o,
  0 <= codes -> 1 <= root0 <= 7 ->
  (forall i, 0 <= i < codes -> lens i <= 7) ->
  it_model ty lens codes root0 t0 = Some o -> o_ret o = 0 -> o_bits o <= 7.
Proof.
  intros ty lens codes root0 t0 o Hc Hr Hl7 Hm Hret.
  unfold it_model in Hm.
  destruct (it_pre ty lens codes root0 t0) as [ | temp | | c st] eqn:Hpre.
  - injection Hm as <-. cbn [o_ret] in Hret. lia.
  - injection Hm as <-. cbn [o_bits]. lia.
  - injection Hm as <-. cbn [o_ret] in Hret. lia.
  - pose proof (it_pre_root_le7 ty lens codes root0 t0 c st Hc Hr Hl7 Hpre) as Hx.
    destruct (it_loop (S (Z.to_nat codes)) c st) as [[st'|st'|tt]|] eqn:Hlo; try discriminate Hm.
    + injection Hm as <-. cbn [o_bits]. exact Hx.
    + injection Hm as <-. cbn [o_ret] in Hret. lia.
Qed.

Lemma codes_build_root7 : forall lens t0 o,
  it_wf CT_CODES lens 19 7 -> (forall i, 0 <= i < 19 -> lens i <= 7) ->
  it_model CT_CODES lens 19 7 t0 = Some o -> o_ret o = 0 -> o_bits o <= 7.
Proof.
  intros lens t0 o _ Hl7 Hm Hret.
  exact (codes_build_root7_gen CT_CODES lens 19 7 t0 o ltac:(lia) ltac:(lia) Hl7 Hm Hret).
Qed.
