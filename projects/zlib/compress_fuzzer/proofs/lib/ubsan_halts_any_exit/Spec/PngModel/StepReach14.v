(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import Base.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import ZBitsIn.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import InflateFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import Checksum.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import Inflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import InflateThy.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require Import GtItTotal.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require Import GtLenProv.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require Import CfgBitsTblLeaf.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import ItGTblLeafPos ItGTblLeafPosX.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require ItGSubCover.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require ItGTblSortWin.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import StepReach.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import Inflate14.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import InflateThy14.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_StepReach14 () := "I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6InfCtx00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate5InfSt00I47Corelib4Init5Logic2eq00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4Mode00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6q_modeK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0BC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9StepReach9CoreFactsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy7lens_okC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6b_lensC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate5s_bldC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4q_stI47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2ltC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6b_haveC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate9inf_orderK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6b_nlenK47Corelib7Numbers7BinNums8positive02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7b_ndistC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy5q_posC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7ZBitsIn7br_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4q_brC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7ZBitsIn5br_inC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate5w_winC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate5s_winC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7w_wnextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7w_wsizeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7w_whaveC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6t_saneC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate5s_tabC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3mulC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7ZBitsIn7br_haveC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6o_leftC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4q_obC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7ZBitsIn7br_holdC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy6amb_okC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7t_codesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy6arm_okC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9Inflate14=inf_LENLENS14C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy:ll_go_walkK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7b_ncodeI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate5LlRes00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate5ll_goI47Corelib4Init5Logic4True00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9StepReach9ll_go_envC47Corelib4Init5Logic5proj1C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9StepReach6br_envC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9StepReach?ll_go_have_monoC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9StepReach;ll_go_inbudC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9StepReach9ll_go_le7K47Corelib4Init5Logic2eq01I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7InfStep00I47Corelib4Init9Datatypes4prod00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base4zarrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7ll_zeroI47Corelib4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base4ztblC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate9inf_tableC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate8set_lensC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate8set_haveC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees8CT_CODESI47Corelib4Init9Datatypes4bool00C47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7InfStep01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4qbadC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate8qset_retC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7qset_brC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7qset_stC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate9set_codesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate8set_nextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate;set_lenbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate<set_distcodeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate;set_lencodeK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6TblRef01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast@MSG_CODE_LENGTHSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9Inflate14>inf_CODELENS14C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate5qmodeK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0CK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7InfStep05K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7InfStep02I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7ZBitsIn2BR00K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate5LlRes01K47Corelib4Init9Datatypes4prod01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy<ll_zero_walkC47Corelib4Init9Datatypes3sndC47Corelib4Init5Logic8eq_ind_rC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9StepReach;ll_zero_le7C46Stdlib9micromega;ZifyClasses;rew_iff_revC56Stdlib6ZArith6BinInt1Z3subC57Corelib7BinNums6PosDef3Pos;of_succ_natC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses5mkappI47Corelib7Numbers7BinNums8positive00I47Corelib4Init9Datatypes3nat00C56Stdlib6PArith6BinPos3Pos;of_succ_natC56Stdlib6ZArith6BinInt1Z6of_natC46Stdlib6ZArith4ZnatBZpos_P_of_succ_natK47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega7EnvRing5PExpr03C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9StepReach@inf_order_coversI47Corelib4Init5Logic2ex00C47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic5proj2C89OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit9GtItTotal;LensBoundedC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees8it_modelI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees5ItOut00K47Corelib4Init9Datatypes6option01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees5o_retC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees6o_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees6o_usedC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate8codes_wbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees5o_tblK47Corelib4Init5Logic3and01C47Corelib4Init5Peano2ltC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy9inf_rank2C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy9rank2_lt'K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0NC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy9q_pos_budK46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega=RingMicromega3Op205C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate:inf_budgetC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy9inf_mrankK47Corelib4Init9Datatypes4bool02C46Stdlib4Bool4Bool>negb_false_iffC56Stdlib6ZArith6BinInt1Z6eqb_eqC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees7MAXBITSI47Corelib4Init5Logic2or00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees7CT_LENSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees8CT_DISTSK46Stdlib9micromega5Tauto8GFormula05K47Corelib4Init5Logic2or01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees5it_wfC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy;arm_ok_monoC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy9rank2_le'C;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;StepReach146Knot14@reach_CODELENS14K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4ITab01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate9t_lencodeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate:t_distcodeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate9t_lenbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate:t_distbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6t_nextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9StepReach:dyn_amb_wbC47Corelib4Init5Logic6eq_symK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4IBld01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6b_workC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9StepReachAdyn_codes_tblsideC47Corelib4Init5Logic9False_indC89OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit9GtItTotal>it_model_totalK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate5LlRes02K47Corelib4Init5Logic4True01K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0AC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9Inflate14;inf_TABLE14C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6inf_nbI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate2NB00C47Corelib4Init9Datatypes3orbC56Stdlib6ZArith6BinInt1Z3ltbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7ZBitsIn:br_bits_ofC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7ZBitsIn;br_dropbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate9set_ncodeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate9set_ndistC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate8set_nlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast<MSG_TOO_MANYK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate2NB01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy9inf_nb_okC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9StepReach:inf_nb_envC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9StepReach@inf_nb_have_monoC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy:inf_nb_budC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy=bits_of_rangeC56Stdlib6ZArith6BinInt1Z3powK46Stdlib9micromega=RingMicromega3Op201C;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;StepReach146Knot14?reach_LENLENS14C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9StepReachDdropbits_hold_nonnegK46Stdlib9micromega5Tauto8GFormula03K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate2NB02".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.
Local Open Scope bool_scope.

#[local] Ltac ubk :=
  cbn [q_st qset_st qset_br qset_ob qmode qbad];
  repeat first [ rewrite uback_set_back | rewrite uback_set_length
               | rewrite uback_set_offset | rewrite uback_set_extra
               | rewrite uback_set_was | rewrite uback_set_mode ].

Theorem step_ok14_reachable :
  forall c q,
    ReachSt q ->
    (q_mode q = M_TABLE \/ q_mode q = M_LENLENS ->
       forall q', q_mode q' = M_CODELENS -> q_pos q' ->
         arm_ok q' (inf_CODELENS14 c q')) ->
    (q_mode q = M_CODELENS ->
       forall q', q_mode q' = M_LEN_ -> q_pos q' ->
         arm_ok q' (inf_LEN_14 q')) ->
    step_ok14 c q.
Proof.
  intros c q (Hcore & Hmode) HCL HLEN.
  destruct Hcore as [Hpos Hbits Hbytes Hhold Hwin Hwnext Hwhave Hsane
                     Hlen0 Hinbud Hleft24 Hlens Hbhave Hbnlen Hbndist
                     Hamb].
  destruct Hmode as [Hmatch Hlen1 Hextra Hoffext Hlenub HtblL HtblCL
                     Hbldrng Hlens7].
  assert (Hhave24 : br_have (q_br q) <= 4294967290)
    by (destruct Hpos as (_ & Hb0 & _); lia).
  apply step_ok14_covered.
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
      unfold len_gate14 in Hgate. apply andb_prop in Hgate as [Hgate _]. apply andb_prop in Hgate as [G1 G2].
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

Lemma tail_LEN14_ok :
  forall q', q_mode q' = M_LEN_ -> CoreFacts q' -> LenTblSide q' ->
    arm_ok q' (inf_LEN_14 q').
Proof.
  intros q' Hm (Hpos & Hbits & Hbytes & Hwin & Hwnext & Hwhave & Hsane
                & Hh24 & Hl24 & Hhold & Hamb) HL.
  destruct HL as (Htbl & Hlcs & Htds & Hlt & Hdt & Hlbnd & Hlb & Hdb & Hroot0).
  apply arm_LEN_14; try assumption.
  2:{ exact (proj1 Hwnext). }
  - intros Hgate.
    unfold len_gate14 in Hgate. apply andb_prop in Hgate as [Hgate _]. apply andb_prop in Hgate as [G1 G2].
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

Section Knot14.

Variable Hdyn : DynTblOk.

(** [inf_CODELENS14] with the LEN_ tail DISCHARGED: where
    [arm_CODELENS] carries the tail as a quantified premise (the coverage
    ledger), this one hands the constructed state to
    [tail_LEN14_ok], with the table bundle produced by [Hdyn] at the
    [DynBuild] the arm itself just accepted. *)
Lemma reach_CODELENS14 :
  forall c q,
    q_mode q = M_CODELENS ->
    CoreFacts q ->
    lens_ok (b_lens (s_bld (q_st q))) ->
    0 <= b_have (s_bld (q_st q)) ->
    0 < b_nlen (s_bld (q_st q)) <= 288 ->
    0 < b_ndist (s_bld (q_st q)) <= 32 ->
    TblSide (tbl_of (q_st q) (t_lencode (s_tab (q_st q)))) ->
    arm_ok q (inf_CODELENS14 c q).
Proof.
  intros c q Hm Hcore Hlens Hhave Hnlen Hndist Htl.
  pose proof Hcore as (Hp & H39 & Hbytes & Hwinb & Hwnext & Hwhave & Hsane
                       & Hh24 & Hl24 & Hhold & Hamb).
  pose proof Hp as (Hh & Hb & Hl).
  assert (Hnlen0 : 0 <= b_nlen (s_bld (q_st q))) by lia.
  assert (Hndist0 : 0 <= b_ndist (s_bld (q_st q))) by lia.
  unfold inf_CODELENS14. cbv zeta beta.
  destruct (cl_loop_at_codelens_fuel
              (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
              (t_lenbits (s_tab (q_st q)))
              (b_nlen (s_bld (q_st q)) + b_ndist (s_bld (q_st q)))
              {| cl_have := b_have (s_bld (q_st q));
                 cl_lens := b_lens (s_bld (q_st q));
                 cl_br := q_br q |}
              ltac:(cbn [cl_br]; lia) ltac:(cbn [cl_have]; lia))
    as (r & Hr & Hexit).
  rewrite Hr. cbv beta iota.
  pose proof (cl_loop_walk
                (S (Z.to_nat (b_nlen (s_bld (q_st q))
                              + b_ndist (s_bld (q_st q)))))
                (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
                (t_lenbits (s_tab (q_st q)))
                (b_nlen (s_bld (q_st q)) + b_ndist (s_bld (q_st q)))
                {| cl_have := b_have (s_bld (q_st q));
                   cl_lens := b_lens (s_bld (q_st q));
                   cl_br := q_br q |} r Htl Hh Hb Hlens Hr) as HW.
  cbn [cl_br cl_lens cl_have] in HW.
  pose proof (cl_loop_env
                (S (Z.to_nat (b_nlen (s_bld (q_st q))
                              + b_ndist (s_bld (q_st q)))))
                (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
                (t_lenbits (s_tab (q_st q)))
                (b_nlen (s_bld (q_st q)) + b_ndist (s_bld (q_st q)))
                {| cl_have := b_have (s_bld (q_st q));
                   cl_lens := b_lens (s_bld (q_st q));
                   cl_br := q_br q |} r Htl Hh Hb Hhold
                (fun j => proj1 (Hbytes j)) H39 Hlens Hr) as HE.
  cbn [cl_br cl_lens cl_have] in HE.
  pose proof (cl_loop_have_mono
                (S (Z.to_nat (b_nlen (s_bld (q_st q))
                              + b_ndist (s_bld (q_st q)))))
                (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
                (t_lenbits (s_tab (q_st q)))
                (b_nlen (s_bld (q_st q)) + b_ndist (s_bld (q_st q)))
                {| cl_have := b_have (s_bld (q_st q));
                   cl_lens := b_lens (s_bld (q_st q));
                   cl_br := q_br q |} r Hr) as HM.
  cbn [cl_br cl_lens cl_have] in HM.
  pose proof (cl_loop_inbud
                (S (Z.to_nat (b_nlen (s_bld (q_st q))
                              + b_ndist (s_bld (q_st q)))))
                (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
                (t_lenbits (s_tab (q_st q)))
                (b_nlen (s_bld (q_st q)) + b_ndist (s_bld (q_st q)))
                {| cl_have := b_have (s_bld (q_st q));
                   cl_lens := b_lens (s_bld (q_st q));
                   cl_br := q_br q |} r
                (fun i => proj1 (proj1 (Htl i))) Hr) as HBgt.
  cbn [cl_br cl_lens cl_have] in HBgt.
  destruct r as [s1|s1|s1 m1|s1|]; cbn [cl_exit] in Hexit;
    try contradiction; [| |exact I].
  - (* ClDone: the two builds, then the DISCHARGED LEN_ tail *)
    destruct HW as (W1 & W2 & W3 & W4).
    destruct HE as (Ein & Ehold & E39 & E0b).
    cbv beta iota in HM.
    destruct (Z.eqb (cl_lens s1 256) 0).
    { cbn [arm_ok]. split.
      - unfold q_pos. bsimp. repeat split; lia.
      - apply rank2_lt' with (m := M_CODELENS) (m' := M_BAD);
          [exact Hm | bsimp; reflexivity | apply q_pos_bud, Hp |].
        cbn [inf_mrank]. unfold inf_budget. bsimp. lia. }
    unfold inf_table.
    assert (HLB1 : GtItTotal.LensBounded (cl_lens s1) (b_nlen (s_bld (q_st q))))
      by (intros i _; apply W4).
    match goal with
    | |- context [it_model CT_LENS ?l ?cs ?rt ?t0] =>
        remember (it_model CT_LENS l cs rt t0) as R1 eqn:EI1
    end.
    destruct R1 as [o1|].
    2:{ exfalso.
        exact (it_model_total _ _ _ _ _ Hnlen0 HLB1 (eq_sym EI1)). }
    cbv beta iota zeta.
    destruct (negb (Z.eqb (o_ret o1) 0)) eqn:Er1.
    { cbn [arm_ok]. split.
      - unfold q_pos. bsimp. repeat split; lia.
      - apply rank2_lt' with (m := M_CODELENS) (m' := M_BAD);
          [exact Hm | bsimp; reflexivity | apply q_pos_bud, Hp |].
        cbn [inf_mrank]. unfold inf_budget. bsimp. lia. }
    apply Bool.negb_false_iff in Er1. apply Z.eqb_eq in Er1.
    assert (HLB2 : GtItTotal.LensBounded
                     (fun i => cl_lens s1 (i + b_nlen (s_bld (q_st q))))
                     (b_ndist (s_bld (q_st q))))
      by (intros i _; cbv beta; apply W4).
    match goal with
    | |- context [it_model CT_DISTS ?l ?cs ?rt ?t0] =>
        remember (it_model CT_DISTS l cs rt t0) as R2 eqn:EI2
    end.
    destruct R2 as [o2|].
    2:{ exfalso.
        exact (it_model_total _ _ _ _ _ Hndist0 HLB2 (eq_sym EI2)). }
    cbv beta iota zeta.
    destruct (negb (Z.eqb (o_ret o2) 0)) eqn:Er2.
    { cbn [arm_ok]. split.
      - unfold q_pos. bsimp. repeat split; lia.
      - apply rank2_lt' with (m := M_CODELENS) (m' := M_BAD);
          [exact Hm | bsimp; reflexivity | apply q_pos_bud, Hp |].
        cbn [inf_mrank]. unfold inf_budget. bsimp. lia. }
    apply Bool.negb_false_iff in Er2. apply Z.eqb_eq in Er2.
    destruct (Z.eqb (n_flush c) Z_TREES); [exact I|].
    (* The accepted build, named *)
    assert (HWF1 : it_wf CT_LENS (cl_lens s1) (b_nlen (s_bld (q_st q))) 9).
    { split; [lia|]. split; [intros i _; apply W4|].
      split; [unfold MAXBITS; lia|].
      right; left; split; [reflexivity | lia]. }
    assert (HWF2 : it_wf CT_DISTS
                     (fun i => cl_lens s1 (i + b_nlen (s_bld (q_st q))))
                     (b_ndist (s_bld (q_st q))) 6).
    { split; [lia|]. split; [intros i _; cbv beta; apply W4|].
      split; [unfold MAXBITS; lia|].
      right; right; split; [reflexivity | lia]. }
    set (d := {| db_cs := t_codes (s_tab (q_st q));
                 db_lens := cl_lens s1;
                 db_nlen := b_nlen (s_bld (q_st q));
                 db_ndist := b_ndist (s_bld (q_st q));
                 db_o1 := o1; db_o2 := o2 |}).
    assert (Hdok : db_ok d).
    { split; [exact Hamb|].
      split; [exact HWF1|].
      split; [exact (eq_sym EI1)|].
      split; [exact Er1|].
      split; [exact HWF2|].
      split; [exact (eq_sym EI2)|].
      exact Er2. }
    match goal with
    | |- arm_ok _ (inf_LEN_14 ?qq) =>
        assert (Hinst : db_installed d qq) by (repeat split; reflexivity)
    end.
    eapply (arm_ok_mono _ q).
    2:{ apply tail_LEN14_ok.
        - bsimp; reflexivity.
        - (* CoreFacts at the constructed tail *)
          split. { unfold q_pos. ksimp. repeat split; lia. }
          split. { ksimp. lia. }
          split. { intros j. ksimp. rewrite Ein. exact (Hbytes j). }
          split. { intros j. ksimp. exact (Hwinb j). }
          split. { ksimp. lia. }
          split. { ksimp. lia. }
          split. { exact Hsane. }
          split. { ksimp. lia. }
          split. { ksimp. lia. }
          split. { ksimp. exact Ehold. }
          exact (dyn_amb_wb Hdyn CT_DISTS
                   (fun i => cl_lens s1 (i + b_nlen (s_bld (q_st q))))
                   (b_ndist (s_bld (q_st q))) 6
                   (codes_wb (t_codes (s_tab (q_st q))) 0 (o_tbl o1))
                   (0 + o_used o1) o2
                   (dyn_amb_wb Hdyn CT_LENS (cl_lens s1)
                      (b_nlen (s_bld (q_st q))) 9
                      (t_codes (s_tab (q_st q))) 0 o1
                      Hamb HWF1
                      (fun Hty => False_ind _ (ct_lens_ne_codes Hty))
                      (eq_sym EI1))
                   HWF2
                   (fun Hty => False_ind _ (ct_dists_ne_codes Hty))
                   (eq_sym EI2)).
        - (* LenTblSide at the constructed tail, from [Hdyn] at [d] *)
          split. { exact (dyn_wf_tbl Hdyn d _ Hdok Hinst). }
          split. { exact (dyn_lcside Hdyn d _ Hdok Hinst). }
          split. { exact (dyn_tblside_d Hdyn d _ Hdok Hinst). }
          split. { exact (dyn_two_l Hdyn d _ Hdok Hinst). }
          split. { exact (dyn_two_d Hdyn d _ Hdok Hinst). }
          split. { exact (wf_tbl_len_bounded _
                            (dyn_wf_tbl Hdyn d _ Hdok Hinst)). }
          split. { exact (dyn_lenbits Hdyn d Hdok). }
          split. { exact (dyn_distbits Hdyn d Hdok). }
          exact (dyn_root_opshape Hdyn d _ Hdok Hinst). }
    apply rank2_le' with (m := M_CODELENS) (m' := M_LEN_);
      [exact Hm | bsimp; reflexivity |].
    cbn [inf_mrank]. unfold inf_budget. bsimp. lia.
  - (* ClBad -> BAD (ascends, budget non-increasing) *)
    destruct HW as (W1 & W2 & W3 & W4).
    cbn [arm_ok]. split.
    + unfold q_pos. bsimp. repeat split; lia.
    + apply rank2_lt' with (m := M_CODELENS) (m' := M_BAD);
        [exact Hm | bsimp; reflexivity | apply q_pos_bud, Hp |].
      cbn [inf_mrank]. unfold inf_budget. bsimp. lia.
Qed.

(** [inf_LENLENS14] with the CODELENS tail discharged: the freshly built
    CODES table's [TblSide] is [dyn_codes_tblside] at the accepted
    [it_model CT_CODES] output; everything else threads. *)
Lemma reach_LENLENS14 :
  forall c q,
    q_mode q = M_LENLENS ->
    CoreFacts q ->
    lens_ok (b_lens (s_bld (q_st q))) ->
    (forall h, 0 <= h < b_have (s_bld (q_st q)) ->
       0 <= b_lens (s_bld (q_st q)) (inf_order h) <= 7) ->
    0 <= b_have (s_bld (q_st q)) ->
    0 < b_nlen (s_bld (q_st q)) <= 288 ->
    0 < b_ndist (s_bld (q_st q)) <= 32 ->
    arm_ok q (inf_LENLENS14 c q).
Proof.
  ltac2:(KReplay.run1 (kr_t_StepReach14 ()) [] "p%1p%2p%3p%4p%5p%6p%7p'2p'3g0000g001Pg002oS10g003IS11g004gS12f0O1g006ES13O3g007cS14f1O1g009FS15g00:hS16g00<FS17g00=cS18f2O1O1O1O1g00??S19g00?]S1:g00@8S1;g00@TS1<f0O2S1=g00A2S1>f0g00ANS1?Q17Q18f4O1O1O1S1@O2O2Q1:Q1;Q1<Q16Q17Q18f5O1O1S1Ag00BlS1Bf1O1O2S1CO2Q1;Q1Cg00DMS1Dg00DkS1EQ1Eg00EPS1FO1O1S1GO1S1HO2O2pB1000i201hpB1120Q1;Q1<Q1@O2Q1:Q1>Q1<g00F5S1IQ1AO1S1JO2Q1;Q1JQ1Dg00GSS1KQ1KQ1KQ1KQ1KQ1EQ1KQ1KQ1FO1O1S1LO1S1MO1S1NO1O1O1O1O1S1OO2O2Q1:Q1>Q1<g00H8S1PQ17Q18f6O1O1O1S1QO2Q1;Q1QQ1DQ1KQ1KQ1KQ1LO1S1RO1S1SO1S1TO1S1UO2O2f5Q14f7O1Q1:g00IWS1Vf8O1Q1:Q1;g00K7S1Wg00LVS1Xf8O1O1S1YQ1DQ1EQ1EQ1MO1S1ZO1O1S1[O2Q1:Q19Q1:Q1;Q1<g00N2S1\Q1Xf9O1f0O2S1]O2Q1>Q1]Q1DQ1KQ1KQ1KQ1TO1O1O1O1S1^O2O2i211jpB1121Q1:Q19Q1:Q1;Q1<g00OOS1_g00PlS1`Q18f9O1O1f0O2S1aO2Q1>Q1aQ1^O2O2pB1121Q1:Q1:Q1;Q1<g00RIS1bQ1`Q18f8O1O1S1cO1S1dO2Q1;Q1dg00ShS1eQ1cO1S1fO2O2Q1:Q1:Q1;Q1<g00UGS1gQ1cO1S1hO2Q1;Q1hQ1fO2O2Q1:Q10Q19g00VfS1ig00XDS1jQ18f8O1O1S1kO1Q1DQ1FO1O3Q1:Q1;g00YaS1lg00Z>S1mQ1DQ1RO1S1ng00Z[S1oQ1Xf8O1O1O2Q1YO2Q1DQ1KQ1KQ1KQ1KQ1EQ1KQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1GO1S1pO1O1S1qO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1rO1O1O1O1O1O1O1S1sO2Q1:Q1;g00\:S1tg00]XS1uf8O1O1Q1DQ1EQ1EQ1EQ1rO1O1O1O1S1vO2Q1:Q1;Q1<g00_4S1wQ1Xf8O1O1O2g00`SS1xg00b4S1yQ1kO1O1O2O2O2O2O2O2O2O2O2g00cSS1zf9g00e4S1{f:f9O2O2f0Q1Vf:O1Q1:Q1;Q1WQ1Xf;O1O1S1|Q1[O2Q1:Q19Q1:Q1;Q1<Q1\Q1Xf<O1f0O2S1}O2Q1>Q1}Q1^O2O2pB1121Q1:Q19Q1:Q1;Q1<Q1_Q1`Q18f<O1O1S1~f0O2S20O2Q1>Q20Q1^O2O2pB1121Q1:Q1:Q1;Q1<Q1bQ1`Q18f;O1O1S21O1S22O2Q1;Q22Q1eQ21O1S23O2O2Q1:Q1:Q1;Q1<Q1gQ21O1S24O2Q1;Q24Q23O2O2Q1:Q10Q19Q1iQ1jQ18f;O1O1S25O1Q1DQ1FO1O3Q1:Q1;Q1lQ1mQ1nQ1oQ1Xf;O1O1O2Q1|O2Q1sO2Q1:Q1;Q1tQ1uf;O1O1Q1vO2Q1:Q1;Q1<Q1wQ1Xf;O1O1O2Q1xQ1yQ25O1O1O2O2O2O2O2O2O2O2O2Q1:Q1;Q1WQ1Xf<O1O1S26Q1[O2Q1:Q19Q1:Q1;Q1<Q1\Q1Xf=O1f0O2S27O2Q1>Q27Q1^O2O2pB1121Q1:Q19Q1:Q1;Q1<Q1_Q1`Q18f=O1O1f0O2S28O2Q1>Q28Q1^O2O2pB1121Q1:Q1:Q1;Q1<Q1bQ1~O1S29O2Q1;Q29Q1eQ1~O1S2:O2O2Q1:Q1:Q1;Q1<Q1gQ1~O1S2;O2Q1;Q2;Q2:O2O2Q1:Q10Q19Q1iQ1jQ18f<O1O1S2<O1Q1DQ1FO1O3Q1:Q1;Q1lQ1mQ1nQ1oQ1Xf<O1O1O2Q26O2Q1sO2Q1:Q1;Q1tQ1uf<O1O1Q1vO2Q1:Q1;Q1<Q1wQ1Xf<O1O1O2Q1xQ1yQ2<O1O1O2O2O2O2O2O2O2O2Q1zf=Q1{f>f=O2O2f0Q1;Q1WQ1Xf>O1O1Q1[O2Q1:Q19Q1:Q1;Q1<Q1\Q1Xf@O1f0O2S2=O2Q1>Q2=Q1^O2O2pB1121Q1:Q19Q1:Q1;Q1<Q1_Q1`Q18f@O1O1S2>f0O2S2?O2Q1>Q2?Q1^O2O2pB1121Q1:Q1:Q1;Q1<Q1bQ1`Q18f?O1O1S2@O1S2AO2Q1;Q2AQ1eQ2@O1S2BO2O2Q1:Q1:Q1;Q1<Q1gQ2@O1S2CO2Q1;Q2CQ2BO2O2Q1:Q10Q19Q1iQ1jQ18f?O1O1S2DO1Q1DQ1FO1O3Q1:Q1;Q1lQ1mQ1nQ1oQ1Xf?O1O1O2Q1WQ1Xf?O1O1O2Q1sO2Q1:Q1;Q1tQ1uf?O1O1Q1vO2Q1:Q1;Q1<Q1wQ1Xf?O1O1O2Q1xQ1yQ2DO1O1O2O2O2O2O2O2O2O2Q1:Q19Q1:Q1;Q1<Q1\Q1XfAO1f0O2S2EO2Q1>Q2EQ1^O2O2pB1121Q1:Q19Q1:Q1;Q1<Q1_Q1`Q18fAO1O1f0O2S2FO2Q1>Q2FQ1^O2O2pB1121Q1:Q1:Q1;Q1<Q1bQ2>O1S2GO2Q1;Q2GQ1eQ2>O1S2HO2O2Q1:Q1:Q1;Q1<Q1gQ2>O1S2IO2Q1;Q2IQ2HO2O2Q1:Q10Q19Q1iQ1jQ18f@O1O1S2JO1Q1DQ1FO1O3Q1:Q1;Q1lQ1mQ1nQ1oQ1Xf@O1O1O2Q1WQ1Xf@O1O1O2Q1sO2Q1:Q1;Q1tQ1uf@O1O1Q1vO2Q1:Q1;Q1<Q1wQ1Xf@O1O1O2Q1xQ1yQ2JO1O1O2O2O2O2O2O2O2Q1zfAQ1{fBfAO2O2f0Q19Q1:Q1;Q1<Q1\Q1XfCO1f0O2S2KO2Q1>Q2KQ1^O2O2pB1121Q1:Q19Q1:Q1;Q1<Q1_Q1`Q18fDO1O1S2Lf0O2S2MO2Q1>Q2MQ1^O2O2pB1121Q1:Q1:Q1;Q1<Q1bQ1`Q18fCO1O1S2NO1S2OO2Q1;Q2OQ1eQ2NO1S2PO2O2Q1:Q1:Q1;Q1<Q1gQ2NO1S2QO2Q1;Q2QQ2PO2O2Q1:Q10Q19Q1iQ1jQ18fCO1O1S2RO1Q1DQ1FO1O3Q1:Q1;Q1lQ1mQ1nQ1oQ1XfCO1O1O2Q1WQ1XfCO1O1O2Q1sO2Q1:Q1;Q1tQ1ufCO1O1Q1vO2Q1:Q1;Q1<Q1wQ1XfCO1O1O2Q1xQ1yQ2RO1O1O2O2O2O2O2O2O2Q1:Q19Q1:Q1;Q1<Q1_Q1`Q18fEO1O1f0O2S2SO2Q1>Q2SQ1^O2O2pB1121Q1:Q1:Q1;Q1<Q1bQ2LO1S2TO2Q1;Q2TQ1eQ2LO1S2UO2O2Q1:Q1:Q1;Q1<Q1gQ2LO1S2VO2Q1;Q2VQ2UO2O2Q1:Q10Q19Q1iQ1jQ18fDO1O1S2WO1Q1DQ1FO1O3Q1:Q1;Q1lQ1mQ1nQ1oQ1XfDO1O1O2Q1WQ1XfDO1O1O2Q1sO2Q1:Q1;Q1tQ1ufDO1O1Q1vO2Q1:Q1;Q1<Q1wQ1XfDO1O1O2Q1xQ1yQ2WO1O1O2O2O2O2O2O2Q1zfEQ1{fFfEO2O2f0Q19Q1:Q1;Q1<Q1_Q1`Q18fGO1O1S2Xf0O2S2YO2Q1>Q2YQ1^O2O2pB1121Q1:Q1:Q1;Q1<Q1bQ2XO1S2ZO2Q1;Q2ZQ1eQ2XO1S2[O2O2Q1:Q1:Q1;Q1<Q1gQ2XO1S2\O2Q1;Q2\Q2[O2O2Q1:Q10Q19Q1iQ1jQ18fGO1O1S2]O1Q1DQ1FO1O3Q1:Q1;Q1lQ1mQ1nQ1oQ1XfGO1O1O2Q1WQ1XfGO1O1O2Q1sO2Q1:Q1;Q1tQ1ufGO1O1Q1vO2Q1:Q1;Q1<Q1wQ1XfGO1O1O2Q1xQ1yQ2]O1O1O2O2O2O2O2O2Q1:Q1:Q1;Q1<Q1bQ1`Q18fHO1O1S2^O1S2_O2Q1;Q2_Q1eQ2^O1S2`O2O2Q1:Q1:Q1;Q1<Q1gQ2^O1S2aO2Q1;Q2aQ2`O2O2Q1:Q10Q19Q1iQ1jQ18fHO1O1S2bO1Q1DQ1FO1O3Q1:Q1;Q1lQ1mQ1nQ1oQ1XfHO1O1O2Q1WQ1XfHO1O1O2Q1sO2Q1:Q1;Q1tQ1ufHO1O1Q1vO2Q1:Q1;Q1<Q1wQ1XfHO1O1O2Q1xQ1yQ2bO1O1O2O2O2O2O2Q1zfIQ1{fJfIO2O2f0Q1:Q1;Q1<Q1bQ1`Q18fJO1O1S2cO1S2dO2Q1;Q2dQ1eQ2cO1O2O2Q1:Q1:Q1;Q1<Q1gQ1`Q18fKO1O1S2eO1S2fO2Q1;Q2fQ1eQ2eO1O2O2Q1:Q10Q19Q1iQ1jQ18fKO1O1S2gO1Q1DQ1FO1O3Q1:Q1;Q1lQ1mQ1nQ1oQ1XfKO1O1O2Q1WQ1XfKO1O1O2Q1sO2Q1:Q1;Q1tQ1ufKO1O1Q1vO2Q1:Q1;Q1<Q1wQ1XfKO1O1O2Q1xQ1yQ2gO1O1O2O2O2O2O2Q1:Q1:Q1;Q1<Q1gQ1`Q18fLO1O1S2hO1S2iO2Q1;Q2iQ1eQ2hO1O2O2Q1:Q10Q19Q1iQ1jQ18fLO1O1S2jO1Q1DQ1FO1O3Q1:Q1;Q1lQ1mQ1nQ1oQ1XfLO1O1O2Q1WQ1XfLO1O1O2Q1sO2Q1:Q1;Q1tQ1ufLO1O1Q1vO2Q1:Q1;Q1<Q1wQ1XfLO1O1O2Q1xQ1yQ2jO1O1O2O2O2O2Q1zfMQ1{fNfMO2O2f0Q1:Q1;Q1<Q1gQ1`Q18fNO1O1S2kO1S2lO2Q1;Q2lQ1eQ2kO1O2O2Q1:Q10Q19Q1iQ1jQ18fOO1O1S2mO1Q1DQ1FO1O3Q1:Q1;Q1lQ1mQ1nQ1oQ1XfOO1O1O2Q1WQ1XfOO1O1O2Q1sO2Q1:Q1;Q1tQ1ufOO1O1Q1vO2Q1:Q1;Q1<Q1wQ1XfOO1O1O2Q1xQ1yQ2mO1O1O2O2O2O2Q1:Q10Q19Q1iQ1jQ18fPO1O1S2nO1Q1DQ1FO1O3Q1:Q1;Q1lQ1mQ1nQ1oQ1XfPO1O1O2Q1WQ1XfPO1O1O2Q1sO2Q1:Q1;Q1tQ1ufPO1O1Q1vO2Q1:Q1;Q1<Q1wQ1XfPO1O1O2Q1xQ1yQ2nO1O1O2O2O2Q1zfQQ1{fRfQO2O2f0Q10Q19Q1iQ1jQ18fRO1O1O1Q1DQ1FO1O3Q1:Q1;Q1lQ1mQ1nQ1oQ1XfSO1O1O2Q1WQ1XfSO1O1O2Q1sO2Q1:Q1;Q1tQ1ufSO1O1Q1vO2Q1:Q1;Q1<Q1wQ1XfSO1O1O2Q1xQ1yQ1jQ18fSO1O1O1O1O2O2O2Q1:Q1;Q1lQ1mQ1nQ1oQ1XfTO1O1O2Q1WQ1XfTO1O1O2Q1sO2Q1:Q1;Q1tQ1ufTO1O1Q1vO2Q1:Q1;Q1<Q1wQ1XfTO1O1O2Q1xQ1yQ1jQ18fTO1O1O1O1O2O2Q1zfUQ1{fVfUO2O2f0Q1;Q1lQ1mQ1nQ1oQ1XfVO1O1O2Q1WQ1XfVO1O1O2Q1sO2Q1:Q1;Q1tQ1ufWO1O1Q1vO2Q1:Q1;Q1<Q1wQ1XfWO1O1O2Q1xQ1yQ1jQ18fWO1O1O1O1O2O2Q1:Q1;Q1tQ1ufXO1O1Q1vO2Q1:Q1;Q1<Q1wQ1XfXO1O1O2Q1xQ1yQ1jQ18fXO1O1O1O1O2Q1zfYQ1{fZfYO2O2f0Q1;Q1tQ1ufZO1O1Q1vO2Q1:Q1;Q1<Q1wQ1Xf[O1O1O2Q1xQ1yQ1jQ18f[O1O1O1O1O2Q1:Q1;Q1<Q1wQ1Xf\O1O1O2Q1xQ1yQ1jQ18f\O1O1O1O1Q1zf]Q1{f^f]O2O2f0Q1;Q1<Q1wQ1Xf^O1O1O2Q1xQ1yQ1jQ18f_O1O1O1O1fUQ1Vf`O1Q1:Q1;Q1<Q1oQ1XfaO1O1O2Q1:Q1;Q1<Q1WQ1XfaO1O1O2Q1;Q1<Q1tQ1ufaO1O1O2O2Q1zfbQ1{fcfbO2O2f0Q1;Q1<Q1oQ1XfcO1O1O2Q1:Q1;Q1<Q1WQ1XfdO1O1O2Q1;Q1<Q1tQ1ufdO1O1O2O2Q1:Q1;Q1<Q1WQ1XfeO1O1O2Q1;Q1<Q1tQ1ufeO1O1O2Q1zffQ1{fgffO2O2f0Q1;Q1<Q1WQ1XfgO1O1O2Q1;Q1<Q1tQ1ufhO1O1O2g00f[g00h@S2oQ2oQ2oQ2oQ2oQ2oQ2oQ2oQ2oQ2oQ2oQ2oQ2oQ2oQ2oQ2oQ2oQ2oQ2og00h_S2pO1O1S2qO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S2rO1S2sg00i>S2tQ17Q18fiO1O1S2uO1S2vQ1?Q2uO1S2wQ16Q2uO1S2xQ1XfiO1f5f1ffO8g00j]S2yp-0g00l<S2zQ2sQ2vQ2wQ2xQ1XfiO1O5S2{Q1:Q1;Q1lQ1mQ1nQ1of0O1O2Q1Wf0O1O2S2|Q1lQ1mQ1nQ1oQ1XflO1O1O2Q1WQ1XflO1O1O2O2Q1:Q1;Q1<Q1of0O1O2Q1:Q1;Q1<Q1Wf0O1O2Q15f1O1O2O2S2}O2g00mYS2~i221xi232hvi242lsi252b'i265have0i275lens0i282b0n0112200023112312412530126127128g00n5Q2sQ2tQ17Q18fjO1O1S30O1S31Q1?Q30O1S32Q16Q30O1S33Q1XfjO1f6f2f;Q19g00oXQ1;Q1<Q1\Q1XfkO1f0O2S34O2Q1>Q34Q1^O2fXf0O1O3pB0121f[O:Q2yp-0Q2zQ2sQ31Q32Q33Q1XfjO1O5g0103S35Q1XfmO1f0O2Q2~n0112200023012612712530126127128g011SQ2sQ2tQ17Q18fkO1O1S36O1S37Q1?Q36O1S38Q16Q36O1S39Q1XfkO1O5Q2yp-0Q2zQ2sQ37Q38Q39Q1XfkO1O5Q1;Q1of0O1Q1oQ1XfnO1O1O2Q2~n0112200023012612712530126127128g013<Q2sQ2tQ17Q18flO1O1S3:O1S3;Q1?Q3:O1S3<Q16Q3:O1S3=Q1XflO1O5Q2yp-0Q2zQ2sQ3;Q3<Q3=Q1XflO1O5Q1;Q2|Q1lQ1mQ1nQ1oQ1XfoO1O1O2Q1WQ1XfoO1O1O2O2Q2~n0112200023012612712530126127128g014aQ2sQ2tQ17Q18fmO1O1S3>O1S3?Q1?Q3>O1S3@Q16Q3>O1S3AQ1XfmO1fiO6Q2yp-0Q2zQ2sQ3?Q3@Q3AQ1XfmO1O5Q1:Q1;Q1?Q17Q18fpO1O1O1f2O2Q19Q1:Q1=Q1>f0f3O2O2Q1:Q1;Q1<f3Q1Bf1O1O1S3BO2Q1;Q3BQ1HO2O2pB1000pB1120S3CO2Q2~n0112200023012312412830126127128Q2zQ2sQ2tQ17Q18fnO1O1S3DO1Q1?Q3DO1Q16Q3DO1Q1XfnO1O5Q2yg016DS3EQ2yf0O2Q10Q2yf0Q2zQ2sQ2tQ17Q18foO1O1S3FO1Q1?Q3FO1Q16Q3FO1Q1XfoO1O5O3Q2yQ10Q2yf0Q2zQ2sQ2tQ17Q18fqO1O1S3GO1Q1?Q3GO1Q16Q3GO1Q1XfqO1O5O3Q2yp-0f1Q1:Q1;Q2|Q1lQ1mQ1nQ1oQ1XfuO1O1O2Q1WQ1XfuO1O1O2O2Q2}O2Q2~n0112200023112312412530126127128Q2yp-0f2Q35Q1XfvO1f0O2Q2~n0112200023012612712530126127128Q2yp-0f3Q1;Q1of0O1Q1oQ1XfwO1O1S3HO2Q2~n0112200023012612712530126127128Q2yp-0f4Q1;Q2|Q1lQ1mQ1nQ1oQ1XfxO1O1O2Q1WQ1XfxO1O1O2O2Q2~n0112200023012612712530126127128Q2yp-0f5Q1:Q1;Q1?Q17Q18fyO1O1O1f2O2Q3CO2Q2~n0112200023012312412830126127128Q1zfwQ2yg016^S3If6g018?S3JQ19g018_S3KQ3Ig01:8S3LQ2sf2f1O3S3Mg01;WS3NQ3JQ3JQ3JQ19Q19O2S3OQ19O2S3Pg01<9S3QO2S3RQ3Ig01=RS3Sg01?3S3Tg01@SS3UQ18f|O1f1O2f0O2g01B3S3Vf0Q1DQ1ZO1S3WQ1HQ1<O6Q3JQ3PQ3QQ3If0Q3JQ3OQ19Q3If1Q3JQ19Q19Q3If1g01CTS3XQ3Ig01D4S3Yg01DRS3Zf1Q1<O2O1S3[g01DoS3\g01FPS3]g01GlS3^g01ILS3_g01JkS3`p+01Dg01LJS3ag01MkS3bg01OKS3cg01PnS3dg01RRS3eQ3TQ3UQ18p+01DO1f8O2f7O2g01T5S3fQ1<O1O2Q3fQ1<O1O2f0O2f2O2f4O2O2f9O2f1O2S3gg01UUS3hO2O1g01WAS3ip+01Eg01XiS3jQ3`Q3gQ3UQ18Q3gO1Q1<O2O2g01ZFS3kO2O2n0100000020001i292p1i2:2rci2;2bcn200112900012112:12;i2<2p0i2=2nxn200112<00012112912=i2>1pi2?2cdn200112>00012112<12?g01[dS3ln10112200021112>00i2@3hv1i2A3ls1n200112200012112@12Ag01]ES3mQ3_Q3`fzQ3TQ3UQ18fzO1f2O2f1O2O2f0O2O1i2B1bn0112200023112312412B3012312412BO2i2C3HL7pB112Ci2D4HBgtpB112Di2E2HMpB112Ei2F2HEpB112Fi2G2HWpB112Gi2H3ELGpB112Hf1Q19Q3Kg01^fS3nQ10Q2yg01`Bf2f1f0O3Q2zQ2sQ2tQ17Q18fvO1O1S3oO1Q1?Q3oO1Q16Q3oO1Q1XfvO1O5S3pO3Q1:Q1;Q1lQ1mQ1nQ1of1O1O2Q1Wf1O1O2Q1lQ1mQ1nQ3HO2Q1WQ1XfwO1O1O2O2Q1:Q1;Q1<Q1of1O1O2Q1:Q1;Q1<Q1Wf1O1O2Q15f2O1O2O2O2Q35Q1XfxO1f2O2Q1;Q1of3O1Q1oQ1XfyO1O1O2Q1;Q1lQ1mQ1nQ1of4O1O2Q1Wf4O1O2Q1lQ1mQ1nQ1oQ1XfzO1O1O2Q1WQ1XfzO1O1O2O2Q1:Q1;Q1?Q17Q18f{O1O1O1f7O2Q19Q1:Q1=Q1>f0f8O2O2Q1:Q1;Q1<f8Q1Bf1O1O1S3qO2Q1;Q3qQ1HO2O2S3rpB1000pB1120O2Q1:Q1;Q1lQ1mQ1nQ1of6O1O2Q1Wf6O1O2Q1lQ1mQ1nQ1oQ1Xf|O1O1O2Q1WQ1Xf|O1O1O2O2Q1:Q1;Q1<Q1of6O1O2Q1:Q1;Q1<Q1Wf6O1O2Q15f7O1O2O2Q1zf}Q3JQ19Q3KQ3IQ3LQ2sf9f8O3Q3NQ3RQ3IQ3SQ3TQ3UQ18p+01@O1f1O2f0O2Q3Vf0Q3WQ1HQ1<O6Q3JQ3PQ3QQ3If0Q3JQ3OQ19Q3If1Q3JQ19Q19Q3If1Q3XQ3IQ3[Q3\Q3]Q3^Q3_Q3`p+01GQ3aQ3bQ3cQ3dQ3eQ3TQ3UQ18p+01GO1f8O2f7O2Q3fQ1<O1O2Q3fQ1<O1O2f0O2f2O2f4O2O2f@O2f1O2S3sQ3hO2O1Q3ip+01HQ3jQ3`Q3sQ3UQ18Q3sO1Q1<O2O2Q3kO2O2n0100000020001n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3ln10112200021112>00n200112200012112@12AO2f4Q1;Q1lQ1mQ1nQ1of8O1O2Q1Wf8O1O2Q1lQ1mQ1nQ1oQ1Xf~O1O1O2Q1WQ1Xf~O1O1O2O2Q1:Q1;Q1<Q1of9O1O2Q1:Q1;Q1<Q1Wf9O1O2Q15f:O1O2O2Q1:Q1;Q1<Q1of:O1O2Q1:Q1;Q1<Q1Wf:O1O2Q15f;O1O2Q1zp+01BQ3JQ19Q3KQ3IQ3LQ2sf=f<O3Q3NQ3RQ3IQ3SQ3TQ3UQ18p+01DO1f1O2f0O2Q3Vf0Q3WQ1HQ1<O6Q3JQ3PQ3QQ3If0Q3JQ3OQ19Q3If1Q3JQ19Q19Q3If1Q3XQ3IQ3[Q3\Q3]Q3^Q3_Q3`p+01KQ3aQ3bQ3cQ3dQ3eQ3TQ3UQ18p+01KO1f8O2f7O2Q3fQ1<O1O2Q3fQ1<O1O2f0O2f2O2f4O2O2fDO2f1O2S3tQ3hO2O1Q3ip+01LQ3jQ3`Q3tQ3UQ18Q3tO1Q1<O2O2Q3kO2O2n0100000020001n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3ln10112200021112>00n200112200012112@12AO2f0Q1;Q1<Q1of<O1O2Q1:Q1;Q1<Q1Wf=O1O2Q15f>O1O2Q1:Q1;Q1<Q1Wf>O1O2Q15f?O1Q1zp+01FQ3JQ19Q3KQ3IQ3LQ2sfAf@O3Q3NQ3RQ3IQ3SQ3TQ3UQ18p+01HO1f1O2f0O2Q3Vf0Q3WQ1HQ1<O6Q3JQ3PQ3QQ3If0Q3JQ3OQ19Q3If1Q3JQ19Q19Q3If1Q3XQ3IQ3[Q3\Q3]Q3^Q3_Q3`p+01OQ3aQ3bQ3cQ3dQ3eQ3TQ3UQ18p+01OO1f8O2f7O2Q3fQ1<O1O2Q3fQ1<O1O2f0O2f2O2f4O2O2fHO2f1O2S3uQ3hO2O1Q3ip+01PQ3jQ3`Q3uQ3UQ18Q3uO1Q1<O2O2Q3kO2O2n0100000020001n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3ln10112200021112>00n200112200012112@12AO2f0Q1;Q1<Q1Wf@O1O2Q15fBO1Q1:Q10Q3KQ1\fBO1Q1\Q1Xp+01IO1O1O3Q1:Q1;Q1<Q1wfBO1O2Q1:Q1;Q1WfBO1Q1[O2Q1;Q1<Q1WfBO1O2O2O2Q1zp+01JQ3JQ19Q3KQ3IQ3LQ2sfEfDO3Q3NQ3RQ3IQ3SQ3TQ3UQ18p+01LO1f1O2f0O2Q3Vf0Q3WQ1HQ1<O6Q3JQ3PQ3QQ3If0Q3JQ3OQ19Q3If1Q3JQ19Q19Q3If1Q3XQ3IQ3[Q3\Q3]Q3^Q3_Q3`p+01SQ3aQ3bQ3cQ3dQ3eQ3TQ3UQ18p+01SO1f8O2f7O2Q3fQ1<O1O2Q3fQ1<O1O2f0O2f2O2f4O2O2fLO2f1O2S3vQ3hO2O1Q3ip+01TQ3jQ3`Q3vQ3UQ18Q3vO1Q1<O2O2Q3kO2O2n0100000020001n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3ln10112200021112>00n200112200012112@12AO2f?Q10Q3KQ1\fDO1Q1\Q1Xp+01KO1O1O3Q1:Q1;Q1<Q1wfEO1O2Q1:Q1;Q1WfEO1Q1[O2Q1;Q1<Q1WfEO1O2O2O2Q1:Q1;Q1<Q1wfFO1O2Q1:Q1;Q1WfFO1Q1[O2Q1;Q1<Q1WfFO1O2O2Q1zp+01NQ3JQ19Q3KQ3IQ3LQ2sfIfHO3Q3NQ3RQ3IQ3SQ3TQ3UQ18p+01PO1f1O2f0O2Q3Vf0Q3WQ1HQ1<O6Q3JQ3PQ3QQ3If0Q3JQ3OQ19Q3If1Q3JQ19Q19Q3If1Q3XQ3IQ3[Q3\Q3]Q3^Q3_Q3`p+01WQ3aQ3bQ3cQ3dQ3eQ3TQ3UQ18p+01WO1f8O2f7O2Q3fQ1<O1O2Q3fQ1<O1O2f0O2f2O2f4O2O2fPO2f1O2S3wQ3hO2O1Q3ip+01XQ3jQ3`Q3wQ3UQ18Q3wO1Q1<O2O2Q3kO2O2n0100000020001n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3ln10112200021112>00n200112200012112@12AO2f0Q1;Q1<Q1wfHO1O2Q1:Q1;Q1WfIO1Q1[O2Q1;Q1<Q1WfIO1O2O2Q1:Q1;Q1WfJO1Q1[O2Q1;Q1<Q1WfJO1O2Q1zp+01RQ3JQ19Q3KQ3IQ3LQ2sfMfLO3Q3NQ3RQ3IQ3SQ3TQ3UQ18p+01TO1f1O2f0O2Q3Vf0Q3WQ1HQ1<O6Q3JQ3PQ3QQ3If0Q3JQ3OQ19Q3If1Q3JQ19Q19Q3If1Q3XQ3IQ3[Q3\Q3]Q3^Q3_Q3`p+01[Q3aQ3bQ3cQ3dQ3eQ3TQ3UQ18p+01[O1f8O2f7O2Q3fQ1<O1O2Q3fQ1<O1O2f0O2f2O2f4O2O2fTO2f1O2S3xQ3hO2O1Q3ip+01\Q3jQ3`Q3xQ3UQ18Q3xO1Q1<O2O2Q3kO2O2n0100000020001n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3ln10112200021112>00n200112200012112@12AO2f0Q1;Q1WfLO1Q1[O2Q1;Q1<Q1WfMO1O2Q3LQ2sfPfOO3Q3JQ19Q3KO2S3yQ3EQ3yf0O2Q10Q3yf0Q3LQ2sfQfPO3O3Q3JQ19Q3KQ10Q3yf0Q3LQ2sfSfRO3O3Q1zp+01YQ3JQ19Q3KQ3If1Q3NQ3RQ3IQ3SQ3TQ3UQ18p+01[O1f1O2f0O2Q3Vf0Q3WQ1HQ1<O6Q3JQ3PQ3QQ3If0Q3JQ3OQ19Q3If1Q3JQ19Q19Q3If1Q3XQ3IQ3[Q3\Q3]Q3^Q3_Q3`p+01bQ3aQ3bQ3cQ3dQ3eQ3TQ3UQ18p+01bO1f8O2f7O2Q3fQ1<O1O2Q3fQ1<O1O2f0O2f2O2f4O2O2f[O2f1O2S3zQ3hO2O1Q3ip+01cQ3jQ3`Q3zQ3UQ18Q3zO1Q1<O2O2Q3kO2O2n0100000020001n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3ln10112200021112>00n200112200012112@12AO2i2I2EZpB112If1Q19Q3KQ10Q3yg01aaS3{Q19Q3Kf1f0O4Q3LQ2sfVfUO3O3g01bAQ2sfWfVfCO4Q15g01chS3|Q19Q3KQ3LQ2sfWfVO3O3O1g01dES3}Q3yQ3LQ2sfXfWO3Q3yQ15Q3|Q19Q3Kf0O3O1pB012>f0Q3{Q19Q3Kf3f2O4S3~f1O6Q15Q3|Q19Q3KQ3~O3O1f0i2J2HZpB212JpB212JQ15f1O1Q1:Q1;Q1?Q17Q18p+01]O1O1O1fXO2Q19Q1:Q1=Q1>f0fYO2O2Q1:Q1;Q1<fYQ1Bf1O1O1S40O2Q1;Q40Q1HO2O2pB1000pB1120Q1zp+01^Q3NQ3RQ3IQ3SQ3TQ3UQ18p+01^O1f4O2f3O2Q3Vf3Q3WQ1HQ1<O6Q3JQ3PQ3QQ3If0Q3JQ3OQ19Q3If1Q3JQ19Q19Q3If1Q3XQ3IQ3[Q3\Q3]Q3^Q3_Q3`p+01eQ3aQ3bQ3cQ3dQ3eQ3TQ3UQ18p+01eO1f;O2f:O2S41Q3fQ1<O1O2Q3fQ1<O1O2f0O2f2O2f4O2O2f^O2f1O2S42Q3hO2O1Q3ip+01fQ3jQ3`Q42Q3UQ18Q42O1Q1<O2O2Q3kO2O2n0100000020001n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3ln10112200021112>00O2fPQ1;Q1?Q17Q18p+01_O1O1O1fZO2Q19Q1:Q1=Q1>f0f\O2O2Q1:Q1;Q1<f\Q1Bf1O1O1S43O2Q1;Q43Q1HO2O2pB1000pB1120Q19Q1:Q1=Q1>f0Q3WO2O2S44g01dcQ2sf^f]f2g01fHQ1;g01g3S45Q3Wf^O2S46Q1Dg01gPQ2rO1S47O1S48O2Q1;Q46Q1lQ1DQ1NO1S49Q1DQ1FO1O2S4:O2g01h9Q19Q19Q1;Q19f0pB0122Q1;Q19Q19g01h^Q1;f1f0O2S4;O1i2K1ypB012KpB0122Q46Q46Q3EQ19Q46O2Q48Q4:g01i<S4<g01iaS4=Q19Q19Q19Q1DQ1DQ19f0pB0122Q19f0pB0122Q4=Q3EQ19Q1Df0O1O2pB0122Q47Q4:Q4<g01jFQ4=Q19Q19g01jeg01kLS4>Q1DQ19Q1lf0Q1DQ1FO1O2pB0122g01klQ2rQ49Q3EQ19Q49O2O<O<O<Q19Q19g01lTS4?g01m4S4@g01m`S4Ag01nLS4BQ19g01o5S4CQ19Q2qO2S4DQ4BQ19Q4CQ19Q2oQ2pO1O2Q4CQ19Q2pO2S4EO3O3g01o^S4FO2g020JS4GQ4@O1O3S4Hg020jS4IQ4@O1g021JS4JQ19g021hS4KQ19f2O2f1g022FS4LQ19O1O4S4Mg022dS4NQ19O1g023BS4Og023fS4PQ19O1g024QS4Qg0250S4RQ4Rg025PS4Sg0260S4TQ4PQ19O1Q4QQ4RQ4RQ4Sg026TS4UQ19g027?S4VQ19Q1KQ1FO1O2S4Wg027bS4XQ4VQ19Q1FO2S4YO4g028IS4ZO7g028iS4[Q4RO1Q4OQ4PQ19O1Q4QQ4RQ4RQ4SQ4TQ4PQ19O1Q4QQ4RQ4RQ4SQ4UQ19g029KS4\Q19Q1<O2S4]Q4XQ4WO4Q4ZO7Q4[Q4RO1Q4TQ4PQ19O1Q4QQ4RQ4RQ4SQ4UQ19g029nS4^Q19Q4\Q19Q3WO2S4_Q4YO3Q4Xg02:QS4`Q19Q4\Q19Q49O2Q4\Q19Q1DQ1FO1O2S4aO3O4Q4ZO7O8O8g02;4Q4PQ19O1Q4SO2S4bg02;Vf0f2Q3EQ3Xg02<HS4cO2Q10Q3Xg02<hf0f2O2Q4cO3dg02=TQ19Q1<f1O3O4S4di2L4__ffpB212Li2M8__varmappB212Mi2N5__witpB212Ni2O4__x1pB012Oi2P4__x2pB012PQ19Q19Q4;Q1;Q1<f2O2Q1;Q45Q3Wf2O2Q4:O2pB1000pB1000pB112OpB112Pf0Q1?Q17Q18p+01dO1O1O1f_f4p+01_O4i2Q7__arithpB212QO4Q1;Q46Q4>Q2sO1O2ef1f0O7Q1:Q1;Q1<Q3|Q19Q3KQ3LQ2sf^f]O3Q1Bf1O1O4S4eO2Q1;Q4eQ1HO2O2Q3}Q3yQ3LQ2sf_f^O3Q3yQ1:Q1;Q1<Q3|Q19Q3Kf0Q1Bf3O1O4S4fO2Q1;Q4fQ1HO2O2pB012>f0Q3{Q19Q3Kf:f9O4S4gf8O6Q1:Q1;Q1<Q3|Q19Q3KQ4gQ1Bf2O1O4S4hO2Q1;Q4hQ1HO2O2f0i2R3HZ7pB212RpB212Ri2S4Hh19pB012SpB0120Q19Q44Q3rpB1000pB1120Q10Q19Q3VQ3VO3S4iQ19Q44g02>3f1f0O2g02?]S4jQ19Q19Q1:Q44Q10Q19Q1Bf0O1f2O3O2pB0120O2Q4jQ19Q19Q1:Q44Q10Q19Q1Bf0O1f3O3O2pB0120Q1;f<f3O1Q1HO2f0Q19Q1:Q44Q10Q19Q1Bf0O1f5O3O2Q1:Q1:Q1;Q1<f1O2S4kQ1>f1Q3WO2O2Q10Q19Q1Bf1O1f6O3Q1;f@f7O1Q1HO2f0Q1:Q1;Q1<f3O2Q1>f3Q3WO2O2Q10Q19Q1Bf4O1f9O3g02@7Q19Q1Bf5O1Q19Q1;fDf0O1Q1HO2i2T1ipB012Tg02@SQ1;Q1<fCQ1Bf5O1O1S4lO2Q1;Q4lQ1HO2f<f5f1O2O3f:f0O6i2U1EpB012UpB012Sf1f0O2n2001000000121000000i2V1HpB012VpB0120f1f0O2n2001000000121122000i2W1epB212Wi2X2HipB012XpB012Ti2Y2_HpB012YQ4iQ19Q44Q1;f:f1O1Q1HO2pB1000pB112TpB1000Q19Q44f8f1O1pB012YpB012Tg02@nf8Q3WO2S4meQ4mg02BES4nQ3Vf9Q3WQ1HQ19Q1yQ1jQ41O1Q1lQ1<f0O2S4oO2pB012TO5Q3Ng02CfS4pO1Q3EQ3NQ4pO1f0O2Q10Q3NQ4pO1f0Q4nQ3Vf:Q3WQ1HQ19Q1yQ1jQ3TQ3UQ18p+01fO1f<O2f;O2O1Q4oO2pB012TO5O3Q3NQ4pQ10Q3NQ4pO1f0Q4nQ3Vf<Q3WQ1HQ19Q1yQ1jQ3TQ3UQ18p+01hO1f>O2f=O2O1Q4oO2pB012TO5O3Q1zp+01hQ3NQ3RQ3IQ3NQ4pQ3NQ3RO1f1g02EFS4qQ3RQ3{Q3PQ3QQ3{Q3OQ19Q3{Q19Q19g02EhS4rf0O1g02GFS4sf0O1O4Q1lQ1<g02HeS4tf0O1O2O4g02JDS4uQ1yQ1jQ3TQ3UQ18p+01iO1f?O2f>O2S4vO1S4wO1S4xQ1<g02KdS4yf0O1O3O4O2Q4[Q3RO1i2Z1on10112200021112Z00Q3JQ3PQ3QQ3If0Q3JQ3OQ19Q3If1Q3JQ19Q19Q3If1Q3XQ3IQ3[Q3\Q3]Q3^Q3_Q3`p+01oQ3aQ3bQ3cQ3dQ3eQ3TQ3UQ18p+01oO1fEO2fDO2Q3fQ1<O1O2Q3fQ1<O1O2f0O2f2O2f4O2O2fhO2f1O2S4zQ3hO2O1Q3ip+020Q3jQ3`Q4zQ3UQ18Q4zO1Q1<O2O2Q3kO2O2n0100000020001n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3ln10112200021112>00O2i2[3EI1pB112[f1Q4pQ10Q3NQ4pO1Q4qQ4pf0O2Q4nQ3Vf=Q3WQ1HQ19Q1yQ4wQ4oO2pB012TS4{O5S4|O3Q3YQ3ZQ4rf1O1Q1<O2O1S4}Q3XQ3EQ3Xf0O2Q10Q3XQ3YQ3ZQ4rf2O1Q1<O2O1f0O3Q3XQ10Q3XQ3YQ3ZQ4rf4O1Q1<O2O1f0O3Q1zp+01mQ3XQ3If1Q3\Q3]Q3^Q3_Q3`p+01mQ3aQ3bQ3cQ3dQ3eQ3TQ3UQ18p+01mO1fCO2fBO2S4~Q3fQ1<O1O2Q3fQ1<O1O2Q4sf5O1O2Q1lQ1<Q4tf5O1O2O2Q4uQ1yQ1jQ4~O1O1Q1<Q4yf5O1O3O2O2ffO2Q4rf5O1O2S50Q3hO2O1Q3ip+01nQ3jQ3`Q50Q3UQ18Q50O1Q1<O2O2Q3kO2O2n0100000020101O2i2\3Er1pB112\f1Q10Q3XQ3YQ3ZQ4rf3O1Q1<O2O1S51Q4cO3g02MBS52Q1VQ3]Q3^Q3_Q3`p+01lQ3aQ3bQ3cQ3dQ3eQ3TQ3UQ18p+01lO1fBO2fAO2S53Q3fQ1<O1O2Q3fQ1<O1O2Q4sf4O1O2Q1lQ1<Q4tf4O1O2O2Q4uQ1yQ1jQ53O1O1Q1<Q4yf4O1O3O2O2feO2Q4rf4O1O2Q3hO2S54O1S55g02M]g02N5S56Q54O1Q56p+01lO1O2Q52Q1;Q1<Q1ofeO1O2Q1:Q1;Q1<Q1WfeO1O2S57Q1;Q1<Q1tQ1up+01lO1O1S58O2S59O2Q19Q4GQ4@O1Q4IQ4@O1Q4KQ19f1O2S5:Q4NQ19O1Q4OQ4PQ19O1Q4QQ4RQ4RQ4SQ4TQ4PQ19O1Q4QQ4RQ4RQ4SQ4UQ19Q4]Q4XQ4YO4Q4ZO7S5;Q4[Q4RO1Q5;O8Q4bQ4dpB212LpB212MpB212NpB012OS5<Q19Q1=Q4kpB1000pB112OS5=f0Q1offO1fYO2pB212QQ52Q57Q59Q5<Q5=f0Q1WffO1fUO2pB212QQ5<Q5=f0Q1tQ1up+01mO1O1S5>fsO2pB212QO4O4Q1:Q1;Q1<Q1oQ1XQ54O1S5?O1S5@O2Q1:Q1;Q1<Q1WQ5?O1S5AO2Q1;Q1<Q1tQ1uQ54O1O1S5BO2O2O2eQ55eg02OYp+01lQ54Q13g02Q=S5Cp+01kQ3EQ11Q5CO2Q10Q11Q12Q54O1Q5CO3eg02R[p+01lp+01aO2Q19Q19Q19Q19Q19Q4?Q4@g02T?Q4EQ4AQ4BQ19Q4EQ4DO3Q4FO2O2Q4GQ4@O1O3S5DQ4IQ4@O1Q4JQ19Q4JQ19Q4KQ19f4O2S5Ef2Q4LQ19O1O4f1Q4JQ19Q4KQ19f5O2f3Q4LQ19O1O4O4S5FQ4NQ19O1Q4OQ4PQ19O1Q4QQ4RQ4RQ4SQ4TQ4PQ19O1Q4QQ4RQ4RQ4SQ4UQ19Q4`Q19g02TkS5GQ19Q4\Q19Q1nO2S5HQ4YO3Q4WO3S5IQ4XQ4`Q19Q5GQ19Q5HQ4VQ19Q1LO2O3Q4VQ19Q1EQ1KQ1FO1O1S5JO2O3S5KO4Q4ZO7S5LQ4[Q4RO1Q4TQ4PQ19O1Q4QQ4RQ4RQ4SQ4UQ19Q4`Q19Q5GQ19Q4\Q19Q1DQ1EQ1SO1O1S5MO2S5NQ4`Q19Q5IQ4VQ19Q1EQ1FO1O2S5OO3O3S5PQ4^Q19Q4\Q19Q1DQ1KQ1KQ1EQ1KQ1EQ1KQ1EQ1KQ1qO1O1O1S5QO1O1S5RO1O1O1O1S5SO2S5TQ4\Q19Q1DQ1EQ1KQ1KQ5RO1O1O1O1S5UO2O3O3g02UNS5VQ4`Q19Q5GQ19Q5NQ4`Q19Q5KQ5OO3O3Q4^Q19Q5TQ4\Q19Q1DQ1EQ1KQ1EQ1KQ1KQ5QO1O1O1S5WO1O1O1S5XO2O3O3S5YO4Q4ZO7O8Q4bQ4dpB212LpB212MpB212NpB012OpB012Pi2]4__x3pB012]i2^4__x4pB012^i2_4__x5pB012_Q19Q19Q19Q19Q19Q1;Q1lQ1mQ1nf0O2f1O2S5ZQ1lQ1mQ1nf3O2S5[f4O2O2S5\Q1>Q1lQ1mQ5MQ1lQ1lQ1mQ1nf1O2f2O2f3O2O2S5]Q45Q5SQ5UO2S5^O2Q1lQ1mQ5MQ1lQ1lQ1mQ1nf4O2S5_f5O2f3O2O2Q45Q5SQ5XO2S5`O2S5aO2pB1000pB112OpB112PpB112]pB112^pB112_f0Q1WQ1Xp+01mO1O1Q1oQ1Xp+01mO1O1Q5>Q1WffO1Q1offO1faO6pB212QQ1>Q1lQ1mQ5MQ1lQ1lQ1mQ1nQ5@O2Q5AO2Q5BO2O2Q5^O2Q1lQ1mQ5MQ1lQ1lQ1mQ1nQ1oQ1Xp+01lO1O1O2Q1WQ1Xp+01lO1O1O2Q58O2O2Q5`O2O2eQ1>Q1lQ1mQ5Mg02V5S5bQ54O1O2S5cQ5^O2Q1lQ1mQ5MQ5bp+01lO1O2S5dQ5`O2O2eQ1>Q1lQ5cQ45Q5Sg02WWS5eQ5CO1O2O2Q1lQ5dQ45Q5SQ5eQ13O1O2S5fO2O2eO8O4Q1zp+01lQ3\Q54O1O2epB012\Q10Q3XQ51g02Y;S5gO3Q3XQ1:Q10Q3XQ3Yf0O1Q5gO3Q10Q3Xf1Q4cO3pB1000S5hQ10Q3Xf0Q4cO3Q10Q3XQ3Yf1O1Q5gO3S5ipB1000Q5iQ10Q3Xf2Q4cO3pB1000g02Y[f0O1f1n2001000000120000000pB012BQ3XQ5hpB112Bf0Q3ZQ4rf5O1Q1<O2S5jf1O2Q10Q3XQ5jQ4cO3Q19Q19Q1:Q10Q3XQ3Zf1f0O2Q4cO3Q10Q19f2f1O3pB1000S5kQ10Q19f1f0O3Q10Q3XQ3Zf2f1O2Q4cO3S5lpB1000Q5lQ10Q19f3f2O3pB1000g02Z=f1f0O2f1n2001000000120000000i2`1mpB012`i2a1npB012aQ19Q19Q5kpB112`pB112af0Q4rf7O1Q1<f1O3Q10Q19Q4rf7O1Q1<O3Q52Q1>Q1<Q3WO2S5mQ1:Q19Q44Q1:Q1;Q1<fGf1O1O2Q1;fGf1O1g02Z]S5nO2O2pB1000pB112TS5oQ1:Q1:Q1;Q1DQ1FO1Q1HO2S5pQ1;Q1HQ5nO2O2S5qg02\=S5rQ1:Q4iQ1;Q3WQ3WO2S5sO2S5tQ5rQ1:Q10Q19Q3Vg02\WO3Q1;Q3WQ1OO2O2Q1:Q10Q19Q3Vg02^7O3Q1;Q3WQ1UO2O2O2S5uO2S5vO2S5wO2Q4GQ4@O1Q4IQ4@O1Q4LQ19O1Q4NQ19O1Q4TQ4PQ19O1Q4QQ4RQ4RQ4SQ4UQ19Q4]Q5VQ4_O4Q4ZO7Q4bQ4dpB212LpB212MpB212NQ5mf0pB212QQ52Q5oQ5wQ19Q44fEf1O1pB012YpB012TQ52Q5qQ5vQ4GQ4@O1Q4IQ4@O1Q4LQ19O1Q4NQ19O1g02_XS5xQ4PQ19O1Q4QQ4RQ4RQ4SQ4TQ4PQ19O1Q4QQ4RQ4RQ4SQ4UQ19Q4aQ4XQ4\Q19Q1HO2S5yO4Q4ZO7Q4TQ4PQ19O1Q4QQ4RQ4RQ4SQ4UQ19Q5yQ4XQ4\Q19Q1DQ1pO1S5zO2O4Q4ZO7O7Q4bQ4dpB212LpB212MpB212NQ1:Q5pQ1;Q1HQ5zO2O2f0pB212QQ5qeg02`<Q5tQ5uQ52Q4iQ5sQ3EQ19Q3VO2Q4GQ4@O1Q4IQ4@O1Q4LQ19O1Q4NQ19O1Q4TQ4PQ19O1Q4QQ4RQ4RQ4SQ4UQ19Q4_Q4XQ4_O4Q4ZO7Q4bQ4dpB212LpB212MpB212NQ5sf0pB212QO4O3O4O4O4g02`VQ3VfEQ3WQ1HO4g02b4Q3jQ3`Q3^Q3_Q3`p+021Q3aQ3bQ3cQ3dQ3eQ3TQ3UQ18p+021O1fGO2fFO2S5{Q3fQ1<O1O2Q3fQ1<O1O2Q4sf9O1O2Q1lQ1<Q4tf9O1O2S5|O2Q4uQ1yQ1jQ5{O1O1Q1<Q4yf9O1O3O2O2fjO2Q4rf9O1O2S5}Q3UQ18Q5}O1Q1<O2O2Q3kO2S5~p+021Q3ip+022Q5~O2g02cZp+021Q5~Q13Q3kp+020Q3EQ11Q3kO2Q10Q11Q12Q5~O1Q3kO3eS60Q19Q19Q19Q19Q19Q5DQ4IQ4@O1Q5FQ4NQ19O1Q4OQ4PQ19O1Q4QQ4RQ4RQ4SQ5LQ4[Q4RO1Q4TQ4PQ19O1Q4QQ4RQ4RQ4SQ4UQ19Q4`Q19Q5PQ4^Q19Q5TQ4\Q19Q1DQ1KQ1EQ5WO1O1O1S61O2O3O3Q4XQ5YO4Q4ZO7O8Q4bQ4dpB212LpB212MpB212NpB012OpB012PpB012]pB012^pB012_Q19Q19Q19Q19Q19Q5\Q1;Q1lQ5]Q45Q5SQ61O2S62O2Q5aO2pB1000pB112OpB112PpB112]pB112^pB112_f0Q1WQ1Xp+022O1O1S63Q1oQ1Xp+022O1O1S64Q1tQ1up+022O1O1S65Q1WfkO1Q1ofkO1ffO6pB212QQ1;Q1lQ1mQ5MQ1lQ1lQ1mQ1nQ1oQ1XQ5~O1S66O1S67O2Q1WQ66O1S68O2S69Q1tQ1uQ5~O1O1S6:O2O2Q62O2Q1lQ1mQ5MQ1lQ1lQ1mQ1nQ1oQ1Xp+021O1O1O2Q1WQ1Xp+021O1O1O2Q1tQ1up+021O1O1S6;O2O2Q5`O2O2eQ1;Q1lQ1mQ5MQ5bQ5~O1O2S6<Q62O2Q1lQ1mQ5MQ5bp+021O1O2S6=Q5`O2O2eQ1;Q1lQ6<Q45Q5SQ5eQ3kO1O2O2Q1lQ6=Q5fO2O2eO7g02e>p+022Q5~Q60Q52Q1VQ5~O1S6>Q1:Q1;Q68Q1[O2S6?Q1:Q19Q1:Q1;Q1<Q1\Q1XQ3jQ3`Q3^Q3_Q3`p+022Q3aQ3bQ3cQ3dQ3eQ3TQ3UQ18p+022O1fHO2fGO2S6@Q3fQ1<O1O2Q3fQ1<O1O2Q4sf:O1O2Q1lQ1<Q4tf:O1O2O2Q4uQ1yQ1jQ6@O1S6AO1Q1<Q4yf:O1O3O2O2fkO2Q4rf:O1O2S6BQ3UQ18Q6BO1Q1<O2O2Q3kO2S6CO1f0O2S6DO2Q1>Q6DQ1^O2O2S6EpB1121S6FQ1:Q19Q1:Q1;Q1<Q1_Q1`Q18Q6CO1O1f0O2S6GO2Q1>Q6GQ1^O2O2S6HpB1121S6IQ1:Q1:Q1;Q1<Q1bQ1`Q18Q5~O1S6JO1S6KO1S6LO2Q1;Q6LQ1eQ6KO1S6MO2O2S6NQ1:Q1:Q1;Q1<Q1gQ6KO1S6OO2Q1;Q6OQ6MO2O2S6PQ1:Q10Q19Q1iQ1jQ6JO1S6QO1Q1DQ1FO1O3S6RQ1:Q1;Q69Q1sO2S6SQ1:Q1;Q6:Q1vO2S6TQ1:Q1;Q1<Q1wQ66O1O2S6UQ1xQ1yQ6QO1O1S6VO2S6WO2S6XO2S6YO2S6ZO2S6[O2S6\O2S6]O2S6^O2Q52Q1;Q1<Q1ofjO1O2S6_Q1:Q1;Q1<Q1WfjO1O2S6`Q1;Q1<Q6;O2S6aO2S6bQ5<Q5=f0Q1ofkO1f^O2pB212QQ52Q6`Q6aQ5<Q5=f0Q1WfkO1fZO2pB212QQ5<Q5=f0Q65fxO2pB212QO4O4Q1:Q6_Q6bO2eQ1:Q1;Q1<Q67O2Q1:Q1;Q1<Q68O2Q1;Q1<Q6:O2O2O2eQ6>eQ52Q6?Q6^Q19Q4GQ4@O1Q4IQ4@O1Q5:Q4NQ19O1Q4OQ4PQ19O1Q4QQ4RQ4RQ4SQ4TQ4PQ19O1Q4QQ4RQ4RQ4SQ4UQ19Q4YQ4XQ4\Q19Q1[O2O4Q4ZO7S6cQ4[Q4RO1Q6cO8Q4bQ4dpB212LpB212MpB212NpB012OQ19Q1;f0Q1[O2Q1;f1Q1[O2pB1000pB112Of0Q1WfkO1fNO2pB212QQ1;Q1WfjO1Q1[O2eQ6?eQ52Q6FQ6]Q19Q3}Q3KQ1\Q1Xp+022O1O1Q3KQ1:Q1;Q1<f0f1O1O2Q1>f0f1O1Q1^O2O2i2b1zpB012bp+01_f0O1Q1\fkO1fVO6Q1:Q1;Q1<Q1\fkf0O2S6dO2Q1>Q6dQ1^O2O2eQ6EepB0121Q52Q6IQ6\Q19p+01[f0O1Q1:Q1;Q1<Q1_Q1`Q18p+022O1O1S6ef0O2S6fO2Q1>Q6fQ1^O2O2eQ6HepB0121Q52Q6NQ6[Q19Q19Q4GQ4@O1Q4IQ4@O1Q4MQ4NQ19O1Q4OQ4PQ19O1Q4QQ4RQ4RQ4SQ5xQ4PQ19O1Q4QQ4RQ4RQ4SQ5;Q4TQ4PQ19O1Q4QQ4RQ4RQ4SQ4UQ19Q4YQ4XQ4WO4Q4ZO7O7S6gQ4[Q4RO1Q6gO8Q4bQ4dpB212LpB212MpB212NpB012OpB012PS6hQ19Q19Q1:Q1=Q1;f0f1O2O2Q1:Q4kQ1;f1f2O2O2pB1000pB112OpB112PS6if0Q1eQ6eO1S6jQ1bQ6eO1p+01WO3pB212QQ1:Q1;Q1<Q1bQ1`Q18p+021O1O1S6kO1S6lO2Q1;Q6lQ1eQ6kO1S6mO2O2eQ6NeQ52Q6PQ6ZQ6hQ6if0Q6jQ1gQ6eO1p+01SO3pB212QQ1:Q1;Q1<Q1gQ6kO1S6nO2Q1;Q6nQ6mO2O2eQ6PeQ52Q6RQ6Yp+01NQ10Q19Q1ig02g1S6og02hOS6pQ6oQ6pQ6oQ6pQ6oQ6pQ6oQ3fQ1<O1g02j0S6qQ1jQ18p+021O1O1S6rO1g02kRS6sQ6rO1g02m3S6tQ6rO1g02nUS6uQ6rO1Q1yQ6rO1S6vQ1iQ6rO1O7S6wO1Q3fQ1<O1Q6sQ6wO1Q6tQ6wO1Q6uQ6wO1Q1yQ6wO1Q1iQ6wO1O7S6xO1Q6qQ6xO1Q4sf9O1Q6tQ6xO1Q6uQ6xO1Q1yQ6xO1Q1iQ6xO1O7S6yO1Q6qQ6yO1Q6sQ6yO1Q6tQ6yO1Q5|Q1yQ6yO1Q1iQ6yO1O7S6zO1Q6qQ6zO1Q6sQ6zO1Q6tQ6zO1Q6uQ6zO1Q4uQ6vQ1<Q4yf9O1O3Q1iQ6zO1O7S6{O1Q1DQ1FO1O3eQ6ReQ52Q6SQ6XQ19Q19Q19Q19Q4HQ4IQ4@O1Q4JQ19Q4JQ19Q4LQ19O1f2Q4KQ19f3O2O4f1Q4JQ19Q4LQ19O1f4Q4JQ19Q5Ef4Q4LQ19O1O4O4O4Q4NQ19O1Q4OQ4PQ19O1Q4QQ4RQ4RQ4SQ4TQ4PQ19O1Q4QQ4RQ4RQ4SQ4UQ19Q5IQ4XQ4`Q19Q5GQ19Q5HQ4VQ19Q1EQ5JO1O2O3Q4VQ19Q1KQ1EQ1FO1O1O2O3S6|O4Q4ZO7Q4[Q4RO1Q4OQ4PQ19O1Q4QQ4RQ4RQ4SQ4TQ4PQ19O1Q4QQ4RQ4RQ4SQ4UQ19Q6|Q4XQ4\Q19Q1sO2S6}O4Q4ZO7Q4[Q4RO1Q4TQ4PQ19O1Q4QQ4RQ4RQ4SQ4UQ19Q5IQ4XQ6}O4Q4ZO7O8O8Q4bQ4dpB212LpB212MpB212NpB012OpB012PpB012]pB012^Q19Q19Q19Q19Q1;Q5ZQ1lQ5[f2O2O2Q1;Q1lQ5_f3O2Q1sO2Q1;Q1lQ1mQ1nf2O2f3O2Q1sO2pB1000pB1000pB112OpB112PpB112]pB112^f0Q64Q63Q1WfkO1Q1ofkO1ffp+01KO6pB212QQ1;Q1lQ1mQ1nQ1ofjO1O2Q1WfjO1O2Q1sO2eQ6SeQ52Q6TQ6WQ19Q4GQ4@O1Q4IQ4@O1Q5:Q4NQ19O1Q4OQ4PQ19O1Q4QQ4RQ4RQ4SQ4TQ4PQ19O1Q4QQ4RQ4RQ4SQ4UQ19Q4YQ4XQ4\Q19Q1vO2O4Q4ZO7S6~Q4[Q4RO1Q6~O8Q4bQ4dpB212LpB212MpB212NpB012OQ19Q1;f0Q1vO2Q1;f1Q1vO2pB1000pB112Of0Q65p+01GO2pB212QQ1;Q6;Q1vO2eQ6TeQ52Q6UQ6VfQQ1;Q1<Q1wfjO1O2eQ6Ueg0303p,4HdynQ3VfFQ3WQ1HQ6vQ1<f9p+01Af0f>g031WS70Q3NQ4pO1Q4qQ4pf9O2Q4nQ3VfFQ3WQ1HQ19Q1yQ6AQ4oO2pB012TO5f8O4S71O<Q1xQ1yQ6{O1O1eQ6VeO4O4O4O4O4O4O4O4O4O4fDQ15Q16g0323S72Q2tQ72Q2tQ72Q2tQ17Q18p+021O1O1S73O1Q1IQ73O1Q1PQ73O1fGQ16Q73O1g033QS74Q73O1O6S75O1Q1IQ75O1Q1PQ75O1Q1?Q75O1fFQ74Q75O1O6S76O1Q1IQ76O1Q1PQ76O1Q1<Q16Q76O1Q74Q76O1O6S77O1O1eQ15Q16Q17Q6JO1S78O1O1eQ4GQ4@O1Q4IQ4@O1Q4LQ19O1Q4NQ19O1Q4TQ4PQ19O1Q4QQ4RQ4RQ4SQ4UQ19Q4]Q4XQ4]O4Q4ZO7Q4bQ4dpB212LpB212MpB212NQ1;Q1<Q1<O2f0pB212QQ1;Q1<Q1?Q77O1O2eQ1;Q1<Q1?Q78O1O2eQ19Q4GQ4@O1Q4IQ4@O1Q5:Q4NQ19O1Q4OQ4PQ19O1Q4QQ4RQ4RQ4SQ5xQ4PQ19O1Q4QQ4RQ4RQ4SQ4TQ4PQ19O1Q4QQ4RQ4RQ4SQ4UQ19Q4]Q5VQ4YO4Q4ZO7S79Q4TQ4PQ19O1Q4QQ4RQ4RQ4SQ4UQ19Q4YQ4XQ4\Q19Q1OO2O4Q4ZO7O7S7:Q4[Q4RO1Q7:O8Q4bQ4dpB212LpB212MpB212NpB012OQ19Q1:Q1>Q1<f0O2S7;Q1;f0Q1OO2O2Q1:Q1>Q1<f1O2S7<Q1;f1Q1OO2O2pB1000pB112Of0Q1IQ17Q18p+022O1O1S7=O1p+01lO2pB212QQ1:Q1>Q1<Q1IQ77O1S7>O2Q1;Q7>Q1OO2O2eQ1:Q1>Q1<Q1IQ78O1S7?O2Q1;Q7?Q1OO2O2eQ19Q4GQ4@O1Q4IQ4@O1Q5:Q4NQ19O1Q4OQ4PQ19O1Q4QQ4RQ4RQ4SQ5xQ4PQ19O1Q4QQ4RQ4RQ4SQ79Q4TQ4PQ19O1Q4QQ4RQ4RQ4SQ4UQ19Q4YQ4XQ4\Q19Q1UO2O4Q4ZO7O7S7@Q4[Q4RO1Q7@O8Q4bQ4dpB212LpB212MpB212NpB012OQ19Q1:Q7;Q1;f0Q1UO2O2Q1:Q7<Q1;f1Q1UO2O2pB1000pB112Of0Q1PQ7=O1p+01kO2pB212QQ1:Q1>Q1<Q1PQ77O1S7AO2Q1;Q7AQ1UO2O2eQ1:Q1>Q1<Q1PQ78O1S7BO2Q1;Q7BQ1UO2O2eg034op,4HdynfFQ3WQ1HQ6vf9p+01Af0Q71f1O:O9O5i2c4HWFCpB212cpB212\pB212VpB212\pB212VpB012\n0112B01020101f0O1pB212\pB2128Q1zp+01iQ3XQ3IQ4}Q3\Q3]Q3^Q3_Q3`p+01iQ3aQ3bQ3cQ3dQ3eQ4vQ3fQ1<O1O2Q3fQ1<O1O2Q4sf1O1O2Q1lQ1<Q4tf1O1O2O2Q4uQ4xQ1<Q4yf1O1O3O2O2fbO2Q4rf1O1O2S7CQ3hO2O1Q3ip+01jQ3jQ3`Q7CQ3UQ18Q7CO1Q1<O2O2Q3kO2O2n0100000020101O2epB012[i2d2o1pB012df0O1Q10Q3NQ4pO1Q4[Q4pO1Q4nQ3Vf;Q3WQ1HQ19Q1yQ1jQ3TQ3UQ18p+01gO1f=O2f<O2O1Q4oO2pB012TO5O3g036ZQ1zp+01gQ3lO2Q4GQ4@O1Q4IQ4@O1Q4LQ19O1Q4NQ19O1Q4TQ4PQ19O1Q4QQ4RQ4RQ4SQ4UQ19Q4]Q4XQ4_O4Q4ZO7Q4bQ4dpB212LpB212MpB212NQ1;Q1<Q3WO2S7Df0pB212QQ7Dg0379Q3Vf=Q3WQ1HQ4{f0f4Q70Q3NQ4pO1Q4[Q4pO1Q4|f1O4O8i2e4Hc19pB212eO2pB012[n10112Z01021112T01f0O1pB212[i2f2R1pB212fi2g3HLBpB212gQ1zp+01cQ3NQ3RQ3IQ3SQ3TQ3UQ18p+01cO1f9O2f8O2S7EQ3Vf8Q3WQ1HQ1<O6Q3JQ3PQ3QQ3If0Q3JQ3OQ19Q3If1Q3JQ19Q19Q3If1Q3XQ3IQ3[Q3\Q3]Q3^Q3_Q3`p+01jQ3aQ3bQ3cQ3dQ3eQ3TQ3UQ18p+01jO1f@O2f?O2Q3fQ1<O1O2Q3fQ1<O1O2f0O2f2O2f4O2O2fcO2f1O2S7FQ3hO2O1Q3ip+01kQ3jQ3`Q7FQ3UQ18Q7FO1Q1<O2O2Q3kO2O2n0100000020001n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3ln10112200021112>00O2ei2h6HguardpB212hi2i3Hg7pB212ii2j3Hp7pB012ji2k5HhvgepB012kf1f0O2n2001000010121000000i2l4Hls1pB212lQ1zp+01\Q3NQ3RQ3IQ3SQ3TQ3UQ18p+01\O1f2O2f1O2Q3Vf1Q3WQ1HQ1<O6Q3JQ3PQ3QQ3If0Q3JQ3OQ19Q3If1Q3JQ19Q19Q3If1Q3XQ3IQ3[Q3\Q3]Q3^Q3_Q3`p+01cQ3aQ3bQ3cQ3dQ3eQ7EQ3fQ1<O1O2Q3fQ1<O1O2f0O2f2O2f4O2O2f\O2f1O2S7GQ3hO2O1Q3ip+01dQ3jQ3`Q7GQ3UQ18Q7GO1Q1<O2O2Q3kO2O2n0100000020001n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3ln10112200021112>00O2epB012IpB012ApB012@f1f0O2n200112>01012112b12bf0O1pB212Ii2m2LZpB212mi2n3E0bpB012ni2o3E39pB012of1f0O2n2001000010121000000pB012Vi2p5EholdpB012pf1f0O2n2001000010121000000pB012Vi2q3EinpB012qf1f0O2n2001000010121000000i2r2W4pB012ri2s2W3pB012sf1f0O2n2001000010121000000pB012Vi2t2W2pB012tf1f0O2n2001000010121000000pB012Vi2u2W1pB012uf1f0O2n2001000010121000000pB012CpB012DpB012EpB012FpB012GpB012HpB012BpB0124pB0123f2f1f0O3Q19Q3KQ3nQ10Q2yg038Sf2f1f0O3Q3pO3Q2~Q2~Q2~Q2~Q2~g03:2pB012CpB012DpB012EpB012FpB012GpB012HpB012BpB0124pB0123f2f1f0O3i2v1li2w4havei2x4lensn0112v01023112w12x12B3112w12x12Bf0f6f5f4f3f2O6pB212Hi2y2LGpB212ypB212CpB212DpB212EpB212FpB212GQ1zfiQ2yQ3IQ2{Q3JQ19Q3KQ3IQ3MQ3NQ3RQ3IQ3SQ3TQ3UQ18fnO1f1O2f0O2Q3Vf0Q3WQ1HQ1<O6Q3JQ3PQ3QQ3If0Q3JQ3OQ19Q3If1Q3JQ19Q19Q3If1Q3XQ3IQ3[Q3\Q3]Q3^Q3_Q3`fuQ3aQ3bQ3cQ3dQ3eQ3TQ3UQ18fuO1f8O2f7O2Q3fQ1<O1O2Q3fQ1<O1O2f0O2f2O2f4O2O2f9O2f1O2S7HQ3hO2O1Q3ifvQ3jQ3`Q7HQ3UQ18Q7HO1Q1<O2O2Q3kO2O2n0100000020001n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3ln10112200021112>00n200112200012112@12AQ3mQ3_Q3`flQ3TQ3UQ18flO1f2O2f1O2O2f0O2O1n0112200023112312412B3012312412BO2eQ1zfiQ1{fjfiO2O2ei2z2HlpB012zi2{2HbpB012{f1f0O2n2001000000121000000pB012Vi2|2HhpB012|f1f0O2n2001000000121000000pB212Vi2}4HambpB012}i2~5HholdpB012~f1f0O2n2001000000121000000pB012Vi304Hl24pB0130f1f0O2n2101000000121000000pB012Vi314Hh24pB0131f1f0O2n2111000000121000000pB012Vi325HsanepB0132f1f0O2n2011000000121000000pB012Vi336HwhavepB0133f1f0O2n2011000000121000000pB012Vi346HwnextpB0134f1f0O2n2011000000121000000pB012Vi355HwinbpB0135f1f0O2n2011000000121000000pB012Vi366HbytespB0136f1f0O2n2011000000121000000pB012Vi373H39pB0137f1f0O2n2011000000121000000pB012Vi382HppB0138f1f0O2n2011000000121000000pB212Vi396HndistpB0139i3:5HnlenpB013:i3;4Hbh0pB013;i3<5Hpre7pB013<i3=5HlenspB013=i3>5HcorepB013>i3?2HmpB013?i3@1qpB013@i3A1cpB013Ao").
Qed.

(** [inf_TABLE14] with the LENLENS tail discharged.  The b_nlen/b_ndist
    bounds at the tail are CONSTRUCTED here ([bits_of_range 5] on the two
    5-bit reads), not carried — TABLE is where they are born. *)
Lemma reach_TABLE14 :
  forall c q,
    q_mode q = M_TABLE ->
    CoreFacts q ->
    lens_ok (b_lens (s_bld (q_st q))) ->
    arm_ok q (inf_TABLE14 c q).
Proof.
  ltac2:(KReplay.run1 (kr_t_StepReach14 ()) [] "p%1p%2p%3p%4p%5p%6p'2g0000g001Pg002oS10g003IS11g004gS12f0O1g03:NS13O3g007cS14f1O1g009FS15g00:hS16g00<FS17g00=cS18f2O1O1O1O1f1Q14f3O1g00?]S19g00IWS1:f4O1Q19g00@8S1;g00K7S1<g00LVS1=f4O1O1S1>g00DMS1?g00DkS1@Q1@Q1@g00GSS1AQ1Ag00EPS1BO1O1S1CO1S1DO1O1O1S1EO2Q19g00??S1FQ19Q1;g00@TS1Gg00N2S1HQ1=f5O1f0O2S1IO2g00A2S1JQ1IQ1?Q1AQ1AQ1AQ1AQ1AQ1AQ1CO1S1KO1S1LO1S1MO1O1S1NO1O1S1OO2O2i201jpB1120Q19Q1FQ19Q1;Q1Gg00OOS1Pg00PlS1QQ18f5O1O1f0O2S1RO2Q1JQ1RQ1OO2O2pB1120Q19Q19Q1;Q1Gg00RIS1SQ1QQ18f4O1O1S1TO1S1UO2Q1;Q1Ug00ShS1VQ1TO1S1WO2O2Q19Q19Q1;Q1Gg00UGS1XQ1TO1S1YO2Q1;Q1YQ1WO2O2Q19Q10Q1Fg00VfS1Zg00XDS1[Q18f4O1O1S1\O1Q1?Q1BO1O3Q19Q1;g00YaS1]g00Z>S1^Q1?Q1KO1S1_g00Z[S1`Q1=f4O1O1O2Q1>O2Q1?Q1AQ1AQ1AQ1AQ1@Q1AQ1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q1BO1O1S1aO1S1bO1O1S1cO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1dO1O1O1O1O1O1O1S1eO2Q19Q1;g00\:S1fg00]XS1gf4O1O1Q1?Q1@Q1@Q1@Q1dO1O1O1O1S1hO2Q19Q1;Q1Gg00_4S1iQ1=f4O1O1O2g00`SS1jg00b4S1kQ1\O1O1O2O2O2O2O2O2O2O2O2g00cSS1lf5g03;lS1mf6f5O2O2f0Q1:f6O1Q19Q1;Q1<Q1=f7O1O1S1nQ1EO2Q19Q1FQ19Q1;Q1GQ1HQ1=f8O1f0O2S1oO2Q1JQ1oQ1OO2O2pB1120Q19Q1FQ19Q1;Q1GQ1PQ1QQ18f8O1O1S1pf0O2S1qO2Q1JQ1qQ1OO2O2pB1120Q19Q19Q1;Q1GQ1SQ1QQ18f7O1O1S1rO1S1sO2Q1;Q1sQ1VQ1rO1S1tO2O2Q19Q19Q1;Q1GQ1XQ1rO1S1uO2Q1;Q1uQ1tO2O2Q19Q10Q1FQ1ZQ1[Q18f7O1O1S1vO1Q1?Q1BO1O3Q19Q1;Q1]Q1^Q1_Q1`Q1=f7O1O1O2Q1nO2Q1eO2Q19Q1;Q1fQ1gf7O1O1Q1hO2Q19Q1;Q1GQ1iQ1=f7O1O1O2Q1jQ1kQ1vO1O1O2O2O2O2O2O2O2O2O2Q19Q1;Q1<Q1=f8O1O1S1wQ1EO2Q19Q1FQ19Q1;Q1GQ1HQ1=f9O1f0O2S1xO2Q1JQ1xQ1OO2O2pB1120Q19Q1FQ19Q1;Q1GQ1PQ1QQ18f9O1O1f0O2S1yO2Q1JQ1yQ1OO2O2pB1120Q19Q19Q1;Q1GQ1SQ1pO1S1zO2Q1;Q1zQ1VQ1pO1S1{O2O2Q19Q19Q1;Q1GQ1XQ1pO1S1|O2Q1;Q1|Q1{O2O2Q19Q10Q1FQ1ZQ1[Q18f8O1O1S1}O1Q1?Q1BO1O3Q19Q1;Q1]Q1^Q1_Q1`Q1=f8O1O1O2Q1wO2Q1eO2Q19Q1;Q1fQ1gf8O1O1Q1hO2Q19Q1;Q1GQ1iQ1=f8O1O1O2Q1jQ1kQ1}O1O1O2O2O2O2O2O2O2O2Q1lf9Q1mf:f9O2O2f0Q1;Q1<Q1=f:O1O1Q1EO2Q19Q1FQ19Q1;Q1GQ1HQ1=f<O1f0O2S1~O2Q1JQ1~Q1OO2O2pB1120Q19Q1FQ19Q1;Q1GQ1PQ1QQ18f<O1O1S20f0O2S21O2Q1JQ21Q1OO2O2pB1120Q19Q19Q1;Q1GQ1SQ1QQ18f;O1O1S22O1S23O2Q1;Q23Q1VQ22O1S24O2O2Q19Q19Q1;Q1GQ1XQ22O1S25O2Q1;Q25Q24O2O2Q19Q10Q1FQ1ZQ1[Q18f;O1O1S26O1Q1?Q1BO1O3Q19Q1;Q1]Q1^Q1_Q1`Q1=f;O1O1O2Q1<Q1=f;O1O1O2Q1eO2Q19Q1;Q1fQ1gf;O1O1Q1hO2Q19Q1;Q1GQ1iQ1=f;O1O1O2Q1jQ1kQ26O1O1O2O2O2O2O2O2O2O2Q19Q1FQ19Q1;Q1GQ1HQ1=f=O1f0O2S27O2Q1JQ27Q1OO2O2pB1120Q19Q1FQ19Q1;Q1GQ1PQ1QQ18f=O1O1f0O2S28O2Q1JQ28Q1OO2O2pB1120Q19Q19Q1;Q1GQ1SQ20O1S29O2Q1;Q29Q1VQ20O1S2:O2O2Q19Q19Q1;Q1GQ1XQ20O1S2;O2Q1;Q2;Q2:O2O2Q19Q10Q1FQ1ZQ1[Q18f<O1O1S2<O1Q1?Q1BO1O3Q19Q1;Q1]Q1^Q1_Q1`Q1=f<O1O1O2Q1<Q1=f<O1O1O2Q1eO2Q19Q1;Q1fQ1gf<O1O1Q1hO2Q19Q1;Q1GQ1iQ1=f<O1O1O2Q1jQ1kQ2<O1O1O2O2O2O2O2O2O2Q1lf=Q1mf>f=O2O2f0Q1FQ19Q1;Q1GQ1HQ1=f?O1f0O2S2=O2Q1JQ2=Q1OO2O2pB1120Q19Q1FQ19Q1;Q1GQ1PQ1QQ18f@O1O1S2>f0O2S2?O2Q1JQ2?Q1OO2O2pB1120Q19Q19Q1;Q1GQ1SQ1QQ18f?O1O1S2@O1S2AO2Q1;Q2AQ1VQ2@O1S2BO2O2Q19Q19Q1;Q1GQ1XQ2@O1S2CO2Q1;Q2CQ2BO2O2Q19Q10Q1FQ1ZQ1[Q18f?O1O1S2DO1Q1?Q1BO1O3Q19Q1;Q1]Q1^Q1_Q1`Q1=f?O1O1O2Q1<Q1=f?O1O1O2Q1eO2Q19Q1;Q1fQ1gf?O1O1Q1hO2Q19Q1;Q1GQ1iQ1=f?O1O1O2Q1jQ1kQ2DO1O1O2O2O2O2O2O2O2Q19Q1FQ19Q1;Q1GQ1PQ1QQ18fAO1O1f0O2S2EO2Q1JQ2EQ1OO2O2pB1120Q19Q19Q1;Q1GQ1SQ2>O1S2FO2Q1;Q2FQ1VQ2>O1S2GO2O2Q19Q19Q1;Q1GQ1XQ2>O1S2HO2Q1;Q2HQ2GO2O2Q19Q10Q1FQ1ZQ1[Q18f@O1O1S2IO1Q1?Q1BO1O3Q19Q1;Q1]Q1^Q1_Q1`Q1=f@O1O1O2Q1<Q1=f@O1O1O2Q1eO2Q19Q1;Q1fQ1gf@O1O1Q1hO2Q19Q1;Q1GQ1iQ1=f@O1O1O2Q1jQ1kQ2IO1O1O2O2O2O2O2O2Q1lfAQ1mfBfAO2O2f0Q1FQ19Q1;Q1GQ1PQ1QQ18fCO1O1S2Jf0O2S2KO2Q1JQ2KQ1OO2O2pB1120Q19Q19Q1;Q1GQ1SQ2JO1S2LO2Q1;Q2LQ1VQ2JO1S2MO2O2Q19Q19Q1;Q1GQ1XQ2JO1S2NO2Q1;Q2NQ2MO2O2Q19Q10Q1FQ1ZQ1[Q18fCO1O1S2OO1Q1?Q1BO1O3Q19Q1;Q1]Q1^Q1_Q1`Q1=fCO1O1O2Q1<Q1=fCO1O1O2Q1eO2Q19Q1;Q1fQ1gfCO1O1Q1hO2Q19Q1;Q1GQ1iQ1=fCO1O1O2Q1jQ1kQ2OO1O1O2O2O2O2O2O2Q19Q19Q1;Q1GQ1SQ1QQ18fDO1O1S2PO1S2QO2Q1;Q2QQ1VQ2PO1S2RO2O2Q19Q19Q1;Q1GQ1XQ2PO1S2SO2Q1;Q2SQ2RO2O2Q19Q10Q1FQ1ZQ1[Q18fDO1O1S2TO1Q1?Q1BO1O3Q19Q1;Q1]Q1^Q1_Q1`Q1=fDO1O1O2Q1<Q1=fDO1O1O2Q1eO2Q19Q1;Q1fQ1gfDO1O1Q1hO2Q19Q1;Q1GQ1iQ1=fDO1O1O2Q1jQ1kQ2TO1O1O2O2O2O2O2Q1lfEQ1mfFfEO2O2f0Q19Q1;Q1GQ1SQ1QQ18fFO1O1S2UO1S2VO2Q1;Q2VQ1VQ2UO1O2O2Q19Q19Q1;Q1GQ1XQ1QQ18fGO1O1S2WO1S2XO2Q1;Q2XQ1VQ2WO1O2O2Q19Q10Q1FQ1ZQ1[Q18fGO1O1S2YO1Q1?Q1BO1O3Q19Q1;Q1]Q1^Q1_Q1`Q1=fGO1O1O2Q1<Q1=fGO1O1O2Q1eO2Q19Q1;Q1fQ1gfGO1O1Q1hO2Q19Q1;Q1GQ1iQ1=fGO1O1O2Q1jQ1kQ2YO1O1O2O2O2O2O2Q19Q19Q1;Q1GQ1XQ1QQ18fHO1O1S2ZO1S2[O2Q1;Q2[Q1VQ2ZO1O2O2Q19Q10Q1FQ1ZQ1[Q18fHO1O1S2\O1Q1?Q1BO1O3Q19Q1;Q1]Q1^Q1_Q1`Q1=fHO1O1O2Q1<Q1=fHO1O1O2Q1eO2Q19Q1;Q1fQ1gfHO1O1Q1hO2Q19Q1;Q1GQ1iQ1=fHO1O1O2Q1jQ1kQ2\O1O1O2O2O2O2Q1lfIQ1mfJfIO2O2f0Q19Q1;Q1GQ1XQ1QQ18fJO1O1S2]O1S2^O2Q1;Q2^Q1VQ2]O1O2O2Q19Q10Q1FQ1ZQ1[Q18fKO1O1S2_O1Q1?Q1BO1O3Q19Q1;Q1]Q1^Q1_Q1`Q1=fKO1O1O2Q1<Q1=fKO1O1O2Q1eO2Q19Q1;Q1fQ1gfKO1O1Q1hO2Q19Q1;Q1GQ1iQ1=fKO1O1O2Q1jQ1kQ2_O1O1O2O2O2O2Q19Q10Q1FQ1ZQ1[Q18fLO1O1S2`O1Q1?Q1BO1O3Q19Q1;Q1]Q1^Q1_Q1`Q1=fLO1O1O2Q1<Q1=fLO1O1O2Q1eO2Q19Q1;Q1fQ1gfLO1O1Q1hO2Q19Q1;Q1GQ1iQ1=fLO1O1O2Q1jQ1kQ2`O1O1O2O2O2Q1lfMQ1mfNfMO2O2f0Q10Q1FQ1ZQ1[Q18fNO1O1O1Q1?Q1BO1O3Q19Q1;Q1]Q1^Q1_Q1`Q1=fOO1O1O2Q1<Q1=fOO1O1O2Q1eO2Q19Q1;Q1fQ1gfOO1O1Q1hO2Q19Q1;Q1GQ1iQ1=fOO1O1O2Q1jQ1kQ1[Q18fOO1O1O1O1O2O2O2Q19Q1;Q1]Q1^Q1_Q1`Q1=fPO1O1O2Q1<Q1=fPO1O1O2Q1eO2Q19Q1;Q1fQ1gfPO1O1Q1hO2Q19Q1;Q1GQ1iQ1=fPO1O1O2Q1jQ1kQ1[Q18fPO1O1O1O1O2O2Q1lfQQ1mfRfQO2O2f0Q1;Q1]Q1^Q1_Q1`Q1=fRO1O1O2Q1<Q1=fRO1O1O2Q1eO2Q19Q1;Q1fQ1gfSO1O1Q1hO2Q19Q1;Q1GQ1iQ1=fSO1O1O2Q1jQ1kQ1[Q18fSO1O1O1O1O2O2Q19Q1;Q1fQ1gfTO1O1Q1hO2Q19Q1;Q1GQ1iQ1=fTO1O1O2Q1jQ1kQ1[Q18fTO1O1O1O1O2Q1lfUQ1mfVfUO2O2f0Q1;Q1fQ1gfVO1O1Q1hO2Q19Q1;Q1GQ1iQ1=fWO1O1O2Q1jQ1kQ1[Q18fWO1O1O1O1O2Q19Q1;Q1GQ1iQ1=fXO1O1O2Q1jQ1kQ1[Q18fXO1O1O1O1Q1lfYQ1mfZfYO2O2f0Q1;Q1GQ1iQ1=fZO1O1O2Q1jQ1kQ1[Q18f[O1O1O1O1fUQ1:f\O1Q19Q1;Q1GQ1`Q1=f]O1O1O2Q19Q1;Q1GQ1<Q1=f]O1O1O2Q1;Q1GQ1fQ1gf]O1O1O2O2Q1lf^Q1mf_f^O2O2f0Q1;Q1GQ1`Q1=f_O1O1O2Q19Q1;Q1GQ1<Q1=f`O1O1O2Q1;Q1GQ1fQ1gf`O1O1O2O2Q19Q1;Q1GQ1<Q1=faO1O1O2Q1;Q1GQ1fQ1gfaO1O1O2Q1lfbQ1mfcfbO2O2f0Q1;Q1GQ1<Q1=fcO1O1O2Q1;Q1GQ1fQ1gfdO1O1O2g03=QS2aQ1?Q1AQ1aO1O1S2bQ1=feO1O2g03>oS2cg016DS2dQ2cf0O2Q10Q2cQ2aQ2bQ1=ffO1O2f0O3Q2cQ10Q2cQ2aQ2bQ1=fhO1O2f0O3Q1lfiQ2cg016^S2ef1g01CTS2fQ2eg03@KS2gg03@hS2hQ1?Q1AQ1@Q1@Q1@Q1@Q1KO1O1O1O1O1O1S2iQ1]g03AES2jQ1?Q1@Q1AQ1BO1O1S2kO1S2lf0O2Q1?Q1@Q1NO1O1S2mO2S2nO2Q2hQ1?Q1AQ1bO1O1S2oQ1]Q2jQ2lg03BgS2pQ2lf0O2S2qO2Q1?Q1BO1O2S2rO2O2g01DoS2sg01FPS2tg01ILS2ug01JkS2vfjg03DJS2wg03EkS2xg03GLS2yQ18fjO1Q2nO2Q2rO2Q1]Q2jQ1?Q1CO1S2zQ2pQ2lQ2qO2S2{O2Q2zO2O2O2Q2pQ2zQ2{O2O2S2|g03HlS2}O2O1g00e4S2~fkg01XiS30Q2vQ2|g01@SS31Q18Q2|O1Q1GO2O2g006ES32O2O2n0100000020101g01]EQ2ufjf0O2O1i211xi221bn0112100021112210122O2i233EnbpB1123f1g01^fS33Q10Q2cQ2aQ2bQ1=fiO1O2S34g03JTf0O1O3g03L0Q2bQ1=fjO1f1f0O4Q1;Q2bQ1<f1O1O2g03MTQ2bQ1=fkO1f2g020JS35g01m4S36O1g020jS37Q36O1g022FS38Q1FO1g022dS39Q1FO1g0260S3:g023fS3;Q1FO1g024QS3<g0250S3=Q3=g025PS3>g026TS3?Q1Fg029KS3@Q1FQ2bO2S3Ag027bS3BQ3@Q1FQ1?Q1MO1S3CO2S3DO4g028IS3EO7g02;4Q3;Q1FO1Q3>O2S3Fg02;Vf0f2Q2dQ2fg02<HS3GO2Q10Q2fg02<hf0f2O2Q3GO3dg02=TQ1FQ1Gf1O3O4S3Hi244__ffpB2124i258__varmappB2125i265__witpB2126Q1;Q2bQ3CO2f0i277__arithpB2127f@f7Q1Fg00oXQ1;Q1GQ1HQ1=flO1f0O2S3IO2Q1JQ3IQ1OO2f]f0O1O3pB0120f`f1O9Q19Q10g018_S3JQ1Hf2O1Q1HQ1=fkO1O1O3Q19Q1;Q1GQ1if2O1O2Q1;Q1<f2O1Q1EO2O2O2Q19Q10Q3JQ1Hf3O1Q1HQ1=flO1O1O3Q19Q1;Q1GQ1if3O1O2Q1;Q1<f3O1Q1EO2O2Q1lfmQ2fQ2eQ2gQ2hQ2iQ1]Q2jQ2lf4O2Q2mO2S3KO2Q2hQ2oQ1]Q2jQ2lQ2pQ2lf4O2S3LO2Q1?Q1BO1O2S3MO2O2Q2sQ2tQ2uQ2vfmQ2wQ2xQ2yQ18fmO1Q3KO2Q3MO2Q1]Q2jQ2zQ2pQ2lQ3LO2S3NO2Q2zO2O2O2Q2pQ2zQ3NO2O2S3OQ2}O2O1Q2~fnQ30Q2vQ3OQ31Q18Q3OO1Q1GO2O2Q32O2O2n0100000020101O2f0Q10Q3JQ1Hf5O1Q1HQ1=fnO1O1O3Q19Q1;Q1GQ1if6O1O2Q1;Q1<f6O1Q1EO2O2Q19Q1;Q1GQ1if7O1O2Q1;Q1<f7O1Q1EO2Q1lfqQ2fQ2eQ2gQ2hQ2iQ1]Q2jQ2lf8O2Q2mO2S3PO2Q2hQ2oQ1]Q2jQ2lQ2pQ2lf8O2S3QO2Q1?Q1BO1O2S3RO2O2Q2sQ2tQ2uQ2vfqQ2wQ2xQ2yQ18fqO1Q3PO2Q3RO2Q1]Q2jQ2zQ2pQ2lQ3QO2S3SO2Q2zO2O2O2Q2pQ2zQ3SO2O2S3TQ2}O2O1Q2~frQ30Q2vQ3TQ31Q18Q3TO1Q1GO2O2Q32O2O2n0100000020101O2f0Q1;Q1GQ1if9O1O2Q1;Q1<f:O1Q1EO2g03O8Q2bQ1=ftO1f;f:O4Q1;Q1`f;O1Q1`Q1=ftO1O1O2g03PbQ2bQ1=fuO1f<f;O4Q19Q10Q1FQ1]Q1^Q1_Q1`f<O1O2Q1<f<O1O2Q1]Q1^Q1_Q1`Q1=fuO1O1S3UO2Q1<Q1=fuO1O1S3VO2O3Q19Q1;Q3VQ1<f<O1O2Q1;Q1GQ3UO2Q1;Q1GQ1`f=O1O2pB1000O2O2Q19Q10Q1FQ1]Q1^Q1_Q1`f=O1O2Q1<f=O1O2Q1]Q1^Q1_Q1`Q1=fvO1O1S3WO2Q1<Q1=fvO1O1S3XO2O3Q19Q1;Q3XQ1<f=O1O2Q1;Q1GQ3WO2Q1;Q1GQ1`f>O1O2pB1000O2Q1lfwQ2fQ2eQ2gQ2hQ2iQ1]Q2jQ2lf>O2Q2mO2S3YO2Q2hQ2oQ1]Q2jQ2lQ2pQ2lf>O2S3ZO2Q1?Q1BO1O2S3[O2O2Q2sQ2tQ2uQ2vfwQ2wQ2xQ2yQ18fwO1Q3YO2Q3[O2Q1]Q2jQ2zQ2pQ2lQ3ZO2S3\O2Q2zO2O2O2Q2pQ2zQ3\O2O2S3]Q2}O2O1Q2~fxQ30Q2vQ3]Q31Q18Q3]O1Q1GO2O2Q32O2O2n0100000020101O2f0Q10Q1FQ1]Q1^Q1_Q1`f?O1O2Q1<f?O1O2Q1]Q1^Q1_Q1`Q1=fxO1O1O2Q1<Q1=fxO1O1O2O3Q19Q1;Q1<Q1=fyO1O1Q1<f@O1O2Q1;Q1GQ1`Q1=fyO1O1O2Q1;Q1GQ1`fAO1O2pB1000O2Q19Q1;Q1<Q1=fzO1O1Q1<fAO1O2Q1;Q1GQ1`Q1=fzO1O1O2Q1;Q1GQ1`fBO1O2pB1000Q1lf{Q2fQ2eQ2gQ2hQ2iQ1]Q2jQ2lfBO2Q2mO2S3^O2Q2hQ2oQ1]Q2jQ2lQ2pQ2lfBO2S3_O2Q1?Q1BO1O2S3`O2O2Q2sQ2tQ2uQ2vf{Q2wQ2xQ2yQ18f{O1Q3^O2Q3`O2Q1]Q2jQ2zQ2pQ2lQ3_O2S3aO2Q2zO2O2O2Q2pQ2zQ3aO2O2S3bQ2}O2O1Q2~f|Q30Q2vQ3bQ31Q18Q3bO1Q1GO2O2Q32O2O2n0100000020101O2f0Q1;Q1<Q1=f|O1O1Q1<fCO1O2Q1;Q1GQ1`Q1=f}O1O1O2Q1;Q1GQ1`fEO1O2S3cpB1000f0fNO1Q3cg03RGS3dQ2lfFQ35Q36O1Q37Q36O1Q38Q1FO1Q39Q1FO1Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ3@Q1FQ1GO2S3eQ3BQ3@Q1FQ2lO2S3fO4Q3EO7Q3FQ3HpB2124pB2125pB2126Q1;Q1GQ2lO2f0pB2127S3gO3Q19Q1;Q1GQ2jQ2lfFO2S3hO2Q1JQ3hg03SoQ1?Q1AQ1BO1O1Q2lO2S3iO2O2Q3dQ2lQ2pQ2lfGO2S3jQ3gO3Q19Q1;Q1GQ2jQ2lQ3jO2S3kO2Q1JQ3kQ3iO2O2Q2gQ2hQ2iQ1]Q2jQ2lfHO2Q2mO2S3lO2Q2hQ2oQ1]Q2jQ2lQ2pQ2lfHO2S3mO2Q1?Q1BO1O2S3nO2O2S3oQ2fQ2fQ1lp+01DQ2fQ2ef0Q2sQ2tQ2uQ2vp+01DQ2wQ2xQ2yQ18p+01DO1Q1]Q2jQ2lfJO2S3pQ2mO2S3qO2Q1]Q2jQ2lQ2pQ2lfJO2S3rO2S3sQ1?Q1BO1O2S3tO2Q1]Q2jQ2zQ2pQ2lQ3rO2S3uO2Q2zO2S3vO2O2Q2pQ2zQ3uO2O2S3wQ2}O2O1Q2~p+01EQ30Q2vQ3wQ31Q18Q3wO1Q1GO2O2Q32O2S3xO2n0100000020101O2f0g02MBS3yQ1:Q2tQ2uQ2vp+01CQ2wQ2xQ2yQ18p+01CO1Q1]Q2jQ2lfIO2Q2mO2S3zO2Q1]Q2jQ2lQ2pQ2lfIO2S3{O2Q1?Q1BO1O2S3|O2Q1]Q2jQ2zQ2pQ2lQ3{O2S3}O2Q2zO2S3~O2O2Q2pQ2zQ3}O2O2S40Q2}O2S41O1S42g02M]g02N5S43Q41O1Q43p+01CO1O2Q3yQ1;Q1GQ1`fIO1O2Q19Q1;Q1Gg01g3S44Q44Q44Q1<fIO1Q2lO2Q2lO2Q2zO2O2S45Q1;Q1GQ1fQ1gp+01CO1O1S46O2S47O2Q1FQ35Q36O1Q37Q36O1g021hS48Q1Ff1O2S49Q39Q1FO1g023BS4:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ3eQ3Bg027?S4;Q1FQ1BO2S4<O4Q3EO7S4=g028iS4>Q3=O1Q4=O8Q3FQ3HpB2124pB2125pB2126i284__x1pB0128S4?Q1FQ1;Q1Gf0O2S4@Q1;Q1Gf1O2S4ApB1000pB1128S4Bf0Q1`fJO1f4O2pB2127Q3yQ45Q47Q1FQ35Q36O1Q37Q36O1Q49Q39Q1FO1Q4:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ3AQ3BQ4<O4Q3EO7Q4>Q3=O1Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ3eQ3Bg029nS4CQ1FQ4CQ1FQ4CQ1FQ4<Q3fO3Q3fO3Q3@Q1FQ2zO2S4DO3S4EO4Q3EO7O8Q3FQ3HpB2124pB2125pB2126pB0128Q1FQ1;Q2bf0O2Q1;Q1GQ44Q44Q44f1Q2lO2Q2lO2Q2zO2S4FO2pB1000pB1128f0Q1<fJO1fHO2pB2127Q4?Q4Bf0Q1fQ1gp+01DO1O1S4GfNO2pB2127O4O4S4HQ19Q1;Q1GQ1`Q1=Q41O1S4IO1S4JO2Q19Q1;Q1GQ1<Q4IO1S4KO2Q1;Q1GQ1fQ1gQ41O1O1S4LO2O2O2eQ42eg02OYp+01CQ41Q13g02Q=S4Mp+01BQ2dQ11Q4MO2Q10Q11Q12Q41O1Q4MO3eg02R[p+01Cf{O2Q1FQ1FQ1FQ1FQ1Fg01lTS4NQ36g02T?g01o5S4OQ1Fg00h_S4PO2S4Qg01m`S4Rg01nLS4SQ1FQ4QQ4OQ1Fg00h@S4TQ4TQ4PO1O1O2S4UO3g01o^S4VO2O2Q35Q36O1O3S4WQ37Q36O1g021JS4XQ1FQ4XQ1FQ48Q1Ff4O2S4Yf2Q38Q1FO1O4f1Q4XQ1FQ48Q1Ff5O2f3Q38Q1FO1O4O4S4ZQ39Q1FO1Q4:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1Fg02:QS4[Q1Fg02TkS4\Q1FQ3@Q1FQ1_O2S4]Q4<O3S4^Q4;Q1FQ1AQ1BO1O2S4_O3S4`g03TLS4aQ4[Q1FQ4\Q1FQ4]Q4;Q1FQ1CO2O3Q4;Q1FQ2kO2O3S4bO4Q3EO7S4cQ4>Q3=O1Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ4[Q1FQ4\Q1FQ3@Q1FQ1?Q1@Q1LO1O1S4dO2S4eQ4[Q1FQ4[Q1FQ4^Q4CQ1FQ4CQ1FQ4CQ1FQ4_Q3fO3Q3fO3Q4DO3O3S4fQ4;Q1FQ1@Q1BO1O2S4gO3O3S4hQ4CQ1FQ3@Q1FQ1?Q1AQ1AQ1@Q1AQ1@Q1AQ1@Q1AQ1cO1O1O1S4iO1O1S4jO1O1O1O1S4kO2S4lQ3@Q1FQ1?Q1@Q1AQ1AQ4jO1O1O1O1S4mO2O3O3g02UNS4nQ4[Q1FQ4\Q1FQ4eQ4[Q1FQ4bQ4gO3O3Q4CQ1FQ4lQ3@Q1FQ1?Q1AQ1AQ1@Q1AQ1AQ4iO1O1O1O1S4oO1O1S4pO2O3O3S4qO4Q3EO7O8Q3FQ3HpB2124pB2125pB2126pB0128i294__x2pB0129i2:4__x3pB012:i2;4__x4pB012;i2<4__x5pB012<Q1FQ1FQ1FQ1FQ1FQ10Q1FQ1]Q1^Q1_f0O2f1O2S4rQ1]Q1^Q1_f3O2S4sf4O2O3S4tQ1JQ1]Q1^Q4dQ1]Q1]Q1^Q1_f1O2Q44Q44Q44f2Q2lO2Q2lO2Q2zO2O2f3O2O2S4uQ44Q4kQ4mO2S4vO2Q1]Q1^Q4dQ1]Q1]Q1^Q1_f4O2S4wf5O2f3O2O2Q44Q4kQ4pO2S4xO2S4yO2pB1000pB1128pB1129pB112:pB112;pB112<f0Q1<Q1=p+01DO1O1S4zQ1`Q1=p+01DO1O1S4{Q4GQ1<fJO1Q1`fJO1f:O6S4|pB2127Q1JQ1]Q1^Q4dQ1]Q1]Q1^Q1_Q4JO2Q4KO2Q4LO2O2Q4vO2Q1]Q1^Q4dQ1]Q1]Q1^Q1_Q1`Q1=p+01CO1O1O2Q1<Q1=p+01CO1O1O2Q46O2O2Q4xO2S4}O2eQ1JQ1]Q1^Q4dg02V5S4~Q41O1O2S50Q4vO2Q1]Q1^Q4dQ4~p+01CO1O2S51Q4xO2S52O2eQ1JQ1]Q50Q44Q4kg02WWS53Q4MO1O2O2Q1]Q51Q44Q4kQ53Q13O1O2O2S54O2eO8O4Q1lp+01CQ2sQ41O1O2eg02b4Q30Q2vQ40Q31Q18Q40O1Q1GO2O2Q32O2S55p+01CQ2~p+01DQ55O2g02cZp+01CQ55Q13Q32p+01BQ2dQ11Q32O2Q10Q11Q12Q55O1Q32O3eS56Q1FQ1FQ1FQ1FQ1FQ4WQ37Q36O1Q4ZQ39Q1FO1Q4:Q3;Q1FO1Q3<Q3=Q3=Q3>Q4cQ4>Q3=O1Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ4[Q1FQ4hQ4CQ1FQ4lQ3@Q1FQ1?Q1@Q4oO1O1S57O2O3O3Q3BQ4qO4Q3EO7O8Q3FQ3HpB2124pB2125pB2126pB0128pB0129pB012:pB012;pB012<Q1FQ1FQ1FQ1FQ1FQ4tQ1;Q1]Q4uQ44Q4kQ57O2S58O2Q4yO2pB1000pB1128pB1129pB112:pB112;pB112<Q4|pB2127Q1;Q1]Q1^Q4dQ1]Q1]Q1^Q1_Q1`Q1=Q55O1S59O1S5:O2Q1<Q59O1S5;O2S5<Q1fQ1gQ55O1O1S5=O2O2Q58O2Q4}O2eQ1;Q1]Q1^Q4dQ4~Q55O1O2S5>Q58O2Q52O2eQ1;Q1]Q5>Q44Q4kQ53Q32O1O2O2Q54O2eO7g03U3p+01DQ55Q56Q3yQ1:Q55O1S5?Q19Q1;Q5;Q1EO2S5@Q19Q1FQ19Q1;Q1GQ1HQ1=Q3xO1f0O2S5AO2Q1JQ5AQ1OO2O2S5BpB1120S5CQ19Q1FQ19Q1;Q1GQ1PQ1QQ18Q3xO1S5DO1f0O2S5EO2Q1JQ5EQ1OO2O2S5FpB1120S5GQ19Q19Q1;Q1GQ1SQ1QQ18Q55O1S5HO1S5IO1S5JO2Q1;Q5JQ1VQ5IO1S5KO2O2S5LQ19Q19Q1;Q1GQ1XQ5IO1S5MO2Q1;Q5MQ5KO2O2S5NQ19Q10Q1FQ1ZQ1[Q5HO1S5OO1Q1?Q1BO1O3S5PQ19Q1;Q5<Q1eO2S5QQ19Q1;Q5=Q1hO2S5RQ19Q1;Q1GQ1iQ59O1O2S5SQ1jQ1kQ5OO1O1S5TO2S5UO2S5VO2S5WO2S5XO2S5YO2S5ZO2S5[O2S5\O2Q4HQ19Q1;Q1GQ5:O2Q19Q1;Q1GQ5;O2Q1;Q1GQ5=O2O2O2eQ5?eQ3yQ5@Q5\Q1FQ35Q36O1Q37Q36O1Q49Q39Q1FO1Q4:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ4<Q3BQ3@Q1FQ1EO2S5]O4Q3EO7Q4>Q3=O1Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ4EQ3BQ5]O4Q3EO7O8Q3FQ3HpB2124pB2125pB2126pB0128Q1FQ1;f0Q1EO2Q1;Q4FQ1EO2pB1000pB1128f0Q1<fJO1f?O2pB2127Q5@eQ3yQ5CQ5[Q1Fg01dEQ3JQ1HQ1=p+01DO1O1Q3JQ19Q1;Q1Gf0f1O1O2Q1Jf0f1O1Q1OO2O2i2=1zpB012=ftf0O1Q1HfJO1fDO6Q5BepB0120Q3yQ5GQ5ZQ1Ffpf0O1Q5FepB0120Q3yQ5LQ5YQ1FQ1FQ35Q36O1Q37Q36O1Q4XQ1FQ48Q1Ff2O2f1Q38Q1FO1O4Q39Q1FO1Q4:Q3;Q1FO1Q3<Q3=Q3=Q3>g02_XS5^Q3;Q1FO1Q3<Q3=Q3=Q3>Q4=Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ4<Q3BQ4_O4Q3EO7O7S5_Q4>Q3=O1Q5_O8Q3FQ3HpB2124pB2125pB2126pB0128pB0129S5`Q1FQ1FQ19Q4@Q1;f0f1O2O2Q19Q4AQ1;f1f2O2O2pB1000pB1128pB1129S5af0Q1VQ1QQ18p+01DO1O1S5bO1S5cQ1SQ5bO1flO3pB2127Q5LeQ3yQ5NQ5XQ5`Q5af0Q5cQ1XQ5bO1fhO3pB2127Q5NeQ3yQ5PQ5WfcQ10Q1FQ1ZQ1[Q18p+01CO1O1S5dO1Q1?Q1BO1O3eQ5PeQ3yQ5QQ5VQ1FQ1FQ1FQ1FQ4NQ36Q4RQ4SQ1FQ4UQ4SQ1FQ4OQ1FQ4TQ4PO1O2Q4QO3O3Q4VO2Q35Q36O1O3Q37Q36O1Q4XQ1FQ4XQ1FQ4XQ1FQ4Yf4Q38Q1FO1O4f2Q38Q1FO1O4f1Q48Q1Ff3O2O4Q39Q1FO1Q4:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ4`Q4aQ4[Q1FQ4\Q1FQ4]Q4;Q1FQ1KO2O3Q4gO3S5eO4Q3EO7Q4>Q3=O1Q4:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ5eQ3BQ3@Q1FQ1eO2S5fO4Q3EO7Q4>Q3=O1Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ4fQ3BQ5fO4Q3EO7O8O8Q3FQ3HpB2124pB2125pB2126pB0128pB0129pB012:pB012;Q1FQ1FQ1FQ1FQ10Q1FQ4rQ1]Q4sf2O2O3Q1;Q1]Q4wf3O2Q1eO2Q1;Q1]Q1^Q1_f2O2Q44Q44Q44f3Q2lO2Q2lO2Q2zO2O2Q1eO2pB1000pB1000pB1128pB1129pB112:pB112;f0Q4{Q4zQ1<fJO1Q1`fJO1f:f`O6pB2127Q5QeQ3yQ5RQ5UQ1FQ35Q36O1Q37Q36O1Q49Q39Q1FO1Q4:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ4<Q3BQ3@Q1FQ1hO2O4Q3EO7S5gQ4>Q3=O1Q5gO8Q3FQ3HpB2124pB2125pB2126pB0128Q1FQ1;f0Q1hO2Q1;f1Q1hO2pB1000pB1128f0Q4Gf\O2pB2127Q5ReQ3yQ5SQ5Tg03VeS5hQ2zQ3}Q5hQ2lQ3{Q5hQ2lfIf?O3O3O3fVQ1jQ1kQ5dO1O1eQ5TeO4O4O4O4O4O4O4O4O4O4p+01@Q15Q16g0323S5ig00i>S5jQ5iQ3~g00F5S5kQ5iQ5jQ5iQ5jQ17Q18p+01CO1O1S5lO1Q3zg00H8S5mQ5lO1g00ANS5nQ5lO1Q16Q5lO1g033QS5oQ5lO1O6S5pO1Q5kQ5pO1Q3|Q5nQ5pO1Q16Q5pO1Q5oQ5pO1O6S5qO1Q5mQ5qO1Q5nQ5qO1Q16Q5qO1Q5oQ5qO1O6S5rO1Q5kQ5rO1Q5mQ5rO1Q1GQ16Q5rO1Q5oQ5rO1O6S5sO1O1eQ15Q16Q17Q5HO1S5tO1O1eQ1FQ19Q4@Q1Jf0Q1GO2O2S5up-0Q1FQ35Q36O1Q37Q36O1Q4XQ1FQ38Q1FO1f1Q4XQ1FQ38Q1FO1f1Q4XQ1FQ38Q1FO1f1Q49O4O4O4Q39Q1FO1Q4:Q3;Q1FO1Q3<Q3=Q3=Q3>Q5^Q3;Q1FO1Q3<Q3=Q3=Q3>Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ3eQ3BQ4;Q1FQ1bO2S5vO4Q3EO7Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ5vQ4nQ3eO4Q3EO7O7Q4>Q3=O1g03XSQ3;Q1FO1Q3<Q3=Q3=Q3>f3O6O8Q3FQ3HpB2124pB2125pB2126pB0128i2>4__p1pB012>p-0Q1FQ5uf2pB1000pB1128pB112>f0Q19Q1;Q1GQ16Q17Q18p+01FO1O1g00BlS5wf2O1O2S5xO2Q1;Q5xQ1?Q1aO1S5yO2O2f2f1O3pB2127i2?3Hh0pB012?i2@1hpB012@Q1FQ19Q4@Q1Jf0Q5nQ5iQ5jQ5iQ3vQ5kQ5iQ5jQ5iQ5jQ17Q18p+01DO1O1S5zO1Q3qQ5mQ5zO1Q5nQ5zO1Q16Q5zO1Q5oQ5zO1O6S5{O1Q5kQ5{O1Q3tQ5nQ5{O1Q16Q5{O1Q5oQ5{O1O6S5|O1Q5mQ5|O1Q5nQ5|O1Q16Q5|O1Q5oQ5|O1O6S5}O1Q5kQ5}O1Q5mQ5}O1Q1GQ16Q5}O1Q5oQ5}O1O6O1O2O2Q19Q1;Q1GQ16Q5iQ5jQ5iQ1]Q2jQ2zQ2pQ2lQ2pQ2lfKO2S5~O2S60O2Q2zO2S61Q5kQ5iQ5jQ5iQ5jQ17Q18p+01EO1O1S62O1Q1]Q2jQ2lfKO2Q2mO2S63Q5mQ62O1Q5nQ62O1Q16Q62O1Q5oQ62O1O6S64O1Q5kQ64O1Q1]Q2jQ2lQ5~O2Q1?Q1BO1O2S65Q5nQ64O1Q16Q64O1Q5oQ64O1O6S66O1Q5mQ66O1Q5nQ66O1Q16Q66O1Q5oQ66O1O6S67O1Q5kQ67O1Q5mQ67O1Q1GQ16Q67O1Q5oQ67O1O6Q5wf1O1O2S68O2Q1;Q68Q5yO2O2pB1000pB112@eQ1FQ19Q4@Q1Jf0Q5nQ17Q5DO1O1O2O2Q19Q1;Q1GQ16Q17Q18Q30Q2vQ2uQ2vp+01EQ2wQ2xQ2yQ18p+01EO1Q63O2Q65O2Q61O2O2Q2pQ2zQ60O2O2S69Q31Q18Q69O1Q1GO2O2Q32O2O1O1Q5wf1O1O2S6:O2Q1;Q6:Q5yO2O2pB1000pB112@eQ35Q36O1Q37Q36O1Q38Q1FO1Q39Q1FO1Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ3eQ3BQ3eO4Q3EO7Q3FQ3HpB2124pB2125pB2126Q1;Q1GQ1GO2f0pB2127Q1;Q1GQ5nQ5sO1O2eQ1;Q1GQ5nQ5tO1O2eQ1FQ35Q36O1Q37Q36O1Q49Q39Q1FO1Q4:Q3;Q1FO1Q3<Q3=Q3=Q3>Q5^Q3;Q1FO1Q3<Q3=Q3=Q3>Q4=Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ4<Q4nQ3DO4Q3EO7O7S6;Q4>Q3=O1Q5^Q3;Q1FO1Q3<Q3=Q3=Q3>Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ3eQ4nQ4[Q1FQ4<Q3@Q1FQ2mO2O3S6<O4Q3EO7Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ6<Q3BQ3@Q1FQ1?Q1AQ1AQ1AQ1AQ1AQ1DO1O1O1O1O1O1S6=O2O4Q3EO7O7O8Q3FQ3HpB2124pB2125pB2126pB0128Q1FQ19Q4@Q1Jf0Q3CO2O2S6>Q19Q1JQ1GQ1]f1Q2mO2S6?O2Q1;Q6?Q6=O2O2pB1000pB1128f0Q3pf3O2pB2127Q19Q1JQ1GQ5kQ5sO1S6@O2Q1;Q6@Q6=O2O2eQ19Q1JQ1GQ5kQ5tO1S6AO2Q1;Q6AQ6=O2O2eQ1FQ35Q36O1Q37Q36O1Q49Q39Q1FO1Q4:Q3;Q1FO1Q3<Q3=Q3=Q3>Q6;Q4>Q3=O1Q5^Q3;Q1FO1Q3<Q3=Q3=Q3>Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ3eQ4nQ4[Q1FQ4<Q3@Q1FQ1?Q1BO1O2O3S6BO4Q3EO7Q3:Q3;Q1FO1Q3<Q3=Q3=Q3>Q3?Q1FQ6BQ3BQ3DO4Q3EO7O7O8Q3FQ3HpB2124pB2125pB2126pB0128Q1FQ6>Q19Q1JQ1GQ1]f1Q1?Q1BO1O2S6CO2Q1;Q6CQ3CO2O2pB1000pB1128f0Q3sf2O2pB2127Q19Q1JQ1GQ5mQ5sO1S6DO2Q1;Q6DQ3CO2O2eQ19Q1JQ1GQ5mQ5tO1S6EO2Q1;Q6EQ3CO2O2eO9O5n0112201020101i2A2b0pB212AQ1lp+01BQ2fQ2eQ3oQ2sQ2tQ2uQ2vp+01BQ2wQ2xQ2yQ18p+01BO1Q3lO2Q3nO2Q1]Q2jQ2zQ2pQ2lQ3mO2S6FO2Q2zO2O2O2Q2pQ2zQ6FO2O2S6GQ2}O2O1Q2~p+01CQ30Q2vQ6GQ31Q18Q6GO1Q1GO2O2Q32O2O2n0100000020101O2ei2B2B2pB212Bi2C2B1pB212Ci2D2E3pB212DpB012Di2E2E2pB012Ef1f0O2n2001000010121000000i2F1HpB012Fi2G2E1pB012Gf1f0O2n2001000010121000000pB2123i2H2NMpB212Hi2I3N39pB012Ii2J5NholdpB012Jf1f0O2n2001000010121000000pB012Fi2K3NinpB012Kf1f0O2n2001000010121000000pB212Fi2L3E14pB212LpB0123pB0122f0O1Q33Q10Q2cQ34g03Y7f0O1O3g03:2pB0123pB0122f0O1i2M1nn0112M01021112210122f0O1pB2123pB212MQ1lfeQ1mfffeO2O2ei2N2HlpB012Ni2O2HbpB012Of1f0O2n2001000000121000000pB012Fi2P2HhpB012Pf1f0O2n2001000000121000000pB212Fi2Q4HambpB012Qi2R5HholdpB012Rf1f0O2n2001000000121000000pB012Fi2S4Hl24pB012Sf1f0O2n2101000000121000000pB012Fi2T4Hh24pB012Tf1f0O2n2111000000121000000pB012Fi2U5HsanepB012Uf1f0O2n2011000000121000000pB012Fi2V6HwhavepB012Vf1f0O2n2011000000121000000pB012Fi2W6HwnextpB012Wf1f0O2n2011000000121000000pB012Fi2X5HwinbpB012Xf1f0O2n2011000000121000000pB012Fi2Y6HbytespB012Yf1f0O2n2011000000121000000pB012Fi2Z3H39pB012Zf1f0O2n2011000000121000000pB012Fi2[2HppB012[f1f0O2n2011000000121000000pB212Fi2\5HlenspB012\i2]5HcorepB012]i2^2HmpB012^i2_1qpB012_i2`1cpB012`o").
Qed.

(** ** The result: [step_ok14] at every reachable state, ONE residual
    ([DynTblOk] — see its header).  The 29 non-TABLE-chain modes route
    through [step_ok14_reachable], whose two carried callee obligations are
    vacuous off the chain (congruence on the mode); TABLE / LENLENS /
    CODELENS take the discharged arms above. *)
Theorem step_ok14_reach :
  forall c q, ReachSt q -> step_ok14 c q.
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
    try (apply (step_ok14_reachable c q HR);
         [ intros [F|F]; exfalso; congruence
         | intros F; exfalso; congruence ]).
  - (* M_TABLE *)
    unfold step_ok14, inf_step14. rewrite Hm. cbv beta iota.
    exact (reach_TABLE14 c q Hm HCF Hlens).
  - (* M_LENLENS *)
    unfold step_ok14, inf_step14. rewrite Hm. cbv beta iota.
    destruct (Hbld (or_introl eq_refl)) as [Hnl Hnd].
    exact (reach_LENLENS14 c q Hm HCF Hlens (Hl7 eq_refl) Hbh Hnl Hnd).
  - (* M_CODELENS *)
    unfold step_ok14, inf_step14. rewrite Hm. cbv beta iota.
    destruct (Hbld (or_intror eq_refl)) as [Hnl Hnd].
    exact (reach_CODELENS14 c q Hm HCF Hlens Hbh Hnl Hnd (HtblCL eq_refl)).
Qed.

End Knot14.
