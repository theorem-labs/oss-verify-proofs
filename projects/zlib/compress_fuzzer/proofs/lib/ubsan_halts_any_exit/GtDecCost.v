(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import Base.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import ZBitsIn.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import InflateFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import Checksum.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import Inflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import InflateThy.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import StepReach.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import StepPres.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import Chunk.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import Codec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require Import GtInfTotal.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require Import DeclIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require Import ZRepro.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require Import GtDecPump.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_GtDecCost () := "I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6InfCtx00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate5InfSt00I89OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit9GtDecCost6CEntry00I47Corelib4Init5Logic2or00I47Corelib4Init5Logic2eq00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4Mode00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6h_modeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate5s_hdrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4q_stK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0<K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0=C89OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit9GtDecCost8CostStepC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate:inf_TYPEDOC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7ZBitsIn7br_haveC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4q_brC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7ZBitsIn7br_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7ZBitsIn7br_holdI47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7ZBitsIn5br_inC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6o_leftC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4q_obC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate8u_lengthC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate5s_curC89OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit9GtDecPump7CostAuxK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03C47Corelib4Init5Logic8eq_ind_rK47Corelib4Init5Logic2eq01C89OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit9GtDecPump5cpendI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6IState00I47Corelib4Init5Logic3and00K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0FC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7u_extraC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z6shiftlK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0GK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0HK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0IK47Corelib4Init5Logic3and01C47Corelib4Init5Logic6eq_indI47Corelib4Init5Logic5False00I47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C47Corelib4Init5Logic9False_indI47Corelib4Init9Datatypes:comparison00C56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init9Datatypes:comparison03C56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z=mod_pos_boundK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula04I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z6mod_leK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03C56Stdlib6ZArith6BinInt1Z4landC56Stdlib6ZArith6BinInt1Z4onesC56Stdlib6ZArith6BinInt1Z9land_onesC47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6h_lastI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7InfStep00K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7InfStep01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate5qmodeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7qset_brC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7ZBitsIn;br_bytebitsK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0KI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate2NB00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6inf_nbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7ZBitsIn:br_bits_ofC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7ZBitsIn;br_dropbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7qset_stC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate8set_lastK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0>C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7n_flushC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7Z_TREESK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7InfStep02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate;fixedtablesK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0DK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0AC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4qbadC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast>MSG_BLOCK_TYPEC56Stdlib6ZArith6BinInt1Z3mulC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate8set_modeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate5o_putK46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr04K47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op201C89OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit9GtDecCost2CBI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7ZBitsIn2BR00K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate2NB01C89OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit9GtDecCost;inf_nb_brokC89OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit9GtDecCost4brokC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base4zarrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy9inf_nb_okC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate<set_distbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate<set_distcodeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate;set_lenbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate;set_lencodeK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6TblRef02K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6TblRef03K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0NK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate2NB02C89OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit9GtDecCost:CB_qset_brI47Corelib4Init9Datatypes3nat00C47Corelib4Init9Datatypes7nat_indI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast5IfCtx00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast4IfSt00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base6c_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast7f_lcodeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast7f_dcodeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy9chain_fitC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast9lc_chainsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast7f_lmaskC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast9dc_chainsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast7f_dmaskC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast?lcode_two_levelC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast?dcode_two_levelC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base4c_opI47Corelib4Init5Logic2ex00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFastFlcode_len_bounded_uptoC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFastAlcode_index_rangeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast6f_bitsK47Corelib4Init9Datatypes4bool02I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast6IfBody00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast8if_dolenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast4f_inC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy;if_drop_budC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy6if_budC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast7if_dropK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast6IfBody01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast6if_putC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base2u8C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base5c_valI47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast6if_lowC56Stdlib6ZArith6BinInt1Z3ltbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast8if_load1C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast9if_dodistC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast8tbl_fuelC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast;if_refill15C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast6f_holdK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast6IfBody02K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast6IfBody03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast@MSG_LIT_LEN_CODEK46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy<land15_rangeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast9lc_len_okC46Stdlib4Bool4Bool=negb_true_iffC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z7eqb_neqC56Stdlib6ZArith6BinInt1Z;le_gt_casesC56Stdlib6ZArith6BinInt1Z=pow_le_mono_rK46Stdlib9micromega5Tauto8GFormula07C56Stdlib6ZArith6BinInt1Z:shiftl_1_lC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z6eqb_eqC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy?if_refill15_budC56Stdlib6ZArith6BinInt1Z3maxC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy@if_refill15_ge15C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8StepPresAif_refill15_cmonoK47Corelib4Init5Logic2or01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8StepPres?if_dodist_cmonoK47Corelib4Init5Logic2ex01C56Stdlib6ZArith6BinInt1Z8ltb_specI47Corelib4Init9Datatypes8BoolSpec00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy<if_load1_budC46Stdlib4Bool4Bool>negb_false_iffC47Corelib4Init9Datatypes4andbC47Corelib4Init5Logic8eq_transC47Corelib4Init5Logic6eq_symC57Corelib7BinNums6IntDef1Z3eqbC57Corelib7BinNums6IntDef1Z4landC57Corelib7BinNums6IntDef1Z3addK47Corelib4Init5Logic2or02I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast6IfArgs00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy9if_wf_laxC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy9if_wf_tblC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast:a_avail_inC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast;a_avail_outC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy=if_wf_walk_okC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy:if_walk_okC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast6if_ctxI47Corelib4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast5IfOut00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast8if_modelC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast5y_outC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast:a_next_outC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast6a_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast:y_avail_inC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast6y_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast;y_avail_outC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast9a_lenbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast:a_distbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast6a_saneC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast7a_whaveC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast7a_wsizeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast7a_wnextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast7a_inbufC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast8a_windowC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFastAlcode_len_boundedC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThyAif_walk_ok_ctx_wfC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy9if_ctx_wfC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy=if_loop_totalC56Stdlib6ZArith6BinInt1Z6to_natC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast5f_endC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast5f_outC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast6if_st0C46Stdlib9micromega;ZifyClasses;rew_iff_revC56Stdlib6ZArith6BinInt1Z6of_natC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib6ZArith6BinInt1Z8max_specK46Stdlib9micromega5Tauto8GFormula06I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast6IfStep00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast7if_loopK47Corelib4Init9Datatypes6option01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy9loop_doneC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast9a_next_inC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast6f_lastC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy;if_loop_budC89OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit9GtDecCost<if_loop_costC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast9if_finishK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast6IfExit01K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast6IfExit02K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast6IfExit03K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast6IfStep01K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast6IfStep02C56Stdlib6ZArith6BinInt1Z6shiftrC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2C56Stdlib6ZArith6BinInt1Z7div_posC56Stdlib6ZArith6BinInt1ZBdiv_le_upper_boundK46Stdlib9micromega7EnvRing5PExpr07K47Corelib7Numbers7BinNums1N02C56Stdlib6ZArith6BinInt1Z?shiftl_mul_pow2C56Stdlib6ZArith6BinInt1Z7div_modC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base3u32K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base6u32_idK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast5IfOut01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast5f_bufK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast6IfStep03K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast6IfStep04K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast6IfStep05C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9StepReach7ReachStK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0EI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9StepReach9ReachCore00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9StepReach9ReachMode00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7inf_LENC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy5q_posC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate5w_winC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate5s_winC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7w_wnextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7w_wsizeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7w_whaveC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6t_saneC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate5s_tabC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy7lens_okC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6b_lensC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate5s_bldC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6b_haveC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6b_nlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7b_ndistC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy6amb_okC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7t_codesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate5o_bufC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate5q_outC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4q_inC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel=ItGTblLeafPos8LeafPosTC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7w_allocC47Corelib4Init5Logic5proj1C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9StepReach7rm_tblLC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6q_modeK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0JC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9StepReach:LenTblSideC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy8len_argsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy6LcSideC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6tbl_ofC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate9t_lencodeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:InflateThy7TblSideC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate:t_distcodeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate9t_lenbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate:t_distbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9StepReachBlcode_root_opshapeC56Stdlib6ZArith6BinInt1Z3lebK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast6IfArgs01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7ZBitsIn7br_nextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6s_holdC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate9q_restoreC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6s_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6q_loadI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast6IfExit00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast6y_exitC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7qset_obC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate8set_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate8set_holdC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast6y_holdK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7ZBitsIn2BR01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast4y_inK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate2OB01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;InflateFast5y_bufC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate8set_backK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7InfStep05I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate3Dec00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate:inf_decodeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7sub_lenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate:set_lengthC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate:inf_LENEXTC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate9set_extraC47Corelib4Init9Datatypes9andb_propC56Stdlib6ZArith6BinInt1Z6leb_leC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8StepPres=if_model_presC89OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit9GtDecCost=if_model_costC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6qset_zC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate8zset_msgC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate3q_zC89OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit9GtDecCost?inf_decode_brokC89OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit9GtDecCost?tbl_bits_nonnegI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base4Code00K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate3Dec01K46Stdlib9micromega5Tauto8GFormula0:K46Stdlib9micromega5Tauto4kind02K46Stdlib9micromega5Tauto8GFormula01K46Stdlib9micromega5Tauto8GFormula02C89OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit9GtDecCost<CostStep_preC89OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit9GtDecCost;cost_LENEXTK89OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit9GtDecCost6CEntry01K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate3Dec02K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate3Dec03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6h_wrapC47Corelib4Init9Datatypes3fstC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate8qset_retC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate8qset_outC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7qset_inC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6qcheckC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate8zset_tinC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate5z_tinC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate9zset_toutC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6z_toutC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate9set_totalC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7h_totalC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate9upd_checkC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7h_flagsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7h_checkC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate8ob_sliceC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate:zset_dtypeC47Corelib4Init9Datatypes3orbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base8Z_FINISHC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate5q_retC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base4Z_OKC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base;Z_BUF_ERRORC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate>inf_leave_tail".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   1.  Quantities and the bundle.
   ========================================================================== *)

Definition Wq (q : InfSt) : Z := 8 * br_have (q_br q) + br_bits (q_br q).
Definition Kq (q : InfSt) : Z :=
  258 * Wq q + cpend (q_st q) + o_put (q_ob q).

(** The cost bundle between an entry state and a successor. *)
Definition CB (q q' : InfSt) : Prop :=
  Wq q' <= Wq q
  /\ Kq q' <= Kq q
  /\ o_put (q_ob q') + o_left (q_ob q') = o_put (q_ob q) + o_left (q_ob q)
  /\ o_put (q_ob q) <= o_put (q_ob q')
  /\ 0 <= br_have (q_br q')
  /\ 0 <= br_bits (q_br q')
  /\ 0 <= u_length (s_cur (q_st q'))
  /\ CostAux (q_st q').

Ltac cb8 :=
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).

Lemma CB_trans : forall q q1 q2, CB q q1 -> CB q1 q2 -> CB q q2.
Proof.
  intros q q1 q2 (A1&A2&A3&A4&A5&A6&A7&A8) (B1&B2&B3&B4&B5&B6&B7&B8).
  cb8; try lia; try assumption.
Qed.

Definition CostStep (q : InfSt) (r : InfStep) : Prop :=
  match r with
  | InfCont q' | InfLeave q' => CB q q'
  | InfRet q' _ => CB q q'
  | _ => True
  end.

(** [CB] out of an arm result transports through a mode change of the
    RESULT (the [qmode _ m] wrappers), provided the new mode's [cpend]
    and [CostAux] obligations are re-established.  Used implicitly: the
    per-arm lemmas conclude at concrete result terms. *)

(* ==========================================================================
   2.  Entry-side facts every arm proof draws on.
   ========================================================================== *)

(** What an arm needs of its OWN entry state (derived from ReachSt +
    CostAux at the dispatch; passed explicitly so the per-arm lemmas
    stay Section-free). *)
Record CEntry (q : InfSt) : Prop := mkCEntry {
  ce_have : 0 <= br_have (q_br q);
  ce_bits : 0 <= br_bits (q_br q);
  ce_hold : 0 <= br_hold (q_br q);
  ce_bytes : forall j, 0 <= br_in (q_br q) j;
  ce_left : 0 <= o_left (q_ob q);
  ce_len0 : 0 <= u_length (s_cur (q_st q));
  ce_aux  : CostAux (q_st q)
}.

Lemma cpend_le_258 :
  forall s, CostAux s -> 0 <= u_length (s_cur s) -> 0 <= cpend s <= 258.
Proof.
  intros s [HA HB] Hl. unfold cpend.
  destruct (h_mode (s_hdr s)) eqn:Hm; try lia.
  - (* M_LENEXT *)
    destruct (HA eq_refl) as [He Hle].
    assert (1 <= Z.shiftl 1 (u_extra (s_cur s))).
    { rewrite Z.shiftl_1_l.
      apply (Z.pow_le_mono_r 2 0 (u_extra (s_cur s))); lia. }
    lia.
  - specialize (HB (or_introl eq_refl)). lia.
  - specialize (HB (or_intror (or_introl eq_refl))). lia.
  - specialize (HB (or_intror (or_intror eq_refl))). lia.
Qed.

(* ==========================================================================
   3.  The trivial exits.
   ========================================================================== *)

Lemma cost_MEM : forall q, CEntry q -> CostStep q (inf_MEM q).
Proof.
  intros q [H1 H2 H8 H9 H5 H3 H4]. unfold inf_MEM. cbn [CostStep].
  unfold CB. cb8; try assumption; try lia.
Qed.

Lemma cost_SYNC : forall q, CEntry q -> CostStep q (inf_SYNC q).
Proof.
  intros q [H1 H2 H8 H9 H5 H3 H4]. unfold inf_SYNC. cbn [CostStep].
  unfold CB. cb8; try assumption; try lia.
Qed.

Lemma cost_BAD : forall q, CEntry q -> CostStep q (inf_BAD q).
Proof.
  intros q [H1 H2 H8 H9 H5 H3 H4]. unfold inf_BAD. cbn [CostStep].
  unfold CB, Kq, Wq. bsimp.
  cb8; try assumption; try lia.
Qed.

Lemma cost_DONE : forall q, CEntry q -> CostStep q (inf_DONE q).
Proof.
  intros q [H1 H2 H8 H9 H5 H3 H4]. unfold inf_DONE. cbn [CostStep].
  unfold CB, Kq, Wq. bsimp.
  cb8; try assumption; try lia.
Qed.

(* ==========================================================================
   4.  Node budget facts, BOTH constructors (the *_bud lemmas
       cover only the Ok side; the Leave side preserves the budget the
       same way — pulls are budget-neutral).
   ========================================================================== *)

(** Node carry: budget equality, input-array identity, and the three
    sign chains a dispatcher must rebuild after the node. *)
Definition brok (b0 b1 : BR) : Prop :=
  8 * br_have b1 + br_bits b1 = 8 * br_have b0 + br_bits b0
  /\ br_in b1 = br_in b0
  /\ (0 <= br_have b0 -> 0 <= br_have b1)
  /\ (0 <= br_bits b0 -> 0 <= br_bits b1)
  /\ (0 <= br_hold b0 -> 0 <= br_bits b0 -> (forall j, 0 <= br_in b0 j) ->
      0 <= br_hold b1).

Lemma brok_refl : forall b, brok b b.
Proof. intros b. repeat split; intros; try lia; try reflexivity. Qed.

Lemma brok_trans : forall a b c, brok a b -> brok b c -> brok a c.
Proof.
  intros a b c (A1&A2&A3&A4&A5) (B1&B2&B3&B4&B5).
  split; [lia|]. split; [congruence|].
  split; [intros H; apply B3, A3, H|].
  split; [intros H; apply B4, A4, H|].
  intros H1 H2 H3. apply B5; [apply A5; assumption | apply A4, H2 |].
  rewrite A2. exact H3.
Qed.

Lemma br_pullbyte_pos : forall b b', br_pullbyte b = Some b' -> br_have b <> 0.
Proof.
  intros b b' H. unfold br_pullbyte in H.
  destruct (Z.eqb (br_have b) 0) eqn:E; [discriminate|].
  apply Z.eqb_neq in E. exact E.
Qed.

Lemma br_pullbyte_brok : forall b b', br_pullbyte b = Some b' -> brok b b'.
Proof.
  intros b b' H. pose proof (br_pullbyte_pos _ _ H) as Hp.
  unfold br_pullbyte in H.
  destruct (Z.eqb (br_have b) 0); [discriminate|].
  injection H as <-. unfold brok. cbn [br_have br_bits br_in br_hold].
  split; [lia|]. split; [reflexivity|].
  split; [intros; lia|]. split; [intros; lia|].
  intros Hh0 Hb0 Hin0.
  pose proof (Hin0 (br_next b)).
  pose proof (Z.shiftl_nonneg (br_in b (br_next b)) (br_bits b)). lia.
Qed.

Lemma inf_nb_go_brok :
  forall f n b,
    match inf_nb_go f n b with
    | NBOk b' => brok b b'
    | NBLeave b' => brok b b'
    end.
Proof.
  induction f as [|f IH]; intros n b; cbn [inf_nb_go].
  - destruct (Z.ltb (br_bits b) n); apply brok_refl.
  - destruct (Z.ltb (br_bits b) n); [|apply brok_refl].
    destruct (br_pullbyte b) as [b1|] eqn:Hp; [|apply brok_refl].
    pose proof (br_pullbyte_brok _ _ Hp) as HB.
    specialize (IH n b1).
    destruct (inf_nb_go f n b1); eapply brok_trans; eauto.
Qed.

Lemma inf_nb_brok :
  forall n b,
    match inf_nb n b with
    | NBOk b' => brok b b'
    | NBLeave b' => brok b b'
    end.
Proof. intros n b. apply inf_nb_go_brok. Qed.

Lemma inf_fetch_go_brok :
  forall f t nb b,
    match inf_fetch_go f t nb b with
    | FetchOk _ b' => brok b b'
    | FetchLeave b' => brok b b'
    | FetchFuel => True
    end.
Proof.
  induction f as [|f IH]; intros t nb b; cbn [inf_fetch_go]; [exact I|].
  destruct (Z.leb _ _); [apply brok_refl|].
  destruct (br_pullbyte b) as [b1|] eqn:Hp; [|apply brok_refl].
  pose proof (br_pullbyte_brok _ _ Hp) as HB.
  specialize (IH t nb b1).
  destruct (inf_fetch_go f t nb b1); trivial; eapply brok_trans; eauto.
Qed.

Lemma inf_fetch_brok :
  forall t nb b,
    match inf_fetch t nb b with
    | FetchOk _ b' => brok b b'
    | FetchLeave b' => brok b b'
    | FetchFuel => True
    end.
Proof. intros t nb b. apply inf_fetch_go_brok. Qed.

Lemma inf_fetch2_go_brok :
  forall f t lst b,
    match inf_fetch2_go f t lst b with
    | FetchOk _ b' => brok b b'
    | FetchLeave b' => brok b b'
    | FetchFuel => True
    end.
Proof.
  induction f as [|f IH]; intros t lst b; cbn [inf_fetch2_go]; [exact I|].
  destruct (Z.leb _ _); [apply brok_refl|].
  destruct (br_pullbyte b) as [b1|] eqn:Hp; [|apply brok_refl].
  pose proof (br_pullbyte_brok _ _ Hp) as HB.
  specialize (IH t lst b1).
  destruct (inf_fetch2_go f t lst b1); trivial; eapply brok_trans; eauto.
Qed.

Lemma inf_fetch2_brok :
  forall t lst b,
    match inf_fetch2 t lst b with
    | FetchOk _ b' => brok b b'
    | FetchLeave b' => brok b b'
    | FetchFuel => True
    end.
Proof. intros t lst b. apply inf_fetch2_go_brok. Qed.

Lemma br_dropbits_bud :
  forall n b, 0 <= n <= br_bits b ->
    8 * br_have (br_dropbits n b) + br_bits (br_dropbits n b)
      = 8 * br_have b + br_bits b - n
    /\ br_have (br_dropbits n b) = br_have b
    /\ br_bits (br_dropbits n b) = br_bits b - n.
Proof. intros n b H. unfold br_dropbits. cbn. lia. Qed.

Lemma u32_nonneg : forall v, 0 <= u32 v.
Proof.
  intros v. unfold u32.
  pose proof (Z.mod_pos_bound v 4294967296 ltac:(lia)). lia.
Qed.

(* ==========================================================================
   5.  The fallthrough combinator.
   ========================================================================== *)

Lemma CostStep_pre : forall q q1 r, CB q q1 -> CostStep q1 r -> CostStep q r.
Proof.
  intros q q1 r H1 H2.
  destruct r; cbn [CostStep] in *; try exact I; eapply CB_trans; eauto.
Qed.

Ltac aux_vac :=
  split; [intros HXv; discriminate | intros [HXv|[HXv|HXv]]; discriminate].

(* ==========================================================================
   6.  Output-side arms: LIT, MATCH's copy machinery.
   ========================================================================== *)

Lemma ob_copyn_put_eq :
  forall n win o r, o_put (ob_copyn n win o r) = o_put o + Z.of_nat n.
Proof.
  induction n as [|n IH]; intros win o r; cbn [ob_copyn]; [cbn; lia|].
  rewrite IH. cbn [ob_write o_put]. lia.
Qed.

Lemma cost_LIT :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_LIT ->
  CostStep q (inf_LIT q).
Proof.
  intros q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_LIT.
  destruct (Z.eqb (o_left (q_ob q)) 0).
  - cbn [CostStep]. unfold CB. cb8; try assumption; try lia.
  - cbn [CostStep]. unfold CB, Kq, Wq. bsimp.
    unfold cpend. rewrite Hm. bsimp.
    cb8; bsimp; try lia.
    + unfold CostAux. bsimp. aux_vac.
Qed.

Lemma of_to_nat_id : forall x, 0 <= x -> Z.of_nat (Z.to_nat x) = x.
Proof. intros x Hx. rewrite of_to_nat_max. lia. Qed.

Lemma cost_MATCH_tail :
  forall q cw3 src,
    CEntry q -> h_mode (s_hdr (q_st q)) = M_MATCH ->
    0 <= cw3 -> cw3 <= u_length (s_cur (q_st q)) ->
    u_length (s_cur (q_st q)) <= 258 ->
    CB q (if Z.eqb (u_length (s_cur (q_st q)) - cw3) 0
          then qmode (qset_ob (qset_st q (set_length (q_st q)
                        (u32 (u_length (s_cur (q_st q)) - cw3))))
                        (ob_copyn (Z.to_nat cw3) (w_win (s_win (q_st q)))
                                  (q_ob q) src)) M_LEN
          else qset_ob (qset_st q (set_length (q_st q)
                        (u32 (u_length (s_cur (q_st q)) - cw3))))
                        (ob_copyn (Z.to_nat cw3) (w_win (s_win (q_st q)))
                                  (q_ob q) src)).
Proof.
  intros q cw3 src CE Hm Hc0 Hc1 H258.
  pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  assert (Hid : Z.of_nat (Z.to_nat cw3) = cw3) by (apply of_to_nat_id; lia).
  assert (Hu32 : u32 (u_length (s_cur (q_st q)) - cw3)
                 = u_length (s_cur (q_st q)) - cw3)
    by (apply u32_id; lia).
  destruct (Z.eqb_spec (u_length (s_cur (q_st q)) - cw3) 0) as [He|He].
  - unfold CB, Kq, Wq, cpend. bsimp.
    rewrite ob_copyn_put_eq, ob_copyn_left_eq, Hid.
    rewrite !Hm. cbv beta iota.
    rewrite ?Hu32.
    cb8; try lia.
    unfold CostAux. bsimp. aux_vac.
  - unfold CB, Kq, Wq, cpend. bsimp.
    rewrite ob_copyn_put_eq, ob_copyn_left_eq, Hid.
    rewrite !Hm. cbv beta iota.
    rewrite ?Hu32.
    cb8; try lia.
    unfold CostAux. bsimp. rewrite !Hm.
    split; [intros HXv; discriminate|].
    intros _. rewrite ?Hu32. lia.
Qed.

Lemma cost_MATCH :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_MATCH ->
  u_length (s_cur (q_st q)) <= 258 ->
  CostStep q (inf_MATCH q).
Proof.
  intros q CE Hm H258. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_MATCH. cbv zeta.
  destruct (Z.eqb (o_left (q_ob q)) 0).
  { cbn [CostStep]. unfold CB. cb8; try assumption; try lia. }
  destruct (Z.ltb (u32 (q_out q - o_left (q_ob q)))
                  (u_offset (s_cur (q_st q)))).
  - (* window branch *)
    destruct (Z.ltb (w_whave (s_win (q_st q)))
                    (u32 (u_offset (s_cur (q_st q))
                          - u32 (q_out q - o_left (q_ob q))))
              && negb (Z.eqb (t_sane (s_tab (q_st q))) 0)).
    { (* dist-too-far: qbad, mode M_BAD *)
      cbn [CostStep]. unfold CB, Kq, Wq. bsimp.
      unfold cpend. rewrite Hm. bsimp.
      cb8; try lia.
      unfold CostAux. bsimp. aux_vac. }
    destruct (Z.ltb (w_wnext (s_win (q_st q)))
                    (u32 (u_offset (s_cur (q_st q))
                          - u32 (q_out q - o_left (q_ob q)))))
      eqn:Hwn; cbv beta iota.
    + set (cw1 := u32 (u32 (u_offset (s_cur (q_st q))
                            - u32 (q_out q - o_left (q_ob q)))
                       - w_wnext (s_win (q_st q)))).
      pose proof (u32_nonneg (u32 (u_offset (s_cur (q_st q))
                            - u32 (q_out q - o_left (q_ob q)))
                       - w_wnext (s_win (q_st q)))) as Hcw1.
      fold cw1 in Hcw1.
      set (cw2 := if Z.ltb (u_length (s_cur (q_st q))) cw1
                  then u_length (s_cur (q_st q)) else cw1).
      assert (Hcw2 : 0 <= cw2 /\ cw2 <= u_length (s_cur (q_st q))).
      { unfold cw2. destruct (Z.ltb_spec (u_length (s_cur (q_st q))) cw1); lia. }
      set (cw3 := if Z.ltb (o_left (q_ob q)) cw2
                  then o_left (q_ob q) else cw2).
      assert (Hcw3 : 0 <= cw3 /\ cw3 <= u_length (s_cur (q_st q))).
      { unfold cw3. destruct (Z.ltb_spec (o_left (q_ob q)) cw2); lia. }
      cbn [CostStep].
      apply (cost_MATCH_tail q cw3 _ CE Hm); lia.
    + set (cw1 := u32 (u_offset (s_cur (q_st q))
                       - u32 (q_out q - o_left (q_ob q)))).
      pose proof (u32_nonneg (u_offset (s_cur (q_st q))
                       - u32 (q_out q - o_left (q_ob q)))) as Hcw1.
      fold cw1 in Hcw1.
      set (cw2 := if Z.ltb (u_length (s_cur (q_st q))) cw1
                  then u_length (s_cur (q_st q)) else cw1).
      assert (Hcw2 : 0 <= cw2 /\ cw2 <= u_length (s_cur (q_st q))).
      { unfold cw2. destruct (Z.ltb_spec (u_length (s_cur (q_st q))) cw1); lia. }
      set (cw3 := if Z.ltb (o_left (q_ob q)) cw2
                  then o_left (q_ob q) else cw2).
      assert (Hcw3 : 0 <= cw3 /\ cw3 <= u_length (s_cur (q_st q))).
      { unfold cw3. destruct (Z.ltb_spec (o_left (q_ob q)) cw2); lia. }
      cbn [CostStep].
      apply (cost_MATCH_tail q cw3 _ CE Hm); lia.
  - (* direct branch *)
    set (cw3 := if Z.ltb (o_left (q_ob q)) (u_length (s_cur (q_st q)))
                then o_left (q_ob q) else u_length (s_cur (q_st q))).
    assert (Hcw3 : 0 <= cw3 /\ cw3 <= u_length (s_cur (q_st q))).
    { unfold cw3.
      destruct (Z.ltb_spec (o_left (q_ob q)) (u_length (s_cur (q_st q)))); lia. }
    cbn [CostStep].
    apply (cost_MATCH_tail q cw3 _ CE Hm); lia.
Qed.

(* ==========================================================================
   7.  Recurring shapes: a leave/step that only swaps the bit-reader.
   ========================================================================== *)

Lemma CB_qset_br :
  forall q b, brok (q_br q) b ->
    0 <= br_have (q_br q) -> 0 <= br_bits (q_br q) ->
    0 <= u_length (s_cur (q_st q)) -> CostAux (q_st q) ->
    CB q (qset_br q b).
Proof.
  intros q b (E&Ein&Sh&Sb&_) Hh Hb Hl Ha.
  unfold CB, Kq, Wq. bsimp.
  cb8; try lia; try assumption.
Qed.

(** Table entry bit-widths are nonnegative at every reachable table. *)
Lemma tbl_bits_nonneg :
  forall st r, amb_ok (t_codes (s_tab st)) ->
    forall i, 0 <= c_bits (tbl_of st r i).
Proof.
  intros st r Hamb i. destruct r; cbn [tbl_of].
  - exact (proj1 (proj1 (Hamb _))).
  - unfold lenfix.
    assert (Hc : (0 <=? c_bits (tbl_of_list lenfix_list i)) = true).
    { apply (tbl_of_list_all (fun e => 0 <=? c_bits e) lenfix_list);
        [vm_compute; reflexivity | reflexivity]. }
    apply Z.leb_le in Hc. exact Hc.
  - pose proof (distfix_wid_all i). lia.
Qed.

(** [inf_decode], both constructors: [DecOk]'s budget drop is exactly
    [nb >= 0]; [DecLeave] carries the budget. *)
Lemma inf_decode_brok :
  forall sub t rb b,
    (forall i, 0 <= c_bits (t i)) ->
    match inf_decode sub t rb b with
    | DecOk h b2 nb =>
        0 <= nb
        /\ 8 * br_have b2 + br_bits b2 = 8 * br_have b + br_bits b - nb
        /\ br_in b2 = br_in b
        /\ (0 <= br_have b -> 0 <= br_have b2)
        /\ 0 <= br_bits b2
        /\ (0 <= br_hold b -> 0 <= br_bits b ->
            (forall j, 0 <= br_in b j) -> 0 <= br_hold b2)
    | DecLeave b2 => brok b b2
    | DecFuel => True
    end.
Proof.
  intros sub t rb b Htb.
  destruct (inf_decode sub t rb b) as [h b2 nb|b2|] eqn:Ed; [| |exact I].
  - pose proof (inf_decode_ok_facts _ _ _ _ _ _ _ Htb Ed) as (_ & Hnb).
    pose proof (inf_decode_bud _ _ _ _ _ _ _ Ed) as (Ebud & Hhs).
    pose proof (inf_decode_bits_nonneg _ _ _ _ _ _ _ Ed) as Hb2.
    assert (Hrest : br_in b2 = br_in b
                    /\ (0 <= br_hold b -> 0 <= br_bits b ->
                        (forall j, 0 <= br_in b j) -> 0 <= br_hold b2)).
    { unfold inf_decode in Ed.
      pose proof (inf_fetch_brok t rb b) as HF.
      destruct (inf_fetch t rb b) as [h0 b0|b0|] eqn:Ef; try discriminate.
      destruct HF as (F1&F2&F3&F4&F5).
      destruct (sub h0).
      - pose proof (inf_fetch2_brok t h0 b0) as HG.
        destruct (inf_fetch2 t h0 b0) as [h1 b1|b1|] eqn:Ef2; try discriminate.
        destruct HG as (G1&G2&G3&G4&G5).
        injection Ed as E1 E2 E3. subst.
        unfold br_dropbits. cbn [br_in br_hold].
        split; [congruence|].
        intros Hh Hbb Hin.
        assert (0 <= br_hold b1).
        { apply G5; [apply F5; assumption | apply F4; assumption |].
          rewrite F2. exact Hin. }
        apply Z.shiftr_nonneg. apply Z.shiftr_nonneg. lia.
      - injection Ed as E1 E2 E3. subst.
        unfold br_dropbits. cbn [br_in br_hold].
        split; [congruence|].
        intros Hh Hbb Hin.
        apply Z.shiftr_nonneg. apply F5; assumption. }
    destruct Hrest as (Hin & Hho2).
    repeat split; try lia; try exact Hin; try exact Hhs; try exact Hho2.
  - unfold inf_decode in Ed.
    pose proof (inf_fetch_brok t rb b) as HF.
    destruct (inf_fetch t rb b) as [h0 b0|b0|] eqn:Ef; try discriminate.
    + destruct (sub h0).
      * pose proof (inf_fetch2_brok t h0 b0) as HG.
        destruct (inf_fetch2 t h0 b0) as [h1 b1|b1|] eqn:Ef2; try discriminate.
        injection Ed as E. subst. eapply brok_trans; eauto.
      * discriminate.
    + injection Ed as E. subst. exact HF.
Qed.

(* ==========================================================================
   8.  The LEN-side fallthrough chain: DISTEXT -> DIST -> LENEXT
       (callee-first; MATCH is section 6).
   ========================================================================== *)

Lemma cost_DISTEXT :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_DISTEXT ->
  0 <= u_extra (s_cur (q_st q)) ->
  CostStep q (inf_DISTEXT q).
Proof.
  intros q CE Hm He. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  assert (H258 : u_length (s_cur (q_st q)) <= 258)
    by (exact (proj2 Ha (or_intror (or_introl Hm)))).
  unfold inf_DISTEXT. cbv zeta.
  destruct (Z.eqb (u_extra (s_cur (q_st q))) 0).
  - eapply CostStep_pre with (q1 := qmode q M_MATCH).
    + unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
      cb8; try lia.
      unfold CostAux. bsimp.
      split; [intros HXv; discriminate | intros _; exact H258].
    + apply cost_MATCH.
      2: bsimp; reflexivity.
      2: bsimp; exact H258.
      constructor; bsimp; try assumption.
      unfold CostAux. bsimp.
      split; [intros HXv; discriminate | intros _; exact H258].
  - destruct (inf_nb (u_extra (s_cur (q_st q))) (q_br q)) as [b|b] eqn:En.
    + pose proof (inf_nb_brok (u_extra (s_cur (q_st q))) (q_br q)) as HN;
        rewrite En in HN; destruct HN as (E1&E2&E3&E4&E5).
      pose proof (inf_nb_ok _ _ _ En) as Hok.
      eapply CostStep_pre with
        (q1 := qmode (qset_br (qset_st q
                  (set_back (set_offset (q_st q)
                     (u_offset (s_cur (q_st q))
                      + br_bits_of (u_extra (s_cur (q_st q))) b))
                     (u_back (s_cur (q_st q)) + u_extra (s_cur (q_st q)))))
                 (br_dropbits (u_extra (s_cur (q_st q))) b)) M_MATCH).
      * unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
        cb8; try lia.
        unfold CostAux. bsimp.
        split; [intros HXv; discriminate | intros _; exact H258].
      * apply cost_MATCH.
        2: bsimp; reflexivity.
        2: bsimp; exact H258.
        constructor; bsimp; try assumption; try lia.
        { apply Z.shiftr_nonneg. apply E5; assumption. }
        { intros j. rewrite E2. apply Hby. }
        unfold CostAux. bsimp.
        split; [intros HXv; discriminate | intros _; exact H258].
    + pose proof (inf_nb_brok (u_extra (s_cur (q_st q))) (q_br q)) as HN;
        rewrite En in HN.
      cbn [CostStep]. apply CB_qset_br; assumption.
Qed.

Lemma cost_DIST :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_DIST ->
  amb_ok (t_codes (s_tab (q_st q))) ->
  CostStep q (inf_DIST q).
Proof.
  intros q CE Hm Hamb. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  assert (H258 : u_length (s_cur (q_st q)) <= 258)
    by (exact (proj2 Ha (or_introl Hm))).
  unfold inf_DIST. cbv zeta.
  pose proof (inf_decode_brok sub_dist
                (tbl_of (q_st q) (t_distcode (s_tab (q_st q))))
                (t_distbits (s_tab (q_st q))) (q_br q)
                (tbl_bits_nonneg _ _ Hamb)) as HD.
  destruct (inf_decode sub_dist _ _ _) as [h b nb|b|] eqn:Ed; [| |exact I].
  - destruct HD as (Hnb & Ebud & Hin & Hhs & Hb2 & Hho2).
    destruct (negb (Z.eqb (Z.land (c_op h) 64) 0)).
    + (* qbad: M_BAD *)
      cbn [CostStep]. unfold CB, Kq, Wq, cpend. bsimp.
      rewrite !Hm. cbv beta iota.
      cb8; try lia; try (apply Hhs, Hh).
      unfold CostAux. bsimp. aux_vac.
    + eapply CostStep_pre with
        (q1 := qmode (qset_st
                 (qset_br (qset_st q
                    (set_back (q_st q) (u_back (s_cur (q_st q)) + nb))) b)
                 (set_extra (set_offset
                    (q_st (qset_br (qset_st q
                       (set_back (q_st q) (u_back (s_cur (q_st q)) + nb))) b))
                    (c_val h)) (Z.land (c_op h) 15))) M_DISTEXT).
      * unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
        cb8; try lia; try (apply Hhs, Hh).
        unfold CostAux. bsimp.
        split; [intros HXv; discriminate | intros _; exact H258].
      * apply cost_DISTEXT.
        2: bsimp; reflexivity.
        2: bsimp; pose proof (land15_range (c_op h)); lia.
        constructor; bsimp; try assumption; try (apply Hhs, Hh); try lia.
        { apply Hho2; assumption. }
        { intros j. rewrite Hin. apply Hby. }
        unfold CostAux. bsimp.
        split; [intros HXv; discriminate | intros _; exact H258].
  - cbn [CostStep]. apply CB_qset_br; assumption.
Qed.

Lemma cost_LENEXT :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_LENEXT ->
  amb_ok (t_codes (s_tab (q_st q))) ->
  CostStep q (inf_LENEXT q).
Proof.
  intros q CE Hm Hamb. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  destruct (proj1 Ha Hm) as [He Hle].
  rewrite Z.shiftl_1_l in Hle.
  unfold inf_LENEXT. cbv zeta.
  destruct (Z.eqb (u_extra (s_cur (q_st q))) 0) eqn:Ez; cbv beta iota.
  - (* no extra bits *)
    apply Z.eqb_eq in Ez. rewrite Ez in Hle. cbn [Z.pow] in Hle.
    eapply CostStep_pre with
      (q1 := qmode (qset_br (qset_st q
                (set_was (q_st q) (u_length (s_cur (q_st q))))) (q_br q))
              M_DIST).
    + unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
      cb8; try lia.
      unfold CostAux. bsimp.
      split; [intros HXv; discriminate | intros _; lia].
    + apply cost_DIST.
      2: bsimp; reflexivity.
      2: bsimp; exact Hamb.
      constructor; bsimp; try assumption.
      unfold CostAux. bsimp.
      split; [intros HXv; discriminate | intros _; lia].
  - destruct (inf_nb (u_extra (s_cur (q_st q))) (q_br q)) as [b|b] eqn:En.
    + pose proof (inf_nb_brok (u_extra (s_cur (q_st q))) (q_br q)) as HN;
        rewrite En in HN; destruct HN as (E1&E2&E3&E4&E5).
      pose proof (inf_nb_ok _ _ _ En) as Hok.
      pose proof (bits_of_range (u_extra (s_cur (q_st q))) b He) as Hg.
      assert (He1 : 1 <= u_extra (s_cur (q_st q))).
      { apply Z.eqb_neq in Ez. lia. }
      eapply CostStep_pre with
        (q1 := qmode (qset_br (qset_st q
                 (set_was (set_back (set_length (q_st q)
                    (u_length (s_cur (q_st q))
                     + br_bits_of (u_extra (s_cur (q_st q))) b))
                    (u_back (s_cur (q_st q)) + u_extra (s_cur (q_st q))))
                   (u_length (s_cur (set_back (set_length (q_st q)
                    (u_length (s_cur (q_st q))
                     + br_bits_of (u_extra (s_cur (q_st q))) b))
                    (u_back (s_cur (q_st q)) + u_extra (s_cur (q_st q))))))))
                 (br_dropbits (u_extra (s_cur (q_st q))) b)) M_DIST).
      * unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
        cb8; try lia.
        unfold CostAux. bsimp.
        split; [intros HXv; discriminate | intros _; lia].
      * apply cost_DIST.
        2: bsimp; reflexivity.
        2: bsimp; exact Hamb.
        constructor; bsimp; try assumption; try lia.
        { apply Z.shiftr_nonneg. apply E5; assumption. }
        { intros j. rewrite E2. apply Hby. }
        unfold CostAux. bsimp.
        split; [intros HXv; discriminate | intros _; lia].
    + pose proof (inf_nb_brok (u_extra (s_cur (q_st q))) (q_br q)) as HN;
        rewrite En in HN.
      cbn [CostStep]. apply CB_qset_br; assumption.
Qed.

(* ==========================================================================
   9.  The tail chain (CHECK -> LENGTH -> DONE) and the stored chain
       (STORED -> COPY_ -> COPY).
   ========================================================================== *)

Lemma cost_LENGTH :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_LENGTH ->
  CostStep q (inf_LENGTH q).
Proof.
  intros q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_LENGTH. cbv zeta.
  destruct (negb (Z.eqb (h_wrap (s_hdr (q_st q))) 0)
            && negb (Z.eqb (h_flags (s_hdr (q_st q))) 0)).
  - destruct (inf_nb 32 (q_br q)) as [b|b] eqn:En;
      pose proof (inf_nb_brok 32 (q_br q)) as HN; rewrite En in HN.
    + destruct HN as (E1&E2&E3&E4&E5).
      destruct (negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0)
                && negb (Z.eqb (br_hold b)
                          (Z.land (h_total (s_hdr (q_st q))) 4294967295))).
      * (* qbad *)
        cbn [CostStep]. unfold CB, Kq, Wq, cpend. bsimp.
        rewrite !Hm. cbv beta iota.
        cb8; try lia.
        unfold CostAux. bsimp. aux_vac.
      * eapply CostStep_pre with
          (q1 := qmode (qset_br q (br_initbits b)) M_DONE).
        { unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
          cb8; try lia.
          unfold CostAux. bsimp. aux_vac. }
        apply cost_DONE.
        constructor; bsimp; try assumption; try lia.
        { intros j. rewrite E2. apply Hby. }
        unfold CostAux. bsimp. aux_vac.
    + cbn [CostStep]. apply CB_qset_br; assumption.
  - eapply CostStep_pre with (q1 := qmode q M_DONE).
    { unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
      cb8; try lia.
      unfold CostAux. bsimp. aux_vac. }
    apply cost_DONE.
    constructor; bsimp; try assumption.
    unfold CostAux. bsimp. aux_vac.
Qed.

(** Callee wrappers: [eapply] lets unification capture the caller's
    (possibly huge) intermediate state term. *)
Lemma call_DONE : forall q q1,
  CB q q1 -> CostStep q (inf_DONE q1).
Proof.
  intros q q1 HCB. eapply CostStep_pre; [exact HCB|].
  unfold inf_DONE. cbn [CostStep].
  destruct HCB as (_&_&_&_&C5&C6&C7&C8).
  unfold CB, Kq, Wq. bsimp. cb8; try lia; try assumption.
Qed.

Ltac centry :=
  constructor; bsimp; try assumption; try lia.

Lemma call_LENGTH : forall q q1,
  CB q q1 -> 0 <= o_left (q_ob q1) ->
  0 <= br_hold (q_br q1) -> (forall j, 0 <= br_in (q_br q1) j) ->
  h_mode (s_hdr (q_st q1)) = M_LENGTH ->
  CostStep q (inf_LENGTH q1).
Proof.
  intros q q1 HCB Hlf Hho Hby Hm. eapply CostStep_pre; [exact HCB|].
  destruct HCB as (_&_&_&_&C5&C6&C7&C8).
  apply cost_LENGTH; [constructor; assumption | exact Hm].
Qed.

Lemma cost_CHECK :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_CHECK ->
  CostStep q (inf_CHECK q).
Proof.
  intros q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_CHECK. cbv zeta.
  destruct (Z.eqb (h_wrap (s_hdr (q_st q))) 0).
  - eapply call_LENGTH;
      [| bsimp; exact Hleft | bsimp; exact Hho | bsimp; exact Hby
       | bsimp; reflexivity].
    unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
    cb8; try lia.
    unfold CostAux. bsimp. aux_vac.
  - destruct (inf_nb 32 (q_br q)) as [b|b] eqn:En;
      pose proof (inf_nb_brok 32 (q_br q)) as HN; rewrite En in HN.
    + destruct HN as (E1&E2&E3&E4&E5).
      destruct (negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0)
                && negb (Z.eqb (q_out q - o_left (q_ob q)) 0));
      cbv beta iota;
      (destruct (negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0)
                 && negb (Z.eqb _ _));
       [ (* qbad *)
         cbn [CostStep]; unfold CB, Kq, Wq, cpend; bsimp;
         rewrite !Hm; cbv beta iota;
         cb8; try lia;
         unfold CostAux; bsimp; aux_vac
       | eapply call_LENGTH;
         [ unfold CB, Kq, Wq, cpend; bsimp; rewrite !Hm; cbv beta iota;
           cb8; try lia;
           unfold CostAux; bsimp; aux_vac
         | bsimp; exact Hleft
         | bsimp; lia
         | bsimp; intros j; rewrite E2; apply Hby
         | bsimp; reflexivity ] ]).
    + cbn [CostStep]. apply CB_qset_br; assumption.
Qed.

Lemma cost_COPY :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_COPY ->
  CostStep q (inf_COPY q).
Proof.
  intros q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_COPY. cbv zeta.
  destruct (Z.eqb (u_length (s_cur (q_st q))) 0).
  - (* cp = 0: to TYPE *)
    cbn [CostStep]. unfold CB, Kq, Wq, cpend. bsimp.
    rewrite !Hm. cbv beta iota.
    cb8; try lia.
    unfold CostAux. bsimp. aux_vac.
  - set (c1 := if Z.ltb (br_have (q_br q)) (u_length (s_cur (q_st q)))
               then br_have (q_br q) else u_length (s_cur (q_st q))).
    assert (Hc1 : 0 <= c1 /\ c1 <= br_have (q_br q)
                  /\ c1 <= u_length (s_cur (q_st q))).
    { unfold c1.
      destruct (Z.ltb_spec (br_have (q_br q)) (u_length (s_cur (q_st q))));
        lia. }
    set (c2 := if Z.ltb (o_left (q_ob q)) c1 then o_left (q_ob q) else c1).
    assert (Hc2 : 0 <= c2 /\ c2 <= br_have (q_br q)
                  /\ c2 <= u_length (s_cur (q_st q))).
    { unfold c2. destruct (Z.ltb_spec (o_left (q_ob q)) c1); lia. }
    destruct (Z.eqb c2 0).
    + cbn [CostStep]. unfold CB. cb8; try assumption; try lia.
    + cbn [CostStep]. unfold CB, Kq, Wq, cpend. bsimp.
      rewrite !Hm. cbv beta iota.
      pose proof (u32_nonneg (u_length (s_cur (q_st q)) - c2)).
      cb8; try lia.
      unfold CostAux. bsimp. rewrite !Hm. aux_vac.
Qed.

Lemma call_COPY : forall q q1,
  CB q q1 -> 0 <= br_have (q_br q1) -> 0 <= br_bits (q_br q1) ->
  0 <= br_hold (q_br q1) -> (forall j, 0 <= br_in (q_br q1) j) ->
  0 <= o_left (q_ob q1) ->
  h_mode (s_hdr (q_st q1)) = M_COPY ->
  CostStep q (inf_COPY q1).
Proof.
  intros q q1 HCB H1 H2 H2h H2y H3 Hm. eapply CostStep_pre; [exact HCB|].
  destruct HCB as (_&_&_&_&_&_&C7&C8).
  apply cost_COPY; [constructor; assumption | exact Hm].
Qed.

Lemma cost_COPY_ :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_COPY_ ->
  CostStep q (inf_COPY_ q).
Proof.
  intros q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_COPY_.
  eapply call_COPY;
    [| bsimp; exact Hh | bsimp; exact Hb | bsimp; exact Hho
     | bsimp; exact Hby | bsimp; exact Hleft | bsimp; reflexivity].
  unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
  cb8; try lia.
  unfold CostAux. bsimp. aux_vac.
Qed.

Lemma call_COPY_ : forall q q1,
  CB q q1 -> 0 <= br_have (q_br q1) -> 0 <= br_bits (q_br q1) ->
  0 <= br_hold (q_br q1) -> (forall j, 0 <= br_in (q_br q1) j) ->
  0 <= o_left (q_ob q1) ->
  h_mode (s_hdr (q_st q1)) = M_COPY_ ->
  CostStep q (inf_COPY_ q1).
Proof.
  intros q q1 HCB H1 H2 H2h H2y H3 Hm. eapply CostStep_pre; [exact HCB|].
  destruct HCB as (_&_&_&_&_&_&C7&C8).
  apply cost_COPY_; [constructor; assumption | exact Hm].
Qed.

Lemma cost_STORED :
  forall c q, CEntry q -> h_mode (s_hdr (q_st q)) = M_STORED ->
  CostStep q (inf_STORED c q).
Proof.
  intros c q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  assert (Hk : 0 <= Z.land (br_bits (q_br q)) 7 <= br_bits (q_br q)).
  { change 7 with (Z.ones 3). rewrite Z.land_ones by lia.
    change (2 ^ 3) with 8.
    pose proof (Z.mod_pos_bound (br_bits (q_br q)) 8 ltac:(lia)).
    assert (br_bits (q_br q) mod 8 <= br_bits (q_br q))
      by (apply Z.mod_le; lia).
    lia. }
  unfold inf_STORED. cbv zeta.
  destruct (inf_nb 32 (br_bytebits (q_br q))) as [b|b] eqn:En;
    pose proof (inf_nb_brok 32 (br_bytebits (q_br q))) as HN;
    rewrite En in HN;
    unfold brok, br_bytebits, br_dropbits in HN;
    cbn [br_have br_bits br_in br_hold] in HN;
    destruct HN as (E1&E2&E3&E4&E5).
  - destruct (negb (Z.eqb (Z.land (br_hold b) 65535)
                    (Z.lxor (Z.shiftr (br_hold b) 16) 65535))).
    + (* qbad *)
      cbn [CostStep]. unfold CB, Kq, Wq, cpend. bsimp.
      rewrite !Hm. cbv beta iota.
      cb8; try lia; try (apply E3; lia); try (apply E4; lia).
      unfold CostAux. bsimp. aux_vac.
    + assert (Hlen : 0 <= Z.land (u32 (br_hold b)) 65535)
        by (apply Z.land_nonneg; right; lia).
      destruct (Z.eqb (n_flush c) Z_TREES).
      *
        cbn [CostStep]. unfold CB, Kq, Wq, cpend. bsimp.
        rewrite !Hm. cbv beta iota.
        cb8; try lia; try (apply E3; lia); try (apply E4; lia).
        unfold CostAux. bsimp. aux_vac.
      * eapply call_COPY_;
          [| bsimp; apply E3; lia | bsimp; lia | bsimp; lia
           | bsimp; intros j; rewrite E2; apply Hby
           | bsimp; exact Hleft | bsimp; reflexivity].
        unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
        cb8; try lia; try (apply E3; lia); try (apply E4; lia).
        unfold CostAux. bsimp. aux_vac.
  - cbn [CostStep].
    unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
    cb8; try lia; try (apply E3; lia); try (apply E4; lia).
    unfold CostAux. bsimp. rewrite !Hm. aux_vac.
Qed.

(* ==========================================================================
   10.  The block-header chain: TYPEDO (entered from TYPE without a mode
        write), TYPE, DICT, DICTID.
   ========================================================================== *)

Lemma cost_TYPEDO :
  forall c q, CEntry q ->
  h_mode (s_hdr (q_st q)) = M_TYPE \/ h_mode (s_hdr (q_st q)) = M_TYPEDO ->
  CostStep q (inf_TYPEDO c q).
Proof.
  ltac2:(KReplay.run1 (kr_t_GtDecCost ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000g001Pg002oS10f0O1g004CS11g004]S12g0057S13g006US14g0083S15g009PS16f1O1O1O1S17g00:lS18O3Q12Q13Q17g00<JS19O3O2f1Q10f2O1Q10f3g00=hS1:f4g00?<S1;f5f4O2O2f0g00@^S1<g00A:S1=g00AXS1>g00C7S1?f:O1O1O2Q1<Q1=g00DSS1@Q1?f;O1O1O2Q1<Q1=g00F2S1AQ1?f<O1O1O2g00GQS1BQ1<Q1=g00GoS1CQ1?f>O1f0O2O2i201jpB1120Q1<Q1=g00ILS1Dg00JjS1Ef>O1O1O2Q1<Q1=g00LFS1Fg00MfS1GQ16f?O1O1O1O2g00OCS1HQ16f@O1O1Q11Q12Q13Q14Q15Q16fAO1O1O1S1IQ18O3Q12Q13Q1IQ19O3Q12Q1BQ13Q1BQ14Q15Q16fBO1O1O1S1JQ1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1FQ1GQ16fBO1O1O1S1KQ1KQ1KQ1Kg00PVS1Lg00Q4S1MO1Q1=Q1=Q1=Q1=Q1=Q1=i211xn01121000P0000000000000000000000000000000000000000000000000000000000000000Q1=O3f?Q12Q13Q1JQ18O3g00QYS1NQ13Q18Q13Q12Q1BQ13Q1Bf0Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1FQ1GQ16fDO1O1O1S1OQ1OQ1OQ1OQ1LQ1MO1Q1=Q1=Q1=Q1=Q1=Q1=n01121000P0000000000000000000000000000000000000000000000000000000000000000Q1=O3i221mpB0122S1Pg00R7S1QQ1BQ1=O2S1RQ14Q15Q16fCO1O1O1S1Sf0O6i232HmpB0123f0O1Q12Q13Q1JQ19O3Q1NQ13Q19Q1PQ1RQ1Sf0O6pB0123f0O1n200100001021100011000Q12Q1Bg00RQS1TQ16fAO1O1Q1=O3S1UeQ1Ug00SbS1VQ12Q13Q14Q15f0O1O1Q1SO3S1WQ1NQ13Q14Q15Q16fDO1O1S1XO1S1YQ13g00UBS1ZQ12Q13f0g00U]S1[O3S1\Q1ZQ1<Q1=g00W;S1]Q1Gf3O1O1S1^O2Q1<g00XZS1_g00Y7S1`Q1FQ1Gf3O1O1S1ag00YTS1bQ1LQ1MO1Q1^O2O2Q1LQ1MO1O2Q1Lg00Z4S1cg00ZYS1dQ1cQ1cQ1cQ1cQ1cQ1cQ1MO1O1S1eO1S1fO1O1O1O1O1O1S1gO2O2S1hpB1000Q11Q12Q13f0g00[>S1iO3Q11Q12Q13f0g00\\S1jO3Q12Q13f0g00^:S1kO3O2O2S1lQ1<Q1aQ1gO2S1mpB1000O2pB0122Q11Q12Q13Q1YQ18O3Q12Q13Q1YQ19O3Q1ZQ12Q13Q14Q15Q16fEO1O1O1S1nQ1[O3Q1hpB1000Q11Q12Q13Q1nQ1iO3Q11Q12Q13Q1nQ1jO3Q12Q13Q1nQ1kO3O2O2Q1mpB1000O2fBQ12Q13Q1nQ18O3Q1NQ13Q18Q13Q1ZQ1\Q1ZQ1<Q1=Q1]Q1Gf5O1O1S1oO2Q1<Q1_Q1`Q1FQ1Gf5O1O1S1pQ1bQ1LQ1MO1Q1oO2O2Q1LQ1MO1O2Q1gO2O2S1qpB1000Q1lQ1<Q1pQ1gO2S1rpB1000O2pB0122S1sg00_XS1tQ12Q13Q18Q1[O3S1uQ1ZQ1<Q1=Q1]Q1Gf4O1O1S1vO2Q1<Q1_Q1`Q1FQ1Gf4O1O1S1wQ1bQ1LQ1MO1Q1vO2O2Q1LQ1MO1O2Q1gO2O2S1xpB1000Q11Q12Q13Q18Q1iO3S1yQ11Q12Q13Q18Q1jO3S1zQ12Q13Q18Q1kO3S1{O2S1|O2S1}Q1<Q1wQ1gO2S1~pB1000Q1ug00`3S20Q13Q18Q13Q13p-0f0g00`OS21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21g00`lS22Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21n01122000P0000000000000000000000000000000000000000000000000000000000000000i241epB0124S23g00aHS24Q1[f0O6Q21g00adS25Q1qf0O2S26i251HpB2125i263HXvpB0126Q1}Q11Q1yQ1|Q1rf0Q1yQ12g00bCS27g00biS28Q1FQ1Gf6O1O1S29Q1gO2g00cJS2:O3S2;Q20Q13Q18Q23Q24Q1if1O6Q21Q25Q21f0O2S2<i272H0pB2127pB0125Q1<Q29Q1gO2S2=epB0126f0O1Q1|Q11Q1zQ1{Q1<Q1FQ1Gf7O1O1Q1gO2S2>f0Q1zQ12Q27Q28Q1FQ1Gf8O1O1S2?Q1gO2Q2:O3S2@Q20Q13Q18Q23Q24Q1jf1O6Q21Q2<pB2127pB0125Q1<Q2?Q1gO2S2AepB0126f0O1Q1{Q2@Q20Q13Q18Q23Q24Q1kf1O6Q21Q2<pB2127pB0125Q2AepB0126f0O1n200100000021100011000pB0125f0O1n200100000021100011000pB0125O4Q14Q15Q16fFO1O1O1S2Bf0O6pB0123f0O1Q12Q13Q1nQ19O3Q1NQ13Q19Q1sQ1tQ12Q13Q19Q1[O3S2CQ1xpB1000Q11Q12Q13Q19Q1iO3S2DQ11Q12Q13Q19Q1jO3S2EQ12Q13Q19Q1kO3S2FO2S2GO2S2HQ1~pB1000Q2CQ20Q13Q19Q13Q13p-0f0Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q22Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21n01122000P0000000000000000000000000000000000000000000000000000000000000000pB0124S2IQ24Q1[f0O6Q21Q26pB2125pB0126Q2HQ11Q2DQ2GQ1rf0Q2DQ2;Q20Q13Q19Q2IQ24Q1if1O6Q21Q2<pB2127pB0125Q2=epB0126f0O1Q2GQ11Q2EQ2FQ2>f0Q2EQ2@Q20Q13Q19Q2IQ24Q1jf1O6Q21Q2<pB2127pB0125Q2AepB0126f0O1Q2FQ2@Q20Q13Q19Q2IQ24Q1kf1O6Q21Q2<pB2127pB0125Q2AepB0126f0O1n200100000021100011000pB0125f0O1n200100000021100011000pB0125O4Q2Bf0O6pB0123f0O1n200100001021100011000Q14Q15f1O1O1f0O6Q1Hf1O1ei282HspB0128i292s'pB0129Q1VQ1WQ1Hf1O1pB1000pB1129Q1NQ1Bg00d0S2JQ1@Q1?fCO1O1S2Kg00dPQ1LQ1cQ1MO1O1S2LQ1LQ1dQ1MO1O1S2MO2O2Q1BQ1ZQ1<Q1=f0O2S2NQ1<f0Q1@Q1?fDO1O1S2OO2O2i2:1zpB012:g00dmQ2KQ1LQ1fO1S2Pg00eTS2Qg00f4S2RO1g00f`S2SQ2RO1g00g@S2TQ1BO1g00g^S2UQ1BO1g00h<S2Vg00h`S2WQ1BO1g00iKS2Xg00ijS2YQ2Yg00jJS2Zg00jjS2[Q1Bg00kUS2\Q1BQ1=O2S2]g00l8Q2\Q1BQ2PO2S2^O4g00l_S2_O7g00m?Q2WQ1BO1Q2ZO2S2`g00maf0f2Q1Qg00nSS2ag00o3S2bO2Q12Q2ag00oSf0f2O2Q2bO3dg010?Q1BQ1=f1O3O4S2ci2;4__ffpB212;i2<8__varmappB212<i2=5__witpB212=g010^S2dQ1=Q2PO2f0i2>7__arithpB212>S2eO3Q1ZQ1<Q1=Q2JQ2KQ2PO2S2fO2Q2dQ2fQ2PO2O2g011:Q2OQ2PQ1BQ2QQ2RO1Q2SQ2RO1g011ZS2gQ1Bf1O2S2hQ2UQ1BO1g0128S2iQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2VQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2[Q1BQ2]g012\S2jg013CS2kQ1BQ1MO2S2lO4Q2_O7S2mg013fS2nQ2YO1Q2mO8Q2`Q2cpB212;pB212<pB212=i2?4__x1pB012?S2oQ1BQ2NQ1<Q1=f1O2S2ppB1000pB112?S2qf0Q1@Q1?fEO1O1S2rf9O2pB212>Q2eO4Q1<Q2JQ2OQ2PO2Q2OO2p-0Q1BQ1BQ2QQ2RO1Q2SQ2RO1g014HS2sQ1BQ2gQ1Bf2O2S2tf1Q2TQ1BO1O4S2uQ2UQ1BO1Q2iQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2VQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2[Q1BQ2lQ2jQ2kQ1BQ1cQ1MO1O2S2vO4Q2_O7S2wQ2nQ2YO1Q2iQ2WQ1BO1Q2XQ2YQ2YQ2Zg014fS2xQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2mg015JS2yQ2WQ1BO1Q2XQ2YQ2YQ2Zf4O6S2zO7Q2nQ2YO1Q2xQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2mQ2wO7O8O8Q2`Q2cpB212;pB212<pB212=pB012?i2@4__x2pB012@i2A4__p1pB012Ap-0Q1BQ1BQ1<f0f1O2Q1ZQ2pf3O2Q1ZQ1<Q1=f2O2S2{Q1<f2f3O2O2pB1000pB1000pB112?pB112@pB112Af0Q2dQ2JQ1@Q1?fFO1O1S2|Q2PO2S2}Q2PO2Q2|Q2}f1f2O5pB212>pB2127pB2125g015nS2~Q2Kg016LQ2MO1O2g016jQ2KQ2MQ2QQ2RO1Q2SQ2RO1Q2TQ1BO1Q2UQ1BO1Q2VQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2[Q1BQ2]Q2jQ2\Q1BQ2MO2S30O4Q2_O7Q2`Q2cpB212;pB212<pB212=Q1<Q1=Q2MO2f0pB212>O3O6Q1ZQ1<Q1=Q2~Q2KQ1LQ1dQ1dQ1MO1O1O1S31O2S32O2Q1<Q32Q2KO2O2g017Mg017kS33g018HQ1XO1Q1=O2O1S34Q2aQ2aQ1:fFQ2ag019fS35f0g01;GS36g01<hS37g01>ES38fFg01?dS39Q1?fFO1O1O2g01AGS3:O2O1g01BeS3;Q35g01DAS3<Q2MQ1?fFO1O2S3=Q2aQ35Q33g01E_S3>Q2Lg01GAS3?Q1LQ1MO1f0O2S3@O2S3AQ1=O2S3BQ36Q38Q37Q38g01HdS3CfGg01JCS3DQ16fGO1Q3>Q1LQ1MO1f0O2S3EO2O2Q3@O2S3Fg01KcS3GO2Q3?Q2LQ3@O2S3HO2O1Q2aQ35Q33Q3AQ1LQ1MO1O2S3IQ2aQ35Q33g01MAS3JfHO1g01N`S3KO2g01P?S3LQ38Q37Q3CQ3Fg01Q`S3MQ16Q3FO1O1O2g01SCS3NO2Q3HO2S3OO1Q36Q3OO1n0100000020101Q2aQ35Q33Q3AQ2LO2S3PQ36Q38Q37Q3Fg01TaS3QO2Q3HO2O1Q36Q38g01V?S3RQ3Fg01W[S3SO2Q3HO2O1n0100000020000n0100000020101n0100000020001Q3LQ38fGf0O2O1i2B1bn0112100021112B1012Bn0100000020001O2f0Q1NQ1BQ1=Q1BQ1ZQ1<Q1`g01YES3TQ2PQ1>Q1?fFO1O1S3UO2S3VQ1_Q2|Q2~Q2|Q31O2S3WO2S3XO2S3YQ1`Q3VQ2|O2S3ZO2Q1ZQ1<Q1`Q1`Q3TQ1gQ3YO2Q1Tg01YbS3[Q16fFO1Q3:O2S3\O1O2g01[BS3]Q1EfFO1O1S3^O2Q1`Q1`Q3TQ1gQ3ZO2f0O2Q3^O2O2Q1ZQ12Q1BQ1`Q3^Q1DQ1EfFO1O1S3_O2S3`Q3`O3Q1ZQ1<Q3^Q3^O2Q1ZQ1<Q1=Q3UO2Q1ZQ1<Q1=Q3XO2Q1ZQ1<Q1=Q1FQ1GQ16fFO1O1S3aO1S3bO2Q1HQ3\O1O2O2O2O2O2O2O2pB012:Q1tQ1<Q1`Q3TQ2PQ1>Q1?fEO1O1S3cO2S3dQ1_Q2rQ2~Q2rQ31O2O2S3eO2S3fQ1`Q3dQ2rO2S3gO2S3hQ1ZQ1<Q1`Q1`Q3TQ1gQ3fO2S3iQ1TQ3[Q16fEO1Q3:O2S3jO1O2Q3]Q1EfEO1O1S3kO2Q1`Q1`Q3TQ1gQ3gO2S3lQ1=O2Q3kO2S3mO2S3nQ1ZQ12Q1BQ1`Q3kQ1DQ1EfEO1O1O2S3oQ3oO3S3pQ1ZQ1<Q3kQ3kO2S3qQ1ZQ1<Q1=Q3cO2S3rQ1ZQ1<Q1=Q3eO2S3sQ1ZQ1<Q1=Q1FQ1GQ16fEO1O1O1O2S3tQ1HQ3jO1S3uO2S3vO2S3wO2S3xO2S3yO2S3zO2S3{p-0Q1BQ1BQ1BQ2QQ2RO1Q2SQ2RO1Q2sQ1BQ2tf1Q2gQ1Bf3O2S3|O4S3}Q2UQ1BO1Q2iQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2xQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2VQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2[Q1BQ2]Q2jQ2kQ1BQ1dQ1MO1O2S3~O4Q2_O7S40Q2yQ2WQ1BO1Q2XQ2YQ2YQ2Zf5O6O7Q2nQ2YO1Q2VQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2[Q1Bg01\_S41Q1Bg01]BS42Q1BQ2^Q2lO3S43g01]eS44Q1BQ2vQ3~O3O3S45Q2jQ41Q1BQ43Q2vO3S46O4Q2_O7O8Q2`Q2cpB212;pB212<pB212=pB012?pB012@i2C4__x3pB012CpB012Ap-0Q1BQ1BQ1BQ1ZQ2{f3O2Q1<Q1`Q3TQ2Pf1O2S47Q1_f2f3O2O2S48Q1`Q47f2O2S49O2pB1000pB112?pB112@pB112CpB112Af0Q1<Q3WQ2|O2S4:Q3WQ2|Q3Uf2O5pB212>Q1tQ3nQ3zp-0Q1BQ1BQ1BQ1Bg01^HS4;Q2Rg01^hS4<g01_TS4=Q1Bg01`=S4>O2S4?g01`\S4@g01aHS4AQ1BQ4?Q4=Q1Bg01b1S4BQ4BQ4>O1O1S4CO2O3g01bPS4DO2O2Q2QQ2RO1O3Q2SQ2RO1Q2sQ1BQ2sQ1BQ2gQ1Bf4O2f2Q2TQ1BO1O4S4Ef1Q3|O4S4FQ2UQ1BO1Q2iQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2xQ2WQ1BO1Q2XQ2YQ2YQ2ZQ40Q2yQ2WQ1BO1Q2XQ2YQ2YQ2Zf6O6O7Q2nQ2YO1Q2VQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2[Q1BQ41Q1BQ41Q1BQ42Q1BQ2\Q1BQ1gO2S4GQ45O3Q2]O3Q2kQ1BQ1eO2S4HO3Q2jQ41Q1BQ41Q1BQ42Q1BQ4GQ46O3Q2]O3Q4HO3O4Q2_O7O8Q2`Q2cpB212;pB212<pB212=pB012?pB012@pB012Ci2D4__x4pB012DpB012Ap-0Q1BQ1BQ1BQ1BQ1ZQ2{f4O2Q1<Q1`Q1`Q3TQ1gQ48O2Q1=O2f4O2Q1`Q1`Q3TQ1gQ49O2Q1=O2f4O2O2pB1000pB112?pB112@pB112CpB112DpB112Af0Q4:Q3^Q3WQ2|Q3Uf2O6pB212>Q1<Q1`Q1`Q3iQ13Q1BQ14Q15Q3jO1O1S4IQ1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1FQ1GQ3jO1O1S4JQ4JQ4JQ4JQ1LQ1MO1Q1=Q1=Q1=Q1=Q1=Q1=n01121000P0000000000000000000000000000000000000000000000000000000000000000O2Q3kO2Q3mO2eQ3neQ1tQ3pQ3yQ1BQ1BQ2QQ2RO1Q2SQ2RO1Q2uQ2UQ1BO1Q2VQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2[Q1BQ41Q1BQ2lQ2vO3S4Kg01c<S4LQ4KO4Q2_O7Q2`Q2cpB212;pB212<pB212=pB012?pB012@S4MQ1BQ1BQ12Q1BQ1`f0f1O2S4NQ4NO3pB112?pB112@S4Of0Q3_Q3^O2pB212>Q1tQ3qQ3xQ1BQ2QQ2RO1Q2SQ2RO1Q2hQ2UQ1BO1Q2VQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2[Q1BQ2lQ2jQ2lO4Q2_O7Q2`Q2cpB212;pB212<pB212=pB012?S4PQ1BQ1<f0f0O2pB112?S4Qf0Q3^O1pB212>Q1tQ3rQ3wQ2oQ2qf0Q3Uf;O2pB212>Q1tQ3sQ3vp-0Q1BQ1BQ2QQ2RO1Q2SQ2RO1Q2uQ2UQ1BO1Q2iQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2xQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2zQ2VQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2[Q1BQ2vQ2jQ2lO4Q2_O7O7Q2nQ2YO1Q2VQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2[Q1BQ2]Q2jQ44Q1BQ2lQ2vO3O4Q2_O7O8Q2`Q2cpB212;pB212<pB212=pB012?pB012@pB012Ap-0Q1BQ1BQ1Zf2Q1<f1f0O2O2Q1<Q1=Q1_f1f2O2O2pB1000pB112?pB112@pB112Af0Q1<Q1=Q3WO2Q3WQ2|f2O4pB212>Q1tQ3tQ3uQ2oQ2qf0Q3bf6O2pB212>Q1tQ12Q13Q3:Q1[O3S4RQ1ZQ1<Q1=Q1]Q3aO1S4SO2Q1<Q1_Q1`Q3bQ1bQ1LQ1MO1Q4SO2O2Q1LQ1MO1O2Q1gO2O2pB1000Q11Q12Q13Q3:Q1iO3S4TQ11Q12Q13Q3:Q1jO3S4UQ12Q13Q3:Q1kO3S4VO2S4WO2S4XQ1<Q3bQ1gO2pB1000Q4RQ20Q13Q3:Q13Q13p-0f0Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q22Q21Q21Q21Q21Q21n01122000P0000000000000000000000000000000000000000000000000000000000000000pB0124S4YQ24Q1[f0O6Q21Q25Q1ZQ1<Q1=Q1]Q1GQ16fGO1O1S4ZO1S4[O2Q1<Q1_Q1`Q1FQ4ZO1S4\Q1bQ1LQ1MO1Q4[O2O2Q1LQ1MO1O2Q1gO2O2f0O2pB2125pB0126Q4XQ11Q4TQ4WQ1<Q4\Q1gO2f0Q4TQ12Q27Q28Q1FQ1GQ16fHO1O1O1S4]Q1gO2Q2:O3Q20Q13Q3:Q4YQ24Q1if1O6Q21Q2<pB2127pB0125Q1<Q4]Q1gO2epB0126f0O1Q4WQ11Q4UQ4VQ1<Q1FQ1GQ16fIO1O1O1Q1gO2f0Q4UQ12Q27Q28Q1FQ1GQ16fJO1O1O1S4^Q1gO2Q2:O3S4_Q20Q13Q3:Q4YQ24Q1jf1O6Q21Q2<pB2127pB0125Q1<Q4^Q1gO2S4`epB0126f0O1Q4VQ4_Q20Q13Q3:Q4YQ24Q1kf1O6Q21Q2<pB2127pB0125Q4`epB0126f0O1n200100000021100011000pB0125f0O1n200100000021100011000pB0125O4Q1ZQ12Q13Q4IQ1[O3Q1ZQ1<Q1=Q1]Q1GQ3\O1S4aO1S4bO2Q1<Q1_Q1`Q1FQ4aO1S4cQ1bQ1LQ1MO1Q4bO2O2Q1LQ1MO1O2Q1gO2O2pB1000Q11Q12Q13Q4IQ1iO3Q11Q12Q13Q4IQ1jO3Q12Q13Q4IQ1kO3O2O2Q1<Q4cQ1gO2pB1000O2eQ3ueO4O4O4O4O4O4O4Q1ZQ3hQ3{O2S4deQ4deQ1TQ16fEO1O1S4ef3O6Q1ZQ1<Q1`Q3TQ2PQ1>Q1?Q37Q38fEQ39Q1?fEO1O1O2Q3:O2S4fO1S4gO1S4hO2Q1@Q4gO1S4iO2S4jQ3gO2Q1ZQ1<Q1`Q1`Q3TQ1gQ4jO2Q1TQ16Q4fO1S4kO1O2Q3]Q1EQ4fO1S4lO1S4mO2Q1`Q1`Q3lQ4eO2Q3kO2O2Q1ZQ12Q1BQ1`Q4mQ1DQ4lO1O2Q3oO3Q1ZQ1<Q3kQ4mO2Q1ZQ1<Q1=Q4hO2Q1ZQ1<Q1=Q4iO2Q1ZQ1<Q1=Q1FQ1GQ4kO1O1O2Q1HQ4kO1O2O2O2O2O2O2O2eg01ccS4nfEQ4fO2eQ1:fEQ36Q4fO1O2eQ3<Q2MQ1?fEO1O2Q3;Q1QQ3;f0O2Q12Q3;Q3=f0O3Q3;Q12Q3;Q3<Q2MQ1?fHO1O2f0O3Q1:fIQ3;Q35f1Q2aQ35Q3BQ36Q38Q37Q38Q3CfJQ3DQ16fJO1Q3EO2O2Q3@O2S4oQ3GO2Q3HO2O1Q2aQ35Q3IQ2aQ35Q33Q3JfKO1Q3KO2Q3LQ38Q37Q3CQ4oQ3MQ16Q4oO1O1O2Q3NO2Q3HO2S4pO1Q36Q4pO1n0100000020101Q2aQ35Q3PQ36Q38Q37Q4oQ3QO2Q3HO2O1Q36Q38Q3RQ4oQ3SO2Q3HO2O1n0100000020000n0100000020101n0100000020001Q3LQ38fJf0O2O1n0112100021112B1012BO2i2E2EnpB112Ef1g01e1S4qQ12Q3;Q3<Q2MQ1?fIO1O2S4rg01fMS4sf0O1O3g01giQ2MQ1?fJO1O2S4tQ3;p-0Q3<Q2MQ1?fJO1O2g01i@S4uQ1?fKO1f0O2S4vQ4vi2F2b'n0112100021012F1012FS4wQ20Q3;Q3<Q2MQ1?fKO1O2S4xQ3;Q3;p-0f0Q4uQ1?fMO1f0O2S4yQ4yn0112100021012F1012Fi2G1npB012GS4zf0Q4sf2O1f1O6Q4uQ1?fKO1f2O2S4{Q1ZQ12Q1BQ1`Q3TQ2PQ1>f3O1O2Q1@f3O1O2Q1`Q3TQ2PQ1>Q1?fLO1O1S4|O2Q1@Q1?fLO1O1S4}O2O3S4~Q1ZQ12g01jPS50Q1Cf3O1Q1CQ1?fLO1O1O3Q1ZQ1<Q1=Q4|O2Q1<Q1=Q1>f4O1O2pB1000Q1ZQ1<Q1=Q4}O2Q1<Q1=Q1@f4O1O2pB1000Q1<Q1=Q1AQ1?fLO1O1O2Q1<Q1=Q1@Q1?fMO1O1O2Q1BQ1<Q1=Q1CQ1?fOO1f0O2O2pB1120Q1<Q1=Q1Af6O1O2pB1000pB1000pB1000O2O2O2S51Q1:fMQ2aQ35Q33Q3>Q2LQ3?Q1LQ1MO1f4O2S52O2S53Q1=O2Q36Q38Q37Q38Q3CfMQ3DQ16fMO1Q3>Q1LQ1MO1f4O2O2O2Q52O2S54Q3GO2Q3?Q2LQ52O2S55O2O1Q2aQ35Q33Q53Q1LQ1MO1O2Q2aQ35Q33Q3JfNO1Q3KO2Q3LQ38Q37Q3CQ54Q3MQ16Q54O1O1O2Q3NO2Q55O2S56O1Q36Q56O1n0100000020101Q2aQ35Q33Q53Q2LO2Q36Q38Q37Q54Q3QO2Q55O2O1Q36Q38Q3RQ54Q3SO2Q55O2O1n0100000020000n0100000020101n0100000020001O2f0Q12Q1BQ1`Q3TQ2PQ1>f5O1O2Q1@f5O1O2Q1`Q3TQ2PQ1>Q1?fNO1O1O2Q1@Q1?fNO1O1O2O3S57Q1ZQ12Q50Q1Cf6O1Q1CQ1?fOO1O1O3Q1ZQ1<Q1=Q1>Q1?fOO1O1O2Q1<Q1=Q1>f7O1O2pB1000Q1ZQ1<Q1=Q1@Q1?fOO1O1O2Q1<Q1=Q1@f7O1O2pB1000Q1<Q1=Q1AQ1?fOO1O1O2Q1<Q1=Q1@Q1?fPO1O1O2S58Q1BQ1<Q1=Q1CQ1?fRO1f0O2O2pB1120Q1<Q1=Q1Af9O1O2pB1000pB1000pB1000O2O2O2S59Q1ZQ12Q50Q1Cf7O1Q1CQ1?fPO1O1O3S5:Q1ZQ1<Q1=Q1>Q1?fPO1O1O2Q1<Q1=Q1>f8O1O2pB1000Q1ZQ58Q1<Q1=Q1@f8O1O2pB1000Q1<Q1=Q1AQ1?fPO1O1O2Q1<Q1=Q1@Q1?fQO1O1O2Q1BQ1<Q1=Q1CQ1?fSO1f0O2O2pB1120Q1<Q1=Q1Af:O1O2pB1000pB1000pB1000O2O2S5;Q1:fQQ2aQ35Q33Q3>Q2LQ3?Q1LQ1MO1f8O2S5<O2S5=Q1=O2Q36Q38Q37Q38Q3CfQQ3DQ16fQO1Q3>Q1LQ1MO1f8O2O2O2Q5<O2S5>Q3GO2Q3?Q2LQ5<O2S5?O2O1Q2aQ35Q33Q5=Q1LQ1MO1O2Q2aQ35Q33Q3JfRO1Q3KO2Q3LQ38Q37Q3CQ5>Q3MQ16Q5>O1O1O2Q3NO2Q5?O2S5@O1Q36Q5@O1n0100000020101Q2aQ35Q33Q5=Q2LO2Q36Q38Q37Q5>Q3QO2Q5?O2O1Q36Q38Q3RQ5>Q3SO2Q5?O2O1n0100000020000n0100000020101n0100000020001O2f0Q12Q50Q1Cf9O1Q1CQ1?fRO1O1O3S5AQ1ZQ1<Q1=Q1>Q1?fSO1O1O2Q1<Q1=Q1>f;O1O2pB1000Q1ZQ1<Q1=Q1@Q1?fSO1O1O2Q1<Q1=Q1@f;O1O2pB1000Q1<Q1=Q1AQ1?fSO1O1O2Q1<Q1=Q1@Q1?fTO1O1O2S5BQ1BQ1<Q1=Q1CQ1?fVO1f0O2O2pB1120Q1<Q1=Q1Af=O1O2pB1000pB1000pB1000O2O2S5CQ1ZQ1<Q1=Q1>Q1?fTO1O1O2Q1<Q1=Q1>f<O1O2pB1000S5DQ1ZQ5BQ1<Q1=Q1@f<O1O2pB1000Q1<Q1=Q1AQ1?fTO1O1O2Q1<Q1=Q1@Q1?fUO1O1O2Q1BQ1<Q1=Q1CQ1?fWO1f0O2O2pB1120Q1<Q1=Q1Af>O1O2pB1000pB1000pB1000O2S5EQ1:fUQ2aQ35Q33Q3>Q2LQ3?Q1LQ1MO1f<O2S5FO2S5GQ1=O2Q36Q38Q37Q38Q3CfUQ3DQ16fUO1Q3>Q1LQ1MO1f<O2O2O2Q5FO2S5HQ3GO2Q3?Q2LQ5FO2S5IO2O1Q2aQ35Q33Q5GQ1LQ1MO1O2Q2aQ35Q33Q3JfVO1Q3KO2Q3LQ38Q37Q3CQ5HQ3MQ16Q5HO1O1O2Q3NO2Q5IO2S5JO1Q36Q5JO1n0100000020101Q2aQ35Q33Q5GQ2LO2Q36Q38Q37Q5HQ3QO2Q5IO2O1Q36Q38Q3RQ5HQ3SO2Q5IO2O1n0100000020000n0100000020101n0100000020001O2f0Q1<Q1=Q1>Q1?fVO1O1O2Q1<Q1=Q1>f>O1O2pB1000S5KQ1ZQ1<Q1=Q1@Q1?fWO1O1O2Q1<Q1=Q1@f?O1O2pB1000Q1<Q1=Q1AQ1?fWO1O1O2Q1<Q1=Q1@Q1?fXO1O1O2S5LQ1BQ1<Q1=Q1CQ1?fZO1f0O2O2pB1120Q1<Q1=Q1AfAO1O2pB1000pB1000pB1000O2S5MQ1ZQ5LQ1<Q1=Q1@f@O1O2pB1000S5NQ1<Q1=Q1AQ1?fXO1O1O2Q1<Q1=Q1@Q1?fYO1O1O2Q1BQ1<Q1=Q1CQ1?f[O1f0O2O2pB1120Q1<Q1=Q1AfBO1O2pB1000pB1000pB1000S5OQ1:fYQ2aQ35Q33Q3>Q2LQ3?Q1LQ1MO1f@O2S5PO2S5QQ1=O2Q36Q38Q37Q38Q3CfYQ3DQ16fYO1Q3>Q1LQ1MO1f@O2O2O2Q5PO2S5RQ3GO2Q3?Q2LQ5PO2S5SO2O1Q2aQ35Q33Q5QQ1LQ1MO1O2Q2aQ35Q33Q3JfZO1Q3KO2Q3LQ38Q37Q3CQ5RQ3MQ16Q5RO1O1O2Q3NO2Q5SO2S5TO1Q36Q5TO1n0100000020101Q2aQ35Q33Q5QQ2LO2Q36Q38Q37Q5RQ3QO2Q5SO2O1Q36Q38Q3RQ5RQ3SO2Q5SO2O1n0100000020000n0100000020101n0100000020001O2f0Q1<Q1=Q1@Q1?fZO1O1O2Q1<Q1=Q1@fBO1O2pB1000S5UQ1<Q1=Q1AQ1?f[O1O1O2Q1<Q1=Q1@Q1?f\O1O1S5VO2S5WQ1BQ1<Q1=Q1CQ1?f^O1f0O2O2pB1120Q1<Q1=Q1AfEO1O2pB1000pB1000pB1000S5Xg01kiQ2MQ1?f\O1fCfBO4Q1<Q2MQ1@fCO1O2Q33Q3>Q2LQ3?Q1LQ1MO1fDO2O2Q1=O2Q2aQ2aQ1:f_Q2aQ35f0Q36Q38Q37Q38Q3Cf_Q3DQ16f_O1Q3>Q1LQ1MO1fFO2O2S5YO2Q3?Q1LQ1MO1fFO2S5ZO2S5[Q3GO2Q3?Q2LQ5ZO2S5\O2O1Q2aQ35Q33Q3>Q2LQ5ZO2S5]Q1LQ1MO1O2Q2aQ35Q33Q3Jf`O1Q3KO2S5^Q3LQ38Q37Q3CQ5[Q3MQ16Q5[O1O1O2Q3NO2Q5\O2S5_O1Q36Q5_O1n0100000020101Q2aQ35Q33Q5]Q2LO2S5`Q36Q38Q37Q5[Q3QO2Q5\O2O1Q36Q38Q3RQ5[Q3SO2Q5\O2O1n0100000020000n0100000020101n0100000020001O2f0Q1NQ1BQ1=Q1BQ1ZQ1<Q1`Q3TQ2PQ1>fFO1O2Q1_Q1_Q1@fFO1Q1LQ1MO1O2Q2LO2S5aO2S5bQ1`Q3TQ2PQ1>Q1?f_O1O1S5cO2Q1@Q1?f_O1O1S5dO2S5eO2Q1ZQ1<Q1`Q1`Q3TQ1gQ5bO2Q1TQ3[Q5YQ3GO2S5fO1O2Q3]Q1Ef_O1O1S5gO2Q1`Q1`Q3TQ1gQ5eO2f0O2Q5gO2O2Q1ZQ12Q1BQ1`Q5gQ1DQ1Ef_O1O1S5hO2S5iQ5iO3Q1ZQ1<Q5gQ5gO2Q1ZQ1<Q1=Q1>fFO1O2Q1ZQ1<Q1=Q5aO2Q1ZQ1<Q1=Q1FQ1GQ16f_O1O1S5jO1S5kO2Q1HQ5fO1O2O2O2O2O2O2O2pB012:Q1tQ1<Q1`Q3TQ2PQ1>fEO1O2Q1_Q1_Q1@fEO1Q1LQ1MO1O2Q2LO2S5lO2S5mQ1`Q3TQ2PQ1>Q1?f^O1O1O2Q1@Q1?f^O1O1O2S5nO2S5oQ1ZQ1<Q1`Q1`Q3TQ1gQ5mO2S5pQ1TQ3[Q3DQ16f^O1Q3>Q1LQ1MO1fEO2O2S5qQ3GO2S5rO1O2Q3]Q1Ef^O1O1S5sO2Q1`Q1`Q3TQ1gQ5nO2S5tQ1=O2Q5sO2S5uO2S5vQ1ZQ12Q1BQ1`Q5sQ1DQ1Ef^O1O1O2S5wQ5wO3S5xQ1ZQ1<Q5sQ5sO2S5yQ1ZQ1<Q1=Q1>fEO1O2S5zQ1ZQ1<Q1=Q5lO2S5{Q1ZQ1<Q1=Q1FQ1GQ16f^O1O1O1O2S5|Q1HQ5rO1S5}O2S5~O2S60O2S61O2S62O2S63O2S64Q1BQ1BQ1BQ1BQ2QQ2RO1Q2SQ2RO1Q4FQ2UQ1BO1Q2iQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2VQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2[Q1BQ46Q4LQ41Q1BQ42Q1BQ2^Q3~O3Q4HO3S65O4Q2_O7Q2nQ2YO1Q2VQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2[Q1BQ41Q1BQ43Q44Q1BQ44Q1BQ2vQ2\Q1BQ1LQ1MO1O2S66O3Q2\Q1BQ2LO2S67O3O3S68Q2jQ65O4Q2_O7O8Q2`Q2cpB212;pB212<pB212=pB012?pB012@pB012CpB012DS69Q1BQ1BQ1BQ1BQ12Q1BQ1`Q3TQ2Pf0O2f1O2S6:Q1`Q3TQ2Pf2O2f3O2O3Q1<Q1`Q47Q1_Q1_f2Q1LQ1MO1O2Q2LO2O2Q1`Q3TQ2Pf3O2S6;f4O2S6<O2pB1000pB112?pB112@pB112CpB112DS6=f0Q5dQ5cQ1@fFO1Q1>fFO1f@O5pB212>Q1tQ5vQ63Q1BQ1BQ1BQ1BQ1BQ4;Q2RQ4<Q4?Q4@Q4AQ1BQ4?Q4=Q1BQ4BQ4BQ4CO1O1O2O3Q4DO2O2Q2QQ2RO1O3Q2SQ2RO1Q2sQ1BQ4Ef1Q2sQ1BQ2gQ1Bf5O2f3Q2TQ1BO1O4O4Q2UQ1BO1Q2iQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2VQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2[Q1BQ46Q4LQ41Q1BQ42Q1BQ2^Q4HO3Q2kQ1BQ1dQ1cQ1MO1O1S6>O2S6?O3S6@O4Q2_O7Q2nQ2YO1Q2iQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2VQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2[Q1BQ2]Q2jQ6?O4Q2_O7Q2nQ2YO1Q2iQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2VQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2[Q1BQ2]Q2jQ4HO4Q2_O7Q2nQ2YO1Q2VQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2[Q1BQ41Q1BQ41Q1BQ42Q1BQ4GQ68O3Q2]O3Q3~O3Q2jQ41Q1BQ41Q1BQ42Q1BQ4GQ6@O3Q2]O3Q3~O3O4Q2_O7O8O8O8Q2`Q2cpB212;pB212<pB212=pB012?pB012@pB012CpB012Di2H4__x5pB012HS6AQ1BQ1BQ1BQ1BQ1BQ12Q1BQ6:Q6<O3Q1<Q1=f5O2S6BQ6BQ1<Q1`Q1`Q3TQ1gQ1`Q6;Q1_Q1_f4Q1LQ1MO1O2Q2LO2O2O2Q1=O2f5O2Q1`Q1`Q3TQ1gQ1`Q3TQ2Pf6O2f7O2O2Q1=O2f5O2O2pB1000pB1000pB1000pB112?pB112@pB112CpB112DpB112HS6Cf0Q5dQ5cQ5gQ1@fFO1Q1>fFO1f@fSfTO8pB212>Q1<Q1`Q1`Q5pQ13Q1BQ14Q15Q5rO1O1S6DQ1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1FQ1GQ5rO1O1S6EQ6EQ6EQ6EQ1LQ1MO1Q1=Q1=Q1=Q1=Q1=Q1=n01121000P0000000000000000000000000000000000000000000000000000000000000000O2Q5sO2Q5uO2eQ5veQ1tQ5xQ62Q4MQ4Of0Q5hQ5gO2pB212>Q1tQ5yQ61Q4PQ4Qf0Q5gO1pB212>Q1tQ5zQ60Q1BQ1BQ2QQ2RO1Q2SQ2RO1Q2uQ2UQ1BO1Q2iQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2iQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2VQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2[Q1BQ2]Q2jQ2vO4Q2_O7S6FQ2nQ2YO1Q2mO8S6GQ2nQ2YO1Q6GO8Q2`Q2cpB212;pB212<pB212=pB012?pB012@S6HQ1BQ1BQ2pQ2ppB1000Q2{Q2{pB1000pB1000pB112?pB112@S6If0Q5cQ1>fFO1f8fTO4pB212>Q1tQ5{Q5~Q1BQ1BQ1BQ2QQ2RO1Q2SQ2RO1Q3}Q2UQ1BO1Q2iQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2VQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2[Q1BQ30Q2jQ2lO4Q2_O7Q2nQ2YO1Q2iQ2WQ1BO1Q2XQ2YQ2YQ2ZQ40Q2nQ2YO1Q2iQ2WQ1BO1Q2XQ2YQ2YQ2ZQ6FQ2nQ2YO1Q2VQ2WQ1BO1Q2XQ2YQ2YQ2ZQ2[Q1BQ2]Q2jQ44Q1BQ44Q1BQ2lQ66O3Q67O3O4Q2_O7O8O8O8Q2`Q2cpB212;pB212<pB212=pB012?pB012@pB012CS6JQ1BQ1BQ1BQ1<Q2Mf0O2Q1<Q1=f3O2S6KQ6KQ1<Q1=Q1_Q1_f3Q1LQ1MO1O2Q2LO2O2pB1000pB1000pB1000pB112?pB112@pB112CS6Lf0Q5dQ5cQ1@fFO1f2fSfTO6pB212>Q1tQ5|Q5}Q2oQ2qf0Q5kfOO2pB212>Q1tQ12Q13Q3GQ1[O3S6MQ1ZQ1<Q1=Q1]Q5jO1S6NO2Q1<Q1_Q1`Q5kQ1bQ1LQ1MO1Q6NO2O2Q1LQ1MO1O2Q1gO2O2pB1000Q11Q12Q13Q3GQ1iO3S6OQ11Q12Q13Q3GQ1jO3S6PQ12Q13Q3GQ1kO3S6QO2S6RO2S6SQ1<Q5kQ1gO2pB1000Q6MQ20Q13Q3GQ13Q13p-0f0Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q22Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21n01122000P0000000000000000000000000000000000000000000000000000000000000000pB0124S6TQ24Q1[f0O6Q21Q25Q1ZQ1<Q1=Q1]Q1GQ16f`O1O1S6UO1S6VO2Q1<Q1_Q1`Q1FQ6UO1S6WQ1bQ1LQ1MO1Q6VO2O2Q1LQ1MO1O2Q1gO2O2f0O2pB2125pB0126Q6SQ11Q6OQ6RQ1<Q6WQ1gO2f0Q6OQ12Q27Q28Q1FQ1GQ16faO1O1S6XO1S6YQ1gO2Q2:O3Q20Q13Q3GQ6TQ24Q1if1O6Q21Q2<pB2127pB0125Q1<Q6YQ1gO2S6ZepB0126f0O1Q6RQ11Q6PQ6QQ1<Q1FQ1GQ16fbO1O1S6[O1S6\Q1gO2S6]f0Q6PQ12Q27Q28Q1FQ1GQ16fcO1O1O1S6^Q1gO2Q2:O3S6_Q20Q13Q3GQ6TQ24Q1jf1O6Q21Q2<pB2127pB0125Q1<Q6^Q1gO2S6`epB0126f0O1Q6QQ6_Q20Q13Q3GQ6TQ24Q1kf1O6Q21Q2<pB2127pB0125Q6`epB0126f0O1n200100000021100011000pB0125f0O1n200100000021100011000pB0125O4Q1ZQ12Q13Q6DQ1[O3Q1ZQ1<Q1=Q1]Q1GQ5fO1S6aO1S6bO2Q1<Q1_Q1`Q1FQ6aO1S6cQ1bQ1LQ1MO1Q6bO2O2Q1LQ1MO1O2Q1gO2O2pB1000Q11Q12Q13Q6DQ1iO3Q11Q12Q13Q6DQ1jO3Q12Q13Q6DQ1kO3O2O2Q1<Q6cQ1gO2pB1000O2eQ5}eO4O4O4O4O4O4O4Q1ZQ5oQ64O2S6deQ6deQ1TQ16f^O1O1S6efLO6Q1ZQ1<Q1`Q3TQ2PQ1>Q1?Q38Q37Q38Q3Cf^Q5qO2Q3?Q1LQ1MO1fEO2S6fO2Q3GO2Q3?Q2LQ6fO2O2S6gO1S6hO1S6iO2Q1@Q6hO1S6jO2S6kQ5nO2Q1ZQ1<Q1`Q1`Q3TQ1gQ6kO2Q1TQ16Q6gO1S6lO1O2Q3]Q1EQ6gO1S6mO1S6nO2Q1`Q1`Q5tQ6eO2Q5sO2O2Q1ZQ12Q1BQ1`Q6nQ1DQ6mO1O2Q5wO3Q1ZQ1<Q5sQ6nO2Q1ZQ1<Q1=Q6iO2Q1ZQ1<Q1=Q6jO2Q1ZQ1<Q1=Q1FQ1GQ6lO1O1O2Q1HQ6lO1O2O2O2O2O2O2O2eQ4nf^Q6gO2eQ1:f^Q36Q6gO1O2eQ33Q3>Q2LQ6fO2Q1LQ1MO1O2Q2aQ2aQ1:f`Q2aQ35f0Q2aQ35Q33Q3JfaO1Q3KO2Q3LQ38Q37Q3CQ38Q3Cf`Q3DQ16f`O1Q3>Q1LQ1MO1fGO2O2S6oO2Q3?Q1LQ1MO1fGO2S6pO2S6qQ3MQ16Q6qO1O1O2Q3NO2Q3?Q2LQ6pO2S6rO2S6sO1S6tQ36Q6sO1S6un0100000020101Q2aQ35Q33Q3>Q2LQ6pO2Q2LO2Q36Q38Q37Q6qQ3QO2Q6rO2S6vO1S6wQ36Q38Q3RQ6qQ3SO2Q6rO2S6xO1S6yn0100000020000n0100000020101O2f0Q5^Q2aQ2aQ1:faQ2aQ35f0Q3LQ38Q37Q3CQ38Q3CfaQ3DQ16faO1Q3>Q1LQ1MO1fHO2O2S6zO2Q3?Q1LQ1MO1fHO2S6{O2S6|Q3MQ16Q6|O1O1O2Q3NO2Q3?Q2LQ6{O2S6}O2S6~O1Q36Q6~O1n0100000020101O2f0Q1NQ1BQ1=Q1BQ1ZQ1<Q1`Q3TQ2PQ1>fHO1O2Q1_Q1_Q1@fHO1Q1LQ1MO1O2Q2LO2S70O2S71Q1`Q3TQ2PQ1>Q1?faO1O1S72O2Q1@Q1?faO1O1S73O2S74O2S75Q1ZQ1<Q1`Q1`Q3TQ1gQ71O2S76Q1TQ3[Q3MQ6zO1S77Q3NO2S78O1O2Q3]Q1EfaO1O1S79O2Q1`Q1`Q3TQ1gQ74O2f0O2Q79O2S7:O2Q1ZQ12Q1BQ1`Q79Q1DQ1EfaO1O1S7;O2S7<Q7<O3S7=Q1ZQ1<Q79Q79O2S7>Q1ZQ1<Q1=Q1>fHO1O2S7?Q1ZQ1<Q1=Q70O2S7@Q1ZQ1<Q1=Q1FQ1GQ77O1O1O2Q1HQ78O1O2O2O2O2O2O2O2pB012:Q1tQ1<Q1`Q3TQ2PQ1>fGO1O2Q1_Q1_Q1@fGO1Q1LQ1MO1O2Q2LO2S7AO2S7BQ1`Q3TQ2PQ1>Q1?f`O1O1O2Q1@Q1?f`O1O1O2S7CO2S7DQ1ZQ1<Q1`Q1`Q3TQ1gQ7BO2S7EQ1TQ3[g01mMS7Fg01o1S7Gg020US7Hg0228S7IQ6og023[S7JO2Q1LQ1dQ1eO1O1S7KO2g025;S7LO2Q1LQ6>O1S7MO2S7NQ3NO2S7OO1O2Q3]Q1Ef`O1O1S7PO2Q1`Q1`Q3TQ1gQ7CO2S7QQ1=O2Q7PO2S7RO2S7SQ1ZQ12Q1BQ1`Q7PQ1DQ1Ef`O1O1O2S7TQ7TO3S7UQ1ZQ1<Q7PQ7PO2S7VQ1ZQ1<Q1=Q1>fGO1O2S7WQ1ZQ1<Q1=Q7AO2S7XQ1ZQ1<Q1=Q6WO2S7YQ1HQ7OO1S7ZO2S7[O2S7\O2S7]O2S7^O2S7_O2Q69Q6=f0Q73Q72Q1@fHO1Q1>fHO1fBO5pB212>S7`Q1tQ7SQ7_Q6AQ6Cf0Q73Q72Q79Q1@fHO1Q1>fHO1fBfUfVO8pB212>S7aQ1<Q1`Q1`Q7EQ13Q1BQ14Q15Q7OO1O1S7bQ1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1FQ1GQ7OO1O1S7cQ7cQ7cQ7cQ1LQ1MO1Q1=Q1=Q1=Q1=Q1=Q1=n01121000P0000000000000000000000000000000000000000000000000000000000000000O2Q7PO2Q7RO2eQ7SeQ1tQ7UQ7^Q4MQ4Of0Q7;Q79O2pB212>S7dQ1tQ7VQ7]Q4PQ4Qf0Q79O1pB212>S7eQ1tQ7WQ7\Q6HQ6If0Q72Q1>fHO1f:fVO4pB212>S7fQ1tQ7XQ7[Q6JQ6Lf0Q73Q72Q1@fHO1f4fUfVO6pB212>S7gQ1tQ7YQ7ZQ2oQ2qf0Q6YfQO2pB212>S7hQ1tQ12Q13Q3NQ1[O3S7iQ1ZQ1<Q1=Q1]Q6XO1S7jO2Q1<Q1_Q1`Q6YQ1bQ1LQ1MO1Q7jO2O2Q1LQ1MO1O2Q1gO2O2S7kpB1000Q11Q12Q13Q3NQ1iO3S7lQ11Q12Q13Q3NQ1jO3S7mQ12Q13Q3NQ1kO3S7nO2S7oO2S7pQ6ZpB1000Q7iQ20Q13Q3NQ13Q13p-0f0Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q22Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21n01122000P0000000000000000000000000000000000000000000000000000000000000000pB0124S7qQ24Q1[f0O6Q21Q25Q1ZQ1<Q1=Q1]Q6[O1S7rO2Q1<Q1_Q1`Q6\Q1bQ1LQ1MO1Q7rO2O2Q1LQ1MO1O2Q1gO2O2f0O2S7spB2125pB0126Q7pQ11Q7lQ7oQ6]f0Q7lQ6_Q20Q13Q3NQ7qQ24Q1if1O6Q21Q2<pB2127pB0125Q6`epB0126f0O1Q7oQ11Q7mQ7nQ1<Q1FQ1GQ16fdO1O1O1Q1gO2S7tf0Q7mQ12Q27Q28Q1FQ1GQ16feO1O1O1S7uQ1gO2Q2:O3S7vQ20Q13Q3NQ7qQ24Q1jf1O6Q21Q2<pB2127pB0125Q1<Q7uQ1gO2S7wepB0126f0O1Q7nQ7vQ20Q13Q3NQ7qQ24Q1kf1O6Q21Q2<pB2127pB0125Q7wepB0126f0O1n200100000021100011000pB0125f0O1n200100000021100011000pB0125O4Q1ZQ12Q13Q7bQ1[O3Q1ZQ1<Q1=Q1]Q1GQ3[Q7FQ7GQ7HQ7IQ6zQ7JO2Q7KO2Q7LO2Q7MO2Q3NO2O1S7xO1S7yO2Q1<Q1_Q1`Q1FQ7xO1S7zQ1bQ1LQ1MO1Q7yO2O2Q1LQ1MO1O2Q1gO2O2pB1000Q11Q12Q13Q7bQ1iO3Q11Q12Q13Q7bQ1jO3Q12Q13Q7bQ1kO3O2O2Q1<Q7zQ1gO2pB1000O2eQ7ZeO4O4O4O4O4O4O4Q1ZQ7DQ1ZQ7SQ1ZQ7UQ1ZQ7VQ1ZQ7WQ1ZQ7XQ1ZQ1<Q1=Q1FQ1GQ7NO1O1O2Q7ZO2O2O2O2O2O2O2eQ1ZQ7DQ1ZQ1<Q1`Q1`Q7EQ1TQ3[Q3MQ6oO1S7{Q3NO2S7|O1O2Q7PO2Q7RO2Q1ZQ7UQ1ZQ7VQ1ZQ7WQ1ZQ7XQ1ZQ1<Q1=Q1FQ1GQ7{O1O1O2Q1HQ7|O1O2O2O2O2O2O2O2eQ1TQ16f`O1O1S7}fNO6Q1ZQ1<Q1`Q3TQ2PQ1>Q1?Q6sO1S7~O1S80O2Q1@Q7~O1S81O2S82Q7CO2Q1ZQ1<Q1`Q1`Q3TQ1gQ82O2Q1TQ16Q6sO1S83O1O2Q3]Q1EQ6sO1S84O1S85O2Q1`Q1`Q7QQ7}O2Q7PO2S86O2Q1ZQ12Q1BQ1`Q85Q1DQ84O1O2Q7TO3Q1ZQ1<Q7PQ85O2Q1ZQ1<Q1=Q80O2Q1ZQ1<Q1=Q81O2Q1ZQ1<Q1=Q1FQ1GQ83O1O1O2Q1HQ83O1O2O2O2O2O2O2O2eQ4nf`Q6sO2eS87Q1:f`Q6tO2eQ87Q1:f`Q6uO2en0112B01020101i2I2b0pB212IQ5`Q2aQ2aQ1:faQ2aQ35f0Q36Q38Q37Q6|Q3QO2Q6}O2O1Q36Q38Q3RQ6|Q3SO2Q6}O2O1n0100000020000O2f0Q1NQ1BQ1=Q1BQ1ZQ75Q1ZQ1<Q1`Q1`Q76Q1TQ3[Q6zQ3QO2S88O1O2Q79O2Q7:O2Q1ZQ7=Q1ZQ7>Q1ZQ7?Q1ZQ7@Q1ZQ1<Q1=Q6YO2S89Q1HQ88O1O2O2O2O2O2O2O2pB012:Q1tQ7DQ1ZQ1<Q1`Q1`Q7EQ1TQ3[Q6oQ3QO2S8:O1O2Q7PO2Q7RO2S8;Q1ZQ7UQ1ZQ7VQ1ZQ7WQ1ZQ7XQ1ZQ7YQ1HQ8:O1S8<O2S8=O2S8>O2S8?O2S8@O2S8AO2S8BQ7`Q1tQ8;Q8AQ7aQ1<Q1`Q1`Q7EQ13Q1BQ14Q15Q8:O1O1S8CQ1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1FQ1GQ8:O1O1S8DQ8DQ8DQ8DQ1LQ1MO1Q1=Q1=Q1=Q1=Q1=Q1=n01121000P0000000000000000000000000000000000000000000000000000000000000000O2Q7PO2Q7RO2eQ8;eQ1tQ7UQ8@Q7dQ1tQ7VQ8?Q7eQ1tQ7WQ8>Q7fQ1tQ7XQ8=Q7gQ1tQ7YQ8<Q7hQ1tQ12Q13Q3QQ1[O3S8EQ7kpB1000Q11Q12Q13Q3QQ1iO3S8FQ11Q12Q13Q3QQ1jO3S8GQ12Q13Q3QQ1kO3S8HO2S8IO2S8JQ6ZpB1000Q8EQ20Q13Q3QQ13Q13p-0f0Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q22Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21n01122000P0000000000000000000000000000000000000000000000000000000000000000pB0124S8KQ24Q1[f0O6Q21Q7spB2125pB0126Q8JQ11Q8FQ8IQ6]f0Q8FQ6_Q20Q13Q3QQ8KQ24Q1if1O6Q21Q2<pB2127pB0125Q6`epB0126f0O1Q8IQ11Q8GQ8HQ7tf0Q8GQ7vQ20Q13Q3QQ8KQ24Q1jf1O6Q21Q2<pB2127pB0125Q7wepB0126f0O1Q8HQ7vQ20Q13Q3QQ8KQ24Q1kf1O6Q21Q2<pB2127pB0125Q7wepB0126f0O1n200100000021100011000pB0125f0O1n200100000021100011000pB0125O4Q1ZQ12Q13Q8CQ1[O3Q1ZQ1<Q1=Q1]Q1GQ88O1S8LO1S8MO2Q1<Q1_Q1`Q1FQ8LO1S8NQ1bQ1LQ1MO1Q8MO2O2Q1LQ1MO1O2Q1gO2O2pB1000Q11Q12Q13Q8CQ1iO3Q11Q12Q13Q8CQ1jO3Q12Q13Q8CQ1kO3O2O2Q1<Q8NQ1gO2pB1000O2eQ8<eO4O4O4O4O4O4O4Q1ZQ7DQ8BO2S8OeQ8OeQ7}fNO6Q1ZQ1<Q1`Q3TQ2PQ1>Q1?Q6vO1S8PO1S8QO2Q1@Q8PO1S8RO2S8SQ7CO2Q1ZQ1<Q1`Q1`Q3TQ1gQ8SO2Q1TQ16Q6vO1S8TO1O2Q3]Q1EQ6vO1S8UO1S8VO2Q86O2Q1ZQ12Q1BQ1`Q8VQ1DQ8UO1O2Q7TO3Q1ZQ1<Q7PQ8VO2Q1ZQ1<Q1=Q8QO2Q1ZQ1<Q1=Q8RO2Q1ZQ1<Q1=Q1FQ1GQ8TO1O1O2Q1HQ8TO1O2O2O2O2O2O2O2eQ4nf`Q6vO2eQ1:f`Q6wO2eQ1NQ1BQ1=Q1BQ1ZQ75Q1ZQ1<Q1`Q1`Q76Q1TQ3[Q6zg026[S8WO2S8XO1O2Q79O2Q7:O2Q1ZQ7=Q1ZQ7>Q1ZQ7?Q1ZQ7@Q1ZQ89Q1HQ8XO1O2O2O2O2O2O2O2pB012:Q1tQ7DQ1ZQ1<Q1`Q1`Q7EQ1TQ3[Q6oQ8WO2S8YO1O2Q7PO2Q7RO2S8ZQ1ZQ7UQ1ZQ7VQ1ZQ7WQ1ZQ7XQ1ZQ7YQ1HQ8YO1S8[O2S8\O2S8]O2S8^O2S8_O2S8`O2S8aQ7`Q1tQ8ZQ8`Q7aQ1<Q1`Q1`Q7EQ13Q1BQ14Q15Q8YO1O1S8bQ1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1FQ1GQ8YO1O1S8cQ8cQ8cQ8cQ1LQ1MO1Q1=Q1=Q1=Q1=Q1=Q1=n01121000P0000000000000000000000000000000000000000000000000000000000000000O2Q7PO2Q7RO2eQ8ZeQ1tQ7UQ8_Q7dQ1tQ7VQ8^Q7eQ1tQ7WQ8]Q7fQ1tQ7XQ8\Q7gQ1tQ7YQ8[Q7hQ1tQ12Q13Q8WQ1[O3S8dQ7kpB1000Q11Q12Q13Q8WQ1iO3S8eQ11Q12Q13Q8WQ1jO3S8fQ12Q13Q8WQ1kO3S8gO2S8hO2S8iQ6ZpB1000Q8dQ20Q13Q8WQ13Q13p-0f0Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q21Q22Q21Q21n01122000P0000000000000000000000000000000000000000000000000000000000000000pB0124S8jQ24Q1[f0O6Q21Q7spB2125pB0126Q8iQ11Q8eQ8hQ6]f0Q8eQ6_Q20Q13Q8WQ8jQ24Q1if1O6Q21Q2<pB2127pB0125Q6`epB0126f0O1Q8hQ11Q8fQ8gQ7tf0Q8fQ7vQ20Q13Q8WQ8jQ24Q1jf1O6Q21Q2<pB2127pB0125Q7wepB0126f0O1Q8gQ7vQ20Q13Q8WQ8jQ24Q1kf1O6Q21Q2<pB2127pB0125Q7wepB0126f0O1n200100000021100011000pB0125f0O1n200100000021100011000pB0125O4Q1ZQ12Q13Q8bQ1[O3Q1ZQ1<Q1=Q1]Q1GQ8XO1S8kO1S8lO2Q1<Q1_Q1`Q1FQ8kO1S8mQ1bQ1LQ1MO1Q8lO2O2Q1LQ1MO1O2Q1gO2O2pB1000Q11Q12Q13Q8bQ1iO3Q11Q12Q13Q8bQ1jO3Q12Q13Q8bQ1kO3O2O2Q1<Q8mQ1gO2pB1000O2eQ8[eO4O4O4O4O4O4O4Q1ZQ7DQ8aO2S8neQ8neQ7}fNO6Q1ZQ1<Q1`Q3TQ2PQ1>Q1?Q6xO1S8oO1S8pO2Q1@Q8oO1S8qO2S8rQ7CO2Q1ZQ1<Q1`Q1`Q3TQ1gQ8rO2Q1TQ16Q6xO1S8sO1O2Q3]Q1EQ6xO1S8tO1S8uO2Q86O2Q1ZQ12Q1BQ1`Q8uQ1DQ8tO1O2Q7TO3Q1ZQ1<Q7PQ8uO2Q1ZQ1<Q1=Q8pO2Q1ZQ1<Q1=Q8qO2Q1ZQ1<Q1=Q1FQ1GQ8sO1O1O2Q1HQ8sO1O2O2O2O2O2O2O2eQ4nf`Q6xO2eQ1:f`Q6yO2en0112B01020101pB212In0112B01020101pB212In0112B01020101pB212Ii2J3HokpB212Ji2K2E5pB012Ki2L2E4pB012Lf1f0O2n2001000010121000000pB0125i2M2E3pB012Mf1f0O2n2001000010121000000pB0125i2N2E2pB012Nf1f0O2n2011000010121000000pB0125i2O2E1pB012Of1f0O2n2011000010121000000i2P2HNpB212PpB212PpB012EpB012Bf0O1Q4qQ12Q3;Q4rg0289S8vf0O1O3Q4tQ4wQ20Q3;Q4xQ4zf0Q8vf2O1f1O6Q4{Q1ZQ4~Q51Q1:fMQ3LQ38fMf4O2O1O2f0Q57Q59Q1ZQ5:Q5;Q1:fQQ3LQ38fQf8O2O1O2f0Q5AQ5CQ1ZQ5DQ5EQ1:fUQ3LQ38fUf<O2O1O2f0Q5KQ5MQ1ZQ5NQ5OQ1:fYQ3LQ38fYf@O2O1O2f0Q5UQ5Xg029Uf\fCQ1tQ12Q1BQ1`Q3TQ2PQ1>fCO1O2Q1@fCO1O2Q1`Q3TQ2PQ1>Q1?f\O1O1S8wO2Q5VO2O3Q1ZQ12Q50Q1CfCO1Q1CQ1?f\O1O1O3S8xQ1ZQ1<Q1=Q8wO2Q1<Q1=Q1>fDO1O2pB1000S8yQ1ZQ5WQ1<Q1=Q1@fDO1O2pB1000S8zQ1<Q1=Q1AQ1?f\O1O1O2Q1<Q1=Q1@Q1?f]O1O1O2Q1BQ1<Q1=Q1CQ1?f_O1f0O2O2pB1120Q1<Q1=Q1AfFO1O2pB1000pB1000pB1000S8{O2S8|O2S8}O2f=Q1tQ8xQ8}f9Q1tQ8yQ8|f5Q1tQ8zQ8{f1f0O4O4O4O4Q4uQ1?f\O1fCO2efQfPfLfKO7Q1:f\Q3LQ38f\fCO2O1O2epB012KpB012Lf1f0O2n2001000000121000000pB0125pB012Mf1f0O2n2001000000121000000pB0125pB012Nf1f0O2n2011000000121000000pB0125pB012Of1f0O2n2011000000121000000pB212PpB212PpB012EpB012Bf0O1n0112G01021112B1112Bf0O1pB212EpB212Gn0112B01020101pB212BQ1:fDQ2aQ35Q34Q36Q37Q38fDQ39Q1?fDO1O1O2Q3:O2O1Q3;Q35Q3<Q2MQ1?fDO1O2Q2aQ35Q3BQ36Q38Q37Q38Q3CfEQ3DQ16fEO1Q3EO2O2Q3@O2S8~Q3GO2Q3HO2O1Q2aQ35Q3IQ2aQ35Q33Q3JfFO1Q3KO2Q3LQ38Q37Q3CQ8~Q3MQ16Q8~O1O1O2Q3NO2Q3HO2S90O1Q36Q90O1n0100000020101Q2aQ35Q3PQ36Q38Q37Q8~Q3QO2Q3HO2O1Q36Q38Q3RQ8~Q3SO2Q3HO2O1n0100000020000n0100000020101n0100000020001Q3LQ38fEf0O2O1n0112100021112B1012Bn0100000020001O2eQ1:fDQ1;fEfDO2O2ei2Q2HkpB212Qi2R3HaxpB212Ri2S3HcppB212Si2T2HapB012Ti2U2HlpB012Ui2V5HleftpB012Vi2W3HbypB012Wi2X3HhopB012Xi2Y2HbpB012Yi2Z2HhpB012Zf6f5f4f3f2f1f0O7i2[7ce_havei2\7ce_bitsi2]7ce_holdi2^8ce_bytesi2_7ce_lefti2`7ce_len0i2a6ce_auxn10100000017112[12\12]12^12_12`12apB2125i2b3Hm2pB012bi2c2CEpB012ci2d1qpB012di2e1cpB012eo").
Qed.

Lemma cost_TYPE :
  forall c q, CEntry q -> h_mode (s_hdr (q_st q)) = M_TYPE ->
  CostStep q (inf_TYPE c q).
Proof.
  intros c q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_TYPE.
  destruct (Z.eqb (n_flush c) Z_BLOCK || Z.eqb (n_flush c) Z_TREES).
  - cbn [CostStep]. unfold CB. cb8; try assumption; try lia.
  - apply cost_TYPEDO; [exact CE | left; exact Hm].
Qed.

Lemma call_TYPE : forall c q q1,
  CB q q1 -> 0 <= br_have (q_br q1) -> 0 <= br_bits (q_br q1) ->
  0 <= br_hold (q_br q1) -> (forall j, 0 <= br_in (q_br q1) j) ->
  0 <= o_left (q_ob q1) ->
  h_mode (s_hdr (q_st q1)) = M_TYPE ->
  CostStep q (inf_TYPE c q1).
Proof.
  intros c q q1 HCB H1 H2 H2h H2y H3 Hm. eapply CostStep_pre; [exact HCB|].
  destruct HCB as (_&_&_&_&_&_&C7&C8).
  apply cost_TYPE; [constructor; assumption | exact Hm].
Qed.

Lemma cost_DICT :
  forall c q, CEntry q -> h_mode (s_hdr (q_st q)) = M_DICT ->
  CostStep q (inf_DICT c q).
Proof.
  intros c q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_DICT.
  destruct (Z.eqb (h_havedict (s_hdr (q_st q))) 0).
  - cbn [CostStep]. unfold CB, Kq, Wq, cpend, q_restore. bsimp.
    rewrite !Hm. cbv beta iota.
    cb8; try lia.
    unfold CostAux. bsimp. rewrite !Hm. aux_vac.
  - eapply call_TYPE;
      [| bsimp; exact Hh | bsimp; exact Hb | bsimp; exact Hho
       | bsimp; exact Hby | bsimp; exact Hleft | bsimp; reflexivity].
    unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
    cb8; try lia.
    unfold CostAux. bsimp. aux_vac.
Qed.

Lemma call_DICT : forall c q q1,
  CB q q1 -> 0 <= br_have (q_br q1) -> 0 <= br_bits (q_br q1) ->
  0 <= br_hold (q_br q1) -> (forall j, 0 <= br_in (q_br q1) j) ->
  0 <= o_left (q_ob q1) ->
  h_mode (s_hdr (q_st q1)) = M_DICT ->
  CostStep q (inf_DICT c q1).
Proof.
  intros c q q1 HCB H1 H2 H2h H2y H3 Hm. eapply CostStep_pre; [exact HCB|].
  destruct HCB as (_&_&_&_&_&_&C7&C8).
  apply cost_DICT; [constructor; assumption | exact Hm].
Qed.

Lemma cost_DICTID :
  forall c q, CEntry q -> h_mode (s_hdr (q_st q)) = M_DICTID ->
  CostStep q (inf_DICTID c q).
Proof.
  intros c q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_DICTID.
  destruct (inf_nb 32 (q_br q)) as [b|b] eqn:En;
    pose proof (inf_nb_brok 32 (q_br q)) as HN; rewrite En in HN;
    unfold brok in HN; destruct HN as (E1&E2&E3&E4&E5).
  - eapply call_DICT;
      [| bsimp; apply E3; lia | bsimp; lia | bsimp; lia
       | bsimp; intros j; rewrite E2; apply Hby
       | bsimp; exact Hleft | bsimp; reflexivity].
    unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
    unfold br_initbits. bsimp.
    cb8; try lia; try (apply E3; lia).
    unfold CostAux. bsimp. aux_vac.
  - cbn [CostStep].
    eapply CB_qset_br; try assumption.
    unfold brok. repeat split; assumption.
Qed.

(* ==========================================================================
   11.  The gzip header chain: HCRC <- COMMENT <- NAME <- EXTRA <- EXLEN
        <- OS <- TIME <- FLAGS <- HEAD.
   ========================================================================== *)

Lemma gz_strz_bounds :
  forall f a i have copy copy' len,
    gz_strz f a i have copy = Some (copy', len) ->
    copy < copy' /\ (copy + 1 <= have -> copy' <= have).
Proof.
  induction f as [|f IH]; intros a i have copy copy' len H;
    cbn [gz_strz] in H; [discriminate|].
  destruct (negb (Z.eqb (a i) 0) && Z.ltb (copy + 1) have) eqn:G.
  - apply andb_prop in G as [_ G2]. apply Z.ltb_lt in G2.
    apply IH in H as [IH1 IH2].
    split; [lia | intros _; apply IH2; lia].
  - injection H as <- <-. split; [lia | intros; lia].
Qed.

Lemma cost_HCRC :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_HCRC ->
  CostStep q (inf_HCRC q).
Proof.
  intros q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_HCRC. cbv zeta.
  destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 512) 0)).
  - destruct (inf_nb 16 (q_br q)) as [b|b] eqn:En;
      pose proof (inf_nb_brok 16 (q_br q)) as HN; rewrite En in HN;
      unfold brok in HN; destruct HN as (E1&E2&E3&E4&E5).
    + destruct (negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0)
                && negb (Z.eqb (br_hold b)
                          (Z.land (h_check (s_hdr (q_st q))) 65535))).
      * cbn [CostStep]. unfold CB, Kq, Wq, cpend. bsimp.
        rewrite !Hm. cbv beta iota.
        cb8; try lia; try (apply E3; lia).
        unfold CostAux. bsimp. aux_vac.
      * cbn [CostStep]. unfold CB, Kq, Wq, cpend. bsimp.
        rewrite !Hm. cbv beta iota. unfold br_initbits. bsimp.
        cb8; try lia; try (apply E3; lia).
        unfold CostAux. bsimp. aux_vac.
    + cbn [CostStep].
      eapply CB_qset_br; try assumption.
      unfold brok. repeat split; assumption.
  - cbn [CostStep]. unfold CB, Kq, Wq, cpend. bsimp.
    rewrite !Hm. cbv beta iota.
    cb8; try lia.
    unfold CostAux. bsimp. aux_vac.
Qed.

Lemma call_HCRC : forall q q1,
  CB q q1 -> 0 <= br_have (q_br q1) -> 0 <= br_bits (q_br q1) ->
  0 <= br_hold (q_br q1) -> (forall j, 0 <= br_in (q_br q1) j) ->
  0 <= o_left (q_ob q1) ->
  h_mode (s_hdr (q_st q1)) = M_HCRC ->
  CostStep q (inf_HCRC q1).
Proof.
  intros q q1 HCB H1 H2 H2h H2y H3 Hm. eapply CostStep_pre; [exact HCB|].
  destruct HCB as (_&_&_&_&_&_&C7&C8).
  apply cost_HCRC; [constructor; assumption | exact Hm].
Qed.

Lemma cost_COMMENT :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_COMMENT ->
  CostStep q (inf_COMMENT q).
Proof.
  intros q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_COMMENT. cbv zeta.
  destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 4096) 0)).
  - destruct (Z.eqb_spec (br_have (q_br q)) 0) as [Hv0|Hv0].
    { cbn [CostStep]. unfold CB. cb8; try assumption; try lia. }
    destruct (gz_strz (Z.to_nat (br_have (q_br q))) (br_in (q_br q))
                (br_next (q_br q)) (br_have (q_br q)) 0)
      as [[copy len]|] eqn:Es; [|exact I].
    apply gz_strz_bounds in Es as [Ec1 Ec2].
    specialize (Ec2 ltac:(lia)).
    destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 512) 0)
              && negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0));
      cbv beta iota;
      (destruct (negb (Z.eqb len 0));
       [
         cbn [CostStep]; unfold CB, Kq, Wq, cpend, br_consume; bsimp;
         rewrite !Hm; cbv beta iota;
         cb8; try lia;
         unfold CostAux; bsimp; rewrite !Hm; aux_vac
       | (* fallthrough to HCRC *)
         eapply call_HCRC;
         [ unfold CB, Kq, Wq, cpend, br_consume; bsimp;
           rewrite !Hm; cbv beta iota;
           cb8; try lia;
           unfold CostAux; bsimp; aux_vac
         | unfold br_consume; bsimp; lia
         | unfold br_consume; bsimp; exact Hb
         | unfold br_consume; bsimp; exact Hho
         | unfold br_consume; bsimp; exact Hby
         | bsimp; exact Hleft
         | bsimp; reflexivity ] ]).
  - eapply call_HCRC;
      [| bsimp; exact Hh | bsimp; exact Hb | bsimp; exact Hho
       | bsimp; exact Hby | bsimp; exact Hleft | bsimp; reflexivity].
    unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
    cb8; try lia.
    unfold CostAux. bsimp. aux_vac.
Qed.

Lemma call_COMMENT : forall q q1,
  CB q q1 -> 0 <= br_have (q_br q1) -> 0 <= br_bits (q_br q1) ->
  0 <= br_hold (q_br q1) -> (forall j, 0 <= br_in (q_br q1) j) ->
  0 <= o_left (q_ob q1) ->
  h_mode (s_hdr (q_st q1)) = M_COMMENT ->
  CostStep q (inf_COMMENT q1).
Proof.
  intros q q1 HCB H1 H2 H2h H2y H3 Hm. eapply CostStep_pre; [exact HCB|].
  destruct HCB as (_&_&_&_&_&_&C7&C8).
  apply cost_COMMENT; [constructor; assumption | exact Hm].
Qed.

Lemma cost_NAME :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_NAME ->
  CostStep q (inf_NAME q).
Proof.
  intros q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_NAME. cbv zeta.
  destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 2048) 0)).
  - destruct (Z.eqb_spec (br_have (q_br q)) 0) as [Hv0|Hv0].
    { cbn [CostStep]. unfold CB. cb8; try assumption; try lia. }
    destruct (gz_strz (Z.to_nat (br_have (q_br q))) (br_in (q_br q))
                (br_next (q_br q)) (br_have (q_br q)) 0)
      as [[copy len]|] eqn:Es; [|exact I].
    apply gz_strz_bounds in Es as [Ec1 Ec2].
    specialize (Ec2 ltac:(lia)).
    destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 512) 0)
              && negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0));
      cbv beta iota;
      (destruct (negb (Z.eqb len 0));
       [ cbn [CostStep]; unfold CB, Kq, Wq, cpend, br_consume; bsimp;
         rewrite !Hm; cbv beta iota;
         cb8; try lia;
         unfold CostAux; bsimp; rewrite !Hm; aux_vac
       | eapply call_COMMENT;
         [ unfold CB, Kq, Wq, cpend, br_consume; bsimp;
           rewrite !Hm; cbv beta iota;
           cb8; try lia;
           unfold CostAux; bsimp; aux_vac
         | unfold br_consume; bsimp; lia
         | unfold br_consume; bsimp; exact Hb
         | unfold br_consume; bsimp; exact Hho
         | unfold br_consume; bsimp; exact Hby
         | bsimp; exact Hleft
         | bsimp; reflexivity ] ]).
  - eapply call_COMMENT;
      [| bsimp; exact Hh | bsimp; exact Hb | bsimp; exact Hho
       | bsimp; exact Hby | bsimp; exact Hleft | bsimp; reflexivity].
    unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
    cb8; try lia.
    unfold CostAux. bsimp. aux_vac.
Qed.

Lemma call_NAME : forall q q1,
  CB q q1 -> 0 <= br_have (q_br q1) -> 0 <= br_bits (q_br q1) ->
  0 <= br_hold (q_br q1) -> (forall j, 0 <= br_in (q_br q1) j) ->
  0 <= o_left (q_ob q1) ->
  h_mode (s_hdr (q_st q1)) = M_NAME ->
  CostStep q (inf_NAME q1).
Proof.
  intros q q1 HCB H1 H2 H2h H2y H3 Hm. eapply CostStep_pre; [exact HCB|].
  destruct HCB as (_&_&_&_&_&_&C7&C8).
  apply cost_NAME; [constructor; assumption | exact Hm].
Qed.

Lemma cost_EXTRA :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_EXTRA ->
  CostStep q (inf_EXTRA q).
Proof.
  intros q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_EXTRA. cbv zeta.
  destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 1024) 0)).
  - set (copy := if Z.ltb (br_have (q_br q)) (u_length (s_cur (q_st q)))
                 then br_have (q_br q) else u_length (s_cur (q_st q))).
    assert (Hcp : 0 <= copy /\ copy <= br_have (q_br q)
                  /\ copy <= u_length (s_cur (q_st q))).
    { unfold copy.
      destruct (Z.ltb_spec (br_have (q_br q)) (u_length (s_cur (q_st q))));
        lia. }
    destruct (negb (Z.eqb copy 0));
      [ destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 512) 0)
                  && negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0))
      |];
      cbv beta iota;
      (destruct (negb (Z.eqb _ 0));
       [
         cbn [CostStep]; unfold CB, Kq, Wq, cpend, br_consume; bsimp;
         rewrite !Hm; cbv beta iota;
         cb8; try lia;
         unfold CostAux; bsimp; rewrite !Hm; aux_vac
       | eapply call_NAME;
         [ unfold CB, Kq, Wq, cpend, br_consume; bsimp;
           rewrite !Hm; cbv beta iota;
           cb8; try lia;
           unfold CostAux; bsimp; aux_vac
         | unfold br_consume; bsimp; lia
         | unfold br_consume; bsimp; exact Hb
         | unfold br_consume; bsimp; exact Hho
         | unfold br_consume; bsimp; exact Hby
         | bsimp; exact Hleft
         | bsimp; reflexivity ] ]).
  - eapply call_NAME;
      [| bsimp; exact Hh | bsimp; exact Hb | bsimp; exact Hho
       | bsimp; exact Hby | bsimp; exact Hleft | bsimp; reflexivity].
    unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
    cb8; try lia.
    unfold CostAux. bsimp. aux_vac.
Qed.

Lemma call_EXTRA : forall q q1,
  CB q q1 -> 0 <= br_have (q_br q1) -> 0 <= br_bits (q_br q1) ->
  0 <= br_hold (q_br q1) -> (forall j, 0 <= br_in (q_br q1) j) ->
  0 <= o_left (q_ob q1) -> 0 <= u_length (s_cur (q_st q1)) ->
  h_mode (s_hdr (q_st q1)) = M_EXTRA ->
  CostStep q (inf_EXTRA q1).
Proof.
  intros q q1 HCB H1 H2 H2h H2y H3 H4 Hm. eapply CostStep_pre; [exact HCB|].
  destruct HCB as (_&_&_&_&_&_&_&C8).
  apply cost_EXTRA; [constructor; assumption | exact Hm].
Qed.

Lemma cost_EXLEN :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_EXLEN ->
  CostStep q (inf_EXLEN q).
Proof.
  intros q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_EXLEN. cbv zeta.
  destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 1024) 0)).
  - destruct (inf_nb 16 (q_br q)) as [b|b] eqn:En;
      pose proof (inf_nb_brok 16 (q_br q)) as HN; rewrite En in HN;
      unfold brok in HN; destruct HN as (E1&E2&E3&E4&E5).
    + assert (Hhb : 0 <= br_hold b) by (apply E5; assumption).
      destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 512) 0)
                && negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0));
        cbv beta iota;
        (eapply call_EXTRA;
         [ unfold CB, Kq, Wq, cpend, br_initbits; bsimp;
           rewrite !Hm; cbv beta iota;
           cb8; try lia;
           unfold CostAux; bsimp; aux_vac
         | bsimp; apply E3; lia
         | bsimp; lia
         | bsimp; lia
         | bsimp; intros j; rewrite E2; apply Hby
         | bsimp; exact Hleft
         | bsimp; lia
         | bsimp; reflexivity ]).
    + cbn [CostStep].
      eapply CB_qset_br; try assumption.
      unfold brok. repeat split; assumption.
  - eapply call_EXTRA;
      [| bsimp; exact Hh | bsimp; exact Hb | bsimp; exact Hho
       | bsimp; exact Hby | bsimp; exact Hleft | bsimp; exact Hl
       | bsimp; reflexivity].
    unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
    cb8; try lia.
    unfold CostAux. bsimp. aux_vac.
Qed.

Lemma call_EXLEN : forall q q1,
  CB q q1 -> 0 <= br_have (q_br q1) -> 0 <= br_bits (q_br q1) ->
  0 <= br_hold (q_br q1) -> (forall j, 0 <= br_in (q_br q1) j) ->
  0 <= o_left (q_ob q1) ->
  h_mode (s_hdr (q_st q1)) = M_EXLEN ->
  CostStep q (inf_EXLEN q1).
Proof.
  intros q q1 HCB H1 H2 H2h H2y H3 Hm. eapply CostStep_pre; [exact HCB|].
  destruct HCB as (_&_&_&_&_&_&C7&C8).
  apply cost_EXLEN; [constructor; assumption | exact Hm].
Qed.

Lemma cost_OS :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_OS ->
  CostStep q (inf_OS q).
Proof.
  intros q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_OS. cbv zeta.
  destruct (inf_nb 16 (q_br q)) as [b|b] eqn:En;
    pose proof (inf_nb_brok 16 (q_br q)) as HN; rewrite En in HN;
    unfold brok in HN; destruct HN as (E1&E2&E3&E4&E5).
  - destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 512) 0)
              && negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0));
      cbv beta iota;
      (eapply call_EXLEN;
       [ unfold CB, Kq, Wq, cpend, br_initbits; bsimp;
         rewrite !Hm; cbv beta iota;
         cb8; try lia;
         unfold CostAux; bsimp; aux_vac
       | bsimp; apply E3; lia
       | bsimp; lia
       | bsimp; lia
       | bsimp; intros j; rewrite E2; apply Hby
       | bsimp; exact Hleft
       | bsimp; reflexivity ]).
  - cbn [CostStep].
    eapply CB_qset_br; try assumption.
    unfold brok. repeat split; assumption.
Qed.

Lemma call_OS : forall q q1,
  CB q q1 -> 0 <= br_have (q_br q1) -> 0 <= br_bits (q_br q1) ->
  0 <= br_hold (q_br q1) -> (forall j, 0 <= br_in (q_br q1) j) ->
  0 <= o_left (q_ob q1) ->
  h_mode (s_hdr (q_st q1)) = M_OS ->
  CostStep q (inf_OS q1).
Proof.
  intros q q1 HCB H1 H2 H2h H2y H3 Hm. eapply CostStep_pre; [exact HCB|].
  destruct HCB as (_&_&_&_&_&_&C7&C8).
  apply cost_OS; [constructor; assumption | exact Hm].
Qed.

Lemma cost_TIME :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_TIME ->
  CostStep q (inf_TIME q).
Proof.
  intros q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_TIME. cbv zeta.
  destruct (inf_nb 32 (q_br q)) as [b|b] eqn:En;
    pose proof (inf_nb_brok 32 (q_br q)) as HN; rewrite En in HN;
    unfold brok in HN; destruct HN as (E1&E2&E3&E4&E5).
  - destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 512) 0)
              && negb (Z.eqb (Z.land (h_wrap (s_hdr (q_st q))) 4) 0));
      cbv beta iota;
      (eapply call_OS;
       [ unfold CB, Kq, Wq, cpend, br_initbits; bsimp;
         rewrite !Hm; cbv beta iota;
         cb8; try lia;
         unfold CostAux; bsimp; aux_vac
       | bsimp; apply E3; lia
       | bsimp; lia
       | bsimp; lia
       | bsimp; intros j; rewrite E2; apply Hby
       | bsimp; exact Hleft
       | bsimp; reflexivity ]).
  - cbn [CostStep].
    eapply CB_qset_br; try assumption.
    unfold brok. repeat split; assumption.
Qed.

Lemma call_TIME : forall q q1,
  CB q q1 -> 0 <= br_have (q_br q1) -> 0 <= br_bits (q_br q1) ->
  0 <= br_hold (q_br q1) -> (forall j, 0 <= br_in (q_br q1) j) ->
  0 <= o_left (q_ob q1) ->
  h_mode (s_hdr (q_st q1)) = M_TIME ->
  CostStep q (inf_TIME q1).
Proof.
  intros q q1 HCB H1 H2 H2h H2y H3 Hm. eapply CostStep_pre; [exact HCB|].
  destruct HCB as (_&_&_&_&_&_&C7&C8).
  apply cost_TIME; [constructor; assumption | exact Hm].
Qed.

Lemma cost_FLAGS :
  forall q, CEntry q -> h_mode (s_hdr (q_st q)) = M_FLAGS ->
  CostStep q (inf_FLAGS q).
Proof.
  intros q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_FLAGS. cbv zeta.
  destruct (inf_nb 16 (q_br q)) as [b|b] eqn:En;
    pose proof (inf_nb_brok 16 (q_br q)) as HN; rewrite En in HN;
    unfold brok in HN; destruct HN as (E1&E2&E3&E4&E5).
  - destruct (negb (Z.eqb (Z.land (h_flags _) 255) Z_DEFLATED)).
    { cbn [CostStep]. unfold CB, Kq, Wq, cpend. bsimp.
      rewrite !Hm. cbv beta iota.
      cb8; try lia; try (apply E3; lia).
      unfold CostAux. bsimp. aux_vac. }
    destruct (negb (Z.eqb (Z.land (h_flags _) 57344) 0)).
    { cbn [CostStep]. unfold CB, Kq, Wq, cpend. bsimp.
      rewrite !Hm. cbv beta iota.
      cb8; try lia; try (apply E3; lia).
      unfold CostAux. bsimp. aux_vac. }
    destruct (negb (Z.eqb (Z.land (h_flags _) 512) 0)
              && negb (Z.eqb (Z.land (h_wrap _) 4) 0));
      cbv beta iota;
      (eapply call_TIME;
       [ unfold CB, Kq, Wq, cpend, br_initbits; bsimp;
         rewrite !Hm; cbv beta iota;
         cb8; try lia;
         unfold CostAux; bsimp; aux_vac
       | bsimp; apply E3; lia
       | bsimp; lia
       | bsimp; lia
       | bsimp; intros j; rewrite E2; apply Hby
       | bsimp; exact Hleft
       | bsimp; reflexivity ]).
  - cbn [CostStep].
    eapply CB_qset_br; try assumption.
    unfold brok. repeat split; assumption.
Qed.

Lemma cost_HEAD :
  forall c q, CEntry q -> h_mode (s_hdr (q_st q)) = M_HEAD ->
  CostStep q (inf_HEAD c q).
Proof.
  intros c q CE Hm. pose proof CE as [Hh Hb Hho Hby Hleft Hl Ha].
  unfold inf_HEAD. cbv zeta.
  destruct (Z.eqb (h_wrap (s_hdr (q_st q))) 0).
  - (* raw: to TYPEDO *)
    eapply CostStep_pre with (q1 := qmode q M_TYPEDO).
    { unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
      cb8; try lia.
      unfold CostAux. bsimp. aux_vac. }
    apply cost_TYPEDO; [| right; bsimp; reflexivity].
    constructor; bsimp; try assumption.
    unfold CostAux. bsimp. aux_vac.
  - destruct (inf_nb 16 (q_br q)) as [b|b] eqn:En;
      pose proof (inf_nb_brok 16 (q_br q)) as HN; rewrite En in HN;
      unfold brok in HN; destruct HN as (E1&E2&E3&E4&E5).
    + destruct (negb (Z.eqb (Z.land (h_wrap _) 2) 0)
                && Z.eqb (br_hold b) 35615).
      { (* gzip magic: to FLAGS *)
        destruct (Z.eqb (w_wbits (s_win (q_st q))) 0); cbv beta iota;
          (cbn [CostStep]; unfold CB, Kq, Wq, cpend, br_initbits; bsimp;
           rewrite !Hm; cbv beta iota;
           cb8; try lia; try (apply E3; lia);
           unfold CostAux; bsimp; aux_vac). }
      destruct (Z.eqb (Z.land (h_wrap _) 1) 0
                || negb (Z.eqb ((Z.shiftl (br_bits_of 8 b) 8
                                 + Z.shiftr (br_hold b) 8) mod 31) 0)).
      { cbn [CostStep]. unfold CB, Kq, Wq, cpend. bsimp.
        rewrite !Hm. cbv beta iota.
        cb8; try lia; try (apply E3; lia).
        unfold CostAux. bsimp. aux_vac. }
      destruct (negb (Z.eqb (br_bits_of 4 b) Z_DEFLATED)).
      { cbn [CostStep]. unfold CB, Kq, Wq, cpend. bsimp.
        rewrite !Hm. cbv beta iota.
        cb8; try lia; try (apply E3; lia).
        unfold CostAux. bsimp. aux_vac. }
      pose proof (inf_nb_ok _ _ _ En) as Hok.
      destruct (Z.eqb (w_wbits (s_win (q_st q))) 0); cbv beta iota;
        (destruct (Z.ltb 15 _ || Z.ltb _ _); cbv beta iota;
         [ (* window-size bad *)
           cbn [CostStep]; unfold CB, Kq, Wq, cpend, br_dropbits; bsimp;
           rewrite !Hm; cbv beta iota;
           cb8; try lia; try (apply E3; lia);
           unfold CostAux; bsimp; aux_vac
         | (* to TYPE or DICTID *)
           destruct (Z.eqb (Z.land (br_hold (br_dropbits 4 b)) 512) 0);
           cbv beta iota;
           (cbn [CostStep];
            unfold CB, Kq, Wq, cpend, br_initbits, br_dropbits; bsimp;
            rewrite !Hm; cbv beta iota;
            cb8; try lia; try (apply E3; lia);
            unfold CostAux; bsimp; aux_vac) ]).
    + cbn [CostStep].
      eapply CB_qset_br; try assumption.
      unfold brok. repeat split; assumption.
Qed.

(* ==========================================================================
   12.  The fast node: the 258-rate output cost of [if_model].

   Mirrors the cmono walk ([StepPres.if_dolen_cmono] etc.) with a
   STRICT conclusion — every symbol spends at least its root code's bits
   — and couples it with [trip_facts]'s per-trip 258-byte write cap. *)

Lemma if_dolen_cost :
  forall f c s v n,
    (forall i, 0 <= i < n -> 1 <= c_bits (f_lcode c i) <= 15) ->
    (forall i, 0 <= c_bits (f_dcode c i) <= 15) ->
    chain_fit lc_chains (f_lcode c) (f_lmask c) ->
    chain_fit dc_chains (f_dcode c) (f_dmask c) ->
    lcode_two_level c -> dcode_two_level c ->
    (lc_chains (c_op (f_lcode c v)) = true ->
       exists x, v = Z.land x (f_lmask c)) ->
    lcode_len_bounded_upto c n -> lcode_index_range n c ->
    0 <= v < n ->
    c_bits (f_lcode c v) <= f_bits s ->
    0 <= f_bits s <= 40 ->
    (15 <= f_bits s \/ lc_chains (c_op (f_lcode c v)) = false) ->
    match if_dolen f c s (f_lcode c v) with
    | BodyOk s' | BodyEob s' | BodyBad s' _ =>
        8 * f_in s - f_bits s + c_bits (f_lcode c v)
          <= 8 * f_in s' - f_bits s'
    | BodyFuel => True
    end.
Proof.
  ltac2:(KReplay.run1 (kr_t_GtDecCost ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g02:kS10g02;JQ10g02;kS11g02=NS12g00GQS13Q13Q13g00UBS14g00@^S15g00A:S16f0O2S17g010^S18f0f1O2O2Q14Q15g00PVS19g00Q4S1:O1g02?0S1;g02@KS1<f5f1O2O1S1=O2Q15Q1=Q19g00ZYS1>Q1>Q1>Q1:O1O1S1?O1S1@O1S1AO2O2pB1000i201ipB1120S1BQ13Q14Q15Q16Q1;g02AnS1Cf5f0O2O1S1DO2Q15Q1DQ1AO2O2pB1120S1Eg02CQS1Fg02E5S1GQ1<f5O1g02FZS1Hf5O1O3S1IQ1Fg02H=S1JQ1Cf6O1g02IbS1Kf6O1O3S1Lg02KES1Mf7O1g02M0S1Nf8O1g004]S1Og00nSS1PQ1Gg02N[S1QQ1<f9f7O2O1O1g00o3S1RO3g02P4S1SQ13Q13Q1OQ13f9g015nS1Tf0Q1Hf;O1O2O3i211xpB0121O2pB1000S1Ug02PNf:f7O2S1Vg02R@f8f;O2S1WQ14Q15Q16f:O2Q18f:f9O2O2S1XQ15Q1;Q1<f=f;O2O1g02SmS1Yf<O1O2S1ZQ14Q15Q16Q1Yf=O1O2Q15Q1Yf=O1Q19g00Z4S1[Q1[Q1[Q1>Q1[Q1:O1O1S1\O1S1]O1S1^O1O1S1_O2O2S1`g004CS1aQ15Q1AQ1Yf>O1O2S1bQ1OQ1PQ1GQ1QQ1<f?f=O2O1O1g02UOS1cO3O2S1dg02UoS1ep-0g02WSS1ffAf@f?Q1<f@f>O2S1gO4Q15g00Y7S1hg00XZS1ig01YES1jQ19Q1[Q1[Q1[Q1:O1O1S1kO1S1lO1S1mg02Y7S1nf@O1O2Q1Yf@O1O2S1oQ1;Q1<fAf?O2O1S1pO2Q1iQ1jQ1mQ1nf0O1O2Q1Yf0O1O2S1qO2S1rQ1rQ15Q1hQ1iQ1jQ1mQ1nfAO1O2Q1YfAO1O2Q1;Q1<fBf@O2O1S1sO2Q1iQ1jQ1mQ1nf1O1O2Q1Yf1O1O2S1tO2S1ug00`lS1vi222s'i231mn01121000410122101222012212300pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000i241npB1124i251vpB1125i261spB1126i271cpB1127S1wi281fpB0128Q11Q12Q13Q13Q1BQ1EQ1IQ1LQ1Mf7O1Q1Nf8O1Q1UQ1VQ1WQ1XQ1ZQ1`Q1dg00aHS1xQ1ep-0Q1fg01`=S1yf@f?Q1gO4Q1rQ1rQ1uQ1vn01121000410122101222012212300ei295HdisjpB0129i2:6HrangepB012:i2;4HcovpB012;i2<2HvpB012<i2=3HirpB012=i2>3HuppB012>i2?3HwvpB012?i2@3HdtpB012@i2A3HltpB012Ai2B3HdfpB012Bi2C3HlfpB012Ci2D3HdbpB012Di2E3HlbpB012EpB0124pB0125pB0126pB0127Q10Q1wQ11Q12Q13Q13Q1BQ1EQ1IQ1LQ1Mf7O1Q1Nf8O1Q1UQ1VQ1WQ1XQ1ZQ1`Q1df<f>f3O2Q14Q15Q19Q1:O1Q1;Q1gO1S1zO2Q15Q1zQ1AO2O2g02ZWS1{fAf@Q1pp-0Q13Q13g00eTS1|g00f4S1}O1g00f`S1~Q1}O1g014HS20Q13g011ZS21Q13f2O2S22f1g00g@S23Q13O1O4S24g00g^S25Q13O1g0128S26g00h`S27Q13O1g00iKS28g00ijS29Q29g00jJS2:g014fS2;Q27Q13O1Q28Q29Q29Q2:g00h<S2<Q27Q13O1Q28Q29Q29Q2:g00jjS2=Q13g00kUS2>Q13Q19Q1:O1O2S2?g012\S2@g013CS2AQ13Q1:O2S2BO4g00l_S2CO7g015JS2DQ27Q13O1Q28Q29Q29Q2:f4O6S2EO7g013fS2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q2BQ2@Q2AQ13Q1[Q1:O1O2S2GO4Q2CO7S2HQ2FQ29O1Q2;Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q2>Q13Q16O2S2IQ2@Q2BO4Q2CO7S2JQ2HO7S2KO8O8g00m?Q27Q13O1Q2:O2S2Lg00maf0f2g00R7S2MQ1PQ1RO2S2NQ1OQ1Pg00oSf0f2O2Q1RO3dg010?Q13Q16f1O3O4S2Oi2F4__ffpB212Fi2G8__varmappB212Gi2H5__witpB212Hi2I4__x1pB012Ii2J4__x2pB012Ji2K4__p1pB012Kp-0Q13Q13Q14Q15Q19Q1:O1f0O2f2O2Q15f1f2O2Q14Q15Q16f2O2S2PQ15f2f3O2S2QO2pB1000pB1000pB112IpB112JpB112Kf0Q15Q1sQ1AO2Q1YfAO1Q1sf1f4O5i2L7__arithpB212Lp-0Q13Q1|Q1}O1Q1~Q1}O1Q21Q13f1O2S2RQ25Q13O1Q26Q27Q13O1Q28Q29Q29Q2:Q2;Q27Q13O1Q28Q29Q29Q2:Q2DQ27Q13O1Q28Q29Q29Q2:f3O6Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q2BQ2@Q2>Q13Q1_O2S2SO4Q2CO7S2TO7Q2FQ29O1Q2TO8Q2LQ2OpB212FpB212GpB212HpB012IpB012Kp-0Q13Q14f1Q15f0Q1_O2S2UO2Q15f1Q1_O2S2VpB1000pB112IpB112Kf0Q15Q16Q1YfAO1O2Q1YfAO1f3O3pB212LO5Q14Q1OQ13g02\=S2WfAg02]^S2XQ1pf@O2S2YO2Q1iQ2WfAf@O2Q1pO2O3Q1OQ13Q1YQ2YO1Q1iQ1Yf@O1Q1pO2O3O2Q14Q1OQ13Q2WfBQ2XQ1sfAO2S2ZO2Q1iQ2WfBfAO2Q1sO2O3Q1OQ13Q1YQ2ZO1Q1iQ1YfAO1Q1sO2O3Q1ep-0Q1PQ1eg017kS2[Q1QQ1<fCfAO2S2\O1S2]Q16O2g02_AS2^g02`eS2_g02bGS2`g02c^S2aQ2\O1S2bO1Q2XQ1;Q2\O1fBO2S2cO2O1Q1PQ1eg017MS2dQ2[Q1TQ2]Q19Q1[Q1lO1S2eO1S2fO2Q16O2O1g02e8S2gQ13Q12Q1eQ1PQ2gQ13Q12O2S2hQ2[Q1TQ2]Q1AO2S2iQ16O2g02eXS2jQ13Q12Q2bQ2cO4Q2jQ13Q12Q1hQ2bg02f8S2kQ2iQ1PQ12g02gZS2lQ1YQ2cO1Q2iO2g02h7S2mfCQ2cO2Q2cn0100000020000S2nO2O2Q2XQ2iQ2nO2O4n0100000020001g02i[S2og02k@S2pfEf1g02ldS2qfEf0O2S2rQ1CfEQ1Tg02nKS2sQ2rO1Q1KfEO1O2O2O5i2M3leni2N2s2n200112100012012M12NQ1PQ1eQ2[Q1TQ2]Q19Q1[Q1[Q2eO1S2tO1S2uO1S2vO2Q16O2Q1ffEfCQ2cQ1<fCQ1hQ2bQ2kQ2]Q2cO2O2O2O4Q1PQ1eQ2dQ2[Q1TQ2]Q19Q2tO1S2wO2Q16O2O1g02omS2xQ2cO1g031QS2yQ2cg0335S2zO2n0100000020000n0100000020000n0100000020101n0100000020001Q15Q1hQ1iQ1jQ1mQ1nfCO1O2Q1YfCO1O2S2{Q1;Q1<fDfBO2O1S2|O2Q1qO2S2}Q2}Q15Q1hQ1iQ1jQ1mQ1nfDO1O2Q1YfDO1O2S2~Q1;Q1<fEfCO2O1S30O2Q1tO2Q1vn01121000410122101222012212300f0Q1OQ13Q2WfDQ2XQ2|fCO2O2Q1iQ2WfDfCO2Q2|O2O3Q1OQ13Q1YQ2XQ30fDO2O1Q1iQ1YfDO1Q30O2O3Q2MQ13Q1nfEO1O2Q1OQ13Q1nQ2XQ1;Q1<fFfDO2O1fEO2O1Q1nfEO1O3Q2XQ1;Q1<fGfEO2O1fFO2Q12Q2[Q1QQ1<fHfFO2O1Q16O2Q1PQ2MQ1Pf0O2S31Q1OQ1PQ2[Q1QQ1<fIfGO2O1Q16O2f0O3Q1PQ1OQ1PQ2[Q1QQ1<fKfIO2S32O1S33Q16O2f0O3Q1ep-0Q1PQ1ef1Q2^Q2_Q2`Q2aQ1<fLfJO2S34O1S35O1f4O2O1Q1PQ1eQ2dQ2[Q1TQ1QQ34O1S36Q2fO2Q16O2O1S37Q2gQ13Q12Q1eQ1PQ2hQ2[Q1TQ36Q1AO2S38Q16O2Q2jQ13Q12Q35f4O4Q2jQ13Q12Q1hQ35Q2kQ38Q1PQ12Q2lQ1Yf4O1Q38O2Q2mfLf4O2f4n0100000020000S39O2O2Q2XQ38Q39O2O4n0100000020001Q2oQ2pfNf1Q2qfNf0O2S3:Q1CfNQ1TQ2sQ3:O1Q1KfNO1O2O2O5n200112100012012M12NQ1PQ1eQ2[Q1TQ36Q2vO2Q16O2Q1ffNfLf4Q1<fLQ1hQ35Q2kQ36f4O2O2O2O4Q1PQ1eQ2dQ2[Q1TQ36Q2wO2Q16O2O1Q2xf4O1Q2yf4Q2zO2n0100000020000n0100000020000n0100000020101n0100000020001Q15Q1hQ1iQ1jQ1mQ1nfLO1O2Q1YfLO1O2S3;Q1;Q1<fMfKO2S3<O1O2Q1qO2S3=Q3=Q15Q1hQ1iQ1jQ1mQ1nfMO1O2Q1YfMO1O2S3>Q1;Q1<fNfLO2S3?O1O2Q1tO2Q1vn01121000410122101222012212300i2O2E0pB112Of1Q1OQ1PQ2[Q1QQ1<fJfHO2O1Q16O2S3@Q1RO3Q13Q13Q13Q13Q13g01^HS3AQ1}g01`\S3Bg01aHS3CQ13g034aS3DQ13g035JS3EQ13g035kS3FQ1lO1O2S3Gg01_TS3HQ13g01b1S3IQ3IQ1yO1O1S3JO2S3KO3Q3CQ13Q3HQ13Q3IQ1yO1O2S3LQ3HQ13Q1yO2S3MO3S3NO3S3Og01bPS3PO2Q1|Q1}O1O3Q1~Q1}O1Q20Q13Q20Q13Q21Q13f4O2S3Qf2Q23Q13O1O4f1Q20Q13Q21Q13f5O2S3Rf3Q23Q13O1O4S3SO4Q25Q13O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q2AQ13Q1kO2S3Tg01c<S3UQ2BO4Q2CO7Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q2AQ13Q1\O2S3VQ3Ug01]eS3WQ13Q2GQ2AQ13Q1>Q1:O1O2S3XO3S3YO4Q2CO7Q2FQ29O1Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13g01\_S3ZQ13Q3WQ13g01]BS3[Q13Q2>Q13Q1mO2S3\Q2BO3S3]Q2GO3Q3XO3Q2@Q3WQ13Q3[Q13Q3\Q3TO3Q3VO3S3^O4Q2CO7S3_O8O8Q2LQ2OpB212FpB212GpB212HpB012IpB012Ji2P4__x3pB012Pi2Q4__x4pB012Qi2R4__x5pB012RS3`Q13Q13Q13Q13Q13Q1OQ13f3f0O3Q1OQ13f5Q1if2f3O2O3Q15Q1hQ1iQ1jQ1mf2O2f3O2f4O2Q1iQ1jQ1mf5O2f6O2O2pB1000pB1000pB112IpB112JpB112PpB112QpB112RS3af0Q1Yf4O1Q1nf4O1Q1;Q34O1Q1YfKO1Q1nfKO1f5f6O7pB212LQ15Q1hQ1iQ1jQ1mQ1nfJO1O2Q1YfJO1O2S3bQ1;Q32O1O2Q1iQ1jQ1mQ1nQ2_Q2`Q2aQ32O1O1f3O2S3cO1O2Q1YQ3cO1O2O2S3deQ3depB012OQ1OQ1PQ3@Q1cO3Q2dQ2[Q1TQ33Q2fO2Q16O2O1Q1PQ31Q1OQ1PQ37f0O3Q1PQ1OQ1PQ2dQ2[Q1TQ1QQ3?O1S3eQ2fO2Q16O2O1f0O3Q1ep-0Q1PQ1ef1Q2gQ13Q12Q1eQ1PQ2hQ2[Q1TQ1QQ1<fOfMO2S3fO1S3gQ1AO2S3hQ16O2Q2jQ13Q12Q2aQ3fO1S3if7O4Q2jQ13Q12Q1hQ3iQ2kQ3hQ1PQ12Q2lQ1Yf7O1Q3hO2Q2mfOf7O2f7n0100000020000S3jO2O2Q2XQ3hQ3jO2O4n0100000020001Q2oQ2pfQf1Q2qfQf0O2S3kQ1CfQQ1TQ2sQ3kO1Q1KfQO1O2O2O5n200112100012012M12NQ1PQ1eQ2[Q1TQ3gQ2vO2Q16O2S3lQ1ffQfOf7Q1<fOQ1hQ3iQ2kQ3gf7O2O2O2O4Q1PQ1eQ2dQ2[Q1TQ3gQ2wO2Q16O2O1Q2xf7O1Q2yf7Q2zO2n0100000020000n0100000020000n0100000020101Q15Q1hQ1iQ1jQ1mQ1nfOO1O2Q1YfOO1O2Q1;Q1<fPfNO2S3mO1O2Q1qO2S3nQ3nQ15Q1hQ1iQ1jQ1mQ1nfPO1O2Q1YfPO1O2Q1;Q1<fQfOO2S3oO1O2Q1tO2Q1vn01121000410122101222012212300i2S3E16pB112Sf1Q1OQ1PQ2dQ2[Q1TQ1QQ3<O1Q2fO2Q16O2O1S3pQ1RO3Q1TQ3eQ1AO2Q13g036IQ3gO1Q14Q17Q15f0Q1AO2S3qO2S3reQ3rfEfNfCO2g0380Q3mO1Q1PQ14Q1OQ1PQ2df0O1Q1RO3Q1OQ1Pf1Q1cO3S3spB1000S3tQ1OQ1Pf0Q1cO3Q1OQ1PQ2df1O1Q1RO3S3upB1000S3vQ3uQ1OQ1Pf2Q1cO3pB1000g039US3wf0O1f1n2001000000120000000i2T1bpB012TQ1PQ3tpB112Tf0Q2[Q1TQ1QQ1<fRfPO2S3xO1S3yQ2fO2Q16O2S3zf4O2Q1OQ1PQ3zQ1cO3Q13Q13Q14Q1OQ1PQ2[f1f0O2S3{Q1cO3g03:6S3|Q1OQ13f2f1O3S3}O1pB1000S3~Q3|Q1OQ13f1f0O3S40O1Q1OQ1PQ2[f2f1O2S41Q1cO3S42pB1000Q42Q3|Q1OQ13f3f2O3S43O1pB1000g03:Of1f0O2f1n2001000000120000000i2U1ypB012UpB0121S44Q13Q13Q3~pB112UpB1121S45f0Q1TQ1QQ1<fTfRO2S46O1Q2fO2S47Q16f1O3Q3|Q1OQ13Q47Q16O3O1f4f0O1Q14Q15Q19Q1>Q1:O1O1S48Q2aQ1<fUfSO2S49O1S4:O2Q15Q1iQ1hQ4:g00YTS4;Q19Q1:O1Q1TQ1QQ49O1S4<Q1AO2O2O2Q19Q1:O1O2Q19Q1[Q1>Q2uO1O1O1S4=O2O2Q14Q15Q48Q2aQ1<fVfTO2S4>O1S4?O2Q15Q1iQ1hQ4?Q4;Q19Q1:O1Q1TQ1QQ4>O1S4@Q1AO2S4AO2O2Q19Q1:O1O2Q4=O2Q15f8Q1mO2f0Q15Q48Q2aQ1<fXfVO2S4BO1S4CO2Q15Q1iQ1hQ2aQ1<fYfWO2S4DO1S4EQ4;Q19Q1:O1Q1TQ1QQ4DO1S4FQ1AO2O2O2Q19Q1:O1O2Q4=O2g03;0f;Q1mO2Q1aQ15f;Q1mO2Q18Q1mf;O2O2Q1aQ15f<Q1mO2Q18Q1mf<O2Q15f=Q1mO2S4Gf0Q4Gf0i2V1HpB012Vf0O1Q18Q1mf=O2g00adS4HQ15f>Q1mO2g03;UQ19Q1[Q1:O1O1S4IQ19Q1>Q1kO1S4JO1S4Kf>Q2MQ13Q1TQ1QQ1<f]f[O2S4LO1Q1AO2S4MO2Q1OQ13f>Q4MO3S4NeS4OQ4NQ1|Q1}O1Q1~Q1}O1Q23Q13O1Q25Q13O1Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q2Ig00l8S4PQ2>Q13Q4IO2O4Q2CO7Q2LQ2OpB212FpB212GpB212HQ18Q16Q4IO2S4Qf0pB212Li2W5heq_epB212WQ4OQ4NQ13Q13Q1|Q1}O1Q1~Q1}O1Q20Q13Q20Q13Q20Q13Q23Q13O1f2Q22O4f2Q23Q13O1O4S4Rf1Q23Q13O1O4Q25Q13O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q3\Q4PQ2BO4Q2CO7Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:g03<<S4SQ27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q2AQ13Q1[Q1[Q1>Q1:O1O1S4TO1O2S4UQ3UQ2IO4Q2CO7O6S4VQ2FQ29O1Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q2>Q13Q4KO2Q2@Q2BO4Q2CO7O8O8Q2LQ2OpB212FpB212GpB212HpB012IpB012JQ13Q13Q18Q1mf0O2Q1OQ13f2Q16O3g00`OS4WpB1000S4XQ15Q4Kf2O2pB1000pB1000pB112IpB112Jf0Q1TQ1QQ1<f_f]O2S4YO1S4ZQ2fO2f@f2f:O4pB212LpB212WO5Q15g00dPS4[Q4IQ4KO2Q4[Q4If>O2O2g00`3S4\Q13Q4;Q19Q1:O1f?O2Q13Q15Q1iQ1hQ2aQ4YO1S4]f0O2Q19Q1:O1O2Q4=O2i2X1zpB012Xf4Q4[Q4If?O2S4^g03<`f?O1O6Q15Q1iQ1hQ2aQ1<f^f\O2S4_O1S4`Q4^O2Q19Q1:O1O2Q4=O2Q2MQ13Q1TQ4ZQ1AO2S4aO2Q1OQ13f@Q4aO3S4beQ4bg03=DQ4IfAO2Q4QQ15Q16fBO2Q18Q16Q4[Q4IfCO2O2pB1000pB1000Q15Q16Q4IO2S4cQ1vg03=lQ4IfDf1O3pB0000i2Y2HapB012YQ4cQ1vQ15Q16Q4[Q4IfDO2S4dO2pB1000pB112Yp-0p-0Q13Q13Q13Q13Q3AQ1}Q3BQ3CQ13Q3HQ13Q3IQ3IQ3JO1S4eO1S4fO2S4gQ3CQ13Q3HQ13Q4eO2S4hQ3KO3O3Q3PO2S4iQ3AQ1}Q4iQ1|Q1}O1O3O3Q1~Q1}O1Q20Q13Q20Q13Q20Q13Q23Q13O1f4Q22O4f4Q23Q13O1O4f4Q20Q13Q20Q13Q23Q13O1f4Q21Q13f3O2S4jO4f4Q20Q13Q2Rf4Q3QO4O4O4Q25Q13O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q2>Q13Q19Q1[Q1[Q1[Q2uO1O1O1O1S4kO2Q2@Q2AQ13Q1@O2S4lO4Q2CO7Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q3WQ13Q3ZQ13Q2AQ13Q1>Q4TO1O2S4mQ4lO3Q2?O3Q2@Q2>Q13Q4=O2O4Q2CO7Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q2>Q13Q48O2Q2@Q4mO4Q2CO7Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2;Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q2IQ2@Q4UO4Q2CO7Q2DQ27Q13O1Q28Q29Q29Q2:f6O6S4nO7S4oQ2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q4SQ27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q2AQ13Q1>Q1\O1O2S4pQ3UQ2IO4Q2CO7O6Q2FQ29O1Q2DQ27Q13O1Q28Q29Q29Q2:f7O6S4qO8O8O8O8O8Q2LQ2OpB212FpB212GpB212HpB012IpB012JpB012PpB012QpB012Ki2Z4__p2pB012Zp-0p-0Q13Q13Q13Q13Q15Q4kf3O2Q15Q1iQ1hf3f4O2Q19Q1:O1O2Q4=O2Q15Q48f4O2Q14Q15Q16f4O2S4rf7O2Q1OQ13f4Q16O3Q4WpB1000S4sf:pB1000pB1000pB1000pB1000pB1000pB112IpB112JpB112PpB112QpB112KpB112Zf0Q4WQ15fDQ1AO2S4tQ4dQ2aQ1<fcfaO2S4uO1fDQ1TQ1QQ4uO1Q2fO2f5f4f:fCf>O;pB212Li2[8__sat259pB212[i2\8__sat260pB212\pB212Wi2]4H258pB212]i2^3H29pB212^O2pB012Vf0O1n200100000021000011000i2_1opB212_pB012]i2`2H3pB012`f1f0O2n2001000000121000000i2a1apB212apB212SpB212VpB212SpB212Vi2b3HokpB212bQ15f1Q1mO2Q2[f2Q16O2Q1PQ31Q1OQ1PQ2[f3Q16O2f0O3Q1PQ1OQ1PQ2[f5Q16O2f0O3Q1ep-0Q2gQ13Q12Q1eQ1PQ2hf1Q2jQ13Q12Q4:f=O4Q2jQ13Q12Q1hQ4:Q2kf6Q1PQ12Q2lQ1Yf=O1f6O2Q2mfUf=O2f=n0100000020000S4vO2O2Q2Xf6Q4vO2O4n0100000020000Q2oQ2pfWf1Q2qfWf0O2S4wQ1CfWQ1TQ2sQ4wO1Q1KfWO1O2O2O5n200112100012012M12NQ15Q1hQ1iQ1jQ1mQ1nfUO1O2Q1YfUO1O2Q1;Q4>O1O2Q1qO2S4xQ4xQ15Q1hQ1iQ1jQ1mQ1nfVO1O2Q1YfVO1O2Q1;Q1<fWfUO2O1O2S4yQ1tO2S4zQ1vn01121000410122101222012212300i2c3Ee0pB112cf1Q1OQ1PQ2[f4Q16O2S4{Q1RO3Q13Q13Q14Q1OQ1PQ3{Q1RO3Q3}pB1000S4|Q40Q1OQ1PQ41Q1RO3S4}pB1000Q4}Q43pB1000g03>Pf1f0O2f1n2001000000120000000pB0123pB0124Q13Q13Q4|pB1123pB1124f0f6Q16f1O3S4~Q1OQ13f6Q16O3S50g03?0S51fVf>Q2MQ13Q4AO2Q1OQ13f7Q4AO3S52eQ52p-0p-0Q13Q13Q13Q3AQ1}Q3BQ3CQ13Q3DQ13Q3EQ13Q3FQ1:O1O2S53Q4gO3S54Q3NO3Q3PO2Q3AQ1}Q3BQ3CQ13Q4gQ3CQ13Q4hQ3CQ13Q3KQ3MO3S55O3O3Q3PO2Q1|Q1}O1O3O3Q1~Q1}O1Q20Q13Q20Q13Q22f3Q23Q13O1O4S56f1Q20Q13Q4jf3Q23Q13O1O4O4S57Q25Q13O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q2BQ3UQ3WQ13Q3VQ3TO3O4Q2CO7S58Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2;Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q2?Q2@Q3TO4Q2CO7S59Q2DQ27Q13O1Q28Q29Q29Q2:f5O6S5:O7Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2;Q27Q13O1Q28Q29Q29Q2:Q4nQ2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q3VQ2@Q2SO4Q2CO7S5;O7Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q3TQ2@Q3VO4Q2CO7S5<Q2FQ29O1Q2;Q27Q13O1Q28Q29Q29Q2:Q2JQ2TO7S5=O8O8O8O8Q2LQ2OpB212FpB212GpB212HpB012IpB012JpB012PpB012KpB012Zp-0p-0Q13Q13Q13Q1OQ13f0Q1if2f1O2O3S5>Q14Q15Q19Q1:O1f2O2f4O2Q14f6Q15f4Q1_O2S5?O2Q15f4f5O2S5@Q14Q4rQ5?O2pB1000pB1000pB1000pB1000pB112IpB112JpB112PpB112KpB112Zf0Q15Q16Q1YfWO1O2Q15Q1;Q4BO1S5AQ1AO2Q1YfWO1Q5AQ1Yf@O1fBfGfIfJO9pB212LpB212WO3Q14Q1OQ13Q2WfVQ2qfVf>O2S5BO2Q2WfVf>O2O3Q14Q15Q1Ag03@ZS5CQ1AQ1Yf>O1O2O2Q14Q15Q1YQ5BO1S5DQ1hQ1Yf>O1Q2fO2O2Q14Q15Q1Yf>O1Q5DO2Q14Q1aQ15Q1AQ5DO2Q1bO2Q14Q15Q16Q5DO2Q15Q5DQ1_O2O2O2O2O2O2O2Q14Q1OQ13Q2WfWQ2qfWf?O2S5EO2Q2WfWf?O2O3Q14Q15Q1AQ5CQ1AQ1Yf?O1O2O2Q14Q15Q1YQ5EO1S5FQ1hQ1Yf?O1Q2fO2O2Q14Q15Q1Yf?O1Q5FO2Q14Q1aQ15Q1AQ5FO2Q15Q1AQ1Yf?O1O2O2Q14Q15Q16Q5FO2Q15Q5FQ1_O2O2O2O2O2O2Q1ep-0Q2oQ2pfXQ4CQ2qfXf@O2S5GQ1CfXQ1TQ2sQ5GO1Q1KfXO1O2O2O5Q15Q1hQ1iQ1jQ1mQ1nfXO1O2Q1YfXO1O2Q1;Q4DO1O2Q1qO2S5HQ5HQ15Q1hQ1iQ1jQ1mQ1nfYO1O2Q1YfYO1O2Q1;Q1<fZfXO2O1O2S5IQ1tO2Q1vn01121000410122101222012212300f0Q1OQ13Q2WfYQ2qfYfAO2O2Q2WfYfAO2O3Q14Q15Q1AQ5CQ1AQ1YfBO1O2O2Q14Q15Q1YQ2qfZfBO2O1S5JQ1hQ1YfBO1Q2fO2O2Q14Q15Q1YfBO1Q5JO2Q14Q1aQ15Q1AQ5JO2Q15Q1AQ1YfBO1O2O2Q14Q15Q16Q5JO2Q15Q5JQ1_O2O2O2O2O2O2Q14Q15Q1AQ5CQ1AQ1YfCO1O2O2Q14Q15Q1YQ2qf[fCO2O1S5KQ1hQ1YfCO1Q2fO2O2Q14Q15Q1YfCO1Q5KO2Q14Q1aQ15Q1AQ5KO2Q15Q1AQ1YfCO1O2S5LO2Q14Q15Q16Q5KO2Q15Q5KQ1_O2O2O2O2O2Q1ep-0Q2oQ2pf\Q2aQ1<f\fZO2S5MO1Q2qf\fDO2S5NQ1Cf\Q1TQ2sQ5NO1Q1Kf\O1O2O2O5Q15Q1hQ1iQ1jQ1mQ1nf\O1O2Q1Yf\O1O2Q1;Q4LO1O2S5OQ1qO2S5PQ5PQ15Q1hQ1iQ1jQ1mQ1nf]O1O2Q1Yf]O1O2Q1;Q4_O1S5QO2S5RQ1tO2Q1vn01121000410122101222012212300f0Q15Q1AQ5CQ1AQ1YfEO1O2O2Q14Q15Q1YQ2qf^fFO2O1S5SQ1hQ1YfFO1Q2fO2O2Q14Q15Q1YfFO1Q5SO2Q14Q1aQ15Q1AQ5SO2Q15Q1AQ1YfFO1O2O2Q14Q15Q16Q5SO2Q15Q5SQ1_O2O2O2O2O2Q14Q15Q1YQ2qf_fGO2O1S5TQ1hQ1YfGO1Q2fO2O2Q14Q15Q1YfGO1Q5TO2Q14Q1aQ15Q1AQ5TO2Q15Q1AQ1YfGO1O2O2Q14Q15Q16Q5TO2Q15Q5TQ1_O2O2O2O2Q1ep-0Q2oQ2pf`Q2aQ1<f`f^O2S5UO1S5VQ2qf`fHO2S5WQ1Cf`Q1TQ2sQ5WO1Q1Kf`O1O2O2O5Q15Q1hQ1iQ1jQ1mQ1nf`O1O2Q1Yf`O1O2Q1;Q1<faf_O2S5XO1S5YO2Q1qO2S5ZQ5ZQ15Q1hQ1iQ1jQ1mQ1nfaO1O2Q1YfaO1O2Q1;Q1<fbf`O2S5[O1O2Q1tO2Q1vn01121000410122101222012212300f0Q15Q1YQ2qfafIO2O1Q1hQ1YfIO1Q2fO2O2Q14Q15Q1YfJO1Q1YQ2qfbfJO2O1S5\O2Q14Q1aQ15Q1AQ5\O2Q15Q1AQ1YfJO1O2O2Q14Q15Q16Q5\O2Q15Q5\Q1_O2O2O2O2Q14Q15Q1YfKO1Q1YQ2qfcfKO2O1S5]O2Q14Q1aQ15Q1AQ5]O2Q15Q1AQ1YfKO1O2O2Q14Q15Q16Q5]O2Q15Q5]Q1_O2O2O2Q1ep-0Q2oQ2pfdQ2aQ1<fdfbO2S5^O1S5_Q2qfdfLO2S5`Q1CfdQ1TQ2sQ5`O1Q1KfdO1O2O2O5Q15Q1hQ1iQ1jQ1mQ1nfdO1O2Q1YfdO1O2Q1;Q1<fefcO2S5aO1O2S5bQ1qO2S5cQ5cQ15Q1hQ1iQ1jQ1mQ1nfeO1O2Q1YfeO1O2Q1;Q1<fffdO2S5dO1S5eO2Q1tO2S5fQ1vn01121000410122101222012212300f0Q15Q1YfMO1Q1YQ2qfefMO2O1O2Q14Q1aQ15Q1AQ1YQ2qfffNO2O1S5gO2Q15Q1AQ1YfNO1O2O2Q14Q15Q16Q5gO2Q15Q5gQ1_O2O2O2Q14Q1aQ15Q1AQ1YQ2qfgfOO2O1S5hO2Q15Q1AQ1YfOO1O2O2Q14Q15Q16Q5hO2Q15Q5hQ1_O2O2Q1ep-0Q2oQ2pfhQ2aQ1<fhffO2S5iO1S5jQ2qfhfPO2S5kQ1CfhQ1TQ2sQ5kO1Q1KfhO1O2O2O5Q15Q1hQ1iQ1jQ1mQ1nfhO1O2Q1YfhO1O2Q1;Q1<fifgO2S5lO1O2Q1qO2S5mQ5mQ15Q1hQ1iQ1jQ1mQ1nfiO1O2Q1YfiO1O2Q1;Q1<fjfhO2O1O2S5nQ1tO2Q1vn01121000410122101222012212300f0Q1aQ15Q1AQ1YQ2qfifQO2O1O2Q15Q1AQ1YfQO1O2S5oO2Q14Q15Q16Q1YQ2qfjfRO2O1S5pO2Q15Q5pQ1_O2O2g03A7S5qfkfSQ2MQ13Q1TQ1QQ1<fkfiO2S5rO1Q1AO2S5sO2Q1OQ13fLQ5sO3S5teQ5tQ13Q13Q13Q3AQ1}Q3BQ3CQ13Q3DQ13Q53Q3KO3Q3NO3S5uQ3PO2Q1|Q1}O1O3Q1~Q1}O1Q57Q25Q13O1Q26Q27Q13O1Q28Q29Q29Q2:Q58Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q5<Q2FQ29O1Q2JO8O8Q2LQ2OpB212FpB212GpB212HpB012IpB012JpB012PQ13Q13Q13Q5>Q2QQ2PpB1000pB1000pB112IpB112JpB112Pf0Q1YflO1Q1;Q1<fmfkO2S5vO1Q1YfUO1fWf_O5pB212LpB212WO3Q15Q1AQ1YQ2qfkfSO2O1O2g03BbS5wflfTO2Q1OQ13Q1iQ1jQ1mQ1nQ2qflfTO2S5xO1O2Q1YQ5xO1O2Q1iQ1jQ1mQ1nfTO1O2Q1YfTO1O2S5yO3Q2qfmfUO2Q12fiQ1TQ2sf0O1Q1KfnO1O2S5zO1Q14Q15Q16Q1;Q1CfnQ5zO2O1S5{O2Q15Q5{Q1AO2O2g03DLS5|Q15Q1AQ1Yf1O1O2S5}Q1OQ1PQ1JQ1QQ1CfoQ1TQ2sf1O1Q1KfoO1O2O2O1O1Q1cO3S5~Q2MQ13Q1TQ1QQ1<fofmO2S60O1Q1AO2S61O2Q1OQ13fPQ61O3S62eQ62Q13Q1|Q1}O1Q1~Q1}O1Q2RQ25Q13O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q2>Q13Q1AO2S63Q2@Q2BO4Q2CO7S64Q2FQ29O1Q64O8Q2LQ2OpB212FpB212GpB212HpB012IQ13Q15Q1Af0O2S65Q15Q1Af1O2pB1000pB112If0Q1Yf3O1f5O2pB212LpB212WO3Q1aQ5}Q5~O2g03DfS66Q2pfpQ2aQ1<fpfnO2S67O1S68f2Q1TQ2sf2O1Q1KfpO1O2S69fkfifgQ1OQ1PQ1JQ1QQ1CfpQ69O2S6:O1O1Q1RO3g03FNS6;Q13Q13Q1OQ13Q1TQ2sf4O1Q1KfrO1O2S6<Q1Tf0Q1KfrO1O2O3pB0121Q2sf3O1Q2MQ13Q1TQ2sf3O1Q1KfqO1O2S6=O2O4i2d2_HpB012dQ2MQ13Q1TQ1QQ67O1Q1AO2S6>O2Q1OQ13fQQ6>O3S6?eS6@Q6?p-0Q13Q13Q3AQ1}Q3BQ3CQ13Q3KQ3NO3S6AQ3PO2Q1|Q1}O1O3Q1~Q1}O1Q24Q25Q13O1Q26Q27Q13O1Q28Q29Q29Q2:Q2;Q27Q13O1Q28Q29Q29Q2:Q2EQ2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q2BQ2@Q63O4Q2CO7S6BO7Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q63Q2@Q2GO4Q2CO7S6CQ2FQ29O1Q2HO8O8Q2LQ2OpB212FpB212GpB212HpB012IpB012JpB012Kp-0Q13Q13Q14f2Q3qO2Q15Q1Af2O2S6DQ2QpB1000pB1000pB112IpB112JpB112Kf0Q15Q16Q1;Q1CfrQ6<O2O1S6EO2Q1Yf4O1Q6Ef3f6O5pB212LpB212WQ6@Q6?Q13Q1|Q1}O1Q1~Q1}O1Q2RQ25Q13O1Q26Q27Q13O1Q28Q29Q29Q2:Q5=Q2FQ29O1Q5=O8Q2LQ2OpB212FpB212GpB212HpB012IQ13Q14Q17Q2UO2S6FQ14Q15Q16f1O2S6GQ2VO2pB1000pB112If0Q1Yf4O1f7O2pB212LpB212Wf0O<Q1ep-0Q2oQ2pfpQ68f2Q6:O5Q15Q1iQ1jQ1mQ1nf3O1O2Q1Yf3O1O2Q1qO2S6HQ6HQ15Q1iQ1jQ1mQ1nf4O1O2Q1Yf4O1O2S6IQ1tO2S6JQ1vn01121000410122101222012212300Q2oQ2pfqQ2aQ1<fqfoO2O1S6Kf3Q1CfqQ6=O2O5Q1eQ1eQ1ep-0f0Q15Q1iQ1jQ1mQ1nf6O1O2Q1Yf6O1O2Q1qO2S6LQ6LQ15Q1iQ1jQ1mQ1nf7O1O2Q1Yf7O1O2Q1tO2Q1vn01121000410122101222012212300S6MQ1ep-0f1Q15Q1hQ1iQ1jQ1mQ1nftO1O2Q1YftO1O2Q1;Q1<fufsO2S6NO1O2S6OQ1qO2S6PQ6PQ15Q1hQ1iQ1jQ1mQ1nfuO1O2Q1YfuO1O2Q1;Q1<fvftO2O1O2S6QQ1tO2Q1vn01121000410122101222012212300i2e2HDpB112ef0Q12Q6LQ2MQ13Q1TQ1QQ6NO1Q1AO2S6RO2Q1OQ13fVQ6RO3S6SeQ6SQ13Q13Q13Q13Q13Q13Q13Q13Q13Q3AQ1}Q3BQ3CQ13Q4gQ3CQ13Q3DQ13Q53Q4hO3S6TQ3OO3O3Q3PO2Q1|Q1}O1O3Q1~Q1}O1Q20Q13Q20Q13Q20Q13Q20Q13Q21Q13f9O2S6Uf9Q23Q13O1O4f4Q23Q13O1O4f2Q20Q13Q21Q13f6O2S6Vf9Q23Q13O1O4O4f1Q20Q13Q3Rf3Q20Q13Q21Q13f7O2S6Wf9Q21Q13f8O2S6XO4O4O4Q25Q13O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q3WQ13Q3[Q13Q3\Q2AQ13Q2eO2S6YO3Q4lO3S6ZQ2@Q3^O4Q2CO7Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q6ZQ3UQ3WQ13Q3[Q13Q3\Q4pO3Q2AQ13Q1]O2S6[O3S6\O4Q2CO7S6]Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q4pQ3UQ2BO4Q2CO7Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q6[Q3UQ3YO4Q2CO7Q2FQ29O1Q3_O8O8S6^O8O8Q2LQ2OpB212FpB212GpB212HpB012IpB012JpB012PpB012QpB012Ri2f4__x6pB012fi2g4__x7pB012gi2h4__x8pB012hi2i4__x9pB012iS6_Q13Q13Q13Q13Q13Q13Q13Q13Q13Q15Q1iQ1jQ1mf8O2f7O2Q1iQ1jQ1mf3O2S6`f4O2S6aO2Q1OQ13Q1iQ1jQ1mf9O2S6bf8O2Q1iQ1jQ1mf7O2S6cf6O2O3Q1OQ13f8f2O3Q1OQ13f8Q1if4f5O2O3Q15Q1hQ1iQ1jQ1mf4O2f5O2f6O2Q1iQ6cf8O2O2pB1000pB1000S6dpB1000pB1000pB112IpB112JpB112PpB112QpB112RpB112fpB112gpB112hpB112iS6ef0Q1nf9O1Q1Yf9O1Q1nf_O1Q1Yf_O1Q1Yf3O1Q1nf3O1Q1;Q1<fwfuO2S6fO1S6gQ1YfvO1Q1nfvO1f2f:f`faO=pB212LpB212WQ15Q6OQ1tO2epB012epB0122f0O1S6hQ6hQ12Q13Q15Q1iQ1jQ1mQ1nf8O1O2Q1Yf8O1O2S6iQ1tO2S6jQ2MQ13Q1TQ1QQ6fO1Q1AO2S6kO2Q1OQ13fXQ6kO3S6leQ6lQ6_Q6ef0Q1nf;O1Q1Yf;O1Q1nfaO1Q1YfaO1Q1Yf4O1Q1nf4O1Q1;Q1<fyfwO2S6mO1Q1YfxO1Q1nfxO1f2f<fbfcO=pB212LpB212WQ15Q1hQ1iQ1jQ1mQ1nfvO1O2Q1YfvO1O2Q6gO2S6nQ1iQ1jQ1mQ1nf2O1O2Q1Yf2O1O2S6oO2epB012epB0123pB0122f1f0O2Q1vQ1xQ1vepB012eS6pn01120010411126111262112612300f1O1pB2120pB212ei2j4Hd15pB212ji2k3HdcpB212ki2l2s3pB212li2m3CrfpB212mi2n5Hge15pB212ni2o4HrngpB012oi2p3_H3pB012pf1f0O2n2001000010121000000pB012Vi2q3_H2pB012qf1f0O2n2011000010121000000pB012Vi2r3_H1pB012rf1f0O2n2011000010121000000pB012Vi2s3_H0pB012sf1f0O2n2011000010121000000pB012VpB012df1f0O2n2011000010121000000pB212VQ1ep-0Q2oQ2pfVQ4?Q5BQ1CfVQ1TQ2sQ5BO1Q1KfVO1O2O2O5Q15Q4yQ1qO2S6qQ6qQ15Q1hQ1iQ1jQ1mQ1nfWO1O2Q1YfWO1O2Q5AO2Q1tO2S6rQ1vn01121000410122101222012212300epB212cpB212VpB012cQ1OQ1PQ4{Q1cO3Q44Q45Q4~Q3|Q50O1Q1PQ12Q2lQ1Yf>O1f7O2Q2mfVf>O2f>n0100000020000S6sQ12g03FhQ1Yf?O1f8O2g03GJS6tQ18Q1Yf?O1f8O2Q15f8Q1Yf?O1O2Q2lQ1Yf?O1f8O2O3Q2lQ1Yf@O1f9O2Q1PQ6tQ18Q1YfAO1f:O2Q15f:Q1YfAO1O2Q1PQ12f1Q2mf[fCO2S6ufCn0100000020000Q12Q14Q15f=Q1YQ1PQ12f2Q2mf\fDO2S6vfDn0100000020000S6wO1S6xO2Q14Q15Q6xQ1_O2Q1OQ13Q1iQ1jQ1mQ1nQ6wO1O2Q6xO2Q2~O3O2O2i2t2sapB212tf1Q18Q1YfBO1f;O2Q6uQ12g03Gnf\fDO2Q14Q1OQ13Q2Wf\Q6vO2Q2Wf\fDO2O3Q1OQ13Q1YQ6vO1Q1hQ1YfDO1Q1mO2O3O2Q14Q1OQ13Q2Wf]Q2mf]fEO2S6yO2Q2Wf]fEO2O3Q1OQ13Q1YQ6yO1Q1hQ1YfEO1Q1mO2O3Q14Q15f?Q1YQ2mf^fFO2S6zO1S6{O2Q14Q15Q6{Q1_O2Q1OQ13Q1iQ1jQ1mQ1nQ6zO1O2Q6{O2Q1iQ1jQ1mQ1nfFO1O2Q1YfFO1O2S6|O3O2O2f0Q1OQ13Q2Wf_Q2mf_fGO2O2Q2Wf_fGO2O3Q1OQ13Q1YQ2mf`fHO2O1Q1hQ1YfHO1Q1mO2O3g00_XS6}Q15fBQ1YQ2mfafIO2S6~O1S70O2S71Q14Q15Q70Q1_O2S72Q1OQ13Q1iQ1jQ1mQ1hQ1nfIO1Q19Q1:O1O2O2Q70O2Q1iQ1jQ1mQ1nfIO1O2Q1YfIO1O2S73O3S74O2Q2MQ13Q1TQ1QQ5XO1S75Q1AO2S76O2Q1OQ13fBQ76O3S77eS78Q77p-0Q13Q13Q13Q13Q13Q3AQ1}Q3BQ3CQ13Q3DQ13Q53Q3HQ13Q3IQ3IQ4fO1S79O1S7:O2S7;O3Q3CQ13Q4gQ5uO3O3Q3PO2Q1|Q1}O1O3Q1~Q1}O1Q20Q13Q20Q13Q23Q13O1f2Q3QO4S7<f1Q20Q13Q3Sf5Q23Q13O1O4O4Q25Q13O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q2GQ3UQ3ZQ13Q2AQ13Q4JO2S7=Q3\O3O4Q2CO7Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q4SQ27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q2BQ3UQ2IO4Q2CO7O6S7>Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q2BQ2@Q3\O4Q2CO7Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2;Q27Q13O1Q28Q29Q29Q2:Q2JQ4qO7Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q7=Q3UQ3WQ13Q2AQ13Q4TO2S7?Q3VO3S7@O4Q2CO7Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q3VQ2@Q7?O4Q2CO7Q2FQ29O1Q2HO8O8O8O8O8O8Q2LQ2OpB212FpB212GpB212HpB012IpB012JpB012PpB012QpB012RpB012Kp-0Q13Q13Q13Q13Q13Q1OQ13f1Q1hf4Q1mO2O3Q1OQ13f1Q16O3Q4WpB1000S7AQ15f2Q1mO2Q14Q15Q16f3O2S7Bf8O2Q1OQ13f8Q1if7f6O2O3Q15f7f8O2Q15f6f7O2pB1000pB1000pB1000pB1000pB1000pB1000pB112IpB112JpB112PpB112QpB112RpB112Kf0Q4tQ1YfKO1Q1YfbO1Q1;Q4uO1S7CQ1YQ2mfcfKO2O1S7DfDf2f=fBfCfMfUO<pB212LpB212WQ6}Q72Q74Q78Q77p-0Q13Q13Q13Q3AQ1}Q3BQ3CQ13Q3HQ13Q79O2S7EQ3CQ13Q4gQ55O3O3Q3PO2Q1|Q1}O1O3S7FQ1~Q1}O1Q20Q13Q20Q13Q56f3Q23Q13O1O4f1Q20Q13Q20Q13Q23Q13O1f3Q4jO4S7Gf3Q23Q13O1O4O4Q25Q13O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q2BQ3UQ3ZQ13Q2AQ13Q1lO2S7HQ3\O3O4Q2CO7Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q7HQ4PQ4mO4Q2CO7Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q4SQ27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q4mQ3UQ2IO4Q2CO7O6S7IQ2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q4mQ2@Q3\O4Q2CO7Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2;Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q2IQ2@Q4mO4Q2CO7S7JQ5:O7S7KQ2FQ29O1Q2TO8O8O8O8O8Q2LQ2OpB212FpB212GpB212HpB012IpB012JpB012PpB012Kp-0Q13Q13Q13Q1OQ13f0Q1hf1Q1mO2O3Q18f2f3O2Q4sQ15f5Q1mO2Q14Q15Q16f6O2S7Lf7O2Q15f5Q1_O2S7MpB1000pB1000pB1000pB1000pB1000pB112IpB112JpB112PpB112Kf0Q4tfDQ1YfKO1Q7Df2f8f=fBfCO9pB212LpB212WQ78Q77p-0Q13Q13Q13Q13Q3AQ1}Q3BQ3CQ13Q6TQ3MO3S7NQ3PO2Q1|Q1}O1O3Q1~Q1}O1Q20Q13Q22f1Q20Q13Q20Q13Q23Q13O1f4Q3QO4S7Of3Q23Q13O1O4O4Q25Q13O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q2GQ3UQ3ZQ13Q3XQ3\O3O4Q2CO7Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q7IQ2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2;Q27Q13O1Q28Q29Q29Q2:Q7JQ4nO7Q2FQ29O1Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q3WQ13Q3[Q13Q3\Q3ZQ13Q2BQ2?O3O3Q2GO3Q3UQ3WQ13Q3]Q3XO3O4Q2CO7O8O8O8Q2LQ2OpB212FpB212GpB212HpB012IpB012JpB012PpB012QpB012Kp-0Q13Q13Q13Q13Q1OQ13f1Q1hf2Q1mO2O3Q4sQ14Q15Q16f5O2S7Pf6O2Q1OQ13Q1iQ1jQ1mQ1hf3Q19Q1:O1O2O2f4O2Q1iQ6`f5O2O3pB1000pB1000pB1000pB112IpB112JpB112PpB112QpB112Kf0Q4tfDQ1YfKO1Q7DQ1nfKO1f2f=fCO8pB212LpB212WO4O4Q14Q71Q14Q72Q1OQ13Q1iQ1jQ1mQ1nQ6~O1O2Q70O2Q73O3O2O2ei2u2B1pB012upB012df1f0O2n2001000010121000000pB212apB212ti2v4HltbpB012vf0O1Q15f;Q1YfBO1O2fCQ12Q6}Q15f=Q1YfDO1O2Q14Q15Q1YfDO1Q1_O2S7QQ1OQ13Q2~Q2~O3S7RO2Q2MQ13Q1TQ1QQ5MO1Q1AO2S7SO2Q1OQ13f=Q7SO3S7TeS7UQ7Tp-0Q13Q13Q1|Q1}O1Q1~Q1}O1Q24Q25Q13O1Q26Q27Q13O1Q28Q29Q29Q2:Q2HQ2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q7>Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2;Q27Q13O1Q28Q29Q29Q2:Q2JQ2EO7S7VQ2FQ29O1Q2HO8O8O8Q2LQ2OpB212FpB212GpB212HpB012IpB012JpB012Kp-0Q13Q13Q15f0f1O2S7WQ7AQ14Q2Pf4O2S7XQ15f3f4O2S7YpB1000pB1000pB1000pB112IpB112JpB112Kf0Q15f?Q1AO2S7ZQ1YfFO1f?f3f8f>O6pB212LpB212WQ6}Q7QQ7RQ7UQ7Tp-0p-0p-0Q13Q13Q13Q13Q3AQ1}Q3BQ3CQ13Q4hQ6AO3Q3PO2Q1|Q1}O1O3S7[Q1~Q1}O1Q20Q13Q20Q13Q7<f4Q23Q13O1O4f1Q20Q13Q4jf4Q23Q13O1O4S7\O4Q25Q13O1Q26Q27Q13O1Q28Q29Q29Q2:Q4VQ2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q4oQ2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q58Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2;Q27Q13O1Q28Q29Q29Q2:Q59Q4qO7S7]Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2;Q27Q13O1Q28Q29Q29Q2:Q2DQ27Q13O1Q28Q29Q29Q2:f8O6Q5;O7S7^Q2FQ29O1Q2TO8O8O8O8O8Q2LQ2OpB212FpB212GpB212HpB012IpB012JpB012PpB012QpB012KpB012Zi2w4__p3pB012wp-0p-0p-0Q13Q13Q13Q13Q1OQ13f3Q16O3Q4WpB1000S7_Q14Q4rf5O2Q1OQ13f2Q1if4f3O2O3Q14Q15Q19Q1:O1f4O2f8O2Q14f:Q15f6Q1_O2S7`O2Q7MpB1000pB1000pB1000pB1000pB1000pB112IpB112JpB112PpB112QpB112KpB112ZpB112wf0Q15Q16Q1Yf]O1O2Q15Q5QQ1AO2Q7Zf?Q1Yf]O1Q5QQ1YfFO1f8f>fHfMfOO<pB212LpB212WQ2MQ13Q2~O2O4O4pB212ti2x4HgebpB012xf0O1n200212T00001021100011000i2y2b0pB212ypB212TQ14Q15f8Q1Yf0O1O2Q14Q15Q1Yf0O1Q1_O2Q1OQ13Q1qQ1iQ1jQ1mQ1nf?O1O2Q1Yf?O1O2O3O2O2S7aeQ7aQ14Q15f9Q1Yf1O1O2Q14Q15Q1Yf1O1Q1_O2Q1OQ13Q1tQ1oO3O2Q1ep-0Q2oQ2pfYQ1hQ4EQ2kf:f2O2O2Q2qfYQ2Xf:f2O2O2S7bQ1CfYQ1TQ2sQ7bO1Q1KfYO1O2O2O5Q15Q5IQ1qO2S7cQ7cQ15Q1hQ1iQ1jQ1mQ1nfZO1O2Q1YfZO1O2Q1;Q1<f[fYO2S7dO1O2Q1tO2Q1vn01121000410122101222012212300f0Q15f;Q1Yf3O1O2Q14Q15Q1Yf4O1Q1_O2Q1OQ13Q6IQ2{O3O2Q14Q15Q1Yf5O1Q1_O2Q1OQ13Q1iQ1jQ1mQ1nf5O1O2Q1Yf5O1O2Q2~O3Q1ep-0Q2oQ2pf]Q1hQ2aQ4LO1Q2kf>f6O2O2Q2qf]Q2Xf>f6O2O2S7eQ1Cf]Q1TQ2sQ7eO1Q1Kf]O1O2O2O5Q15Q5RQ1qO2S7fQ7fQ15Q1hQ1iQ1jQ1mQ1nf^O1O2Q1Yf^O1O2Q1;Q4YO1O2Q1tO2Q1vn01121000410122101222012212300f0Q15Q1Yf7O1Q1_O2Q1OQ13Q6iQ1iQ1jQ1mQ1nfGO1O2Q1YfGO1O2O3Q1{f`f9fAQ2MQ13Q1TQ1QQ5UO1S7gQ1AO2S7hO2Q1OQ13fAQ7hO3S7ieS7jQ7ip-0Q13Q13Q1|Q1}O1Q1~Q1}O1Q24Q25Q13O1Q26Q27Q13O1Q28Q29Q29Q2:Q2HQ2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q7>Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q7VQ2FQ29O1Q2KO8O8O8Q2LQ2OpB212FpB212GpB212HpB012IpB012JpB012Kp-0Q13Q13Q7WQ7AQ7XQ14Q7BQ7YO2pB1000pB1000pB1000pB112IpB112JpB112Kf0Q15fCQ1AO2S7kQ1Yf;O1fCf7f<fBO6pB212LpB212WQ7jQ7ip-0Q13Q13Q1|Q1}O1Q1~Q1}O1Q20Q13Q23Q13O1f1Q4RO4S7lQ25Q13O1Q26Q27Q13O1Q28Q29Q29Q2:Q2TQ2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q7IQ2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2;Q27Q13O1Q28Q29Q29Q2:Q7JQ2EO7S7mQ2FQ29O1Q2TO8O8O8Q2LQ2OpB212FpB212GpB212HpB012IpB012JpB012Kp-0Q13Q13Q2UQ4XQ14Q7Bf4O2S7nQ15f3Q1_O2S7opB1000pB1000pB1000pB112IpB112JpB112Kf0Q7kfCQ1Yf;O1f3f<fBO6pB212LpB212WO5Q14Q1OQ13Q2Wf`Q2XfAf9O2S7pO2Q1iQ2Wf`f9O2fAO2O3Q1OQ13Q1YQ7pO1Q1iQ1Yf9O1fAO2O3O2Q14Q1OQ13Q2WfaQ2XfBf:O2S7qO2Q1iQ2Wfaf:O2fBO2O3Q1OQ13Q1YQ7qO1Q1iQ1Yf:O1fBO2O3Q1ep-0Q2oQ2pfbQ1hQ2aQ5[O1S7rQ2kfCf;O2O2Q2qfbQ2XfCf;O2O2S7sQ1CfbQ1TQ2sQ7sO1Q1KfbO1O2O2O5Q15Q1hQ1iQ1jQ1mQ1nfbO1O2Q1YfbO1O2Q7CO2Q1qO2S7tQ7tQ15Q1hQ1iQ1jQ1mQ1nfcO1O2Q1YfcO1O2Q1;Q5^O1O2Q1tO2Q1vn01121000410122101222012212300f0Q1OQ13Q2WfcQ2XfDf<O2O2Q1iQ2Wfcf<O2fDO2O3Q1OQ13Q1YQ2XfEf=O2O1Q1iQ1Yf=O1fEO2O3Q2MQ13Q1nf>O1O2Q1OQ13Q1nQ2XfFf>O2O1Q1nf>O1O3Q2XfGf?O2Q12Q51fgf0Q2MQ13Q1TQ1QQ1<fgfeO2S7uO1Q1AO2S7vO2Q1OQ13fHQ7vO3S7weQ7wp-0Q13Q13Q13Q3AQ1}Q3BQ3CQ13Q3DQ13Q53Q7EO3S7xQ3CQ13Q4hQ3MO3S7yO3Q3PO2Q7FO3Q1~Q1}O1Q20Q13Q20Q13Q23Q13O1f3Q7GO4f1Q20Q13Q20Q13Q23Q13O1f3Q22O4f3Q23Q13O1O4O4S7zQ25Q13O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q2BQ3UQ3WQ13Q2AQ13Q1[Q1?O1O2S7{Q4mO3O4Q2CO7S7|Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q7{Q2@Q2SO4Q2CO7Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q4mQ2@Q7{O4Q2CO7S7}Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q7IQ2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q7KQ2FQ29O1Q5=O8O8O8O8O8Q2LQ2OpB212FpB212GpB212HpB012IpB012JpB012PpB012Kp-0Q13Q13Q13Q5>Q7oQ7YQ4sQ14Q7Pf7O2S7~Q14Q7PQ7MO2pB1000pB1000pB1000pB1000pB1000pB112IpB112JpB112PpB112Kf0Q15fJQ1AO2Q1YfBO1fJQ1Yf2O1f4f:f>fCfIO9pB212LpB212WO3Q14Q1OQ13Q2WfgQ2qfgf0O2S80O2Q2Wfgf0O2O3Q14Q15Q1AQ5CQ1AQ1Yf0O1O2O2Q14Q15Q1YQ80O1S81Q1hQ1Yf0O1Q2fO2O2Q14Q15Q1Yf0O1Q81O2Q14Q1aQ15Q1AQ81O2Q15Q1AQ1Yf0O1O2O2Q14Q15Q16Q81O2Q15Q81Q1_O2O2O2O2O2O2O2Q14Q1OQ13Q2WfhQ2qfhf1O2S82O2Q2Wfhf1O2O3Q14Q15Q1AQ5CQ1AQ1Yf1O1O2O2Q14Q15Q1YQ82O1S83Q1hQ1Yf1O1Q2fO2O2Q14Q15Q1Yf1O1Q83O2Q14Q1aQ15Q1AQ83O2Q5}O2Q14Q15Q16Q83O2Q15Q83Q1_O2O2O2O2O2O2Q1ep-0Q2oQ2pfiQ1hQ2aQ5lO1Q2kfJfBO2O2Q2qfif2O2S84Q1CfiQ1TQ2sQ84O1Q1KfiO1O2O2O5Q15Q5nQ1qO2S85Q85Q15Q1hQ1iQ1jQ1mQ1nfjO1O2Q1YfjO1O2Q1;Q5rO1O2Q1tO2Q1vn01121000410122101222012212300f0Q1OQ13Q2WfjQ2qfjf3O2O2Q2Wfjf3O2O3Q14Q15Q1AQ5CQ1AQ1Yf4O1O2O2Q14Q15Q1YQ2qfkf4O2O1S86Q1hQ1Yf4O1Q2fO2O2Q14Q15Q1Yf4O1Q86O2Q14Q1aQ15Q1AQ86O2Q15Q1AQ1Yf4O1O2O2Q14Q15Q16Q86O2Q15Q86Q1_O2O2O2O2O2O2Q14Q15Q1AQ5CQ1AQ1Yf5O1O2O2Q14Q15Q1YQ2qflf5O2O1S87Q1hQ1Yf5O1Q2fO2O2Q14Q15Q1Yf5O1Q87O2Q14Q1aQ15Q1AQ87O2Q15Q1AQ1Yf5O1O2O2Q14Q15Q16Q87O2Q15Q87Q1_O2O2O2O2O2Q1ep-0Q2oQ2pfmQ1hQ2aQ5vO1Q2kfNfFO2O2Q2qfmf6O2S88Q1CfmQ1TQ2sQ88O1Q1KfmO1O2O2O5Q15Q1hQ1iQ1jQ1mQ1nfmO1O2Q1YfmO1O2Q1;Q1<fnflO2O1O2Q1qO2S89Q89Q15Q1hQ1iQ1jQ1mQ1nfnO1O2Q1YfnO1O2Q1;Q60O1O2Q1tO2Q1vn01121000410122101222012212300f0Q15Q1AQ5CQ1AQ1Yf7O1O2O2Q14Q15Q1YQ2qfof8O2O1S8:Q1hQ1Yf8O1Q2fO2O2Q14Q15Q1Yf8O1Q8:O2Q14Q1aQ15Q1AQ8:O2Q15Q1AQ1Yf8O1O2O2Q14Q15Q16Q8:O2Q15Q8:Q1_O2O2O2O2O2Q14Q15Q1YQ2qfpf9O2O1S8;Q1hQ1Yf9O1Q2fO2O2Q14Q15Q1Yf9O1Q8;O2Q14Q1aQ15Q1AQ8;O2Q15Q1AQ1Yf9O1O2O2Q14Q15Q16Q8;O2Q15Q8;Q1_O2O2O2O2Q1ep-0Q2oQ2pfqQ1hQ6KQ2kfRfJO2O2Q2qfqf:O2S8<Q1CfqQ1TQ2sQ8<O1Q1KfqO1O2O2O5Q15Q1hQ1iQ1jQ1mQ1nfqO1O2Q1YfqO1O2Q1;Q1<frfpO2O1O2Q1qO2S8=Q8=Q15Q1hQ1iQ1jQ1mQ1nfrO1O2Q1YfrO1O2Q1;Q1<fsfqO2O1O2Q1tO2Q1vn01121000410122101222012212300f0Q15Q1YQ2qfrf;O2O1Q1hQ1Yf;O1Q2fO2O2Q14Q15Q1Yf<O1Q1YQ2qfsf<O2O1S8>O2Q14Q1aQ15Q1AQ8>O2Q15Q1AQ1Yf<O1O2O2Q14Q15Q16Q8>O2Q15Q8>Q1_O2O2O2O2Q14Q15Q1Yf=O1Q1YQ2qftf=O2O1S8?O2Q14Q1aQ15Q1AQ8?O2Q15Q1AQ1Yf=O1O2O2Q14Q15Q16Q8?O2Q15Q8?Q1_O2O2O2Q1ep-0Q2oQ2pfuQ1hQ2aQ6NO1Q2kfVfNO2O2Q2qfuf>O2S8@Q1CfuQ1TQ2sQ8@O1Q1KfuO1O2O2O5Q15Q6QQ1qO2S8AQ8AQ15Q6nQ1tO2Q1vn01121000410122101222012212300f0Q15Q1Yf?O1Q1YQ2qfvf?O2O1O2Q14Q1aQ15Q1AQ1YQ2qfwf@O2O1S8BO2Q15Q1AQ1Yf@O1O2O2Q14Q15Q16Q8BO2Q15Q8BQ1_O2O2O2Q14Q1aQ15Q1AQ1YQ2qfxfAO2O1S8CO2Q15Q1AQ1YfAO1O2O2Q14Q15Q16Q8CO2Q15Q8CQ1_O2O2Q1ep-0Q2oQ2pfyQ1hQ2aQ6mO1Q2kfZfRO2O2Q2qfyfBO2S8DQ1CfyQ1TQ2sQ8DO1Q1KfyO1O2O2O5Q15Q1hQ1iQ1jQ1mQ1nfyO1O2Q1YfyO1O2Q1;Q1<fzfxO2O1O2Q1qO2S8EQ8EQ15Q1hQ1iQ1jQ1mQ1nfzO1O2Q1YfzO1O2Q1;Q1<f{fyO2O1O2Q1tO2Q1vn01121000410122101222012212300f0Q1aQ15Q1AQ1YQ2qfzfCO2O1O2Q5LO2Q14Q15Q16Q1YQ2qf{fDO2O1S8FO2Q15Q8FQ1_O2O2Q5qf|fEQ2MQ13Q1TQ1QQ1<f|fzO2O1Q1AO2S8GO2Q1OQ13f]Q8GO3S8HeQ8Hp-0Q13Q13Q13Q3AQ1}Q3BQ3CQ13Q54Q7yO3Q3PO2Q1|Q1}O1O3Q1~Q1}O1Q7zQ25Q13O1Q26Q27Q13O1Q28Q29Q29Q2:Q7|Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q7}Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q7IQ2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q7KQ2FQ29O1Q2JO8O8O8O8Q2LQ2OpB212FpB212GpB212HpB012IpB012JpB012PpB012Kp-0Q13Q13Q13Q5>Q2QQ7_Q14Q4rf6O2Q4rpB1000pB1000pB1000pB1000pB112IpB112JpB112PpB112Kf0Q15f_Q1AO2Q1YfWO1f_Q1YfGO1fIfSfXf^O8pB212LpB212WO3Q15Q1AQ1YQ2qf|fEO2O1O2Q5wf}fFO2Q1OQ13Q1iQ1jQ1mQ1nQ2qf}fFO2S8IO1O2Q1YQ8IO1O2Q6|O3Q2qf~fGO2Q12fzQ1TQ2sf0O1Q1Kp+01@O1O2S8JO1Q14Q15Q16Q1;Q1Cp+01@Q8JO2O1S8KO2Q15Q8KQ1AO2O2Q5|Q5}Q1OQ1PQ1JQ1QQ1Cp+01AQ1TQ2sf1O1Q1Kp+01AO1O2O2O1O1Q1cO3S8LQ2MQ13Q1TQ1QQ1<p+01Af~O2O1Q1AO2S8MO2Q1OQ13faQ8MO3S8NeQ8Np-0Q13Q13Q1|Q1}O1Q1~Q1}O1Q7lQ25Q13O1Q26Q27Q13O1Q28Q29Q29Q2:Q64Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q7IQ2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q7mQ2FQ29O1Q64O8O8O8Q2LQ2OpB212FpB212GpB212HpB012IpB012JpB012Kp-0Q13Q13Q65Q4XQ7nQ15Q1Af3O2pB1000pB1000pB1000pB112IpB112JpB112Kf0Q15fcQ1AO2fcQ1Yf3O1f5f\fbO6pB212LpB212WO3Q1aQ5}Q8LO2Q66Q2pp+01BQ1hQ2aQ1<p+01Bp+01@O2S8OO1Q2kfbfZO2O2S8Pf2Q1TQ2sf2O1Q1Kp+01BO1O2S8Qf|fzfxQ1OQ1PQ1JQ1QQ1Cp+01BQ8QO2S8RO1O1Q1RO3Q6;Q13Q13Q1OQ13Q1TQ2sf4O1Q1Kp+01DO1O2S8SQ1Tf0Q1Kp+01DO1O2O3pB0121Q2sf3O1Q2MQ13Q1TQ2sf3O1Q1Kp+01CO1O2S8TO2O4pB012dQ2MQ13Q1TQ1QQ8OO1Q1AO2S8UO2Q1OQ13fbQ8UO3S8VeS8WQ8Vp-0p-0Q13Q13Q13Q3AQ1}Q3BQ3CQ13Q4gQ7yO3Q3PO2Q1|Q1}O1O3Q1~Q1}O1Q20Q13Q20Q13Q23Q13O1f2Q7GO4f1Q23Q13O1O4Q25Q13O1Q26Q27Q13O1Q28Q29Q29Q2:Q2;Q27Q13O1Q28Q29Q29Q2:Q5:Q6BO7Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q6CQ2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q4SQ27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q7{Q3UQ2IO4Q2CO7O6S8XQ2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2;Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q2IQ2@Q7{O4Q2CO7S8YQ4nO7Q2FQ29O1Q2HO8O8O8O8Q2LQ2OpB212FpB212GpB212HpB012IpB012JpB012PpB012KpB012Zp-0p-0Q13Q13Q13Q14f3Q3qO2Q6DQ4sQ7~Q5@pB1000pB1000pB1000pB1000pB112IpB112JpB112PpB112KpB112Zf0Q15fdQ1AO2S8ZQ15Q16Q1;Q1Cp+01DQ8SO2O1S8[O2fdQ1Yf4O1Q8[f3f6f]fcO9pB212LpB212WQ8WQ8Vp-0Q13Q13Q1|Q1}O1Q1~Q1}O1Q7lQ25Q13O1Q26Q27Q13O1Q28Q29Q29Q2:Q5=Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q7IQ2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q7mQ2FQ29O1Q5=O8O8O8Q2LQ2OpB212FpB212GpB212HpB012IpB012JpB012Kp-0Q13Q13Q6FQ4XQ7nQ14Q7BQ7oO2pB1000pB1000pB1000pB112IpB112JpB112Kf0Q8ZfdQ1Yf4O1f7f]fcO6pB212LpB212Wf0O<Q1ep-0Q2oQ2pp+01BQ8Pf2Q8RO5Q6HQ6HQ6JQ1vn01121000410122101222012212300Q2oQ2pp+01CQ1hQ2aQ1<p+01Cp+01AO2O1Q2kfcf[O2O2f3Q1Cp+01CQ8TO2O5Q1eQ1eQ6MQ1ep-0f1Q15Q1hQ1iQ1jQ1mQ1np+01FO1O2Q1Yp+01FO1O2Q1;Q1<p+01Gp+01EO2S8\O1O2S8]Q1qO2S8^Q8^Q15Q1hQ1iQ1jQ1mQ1np+01GO1O2Q1Yp+01GO1O2Q1;Q1<p+01Hp+01FO2O1O2Q1tO2Q1vn01121000410122101222012212300pB112ef0Q12Q6LQ2MQ13Q1TQ1QQ8\O1Q1AO2S8_O2Q1OQ13fgQ8_O3S8`eQ8`p-0Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q3AQ1}Q3BQ3CQ13Q3HQ13Q3IQ3IQ3IQ7:O1S8aO1S8bO1O2Q3CQ13Q3DQ13Q53Q3HQ13Q8bO2O3Q3CQ13Q3DQ13Q3GQ3HQ13Q8aO2O3Q3CQ13Q7;Q3CQ13Q7xQ3CQ13Q4gQ3OO3O3O3O3O3O3Q3PO2Q1|Q1}O1O3Q1~Q1}O1Q20Q13Q20Q13Q20Q13Q20Q13Q21Q13f:O2f>Q23Q13O1O4f4Q20Q13Q21Q13f>O2f>Q23Q13O1O4O4f2Q20Q13Q20Q13Q21Q13f<O2f6Q23Q13O1O4f>Q6XO4O4f1Q20Q13Q20Q13Q20Q13Q21Q13f;O2f>Q23Q13O1O4f5Q23Q13O1O4f3Q20Q13Q20Q13Q21Q13f=O2f7Q23Q13O1O4f>Q6UO4O4O4Q25Q13O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q3WQ13Q3[Q13Q3\Q2AQ13Q1^O2O3Q2AQ13Q1>Q4JO1O2O3S8cQ2@Q3^O4Q2CO7Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q8cQ3UQ3WQ13Q3[Q13Q3\Q2AQ13Q1[Q4JO1O2S8dO3Q2AQ13Q1>Q1lO1O2S8eO3O4Q2CO7Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q8dQ3UQ6YO4Q2CO7Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q8eQ3UQ3WQ13Q4lQ7{O3O4Q2CO7Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q6]Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q8XQ2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2;Q27Q13O1Q28Q29Q29Q2:Q8YQ2DQ27Q13O1Q28Q29Q29Q2:f@O6O7Q2FQ29O1Q6^O8O8O8O8O8O8O8Q2LQ2OpB212FpB212GpB212HpB012IpB012JpB012PpB012QpB012RpB012fpB012gpB012hpB012ii2z5__x10pB012zi2{5__x11pB012{i2|5__x12pB012|i2}5__x13pB012}i2~5__x14pB012~pB012KS8fp-0Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q15Q1iQ1jQ1mf=O2f<O2S8gQ6aO2Q1OQ13Q1iQ1jQ1mf>O2f=O2Q1iQ1jQ1mf<O2S8hf;O2O3Q1OQ13f=f;O3Q1OQ13f=Q1if;f:O2O3Q1OQ13Q8gQ1iQ1jQ1mf:O2f9O2O3Q1OQ13f<Q16O3Q4WpB1000Q14Q15Q16f=O2fDO2Q1OQ13f=f7O3Q1OQ13f=Q1if9f:O2O3Q15Q1hQ1iQ6bf:O2f;O2Q1iQ8hf=O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112IpB112JpB112PpB112QpB112RpB112fpB112gpB112hpB112ipB112zpB112{pB112|pB112}pB112~pB112KS8if0Q15fiQ1AO2Q1nf9O1Q1Yf9O1Q1nfQO1Q1YfQO1Q1nfaO1Q1YfaO1fiQ1nfpO1Q1YfpO1Q1Yf3O1Q1nf3O1Q1;Q1<p+01Ip+01GO2S8jO1S8kQ1Yp+01HO1Q1np+01HO1f2f:fRfSfXfbfhfqfrOHpB212LpB212WQ15Q8]Q1tO2epB012epB0122f0O1S8lQ8lQ12Q13Q6jQ2MQ13Q1TQ1QQ8jO1Q1AO2S8mO2Q1OQ13fiQ8mO3S8neQ8nQ8fQ8if0Q15fkQ1AO2Q1nf;O1Q1Yf;O1Q1nfSO1Q1YfSO1Q1nfcO1Q1YfcO1fkQ1nfrO1Q1YfrO1Q1Yf4O1Q1nf4O1Q1;Q1<p+01Kp+01IO2O1Q1Yp+01JO1Q1np+01JO1f2f<fTfUfZfdfjfsftOHpB212LpB212WQ15Q1hQ1iQ1jQ1mQ1np+01HO1O2Q1Yp+01HO1O2Q8kO2Q6oO2epB012epB0123pB0122f1f0O2Q6pn01120010411126111262112612300f1O1pB2120pB212epB212jpB212kpB212lpB212mpB212npB012opB012pf1f0O2n2001000010121000000pB012VpB012qf1f0O2n2011000010121000000pB012VpB012rf1f0O2n2011000010121000000pB012VpB012sf1f0O2n2011000010121000000pB012VpB012df1f0O2n2011000010121000000pB212VpB212Ni302FepB2130i312BepB0131pB012df1f0O2n2001000010121000000pB212Vi323HcapB0132i333HbapB0133f1f0O2n2001000010121000000pB012Vi344HgeapB0134f1f0O2n2001000010121000000i353HsapB2135pB212tQ1ep-0Q2oQ2pfVQ1hQ4?Q2kf7Q6sO2O2Q2qfVQ2Xf7Q6sO2O2S8oQ1CfVQ1TQ2sQ8oO1Q1KfVO1O2O2O5Q6qQ6qQ6rQ1vn01121000410122101222012212300epB212cpB212VpB012cn0112T01020101f0O1pB212cpB212Ti363He8pB2136i372HepB2137i381epB2138pB012SQ1OQ1PQ3pQ1cO3Q2[Q1TQ3eQ2vO2Q16O2Q1PQ31Q1OQ1PQ3lf0O3Q1PQ1OQ1PQ2[Q1TQ1QQ3oO1S8pQ2vO2Q16O2f0O3Q1ep-0Q1PQ1ef1Q1ffTfRf:Q1<fRQ1hQ2aQ3xO1Q2kQ3yf:O2O2O2O4Q1PQ1eQ2dQ2[Q1TQ3yQ2wO2Q16O2O1Q2xf:O1Q2yf:Q2zO2n0100000020000n0100000020000Q15Q1hQ1iQ1jQ1mQ1nfRO1O2Q1YfRO1O2Q1;Q1<fSfQO2S8qO1S8rO2Q1qO2S8sQ8sQ15Q1hQ1iQ1jQ1mQ1nfSO1O2Q1YfSO1O2Q1;Q46O1O2S8tQ1tO2Q1vn01121000410122101222012212300i393E64pB1139f1Q1OQ1PQ2[Q1TQ1QQ3mO1Q2vO2Q16O2S8uQ1RO3Q1PQ14Q3tQ3vQ3sQ1OQ1PQ2df2O1Q1RO3pB1000Q3wf0O1f0n2001000000120000000pB012TQ1PQ3vpB112Tf0Q2[Q3yQ16O2S8vf7O2Q1OQ1PQ2dQ8vO1Q1RO3Q1PQ14Q1OQ1PQ2df0O1Q1cO3Q1OQ1Pf1Q1RO3pB1000S8wQ1OQ1Pf0Q1RO3Q1OQ1PQ2df1O1Q1cO3S8xpB1000Q8xQ1OQ1Pf2Q1RO3pB1000g03IUf0O1f1n2001000000120000000pB012TQ1PQ8wpB112Tf0Q2[Q47Q16O2S8yf6O2Q1OQ1PQ8yQ1RO3g00QYS8zQ1PQ1RQ1PQ1OQ1Pg03J7S8{Q8{f0Q2[Q1TQ4@Q2fO2Q16O2O2Q2[Q1TQ4@Q2vO2Q16O2S8|O2Q1RO3pB012TQ8zQ1PQ1RQ1PQ1OQ1PQ8{Q8{Q1Rf0O2Q8|O2Q1RO3pB012TQ8zQ1PQ1RQ1PQ1OQ1PQ8{Q8{Q1RQ1RO2f0O2Q1RO3pB012TQ2NQ2[Q1TQ4<Q2vO2Q16O2f4O6Q2[Q1TQ4<Q2fO2Q16O2f0O6Q2dQ2[Q4<Q16O2O1f2O6pB212SpB212VpB212OpB212VQ1OQ1PQ1GQ8pO1Q1RO3S8}eQ8}Q1aQ5oQ1OQ1PQ1GQ3yO1Q1cO3Q15Q1AQ1YfRO1O2S8~fBQ8~f0pB012Vf0O1Q1OQ1PQ1GQ1QQ8qO1O1Q1cO3Q1Og00bCg00biQ1AQ1YfSO1O2g00cJO3g03JUS90Q1PQ1RQ1GQ4<O1S91Q1cg03K3S92Q1PQ91Q1Rf3O4Q90Q1PQ91Q1cQ1cf1Q90Q1PQ1cQ2dg03KOS93g03KnQ4<Q2fO2Q16O2O1S94Q1cQ92Q1PQ94Q1cf7O4S95Q90Q1PQ94Q1cQ1cf7Q90Q1PQ1cQ93Q4<Q16O2S96Q1cQ92Q1PQ96Q1cf:O4Q90Q1PQ96Q1cQ1cf:Q90Q1PQ1cQ94Q1cQ95f7O6O6O6O6O6O6O6Q1OQ1PQ1RQ1cO3S97Q4\Q1PQ1RQ1PQ1Pp-0f0Q1vQ4Wn0112T00020000pB0138Q1xQ1cf0O6S98Q4WQ4HQ4Wf0O2i3:2H1pB213:i3;3HeqpB213;i3<2H0pB013<Q15Q1AQ1YfSO1O2epB012Vf0O1n200100000021000011000Q5ofIf1O1Q1SQ13Q13Q1OQ13fRQ1Tf0Q1HfTO1O2O3pB0121O2Q1SQ13Q13Q1OQ13fSQ1Tf0Q1HfUO1O2O3pB0121Q1ep-0Q1ffWfUf=Q1<fUQ1hQ4:Q2kQ4<f=O2O2O2O4Q4xQ4xQ4zQ1vn01121000410122101222012212300f0Q13Q1OQ13fUQ1Tf0Q1HfWO1O2O3fRfVf1f@f0f6O5Q15Q1hQ5AQ1;Q1<fXQ1hQ4CQ2kQ1QQ4BO1f@O2O2O2O1O2Q1AO2fQfWf2fAf1f7O5Q1OQ1PQ1GQ1QQ1<fYQ1hQ4EQ2kQ4FfAO2O2O2O1O1Q1cO3Q14Q12Q14Q15Q16Q1TQ2sf0O1Q1Hf[O1O2S99O2Q18Q99fXO2O2pB1126Q13Q12Q14Q6GQ18f1fYO2O2Q1OQ1PQ1GQ1QQ1<f]f2O2O1O1Q1RO3Q14Q15Q16Q1hQ2aQ1<f^f3O2S9:O1Q2kQ1QQ9:O1f2O2O2S9;O2Q18Q9;f[O2O2pB1000pB1000pB1126pB1125Q1ep-0Q1ff]f[fCQ1<f[Q1hQ2aQ7dO1Q2kQ1QQ7dO1fCO2O2O2O4Q15Q1hQ1iQ1jQ1mQ1nf[O1O2Q1Yf[O1O2Q1;Q5MO1O2Q1qO2S9<Q9<Q15Q5OQ1tO2Q1vn01121000410122101222012212300fNQ12Q14Q15Q16Q1TQ2sf0O1Q1Hf]O1O2S9=O2Q18Q9=fZO2O2pB1126Q13Q12Q14Q6GQ18f1f\O2O2Q1OQ1PQ1GQ1QQ1<f`f2O2O1O1Q1RO3Q14Q15Q16Q1hQ2aQ1<faf3O2S9>O1Q2kQ1QQ9>O1f2O2O2S9?O2Q18Q9?f^O2O2pB1000pB1000pB1126pB1125f0f\fFfQf<O4Q14Q15Q16Q1hQ4`Q2kQ1QQ4_O1fFO2O2S9@O2Q18Q9@f[O2O2f[Q1hQ4]Q2kQ4ZfGO2O2S9Af0O2Q14Q15Q19Q1:O1Q1;Q1<f_Q9AO2O1S9BO2Q15Q9BQ1AO2O2faf`fHQ1hQ5VQ2kQ7gfHO2O2S9Cf]f\f[fZfYfXfWQ1OQ1PQ1GQ1QQ1<f`Q9CO2S9DO1O1S9EQ1RO3Q90Q1PQ1RQ1GQ1QQ1<fag03LNQ2aQ5XO1S9FQ2kQ75fIO2S9GO2O2O1O1S9HQ1cQ92Q1PQ9HQ1Rf0O4f7O6Q97Q98Q4WQ4HQ1SQ13Q13Q1OQ13Q1hQ5_Q2kQ1QQ5^O1fLO2O2S9IQ1Tf0Q1HfdO1O2O3pB0121O2f0O2pB212VpB213;i3=2HcpB013=fUQ6}Q12Q14Q15Q16Q1TQ2sf0O1Q1HfaO1O2S9JO2Q18Q9Jf^O2O2pB1126Q13Q12Q14Q6GQ18f1f_O2O2Q1OQ1PQ1GQ1QQ1<fcf2O2O1O1Q1RO3Q14Q15Q16Q1hQ2aQ1<fdf3O2S9KO1Q2kQ1QQ9KO1f2O2O2S9LO2Q18Q9LfaO2O2pB1000pB1000pB1126pB1125f3f2O4f1Q13Q13Q13Q13Q3AQ1}Q3BQ3CQ13Q4hQ3CQ13Q3KQ3CQ13Q3DQ13Q53Q3LO3Q3MO3O3O3Q3PO2Q1|Q1}O1O3Q1~Q1}O1Q20Q13Q7<f1Q7\O4Q25Q13O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q3ZQ13Q3VQ2BO3Q2@Q63O4Q2CO7Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q63Q2@Q7?O4Q2CO7Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q2GQ3UQ7@O4Q2CO7Q2FQ29O1Q2HO8O8O8Q2LQ2OpB212FpB212GpB212HpB012IpB012JpB012PpB012QQ13Q13Q13Q13Q15Q1hf2f0O2Q1AO2Q15Q1Af4O2S9MQ1OQ13f3Q1if5f4O2O3S9NQ7YpB1000pB1000pB1000pB112IpB112JpB112PpB112Qf0Q1Yf`O1Q5YQ1YfIO1Q1;Q1<faQ1hQ9FQ9GO2O2S9OO1S9Pf8f>fKO7pB212Lp-0p-0p-0Q13Q13Q13Q13Q3AQ1}Q3BQ3CQ13Q7;Q3CQ13Q7EQ3CQ13Q4gQ7NO3O3O3Q3PO2Q7[O3Q1~Q1}O1Q20Q13Q20Q13Q22f4Q7OO4f1Q7\O4Q25Q13O1Q26Q27Q13O1Q28Q29Q29Q2:Q2;Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q2?Q2@Q7{O4Q2CO7Q4nO7Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q3ZQ13Q3TQ7{O3Q2@Q63O4Q2CO7Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q63Q2@Q3VO4Q2CO7Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q58Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q7]Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q7^Q2FQ29O1Q5=O8O8O8O8O8O8Q2LQ2OpB212FpB212GpB212HpB012IpB012JpB012PpB012QpB012KpB012ZpB012wp-0p-0p-0Q13Q13Q13Q13Q14Q15Q19Q1:O1f3O2f4O2Q15Q1hf2f4O2Q1AO2Q9MQ9NQ14Q15Q19Q1:O1f5O2f9O2Q14f;Q15f7Q1_O2O2Q14Q7LQ7`O2pB1000pB1000pB1000pB1000pB1000pB1000pB112IpB112JpB112PpB112QpB112KpB112ZpB112wf0Q15Q16Q1Yf`O1O2Q15Q5YQ1AO2Q15Q9PQ1AO2Q9PQ1Yf`O1Q5YQ1YfIO1f1f8f>fKfPfRO=pB212Lg03LmQ15Q1AQ1YfHO1O2Q1OQ1PQ9EQ1cO3f6O3OAQ1ep-0Q1ffbf`fHQ9DO4Q15Q1hQ73Q9PO2Q1qO2S9QQ9QQ15Q1hQ3bQ1;Q1<fbQ1hQ7rQ2kQ1QQ5[O1fJO2O2O2O1O2Q1tO2Q1vn01121000411122111222112212300Q1ffcfafIQ9OO4Q1eQ1eQ1ep-0f0Q15Q1hQ3;Q1;Q1<fdQ9IO2O1O2Q1qO2S9RQ9RQ15Q1hQ3>Q1;Q1<feQ1hQ2aQ5aO1Q2kQ1QQ5aO1fMO2O2O2O1O2Q1tO2Q1vn01121000411122111222112212300Q1ep-0f1Q5cQ5cQ5fQ1vn01121000410122101222012212300i3>2HRpB113>f0Q12Q9Rp-0Q13Q13Q13Q13Q13Q13Q13Q13Q3AQ1}Q3BQ3CQ13Q4gQ3CQ13Q4hQ3OO3O3Q3PO2Q1|Q1}O1O3Q1~Q1}O1Q20Q13Q20Q13Q20Q13Q20Q13Q6Xf8Q23Q13O1O4f4Q23Q13O1O4f2Q20Q13Q6Vf8Q23Q13O1O4O4f1Q20Q13Q3Rf3Q20Q13Q6Wf8Q23Q13O1O4O4O4Q25Q13O1Q26Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q3ZQ13Q6\Q6YO3Q2@Q3^O4Q2CO7Q2FQ29O1Q26Q27Q13O1Q28Q29Q29Q2:Q2;Q27Q13O1Q28Q29Q29Q2:Q2<Q27Q13O1Q28Q29Q29Q2:Q2=Q13Q2?Q2@Q6YO4Q2CO7Q2DQ27Q13O1Q28Q29Q29Q2:f:O6O7Q2FQ29O1Q6^O8O8Q2LQ2OpB212FpB212GpB212HpB012IpB012JpB012PpB012QpB012RpB012fpB012gpB012hpB012KS9Sp-0Q13Q13Q13Q13Q13Q13Q13Q13Q15Q1hQ1iQ1jQ1mf6O2f5O2f7O2Q6aO2Q14Q15Q19Q1:O1f8O2f9O2Q6dpB1000pB1000pB112IpB112JpB112PpB112QpB112RpB112fpB112gpB112hpB112KS9Tf0Q15Q1;Q1<ffQ1hQ2aQ5dO1Q2kQ1QQ5dO1fNO2O2O2O1S9UQ1AO2Q9UQ1nfNO1Q1YfNO1Q1Yf2O1Q1nf2O1Q5eQ1YfeO1Q1nfeO1f1f6fOfPO=pB212LQ15Q5bQ1tO2epB013>pB0122f0O1S9VQ9VQ12Q13Q15Q1hQ1iQ1jQ1mQ1nfNO1O2Q1YfNO1O2Q9UO2Q1tO2Q9SQ9Tf0Q15Q1;Q1<fhQ1hQ5jQ2kQ1QQ5iO1fPO2O2O2O1S9WQ1AO2Q9WQ1nfPO1Q1YfPO1Q1Yf3O1Q1nf3O1Q1;Q5iO1Q1YfgO1Q1nfgO1f1f8fQfRO=pB212LQ15Q1hQ1iQ1jQ1mQ1nffO1O2Q1YffO1O2Q1;Q7uO1O2Q6oO2epB013>pB0123pB0122f1f0O2Q1vQ1xQ1vepB013>n01120010411126111262112612300f1O1pB2120pB213>i3?3HcbpB213?i3@4HvinpB213@i3A6HchainpB013Ai3B5HrootpB013Bf1f0O2n2011000010121000000i3C3HncpB213Ci3D2HfpB213Di3E3HxwpB013Ei3F2xwpB013Ff1f0O2n2001000010121121000pB2138i3G3H15pB213Gi3H3HchpB213HpB0139Q1OQ1PQ8uQ1cO3Q2dQ2[Q1TQ8pQ2wO2Q16O2O1Q1PQ1PQ1ep-0Q1PQ1ef0Q2xf;O1Q2yf;Q2zO2n0100000020000Q15Q8tQ1qO2S9XQ9XQ15Q1hQ5yQ1;Q49O1O2Q1tO2Q1vn01121000410122101222012212300f0Q3`Q3af0Q1Yf;O1Q1nf;O1Q8rQ1YfRO1Q1nfRO1f<f=O7pB212LQ15Q1hQ1iQ1jQ1mQ1nfQO1O2Q1YfQO1O2Q1;Q3xO1O2Q1iQ1jQ1mQ1nf:O1O2Q1Yf:O1O2O2eS9YQ9Yn0112T01020101pB212TpB0139n0112T01020101f0O1pB2139pB212TpB012Sn0112T01020101f0O1pB212SpB212TpB012On0112T01020101f0O1pB212OpB212Ti3I2s1pB213Ii3J3FhdpB213Ji3K3BhdpB013Ki3L3EhdpB013Lf1f0O2n2001000010121000000pB212Vi3M3HvbpB213MQ1ep-0Q1fQ3IfBO1f@f?Q1gO4Q1rQ1rQ1uQ1vn01121000410122101222012212300epB0129pB012:pB012;pB012<pB012=pB012>pB012?pB012@pB012ApB012BpB012CpB012DpB012EpB0124pB0125pB0126pB0127i3N2IHpB013NpB0128f0O4pB0128o").
Qed.

Lemma if_body_cost :
  forall c s n,
    if_walk_ok c n -> 0 <= f_bits s <= 40 ->
    match if_body c s with
    | BodyOk s' | BodyEob s' | BodyBad s' _ =>
        8 * f_in s - f_bits s + 1 <= 8 * f_in s' - f_bits s'
    | BodyFuel => True
    end.
Proof.
  intros c s n Hwalk Hb. unfold if_body. cbv zeta.
  destruct Hwalk as (Hlb & Hdb & Hlf & Hdf & Hlex & Hdex & Hlt & Hdt
                     & Hup & Hir & Hwn).
  pose proof (if_refill15_cmono c s) as Crf.
  pose proof (if_refill15_bud c s Hb) as (_ & _ & _ & _ & _ & Hrng).
  pose proof (if_refill15_ge15 c s ltac:(lia)) as Hge15.
  destruct Hir as (Hroot & Hchain).
  set (s0 := if_refill15 c s) in *. clearbody s0.
  pose proof (Hroot s0) as Hv0.
  pose proof (Hlb _ Hv0) as Hw0.
  pose proof (if_dolen_cost tbl_fuel c s0
                (Z.land (f_hold s0) (f_lmask c)) n
                Hlb Hdb Hlf Hdf Hlt Hdt
                ltac:(intros _; eexists; reflexivity)
                Hup (conj Hroot Hchain) Hv0 ltac:(lia) ltac:(lia)
                (or_introl Hge15)) as HD.
  destruct (if_dolen tbl_fuel c s0
              (f_lcode c (Z.land (f_hold s0) (f_lmask c))))
    as [s'|s'|s' m|]; cbv iota in HD |- *; try exact I; lia.
Qed.

Lemma if_step_cost :
  forall c s n,
    if_walk_ok c n -> 0 <= f_bits s <= 40 ->
    match if_step c s with
    | IfCont s' | IfStop s' | IfEob s' | IfBad s' _ =>
        8 * f_in s - f_bits s + 1 <= 8 * f_in s' - f_bits s'
    | IfFuel => True
    end.
Proof.
  intros c s n Hwalk Hb. rewrite if_step_unfold.
  pose proof (if_body_cost c s n Hwalk Hb) as HB.
  destruct (if_body c s) as [s1|s1|s1 m|]; cbv beta iota in HB |- *;
    [destruct (if_guard c s1); exact HB | exact HB | exact HB | exact I].
Qed.

Lemma if_loop_cost :
  forall m c s n r,
    if_walk_ok c n -> 0 <= f_bits s <= 40 ->
    if_loop m c s = Some r ->
    match r with
    | IfStop s' | IfEob s' | IfBad s' _ =>
        f_out s' - f_out s
          <= 258 * ((8 * f_in s' - f_bits s') - (8 * f_in s - f_bits s))
    | IfCont _ => True
    | IfFuel => True
    end.
Proof.
  induction m as [|m IH]; intros c s n r Hwalk Hb H;
    [cbn [if_loop] in H; discriminate|].
  rewrite if_loop_S in H.
  pose proof (if_step_cost c s n Hwalk Hb) as HS.
  pose proof (if_step_bud c s n Hwalk Hb) as HT.
  destruct (if_step c s) as [s1|s1|s1|s1 m1|] eqn:ES.
  - destruct HT as (T1 & T2 & T3 & T4 & T5).
    pose proof (IH c s1 n r Hwalk T3 H) as HR.
    destruct r as [s'|s'|s'|s' m2|]; try exact I; lia.
  - injection H as H; subst r. cbv beta iota.
    destruct HT as (T1 & T2 & T3 & T4 & T5). lia.
  - injection H as H; subst r. cbv beta iota.
    destruct HT as (T1 & T2 & T3 & T4 & T5). lia.
  - injection H as H; subst r. cbv beta iota.
    destruct HT as (T1 & T2 & T3 & T4 & T5). lia.
  - injection H as H; subst r. cbv beta iota. exact I.
Qed.

Lemma if_model_cost :
  forall a,
    if_wf_lax a -> if_wf_tbl a ->
    a_avail_in a <= 4294967290 -> a_avail_out a <= 4294967295 ->
    match if_model a with
    | None => True
    | Some y =>
        y_out y - a_next_out a
          <= 258 * ((8 * a_avail_in a + a_bits a)
                    - (8 * y_avail_in y + y_bits y))
        /\ a_next_out a <= y_out y
        /\ y_out y + y_avail_out y = a_next_out a + a_avail_out a
    end.
Proof.
  ltac2:(KReplay.run1 (kr_t_GtDecCost ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g03MGg03NkS10f0O1g03POf1O1g00@^S11g03R3S12f2O1g00PVS13g00Z4S14g00ZYS15Q14Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15g00Q4S16O1O1S17O1S18O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S19O1O1O1O1S1:O2Q11g03SYS1;f3O1Q13Q15Q15Q15Q19O1O1O1O1S1<O2g03U@f4f3f2O3g02P4S1=g00GQS1>Q1>g03VhS1?g03XMS1@f5O1f0O2i201npB0120O2Q1=Q1>Q1>Q1?Q1@f6O1f0O2pB0120g03YoS1Ag03ZQS1Bp-0g03\4S1Cf6O1g00UBS1DQ11g00XZS1Eg03]XS1Ff0O1g03_9S1Gf7O1O2g01YES1HQ13Q14Q15Q14Q14Q14Q14Q14Q14Q16O1O1S1IO1S1JO1S1KO1O1S1LO1O1S1MO1S1NQ1Eg00Y7S1OQ1HQ13Q1JO1S1PQ12f7O1O2g03`_S1Qf7O1O2Q1OQ1HQ1Pg03bAS1Rf0O1O2g03cgS1Sf0O1O2S1TO2O2O2Q1DQ11Q1Gf7O1Q1Ff0O1O2g004]S1UQ1>Q1OQ1Ff0O1g03eIS1Vf0O1O2S1WQ1OQ1Gf7O1Q1;f7O1O2O3O2O2g00`lS1Xi211xi221yn10112100021112200f0Q1>Q1?Q1@f8O1f0O2f8Q10f9O1Q1DQ11Q13Q14Q15Q16O1O1S1YO1S1ZQ12f:O1O2Q1DQ11Q1NQ1;f:O1O2Q1DQ1DQ11g00A:S1[Q1Qf:O1O2Q11Q1Qf:O1Q13Q14Q14Q14Q15Q14Q16O1O1S1\O1S1]O1O1O1S1^O2O2Q1DQ1DQ11Q13Q16O1g03g0S1_f:O1O2Q11Q1_f:O1Q13Q18O1S1`O2O2Q1DQ1DQ11Q13Q16O1g03hUS1af:O1O2Q11Q1af:O1Q1`O2O2Q1DQ1UQ1>g03j;S1bf:O1Q13Q16O1O3Q1DQ1DQ11Q1[g03k]S1cf:O1O2Q11Q1cf:O1g03m@S1df:O1O2O2Q1DQ1DQ11Q1[g03ncS1ef:O1O2Q11Q1ef:O1Q1df:O1O2O2Q1DQ1>Q1DQ11Q1[g040FS1ff;f0O2S1gO2g010^S1hQ1gQ13Q14Q14Q1LO1S1iO1S1jO1S1kO2O2i231ipB1123Q1DQ1>Q1DQ11Q1[g041iS1lf;f0O2S1mO2Q1hQ1mQ1kO2O2pB1123Q1Dg02KES1nQ1@f:O1O1Q1Dg02M0S1oQ1@f:O1O1g043MS1pQ1@f:O1O1O2O2O2O2O2O2O2O2O2O2O2Q1AQ1Bp-0Q1Cf;O1Q1DQ11Q1EQ1Ff0O1Q1Gf<O1O2Q1HQ1NQ1EQ1OQ1HQ1PQ12f<O1O2Q1Qf<O1O2Q1TO2O2O2Q1DQ11Q1Gf<O1Q1Ff0O1O2Q1UQ1>Q1WQ1OQ1Gf<O1Q1;f<O1O2O3O2O2Q1Xn10112100021112200f0Q11Q1ZQ12f<O1O2Q1DQ11Q1NQ1;f=O1O2Q1DQ1DQ11Q1[Q1Qf=O1O2Q11Q1Qf=O1Q1^O2O2Q1DQ1DQ11Q13Q16O1Q1_f=O1O2Q11Q1_f=O1Q1`O2O2Q1DQ1DQ11Q13Q16O1Q1af=O1O2Q11Q1af=O1Q1`O2O2Q1DQ1UQ1>Q1bf=O1Q13Q16O1O3Q1DQ1DQ11Q1[Q1cf=O1O2Q11Q1cf=O1Q1df=O1O2O2Q1DQ1DQ11Q1[Q1ef=O1O2Q11Q1ef=O1Q1df=O1O2O2Q1DQ1>Q1DQ11Q1[Q1ff>f0O2S1qO2Q1hQ1qQ1kO2O2pB1123Q1DQ1>Q1DQ11Q1[Q1lf>f0O2S1rO2Q1hQ1rQ1kO2O2pB1123Q1DQ1nQ1@f=O1O1Q1DQ1oQ1@f=O1O1Q1pQ1@f=O1O1O2O2O2O2O2O2O2O2O2O2O2Q1DQ11Q1NQ1;f>O1O2Q1DQ1DQ11Q1[Q1Qf>O1O2Q11Q1Qf>O1Q1^O2O2Q1DQ1DQ11Q13Q16O1Q1_f>O1O2Q11Q1_f>O1Q1`O2O2Q1DQ1DQ11Q13Q16O1Q1af>O1O2Q11Q1af>O1Q1`O2O2Q1DQ1UQ1>Q1bf>O1Q13Q16O1O3Q1DQ1DQ11Q1[Q1cf>O1O2Q11Q1cf>O1Q1df>O1O2O2Q1DQ1DQ11Q1[Q1ef>O1O2Q11Q1ef>O1Q1df>O1O2O2Q1DQ1>Q1DQ11Q1[Q1ff?f0O2S1sO2Q1hQ1sQ1kO2O2pB1123Q1DQ1>Q1DQ11Q1[Q1lf?f0O2S1tO2Q1hQ1tQ1kO2O2pB1123Q1DQ1nQ1@f>O1O1Q1DQ1oQ1@f>O1O1Q1pQ1@f>O1O1O2O2O2O2O2O2O2O2O2O2Q1AQ1Bp-0Q1Cf?O1Q1DQ11Q1EQ1Ff0O1Q1Gf@O1O2Q1HQ1NQ1EQ1OQ1HQ1PQ12f@O1O2Q1Qf@O1O2Q1TO2O2O2Q1DQ11Q1Gf@O1Q1Ff0O1O2Q1UQ1>Q1WQ1OQ1Gf@O1Q1;f@O1O2O3O2O2Q1Xn10112100021112200f0Q11Q1NQ1;f@O1O2Q1DQ1DQ11Q1[Q1QfAO1O2Q11Q1QfAO1Q1^O2O2Q1DQ1DQ11Q13Q16O1Q1_fAO1O2Q11Q1_fAO1Q1`O2O2Q1DQ1DQ11Q13Q16O1Q1afAO1O2Q11Q1afAO1Q1`O2O2Q1DQ1UQ1>Q1bfAO1Q13Q16O1O3Q1DQ1DQ11Q1[Q1cfAO1O2Q11Q1cfAO1Q1dfAO1O2O2Q1DQ1DQ11Q1[Q1efAO1O2Q11Q1efAO1Q1dfAO1O2O2Q1DQ1>Q1DQ11Q1[Q1ffBf0O2S1uO2Q1hQ1uQ1kO2O2pB1123Q1DQ1>Q1DQ11Q1[Q1lfBf0O2S1vO2Q1hQ1vQ1kO2O2pB1123Q1DQ1nQ1@fAO1O1Q1DQ1oQ1@fAO1O1Q1pQ1@fAO1O1O2O2O2O2O2O2O2O2O2O2Q1DQ1DQ11Q1[Q1QfBO1O2Q11Q1QfBO1Q1^O2O2Q1DQ1DQ11Q13Q16O1Q1_fBO1O2Q11Q1_fBO1Q1`O2O2Q1DQ1DQ11Q13Q16O1Q1afBO1O2Q11Q1afBO1Q1`O2O2Q1DQ1UQ1>Q1bfBO1Q13Q16O1O3Q1DQ1DQ11Q1[Q1cfBO1O2Q11Q1cfBO1Q1dfBO1O2O2Q1DQ1DQ11Q1[Q1efBO1O2Q11Q1efBO1Q1dfBO1O2O2Q1DQ1>Q1DQ11Q1[Q1ffCf0O2S1wO2Q1hQ1wQ1kO2O2pB1123Q1DQ1>Q1DQ11Q1[Q1lfCf0O2S1xO2Q1hQ1xQ1kO2O2pB1123Q1DQ1nQ1@fBO1O1Q1DQ1oQ1@fBO1O1Q1pQ1@fBO1O1O2O2O2O2O2O2O2O2O2Q1AQ1Bp-0Q1CfCO1Q1DQ11Q1EQ1Ff0O1Q1GfDO1O2Q1HQ1NQ1EQ1OQ1HQ1PQ12fDO1O2Q1QfDO1O2Q1TO2O2O2Q1DQ11Q1GfDO1Q1Ff0O1O2Q1UQ1>Q1WQ1OQ1GfDO1Q1;fDO1O2O3O2O2Q1Xn10112100021112200f0Q1DQ11Q1[Q1QfDO1O2Q11Q1QfDO1Q1^O2O2Q1DQ1DQ11Q13Q16O1Q1_fEO1O2Q11Q1_fEO1Q1`O2O2Q1DQ1DQ11Q13Q16O1Q1afEO1O2Q11Q1afEO1Q1`O2O2Q1DQ1UQ1>Q1bfEO1Q13Q16O1O3Q1DQ1DQ11Q1[Q1cfEO1O2Q11Q1cfEO1Q1dfEO1O2O2Q1DQ1DQ11Q1[Q1efEO1O2Q11Q1efEO1Q1dfEO1O2O2Q1DQ1>Q1DQ11Q1[Q1ffFf0O2S1yO2Q1hQ1yQ1kO2O2pB1123Q1DQ1>Q1DQ11Q1[Q1lfFf0O2S1zO2Q1hQ1zQ1kO2O2pB1123Q1DQ1nQ1@fEO1O1Q1DQ1oQ1@fEO1O1Q1pQ1@fEO1O1O2O2O2O2O2O2O2O2O2g045:Q1@fFO1f>f=O3g046fQ1@fFO1O1g048Jg04:2S1{Q1Eg04:RS1|Q1@fGO1O1g04<3S1}g04=TS1~fGO1O1O2S20O1S21Q1@fGO1Q1~fGO1f0g04?6Q11Q20g04?aS22Q21O1S23O2Q11Q20g03@ZS24Q1[Q20O2S25O2g04@AQ1>Q1>Q11Q1>f0pB0121Q11Q1>Q1>g04@fQ11f1f0O2O1pB0122pB0121Q20Q20g00R7S26Q1>Q20O2S27Q23Q25g04ADS28g02:kS29Q1>Q1>Q1>Q22Q22Q1>f0pB0121Q1>f0pB0121Q29Q26Q1>Q22f0O1O2pB0121Q21Q25Q28Q1>Q29Q1>Q1>Q1{Q1>f0pB0121Q22Q1>Q24Q1[f0O2pB0121g04AiQ20Q20Q27O<O<O<g04BVQ1[Q20O2g004CS2:Q1DQ1hQ1[Q20O2Q1UQ1>Q25Q20O3O2Q1DQ11Q20Q1[O2Q1UQ1>Q25Q1[O3O2O2Q24Q1[Q1EQ1|Q1@fHO1O1Q1}Q1~fHO1O1O2S2;O2Q1>p-0Q1>Q1>Q1>g01^HS2<g00f4S2=g01`\S2>g01aHS2?Q1>g01_TS2@Q1>g01b1S2AQ2Ag01`=S2BO1O1S2CO2S2DQ2?Q1>g034aS2EQ1>g035JS2FQ1>g035kS2GQ16O1O2S2HQ2@Q1>Q2AQ2BO1O2S2IO3Q2@Q1>Q2BO2S2JO3S2KO3g01bPS2LO2Q2<Q2=Q2>Q2KQ2LO2g00eTS2MQ2=O1O3S2NO3g00f`S2OQ2=O1g014HS2PQ1>g011ZS2QQ1>f2O2S2Rf1Q2QQ1>f3O2S2SO4S2Tg00g^S2UQ1>O1g0128S2Vg00h`S2WQ1>O1g00iKS2Xg00ijS2YQ2Yg00jJS2Zg04C8Q2WQ1>O1Q2XQ2YQ2YQ2Zg014fS2[Q2WQ1>O1Q2XQ2YQ2YQ2Zg015JS2\Q2WQ1>O1Q2XQ2YQ2YQ2Zf5O6g00h<S2]Q2WQ1>O1Q2XQ2YQ2YQ2Zg00jjS2^Q1>g013CS2_Q1>Q15Q16O1O2S2`g01c<S2ag01]eS2bQ1>Q2_Q1>Q16O2S2cQ2_Q1>Q14Q16O1O2S2dO3S2eO4g00l_S2fO7O7Q2[Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2eg012\S2gg00kUS2hQ1>Q1[O2S2iO4Q2fO7Q2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2`Q2aQ2iO4Q2fO7O7O7g013fS2jQ2YO1Q2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2eQ2gQ2`O4Q2fO7O8g00m?Q2WQ1>O1Q2ZO2S2kg00maf0f2Q26g00nSS2lg00o3S2mO2Q1UQ2lg00oSf0f2O2Q2mO3dg010?Q1>Q1[f1O3O4S2ni244__ffpB2124i258__varmappB2125i265__witpB2126i274__x1pB0127i284__x2pB0128i294__x3pB0129i2:4__p1pB012:p-0Q1>Q1>Q1>Q2:Q1Df3Q1UQ1>f2Q1Ef0f1O2S2oO3O2Q1DQ11Q2oQ1[O2Q1UQ1>f2Q1[O3O2O2Q11Q1Ef1f2O2S2pf3O2pB1000pB1127pB1128pB1129pB112:f0Q1hQ1[Q1EQ1|Q1@fJO1O1S2qQ1}Q1~fJO1O1S2rO2O2f1Q2rQ2qf2O5i2;7__arithpB212;i2<4z259pB212<i2=4H259pB212=O4O5Q1=g04C\S2sQ2sQ1DQ1UQ1AQ2sO1g04E@S2tQ2AQ1{Q2;O1O1Q1@fHO1Q1~fHO1O3g04FcS2uQ2sf0O2S2vO3g04GES2wf0O1O2i2>1rpB012>O2Q1=Q2sQ2sQ1DQ1UQ1AQ2sO1Q2tQ2AQ1{Q1EQ1|Q1@fIO1O1Q1}Q1~fIO1O1O2O1O1Q1@fIO1Q1~fIO1O3Q2vO3Q2wf0O1O2pB012>Q1AQ1Bp-0Q1CfIO1Q1DQ11Q1EQ1Ff0O1Q1GfJO1O2Q1HQ1NQ1EQ1OQ1HQ1PQ12fJO1O2Q1QfJO1O2Q1TO2O2O2Q1DQ11Q1GfJO1Q1Ff0O1O2Q1UQ1>Q1WQ1OQ1GfJO1Q1;fJO1O2O3O2O2Q1Xn10112100021112200f0Q2sQ1DQ1UQ1AQ2sO1Q2tQ2AQ1{Q1EQ1|Q1@fKO1O1Q1}Q1~fKO1O1O2O1O1Q1@fKO1Q1~fKO1O3Q2vO3Q2wf0O1O2Q1DQ1UQ1AQ2sO1Q2tQ2AQ1{Q1EQ1|Q1@fLO1O1Q1}Q1~fLO1O1O2O1O1Q1@fLO1Q1~fLO1O3Q2uQ2sf1O2O3Q2wf1O1Q1AQ1Bp-0Q1CfMO1Q1DQ11Q1EQ1Ff0O1Q1GfNO1O2Q1HQ1NQ1EQ1OQ1HQ1PQ12fNO1O2Q1QfNO1O2Q1TO2O2O2Q1DQ11Q1GfNO1Q1Ff0O1O2Q1UQ1>Q1WQ1OQ1GfNO1Q1;fNO1O2O3O2O2Q1Xn10112100021112200f0Q1UQ1AQ2sO1Q2tQ2AQ1{Q1EQ1|Q1@fNO1O1Q1}Q1~fNO1O1O2O1O1Q1@fNO1Q1~fNO1O3Q2uQ2sf3O2O3Q2wf4O1Q1>Q2MQ2=O1Q2OQ2=O1Q2QQ1>f1O2S2xQ2UQ1>O1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2[Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2iQ2gQ2cO4Q2fO7S2yQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2cQ2gQ2hQ1>Q1^O2S2zO4Q2fO7S2{O7S2|Q2jQ2YO1Q2|O8Q2kQ2npB2124pB2125pB2126pB0127Q1>Q1DQ11Q1[f0O2S2}Q11f0Q1^O2S2~O2Q1DQ11Q1[f1O2S30Q11f1Q1^O2O2pB1000pB1127f0Q1QfQO1f<O2pB212;Q1DQ11Q1[g02SmS31Q1~fPO1O1S32O2Q11Q32Q1^O2O2S33eQ33Q1>Q1>Q2MQ2=O1Q2OQ2=O1Q2PQ1>Q2Rf1g00g@S34Q1>O1O4S35Q2UQ1>O1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2hQ1>Q1ZO2Q2gQ2dO4Q2fO7Q2jQ2YO1Q2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2cg00l8S36g01\_S37Q1>Q2cQ2bQ1>Q2dQ2hQ1>Q13Q1\O1S38O2S39O3O3O4Q2fO7O8Q2kQ2npB2124pB2125pB2126pB0127pB0128Q1>Q1>Q11Q1Zf1O2Q1hf1Q1Of1Q1Ef2Q38O2O2O2pB1000pB1127pB1128f0Q12fRO1g04HiS3:fRO1fEO3pB212;Q1hg02Y7S3;Q1~fQO1O1g04JNS3<Q1@fQO1O1O2S3=eQ3=Q1>Q1>Q2MQ2=O1Q2OQ2=O1Q35Q2UQ1>O1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2hQ1>Q1NO2S3>Q2gQ2dO4Q2fO7Q2jQ2YO1Q2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2cQ36Q37Q1>Q2cQ2bQ1>Q2dQ2hQ1>Q13Q15Q1iO1O1S3?O2S3@O3O3O4Q2fO7O8Q2kQ2npB2124pB2125pB2126pB0127pB0128Q1>Q1>Q11Q1Nf1O2Q1hf1Q1Of1Q1Ef2Q3?O2O2O2pB1000pB1127pB1128f0Q1;fSO1Q1GfSO1fBO3pB212;Q1hQ1}Q1~fRO1O1Q1|Q1@fRO1O1O2S3AeQ3Ag04L0Q2AQ1{Q1EQ1|Q1@fSO1O1Q1}Q1~fSO1O1O2O1O1Q1@fSO1Q1~fSO1fKf8fJf2f1f0f4O:Q2sp-0f8g00`OS3BQ1DQ11g02\=S3CQ1@fTO1f0O2Q1EQ3CQ1@fTO1Q1~fTO1O2Q13Q16O1O2O2Q1DQ11Q1EQ1HQ1PQ3;f0O1O2Q31f0O1O2S3DQ1OQ1HQ1PQ3<Q1@fTO1O1O2Q1^O2O2Q1DQ1DQ11Q1[Q31f0O1O2Q11Q31f0O1Q1^O2O2S3EQ1DQ11Q3;Q1~fTO1O1Q3;f0O1O2Q1DQ11Q1}Q1~fTO1O1S3FQ1}f0O1O2Q11Q1}f0O1Q1OQ1|Q1@fTO1O1S3GQ3?O2O2O2O2O2O2O2S3HQ3HQ1DQ11Q3CQ1@fUO1f1O2Q1EQ3CQ1@fUO1Q1~fUO1O2Q13Q16O1O2O2Q1DQ11Q1EQ1HQ1PQ3;f1O1O2Q31f1O1O2S3IQ1OQ1HQ1PQ3<Q1@fUO1O1S3JO2Q1^O2O2Q1DQ1DQ11Q1[Q31f1O1O2Q11Q31f1O1Q1^O2O2S3KQ1DQ11Q3;Q1~fUO1O1S3LQ3;f1O1O2Q1DQ11Q1}Q1~fUO1O1S3MQ1}f1O1O2Q11Q1}f1O1Q1OQ1|Q1@fUO1O1Q3?O2O2O2O2O2O2O2Q3Bi2?2s0i2@2s'i2A2m0n0112>00051012?1112@1112@2112@12A00g04MVQ2AQ1{Q1EQ3GQ3FO2O1O1Q1@fTO1Q1~fTO1fLf9fKf3f5O8Q2sp-0f9Q1XQ11Q1EQ1}f0O1Q3MO2Q1HQ1NQ1EQ3DQ1EQ1HQ1PQ3LO2Q31Q1~fUO1O1O2O2O2O2S3NQ3NQ11Q1EQ1}f1O1Q1}Q1~fVO1O1O2Q1HQ1NQ1EQ3IQ1EQ1HQ1PQ3;Q1~fVO1O1O2Q31Q1~fVO1O1O2O2O2O2Q1Xn0112>00051012?1112@1112@2112@12A00Q26Q1>Q1OQ3:fUO1Q1EQ12fUO1Q38O2O2S3OO2Q1UQ1>Q3JQ3OO3Q26Q1>Q1OQ1GfVO1Q1EQ1;fVO1Q3?O2O2S3PO2Q1UQ1>Q1|Q1@fVO1O1Q3PO3Q26Q1>Q3:fWO1O2Q1UQ1>Q3;Q1~fWO1O1Q3:fWO1O3Q26Q1>Q1GfXO1O2Q1UQ1>Q1}Q1~fXO1O1Q1GfXO1O3Q26Q1>Q1QfYO1O2Q1UQ1>Q31Q1~fYO1O1Q1QfYO1O3g00QYS3QQ1AQ2sO1Q2uQ2sf?O2Q1AQ2sO1Q1AQ1Bp-0Q1AQ2sQ1AQ1BO1f0Q2sQ1AQ1BO1f0Q2jQ1BO1Q2uQ1Bg04NnS3RQ1@f]O1f0g04PSS3SO3O2Q2uQ1BQ3RQ1@f]O1f0g04R7S3TO3O2Q2uQ1BQ3RQ1@f^O1f1g04S[S3Uf0O1O3O2Q2jQ1BO1i2B1mn0112300051012?1012@1012@2012@12B00Q2jQ1BO1n10112100021012300Q1DQ11Q1EQ1Ff0O1Q1Gf\O1O2Q1HQ1NQ1EQ1OQ1HQ1PQ12f\O1O2Q1Qf\O1O2Q1TO2O2O2Q1DQ11Q1Gf\O1Q1Ff0O1O2Q1UQ1>Q1WQ1OQ1Gf\O1Q1;f\O1O2O3O2O2Q1Xn10112100021112200i2C1opB012CQ2sQ1UQ1AQ2sO1Q2tQ2AQ1{Q1EQ1|Q1@f[O1O1Q1}Q1~f[O1O1O2O1O1Q1@f[O1Q1~f[O1O3Q2vO3Q2wf1O1Q2sp-0f2Q3BQ1DQ11Q3CQ1@f^O1f0O2Q1EQ3CQ1@f^O1Q1~f^O1O2Q13Q16O1O2S3VO2Q1DQ11Q3DQ1OQ1HQ1PQ3<Q1@f^O1O1O2Q1^O2S3WO2Q1DQ3EQ1DQ11Q3;Q1~f^O1O1S3XQ3;f0O1O2Q1DQ11Q1}Q1~f^O1O1S3YQ1}f0O1O2Q11Q1}f0O1Q1OQ1|Q1@f^O1O1S3ZQ3?O2S3[O2O2O2O2O2O2S3\Q3\Q1DQ11Q3CQ1@f_O1f1O2Q1EQ3CQ1@f_O1Q1~f_O1O2Q13Q16O1O2O2Q1DQ11Q3IQ1OQ1HQ1PQ3<Q1@f_O1O1O2Q1^O2O2Q1DQ3KQ1DQ11Q3;Q1~f_O1O1S3]Q3;f1O1O2Q1DQ11Q1}Q1~f_O1O1S3^Q1}f1O1O2Q11Q1}f1O1Q1OQ1|Q1@f_O1O1Q3?O2O2O2O2O2O2O2Q3Bn0112>00051012?1112@1112@2112@12A00Q2sp-0f3Q1XQ11Q1EQ1}f0O1Q3^O2Q1HQ1NQ1EQ3DQ1EQ1HQ1PQ3]O2Q31Q1~f_O1O1O2S3_O2O2O2S3`Q3`Q11Q1EQ1}f1O1Q1}Q1~f`O1O1S3aO2Q1HQ1NQ1EQ3IQ1EQ1HQ1PQ3;Q1~f`O1O1S3bO2Q31Q1~f`O1O1O2O2O2O2Q1Xn0112>00051012?1112@1112@2112@12A00Q1AQ1Bp-0Q2sQ1AQ1BO1f4Q2jQ1BO1Q2uQ1BQ3RQ1@f`O1f0Q3SO3O2Q2uQ1BQ3RQ1@f`O1f0Q3TO3O2Q2uQ1BQ3RQ1@faO1f1Q3Uf0O1O3O2Q2jQ1BO1n0112300051012?1012@1012@2012@12B00Q1DQ11Q1EQ1Ff0O1Q1Gf`O1O2Q1HQ1NQ1EQ1OQ1HQ1PQ12f`O1O2Q1Qf`O1O2S3cQ1TO2O2O2Q1DQ11Q1Gf`O1Q1Ff0O1O2Q1UQ1>Q1WQ1OQ1Gf`O1Q1;f`O1O2S3dO3O2O2Q1Xn10112100021112200i2D2HKpB112Di2E2HLpB112Ei2F2HdpB112Fi2G3HeqpB112Gf?g02=NS3eQ1UQ1AQ2sO1Q2tQ2AQ1{Q1EQ1|Q1@f\O1O1Q1}Q1~f\O1O1O2O1O1Q1@f\O1Q1~f\O1O3S3fQ2uQ2sg04U?S3gf0O1O2O3Q2wQ3gf1O1O1Q3BQ1Xg00aHQ1XepB012DpB012ES3hpB012FpB012GpB012@f0O1Q3eQ1UQ1AQ2sO1Q3fQ2uQ2sg04VcS3if0O1O2O3Q2wQ3if1O1O1Q1DQ11Q3CQ1@f^O1f2O2Q3VO2Q1DQ11Q1EQ1HQ1PQ3;f2O1O2Q31f2O1O2Q3WO2Q1DQ1DQ11Q1[Q31f2O1O2Q11Q31f2O1Q1^O2O2Q1DQ11Q3XQ3;f2O1O2Q1DQ11Q3YQ1}f2O1O2Q11Q1}f2O1Q3[O2O2O2O2O2O2S3jQ11Q1EQ1}f3O1Q3^O2Q1HQ1NQ1EQ1EQ1HQ1PQ3;f3O1O2Q31f3O1O2S3kQ3_O2O2O2S3lQ1DQ11Q3CQ1@f`O1f4O2Q1EQ3CQ1@f`O1Q1~f`O1O2Q13Q16O1O2S3mO2S3nQ1DQ11Q1EQ1HQ1PQ3;f4O1O2Q31f4O1O2S3oQ1OQ1HQ1PQ3<Q1@f`O1O1O2Q1^O2S3pO2Q1DQ1DQ11Q1[Q31f4O1O2Q11Q31f4O1Q1^O2O2Q1DQ11Q3bQ3;f4O1O2Q1DQ11Q3aQ1}f4O1O2Q11Q1}f4O1Q1OQ1|Q1@f`O1O1Q3?O2S3qO2O2O2O2O2S3rQ1DQ11Q1EQ1FQ3RQ1@faO1f5Q3SO3S3sO1S3tQ1GfaO1O2Q1HQ1NQ1EQ1OQ1HQ1PQ12faO1O2Q1QfaO1O2S3uQ1OQ1HQ1PQ1RQ3sO1O2Q1SQ3sO1O2O2O2O2Q1DQ11Q1GfaO1Q3tO2Q1UQ1>Q1OQ3tQ1VQ3sO1O2Q1OQ1GfaO1Q1;faO1O2S3vO3O2O2f1Q11Q3CQ1@fbO1f6O2Q1EQ3CQ1@fbO1Q1~fbO1O2Q13Q16O1O2S3wO2S3xQ1DQ11Q1EQ1HQ1PQ3;f7O1O2Q31f7O1O2Q1OQ1HQ1PQ3<Q1@fcO1O1O2Q1^O2O2Q1DQ1DQ11Q1[Q31f7O1O2Q11Q31f7O1Q1^O2O2Q1DQ11Q3;Q1~fcO1O1Q3;f7O1O2Q1DQ11Q1}Q1~fcO1O1Q1}f7O1O2Q11Q1}f7O1Q1OQ1|Q1@fcO1O1Q3?O2O2O2O2O2O2S3yQ1DQ11Q1EQ1HQ1PQ3;f8O1O2Q31f8O1O2S3zQ1OQ1HQ1PQ3<Q1@fdO1O1O2Q1^O2O2S3{Q1DQ1DQ11Q1[Q31f8O1O2Q11Q31f8O1Q1^O2O2S3|Q1DQ11Q3;Q1~fdO1O1Q3;f8O1O2Q1DQ11Q1}Q1~fdO1O1Q1}f8O1O2Q11Q1}f8O1Q1OQ1|Q1@fdO1O1Q3?O2O2O2O2O2S3}Q1DQ11Q1EQ1FQ3RQ1@feO1f9Q3SO3S3~O1S40Q1GfeO1O2Q1HQ1NQ1EQ1OQ1HQ1PQ12feO1O2Q1QfeO1O2S41Q1OQ1HQ1PQ1RQ3~O1O2Q1SQ3~O1O2O2O2O2Q1DQ11Q1GfeO1Q40O2Q1UQ1>Q1OQ40Q1VQ3~O1O2Q1OQ1GfeO1Q1;feO1O2S42O3O2O2f0Q11Q1EQ1HQ1PQ3;f:O1O2Q31f:O1O2Q1OQ1HQ1PQ3<Q1@ffO1O1O2Q1^O2S43O2S44Q1DQ1DQ11Q1[Q31f;O1O2Q11Q31f;O1Q1^O2O2Q1DQ11Q3;Q1~fgO1O1Q3;f;O1O2Q1DQ11Q1}Q1~fgO1O1Q1}f;O1O2Q11Q1}f;O1Q1OQ1|Q1@fgO1O1Q3?O2O2O2O2O2S45Q1DQ1DQ11Q1[Q31f<O1O2Q11Q31f<O1Q1^O2O2S46Q1DQ11Q3;Q1~fhO1O1Q3;f<O1O2Q1DQ11Q1}Q1~fhO1O1Q1}f<O1O2Q11Q1}f<O1Q1OQ1|Q1@fhO1O1Q3?O2O2O2O2S47Q1DQ11Q1EQ1FQ3RQ1@fiO1f=Q3SO3S48O1S49Q1GfiO1O2Q1HQ1NQ1EQ1OQ1HQ1PQ12fiO1O2Q1QfiO1O2S4:Q1OQ1HQ1PQ1RQ48O1O2Q1SQ48O1O2O2O2O2Q1DQ11Q1GfiO1Q49O2Q1UQ1>Q1OQ49Q1VQ48O1O2Q1OQ1GfiO1Q1;fiO1O2S4;O3O2O2f0Q1DQ11Q1[Q31f>O1O2Q11Q31f>O1Q1^O2O2S4<Q1DQ11Q3;Q1~fkO1O1Q3;f?O1O2Q1DQ11Q1}Q1~fkO1O1Q1}f?O1O2Q11Q1}f?O1Q1OQ1|Q1@fkO1O1Q3?O2O2O2O2S4=Q1DQ11Q3;Q1~flO1O1Q3;f@O1O2S4>Q1DQ11Q1}Q1~flO1O1Q1}f@O1O2Q11Q1}f@O1Q1OQ1|Q1@flO1O1Q3?O2O2O2S4?Q1DQ11Q1EQ1FQ3RQ1@fmO1fAQ3SO3S4@O1S4AQ1GfmO1O2Q1HQ1NQ1EQ1OQ1HQ1PQ12fmO1O2Q1QfmO1O2S4BQ1OQ1HQ1PQ1RQ4@O1O2Q1SQ4@O1O2O2O2O2Q1DQ11Q1GfmO1Q4AO2Q1UQ1>Q1OQ4AQ1VQ4@O1O2Q1OQ1GfmO1Q1;fmO1O2S4CO3O2O2f0Q11Q3;Q1~fnO1O1S4DQ3;fBO1O2S4EQ1DQ11Q1}Q1~foO1O1Q1}fCO1O2Q11Q1}fCO1Q1OQ1|Q1@foO1O1Q3?O2O2O2S4FQ1DQ11Q1}Q1~fpO1O1Q1}fDO1O2S4GQ11Q1}fDO1Q1OQ1|Q1@fpO1O1Q3?O2O2S4HQ1DQ11Q1EQ1FQ3RQ1@fqO1fEQ3SO3S4IO1S4JQ1GfqO1O2Q1HQ1NQ1EQ1OQ1HQ1PQ12fqO1O2Q1QfqO1O2S4KQ1OQ1HQ1PQ1RQ4IO1O2Q1SQ4IO1O2O2O2O2Q1DQ11Q1GfqO1Q4JO2Q1UQ1>Q1OQ4JQ1VQ4IO1O2Q1OQ1GfqO1Q1;fqO1O2S4LO3O2O2f0Q11Q1}Q1~frO1O1S4MQ1}fFO1O2S4NQ11Q1}fGO1Q1OQ1|Q1@fsO1O1Q3?O2O2S4Og04XGS4PQ31fHO1Q13Q15Q16O1O1S4QO2S4RQ1>Q3QQ1>g04XgS4SQ31fIO1g00dPQ13Q14Q16O1O1S4TQ4QO2S4UO2Q1>Q1UQ1>f0Q4SQ31fJO1Q1PO2S4VO3S4Wi2H1zpB012HQ26Q1>Q4SQ31fIO1Q1PO2S4XO2Q4PQ31fIO1Q4QO2S4Yg04YDS4ZQ31fIO1Q4QQ26Q1>Q4YO2Q1UQ1>f0Q4YO3S4[eQ4[Q2MQ2=O1Q2OQ2=O1Q34Q1>O1Q2UQ1>O1Q2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2iQ2gQ2hQ1>Q4QO2O4Q2fO7Q2kQ2npB2124pB2125pB2126Q11Q1[Q4QO2S4\f0pB212;S4]i2I5heq_lpB212IO3O6Q1UQ1>f0Q4XO3S4^eQ4^Q3QQ1>Q4VQ1>Q1DQ2}Q11f0Q38O2O2i2J1lpB012JS4_g00_XS4`Q11Q1[Q4VO2Q11Q4VQ38O2g04YmS4aQ31fJO1Q1PQ26Q1>Q4PQ31fJO1Q4QO2S4bO2S4cQ1UQ1>f1Q4bO3S4deS4eQ4dp-0Q1>Q2MQ2=O1Q2OQ2=O1Q2xQ2UQ1>O1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2[Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2yQ2\Q2WQ1>O1Q2XQ2YQ2YQ2Zf3O6S4fO7Q2jQ2YO1Q2yO8Q2kQ2npB2124pB2125pB2126pB0127pB012:S4gp-0Q1>Q1DQ2}f1O2Q30pB1000pB1127pB112:S4hf0Q11Q31fLO1Q1^O2Q31fLO1f=O3pB212;pB212IQ4eQ4dQ2MQ2=O1Q2OQ2=O1Q34Q1>O1Q2UQ1>O1Q2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2iQ36Q2hQ1>Q1PO2S4iO4Q2fO7Q2kQ2npB2124pB2125pB2126Q1hQ1[Q1PO2f0pB212;S4jpB212IS4kO4g04ZNS4lQ31fJO1Q1PQ38Q4kQ4eQ4dp-0Q1>Q2MQ2=O1Q2OQ2=O1Q2xQ2UQ1>O1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2[Q2WQ1>O1Q2XQ2YQ2YQ2ZQ4fQ2{O7Q2jQ2YO1Q2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2cQ2gg01]BS4mQ1>Q4iQ39O3O4Q2fO7O8Q2kQ2npB2124pB2125pB2126pB0127pB012:S4np-0Q1>Q1Df1Q2~O2Q11f1Q1HQ1PQ38O2O2pB1000pB1127pB112:S4of0Q11Q1[Q31fLO1O2Q31fLO1f=O3pB212;pB212IO5O4f1f0O6Q1DQ30Q11f1Q38O2O2S4pQ3QQ1>Q1Hf2Q4UO2S4qQ1>Q1UQ1>f0Q1HQ1Pf3O2S4rO3pB012HS4sQ26Q1>Q4PQ31fKO1Q4QO2S4tO2S4uQ1UQ1>f2Q4tO3S4veS4wQ4vg03=DQ4TQ4QO2Q1hQ1[Q4TO2Q4\Q1hQ1[Q4UO2pB1000pB1000Q11Q1[Q4TO2S4xQ1Xg03=lQ4TQ4Qf1O3pB0000i2K2HapB012KQ4xQ1XQ11Q1[Q4UO2pB1000pB112KQ1>Q2MQ2=O1Q2OQ2=O1Q2xQ2UQ1>O1Q2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q4mQ1>Q2cg04[:Q1>Q2hQ1>Q4TO2g04[]Q15Q16O1O1O3O3Q2aQ4mQ1>Q4iQ2cO3S4yO4Q2fO7Q2kQ2npB2124pB2125pB2126pB0127Q1>Q1UQ1>Q1Hf0Q4UO2Q1HQ1Pf0O2S4zO3pB1127f0f6O1pB212;i2L8__sat259pB212Li2M8__sat260pB212MS4{pB212Ig00YTS4|f2Q4QO2S4}g04\;S4~f2Q4QQ4wQ4vQ4]pB212IO3O6Q1UQ1>Q4}Q1HQ1Pf2O2S50O3S51Q3QQ1>Q4rQ1>Q1DQ11Q1[Q1EQ31fMO1f0O2S52O2Q11Q52Q13Q17O1S53O2O2pB012HQ3QQ1>Q4SQ31fLO1Q1PO2Q1>Q1DQ11Q1[Q1EQ31fMO1Q4zO2S54O2Q11Q54Q53O2O2pB012Jg00dmS55Q31fLO1Q1PQ26Q1>Q4PQ31fLO1Q4QO2S56O2S57Q1UQ1>f3Q56O3S58eQ58Q4jpB212IO3Q1DQ11Q1[g00d0S59Q31fLO1Q1PO2S5:O2Q1hQ5:Q1PO2O2g04\dS5;Q31fMO1Q1PQ26Q1>Q4PQ31fMO1Q4QO2S5<O2S5=Q1UQ1>f4Q5<O3S5>eS5?Q5>Q2MQ2=O1Q2OQ2=O1Q34Q1>O1Q2UQ1>O1g03<<Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q4iQ2aQ2iO4Q2fO7O6Q2kQ2npB2124pB2125pB2126Q1UQ1>Q1PQ1[O3Q3BpB1000f0pB212;S5@pB212IO3Q1UQ1>Q31fMO1Q1OQ1HQ1PQ4SQ31fMO1Q1PO2S5AO2Q59Q31fMO1Q1PO2S5BO2O3Q26Q1>Q4PQ31fNO1Q4QO2S5CO2S5DQ1UQ1>f5Q5CO3S5EeQ5EQ1>Q1>Q1>Q2<Q2=Q2>Q2?Q1>Q2EQ1>Q2HQ2@Q1>Q2AQ2CO1S5FO2S5GO3Q2?Q1>Q2DQ2JO3O3Q2LO2Q2<Q2=Q2>Q2?Q1>Q5GQ2?Q1>Q2IQ2JO3S5HO3Q2LO2Q2MQ2=O1O3O3Q2OQ2=O1Q2PQ1>Q2Rf1Q2PQ1>Q34Q1>O1f3Q2PQ1>Q2PQ1>Q2Sf3Q34Q1>O1O4f3Q34Q1>O1O4S5IO4O4Q2UQ1>O1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2cQ2aQ37Q1>Q4mQ1>Q4iQ2dO3S5JQ2_Q1>Q15Q15Q1IO1S5KO1O2S5LO3O4Q2fO7Q2jQ2YO1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2[Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2iQ2gQ5LO4Q2fO7Q2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q5LQ36Q4iO4Q2fO7O7Q2jQ2YO1Q2[Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2iQ2gQ2bQ1>Q2cQ5JO3S5MO4Q2fO7Q2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q5MQ2gQ2hQ1>Q53O2S5NO4Q2fO7O7O8O8Q2kQ2npB2124pB2125pB2126pB0127pB0128pB0129S5OQ1>Q1>Q1>Q1UQ1>f0Q1OQ1HQ1Pf1O2S5Pf2O2O3Q1DQ11Q1[f3O2Q1hf3Q1PO2O2Q1DQ11Q1[Q1Ef2Q4rO2S5QO2Q11Q5QQ53O2O2pB1000pB1000pB1127pB1128pB1129S5Rf0Q59Q31fPO1Q1PO2Q4SQ31fPO1Q1PO2Q31fPO1f2f3O5pB212;pB212Ii2N2H0pB212Ni2O1HpB212Of3f2O6Q4|f3Q4QO2S5Sf0O6Q1DQ11Q1[Q1EQ31fLO1Q5SO2S5TO2Q11Q5TQ53O2O2Q3QQ1>Q1EQ31fMO1Q4|f4Q4QO2S5UO2S5VQ1>Q1DQ11Q1EQ1}fNO1Q1GfzO1O2Q1HQ1NQ1EQ1OQ1HQ1PQ12fzO1O2Q1QfzO1O2Q1OQ1HQ1Pg04]ES5WQ2lQ1>g02gZS5XQ1EQ3;fNO1f5O2S5YQ3<Q1@fzO1O1S5ZO2Q1OQ38Q1EQ5ZQ5YO2O2Q1EQ38Q1EQ5YQ5ZO2O2n0100000020000O1O2f0O2O2O2O2Q1DQ11Q1GfzO1Q1}fNO1O2Q1UQ1>Q1OQ1}fNO1Q5WQ2lQ1>Q5XQ1}fNO1Q1|Q1@fzO1O1S5[O2Q1OQ3?Q1EQ5[Q1}fNO1O2O2Q1EQ3?Q1EQ1}fNO1Q5[O2O2n0100000020000O1O2Q1OQ1GfzO1Q1;fzO1O2O3O2O2pB012HQ1EQ3;fMO1f4O2Q1>Q26Q1>Q5YO2Q1UQ1>f0Q5YO3Q3QQ1>Q1HQ1Pf6O2S5\Q1>Q1UQ1>Q50Q1OQ1EQ1HQ1PQ3;fPO1O2Q31fPO1O2S5]Q1EQ31fPO1f0O2O2O3pB012HQ26Q1>Q1EQ3;fOO1f6O2S5^O2Q1UQ1>f1Q5^O3S5_eQ5_Q26Q1>Q4PQ31fPO1Q4QO2S5`O2Q1UQ1>f7Q5`O3S5aeQ5aQ1>Q1>Q1>Q2MQ2=O1Q2OQ2=O1Q2TQ2UQ1>O1Q2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q4mQ1>Q4iQ2eO3Q2aQ37Q1>Q2bQ1>Q4yQ2`O3Q2bQ1>Q2`Q5JO3O3O4Q2fO7Q2kQ2npB2124pB2125pB2126pB0127pB0128pB0129S5bQ1>Q1>Q1>Q1UQ1>Q1HQ1PQ2oO2Q1OQ1EQ4zf2O2Q1Ef2Q5PO2O2O3pB1127pB1128pB1129S5cf0Q31fRO1f9Q3;fRO1O3pB212;pB212Ii2P5heq_ipB212PQ1UQ1>Q5PQ1OQ1EQ1HQ1PQ3;fOO1O2Q31fOO1O2S5dQ1EQ31fOO1Q5\O2O2O3eQ4|f6Q4QO2S5ef3O6Q1UQ1>Q5PQ1OQ5dQ1EQ31fOO1Q5eO2O2O3Q26Q1>Q1EQ3;fPO1f7O2S5fO2Q1UQ1>f2Q5fO3S5geS5hQ5gQ26Q1>Q4PQ31fQO1Q4QO2S5iO2S5jQ1UQ1>f8Q5iO3S5keS5lQ5kp-0Q1>Q1>Q1>Q1>Q1>Q1>Q2<Q2=Q2>Q2?Q1>g04^]S5mQ1>g04_FS5nQ1>Q1PO2S5oQ2@Q1>Q2AQ5FO1S5pO2S5qO3Q2?Q1>Q5GQ2?Q1>Q2DQ2?Q1>Q2IQ5mQ1>Q5oQ2JO3O3O3O3O3Q2LO2Q2MQ2=O1O3Q2OQ2=O1Q2PQ1>Q2PQ1>Q2PQ1>Q34Q1>O1f6Q2SO4f2Q34Q1>O1O4f1Q2PQ1>Q2PQ1>Q2PQ1>Q2QQ1>f5O2S5rf6Q34Q1>O1O4f6Q2QQ1>f4O2S5sO4f6Q2PQ1>Q2PQ1>Q2QQ1>f6O2S5tf6Q34Q1>O1O4f6Q34Q1>O1O4O4O4Q2UQ1>O1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2cQ2aQ2bQ1>Q2_Q1>Q14Q1YO1O2S5uQ2_Q1>Q15Q1JO1O2S5vO3S5wO4Q2fO7Q2jQ2YO1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2[Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2\Q2WQ1>O1Q2XQ2YQ2YQ2Zf8O6Q2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2bQ1>Q2_Q1>Q15Q1YO1O2S5xQ5LO3S5yQ2gQ5NO4Q2fO7O7Q2jQ2YO1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q5LQ2aQ4mQ1>Q4iQ5vO3O4Q2fO7S5zQ2jQ2YO1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2bQ1>Q4mQ1>Q4iQ5uO3Q5xO3S5{Q2gQ37Q1>Q5JQ2zO3O4Q2fO7Q2jQ2YO1Q2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2cQ2gQ37Q1>Q2dQ39O3O4Q2fO7O8O8O8O8Q2kQ2npB2124pB2125pB2126pB0127pB0128pB0129i2Q4__x4pB012Qi2R4__x5pB012Ri2S4__x6pB012SpB012:S5|p-0Q1>Q1>Q1>Q1>Q1>Q1>Q1UQ1>f0Q1Ef2f4O2O3Q1Df7Q11Q1Ef4f6O2Q53O2O2Q1UQ1>f7Q5\O3Q11Q1EQ1HQ1Pf5O2f6O2Q1OQ1HQ1Pf4O2S5}Q1^O2O2Q11f4Q1Of5Q38O2O2pB1000pB1000pB1000pB1000pB1127pB1128pB1129pB112QpB112RpB112SpB112:S5~f0Q11Q1[Q1EQ31fSO1Q4|f:Q4QO2S60O2S61O2Q60f:Q31fSO1Q3;fSO1Q3<Q1@p+01@O1O1S62f5f2f6f7fHO;pB212;pB212IpB212Pi2T3H8ipB212TQ11f1Q1OQ3<Q1@f{O1O1Q38O2O2Q5hQ5gQ5lQ5kp-0p-0Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q2<Q2=Q2>Q2?Q1>Q5mQ1>Q5nQ1>Q1NO2S63Q2@Q1>Q2AQ2AQ5pO1S64O1S65O2S66O3Q2?Q1>Q2EQ1>Q2FQ1>Q2GQ1MO1O2S67Q2@Q1>Q64O2S68O3Q2?Q1>Q2EQ1>Q2FQ1>Q2GQ14Q14Q14Q1MO1O1O1S69O1O2S6:Q5qO3Q2?Q1>Q5GQ2?Q1>Q2DQ2?Q1>Q5mQ1>Q63Q2IO3Q5mQ1>Q5nQ1>Q13Q69O1O2S6;Q2JO3S6<O3O3O3O3O3O3Q2LO2Q2MQ2=O1O3Q2OQ2=O1Q2PQ1>Q2PQ1>Q2PQ1>Q5rf9Q34Q1>O1O4f2Q2PQ1>Q2PQ1>Q2QQ1>f9O2S6=f6Q34Q1>O1O4f9Q2QQ1>f7O2S6>O4O4f1Q2PQ1>Q34Q1>O1f3Q2PQ1>Q34Q1>O1f4Q2QQ1>f8O2S6?O4O4O4Q2UQ1>O1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2[Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2iQ2gQ2bQ1>Q2_Q1>Q14Q17O1O2S6@Q2_Q1>Q14Q5KO1O2S6AO3O4Q2fO7Q2\Q2WQ1>O1Q2XQ2YQ2YQ2Zf;O6O7Q2jQ2YO1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q6AQ2aQ4mQ1>Q4iQ2`O3S6BO4Q2fO7Q2jQ2YO1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2_Q1>Q1JO2S6CQ2aQ2cO4Q2fO7Q2jQ2YO1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2bQ1>Q2_Q1>Q18O2S6DQ2_Q1>Q1]O2S6EO3Q2gQ4mQ1>Q3>Q2bQ1>Q2bQ1>Q5JQ6@O3Q2bQ1>Q4mQ1>Q4iQ6CO3Q2_Q1>Q17O2S6FO3O3O3O4Q2fO7Q2jQ2YO1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q6EQ2gQ6DO4Q2fO7Q2jQ2YO1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2[Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2\Q2WQ1>O1Q2XQ2YQ2YQ2Zf<O6Q2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q6FQ2gQ2zO4Q2fO7O7Q2jQ2YO1Q2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2bQ1>Q2cQ39O3Q2gQ2bQ1>Q2dQ2`O3O4Q2fO7O8O8O8O8O8O8Q2kQ2npB2124pB2125pB2126pB0127pB0128pB0129pB012QpB012RpB012Si2U4__x7pB012Ui2V4__x8pB012Vi2W4__x9pB012WpB012:i2X4__p2pB012XS6Gp-0p-0Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1DQ11Q1[Q1Ef6f8O2O2f9O2Q1UQ1>f9Q4rO3Q1UQ1>f6f2O3Q11Q1Ef:f8O2Q1HQ1NQ1EQ1EQ5}f9O2Q1EQ1HQ1Pf7O2f6O2O2O2O2Q11f9f;O2Q1Df?Q11f8Q1^O2O2Q11Q1Ef6Q38O2Q1Ef7f8O2S6HO2pB1000pB1000pB1000pB1000pB1000pB1000pB1127pB1128pB1129pB112QpB112RpB112SpB112UpB112VpB112WpB112:pB112XS6If0Q11Q1[Q31Q1~p+01@O1O1S6JO2Q11Q61Q53O2Q60Q1}fSO1Q31fSO1Q1}Q1~p+01@O1O1Q3;Q1~p+01@O1O1Q6Jf:Q3;fSO1Q3:p+01@O1f6f7fWfOf<f^OApB212;pB212IpB212PQ11Q1EQ3:f|O1Q38O2f2O2S6KeQ6KQ5Xf3Q3<Q1@f}O1O1S6LO2S6MQ2lQ2lQ1UQ1>Q2lQ1>f0Q1OQ38Q1EQ62f5O2O2S6NQ1EQ38Q1Ef5Q62O2O2n0100000020000Q6NO3f0Q26Q1>Q1EQ3;fRO1f9O2S6OO2Q1UQ1>f4Q6OO3S6PeS6QQ6PQ26Q1>Q4PQ31fSO1Q4QO2S6RO2Q1UQ1>f:Q6RO3S6SeS6TQ6SQ1>Q1>Q2MQ2=O1Q2OQ2=O1Q35Q2UQ1>O1Q2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q37Q1>Q39Q2eO3S6UQ2aQ6UO4Q2fO7Q2kQ2npB2124pB2125pB2126pB0127pB0128S6VQ1>Q1>Q1UQ1>Q1OQ38Q2oO2S6WQ6WO3pB1127pB1128S6Xf0f7Q3<Q1@p+01BO1O1S6YO2pB212;pB212IpB212PQ6QQ6PQ6TQ6SQ1>Q1>Q2MQ2=O1Q2OQ2=O1Q35Q2UQ1>O1Q2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2bQ1>Q39Q2eO3Q2aQ37Q1>Q39Q2bQ1>Q2dQ2cO3S6ZO3O4Q2fO7Q2kQ2npB2124pB2125pB2126pB0127pB0128S6[Q1>Q1>Q1UQ1>Q1EQ38Q2oO2Q1OQ38Q1Ef1f0O2S6\O2O3pB1127pB1128S6]f0Q6Yf7O2pB212;pB212IpB212Pi2Y1bn0112Y00020101pB212YQ1UQ1>Q2lQ1>Q6MQ1OQ38Q1EQ6Lf3O2O2S6^Q1EQ38Q1Ef3Q6LO2O2n0100000020000Q6^O3Q3QQ1>Q1OQ38Q1EQ3<Q1@f~O1O1S6_f4O2O2S6`Q1>Q1DQ11Q1EQ1}fSO1Q1Gp+01@O1O2S6aQ1HQ1NQ1EQ1OQ1HQ1PQ12p+01@O1O2Q1Qp+01@O1O2S6bQ1OQ1HQ1PQ5Wf0O1O2S6cQ61O2O2O2O2Q1DQ11Q1Gp+01@O1Q1}fSO1O2S6dQ1UQ1>Q1OQ1}fSO1Q5WQ2lQ1>Q5XQ1}fSO1Q1|Q1@p+01@O1O1S6eO2Q1OQ3?Q1EQ6eQ1}fSO1O2O2S6fQ1EQ3?Q1EQ1}fSO1Q6eO2O2n0100000020000S6gO1O2Q1OQ1Gp+01@O1Q1;p+01@O1O2S6hO3O2S6iO2pB012HQ3QQ1>Q6`Q1>Q1DQ11Q6aQ1HQ1NQ1EQ6bQ1OQ4zQ61O2O2O2O2Q6iO2pB012HQ5XQ1}fRO1Q1|Q1@f~O1O1S6jO2S6kQ2lQ2lQ1UQ1>Q2lQ1>f0Q1OQ3?Q1EQ1|Q1@p+01AO1O1S6lQ1}fTO1O2O2S6mQ1EQ3?Q1EQ1}fTO1Q6lO2O2n0100000020000Q6mO3f0Q26Q1>Q1EQ3;fSO1f:O2S6nO2Q1UQ1>f5Q6nO3S6oeS6pQ6oQ26Q1>Q4PQ31fTO1Q4QO2S6qO2S6rQ1UQ1>f;Q6qO3S6seS6tQ6sQ1>Q1>Q2MQ2=O1Q2OQ2=O1Q35Q2UQ1>O1Q2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q37Q1>Q3@Q2eO3S6uQ2aQ6uO4Q2fO7Q2kQ2npB2124pB2125pB2126pB0127pB0128S6vQ1>Q1>Q1UQ1>Q1OQ3?Q2oO2S6wQ6wO3pB1127pB1128S6xf0Q1}fVO1Q1|Q1@p+01CO1O1S6yO2pB212;pB212IpB212PQ6pQ6oQ6tQ6sQ1>Q1>Q2MQ2=O1Q2OQ2=O1Q35Q2UQ1>O1Q2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2bQ1>Q3@Q2eO3Q2aQ37Q1>Q3@Q6ZO3S6zO4Q2fO7Q2kQ2npB2124pB2125pB2126pB0127pB0128S6{Q1>Q1>Q1UQ1>Q1EQ3?Q2oO2Q1OQ3?Q6\O2O3pB1127pB1128S6|f0Q6yQ1}fVO1O2pB212;pB212IpB212Pn0112Y01020101pB212YQ1UQ1>Q2lQ1>Q6kQ1OQ3?Q1EQ6jQ1}fRO1O2O2S6}Q1EQ3?Q1EQ1}fRO1Q6jO2O2n0100000020000Q6}O3Q3QQ1>Q6fQ1>Q1DQ11Q1EQ1}fTO1Q1Gp+01AO1O2Q1HQ1NQ1EQ1OQ1HQ1PQ12p+01AO1O2Q1Qp+01AO1O2Q1OQ1HQ1PQ1OQ38Q1EQ3<Q1@p+01AO1O1S6~f6O2O2O2Q1EQ31fTO1Q4|f;Q4QO2S70O2O2O2O2O2S71Q1DQ11Q1Gp+01AO1Q1}fTO1O2S72Q1UQ1>Q1OQ1}fTO1Q5Wf0O1O2Q1OQ1Gp+01AO1Q1;p+01AO1O2S73O3O2O2pB012HQ3QQ1>Q6fQ1>Q1DQ71Q1DQ72Q1UQ1>Q1OQ1}fTO1f0O2Q73O3O2O2pB012HQ4`Q11Q6aQ1HQ1NQ1EQ6bQ1OQ1HQ1PQ6NO2Q61O2O2O2O2Q1DQ6dQ1UQ1>Q1OQ1}fSO1Q6fO2Q6hO3S74O2Q6pQ6oQ6tQ6sQ1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q2<Q2=Q2>Q2?Q1>Q2EQ1>Q6:Q2@Q1>Q2AQ65O1S75O2S76O3Q2?Q1>Q2EQ1>Q67Q66O3Q2?Q1>Q5mQ1>Q63Q68O3Q2?Q1>Q5qQ2?Q1>Q2EQ1>Q6:Q5GO3Q2?Q1>Q5mQ1>Q6;Q2DO3Q5HO3O3O3O3O3O3Q2LO2Q2MQ2=O1O3Q2OQ2=O1Q2PQ1>Q2PQ1>Q2PQ1>Q2PQ1>Q2QQ1>f<O2S77f8Q34Q1>O1O4f4Q2QQ1>f;O2S78O4f2Q2PQ1>Q2PQ1>Q2QQ1>f>O2f9Q34Q1>O1O4f6Q34Q1>O1O4O4f1Q2PQ1>Q2PQ1>Q2PQ1>Q2QQ1>f=O2f>Q34Q1>O1O4f5Q34Q1>O1O4f3Q2PQ1>Q2QQ1>f:O2S79f7Q34Q1>O1O4O4O4Q2UQ1>O1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2_Q1>Q1YO2S7:Q2aQ2bQ1>Q2_Q1>Q1KO2S7;Q6AO3O4Q2fO7Q2jQ2YO1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q6CQ2aQ4mQ1>Q4iQ6AO3O4Q2fO7Q2jQ2YO1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q6EQ2aQ2_Q1>Q1IO2S7<O4Q2fO7Q2jQ2YO1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q5uQ2aQ2dO4Q2fO7Q2jQ2YO1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2_Q1>Q15Q1\O1O2S7=Q2aQ5vO4Q2fO7Q2jQ2YO1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2_Q1>Q1\O2S7>Q2aQ37Q1>Q5vQ2bQ1>Q2`Q39O3S7?O3O4Q2fO7Q2jQ2YO1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2bQ1>Q2cQ5uO3Q2gQ4mQ1>Q3>Q2bQ1>Q2bQ1>Q4mQ1>Q4iQ7;O3Q6FO3Q2bQ1>Q4mQ1>Q4iQ7=O3Q6EO3O3O3O4Q2fO7Q2jQ2YO1Q2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2eQ2gQ4mQ1>Q3>Q2bQ1>Q37Q1>Q6BQ7<O3Q37Q1>Q4mQ1>Q4iQ37Q1>Q39Q2bQ1>Q7>Q7:O3O3O3Q2bQ1>Q6FQ6CO3O3O3O3O4Q2fO7O8O8O8O8O8O8O8Q2kQ2npB2124pB2125pB2126pB0127pB0128pB0129pB012QpB012RpB012SpB012UpB012VpB012Wi2Z5__x10pB012Zi2[5__x11pB012[i2\5__x12pB012\i2]5__x13pB012]i2^5__x14pB012^S7@Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1UQ1>f5Q1Ef;f=O2O3Q1UQ1>f8Q1HQ1Pf>O2O3Q1UQ1>f:f5O3Q1UQ1>f=f4O3Q1UQ1>f=f@O3Q1UQ1>f9Q1OfAQ1Ef7Q38O2S7AO2O3Q11Q1Ef6f@O2Q1HQ1NQ1EQ1EQ1HQ1PfAO2f<O2Q1EQ1HQ1Pf?O2f>O2O2O2O2Q11Q6HQ1HQ1NQ1EQ1OQ1HQ1Pf9O2f:O2Q1OQ1HQ1PQ1OQ38Q1Ef;f<O2O2O2Q1Ef=f>O2O2O2O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1127pB1128pB1129pB112QpB112RpB112SpB112UpB112VpB112WpB112ZpB112[pB112\pB112]pB112^S7Bf0f=Q3:p+01CO1Q3;fVO1Q1}Q1~p+01CO1O1S7CQ3;Q1~p+01CO1O1Q31Q1~p+01CO1O1Q4|f=Q4QO2S7DQ31fVO1f8Q3<Q1@p+01CO1O1S7EQ1Qp+01CO1Q12p+01CO1Q1Gp+01CO1Q1}fVO1f2f:fXfYfZf\fROEpB212;pB212IpB212PQ4`Q6dQ74Q6pQ6oQ6tQ6sQ1>Q1>Q1>Q2<Q2=Q2>Q2?Q1>Q2EQ1>Q2HQ2DO3Q5HO3Q2LO2Q2MQ2=O1O3Q2OQ2=O1Q2PQ1>Q2Rf1Q5IO4Q2UQ1>O1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2_Q1>Q5KO2S7FQ2aQ2cO4Q2fO7Q2jQ2YO1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q7FQ2gQ2dO4Q2fO7S7GQ2jQ2YO1Q2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2cQ2gQ2dO4Q2fO7O8O8Q2kQ2npB2124pB2125pB2126pB0127pB0128pB0129S7HQ1>Q1>Q1>Q1UQ1>f2f0O3Q11f3f2O2Q11f2f3O2pB1000pB1000pB1127pB1128pB1129S7If0Q7CQ1}fVO1Q1Gp+01CO1fYf?O5pB212;pB212IpB212PQ6pQ6oQ6tQ6sQ1>Q1>Q1>Q1>Q2NQ2OQ2=O1Q2PQ1>Q2PQ1>Q5sf2Q34Q1>O1O4f1Q2SO4Q2UQ1>O1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2dQ2aQ37Q1>Q2`Q2bQ1>Q7<Q3@O3S7JO3O4Q2fO7Q2jQ2YO1Q2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q37Q1>Q2cQ6zO3Q2aQ37Q1>Q2`Q7<O3O4Q2fO7O8Q2kQ2npB2124pB2125pB2126pB0127pB0128pB0129pB012QS7KQ1>Q1>Q1>Q1>Q1UQ1>f1Q1Of2Q1Ef3Q3?O2S7LO2O3Q1UQ1>Q1Of1Q1OQ3?Q1Ef2f1O2O2O2Q1Of3f4O2O3pB1000pB1127pB1128pB1129pB112QS7Mf0Q1;p+01CO1Q1Gp+01CO1Q6yQ1}fVO1f[O5pB212;pB212IpB212PO4O4Q5WQ6fO1g04_oS7NQ6fQ6pQ6oQ6tQ6sQ1>Q1>Q1>Q1>Q1>Q2<Q2=Q2>Q2?Q1>Q2EQ1>Q2HQ68O3Q2?Q1>Q5qQ2?Q1>Q2DQ5HO3O3O3Q2LO2Q2MQ2=O1O3Q2OQ2=O1Q2PQ1>Q2PQ1>Q2Sf2Q34Q1>O1O4f1Q2PQ1>Q2PQ1>Q5sf5Q34Q1>O1O4f5Q2PQ1>Q34Q1>O1f5Q5rO4O4O4Q2UQ1>O1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q7FQ2aQ6DO4Q2fO7Q2jQ2YO1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2cQ2aQ37Q1>Q6DQ7JO3O4Q2fO7Q2jQ2YO1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2dQ2gQ37Q1>Q2cQ3@O3O4Q2fO7Q2jQ2YO1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ7GQ2jQ2YO1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q7<Q2gQ2hQ1>Q1<O2O4Q2fO7Q2jQ2YO1Q2[Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2iQ2gQ6uO4Q2fO7Q2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q6uQ36Q2hQ1>Q13Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q1jO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S7OO2S7PO4Q2fO7O7O8O8O8O8O8Q2kQ2npB2124pB2125pB2126pB0127pB0128pB0129pB012QpB012RS7QQ1>Q1>Q1>Q1>Q1>Q1UQ1>f3f4O3Q1UQ1>f1Q1Of5Q7LO2O3Q11f3Q1Of2Q3?O2O2Q11f6f4O2Q11f6Q1<O2Q1DQ11Q1[Q1OQ3?Q1Ef5f6O2O2S7RO2Q1hQ7RQ7OO2O2pB1000pB1000pB1000pB1000pB1000pB1127pB1128pB1129pB112QpB112RS7Sf0Q1Gp+01CO1Q7CQ1;p+01CO1Q1}fVO1Q6yfYf[f>f?f~O:pB212;pB212IpB212PO2O6Q6gf0O6i2_6HavoutpB212_Q5WQ6`O1Q7NQ6`Q6QQ6PQ6TQ6Sp-0p-0Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q2<Q2=Q2>Q2?Q1>Q2EQ1>Q6:Q2@Q1>Q2AQ2AQ2AQ75O1S7TO1O1O2O3Q2?Q1>Q5mQ1>Q63Q2@Q1>Q7TO2O3Q2?Q1>Q2EQ1>Q67Q76O3Q2?Q1>Q2EQ1>Q6:Q66O3Q2?Q1>Q5mQ1>Q6;Q68O3Q2?Q1>Q5qQ2?Q1>Q5GQ2?Q1>Q5mQ1>Q63Q2DO3Q2?Q1>Q5mQ1>Q6;Q2IO3Q6<O3O3O3O3O3O3O3O3O3Q2LO2Q2MQ2=O1O3Q2OQ2=O1Q2PQ1>Q2PQ1>Q2PQ1>Q5tf<Q6>O4f2Q2PQ1>Q34Q1>O1f4Q6=O4O4f1Q2PQ1>Q2PQ1>Q2PQ1>Q78f<Q34Q1>O1O4f<Q6?O4f3Q2PQ1>Q2PQ1>Q77f<Q34Q1>O1O4f5Q79O4O4O4Q2UQ1>O1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2dQ2aQ5wO4Q2fO7Q2jQ2YO1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2dQ2gQ37Q1>Q2cQ39O3O4Q2fO7Q2jQ2YO1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2[Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2iQ2gQ5yO4Q2fO7Q2\Q2WQ1>O1Q2XQ2YQ2YQ2Zf>O6O7Q2jQ2YO1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ5zQ2jQ2YO1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q6FQ2aQ6DO4Q2fO7Q2jQ2YO1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2cQ2aQ37Q1>Q6DQ7?O3O4Q2fO7Q2jQ2YO1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2bQ1>Q6@Q6CO3Q2gQ4mQ1>Q3>Q2bQ1>Q5{Q2bQ1>Q4mQ1>Q4iQ6FO3Q7:O3O3O3O4Q2fO7Q2jQ2YO1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q6CQ2gQ6@O4Q2fO7Q2jQ2YO1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2[Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2\Q2WQ1>O1Q2XQ2YQ2YQ2Zf?O6Q2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q7:Q2gQ2zO4Q2fO7O7Q2jQ2YO1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2`Q2gQ2hQ1>Q1:O2O4Q2fO7Q2jQ2YO1Q2[Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2iQ2gQ6UO4Q2fO7Q2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q6UQ36Q7PO4Q2fO7O7O8O8O8O8O8O8O8O8O8O8Q2kQ2npB2124pB2125pB2126pB0127pB0128pB0129pB012QpB012RpB012SpB012UpB012VpB012WpB012ZpB012[pB012\pB012:pB012XS7Up-0p-0Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1>Q1UQ1>f1Q1Ef6f:O2O3Q11f2Q1Of1Q38O2O2Q1DQ11Q1[Q1Ef9f=O2O2f>O2Q1UQ1>f>Q1HQ1Pf=O2O3Q1UQ1>f8f=O3Q1UQ1>f5Q1Of>Q7AO2O3Q11Q1Ef>f;O2Q1HQ1NQ1EQ1EQ1HQ1Pf<O2f=O2Q1EQ1HQ1Pf:O2f9O2O2O2O2Q11f<f?O2Q1DfEQ11f;Q1^O2O2Q11f;Q1:O2Q1DQ11Q1[Q1OQ38Q1Ef:f;O2O2S7VO2Q1hQ7VQ7OO2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1127pB1128pB1129pB112QpB112RpB112SpB112UpB112VpB112WpB112ZpB112[pB112\pB112:pB112XS7Wf0Q11Q1[Q31Q1~p+01BO1O1S7XO2S7YQ11Q1EQ31fUO1Q4|f<Q4QO2S7ZO2Q53O2Q7Zf<Q3:p+01BO1Q1}fUO1Q31fUO1Q3;fUO1Q1}Q1~p+01BO1O1S7[Q3;Q1~p+01BO1O1S7\Q7XQ12p+01BO1f7Q6Yf2f5f8f9fYf[fQf>f`f~OHpB212;pB212IpB212PO2O6Q2lQ1>Q5Xf4Q6_O2Q6`Q1EQ38Q1Ef4Q6_O2O2n0100000020000f0O6i2`5HavinpB212`i2a5Hi_lopB212ai2b5Hi_hipB212bi2c2HipB212cpB2123Q5WQ5VO1Q7NQ5VQ5?Q5>Q1>Q1>Q2MQ2=O1Q2OQ2=O1Q35Q2UQ1>O1Q2VQ2WQ1>O1Q2XQ2YQ2YQ2ZQ2[Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2iQ2gQ2eO4Q2fO7S7]Q2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2eQ2gQ5NO4Q2fO7O7Q2jQ2YO1Q2[Q2WQ1>O1Q2XQ2YQ2YQ2ZQ7]Q2]Q2WQ1>O1Q2XQ2YQ2YQ2ZQ2^Q1>Q2eQ36Q7PO4Q2fO7O7O8Q2kQ2npB2124pB2125pB2126pB0127pB0128S7^Q1>Q1>Q1DQ11Q1[Q2oO2Q11Q2oQ53O2O2Q1DQ11Q1[Q2pO2Q1hQ2pQ7OO2O2pB1000pB1127pB1128S7_f0Q5eQ31fOO1f2O3pB212;pB212IO2O6i2d3HbmpB212di2e3HshpB212ei2f3HlrpB212fi2g2HlpB212gpB212JS7`Q1DQ11Q1EQ1Fg04aJS7aQ1EQ3;fHO1Q4RO2S7bQ1}fHO1Q5WQ2lQ1>Q5XQ7bQ3<Q1@ftO1O1S7cO2Q1OQ38Q1EQ7cQ7bO2O2Q1EQ38Q1EQ7bQ7cO2O2n0100000020000O1S7dQ5WQ2lQ1>Q5XQ1}fHO1Q1|Q1@ftO1O1S7eO2Q1OQ3?Q1EQ7eQ1}fHO1O2O2Q1EQ3?Q1EQ1}fHO1Q7eO2O2n0100000020000O1S7fg015nS7gg02nKS7hfHO1Q1EQ4|Q13Q16O1Q5WQ1EQ31fHO1Q4|Q4RQ4QO2O2O1S7iO2Q13Q16O1O2O2S7jQ7iQ3Sg04bmS7kfHO1O8S7lO1S7mQ1GftO1O2Q1HQ1NQ1EQ1OQ1HQ1PQ12ftO1O2Q1QftO1O2S7nQ1OQ1HQ1PQ1RQ7lO1O2Q1SQ7lO1O2O2O2O2Q1DQ11Q1GftO1Q7mO2Q1UQ1>Q1OQ7mQ1VQ7lO1O2Q1OQ1GftO1Q1;ftO1O2S7oO3O2O2S7peQ7peQ1DQ11Q1EQ1FQ3RQ1@ftO1fHQ3SO3S7qO1S7rQ1GftO1O2Q1HQ1NQ1EQ7nQ1OQ1HQ1PQ1RQ7qO1O2Q1SQ7qO1O2O2O2O2Q1DQ11Q1GftO1Q7rO2Q1UQ1>Q1OQ7rQ1VQ7qO1O2Q7oO3O2O2ei2h2L6pB012hi2i2L5pB012if1f0O2n2001000010121000000pB012Oi2j2L4pB012jf1f0O2n2001000010121000000pB012Oi2k2L3pB012kf1f0O2n2001000010121000000pB012Oi2l2L2pB012lf1f0O2n2011000010121000000pB012Oi2m2L1pB012mf1f0O2n2011000010121000000Q1DQ11Q1EQ1FQ3RQ1@f`O1f4Q3SO3S7sO1S7tQ1Gf`O1O2Q1HQ1NQ1EQ3cQ1OQ1HQ1PQ1RQ7sO1O2Q1SQ7sO1O2O2O2O2Q1DQ11Q1Gf`O1Q7tO2Q1UQ1>Q1OQ7tQ1VQ7sO1O2Q3dO3O2O2epB012DpB012EpB012FpB012GpB012@f0O1Q3eQ1UQ1AQ2sO1Q3fQ2uQ2sg04dNS7uf0O1O2O3Q2wQ7uf1O1O1Q3jQ3lQ1DQ3nQ3rQ1DQ11Q1EQ1FQ3RQ1@faO1f5Q3TO3S7vO1S7wQ1GfaO1O2Q1HQ1NQ1EQ3uQ1OQ1HQ1PQ1RQ7vO1O2Q1SQ7vO1O2O2O2O2Q1DQ11Q1GfaO1Q7wO2Q1UQ1>Q1OQ7wQ1VQ7vO1O2Q3vO3O2O2f1Q3xQ3yQ1DQ3{Q3}Q1DQ11Q1EQ1FQ3RQ1@feO1f9Q3TO3S7xO1S7yQ1GfeO1O2Q1HQ1NQ1EQ41Q1OQ1HQ1PQ1RQ7xO1O2Q1SQ7xO1O2O2O2O2Q1DQ11Q1GfeO1Q7yO2Q1UQ1>Q1OQ7yQ1VQ7xO1O2Q42O3O2O2f0Q44Q45Q1DQ46Q47Q1DQ11Q1EQ1FQ3RQ1@fiO1f=Q3TO3S7zO1S7{Q1GfiO1O2Q1HQ1NQ1EQ4:Q1OQ1HQ1PQ1RQ7zO1O2Q1SQ7zO1O2O2O2O2Q1DQ11Q1GfiO1Q7{O2Q1UQ1>Q1OQ7{Q1VQ7zO1O2Q4;O3O2O2f0Q4<Q4=Q1DQ4>Q4?Q1DQ11Q1EQ1FQ3RQ1@fmO1fAQ3TO3S7|O1S7}Q1GfmO1O2Q1HQ1NQ1EQ4BQ1OQ1HQ1PQ1RQ7|O1O2Q1SQ7|O1O2O2O2O2Q1DQ11Q1GfmO1Q7}O2Q1UQ1>Q1OQ7}Q1VQ7|O1O2Q4CO3O2O2f0Q4EQ4FQ1DQ4GQ4HQ1DQ11Q1EQ1FQ3RQ1@fqO1fEQ3TO3S7~O1S80Q1GfqO1O2Q1HQ1NQ1EQ4KQ1OQ1HQ1PQ1RQ7~O1O2Q1SQ7~O1O2O2O2O2Q1DQ11Q1GfqO1Q80O2Q1UQ1>Q1OQ80Q1VQ7~O1O2Q4LO3O2O2f0Q4NQ4OQ7`Q1DQ11Q1EQ1FQ7aQ7bQ1}fHO1Q7dQ7fQ7jQ7iQ3TQ7kfHO1O8S81O1S82Q1GftO1O2Q1HQ1NQ1EQ7nQ1OQ1HQ1PQ1RQ81O1O2Q1SQ81O1O2O2O2O2Q1DQ11Q1GftO1Q82O2Q1UQ1>Q1OQ82Q1VQ81O1O2Q7oO3O2O2S83eQ83eQ1DQ11Q1EQ1FQ3RQ1@ftO1fHQ3TO3S84O1S85Q1GftO1O2Q1HQ1NQ1EQ7nQ1OQ1HQ1PQ1RQ84O1O2Q1SQ84O1O2O2O2O2Q1DQ11Q1GftO1Q85O2Q1UQ1>Q1OQ85Q1VQ84O1O2Q7oO3O2O2epB012hpB012if1f0O2n2001000010121000000pB012OpB012jf1f0O2n2001000010121000000pB012OpB012kf1f0O2n2001000010121000000pB012OpB012lf1f0O2n2011000010121000000pB012OpB012mf1f0O2n2011000010121000000Q1DQ11Q1EQ1FQ3RQ1@f`O1f4Q3TO3S86O1S87Q1Gf`O1O2Q1HQ1NQ1EQ3cQ1OQ1HQ1PQ1RQ86O1O2Q1SQ86O1O2O2O2O2Q1DQ11Q1Gf`O1Q87O2Q1UQ1>Q1OQ87Q1VQ86O1O2Q3dO3O2O2epB012DpB012EpB012FpB012GpB012@f0O1Q3eQ1>Q1UQ1AQ2sO1Q2tQ2AQ1{Q1EQ3ZQ3YO2O1O1Q1@f^O1Q1~f^O1O3Q2uQ2sg04f2S88f1f0O2O2O3Q2wQ88f2f1O2O1Q1DQ11Q3CQ1@f`O1f3O2Q3mO2Q1DQ11Q3kQ3pO2Q1DQ1DQ11Q1[Q31f3O1O2Q11Q31f3O1Q1^O2O2Q1DQ11Q3bQ3;f3O1O2Q1DQ11Q3aQ1}f3O1O2Q11Q1}f3O1Q3qO2O2O2O2O2O2Q11Q1EQ1}f4O1Q1}Q1~faO1O1O2Q1HQ1NQ1EQ3oQ1EQ1HQ1PQ3;Q1~faO1O1O2Q31Q1~faO1O1O2O2O2O2Q1DQ11Q3CQ1@fbO1f5O2Q3wO2Q1DQ11Q1EQ1HQ1PQ3;f5O1O2Q31f5O1O2Q1OQ1HQ1PQ3<Q1@fbO1O1O2Q1^O2O2Q1DQ1DQ11Q1[Q31f5O1O2Q11Q31f5O1Q1^O2O2Q1DQ11Q3;Q1~fbO1O1Q3;f5O1O2Q1DQ11Q1}Q1~fbO1O1Q1}f5O1O2Q11Q1}f5O1Q1OQ1|Q1@fbO1O1Q3?O2O2O2O2O2O2Q1DQ11Q1EQ1FQ3RQ1@fcO1f6Q3Uf5O1O3S89O1S8:Q1GfcO1O2Q1HQ1NQ1EQ1OQ1HQ1PQ12fcO1O2Q1QfcO1O2Q1OQ1HQ1PQ1RQ89O1O2Q1SQ89O1O2O2O2O2Q1DQ11Q1GfcO1Q8:O2Q1UQ1>Q1OQ8:Q1VQ89O1O2Q1OQ1GfcO1Q1;fcO1O2O3O2O2f1Q11Q3CQ1@fdO1f7O2Q1EQ3CQ1@fdO1Q1~fdO1O2Q13Q16O1O2O2Q1DQ11Q3zQ1OQ1HQ1PQ3<Q1@feO1O1O2Q1^O2O2Q1DQ3|Q1DQ11Q3;Q1~feO1O1Q3;f8O1O2Q1DQ11Q1}Q1~feO1O1Q1}f8O1O2Q11Q1}f8O1Q1OQ1|Q1@feO1O1Q3?O2O2O2O2O2O2Q1DQ11Q1EQ1HQ1PQ3;f9O1O2Q31f9O1O2Q43O2Q1DQ1DQ11Q1[Q31f9O1O2Q11Q31f9O1Q1^O2O2Q1DQ11Q3;Q1~ffO1O1Q3;f9O1O2Q1DQ11Q1}Q1~ffO1O1Q1}f9O1O2Q11Q1}f9O1Q1OQ1|Q1@ffO1O1Q3?O2O2O2O2O2Q1DQ11Q1EQ1FQ3RQ1@fgO1f:Q3Uf9O1O3S8;O1S8<Q1GfgO1O2Q1HQ1NQ1EQ1OQ1HQ1PQ12fgO1O2Q1QfgO1O2Q1OQ1HQ1PQ1RQ8;O1O2Q1SQ8;O1O2O2O2O2Q1DQ11Q1GfgO1Q8<O2Q1UQ1>Q1OQ8<Q1VQ8;O1O2Q1OQ1GfgO1Q1;fgO1O2O3O2O2f0Q11Q1EQ1HQ1PQ3;f;O1O2Q31f;O1O2Q1OQ1HQ1PQ3<Q1@fhO1O1O2Q1^O2O2Q1DQ46Q1DQ11Q3;Q1~fiO1O1Q3;f<O1O2Q1DQ11Q1}Q1~fiO1O1Q1}f<O1O2Q11Q1}f<O1Q1OQ1|Q1@fiO1O1Q3?O2O2O2O2O2Q1DQ1DQ11Q1[Q31f=O1O2Q11Q31f=O1Q1^O2O2Q1DQ11Q3;Q1~fjO1O1Q3;f=O1O2Q1DQ11Q1}Q1~fjO1O1Q1}f=O1O2Q11Q1}f=O1Q1OQ1|Q1@fjO1O1Q3?O2O2O2O2Q1DQ11Q1EQ1FQ3RQ1@fkO1f>Q3Uf=O1O3S8=O1S8>Q1GfkO1O2Q1HQ1NQ1EQ1OQ1HQ1PQ12fkO1O2Q1QfkO1O2Q1OQ1HQ1PQ1RQ8=O1O2Q1SQ8=O1O2O2O2O2Q1DQ11Q1GfkO1Q8>O2Q1UQ1>Q1OQ8>Q1VQ8=O1O2Q1OQ1GfkO1Q1;fkO1O2O3O2O2f0Q1DQ11Q1[Q31f?O1O2Q11Q31f?O1Q1^O2O2Q1DQ11Q3;Q1~fmO1O1Q3;f@O1O2Q1DQ11Q1}Q1~fmO1O1Q1}f@O1O2Q11Q1}f@O1Q1OQ1|Q1@fmO1O1Q3?O2O2O2O2Q1DQ11Q4DQ3;fAO1O2Q1DQ11Q1}Q1~fnO1O1Q1}fAO1O2Q11Q1}fAO1Q1OQ1|Q1@fnO1O1Q3?O2O2O2Q1DQ11Q1EQ1FQ3RQ1@foO1fBQ3UfAO1O3S8?O1S8@Q1GfoO1O2Q1HQ1NQ1EQ1OQ1HQ1PQ12foO1O2Q1QfoO1O2Q1OQ1HQ1PQ1RQ8?O1O2Q1SQ8?O1O2O2O2O2Q1DQ11Q1GfoO1Q8@O2Q1UQ1>Q1OQ8@Q1VQ8?O1O2Q1OQ1GfoO1Q1;foO1O2O3O2O2f0Q11Q3;Q1~fpO1O1Q3;fCO1O2Q1DQ11Q1}Q1~fqO1O1Q1}fDO1O2Q11Q1}fDO1Q1OQ1|Q1@fqO1O1Q3?O2O2O2Q1DQ11Q4MQ1}fEO1O2Q11Q1}fEO1Q1OQ1|Q1@frO1O1Q3?O2O2Q1DQ11Q1EQ1FQ3RQ1@fsO1fFQ3UfEO1O3S8AO1S8BQ1GfsO1O2Q1HQ1NQ1EQ1OQ1HQ1PQ12fsO1O2Q1QfsO1O2Q1OQ1HQ1PQ1RQ8AO1O2Q1SQ8AO1O2O2O2O2Q1DQ11Q1GfsO1Q8BO2Q1UQ1>Q1OQ8BQ1VQ8AO1O2Q1OQ1GfsO1Q1;fsO1O2O3O2O2f0Q11Q1}Q1~ftO1O1Q1}fGO1O2Q11Q1}fHO1Q1OQ1|Q1@fuO1O1Q3?O2O2Q4YQ1>Q3QQ1>Q4SQ31fJO1Q4UO2Q1>Q1UQ1>f0Q4SQ31fKO1Q1PO2S8CO3pB012HQ26Q1>Q4VO2Q4bQ4ZQ31fJO1Q4QQ4cQ1UQ1>f0Q4bO3S8DeQ8DQ4]pB212IO3O6Q4WeQ4WQ3QQ1>Q8CQ4_Q4`Q11Q1[Q8CO2Q11Q8CQ38O2Q4aQ31fKO1Q1PQ4uQ1UQ1>f1Q4tO3S8EeS8FQ8EQ4gQ4hf0Q11Q31fMO1Q1^O2Q31fMO1f=O3pB212;pB212IQ8FQ8EQ4jpB212IS8GO4Q4lQ31fKO1Q1PQ38Q8GQ8FQ8EQ4nQ4of0Q11Q1[Q31fMO1O2Q31fMO1f=O3pB212;pB212IO5O4f1f0O6Q4pQ3QQ1>Q4qQ4sQ57Q1UQ1>f2Q56O3S8HeS8IQ8HQ4{pB212IQ4}Q4~f2Q4QQ8IQ8HQ4]pB212IO3O6Q51Q3QQ1>Q4rQ1>Q1DQ11Q1[Q1EQ31fNO1f0O2S8JO2Q11Q8JQ53O2O2pB012HQ3QQ1>Q5AQ1>Q1DQ11Q1[Q1EQ31fNO1Q4zO2S8KO2Q11Q8KQ53O2O2pB012JQ55Q31fMO1Q1PQ5=Q1UQ1>f3Q5<O3S8LeQ8LQ4jpB212IO3Q1DQ11Q1[Q5BO2Q1hQ5BQ1PO2O2Q5;Q31fNO1Q1PQ5DQ1UQ1>f4Q5CO3S8MeS8NQ8MQ5@pB212IO3Q1UQ1>Q31fNO1Q1OQ1HQ1PQ4SQ31fNO1Q1PO2O2Q59Q31fNO1Q1PO2O2O3Q26Q1>Q4PQ31fOO1Q4QO2S8OO2Q1UQ1>f5Q8OO3S8PeQ8PQ5OQ5Rf0Q59Q31fQO1Q1PO2Q4SQ31fQO1Q1PO2Q31fQO1f2f3O5pB212;pB212IpB212NpB212Of3f2O6Q5Sf0O6Q1DQ11Q1[Q1EQ31fMO1Q5SO2S8QO2Q11Q8QQ53O2O2Q3QQ1>Q1EQ31fNO1Q5UO2S8RQ1>Q1DQ11Q1EQ1}fOO1Q1Gf|O1O2Q1HQ1NQ1EQ1OQ1HQ1PQ12f|O1O2Q1Qf|O1O2Q1OQ1HQ1PQ5WQ2lQ1>Q5XQ1EQ3;fOO1f5O2S8SQ3<Q1@f|O1O1S8TO2Q1OQ38Q1EQ8TQ8SO2O2Q1EQ38Q1EQ8SQ8TO2O2n0100000020000O1O2f0O2O2O2O2Q1DQ11Q1Gf|O1Q1}fOO1O2Q1UQ1>Q1OQ1}fOO1Q5WQ2lQ1>Q5XQ1}fOO1Q1|Q1@f|O1O1S8UO2Q1OQ3?Q1EQ8UQ1}fOO1O2O2Q1EQ3?Q1EQ1}fOO1Q8UO2O2n0100000020000O1O2Q1OQ1Gf|O1Q1;f|O1O2O3O2O2pB012HQ1EQ3;fNO1f4O2Q1>Q26Q1>Q8SO2Q1UQ1>f0Q8SO3Q3QQ1>Q5\Q1>Q1UQ1>Q50Q1OQ1EQ1HQ1PQ3;fQO1O2Q31fQO1O2Q1EQ31fQO1f0O2O2O3pB012HQ26Q1>Q1EQ3;fPO1f6O2S8VO2Q1UQ1>f1Q8VO3S8WeQ8WQ5jQ1UQ1>f7Q5iO3S8XeQ8XQ5bQ5cf0Q31fSO1f9Q3;fSO1O3pB212;pB212IpB212PQ1UQ1>Q5PQ1OQ5]Q1EQ31fPO1Q5\O2O2O3eQ5ef3O6Q1UQ1>Q5PQ1OQ5]Q1EQ31fPO1Q5eO2O2O3Q26Q1>Q1EQ3;fQO1f7O2S8YO2Q1UQ1>f2Q8YO3S8ZeS8[Q8ZQ26Q1>Q4PQ31fRO1Q4QO2S8\O2Q1UQ1>f8Q8\O3S8]eS8^Q8]Q5|Q5~f0Q11Q1[Q1EQ31fTO1Q60O2S8_O2Q60f:Q31fTO1Q3;fTO1Q6Yf5f2f6f7fHO;pB212;pB212IpB212PpB212TQ11f1Q1OQ6LQ38O2O2Q8[Q8ZQ8^Q8]Q6GQ6If0Q7YQ11Q8_Q53O2Q60Q1}fTO1Q31fTO1Q7[Q7\Q7Xf:Q3;fTO1Q3:p+01BO1f6f7fYfOf<f`OApB212;pB212IpB212PQ11Q1EQ3:f~O1Q38O2f2O2S8`eQ8`Q5Xf3Q62O2S8aQ2lQ2lQ1UQ1>Q2lQ1>f0Q1OQ38Q1EQ6Yf5O2O2S8bQ1EQ38Q1Ef5Q6YO2O2n0100000020000Q8bO3f0Q26Q1>Q1EQ3;fSO1f9O2S8cO2Q1UQ1>f4Q8cO3S8deS8eQ8dQ6rQ1UQ1>f:Q6qO3S8feS8gQ8fQ6VQ6Xf0f7Q3<Q1@p+01DO1O1S8hO2pB212;pB212IpB212PQ8eQ8dQ8gQ8fQ6[Q6]f0Q8hf7O2pB212;pB212IpB212Pn0112Y00020101pB212YQ1UQ1>Q2lQ1>Q8aQ1OQ38Q1EQ62f3O2O2S8iQ1EQ38Q1Ef3Q62O2O2n0100000020000Q8iO3Q3QQ1>Q1OQ38Q1EQ6~f4O2O2S8jQ1>Q1DQ11Q1EQ1}fTO1Q1Gp+01BO1O2S8kQ1HQ1NQ1EQ1OQ1HQ1PQ12p+01BO1O2Q1Qp+01BO1O2S8lQ1OQ6cQ8_O2O2O2O2Q1DQ11Q1Gp+01BO1Q1}fTO1O2S8mQ1UQ1>Q1OQ1}fTO1Q5WQ2lQ1>Q5XQ1}fTO1Q1|Q1@p+01BO1O1S8nO2Q1OQ3?Q1EQ8nQ1}fTO1O2O2S8oQ1EQ3?Q1EQ1}fTO1Q8nO2O2n0100000020000S8pO1O2Q1OQ1Gp+01BO1Q1;p+01BO1O2S8qO3O2S8rO2pB012HQ3QQ1>Q8jQ1>Q1DQ11Q8kQ1HQ1NQ1EQ8lQ1OQ4zQ8_O2O2O2O2Q8rO2pB012HQ5XQ1}fSO1Q6lO2S8sQ2lQ2lQ1UQ1>Q2lQ1>f0Q1OQ3?Q1EQ6yQ1}fUO1O2O2S8tQ1EQ3?Q1EQ1}fUO1Q6yO2O2n0100000020000Q8tO3f0Q26Q1>Q1EQ3;fTO1f:O2S8uO2Q1UQ1>f5Q8uO3S8veS8wQ8vQ26Q1>Q4PQ31fUO1Q4QO2S8xO2Q1UQ1>f;Q8xO3S8yeS8zQ8yQ6vQ6xf0Q1}fWO1Q1|Q1@p+01EO1O1S8{O2pB212;pB212IpB212PQ8wQ8vQ8zQ8yQ6{Q6|f0Q8{Q1}fWO1O2pB212;pB212IpB212Pn0112Y01020101pB212YQ1UQ1>Q2lQ1>Q8sQ1OQ3?Q1EQ6lQ1}fSO1O2O2S8|Q1EQ3?Q1EQ1}fSO1Q6lO2O2n0100000020000Q8|O3Q3QQ1>Q8oQ1>Q1DQ11Q1EQ1}fUO1Q1Gp+01CO1O2Q1HQ1NQ1EQ1OQ1HQ1PQ12p+01CO1O2Q1Qp+01CO1O2Q1OQ1HQ1PQ1OQ38Q1EQ7Ef6O2O2O2Q1EQ31fUO1Q70O2O2O2O2O2S8}Q1DQ11Q1Gp+01CO1Q1}fUO1O2S8~Q1UQ1>Q1OQ1}fUO1Q5Wf0O1O2Q1OQ1Gp+01CO1Q1;p+01CO1O2S90O3O2O2pB012HQ3QQ1>Q8oQ1>Q1DQ8}Q1DQ8~Q1UQ1>Q1OQ1}fUO1f0O2Q90O3O2O2pB012HQ4`Q11Q8kQ1HQ1NQ1EQ8lQ1OQ1HQ1PQ8bO2Q8_O2O2O2O2Q1DQ8mQ1UQ1>Q1OQ1}fTO1Q8oO2Q8qO3S91O2Q8wQ8vQ8zQ8yQ7@Q7Bf0f=Q3:p+01EO1Q3;fWO1Q1}Q1~p+01EO1O1S92Q3;Q1~p+01EO1O1Q31Q1~p+01EO1O1Q7DQ31fWO1f8Q3<Q1@p+01EO1O1Q1Qp+01EO1Q12p+01EO1Q1Gp+01EO1Q1}fWO1f2f:fZf[f\f^fROEpB212;pB212IpB212PQ4`Q8mQ91Q8wQ8vQ8zQ8yQ7HQ7If0Q92Q1}fWO1Q1Gp+01EO1f[f?O5pB212;pB212IpB212PQ8wQ8vQ8zQ8yQ7KQ7Mf0Q1;p+01EO1Q1Gp+01EO1Q8{Q1}fWO1f]O5pB212;pB212IpB212PO4O4Q5WQ8oO1Q7NQ8oQ8wQ8vQ8zQ8yQ7QQ7Sf0Q1Gp+01EO1Q92Q1;p+01EO1Q1}fWO1Q8{f[f]f>f?p+01AO:pB212;pB212IpB212PO2O6Q8pf0O6pB212_Q5WQ8jO1Q7NQ8jQ8eQ8dQ8gQ8fQ7UQ7Wf0Q11Q1[Q31Q1~p+01DO1O1S93O2Q11Q1EQ31fVO1Q7ZO2Q53O2Q7Zf<Q3:p+01DO1Q1}fVO1Q31fVO1Q3;fVO1Q1}Q1~p+01DO1O1Q3;Q1~p+01DO1O1Q93Q12p+01DO1f7Q8hf2f5f8f9f[f]fQf>fbp+01AOHpB212;pB212IpB212PO2O6Q2lQ1>Q5Xf4Q6~O2Q8jQ1EQ38Q1Ef4Q6~O2O2n0100000020000f0O6pB212`pB212apB212bpB212cpB2123Q5WQ8RO1Q7NQ8RQ8NQ8MQ7^Q7_f0Q5eQ31fPO1f2O3pB212;pB212IO2O6pB212dpB212epB212fpB212gpB212JQ1DQ11Q1EQ1FQ7aQ1EQ3;fIO1Q4YO2S94Q1}fIO1Q5WQ2lQ1>Q5XQ94Q3<Q1@fvO1O1S95O2Q1OQ38Q1EQ95Q94O2O2Q1EQ38Q1EQ94Q95O2O2n0100000020000O1Q5WQ2lQ1>Q5XQ1}fIO1Q1|Q1@fvO1O1S96O2Q1OQ3?Q1EQ96Q1}fIO1O2O2Q1EQ3?Q1EQ1}fIO1Q96O2O2n0100000020000O1Q7gQ7hfIO1Q1EQ4|Q13Q16O1Q5WQ1EQ31fIO1Q4|Q4YQ4QO2O2O1S97O2Q13Q16O1O2O2Q97Q3UfHO1Q7kfIO1O8S98O1S99Q1GfvO1O2Q1HQ1NQ1EQ1OQ1HQ1PQ12fvO1O2Q1QfvO1O2S9:Q1OQ1HQ1PQ1RQ98O1O2Q1SQ98O1O2O2O2O2Q1DQ11Q1GfvO1Q99O2Q1UQ1>Q1OQ99Q1VQ98O1O2Q1OQ1GfvO1Q1;fvO1O2S9;O3O2O2S9<eQ9<eQ1DQ11Q1EQ1FQ3RQ1@fvO1fIQ3UfHO1O3S9=O1S9>Q1GfvO1O2Q1HQ1NQ1EQ9:Q1OQ1HQ1PQ1RQ9=O1O2Q1SQ9=O1O2O2O2O2Q1DQ11Q1GfvO1Q9>O2Q1UQ1>Q1OQ9>Q1VQ9=O1O2Q9;O3O2O2epB012hpB012if1f0O2n2001000010121000000pB012OpB012jf1f0O2n2001000010121000000pB012OpB012kf1f0O2n2001000010121000000pB012OpB012lf1f0O2n2011000010121000000pB012OpB012mf1f0O2n2011000010121000000Q1DQ11Q1EQ1FQ3RQ1@fbO1f5Q3Uf4O1O3S9?O1S9@Q1GfbO1O2Q1HQ1NQ1EQ1OQ1HQ1PQ12fbO1O2Q1QfbO1O2Q1OQ1HQ1PQ1RQ9?O1O2Q1SQ9?O1O2O2O2O2Q1DQ11Q1GfbO1Q9@O2Q1UQ1>Q1OQ9@Q1VQ9?O1O2Q1OQ1GfbO1Q1;fbO1O2O3O2O2epB012DpB012EpB012FpB012GpB012ApB012@f1f0O2Q1UQ1AQ2sO1Q2tQ2AQ1{Q1EQ1|Q1@fZO1O1Q1}Q1~fZO1O1O2O1O1Q1@fZO1Q1~fZO1O3S9AQ2uQ2sg04gVS9BO2O3Q2wQ9BO1Q3hpB012FpB012Gi2n1sn0112301051012n1112n1112n2112n12B00f;f:f6f5O4Q9Af;O6Q1AQ1Bp-0Q1AQ2sQ1AQ1BO1Q9AQ2sQ1AQ1BO1f0Q2jQ1BO1Q2uQ1BQ3RQ1@f\O1f0Q3SO3O2Q2uQ1BQ3RQ1@f\O1f0Q3TO3O2Q2uQ1BQ3RQ1@f]O1f1Q3Uf0O1O3O2Q2jQ1BO1n0112300051012?1012@1012@2012@12B00Q2jQ1BO1n10112100021012300Q1DQ11Q1EQ1Ff0O1Q1Gf[O1O2Q1HQ1NQ1EQ1OQ1HQ1PQ12f[O1O2Q1Qf[O1O2Q1TO2O2O2Q1DQ11Q1Gf[O1Q1Ff0O1O2Q1UQ1>Q1WQ1OQ1Gf[O1Q1;f[O1O2O3O2O2S9CQ1Xn10112100021112200eQ1AQ1Bp-0Q1CfZO1Q9CQ1Xn10112100021112200ei2o4HB0epB212oi2p3HO0pB212pi2q3HI0pB212qi2r3HE0pB212ri2s3HL0pB212spB212DpB212Ei2t5Hout0pB212ti2u4Hin0pB212ui2v3Hb0pB212vpB012FpB012Gf1f0O2n2001000010121000000pB012OpB012>f1f0O2n2001000010121121000i2w1epB212wi2x4HcwfpB212xi2y2_HpB012yi2z5HbitspB012zf1f0O2n2011000010121000000pB012Oi2{8Haout258pB012{f1f0O2n2011000010121000000pB012Oi2|5Hain6pB012|f1f0O2n2011000010121000000pB212Oi2}5HwalkpB012}pB0120f1f0O2n2001000010121121000pB212wi2~5HaoutpB012~i304HainpB0130i314HtblpB0131i323HwfpB0132i331apB0133o").
Qed.

(* ==========================================================================
   13.  LEN and its fallthroughs, under two named residuals.

   [Hsel] is the slow-decode selected-entry contract: the root half is
   provable (masked index + [if_wf_tbl]'s in-range width clause);
   the chained half needs the NAMED OPEN residual
   [SubTblPointersBelowUsed] (Spec/PngModel/GtUsedBits.v)
   — the sub-table-pointer range fact.  It is a
   Section premise, like [DynTblOk] itself.
   ========================================================================== *)

Section CostSweep.

Variable Hdyn : DynTblOk.

Variable Hsel : forall q h b2 nb,
    ReachSt q -> h_mode (s_hdr (q_st q)) = M_LEN ->
    inf_decode sub_len (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
               (t_lenbits (s_tab (q_st q))) (q_br q) = DecOk h b2 nb ->
    1 <= nb
    /\ 0 <= c_val h
    /\ (c_op h <> 0 -> Z.land (c_op h) 32 = 0 -> Z.land (c_op h) 64 = 0 ->
        3 <= c_val h
        /\ c_val h + Z.shiftl 1 (Z.land (c_op h) 15) - 1 <= 258).

Lemma cost_LEN :
  forall q, ReachSt q -> h_mode (s_hdr (q_st q)) = M_LEN ->
  CostStep q (inf_LEN q).
Proof.
  ltac2:(KReplay.run1 (kr_t_GtDecCost ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3g001PS10g04i:S11f0O1g004]S12g0057S13g006US14g0083S15g009PS16f1O1O1O1g04j[S17O3f1Q11f2O1g00UBS18g04l9S19f3O1g04m^S1:f3O1g00=hS1;f4g04oCS1<f4O1O2f0Q19f5O1Q1:f6O1f1Q19f7O1Q19f8Q1;f9Q1<f9O1O2f0g050bS1=fPO1g00@^S1>g00DSS1?g00C7S1@fQO1O1g00PVS1Ag00ZYS1BQ1BQ1Bg00Z4S1CQ1Cg00Q4S1DO1O1S1EO1S1FO1O1O1S1GO2g00GQS1HQ18Q1>g00A:S1Ig00GoS1JQ1@fSO1f0O2S1KO2g010^S1LQ1KQ1AQ1CQ1CQ1CQ1CQ1CQ1CQ1EO1S1MO1O1S1NO1S1OO1O1O1S1PO2O2i201jpB1120Q1>Q1Ig00F2S1QQ1@fSO1O1O2Q1HQ18Q1>Q1Ig052BS1Rg053_S1SQ16fUO1O1S1Tf0O2S1UO2Q1LQ1UQ1PO2O2pB1120Q18Q1>Q1Ig055<S1VQ1TO1S1WO2Q1>Q1Wg056[S1XQ1TO1O2O2Q18Q1>Q1Ig058:S1YQ1SQ16fVO1O1S1ZO1S1[O2Q1>Q1[Q1XQ1ZO1O2O2Q12Q1Hg059YS1\g05;7S1]Q16fWO1O1O1Q1AQ1DO1O3Q1>Q1Ig00LFS1^g00MfS1_Q16fXO1O1O1O2Q1>g00Y7S1`g01YES1aQ1AQ1MO1S1bg00AXS1cQ1@fYO1O1O2Q1?Q1@fYO1O1O2Q1AQ1CQ1CQ1CQ1CQ1BQ1CQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1DO1O1S1dO1S1eO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1fO1O1O1S1gO1O1O1O1S1hO2Q1>g00ILS1ig00JjS1jfZO1O1Q1AQ1BQ1BQ1BQ1fO1O1O1O1S1kO2g05<Tg05>6g05?TS1lQ16f[O1O1O1O1Q1>Q1Ig05A1Q1lQ16f\O1O1O1O2Q1>Q1Ig05BOQ1lQ16f]O1O1O1O2Q1>Q1Ig05CmQ1lQ16f^O1O1O1O2g05ELS1mg05FmS1nQ1]Q16f_O1O1O1O1Q1HQ18Q1>Q1Ig05HLS1oQ1jfaO1f0O2S1pO2Q1LQ1pQ1PO2O2pB1120g004CS1qQ12Q1HQ1YQ1SQ16faO1O1S1rO1S1sQ1XQ1rO1O3Q12Q1HQ1sQ1VQ1rO1O3O2Q1>Q1iQ1jfbO1O1g05IiS1tfbO1O2Q1>Q1tfcO1Q1kO2Q1>Q1?Q1@fdO1O1Q1`Q1aQ1bg00XZS1ug05KFfdO1Q1cQ1@fdO1O1O2O2Q1GO2O2Q1LQ1QQ1@feO1O1g00dPS1vQ1AQ1CQ1DO1O1S1wQ1?Q1@feO1O1O2O2g05LbQ1nQ1]Q16ffO1O1O1O1Q12g00nSS1xg05NHQ1SQ16fgO1O1O1g02UOS1yO3Q12Q1HQ1XQ1SQ16fhO1O1O1Q1IO3pB1000fGQ1=fhO1Q18Q1>Q1IQ1cQ1@fiO1O1O2Q18Q1>Q1IQ1?Q1@fiO1O1O2Q1>Q1IQ1iQ1jfiO1O1O2O2Q1;fjQ1<fjO1O2f0Q1>Q1IQ1cQ1@fkO1O1O2Q18Q1>Q1IQ1?Q1@flO1O1O2Q1>Q1IQ1iQ1jflO1O1O2O2Q18Q1>Q1IQ1?Q1@fmO1O1O2Q1>Q1IQ1iQ1jfmO1O1O2Q1;fnQ1<fnO1O2f0Q1>Q1IQ1?Q1@foO1O1O2Q1>Q1IQ1iQ1jfpO1O1O2Q1Hg05OgQ1>Q1IQ1JQ1@frO1f0O2S1zO2S1{Q1LQ1zQ1PO2fOf0O1O3pB0120Q1HQ1{pB1120g05PBfrfkg03DLQ12Q13g05QcS1|frO1Q17O3Q1qQ12Q13Q1|frO1g01SCO3Q1qQ12Q13Q1|frO1g00U]S1}O3Q1qQ12Q13Q1|frO1g00[>S1~O3Q1qQ12Q13Q1|frO1g00\\S20O3Q1qQ12Q13Q1|frO1g00^:S21O3Q12Q13Q1|frO1g05SAS22O3O2O2O2O2O2fpO3O3g05T_frO1Q18g03POS23g05VCS24fsO1O1Q18g05WfS25g05YGS26Q16fsO1g05ZeS27Q1]Q16fsO1O1S28O1O2S29O1Q18g05\FS2:Q26Q16fsO1g05]hS2;Q28O1O2O1Q18g02KES2<g03XMS2=Q24fsO1O1S2>O1Q18g02M0S2?Q2>O1Q18g043MS2@Q2>O1Q18Q18Q1>Q1AQ1DO1g05_JS2AQ28O1S2BO2Q1>Q2BQ1AQ1eO1S2CO2O2Q18Q18Q1>Q1AQ1DO1g05`kS2DQ28O1S2EO2Q1>Q2EQ2CO2O2g05bMS2FQ29Q2BO2O2O2O2O2O2O2O2Q1;ftQ1<ftO1O2f0Q23Q24fuO1O1Q18Q25Q26Q16fvO1Q27Q1]Q16fvO1O1S2GO1O2S2HO1Q18Q2:Q26Q16fvO1Q2;Q2GO1O2O1Q18Q2<Q2=Q24fvO1O1S2IO1Q18Q2?Q2IO1Q18Q2@Q2IO1Q18Q18Q1>Q1AQ1DO1Q2AQ2GO1S2JO2Q1>Q2JQ2CO2O2Q18Q18Q1>Q1AQ1DO1Q2DQ2GO1S2KO2Q1>Q2KQ2CO2O2Q2FQ2HQ2JO2O2O2O2O2O2O2O2Q18Q25Q26Q16fwO1Q27Q1]Q16fwO1O1S2LO1O2S2MO1Q18Q2:Q26Q16fwO1Q2;Q2LO1O2O1Q18Q2<Q2=Q24fwO1O1S2NO1Q18Q2?Q2NO1Q18Q2@Q2NO1Q18Q18Q1>Q1AQ1DO1Q2AQ2LO1S2OO2Q1>Q2OQ2CO2O2Q18Q18Q1>Q1AQ1DO1Q2DQ2LO1S2PO2Q1>Q2PQ2CO2O2Q2FQ2MQ2OO2O2O2O2O2O2O2Q1;fxQ1<fxO1O2f0Q25Q26Q16fyO1Q27Q1]Q16fyO1O1O1O2O1Q18Q2:Q26Q16fzO1Q2;Q1]Q16fzO1O1S2QO1O2O1Q18Q2<Q2=Q24fzO1O1S2RO1Q18Q2?Q2RO1Q18Q2@Q2RO1Q18Q18Q1>Q1AQ1DO1Q2AQ2QO1S2SO2Q1>Q2SQ2CO2O2Q18Q18Q1>Q1AQ1DO1Q2DQ2QO1S2TO2Q1>Q2TQ2CO2O2Q2FQ26Q16fzO1Q27Q2QO1O2Q2SO2O2O2O2O2O2O2Q18Q2:Q26Q16f{O1Q2;Q1]Q16f{O1O1S2UO1O2O1Q18Q2<Q2=Q24f{O1O1S2VO1Q18Q2?Q2VO1Q18Q2@Q2VO1Q18Q18Q1>Q1AQ1DO1Q2AQ2UO1S2WO2Q1>Q2WQ2CO2O2Q18Q18Q1>Q1AQ1DO1Q2DQ2UO1S2XO2Q1>Q2XQ2CO2O2Q2FQ26Q16f{O1Q27Q2UO1O2Q2WO2O2O2O2O2O2Q1;f|Q1<f|O1O2f0Q2:Q26Q16f}O1Q2;Q1]Q16f}O1O1O1O2O1Q18Q2<Q2=Q24f~O1O1S2YO1Q18Q2?Q2YO1Q18Q2@Q2YO1Q18Q18Q1>Q1AQ1DO1Q2AQ1]Q16f~O1O1S2ZO1S2[O2Q1>Q2[Q2CO2O2Q18Q18Q1>Q1AQ1DO1Q2DQ2ZO1S2\O2Q1>Q2\Q2CO2O2Q2FQ26Q16f~O1Q27Q2ZO1O2Q2[O2O2O2O2O2O2Q18Q2<Q2=Q24p+01@O1O1S2]O1Q18Q2?Q2]O1Q18Q2@Q2]O1Q18Q18Q1>Q1AQ1DO1Q2AQ1]Q16p+01@O1O1S2^O1S2_O2Q1>Q2_Q2CO2O2Q18Q18Q1>Q1AQ1DO1Q2DQ2^O1S2`O2Q1>Q2`Q2CO2O2Q2FQ26Q16p+01@O1Q27Q2^O1O2Q2_O2O2O2O2O2Q1;p+01AQ1<p+01AO1O2f0Q2<Q2=Q24p+01BO1O1O1Q18Q2?Q2=Q24p+01CO1O1S2aO1Q18Q2@Q2aO1Q18Q18Q1>Q1AQ1DO1Q2AQ1]Q16p+01CO1O1S2bO1S2cO2Q1>Q2cQ2CO2O2Q18Q18Q1>Q1AQ1DO1Q2DQ2bO1S2dO2Q1>Q2dQ2CO2O2Q2FQ26Q16p+01CO1Q27Q2bO1O2Q2cO2O2O2O2O2Q18Q2?Q2=Q24p+01DO1O1S2eO1Q18Q2@Q2eO1Q18Q18Q1>Q1AQ1DO1Q2AQ1]Q16p+01DO1O1S2fO1S2gO2Q1>Q2gQ2CO2O2Q18Q18Q1>Q1AQ1DO1Q2DQ2fO1S2hO2Q1>Q2hQ2CO2O2Q2FQ26Q16p+01DO1Q27Q2fO1O2Q2gO2O2O2O2Q1;p+01EQ1<p+01EO1O2f0Q2?Q2=Q24p+01FO1O1O1Q18Q2@Q2=Q24p+01GO1O1O1Q18Q18Q1>Q1AQ1DO1Q2AQ1]Q16p+01GO1O1S2iO1S2jO2Q1>Q2jQ2CO2O2Q18Q18Q1>Q1AQ1DO1Q2DQ2iO1S2kO2Q1>Q2kQ2CO2O2Q2FQ26Q16p+01GO1Q27Q2iO1O2Q2jO2O2O2O2Q18Q2@Q2=Q24p+01HO1O1O1Q18Q18Q1>Q1AQ1DO1Q2AQ1]Q16p+01HO1O1S2lO1S2mO2Q1>Q2mQ2CO2O2Q18Q18Q1>Q1AQ1DO1Q2DQ2lO1S2nO2Q1>Q2nQ2CO2O2Q2FQ26Q16p+01HO1Q27Q2lO1O2Q2mO2O2O2Q1;p+01IQ1<p+01IO1O2f0Q2@Q2=Q24p+01JO1O1O1Q18Q18Q1>Q1AQ1DO1Q2AQ1]Q16p+01KO1O1S2oO1S2pO2Q1>Q2pQ2CO2O2Q18Q18Q1>Q1AQ1DO1Q2DQ2oO1S2qO2Q1>Q2qQ2CO2O2Q2FQ26Q16p+01KO1Q27Q2oO1O2Q2pO2O2O2Q18Q18Q1>Q1AQ1DO1Q2AQ1]Q16p+01LO1O1S2rO1S2sO2Q1>Q2sQ2CO2O2Q18Q18Q1>Q1AQ1DO1Q2DQ2rO1S2tO2Q1>Q2tQ2CO2O2Q2FQ26Q16p+01LO1Q27Q2rO1O2Q2sO2O2Q1;p+01MQ1<p+01MO1O2f0Q18Q1>Q1AQ1DO1Q2AQ1]Q16p+01NO1O1O1S2uO2Q1>Q2uQ2CO2O2Q18Q18Q1>Q1AQ1DO1Q2DQ1]Q16p+01OO1O1S2vO1S2wO2Q1>Q2wQ2CO2O2Q2FQ26Q16p+01OO1Q27Q2vO1O2Q2AQ2vO1O2O2Q18Q18Q1>Q1AQ1DO1Q2DQ1]Q16p+01PO1O1S2xO1S2yO2Q1>Q2yQ2CO2O2Q2FQ26Q16p+01PO1Q27Q2xO1O2Q2AQ2xO1O2Q1;p+01QQ1<p+01QO1O2f0Q18Q1>Q1AQ1DO1Q2DQ1]Q16p+01RO1O1O1S2zO2Q1>Q2zQ2CO2O2Q2FQ26Q16p+01SO1Q27Q1]Q16p+01SO1O1S2{O1O2Q2AQ2{O1O2g03J7S2|g05d9S2}Q1AQ1CQ1BQ1DO1O1S2~O1S30Q1cQ1@p+01TO1O1S31O2Q2}Q1AQ1CQ1BQ1OO1O1O1S32Q1iQ1jp+01TO1O1S33O2O2S34Q1xg00R7S35Q1xf0O2S36Q12Q1xQ2|Q2}Q30Q1cQ1@p+01UO1O1O2Q2}Q32Q1iQ1jp+01UO1O1O2O2f0O3Q1xQ12Q1xQ2|Q2}Q30Q1cQ1@p+01WO1O1O2S37Q2}Q32Q1iQ1jp+01WO1O1O2S38O2f0O3Q1;p+01XQ1xg019fS39f1g03YoS3:g03ZQS3;Q39g03\4S3<g05dVS3=Q1JQ1@p+01XO1O1g05f:S3>Q1@p+01XO1O1Q1cQ1@p+01XO1O1S3?Q1oQ1jp+01XO1O1g01[BS3@Q1jp+01XO1O1Q1iQ1jp+01XO1O1S3AQ1tp+01XO1Q1XQ1SQ16p+01XO1O1S3BO1Q1YQ3BO1Q1VQ3BO1Q1RQ3BO1Q26Q16p+01XO1Q27Q1]Q16p+01XO1O1S3CO1O2S3DQ26Q16p+01XO1Q2;Q3CO1O2Q2AQ3CO1S3EQ2DQ3CO1Q1\Q3CO1g05gYS3FQ16g05i7S3Gp+01XO1O1S3HO1g05jXS3IQ3HO1OBO1g01;GS3JQ13Q10Q1|g05l6S3Kg05mTS3LQ10g05o8S3Mf0O1g060ZS3Ng01>ES3Og01HdS3PQ3Gp+01YO1g0629S3Qg063YS3RQ16Q3Gp+01YO1O1S3Sg0659S3Tf0O1O2g03cgS3Uf0O1O2O2g066[S3VQ1JQ1@p+01YO1O1S3Wg03bAS3Xf0O1g0687S3Yf0O1Q1QQ1@p+01YO1O1Q1?Q1@p+01YO1O1O5O2g069WS3Zg06;3S3[f0O1g03]XS3\f0O1g03eIS3]f0O1O3S3^O2S3_g01<hS3`Q3_g00:lS3aO2g01V?S3bQ3NQ3OQ3PQ3Gp+01ZO1Q3QQ3RQ16Q3Gp+01ZO1O1S3cQ3Tf1O1O2Q3Uf1O1O2O2Q3VQ1JQ1@p+01ZO1O1S3dQ3Xf1O1Q3Yf1O1Q1QQ1@p+01ZO1O1S3eQ1?Q1@p+01ZO1O1S3fO5O2Q3ZQ3[f1O1Q3\f1O1Q3]f1O1O3S3gO2f0O2i211xi221mn011210003000010122O1S3hO1Q3hQ3hQ3hQ3hQ3hQ3hQ3hQ3hQ3hQ3hQ3hQ3PQ3hg06<TS3iQ16Q3hO1g035kS3jQ1DO1O2O2Q3hQ3hQ3hQ3hQ3hQ3hQ3hQ3hQ3hQ3hQ3hQ3hQ3hQ3hQ3hQ3hQ3hQ3hQ3hQ3hn01121000P0101010101010101010101010101010101010101010101010101010101010101O1g06>4S3ki231yn10112100021112300g06?US3lQ39g06A2S3mg06BTS3nQ3DQ3EQ1@p+01XO1O4S3oQ1xQ39g017kS3pg02N[S3qf2O1Q1IO2S3rQ3JQ3`Q3OQ3PQ3Pp+01[Q3iQ16p+01[O1Q1IO2O2S3sg06D3S3tQ3iQ16Q3sO1Q1`Q1If0O2S3uO2g02c^S3vf2O1O2O2f1O2S3wQ22O2O1Q1xQ39g017MS3xQ3pg015nS3yQ3qf2O1Q1AQ1NO1S3zO2Q1IO2O1S3{Q3JQ3`Q3PQ3wQ3iQ16Q3wO1S3|Q3jQ1DO1O2O2Q3aO2O1Q1xQ39Q3xQ3pQ3yQ3qf2O1Q1AQ1OO1S3}O2Q1IO2O1S3~Q3JQ3bQ3wg0335S40O2O1g06EUS41Q3`Q3PQ3wg06G7S42Q3|Q3yQ3qf2O1Q2CO2S43O2O2Q1}O2O1n0100000020001n0100000020101n0100000020001g01P?S44Q3OQ3Pp+01YQ3iQ16p+01YO1Q1IO2O2f0O2O1Q3ki241hi252b'i262nbn011210003311241251261012500n0100000020101O2i275HgatepB1127f1Q12Q1xQ2|Q2}Q30Q1cQ1@p+01VO1O1O2Q2}Q32Q1iQ1jp+01VO1O1O2O2S45g00o3S46O3g06HXQ37Q38f0O3Q18Q12Q1xQ37Q46O3Q12Q1xQ38Q46O3O2Q18Q12Q1xQ2}Q30Q3?O2Q46O3Q12Q1xQ2}Q32Q3AO2Q46O3Q1;p+01YQ3:Q3;Q39Q3<Q3=Q3WQ3>Q1@p+01YO1O1Q1cQ1@p+01YO1O1Q1oQ1jp+01YO1O1Q3@Q1jp+01YO1O1Q1iQ1jp+01YO1O1Q1tp+01YO1Q1XQ1SQ16p+01YO1O1S47O1Q1YQ47O1Q1VQ47O1Q1RQ47O1Q26Q16p+01YO1Q27Q1]Q16p+01YO1O1S48O1O2S49Q26Q16p+01YO1Q2;Q48O1O2Q2AQ48O1S4:Q2DQ48O1Q1\Q48O1Q3FQ3SO1Q3IQ3SO1OBO1Q3JQ13Q10Q1|Q3KQ3LQ10Q3Mf0O1Q3NQ3OQ3PQ3Gp+01ZO1Q3QQ3RQ3cQ3Tf0O1O2Q3Uf0O1O2O2Q3VQ3dQ3Xf0O1Q3Yf0O1Q3eQ3fO5O2Q3^O2S4;Q3`Q4;Q3aO2Q3bQ3NQ3OQ3PQ3Gp+01[O1Q3QQ3RQ16Q3Gp+01[O1O1Q3Tf1O1O2Q3Uf1O1O2O2Q3VQ1JQ1@p+01[O1O1Q3Xf1O1Q3Yf1O1Q1QQ1@p+01[O1O1Q1?Q1@p+01[O1O1S4<O5O2Q3gO2f0O2n011210003000010122O1S4=O1Q4=Q4=Q4=Q4=Q4=Q4=Q4=Q4=Q4=Q4=Q4=Q3PQ4=Q3iQ16Q4=O1Q3jQ1DO1O2O2Q4=Q4=Q4=Q4=Q4=Q4=Q4=Q4=Q4=Q4=Q4=Q4=Q4=Q4=Q4=Q4=Q4=Q4=Q4=Q4=n01121000P0101010101010101010101010101010101010101010101010101010101010101O1Q3kn10112100021112300O2f0Q12Q1xQ2}Q30Q1cQ1@p+01ZO1O1S4>O2Q46O3Q12Q1xQ2}Q32Q1iQ1jp+01[O1O1O2Q46O3Q1HQ1HQ18Q12Q1xQ2}f1f0O2Q46O3Q1>f2f1O2pB1000S4?Q1>f1f0O2Q12Q1xQ2}f2f1O2Q46O3S4@pB1000Q4@Q1>f3f2O2pB1000g06I;f1f0O2f1n2001000000120000000pB0122i281npB0128S4AQ1HQ1HQ4?pB1122pB1128S4Bf0Q30Q1cQ1@p+01]O1O1S4Cf2O3Q1>Q30Q4CO2Q4AQ4Bf0Q32Q1iQ1jp+01_O1O1S4Df3O3Q1>Q32Q4DO2g00_XS4EQ1>Q30g03R3S4FQ24p+01`O1O1O2Q18Q1>Q32g03SYS4GQ24p+01`O1O1O2S4HQ18Q18Q1>Q1Ig03`_S4IQ24p+01`O1O1S4JO2Q1>Q4JQ1AQ1CQ1CQ1CQ1BQ1CQ1DO1O1S4KO1S4LO1S4MO1O1S4NO2O2S4OQ18Q18Q1>Q1AQ1DO1g03g0Q24p+01`O1O1S4PO2Q1>Q4PQ2CO2O2S4QQ18Q18Q1>Q1AQ1DO1g03hUQ24p+01`O1O1S4RO2Q1>Q4RQ2CO2O2S4SQ18Q12Q1Hg03j;Q24p+01`O1O1Q1AQ1DO1O3S4TQ18Q18Q1>Q1Ig03k]Q24p+01`O1O1S4UO2Q1>Q4Ug03m@Q24p+01`O1O1S4VO2O2S4WQ18Q18Q1>Q1Ig03ncQ24p+01`O1O1S4XO2Q1>Q4XQ4VO2O2S4YQ18Q1HQ18Q1>Q1Ig040FQ24p+01aO1f0O2S4ZO2Q1LQ4ZQ1PO2O2i291ipB1129S4[Q18Q1HQ18Q1>Q1Ig041iQ24p+01aO1f0O2S4\O2Q1LQ4\Q1PO2O2pB1129S4]Q18Q2<Q2=Q24p+01`O1O1S4^O1S4_Q18Q2?Q4^O1S4`Q2@Q4^O1S4aO2S4bO2S4cO2S4dO2S4eO2S4fO2S4gO2S4hO2S4iO2S4jO2S4kO2f2Q4EQ4HQ4kf0Q4EQ4OQ4jg03=DS4lQ1wQ1?Q1@p+01`O1O1S4mO2Q1LQ1IQ1wO2S4nQ1>Q1IQ1?Q1@p+01aO1O1S4oO2S4pQ1LQ1IQ1vQ1wQ1?Q1@p+01bO1O1S4qO2O2pB1000pB1000Q1>Q1IQ1wO2S4rg00`lS4sg03=lS4tQ1wQ1?Q1@p+01cO1O1S4uf1O3pB0000i2:2HapB012:Q4rQ4sQ1>Q1IQ1vQ1wQ4uO2S4vO2pB1000pB112:Q1Hg00eTS4wg00f4S4xO1g00f`S4yQ4xO1g011ZS4zQ1Hf1O2S4{g00g^S4|Q1HO1g0128S4}g00h`S4~Q1HO1g00iKS50g00ijS51Q51g00jJS52g00h<S53Q4~Q1HO1Q50Q51Q51Q52g00jjS54Q1Hg00kUS55Q1HQ1IO2S56g012\S57g013CS58Q1HQ1DO2S59O4g00l_S5:O7S5;g013fS5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ59Q57Q55Q1HQ1GO2O4Q5:O7Q5<Q51O1g014fS5=Q4~Q1HO1Q50Q51Q51Q52Q5;Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ59Q57Q55Q1HQ4NO2O4Q5:O7O7O8O8g00m?Q4~Q1HO1Q52O2S5>g00maf0f2Q35Q1xQ46O2Q12Q1xg00oSf0f2O2Q46O3dg010?Q1HQ1If1O3O4S5?i2;4__ffpB212;i2<8__varmappB212<i2=5__witpB212=i2>4__x1pB012>Q1HQ1>Q1If0O2S5@Q1>f1Q1GO2Q18Q1>Q1If2O2S5AQ1>f2Q4NO2O2pB1000pB1000pB112>f0Q4ufbp+01AO3i2?7__arithpB212?i2@7__sat40pB212@i2A7__sat41pB212AQ4OeQ4EQ4QQ4ifAQ4EQ4SQ4hf=Q4EQ4TQ4gfwQ4EQ4WQ4ffxQ4EQ4YQ4efyQ4EQ4[Q4df|Q4EQ4]Q4cfzQ4EQ4_Q4bfMQ4EQ4`Q4afIfEO4O4O4O4O4O4O4O4O4O4O4O4g03NkQ24p+01`O1O1Q4lQ1wQ4oO2Q4nQ1>Q1IQ4qO2S5BQ1LQ1IQ4vO2pB1000pB1000Q4rQ4sQ4tQ1wQ1?Q1@p+01dO1O1S5Cf1O3pB0000pB012:Q4rQ4sQ1>Q1IQ1vQ1wQ5CO2S5DO2pB1000pB112:Q1HQ1Hg01^HS5EQ4xg01`\S5Fg01aHS5GQ1Hg01_TS5HQ1Hg01b1S5IQ5Ig01`=S5JO1O1S5KO2S5LQ5GQ1HQ5HQ1HQ5IQ5JO1O2g04^]S5MQ1Hg04_FS5NQ1HQ1bO2Q5HQ1HQ5JO2S5OO3O3O3g01bPS5PO2Q4wQ4xO1O3Q4yQ4xO1g014HS5QQ1HQ4zQ1Hf2O2S5Rf1g00g@S5SQ1HO1O4S5TQ4|Q1HO1Q4}Q4~Q1HO1Q50Q51Q51Q52Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ56Q57Q58Q1HQ1CQ1DO1O2S5UO4Q5:O7S5VQ5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1Hg01\_S5WQ1Hg01]BS5XQ1HQ55Q1HQ1bO2S5YQ59O3Q5UO3S5ZQ57Q55Q1HQ1hO2O4Q5:O7Q5<Q51O1Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ59Q57Q55Q1HQ1AQ1gO1S5[O2O4Q5:O7O8O8Q5>Q5?pB212;pB212<pB212=pB012>i2B4__x2pB012BQ1HQ1HQ1>Q1If1O2S5\Q1>Q1`Q1aQ1bf1O2f2O2S5]Q1hO2Q1>f2Q5[O2pB1000pB1000pB112>pB112Bf0Q5CQ1cQ1@p+01dO1O1fcfyO4pB212?pB212@pB212AQ1>Q4FQ24p+01aO1O1Q5[O2S5^eQ5^Q4lQ1wQ4qO2Q4nQ1>Q1IQ4uO2S5_Q1LQ1IQ5DO2pB1000pB1000Q4rQ4sQ4tQ1wQ1?Q1@p+01eO1O1S5`f1O3pB0000pB012:Q4rQ4sQ1>Q1IQ1vQ1wQ5`O2O2pB1000pB112:Q1HQ4wQ4xO1Q4yQ4xO1Q4{Q4|Q1HO1Q4}Q4~Q1HO1Q50Q51Q51Q52Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ59Q57Q55Q1HQ1kO2O4Q5:O7S5aQ5<Q51O1Q5aO8Q5>Q5?pB212;pB212<pB212=pB012>Q1HQ1>f0Q1kO2Q1>f1Q1kO2pB1000pB112>f0Q1iQ1jp+01eO1O1fyO2pB212?pB212@pB212AQ1>Q4GQ24p+01bO1O1Q1kO2S5beQ5bg06I[Q24p+01cO1f2f\f1f0O5Q3:Q3;p-0Q3<Q24p+01cO1O1Q18Q1>Q1`Q1aQ1bQ3Xf0O1O2Q3Uf0O1O2S5cQ1`Q1aQ1bQ4FQ24p+01dO1O1O2Q4IQ24p+01dO1O1O2O2Q18Q1>Q3]f0O1Q4GQ24p+01dO1O1O2Q18Q18Q1>Q1IQ3Uf0O1O2Q1>Q3Uf0O1Q1AQ1dO1S5dO2O2Q18Q1>Q1IQ3Xf0O1O2Q18Q1>Q1IQ3]f0O1O2Q1>Q1IQ3Tf0O1O2O2O2O2S5eO2O2Q4sn10112100021112300g06KAQ24p+01dO1f3f]f2f1O5Q3:Q3;p-0Q3<Q24p+01dO1O1Q18Q1>Q1uQ3\f0O1g03_9S5fQ24p+01eO1O1S5gO2Q1aQ32Q1uQ1`Q1aQ1bQ4FQ24p+01eO1O1O2Q4IQ24p+01eO1O1O2Q5cO2O2O2Q18Q1>Q5gQ3\f0O1O2Q12Q1HQ1`Q3\f0O1Q3]f0O1O2S5hQ1`Q5gQ4GQ24p+01eO1O1O2O3O2O2Q4sn10112100021112300Q3<Q24p+01eO1O1Q3:Q3;O1Q35Q3:Q3;O1f0O2Q12Q3:Q3;O1Q3<Q24p+01fO1O1f0O3Q3:Q3;Q12Q3:Q3;O1Q3<Q24p+01hO1O1f0O3Q3:Q3;p-0f1Q18Q1>Q5cQ1`Q1aQ1bQ4FQ24p+01jO1O1O2Q4IQ24p+01jO1O1O2S5iO2Q18Q1>Q3]f0O1Q4GQ24p+01jO1O1S5jO2Q5eO2O2Q4sn10112100021112300Q3:Q3;p-0f2Q18Q1>Q1uQ3\f0O1Q5fQ24p+01kO1O1S5kO2Q1aQ32Q1uQ1`Q1aQ1bQ4FQ24p+01kO1O1O2Q4IQ24p+01kO1O1O2S5lQ5cO2O2O2Q18Q1>Q5kQ3\f0O1O2Q12Q1HQ5hQ1`Q5kQ4GQ24p+01kO1O1O2S5mO3O2O2Q4sn10112100021112300Q1;p+01kQ3:Q3;Q39f3Q3JQ13Q10Q1|Q3KQ3LQ10Q3Mf0O1Q3NQ3OQ3PQ3Gp+01lO1Q3QQ3RQ16Q3Gp+01lO1O1Q3Tf0O1O2Q3Uf0O1O2O2Q3VQ1JQ1@p+01lO1O1S5nQ3Xf0O1Q3Yf0O1Q1QQ1@p+01lO1O1Q1?Q1@p+01lO1O1S5oO5O2Q3^O2S5pQ3`Q5pQ3aO2Q3bQ3NQ3OQ3PQ3Gp+01mO1Q3QQ3RQ16Q3Gp+01mO1O1S5qQ3Tf1O1O2Q3Uf1O1O2O2Q3VQ1JQ1@p+01mO1O1S5rQ3Xf1O1Q3Yf1O1Q1QQ1@p+01mO1O1S5sQ1?Q1@p+01mO1O1S5tO5O2Q3gO2f0O2n011210003000010122O1S5uO1Q5uQ5uQ5uQ5uQ5uQ5uQ5uQ5uQ5uQ5uQ5uQ3PQ5uQ3iQ16Q5uO1Q3jQ1DO1O2O2Q5uQ5uQ5uQ5uQ5uQ5uQ5uQ5uQ5uQ5uQ5uQ5uQ5uQ5uQ5uQ5uQ5uQ5uQ5uQ5un01121000P0101010101010101010101010101010101010101010101010101010101010101O1Q3kn10112100021112300O2i2C2HKpB112Ci2D2HPpB112Di2E2EMpB112Ef1Q3;Q12Q3:Q3;O1Q3<Q24p+01iO1O1g04FcQ3;f0O2O3Q18Q1>Q1`Q1aQ1bQ3Xf1O1O2Q3Uf1O1O2Q5iO2Q18Q1>Q3]f1O1Q5jO2Q18Q18Q1>Q1IQ3Uf1O1O2Q1>Q3Uf1O1Q5dO2O2Q18Q1>Q1IQ3Xf1O1O2Q18Q1>Q1IQ3]f1O1O2Q1>Q1IQ3Tf1O1O2O2O2O2O2O2Q18Q1>Q1uQ3\f2O1Q5kO2Q1aQ32Q1uQ5lQ1`Q1aQ1bQ3Xf2O1O2Q3Uf2O1O2O2O2O2Q18Q1>Q5kQ3\f2O1O2Q12Q1HQ1`Q3\f2O1Q3]f2O1O2Q5mO3O2O2Q18Q1>Q1`Q1aQ1bQ3Xf3O1O2Q3Uf3O1O2Q1`Q1aQ1bQ1cQ1@p+01lO1O1O2Q5oO2O2Q18Q1>Q3]f3O1Q1iQ1jp+01lO1O1O2Q18Q18Q1>Q1IQ3Uf3O1O2Q1>Q3Uf3O1Q5dO2O2Q18Q1>Q1IQ3Xf3O1O2Q18Q1>Q1IQ3]f3O1O2Q1>Q1IQ3Tf3O1O2O2O2O2O2Q1;p+01mQ3JQ13Q10Q1|Q3KQ3LQ10Q3Mf4O1Q3NQ3OQ3PQ3Gp+01mO1Q3QQ3RQ5qQ3Tf4O1O2Q3Uf4O1O2O2Q3VQ5rQ3Xf4O1Q3Yf4O1Q5sQ5tO5O2Q3ZQ3[f4O1Q3\f4O1Q3]f4O1O3O2S5vQ3`Q5vQ3aO2Q3bQ3NQ3OQ3PQ3Gp+01nO1Q3QQ3RQ16Q3Gp+01nO1O1Q3Tf5O1O2Q3Uf5O1O2O2Q3VQ1JQ1@p+01nO1O1Q3Xf5O1Q3Yf5O1Q1QQ1@p+01nO1O1S5wQ1?Q1@p+01nO1O1S5xO5O2Q3ZQ3[f5O1Q3\f5O1Q3]f5O1O3O2f0O2n011210003000010122O1S5yO1Q5yQ5yQ5yQ5yQ5yQ5yQ5yQ5yQ5yQ5yQ5yQ3PQ5yQ3iQ16Q5yO1Q3jQ1DO1O2O2Q5yQ5yQ5yQ5yQ5yQ5yQ5yQ5yQ5yQ5yQ5yQ5yQ5yQ5yQ5yQ5yQ5yQ5yQ5yQ5yn01121000P0101010101010101010101010101010101010101010101010101010101010101O1O2f1Q1>Q1`Q1aQ1bQ3Xf5O1O2Q3Uf5O1O2Q1`Q1aQ1bQ1cQ1@p+01nO1O1S5zO2Q5xO2S5{O2Q18Q1>Q3]f6O1Q1iQ1jp+01oO1O1S5|O2Q18Q18Q1>Q1IQ3Uf6O1O2Q1>Q3Uf6O1Q5dO2O2Q18Q1>Q1IQ3Xf6O1O2Q18Q1>Q1IQ3]f6O1O2Q1>Q1IQ3Tf6O1O2O2O2O2O2Q18Q1>Q3]f7O1Q1iQ1jp+020O1O1O2Q18Q18Q1>Q1IQ3Uf7O1O2Q1>Q3Uf7O1Q5dO2O2Q18Q1>Q1IQ3Xf7O1O2Q18Q1>Q1IQ3]f7O1O2Q1>Q1IQ3Tf7O1O2O2O2O2Q1;p+021Q3JQ13Q10Q1|Q3KQ3LQ10Q3Mf8O1Q3NQ3OQ3PQ3Gp+021O1Q3QQ3RQ16Q3Gp+021O1O1Q3Tf8O1O2Q3Uf8O1O2O2Q3VQ1JQ1@p+021O1O1Q3Xf8O1Q3Yf8O1Q1QQ1@p+021O1O1S5}Q1?Q1@p+021O1O1S5~O5O2Q3ZQ3[f8O1Q3\f8O1Q3]f8O1O3O2S60Q3`Q60Q3aO2Q3bQ3NQ3OQ3PQ3Gp+022O1Q3QQ3RQ16Q3Gp+022O1O1Q3Tf9O1O2Q3Uf9O1O2O2Q3VQ1JQ1@p+022O1O1Q3Xf9O1Q3Yf9O1Q1QQ1@p+022O1O1S61Q1?Q1@p+022O1O1S62O5O2Q3ZQ3[f9O1Q3\f9O1Q3]f9O1O3O2f0O2n011210003000010122O1S63O1Q63Q63Q63Q63Q63Q63Q63Q63Q63Q63Q63Q3PQ63Q3iQ16Q63O1Q3jQ1DO1O2O2Q63Q63Q63Q63Q63Q63Q63Q63Q63Q63Q63Q63Q63Q63Q63Q63Q63Q63Q63Q63n01121000P0101010101010101010101010101010101010101010101010101010101010101O1O2f0Q1>Q3]f9O1Q1iQ1jp+022O1O1O2Q18Q18Q1>Q1IQ3Uf:O1O2Q1>Q3Uf:O1Q5dO2O2Q18Q1>Q1IQ3Xf:O1O2Q18Q1>Q1IQ3]f:O1O2Q1>Q1IQ3Tf:O1O2O2O2O2Q18Q18Q1>Q1IQ3Uf;O1O2Q1>Q3Uf;O1Q5dO2O2Q18Q1>Q1IQ3Xf;O1O2Q18Q1>Q1IQ3]f;O1O2Q1>Q1IQ3Tf;O1O2O2O2Q1;p+025Q3JQ13Q10Q1|Q3KQ3LQ10Q3Mf<O1Q3NQ3OQ3PQ3Gp+025O1Q3QQ3RQ16Q3Gp+025O1O1Q3Tf<O1O2Q3Uf<O1O2O2Q3VQ1JQ1@p+025O1O1Q3Xf<O1Q3Yf<O1Q1QQ1@p+025O1O1S64Q1?Q1@p+025O1O1O5O2Q3ZQ3[f<O1Q3\f<O1Q3]f<O1O3O2S65Q3`Q65Q3aO2Q3bQ3NQ3OQ3PQ3Gp+026O1Q3QQ3RQ16Q3Gp+026O1O1Q3Tf=O1O2Q3Uf=O1O2O2Q3VQ1JQ1@p+026O1O1Q3Xf=O1Q3Yf=O1Q1QQ1@p+026O1O1Q1?Q1@p+026O1O1S66O5O2Q3ZQ3[f=O1Q3\f=O1Q3]f=O1O3O2f0O2n011210003000010122O1S67O1Q67Q67Q67Q67Q67Q67Q67Q67Q67Q67Q67Q3PQ67Q3iQ16Q67O1Q3jQ1DO1O2O2Q67Q67Q67Q67Q67Q67Q67Q67Q67Q67Q67Q67Q67Q67Q67Q67Q67Q67Q67Q67n01121000P0101010101010101010101010101010101010101010101010101010101010101O1O2f0Q18Q1>Q1IQ3Uf=O1O2Q1>Q3Uf=O1Q5dO2O2Q18Q1>Q1IQ3Xf>O1O2Q18Q1>Q1IQ3]f>O1O2Q1>Q1IQ3Tf>O1O2O2O2Q18Q1>Q1IQ3Xf?O1O2Q18Q1>Q1IQ3]f?O1O2Q1>Q1IQ3Tf?O1O2O2Q1;p+029Q3JQ13Q10Q1|Q3KQ3LQ10Q3Mf@O1Q3NQ3OQ3PQ3Gp+029O1Q3QQ3RQ16Q3Gp+029O1O1Q3Tf@O1O2Q3Uf@O1O2O2Q3VQ1JQ1@p+029O1O1Q3Xf@O1Q3Yf@O1Q1QQ1@p+029O1O1Q1?Q1@p+029O1O1O5O2Q3ZQ3[f@O1Q3\f@O1Q3]f@O1O3O2S68Q3`Q68Q3aO2Q3bQ3NQ3OQ3PQ3Gp+02:O1Q3QQ3RQ16Q3Gp+02:O1O1Q3TfAO1O2Q3UfAO1O2O2Q3VQ1JQ1@p+02:O1O1Q3XfAO1Q3YfAO1Q1QQ1@p+02:O1O1Q1?Q1@p+02:O1O1O5O2Q3ZQ3[fAO1Q3\fAO1Q3]fAO1O3O2f0O2n011210003000010122O1S69O1Q69Q69Q69Q69Q69Q69Q69Q69Q69Q69Q69Q3PQ69Q3iQ16Q69O1Q3jQ1DO1O2O2Q69Q69Q69Q69Q69Q69Q69Q69Q69Q69Q69Q69Q69Q69Q69Q69Q69Q69Q69Q69n01121000P0101010101010101010101010101010101010101010101010101010101010101O1O2f0Q1>Q1IQ3XfAO1O2Q18Q1>Q1IQ3]fBO1O2Q1>Q1IQ3TfBO1O2O2Q18Q1>Q1IQ3]fCO1O2Q1>Q1IQ3TfCO1O2Q1;p+02=Q3JQ13Q10Q1|Q3KQ3LQ10Q3MfDO1Q3NQ3OQ3PQ3Gp+02=O1Q3QQ3RQ16Q3Gp+02=O1O1Q3TfDO1O2Q3UfDO1O2O2Q3VQ1JQ1@p+02=O1O1Q3XfDO1Q3YfDO1Q1QQ1@p+02=O1O1Q1?Q1@p+02=O1O1O5O2Q3ZQ3[fDO1Q3\fDO1Q3]fDO1O3O2S6:Q3`Q6:Q3aO2Q3bQ3NQ3OQ3PQ3Gp+02>O1Q3QQ3RQ16Q3Gp+02>O1O1Q3TfEO1O2Q3UfEO1O2O2Q3VQ1JQ1@p+02>O1O1Q3XfEO1Q3YfEO1Q1QQ1@p+02>O1O1Q1?Q1@p+02>O1O1O5O2Q3ZQ3[fEO1Q3\fEO1Q3]fEO1O3O2f0O2n011210003000010122O1S6;O1Q6;Q6;Q6;Q6;Q6;Q6;Q6;Q6;Q6;Q6;Q6;Q3PQ6;Q3iQ16Q6;O1Q3jQ1DO1O2O2Q6;Q6;Q6;Q6;Q6;Q6;Q6;Q6;Q6;Q6;Q6;Q6;Q6;Q6;Q6;Q6;Q6;Q6;Q6;Q6;n01121000P0101010101010101010101010101010101010101010101010101010101010101O1O2f0Q1>Q1IQ3]fEO1O2Q1>Q1IQ3TfFO1O2Q18Q1>Q1uQ3\fGO1Q3@Q1jp+02@O1O1S6<O2Q1aQ32Q1uQ1`Q1aQ1bQ1cQ1@p+02@O1O1O2Q1?Q1@p+02@O1O1O2Q1`Q1aQ1bQ3XfGO1O2Q3UfGO1O2O2O2O2Q18Q1>Q6<Q3\fGO1O2Q12Q1HQ1`Q3\fGO1Q3]fGO1O2Q1`Q6<Q1iQ1jp+02@O1O1O2O3O2Q1;p+02AQ3JQ13Q10Q1|Q3KQ3LQ10Q3MfHO1Q3NQ3OQ3PQ3Gp+02AO1Q3QQ3RQ16Q3Gp+02AO1O1Q3TfHO1O2Q3UfHO1O2O2Q3VQ1JQ1@p+02AO1O1Q3XfHO1Q3YfHO1Q1QQ1@p+02AO1O1Q1?Q1@p+02AO1O1O5O2Q3ZQ3[fHO1Q3\fHO1Q3]fHO1O3O2S6=Q3`Q6=Q3aO2Q3bQ3NQ3OQ3PQ3Gp+02BO1Q3QQ3RQ16Q3Gp+02BO1O1Q3TfIO1O2Q3UfIO1O2O2Q3VQ1JQ1@p+02BO1O1Q3XfIO1Q3YfIO1Q1QQ1@p+02BO1O1Q1?Q1@p+02BO1O1S6>O5O2Q3ZQ3[fIO1Q3\fIO1Q3]fIO1O3O2f0O2n011210003000010122O1S6?O1Q6?Q6?Q6?Q6?Q6?Q6?Q6?Q6?Q6?Q6?Q6?Q3PQ6?Q3iQ16Q6?O1Q3jQ1DO1O2O2Q6?Q6?Q6?Q6?Q6?Q6?Q6?Q6?Q6?Q6?Q6?Q6?Q6?Q6?Q6?Q6?Q6?Q6?Q6?Q6?n01121000P0101010101010101010101010101010101010101010101010101010101010101O1O2fDQ1>Q1uQ3\fIO1Q3@Q1jp+02BO1O1S6@O2Q1aQ32Q1uQ1`Q1aQ1bQ1cQ1@p+02BO1O1O2Q6>O2S6AQ1`Q1aQ1bQ3XfIO1O2Q3UfIO1O2O2O2O2Q18Q1>Q3@Q1jp+02CO1O1S6BQ3\fJO1O2Q12Q1HQ1`Q3\fJO1Q3]fJO1O2Q1`Q6BQ1iQ1jp+02CO1O1O2S6CO3O2Q18Q1>Q3@Q1jp+02DO1O1S6DQ3\fKO1O2Q12Q1HQ1`Q3\fKO1Q3]fKO1O2Q1`Q6DQ1iQ1jp+02DO1O1O2O3Q1;p+02EQ3JQ13Q10Q1|Q3KQ3LQ10Q3MfLO1Q3NQ3OQ3PQ3Gp+02EO1Q3QQ3RQ16Q3Gp+02EO1O1Q3TfLO1O2Q3UfLO1O2O2Q3VQ1JQ1@p+02EO1O1Q3XfLO1Q3YfLO1Q1QQ1@p+02EO1O1Q1?Q1@p+02EO1O1S6EO5O2Q3ZQ3[fLO1Q3\fLO1Q3]fLO1O3O2S6FQ3`Q6FQ3aO2Q3bQ3NQ3OQ3PQ3Gp+02FO1Q3QQ3RQ16Q3Gp+02FO1O1Q3TfMO1O2Q3UfMO1O2O2Q3VQ1JQ1@p+02FO1O1Q3XfMO1Q3YfMO1Q1QQ1@p+02FO1O1Q1?Q1@p+02FO1O1S6GO5O2Q3ZQ3[fMO1Q3\fMO1Q3]fMO1O3O2f0O2n011210003000010122O1S6HO1Q6HQ6HQ6HQ6HQ6HQ6HQ6HQ6HQ6HQ6HQ6HQ3PQ6HQ3iQ16Q6HO1Q3jQ1DO1O2O2Q6HQ6HQ6HQ6HQ6HQ6HQ6HQ6HQ6HQ6HQ6HQ6HQ6HQ6HQ6HQ6HQ6HQ6HQ6HQ6Hn01121000P0101010101010101010101010101010101010101010101010101010101010101O1O2f0Q1>Q3@Q1jp+02FO1O1S6IQ3\fMO1O2Q12Q1HQ1`Q3\fNO1Q3]fNO1O2Q1`Q3@Q1jp+02GO1O1Q1iQ1jp+02GO1O1O2O3Q3MfOO1Q3LQ3LQ1;p+02JQ3JQ13Q10Q1|Q3KQ3LQ10f0Q3NQ3OQ3PQ3Gp+02JO1Q3QQ3RQ16Q3Gp+02JO1O1Q3TfQO1O2Q3UfQO1O2O2Q3VQ1JQ1@p+02JO1O1Q3XfQO1Q3YfQO1Q1QQ1@p+02JO1O1S6JQ1?Q1@p+02JO1O1S6KO5S6LO2Q3ZQ3[fQO1Q3\fQO1Q3]fQO1O3S6MO2S6NQ3`Q6NQ3aO2S6OQ3bQ3NQ3OQ3PQ3Gp+02KO1Q3QQ3RQ16Q3Gp+02KO1O1Q3TfRO1O2Q3UfRO1O2O2Q3VQ1JQ1@p+02KO1O1Q3XfRO1Q3YfRO1Q1QQ1@p+02KO1O1S6PQ1?Q1@p+02KO1O1S6QO5S6RO2Q3ZQ3[fRO1Q3\fRO1Q3]fRO1O3S6SO2S6Tf0O2S6Un011210003000010122O1S6VO1Q6VQ6VQ6VQ6VQ6VQ6VQ6VQ6VQ6VQ6VQ6VQ3PQ6VQ3iQ16Q6VO1Q3jQ1DO1O2O2Q6VQ6VQ6VQ6VQ6VQ6VQ6VQ6VQ6VQ6VQ6VQ6VQ6VQ6VQ6VQ6VQ6VQ6VQ6VQ6Vn01121000P0101010101010101010101010101010101010101010101010101010101010101O1O2f0p+02GQ12Q13Q14Q15Q16Q3OQ3NQ3OQ3PQ3Pp+02IQ3QQ3RQ16p+02IO1Q1QQ1@p+02IO1O1S6WO2Q1?Q1@p+02IO1O1S6XO2O2S6YQ3QQ3RQ16Q6YO1Q3TfPO1O2Q3UfPO1O2O2Q3VQ1JQ1@p+02IO1O1Q3XfPO1Q3YfPO1Q6WQ6XO5S6ZO2Q3ZQ3[fPO1Q3\fPO1Q3]fPO1O3S6[O2S6\Q3VQ1JQ1@Q6\O1S6]O1Q1cQ6]O1Q3>Q6]O1Q3FQ16Q6\O1S6^O1Q3IQ6^O1O5O2O1O1O1Q17O3eQ12Q13Q1|Q3KQ3NQ3OQ3PQ3Gp+02IO1Q3QQ3RQ16Q3Gp+02IO1O1Q3TfPO1O2Q3UfPO1O2O2Q6ZO2Q6[O2S6_O1S6`O1S6aQ17O3S6beQ6bg00QYS6cQ13Q17Q13g01ccS6dp+02KQ13Q10f0Q3KQ6TO1S6eQ6eQ6eQ6eQ6eQ6eQ6eQ6eQ6eQ6eQ6eQ3PQ6eQ3iQ16Q6eO1Q3jQ1DO1O2O2Q6eQ6eQ6eQ6eQ6eQ6eQ6eQ6eQ6eQ6eQ6eQ6eQ6eQ6eQ6eQ6eQ6eQ6eQ6eQ6en01121000P0000000000000000000000010000000000000000000000000000000000000000O2pB0122Q6cQ13Q17Q13Q18Q1>Q1`Q1aQ1bQ3XfRO1O2Q3UfRO1O2S6fQ1`Q1aQ1bQ1cQ1@p+02KO1O1S6gO2Q6QO2S6hO2S6iQ18Q1>Q1`Q1`Q1aQ32Q6fO2S6jQ13Q1Hf0Q1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1^Q1_Q16p+02KO1O1S6kO1S6lQ6lQ6lQ6lQ1AQ1DO1Q1IQ1IQ1IQ1IQ1IQ1In01121000P0000000000000000000000000000000000000000000000000000000000000000S6mO2Q3\fRO1O2Q1`Q1`Q1aQ32Q6hO2Q6mO2Q3@Q1jp+02KO1O1S6nO2S6oO2Q18Q12Q1HQ1`Q3\fRO1Q3]fRO1O2Q1`Q6nQ1iQ1jp+02KO1O1S6pO2O3S6qQ18Q1>Q6nQ3\fRO1O2S6rQ18Q1>Q1IQ3XfRO1O2S6sQ18Q1>Q1IQ3UfRO1O2S6tQ18Q1>Q1IQ6lO2S6ug00OCS6vQ3QQ3RQ3QQ3RQ16p+02KO1Q6PO2Q6QO2S6wQ3TfRO1O2Q3UfRO1O2S6xO1O2O2O2O2O2O2O2pB0122Q4EQ1>Q1`Q1aQ1bQ3XfQO1O2Q3UfQO1O2S6yQ1`Q1aQ1bQ1cQ1@p+02JO1O1O2Q6KO2S6zO2S6{Q18Q1>Q1`Q1`Q1aQ32Q6yO2Q1IO2Q3\fQO1O2Q1`Q1`Q1aQ32Q6zO2S6|Q1IO2Q3@Q1jp+02JO1O1S6}O2O2S6~Q18Q12Q1HQ1`Q3\fQO1Q3]fQO1O2Q1`Q6}Q1iQ1jp+02JO1O1O2S70O3S71Q18Q1>Q6}Q3\fQO1O2S72Q18Q1>Q1IQ3XfQO1O2S73Q18Q1>Q1IQ3UfQO1O2S74Q18Q1>Q1IQ1^Q1_Q16p+02JO1O1S75O1S76O2S77Q6vQ3QQ3RQ3QQ3RQ16p+02JO1Q6JO2Q6KO2S78Q3TfQO1O2Q3UfQO1O2S79O1S7:O2S7;O2S7<O2S7=O2S7>O2S7?O2S7@Q4lQ1wQ6KO2S7AQ4nQ1>Q1IQ6QO2Q1LQ1IQ1vQ1wQ1?Q1@p+02LO1O1S7BO2O2pB1000pB1000S7CQ4rQ4sQ4tQ1wQ1?Q1@p+02MO1O1S7Df1O3pB0000pB012:S7EQ4rQ4sQ1>Q1IQ1vQ1wQ7DO2O2pB1000pB112:S7FQ1HQ1HQ1HQ1HQ4wQ4xO1Q4yQ4xO1Q5QQ1HQ5QQ1HQ4zQ1Hf4O2S7Gf2Q5SQ1HO1O4S7Hf1Q4zQ1Hf3O2S7IO4S7JQ4|Q1HO1Q4}Q4~Q1HO1Q50Q51Q51Q52Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ5ZQ57Q5WQ1HQ5XQ1HQ5YQ58Q1HQ1BQ1DO1O2S7KO3Q58Q1HQ1EO2S7LO3S7MO4Q5:O7S7NQ5<Q51O1Q7NO8Q5>Q5?pB212;pB212<pB212=pB012>pB012Bi2F4__x3pB012Fi2G4__x4pB012GS7OQ1HQ1HQ1HQ1HQ1>Q1`Q1aQ1bf0O2f1O2S7PQ1`Q1aQ1bf2O2f3O2S7QO2Q1>Q5]Q1`Q1aQ1bf3O2f4O2S7RO2S7SpB1000pB112>pB112BpB112FpB112GS7Tf0Q7DQ1cQ1@p+02MO1O1S7UQ3UfTO1Q3XfTO1fNO5pB212?pB212@pB212AS7VQ4EQ6~Q7?Q7AQ7CQ7EQ7FQ1HQ1HQ1HQ1HQ1HQ1HQ4wQ4xO1Q4yQ4xO1Q5QQ1HQ5QQ1HQ7Gf2Q4zQ1Hf6O2S7WO4f1Q5QQ1HQ4zQ1Hf5O2S7Xf3Q5SQ1HO1O4S7YO4Q4|Q1HO1Q4}Q4~Q1HO1Q50Q51Q51Q52Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1Hg01]eS7ZQ1HQ7KQ58Q1HQ2~O2S7[O3Q57Q5XQ1HQ55Q1HQ32O2S7\Q7ZQ1HQ5WQ1HQ5XQ1HQ5YQ7LO3Q58Q1HQ4KO2S7]O3S7^Q5ZO3O3O4Q5:O7Q5<Q51O1Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ5WQ1HQ5WQ1HQ5XQ1HQ7\Q5ZO3S7_Q56O3Q7KO3S7`Q57Q5WQ1HQ5WQ1HQ5XQ1HQ7\Q7^O3Q56O3S7aQ7[O3O4Q5:O7O8Q5>Q5?pB212;pB212<pB212=pB012>pB012BpB012FpB012Gi2H4__x5pB012Hi2I4__x6pB012IS7bQ1HQ1HQ1HQ1HQ1HQ1HQ1>Q1uf2f5O2Q1aQ32Q1uQ7RQ7PO2O2O2Q1>Q1`Q1`Q1aQ32Q5]O2Q1IO2f3O2Q1`Q1`Q1aQ32Q1`Q1aQ1bf4O2f5O2S7cO2S7dQ1IO2f6O2O2pB1000pB112>pB112BpB112FpB112GpB112HpB112IS7ef0Q3@Q1jp+02MO1O1S7fQ7DQ7UQ3\fTO1Q3UfTO1Q3XfTO1f:O7pB212?pB212@pB212AS7gQ4EQ71Q7>Q7AQ7CQ7EQ7FQ1HQ1HQ1HQ1HQ1HQ5EQ4xQ5FQ5GQ1Hg034aQ1Hg035JQ1HQ3jQ1DO1O2Q5LO3Q5OO3Q5PO2Q4wQ4xO1O3Q4yQ4xO1Q5QQ1HQ7Hf1Q7YO4S7hQ4|Q1HO1Q4}Q4~Q1HO1Q50Q51Q51Q52Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ5WQ1HQ59Q5UO3S7ig01c<S7jQ5WQ1HQ7KQ7LO3O4Q5:O7S7kQ5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ56Q57Q7]O4Q5:O7S7lQ5<Q51O1Q7kO8O8Q5>Q5?pB212;pB212<pB212=pB012>pB012BpB012FpB012GpB012HS7mQ1HQ1HQ1HQ1HQ1HQ12Q1HQ1`f0f1O2S7nQ1`f2f3O2S7oO3Q1>Q1If5O2S7pQ12Q1HQ7oQ1`f4f5O2O3pB1000pB1000pB112>pB112BpB112FpB112GpB112HS7qf0Q7DQ1iQ1jp+02MO1O1S7rQ7fQ3]fTO1Q3\fTO1f5p+01MO7pB212?pB212@pB212AS7sQ4EQ72Q7=Q7AQ7CQ7EQ7FQ1HQ1HQ4wQ4xO1Q4yQ4xO1Q5TQ4|Q1HO1Q4}Q4~Q1HO1Q50Q51Q51Q52Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ59Q57Q5UO4Q5:O7S7tQ5<Q51O1Q7tO8Q5>Q5?pB212;pB212<pB212=pB012>pB012BS7uQ1HQ1HQ1>f0f1O2Q1>f1f2O2pB1000pB112>pB112BS7vf0Q3\fTO1Q7ff6O3pB212?pB212@pB212AS7wQ4EQ73Q7<Q7AQ7CQ7EQ7FQ1HQ4wQ4xO1Q4yQ4xO1Q4{Q4|Q1HO1Q4}Q4~Q1HO1Q50Q51Q51Q52Q5;Q5<Q51O1Q5;O8Q5>Q5?pB212;pB212<pB212=pB012>S7xQ1HQ5@Q5\pB1000pB112>S7yf0Q3XfTO1fBO2pB212?pB212@pB212AS7zQ4EQ74Q7;Q7AQ7CQ7EQ7Fp-0Q1HQ4wQ4xO1Q4yQ4xO1Q4{Q4|Q1HO1Q4}Q4~Q1HO1Q50Q51Q51Q52Q5=Q4~Q1HO1Q50Q51Q51Q52Q5;g015JS7{Q4~Q1HO1Q50Q51Q51Q52f3O6O7Q5<Q51O1Q5;O8Q5>Q5?pB212;pB212<pB212=pB012>i2J4__p1pB012JS7|p-0Q1HQ18Q5@f1O2Q5\pB1000pB112>pB112JS7}f0Q1>Q3UfTO1Q5dO2Q3UfTO1fFO3pB212?pB212@pB212AS7~Q4EQ77Q7:Q7AQ7CQ7EQ7FQ7xQ7yf0Q1^Q1_Q16p+02MO1O1S80O1S81p+01dO2pB212?pB212@pB212AS82Q6cQ13Q17Q13Q18Q12Q13f0Q1}O3S83Q18Q1>Q1Ig00W;S84Q1_Q16p+02LO1O1S85O1S86O2Q1>Q1uQ1`Q1^Q85O1S87g00YTS88Q1AQ1DO1Q86O2O2Q1AQ1DO1O2Q32O2O2S89pB1000Q1qQ12Q13f0Q1~O3Q1qQ12Q13f0Q20O3Q12Q13f0Q21O3O2O2S8:Q1>Q87Q32O2S8;pB1000O2pB0122Q4EQ12Q13Q17Q1}O3S8<Q18Q1>Q1IQ84Q6kO1S8=O2Q1>Q1uQ1`Q6lQ88Q1AQ1DO1Q8=O2O2Q1AQ1DO1O2Q32O2O2S8>pB1000Q1qQ12Q13Q17Q1~O3S8?Q1qQ12Q13Q17Q20O3S8@Q12Q13Q17Q21O3S8AO2S8BO2S8CQ1>Q6lQ32O2S8DpB1000Q8<g00`3S8EQ13Q17Q13Q13p-0f0g00`OS8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ4sQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8Fn01122000P0000000000000000000000000000000000000000000000000000000000000000i2K1epB012KS8Gg00aHS8HQ1}f0O6S8IQ8Fg00adS8JQ89f0O2S8Ki2L1HpB212Li2M3HXvpB012MQ8CQ1qQ8?Q8BQ8;f0Q8?Q12g00bCS8Lg00biS8MQ81Q32O2g00cJS8NO3S8OQ8EQ13Q17Q8GQ8HQ1~f1O6Q8FQ8JQ8Ff0O2S8Pi2N2H0pB212NS8QpB012LQ1>Q81Q32O2S8RepB012Mf0O1Q8BQ1qQ8@Q8AQ1>Q1^Q1_Q16p+02NO1O1S8SO1S8TQ32O2S8Uf0Q8@Q12Q8LQ8MQ1^Q1_Q16p+02OO1O1O1S8VQ32O2Q8NO3S8WQ8EQ13Q17Q8GQ8HQ20f1O6Q8FQ8PpB212NS8XpB012LQ1>Q8VQ32O2S8YepB012Mf0O1Q8AQ8WQ8EQ13Q17Q8GQ8HQ21f1O6Q8FQ8PpB212NS8ZpB012LQ8YepB012Mf0O1n200100000021100011000pB012Lf0O1n200100000021100011000pB012LO4Q14Q15Q16p+02JO1O1O1S8[p+02HO6Q18Q12Q13Q14Q15Q79O1O1S8\Q1}O3Q18Q1>Q1IQ84Q1_Q6xO1S8]O1S8^O2Q1>Q1uQ1`Q1^Q8]O1S8_Q88Q1AQ1DO1Q8^O2O2Q1AQ1DO1O2Q32O2O2pB1000Q1qQ12Q13Q8\Q1~O3Q1qQ12Q13Q8\Q20O3Q12Q13Q8\Q21O3O2O2Q1>Q8_Q32O2pB1000O2eQ7:eO4O4O4O4O4O4O4Q18Q6{Q7@O2eQ8[p+02HO6Q18Q1>Q1`Q1aQ1bQ1cQ1@Q3OQ3NQ3OQ3PQ3Pp+02JQ78O2S8`Q3QQ3RQ16Q8`O1Q3TfQO1O2Q3UfQO1O2O2Q6LO2Q6MO2S8aQ3VQ1JQ1@Q8aO1S8bO1Q1cQ8bO1Q3>Q8bO1Q3FQ16Q8aO1S8cO1Q3IQ8cO1O5O2S8dO1S8eO1S8fO2Q1?Q8eO1S8gO2S8hQ6zO2Q18Q1>Q1`Q1`Q1aQ32Q8hO2Q13Q1HQ14Q15Q16Q8dO1S8iO1O1Q1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1^Q1_Q8iO1O1S8jQ8jQ8jQ8jQ1AQ1DO1Q1IQ1IQ1IQ1IQ1IQ1In01121000P0000000000000000000000000000000000000000000101010100000000000000O2Q3@Q1jQ8dO1S8kO1S8lO2Q1`Q1`Q6|Q13Q1HQ8[Q1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ76Q76Q76Q76Q1AQ1DO1Q1IQ1IQ1IQ1IQ1IQ1In01121000P0000000000000000000000000000000000000000000000000000000000000000O2Q6}O2S8mO2Q18Q12Q1HQ1`Q8lQ1iQ8kO1O2Q70O3Q18Q1>Q6}Q8lO2Q18Q1>Q1IQ8fO2Q18Q1>Q1IQ8gO2Q18Q1>Q1IQ8jO2Q6vQ8iO1O2O2O2O2O2O2O2eQ6dp+02JQ3KQ6NO1S8nO2S8oeQ8oeQ1|Q8nO1f0O6i2O3Em5pB212OQ6dp+02IQ13Q10Q6aQ6`Q6`Q6`Q6`Q6`Q6`Q6`Q6`Q6`Q6`Q6`Q3PQ6`Q3iQ16Q6`O1Q3jQ1DO1O2O2Q6`Q6`Q6`Q6`Q6`Q6`Q6`Q6`Q6`Q6`Q6`Q6`Q6`Q6`Q6`Q6`Q6`Q6`Q6`Q6`n01121000P0000000000000000000000010000000000000000000000000000000000000000S8pO2eQ1;p+02IQ3JQ8pO1O2eQ35Q13Q3aO2Q12Q13Q14Q15Q16Q3OQ3`Q6\Q3aO2S8qQ3VQ1JQ1@Q8qO1S8rO1Q1cQ8rO1Q3>Q8rO1Q3FQ16Q8qO1S8sO1Q3IQ8sO1O5O2O1O1O1Q3aO3eQ12Q13Q1|Q3KQ3`Q6_Q3aO2O1S8tO1S8uQ3aO3S8veQ8vQ6cQ13Q3aQ13Q6dp+02KQ13Q10f0Q3KQ3`Q6TQ3aO2O1S8wQ8wQ8wQ8wQ8wQ8wQ8wQ8wQ8wQ8wQ8wQ3PQ8wQ3iQ16Q8wO1Q3jQ1DO1O2O2Q8wQ8wQ8wQ8wQ8wQ8wQ8wQ8wQ8wQ8wQ8wQ8wQ8wQ8wQ8wQ8wQ8wQ8wQ8wQ8wn01121000P0000000000000000000000010000000000000000000000000000000000000000O2pB0122Q6cQ13Q17Q13Q18Q6iQ18Q1>Q1`Q1`Q6jQ1IO2Q3\fRO1O2Q6oO2Q18Q6qQ18Q6rQ18Q6sQ18Q6tQ18Q6uQ6vQ3ig01YbS8xQ6xQ3aO2Q3jQ1DO1O2S8yO1O2O2O2O2O2O2O2pB0122Q4EQ6{Q18Q6~Q18Q71Q18Q72Q18Q73Q18Q74Q18Q77Q6vQ3iQ8xQ79Q3aO2Q3jQ1DO1O2S8zO1S8{O2S8|O2S8}O2S8~O2S90O2S91O2S92Q7VQ4EQ6~Q91Q7gQ4EQ71Q90Q7sQ4EQ72Q8~Q7wQ4EQ73Q8}Q7zQ4EQ74Q8|Q7~Q4EQ77Q8{Q82Q4EQ12Q13Q3aQ1}O3S93Q8>pB1000Q1qQ12Q13Q3aQ1~O3S94Q1qQ12Q13Q3aQ20O3S95Q12Q13Q3aQ21O3S96O2S97O2S98Q8DpB1000Q93Q8EQ13Q3aQ13Q13p-0f0Q8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ4sQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8Fn01122000P0000000000000000000000000000000000000000000000000000000000000000pB012KS99Q8HQ1}f0O6S9:Q8FQ8KpB212LpB012MQ98Q1qQ94Q97Q8;f0Q94Q8OQ8EQ13Q3aQ99Q8HQ1~f1O6Q8FQ8PpB212NS9;pB012LQ8RepB012Mf0O1Q97Q1qQ95Q96Q8Uf0Q95Q8WQ8EQ13Q3aQ99Q8HQ20f1O6Q8FQ8PpB212NS9<pB012LQ8YepB012Mf0O1Q96Q8WQ8EQ13Q3aQ99Q8HQ21f1O6Q8FQ8PpB212NS9=pB012LQ8YepB012Mf0O1n200100000021100011000pB012Lf0O1n200100000021100011000pB012LO4Q18Q12Q13Q14Q15Q8zO1O1S9>Q1}O3Q18Q1>Q1IQ84Q1_Q8yO1S9?O1S9@O2Q1>Q1uQ1`Q1^Q9?O1S9AQ88Q1AQ1DO1Q9@O2O2Q1AQ1DO1O2Q32O2O2pB1000Q1qQ12Q13Q9>Q1~O3Q1qQ12Q13Q9>Q20O3Q12Q13Q9>Q21O3O2O2Q1>Q9AQ32O2pB1000O2eQ8{eO4O4O4O4O4O4O4Q18Q6{Q92O2eQ8[p+02HO6Q18Q1>Q1`Q1aQ1bQ1cQ1@Q3PQ3OQ3`Q8aQ3aO2S9BQ3VQ1JQ1@Q9BO1S9CO1Q1cQ9CO1Q3>Q9CO1Q3FQ16Q9BO1S9DO1Q3IQ9DO1O5O2S9EQ3iQ16Q9EO1Q3jQ1DO1O2O2S9FO1S9GO1S9HO2Q1?Q9GO1S9IO2S9JQ6zO2Q18Q1>Q1`Q1`Q1aQ32Q9JO2Q13Q1HQ14Q15Q16Q9FO1S9KO1O1Q1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1^Q1_Q9KO1O1S9LQ9LQ9LQ9LQ1AQ1DO1Q1IQ1IQ1IQ1IQ1IQ1In01121000P0000000000000000000000000000000000000000000101010100000000000000O2Q3@Q1jQ9FO1S9MO1S9NO2Q8mO2Q18Q12Q1HQ1`Q9NQ1iQ9MO1O2Q70O3Q18Q1>Q6}Q9NO2Q18Q1>Q1IQ9HO2Q18Q1>Q1IQ9IO2Q18Q1>Q1IQ9LO2Q6vQ9KO1O2O2O2O2O2O2O2eQ6dp+02JQ3PQ3KQ6OO1S9OQ3iQ16Q9OO1Q3jQ1DO1O2O2O2S9PeQ9PeQ1|Q9OO1f0O6pB212OQ6dp+02IQ13Q10Q8uQ8tQ8tQ8tQ8tQ8tQ8tQ8tQ8tQ8tQ8tQ8tQ3PQ8tQ3iQ16Q8tO1Q3jQ1DO1O2O2Q8tQ8tQ8tQ8tQ8tQ8tQ8tQ8tQ8tQ8tQ8tQ8tQ8tQ8tQ8tQ8tQ8tQ8tQ8tQ8tn01121000P0000000000000000000000010000000000000000000000000000000000000000S9QO2eQ1;p+02IQ3JQ9QO1O2eQ1HQ35Q13g026[S9RO2Q12Q13Q14Q15Q16Q3OQ3`g06LZQ3NQ3OQ3PQ3Pp+02KQ6wO2S9SQ3QQ3RQ16Q9SO1Q3TfRO1O2Q3UfRO1O2O2Q6RO2Q6SO2S9Tg06N8g06OXQ9TO1f0O2O2Q9RO2S9UQ3VQ1JQ1@Q9UO1S9VO1Q1cQ9VO1Q3>Q9VO1Q3FQ16Q9UO1S9WO1Q3IQ9WO1O5O2O1O1O1Q9RO3eQ12Q13Q1|Q3KQ6UO1S9XO1S9YQ9RO3S9ZeQ9ZQ6cQ13Q9RQ13Q6dp+02MQ13Q10f0Q3KQ3bQ3NQ3OQ3PQ3Gp+02MO1Q3QQ3RQ16Q3Gp+02MO1O1Q3TfTO1O2Q3UfTO1O2O2Q3VQ1JQ1@p+02MO1O1Q3XfTO1Q3YfTO1Q1QQ1@p+02MO1O1S9[Q7DO5O2Q3ZQ3[fTO1Q3\fTO1Q3]fTO1O3O2f2O2O1S9\Q9\Q9\Q9\Q9\Q9\Q9\Q9\Q9\Q9\Q9\Q3PQ9\Q3iQ16Q9\O1Q3jQ1DO1O2O2Q9\Q9\Q9\Q9\Q9\Q9\Q9\Q9\Q9\Q9\Q9\Q9\Q9\Q9\Q9\Q9\Q9\Q9\Q9\Q9\n01121000P0000000000000000000000010000000000000000000000000000000000000000O2pB0122Q6cQ13Q17Q13Q18Q1>Q1`Q1aQ1bQ3XfTO1O2Q3UfTO1O2S9]Q1`Q1aQ1bQ7UO2Q7DO2S9^O2Q18Q1>Q1`Q1`Q1aQ32Q9]O2Q1IO2Q3\fTO1O2Q1`Q1`Q1aQ32Q9^O2Q13Q1Hf0Q1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ81Q81Q81Q81Q1AQ1DO1Q1IQ1IQ1IQ1IQ1IQ1In01121000P0000000000000000000000000000000000000000000000000000000000000000O2Q7fO2O2Q18Q12Q1HQ1`Q3\fTO1Q3]fTO1O2Q1`Q7fQ7rO2O3Q18Q1>Q7fQ3\fTO1O2Q18Q1>Q1IQ3XfTO1O2Q18Q1>Q1IQ3UfTO1O2Q18Q1>Q1IQ81O2Q6vQ8xQ3QQ3RQ3QQ3RQ16p+02MO1Q9[O2Q7DO2Q3TfTO1O2Q3UfTO1O2Q9RO2S9_O1O2O2O2O2O2O2O2pB0122Q4EQ1>Q1`Q1aQ1bQ3XfSO1O2Q3UfSO1O2S9`Q1`Q1aQ1bQ1cQ1@p+02LO1O1O2Q7BO2S9aO2S9bQ18Q1>Q1`Q1`Q1aQ32Q9`O2Q1IO2Q3\fSO1O2Q1`Q1`Q1aQ32Q9aO2S9cQ1IO2Q3@Q1jp+02LO1O1S9dO2O2S9eQ18Q12Q1HQ1`Q3\fSO1Q3]fSO1O2Q1`Q9dQ1iQ1jp+02LO1O1O2S9fO3S9gQ18Q1>Q9dQ3\fSO1O2S9hQ18Q1>Q1IQ3XfSO1O2S9iQ18Q1>Q1IQ3UfSO1O2S9jQ18Q1>Q1IQ87O2S9kQ6vQ8xQ3QQ3RQ3QQ3RQ16p+02LO1Q1QQ1@p+02LO1O1S9lO2Q7BO2S9mQ3TfSO1O2Q3UfSO1O2Q9RO2S9nO1S9oO2S9pO2S9qO2S9rO2S9sO2S9tO2S9uQ4lQ1wQ7BO2S9vQ4nQ1>Q1IQ7DO2Q1LQ1IQ1vQ1wQ1?Q1@p+02NO1O1O2O2pB1000pB1000S9wQ4rQ4sQ4tQ1wQ1?Q1@p+02OO1O1S9xf1O3pB0000pB012:S9yQ4rQ4sQ1>Q1IQ1vQ1wQ9xO2O2pB1000pB112:S9zQ7OQ7Tf0Q9xQ1cQ1@p+02OO1O1S9{Q3UfVO1Q3XfVO1fPO5pB212?pB212@pB212AQ4EQ9eQ9tQ9vQ9wQ9yQ9zQ7bQ7ef0Q3@Q1jp+02OO1O1S9|Q9xQ9{Q3\fVO1Q3UfVO1Q3XfVO1f<O7pB212?pB212@pB212AQ4EQ9gQ9sQ9vQ9wQ9yQ9zQ7mQ7qf0Q9xQ1iQ1jp+02OO1O1Q9|Q3]fVO1Q3\fVO1f7p+01OO7pB212?pB212@pB212AQ4EQ9hQ9rQ9vQ9wQ9yQ9zQ7uQ7vf0Q3\fVO1Q9|f8O3pB212?pB212@pB212AQ4EQ9iQ9qQ9vQ9wQ9yQ9zQ7xQ7yf0Q3XfVO1fDO2pB212?pB212@pB212AQ4EQ9jQ9pQ9vQ9wQ9yQ9zQ7|Q7}f0Q1>Q3UfVO1Q5dO2Q3UfVO1fHO3pB212?pB212@pB212AQ4EQ9kQ9oQ9vQ9wQ9yQ9zQ7xQ7yf0Q8Vp+01fO2pB212?pB212@pB212AQ4EQ12Q13Q9RQ1}O3S9}Q18Q1>Q1IQ84Q80O1S9~O2Q1>Q1uQ1`Q81Q88Q1AQ1DO1Q9~O2O2Q1AQ1DO1O2Q32O2O2pB1000Q1qQ12Q13Q9RQ1~O3S:0Q1qQ12Q13Q9RQ20O3S:1Q12Q13Q9RQ21O3S:2O2S:3O2S:4Q8RpB1000Q9}Q8EQ13Q9RQ13Q13p-0f0Q8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ4sQ8FQ8Fn01122000P0000000000000000000000000000000000000000000000000000000000000000pB012KS:5Q8HQ1}f0O6S:6Q8FQ8JQ18Q1>Q1IQ84Q8SO1S:7O2Q1>Q1uQ1`Q8TQ88Q1AQ1DO1Q:7O2O2Q1AQ1DO1O2Q32O2O2f0O2pB212LpB012MQ:4Q1qQ:0Q:3Q8Uf0Q:0Q8WQ8EQ13Q9RQ:5Q8HQ1~f1O6Q8FQ8PpB212NS:8pB012LQ8YepB012Mf0O1Q:3Q1qQ:1Q:2Q1>Q1^Q1_Q16p+02PO1O1O1Q32O2f0Q:1Q12Q8LQ8MQ1^Q1_Q16p+02QO1O1O1S:9Q32O2Q8NO3S::Q8EQ13Q9RQ:5Q8HQ20f1O6Q8FQ8PpB212NS:;pB012LQ1>Q:9Q32O2S:<epB012Mf0O1Q:2Q::Q8EQ13Q9RQ:5Q8HQ21f1O6Q8FQ8PpB212NS:=pB012LQ:<epB012Mf0O1n200100000021100011000pB012Lf0O1n200100000021100011000pB012LO4Q18Q12Q13Q14Q15Q9nO1O1S:>Q1}O3Q18Q1>Q1IQ84Q1_Q9_O1S:?O1S:@O2Q1>Q1uQ1`Q1^Q:?O1S:AQ88Q1AQ1DO1Q:@O2O2Q1AQ1DO1O2Q32O2O2pB1000Q1qQ12Q13Q:>Q1~O3Q1qQ12Q13Q:>Q20O3Q12Q13Q:>Q21O3O2O2Q1>Q:AQ32O2pB1000O2eQ9oeO4O4O4O4O4O4O4Q18Q9bQ9uO2eQ14Q15Q16p+02LO1O1O1S:Bp+02JO6Q18Q1>Q1`Q1aQ1bQ1cQ1@Q3OQ3bQ3NQ3OQ3PQ3Pp+02LQ9mO2S:CQ3QQ3RQ16Q:CO1Q3TfSO1O2Q3UfSO1O2O2Q3VQ1JQ1@p+02LO1O1Q3XfSO1Q3YfSO1Q9lQ7BO5S:DO2Q3ZQ3[fSO1Q3\fSO1Q3]fSO1O3S:EO2f1O2S:FQ3VQ1JQ1@Q:FO1S:GO1Q1cQ:GO1Q3>Q:GO1Q3FQ16Q:FO1S:HO1Q3IQ:HO1O5O2S:IO1S:JO1S:KO2Q1?Q:JO1S:LO2S:MQ9aO2Q18Q1>Q1`Q1`Q1aQ32Q:MO2Q13Q1HQ14Q15Q16Q:IO1S:NO1O1Q1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1^Q1_Q:NO1O1S:OQ:OQ:OQ:OQ1AQ1DO1Q1IQ1IQ1IQ1IQ1IQ1In01121000P0000000000000000000000000000000000000000000101010100000000000000O2Q3@Q1jQ:IO1S:PO1S:QO2Q1`Q1`Q9cQ13Q1HQ:BQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ87Q87Q87Q87Q1AQ1DO1Q1IQ1IQ1IQ1IQ1IQ1In01121000P0000000000000000000000000000000000000000000000000000000000000000O2Q9dO2O2Q18Q12Q1HQ1`Q:QQ1iQ:PO1O2Q9fO3Q18Q1>Q9dQ:QO2Q18Q1>Q1IQ:KO2Q18Q1>Q1IQ:LO2Q18Q1>Q1IQ:OO2Q6vQ:NO1O2O2O2O2O2O2O2eQ6dp+02LQ3KQ3bQ3NQ3OQ3PQ3Gp+02LO1Q3QQ3RQ16Q3Gp+02LO1O1Q3TfSO1O2Q3UfSO1O2O2Q:DO2Q:EO2f1O2O1S:RO2S:SeQ:SeQ1|Q:RO1f0O6pB212OQ6dp+02KQ13Q10Q9YQ9XQ9XQ9XQ9XQ9XQ9XQ9XQ9XQ9XQ9XQ9XQ3PQ9XQ3iQ16Q9XO1Q3jQ1DO1O2O2Q9XQ9XQ9XQ9XQ9XQ9XQ9XQ9XQ9XQ9XQ9XQ9XQ9XQ9XQ9XQ9XQ9XQ9XQ9XQ9Xn01121000P0000000000000000000000010000000000000000000000000000000000000000S:TO2eQ1;p+02KQ3JQ:TO1O2epB0122f0O1n011290103010111122pB2129Q1;p+02HQ3JQ13Q10Q1|Q3KQ3LQ10Q3MfOO1Q3NQ3OQ3PQ3Gp+02HO1Q3QQ3RQ16Q3Gp+02HO1O1Q3TfOO1O2Q3UfOO1O2O2Q3VQ1JQ1@p+02HO1O1Q3XfOO1Q3YfOO1Q1QQ1@p+02HO1O1Q1?Q1@p+02HO1O1S:UO5O2Q3ZQ3[fOO1Q3\fOO1Q3]fOO1O3O2S:VQ3`Q:VQ3aO2Q3bQ6_f0O2n011210003000010122O1S:WO1Q:WQ:WQ:WQ:WQ:WQ:WQ:WQ:WQ:WQ:WQ:WQ3PQ:WQ3iQ16Q:WO1Q3jQ1DO1O2O2Q:WQ:WQ:WQ:WQ:WQ:WQ:WQ:WQ:WQ:WQ:WQ:WQ:WQ:WQ:WQ:WQ:WQ:WQ:WQ:Wn01121000P0101010101010101010101010101010101010101010101010101010101010101O1O2ei2P2K3pB012Pi2Q2K2pB012Qf1f0O2n2001000010121000000pB012Li2R2K1pB012Rf1f0O2n2101000010121000000i2S2P6pB012Si2T2P5pB012Tf1f0O2n2001000010121000000pB012Li2U2P4pB012Uf1f0O2n2001000010121000000pB012Li2V2P3pB012Vf1f0O2n2001000010121000000pB012Li2W2P2pB012Wf1f0O2n2001000010121000000pB012Li2X2P1pB012Xf1f0O2n2001000010121000000pB012CpB012DpB012EpB0123f0O1Q12Q3:Q3;O1Q3<Q24p+01gO1O1Q5<Q3;O1O3Q4sQ4sQ8HpB012CpB012DpB012Ei2Y1on10112Y01021112900f0f3f2O3pB212EpB212YpB212CpB212Di2Z5HaoutpB212Zi2[4HainpB212[i2\4HlaxpB212\i2]2G2pB212]pB212Li2^2G1pB212^pB212LpB012]pB012^f1f0O2n2001000010121000000pB2127pB0127Q12Q1xQ45Q1yO3g06Q3Q3nQ26Q16p+01WO1Q27Q1]Q16p+01WO1O1S:XO1S:YO2S:ZQ2AQ:XO1S:[Q1@p+01WO1g06RNQ16p+01WO1Q:YffO3O5Q3lp-0Q3mQ3nQ:ZQ:[Q1@p+01WO1O4Q18Q5@Q18Q12Q1HQ1`Q1aQ1bQ1cf1O1O2Q1?f1O1O2S:\Q1uQ1`Q1aQ1bQ4>O2Q3fO2f0O2O3Q18Q12g01jPS:]Q1Jf1O1Q3dO3Q18Q1>Q1IQ4>O2Q1>Q1IQ1cf2O1O2S:^pB1000Q18Q1>Q1IQ1?f1O1O2S:_Q1>Q1IQ3eO2Q1>Q1IQ4<O2Q1HQ1>Q1IQ1JQ1@p+01]O1f0O2O2pB1120Q1>Q1IQ1Qf4O1O2S:`pB1000pB1000pB1000O2O2O2O2O2g01i@S:aQ1@p+01XO1f0O2Q4si2_2b2n0112100033112412_1261012_00Q3oQ3lQ35Q3lf0O2Q12Q3lQ3mQ3nQ49Q4:Q1@p+01YO1O4f0O3Q3lQ12Q3lQ3mQ3nQ26Q16p+01[O1Q27Q1]Q16p+01[O1O1S:bO1O2Q2AQ:bO1Q1@p+01[O1O4f0O3Q3lp-0f1Q18Q5@Q18Q12Q1HQ:\Q1uQ1`Q1aQ1bQ1cQ1@p+01_O1O1S:cO2Q1?Q1@p+01_O1O1S:dO2f0O2O3Q18Q12Q:]Q1Jf1O1Q1JQ1@p+01_O1O1O3Q18Q1>Q1IQ:cO2Q:^pB1000Q18Q:_Q1>Q1IQ1QQ1@p+01_O1O1O2Q1>Q1IQ4mO2Q1HQ1>Q1IQ1JQ1@p+01bO1f0O2O2pB1120Q:`pB1000pB1000pB1000O2O2O2O2O2Q:aQ1@p+01]O1f0O2Q4sn0112100033112412_1261012_00Q1;p+01]Q3lQ39f2Q1xQ39Q3rQ3JQ3`Q3OQ3PQ3Pp+01`Q3iQ16p+01`O1Q1IO2O2S:eQ3tQ3iQ16Q:eO1Q3uO2Q3vf2O1O2O2f1O2S:fQ22O2O1Q1xQ39Q3{Q3JQ3`Q3PQ:fQ3iQ16Q:fO1S:gQ3jQ1DO1O2O2Q3aO2O1Q1xQ39Q3~Q3JQ3bQ:fQ40O2O1Q41Q3`Q3PQ:fQ42Q:gQ43O2O2Q1}O2O1n0100000020001n0100000020101n0100000020001Q44Q3OQ3Pp+01^Q3iQ16p+01^O1Q1IO2O2S:hf0O2O1Q3kn011210003311241251261012500O2i2`2HDpB112`i2a2EdpB112af1g06Sig01e1S:iQ1HQ12Q3lQ3mQ3nQ26Q16p+01`O1Q27Q1]Q16p+01`O1O1S:jO1O2Q2AQ:jO1Q1@p+01`O1O4g06UDf2f1f0O3O3Q18Q5\Q18Q12Q1HQ1`Q1aQ1bQ1cf2O1O2Q1?f2O1O2S:kQ1uQ1`Q1aQ1bQ1cQ1@p+01aO1O1S:lO2Q4oO2f1O2O3Q18Q12Q:]Q1Jf2O1Q1JQ1@p+01aO1O1S:mO3Q18Q1>Q1IQ:lO2S:nQ1>Q1IQ1cf3O1O2S:opB1000Q18Q1>Q1IQ1?f2O1O2Q1>Q1IQ1QQ1@p+01aO1O1O2S:pQ5BQ1HQ1>Q1IQ1JQ1@p+01dO1f0O2O2pB1120S:qQ1>Q1IQ1Qf5O1O2S:rpB1000pB1000pB1000O2O2O2O2O2Q18Q5AQ18Q12Q1HQ1`Q1aQ1bQ1cf3O1O2Q1?f3O1O2Q1uQ1`Q1aQ1bQ1cQ1@p+01bO1O1S:sO2Q4qO2f2O2O3Q18Q12Q:]Q1Jf3O1Q1JQ1@p+01bO1O1S:tO3Q18Q1>Q1IQ:sO2S:uQ1>Q1IQ1cf4O1O2pB1000Q18Q1>Q1IQ1?f3O1O2S:vQ1>Q1IQ1QQ1@p+01bO1O1O2S:wQ5_Q1HQ1>Q1IQ1JQ1@p+01eO1f0O2O2pB1120S:xQ1>Q1IQ1Qf6O1O2pB1000pB1000pB1000O2O2O2O2Q1;p+01cQ1xQ39Q3pQ3qf5O1Q1IO2Q3JQ3`Q3OQ3PQ3Pp+01cQ3iQ16p+01cO1Q1IO2O2S:yQ3tQ3iQ16Q:yO1Q1`Q1If3O2O2Q3vf5O1O2O2f4O2S:zQ22O2O1Q1xQ39Q3xQ3pQ3yQ3qf5O1Q3zO2Q1IO2O1Q3JQ3`Q3PQ:zQ3iQ16Q:zO1S:{Q3jQ1DO1O2O2Q3aO2O1Q1xQ39Q3xQ3pQ3yQ3qf5O1Q3}O2Q1IO2O1Q3JQ3bQ:zQ40O2O1Q41Q3`Q3PQ:zQ42Q:{Q3yQ3qf5O1Q2CO2O2O2Q1}O2O1n0100000020001n0100000020101n0100000020001O2f0Q1>Q1If4O2S:|Q18Q12Q1HQ1`Q1aQ1bQ1cf6O1O2Q1?f6O1O2Q1uQ1`Q1aQ1bQ1cQ1@p+01eO1O1S:}O2Q5`O2f5O2O3Q18Q12Q:]Q1Jf6O1Q1JQ1@p+01eO1O1O3Q18Q1>Q1IQ:}O2S:~Q1>Q1IQ1cf7O1O2S;0pB1000Q18Q1>Q1IQ1?f6O1O2S;1Q1>Q1IQ1QQ1@p+01eO1O1O2S;2Q1>Q1IQ1?Q1@p+01fO1O1S;3O2S;4Q1HQ1>Q1IQ1JQ1@p+01hO1f0O2O2pB1120S;5Q1>Q1IQ1Qf9O1O2S;6pB1000pB1000pB1000O2O2O2O2Q18Q12Q1HQ1`Q1aQ1bQ1cf7O1O2Q1?f7O1O2Q1uQ1`Q1aQ1bQ1cQ1@p+01fO1O1S;7O2Q;3O2f6O2O3Q18Q12Q:]Q1Jf7O1Q1JQ1@p+01fO1O1O3Q18Q1>Q1IQ;7O2S;8Q1>Q1IQ1cf8O1O2pB1000Q18Q1>Q1IQ1?f7O1O2S;9Q1>Q1IQ1QQ1@p+01fO1O1O2S;:Q1>Q1IQ1?Q1@p+01gO1O1O2S;;Q1HQ1>Q1IQ1JQ1@p+01iO1f0O2O2pB1120S;<Q1>Q1IQ1Qf:O1O2pB1000pB1000pB1000O2O2O2Q1;p+01gQ1xQ39Q3pQ3qf9O1Q1IO2Q3JQ3`Q3OQ3PQ3Pp+01gQ3iQ16p+01gO1Q1IO2O2S;=Q3tQ3iQ16Q;=O1Q1`Q1If7O2O2Q3vf9O1O2O2f8O2S;>Q22O2O1Q1xQ39Q3xQ3pQ3yQ3qf9O1Q3zO2Q1IO2O1Q3JQ3`Q3PQ;>Q3iQ16Q;>O1S;?Q3jQ1DO1O2O2Q3aO2O1Q1xQ39Q3xQ3pQ3yQ3qf9O1Q3}O2Q1IO2O1Q3JQ3bQ;>Q40O2O1Q41Q3`Q3PQ;>Q42Q;?Q3yQ3qf9O1Q2CO2O2O2Q1}O2O1n0100000020001n0100000020101n0100000020001O2f0Q12Q1HQ1`Q1aQ1bQ1cf9O1O2Q1?f9O1O2Q1uQ1`Q1aQ1bQ1cQ1@p+01hO1O1S;@O2Q1?Q1@p+01hO1O1O2f8O2O3Q18Q12Q:]Q1Jf:O1Q1JQ1@p+01iO1O1O3Q18Q1>Q1IQ1cQ1@p+01iO1O1O2Q1>Q1IQ1cf;O1O2S;ApB1000Q18Q1>Q1IQ1?f:O1O2S;BQ1>Q1IQ1QQ1@p+01iO1O1O2S;CQ1>Q1IQ1?Q1@p+01jO1O1O2S;DQ1HQ1>Q1IQ1JQ1@p+01lO1f0O2O2pB1120S;EQ1>Q1IQ1Qf=O1O2S;FpB1000pB1000pB1000O2O2O2Q18Q12Q:]Q1Jf;O1Q1JQ1@p+01jO1O1O3Q18Q1>Q1IQ1cQ1@p+01jO1O1O2Q1>Q1IQ1cf<O1O2pB1000Q18Q1>Q1IQ1?f;O1O2S;GQ1>Q1IQ1QQ1@p+01jO1O1O2S;HQ1>Q1IQ1?Q1@p+01kO1O1O2S;IQ1HQ1>Q1IQ1JQ1@p+01mO1f0O2O2pB1120S;JQ1>Q1IQ1Qf>O1O2pB1000pB1000pB1000O2O2Q1;p+01kQ1xQ39Q3pQ3qf=O1Q1IO2Q3JQ3`Q3OQ3PQ3Pp+01kQ3iQ16p+01kO1Q1IO2O2S;KQ3tQ3iQ16Q;KO1Q1`Q1If;O2O2Q3vf=O1O2O2f<O2S;LQ22O2O1Q1xQ39Q3xQ3pQ3yQ3qf=O1Q3zO2Q1IO2O1Q3JQ3`Q3PQ;LQ3iQ16Q;LO1S;MQ3jQ1DO1O2O2Q3aO2O1Q1xQ39Q3xQ3pQ3yQ3qf=O1Q3}O2Q1IO2O1Q3JQ3bQ;LQ40O2O1Q41Q3`Q3PQ;LQ42Q;MQ3yQ3qf=O1Q2CO2O2O2Q1}O2O1n0100000020001n0100000020101n0100000020001O2f0Q12Q:]Q1Jf=O1Q5nO3Q18Q1>Q1IQ1cQ1@p+01mO1O1O2Q1>Q1IQ1cf?O1O2pB1000Q18Q1>Q1IQ1?f>O1O2S;NQ1>Q1IQ5sO2S;OQ1>Q1IQ5xO2S;PQ1HQ1>Q1IQ1JQ1@p+020O1f0O2O2pB1120S;QQ1>Q1IQ1QfAO1O2S;RpB1000pB1000pB1000O2O2Q18Q1>Q1IQ5zO2Q1>Q1IQ1cf@O1O2pB1000Q18Q1>Q1IQ1?f?O1O2S;SQ1>Q1IQ5wO2Q1>Q1IQ1?Q1@p+01oO1O1S;TO2S;UQ1HQ1>Q1IQ1JQ1@p+021O1f0O2O2pB1120Q1>Q1IQ1QfBO1O2pB1000pB1000pB1000O2Q1;p+01oQ1xQ39Q3pQ3qfAO1Q1IO2Q3JQ3`Q3OQ3PQ3Pp+01oQ3iQ16p+01oO1Q1IO2S;VO2S;WQ3tQ3iQ16Q;WO1Q1`Q1If?O2O2Q3vfAO1O2O2f@O2S;XQ22O2O1Q1xQ39Q3xQ3pQ3yQ3qfAO1Q3zO2Q1IO2O1Q3JQ3`Q3PQ;XQ3iQ16Q;XO1S;YQ3jQ1DO1O2O2Q3aO2O1Q1xQ39Q3xQ3pQ3yQ3qfAO1Q3}O2Q1IO2O1Q3JQ3bQ;XQ40O2O1Q41Q3`Q3PQ;XQ42Q;YQ3yQ3qfAO1Q2CO2O2O2Q1}O2O1n0100000020001n0100000020101n0100000020001O2f0Q1>Q1IQ1cQ1@p+020O1O1O2Q1>Q1IQ1cfBO1O2S;ZpB1000Q18Q1>Q1IQ1?fBO1O2S;[Q1>Q1IQ5}O2Q1>Q1IQ62O2Q1HQ1>Q1IQ1JQ1@p+024O1f0O2O2pB1120Q1>Q1IQ1QfEO1O2pB1000pB1000pB1000O2Q18Q1>Q1IQ1?fCO1O2S;\Q1>Q1IQ61O2Q1>Q1IQ1?Q1@p+023O1O1O2Q1HQ1>Q1IQ1JQ1@p+025O1f0O2O2pB1120Q1>Q1IQ1QfFO1O2pB1000pB1000pB1000Q1;p+023Q1xQ39Q3pQ3qfEO1Q1IO2Q3JQ3`Q3OQ3PQ3Pp+023Q3iQ16p+023O1Q1IO2O2S;]Q3tQ3iQ16Q;]O1Q1`Q1IfCO2O2Q3vfEO1O2O2fDO2S;^Q22O2O1Q1xQ39Q3xQ3pQ3yQ3qfEO1Q3zO2Q1IO2O1Q3JQ3`Q3PQ;^Q3iQ16Q;^O1S;_Q3jQ1DO1O2O2Q3aO2O1Q1xQ39Q3xQ3pQ3yQ3qfEO1Q3}O2Q1IO2O1Q3JQ3bQ;^Q40O2O1Q41Q3`Q3PQ;^Q42Q;_Q3yQ3qfEO1Q2CO2O2O2Q1}O2O1n0100000020001n0100000020101n0100000020001O2f0Q1>Q1IQ1?fEO1O2Q1>Q1IQ64O2Q1>Q1IQ66O2Q1HQ1>Q1IQ1JQ1@p+028O1f0O2O2pB1120Q1>Q1IQ1QfIO1O2pB1000pB1000pB1000p,4Hselp+026fHfGfFp+025p+024fEO7Q18Q1>Q1AQ1DO1fFO2Q18Q1>Q1IQ3vfHO1O2g03:6S;`Q12Q1HQ3qfHO1Q1IO3O1Q12Q1HQ3yQ3qfIO1Q3zO2Q1IO3Q12Q1HQ3yQ3qfJO1Q3}O2S;aQ1IO3Q18Q1>Q1AQ1BQ1DO1O1S;bQ3vfKO1O2Q1>Q1uQ1`Q3vfKO1Q88Q1AQ1DO1Q3yQ3qfKO1Q2CO2O2O2Q1AQ1DO1O2Q32O2O2pB1000pB1000pB1000O2O2Q18Q1>Q1AQ1DO1fGO2Q18Q1>Q1IQ3vfIO1O2Q;`Q12Q1HQ3qfIO1Q1IO3O1Q12Q1HQ3yQ3qfJO1Q3zO2S;cQ1IO3Q12Q1HQ3yQ3qfKO1Q3}O2Q1IO3Q18Q1>Q;bQ3vfLO1O2Q1>Q1uQ1`Q3vfLO1Q88Q1AQ1DO1Q3yQ3qfLO1Q2CO2O2O2Q1AQ1DO1O2Q32O2O2pB1000pB1000pB1000O2Q1;p+028Q1xQ39Q3pQ3qfJO1Q1IO2Q3JQ3`Q3OQ3PQ3Pp+028Q3iQ16p+028O1Q1IO2O2S;dQ3tQ3iQ16Q;dO1Q1`Q1IfHO2O2Q3vfJO1O2O2fIO2S;eQ22O2O1Q1xQ39Q3xQ3pQ;cQ1IO2O1Q3JQ3`Q3PQ;eQ3iQ16Q;eO1S;fQ3jQ1DO1O2O2Q3aO2O1Q1xQ39Q3xQ3pQ;aQ1IO2O1Q3JQ3bQ;eQ40O2O1Q41Q3`Q3PQ;eQ42Q;fQ3yQ3qfJO1Q2CO2O2O2Q1}O2O1n0100000020001n0100000020101n0100000020001O2f0Q1>Q1AQ1DO1fIO2Q18Q1>Q1IQ3vfLO1O2Q;`Q12Q1HQ3qfLO1Q1IO3O1Q12Q1HQ3yQ3qfMO1Q3zO2Q1IO3Q12Q1HQ3yQ3qfNO1Q3}O2S;gQ1IO3Q18Q1>Q;bQ3vfOO1O2Q1>Q1uQ1`Q3vfOO1Q88Q1AQ1DO1Q3yQ3qfOO1Q2CO2O2O2Q1AQ1DO1O2Q32O2O2pB1000pB1000pB1000O2Q18Q1>Q1IQ3vfMO1O2Q;`Q12Q1HQ3qfMO1Q1IO3O1Q12Q1HQ3yQ3qfNO1Q3zO2S;hQ1IO3Q12Q1HQ3yQ3qfOO1Q3}O2Q1IO3Q18Q1>Q;bQ3vfPO1O2Q1>Q1uQ1`Q3vfPO1Q88Q1AQ1DO1Q3yQ3qfPO1Q2CO2O2O2Q1AQ1DO1O2Q32O2O2pB1000pB1000pB1000Q1;p+02<Q1xQ39Q3pQ3qfNO1Q1IO2Q3JQ3`Q3OQ3PQ3Pp+02<Q3iQ16p+02<O1Q1IO2O2S;iQ3tQ3iQ16Q;iO1Q1`Q1IfLO2O2Q3vfNO1O2O2fMO2S;jQ22O2O1Q1xQ39Q3xQ3pQ;hQ1IO2O1Q3JQ3`Q3PQ;jQ3iQ16Q;jO1S;kQ3jQ1DO1O2O2Q3aO2O1Q1xQ39Q3xQ3pQ;gQ1IO2O1Q3JQ3bQ;jQ40O2O1Q41Q3`Q3PQ;jQ42Q;kQ3yQ3qfNO1Q2CO2O2O2Q1}O2O1n0100000020001n0100000020101n0100000020001O2f0Q1>Q1IQ3vfOO1O2Q;`Q12Q1HQ3qfPO1Q1IO3O1Q12Q1HQ3yQ3qfQO1Q3zO2Q1IO3Q12Q1HQ3yQ3qfRO1Q3}O2Q1IO3Q18Q1>Q;bQ3vfSO1O2Q1>Q1uQ1`Q3vfSO1Q88Q1AQ1DO1Q3yQ3qfSO1Q2CO2O2O2Q1AQ1DO1O2Q32O2O2pB1000pB1000pB1000Q3pQ3qfQO1Q1IO2Q1xQ36Q12Q1xQ3pQ3qfRO1Q1IO2f0O3Q1xQ12Q1xQ3pQ3qfTO1Q1IO2f0O3Q1;p+02CQ1xQ39f1Q3JQ3`Q3OQ3PQ3Pp+02CQ3iQ16p+02CO1Q1IO2S;lO2S;mQ3tQ3iQ16Q;mO1Q1`Q1IfSO2S;nO2Q3vfUO1O2O2fTO2S;oQ22O2O1Q1xQ39Q3xQ3pQ3yQ3qfUO1Q3zO2Q1IO2O1S;pQ3JQ3`Q3PQ;oQ3iQ16Q;oO1S;qQ3jQ1DO1O2O2Q3aO2O1Q1xQ39Q3xQ3pQ3yQ3qfUO1Q3}O2Q1IO2O1Q3JQ3bQ;oQ40O2O1Q41Q3`Q3PQ;oQ42Q;qQ3yQ3qfUO1Q2CO2O2O2Q1}O2O1n0100000020001n0100000020101n0100000020001O2i2b2E0pB112bf1Q12Q1xQ3pQ3qfSO1Q1IO2S;rQ46O3Q6cQ13Q17Q13Q18Q1>Q1`Q1aQ1bQ1cfTO1O2Q1?fTO1O2S;sQ1`Q1aQ1bQ1cQ1@p+02CO1O1O2Q1?Q1@p+02CO1O1S;tO2S;uO2Q18Q1>Q1`Q1`Q1aQ32Q;sO2Q1AQ1DO1O2Q6BO2Q1`Q1`Q1aQ32Q;uO2Q13Q1Hf0Q1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1^Q1_Q16p+02CO1O1S;vO1S;wQ;wQ;wQ;wQ1AQ1DO1Q1IQ1IQ1IQ1IQ1IQ1In01121000P0000000000000000000000000000000000000000000000000000000000000000O2Q6BO2O2Q18Q12Q1HQ6CQ6CO3Q18Q1>Q6BQ6BO2Q18Q1>Q1IQ1cfTO1O2Q18Q1>Q1IQ1?fTO1O2Q18Q1>Q1IQ3vfUO1O2Q6vQ8xQ3tQ3iQ;lQ;nO2Q3vfUO1O2Q22O2S;xO1O2O2O2O2O2O2O2pB0122Q4EQ1>Q1`Q1aQ1bQ1cfSO1O2Q1?fSO1O2S;yQ6AO2S;zQ18Q1>Q1`Q1`Q1aQ32Q;yO2Q1AQ1DO1O2Q6@O2Q1`Q1`Q1aQ32Q6AO2S;{Q1IO2Q6@O2O2S;|Q18Q12Q1HQ1`Q6@Q1iQ1jp+02BO1O1O2S;}Q;}O3S;~Q18Q1>Q6@Q6@O2S<0Q18Q1>Q1IQ1cfSO1O2S<1Q18Q1>Q1IQ1?fSO1O2S<2Q18Q1>Q1IQ3vfTO1O2S<3Q6vQ8xQ3tQ3iQ3iQ16p+02BO1Q1IO2S<4Q1`Q1IfRO2S<5O2Q3vfTO1O2Q22O2S<6O1S<7O2S<8O2S<9O2S<:O2S<;O2S<<O2S<=Q4lQ1wQ6>O2S<>Q4nQ1>Q1IQ;tO2Q1LQ1IQ1vQ1wQ1?Q1@p+02DO1O1O2O2pB1000pB1000S<?Q4rQ4sQ4tQ1wQ6Ef1O3pB0000pB012:S<@Q4rQ4sQ1>Q1IQ1vQ1wQ6EO2O2pB1000pB112:S<AQ1HQ1HQ1HQ1HQ1HQ5EQ4xQ5FQ5GQ1HQ5HQ1HQ5IQ5IQ5KO1S<BO1S<CO2S<DQ5GQ1HQ5HQ1HQ<BO2S<EQ5OO3O3Q5PO2S<FQ4wQ4xO1O3S<GQ4yQ4xO1Q5QQ1HQ5QQ1HQ5QQ1HQ5SQ1HO1f4Q5QQ1HQ7Xf5Q5SQ1HO1O4O4f2Q5SQ1HO1O4f1Q7IO4Q4|Q1HO1Q4}Q4~Q1HO1Q50Q51Q51Q52Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ55Q1HQ1AQ1DO1O2S<HQ57Q58Q1HQ4MO2S<IO4Q5:O7Q5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ5ZQ7jQ7ZQ1HQ7MQ<IO3O4Q5:O7Q5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ56Q57Q7LO4Q5:O7S<JQ5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ56Q57Q7KO4Q5:O7Q5<Q51O1Q7NO8O8O8O8S<KQ5>Q5?pB212;pB212<pB212=pB012>pB012BpB012FpB012GpB012HQ1HQ1HQ1HQ1HQ1HQ1>Q1AQ1DO1f4O2Q12Q1HQ5]Q1uQ7Rf5O2O3Q7pQ7pQ1>Q7cQ1`Q1aQ1bf6O2f7O2S<LO2pB1000pB1000pB1000pB1000pB112>pB112BpB112FpB112GpB112Hf0fUQ6EQ1cQ1@p+02EO1O1S<MQ1?fVO1Q1cfVO1f;fLp+01Ep+01IO9pB212?pB212@pB212AQ4EQ;|Q<<Q<>Q<?Q<@Q<AQ1HQ1HQ1HQ1HQ1HQ1HQ5EQ4xQ5FQ5GQ1HQ5MQ1HQ5NQ1HQ32O2S<NQ<DO3Q5GQ1HQ5MQ1HQ<NQ<EO3Q5OO3O3S<OQ5PO2Q4wQ4xO1O3Q4yQ4xO1Q5QQ1HQ7Hf1Q5QQ1HQ5QQ1HQ5SQ1HO1f5Q5QQ1HQ7Wf6Q5SQ1HO1O4O4f3Q5SQ1HO1O4O4Q4|Q1HO1Q4}Q4~Q1HO1Q50Q51Q51Q52Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ<HQ57Q58Q1HQ1BQ4LO1O2S<PO4Q5:O7S<QQ5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ5ZQ7jQ7ZQ1HQ7^Q<PO3O4Q5:O7S<RQ5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q7lQ5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q<JQ5<Q51O1Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ5WQ1HQ5WQ1HQ7_Q<HO3Q7KO3Q57Q5WQ1HQ7aQ7KO3S<SO4Q5:O7O8O8O8O8Q5>Q5?pB212;pB212<pB212=pB012>pB012BpB012FpB012GpB012HpB012IQ1HQ1HQ1HQ1HQ1HQ1HQ1>Q1AQ1DO1f5O2Q12Q1HQ5]Q1uQ7cf6O2O3Q1>Q1If6O2S<TQ<TQ1>Q1`Q1`Q7dQ1AQ1DO1O2f6O2Q1`Q1`Q1aQ32Q1`Q1aQ1bf7O2f8O2S<UO2Q1IO2S<Vf6O2O2pB1000pB1000pB1000pB1000pB112>pB112BpB112FpB112GpB112HpB112If0fUQ6EQ<MQ3@Q1jp+02EO1O1S<WQ1?fVO1Q1cfVO1f;fLp+01Ep+01IO:pB212?pB212@pB212AQ4EQ;~Q<;Q<>Q<?Q<@Q<AQ1HQ1HQ4wQ4xO1Q4yQ4xO1Q5TQ4|Q1HO1Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ7iQ7jQ7iO4Q5:O7Q5>Q5?pB212;pB212<pB212=pB012>pB012BS<XQ1HQ1HQ12Q1HQ7nQ7nO3pB112>pB112BS<Yf0Q1iQ1jp+02EO1O1S<ZQ<WO2pB212?pB212@pB212AQ4EQ<0Q<:Q<>Q<?Q<@Q<AQ1HQ4wQ4xO1Q4yQ4xO1Q4{Q4|Q1HO1Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ59Q57Q59O4Q5:O7Q5>Q5?pB212;pB212<pB212=pB012>S<[Q1HQ1>f0f0O2pB112>S<\f0Q<WO1pB212?pB212@pB212AQ4EQ<1Q<9Q<>Q<?Q<@Q<AQ1HQ1HQ4wQ4xO1Q4yQ4xO1Q5QQ1HQ5SQ1HO1f1Q5QQ1HQ5QQ1HQ5Rf2Q5SQ1HO1O4f2Q5SQ1HO1O4O4S<]Q4|Q1HO1Q4}Q4~Q1HO1Q50Q51Q51Q52Q4}Q4~Q1HO1Q50Q51Q51Q52Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ56Q57Q58Q1HQ1FO2O4Q5:O7Q5<Q51O1Q5;O8S<^Q5<Q51O1Q<^O8Q5>Q5?pB212;pB212<pB212=pB012>pB012BS<_Q1HQ1HQ5\Q5\pB1000S<`Q5AQ5ApB1000S<apB1000pB112>pB112BS<bf0Q<MQ1cfVO1fDp+01IO4pB212?pB212@pB212AQ4EQ<2Q<8Q<>Q<?Q<@Q<AQ1HQ1HQ4wQ4xO1Q4yQ4xO1Q<]Q4|Q1HO1Q4}Q4~Q1HO1Q50Q51Q51Q52Q5;Q5<Q51O1Q<^O8Q5>Q5?pB212;pB212<pB212=pB012>pB012BS<cQ1HQ1HQ5@Q<apB1000pB112>pB112BS<df0Q<MQ1?fVO1f@p+01IO4pB212?pB212@pB212AQ4EQ<3Q<7Q<>Q<?Q<@Q<AQ<cQ<df0Q<MQ3vfWO1f7p+01IO4pB212?pB212@pB212AQ4EQ12Q13Q22Q1}O3S<eQ18Q1>Q1IQ84Q;vO1S<fO2Q1>Q1uQ1`Q3vfUO1Q88Q1AQ1DO1Q<fO2O2Q1AQ1DO1O2Q32O2O2pB1000Q1qQ12Q13Q22Q1~O3S<gQ1qQ12Q13Q22Q20O3S<hQ12Q13Q22Q21O3S<iO2S<jO2S<kQ1>Q3vfUO1Q32O2pB1000Q<eQ8EQ13Q22Q13Q13p-0f0Q8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ4sQ8FQ8FQ8FQ8FQ8FQ8Fn01122000P0000000000000000000000000000000000000000000000000000000000000000pB012KS<lQ8HQ1}f0O6Q8FQ8JQ18Q1>Q1IQ84Q1_Q16p+02DO1O1O1S<mO2Q1>Q1uQ1`Q3vfVO1Q88Q1AQ1DO1Q<mO2O2Q1AQ1DO1O2Q32O2O2f0O2pB212LpB012MQ<kQ1qQ<gQ<jQ1>Q3vfVO1Q32O2f0Q<gQ12Q8LQ8MQ3vfWO1Q32O2Q8NO3Q8EQ13Q22Q<lQ8HQ1~f1O6Q8FQ8PpB212NpB012LQ1>Q3vfWO1Q32O2epB012Mf0O1Q<jQ1qQ<hQ<iQ1>Q3vfXO1Q32O2S<nf0Q<hQ12Q8LQ8MQ3vfYO1Q32O2Q8NO3S<oQ8EQ13Q22Q<lQ8HQ20f1O6Q8FQ8PpB212NpB012LQ1>Q3vfYO1Q32O2S<pepB012Mf0O1Q<iQ<oQ8EQ13Q22Q<lQ8HQ21f1O6Q8FQ8PpB212NpB012LQ<pepB012Mf0O1n200100000021100011000pB012Lf0O1n200100000021100011000pB012LO4Q18Q12Q13Q14Q15Q<6O1O1S<qQ1}O3Q18Q1>Q1IQ84Q1_Q;xO1S<rO1S<sO2Q1>Q1uQ1`Q1^Q<rO1S<tQ88Q1AQ1DO1Q<sO2O2Q1AQ1DO1O2Q32O2O2pB1000Q1qQ12Q13Q<qQ1~O3Q1qQ12Q13Q<qQ20O3Q12Q13Q<qQ21O3O2O2Q1>Q<tQ32O2pB1000O2eQ<7eO4O4O4O4O4O4O4Q18Q;zQ<=O2eQ14Q15Q16p+02BO1O1O1S<up+02@O6Q18Q1>Q1`Q1aQ1bQ1cQ1@Q3`Q3OQ3PQ3Pp+02BQ<4O2S<vQ3tQ3iQ16Q<vO1Q<5O2Q3vfTO1O2O2fSO2Q22O2S<wO1S<xO1S<yO2Q1?Q<xO1S<zO2S<{Q6AO2Q18Q1>Q1`Q1`Q1aQ32Q<{O2Q13Q1HQ14Q15Q16Q<wO1S<|O1O1Q1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1^Q1_Q<|O1O1S<}Q<}Q<}Q<}Q1AQ1DO1Q1IQ1IQ1IQ1IQ1IQ1In01121000P0000000000000000000000000000000000000000000000000000000000000000O2Q3@Q1jQ<wO1S<~O1S=0O2Q1`Q1`Q;{Q13Q1HQ<uQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1^Q1_Q16p+02BO1O1O1S=1Q=1Q=1Q=1Q1AQ1DO1Q1IQ1IQ1IQ1IQ1IQ1In01121000P0000000000000000000000000000000000000000000000000000000000000000O2Q6@O2O2Q18Q12Q1HQ1`Q=0Q1iQ<~O1O2Q;}O3Q18Q1>Q6@Q=0O2Q18Q1>Q1IQ<yO2Q18Q1>Q1IQ<zO2Q18Q1>Q1IQ<}O2Q6vQ<|O1O2O2O2O2O2O2O2eQ6dp+02BQ<wO2eQ1;p+02BQ3JQ<wO1O2epB012bQ12Q1xQ;rQ1yO3Q3xQ3pQ3yQ3qfTO1Q3zO2Q1IO2O1Q1xQ36Q12Q1xQ;pf0O3Q1xQ12Q1xQ3xQ3pQ3yQ3qfWO1Q3zO2Q1IO2O1f0O3Q1;p+02FQ1xQ39f1Q3JQ3`Q3PQ3OQ3PQ3Pp+02FQ3iQ16p+02FO1Q1IO2S=2O2S=3Q3tQ3iQ16Q=3O1Q1`Q1IfVO2S=4O2Q3vfXO1O2O2fWO2S=5Q3iQ16Q=5O1S=6Q3jQ1DO1O2O2Q3aO2O1Q1xQ39Q3xQ3pQ3yQ3qfXO1Q3}O2Q1IO2O1S=7Q3JQ3bQ=5Q40O2O1Q41Q3`Q3PQ=5Q42Q=6Q3yQ3qfXO1Q2CO2O2O2Q1}O2O1n0100000020001n0100000020101O2i2c3E32pB112cf1Q12Q1xQ3xQ3pQ3yQ3qfVO1Q3zO2Q1IO2O1S=8Q46O3Q6cQ13Q17Q13Q18Q1>Q1`Q1aQ1bQ1cfWO1O2Q1?fWO1O2S=9Q1`Q1aQ1bQ1cQ1@p+02FO1O1O2Q6GO2S=:O2Q18Q1>Q1`Q1`Q1aQ32Q=9O2Q1IO2Q6IO2Q1`Q1`Q1aQ32Q=:O2Q13Q1Hf0Q1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1^Q1_Q16p+02FO1O1S=;O1S=<Q=<Q=<Q=<Q1AQ1DO1Q1IQ1IQ1IQ1IQ1IQ1In01121000P0000000000000000000000000000000000000000000000000000000000000000O2Q6IO2O2Q18Q12Q1HQ1`Q6IQ1iQ1jp+02FO1O1O2S==Q==O3Q18Q1>Q6IQ6IO2Q18Q1>Q1IQ1cfWO1O2Q18Q1>Q1IQ1?fWO1O2Q18Q1>Q1IQ3vfXO1O2Q6vQ8xQ3iQ3tQ3iQ=2Q=4O2Q3vfXO1O2Q3jQ1DO1O2Q3aO2S=>O1O2O2O2O2O2O2O2pB0122Q4EQ1>Q1`Q1aQ1bQ1cfVO1O2Q1?fVO1O2S=?Q1`Q1aQ1bQ<MO2Q6EO2S=@O2S=AQ18Q1>Q1`Q1`Q1aQ32Q=?O2Q1IO2Q<WO2Q1`Q1`Q1aQ32Q=@O2S=BQ1IO2Q<WO2O2S=CQ18Q12Q1HQ1`Q<WQ<ZO2S=DQ=DO3S=EQ18Q1>Q<WQ<WO2S=FQ18Q1>Q1IQ1cfVO1O2S=GQ18Q1>Q1IQ1?fVO1O2S=HQ18Q1>Q1IQ3vfWO1O2S=IQ6vQ8xQ3iQ3tQ3iQ3iQ16p+02EO1Q1IO2S=JQ1`Q1IfUO2S=KO2Q3vfWO1O2Q3jQ1DO1O2Q3aO2S=LO1S=MO2S=NO2S=OO2S=PO2S=QO2S=RO2S=SQ4lQ1wQ6EO2S=TQ4nQ1>Q1IQ6GO2Q1LQ1IQ1vQ1wQ1?Q1@p+02GO1O1O2O2pB1000pB1000S=UQ4rQ4sQ4tQ1wQ:Uf1O3pB0000pB012:S=VQ4rQ4sQ1>Q1IQ1vQ1wQ:UO2O2pB1000pB112:S=WQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ5EQ4xQ<FQ5EQ4xQ<FQ5EQ4xQ<FQ<GO3S=XO3O3S=YQ4yQ4xO1Q5QQ1HQ5QQ1HQ5QQ1HQ5QQ1HQ5SQ1HO1f7Q4zQ1Hf7O2S=ZO4f4Q5QQ1HQ7Xf7Q5SQ1HO1O4O4f2Q5SQ1HO1O4f1Q5QQ1HQ5SQ1HO1f3Q5QQ1HQ5SQ1HO1f7Q5QQ1HQ7Wf7Q5SQ1HO1O4O4O4O4Q4|Q1HO1Q4}Q4~Q1HO1Q50Q51Q51Q52g06VaS=[Q4~Q1HO1Q50Q51Q51g03<<S=\Q4~Q1HO1Q50Q51Q51g06WES=]Q53Q4~Q1HO1Q50Q51Q51Q=]Q54Q1HQ58Q1HQ1CQ1CQ2~O1S=^O1O2Q7jQ56O4S=_Q5:O7S=`O6S=ag06WeQ4~Q1HO1Q50Q51Q51Q=]O5S=bO6Q5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q=[Q4~Q1HO1Q50Q51Q51Q53Q4~Q1HO1Q50Q51Q51Q=]Q54Q1HQ58Q1HQ1BQ1BQ4KO1S=cO1O2Q7jQ56O4S=dQ5:O7g06XIQ4~Q1HO1Q50Q51Q51Q=]O5S=eO6Q5<Q51O1Q<KO8S=fO8Q5>Q5?pB212;pB212<pB212=pB012>pB012BpB012FpB012GpB012HpB012Ii2d4__x7pB012dQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ12Q1xQ3xQ3pf6Q1IO2S=gO1Q46O3Q12Q1xQ=gQ1yO3Q1>Q1AQ1DO1f6O2Q12Q1HQ7RQ1uQ1`Q1aQ1bf5O2f6O2f7O2O3Q1>Q1If7O2S=hQ=hQ1>Q<LQ1`Q1aQ1bf8O2f9O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB112>pB112BpB112FpB112GpB112HpB112IpB112df0Q3yQ3qfZO1Q3zO2S=iQ3qfZO1fXQ:UQ1cQ1@p+02HO1O1S=jQ1?fYO1Q1cfYO1f3f6f>fOp+01Hp+01LO=pB212?pB212@pB212AQ4EQ=CQ=RQ=TQ=UQ=VQ=WQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ5EQ4xg01^hS=kQ5OQ5FQ5GQ1HQ5OQ5GQ1HQ5HQ1HQ5IQ<CO1S=lO2Q<DO3O3Q5PO2O2S=mQ5EQ4xQ=mQ5EQ4xQ=mQ5EQ4xQ=mQ4wQ4xO1O3O3O3O3S=nQ4yQ4xO1Q5QQ1HQ5QQ1HQ5QQ1HQ5QQ1HQ5SQ1HO1f8Q=ZO4S=of4Q5SQ1HO1O4f2Q5SQ1HO1O4f1Q5QQ1HQ5QQ1HQ5QQ1HQ5SQ1HO1f8Q4zQ1Hf8O2S=pO4S=qf5Q5QQ1HQ7Wf8Q5SQ1HO1O4S=rO4f3Q5SQ1HO1O4O4Q4|Q1HO1Q4}Q4~Q1HO1Q50Q51Q51Q52Q=[Q4~Q1HO1Q50Q51Q51Q=\Q4~Q1HO1Q50Q51Q51Q=]Q53Q4~Q1HO1Q50Q51Q51Q=]Q54Q1HQ58Q1HQ1BQ=^O1O2Q7jQ56O4S=sQ5:O7O6S=tQ=bO6S=uQ5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q=[Q4~Q1HO1Q50Q51Q51Q=`Q=eO6Q5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q<QQ5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q<RQ5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q7lQ5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q<JQ5<Q51O1Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ7`Q57Q<SO4Q5:O7O8O8S=vO8O8O8S=wO8Q5>Q5?pB212;pB212<pB212=pB012>pB012BpB012FpB012GpB012HpB012IpB012di2e4__x8pB012eQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ12Q1xQ3xQ3pf7Q1IO2S=xO1S=yQ46O3S=zQ12Q1xQ=xQ1yO3S={Q1>Q1AQ1DO1f7O2S=|Q12Q1HQ7RQ1uQ<Lf8O2S=}O3Q1>Q1If8O2S=~Q=~Q1>Q1`Q1`Q1aQ32Q<LO2Q1IO2S>0f8O2Q1`Q1`Q1aQ32Q1`Q1aQ1bf9O2f:O2S>1O2S>2Q1IO2f8O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB112>pB112BpB112FpB112GpB112HpB112IpB112dpB112ef0Q=iQ3qfZO1fXQ:UQ=jQ3@Q1jp+02HO1O1S>3Q1?fYO1Q1cfYO1f3f6f>fOp+01Hp+01LO>pB212?pB212@pB212AQ4EQ=EQ=QQ=TQ=UQ=VQ=WQ<XQ<Yf0Q1iQ1jp+02HO1O1S>4Q>3O2pB212?pB212@pB212AQ4EQ=FQ=PQ=TQ=UQ=VQ=WQ<[Q<\f0Q>3O1pB212?pB212@pB212AQ4EQ=GQ=OQ=TQ=UQ=VQ=WQ<_Q<bf0Q=jQ1cfYO1fGp+01LO4pB212?pB212@pB212AQ4EQ=HQ=NQ=TQ=UQ=VQ=WQ<cQ<df0Q=jQ1?fYO1fCp+01LO4pB212?pB212@pB212AQ4EQ=IQ=MQ=TQ=UQ=VQ=WQ<cQ<df0Q=jQ3vfZO1f:p+01LO4pB212?pB212@pB212AQ4EQ93Q18Q1>Q1IQ84Q=;O1S>5O2Q1>Q1uQ1`Q3vfXO1Q88Q1AQ1DO1Q>5O2O2Q1AQ1DO1O2Q32O2O2pB1000Q98Q<npB1000Q93Q9:Q8FQ8JQ18Q1>Q1IQ84Q1_Q16p+02GO1O1O1S>6O2Q1>Q1uQ1`Q3vfYO1Q88Q1AQ1DO1Q>6O2O2Q1AQ1DO1O2Q32O2O2f0O2pB212LpB012MQ98Q1qQ94Q97Q<pf0Q94Q12Q8LQ8MQ3vfZO1Q32O2Q8NO3Q9;pB012LQ1>Q3vfZO1Q32O2epB012Mf0O1Q97Q1qQ95Q96Q1>Q3vf[O1Q32O2S>7f0Q95Q12Q8LQ8MQ3vf\O1Q32O2Q8NO3S>8Q9<pB012LQ1>Q3vf\O1Q32O2S>9epB012Mf0O1Q96Q>8Q9=pB012LQ>9epB012Mf0O1n200100000021100011000pB012Lf0O1n200100000021100011000pB012LO4Q18Q12Q13Q14Q15Q=LO1O1S>:Q1}O3Q18Q1>Q1IQ84Q1_Q=>O1S>;O1S><O2Q1>Q1uQ1`Q1^Q>;O1S>=Q88Q1AQ1DO1Q><O2O2Q1AQ1DO1O2Q32O2O2pB1000Q1qQ12Q13Q>:Q1~O3Q1qQ12Q13Q>:Q20O3Q12Q13Q>:Q21O3O2O2Q1>Q>=Q32O2pB1000O2eQ=MeO4O4O4O4O4O4O4Q18Q=AQ=SO2eQ14Q15Q16p+02EO1O1O1S>>p+02CO6Q18Q1>Q1`Q1aQ1bQ1cQ1@Q3`Q3PQ3OQ3PQ3Pp+02EQ=JO2S>?Q3tQ3iQ16Q>?O1Q=KO2Q3vfWO1O2O2fVO2S>@Q3iQ16Q>@O1Q3jQ1DO1O2O2Q3aO2S>AO1S>BO1S>CO2Q1?Q>BO1S>DO2S>EQ=@O2Q18Q1>Q1`Q1`Q1aQ32Q>EO2Q13Q1HQ14Q15Q16Q>AO1S>FO1O1Q1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1^Q1_Q>FO1O1S>GQ>GQ>GQ>GQ1AQ1DO1Q1IQ1IQ1IQ1IQ1IQ1In01121000P0000000000000000000000000000000000000000000101010100000000000000O2Q3@Q1jQ>AO1S>HO1S>IO2Q1`Q1`Q=BQ13Q1HQ>>Q1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1^Q1_Q16p+02EO1O1O1S>JQ>JQ>JQ>JQ1AQ1DO1Q1IQ1IQ1IQ1IQ1IQ1In01121000P0000000000000000000000000000000000000000000000000000000000000000O2Q<WO2O2Q18Q12Q1HQ1`Q>IQ1iQ>HO1O2Q=DO3Q18Q1>Q<WQ>IO2Q18Q1>Q1IQ>CO2Q18Q1>Q1IQ>DO2Q18Q1>Q1IQ>GO2Q6vQ>FO1O2O2O2O2O2O2O2eQ6dp+02EQ>AO2eQ1;p+02EQ3JQ>AO1O2epB012cQ12Q1xQ=8Q1yO3Q3xQ3pQ3yQ3qfWO1Q3}O2Q1IO2O1Q1xQ36Q12Q1xQ=7f0O3Q1xQ12Q1xQ3xQ3pQ3yQ3qfZO1Q3}O2Q1IO2O1f0O3Q1;p+02IQ1xQ39f1Q3JQ3bQ3OQ3PQ3Pp+02IQ3iQ16p+02IO1Q1IO2S>KO2S>LQ3tQ3iQ16Q>LO1Q1`Q1IfYO2S>MO2Q3vf[O1O2O2fZO2S>NQ40O2O1Q41Q3`Q3PQ>NQ42Q16Q>NO1Q3yQ3qf[O1Q2CO2O2O2Q1}O2O1n0100000020001O2i2f3E64pB112ff1Q12Q1xQ3xQ3pQ3yQ3qfYO1Q3}O2Q1IO2O1S>OQ46O3Q6cQ13Q17Q13Q18Q1>Q1`Q1aQ1bQ1cfZO1O2Q1?fZO1O2S>PQ1`Q1aQ1bQ1cQ1@p+02IO1O1O2Q6XO2S>QO2Q18Q1>Q1`Q1`Q1aQ32Q>PO2Q1IO2Q3@Q1jp+02IO1O1S>RO2Q1`Q1`Q1aQ32Q>QO2Q13Q1Hf0Q1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1^Q1_Q16p+02IO1O1S>SO1S>TQ>TQ>TQ>TQ1AQ1DO1Q1IQ1IQ1IQ1IQ1IQ1In01121000P0000000000000000000000000000000000000000000000000000000000000000O2Q>RO2O2Q18Q12Q1HQ1`Q>RQ1iQ1jp+02IO1O1O2S>UQ>UO3Q18Q1>Q>RQ>RO2Q18Q1>Q1IQ1cfZO1O2Q18Q1>Q1IQ1?fZO1O2Q18Q1>Q1IQ3vf[O1O2Q6vQ8xQ3tQ3iQ>KQ>MO2Q3vf[O1O2Q9RO2S>VO1O2O2O2O2O2O2O2pB0122Q4EQ1>Q1`Q1aQ1bQ1cfYO1O2Q1?fYO1O2S>WQ1`Q1aQ1bQ=jO2Q:UO2S>XO2S>YQ18Q1>Q1`Q1`Q1aQ32Q>WO2Q1IO2Q>3O2Q1`Q1`Q1aQ32Q>XO2S>ZQ1IO2Q>3O2O2S>[Q18Q12Q1HQ1`Q>3Q>4O2S>\Q>\O3S>]Q18Q1>Q>3Q>3O2S>^Q18Q1>Q1IQ1cfYO1O2S>_Q18Q1>Q1IQ1?fYO1O2S>`Q18Q1>Q1IQ3vfZO1O2S>aQ6vQ8xQ3tQ3iQ3iQ16p+02HO1Q1IO2S>bQ1`Q1IfXO2S>cO2Q3vfZO1O2Q9RO2S>dO1S>eO2S>fO2S>gO2S>hO2S>iO2S>jO2S>kQ4lQ1wQ:UO2S>lQ4nQ1>Q1IQ6XO2Q1LQ1IQ1vQ1wQ6KO2O2pB1000pB1000S>mQ4rQ4sQ4tQ1wQ6Qf1O3pB0000pB012:S>nQ4rQ4sQ1>Q1IQ1vQ1wQ6QO2O2pB1000pB112:S>oQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ=YQ4yQ4xO1Q5QQ1HQ5QQ1HQ5QQ1HQ=of4Q5QQ1HQ7Xf8Q5SQ1HO1O4O4f2Q5SQ1HO1O4f1Q5QQ1HQ5QQ1HQ=qf8Q5SQ1HO1O4f3Q5QQ1HQ5SQ1HO1f8Q=rO4O4O4S>pQ4|Q1HO1Q4}Q4~Q1HO1Q50Q51Q51Q52Q=uQ5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q=[Q4~Q1HO1Q50Q51Q51Q=aQ=eO6Q5<Q51O1Q=fO8O8Q5>Q5?pB212;pB212<pB212=pB012>pB012BpB012FpB012GpB012HpB012IpB012dpB012eQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ=zQ12Q1xQ=yQ1yO3Q={Q=|Q12Q1HQ7cQ=}O3Q=~Q=~Q1>Q<UQ>1O2pB1000pB1000pB1000pB1000S>qpB1000pB1000pB1000pB112>pB112BpB112FpB112GpB112HpB112IpB112dpB112ef0Q3yQ3qf]O1Q3}O2S>rQ3yQ3qf]O1Q3zO2S>sQ3qf]O1f[Q6QQ6gQ1?f\O1Q1cf\O1f3f6f9fAfRp+01Kp+01OO?pB212?i2g7__sat65pB212gi2h7__sat66pB212hQ4EQ>[Q>jQ>lQ>mQ>nQ>oQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ=nQ4yQ4xO1Q5QQ1HQ5QQ1HQ5QQ1HQ5QQ1HQ5SQ1HO1f9Q=ZO4f4Q5SQ1HO1O4f2Q5QQ1HQ5QQ1HQ5SQ1HO1f9Q4zQ1Hf9O2S>tO4f9Q5SQ1HO1O4O4f1Q5QQ1HQ5QQ1HQ5QQ1HQ5SQ1HO1f9Q=pO4f5Q5QQ1HQ7Wf9Q5SQ1HO1O4O4f3Q5SQ1HO1O4O4Q4|Q1HO1Q4}Q4~Q1HO1Q50Q51Q51Q52Q=[Q4~Q1HO1Q50Q51Q51Q=\Q4~Q1HO1Q50Q51Q51Q=]Q53Q4~Q1HO1Q50Q51Q51Q=]Q54Q1HQ58Q1HQ1CQ1BQ2~O1S>uO1O2Q7jQ56O4S>vQ5:O7O6Q=bO6Q5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q=[Q4~Q1HO1Q50Q51Q51Q=tQ=eO6Q5<Q51O1Q=wO8O8Q5>Q5?pB212;pB212<pB212=pB012>pB012BpB012FpB012GpB012HpB012IpB012dpB012ei2i4__x9pB012iQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ12Q1xQ3xQ3pf8Q1IO2S>wO1S>xQ46O3Q12Q1xQ>xQ1yO3Q12Q1xQ>wQ1yO3Q1>Q1AQ1DO1f8O2Q12Q1HQ7cQ1uQ<Uf9O2O3Q1>Q1If9O2S>yQ>yQ1>Q1`Q<Vf9O2Q1`Q1`Q1aQ32Q1`Q1aQ1bf:O2f;O2S>zO2Q1IO2f9O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112>pB112BpB112FpB112GpB112HpB112IpB112dpB112epB112if0Q>rQ>sQ3qf]O1f[Q6QQ6gQ6nQ1?f\O1Q1cf\O1f3f6f9fAfRp+01Kp+01OO@pB212?pB212gpB212hQ4EQ>]Q>iQ>lQ>mQ>nQ>oQ<XQ<Yf0Q6pQ6nO2pB212?pB212gpB212hQ4EQ>^Q>hQ>lQ>mQ>nQ>oQ<[Q<\f0Q6nO1pB212?pB212gpB212hQ4EQ>_Q>gQ>lQ>mQ>nQ>oQ<_Q<bf0Q6gQ1cf\O1fJp+01OO4pB212?pB212gpB212hQ4EQ>`Q>fQ>lQ>mQ>nQ>oQ<cQ<df0Q6gQ1?f\O1fFp+01OO4pB212?pB212gpB212hQ4EQ>aQ>eQ>lQ>mQ>nQ>oQ<cQ<df0Q6gQ3vf]O1f=p+01OO4pB212?pB212gpB212hQ4EQ9}Q18Q1>Q1IQ84Q>SO1S>{O2Q1>Q1uQ1`Q3vf[O1Q88Q1AQ1DO1Q>{O2O2Q1AQ1DO1O2Q32O2O2pB1000Q:4Q>7pB1000Q9}Q:6Q8FQ8JQ18Q1>Q1IQ84Q75O1S>|O2Q1>Q1uQ1`Q3vf\O1Q88Q1AQ1DO1Q>|O2O2Q1AQ1DO1O2Q32O2O2f0O2pB212LpB012MQ:4Q1qQ:0Q:3Q>9f0Q:0Q12Q8LQ8MQ3vf]O1Q32O2Q8NO3Q:8pB012LQ1>Q3vf]O1Q32O2epB012Mf0O1Q:3Q1qQ:1Q:2Q1>Q3vf^O1Q32O2f0Q:1Q12Q8LQ8MQ3vf_O1Q32O2Q8NO3S>}Q:;pB012LQ1>Q3vf_O1Q32O2S>~epB012Mf0O1Q:2Q>}Q:=pB012LQ>~epB012Mf0O1n200100000021100011000pB012Lf0O1n200100000021100011000pB012LO4Q18Q12Q13Q14Q15Q>dO1O1S?0Q1}O3Q18Q1>Q1IQ84Q1_Q>VO1S?1O1S?2O2Q1>Q1uQ1`Q1^Q?1O1S?3Q88Q1AQ1DO1Q?2O2O2Q1AQ1DO1O2Q32O2O2pB1000Q1qQ12Q13Q?0Q1~O3Q1qQ12Q13Q?0Q20O3Q12Q13Q?0Q21O3O2O2Q1>Q?3Q32O2pB1000O2eQ>eeO4O4O4O4O4O4O4Q18Q>YQ>kO2eQ14Q15Q16p+02HO1O1O1S?4p+02FO6Q18Q1>Q1`Q1aQ1bQ1cQ1@Q3bQ3OQ3PQ3Pp+02HQ>bO2S?5Q3tQ3iQ16Q?5O1Q>cO2Q3vfZO1O2O2fYO2Q40O2S?6O1S?7O1S?8O2Q1?Q?7O1S?9O2S?:Q>XO2Q18Q1>Q1`Q1`Q1aQ32Q?:O2Q13Q1HQ14Q15Q16Q?6O1S?;O1O1Q1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1^Q1_Q?;O1O1S?<Q?<Q?<Q?<Q1AQ1DO1Q1IQ1IQ1IQ1IQ1IQ1In01121000P0000000000000000000000000000000000000000000000000000000000000000O2Q3@Q1jQ?6O1S?=O1S?>O2Q1`Q1`Q>ZQ13Q1HQ?4Q1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1^Q1_Q16p+02HO1O1O1S??Q??Q??Q??Q1AQ1DO1Q1IQ1IQ1IQ1IQ1IQ1In01121000P0000000000000000000000000000000000000000000000000000000000000000O2Q>3O2O2Q18Q12Q1HQ1`Q?>Q1iQ?=O1O2Q>\O3Q18Q1>Q>3Q?>O2Q18Q1>Q1IQ?8O2Q18Q1>Q1IQ?9O2Q18Q1>Q1IQ?<O2Q6vQ?;O1O2O2O2O2O2O2O2eQ6dp+02HQ?6O2eQ1;p+02HQ3JQ?6O1O2epB012fQ12Q1xQ>OQ1yO3Q1HQ1HQ18Q12Q1xQ3pf1f0O2S?@Q1yO3Q;`Q12Q1Hf2f1O3S?AO1pB1000S?BQ;`Q12Q1Hf1f0O3S?CO1Q12Q1xQ3pf2f1O2S?DQ1yO3S?EpB1000Q?EQ;`Q12Q1Hf3f2O3S?FO1pB1000g03:Of1f0O2f1n2001000000120000000pB0123pB0121Q1HQ1HQ?BpB1123pB1121f0Q3qf[O1Q1If7O3Q;`Q12Q1HQ3qf[O1Q1IO3O1Q1xQ18Q12Q1xQ3xf0O1Q1yO3Q12Q1xf1Q46O3pB1000S?GQ12Q1xf0Q46O3Q12Q1xQ3xf1O1Q1yO3S?HpB1000Q?HQ12Q1xf2Q46O3pB1000g03IUf0O1f1n2001000000120000000i2j1bpB012jS?IQ1xQ?GpB112jS?Jf0Q3pQ>sQ1IO2S?Kf6O2Q12Q1xQ?KQ46O3Q1HQ1HQ18Q12Q1xQ?@Q46O3Q?ApB1000S?LQ?CQ12Q1xQ?DQ46O3S?MpB1000Q?MQ?FpB1000g03>Pf1f0O2f1n2001000000120000000pB0122pB0128S?NQ1HQ1HQ?LpB1122pB1128S?Of0Q3yQ3qf_O1Q3zO2S?PQ1If1O3Q12Q1HQ?PQ1IO3Q?IQ?Jf0Q3pQ3yQ3qfaO1Q3}O2Q1IO2S?Qf7O2Q12Q1xQ?QQ46O3Q?NQ?Of0Q3yQ3qfcO1Q3}O2S?RQ1If1O3Q12Q1HQ?RQ1IO3fCf8f4f0O3Q18Q1>Q;bQ3vfdO1O2Q1>Q1uQ1`Q3vfdO1Q88Q1AQ1DO1Q3yQ3qfdO1Q2CO2O2O2Q1AQ1DO1O2Q32O2O2Q18Q1>Q;bQ3vfeO1O2Q1>Q1uQ1`Q3vfeO1Q88Q1AQ1DO1Q3yQ3qfeO1Q2CO2O2O2Q1AQ1DO1O2Q32O2Q1;p+02TQ41Q3`Q3PQ3OQ3PQ3Pp+02TQ3iQ16p+02TO1Q1IO2O2S?SQ3tQ3iQ16Q?SO1Q1`Q1IfdO2O2Q3vffO1O2O2feO2S?TQ42Q16Q?TO1Q3yQ3qffO1Q2CO2O2O2Q1}O2O1O2f0Q1>Q;bQ3vfgO1O2Q1>Q1uQ1`Q3vfhO1Q88Q1AQ1DO1Q3yQ3qfhO1Q2CO2O2O2Q1AQ1DO1O2Q32O2Q6cQ1HQ1vQ1wQ3yQ3qfiO1Q2CO2S?UO2Q1HQ1>Q1AQ1DO1f0O2i2k1zpB012kg036IS?VQ3qfiO1O1Q18Q1>Q1IQ?UO2Q1>Q?UQ2CO2O2g03;UQ1wQ1IQ3yQ3qfjO1Q2CO2S?WQ4lQ1wQ1?Q1@p+02XO1O1S?XO2S?YQ4nQ1>Q1IQ1?Q1@p+02YO1O1S?ZO2Q1LQ1IQ1vQ1wQ1?Q1@p+02ZO1O1S?[O2O2pB1000pB1000S?\Q4rQ4sQ4tQ1wQ1?Q1@p+02[O1O1S?]f1O3pB0000pB012:S?^Q4rQ4sQ1>Q1IQ1vQ1wQ?]O2O2pB1000pB112:S?_Q4wQ4xO1Q4yQ4xO1Q5SQ1HO1Q4|Q1HO1Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ56g00l8Q55Q1HQ1wO2O4Q5:O7Q5>Q5?pB212;pB212<pB212=Q4nf0pB212?i2l8__sat259pB212li2m8__sat260pB212mQ?YQ?\Q?^Q?_p-0Q1HQ1HQ1HQ1HQ1HQ4wQ4xO1Q4yQ4xO1Q5QQ1HQ5QQ1HQ5QQ1HQ5QQ1HQ5SQ1HO1f5Q7IO4f5Q5SQ1HO1O4f5Q5QQ1HQ5QQ1HQ5SQ1HO1f5Q7XO4f5Q5SQ1HO1O4O4f1Q5QQ1HQ5QQ1HQ5QQ1HQ5SQ1HO1f2Q7GO4f5Q5SQ1HO1O4f5Q5SQ1HO1O4O4Q4|Q1HO1Q4}Q4~Q1HO1Q50Q51Q51Q52Q5=Q4~Q1HO1Q50Q51Q51Q52Q5;Q7{Q4~Q1HO1Q50Q51Q51Q52f7O6O7Q5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q53Q4~Q1HO1Q50Q51Q51Q52Q>vQ5:O7S?`Q5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q53Q4~Q1HO1Q50Q51Q51Q52Q=sQ5:O7S?aQ5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q=\Q4~Q1HO1Q50Q51Q51Q52Q53Q4~Q1HO1Q50Q51Q51Q52Q=_Q5:O7S?bO6S?cQ5<Q51O1Q<^O8O8O8O8Q5>Q5?pB212;pB212<pB212=pB012>pB012BpB012FpB012GpB012HpB012JS?dp-0Q1HQ1HQ1HQ1HQ1HQ18Q5@f5O2Q12Q1Hf5Q1IO3S?eQ?eQ?eQ8FpB1000Q7pQ7ppB1000pB1000pB1000pB1000pB1000pB112>pB112BpB112FpB112GpB112HpB112JS?ff0Q1>Q3yQ3qfmO1Q2CO2S?gQ2CO2Q3yQ3qfmO1Q3}O2S?hQ3yQ3qfmO1Q3zO2S?iQ3qfmO1Q1cQ1@p+02[O1O1S?jQ?gf3f9f=fAp+01_O;pB212?pB212lpB212mO5i2n4Hl15pB212nQ88Q1AQ1DO1Q?UO2S?kg03<`Q?UO1O6Q1>Q1AQ1DO1Q?kO2g06Xmp+02XQ3`Q3PQ3OQ3PQ3Pp+02XQ3iQ16p+02XO1Q1IO2S?lO2S?mQ3tQ3iQ16Q?mO1Q1`Q1IfhO2S?nO2Q3vfjO1O2O2fiO2S?oQ42Q16Q?oO1Q?WO2O2Q1}O2S?pQ41Q?pO1Q6cQ13Q17Q13Q18Q1>Q1`Q1aQ1bQ1cfjO1O2Q1?fjO1O2S?qQ1`Q1aQ1bQ1cQ1@p+02YO1O1O2Q?ZO2S?rO2Q18Q1>Q1`Q1`Q1aQ32Q?qO2Q3vfkO1O2Q3@Q1jp+02YO1O1S?sO2Q1`Q1`Q1aQ32Q?rO2Q13Q1Hf0Q1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1^Q1_Q16p+02YO1O1O1S?tQ?tQ?tQ?tQ1AQ1DO1Q1IQ1IQ1IQ1IQ1IQ1In01121000P0000000000000000000000000000000000000000000000000000000000000000O2Q?sO2O2Q18Q12Q1HQ1`Q?sQ1iQ1jp+02YO1O1O2S?uQ?uO3Q18Q1>Q?sQ?sO2Q18Q1>Q1IQ1cfjO1O2Q18Q1>Q1IQ1?fjO1O2Q18Q1>Q1IQ3vfkO1O2Q6vQ8xQ42Q3tQ3iQ3iQ16p+02YO1Q1IO2S?vQ1`Q1IfiO2S?wO2Q3vfkO1O2Q3yQ3qfkO1Q2CO2S?xO2Q1}O2S?yO1O2O2O2O2O2O2O2pB0122Q4EQ1>Q1`Q1aQ1bQ1cfiO1O2Q1?fiO1O2S?zQ1`Q1aQ1bQ1cQ1@p+02XO1O1O2Q?XO2S?{O2S?|Q18Q1>Q1`Q1`Q1aQ32Q?zO2Q3vfjO1O2Q3@Q1jp+02XO1O1S?}O2Q1`Q1`Q1aQ32Q?{O2S?~Q1IO2Q?}O2O2S@0Q18Q12Q1HQ1`Q?}Q1iQ1jp+02XO1O1O2S@1Q@1O3S@2Q18Q1>Q?}Q?}O2S@3Q18Q1>Q1IQ1cfiO1O2S@4Q18Q1>Q1IQ1?fiO1O2S@5Q18Q1>Q1IQ3vfjO1O2S@6Q6vQ8xQ42Q3tQ3iQ?lQ?nO2Q3vfjO1O2Q?WO2Q1}O2S@7O1S@8O2S@9O2S@:O2S@;O2S@<O2S@=O2S@>Q?YQ?\Q?^Q?_Q1HQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ=XQ4yQ4xO1Q>pQ4|Q1HO1Q4}Q4~Q1HO1Q50Q51Q51Q52Q?aQ5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q?bQ5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q=\Q4~Q1HO1Q50Q51Q51Q52Q53Q4~Q1HO1Q50Q51Q51Q52Q=dQ5:O7O6Q5<Q51O1Q<KO8O8O8Q5>Q5?pB212;pB212<pB212=pB012>pB012BpB012FpB012GpB012HpB012IpB012dpB012eQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ12Q1Hf7Q1IO3S@?Q@?Q@?Q8FpB1000S@@Q>qpB1000pB1000pB1000pB112>pB112BpB112FpB112GpB112HpB112IpB112dpB112ef0Q?hQ?iQ3qfmO1fkQ?]Q?jQ1?flO1Q1cflO1f9f=fAfQfbp+01[p+01_O?pB212?pB212lpB212mQ4EQ@0Q@=Q?YQ?\Q?^Q?_Q1HQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ5EQ4xQ5FQ5GQ1HQ5HQ1HQ5IQ5IQ5IQ5IQ=lO1O1O1S@AO1O2Q5GQ1HQ5HQ1HQ@AO2Q<OO3O3Q5PO2S@BQ5EQ4xQ@BQ4wQ4xO1O3O3Q4yQ4xO1Q5QQ1HQ5QQ1HQ5QQ1HQ5QQ1HQ5SQ1HO1f;Q=pO4f4Q5SQ1HO1O4f2Q5QQ1HQ5QQ1HQ5SQ1HO1f;Q4zQ1Hf:O2O4f6Q5QQ1HQ=Zf;Q5SQ1HO1O4O4O4f1Q5QQ1HQ5QQ1HQ5QQ1HQ5SQ1HO1f;Q>tO4f5Q5SQ1HO1O4f3Q5QQ1HQ5QQ1HQ5SQ1HO1f;Q4zQ1Hf;O2O4f;Q5SQ1HO1O4O4O4Q4|Q1HO1Q4}Q4~Q1HO1Q50Q51Q51Q52Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ<HQ57Q58Q1HQ1BQ>uO1O2S@CO4Q5:O7Q5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ7ZQ1HQ5WQ1HQ7KQ@CO3Q<HO3Q57Q7\O4Q5:O7Q5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q?`Q5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q?aQ5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q?cQ5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ<HQ57Q58Q1HQ1CQ=cO1O2S@DO4Q5:O7Q5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ5ZQ7jQ7ZQ1HQ5WQ1HQ5XQ1HQ5YQ7]O3Q7[O3S@EQ@DO3O4Q5:O7Q5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ56Q57Q7[O4Q5:O7Q5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q7lQ5<Q51O1Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ5WQ1HQ5WQ1HQ7_Q7KO3Q7LO3Q57Q5WQ1HQ5WQ1HQ5XQ1HQ7\Q@EO3Q56O3Q7LO3O4Q5:O7O8O8O8O8O8O8O8O8O8Q5>Q5?pB212;pB212<pB212=pB012>pB012BpB012FpB012GpB012HpB012IpB012dpB012epB012ii2o5__x10pB012oi2p5__x11pB012pQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ1>Q1AQ1DO1f:O2Q1>Q1uQ1`f3f;O2Q1AQ1DO1O2Q32O2Q12Q1Hf;Q1IO3S@FQ@FQ@FQ8FpB1000Q1>Q1AQ1DO1f;O2Q12Q1HQ<LQ1uQ>zf<O2O3Q1>Q1If<O2S@GQ@GQ1>Q1`Q1`Q>2f;O2f<O2Q1`Q1`Q1aQ32Q1`Q1aQ1bf=O2f>O2O2Q1IO2f<O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112>pB112BpB112FpB112GpB112HpB112IpB112dpB112epB112ipB112opB112pf0Q88Q1AQ1DO1Q?gO2Q?hQ?iQ3qfmO1fkQ?]Q?jQ3@Q1jp+02[O1O1S@HQ3vfmO1Q1?flO1Q1cflO1f3f4f9f=fAfQfbp+01[p+01_ODpB212?pB212lpB212mQ4EQ@2Q@<Q?YQ?\Q?^Q?_Q<XQ<Yf0Q1iQ1jp+02[O1O1Q@HO2pB212?pB212lpB212mQ4EQ@3Q@;Q?YQ?\Q?^Q?_Q<[Q<\f0Q@HO1pB212?pB212lpB212mQ4EQ@4Q@:Q?YQ?\Q?^Q?_Q<_Q<bf0Q?jQ1cflO1fZp+01_O4pB212?pB212lpB212mS@IQ4EQ@5Q@9Q?YQ?\Q?^Q?_Q<cQ<df0Q?jQ1?flO1fVp+01_O4pB212?pB212lpB212mQ4EQ@6Q@8Q?YQ?\Q?^Q?_Q<cQ<df0Q?jQ3vfmO1fMp+01_O4pB212?pB212lpB212mQ4EQ12Q13Q1}Q1}O3S@JQ18Q1>Q1IQ?xO2S@KQ1>Q1uQ1`Q3vfkO1Q88Q1AQ1DO1Q?xO2O2Q1AQ1DO1O2Q32O2O2pB1000Q1qQ12Q13Q1}Q1~O3S@LQ1qQ12Q13Q1}Q20O3S@MQ12Q13Q1}Q21O3S@NO2S@OO2S@PQ1>Q3vfkO1Q32O2pB1000Q@JQ?VQ3qfkO1O1Q18Q@KQ1>Q?xQ2CO2O2Q4EQ1>Q1IQ3yQ3qflO1Q2CO2S@QO2Q1>Q1uQ1`Q3vflO1Q88Q1AQ1DO1Q@QO2O2Q1AQ1DO1O2Q32O2Q4lQ1wQ?[O2S@RQ4nQ1>Q1IQ?]O2Q1LQ1IQ1vQ1wQ1?Q1@p+02\O1O1O2O2pB1000pB1000S@SQ4rQ4sQ4tQ1wQ1?Q1@p+02]O1O1S@Tf1O3pB0000pB012:S@UQ4rQ4sQ1>Q1IQ1vQ1wQ@TO2O2pB1000pB112:S@VQ?dQ?ff0Q1>Q3yQ3qfoO1Q2CO2S@WQ2CO2Q3yQ3qfoO1Q3}O2S@XQ3yQ3qfoO1Q3zO2S@YQ3qfoO1Q1cQ1@p+02]O1O1S@ZQ@Wf3f;f?fCp+01aO;pB212?pB212lpB212mQ@RQ@SQ@UQ@Vp-0Q1HQ1HQ1HQ1HQ1HQ1HQ4wQ4xO1Q4yQ4xO1Q5QQ1HQ5QQ1HQ5QQ1HQ5QQ1HQ5SQ1HO1f6Q7GO4f6Q5SQ1HO1O4f2Q5QQ1HQ5QQ1HQ5SQ1HO1f3Q7WO4f6Q5SQ1HO1O4O4f1Q5QQ1HQ5QQ1HQ5QQ1HQ5SQ1HO1f6Q7XO4f6Q5SQ1HO1O4f6Q5SQ1HO1O4O4Q4|Q1HO1Q4}Q4~Q1HO1Q50Q51Q51Q52Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ7ZQ1HQ7iQ<HO3Q57Q7\O4Q5:O7S@[Q5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q?`Q5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q?aQ5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q?cQ5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q4}Q4~Q1HO1Q50Q51Q51Q52Q?cQ5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q?aQ5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q?`Q5<Q51O1Q5=Q4~Q1HO1Q50Q51Q51Q52Q7{Q4~Q1HO1Q50Q51Q51Q52f8O6Q@[O7O8O8O8Q5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ56Q57Q58Q1HQ4LO2O4Q5:O7Q5<Q51O1Q@[O8O8O8O8O8O8Q5>Q5?pB212;pB212<pB212=pB012>pB012BpB012FpB012GpB012HpB012IpB012Jp-0Q1HQ1HQ1HQ1HQ1HQ1HQ1>Q1uQ7nQ1AQ1DO1O2Q32O2Q12Q1Hf6Q1IO3S@\Q@\Q@\Q8FpB1000Q@@Q12Q1Hf9Q1IO3Q@FQ18f=Q1>Q1uQ1`f7f8O2Q1AQ1DO1O2Q32O2O2pB1000pB1000pB1000Q=hQ1>Q1uQ1`f6f7O2Q1AQ1DO1O2Q32O2pB1000pB1000pB1000pB1000pB1000pB1000pB112>pB112BpB112FpB112GpB112HpB112IpB112Jf0Q1>Q;bQ3vfoO1O2Q@XQ@YQ3qfoO1Q@ZQ88Q1AQ1DO1Q@WO2Q3vfoO1f6f;f?fCfNp+01aO=pB212?pB212lpB212mO4pB212Li2q2_HpB012qQ@PQ1qQ@LQ@OQ1>Q3vflO1Q32O2f0Q@LQ12Q8LQ8MQ3vfmO1Q32O2Q8NO3Q8EQ13Q1}Q13Q13p-0f0Q8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ4sQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8FQ8Fn01122000P0000000000000000000000000000000000000000000000000000000000000000pB012KS@]Q8HQ1~f1O6Q8FQ8PpB212NpB012LQ1>Q3vfmO1Q32O2epB012Mf0O1Q@OQ1qQ@MQ@NQ1>Q3vfnO1Q32O2f0Q@MQ12Q8LQ8MQ3vfoO1Q32O2Q8NO3S@^Q8EQ13Q1}Q@]Q8HQ20f1O6Q8FQ8PpB212NpB012LQ1>Q3vfoO1Q32O2S@_epB012Mf0O1Q@NQ@^Q8EQ13Q1}Q@]Q8HQ21f1O6Q8FQ8PpB212NpB012LQ@_epB012Mf0O1n200100000021100011000pB012Lf0O1n200100000021100011000pB012LO4Q18Q12Q13Q14Q15Q@7O1O1S@`Q1}O3Q18Q1>Q1IQ84Q1_Q?yO1S@aO1S@bO2Q1>Q1uQ1`Q1^Q@aO1S@cQ88Q1AQ1DO1Q@bO2O2Q1AQ1DO1O2Q32O2O2pB1000Q1qQ12Q13Q@`Q1~O3Q1qQ12Q13Q@`Q20O3Q12Q13Q@`Q21O3O2O2Q1>Q@cQ32O2pB1000O2eQ@8eS@dO4O4O4O4O4O4O4Q18Q?|Q@>O2eQ14Q15Q16p+02XO1O1O1S@ep+02VO6Q18Q1>Q1`Q1aQ1bQ1cQ1@Q?pO1S@fO1S@gO2Q1?Q@fO1S@hO2S@iQ?{O2Q18Q1>Q1`Q1`Q1aQ32Q@iO2Q13Q1HQ14Q15Q16Q?pO1S@jO1O1S@kQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1^Q1_Q@jO1O1S@lQ@lQ@lQ@lQ1AQ1DO1Q1IQ1IQ1IQ1IQ1IQ1In01121000P0000000000000000000000000000000000000000000101010100000000000000O2Q3@Q1jQ?pO1S@mO1S@nO2Q1`Q1`Q?~Q13Q1HQ@eQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1^Q1_Q16p+02XO1O1O1S@oQ@oQ@oQ@oQ1AQ1DO1Q1IQ1IQ1IQ1IQ1IQ1In01121000P0000000000000000000000000000000000000000000000000000000000000000O2Q?}O2O2Q18Q12Q1HQ1`Q@nQ1iQ@mO1S@pO2Q@1O3Q18Q1>Q?}Q@nO2Q18Q1>Q1IQ@gO2S@qQ18Q1>Q1IQ@hO2S@rQ18Q1>Q1IQ@lO2S@sQ6vQ@jO1S@tO2O2O2O2O2O2O2eQ6dp+02XQ?pO2eg06ZEQ?pg06[\Q?pQ@IQ@qefSQ@refRp+024p+01Xp+01VO3Q1>Q1IQ1QQ@fO1O2eQ1HQ6cQ:]Q1JQ1@p+02YO1O1Q:]Q1>Q1If0f1O1O2pB012kp+01Wf0O1Q1JfjO1f\O6pB0120Q1HQ1>Q1IQ1JQ1@Q3`Q3PQ3OQ3PQ3Pp+02YQ?vO2S@uQ3tQ3iQ16Q@uO1Q?wO2Q3vfkO1O2O2fjO2S@vQ42Q16Q@vO1Q?xO2O2Q1}O2O1f0O2O2pB1120ep+01WQ1>Q1IQ@pO2efJQ@seQ@dQ@teO8Q35Q13Q1}O2Q12Q13Q@kQ1}O3ep+01hQ1mQ1nQ1]Q@jO1O1O1eO4O5i2r3H2epB212ri2s5Hv258pB012si2t3Hv3pB012tf1f0O2n2001000010121000000i2u1apB212upB212fpB212LpB212fpB212LpB212cpB212LpB212cpB212LpB212bpB212LpB012fn0112j01020101f0O1pB212fi2v2b0pB212vpB012cn0112j01020101f0O1pB212cpB212vpB012bn0112j01020101f0O1pB212bpB212vi2w4HvalpB012wi2x4Hcv0pB012xf1f0O2n2011000010121000000pB012Li2y4Hnb1pB012yf1f0O2n2011000010121000000pB212ui2z4Hho2pB012zi2{3Hb2pB012{f1f0O2n2001000010121000000pB012Li2|3HhspB012|f1f0O2n2001000010121000000pB012Li2}3HinpB012}f1f0O2n2001000010121000000pB012Li2~4EbudpB012~f1f0O2n2011000010121000000pB012Li304Hnb0pB0130f1f0O2n2011000010121000000pB012`pB012apB0126pB012jpB0124f2f1f0O3Q:iQ12Q3lQ3mQ3nQ26Q16p+01\O1Q27Q1]Q16p+01\O1O1S@wO1O2Q2AQ@wO1Q1@p+01\O1O4g06]0f0O1O3Q:aQ1@p+01]O1f1O2Q18Q12Q1HQ:kQ1`Q1aQ1bQ1cQ1@p+01^O1O1S@xO2Q1?Q1@p+01^O1O1S@yO2O3Q18Q12Q:]Q1Jf2O1Q1JQ1@p+01^O1O1O3Q18Q1>Q1IQ@xO2Q:opB1000Q18Q1>Q1IQ@yO2Q:vpB1000Q1>Q1IQ1QQ1@p+01^O1O1O2Q1>Q1IQ:dO2Q1HQ1>Q1IQ1JQ1@p+01aO1f0O2O2pB1120Q:rpB1000pB1000pB1000O2O2O2Q6dp+01_Q3OQ3Pp+01_Q3iQ16p+01_O1Q1IO2O2f3O2O2f0Q12Q1HQ1`Q1aQ1bQ1cf4O1O2Q1?f4O1O2Q1`Q1aQ1bQ1cQ1@p+01`O1O1O2Q4mO2O3Q18Q12Q:]Q1Jf5O1Q:mO3Q18Q:nQ1>Q1IQ1cf6O1O2pB1000Q18Q4pQ;1pB1000Q:pQ5BQ:qQ1>Q1IQ1Qf8O1O2pB1000pB1000pB1000O2O2O2Q18Q12Q:]Q1Jf6O1Q:tO3Q18Q:uQ;0pB1000Q18Q5BQ;9pB1000Q:wQ5_Q:xQ;6pB1000pB1000pB1000O2O2Q6dp+01cQ3OQ:yf7O2O2f0Q12Q:]Q1Jf8O1Q1JQ1@p+01dO1O1O3Q18Q:~Q1>Q1IQ1cf:O1O2pB1000Q18Q1>Q1IQ5`O2Q;BpB1000Q;2Q;4Q;5Q1>Q1IQ1Qf<O1O2pB1000pB1000pB1000O2O2Q18Q;8Q;ApB1000Q18Q;4Q;GpB1000Q;:Q;;Q;<Q;FpB1000pB1000pB1000O2Q6dp+01gQ3OQ;=f;O2O2f0Q1>Q1IQ;@O2Q1>Q1IQ1cf=O1O2pB1000Q18Q1>Q1IQ1?Q1@p+01iO1O1O2Q;NpB1000Q;CQ;DQ;EQ1>Q1IQ1Qf@O1O2pB1000pB1000pB1000O2Q18Q;DQ;SpB1000Q;HQ;IQ;JQ;RpB1000pB1000pB1000Q6dp+01kQ3OQ;Kf?O2O2f0Q1>Q1IQ5oO2Q1>Q1IQ1?fAO1O2pB1000Q;OQ;PQ;QQ1>Q1IQ1QfDO1O2pB1000pB1000pB1000Q6cQ13Q17Q13Q18Q1>Q1`Q1aQ1bQ1cfCO1O2Q1?fCO1O2S@zQ1`Q1aQ1bQ1cQ1@p+01oO1O1O2Q;TO2S@{O2Q18Q1>Q1`Q1`Q1aQ32Q@zO2Q13Q1Hf0Q1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1^Q1_Q16p+01oO1O1S@|O1S@}Q@}Q@}Q@}Q1AQ1DO1Q1IQ1IQ1IQ1IQ1IQ1In01121000P0000000000000000000000000000000000000000000000000000000000000000S@~O2Q3@Q1jp+01oO1O1SA0O2Q1`Q1`Q1aQ32Q@{O2Q@~O2QA0O2O2Q18Q12Q1HQ1`QA0Q5|O2SA1QA1O3Q18Q1>QA0QA0O2Q18Q1>Q1IQ1cfCO1O2Q18Q;\Q18Q1>Q1IQ@}O2Q6vQ;VO1O2O2O2O2O2O2O2pB0122Q4EQ1>Q1`Q1aQ1bQ1cfBO1O2Q1?fBO1O2SA2Q5{O2SA3Q18Q1>Q1`Q1`Q1aQ32QA2O2Q1IO2Q3@Q1jp+01nO1O1SA4O2Q1`Q1`Q1aQ32Q5{O2SA5Q1IO2QA4O2O2SA6Q18Q12Q1HQ1`QA4Q1iQ1jp+01nO1O1O2SA7QA7O3SA8Q18Q1>QA4QA4O2SA9Q18Q;ZQ18Q;[Q18Q1>Q1IQ1^Q1_Q16p+01nO1O1O1SA:O2SA;Q6vQ3iQ16p+01nO1Q1IO2SA<O1SA=O2SA>O2SA?O2SA@O2SAAO2SABO2SACQ4lQ1wQ5xO2SADQ4nQ;UQ1LQ1IQ1vQ1wQ1?Q1@p+020O1O1O2O2pB1000pB1000SAEQ4rQ4sQ4tQ1wQ5~f1O3pB0000pB012:SAFQ4rQ4sQ1>Q1IQ1vQ1wQ5~O2O2pB1000pB112:SAGQ1HQ1HQ1HQ1HQ4wQ4xO1Q4yQ4xO1Q7JQ4|Q1HO1Q4}Q4~Q1HO1Q50Q51Q51Q52Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ5ZQ7jQ7MO4Q5:O7Q5<Q51O1Q7NO8Q5>Q5?pB212;pB212<pB212=pB012>pB012BpB012FpB012GQ1HQ1HQ1HQ1HQ12Q1HQ7PQ7QO3Q7SpB1000pB112>pB112BpB112FpB112Gf0Q5~Q1cQ1@p+021O1O1SAHQ1?fEO1Q1cfEO1f@O5pB212?pB212@pB212AQ4EQA6QABQADQAEQAFQAGQ1HQ1HQ1HQ1HQ1HQ5EQ4xQ=kQ5OQ5FQ5GQ1HQ5OQ<DO3Q5PO2O2Q4wQ4xO1O3Q4yQ4xO1Q7hQ4|Q1HO1Q4}Q4~Q1HO1Q50Q51Q51Q52Q53Q4~Q1HO1Q50Q51Q51Q52Q54Q1HQ5ZQ7jQ7^O4Q5:O7Q5<Q51O1Q=vO8Q5>Q5?pB212;pB212<pB212=pB012>pB012BpB012FpB012GpB012HQ1HQ1HQ1HQ1HQ1HQ12Q1HQ7PQ7RO3Q7pQ7pQ1>Q1`Q1`Q1aQ32Q7RO2Q1IO2f5O2Q1`Q>0f5O2O2pB1000pB1000pB1000pB112>pB112BpB112FpB112GpB112Hf0Q5~QAHQ3@Q1jp+021O1O1SAIQ1?fEO1Q1cfEO1f@fpftO8pB212?pB212@pB212AQ4EQA8QAAQADQAEQAFQAGQ<XQ<Yf0Q1iQ1jp+021O1O1QAIO2pB212?pB212@pB212AQ4EQA9QA@QADQAEQAFQAGQ<[Q<\f0QAIO1pB212?pB212@pB212AQ4EQ;ZQA?QADQAEQAFQAGQ<_Q<bf0QAHQ1cfEO1f8ftO4pB212?pB212@pB212AQ4EQ;[QA>QADQAEQAFQAGQ1HQ1HQ1HQ4wQ4xO1Q4yQ4xO1Q5QQ1HQ5Rf1Q5QQ1HQ5QQ1HQ7If3Q5SQ1HO1O4f3Q5SQ1HO1O4O4Q4|Q1HO1Q4}Q4~Q1HO1Q50Q51Q51Q52Q4}Q4~Q1HO1Q50Q51Q51Q52Q5VQ5<Q51O1Q5;O8Q5<Q51O1Q4}Q4~Q1HO1Q50Q51Q51Q52Q5VQ5<Q51O1Q<^O8O8Q5>Q5?pB212;pB212<pB212=pB012>pB012BpB012FQ1HQ1HQ1HQ<`Q5AQ:|Q1>Q1If3O2pB1000pB1000pB1000pB112>pB112BpB112Ff0QAHQ5~Q1?fEO1f4fpftO6pB212?pB212@pB212AQ4EQA;QA=QADQAEQAFQAGQ7xQ7yf0Q1^Q1_Q16p+021O1O1O1SAJp+01HO2pB212?pB212@pB212AQ6cQ13Q17Q13Q18Q83Q18Q1>Q1IQ84Q1_Q16p+020O1O1SAKO1SALO2Q1>Q1uQ1`Q1^QAKO1SAMQ88Q1AQ1DO1QALO2O2Q1AQ1DO1O2Q32O2O2SANpB1000Q8:Q1>QAMQ32O2SAOpB1000O2pB0122Q4EQ8<Q18Q1>Q1IQ84Q@|O1SAPO2Q1>Q1uQ1`Q@}Q88Q1AQ1DO1QAPO2O2Q1AQ1DO1O2Q32O2O2pB1000Q8CQ1>Q@}Q32O2pB1000Q8<Q8IQ8FQ8JQANf0O2pB212LpB012MQ8CQ1qQ8?Q8BQAOf0Q8?Q12Q8LQ8MQAJQ32O2Q8NO3Q8QpB012LQ1>QAJQ32O2epB012Mf0O1Q8BQ1qQ8@Q8AQ1>Q1^Q1_Q16p+022O1O1O1Q32O2f0Q8@Q12Q8LQ8MQ1^Q1_Q16p+023O1O1O1SAQQ32O2Q8NO3SARQ8XpB012LQ1>QAQQ32O2SASepB012Mf0O1Q8AQARQ8ZpB012LQASepB012Mf0O1n200100000021100011000pB012Lf0O1n200100000021100011000pB012LO4Q14Q15Q16p+01nO1O1O1SATp+01lO6Q18Q12Q13Q14Q15QA<O1O1SAUQ1}O3Q18Q1>Q1IQ84Q1_Q;VO1SAVO1SAWO2Q1>Q1uQ1`Q1^QAVO1SAXQ88Q1AQ1DO1QAWO2O2Q1AQ1DO1O2Q32O2O2pB1000Q1qQ12Q13QAUQ1~O3Q1qQ12Q13QAUQ20O3Q12Q13QAUQ21O3O2O2Q1>QAXQ32O2pB1000O2eQA=eO4O4O4O4O4O4O4Q18QA3QACO2eQATp+01lO6Q18Q1>Q1`Q1aQ1bQ1cQ1@Q3OQ3Pp+01nQA<O2fBO2SAYO1SAZO1SA[O2Q1?QAZO1SA\O2SA]Q5{O2Q18Q1>Q1`Q1`Q1aQ32QA]O2Q13Q1HQ14Q15Q16QAYO1SA^O1O1Q1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1^Q1_QA^O1O1SA_QA_QA_QA_Q1AQ1DO1Q1IQ1IQ1IQ1IQ1IQ1In01121000P0000000000000000000000000000000000000000000000000000000000000000O2Q3@Q1jQAYO1SA`O1SAaO2Q1`Q1`QA5Q13Q1HQATQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQA:QA:QA:QA:Q1AQ1DO1Q1IQ1IQ1IQ1IQ1IQ1In01121000P0000000000000000000000000000000000000000000000000000000000000000O2QA4O2O2Q18Q12Q1HQ1`QAaQ1iQA`O1O2QA7O3Q18Q1>QA4QAaO2Q18Q1>Q1IQA[O2Q18Q1>Q1IQA\O2Q18Q1>Q1IQA_O2Q6vQA^O1O2O2O2O2O2O2O2eQ6dp+01nQAYO2ei312E5pB0131i322E4pB0132f1f0O2n2001000000121000000pB012Li332E3pB0133f1f0O2n2001000000121000000pB012Li342E2pB0134f1f0O2n2011000000121000000pB012Li352E1pB0135f1f0O2n2011000000121000000Q1;p+01^Q44Q3OQ:hf2O2O1O2epB012`pB012apB012jf0O1Q12Q3lQ3mQ3nQ26Q16p+01ZO1Q27Q1]Q16p+01ZO1O1SAbO1O2Q2AQAbO1Q1@p+01ZO1O4g06^MO3Q4sQ8HpB012`pB012ai361dn0113601033112412j1261112j00f0f2O2pB212apB2136pB212`pB0127n0112j01020101f0O1pB2127pB212jQ1;p+01TQ1xQ39Q34Q3:Q3;Q39Q3<Q3=Q1JQ1@p+01TO1O1Q3>Q1@p+01TO1O1Q31Q1oQ1jp+01TO1O1Q3@Q1jp+01TO1O1Q33Q1tp+01TO1Q1XQ1SQ16p+01TO1O1SAcO1Q1YQAcO1Q1VQAcO1Q1RQAcO1Q26Q16p+01TO1Q27Q1]Q16p+01TO1O1SAdO1O2SAeQ26Q16p+01TO1Q2;QAdO1O2Q2AQAdO1SAfQ2DQAdO1Q1\QAdO1Q3FQ16Q3Gp+01TO1O1SAgO1Q3IQAgO1OBO1Q3JQ13Q10Q1|Q3KQ3LQ10Q3Mf0O1Q3NQ3OQ3PQ3Gp+01UO1Q3QQ3RQ16Q3Gp+01UO1O1Q3Tf0O1O2Q3Uf0O1O2O2Q3VQ1JQ1@p+01UO1O1Q3Xf0O1Q3Yf0O1Q1QQ1@p+01UO1O1Q1?Q1@p+01UO1O1O5O2Q3^O2SAhQ3`QAhQ3aO2Q3bQ3NQ3OQ3PQ3Gp+01VO1Q3QQ3RQ16Q3Gp+01VO1O1Q3Tf1O1O2Q3Uf1O1O2O2Q3VQ1JQ1@p+01VO1O1Q3Xf1O1Q3Yf1O1Q1QQ1@p+01VO1O1Q1?Q1@p+01VO1O1O5O2Q3gO2f0O2n011210003000010122O1SAiO1QAiQAiQAiQAiQAiQAiQAiQAiQAiQAiQAiQ3PQAiQ3iQ16QAiO1Q3jQ1DO1O2O2QAiQAiQAiQAiQAiQAiQAiQAiQAiQAiQAiQAiQAiQAiQAiQAiQAiQAiQAiQAin01121000P0101010101010101010101010101010101010101010101010101010101010101O1Q3kn10112100021112300Q3lQ39Q3mQ3nQAeQAfQ1@p+01TO1O4Q1xQ39Q3rQ3JQ3`Q3OQ3PQ3Pp+01WQ3iQ16p+01WO1Q1IO2O2SAjQ3tQ3iQ16QAjO1Q3uO2Q3vf2O1O2O2f1O2SAkQ22O2O1Q1xQ39Q3{Q3JQ3`Q3PQAkQ3iQ16QAkO1SAlQ3jQ1DO1O2O2Q3aO2O1Q1xQ39Q3~Q3JQ3bQAkQ40O2O1Q41Q3`Q3PQAkQ42QAlQ43O2O2Q1}O2O1n0100000020001n0100000020101n0100000020001Q44Q3OQ3Pp+01UQ3iQ16p+01UO1Q1IO2O2f0O2O1Q3kn011210003311241251261012500n0100000020101O2eQ1;p+01TQ1<p+01TO1O2ei376Hroot0pB0137i383HdbpB0138f1f0O2n2001000000121000000pB012Li393HlbpB0139f1f0O2n2001000000121000000pB012Li3:5HlbndpB013:f1f0O2n2011000000121000000pB012Li3;4Hdt2pB013;f1f0O2n2011000000121000000pB012Li3<4Hlt2pB013<f1f0O2n2011000000121000000pB012Li3=4HtdspB013=f1f0O2n2011000000121000000pB012Li3>4HlcspB013>f1f0O2n2011000000121000000pB012Li3?4HtblpB013?f1f0O2n2011000000121000000i3@2HLpB213@i3A3HbypB213Ai3B5HleftpB013Bi3C2HbpB013Cf1f0O2n2001000000121000000pB012Li3D2HhpB013Df1f0O2n2001000000121000000pB212Li3E:rc_walloc0pB013Ei3F:rc_leafpospB013Fi3G<rc_holdcleanpB013Gi3H<rc_next_bitspB013Hi3I9rc_outcappB013Ii3J7rc_out0pB013Ji3K8rc_wcouppB013Ki3L7rc_outbpB013Li3M4HambpB013Mi3N3HbdpB013Ni3O3HbnpB013Oi3P3HbhpB013Pi3Q5HlenspB013Qi3R6HleftupB013Ri3S6HinbudpB013Si3T5Hlen0pB013Ti3U5HsanepB013Ui3V6HwhavepB013Vi3W6HwnextpB013Wi3X4HwinpB013Xi3Y3HhopB013Yi3Z6HbytespB013Zi3[4Hb39pB013[i3\4HpospB013\fGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OHi3]6rc_posi3^9rc_bits39i3_8rc_bytesi3`7rc_holdi3a6rc_wini3b8rc_wnexti3c8rc_whavei3d7rc_sanei3e7rc_len0i3f8rc_inbudi3g:rc_leftu32i3h7rc_lensi3i8rc_bhavei3j8rc_bnleni3k9rc_bndisti3l6rc_ambn1010000001H113]13^13_13`13a13b13c13d13e13f13g13h13i13j13k13l13L13K13J13I13H13G13F13EpB212Li3m2HMpB013mi3n2HCpB013nf1f0O2n2001000000121000000pB212Li3o2HmpB013oi3p2HRpB013pi3q1qpB013qo").
Qed.

Lemma cost_LEN_ :
  forall q, ReachSt q -> h_mode (s_hdr (q_st q)) = M_LEN_ ->
  CostStep q (inf_LEN_ q).
Proof.
  intros q HR Hm.
  pose proof HR as (HC & HM).
  pose proof HC as [Hpos Hb39 Hbytes Hho Hwin Hwnext Hwhave Hsane
                    Hlen0 Hinbud Hleftu Hlens Hbh Hbn Hbd Hamb].
  pose proof Hpos as (Hh & Hb & Hleft).
  assert (HRm : ReachSt (qmode q M_LEN)).
  { split.
    - constructor; bsimp; try assumption.
    - apply reach_mode_scc; [left; bsimp; reflexivity| | | | |].
      + pose proof (rm_tblL q HM (or_intror (or_introl Hm))) as HL.
        unfold LenTblSide in HL |- *.
        bsimp. exact HL.
      + (* (D') rm_tblpd at LEN_ transports to the LEN re-dispatch (s_tab framed) *)
        pose proof (rm_tblpd q HM (or_intror (or_introl Hm))) as HT.
        unfold StepPres.TblPDSide, tbl_of in HT |- *. bsimp. exact HT.
      + pose proof (rm_bits14 q HM (or_intror (or_intror (or_intror (or_intror (or_intror (or_introl Hm))))))) as HB.
        bsimp. exact HB.
      + pose proof (rm_tblwid q HM (or_intror (or_introl Hm))) as HW.
        unfold TblWidSide, tbl_of in HW |- *. bsimp. exact HW.
      + (* cand13 rm_dsub at LEN_ transports to the LEN re-dispatch (s_tab framed) *)
        pose proof (rm_dsub q HM (or_intror (or_introl Hm))) as HD.
        unfold StepReach.DistSubSide. unfold tbl_of in HD |- *. bsimp. exact HD. }
  unfold inf_LEN_.
  eapply CostStep_pre with (q1 := qmode q M_LEN).
  { unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
    cb8; try lia.
    unfold CostAux. bsimp. aux_vac. }
  apply cost_LEN; [exact HRm | bsimp; reflexivity].
Qed.

(* ==========================================================================
   14.  The dispatch, under the THIRD parked leaf: the TABLE-chain cost
        arms (discharge route: mirror of [pres_TABLE]/[pres_LENLENS]/
        [pres_CODELENS] with the [CB] conclusion — mechanical but large;
        their fallthrough tail consumes [cost_LEN_], which is Qed above).
   ========================================================================== *)

Variable Hcost_tbl : forall c q,
    ReachSt q -> CostAux (q_st q) ->
    (h_mode (s_hdr (q_st q)) = M_TABLE -> CostStep q (inf_TABLE c q))
    /\ (h_mode (s_hdr (q_st q)) = M_LENLENS -> CostStep q (inf_LENLENS c q))
    /\ (h_mode (s_hdr (q_st q)) = M_CODELENS -> CostStep q (inf_CODELENS c q)).

Lemma centry_of_reach :
  forall q, ReachSt q -> CostAux (q_st q) -> CEntry q.
Proof.
  intros q (HC & HM) Ha.
  pose proof HC as [Hpos Hb39 Hbytes Hho Hwin Hwnext Hwhave Hsane
                    Hlen0 Hinbud Hleftu Hlens Hbh Hbn Hbd Hamb].
  pose proof Hpos as (Hh & Hb & Hleft).
  constructor; try assumption.
  intros j. exact (proj1 (Hbytes j)).
Qed.

Theorem cost_step :
  forall c q, ReachSt q -> CostAux (q_st q) -> CostStep q (inf_step c q).
Proof.
  intros c q HR Ha.
  pose proof HR as (HC & HM).
  pose proof (centry_of_reach q HR Ha) as CE.
  pose proof HC as [Hpos Hb39 Hbytes Hho Hwin Hwnext Hwhave Hsane
                    Hlen0 Hinbud Hleftu Hlens Hbh Hbn Hbd Hamb].
  unfold inf_step.
  destruct (q_mode q) eqn:Hm; unfold q_mode in Hm.
  - exact (cost_HEAD c q CE Hm).
  - exact (cost_FLAGS q CE Hm).
  - exact (cost_TIME q CE Hm).
  - exact (cost_OS q CE Hm).
  - exact (cost_EXLEN q CE Hm).
  - exact (cost_EXTRA q CE Hm).
  - exact (cost_NAME q CE Hm).
  - exact (cost_COMMENT q CE Hm).
  - exact (cost_HCRC q CE Hm).
  - exact (cost_DICTID c q CE Hm).
  - exact (cost_DICT c q CE Hm).
  - exact (cost_TYPE c q CE Hm).
  - exact (cost_TYPEDO c q CE (or_intror Hm)).
  - exact (cost_STORED c q CE Hm).
  - exact (cost_COPY_ q CE Hm).
  - exact (cost_COPY q CE Hm).
  - exact (proj1 (Hcost_tbl c q HR Ha) Hm).
  - exact (proj1 (proj2 (Hcost_tbl c q HR Ha)) Hm).
  - exact (proj2 (proj2 (Hcost_tbl c q HR Ha)) Hm).
  - exact (cost_LEN_ q HR Hm).
  - exact (cost_LEN q HR Hm).
  - apply cost_LENEXT; [exact CE | exact Hm | exact Hamb].
  - apply cost_DIST; [exact CE | exact Hm | exact Hamb].
  - apply cost_DISTEXT; [exact CE | exact Hm |].
    exact (proj1 (rm_extra q HM (or_intror Hm))).
  - apply cost_MATCH; [exact CE | exact Hm |].
    exact (proj2 Ha (or_intror (or_intror Hm))).
  - exact (cost_LIT q CE Hm).
  - exact (cost_CHECK q CE Hm).
  - exact (cost_LENGTH q CE Hm).
  - exact (cost_DONE q CE).
  - exact (cost_BAD q CE).
  - exact (cost_MEM q CE).
  - exact (cost_SYNC q CE).
Qed.

(** The loop composition: [CB] from the entry to the exit payload, with
    ReachSt threaded by [step_pres]. *)
Lemma cost_loop :
  forall n c q r,
    ReachSt q -> CostAux (q_st q) ->
    inf_loop n c q = Some r ->
    match r with
    | InfLeave q' => CB q q'
    | InfRet q' rr =>
        CB q q'
        /\ exists q0, ReachSt q0 /\ inf_step c q0 = InfRet q' rr
    | _ => True
    end.
Proof.
  induction n as [|n IH]; intros c q r HR Ha H;
    [cbn [inf_loop] in H; discriminate|].
  rewrite inf_loop_S in H.
  pose proof (cost_step c q HR Ha) as HS.
  pose proof (step_pres Hdyn c q HR) as HP.
  destruct (inf_step c q) as [q1|q1|q1 r0|m0|] eqn:ES.
  - cbv beta iota in HP. cbn [CostStep] in HS.
    pose proof (IH c q1 r HP (proj2 (proj2 (proj2 (proj2 (proj2 (proj2
                  (proj2 HS))))))) H) as HRc.
    destruct r as [q'|q'|q' rr|m1|]; try exact I.
    + eapply CB_trans; eauto.
    + destruct HRc as (HCB & Hprov).
      split; [eapply CB_trans; eauto | exact Hprov].
  - injection H as <-. cbn [CostStep] in HS. exact HS.
  - injection H as <-. cbn [CostStep] in HS.
    split; [exact HS |].
    exists q. split; [exact HR | exact ES].
  - injection H as <-. exact I.
  - injection H as <-. exact I.
Qed.

(* ==========================================================================
   15.  Leave/entry transport and the [Hcall] discharge.
   ========================================================================== *)

Lemma uw_pres :
  forall al fr s o cp s',
    uw al fr s o cp = Some s' ->
    h_mode (s_hdr s') = h_mode (s_hdr s)
    /\ u_length (s_cur s') = u_length (s_cur s)
    /\ u_extra (s_cur s') = u_extra (s_cur s)
    /\ s_bits s' = s_bits s
    /\ s_hold s' = s_hold s.
Proof.
  intros al fr s o cp s' H. unfold uw in H. cbv zeta in H.
  destruct (if w_alloc (s_win s) then Some (w_win (s_win s))
            else if al then Some fr else None); [|discriminate].
  destruct (Z.leb _ cp).
  - injection H as <-. bsimp.
    cbn [set_whave set_wnext set_wsize set_win set_alloc
         s_hdr s_cur s_bits s_hold u_length u_extra h_mode].
    repeat split; reflexivity.
  - destruct (negb (Z.eqb _ 0)); injection H as <-;
      cbn [set_whave set_wnext set_wsize set_win set_alloc
           s_hdr s_cur s_bits s_hold u_length u_extra h_mode];
      repeat split; reflexivity.
Qed.

Lemma CostAux_transport :
  forall s s',
    h_mode (s_hdr s') = h_mode (s_hdr s) ->
    u_length (s_cur s') = u_length (s_cur s) ->
    u_extra (s_cur s') = u_extra (s_cur s) ->
    CostAux s -> CostAux s'.
Proof.
  intros s s' E1 E2 E3 HA. unfold CostAux in HA |- *.
  rewrite E1, E2, E3. exact HA.
Qed.

Lemma inf_leave_tail_facts :
  forall c q0 wrote,
    br_have (q_br (fst (inf_leave_tail c q0 wrote))) = br_have (q_br q0)
    /\ s_bits (q_st (fst (inf_leave_tail c q0 wrote))) = s_bits (q_st q0)
    /\ o_put (q_ob (fst (inf_leave_tail c q0 wrote))) = o_put (q_ob q0)
    /\ o_left (q_ob (fst (inf_leave_tail c q0 wrote))) = o_left (q_ob q0)
    /\ u_length (s_cur (q_st (fst (inf_leave_tail c q0 wrote))))
       = u_length (s_cur (q_st q0))
    /\ u_extra (s_cur (q_st (fst (inf_leave_tail c q0 wrote))))
       = u_extra (s_cur (q_st q0))
    /\ h_mode (s_hdr (q_st (fst (inf_leave_tail c q0 wrote))))
       = h_mode (s_hdr (q_st q0)).
Proof.
  ltac2:(KReplay.run1 (kr_t_GtDecCost ()) [] "p%1p%2p%3p'2g0000g001PS10g00GQS11g03J7S12g017MS13g017kS14g015ng06_jg0083S15g009PS16f1O1O1S17O1g00PVS18g00Z4S19Q19g00Q4O1O1S1:O1O2g00A:S1;O2O1Q13Q14f0Q1;O2S1<O1O2S1=g00nSS1>Q1>g00UBS1?g004]S1@Q11g00AXS1Ag00C7S1Bg06aHS1CQ10Q11g02eXS1DQ10Q11g06aeS1Eg06LZS1Fg06cES1Gg06deS1HQ1>Q10f0g06fDS1Ig01HdS1JQ1FQ1Ff3g06gbS1Kg06OXS1Lf3O1g00Y7S1Mg06iBS1NQ1Lf3O1O1g00XZS1Og05KFS1Pf3O1Q1AQ1Bf3O1O1S1QO2S1RO2O2O2S1Sg06j_S1TQ1LQ1SO1S1UQ1Mg06l@S1VQ1UO1f2O2O2O2S1Wg06m^S1XQ16Q1WO1Q1Mg06o?S1YQ15Q16f3O1O1S1ZO1f2O2O2O2S1[g070^S1\g072?S1]Q1ZO1g073^S1^Q1ZO1g075=S1_g00JjS1`f3O1Q1Og01[BS1aQ1`f3O1O1S1bf2O2f2O3O3O2Q1[n0100000020101Q1RO2f2O2S1cg076]S1dQ1LQ1cO1Q1MQ1MQ1Mg05jXS1eQ16Q1cO1S1fO1Q1>Q11Q14g018HS1gQ15Q1fO1S1hO1Q1;O2Q1;Q18Q19Q19Q19Q19Q1:O1O1O1O1S1iO1S1jn0100000020000O2g0057S1kQ11g006US1lQ1hO1S1mQ1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q18Q19Q1iO1S1nO1S1oQ1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;i201mn01120000P0000000000000000000000000000000000000000000000000000000000000000O2Q1kQ11Q1mQ1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q18Q19Q1nO1O1S1pQ1;Q1;Q1;Q1;Q1pQ1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;n01120000P0000000000000000000000000000000000000000000000000000000000000000O2O2O2S1qQ1>Q11Q12g078?S1rQ12Q14Q1RQ1;O2Q14f2Q1;O2O2Q14g01MAS1sf4O1g078\S1tO2O2Q14g07:9S1uQ1qO1S1vg07;VS1wO2O2g07<oS1xQ1vn0100000020001S1yO2Q1yO4O3S1zO1O1Q1QO3Q1?Q1@Q11Q1eQ16Q1zO1S1{O1Q1eQ16f3O1O1O3Q1?Q1@Q11Q1aQ1`Q1zO1S1|O1Q1bO3Q1?Q1@Q11g00ILS1}Q1|O1Q1}Q1`f3O1O1O3Q1?Q1@Q11g00LFS1~g00MfS20Q1{O1S21O1Q1~Q20Q16f3O1O1S22O1O3Q1?Q1@Q11g00W;S23Q21O1Q23Q22O1O3Q1@Q1kQ1lQ15Q1{O1O1Q1lQ1ZO1O3O2O2O2O2O2O2f0g00_XS24Q1@Q11Q1AQ1Bf2O1O1S25Q25O3Q1?Q1@Q11Q1eQ16f2O1O1S26Q26O3S27Q1?Q1@Q11Q1aQ1`f2O1O1S28Q28O3S29Q1?Q1@Q11Q1}Q1`f2O1O1S2:Q2:O3S2;Q1?Q1@Q11Q1~Q20Q16f2O1O1S2<O1S2=Q2=O3S2>Q1?Q1@Q11Q23Q2<O1S2?Q2?O3S2@Q1@Q1kQ1lQ15Q16f2O1O1S2AO1S2BQ2BO3S2CO2S2DO2S2EO2S2FO2S2GO2g00R7S2HQ11Q25O2Q24Q27Q2GQ2HQ11Q26O2Q24Q29Q2FQ2HQ11Q28O2Q24Q2;Q2EQ2HQ11Q2:O2Q24Q2>Q2DQ2HQ11Q2=O2Q24Q2@Q2CQ2HQ11Q2?O2Q2HQ1kQ2BO2O4O4O4O4O4O4S2IQ1?Q1@Q11Q1AQ1BQ1EQ1FQ1GQ1HQ1IQ1JQ1FQ1Ff2Q1KQ1Lf2O1Q1MQ1NQ1Lf2O1O1Q1OQ1Pf2O1Q25O2S2JO2O2O2S2KQ1TQ1LQ2KO1S2LQ1MQ1VQ2LO1f1O2O2O2S2MQ1XQ16Q2MO1Q1MQ1YQ2AO1f1O2O2O2S2NQ1\Q1]Q2AO1Q1^Q2AO1Q1_Q1`f2O1Q1OQ28f1O2f1O3O3O2Q2JO2f1O2S2OQ1dQ1LQ2OO1Q1MQ1MQ1MQ1eQ16Q2OO1S2PO1Q1>Q11Q14Q1gQ15Q2PO1S2QO1Q1;O2Q1;Q1jn0100000020000O2Q1kQ11Q1lQ2QO1S2RQ1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1oQ1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;n01120000P0000000000000000000000000000000000000000000000000000000000000000O2Q1kQ11Q2RQ1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1pQ1;Q1;Q1;Q1;Q1pQ1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;n01120000P0000000000000000000000000000000000000000000000000000000000000000O2O2O2S2SQ1>Q11Q12Q1rQ12Q14Q2JQ1;O2Q14f1Q1;O2O2Q14Q1sf3O1Q1tO2O2S2TQ14Q1uQ2SO1S2UQ1wO2O2Q1xQ2Un0100000020001S2VO2S2WO1O1Q25O3Q1?Q1@Q11Q1eQ16Q2WO1S2XO1Q26O3Q1?Q1@Q11Q1aQ1`Q2WO1S2YO1Q28O3Q1?Q1@Q11Q1}Q2YO1Q2:O3Q1?Q1@Q11Q1~Q20Q2XO1S2ZO1Q2=O3Q1?Q1@Q11Q23Q2ZO1Q2?O3Q1@Q1kQ1lQ15Q2XO1O1Q2BO3O2O2O2O2O2O2eQ1?Q1@Q11Q1AQ1BQ1CQ10Q11Q1DQ10Q11Q2WQ2VO4O3S2[O1O1Q25O3Q1?Q1@Q11Q1eQ16Q2[O1S2\O1Q26O3Q1?Q1@Q11Q1aQ1`Q2[O1S2]O1Q28O3Q1?Q1@Q11Q1}Q2]O1Q2:O3Q1?Q1@Q11Q1~Q20Q2\O1S2^O1Q2=O3Q1?Q1@Q11Q23Q2^O1Q2?O3Q1@Q1kQ1lQ15Q2\O1O1Q2BO3O2O2O2O2O2O2eQ2IQ1?Q1@Q11Q1AQ1BQ1EQ1FQ1GQ1HQ2NQ2JO2f1O2S2_Q1dQ1LQ2_O1Q1MQ1MQ1MQ1eQ16Q2_O1S2`O1Q1>Q11Q14Q1gQ15Q2`O1S2aO1Q1;O2Q1;Q1jn0100000020000O2Q1kQ11Q1lQ2aO1S2bQ1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1oQ1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;n01120000P0000000000000000000000000000000000000000000000000000000000000000O2Q1kQ11Q2bQ1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1pQ1;Q1;Q1;Q1;Q1pQ1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;n01120000P0000000000000000000000000000000000000000000000000000000000000000O2O2O2S2cQ1>Q11Q12Q2TQ14Q1uQ2cO1S2dQ1wO2O2Q1xQ2dn0100000020001S2eO2S2fO1O1Q25O3Q1?Q1@Q11Q1eQ16Q2fO1S2gO1Q26O3Q1?Q1@Q11Q1aQ1`Q2fO1S2hO1Q28O3Q1?Q1@Q11Q1}Q2hO1Q2:O3Q1?Q1@Q11Q1~Q20Q2gO1S2iO1Q2=O3Q1?Q1@Q11Q23Q2iO1Q2?O3Q1@Q1kQ1lQ15Q2gO1O1Q2BO3O2O2O2O2O2O2eQ1?Q1@Q11Q1AQ1BQ1CQ10Q11Q1DQ10Q11Q2fQ2eO4O3S2jO1O1Q25O3Q1?Q1@Q11Q1eQ16Q2jO1S2kO1Q26O3Q1?Q1@Q11Q1aQ1`Q2jO1S2lO1Q28O3Q1?Q1@Q11Q1}Q2lO1Q2:O3Q1?Q1@Q11Q1~Q20Q2kO1S2mO1Q2=O3Q1?Q1@Q11Q23Q2mO1Q2?O3Q1@Q1kQ1lQ15Q2kO1O1Q2BO3O2O2O2O2O2O2ei211bn0112101020101pB2121Q1?Q1@Q11Q1AQ1BQ1CQ10Q11Q1DQ10Q11Q1EQ1FQ1GQ1HQ1>Q10Q1=Q1IQ1JQ1FQ1Ff1Q1KQ1Lf1O1Q1MQ1NQ1Lf1O1O1Q1OQ1Pf1O1Q1AQ1Bf1O1O1S2nO2S2oO2O2O2S2pQ1TQ1LQ2pO1S2qQ1MQ1VQ2qO1f0O2O2O2S2rQ1XQ16Q2rO1Q1MQ1YQ17O1f0O2O2O2S2sQ1\Q1]Q17O1Q1^Q17O1Q1_Q1`f1O1Q1OQ1aQ1`f1O1O1S2tf0O2f0O3O3O2Q2sn0100000020101Q2oO2f0O2S2uQ1dQ1LQ2uO1Q1MQ1MQ1MQ1eQ16Q2uO1S2vO1Q1>Q11Q14Q1gQ15Q2vO1S2wO1Q1;O2Q1;Q1jn0100000020000O2Q1kQ11Q1lQ2wO1S2xQ1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1oQ1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;n01120000P0000000000000000000000000000000000000000000000000000000000000000O2Q1kQ11Q2xQ1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1pQ1;Q1;Q1;Q1;Q1pQ1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;n01120000P0000000000000000000000000000000000000000000000000000000000000000O2O2O2S2yQ1>Q11Q12Q1rQ12Q14Q2oQ1;O2Q1<O2Q14Q1sf2O1Q1tO2O2Q14Q1uQ2yO1S2zQ1wO2O2Q1xQ2zn0100000020001S2{O2Q2{O4O3S2|O1O1Q2nO3Q1?Q1@Q11Q1eQ16Q2|O1S2}O1Q1eQ16f1O1O1S2~O3Q1?Q1@Q11Q1aQ1`Q2|O1S30O1Q2tO3Q1?Q1@Q11Q1}Q30O1Q1}Q1`f1O1O1S31O3Q1?Q1@Q11Q1~Q20Q2}O1S32O1Q1~Q20Q16f1O1O1S33O1S34O3Q1?Q1@Q11Q23Q32O1Q23Q33O1S35O3Q1@Q1kQ1lQ15Q2}O1O1Q1lQ17O1S36O3O2O2O2O2O2O2eQ1?Q1@Q11Q1AQ1BQ1CQ10Q11g07>Of2f1f0O3O3S37O1O1Q2nO3Q1?Q1@Q11Q1eQ16Q37O1S38O1Q2~O3Q1?Q1@Q11Q1aQ1`Q37O1S39O1Q2tO3Q1?Q1@Q11Q1}Q39O1Q31O3Q1?Q1@Q11Q1~Q20Q38O1S3:O1Q34O3Q1?Q1@Q11Q23Q3:O1Q35O3Q1@Q1kQ1lQ15Q38O1O1Q36O3O2O2O2O2O2O2ei225wrotepB0122i232q0pB0123i241cpB0124o").
Qed.

Lemma inf_leave_facts :
  forall c q',
    br_have (q_br (fst (inf_leave c q'))) = br_have (q_br q')
    /\ s_bits (q_st (fst (inf_leave c q'))) = br_bits (q_br q')
    /\ o_put (q_ob (fst (inf_leave c q'))) = o_put (q_ob q')
    /\ o_left (q_ob (fst (inf_leave c q'))) = o_left (q_ob q')
    /\ u_length (s_cur (q_st (fst (inf_leave c q'))))
       = u_length (s_cur (q_st q'))
    /\ (h_mode (s_hdr (q_st (fst (inf_leave c q'))))
        = h_mode (s_hdr (q_st q'))
        \/ h_mode (s_hdr (q_st (fst (inf_leave c q')))) = M_MEM)
    /\ (CostAux (q_st q') -> CostAux (q_st (fst (inf_leave c q')))).
Proof.
  intros c q'. unfold inf_leave. cbv zeta.
  assert (Hrb : br_have (q_br (q_restore q')) = br_have (q_br q'))
    by reflexivity.
  assert (Hrbits : s_bits (q_st (q_restore q')) = br_bits (q_br q'))
    by reflexivity.
  assert (Hrmode : h_mode (s_hdr (q_st (q_restore q')))
                   = h_mode (s_hdr (q_st q'))) by reflexivity.
  assert (Hrlen : u_length (s_cur (q_st (q_restore q')))
                  = u_length (s_cur (q_st q'))) by reflexivity.
  assert (Hrext : u_extra (s_cur (q_st (q_restore q')))
                  = u_extra (s_cur (q_st q'))) by reflexivity.
  destruct (negb _ || _).
  - destruct (uw (n_walloc c) (n_wfresh c) (q_st (q_restore q'))
                 (q_ob (q_restore q'))
                 (q_out (q_restore q') - o_left (q_ob (q_restore q'))))
      as [st'|] eqn:EU.
    + apply uw_pres in EU.
      destruct EU as (U1 & U2 & U3 & U4 & U5).
      pose proof (inf_leave_tail_facts c (qset_st (q_restore q') st')
                    (q_out (q_restore q') - o_left (q_ob (q_restore q'))))
        as (T1 & T2 & T3 & T4 & T5 & T6 & T7).
      cbn [qset_st q_br q_ob q_st] in T1, T2, T3, T4, T5, T6, T7.
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
      * rewrite T1. exact Hrb.
      * rewrite T2, U4. exact Hrbits.
      * exact T3.
      * exact T4.
      * rewrite T5, U2. exact Hrlen.
      * left. rewrite T7, U1. exact Hrmode.
      * intros HA.
        eapply CostAux_transport;
          [rewrite T7, U1; exact Hrmode
          | rewrite T5, U2; exact Hrlen
          | rewrite T6, U3; exact Hrext
          | exact HA].
    + cbn [fst]. bsimp.
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
      * reflexivity.
      * reflexivity.
      * reflexivity.
      * reflexivity.
      * reflexivity.
      * right. reflexivity.
      * intros _. unfold CostAux. bsimp. aux_vac.
  - pose proof (inf_leave_tail_facts c (q_restore q')
                  (q_out (q_restore q') - o_left (q_ob (q_restore q'))))
      as (T1 & T2 & T3 & T4 & T5 & T6 & T7).
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
    + rewrite T1. exact Hrb.
    + rewrite T2. exact Hrbits.
    + exact T3.
    + exact T4.
    + rewrite T5. exact Hrlen.
    + left. rewrite T7. exact Hrmode.
    + intros HA.
      eapply CostAux_transport;
        [rewrite T7; exact Hrmode
        | rewrite T5; exact Hrlen
        | rewrite T6; exact Hrext
        | exact HA].
Qed.

(** Entry transport into [inf_st0] (the M_TYPE -> M_TYPEDO rewrite is
    between two uncounted modes). *)
Lemma st0_facts :
  forall a,
    br_have (q_br (inf_st0 a)) = g_avail_in a
    /\ br_bits (q_br (inf_st0 a)) = s_bits (g_st a)
    /\ o_put (q_ob (inf_st0 a)) = g_next_out a
    /\ o_left (q_ob (inf_st0 a)) = g_avail_out a
    /\ cpend (q_st (inf_st0 a)) = cpend (g_st a)
    /\ (CostAux (g_st a) -> CostAux (q_st (inf_st0 a))).
Proof.
  intros a. unfold inf_st0.
  destruct (h_mode (s_hdr (g_st a))) eqn:E; cbv beta iota;
    (refine (conj _ (conj _ (conj _ (conj _ (conj _ _)))));
     [ reflexivity | bsimp; reflexivity | reflexivity | reflexivity
     | unfold cpend; bsimp; rewrite ?E; reflexivity
     | intros HA;
       first [ exact HA
             | unfold CostAux; bsimp;
               split; [intros HXv; discriminate
                      | intros [HXv|[HXv|HXv]]; discriminate] ] ]).
Qed.

Variable Hret : forall c q0 q1 rr,
    ReachSt q0 -> inf_step c q0 = InfRet q1 rr -> rr <> Z_OK.

Lemma cpend_eq_transport :
  forall s s',
    h_mode (s_hdr s') = h_mode (s_hdr s) ->
    u_length (s_cur s') = u_length (s_cur s) ->
    cpend s' = cpend s.
Proof.
  intros s s' E1 E2. unfold cpend. rewrite E1, E2. reflexivity.
Qed.

(** The [GtDecPump.Hcall] discharge. *)
Theorem call_cost :
  forall a,
    ReachSt (inf_st0 a) ->
    CostAux (g_st a) ->
    g_state_null a = false -> g_out_null a = false -> g_in_null a = false ->
    g_next_out a = 0 ->
    match inflate_model a with
    | None => True
    | Some r =>
        r_ret r = Z_OK ->
        8 * br_have (q_br (r_q r)) + s_bits (q_st (r_q r))
          <= 8 * g_avail_in a + s_bits (g_st a)
        /\ o_put (q_ob (r_q r)) + cpend (q_st (r_q r))
             + 258 * (8 * br_have (q_br (r_q r)) + s_bits (q_st (r_q r)))
           <= cpend (g_st a)
             + 258 * (8 * g_avail_in a + s_bits (g_st a))
        /\ 0 <= o_put (q_ob (r_q r))
        /\ o_put (q_ob (r_q r)) + o_left (q_ob (r_q r)) = g_avail_out a
        /\ 0 <= br_have (q_br (r_q r))
        /\ 0 <= s_bits (q_st (r_q r))
        /\ 0 <= cpend (q_st (r_q r))
        /\ cpend (q_st (r_q r)) <= 258
        /\ CostAux (q_st (r_q r))
    end.
Proof.
  intros a HR Haux Hn1 Hn2 Hn3 Hno.
  destruct (st0_facts a) as (S1 & S2 & S3 & S4 & S5 & S6).
  unfold inflate_model.
  rewrite Hn1, Hn2, Hn3. cbv beta iota.
  destruct (inf_loop (Inflate.inf_fuel (inf_st0 a)) (inf_ctx a) (inf_st0 a))
    as [ri|] eqn:EL; [|exact I].
  pose proof (cost_loop _ _ _ _ HR (S6 Haux) EL) as HCL.
  destruct ri as [q1|q1|q1 rr|m0|]; try exact I.
  - (* InfLeave *)
    destruct HCL as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
    destruct (inf_leave (inf_ctx a) q1) as [q2 rr] eqn:ELV.
    pose proof (inf_leave_facts (inf_ctx a) q1) as HF.
    rewrite ELV in HF. cbn [fst] in HF.
    destruct HF as (F1 & F2 & F3 & F4 & F5 & F6 & F7).
    intros _.
    cbn [r_q r_ret].
    assert (Hc2n : 0 <= cpend (q_st q2) /\ cpend (q_st q2) <= 258).
    { apply cpend_le_258; [exact (F7 C8) |].
      rewrite F5. exact C7. }
    assert (Hc2r : cpend (q_st q2) <= cpend (q_st q1)).
    { destruct F6 as [F6|F6].
      - rewrite (cpend_eq_transport (q_st q1) (q_st q2) F6 F5). lia.
      - unfold cpend at 1. rewrite F6.
        pose proof (cpend_le_258 (q_st q1) C8 C7). lia. }
    unfold Kq in C2. unfold Wq in C1, C2.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _
              (conj _ (conj _ _)))))))).
    + rewrite F1, F2. lia.
    + rewrite F1, F2, F3. lia.
    + rewrite F3. lia.
    + rewrite F3, F4. lia.
    + rewrite F1. lia.
    + rewrite F2. lia.
    + lia.
    + lia.
    + exact (F7 C8).
  - (* InfRet: killed by the ret census *)
    destruct HCL as (_ & (q0 & HR0 & E0)).
    cbn [r_ret r_q].
    intros Hok. exfalso.
    exact (Hret _ _ _ _ HR0 E0 Hok).
Qed.

End CostSweep.


Theorem decode_raw_modulo :
  forall (Hdyn : DynTblOk)
         (Hsel : forall q h b2 nb,
             ReachSt q -> h_mode (s_hdr (q_st q)) = M_LEN ->
             inf_decode sub_len
               (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
               (t_lenbits (s_tab (q_st q))) (q_br q) = DecOk h b2 nb ->
             1 <= nb
             /\ 0 <= c_val h
             /\ (c_op h <> 0 -> Z.land (c_op h) 32 = 0 ->
                 Z.land (c_op h) 64 = 0 ->
                 3 <= c_val h
                 /\ c_val h + Z.shiftl 1 (Z.land (c_op h) 15) - 1 <= 258))
         (Htbl : forall c q,
             ReachSt q -> CostAux (q_st q) ->
             (h_mode (s_hdr (q_st q)) = M_TABLE ->
                CostStep q (inf_TABLE c q))
             /\ (h_mode (s_hdr (q_st q)) = M_LENLENS ->
                CostStep q (inf_LENLENS c q))
             /\ (h_mode (s_hdr (q_st q)) = M_CODELENS ->
                CostStep q (inf_CODELENS c q)))
         (Hret : forall c q0 q1 rr,
             ReachSt q0 -> inf_step c q0 = InfRet q1 rr -> rr <> Z_OK)
         (Hreenter : forall c q0 q1,
             ReachSt q0 -> inf_step c q0 = InfLeave q1 ->
             (forall j, 0 <= n_wfresh c j < 256) ->
             EntryOk (q_st (fst (inf_leave c q1)))
                     (q_z (fst (inf_leave c q1))))
         (Hshape : forall c q0 q1,
             ReachSt q0 -> inf_step c q0 = InfLeave q1 ->
             0 <= br_have (q_br (fst (inf_leave c q1)))
             /\ (n_flush c = Z_NO_FLUSH -> snd (inf_leave c q1) = Z_OK ->
                 br_have (q_br (fst (inf_leave c q1))) = 0
                 \/ o_left (q_ob (fst (inf_leave c q1))) = 0)),
    ZRepro_Decode_raw.
Proof.
  intros Hdyn Hsel Htbl Hret Hreenter Hshape.
  exact (decode_raw_face Hdyn Hreenter Hshape Hret
           (call_cost Hdyn Hsel Htbl Hret)).
Qed.

Theorem decode_auto_modulo :
  forall (Hdyn : DynTblOk)
         (Hsel : forall q h b2 nb,
             ReachSt q -> h_mode (s_hdr (q_st q)) = M_LEN ->
             inf_decode sub_len
               (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
               (t_lenbits (s_tab (q_st q))) (q_br q) = DecOk h b2 nb ->
             1 <= nb
             /\ 0 <= c_val h
             /\ (c_op h <> 0 -> Z.land (c_op h) 32 = 0 ->
                 Z.land (c_op h) 64 = 0 ->
                 3 <= c_val h
                 /\ c_val h + Z.shiftl 1 (Z.land (c_op h) 15) - 1 <= 258))
         (Htbl : forall c q,
             ReachSt q -> CostAux (q_st q) ->
             (h_mode (s_hdr (q_st q)) = M_TABLE ->
                CostStep q (inf_TABLE c q))
             /\ (h_mode (s_hdr (q_st q)) = M_LENLENS ->
                CostStep q (inf_LENLENS c q))
             /\ (h_mode (s_hdr (q_st q)) = M_CODELENS ->
                CostStep q (inf_CODELENS c q)))
         (Hret : forall c q0 q1 rr,
             ReachSt q0 -> inf_step c q0 = InfRet q1 rr -> rr <> Z_OK)
         (Hreenter : forall c q0 q1,
             ReachSt q0 -> inf_step c q0 = InfLeave q1 ->
             (forall j, 0 <= n_wfresh c j < 256) ->
             EntryOk (q_st (fst (inf_leave c q1)))
                     (q_z (fst (inf_leave c q1))))
         (Hshape : forall c q0 q1,
             ReachSt q0 -> inf_step c q0 = InfLeave q1 ->
             0 <= br_have (q_br (fst (inf_leave c q1)))
             /\ (n_flush c = Z_NO_FLUSH -> snd (inf_leave c q1) = Z_OK ->
                 br_have (q_br (fst (inf_leave c q1))) = 0
                 \/ o_left (q_ob (fst (inf_leave c q1))) = 0)),
    ZRepro_Decode_auto.
Proof.
  intros Hdyn Hsel Htbl Hret Hreenter Hshape.
  exact (decode_auto_face Hdyn Hreenter Hshape Hret
           (call_cost Hdyn Hsel Htbl Hret)).
Qed.
