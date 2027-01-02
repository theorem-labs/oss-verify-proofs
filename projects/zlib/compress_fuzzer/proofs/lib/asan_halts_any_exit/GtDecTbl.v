(* SPDX-License-Identifier: MIT *)
(* StepPres.reach_mode_scc takes the premise DistSubSide q (rm_dsub); the reach_mode_scc bracket and the closing `+` bullet (DistSubSide of the LEN_ successor by StepReach.dsub_installed) supply it. *)
(** * OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.GtDecTbl — the TABLE-chain cost
      arms: discharging [GtDecCost]'s parked [Hcost_tbl] leaf

    Assembly over the preservation proof's exported machinery: the loop walks
    ([cl_loop_walk]/[cl_loop_env]/[ll_go_*]), the state rebuilders
    ([reach_core_build], [reach_mode_scc]), and the DynTblOk fields
    ([dyn_*]) exactly as [pres_TABLE]/[pres_LENLENS]/[pres_CODELENS]
    consume them — plus the LEAVE-side loop facts those walks did not
    need (their [PresOk] maps [InfLeave] to [True]; the cost bundle
    does not), added here as [cl_step_leave]/[cl_loop_leave]/
    [ll_go_leave].

    The chain's in-call fallthrough tail consumes [GtDecCost.cost_LEN_]
    at a [reach_core_build]+[reach_mode_scc]-rebuilt state. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import Base.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import ZBitsIn.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require CodesBuildRows.   (* rm_tblCL0..3 suppliers *)
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import InflateFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import Checksum.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import Inflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import InflateThy.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import StepReach.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import StepPres.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import Chunk.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import Codec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import GtInfTotal.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import GtItTotal.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import DeclIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import ZRepro.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import DynTblOkHolds.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import GtDecPump.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import GtDecCost.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_GtDecTbl () := "I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6InfCtx00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate5InfSt00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach9ReachCore00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach9ReachMode00I47Corelib4Init5Logic2eq00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4Mode00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6h_modeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate5s_hdrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4q_stK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4Mode0BI47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2ltC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6b_haveC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate5s_bldC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6b_lensC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate9inf_orderK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6b_nlenK47Corelib7Numbers7BinNums8positive02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7b_ndistC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach:rm_nlen257K47Corelib4Init5Logic2or01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6q_modeK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4Mode0CC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach6rc_posC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel:InflateThy5q_posC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7ZBitsIn7br_haveC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4q_brC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7ZBitsIn7br_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6o_leftC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4q_obC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9GtDecCost8CostStepC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate;inf_LENLENSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach9rc_bits39C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach7rc_holdC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7ZBitsIn7br_holdC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach8rc_inbudC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3mulC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach:rc_leftu32C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach7rc_saneC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6t_saneC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate5s_tabC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach6rc_ambC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel:InflateThy6amb_okC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7t_codesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach7rc_lensC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel:InflateThy7lens_okC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach8rc_bhaveC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach8rc_bnlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach9rc_bndistC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach8rc_wnextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7w_wnextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate5s_winC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7w_wsizeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach8rc_whaveC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7w_whaveC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach7rc_len0C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate8u_lengthC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate5s_curC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach7rc_outbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate5o_bufC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach8rc_wcoupI47Corelib4Init5Logic2or00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach7rc_out0C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate5q_outC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach9rc_outcapC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach:rc_leafposC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel=ItGTblLeafPos8LeafPosTC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach:rc_walloc0I47Corelib4Init9Datatypes4bool00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7w_allocK47Corelib4Init9Datatypes4bool02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel:InflateThy:ll_go_walkK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7b_ncodeI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate5LlRes00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate5ll_goI47Corelib4Init5Logic4True00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach9ll_go_envC47Corelib4Init5Logic5proj1C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7ZBitsIn5br_inC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach8rc_bytesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach6br_envC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8StepPres;ll_go_chaveC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach9ll_go_le7C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach<ll_go_bits14C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach9rm_bits14K47Corelib4Init5Logic2or02K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4Mode0<K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4Mode0=K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4Mode0AK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4Mode0DK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4Mode0EK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4Mode0FK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4Mode0GK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4Mode0HK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4Mode0IK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4Mode0JK47Corelib4Init5Logic2eq01I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7InfStep00I47Corelib4Init9Datatypes4prod00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4zarrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7ll_zeroI47Corelib4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4ztblC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate9inf_tableC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate8set_lensC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate8set_haveC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees8CT_CODESC47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7InfStep01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4qbadC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate8qset_retC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7qset_brC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7qset_stC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate9set_codesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate8set_nextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate;set_lenbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate;set_lencodeK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6TblRef01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;InflateFast@MSG_CODE_LENGTHSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate<inf_CODELENSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate5qmodeK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7InfStep05K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7InfStep02I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7ZBitsIn2BR00K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate5LlRes01C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit8GtDecTbl>ll_go_walk_budC47Corelib4Init5Logic6eq_symK47Corelib4Init9Datatypes4prod01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel:InflateThy<ll_zero_walkC47Corelib4Init9Datatypes3sndC47Corelib4Init5Logic8eq_ind_rC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8StepPres=ll_zero_chaveC47Corelib4Init9Datatypes3fstC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9GtItTotal;LensBoundedC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees8it_modelI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItOut00K47Corelib4Init9Datatypes6option01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5o_retC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6o_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6o_usedC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate8codes_wbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5o_tblK47Corelib4Init9Datatypes6option02K47Corelib4Init9Datatypes4bool01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate5o_putC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9GtDecPump7CostAuxC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate8set_modeK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4Mode0NK47Corelib4Init5Logic3and01K47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op201C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7u_extraC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z6shiftlC47Corelib4Init5Logic6eq_indI47Corelib4Init5Logic5False00K47Corelib4Init5Logic4True01C47Corelib4Init5Logic9False_indI47Corelib4Init9Datatypes:comparison00C56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init9Datatypes:comparison03C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9GtDecCost2CBC46Stdlib4Bool4Bool>negb_false_iffC56Stdlib6ZArith6BinInt1Z6eqb_eqC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach;ll_zero_le7C46Stdlib9micromega;ZifyClasses;rew_iff_revC57Corelib7BinNums6PosDef3Pos;of_succ_natC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses5mkappI47Corelib7Numbers7BinNums8positive00I47Corelib4Init9Datatypes3nat00C56Stdlib6PArith6BinPos3Pos;of_succ_natC56Stdlib6ZArith6BinInt1Z6of_natC46Stdlib6ZArith4ZnatBZpos_P_of_succ_natK46Stdlib9micromega7EnvRing5PExpr04C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach@inf_order_coversI47Corelib4Init5Logic2ex00C47Corelib4Init5Logic5proj2C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7MAXBITSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7CT_LENSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees8CT_DISTSK46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega5Tauto8GFormula05C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5it_wfC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach:dyn_amb_wbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8StepPres@reach_core_buildC47Corelib7Classes?RelationClasses;reflexivityC47Corelib7Classes?RelationClassesBPreOrder_ReflexiveC56Stdlib6ZArith6BinInt1Z;le_preorderK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4ITab01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate9t_lencodeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate:t_distcodeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate9t_lenbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate:t_distbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6t_nextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate5w_winK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4IBld01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6b_workC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate4q_inC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach5hc_ofC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach8ll_go_hcC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach5br_hcC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach5ll_brC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach:hc_of_coreC56Stdlib6ZArith6BinInt1Z3powC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel>ItGTblLeafPosX@leafpos_codes_wbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel>ItGTblLeafPosXCit_model_leafpos_wfC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel>ItGTblLeafPosX=leafpos_shiftC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9GtDecCost<CostStep_preC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit8GtDecTbl7TblCost=cost_CODELENSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8StepPresCreach_mode_codelensK46Stdlib9micromega5Tauto8GFormula03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReachAdyn_codes_tblsideC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach?tblpd_codes_wb0C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit>CfgBitsTblLeaf;it_tblpd_wfC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit>CfgBitsTblLeaf5TblPDI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6TblRef00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6lenfixC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate7distfixC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6tbl_ofC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReachAcodes_build_root7C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4c_opC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel>CodesBuildRows@codes_build_rowsC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z3lebI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4Code00C56Stdlib6ZArith6BinInt1Z7sub_0_rC56Stdlib6ZArith6BinInt1Z6leb_gtC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9GtItTotal>it_model_totalK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate5LlRes02C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit8GtDecTbl;ll_go_leaveC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate9inf_TABLEC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate6inf_nbI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate2NB00C47Corelib4Init9Datatypes3orbC56Stdlib6ZArith6BinInt1Z3ltbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7ZBitsIn:br_bits_ofC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7ZBitsIn;br_dropbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate9set_ncodeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate9set_ndistC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate8set_nlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;InflateFast<MSG_TOO_MANYK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate2NB01C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9GtDecCost;inf_nb_brokC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9GtDecCost4brokC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel:InflateThy9inf_nb_okC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach<inf_nb_ok_leC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach=inf_nb_bits39C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel:InflateThy=bits_of_rangeK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7ZBitsIn2BR01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7ZBitsIn7br_nextC56Stdlib6ZArith6BinInt1Z6shiftrC46Stdlib4Bool4Bool=orb_false_iffC56Stdlib6ZArith6BinInt1Z6ltb_geC56Stdlib6ZArith6BinInt1Z=shiftr_nonnegC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach>shiftr_lt_pow2C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel9StepReach9inf_nb_hcC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit8GtDecTbl7TblCost<cost_LENLENSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8StepPresBreach_mode_lenlensK46Stdlib9micromega5Tauto8GFormula06K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Inflate2NB02".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   1.  Leave-side loop facts (the walks' [ClLeave]/[LlLeave] gap).
   ========================================================================== *)

Lemma cl_step_leave :
  forall t nb tot s s1,
    cl_step t nb tot s = ClLeave s1 ->
    8 * br_have (cl_br s1) + br_bits (cl_br s1)
      = 8 * br_have (cl_br s) + br_bits (cl_br s)
    /\ (0 <= br_have (cl_br s) -> 0 <= br_have (cl_br s1))
    /\ (0 <= br_bits (cl_br s) -> 0 <= br_bits (cl_br s1))
    /\ cl_lens s1 = cl_lens s
    /\ cl_have s1 = cl_have s.
Proof.
  intros t nb tot s s1 H. unfold cl_step in H.
  destruct (Z.leb tot (cl_have s)); [discriminate|].
  pose proof (inf_fetch_brok t nb (cl_br s)) as HF.
  destruct (inf_fetch t nb (cl_br s)) as [h b|b|] eqn:Ef; try discriminate.
  - destruct HF as (F1&F2&F3&F4&F5).
    destruct (Z.ltb (c_val h) 16); [discriminate|].
    cbv zeta in H.
    pose proof (inf_nb_brok (if Z.eqb (c_val h) 16 then c_bits h + 2
                             else if Z.eqb (c_val h) 17 then c_bits h + 3
                             else c_bits h + 7) b) as HN.
    destruct (inf_nb _ b) as [b'|b'] eqn:En.
    + (* every continuation from NBOk is ClBad/ClCont, never ClLeave *)
      exfalso.
      repeat first
        [ discriminate
        | match type of H with
          | context [if ?b0 then _ else _] =>
              destruct b0; cbv beta iota zeta in H
          end ].
    + destruct HN as (N1&N2&N3&N4&N5).
      injection H as <-. cbn [cl_br cl_lens cl_have].
      refine (conj _ (conj _ (conj _ (conj _ _)))).
      * lia.
      * intros Hx. apply N3, F3, Hx.
      * intros Hx. apply N4, F4, Hx.
      * reflexivity.
      * reflexivity.
  - destruct HF as (F1&F2&F3&F4&F5).
    injection H as <-. cbn [cl_br cl_lens cl_have].
    refine (conj _ (conj _ (conj _ (conj _ _)))).
    + lia.
    + intros Hx. apply F3, Hx.
    + intros Hx. apply F4, Hx.
    + reflexivity.
    + reflexivity.
Qed.

Lemma cl_loop_leave :
  forall m t nb tot s s1,
    TblSide t ->
    0 <= br_have (cl_br s) -> 0 <= br_bits (cl_br s) ->
    lens_ok (cl_lens s) ->
    cl_loop m t nb tot s = Some (ClLeave s1) ->
    8 * br_have (cl_br s1) + br_bits (cl_br s1)
      <= 8 * br_have (cl_br s) + br_bits (cl_br s)
    /\ 0 <= br_have (cl_br s1)
    /\ 0 <= br_bits (cl_br s1).
Proof.
  induction m as [|m IH]; intros t nb tot s s1 Htbl Hh Hb Hlens H;
    [cbn [cl_loop] in H; discriminate|].
  rewrite cl_loop_S in H.
  pose proof (cl_step_walk t nb tot s Htbl Hh Hb Hlens) as HW.
  destruct (cl_step t nb tot s) as [s0|s0|s0 m1|s0|] eqn:ES; try discriminate.
  - destruct HW as (W1 & W2 & W3 & W4).
    pose proof (IH t nb tot s0 s1 Htbl W2 W3 W4 H) as (I1 & I2 & I3).
    repeat split; try lia.
  - injection H as <-.
    destruct (cl_step_leave _ _ _ _ _ ES) as (L1 & L2 & L3 & _ & _).
    refine (conj _ (conj _ _)); [lia | apply L2, Hh | apply L3, Hb].
Qed.

Lemma ll_go_leave :
  forall f ncode have lens b hv ls b1,
    ll_go f ncode have lens b = LlLeave hv ls b1 ->
    8 * br_have b1 + br_bits b1 <= 8 * br_have b + br_bits b
    /\ (0 <= br_have b -> 0 <= br_have b1)
    /\ (0 <= br_bits b -> 0 <= br_bits b1).
Proof.
  induction f as [|f IH]; intros ncode have lens b hv ls b1 H;
    cbn [ll_go] in H; [discriminate|].
  destruct (Z.ltb have ncode); [|discriminate].
  pose proof (inf_nb_brok 3 b) as HN.
  destruct (inf_nb 3 b) as [b'|b'] eqn:En.
  - destruct HN as (N1&N2&N3&N4&N5).
    pose proof (inf_nb_ok _ _ _ En) as Hok.
    apply IH in H.
    unfold br_dropbits in H. cbn [br_have br_bits] in H.
    destruct H as (H1 & H2 & H3).
    refine (conj _ (conj _ _)).
    + lia.
    + intros Hx. apply H2. apply N3, Hx.
    + intros Hx. apply H3. lia.
  - destruct HN as (N1&N2&N3&N4&N5).
    injection H as <- <- <-.
    refine (conj _ (conj _ _));
      [lia | intros Hx; apply N3, Hx | intros Hx; apply N4, Hx].
Qed.

Lemma ll_go_walk_bud :
  forall f ncode have lens b r,
    ll_go f ncode have lens b = r ->
    match r with
    | LlOk hv ls b1 =>
        8 * br_have b1 + br_bits b1 <= 8 * br_have b + br_bits b
        /\ (0 <= br_have b -> 0 <= br_have b1)
        /\ (0 <= br_bits b -> 0 <= br_bits b1)
    | LlLeave _ _ _ => True
    end.
Proof.
  induction f as [|f IH]; intros ncode have lens b r H;
    cbn [ll_go] in H.
  - subst r. refine (conj _ (conj _ _)); [lia | intros; lia | intros; lia].
  - destruct (Z.ltb have ncode);
      [| subst r;
         refine (conj _ (conj _ _)); [lia | intros; lia | intros; lia]].
    pose proof (inf_nb_brok 3 b) as HN.
    destruct (inf_nb 3 b) as [b'|b'] eqn:En.
    + destruct HN as (N1&N2&N3&N4&N5).
      pose proof (inf_nb_ok _ _ _ En) as Hok.
      pose proof (IH _ _ _ _ _ H) as HR.
      destruct r as [hv ls b1|hv ls b1]; [|exact I].
      unfold br_dropbits in HR. cbn [br_have br_bits] in HR.
      destruct HR as (H1 & H2 & H3).
      refine (conj _ (conj _ _)).
      * lia.
      * intros Hx. apply H2. apply N3, Hx.
      * intros Hx. apply H3. lia.
    + destruct HN as (N1&N2&N3&N4&N5).
      subst r. exact I.
Qed.

(* ==========================================================================
   2.  The three arms, mirroring pres_TABLE/pres_LENLENS/pres_CODELENS
       with the cost bundle.
   ========================================================================== *)

Section TblCost.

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

(** Since [StepPres.reach_mode_scc] also takes
    [TblPDSide] / [br_bits <= 14] / [TblWidSide], the in-call LEN_ successor's bit bound needs
    the pre-state's [rm_bits14] and the codes table's [rm_tblpdCL], so the lemma carries the
    whole [ReachMode q] beside [ReachCore q]; the [TblSide] premise STAYS. *)
Lemma cost_CODELENS :
  forall c q,
    ReachCore q -> ReachMode q -> h_mode (s_hdr (q_st q)) = M_CODELENS ->
    0 < b_nlen (s_bld (q_st q)) <= 288 ->
    0 < b_ndist (s_bld (q_st q)) <= 32 ->
    TblSide (tbl_of (q_st q) (t_lencode (s_tab (q_st q)))) ->
    CostStep q (inf_CODELENS c q).
Proof.
  intros c q HC HM Hm Hnl Hnd Htl.
  core_facts q HC.
  assert (Hnlen0 : 0 <= b_nlen (s_bld (q_st q))) by lia.
  assert (Hndist0 : 0 <= b_ndist (s_bld (q_st q))) by lia.
  unfold inf_CODELENS. cbv zeta beta.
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
                   cl_br := q_br q |} r Htl Hh Hb Flens Hr) as HW.
  cbn [cl_br cl_lens cl_have] in HW.
  pose proof (cl_loop_env
                (S (Z.to_nat (b_nlen (s_bld (q_st q))
                              + b_ndist (s_bld (q_st q)))))
                (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
                (t_lenbits (s_tab (q_st q)))
                (b_nlen (s_bld (q_st q)) + b_ndist (s_bld (q_st q)))
                {| cl_have := b_have (s_bld (q_st q));
                   cl_lens := b_lens (s_bld (q_st q));
                   cl_br := q_br q |} r Htl Hh Hb Fhold
                (fun j => proj1 (rc_bytes q HC j)) F39 Flens Hr) as HE.
  cbn [cl_br cl_lens cl_have] in HE.
  pose proof (cl_loop_chave
                (S (Z.to_nat (b_nlen (s_bld (q_st q))
                              + b_ndist (s_bld (q_st q)))))
                (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
                (t_lenbits (s_tab (q_st q)))
                (b_nlen (s_bld (q_st q)) + b_ndist (s_bld (q_st q)))
                {| cl_have := b_have (s_bld (q_st q));
                   cl_lens := b_lens (s_bld (q_st q));
                   cl_br := q_br q |} r ltac:(cbn [cl_have]; lia) Hr)
    as HCh.
  (* the CODELENS loop keeps [bits <= 14] over [rm_tblpdCL]'s TblPD, from [rm_bits14] at CODELENS *)
  pose proof (cl_loop_bits14
                (S (Z.to_nat (b_nlen (s_bld (q_st q))
                              + b_ndist (s_bld (q_st q)))))
                (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
                (t_lenbits (s_tab (q_st q)))
                (b_nlen (s_bld (q_st q)) + b_ndist (s_bld (q_st q)))
                {| cl_have := b_have (s_bld (q_st q));
                   cl_lens := b_lens (s_bld (q_st q));
                   cl_br := q_br q |} r
                (proj1 (rm_tblpdCL q HM Hm))
                (rm_bits14 q HM
                   (or_intror (or_intror (or_intror (or_intror (or_introl Hm))))))
                Hr) as HB14.
  destruct r as [s1|s1|s1 m1|s1|]; cbn [cl_exit] in Hexit;
    try contradiction; cbv beta iota in HCh.
  - (* ClDone: the two builds *)
    destruct HW as (W1 & W2 & W3 & W4).
    cbv beta iota in HB14.
    destruct HE as (Ein & Ehold & E39 & E0b).
    destruct (Z.eqb (cl_lens s1 256) 0).
    { (* no EOB: qbad, an InfCont *)
      cbn [CostStep].
      unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
      cb8; try lia; try (rewrite Ein; intros j; exact (proj1 (rc_bytes q HC j))).
      unfold CostAux. bsimp. aux_vac. }
    unfold inf_table.
    assert (HLB1 : GtItTotal.LensBounded (cl_lens s1)
                     (b_nlen (s_bld (q_st q))))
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
    { (* rejected LENS build: qbad *)
      cbn [CostStep].
      unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
      cb8; try lia.
      unfold CostAux. bsimp. aux_vac. }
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
    { (* rejected DISTS build: qbad *)
      cbn [CostStep].
      unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
      cb8; try lia.
      unfold CostAux. bsimp. aux_vac. }
    apply Bool.negb_false_iff in Er2. apply Z.eqb_eq in Er2.
    destruct (Z.eqb (n_flush c) Z_TREES).
    { (* Z_TREES leave *)
      cbn [CostStep].
      unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
      cb8; try lia.
      unfold CostAux. bsimp. aux_vac. }
    (* accepted: fall through IN-CALL to LEN_ at the installed state *)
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
    { split; [exact Famb|].
      split; [exact HWF1|].
      split; [exact (eq_sym EI1)|].
      split; [exact Er1|].
      split; [exact HWF2|].
      split; [exact (eq_sym EI2)|].
      exact Er2. }
    assert (Hamb2 : amb_ok (codes_wb
              (codes_wb (t_codes (s_tab (q_st q))) 0 (o_tbl o1))
              (0 + o_used o1) (o_tbl o2))).
    { exact (dyn_amb_wb Hdyn CT_DISTS
               (fun i => cl_lens s1 (i + b_nlen (s_bld (q_st q))))
               (b_ndist (s_bld (q_st q))) 6
               (codes_wb (t_codes (s_tab (q_st q))) 0 (o_tbl o1))
               (0 + o_used o1) o2
               (dyn_amb_wb Hdyn CT_LENS (cl_lens s1)
                  (b_nlen (s_bld (q_st q))) 9
                  (t_codes (s_tab (q_st q))) 0 o1
                  Famb HWF1
                  (fun Hty => False_ind _ (ct_lens_ne_codes Hty))
                  (eq_sym EI1))
               HWF2
               (fun Hty => False_ind _ (ct_dists_ne_codes Hty))
               (eq_sym EI2)). }
    (* RSS/wall cure: the LEN_ successor is a 17-layer unreduced
       setter chain; [ksimp] over the 27 [reach_core_build] subgoals would re-normalise it each
       time and the kernel re-check every conversion at Qed. State its reduced form
       once -- one conversion -- so every later projection is a single iota. *)
    change (CostStep q (inf_LEN_
      {| q_st :=
           {| s_hdr := {| h_mode := M_LEN_;
                          h_last := h_last (s_hdr (q_st q));
                          h_wrap := h_wrap (s_hdr (q_st q));
                          h_havedict := h_havedict (s_hdr (q_st q));
                          h_flags := h_flags (s_hdr (q_st q));
                          h_dmax := h_dmax (s_hdr (q_st q));
                          h_check := h_check (s_hdr (q_st q));
                          h_total := h_total (s_hdr (q_st q));
                          h_head := h_head (s_hdr (q_st q)) |};
              s_win := s_win (q_st q);
              s_cur := s_cur (q_st q);
              s_tab := {| t_lencode := TRcodes 0;
                          t_distcode := TRcodes (0 + o_used o1);
                          t_lenbits := o_bits o1;
                          t_distbits := o_bits o2;
                          t_next := 0 + o_used o1 + o_used o2;
                          t_codes := codes_wb (codes_wb (t_codes (s_tab (q_st q))) 0 (o_tbl o1))
                                              (0 + o_used o1) (o_tbl o2);
                          t_sane := t_sane (s_tab (q_st q)) |};
              s_bld := {| b_ncode := b_ncode (s_bld (q_st q));
                          b_nlen := b_nlen (s_bld (q_st q));
                          b_ndist := b_ndist (s_bld (q_st q));
                          b_have := cl_have s1;
                          b_lens := cl_lens s1;
                          b_work := b_work (s_bld (q_st q)) |};
              s_hold := s_hold (q_st q);
              s_bits := s_bits (q_st q) |};
         q_z := q_z q; q_br := cl_br s1; q_ob := q_ob q;
         q_in := q_in q; q_out := q_out q; q_ret := o_ret o2 |})).
    match goal with
    | |- CostStep _ (inf_LEN_ ?t) =>
        assert (HR3 : ReachSt t)
    end.
    { split.
      - apply (reach_core_build q); ksimp;
          try reflexivity; try assumption; try lia; try hc_close.
      - match goal with
        | |- ReachMode ?qq =>
            assert (Hinst : db_installed d qq) by (repeat split; reflexivity)
        end.
        apply reach_mode_scc; [right; left; bsimp; reflexivity| | | | |].
        + split. { exact (dyn_wf_tbl Hdyn d _ Hdok Hinst). }
          split. { exact (dyn_lcside Hdyn d _ Hdok Hinst). }
          split. { exact (dyn_tblside_d Hdyn d _ Hdok Hinst). }
          split. { exact (dyn_two_l Hdyn d _ Hdok Hinst). }
          split. { exact (dyn_two_d Hdyn d _ Hdok Hinst). }
          split. { exact (wf_tbl_len_bounded _
                            (dyn_wf_tbl Hdyn d _ Hdok Hinst)). }
          split. { exact (dyn_lenbits Hdyn d Hdok). }
          split. { exact (dyn_distbits Hdyn d Hdok). }
          exact (dyn_root_opshape Hdyn d _ Hdok Hinst).
        + (* TblPDSide of the LEN_ successor: the two installed builds
             (StepReach.tblpd_installed_len / _dist over Hdok/Hinst) *)
          split; [ exact (tblpd_installed_len d _ Hdok Hinst)
                 | exact (tblpd_installed_dist d _ Hdok Hinst) ].
        + (* bits <= 14 of the LEN_ successor: the loop's exit register (HB14) *)
          ksimp. exact HB14.
        + (* TblWidSide of the LEN_ successor: the installed builds' widths
             (StepReach.tblwid_installed over Hdok/Hinst) *)
          exact (tblwid_installed d _ Hdok Hinst).
        + (* DistSubSide of the LEN_ successor: the installed DIST build's sub-window leaves (StepReach.dsub_installed) *)
          exact (dsub_installed d _ Hdok Hinst). }
    eapply CostStep_pre.
    2: { apply (cost_LEN_ Hsel); [exact HR3 | bsimp; reflexivity]. }
    unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
    cb8; try lia; try (rewrite Ein; intros j; exact (proj1 (rc_bytes q HC j))).
    unfold CostAux. bsimp. aux_vac.
  - (* ClBad: the loop's own rejection *)
    destruct HW as (W1 & W2 & W3 & W4).
    destruct HE as (Ein & Ehold & E39 & E0b).
    cbn [CostStep].
    unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
    cb8; try lia.
    unfold CostAux. bsimp. aux_vac.
  - (* ClLeave *)
    pose proof (cl_loop_leave
                  (S (Z.to_nat (b_nlen (s_bld (q_st q))
                                + b_ndist (s_bld (q_st q)))))
                  (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
                  (t_lenbits (s_tab (q_st q)))
                  (b_nlen (s_bld (q_st q)) + b_ndist (s_bld (q_st q)))
                  {| cl_have := b_have (s_bld (q_st q));
                     cl_lens := b_lens (s_bld (q_st q));
                     cl_br := q_br q |} s1 Htl
                  ltac:(cbn [cl_br]; exact Hh)
                  ltac:(cbn [cl_br]; exact Hb)
                  ltac:(cbn [cl_lens]; exact Flens) Hr) as (L1 & L2 & L3).
    cbn [cl_br] in L1, L2, L3.
    cbn [CostStep].
    unfold CB, Kq, Wq, cpend. bsimp. rewrite !Hm. cbv beta iota.
    cb8; try lia.
    unfold CostAux. bsimp. rewrite !Hm. aux_vac.
Qed.

(** The in-call CODELENS successor
    needs [ReachMode] (cost_CODELENS), whose [rm_nlen257] / [rm_bits14] rows are not
    derivable from [ReachCore] alone -- so this arm carries [ReachMode q] too. *)
Lemma cost_LENLENS :
  forall c q,
    ReachCore q -> ReachMode q -> h_mode (s_hdr (q_st q)) = M_LENLENS ->
    (forall h, 0 <= h < b_have (s_bld (q_st q)) ->
       0 <= b_lens (s_bld (q_st q)) (inf_order h) <= 7) ->
    0 < b_nlen (s_bld (q_st q)) <= 288 ->
    0 < b_ndist (s_bld (q_st q)) <= 32 ->
    CostStep q (inf_LENLENS c q).
Proof.
  ltac2:(KReplay.run1 (kr_t_GtDecTbl ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000g001Og002mS10f0O1g004Qf1O1g0065S11g006OS12g007lS13g009IS14g00:eS15f2O1O1O1g00<@S16O3g00=]S17g00>;S18g00>VS19g00?2S1:f0O2S1;g00?PS1<f0g00?lS1=g00AIS1>Q15f4O1O1S1?O1O2O2Q18Q19Q1:g00BeS1@Q1>Q15f5O1O1S1Ag00DBS1Bf1O1O2S1CO2Q19Q1Cg00EbS1Dg00F@S1EQ1Eg00FeS1FO1O1S1GO1S1HO2O2pB1000i201hpB1120Q18Q1<Q1:g00GJS1IQ1?O1S1JO2Q19Q1JQ1Dg00HgS1KQ1KQ1KQ1KQ1KQ1EQ1KQ1KQ1FO1O1S1LO1S1MO1S1NO1O1O1O1O1S1OO2O2Q18Q1<Q1:g00ILS1PQ1AO1S1QO2Q19Q1QQ1DQ1KQ1KQ1KQ1LO1S1RO1O1S1SO1S1TO2O2g00Jjf6f4g00LMS1UQ11Q12Q13Q14Q15f6O1O1O1Q16O3Q11Q12g00LgS1Vf6O1g00NDS1WO3f3O3O3Q18Q18Q19Q1DQ1EQ1KQ1KQ1SO1S1XO1S1YO1O1S1ZQ1IQ1>Q15f6O1O1S1[O1S1\O2Q19Q1\Q1DQ1KQ1EQ1EQ1EQ1EQ1RO1O1O1O1O1O1S1]O2O2Q18Q19Q1DQ1FO1Q1PQ1[O1S1^O2Q19Q1^Q1DQ1KQ1EQ1GO1S1_O1O1S1`O2O2O2g00Oaf7f6O2g00Q@f7O1Q18Q19Q1:g00R_S1ag00T=S1bf8O1O1O2Q18Q19Q1:g00UXS1cQ1bf8O1O1O2Q19Q1:g00W6S1dg00XSS1ef8O1O1O2O2g00YnS1ff9g00[AS1gf:f9O2O2f0Q19Q1:Q1aQ1bf:O1O1O2Q18Q19Q1:Q1cQ1bf;O1O1O2Q19Q1:Q1dQ1ef;O1O1O2O2Q18Q19Q1:Q1cQ1bf<O1O1O2Q19Q1:Q1dQ1ef<O1O1O2Q1ff=Q1gf>f=O2O2f0Q19Q1:Q1cQ1bf>O1O1O2Q19Q1:Q1dQ1ef?O1O1O2g00\cf@f?O2Q19Q1cQ1bf@O1O1Q1DQ1EQ1EQ1MO1S1hO1O1S1iO2g00^EfAf@O2Q19Q1:g00_eS1jQ1bfAO1O1O2g00aCfBfAO2Q19g00bdS1kg00cAS1lQ1DQ1RO1S1mQ1aQ1bfBO1O1O2Q1cQ1bfBO1O1O2Q1DQ1KQ1KQ1KQ1KQ1EQ1KQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1_O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1nO1O1O1O1O1O1O1O2g00c^fCfBO2Q19Q1dQ1efCO1O1Q1DQ1EQ1EQ1EQ1nO1O1O1O1S1oO2g00eAfDfCO2Q11Q17g00faS1pg00h>S1qQ15fDO1O1O1Q1DQ1FO1O3g00iZfEfDO2g00k9S1rg00lYS1sQ1qQ15fEO1O1O1O1g00n7fFfEO2g00oWS1tQ1@Q1>Q15fFO1O1O1O1g0118fGfFO2Q19Q1:Q1=Q1>Q15fGO1O1O1O2g012YfHfGO2Q19Q1:Q1IQ1>Q15fHO1O1O1O2g014:fIfHO2Q19Q1:Q1PQ1>Q15fIO1O1O1O2g015\fJfIO2Q18Q19Q1:g017=S1ug018[S1vQ15fJO1O1S1wO1S1xO2Q19Q1xg01:7S1yQ1wO1O2O2g01;UfKfJO2Q18Q19Q1:g01=6S1zQ1vQ15fKO1O1S1{O1S1|O2Q19Q1|Q1yQ1{O1O2O2g01>TfLfKO2Q19Q1:g01@4S1}g01ASS1~Q15fLO1O1O1O2g01BofMfLO2Q17Q18Q19Q1:g01DOS20Q1efNO1f0O2S21O2Q1<Q21Q1DQ1KQ1YO1O1S22O2O2i211jpB1121g01EkfNfMO2g01GLS23Q11Q17Q1zQ1vQ15fNO1O1S24O1S25Q1yQ24O1O3Q11Q17Q25Q1uQ24O1O3O2g01GffOfNO2Q19Q1dQ1efOO1O1g01IFS26fOO1O2g01JbfPfOO2Q19Q26fPO1Q1oO2g01LDfQfPO2g01MgS27Q1sQ1qQ15fQO1O1O1O1g01OLfRfQO2Q11g01PoS28g01QOS29Q1vQ15fRO1O1O1g01RmS2:O3Q11Q17Q1yQ1vQ15fSO1O1O1Q1:O3pB1000g01SMg01U1S2;Q2;Q2;Q2;Q2;Q2;Q2;Q2;Q2;Q2;Q2;Q2;Q2;Q2;Q2;Q2;Q2;Q2;Q2;g01UPS2<O1O1O1O1S2=O1O1O1O1O1O1O1O1O1O1O1O1O1O1S2>O1S2?g01UoS2@Q1>Q15fSO1O1S2AO1S2BQ1=Q2AO1S2CQ1@Q2AO1S2DQ1bfSO1fHfDf<O8g01WMS2Ep-0g01XkS2FQ2?Q2BQ2CQ2DQ1bfSO1O5S2GQ18Q19Q1kQ1lQ1mQ1af0O1O2Q1cf0O1O2S2HQ1kQ1lQ1mQ1aQ1bfVO1O1O2Q1cQ1bfVO1O1O2O2Q18Q19Q1:Q1af0O1O2Q18Q19Q1:Q1cf0O1O2Q1tf1O1O2O2S2IO2g01ZGS2Ji221xi232hvi242lsi252b'i265have0i275lens0i282b0n0112200023112312412530126127128g01ZcQ2?Q2@Q1>Q15fTO1O1S2KO1S2LQ1=Q2KO1S2MQ1@Q2KO1S2NQ1bfTO1fIfEfBQ17g01\ES2OQ19Q1:g01\`S2PQ1bfUO1f0O2S2QO2Q1<Q2QQ22O2g01^<S2RfUfTf0O3O3pB0121fCO:Q2Ep-0Q2FQ2?Q2LQ2MQ2NQ1bfTO1O5g01_]S2SQ1bfWO1f0O2Q2Jn0112200023012612712530126127128g01a<Q2?Q2@Q1>Q15fUO1O1S2TO1S2UQ1=Q2TO1S2VQ1@Q2TO1S2WQ1bfUO1f=O6Q2Ep-0Q2FQ2?Q2UQ2VQ2WQ1bfUO1O5Q19Q1:f2O2S2XQ2Jn0112200023012312712830126127128g01b_Q2?Q2@Q1>Q15fVO1O1S2YO1S2ZQ1=Q2YO1S2[Q1@Q2YO1S2\Q1bfVO1fRO6Q2Ep-0Q2FQ2?Q2ZQ2[Q2\Q1bfVO1O5Q18Q19Q1=Q1>Q15fYO1O1S2]O1S2^f2O2Q17Q18Q1;Q1<f0f3O2O2Q18Q19Q1:f3Q1Bf1O1O1S2_O2Q19Q2_Q1HO2O2pB1000pB1120S2`O2Q2Jn0112200023012312412830126127128g01dAQ2?Q2@Q1>Q15fWO1O1S2aO1S2bQ1=Q2aO1S2cQ1@Q2aO1S2dQ1bfWO1g01effWfUg01gHS2eQ11Q12Q1VfWO1g01gbO3Q23Q11Q12Q1VfWO1g01i?O3S2fQ23Q11Q12Q1VfWO1g01j\O3S2gQ23Q11Q12Q13Q14Q15fWO1O1O1Q16O3S2hQ23Q11Q12Q1VfWO1Q1WO3Q23Q11Q12Q1VfWO1g01l9O3Q23Q11Q12Q1VfWO1g01mVO3Q23Q11Q12Q1VfWO1g01o3S2iO3Q23Q11Q12Q1VfWO1g020PS2jO3Q23Q11Q12Q1VfWO1g021mS2kO3Q23Q11Q12Q1VfWO1g023JS2lO3Q11Q12Q1VfWO1g024gO3O2O2O2O2O2O2O2S2mO2S2nO2S2oO2Q2eQ2fQ2oQ2eQ2gQ2nQ1UQ2hQ2mfTO3O3O3O3O3O6Q2Ep-0Q2FQ2?Q2bQ2cQ2dQ1bfWO1O5Q19Q1cf0O1Q1DQ1KQ1GO1O1S2pO2S2qQ2Jn0112200023012612712530126127128Q2FQ2?Q2@Q1>Q15fXO1O1S2rO1Q1=Q2rO1Q1@Q2rO1Q1bfXO1O5Q2Eg026DS2sQ2Ef0O2Q11Q2Ef0Q2FQ2?Q2@Q2]O1Q2^Q1@Q2]O1Q1bfYO1O5O3Q2EQ11Q2Ef0Q2FQ2?Q2@Q1>Q15f[O1O1S2tO1Q1=Q2tO1Q1@Q2tO1Q1bf[O1O5O3Q2Ep-0f1Q18Q19Q2HQ1kQ1lQ1mQ1aQ1bf_O1O1O2Q1cQ1bf_O1O1O2O2Q2IO2Q2Jn0112200023112312412530126127128Q2Ep-0f2Q2SQ1bf`O1f0O2Q2Jn0112200023012612712530126127128Q2Ep-0f3Q2XQ2Jn0112200023012312712830126127128Q2Ep-0f4Q18Q19Q1=Q1>Q15fbO1O1O1f2O2Q2`O2Q2Jn0112200023012312412830126127128Q2Ep-0f5Q2qQ2Jn0112200023012612712530126127128Q1ffaQ2Eg026^S2uf6g028>S2vQ17g028^S2wQ2ug02:6S2xQ2?f2f1O3S2yg02;TS2zQ2vQ2vQ2vQ17Q17O2S2{Q17O2S2|g02<6S2}O2S2~Q2ug02=NS30g02>nS31g02@MS32Q15ffO1f1O2f0O2g02AlS33f0Q1DQ1hO1S34Q1HQ1:O6Q2vQ2|Q2}Q2uf0Q2vQ2{Q17Q2uf1Q2vQ17Q17Q2uf1Q28Q2ug02CLS35g02CjS36f1Q1:O2O1S37g02DGS38g02EgS39g02GBS3:g02HaS3;g02J?S3<fmg02K]S3=g02M=S3>g02N\S3?g02P>S3@Q31Q32Q15fmO1f8O2f7O2g02Q`S3AQ1:O1O2f0O2f2O2f4O2O2f9O2f1O2S3Bg02S?S3CO2O1g02TjS3Dfng02VMS3EQ3<Q3BQ32Q15Q3BO1Q1:O2O2Q1WO2O2n0100000020001i292p1i2:2rci2;2bcn200112900012112:12;i2<2p0i2=2nxn200112<00012112912=i2>1pi2?2cdn200112>00012112<12?g02WiS3Fn10112200021112>00i2@3hv1i2A3ls1n200112200012112@12Ag02YIS3GQ3;Q3<fdQ31Q32Q15fdO1f2O2f1O2O2f0O2O1i2B1bn0112200023112312412B3012312412BO2i2C4HB14pB112Ci2D3HL7pB112Di2E3HChpB112Ei2F2HEpB112Fi2G2HWpB112Gi2H3ELGpB112Hf1Q17Q2wg02ZiS3HQ11Q2Eg02\DS3If2f1f0O3Q2FQ2?Q2@Q1>Q15f`O1O1S3JO1Q1=Q3JO1Q1@Q3JO1Q1bf`O1O5S3KO3Q18Q19Q1kQ1lQ1mQ1af1O1O2Q1cf1O1O2Q1kQ1lQ1mQ1aQ1bfaO1O1O2Q1cQ1bfaO1O1O2O2Q18Q19Q1:Q1af1O1O2S3LQ18Q19Q1:Q1cf1O1O2S3MQ1tf2O1O2O2O2Q2SQ1bfbO1f2O2Q19Q1:f5O2S3NQ18Q19Q1=Q1>Q15fdO1O1O1f6O2Q17Q18Q1;Q1<f0f7O2O2Q18Q19Q1:f7Q1Bf1O1O1S3OO2Q19Q3OQ1HO2O2pB1000pB1120O2Q19Q1cf5O1Q2pO2g02]bQ2?Q2@Q1>Q15ffO1O1S3PO1S3QQ1=Q3PO1S3RQ1@Q3PO1S3SQ1bffO1Q3If8f7f6O3S3Tg02_:S3UQ2EQ3TQ2FQ2?Q3QQ3RQ3SQ1bffO1O5S3Vf5O4O7Q2Ep-0Q3TQ18Q19Q2HQ1kQ1lQ1mQ1aQ1bfiO1O1S3WO2Q1cQ1bfiO1O1S3XO2S3YO2Q18Q19Q1:Q3WO2S3ZQ3LpB1000Q19Q1:Q3XO2S3[Q3MpB1000O2O2Q2Ji2I1ri2J2b1n0112I00023112312412J30126127128Q18Q19Q1kQ1lQ1mQ1af7O1O2Q1cf7O1O2Q1kQ1lQ1mQ1aQ1bfgO1O1S3\O2Q1cQ1bfgO1O1S3]O2O2Q18Q19Q1:Q3\O2Q19Q1:Q1af8O1O2pB1000Q19Q1:Q3]O2Q19Q1:Q1cf8O1O2pB1000O2Q1ffhQ2vQ17Q2wQ2uQ2xQ2?f:f9O3Q2zQ2~Q2uQ30Q31Q32Q15fjO1f1O2f0O2Q33f0Q34Q1HQ1:O6Q2vQ2|Q2}Q2uf0Q2vQ2{Q17Q2uf1Q2vQ17Q17Q2uf1Q28Q2uQ37Q38Q39Q3:Q3;Q3<fqQ3=Q3>Q3?Q3@Q31Q32Q15fqO1f8O2f7O2Q3AQ1:O1O2f0O2f2O2f4O2O2fAO2f1O2S3^Q3CO2O1Q3DfrQ3EQ3<Q3^Q32Q15Q3^O1Q1:O2O2Q1WO2O2n0100000020001n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3Fn10112200021112>00n200112200012112@12AO2f0Q19Q1kQ1lQ1mQ1af9O1O2Q1cf9O1O2Q3YO2S3_Q18Q19Q1:Q1aQ1bfjO1O1O2Q19Q1:Q1af;O1O2pB1000Q19Q1:Q1cQ1bfjO1O1O2Q19Q1:Q1cf;O1O2pB1000O2Q18Q19Q1:Q1aQ1bfkO1O1S3`O2Q19Q1:Q1af<O1O2pB1000Q19Q1:Q1cQ1bfkO1O1S3aO2Q19Q1:Q1cf<O1O2pB1000Q1fflQ2vQ17Q2wQ2uQ2xQ2?f>f=O3Q2zQ2~Q2uQ30Q31Q32Q15fnO1f1O2f0O2Q33f0Q34Q1HQ1:O6Q2vQ2|Q2}Q2uf0Q2vQ2{Q17Q2uf1Q2vQ17Q17Q2uf1Q28Q2uQ37Q38Q39Q3:Q3;Q3<fuQ3=Q3>Q3?Q3@Q31Q32Q15fuO1f8O2f7O2Q3AQ1:O1O2f0O2f2O2f4O2O2fEO2f1O2S3bQ3CO2O1Q3DfvQ3EQ3<Q3bQ32Q15Q3bO1Q1:O2O2Q1WO2O2n0100000020001n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3Fn10112200021112>00n200112200012112@12AO2f0Q19Q1:Q1aQ1bfmO1O1O2Q19Q1:Q1af>O1O2pB1000S3cQ19Q1:Q1cQ1bfnO1O1O2Q19Q1:Q1cf?O1O2S3dpB1000Q18Q19Q1kQ1lQ1mQ1af?O1O2Q1cf?O1O2Q1kQ1lQ1mQ1aQ1bfoO1O1S3eO2Q1cQ1bfoO1O1O2O2Q18Q19Q1:Q1af?O1O2Q18Q3dQ1tf@O1O2O2Q1ffpQ2vQ17Q2wQ2uQ2xQ2?fBfAO3Q2zQ2~Q2uQ30Q31Q32Q15frO1f1O2f0O2Q33f0Q34Q1HQ1:O6Q2vQ2|Q2}Q2uf0Q2vQ2{Q17Q2uf1Q2vQ17Q17Q2uf1Q28Q2uQ37Q38Q39Q3:Q3;Q3<fyQ3=Q3>Q3?Q3@Q31Q32Q15fyO1f8O2f7O2Q3AQ1:O1O2f0O2f2O2f4O2O2fIO2f1O2S3fQ3CO2O1Q3DfzQ3EQ3<Q3fQ32Q15Q3fO1Q1:O2O2Q1WO2O2n0100000020001n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3Fn10112200021112>00n200112200012112@12AO2f=Q19Q1kQ1lQ1mQ1afAO1O2Q1cfAO1O2S3gQ1kQ1lQ1mQ1aQ1bfqO1O1O2Q1cQ1bfqO1O1O2S3hO2S3iQ18Q19Q1:Q1afBO1O2S3jQ18Q19Q1:Q1cfBO1O2S3kQ1tfCO1O2O2Q18Q19Q1:Q1afCO1O2Q18Q19Q1:Q1cfCO1O2Q1tfDO1O2Q1fftQ2vQ17Q2wQ2uQ2xQ2?fFfEO3Q2zQ2~Q2uQ30Q31Q32Q15fvO1f1O2f0O2Q33f0Q34Q1HQ1:O6Q2vQ2|Q2}Q2uf0Q2vQ2{Q17Q2uf1Q2vQ17Q17Q2uf1Q28Q2uQ37Q38Q39Q3:Q3;Q3<f}Q3=Q3>Q3?Q3@Q31Q32Q15f}O1f8O2f7O2Q3AQ1:O1O2f0O2f2O2f4O2O2fMO2f1O2S3lQ3CO2O1Q3Df~Q3EQ3<Q3lQ32Q15Q3lO1Q1:O2O2Q1WO2O2n0100000020001n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3Fn10112200021112>00n200112200012112@12AO2f0Q19Q1:Q1afEO1O2Q18Q19Q1:Q1cfFO1O2Q1tfGO1O2Q18Q19Q1:Q1cfGO1O2Q1tfHO1Q1ffxQ2vQ17Q2wQ2uQ2xQ2?fJfIO3Q2zQ2~Q2uQ30Q31Q32Q15fzO1f1O2f0O2Q33f0Q34Q1HQ1:O6Q2vQ2|Q2}Q2uf0Q2vQ2{Q17Q2uf1Q2vQ17Q17Q2uf1Q28Q2uQ37Q38Q39Q3:Q3;Q3<p+01BQ3=Q3>Q3?Q3@Q31Q32Q15p+01BO1f8O2f7O2Q3AQ1:O1O2f0O2f2O2f4O2O2fQO2f1O2S3mQ3CO2O1Q3Dp+01CQ3EQ3<Q3mQ32Q15Q3mO1Q1:O2O2Q1WO2O2n0100000020001n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3Fn10112200021112>00n200112200012112@12AO2f0Q19Q1:Q1cfIO1O2Q1tfKO1Q18Q11Q2wQ2PfKO1Q2PQ1bf{O1O1O3Q18Q19Q1:Q1jfKO1O2Q18Q19Q1cfKO1Q1iO2Q19Q1:Q1cfKO1O2O2O2Q1ff|Q2vQ17Q2wQ2uQ2xQ2?fNfMO3Q2zQ2~Q2uQ30Q31Q32Q15f~O1f1O2f0O2Q33f0Q34Q1HQ1:O6Q2vQ2|Q2}Q2uf0Q2vQ2{Q17Q2uf1Q2vQ17Q17Q2uf1Q28Q2uQ37Q38Q39Q3:Q3;Q3<p+01FQ3=Q3>Q3?Q3@Q31Q32Q15p+01FO1f8O2f7O2Q3AQ1:O1O2f0O2f2O2f4O2O2fUO2f1O2S3nQ3CO2O1Q3Dp+01GQ3EQ3<Q3nQ32Q15Q3nO1Q1:O2O2Q1WO2O2n0100000020001n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3Fn10112200021112>00n200112200012112@12AO2fHQ11Q2wQ2PfMO1Q2PQ1bf}O1O1O3Q18Q19Q1:Q1jfNO1O2Q18Q19Q1cfNO1Q1iO2Q19Q1:Q1cfNO1O2O2O2Q18Q19Q1:Q1jfOO1O2Q18Q19Q1cfOO1Q1iO2Q19Q1:Q1cfOO1O2O2Q1fp+01AQ2vQ17Q2wQ2uQ2xQ2?fRfQO3Q2zQ2~Q2uQ30Q31Q32Q15p+01CO1f1O2f0O2Q33f0Q34Q1HQ1:O6Q2vQ2|Q2}Q2uf0Q2vQ2{Q17Q2uf1Q2vQ17Q17Q2uf1Q28Q2uQ37Q38Q39Q3:Q3;Q3<p+01JQ3=Q3>Q3?Q3@Q31Q32Q15p+01JO1f8O2f7O2Q3AQ1:O1O2f0O2f2O2f4O2O2fYO2f1O2S3oQ3CO2O1Q3Dp+01KQ3EQ3<Q3oQ32Q15Q3oO1Q1:O2O2Q1WO2O2n0100000020001n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3Fn10112200021112>00n200112200012112@12AO2f0Q19Q1:Q1jfQO1O2Q18Q19Q1cfRO1Q1iO2Q19Q1:Q1cfRO1O2O2Q18Q19Q1cfSO1Q1iO2Q19Q1:Q1cfSO1O2Q1fp+01EQ2vQ17Q2wQ2uQ2xQ2?fVfUO3Q2zQ2~Q2uQ30Q31Q32Q15p+01GO1f1O2f0O2Q33f0Q34Q1HQ1:O6Q2vQ2|Q2}Q2uf0Q2vQ2{Q17Q2uf1Q2vQ17Q17Q2uf1Q28Q2uQ37Q38Q39Q3:Q3;Q3<p+01NQ3=Q3>Q3?Q3@Q31Q32Q15p+01NO1f8O2f7O2Q3AQ1:O1O2f0O2f2O2f4O2O2f]O2f1O2S3pQ3CO2O1Q3Dp+01OQ3EQ3<Q3pQ32Q15Q3pO1Q1:O2O2Q1WO2O2n0100000020001n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3Fn10112200021112>00n200112200012112@12AO2f0Q19Q1cfUO1Q1iO2Q19Q1:Q1cfVO1O2Q2xQ2?fYfXO3Q2vQ17Q2wO2S3qQ2sQ3qf0O2Q11Q3qf0Q2xQ2?fZfYO3O3Q2vQ17Q2wQ11Q3qf0Q2xQ2?f\f[O3O3Q1fp+01LQ2vQ17Q2wQ2uf1Q2zQ2~Q2uQ30Q31Q32Q15p+01NO1f1O2f0O2Q33f0Q34Q1HQ1:O6Q2vQ2|Q2}Q2uf0Q2vQ2{Q17Q2uf1Q2vQ17Q17Q2uf1Q28Q2uQ37Q38Q39Q3:Q3;Q3<p+01UQ3=Q3>Q3?Q3@Q31Q32Q15p+01UO1f8O2f7O2S3rQ3AQ1:O1O2f0O2f2O2f4O2O2fdO2f1O2S3sQ3CO2O1Q3Dp+01VQ3EQ3<Q3sQ32Q15Q3sO1Q1:O2O2Q1WO2O2n0100000020001n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3Fn10112200021112>00n200112200012112@12AO2i2K2EZpB112Kf1Q17Q2wQ11Q3qg02_VS3tQ17Q2wf1f0O4Q2xQ2?f_f^O3O3g02`6Q2?f`f_fCO4Q1tg02a\S3uQ17Q2wQ2xQ2?f`f_O3O3O1g02b9S3vQ3qQ2xQ2?faf`O3S3wQ3qQ1tQ3uQ17Q2wf0O3O1pB012>f0Q3tQ17Q2wf3f2O4S3xf1O6Q1tQ3uQ17Q2wQ3xO3O1f0i2L2HZpB212LpB212LQ1tf1O1g02bWQ2?faf`f[O4Q19Q1:g02d<S3yQ17Q2wQ3wO3O2Q3vQ3qQ2xQ2?fbfaO3Q3qQ19Q1:Q3yQ17Q2wf0O3O2pB012>f0Q3tQ17Q2wf4f3O4S3zf2O6Q19Q1:Q3yQ17Q2wQ3zO3O2f0i2M3HZ2pB212MpB212MQ19Q1:f3O2S3{Q17Q18Q1;Q1<f0Q34O2O2S3|f3f1O1i2N2_HpB012Ni2O1ipB012Og02dYf3Q34O2S3}eQ3}g02eoS3~Q33f4Q34Q1HQ17Q1sQ1qQ31Q32Q15p+01SO1f6O2f5O2O1Q1kQ1:f0O2S40O2pB012OO5Q2zg02gOS41O1Q2sQ2zQ41O1f0O2Q11Q2zQ41O1f0Q3~Q33f5Q34Q1HQ17Q1sQ1qQ31Q32Q15p+01TO1f7O2f6O2O1Q40O2pB012OO5O3Q2zQ41Q11Q2zQ41O1f0Q3~Q33f7Q34Q1HQ17Q1sQ1qQ31Q32Q15p+01VO1f9O2f8O2S42O1Q40O2pB012OO5O3Q1fp+01VQ2zQ2~Q2uQ2zQ41Q2zQ2~O1f1g02hnS43Q2~Q3tQ2|Q2}Q3tQ2{Q17Q3tQ17Q17g02iPS44f0O1g02jmS45f0O1O4Q1kQ1:g02lKS46f0O1O2O4g02miS47Q1sQ1qQ31Q32Q15p+01WO1f:O2f9O2S48O1S49O1S4:Q1:g02oHS4;f0O1O3O4O2g030eS4<Q2~O1i2P1on10112200021112P00Q2vQ2|Q2}Q2uf0Q2vQ2{Q17Q2uf1Q2vQ17Q17Q2uf1Q28Q2uQ37Q38Q39Q3:Q3;Q3<p+01]Q3=Q3>Q3?Q3@Q31Q32Q15p+01]O1f@O2f?O2Q3AQ1:O1O2f0O2f2O2f4O2O2flO2f1O2S4=Q3CO2O1Q3Dp+01^Q3EQ3<Q4=Q32Q15Q4=O1Q1:O2O2Q1WO2O2n0100000020001n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3Fn10112200021112>00O2i2Q3EI1pB112Qf1Q41Q11Q2zQ41O1Q43Q41f0O2Q3~Q33f8Q34Q1HQ17Q1sQ49Q40O2pB012OS4>O5S4?O3Q35Q36Q44f1O1Q1:O2O1S4@Q28Q2sQ28f0O2S4AQ11Q28Q35Q36Q44f2O1Q1:O2O1f0O3Q28Q11Q28Q35Q36Q44f4O1Q1:O2O1f0O3Q1fp+01[Q28Q2uf1Q38Q39Q3:Q3;Q3<p+01[Q3=Q3>Q3?Q3@Q31Q32Q15p+01[O1f>O2f=O2S4BQ3AQ1:O1O2Q45f5O1O2Q1kQ1:Q46f5O1O2O2S4CQ47Q1sQ1qQ4BO1O1Q1:Q4;f5O1O3O2O2fjO2Q44f5O1O2S4DQ3CO2O1Q3Dp+01\Q3EQ3<Q4DQ32Q15Q4DO1Q1:O2O2Q1WO2O2n0100000020101O2i2R3Er1pB112Rf1Q11Q28Q35Q36Q44f3O1Q1:O2O1S4Eg031GS4FO3Q3vQ12Q16Q12Q18Q19Q1kQ1lQ1mQ1afjO1O2Q1cfjO1O2S4GQ1kQ1lQ1mQ1aQ1bp+01[O1O1S4HO2Q1cQ1bp+01[O1O1S4IO2S4JO2Q18Q19Q1kQ1kQ1lQ1DQ1KQ1EQ1XO1O1O1S4KQ4GO2Q1:O2g031gS4LQ1ep+01[O1O1S4MO2Q1kQ1kQ1lQ4KQ4JO2Q12Q17f0Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1}Q1~Q15p+01[O1O1S4NO1S4OQ4OQ4OQ4OQ1DQ1FO1Q1:Q1:Q1:Q1:Q1:Q1:n01122000P0000000000000000000000000000000000000000000000000000000000000000O2Q4MO2O2Q18Q11Q17Q1kQ4MQ1dQ1ep+01[O1O1S4PO2S4QQ4QO3Q18Q19Q4MQ4MO2Q18Q19Q1:Q1afjO1O2Q18Q19Q1:Q1cfjO1O2Q18Q19Q1:Q4OO2g033CS4Rg034US4SQ3=Q4CQ47Q1sQ1qQ15p+01[O1O1O1Q1:Q4;f5O1O3O2g0364S4TO2S4UO1O2O2O2O2O2O2O2i2S1mpB012Sg037QS4VQ19Q1kQ1lQ1mQ1afiO1O2Q1cfiO1O2S4WQ1kQ1lQ1mQ1aQ1bp+01ZO1O1O2Q1cQ1bp+01ZO1O1O2S4XO2S4YQ18Q19Q1kQ1kQ1lQ4KQ4WO2Q1:O2Q4LQ1ep+01ZO1O1S4ZO2Q1kQ1kQ1lQ4KQ4XO2S4[Q1:O2Q4ZO2O2S4\Q18Q11Q17Q1kQ4ZQ1dQ1ep+01ZO1O1O2S4]Q4]O3S4^Q18Q19Q4ZQ4ZO2S4_Q18Q19Q1:Q1afiO1O2S4`Q18Q19Q1:Q1cfiO1O2S4aQ18Q19Q1:Q1}Q1~Q15p+01ZO1O1O1S4bO2S4cQ4RQ4SQ3=Q3>Q3?Q3@Q31Q32Q15p+01ZO1f=O2f<O2S4dQ3AQ1:O1O2Q45f4O1O2Q1kQ1:Q46f4O1O2O2S4eQ47Q1sQ1qQ15p+01ZO1O1O1Q1:Q4;f4O1O3O2Q4TO2S4fO1S4gO2S4hO2S4iO2S4jO2S4kO2S4lO2S4mQ17Q17Q17Q17g037lS4ng038LS4oO1g0398S4pQ4oO1g039XS4qQ17Q4qQ17g03:6S4rQ17f4O2S4sf2g03:TS4tQ17O1O4S4uf1Q4rQ17f3O2S4vO4g03;2S4wQ17O1g03;PS4xg03<4S4yQ17O1g03<_S4zg03=>S4{Q4{g03=^S4|g03>>S4}Q4yQ17O1Q4zQ4{Q4{Q4|g03>bS4~Q17g03?MS50Q17g03@0S51Q17g03@SS52Q17Q1mO2S53g03A6S54Q17Q1FO2S55O3Q54Q17Q1KQ1FO1O2S56O3S57g03AYS58Q50Q17Q51Q17Q53Q54Q17Q1EQ1FO1O2S59O3Q54Q17Q1LO2S5:O3O4g03B@S5;O7S5<Q4<Q4{O1Q5<O8g03B`Q4yQ17O1Q4|O2S5=g03CBf0f2Q2sQ28Q4FO2Q11Q28g03D4f0f2O2Q4FO3dg03D`Q17Q1:f1O3O4S5>i2T4__ffpB212Ti2U8__varmappB212Ui2V5__witpB212Vi2W4__x1pB012Wi2X4__x2pB012Xi2Y4__x3pB012Yi2Z4__x4pB012ZS5?Q17Q17Q17Q17Q19Q1kQ1lQ1mf0O2f1O2S5@Q1kQ1lQ1mf2O2f3O2O2Q19Q1kQ1lQ1mf1O2f2O2Q1kQ1lQ1mf3O2f4O2S5AO2pB1000pB112WpB112XpB112YpB112ZS5Bf0Q4IQ4HQ1cfjO1Q1afjO1fXO5i2[7__arithpB212[Q4VQ4\Q4lQ17Q17Q17Q17Q17g03E?Q4og03E_g03FKS5CQ17Q2<O2S5Dg03G4g03G`Q17Q5DQ5CQ17Q2=O2O3g03HIO2O2Q4nQ4oO1O3Q4pQ4oO1Q4qQ17Q4uf1Q4qQ17Q4rQ17f5O2f3Q4tQ17O1O4O4Q4wQ17O1Q4xQ4yQ17O1Q4zQ4{Q4{Q4|Q4}Q4yQ17O1Q4zQ4{Q4{Q4|Q4~Q17Q57Q58Q50Q17Q51Q17Q53Q5:O3Q54Q17Q1EQ1KQ1FO1O1S5EO2S5FO3S5GO4Q5;O7Q4<Q4{O1Q4xQ4yQ17O1Q4zQ4{Q4{Q4|Q4}Q4yQ17O1Q4zQ4{Q4{Q4|Q4~Q17Q52Q17Q1:O2S5HQ58Q5FO4Q5;O7S5IQ4<Q4{O1Q4xQ4yQ17O1Q4zQ4{Q4{Q4|Q4}Q4yQ17O1Q4zQ4{Q4{Q4|Q4~Q17Q5HQ58Q5:O4Q5;O7S5JQ4<Q4{O1Q4}Q4yQ17O1Q4zQ4{Q4{Q4|Q4~Q17Q50Q17Q50Q17Q51Q17Q52Q17Q4KO2S5KQ57O3Q5HO3Q59O3Q58Q50Q17Q50Q17Q51Q17Q5KQ5GO3Q5HO3Q59O3O4Q5;O7O8O8O8Q5=Q5>pB212TpB212UpB212VpB012WpB012XpB012YpB012Zi2\4__x5pB012\S5LQ17Q17Q17Q17Q17Q19Q5@Q5AO2Q3NQ3NQ19Q1kQ1kQ1lQ4KQ5AO2Q1:O2f5O2Q1kQ1kQ1lQ4KQ1kQ1lQ1mf6O2f7O2O2Q1:O2f5O2O2pB1000pB1000pB1000pB112WpB112XpB112YpB112ZpB112\S5Mf0Q4IQ4HQ4MQ1cfjO1Q1afjO1f`p+01Lp+01PO8pB212[Q4VQ4^Q4kQ17Q17Q4nQ4oO1Q4pQ4oO1Q4qQ17Q4rQ17f2O2S5Nf1Q4tQ17O1O4S5OQ4wQ17O1Q4}Q4yQ17O1Q4zQ4{Q4{Q4|Q4~Q17Q50Q17Q55Q56O3S5Pg03I5Q5PO4Q5;O7Q5=Q5>pB212TpB212UpB212VpB012WpB012XS5QQ17Q17Q11Q17Q1kf0f1O2S5RQ5RO3pB112WpB112XS5Sf0Q4PQ4MO2pB212[Q4VQ4_Q4jQ17Q4nQ4oO1Q4pQ4oO1Q4rQ17f1O2S5TQ4wQ17O1Q4}Q4yQ17O1Q4zQ4{Q4{Q4|Q4~Q17Q55Q58Q55O4Q5;O7Q5=Q5>pB212TpB212UpB212VpB012WS5UQ17Q19f0f0O2pB112WS5Vf0Q4MO1pB212[Q4VQ4`Q4iQ17Q4nQ4oO1Q4pQ4oO1Q5TQ4wQ17O1Q4xQ4yQ17O1Q4zQ4{Q4{Q4|Q4}Q4yQ17O1Q4zQ4{Q4{Q4|Q4~Q17Q5HQ58Q55O4Q5;O7S5WQ4<Q4{O1Q5WO8Q5=Q5>pB212TpB212UpB212VpB012WS5XQ17Q1;Q19Q1:f1O2S5YpB1000pB112WS5Zf0Q1afjO1fTO2pB212[Q4VQ4aQ4hQ5XQ5Zf0Q1cfjO1fPO2pB212[Q4VQ4cQ4gQ5XQ5Zf0Q4Of}O2pB212[Q4VQ11Q12Q4TQ2iO3S5[Q18Q19Q1:g03I\S5\Q4NO1S5]O2Q19g03K:S5^Q1kQ4Og03KWS5_Q1DQ1FO1Q5]O2O2Q1DQ1FO1O2Q4KO2O2pB1000Q23Q11Q12Q4TQ2jO3S5`Q23Q11Q12Q4TQ2kO3S5aQ11Q12Q4TQ2lO3S5bO2S5cO2S5dQ19Q4OQ4KO2pB1000Q5[g03L7S5eQ12Q4TQ12Q12p-0f0g03LSS5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ2JQ5fQ5fn0112S000P0000000000000000000000000000000000000000000000000000000000000000i2]1epB012]S5gg03M0S5hQ2if0O6Q5fg03MLS5iQ18Q19Q1:Q5\Q1~Q15p+01\O1O1S5jO1S5kO2Q19Q5^Q1kQ1}Q5jO1S5lQ5_Q1DQ1FO1Q5kO2O2Q1DQ1FO1O2Q4KO2O2f0O2i2^1HpB212^i2_3HXvpB012_Q5dQ23Q5`Q5cQ19Q5lQ4KO2f0Q5`Q11g03MkS5mg03NQS5nQ1}Q1~Q15p+01]O1O1O1S5oQ4KO2g03O2S5pO3Q5eQ12Q4TQ5gQ5hQ2jf1O6Q5fQ5iQ5ff0O2S5qi2`2H0pB212`pB012^Q19Q5oQ4KO2epB012_f0O1Q5cQ23Q5aQ5bQ19Q1}Q1~Q15p+01^O1O1O1Q4KO2f0Q5aQ11Q5mQ5nQ1}Q1~Q15p+01_O1O1O1S5rQ4KO2Q5pO3S5sQ5eQ12Q4TQ5gQ5hQ2kf1O6Q5fQ5qpB212`pB012^Q19Q5rQ4KO2S5tepB012_f0O1Q5bQ5sQ5eQ12Q4TQ5gQ5hQ2lf1O6Q5fQ5qpB212`pB012^Q5tepB012_f0O1n200100000021100011000pB012^f0O1n200100000021100011000pB012^O4Q18Q11Q12Q13Q14Q4fO1O1S5uQ2iO3Q18Q19Q1:Q5\Q1~Q4UO1S5vO1S5wO2Q19Q5^Q1kQ1}Q5vO1S5xQ5_Q1DQ1FO1Q5wO2O2Q1DQ1FO1O2Q4KO2O2pB1000Q23Q11Q12Q5uQ2jO3Q23Q11Q12Q5uQ2kO3Q11Q12Q5uQ2lO3O2O2Q19Q5xQ4KO2pB1000O2eQ4geO4O4O4O4O4O4O4Q18Q4YQ4mO2eQ13Q14Q15p+01ZO1O1O1S5yp+01WO6Q18Q19Q1kQ1lQ1mQ1aQ1bQ39Q3:Q3;Q3<p+01ZQ3=Q4eQ47Q1sQ1qQ4dO1O1Q1:Q4;f4O1O3O2O2fiO2Q44f4O1O2Q3CO2S5zO1S5{O1S5|O2Q1cQ5{O1S5}O2S5~Q4XO2Q18Q19Q1kQ1kQ1lQ4KQ5~O2Q12Q17Q13Q14Q15Q5zO1S60O1O1Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1}Q1~Q60O1O1S61Q61Q61Q61Q1DQ1FO1Q1:Q1:Q1:Q1:Q1:Q1:n01122000P0000000000000000000000000000000000000000000101010100000000000000O2Q4LQ1eQ5zO1S62O1S63O2Q1kQ1kQ4[Q12Q17Q5yQ1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q4bQ4bQ4bQ4bQ1DQ1FO1Q1:Q1:Q1:Q1:Q1:Q1:n01122000P0000000000000000000000000000000000000000000000000000000000000000O2Q4ZO2O2Q18Q11Q17Q1kQ63Q1dQ62O1O2Q4]O3Q18Q19Q4ZQ63O2Q18Q19Q1:Q5|O2Q18Q19Q1:Q5}O2Q18Q19Q1:Q61O2Q4RQ60O1O2O2O2O2O2O2O2eg03OXS64p+01ZQ5zO2eQ1fp+01ZQ38Q5zO1O2epB012RQ11Q28Q4EQ2:O3Q28Q18Q11Q28Q35f0O1Q2:O3Q11Q28f1Q4FO3pB1000S65Q11Q28f0Q4FO3Q11Q28Q35f1O1Q2:O3S66pB1000Q66Q11Q28f2Q4FO3pB1000g03Pef0O1f1n2001000000120000000pB012BQ28Q65pB112Bf0Q36Q44f5O1Q1:O2S67f1O2Q11Q28Q67Q4FO3Q17Q17Q18Q11Q28Q36f1f0O2Q4FO3Q11Q17f2f1O3pB1000S68Q11Q17f1f0O3Q11Q28Q36f2f1O2Q4FO3S69pB1000Q69Q11Q17f3f2O3pB1000g03QGf1f0O2f1n2001000000120000000pB012Si2a1npB012aQ17Q17Q68pB112SpB112af0Q44f7O1Q1:f1O3Q11Q17Q44f7O1Q1:O3Q18Q19Q1=Q1>Q15p+01^O1O1O1foO2Q17Q18Q1;Q1<f0fpO2O2Q18Q19Q1:fpQ1Bf1O1O1S6:O2Q19Q6:Q1HO2O2pB1000pB1120Q1fp+01_Q3Dp+01`Q3EQ3<Q3:Q3;Q3<p+01_Q3=Q3>Q3?Q3@Q31Q32Q15p+01_O1fBO2fAO2S6;Q3AQ1:O1O2Q45f9O1O2Q1kQ1:Q46f9O1O2O2Q47Q1sQ1qQ6;O1O1Q1:Q4;f9O1O3O2O2fnO2Q44f9O1O2S6<Q32Q15Q6<O1Q1:O2O2Q1WO2O2O2fhQ19Q1=Q1>Q15p+01`O1O1O1fqO2Q17Q18Q1;Q1<f0fsO2O2Q18Q19Q1:fsQ1Bf1O1O1S6=O2Q19Q6=Q1HO2O2pB1000pB1120Q17Q3|g03QgQ2?fuftf2g03SKQ19Q5^Q34fuO2S6>Q1Dg03T6Q2>O1S6?O1S6@O2Q19Q6>Q1kQ1DQ1NO1S6AQ1DQ1FO1O2S6BO2g03T_Q17Q17Q19Q17f0pB0122Q19Q17Q17g03UDQ19f1f0O2O1i2b1ypB012bpB0122Q6>Q6>Q2sQ17Q6>O2Q6@Q6Bg03UbS6Cg03VGS6DQ17Q17Q17Q1DQ1DQ17f0pB0122Q17f0pB0122Q6DQ2sQ17Q1Df0O1O2pB0122Q6?Q6BQ6Cg03VlQ6DQ17Q17g03WKg03X2S6EQ1DQ17Q1kf0Q1DQ1FO1O2pB0122g03XRQ2>Q6AQ2sQ17Q6AO2O<O<O<Q17Q4nQ4oO1Q4pQ4oO1Q5TQ4wQ17O1Q4xQ4yQ17O1Q4zQ4{Q4{Q4|Q5WQ4<Q4{O1Q4}Q4yQ17O1Q4zQ4{Q4{Q4|Q4~Q17g03Y:Q17Q52Q17Q34O2S6FQ55O3Q58Q50Q17Q52Q17Q6AO2Q52Q17Q1DQ1FO1O2S6GO3O4Q5;O7O8Q5=Q5>pB212TpB212UpB212VpB012WQ17Q1;Q19Q5^Q34f1O2Q6BO2pB1000pB112Wf0fvfpO2pB212[O4Q19Q6>Q6EQ2?O1O2ef1f0O7Q18Q19Q1:Q3uQ17Q2wQ2xQ2?fuftO3Q1Bf1O1O4S6HO2Q19Q6HQ1HO2O2Q3vQ3qQ2xQ2?fvfuO3Q3qQ18Q19Q1:Q3uQ17Q2wf0Q1Bf3O1O4S6IO2Q19Q6IQ1HO2O2pB012>f0Q3tQ17Q2wfHfGO4S6JfFO6Q18Q19Q1:Q3uQ17Q2wQ6JQ1Bf2O1O4S6KO2Q19Q6KQ1HO2O2f0i2c3HZ7pB212cpB212ci2d4Hh19pB012dpB0120Q17Q3|Q18Q19Q1:fFQ1Bf1O1O1S6LO2Q19Q6LQ1HO2O2pB1000pB1120Q11Q17Q33Q33O3S6MQ17Q3|g03Y]f1f0O2g03[FS6NQ17Q17Q18Q3|Q11Q17Q1Bf0O1f2O3O2pB0120O2Q6NQ17Q17Q18Q3|Q11Q17Q1Bf0O1f3O3O2pB0120Q19fJf3O1Q1HO2f0Q17Q18Q3|Q11Q17Q1Bf0O1f5O3O2Q18Q18Q5YQ1<f1Q34O2O2Q11Q17Q1Bf1O1f6O3Q19fNf7O1Q1HO2f0Q18Q3{Q1<f3Q34O2O2Q11Q17Q1Bf4O1f9O3Q5eQ17Q1Bf5O1Q17Q19fRf0O1Q1HO2pB012Og03[`S6OQ19Q1:fQQ1Bf5O1O1S6PO2Q19Q6PQ1HO2f<f5f1O2O3f:f0O6i2e1EpB012epB012df1f0O2n2001000000121000000pB012^pB0120f1f0O2n2001000000121122000pB212]i2f2HipB012fpB012OpB012NQ6MQ17Q3|Q19fHf1O1Q1HO2pB1000pB112OpB1000Q4VQ1<Q1:Q34O2S6QQ18Q17Q3|Q18Q19Q1:fHf1O1O2Q19fHf1O1g03\;S6RO2O2pB1000pB112OS6SQ18Q18Q19Q1DQ1FO1Q1HO2S6TQ19Q1HQ6RO2O2S6UQ23Q18Q6MQ19Q34Q34O2S6VO2S6WQ23Q18Q11Q17Q33g03]ZO3Q19Q34Q1OO2O2Q18Q11Q17Q33g03_9O3Q19Q34Q1TO2O2O2S6XO2S6YO2S6ZO2Q4nQ4oO1Q4pQ4oO1Q4tQ17O1Q4wQ17O1Q4}Q4yQ17O1Q4zQ4{Q4{Q4|Q4~Q17Q5Hg03`YS6[Q6FO4Q5;O7Q5=Q5>pB212TpB212UpB212VQ6Qf0pB212[Q4VQ6SQ6ZQ17Q3|fFf1O1pB012NpB012OQ4VQ6UQ6YQ4nQ4oO1Q4pQ4oO1Q4tQ17O1Q4wQ17O1g03a@S6\Q4yQ17O1Q4zQ4{Q4{Q4|Q4}Q4yQ17O1Q4zQ4{Q4{Q4|Q4~Q17Q6GQ58Q52Q17Q1HO2S6]O4Q5;O7Q4}Q4yQ17O1Q4zQ4{Q4{Q4|Q4~Q17Q6]Q58Q52Q17Q1DQ1_O1S6^O2O4Q5;O7O7Q5=Q5>pB212TpB212UpB212VQ18Q6TQ19Q1HQ6^O2O2f0pB212[S6_Q6UeQ1UQ6WQ6XQ4VQ6MQ6VQ2sQ17Q33O2S6`Q4nQ4oO1Q4pQ4oO1Q4tQ17O1Q4wQ17O1Q4}Q4yQ17O1Q4zQ4{Q4{Q4|Q4~Q17Q6FQ58Q6FO4Q5;O7Q5=Q5>pB212TpB212UpB212VQ6Vf0pB212[O4O3S6aO4O4O4g03adQ33fFQ34Q1HO4g03cAS6bp,4HdynQ33fGQ34Q1HQ1sQ1qQ15p+01eO1O1O1S6cQ1:f?p+01Of0f1Q3UQ2zQ41O1Q43Q41f?O2Q3~Q33fGQ34Q1HQ17Q1sQ1qQ31Q32Q15p+01fO1fIO2fHO2S6dO1S6eQ40O2pB012OO5f>O4O<Q1rQ47Q6cQ1:Q4;f?O1O3O1g03ddp+01fQ3EQ3<Q3:Q3;Q3<p+01fQ3=Q3>Q3?Q3@Q6dQ3AQ1:O1O2Q45f@O1O2Q1kQ1:Q46f@O1O2S6fO2Q47Q1sQ6eO1S6gQ1:Q4;f@O1O3O2O2fuO2Q44f@O1O2S6hQ32Q15Q6hO1Q1:O2O2Q1WO2S6ip+01eQ10p+01fO1eQ10p+01fO1efWQ11Q2wQ2PfuO1Q2PQ1bp+01fO1O1S6jO3eQ11Q2wQ2PQ1bQ6iO1S6kO1Q6jO3ef_Q19Q1:Q1afuO1O2eQ19Q1:Q1aQ6kO1S6lO2efSQ19Q1:Q1jfuO1O2eQ19Q1:Q1jQ6kO1S6mO2efNQ19Q1:Q1cfuO1O2eQ19Q1:Q1cQ6kO1S6nO2efOQ19Q1cfuO1Q1iO2eQ19Q6nQ1iO2efkQ19Q1kQ1lQ1mQ1afuO1O2Q1cfuO1O2Q1kQ1lQ1mQ1aQ1bp+01fO1O1O2Q1cQ1bp+01fO1O1O2S6oO2eQ19Q1kQ1lQ1mQ6lO2Q6nO2Q6oO2ep+01VQ19Q1:Q1dQ1ep+01fO1O1S6pO2eQ19Q1:Q1dQ1eQ6iO1O1S6qO2eg03fLS6rQ17Q19g03g:Q17Q19g03goO3S6sQ6pO4Q19Q6pQ6pO2eQ19Q6qQ6pO2ep+01QQ11Q17Q1pg03hTS6tg03j1S6uQ6tQ6uQ6tQ6uQ6tQ3AQ1:O1g03kQS6vQ1qQ15p+01fO1O1S6wO1g03m2S6xQ6wO1g03nRS6yQ6wO1g0403S6zQ6wO1Q1sQ6wO1S6{Q1pQ6wO1O7S6|O1Q6vQ6|O1Q45f@O1Q6yQ6|O1Q6zQ6|O1Q1sQ6|O1Q1pQ6|O1O7S6}O1Q6vQ6}O1Q6xQ6}O1Q6yQ6}O1Q6fQ1sQ6}O1Q1pQ6}O1O7S6~O1Q6vQ6~O1Q6xQ6~O1Q6yQ6~O1Q6zQ6~O1Q47Q6{Q1:Q4;f@O1O3Q1pQ6~O1O7S70O1Q1DQ1FO1O3eQ11Q17Q1pQ1qQ15Q6iO1S71O1S72O1Q1DQ1FO1O3ef0Q1rQ1sQ70O1S73O1eQ1rQ1sQ72O1S74O1eQ2sQ2wg041PS75Q1vQ15p+01fO1O1S76O1S77O2Q11Q2wQ77Q77O3eQ11Q2wQ75Q1vQ71O1S78O1Q77O3eQ2sQ17Q1uQ76O1S79O2Q11Q17Q79Q79O3eQ11Q17Q1uQ78O1Q79O3eQ2sQ17Q1zQ76O1S7:O2Q11Q17Q7:Q7:O3eQ11Q17Q1zQ78O1Q7:O3eQ2sQ17Q1yQ76O1S7;O2Q11Q17Q7;Q7;O3eQ11Q17Q1yQ78O1Q7;O3efFQ1tQ1@g042lS7<Q2@Q7<Q2@Q7<Q2@Q1>Q15p+01fO1O1S7=O1S7>Q1IQ7=O1Q1PQ7=O1fIQ1@Q7=O1S7?g044IS7@Q7=O1O6S7AO1Q1IQ7AO1Q1PQ7AO1Q1=Q7AO1fHQ7@Q7AO1O6S7BO1Q1IQ7BO1Q1PQ7BO1Q1:Q1@Q7BO1Q7@Q7BO1O6S7CO1O1eQ1tQ1@Q1>Q71O1S7DO1O1eQ6rQ17Q19Q6sQ1:O4Q19Q1:Q1=Q7CO1O2eQ19Q1:Q1=Q7DO1O2ep+01MQ19Q1:Q1IQ7CO1O2eQ19Q1:Q1IQ7DO1O2ep+01LQ19Q1:Q1PQ7CO1O2eQ19Q1:Q1PQ7DO1O2ep+01IQ19Q1:Q1}Q1~Q15p+01fO1O1O1O2eQ19Q1:Q1}Q1~Q71O1O1O2ep+01HQ17Q18Q19Q1:Q20Q1ep+01gO1f0O2S7EO2Q1<Q7EQ22O2O2pB1121eQ17Q18Q19Q1:Q20Q1eQ3EQ3<Q3:Q3;Q3<p+01gQ3=Q3>Q3?Q3@Q31Q32Q15p+01gO1fJO2fIO2S7FQ3AQ1:O1O2Q45fAO1O2Q1kQ1:Q46fAO1O2S7GO2S7HQ47Q1sQ1qQ7FO1S7IO1Q1:Q4;fAO1O3O2O2fvO2Q44fAO1O2S7JQ32Q15Q7JO1Q1:O2O2Q1WO2S7KO1S7Lf0O2S7MO2Q1<Q7MQ22O2O2pB1121ep+01FQ19Q6pQ26p+01fO1O2eQ19Q6qQ26Q6iO1S7NO2ep+01EQ19Q26p+01fO1Q1oO2eQ19Q7NQ1oO2eQ2sQ17g045fS7Op+01fO1O2Q11Q17Q7Op+01fO1Q7Op+01fO1O3eQ11Q17Q7OQ6iO1Q7Op+01fO1O3eg047Afug048_Q2?Q7>Q1=Q7=O1Q7?Q1bp+01fO1O5Q17Q18Q19Q1:Q2PQ1bp+01gO1f0O2S7PO2Q1<Q7PQ22O2O2pB1121g04:@S7QQ1bp+01gO1O1Q7Qg04;^S7RQ2FQ2?Q2@Q1>Q15p+01hO1O1S7SO1Q1=Q7SO1Q1@Q7SO1Q1bp+01hO1O5O1O1pB1000pB1000Q3vQ2EQ2FQ2?Q2@Q1>Q15p+01gO1O1S7TO1S7UQ1=Q7TO1Q1@Q7TO1S7VQ1bp+01gO1O5Q2EQ17Q18Q19Q1:Q2PQ1bp+01iO1f0O2S7WO2Q1<Q7WQ22O2O2S7XpB1121Q7QQ1bp+01iO1O1Q7QQ7Rf2O1O1pB1000pB1000i2g1lpB012gf0Q3IfxfwfvO3fuO6Q17Q18Q19Q1:Q2PQ1bp+01hO1f0O2S7YO2Q1<Q7YQ22O2O2pB1121Q7QQ1bp+01hO1O1Q7QQ7RQ3IfzfyfxO3O1O1pB1000pB1000f0Q17Q2Rp+01ip+01hf0O3Q7XepB0121g04=<p+01hp+01gO2O2i2h1TpB212hpB212hQ7QfuO1eO2Q1<Q1jfuO1g04>_S7ZQ1DQ1KQ1FO1O1S7[Q1cfuO1O2O2eQ1<Q6mQ7ZQ7[Q6nO2O2eg04?<Q6{Q1:Q4;f@O1p+01Dg04@jQ33fHQ34Q1HQ17Q1sQ7IQ40O2pB012OS7\f@f1g04B[Q6gQ1:p+01DO3Q3UQ2zQ41O1Q43Q41f@O2Q3~Q33fHQ34Q1HQ7\O5f?O4O9O5Q27Q73O1eQ27Q74O1eQ2sQ28Q29Q76O1S7]O2Q11Q28Q7]Q7]O3eQ11Q28Q29Q78O1Q7]O3eOMQ10Q6iO1g04DFp+01gQ7KQ3Dp+01hQ7KO2Q3vQ12Q16Q12Q18Q19Q1kQ1lQ1mQ1afwO1O2Q1cfwO1O2S7^Q1kQ1lQ1mQ1aQ1bp+01hO1O1S7_O2Q1cQ1bp+01hO1O1S7`O2S7aO2Q18Q19Q1kQ1kQ1lQ4KQ7^O2Q1:O2Q4LQ1ep+01hO1O1S7bO2Q1kQ1kQ1lQ4KQ7aO2Q12Q17f0Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1}Q1~Q15p+01hO1O1S7cO1S7dQ7dQ7dQ7dQ1DQ1FO1Q1:Q1:Q1:Q1:Q1:Q1:n01122000P0000000000000000000000000000000000000000000000000000000000000000O2Q7bO2O2Q18Q11Q17Q1kQ7bQ1dQ1ep+01hO1O1S7eO2S7fQ7fO3Q18Q19Q7bQ7bO2Q18Q19Q1:Q1afwO1O2Q18Q19Q1:Q1cfwO1O2Q18Q19Q1:Q7dO2Q4RQ4SQ32Q3=Q3>Q3?Q3@Q31Q32Q15p+01hO1fKO2fJO2S7gQ3AQ1:O1O2Q45fBO1O2Q1kQ1:Q46fBO1O2S7hO2S7iQ47Q1sQ1qQ15p+01hO1O1S7jO1S7kQ1:Q4;fBO1O3S7lO2Q1:O2Q1WO2S7mO1O2O2O2O2O2O2O2pB012SQ4VQ19Q1kQ1lQ1mQ1afvO1O2Q1cfvO1O2S7nQ1kQ1lQ1mQ1aQ1bp+01gO1O1O2Q1cQ1bp+01gO1O1O2S7oO2S7pQ18Q19Q1kQ1kQ1lQ4KQ7nO2Q1:O2Q4LQ1ep+01gO1O1S7qO2Q1kQ1kQ1lQ4KQ7oO2S7rQ1:O2Q7qO2O2S7sQ18Q11Q17Q1kQ7qQ1dQ1ep+01gO1O1O2S7tQ7tO3S7uQ18Q19Q7qQ7qO2S7vQ18Q19Q1:Q1afvO1O2S7wQ18Q19Q1:Q1cfvO1O2S7xQ18Q19Q1:Q1}Q1~Q15p+01gO1O1O1S7yO2S7zQ4RQ4SQ32Q3=Q7HQ47Q1sQ1qQ15p+01gO1O1S7{O1S7|Q1:Q4;fAO1O3S7}O2Q1:O2Q1WO2S7~O1S80O2S81O2S82O2S83O2S84O2S85O2S86Q5?Q5Bf0Q7`Q7_Q1cfwO1Q1afwO1feO5pB212[Q4VQ7sQ85Q5LQ5Mf0Q7`Q7_Q7bQ1cfwO1Q1afwO1fmp+01Yp+01]O8pB212[Q4VQ7uQ84Q5QQ5Sf0Q7eQ7bO2pB212[Q4VQ7vQ83Q5UQ5Vf0Q7bO1pB212[Q4VQ7wQ82Q5XQ5Zf0Q1afwO1faO2pB212[Q4VQ7xQ81Q5XQ5Zf0Q1cfwO1f]O2pB212[Q4VQ7zQ80Q5XQ5Zf0Q7dp+01KO2pB212[Q4VQ11Q12Q1WQ2iO3S87Q18Q19Q1:Q5\Q7cO1S88O2Q19Q5^Q1kQ7dQ5_Q1DQ1FO1Q88O2O2Q1DQ1FO1O2Q4KO2O2pB1000Q23Q11Q12Q1WQ2jO3S89Q23Q11Q12Q1WQ2kO3S8:Q11Q12Q1WQ2lO3S8;O2S8<O2S8=Q19Q7dQ4KO2pB1000Q87Q5eQ12Q1WQ12Q12p-0f0Q5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ2JQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fn0112S000P0000000000000000000000000000000000000000000000000000000000000000pB012]S8>Q5hQ2if0O6Q5fQ5iQ18Q19Q1:Q5\Q1~Q15p+01iO1O1S8?O1S8@O2Q19Q5^Q1kQ1}Q8?O1S8AQ5_Q1DQ1FO1Q8@O2O2Q1DQ1FO1O2Q4KO2O2f0O2pB212^pB012_Q8=Q23Q89Q8<Q19Q8AQ4KO2f0Q89Q11Q5mQ5nQ1}Q1~Q15p+01jO1O1O1S8BQ4KO2Q5pO3Q5eQ12Q1WQ8>Q5hQ2jf1O6Q5fQ5qpB212`pB012^Q19Q8BQ4KO2epB012_f0O1Q8<Q23Q8:Q8;Q19Q1}Q1~Q15p+01kO1O1O1Q4KO2f0Q8:Q11Q5mQ5nQ1}Q1~Q15p+01lO1O1O1S8CQ4KO2Q5pO3S8DQ5eQ12Q1WQ8>Q5hQ2kf1O6Q5fQ5qpB212`pB012^Q19Q8CQ4KO2S8EepB012_f0O1Q8;Q8DQ5eQ12Q1WQ8>Q5hQ2lf1O6Q5fQ5qpB212`pB012^Q8EepB012_f0O1n200100000021100011000pB012^f0O1n200100000021100011000pB012^O4Q18Q11Q12Q13Q14Q7~O1O1S8FQ2iO3Q18Q19Q1:Q5\Q1~Q7mO1S8GO1S8HO2Q19Q5^Q1kQ1}Q8GO1S8IQ5_Q1DQ1FO1Q8HO2O2Q1DQ1FO1O2Q4KO2O2pB1000Q23Q11Q12Q8FQ2jO3Q23Q11Q12Q8FQ2kO3Q11Q12Q8FQ2lO3O2O2Q19Q8IQ4KO2pB1000O2eQ80eO4O4O4O4O4O4O4Q18Q7pQ86O2eQ13Q14Q15p+01gO1O1O1S8Jp+01dO6Q18Q19Q1kQ1lQ1mQ1aQ1bQ7KO1S8KO1S8LO2Q1cQ8KO1S8MO2S8NQ7oO2Q18Q19Q1kQ1kQ1lQ4KQ8NO2Q12Q17Q13Q14Q15Q7KO1S8OO1O1S8PQ1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1}Q1~Q8OO1O1S8QQ8QQ8QQ8QQ1DQ1FO1Q1:Q1:Q1:Q1:Q1:Q1:n01122000P0000000000000000000000000000000000000000000101010100000000000000O2Q4LQ7LO1S8RO2Q1kQ1kQ7rQ12Q17Q8JQ1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q7yQ7yQ7yQ7yQ1DQ1FO1Q1:Q1:Q1:Q1:Q1:Q1:n01122000P0000000000000000000000000000000000000000000000000000000000000000O2Q7qO2O2Q18Q11Q17Q1kQ8RQ1dQ7LO1O2Q7tO3Q18Q19Q7qQ8RO2Q18Q19Q1:Q8LO2Q18Q19Q1:Q8MO2Q18Q19Q1:Q8QO2Q4RQ8OO1O2O2O2O2O2O2O2eQ64p+01gQ7KO2eg04E]p+01hQ7Kf0g04G<Q7KQ2sQ12Q1WO2S8SQ11Q12Q1VQ7KO1Q1WO3eQ17Q4nQ4oO1Q4pQ4oO1Q5TQ4wQ17O1Q4xQ4yQ17O1Q4zQ4{Q4{Q4|Q6\Q4yQ17O1Q4zQ4{Q4{Q4|Q4}Q4yQ17O1Q4zQ4{Q4{Q4|Q4~Q17Q5HQ6[Q55O4Q5;O7S8TQ4}Q4yQ17O1Q4zQ4{Q4{Q4|Q4~Q17Q55Q58Q52Q17Q1OO2O4Q5;O7O7S8UQ4<Q4{O1Q8UO8Q5=Q5>pB212TpB212UpB212VpB012WQ17Q18Q1<Q1:f0O2S8VQ19f0Q1OO2O2Q18Q1<Q1:f1O2S8WQ19f1Q1OO2O2pB1000pB112Wf0Q1IQ7SO1S8Xp+01cO2pB212[Q18Q1<Q1:Q1IQ7<Q2@Q7<Q2@Q7<Q7UQ1IQ7TO1Q1PQ7TO1fJQ7VQ7@Q7TO1O6S8YO1Q1IQ8YO1Q1PQ8YO1Q1=Q8YO1fIQ7@Q8YO1O6S8ZO1Q1IQ8ZO1Q1PQ8ZO1Q1:Q1@Q8ZO1Q7@Q8ZO1O6S8[O1S8\O2Q19Q8\Q1OO2O2eQ18Q1<Q1:Q1IQ1>Q8OO1S8]O1S8^O2Q19Q8^Q1OO2O2eS8_Q17Q4nQ4oO1Q4pQ4oO1Q5TQ4wQ17O1Q4xQ4yQ17O1Q4zQ4{Q4{Q4|Q6\Q4yQ17O1Q4zQ4{Q4{Q4|Q8TQ4}Q4yQ17O1Q4zQ4{Q4{Q4|Q4~Q17Q55Q58Q52Q17Q1TO2O4Q5;O7O7S8`Q4<Q4{O1Q8`O8Q5=Q5>pB212TpB212UpB212VpB012WQ17Q18Q8VQ19f0Q1TO2O2Q18Q8WQ19f1Q1TO2O2pB1000pB112Wf0Q1PQ7SO1S8ap+01bO2pB212[Q18Q1<Q1:Q1PQ8[O1S8bO2Q19Q8bQ1TO2O2eQ18Q1<Q1:Q1PQ8]O1S8cO2Q19Q8cQ1TO2O2eS8dp-0p-0Q17Q17Q4nQ4oO1Q4pQ4oO1Q5OQ4wQ17O1Q4xQ4yQ17O1Q4zQ4{Q4{Q4|Q6\Q4yQ17O1Q4zQ4{Q4{Q4|Q6\Q4yQ17O1Q4zQ4{Q4{Q4|Q4}Q4yQ17O1Q4zQ4{Q4{Q4|Q4~Q17Q52Q17Q1ZO2Q58Q55O4Q5;O7Q4}Q4yQ17O1Q4zQ4{Q4{Q4|Q4~Q17Q55Q58Q52Q17Q1]O2O4Q5;O7O7S8eQ6\Q4yQ17O1Q4zQ4{Q4{Q4|g04HgS8fQ4yQ17O1Q4zQ4{Q4{Q4|f4O6Q4}Q4yQ17O1Q4zQ4{Q4{Q4|Q4~Q17Q56Q58Q52Q17Q1`O2O4Q5;O7S8gO7O7Q4<Q4{O1Q4xQ4yQ17O1Q4zQ4{Q4{Q4|Q6\Q4yQ17O1Q4zQ4{Q4{Q4|Q4}Q4yQ17O1Q4zQ4{Q4{Q4|Q4~Q17Q5HQ6[Q56O4Q5;O7Q8fQ4yQ17O1Q4zQ4{Q4{Q4|f5O6S8hO7Q4<Q4{O1Q6\Q4yQ17O1Q4zQ4{Q4{Q4|Q8eQ6\Q4yQ17O1Q4zQ4{Q4{Q4|Q4}Q4yQ17O1Q4zQ4{Q4{Q4|Q4~Q17Q6GQ58Q56O4Q5;O7Q8gO7O7O8O8Q5=Q5>pB212TpB212UpB212VpB012WpB012Xi2i4__p1pB012ii2j4__p2pB012jp-0p-0Q17Q17Q18Q18Q19Q1Zf0O2Q19f0Q1]O2O2Q18f2Q19f1Q1`O2O2O2Q18Q1<Q1:f2O2f4O2Q18Q18Q19Q1Zf2O2Q19f2Q1]O2O2Q18Q19Q1DQ1FO1f3O2Q19f3Q1`O2O2O2pB1000pB1000pB112WpB112XpB112ipB112jf0Q19Q8aQ1TO2Q19Q1DQ1FO1Q8aO2Q8aQ8Xp+01ap+01bO6pB212[Q18Q18Q19Q1ZQ8\O2Q19Q8\Q1]O2O2Q18Q19Q1DQ1FO1Q8bO2Q19Q8bQ1`O2O2O2eQ18Q18Q19Q1ZQ8^O2Q19Q8^Q1]O2O2Q18Q19Q1DQ1FO1Q8cO2Q19Q8cQ1`O2O2O2eg04IKp,4HdynfIQ34Q1HQ7|fAp+01Qf2Q3UQ2zQ41O1Q43Q41fAO2Q3~Q33fIQ34Q1HQ17Q1sQ1qQ7gO1S8iQ40O2pB012OS8jO5f@O4S8kf9O:S8lg04K5Q7|fAQ45fAO1g04L]Q33fIQ34Q1HQ17Q1sQ7jQ40O2pB012OfAQ4nQ4oO1Q4pQ4oO1Q4tQ17O1Q4wQ17O1Q4}Q4yQ17O1Q4zQ4{Q4{Q4|Q4~Q17Q5HQ58Q6FO4Q5;O7Q5=Q5>pB212TpB212UpB212VQ19Q1:Q34O2S8mf0pB212[S8nQ17Q3|fIf1O1pB012NpB012OQ6_Q6aQ8kf9O<Q6bp,4HdynQ33fIQ34Q1HQ7|Q1:fAp+01Qf2f3Q8kO<O5g04N8S8og04OMS8pQ2}Q6uQ6tQ6uQ6tQ6uQ6tQ6uQ6tQ3AQ1:O1Q6vQ7{O1Q6xQ7{O1Q6yQ7{O1Q6zQ7{O1Q7|Q1pQ7{O1O7S8qO1Q6vQ8qO1Q45fAO1Q6yQ8qO1Q6zQ8qO1Q1sQ8qO1Q1pQ8qO1O7S8rO1Q6vQ8rO1Q6xQ8rO1Q6yQ8rO1Q7GQ1sQ8rO1Q1pQ8rO1O7S8sO1Q6vQ8sO1Q6xQ8sO1Q6yQ8sO1Q6zQ8sO1Q7}Q1pQ8sO1O7S8tO1S8uQ17Q1sQ6tQ6uQ6tQ6uQ6tQ6uQ6tQ3AQ1:O1Q6vQ1qQ15p+01iO1O1S8vO1Q6xQ8vO1Q6yQ8vO1Q6zQ8vO1Q1sQ8vO1S8wQ1pQ8vO1O7S8xO1Q6vQ8xO1Q45fCO1Q6yQ8xO1Q6zQ8xO1Q1sQ8xO1Q1pQ8xO1O7S8yO1Q6vQ8yO1Q6xQ8yO1Q6yQ8yO1Q1kQ1:Q46fCO1O2S8zQ1sQ8yO1Q1pQ8yO1O7S8{O1Q6vQ8{O1Q6xQ8{O1Q6yQ8{O1Q6zQ8{O1Q47Q8wQ1:Q4;fCO1O3Q1pQ8{O1O7S8|Q1kf1f0O2S8}O2pB012Og04PlS8~g04RIS90i2k1kn0112I00031112k0000Q6xQ8tO1S91O2eQ8oQ8pQ2}Q6uQ1qQ8OO1S92O1S93Q17Q1sQ1qQ15Q3EQ3<Q3:Q3;Q3<p+01iQ3=Q3>Q3?Q3@Q31Q32Q15p+01iO1fLO2fKO2S94Q3AQ1:O1O2Q45fCO1O2Q8zO2Q47Q1sQ1qQ94O1O1Q1:Q4;fCO1O3O2O2fxO2Q44fCO1O2S95Q32Q15Q95O1Q1:O2O2Q1WO2O1O1S96Q8}O2pB012OQ8~Q90n0112I00031112k0000Q6xQ92O1S97O2eQ8og04SgQ8OQ93O2Q97O2efpQ19Q1cfvO1Q2pO2eQ19Q8MQ2pO2eg04UDfIQ8jfAf2f3Q6`O1S98Q8kf9O7Q19Q91Q1HO2eQ19Q97Q1HO2eQ2sQ8pQ3AQ1:O1O2Q11Q8pQ8uQ3AQ1:O1O3eQ11Q8pQ93Q3AQ1:O1O3eQ2OQ19Q1DQ1FO1Q45fAO1O2S99Q18Q19Q7ZQ7[Q45fAO1O2Q46fAO1O2S9:Q17Q18Q1;Q1<f0Q7ZQ7[Q45fBO1O2O2O2S9;Q18Q19Q1:g04VnS9<Q4;fCf1O2O1S9=O2Q1<Q9=Q22O2O2pB1000pB112OS9>O2S9?g04XFS9@fIQ8jfAf2Q98Q8kf9O7S9AO3Q19Q1DQ1FO1Q91O2eQ19Q1DQ1FO1Q97O2eQ2OQ9:Q9>Q6OQ99Q9?Q9AO3O3Q9:g04Z4S9BQ7[Q45fBO1O2Q1<Q1:Q7[O2S9CQ19Q1:Q45fCO1O2Q1<Q1:Q7ZQ7[Q45fDO1O2O2pB1000pB1000Q19Q1:Q7[O2S9DQ2Jg04Z\S9EQ7[Q45fEO1f1O3pB0000i2l2HapB012lQ9DQ2JQ19Q1:Q7ZQ7[Q45fEO1O2S9FO2pB1000pB112lQ17Q17Q17Q17Q4nQ4oO1Q4pQ4oO1Q4qQ17Q4qQ17Q4tQ17O1f2Q4sO4f1Q4qQ17Q4vf4Q4tQ17O1O4O4Q4wQ17O1Q4xQ4yQ17O1Q4zQ4{Q4{Q4|Q4}Q4yQ17O1Q4zQ4{Q4{Q4|Q4~Q17Q55Q58Q56O4Q5;O7Q4<Q4{O1Q4xQ4yQ17O1Q4zQ4{Q4{Q4|Q4}Q4yQ17O1Q4zQ4{Q4{Q4|Q4~Q17Q5HQ58Q54Q17Q1KQ1EQ1FO1O1O2O4Q5;O7Q4<Q4{O1Q4xQ4yQ17O1Q4zQ4{Q4{Q4|Q5IQ4<Q4{O1Q4}Q4yQ17O1Q4zQ4{Q4{Q4|Q4~Q17Q55Q58Q50Q17Q5HQ56O3O4Q5;O7O8O8O8Q5=Q5>pB212TpB212UpB212VpB012WpB012XpB012YpB012ZQ17Q17Q17Q17Q19f0f1O2Q19Q1:f4O2S9GQ9GQ19f3Q1kQ1:f4O2O2pB1000pB1000pB1000pB112WpB112XpB112YpB112Zf0Q1cQ1bp+01kO1O1Q1aQ1bp+01kO1O1Q46fEO1Q9Ff3p+01\p+01`O7pB212[i2m7__sat40pB212mi2n7__sat41pB212ni2o2HUpB212oQ19Q7ZQ7[Q91O2Q6zQ8tO1O2eQ19Q7ZQ7[Q97O2Q6zQ92O1O2eQ17Q9;g04[@S9HQ1:f1O2Q28Q4AQ11Q28Q9HQ1:f2O2f0O3Q28Q11Q28Q9HQ1:f4O2f0O3Q18Q19Q1:Q9<Q28g04[]f1Q4;fGQ5^f5Q1:O2O2Q1sQ1qQ15p+01mO1O1f5O2n0100000020000O1S9IO2Q1<Q9IQ22O2O2i2p2EipB112pf1Q11Q28Q9HQ1:f3O2S9JQ4FO3Q3vQ17f4Q17Q18Q19Q1:Q9<Q4;fGf0O2O1S9KO2Q1<Q9KQ22O2O2i2q1zpB012qQ6OQ19Q7ZQ7[Q45fFO1O2Q46fFO1O2S9LQ17Q18Q1;Q1<f0Q7ZQ7[Q45fGO1O2O2O2Q18Q19Q1:Q9<Q4;fHf1O2O1S9MO2Q1<Q9MQ22O2O2pB1000pB112OS9NQ6OQ19Q1DQ1FO1Q45fFO1O2Q18Q9LQ9NO2Q9@fNQ17Q1sQ1qQ31Q32Q15p+01mO1fPO2fOO2O1Q40O2pB012OS9OfFf7f8Q6`O1Q3UQ2zQ41O1Q43Q41fFO2Q3~Q33fNQ34Q1HQ9OO5fEO4f>O7O3f4f3O5Q5^f4Q1:O2g04]7f4O1O6pB012pQ11Q28Q9JQ2:O3Q17Q17Q18Q11Q28Q9Hf1f0O2Q2:O3Q1<f1f2O2pB1000S9PQ1<f0f1O2Q11Q28Q9Hf2f1O2Q2:O3S9QpB1000Q9QQ1<f2f3O2pB1000g04]Xf1f0O2f1n2001000000120000000pB012bpB0122Q17Q17Q9PpB112bpB1122f0Q1:f5f1O3Q1<f5Q1:O2Q9BQ7[Q45fHO1O2Q9CQ19Q1:Q45fIO1O2Q1<Q1:Q7ZQ7[Q45fJO1O2O2pB1000pB1000Q9DQ2JQ9EQ7[Q45fKO1f1O3pB0000pB012lQ9DQ2JQ19Q1:Q7ZQ7[Q45fKO1O2S9RO2pB1000pB112lp-0p-0Q17Q17Q17Q4nQ4oO1Q4pQ4oO1Q4qQ17Q4qQ17Q5Tf3Q4qQ17Q4tQ17O1f3Q4qQ17Q4vf3Q4tQ17O1O4S9SO4O4f3Q4qQ17Q5Nf3Q4tQ17O1O4S9TO4Q4wQ17O1Q4xQ4yQ17O1Q4zQ4{Q4{Q4|Q4}Q4yQ17O1Q4zQ4{Q4{Q4|Q4~Q17Q54Q17Q1KQ1EQ5EO1O1O2S9UQ6[Q5HO4Q5;O7Q4<Q4{O1Q4xQ4yQ17O1Q4zQ4{Q4{Q4|Q6\Q4yQ17O1Q4zQ4{Q4{Q4|Q4}Q4yQ17O1Q4zQ4{Q4{Q4|Q4~Q17Q5HQ58Q9UO4Q5;O7Q8hO7Q4<Q4{O1Q4xQ4yQ17O1Q4zQ4{Q4{Q4|Q5IQ4<Q4{O1Q4xQ4yQ17O1Q4zQ4{Q4{Q4|Q5JQ4<Q4{O1Q8fQ4yQ17O1Q4zQ4{Q4{Q4|f6O6O8O8O8O8Q5=Q5>pB212TpB212UpB212VpB012WpB012XpB012YpB012ipB012jp-0p-0Q17Q17Q17Q1<f2Q1:O2Q18Q3{f4O2Q3{Q3{f8pB1000pB1000pB1000pB1000pB112WpB112XpB112YpB112ipB112jf0Q18Q19Q1:Q9<Q1sQ1qQ15p+021O1O1f9O2O1S9VO2Q1<Q9VQ22O2O2Q1<f9Q9RO2f9Q1cQ1bp+021O1O1Q1aQ1bp+021O1O1f3f8p+01bp+01fO9pB212[pB212mpB212npB212ppB212^pB012pn0112B01020101f0O1pB212ppB2128Q18Q19Q1:Q9<Q47Q8wQ1:Q4;fCO1f1O4O1S9WO2Q1<Q9WQ22O2O2epB012fpB012OQ17Q18Q1;Q1<f0Q7ZQ7[Q6xQ6tQ6uQ6tQ6uQ6tQ6uQ6tQ3AQ1:O1Q6vQ7jO1Q6xQ7jO1Q6yQ7jO1Q6zQ7jO1Q7kQ1pQ7jO1O7S9XO1Q6vQ9XO1Q45fBO1Q6yQ9XO1Q6zQ9XO1Q1sQ9XO1Q1pQ9XO1O7S9YO1Q6vQ9YO1Q6xQ9YO1Q6yQ9YO1Q7hQ1sQ9YO1Q1pQ9YO1O7S9ZO1Q6vQ9ZO1Q6xQ9ZO1Q6yQ9ZO1Q6zQ9ZO1Q7lQ1pQ9ZO1O7O1O2O2O2Q18Q19Q1:Q9<Q1sQ8|f1O2O1S9[O2Q1<Q9[Q22O2O2pB1000pB112OeQ17Q18Q1;Q1<f0Q7ZQ7[Q6xQ1qQ15Q3EQ3<Q3:Q3;Q3<p+01hQ3=Q7iQ47Q1sQ8iO1Q1:Q4;fBO1O3O2O2fwO2Q44fBO1O2S9\Q32Q15Q9\O1Q1:O2O2Q1WO2O1O1O1O2O2O2Q18Q19Q1:Q9<Q1sQ96f1O2O1S9]O2Q1<Q9]Q22O2O2pB1000pB112OeO=Q8SQ11Q12Q8PQ1WO3eQ8_Q8dQ8lO8O5i2r3HR3pB212ri2s5Hamb1pB212si2t4HWFCpB212ti2u6HguardpB212ui2v3Hg7pB212vi2w3Hp7pB012wi2x5HhvgepB012xf1f0O2n2001000010121000000pB212RpB212^pB212RpB212^pB012Rn0112B01020101f0O1pB212RpB2128Q1fp+01WQ28Q2uQ4@Q38Q39Q3:Q3;Q3<p+01WQ3=Q3>Q3?Q3@Q48Q3AQ1:O1O2Q45f1O1O2Q1kQ1:Q46f1O1O2O2Q47Q4:Q1:Q4;f1O1O3O2O2ffO2Q44f1O1O2S9^Q3CO2O1Q3Dp+01XQ3EQ3<Q9^Q32Q15Q9^O1Q1:O2O2Q1WO2O2n0100000020101O2epB012Qi2y2o1pB012yf0O1Q11Q2zQ41O1Q4<Q41O1Q3~Q33f6Q34Q1HQ17Q1sQ1qQ3rO1Q40O2pB012OO5O3Q5iQ1fp+01UQ3FO2Q8nQ8mg04^8Q33f8Q34Q1HQ4>f0f4Q3UQ2zQ41O1Q4<Q41O1Q4?f1O4O8i2z4Hc19pB212zO2pB012Qn10112P01021112O01f0O1pB212Qi2{2R1pB212{i2|3HLBpB212|Q1fp+01QQ2zQ2~Q2uQ30Q31Q32Q15p+01QO1f4O2f3O2Q33f3Q34Q1HQ1:O6Q2vQ2|Q2}Q2uf0Q2vQ2{Q17Q2uf1Q2vQ17Q17Q2uf1Q28Q2uQ37Q38Q39Q3:Q3;Q3<p+01XQ3=Q3>Q3?Q3@Q31Q32Q15p+01XO1f;O2f:O2Q3AQ1:O1O2f0O2f2O2f4O2O2fgO2f1O2S9_Q3CO2O1Q3Dp+01YQ3EQ3<Q9_Q32Q15Q9_O1Q1:O2O2Q1WO2O2n0100000020001n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3Fn10112200021112>00O2ei2}4Hhv1pB212}i2~4Hls1pB212~Q1fp+01OQ2zQ2~Q2uQ30Q31Q32Q15p+01OO1f2O2f1O2Q33f1Q34Q1HQ1:O6Q2vQ2|Q2}Q2uf0Q2vQ2{Q17Q2uf1Q2vQ17Q17Q2uf1Q28Q2uQ37Q38Q39Q3:Q3;Q3<p+01VQ3=Q3>Q3?Q3@Q42Q3AQ1:O1O2f0O2f2O2f4O2O2feO2f1O2S9`Q3CO2O1Q3Dp+01WQ3EQ3<Q9`Q32Q15Q9`O1Q1:O2O2Q1WO2O2n0100000020001n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3Fn10112200021112>00O2epB012KpB012ApB012@f1f0O2n200112>01012112q12qf0O1pB212Ki302LZpB2130i313E0bpB0131i323E39pB0132f1f0O2n2001000010121000000pB012^i335EholdpB0133f1f0O2n2001000010121000000pB012^i343EinpB0134f1f0O2n2001000010121000000i352W4pB0135i362W3pB0136f1f0O2n2001000010121000000pB012^i372W2pB0137f1f0O2n2001000010121000000pB012^i382W1pB0138f1f0O2n2001000010121000000i392B3pB0139i3:2B2pB013:f1f0O2n2001000010121000000pB012^i3;2B1pB013;f1f0O2n2001000010121000000i3<4HBudpB213<pB012CpB012DpB012EpB012FpB012GpB012HpB012BpB0124pB0123f2f1f0O3Q17Q2wQ3HQ11Q2Eg04_QS9af2f1f0O3Q3KO3Q2JQ2JQ2JQ2JQ2JQ3UQ2EQ9af8f7f6O3S9bQ3Vf5O4Q11Q2EQ3VQ9bO3Q11Q2EQ2FQ2?Q2@Q1>Q15fgO1O1S9cO1Q1=Q9cO1Q1@Q9cO1Q1bfgO1O5Q9af9f8f7O3O3g04`oQ2?Q2@Q1>Q15fhO1O1S9dO1Q1=Q9dO1Q1@Q9dO1Q1bfhO1f:f9f8f0O9Q18Q19Q1kQ1lQ1mQ1af8O1O2Q1cf8O1O2Q1kQ1lQ1mQ1aQ1bfhO1O1S9eO2Q1cQ1bfhO1O1S9fO2O2Q18Q19Q1:Q9eO2Q19Q1:Q1af9O1O2pB1000Q19Q1:Q9fO2Q19Q1:Q1cf9O1O2pB1000O2O2Q18Q3_Q18Q3ZQ19Q1:Q1af:O1O2pB1000Q3[Q19Q1:Q1cf:O1O2pB1000O2Q1ffjQ3GQ3;Q3<fjQ31Q32Q15fjO1f<O2f;O2O2f:O2O1O2f0Q19Q1kQ1lQ1mQ1af;O1O2Q1cf;O1O2Q1kQ1lQ1mQ3`O2Q3aO2O2Q18Q19Q1:Q1aQ1bflO1O1O2Q19Q1:Q1af=O1O2pB1000Q19Q1:Q1cQ1bflO1O1O2Q19Q1:Q1cf=O1O2pB1000O2Q18Q3cQ19Q1:Q1cQ1bfmO1O1O2Q19Q1:Q1cf>O1O2pB1000Q1ffnQ3GQ3;Q3<fnQ31Q32Q15fnO1f@O2f?O2O2f>O2O1O2f0Q19Q1:Q3eO2Q19Q1:Q1af@O1O2pB1000Q19Q1:Q1cQ1bfpO1O1O2Q19Q1:Q1cfAO1O2S9gpB1000Q3vQ12Q16Q12Q18Q19Q1kQ1lQ1mQ1afBO1O2Q1cfBO1O2S9hQ1kQ1lQ1mQ1aQ1bfrO1O1S9iO2Q1cQ1bfrO1O1S9jO2S9kO2Q18Q19Q1kQ1kQ1lQ4KQ9hO2Q12Q17f0Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1}Q1~Q15frO1O1S9lO1S9mQ9mQ9mQ9mQ1DQ1FO1Q1:Q1:Q1:Q1:Q1:Q1:n01122000P0000000000000000000000000000000000000000000000000000000000000000S9nO2Q4LQ1efrO1O1S9oO2Q1kQ1kQ1lQ4KQ9kO2Q9nO2Q9oO2O2Q18Q11Q17Q1kQ9oQ1dQ1efrO1O1S9pO2S9qQ9qO3Q18Q19Q9oQ9oO2Q18Q3jQ18Q3kQ18Q19Q1:Q9mO2Q4RQ31Q32Q15frO1fDO2fCO2S9rO1O2O2O2O2O2O2O2pB012SQ4VQ3iQ18Q19Q1kQ1kQ1lQ4KQ3gO2Q1:O2Q4LQ1efqO1O1S9sO2Q1kQ1kQ1lQ4KQ3hO2S9tQ1:O2Q9sO2O2S9uQ18Q11Q17Q1kQ9sQ1dQ1efqO1O1O2S9vQ9vO3S9wQ18Q19Q9sQ9sO2S9xQ18Q19Q1:Q1afAO1O2S9yQ18Q9gQ18Q19Q1:Q1}Q1~Q15fqO1O1O1S9zO2S9{Q4RQ31Q32Q15fqO1fCO2fBO2S9|O1S9}O2S9~O2S:0O2S:1O2S:2O2S:3O2S:4Q5?Q5Bf0Q9jQ9iQ1cfBO1Q1afBO1f6O5pB212[Q4VQ9uQ:3Q5LQ5Mf0Q9jQ9iQ9oQ1cfBO1Q1afBO1f6fcfgO8pB212[Q4VQ9wQ:2Q5QQ5Sf0Q9pQ9oO2pB212[Q4VQ9xQ:1Q5UQ5Vf0Q9oO1pB212[Q4VQ9yQ:0Q17Q17Q4nQ4oO1Q4pQ4oO1Q4qQ17Q4qQ17Q5Nf2Q4tQ17O1O4f1Q4tQ17O1O4Q4wQ17O1Q4xQ4yQ17O1Q4zQ4{Q4{Q4|Q4xQ4yQ17O1Q4zQ4{Q4{Q4|Q5JQ4<Q4{O1Q5WO8S:5Q4<Q4{O1Q:5O8Q5=Q5>pB212TpB212UpB212VpB012WpB012XQ17Q17Q5YQ5YpB1000Q2XQ2XpB1000pB1000pB112WpB112Xf0Q9iQ1afBO1f2fgO4pB212[Q4VQ9gQ9~Q17Q17Q17Q4nQ4oO1Q4pQ4oO1Q4qQ17Q9Tf1Q9SO4Q4wQ17O1Q4xQ4yQ17O1Q4zQ4{Q4{Q4|Q4xQ4yQ17O1Q4zQ4{Q4{Q4|Q5IQ4<Q4{O1Q5WO8Q4<Q4{O1Q4xQ4yQ17O1Q4zQ4{Q4{Q4|Q5IQ4<Q4{O1Q:5O8O8Q5=Q5>pB212TpB212UpB212VpB012WpB012XpB012YQ17Q17Q17Q2XQ5YpB1000Q3{Q3{Q3{pB1000pB1000pB1000pB112WpB112XpB112Yf0Q9jQ9iQ1cfBO1f1fcfgO6pB212[Q4VQ9{Q9}Q5XQ5Zf0Q9mfUO2pB212[Q3vQ12Q16Q12Q18Q11Q12f0Q2iO3Q18Q19Q1:Q5\Q1~Q15fsO1O1S:6O1S:7O2Q19Q5^Q1kQ1}Q:6O1S:8Q5_Q1DQ1FO1Q:7O2O2Q1DQ1FO1O2Q4KO2O2S:9pB1000Q23Q11Q12f0Q2jO3Q23Q11Q12f0Q2kO3Q11Q12f0Q2lO3O2O2Q19Q:8Q4KO2S::pB1000O2pB012SQ4VQ11Q12Q16Q2iO3S:;Q18Q19Q1:Q5\Q9lO1S:<O2Q19Q5^Q1kQ9mQ5_Q1DQ1FO1Q:<O2O2Q1DQ1FO1O2Q4KO2O2pB1000Q23Q11Q12Q16Q2jO3S:=Q23Q11Q12Q16Q2kO3S:>Q11Q12Q16Q2lO3S:?O2S:@O2S:AQ19Q9mQ4KO2pB1000Q:;Q5eQ12Q16Q12Q12p-0f0Q5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ2JQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fQ5fn0112S000P0000000000000000000000000000000000000000000000000000000000000000pB012]S:BQ5hQ2if0O6Q5fQ5iQ:9f0O2pB212^pB012_Q:AQ23Q:=Q:@Q::f0Q:=Q11Q5mQ5nQ1}Q1~Q15ftO1O1O1S:CQ4KO2Q5pO3Q5eQ12Q16Q:BQ5hQ2jf1O6Q5fQ5qpB212`pB012^Q19Q:CQ4KO2epB012_f0O1Q:@Q23Q:>Q:?Q19Q1}Q1~Q15fuO1O1O1Q4KO2f0Q:>Q11Q5mQ5nQ1}Q1~Q15fvO1O1O1S:DQ4KO2Q5pO3S:EQ5eQ12Q16Q:BQ5hQ2kf1O6Q5fQ5qpB212`pB012^Q19Q:DQ4KO2S:FepB012_f0O1Q:?Q:EQ5eQ12Q16Q:BQ5hQ2lf1O6Q5fQ5qpB212`pB012^Q:FepB012_f0O1n200100000021100011000pB012^f0O1n200100000021100011000pB012^O4Q13Q14Q15fqO1O1O1S:GfnO6Q18Q11Q12Q13Q14Q9|O1O1S:HQ2iO3Q18Q19Q1:Q5\Q1~Q9rO1S:IO1S:JO2Q19Q5^Q1kQ1}Q:IO1S:KQ5_Q1DQ1FO1Q:JO2O2Q1DQ1FO1O2Q4KO2O2pB1000Q23Q11Q12Q:HQ2jO3Q23Q11Q12Q:HQ2kO3Q11Q12Q:HQ2lO3O2O2Q19Q:KQ4KO2pB1000O2eQ9}eO4O4O4O4O4O4O4Q18Q3iQ:4O2eQ:GfnO6Q18Q19Q1kQ1lQ1mQ1aQ1bQ3;Q3<fqQ9|O2fAO2S:LO1S:MO1S:NO2Q1cQ:MO1S:OO2S:PQ3hO2Q18Q19Q1kQ1kQ1lQ4KQ:PO2Q12Q17Q13Q14Q15Q:LO1S:QO1O1Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1}Q1~Q:QO1O1S:RQ:RQ:RQ:RQ1DQ1FO1Q1:Q1:Q1:Q1:Q1:Q1:n01122000P0000000000000000000000000000000000000000000000000000000000000000O2Q4LQ1eQ:LO1S:SO1S:TO2Q1kQ1kQ9tQ12Q17Q:GQ1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q9zQ9zQ9zQ9zQ1DQ1FO1Q1:Q1:Q1:Q1:Q1:Q1:n01122000P0000000000000000000000000000000000000000000000000000000000000000O2Q9sO2O2Q18Q11Q17Q1kQ:TQ1dQ:SO1O2Q9vO3Q18Q19Q9sQ:TO2Q18Q19Q1:Q:NO2Q18Q19Q1:Q:OO2Q18Q19Q1:Q:RO2Q4RQ:QO1O2O2O2O2O2O2O2eQ64fqQ:LO2eQ1ffqQ3GQ:LO1O2ei3=2L3pB013=i3>2L2pB013>f1f0O2n2001000000121000000pB012^i3?2L1pB013?f1f0O2n2001000000121000000pB212^pB012Hf0O1pB212^pB012CpB012DpB012EpB012FpB012GpB012HpB012BpB0124pB0123f2f1f0O3i3@4havei3A4lensn0112g01023113@13A12B3113@13A12Bf0f6f5f4f3f2O6pB212Hi3B2LGpB213BpB212CpB212DpB212EpB212FpB212GQ1ffSQ2EQ2uQ2GQ2vQ17Q2wQ2uQ2yQ2zQ2~Q2uQ30Q31Q32Q15fXO1f1O2f0O2Q33f0Q34Q1HQ1:O6Q2vQ2|Q2}Q2uf0Q2vQ2{Q17Q2uf1Q2vQ17Q17Q2uf1Q28Q2uQ37Q38Q39Q3:Q3;Q3<f_Q3=Q3>Q3?Q3@Q31Q32Q15f_O1f8O2f7O2Q3AQ1:O1O2f0O2f2O2f4O2O2f9O2f1O2S:UQ3CO2O1Q3Df`Q3EQ3<Q:UQ32Q15Q:UO1Q1:O2O2Q1WO2O2n0100000020001n200112900012112:12;n200112<00012112912=n200112>00012112<12?Q3Fn10112200021112>00n200112200012112@12AQ3GQ3;Q3<fVQ31Q32Q15fVO1f2O2f1O2O2f0O2O1n0112200023112312412B3012312412BO2eQ1ffSQ1gfTfSO2O2ei3C4Fwa0pB213Ci3D3FlppB213Di3E5FocappB213Ei3F4For0pB213Fi3G6FwcouppB213Gi3H3FobpB213Hi3I5Flen0pB213Ii3J3FwhpB213Ji3K3FwnpB213Ki3L3FbdpB213Li3M3FbnpB213Mi3N3FbhpB213Ni3O5FlenspB213Oi3P4FambpB213Pi3Q5FsanepB213Qi3R4Fl24pB213Ri3S4FbudpB213Si3T5FholdpB213Ti3U3F39pB213Ui3V2HlpB013Vi3W2HbpB013Wf1f0O2n2001000000121000000pB012^i3X2HhpB013Xf1f0O2n2001000000121000000pB212^i3Y3HntpB213Yi3Z3HndpB013Zi3[3HnlpB013[i3\5Hpre7pB013\i3]2HmpB013]i3^2HMpB013^i3_2HCpB013_i3`1qpB013`i3a1cpB013ao").
Qed.

(** The LENLENS successor's [ReachMode] needs
    [rm_bits14] at TABLE. *)
Lemma cost_TABLE :
  forall c q,
    ReachCore q -> ReachMode q -> h_mode (s_hdr (q_st q)) = M_TABLE ->
    CostStep q (inf_TABLE c q).
Proof.
  ltac2:(KReplay.run1 (kr_t_GtDecTbl ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000g001Og002mS10f0O1g004Qf1O1g0065S11g006OS12g007lS13g009IS14g00:eS15f2O1O1O1g01j\S16O3g00Oaf3f2O2g00Q@f3O1g00>;S17g00>VS18g00?2S19g00R_S1:g00T=S1;f4O1O1O2Q17Q18Q19g00UXS1<Q1;f4O1O1O2Q18Q19g00W6S1=g00XSS1>f4O1O1O2O2g00YnS1?f5g04bDS1@f6f5O2O2f0Q18Q19Q1:Q1;f6O1O1O2Q17Q18Q19Q1<Q1;f7O1O1O2Q18Q19Q1=Q1>f7O1O1O2O2Q17Q18Q19Q1<Q1;f8O1O1O2Q18Q19Q1=Q1>f8O1O1O2Q1?f9Q1@f:f9O2O2f0Q18Q19Q1<Q1;f:O1O1O2Q18Q19Q1=Q1>f;O1O1O2g00\cf<f;O2Q18Q1<Q1;f<O1O1g00EbS1Ag00F@S1BQ1BQ1Bg00HgS1CQ1Cg00FeS1DO1O1S1EO1S1FO1O1O1S1GO2g00^Ef=f<O2Q18Q19g00_eS1HQ1;f=O1O1O2g00aCf>f=O2Q18g00bdS1Ig00cAS1JQ1AQ1CQ1EO1S1KO1S1LQ1:Q1;f>O1O1O2Q1<Q1;f>O1O1O2Q1AQ1CQ1CQ1CQ1CQ1BQ1CQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1DO1O1S1MO1S1NO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1OO1O1O1O1O1O1O1O2g00c^f?f>O2Q18Q1=Q1>f?O1O1Q1AQ1BQ1BQ1BQ1OO1O1O1O1S1PO2g00eAf@f?O2Q11g00=]S1Qg00faS1Rg00h>S1SQ15f@O1O1O1Q1AQ1DO1O3g00iZfAf@O2g00k9S1Tg00lYS1UQ1SQ15fAO1O1O1O1g00n7fBfAO2g00oWS1Vg00BeS1Wg00AIS1XQ15fBO1O1O1O1g0118fCfBO2Q18Q19g00?lS1YQ1XQ15fCO1O1O1O2g012YfDfCO2Q18Q19g00GJS1ZQ1XQ15fDO1O1O1O2g014:fEfDO2Q18Q19g00ILS1[Q1XQ15fEO1O1O1O2g015\fFfEO2Q17Q18Q19g017=S1\g018[S1]Q15fFO1O1S1^O1S1_O2Q18Q1_g01:7S1`Q1^O1O2O2g01;UfGfFO2Q17Q18Q19g01=6S1aQ1]Q15fGO1O1S1bO1S1cO2Q18Q1cQ1`Q1bO1O2O2g01>TfHfGO2Q18Q19g01@4S1dg01ASS1eQ15fHO1O1O1O2g01BofIfHO2Q1QQ17Q18Q19g01DOS1fQ1>fJO1f0O2S1gO2g00?PS1hQ1gQ1AQ1CQ1CQ1CQ1CQ1CQ1KO1O1S1iO1S1jO1S1kO1O1S1lO2O2i201jpB1120g01EkfJfIO2g01GLS1mQ11Q1QQ1aQ1]Q15fJO1O1S1nO1S1oQ1`Q1nO1O3Q11Q1QQ1oQ1\Q1nO1O3O2g01GffKfJO2Q18Q1=Q1>fKO1O1g01IFS1pfKO1O2g01JbfLfKO2Q18Q1pfLO1Q1PO2g01LDfMfLO2g01MgS1qQ1UQ1SQ15fMO1O1O1O1g01OLfNfMO2Q11g01PoS1rg01QOS1sQ1]Q15fNO1O1O1g01RmS1tO3Q11Q1QQ1`Q1]Q15fOO1O1O1Q19O3pB1000g04cdS1uQ1AQ1CQ1MO1O1S1vQ1;fOO1O2g04eAS1wg026DS1xQ1wf0O2Q11Q1wQ1uQ1vQ1;fPO1O2f0O3Q1wQ11Q1wQ1uQ1vQ1;fRO1O2f0O3Q1?fSQ1wg026^S1yf1Q1rQ1yg04f\S1zg04g9S1{Q1AQ1CQ1BQ1BQ1BQ1BQ1KO1O1O1O1O1O1S1|Q1Ig04gVS1}Q1AQ1BQ1CQ1DO1O1S1~O1S20f0O2Q1AQ1BQ1kO1O1S21O2S22O2Q1{Q1AQ1CQ1NO1O1S23Q1IQ1}Q20g04i7S24Q20f0O2S25O2Q1AQ1DO1O2S26O2O2g02DGS27g02EgS28g02HaS29g02J?S2:fTg04jYS2;g04l9S2<g04mYS2=Q15fTO1Q22O2Q26O2Q1IQ1}Q1AQ1EO1S2>Q24Q20Q25O2S2?O2Q2>O2O2O2Q24Q2>Q2?O2O2S2@g04o8S2AO2O1g00[AS2BfUg02VMS2CQ2:Q2@g02@MS2DQ15Q2@O1Q19O2O2g00<@S2EO2O2n0100000020101g02YIS2FQ29fTf0O2O1i211xi221bn0112100021112210122O2i233EnbpB1123f1g02ZiS2GQ11Q1wQ1uQ1vQ1;fSO1O2S2Hg050_S2If0O1O3g052:Q1vQ1;fTO1O2S2JQ1wp-0Q1uQ1vQ1;fTO1O2g053PS2KQ1;fUO1f0O2S2LQ2Li242b'n0112100021012410124S2Mg03L7S2NQ1wQ1uQ1vQ1;fUO1O2S2OQ1wQ1wp-0f0Q2KQ1;fWO1f0O2S2PQ2Pn0112100021012410124i251npB0125S2Qf0Q2If2O1f1O6Q2KQ1;fUO1f2O2S2RQ17Q11Q1QQ1IQ1JQ1LQ1:f3O1O2Q1<f3O1O2Q1IQ1JQ1LQ1:Q1;fVO1O1S2SO2Q1<Q1;fVO1O1S2TO2O3S2UQ17Q11g028^S2Vg01\`S2Wf3O1Q2WQ1;fVO1O1O3Q17Q18Q19Q2SO2Q18Q19Q1:f4O1O2pB1000Q17Q18Q19Q2TO2Q18Q19Q1<f4O1O2pB1000Q18Q19Q1HQ1;fVO1O1O2Q18Q19Q1<Q1;fWO1O1O2Q1QQ18Q19Q2WQ1;fYO1f0O2O2pB1120Q18Q19Q1Hf6O1O2pB1000pB1000pB1000O2O2O2S2XQ1?fWQ1rQ1yQ1zQ1{Q1|Q1IQ1}Q20f4O2Q21O2S2YO2Q1{Q23Q1IQ1}Q20Q24Q20f4O2S2ZO2Q1AQ1DO1O2S2[O2O2Q27Q28Q29Q2:fWQ2;Q2<Q2=Q15fWO1Q2YO2Q2[O2Q1IQ1}Q2>Q24Q20Q2ZO2S2\O2Q2>O2O2O2Q24Q2>Q2\O2O2S2]Q2AO2O1Q2BfXQ2CQ2:Q2]Q2DQ15Q2]O1Q19O2O2Q2EO2O2n0100000020101O2f0Q11Q1QQ1IQ1JQ1LQ1:f5O1O2Q1<f5O1O2Q1IQ1JQ1LQ1:Q1;fXO1O1O2Q1<Q1;fXO1O1O2O3S2^Q17Q11Q2VQ2Wf6O1Q2WQ1;fYO1O1O3Q17Q18Q19Q1:Q1;fYO1O1O2Q18Q19Q1:f7O1O2pB1000Q17Q18Q19Q1<Q1;fYO1O1O2Q18Q19Q1<f7O1O2pB1000Q18Q19Q1HQ1;fYO1O1O2Q18Q19Q1<Q1;fZO1O1O2S2_Q1QQ18Q19Q2WQ1;f\O1f0O2O2pB1120Q18Q19Q1Hf9O1O2pB1000pB1000pB1000O2O2O2S2`Q17Q11Q2VQ2Wf7O1Q2WQ1;fZO1O1O3S2aQ17Q18Q19Q1:Q1;fZO1O1O2Q18Q19Q1:f8O1O2pB1000Q17Q2_Q18Q19Q1<f8O1O2pB1000Q18Q19Q1HQ1;fZO1O1O2Q18Q19Q1<Q1;f[O1O1O2Q1QQ18Q19Q2WQ1;f]O1f0O2O2pB1120Q18Q19Q1Hf:O1O2pB1000pB1000pB1000O2O2S2bQ1?f[Q1rQ1yQ1zQ1{Q1|Q1IQ1}Q20f8O2Q21O2S2cO2Q1{Q23Q1IQ1}Q20Q24Q20f8O2S2dO2Q1AQ1DO1O2S2eO2O2Q27Q28Q29Q2:f[Q2;Q2<Q2=Q15f[O1Q2cO2Q2eO2Q1IQ1}Q2>Q24Q20Q2dO2S2fO2Q2>O2O2O2Q24Q2>Q2fO2O2S2gQ2AO2O1Q2Bf\Q2CQ2:Q2gQ2DQ15Q2gO1Q19O2O2Q2EO2O2n0100000020101O2f0Q11Q2VQ2Wf9O1Q2WQ1;f\O1O1O3S2hQ17Q18Q19Q1:Q1;f]O1O1O2Q18Q19Q1:f;O1O2pB1000Q17Q18Q19Q1<Q1;f]O1O1O2Q18Q19Q1<f;O1O2pB1000Q18Q19Q1HQ1;f]O1O1O2Q18Q19Q1<Q1;f^O1O1O2S2iQ1QQ18Q19Q2WQ1;f`O1f0O2O2pB1120Q18Q19Q1Hf=O1O2pB1000pB1000pB1000O2O2S2jQ17Q18Q19Q1:Q1;f^O1O1O2Q18Q19Q1:f<O1O2pB1000S2kQ17Q2iQ18Q19Q1<f<O1O2pB1000Q18Q19Q1HQ1;f^O1O1O2Q18Q19Q1<Q1;f_O1O1O2Q1QQ18Q19Q2WQ1;faO1f0O2O2pB1120Q18Q19Q1Hf>O1O2pB1000pB1000pB1000O2S2lQ1?f_Q1rQ1yQ1zQ1{Q1|Q1IQ1}Q20f<O2Q21O2S2mO2Q1{Q23Q1IQ1}Q20Q24Q20f<O2S2nO2Q1AQ1DO1O2S2oO2O2Q27Q28Q29Q2:f_Q2;Q2<Q2=Q15f_O1Q2mO2Q2oO2Q1IQ1}Q2>Q24Q20Q2nO2S2pO2Q2>O2O2O2Q24Q2>Q2pO2O2S2qQ2AO2O1Q2Bf`Q2CQ2:Q2qQ2DQ15Q2qO1Q19O2O2Q2EO2O2n0100000020101O2f0Q18Q19Q1:Q1;f`O1O1O2Q18Q19Q1:f>O1O2pB1000S2rQ17Q18Q19Q1<Q1;faO1O1O2Q18Q19Q1<f?O1O2pB1000Q18Q19Q1HQ1;faO1O1O2Q18Q19Q1<Q1;fbO1O1O2S2sQ1QQ18Q19Q2WQ1;fdO1f0O2O2pB1120Q18Q19Q1HfAO1O2pB1000pB1000pB1000O2S2tQ17Q2sQ18Q19Q1<f@O1O2pB1000S2uQ18Q19Q1HQ1;fbO1O1O2Q18Q19Q1<Q1;fcO1O1O2Q1QQ18Q19Q2WQ1;feO1f0O2O2pB1120Q18Q19Q1HfBO1O2pB1000pB1000pB1000S2vQ1?fcQ1rQ1yQ1zQ1{Q1|Q1IQ1}Q20f@O2Q21O2S2wO2Q1{Q23Q1IQ1}Q20Q24Q20f@O2S2xO2Q1AQ1DO1O2S2yO2O2Q27Q28Q29Q2:fcQ2;Q2<Q2=Q15fcO1Q2wO2Q2yO2Q1IQ1}Q2>Q24Q20Q2xO2S2zO2Q2>O2O2O2Q24Q2>Q2zO2O2S2{Q2AO2O1Q2BfdQ2CQ2:Q2{Q2DQ15Q2{O1Q19O2O2Q2EO2O2n0100000020101O2f0Q18Q19Q1<Q1;fdO1O1O2Q18Q19Q1<fBO1O2pB1000S2|Q18Q19Q1HQ1;feO1O1O2Q18Q19Q1<Q1;ffO1O1S2}O2Q1QQ18Q19Q2WQ1;fhO1f0O2O2pB1120Q18Q19Q1HfEO1O2pB1000pB1000pB1000S2~g054_Q1vQ1;ffO1fCfBO4Q18Q1vQ1<fCO1O2g056BQ1vQ1;fgO1fDfCO4Q1mQ11Q1QQ1<fDO1Q1<Q1;fgO1O1S30O3Q1hQ1<fDO1Q1IQ1vQ1LO2S31O2O2g01effhffg01gHS32Q11Q12g00LgS33fhO1g01gbO3Q1mQ11Q12Q33fhO1g01i?O3S34Q1mQ11Q12Q13Q14Q15fhO1O1O1Q16O3S35Q1mQ11Q12Q33fhO1Q2EO3Q1mQ11Q12Q33fhO1g00NDO3Q1mQ11Q12Q33fhO1g01l9O3Q1mQ11Q12Q33fhO1g01mVO3Q1mQ11Q12Q33fhO1g01o3S36O3Q1mQ11Q12Q33fhO1g020PS37O3Q1mQ11Q12Q33fhO1g021mS38O3Q1mQ11Q12Q33fhO1g023JS39O3Q11Q12Q33fhO1g024gO3O2O2O2O2O2O2O2O2S3:O2S3;O2Q32Q34Q3;g00LMQ35Q3:feO3O3O3O3Q18Q1<Q1;fhO1O1Q1vO2g057gQ1vQ1;fiO1fFg037lS3<g038LS3=O1g0398S3>Q3=O1g03:TS3?Q1QO1g03;2S3@Q1QO1g03>>S3Ag03<4S3BQ1QO1g03<_S3Cg03=>S3DQ3Dg03=^S3Eg03>bS3FQ1Qg03@SS3GQ1QQ1vO2S3Hg03AYS3IQ3GQ1QQ1AQ1iO1S3JO2S3KO4g03B@S3LO7g03B`Q3BQ1QO1Q3EO2S3Mg03CBf0f2Q1xQ1rg031GS3NO2Q11Q1rg03D4f0f2O2Q3NO3dg03D`Q1QQ19f1O3O4S3Oi264__ffpB2126i278__varmappB2127i285__witpB2128Q18Q1vQ3JO2f0i297__arithpB2129f\fEO6Q18Q1<fFO1Q1GO2g059MS3PQ20fGQ3<Q3=O1Q3>Q3=O1Q3?Q1QO1Q3@Q1QO1Q3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ3GQ1QQ19O2S3QQ3IQ3GQ1QQ20O2S3RO4Q3LO7S3SQ3MQ3OpB2126pB2127pB2128Q18Q19Q20O2S3Tf0pB2129S3UO3Q17Q18Q19Q1}Q20fGO2S3VO2Q1hQ3Vg04>_S3WQ1AQ1CQ1DO1O1S3XQ20O2S3YO2O2Q3PQ20Q24Q20fHO2S3ZQ3UO3Q17Q18Q19Q1}Q20Q3ZO2S3[O2Q1hQ3[Q3YO2O2Q3PQ2>Q24Q20Q24Q20fIO2O2S3\Q3<Q3=O1Q3>Q3=O1Q3?Q1QO1Q3@Q1QO1Q3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ3QQ3IQ3GQ1QQ2>O2S3]O4Q3LO7S3^Q3MQ3OpB2126pB2127pB2128Q18Q19Q2>O2S3_f0pB2129O3Q17Q18Q19Q1}Q2>Q3\O2S3`O2Q1hQ3`Q3WQ3XQ2>O2O2O2Q1zQ1{Q1|Q1IQ1}Q20fJO2Q21O2S3aO2Q1{Q23Q1IQ1}Q20Q24Q20fJO2S3bO2Q1AQ1DO1O2S3cO2O2S3dQ1rQ1xQ1rf0O2Q11Q1rQ1zQ1{Q1|Q1IQ1}Q20fKO2Q21O2O2Q1{Q23Q1IQ1}Q20Q24Q20fKO2O2Q1AQ1DO1O2O2O2f0O3Q1rQ11Q1rQ1zQ1{Q1|Q1IQ1}Q20fMO2Q21O2S3eO2Q1{Q23Q1IQ1}Q20Q24Q20fMO2S3fO2Q1AQ1DO1O2S3gO2O2f0O3Q1?fqQ1rQ1yf1Q27Q28Q29Q2:fqQ2;Q2<Q2=Q15fqO1Q1IQ1}Q20fNO2Q21O2S3hO2S3iQ1IQ1}Q20Q24Q20fNO2S3jO2Q1AQ1DO1O2S3kO2Q1IQ1}Q2>Q24Q20Q3jO2S3lO2Q2>O2O2O2Q24Q2>Q3lO2O2S3mQ2AO2O1Q2BfrQ2CQ2:Q3mQ2DQ15Q3mO1Q19O2O2Q2EO2O2n0100000020101O2i2:2EgpB112:f1Q11Q1rQ1zQ1{Q1|Q1IQ1}Q20fLO2Q21O2O2Q1{Q23Q1IQ1}Q20Q24Q20fLO2O2Q1AQ1DO1O2O2O2S3nQ3NO3g02b9S3oQ12Q16Q12Q17Q18Q1IQ1JQ1LQ1:fNO1O2g03K:S3pQ3pQ3pQ1<fNO1Q20O2S3qQ20O2S3rQ2>O2S3sO2S3tQ1IQ1JQ1LQ1:Q1;fqO1O1S3uO2Q1<Q1;fqO1O1S3vO2S3wO2Q17Q18Q1IQ1IQ1JQ1AQ1CQ1BQ1jO1O1O1S3xQ3tO2Q19O2g031gS3yQ1>fqO1O1S3zO2Q1IQ1IQ1JQ3xQ3wO2Q12Q1Qf0Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q1dQ1eQ15fqO1O1S3{O1S3|Q3|Q3|Q3|Q1AQ1DO1Q19Q19Q19Q19Q19Q19n01121000P0000000000000000000000000000000000000000000000000000000000000000O2Q3zO2O2Q17Q11Q1QQ1IQ3zQ1=Q1>fqO1O1S3}O2S3~Q3~O3Q17Q18Q3zQ3zO2Q17Q18Q19Q1:fNO1O2Q17Q18Q19Q3sO2Q17Q18Q19Q3|O2g033CS40g034US41Q2;Q2<Q3iQ1IQ1}Q20g05;4S42Q2WfNO1Q1:fNO1g05<OS43fNO1g05=mS44Q1HfNO1Q20O2S45Q3qO5O2Q1AQ1DO1O2O2Q1IQ1}Q2>Q42Q2WfNO1Q1:fNO1Q43fNO1Q44Q45Q20O2Q3rO5O2Q2>O2O2g0364S46O2S47O1O2O2O2O2O2O2O2i2;1mpB012;g037QS48Q18Q1IQ1JQ1LQ1:fMO1O2Q3pQ3pQ3pQ1<fMO1Q20O2S49Q20O2S4:Q2>O2S4;O2S4<Q1IQ1JQ1LQ1:Q1;fpO1O1O2Q1<Q1;fpO1O1O2S4=O2S4>Q17Q18Q1IQ1IQ1JQ3xQ4<O2Q19O2Q3yQ1>fpO1O1S4?O2Q1IQ1IQ1JQ3xQ4=O2S4@Q19O2Q4?O2O2S4AQ17Q11Q1QQ1IQ4?Q1=Q1>fpO1O1O2S4BQ4BO3S4CQ17Q18Q4?Q4?O2S4DQ17Q18Q19Q1:fMO1O2S4EQ17Q18Q19Q4;O2S4FQ17Q18Q19Q1dQ1eQ15fpO1O1O1S4GO2S4HQ40Q41Q2;Q2<Q2=Q15fpO1Q3eO2S4IQ1IQ1}Q20Q42Q2WfMO1Q1:fMO1Q43fMO1Q44Q1HfMO1Q20O2S4JQ49O5S4KO2Q1AQ1DO1O2O2S4LQ1IQ1}Q2>Q42Q2WfMO1Q1:fMO1Q43fMO1Q44Q4JQ20O2Q4:O5O2Q2>O2O2Q46O2S4MO1S4NO2S4OO2S4PO2S4QO2S4RO2S4SO2S4TQ1QQ1QQ1QQ1QQ3<Q3=O1Q3>Q3=O1g039XS4UQ1QQ4UQ1Qg03:6S4VQ1Qf4O2f2Q3?Q1QO1O4S4Wf1Q4VQ1Qf3O2S4XO4S4YQ3@Q1QO1g03;PS4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1Qg03?MS4[Q1Qg03@0S4\Q1QQ3GQ1QQ1LO2S4]g03A6S4^Q1QQ1DO2S4_O3S4`Q4^Q1QQ1CQ1DO1O2S4aO3S4bg03I5S4cQ4[Q1QQ4\Q1QQ4]Q4^Q1QQ1BQ1DO1O2S4dO3Q4^Q1QQ1EO2S4eO3S4fO4Q3LO7S4gg030eS4hQ3DO1Q3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ4[Q1QQ4`g03Y:S4iQ1QQ4iQ1QQ4iQ1QQ4aQ3RO3Q3RO3Q3]O3O3S4jQ3IQ4fO4Q3LO7O8Q3MQ3OpB2126pB2127pB2128i2<4__x1pB012<i2=4__x2pB012=i2>4__x3pB012>i2?4__x4pB012?S4kQ1QQ1QQ1QQ1QQ11Q1QQ1IQ1JQ1Lf0O2f1O2S4lQ1IQ1JQ1Lf2O2f3O2O3S4mQ18Q1IQ1JQ1Lf1O2S4nQ3pQ3pQ3pf2Q20O2Q20O2Q2>O2O2Q1IQ1JQ1Lf3O2S4of4O2S4pO2pB1000pB112<pB112=pB112>pB112?S4qf0Q3vQ3uQ1<fNO1Q1:fNO1fHO5pB2129Q48Q4AQ4SQ1QQ1QQ1QQ1QQ1Qg03E?S4rQ3=g03E_g03FKS4sQ1Qg01UPS4tO2S4ug03G4S4vg03G`S4wQ1QQ4uQ4sQ1Qg01U1S4xQ4xQ4xQ4xQ4tO1O1O1S4yO1O2S4zO3g03HIS4{O2O2Q3<Q3=O1O3S4|Q3>Q3=O1Q4UQ1QQ4Wf1Q4UQ1QQ4VQ1Qf5O2f3Q3?Q1QO1O4O4S4}Q3@Q1QO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ4bQ4cQ4[Q1QQ4\Q1QQ4]Q4eO3Q4^Q1QQ1~O2S4~O3S50O4Q3LO7S51Q4hQ3DO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ3QQ3IQ4~O4Q3LO7S52Q4hQ3DO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ3QQ3IQ4eO4Q3LO7S53Q4hQ3DO1Q3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ4[Q1QQ4[Q1QQ4\Q1QQ3GQ1QQ3xO2S54Q4jO3Q3QO3Q4dO3Q3IQ4[Q1QQ4[Q1QQ4\Q1QQ54Q50O3Q3QO3Q4dO3S55O4Q3LO7O8O8O8Q3MQ3OpB2126pB2127pB2128pB012<pB012=pB012>pB012?i2@4__x5pB012@S56Q1QQ1QQ1QQ1QQ1QQ11Q1QQ4lQ4pO3S57Q18Q19f5O2S58Q58Q18Q1IQ1IQ1JQ3xQ1IQ4oQ3pQ3pQ3pf4Q20O2Q20O2Q2>O2S59O2O2Q19O2f5O2Q1IQ1IQ1JQ3xQ1IQ1JQ1Lf6O2f7O2O2Q19O2f5O2S5:O2pB1000pB1000pB1000pB112<pB112=pB112>pB112?pB112@S5;f0Q3vQ3uQ3zQ1<fNO1Q1:fNO1fHfffjO8pB2129Q48Q4CQ4RQ1QQ1QQ3<Q3=O1Q3>Q3=O1Q4UQ1QQ4VQ1Qf2O2S5<f1Q3?Q1QO1O4S5=Q3@Q1QO1Q3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ4[Q1QQ4_Q4aO3S5>Q4cQ5>O4Q3LO7Q3MQ3OpB2126pB2127pB2128pB012<pB012=S5?Q1QQ1QQ11Q1QQ1If0f1O2S5@Q5@O3pB112<pB112=S5Af0Q3}Q3zO2pB2129Q48Q4DQ4QQ1QQ3<Q3=O1Q3>Q3=O1Q4VQ1Qf1O2S5BQ3@Q1QO1Q3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ4_Q3IQ4_O4Q3LO7Q3MQ3OpB2126pB2127pB2128pB012<S5CQ1QQ18f0f0O2pB112<S5Df0Q3zO1pB2129Q48Q4EQ4PQ1QQ1QQ3<Q3=O1Q3>Q3=O1Q5=Q3@Q1QO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ3QQ3IQ4aO4Q3LO7S5EQ4hQ3DO1Q3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ3QQ3IQ4_O4Q3LO7S5FO8S5GQ4hQ3DO1Q5GO8Q3MQ3OpB2126pB2127pB2128pB012<pB012=S5HQ1QQ1QQ18Q19f1O2S5IQ5IpB1000Q18Q19f2O2S5JQ5JpB1000pB1000pB112<pB112=S5Kf0Q3uQ1:fNO1f@fjO4pB2129Q48Q4FQ4OQ1QQ1QQ1QQ3<Q3=O1Q3>Q3=O1Q4UQ1QQ5<f1Q4XO4S5LQ3@Q1QO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ3HQ3IQ4_O4Q3LO7S5MQ4hQ3DO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ3QQ3IQ4dO4Q3LO7S5NQ4hQ3DO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ5EQ4hQ3DO1Q3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ3QQ3IQ4iQ1QQ4iQ1QQ4iQ1QQ4_Q3RO3S5OQ3RO3S5PQ3]O3S5QO4Q3LO7O8O8O8Q3MQ3OpB2126pB2127pB2128pB012<pB012=pB012>S5RQ1QQ1QQ1QQ18Q1vf0O2S5SQ18Q19f3O2S5TQ5TQ18Q19Q3pQ3pQ3pf3Q20O2S5UQ20O2S5VQ2>O2S5WO2pB1000pB1000pB1000pB112<pB112=pB112>S5Xf0Q3vQ3uQ1<fNO1f:fffjO6pB2129Q48Q4HQ4NQ1QQ3<Q3=O1Q3>Q3=O1Q5BQ3@Q1QO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ5FQ4hQ3DO1Q5FO8Q3MQ3OpB2126pB2127pB2128pB012<S5YQ1QQ18Q19f0O2S5ZQ5IpB1000pB112<S5[f0Q3|fXO2pB2129Q48Q11Q12Q46Q36O3S5\Q17Q18Q19g03I\S5]Q3{O1S5^O2Q18Q3pQ1IQ3|g03KWS5_Q1AQ1DO1Q5^O2O2Q1AQ1DO1O2Q3xO2O2pB1000Q1mQ11Q12Q46Q37O3S5`Q1mQ11Q12Q46Q38O3S5aQ11Q12Q46Q39O3S5bO2S5cO2S5dQ18Q3|Q3xO2pB1000Q5\Q2NQ12Q46Q12Q12p-0f0g03LSS5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eg01ZGS5fQ5eQ5en0112;000P0000000000000000000000000000000000000000000000000000000000000000i2A1epB012AS5gg03M0S5hQ36f0O6Q5eg03MLS5iQ17Q18Q19Q5]Q1eQ15frO1O1S5jO1S5kO2Q18Q3pQ1IQ1dQ5jO1S5lQ5_Q1AQ1DO1Q5kO2O2Q1AQ1DO1O2Q3xO2O2f0O2i2B1HpB212Bi2C3HXvpB012CQ5dQ1mQ5`Q5cQ18Q5lQ3xO2f0Q5`Q11g03MkS5mg03NQS5nQ1dQ1eQ15fsO1O1O1S5oQ3xO2g03O2S5pO3Q2NQ12Q46Q5gQ5hQ37f1O6Q5eQ5iQ5ef0O2S5qi2D2H0pB212DpB012BQ18Q5oQ3xO2epB012Cf0O1Q5cQ1mQ5aQ5bQ18Q1dQ1eQ15ftO1O1O1Q3xO2f0Q5aQ11Q5mQ5nQ1dQ1eQ15fuO1O1O1S5rQ3xO2Q5pO3S5sQ2NQ12Q46Q5gQ5hQ38f1O6Q5eQ5qpB212DpB012BQ18Q5rQ3xO2S5tepB012Cf0O1Q5bQ5sQ2NQ12Q46Q5gQ5hQ39f1O6Q5eQ5qpB212DpB012BQ5tepB012Cf0O1n200100000021100011000pB012Bf0O1n200100000021100011000pB012BO4Q17Q11Q12Q13Q14Q4MO1O1S5uQ36O3Q17Q18Q19Q5]Q1eQ47O1S5vO1S5wO2Q18Q3pQ1IQ1dQ5vO1S5xQ5_Q1AQ1DO1Q5wO2O2Q1AQ1DO1O2Q3xO2O2pB1000Q1mQ11Q12Q5uQ37O3Q1mQ11Q12Q5uQ38O3Q11Q12Q5uQ39O3O2O2Q18Q5xQ3xO2pB1000O2eQ4NeO4O4O4O4O4O4O4Q17Q4>Q4TO2eQ13Q14Q15fpO1O1O1S5yfmO6Q17Q18Q1IQ1JQ1LQ1:Q1;Q28Q29Q2:fpQ2;Q4LQ1IQ1}Q2>Q42Q2WQ4KO1Q1:Q4KO1Q43Q4KO1Q44Q1HQ4KO1Q20O2Q3pQ1<Q4KO1Q20O2O5S5zO2Q2>O2O2O2Q42Q2WQ5zO1Q1:Q5zO1Q43Q5zO1Q44Q1HQ5zO1Q2>O2Q3pQ1<Q5zO1Q2>O2O5O2Q2AO2S5{O1S5|O1S5}O2Q1<Q5|O1S5~O2S60Q4=O2Q17Q18Q1IQ1IQ1JQ3xQ60O2Q12Q1QQ13Q14Q15Q5{O1S61O1O1Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q1dQ1eQ61O1O1S62Q62Q62Q62Q1AQ1DO1Q19Q19Q19Q19Q19Q19n01121000P0000000000000000000000000000000000000000000101010100000000000000O2Q3yQ1>Q5{O1S63O1S64O2Q1IQ1IQ4@Q12Q1QQ5yQ19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q4GQ4GQ4GQ4GQ1AQ1DO1Q19Q19Q19Q19Q19Q19n01121000P0000000000000000000000000000000000000000000000000000000000000000O2Q4?O2O2Q17Q11Q1QQ1IQ64Q1=Q63O1O2Q4BO3Q17Q18Q4?Q64O2Q17Q18Q19Q5}O2Q17Q18Q19Q5~O2Q17Q18Q19Q62O2Q40Q61O1O2O2O2O2O2O2O2eg03OXS65fpQ28Q29Q2:fpQ2;Q2<Q4IQ3gO2Q1IQ1}Q2>Q24Q20Q3fO2S66O2Q2>O2O2O2Q24Q2>Q66O2O2Q2AO2S67O2eQ1?fpQ27Q67O1O2epB012:Q11Q1rQ3nQ1tO3Q1rQ1rQ17Q11Q1rQ1zf1f0O2Q1tO3Q17Q11Q1rf2Q1tO3S68Q11Q1rf1Q1tO3S69O2pB1000S6:Q17Q69Q11Q1rf0Q1tO3O2Q11Q1rQ1zf2f1O2Q1tO3S6;pB1000Q6;Q17Q11Q1rf3Q1tO3Q68O2pB1000g05>Mf1f0O2f1n2001000000120000000i2E2b2pB012Ei2F2b1pB012FQ1rQ1rQ6:pB112EpB112Ff0Q1{Q1|Q3hO2S6<Q1{Q23Q3kO2S6=f1O3Q17Q11Q1rQ6<Q1tO3Q11Q1rQ6=Q1tO3O2Q17Q11Q1rQ1{Q1|Q1IQ1}Q20fOO2Q21O2O2Q1tO3Q11Q1rQ1{Q23Q1IQ1}Q20Q24Q20fOO2O2Q1AQ1DO1O2O2Q1tO3Q1?fsQ2BftQ2CQ2:Q29Q2:fsQ2;Q2<Q2=Q15fsO1Q1IQ1}Q20fPO2Q21O2O2Q1IQ1}Q20Q24Q20fPO2S6>O2Q1AQ1DO1O2O2Q1IQ1}Q2>Q24Q20Q6>O2S6?O2Q2>O2O2O2Q24Q2>Q6?O2O2S6@Q2DQ15Q6@O1Q19O2O2Q2EO2O2O2f0Q11Q1rQ1{Q1|Q1IQ1}Q20fQO2Q21O2O2Q1tO3Q11Q1rQ1{Q23Q1IQ1}Q20Q24Q20fRO2O2Q1AQ1DO1O2O2Q1tO3Q1QQ1QQ17Q11Q1rQ1{f1f0O2Q1tO3Q18f1f2O2pB1000S6AQ18f0f1O2Q11Q1rQ1{f2f1O2Q1tO3S6BpB1000Q6BQ18f2f3O2pB1000g05>nf1f0O2f1n2001000000120000000i2G1ypB012GpB0121S6CQ1QQ1QQ6ApB112GpB1121S6Df0Q1|Q1IQ1}Q20fTO2Q21O2S6Ef2O3Q18Q6EQ1|O2Q6CQ6Df0Q23Q1IQ1}Q20Q24Q20fVO2O2Q1AQ1DO1O2S6Ff3O3Q18Q6FQ23O2g03ddfzQ2CQ2:Q29Q2:fzQ2;Q2<Q2=Q15fzO1Q1IQ1}Q20fWO2Q21O2S6GO2Q1IQ1}Q20Q24Q20fWO2S6HO2Q1AQ1DO1O2S6IO2Q1IQ1}Q2>Q24Q20Q6HO2S6JO2Q2>O2S6KO2O2Q24Q2>Q6JO2O2S6LQ2DQ15Q6LO1Q19O2O2Q2EO2S6MfyQ10fzO1eQ10fzO1efMQ11Q2VQ2WfWO1Q2WQ1;fzO1O1S6NO3eQ11Q2VQ2WQ1;Q6MO1S6OO1Q6NO3eQ5HQ5Kf0Q1:Q1;f{O1O1S6PQ1:fXO1fJftO4pB2129Q18Q19Q1:fWO1O2eQ18Q19Q1:Q6OO1S6QO2eQ1QQ1QQ17Q18Q19Q44f1f0O2O2Q5JpB1000Q5IQ18Q19Q44f2f1O2O2pB1000S6RQ5JQ18Q19Q44f3f2O2O2pB1000g05?Nf1f0O2f0n2001000000120000000pB0125i2H1apB012HS6SQ1QQ1QQ6RpB1125pB112HS6Tf0Q44Q44Q1HfXO1Q20O2S6UQ20O2S6VQ2>Q6SQ6Tf0Q44Q1HfYO1Q20O2S6WQ20Q6SQ6Tf0Q1HfZO1Q20fGfofrQ1Qg01\EQ18Q19Q2WQ1;f~O1f0O2S6XO2Q1hQ6XQ1lO2g01^<S6Yf~f}f0O3O3pB0120O3O3pB212BO3pB212BO3pB212BQ18Q19Q44Q44Q44Q1HfWO1Q20O2S6ZQ20O2S6[Q2>O2S6\O2eQ18Q19Q1HQ6OO1S6]O2eQ5RQ5Xf0Q1<Q1;f{O1O1S6^Q6PQ1<fXO1fDfpftO6S6_pB2129Q18Q19Q3pQ3pQ3pQ1<fWO1Q20O2S6`Q20O2S6aQ2>O2S6bO2eQ18Q19Q1<Q6OO1S6cO2eQ1QQ1QQ1QQ3<Q3=O1Q3>Q3=O1Q5LQ3@Q1QO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ4_Q3IQ3GQ1QQ1GO2S6dO4Q3LO7Q4hQ3DO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ5NQ4hQ3DO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ5EQ4hQ3DO1Q3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ5QQ3IQ6dO4Q3LO7O8O8O8Q3MQ3OpB2126pB2127pB2128pB012<pB012=pB012>Q1QQ1QQ1QQ18f0Q1GO2Q5TQ5TQ18Q5WQ1GO2pB1000pB1000pB1000pB112<pB112=pB112>f0Q6^Q6PQ1<fXO1fAfpftO6pB2129Q18Q6bQ1GO2eQ18Q6cQ1GO2eQ4kQ4qf0Q6^Q6PQ1<fXO1Q1:fXO1fRO5pB2129Q18Q1IQ1JQ1LQ1:fWO1O2Q6bO2Q1IQ1JQ1LQ1:Q1;fzO1O1O2Q1<Q1;fzO1O1O2S6eO2eQ18Q1IQ1JQ1LQ6QO2Q6cO2Q6eO2efnQ18Q19Q1=Q1>fzO1O1S6fO2eQ18Q19Q1=Q1>Q6MO1O1S6gO2eg03fLS6hQ1QQ18g03g:Q1QQ18g03goO3S6iQ6fO4Q18Q6fQ6fO2eQ18Q6gQ6fO2efiQ11Q1QQ1RQ1SQ15fzO1O1S6jO1Q1AQ1DO1O3eQ11Q1QQ1RQ1SQ15Q6MO1S6kO1S6lO1Q1AQ1DO1O3efhQ1TQ1UQ6jO1S6mO1eQ1TQ1UQ6lO1S6nO1eQ1xQ2Vg041PS6oQ1]Q15fzO1O1S6pO1S6qO2Q11Q2VQ6qQ6qO3eQ11Q2VQ6oQ1]Q6kO1S6rO1Q6qO3eQ1xQ1QQ1\Q6pO1S6sO2Q11Q1QQ6sQ6sO3eQ11Q1QQ1\Q6rO1Q6sO3eQ1xQ1QQ1aQ6pO1S6tO2Q11Q1QQ6tQ6tO3eQ11Q1QQ1aQ6rO1Q6tO3eQ1xQ1QQ1`Q6pO1S6uO2Q11Q1QQ6uQ6uO3eQ11Q1QQ1`Q6rO1Q6uO3efgQ1VQ1Wg042lS6vg01UoS6wQ6vQ6KQ1ZQ6vQ6wQ6vQ6wQ1XQ15fzO1O1S6xO1Q6GQ1[Q6xO1Q1YQ6xO1Q1WQ6xO1g044IS6yQ6xO1O6S6zO1Q1ZQ6zO1Q6IQ1YQ6zO1Q1WQ6zO1Q6yQ6zO1O6S6{O1Q1[Q6{O1Q1YQ6{O1Q1WQ6{O1Q6yQ6{O1O6S6|O1Q1ZQ6|O1Q1[Q6|O1Q19Q1WQ6|O1Q6yQ6|O1O6S6}O1O1eQ1VQ1WQ1XQ6kO1S6~O1O1eQ6hQ1QQ18Q6iQ19O4Q18Q19Q1YQ6}O1O2eQ18Q19Q1YQ6~O1O2ep-0Q1QQ1QQ1QQ3<Q3=O1Q3>Q3=O1Q5LQ3@Q1QO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3Eg03a@S70Q3BQ1QO1Q3CQ3DQ3DQ3EQ5Fg04HgS71Q3BQ1QO1Q3CQ3DQ3DQ3Ef5O6O7S72Q4hQ3DO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ5NQ4hQ3DO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ5EQ4hQ3DO1Q3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ3QQ3IQ4[Q1QQ4_Q3GQ1QQ21O2S73O3S74O4Q3LO7O8O8O8Q3MQ3OpB2126pB2127pB2128pB012<pB012=pB012>i2I4__p1pB012Ip-0Q1QQ1QQ1QQ17Q5Zf3O2S75Q5TQ5TQ18Q19Q1If3Q21O2S76O2pB1000pB1000pB1000pB112<pB112=pB112>pB112If0Q1hQ1}Q20fXO2S77Q3JO2Q6^Q6PQ77f@fpftO7pB2129Q18Q19Q1ZQ6}O1O2eQ18Q19Q1ZQ6~O1O2ep-0Q1QQ1QQ1QQ3<Q3=O1Q3>Q3=O1Q5LQ3@Q1QO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ72Q4hQ3DO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ5NQ4hQ3DO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ5EQ4hQ3DO1Q3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ3QQ3IQ4[Q1QQ4_Q3GQ1QQ1AQ1DO1O2S78O3S79O4Q3LO7O8O8O8Q3MQ3OpB2126pB2127pB2128pB012<pB012=pB012>pB012Ip-0Q1QQ1QQ1QQ75Q5TQ5TQ18Q19Q1If3Q1AQ1DO1O2S7:O2pB1000pB1000pB1000pB112<pB112=pB112>pB112If0Q1hQ1}Q20Q24Q20fXO2S7;O2S7<Q3JO2Q6^Q6PQ7<f?fpftO7pB2129Q18Q19Q1[Q6}O1O2eQ18Q19Q1[Q6~O1O2efaQ18Q19Q1dQ1eQ15fzO1O1O1O2eQ18Q19Q1dQ1eQ6kO1O1O2ef`Q1QQ17Q18Q19Q1fQ1>f{O1f0O2S7=O2Q1hQ7=Q1lO2O2pB1120eQ1QQ17Q18Q19Q1fQ1>Q2CQ2:Q29Q2:f{Q2;Q2<Q2=Q15f{O1Q1IQ77Q21O2S7>O2S7?Q1IQ7<Q1AQ1DO1O2S7@O2Q1IQ1}Q2>Q24Q20Q7;O2S7AO2Q2>O2S7BO2O2Q24Q2>Q7AO2O2S7CQ2DQ15Q7CO1Q19O2O2Q2EO2S7DO1f0O2S7EO2Q1hQ7EQ1lO2O2pB1120ef^Q18Q6fQ1pfzO1O2eQ18Q6gQ1pQ6MO1S7FO2ef]Q18Q1pfzO1Q1PO2eQ18Q7FQ1PO2eQ1xQ1Qg045fS7GfzO1O2Q11Q1QQ7GfzO1Q7GfzO1O3eQ11Q1QQ7GQ6MO1Q7GfzO1O3eg05@5S7HQ6[Q6aQ2>Q7HQ6ZQ6`Q20Q7HQ1HfWO1Q1<fWO1Q20g047AfWg05A\Q1vQ1;fzO1Q2IfWO1Q1QQ6Yf{fzf0O3Q17Q18Q19Q2WQ1;f{O1f0O2S7IO2Q1hQ7IQ1lO2O2epB0120g04=<fzfyO2fVO6g04:@fWO1eO2Q1QQ1QQ1QQ3<Q3=O1Q3>Q3=O1Q5LQ3@Q1QO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ5MQ4hQ3DO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ5NQ4hQ3DO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ5EQ4hQ3DO1Q70Q3BQ1QO1Q3CQ3DQ3DQ3EQ3SQ3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ3RQ3IQ4_O4Q3LO7O7O8O8O8Q3MQ3OpB2126pB2127pB2128pB012<pB012=pB012>Q1QQ1QQ1QQ5SQ5TQ5TQ17Q3TQ18Q20f3O2O2pB1000pB1000pB1000pB112<pB112=pB112>Q6_pB2129O5Q1QQ1QQ1QQ3<Q3=O1Q3>Q3=O1Q5LQ3@Q1QO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ5MQ4hQ3DO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ5NQ4hQ3DO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ5EQ4hQ3DO1Q70Q3BQ1QO1Q3CQ3DQ3DQ3EQ3SQ3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ3RQ3IQ5OO4Q3LO7O7O8O8O8Q3MQ3OpB2126pB2127pB2128pB012<pB012=pB012>Q1QQ1QQ1QQ5SQ5TQ5TQ17Q3TQ18Q20Q5UO2O2pB1000pB1000pB1000pB112<pB112=pB112>Q6_pB2129O5Q1QQ1QQ1QQ3<Q3=O1Q3>Q3=O1Q5LQ3@Q1QO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ5MQ4hQ3DO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ5NQ4hQ3DO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ5EQ4hQ3DO1Q70Q3BQ1QO1Q3CQ3DQ3DQ3EQ3^Q3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ3]Q3IQ5PO4Q3LO7O7O8O8O8Q3MQ3OpB2126pB2127pB2128pB012<pB012=pB012>Q1QQ1QQ1QQ5SQ5TQ5TQ17Q3_Q18Q2>Q5VO2O2pB1000pB1000pB1000pB112<pB112=pB112>Q6_pB2129O5Q1hQ6\Q3WQ3XQ6bO2O2eQ1hQ6]Q3WQ3XQ6cO2O2ef\Q1qQ6mO1eQ1qQ6nO1eQ1xQ1rQ1sQ6pO1S7JO2Q11Q1rQ7JQ7JO3eQ11Q1rQ1sQ6rO1Q7JO3eOMQ10Q6MO1g04DFf{Q7DQ2Bf|Q7DO2Q3oQ12Q16Q12Q17Q18Q1IQ1JQ1LQ1:fYO1O2Q3pQ3pQ3pQ1<fYO1Q20O2S7KQ20O2S7LQ2>O2S7MO2S7NQ1IQ1JQ1LQ1:Q1;f|O1O1S7OO2Q1<Q1;f|O1O1S7PO2S7QO2Q17Q18Q1IQ1IQ1JQ3xQ7NO2Q19O2Q3yQ1>f|O1O1S7RO2Q1IQ1IQ1JQ3xQ7QO2Q12Q1Qf0Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q1dQ1eQ15f|O1O1S7SO1S7TQ7TQ7TQ7TQ1AQ1DO1Q19Q19Q19Q19Q19Q19n01121000P0000000000000000000000000000000000000000000000000000000000000000O2Q7RO2O2Q17Q11Q1QQ1IQ7RQ1=Q1>f|O1O1S7UO2S7VQ7VO3Q17Q18Q7RQ7RO2Q17Q18Q19Q1:fYO1O2Q17Q18Q19Q7MO2Q17Q18Q19Q7TO2Q40Q41Q2DQ2;Q2<Q2=Q15f|O1Q1IQ1}Q20fYO2S7WQ21O2S7XO2S7YQ1IQ1}Q20Q42Q2WfYO1Q1:fYO1Q43fYO1Q6WQ7KO5O2Q1AQ1DO1O2O2Q1IQ1}Q2>Q42Q2WfYO1Q1:fYO1Q43fYO1Q44Q6WQ20O2Q7LO5O2Q2>O2O2Q19O2Q2EO2S7ZO1O2O2O2O2O2O2O2pB012;Q48Q18Q1IQ1JQ1LQ1:fXO1O2Q3pQ3pQ3pQ1<fXO1Q20O2S7[Q20O2S7\Q2>O2S7]O2S7^Q1IQ1JQ1LQ6PO2Q6^O2S7_O2S7`Q17Q18Q1IQ1IQ1JQ3xQ7^O2Q19O2Q3yQ1>f{O1O1S7aO2Q1IQ1IQ1JQ3xQ7_O2S7bQ19O2Q7aO2O2S7cQ17Q11Q1QQ1IQ7aQ1=Q1>f{O1O1O2S7dQ7dO3S7eQ17Q18Q7aQ7aO2S7fQ17Q18Q19Q1:fXO1O2S7gQ17Q18Q19Q7]O2S7hQ17Q18Q19Q1dQ1eQ15f{O1O1O1S7iO2S7jQ40Q41Q2DQ2;Q2<Q7?Q1IQ1}Q20Q42Q2WfXO1Q1:fXO1Q43fXO1Q6UQ7[O5S7kO2Q1AQ1DO1O2O2S7lQ1IQ1}Q2>Q42Q2WfXO1Q1:fXO1Q43fXO1Q6VQ7\O5O2Q2>O2O2Q19O2Q2EO2S7mO1S7nO2S7oO2S7pO2S7qO2S7rO2S7sO2S7tQ4kQ4qf0Q7PQ7OQ1<fYO1Q1:fYO1fSO5pB2129Q48Q7cQ7sQ56Q5;f0Q7PQ7OQ7RQ1<fYO1Q1:fYO1fSfqfuO8pB2129Q48Q7eQ7rQ5?Q5Af0Q7UQ7RO2pB2129Q48Q7fQ7qQ5CQ5Df0Q7RO1pB2129Q48Q7gQ7pQ5HQ5Kf0Q7OQ1:fYO1fKfuO4pB2129Q48Q7hQ7oQ5RQ5Xf0Q7PQ7OQ1<fYO1fEfqfuO6pB2129Q48Q7jQ7nQ5YQ5[f0Q7TfcO2pB2129Q48Q11Q12Q2EQ36O3S7uQ17Q18Q19Q5]Q7SO1S7vO2Q18Q3pQ1IQ7TQ5_Q1AQ1DO1Q7vO2O2Q1AQ1DO1O2Q3xO2O2pB1000Q1mQ11Q12Q2EQ37O3S7wQ1mQ11Q12Q2EQ38O3S7xQ11Q12Q2EQ39O3S7yO2S7zO2S7{Q18Q7TQ3xO2pB1000Q7uQ2NQ12Q2EQ12Q12p-0f0Q5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5fQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5en0112;000P0000000000000000000000000000000000000000000000000000000000000000pB012AS7|Q5hQ36f0O6Q5eQ5iQ17Q18Q19Q5]Q1eQ15f}O1O1S7}O1S7~O2Q18Q3pQ1IQ1dQ7}O1S80Q5_Q1AQ1DO1Q7~O2O2Q1AQ1DO1O2Q3xO2O2f0O2pB212BpB012CQ7{Q1mQ7wQ7zQ18Q80Q3xO2f0Q7wQ11Q5mQ5nQ1dQ1eQ15f~O1O1O1S81Q3xO2Q5pO3Q2NQ12Q2EQ7|Q5hQ37f1O6Q5eQ5qpB212DpB012BQ18Q81Q3xO2epB012Cf0O1Q7zQ1mQ7xQ7yQ18Q1dQ1eQ15p+01@O1O1O1Q3xO2f0Q7xQ11Q5mQ5nQ1dQ1eQ15p+01AO1O1O1S82Q3xO2Q5pO3S83Q2NQ12Q2EQ7|Q5hQ38f1O6Q5eQ5qpB212DpB012BQ18Q82Q3xO2S84epB012Cf0O1Q7yQ83Q2NQ12Q2EQ7|Q5hQ39f1O6Q5eQ5qpB212DpB012BQ84epB012Cf0O1n200100000021100011000pB012Bf0O1n200100000021100011000pB012BO4Q17Q11Q12Q13Q14Q7mO1O1S85Q36O3Q17Q18Q19Q5]Q1eQ7ZO1S86O1S87O2Q18Q3pQ1IQ1dQ86O1S88Q5_Q1AQ1DO1Q87O2O2Q1AQ1DO1O2Q3xO2O2pB1000Q1mQ11Q12Q85Q37O3Q1mQ11Q12Q85Q38O3Q11Q12Q85Q39O3O2O2Q18Q88Q3xO2pB1000O2eQ7neO4O4O4O4O4O4O4Q17Q7`Q7tO2eQ13Q14Q15f{O1O1O1S89fxO6Q17Q18Q1IQ1JQ1LQ1:Q1;Q2CQ2:Q29Q2:f{Q2;Q7lQ1IQ1}Q2>Q42Q2WQ7kO1Q1:Q7kO1Q43Q7kO1Q44Q1HQ7kO1Q20O2Q3pQ1<Q7kO1Q20O2O5S8:O2Q2>O2O2O2Q42Q2WQ8:O1Q1:Q8:O1Q43Q8:O1Q44Q1HQ8:O1Q2>O2Q3pQ1<Q8:O1Q2>O2O5O2S8;Q2DQ15Q8;O1Q19O2O2Q2EO2S8<O1S8=O1S8>O2Q1<Q8=O1S8?O2S8@Q7_O2Q17Q18Q1IQ1IQ1JQ3xQ8@O2Q12Q1QQ13Q14Q15Q8<O1S8AO1O1Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q1dQ1eQ8AO1O1S8BQ8BQ8BQ8BQ1AQ1DO1Q19Q19Q19Q19Q19Q19n01121000P0000000000000000000000000000000000000000000101010100000000000000O2Q3yQ1>Q8<O1S8CO1S8DO2Q1IQ1IQ7bQ12Q1QQ89Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q7iQ7iQ7iQ7iQ1AQ1DO1Q19Q19Q19Q19Q19Q19n01121000P0000000000000000000000000000000000000000000000000000000000000000O2Q7aO2O2Q17Q11Q1QQ1IQ8DQ1=Q8CO1O2Q7dO3Q17Q18Q7aQ8DO2Q17Q18Q19Q8>O2Q17Q18Q19Q8?O2Q17Q18Q19Q8BO2Q40Q8AO1O2O2O2O2O2O2O2eQ65f{Q7DO2eg05C>f|Q7Df0g05D\Q7DQ1xQ12Q2EO2S8EQ11Q12Q33Q7DO1Q2EO3eQ1QQ17Q5ZQ1hf0Q19O2O2S8Fp-0Q1QQ3<Q3=O1Q3>Q3=O1Q4UQ1QQ3?Q1QO1f1Q4UQ1QQ4UQ1QQ3?Q1QO1f1Q4UQ1QQ5Bf1Q3?Q1QO1O4O4f1Q3?Q1QO1O4O4Q3@Q1QO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ70Q3BQ1QO1Q3CQ3DQ3DQ3EQ3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ3QQ3IQ4^Q1QQ1BQ1CQ1~O1O1O2S8GO4Q3LO7Q3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ8Gg03`YS8HQ3QO4Q3LO7O7Q4hQ3DO1Q71Q3BQ1QO1Q3CQ3DQ3DQ3Ef3O6O8Q3MQ3OpB2126pB2127pB2128pB012<pB012Ip-0Q1QQ8Ff2pB1000pB112<pB112If0Q17Q18Q19Q1WQ1XQ15f~O1O1g00DBS8If2O1O2S8JO2Q18Q8JQ1AQ1MO1S8KO2O2f2f1O3pB2129i2J3Hh0pB012Ji2K1hpB012KQ1QQ17Q5ZQ1hf0Q1YQ6vQ6wQ6vQ1IQ1}Q2>Q24Q20Q24Q20fYO2S8LO2S8MO2Q2>O2S8NQ1ZQ6vQ6wQ6vQ6wQ1XQ15f|O1O1S8OO1Q7XQ1[Q8OO1Q1YQ8OO1Q1WQ8OO1Q6yQ8OO1O6S8PO1Q1ZQ8PO1Q1IQ1}Q20Q8LO2S8QQ1AQ1DO1O2S8RQ1YQ8PO1Q1WQ8PO1Q6yQ8PO1O6S8SO1Q1[Q8SO1Q1YQ8SO1Q1WQ8SO1Q6yQ8SO1O6S8TO1Q1ZQ8TO1Q1[Q8TO1Q19Q1WQ8TO1Q6yQ8TO1O6O1O2O2Q17Q18Q19Q1WQ6vQ6wQ6vQ1IQ1}Q2>Q24Q20Q24Q20fZO2S8UO2S8VO2Q2>O2S8WQ1ZQ6vQ6wQ6vQ6wQ1XQ15f}O1O1S8XO1Q1IQ1}Q20fZO2Q21O2S8YQ1[Q8XO1Q1YQ8XO1Q1WQ8XO1Q6yQ8XO1O6S8ZO1Q1ZQ8ZO1Q1IQ1}Q20Q8UO2Q1AQ1DO1O2S8[Q1YQ8ZO1Q1WQ8ZO1Q6yQ8ZO1O6S8\O1Q1[Q8\O1Q1YQ8\O1Q1WQ8\O1Q6yQ8\O1O6S8]O1Q1ZQ8]O1Q1[Q8]O1Q19Q1WQ8]O1Q6yQ8]O1O6Q8If1O1O2S8^O2Q18Q8^Q8KO2O2pB1000pB112KeQ1QQ17Q5ZQ1hf0Q1YQ1XQ15Q2CQ2:Q29Q2:f|Q2;Q2<Q7YQ8RO2Q8NO2O2Q24Q2>Q8MO2O2S8_Q2DQ15Q8_O1Q19O2O2Q2EO2O1O1O1O2O2Q17Q18Q19Q1WQ1XQ15Q2CQ2:Q29Q2:f}Q2;Q2<Q2=Q15f}O1Q8YO2Q8[O2Q8WO2O2Q24Q2>Q8VO2O2S8`Q2DQ15Q8`O1Q19O2O2Q2EO2O1O1Q8If1O1O2S8aO2Q18Q8aQ8KO2O2pB1000pB112KeS8bQ1QQ1QQ1QQ3<Q3=O1Q3>Q3=O1Q5LQ3@Q1QO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ70Q3BQ1QO1Q3CQ3DQ3DQ3EQ5FQ3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ4_Q8HQ3KO4Q3LO7O7S8cQ4hQ3DO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ5NQ4hQ3DO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ5EQ4hQ3DO1Q70Q3BQ1QO1Q3CQ3DQ3DQ3EQ3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ3QQ8HQ74O4Q3LO7Q3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ74Q3IQ3GQ1QQ1AQ1CQ1CQ1CQ1CQ1CQ1FO1O1O1O1O1O1S8dO2O4Q3LO7O7O8O8O8Q3MQ3OpB2126pB2127pB2128pB012<pB012=pB012>Q1QQ1QQ1QQ17Q5ZQ1hf0Q3JO2O2S8eQ5TQ5TQ17Q1hQ19Q76O2Q18Q76Q8dO2O2pB1000pB1000pB1000pB112<pB112=pB112>f0Q7PQ7OQ7WfAfqfuO6pB2129Q17Q1hQ19Q1ZQ6vQ6wQ6vQ7BQ1ZQ6vQ6wQ6vQ6wQ1XQ15f{O1O1S8fO1Q7>Q1[Q8fO1Q1YQ8fO1Q1WQ8fO1Q6yQ8fO1O6S8gO1Q1ZQ8gO1Q7@Q1YQ8gO1Q1WQ8gO1Q6yQ8gO1O6S8hO1Q1[Q8hO1Q1YQ8hO1Q1WQ8hO1Q6yQ8hO1O6S8iO1Q1ZQ8iO1Q1[Q8iO1Q19Q1WQ8iO1Q6yQ8iO1O6S8jO1S8kO2Q18Q8kQ8dO2O2eQ17Q1hQ19Q1ZQ1XQ15Q7DO1S8lO1S8mO1S8nO2Q18Q8nQ8dO2O2eS8oQ1QQ1QQ1QQ3<Q3=O1Q3>Q3=O1Q5LQ3@Q1QO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ8cQ4hQ3DO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ5NQ4hQ3DO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ5EQ4hQ3DO1Q70Q3BQ1QO1Q3CQ3DQ3DQ3EQ3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ3QQ8HQ79O4Q3LO7Q3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ79Q3IQ3KO4Q3LO7O7O8O8O8Q3MQ3OpB2126pB2127pB2128pB012<pB012=pB012>Q1QQ1QQ1QQ8eQ5TQ5TQ17Q1hQ19Q7:O2Q18Q7:Q3JO2O2pB1000pB1000pB1000pB112<pB112=pB112>f0Q7PQ7OQ8Qf@fqfuO6pB2129Q17Q1hQ19Q1[Q8jO1S8pO2Q18Q8pQ3JO2O2eQ17Q1hQ19Q1[Q8mO1S8qO2Q18Q8qQ3JO2O2eS8rp-0p-0Q1QQ1QQ1QQ1QQ3<Q3=O1Q3>Q3=O1Q4YQ3@Q1QO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ4[Q1QQ4aQ78O3S8sQ3IQ3GQ1QQ23O2O4Q3LO7S8tQ4hQ3DO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ74Q3IQ3GQ1QQ1|O2O4Q3LO7S8uQ4hQ3DO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ70Q3BQ1QO1Q3CQ3DQ3DQ3EQ5EQ71Q3BQ1QO1Q3CQ3DQ3DQ3Ef6O6O7Q4hQ3DO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ70Q3BQ1QO1Q3CQ3DQ3DQ3EQ5FQ71Q3BQ1QO1Q3CQ3DQ3DQ3Ef7O6O7Q4hQ3DO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ53Q4hQ3DO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ5NQ4hQ3DO1Q70Q3BQ1QO1Q3CQ3DQ3DQ3EQ70Q3BQ1QO1Q3CQ3DQ3DQ3EQ3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ73Q3IQ74O4Q3LO7Q8uO7Q70Q3BQ1QO1Q3CQ3DQ3DQ3EQ3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ78Q3IQ8sO4Q3LO7Q8tO7O7O8O8O8O8O8O8Q3MQ3OpB2126pB2127pB2128pB012<pB012=pB012>pB012?pB012Ii2L4__p2pB012Lp-0p-0Q1QQ1QQ1QQ1QQ18Q1If1Q1AQ1DO1O2Q23O2Q18Q1If1Q21O2Q1|O2Q17Q5Tf6O2Q17Q5Tf8O2Q18Q19f7O2S8vQ8vQ17Q17Q18Q21Q1If6Q21O2S8wO2Q18Q8wQ1|O2O2Q17Q18Q1AQ1DO1Q1If7Q1AQ1DO1O2S8xO2Q18Q8xQ23O2O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB112<pB112=pB112>pB112?pB112IpB112Lf0Q1hQ7WQ3JO2Q1hQ8QQ3JO2Q7PQ7OQ8QQ7Wf2f4f@fAfqfuO<pB2129Q17Q17Q18Q21Q8kO2Q18Q8kQ1|O2O2Q17Q18Q1AQ1DO1Q8pO2Q18Q8pQ23O2O2O2eQ17Q17Q18Q21Q8nO2Q18Q8nQ1|O2O2Q17Q18Q1AQ1DO1Q8qO2Q18Q8qQ23O2O2O2eQ1QQ1QQ1QQ4rQ3=Q4vQ4wQ1QQ4zQ4wQ1QQ4sQ1QQ4yO2Q4uO3O3Q4{O2Q3<Q3=O1O3Q3>Q3=O1Q5LQ3@Q1QO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ4dQ3IQ3HO4Q3LO7Q4hQ3DO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3Eg05FFQ3BQ1QO1Q3CQ3DQ3DQ3EQ3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ4_Q4cQ4dO4Q3LO7Q3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ4_Q8HQ4[Q1QQ3HQ4]O3O4Q3LO7O7Q4hQ3DO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ5NQ4hQ3DO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ5EQ4hQ3DO1Q3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ5QQ3IQ3HO4Q3LO7O8O8O8O8Q3MQ3OpB2126pB2127pB2128pB012<pB012=pB012>Q1QQ1QQ1QQ18f2Q1vO2Q1mQ11Q1Qf1f3O3Q1hf1Q31O2O2Q18Q19f4O2S8yQ8yQ18Q59Q1vO2pB1000pB1000pB1000pB1000pB112<pB112=pB112>f0Q7PQ7OQ1<fYO1fCfDfqfuO7pB2129Q18Q7]Q1vO2S8zeQ8zeQ8zeQ18Q1<Q1;Q7DO1O1Q1vO2eO7Q8EQ11Q12Q13Q14Q8lO1O1Q2EO3eQ8bQ8oQ8rO8O5i2M3HR3pB212Mi2N3Eg2pB212NpB212Bi2O3Eg1pB212OpB212BpB012NpB012Of1f0O2n2001000010121000000pB212:pB212BpB012:n0112201020101f0O1pB212:i2P2b0pB212PQ1?fmQ1rQ1yQ3dQ27Q28Q29Q2:fmQ2;Q2<Q2=Q15fmO1Q3aO2Q3cO2Q1IQ1}Q2>Q24Q20Q3bO2S8{O2Q2>O2O2O2Q24Q2>Q8{O2O2S8|Q2AO2O1Q2BfnQ2CQ2:Q8|Q2DQ15Q8|O1Q19O2O2Q2EO2O2n0100000020101O2ei2Q2B3pB212Qi2R2B2pB212Ri2S2B1pB212Si2T3B39pB212Ti2U4HB14pB212Ui2V3ElepB212Vi2W3E14pB212Wi2X2E5pB012Xi2Y2E4pB012Yf1f0O2n2001000010121000000pB012Bi2Z2E3pB012Zf1f0O2n2001000010121000000pB012Bi2[2E2pB012[f1f0O2n2011000010121000000pB012Bi2\2E1pB012\f1f0O2n2011000010121000000i2]2HNpB212]pB212]pB0123pB0122f0O1Q2GQ11Q1wQ2Hg05FjS8}f0O1O3Q2JQ2MQ2NQ1wQ2OQ2Qf0Q8}f2O1f1O6Q2RQ17Q2UQ2XQ1?fWQ2FQ29fWf4O2O1O2f0Q2^Q2`Q17Q2aQ2bQ1?f[Q2FQ29f[f8O2O1O2f0Q2hQ2jQ17Q2kQ2lQ1?f_Q2FQ29f_f<O2O1O2f0Q2rQ2tQ17Q2uQ2vQ1?fcQ2FQ29fcf@O2O1O2f0Q2|Q2~Q3oQ12Q16Q12Q17Q18Q1IQ1JQ1LQ1:fDO1O2Q1<fDO1O2S8~Q1IQ1JQ1LQ1:Q1;fgO1O1S90O2Q30O2S91O2Q17Q18Q1IQ1IQ1JQ3xQ8~O2Q12Q1Qf0Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q1dQ1eQ15fgO1O1S92O1S93Q93Q93Q93Q1AQ1DO1Q19Q19Q19Q19Q19Q19n01121000P0000000000000000000000000000000000000000000000000000000000000000S94O2Q3yQ1>fgO1O1S95O2Q1IQ1IQ1JQ3xQ91O2Q94O2Q95O2O2Q17Q11Q1QQ1IQ95Q1=Q1>fgO1O1S96O2S97Q97O3Q17Q18Q95Q95O2Q17Q18Q19Q1:fDO1O2Q17Q18Q19Q1<fDO1O2Q17Q18Q19Q93O2Q40Q15fgO1O1O2O2O2O2O2O2O2pB012;Q48Q18Q1IQ1JQ1LQ1:fCO1O2Q1<fCO1O2S98Q1IQ1JQ1LQ1:Q1;ffO1O1O2Q2}O2S99O2S9:Q17Q18Q1IQ1IQ1JQ3xQ98O2Q19O2Q3yQ1>ffO1O1S9;O2Q1IQ1IQ1JQ3xQ99O2S9<Q19O2Q9;O2O2S9=Q17Q11Q1QQ1IQ9;Q1=Q1>ffO1O1O2S9>Q9>O3S9?Q17Q18Q9;Q9;O2S9@Q17Q18Q19Q1:fCO1O2S9AQ17Q18Q19Q1<fCO1O2S9BQ17Q18Q19Q1dQ1eQ15ffO1O1O1S9CO2S9DQ40Q15ffO1O1S9EO2S9FO2S9GO2S9HO2S9IO2S9JO2S9KQ1QQ1QQ1QQ1QQ3<Q3=O1Q3>Q3=O1Q4YQ3@Q1QO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ4gQ4hQ3DO1Q3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ4bQ3IQ4fO4Q3LO7O8Q3MQ3OpB2126pB2127pB2128pB012<pB012=pB012>pB012?Q1QQ1QQ1QQ1QQ4mQ18Q1IQ4nf2O2Q4pO2pB1000pB112<pB112=pB112>pB112?f0Q30Q90Q1<fDO1Q1:fDO1f>O5pB2129Q48Q9=Q9JQ1QQ1QQ1QQ1QQ1QQ4|Q3>Q3=O1Q4}Q3@Q1QO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ51Q4hQ3DO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ52Q4hQ3DO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ53Q4hQ3DO1Q3AQ3BQ1QO1Q3CQ3DQ3DQ3EQ3FQ1QQ4[Q1QQ4[Q1QQ4\Q1QQ54Q4bO3Q3QO3Q4dO3Q3IQ55O4Q3LO7O8O8O8Q3MQ3OpB2126pB2127pB2128pB012<pB012=pB012>pB012?pB012@Q1QQ1QQ1QQ1QQ1QQ57Q58Q58Q18Q1IQ1IQ1JQ3xQ4pO2Q19O2f5O2Q5:O2pB1000pB1000pB1000pB112<pB112=pB112>pB112?pB112@f0Q30Q90Q95Q1<fDO1Q1:fDO1f>f\f`O8pB2129Q48Q9?Q9IQ5?Q5Af0Q96Q95O2pB2129Q48Q9@Q9HQ5CQ5Df0Q95O1pB2129Q48Q9AQ9GQ5HQ5Kf0Q90Q1:fDO1f6f`O4pB2129Q48Q9BQ9FQ1QQ1QQ1QQ3<Q3=O1Q3>Q3=O1Q5LQ3@Q1QO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ5NQ4hQ3DO1Q5FO8Q4hQ3DO1Q4ZQ3BQ1QO1Q3CQ3DQ3DQ3EQ5NQ4hQ3DO1Q5GO8O8Q3MQ3OpB2126pB2127pB2128pB012<pB012=pB012>Q1QQ1QQ1QQ5JQ5IpB1000Q5TQ5TQ5TpB1000pB1000pB1000pB112<pB112=pB112>f0Q30Q90Q1<fDO1f2f\f`O6pB2129Q48Q9DQ9EQ5YQ5[f0Q93fNO2pB2129Q3oQ12Q16Q12Q17Q11Q12f0Q36O3Q17Q18Q19Q5]Q1eQ15fhO1O1S9LO1S9MO2Q18Q3pQ1IQ1dQ9LO1S9NQ5_Q1AQ1DO1Q9MO2O2Q1AQ1DO1O2Q3xO2O2S9OpB1000Q1mQ11Q12f0Q37O3Q1mQ11Q12f0Q38O3Q11Q12f0Q39O3O2O2Q18Q9NQ3xO2S9PpB1000O2pB012;Q48Q11Q12Q16Q36O3S9QQ17Q18Q19Q5]Q92O1S9RO2Q18Q3pQ1IQ93Q5_Q1AQ1DO1Q9RO2O2Q1AQ1DO1O2Q3xO2O2S9SpB1000Q1mQ11Q12Q16Q37O3S9TQ1mQ11Q12Q16Q38O3S9UQ11Q12Q16Q39O3S9VO2S9WO2S9XQ18Q93Q3xO2S9YpB1000Q9QQ2NQ12Q16Q12Q12p-0f0Q5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5fQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5eQ5en0112;000P0000000000000000000000000000000000000000000000000000000000000000pB012AS9ZQ5hQ36f0O6Q5eQ5iQ9Of0O2pB212BpB012CQ9XQ1mQ9TQ9WQ9Pf0Q9TQ11Q5mQ5nQ1dQ1eQ15fiO1O1O1S9[Q3xO2Q5pO3Q2NQ12Q16Q9ZQ5hQ37f1O6Q5eQ5qpB212DpB012BQ18Q9[Q3xO2epB012Cf0O1Q9WQ1mQ9UQ9VQ18Q1dQ1eQ15fjO1O1O1Q3xO2f0Q9UQ11Q5mQ5nQ1dQ1eQ15fkO1O1O1S9\Q3xO2Q5pO3S9]Q2NQ12Q16Q9ZQ5hQ38f1O6Q5eQ5qpB212DpB012BQ18Q9\Q3xO2S9^epB012Cf0O1Q9VQ9]Q2NQ12Q16Q9ZQ5hQ39f1O6Q5eQ5qpB212DpB012BQ9^epB012Cf0O1n200100000021100011000pB012Bf0O1n200100000021100011000pB012BO4Q13Q14Q15ffO1O1O1S9_fcO6Q17Q11Q12Q9_Q36O3Q9SpB1000Q1mQ11Q12Q9_Q37O3Q1mQ11Q12Q9_Q38O3Q11Q12Q9_Q39O3O2O2Q9YpB1000O2eQ9EeO4O4O4O4O4O4O4Q17Q9:Q9KO2eQ9_fcO6Q17Q18Q1IQ1JQ1LQ1:Q1;Q29fffCO2S9`O1S9aO1S9bO2Q1<Q9aO1S9cO2S9dQ99O2Q17Q18Q1IQ1IQ1JQ3xQ9dO2Q12Q1QQ13Q14Q15Q9`O1S9eO1O1Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q1dQ1eQ9eO1O1S9fQ9fQ9fQ9fQ1AQ1DO1Q19Q19Q19Q19Q19Q19n01121000P0000000000000000000000000000000000000000000000000000000000000000O2Q3yQ1>Q9`O1S9gO1S9hO2Q1IQ1IQ9<Q12Q1QQ9_Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q9CQ9CQ9CQ9CQ1AQ1DO1Q19Q19Q19Q19Q19Q19n01121000P0000000000000000000000000000000000000000000000000000000000000000O2Q9;O2O2Q17Q11Q1QQ1IQ9hQ1=Q9gO1O2Q9>O3Q17Q18Q9;Q9hO2Q17Q18Q19Q9bO2Q17Q18Q19Q9cO2Q17Q18Q19Q9fO2Q40Q9eO1O2O2O2O2O2O2O2eQ65ffQ9`O2eQ1?ffQ2FQ9`O1O2epB012XpB012Yf1f0O2n2001000000121000000pB012BpB012Zf1f0O2n2001000000121000000pB012BpB012[f1f0O2n2011000000121000000pB012BpB012\f1f0O2n2011000000121000000pB212]pB212]pB0123pB0122f0O1n0112501021112211122f0O1pB2123pB2125Q1?fOQ1@fPfOO2O2ei2^4Fwa0pB212^i2_3FlppB212_i2`5FocappB212`i2a4For0pB212ai2b6FwcouppB212bi2c3FobpB212ci2d5Flen0pB212di2e3FwhpB212ei2f3FwnpB212fi2g3FbdpB212gi2h3FbnpB212hi2i3FbhpB212ii2j5FlenspB212ji2k4FambpB212ki2l5FsanepB212li2m4Fl24pB212mi2n4FbudpB212ni2o5FholdpB212oi2p3F39pB212pi2q2HlpB012qi2r2HbpB012rf1f0O2n2001000000121000000pB012Bi2s2HhpB012sf1f0O2n2001000000121000000pB212Bi2t2HmpB012ti2u2HMpB012ui2v2HCpB012vi2w1qpB012wi2x1cpB012xo").
Qed.

(** The parked leaf's exact shape, discharged. *)
Theorem cost_tbl_chain :
  forall c q,
    ReachSt q -> CostAux (q_st q) ->
    (h_mode (s_hdr (q_st q)) = M_TABLE -> CostStep q (inf_TABLE c q))
    /\ (h_mode (s_hdr (q_st q)) = M_LENLENS -> CostStep q (inf_LENLENS c q))
    /\ (h_mode (s_hdr (q_st q)) = M_CODELENS -> CostStep q (inf_CODELENS c q)).
Proof.
  intros c q HR Ha.
  pose proof HR as (HC & HM).
  split; [|split].
  - intros Hm. exact (cost_TABLE c q HC HM Hm).
  - intros Hm.
    destruct (rm_bldrng q HM (or_introl Hm)) as (Bn & Bd).
    exact (cost_LENLENS c q HC HM Hm (rm_lens7 q HM Hm) Bn Bd).
  - intros Hm.
    destruct (rm_bldrng q HM (or_intror Hm)) as (Bn & Bd).
    exact (cost_CODELENS c q HC HM Hm Bn Bd (rm_tblCL q HM Hm)).
Qed.

End TblCost.

(* ==========================================================================
   3.  The faces: [Hcost_tbl] is a THEOREM.
   ========================================================================== *)

Theorem decode_raw_modulo2 :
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
  intros Hdyn Hsel Hret Hreenter Hshape.
  exact (decode_raw_modulo Hdyn Hsel (cost_tbl_chain Hdyn Hsel)
           Hret Hreenter Hshape).
Qed.

Theorem decode_auto_modulo2 :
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
  intros Hdyn Hsel Hret Hreenter Hshape.
  exact (decode_auto_modulo Hdyn Hsel (cost_tbl_chain Hdyn Hsel)
           Hret Hreenter Hshape).
Qed.

(* ==========================================================================
   4.  [DynTblOk] is INHABITED ([DynTblOkHolds.DynTblOk_holds])
       — instantiate it, shrinking the faces' leaf census by one.
   ========================================================================== *)

Theorem decode_raw_modulo3 :
  forall (Hsel : forall q h b2 nb,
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
  intros Hsel Hret Hreenter Hshape.
  exact (decode_raw_modulo2 DynTblOk_holds Hsel Hret Hreenter Hshape).
Qed.

Theorem decode_auto_modulo3 :
  forall (Hsel : forall q h b2 nb,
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
  intros Hsel Hret Hreenter Hshape.
  exact (decode_auto_modulo2 DynTblOk_holds Hsel Hret Hreenter Hshape).
Qed.
