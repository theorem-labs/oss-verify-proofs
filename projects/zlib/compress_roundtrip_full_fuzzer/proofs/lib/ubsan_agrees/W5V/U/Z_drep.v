(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* W5V (                  , the UBSan bridge): copy of                md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(* w5u-carry (       ): U/Z_drep.v, source md5                                  *)
(* reloc-w5rtu                                  *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Ltac2 kr_t_Z_drep () := "C46Stdlib5Lists4List8nil_consC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8eq_ind_rC46Stdlib5Lists4List3revC46Stdlib5Lists4List8map_consC46Stdlib5Lists4List:firstn_nilc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep8cell_simK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Cells6cbytesC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Cells5csizeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Cells7cell_wfK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Cells4cell01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Mem3le8K47Corelib4Init9Datatypes3nat02I47Corelib4Init5Logic3and00I47Corelib4Init5Logic2eq00K99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Cells4cell02K99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Cells4cell03K99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Cells4cell04K99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Cells4cell05C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Mem3le4C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Mem3le2K47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02C47Corelib4Init9Datatypes6lengthK47Corelib4Init5Logic2eq01K47Corelib4Init5Logic3and01C47Corelib4Init5Logic9False_indI47Corelib4Init9Datatypes3nat00I99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Cells4cell00K47Corelib7Numbers7BinNums8positive03K47Corelib4Init9Datatypes3nat01I47Corelib4Init5Logic4True00c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep9cells_simC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Cells;cells_bytesC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Cells:cells_sizeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Cells8cells_wfc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep>cell_sim_propsC47Corelib4Init9Datatypes3appC47Corelib4Init3Nat3addC47Corelib4Init9Datatypes8list_indI47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib4Step8rw_cellsc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep?cells_sim_propsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Cells8cells_atC56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Mem5wr_atC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Mem8bytes_atI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4ZL2W8RtImageU9rtu_psegsc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep;relro_cleanC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame5munchC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame=disjoint_fromC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z2ltK47Corelib4Init9Datatypes6option02K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame@disjoint_outsideK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame3ivlc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep8RELRO_LOc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep8RELRO_HII46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<DeflateState:cs_out_revI47Corelib4Init5Peano2le00C46Stdlib5Lists4List:rev_appendC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<DeflateState<cset_out_revC47Corelib5Lists7ListDef5skipnC47Corelib5Lists7ListDef6firstnc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep3zb8K99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<DeflateState5cstrm01C46Stdlib5Lists4List:length_revC45stdpp9bitvector;definitions7Z_to_bvC47Corelib5Lists7ListDef3mapC46Stdlib5Lists4List:length_mapC47Corelib4Init3Nat3subC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega5Tauto8GFormula06C46Stdlib9micromega;ZifyClasses;rew_iff_revC46Stdlib5Lists4List9app_assocC46Stdlib5Lists4List;skipn_skipnC46Stdlib5Lists4List:skipn_all2C46Stdlib5Lists4List9skipn_appK46Stdlib9micromega6VarMap1t01C46Stdlib5Lists4List;firstn_all2C46Stdlib5Lists4List9app_nil_rC46Stdlib5Lists4List8firstn_0C56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib5Arith8PeanoNat3Nat8sub_diagC46Stdlib5Lists4List:firstn_appC46Stdlib5Lists4List7map_appC46Stdlib5Lists4List:length_appC46Stdlib5Lists4List>rev_involutiveC46Stdlib5Lists4List=rev_app_distrC46Stdlib5Lists4List>rev_append_revC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<DeflateState7cs_emitc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep4outvC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkrelC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC56Stdlib6ZArith4Znat5Nat2Z;inj_sub_maxC56Stdlib6ZArith4Znat5Nat2Z6inj_leK46Stdlib9micromega=RingMicromega3Op201I99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<DeflateState5cstrm00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface3arrK46Stdlib9micromega:ZMicromega;ZArithProof01C46Stdlib5Lists4List<length_skipnc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep:zb8_lengthC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame5wmonoK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview>agree_on_munchI47Corelib4Init9Datatypes:comparison00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1P5Z_kit6u16arrC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1P5Z_kit4u16sC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Arr;u8arr_boundC47Corelib4Init3Nat3mulC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1P5Z_kit;u16s_lengthC56Stdlib6ZArith6BinInt1Z3mulC46Stdlib9micromega;ZifyClasses6eq_iffC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses9and_morphK46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr07C46Stdlib9micromega;ZifyClasses5mkappC56Stdlib5Arith8PeanoNat3Nat3mulC56Stdlib6ZArith4Znat5Nat2Z7inj_mulC46Stdlib9micromega8ZifyInst7Inj_Z_Zc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep3dsAc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep5dl_Asc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep9dsA_cellsI47Corelib4Init5Logic2ex00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview8agree_onC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview>rw_cells_agreeK47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib4Step>rw_cells_boundc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drepAagree_on_of_munchc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep9dsA_agreec:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep3dsBc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep9dsB_cellsc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep9dsB_agreec:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep4dsBic:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep:dsBi_cellsc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep:dsBi_agreec:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep3dsCc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep9dsC_cellsc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep9dsC_agreec:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep3dsDc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep9dsD_cellsc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep9dsD_agreec:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep3dltC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<DeflateState?ds_dyn_ltree_fcC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<DeflateState?ds_dyn_ltree_dlC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview4avctC56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith4Znat5Z2Nat2idC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview;avct_lengthC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview<u16arr_agreec:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep<u16arr_boundc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep9dlt_agreeC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep3ddtC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<DeflateState?ds_dyn_dtree_fcC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<DeflateState?ds_dyn_dtree_dlc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep9ddt_agreec:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep3dbtC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<DeflateState=ds_bl_tree_fcC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<DeflateState=ds_bl_tree_dlc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep9dbt_agreec:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep4dblcC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<DeflateState;ds_bl_countC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview4av16C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview;av16_lengthc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep:dblc_agreec:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep5dheapC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<DeflateState7ds_heapC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview4av32C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview;av32_lengthC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview<u32arr_agreeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Arr<u32arr_boundc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep;dheap_agreec:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep4ddepC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<DeflateState8ds_depthC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview3av8C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview:av8_lengthC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview;u8arr_agreec:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep:ddep_agreec:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep4dwinc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep5dl_AwC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<DeflateState9ds_windowc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep:dwin_agreec:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep5dprevc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep5dl_ApC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<DeflateState7ds_prevc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep;dprev_agreec:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep5dheadc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep5dl_AhC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<DeflateState7ds_headc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep;dhead_agreec:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep5dpendc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep5dl_AbC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<DeflateState>ds_pending_bufc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep;dpend_agreec:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep3dzsc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep4dl_Sc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep=zs_call_cellsc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep9dzs_agreec:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep3dzqC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface6zs_msgC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface<zs_data_typeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface8zs_adlerc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep=zs_priv_cellsI99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface5zstrm00i:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep4DSTx00i:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep5dlens00i:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep7dlay_ok00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview<agree_on_subk:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep4DSTx01i:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep4dlay00I99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<DeflateState=deflate_state00c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep9ag_blocksc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep:DSTx_agreec:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep4DREPC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<DeflateState7ds_strmc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep3DSTc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep9DST_agreec:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep5DREPqc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep9dzq_agreec:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep4lo_sc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep4lo_wc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep4lo_pc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep4lo_hc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep4lo_bC56Stdlib6ZArith6BinInt1Z6moduloC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<DeflateState8set_strmk:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep5dlens01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface7arr_len".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Definition Z_ZCALLOC : Z := (symaddr Symbols.Ubsan.s_rt_zalloc).
Definition Z_ZCFREE : Z := (symaddr Symbols.Ubsan.s_rt_zfree).
Definition Z_SL_DESC : Z := (symaddr Symbols.Ubsan.s_static_l_desc).
Definition Z_SD_DESC : Z := (symaddr Symbols.Ubsan.s_static_d_desc).
Definition Z_SBL_DESC : Z := (symaddr Symbols.Ubsan.s_static_bl_desc).

Notation DS_SIZE := 5968 (only parsing).
Notation DS_WIN := 65536 (only parsing).
Notation DS_NPREV := 32768 (only parsing).
Notation DS_NHEAD := 32768 (only parsing).
Notation DS_PEND := 65536 (only parsing).

Definition Z_ERRMSG_PTRS : list Z := [(symaddr (Symbols.Ubsan.Sec.s_rodata + 0x12d)%Z); (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x2f7)%Z); (symaddr (Symbols.Ubsan.Sec.s_rodata + 0xaf)%Z); (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x199)%Z); (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x118)%Z); (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x42)%Z); (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x1dc)%Z); (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x1cf)%Z); (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x28e)%Z); (symaddr (Symbols.Ubsan.Sec.s_rodata + 0xaf)%Z)].
Definition msg_ptr (k : Z) : Z := if k <? 0 then 0 else nth (Z.to_nat k) Z_ERRMSG_PTRS 0.

Definition cell_sim (c c' : cell) : Prop :=
  match c, c' with
  | C8 v, C8 v' => v = v'
  | C4 v, C4 v' => le4 v = le4 v'
  (* 1.4 (zl14-cmp): a word stored into a junk cell (bi_used, slid) closes it again *)
  | C4 v, CB n' bs' => n' = 4%nat /\ bs' = le4 v
  | C2 v, C2 v' => le2 v = le2 v'
  | C1 b, C1 b' => b = b'
  | CB n bs, CB n' bs' => n = n' /\ bs = bs'
  | _, _ => False
  end.
Fixpoint cells_sim (cs cs' : list cell) : Prop :=
  match cs, cs' with
  | [], [] => True
  | c :: r, c' :: r' => cell_sim c c' /\ cells_sim r r'
  | _, _ => False
  end.

Lemma cell_sim_props : forall c c', cell_sim c c' -> cbytes c' = cbytes c /\ csize c' = csize c /\ (cell_wf c -> cell_wf c').
Proof.
  intros [v|v|v|b|n bs] [v'|v'|v'|b'|n' bs'] H; unfold cell_sim in H; try (exfalso; exact H); cbn [cbytes csize cell_wf].
  - subst. auto.
  - rewrite H. auto.
  - destruct H as [-> ->]. split; [reflexivity|]. split; [reflexivity|]. intros _. apply length_le4.
  - rewrite H. auto.
  - subst. auto.
  - destruct H as [-> ->]. auto.
Qed.

Lemma cells_sim_props : forall cs cs', cells_sim cs cs' ->
  cells_bytes cs' = cells_bytes cs /\ cells_size cs' = cells_size cs /\ (cells_wf cs -> cells_wf cs').
Proof.
  induction cs as [|c cs IH]; intros [|c' cs'] H; cbn [cells_sim] in H; try (exfalso; exact H); [auto|].
  destruct H as [H1 H2]. destruct (cell_sim_props _ _ H1) as (A1 & A2 & A3). destruct (IH _ H2) as (B1 & B2 & B3).
  cbn [cells_bytes cells_size cells_wf]. rewrite A1, A2, B1, B2.
  split; [reflexivity|]. split; [reflexivity|]. intros [W1 W2]. split; [apply A3; exact W1| apply B3; exact W2].
Qed.

Lemma rw_cells_sim : forall m A cs cs', rw_cells usegs m A cs -> cells_sim cs cs' -> rw_cells usegs m A cs'.
Proof.
  intros m A cs cs' H S. destruct (cells_sim_props _ _ S) as (B & Z & W).
  destruct H as [[Hwf Hb] Hw]. split; [split; [apply W; exact Hwf| rewrite B; exact Hb]| rewrite Z; exact Hw].
Qed.

Record dlay : Type := mkDL {
  dl_S : Z;
  dl_As : Z;
  dl_Aw : Z;
  dl_Ap : Z;
  dl_Ah : Z;
  dl_Ab : Z;
  dl_NI : Z;
  dl_NO : Z
}.

Definition dfoot (L : dlay) : list ivl :=
  [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Aw L, dl_Aw L + DS_WIN); (dl_Ap L, dl_Ap L + 2 * DS_NPREV);
   (dl_Ah L, dl_Ah L + 2 * DS_NHEAD); (dl_Ab L, dl_Ab L + DS_PEND)].

Definition blk_ok (A n : Z) : Prop := 0 < A /\ A mod 16 = 0 /\ A + n < 2^62 /\ (A + n <= 0x10000 \/ 0x40000 <= A).
Definition apart (A n B k : Z) : Prop := A + n <= B \/ B + k <= A.

Record dlay_ok (L : dlay) : Prop := mkDLok {
  lo_s : blk_ok (dl_As L) DS_SIZE;
  lo_w : blk_ok (dl_Aw L) DS_WIN;
  lo_p : blk_ok (dl_Ap L) (2 * DS_NPREV);
  lo_h : blk_ok (dl_Ah L) (2 * DS_NHEAD);
  lo_b : blk_ok (dl_Ab L) DS_PEND;
  lo_S : 0 < dl_S L /\ dl_S L mod 8 = 0 /\ dl_S L + 112 < 2^63;
  lo_sw : apart (dl_As L) DS_SIZE (dl_Aw L) DS_WIN;
  lo_sp : apart (dl_As L) DS_SIZE (dl_Ap L) (2 * DS_NPREV);
  lo_sh : apart (dl_As L) DS_SIZE (dl_Ah L) (2 * DS_NHEAD);
  lo_sb : apart (dl_As L) DS_SIZE (dl_Ab L) DS_PEND;
  lo_wp : apart (dl_Aw L) DS_WIN (dl_Ap L) (2 * DS_NPREV);
  lo_wh : apart (dl_Aw L) DS_WIN (dl_Ah L) (2 * DS_NHEAD);
  lo_wb : apart (dl_Aw L) DS_WIN (dl_Ab L) DS_PEND;
  lo_ph : apart (dl_Ap L) (2 * DS_NPREV) (dl_Ah L) (2 * DS_NHEAD);
  lo_pb : apart (dl_Ap L) (2 * DS_NPREV) (dl_Ab L) DS_PEND;
  lo_hb : apart (dl_Ah L) (2 * DS_NHEAD) (dl_Ab L) DS_PEND;
  lo_Ss : apart (dl_S L) 112 (dl_As L) DS_SIZE;
  lo_Sw : apart (dl_S L) 112 (dl_Aw L) DS_WIN;
  lo_Sp : apart (dl_S L) 112 (dl_Ap L) (2 * DS_NPREV);
  lo_Sh : apart (dl_S L) 112 (dl_Ah L) (2 * DS_NHEAD);
  lo_Sb : apart (dl_S L) 112 (dl_Ab L) DS_PEND
}.

Definition dlay_below (L : dlay) (lo hi : Z) : Prop :=
  0x40000 <= lo /\ dl_As L + DS_SIZE <= lo /\ dl_Aw L + DS_WIN <= lo /\ dl_Ap L + 2 * DS_NPREV <= lo /\ dl_Ah L + 2 * DS_NHEAD <= lo
  /\ dl_Ab L + DS_PEND <= lo /\ hi <= dl_S L.

Definition RELRO_LO : Z := (symaddr Symbols.Ubsan.s_configuration_table).
Definition RELRO_HI : Z := (symaddr (Symbols.Ubsan.Sec.s_got + 0x88)%Z).
Definition relro_clean (m : mem) : Prop := forall a : word, RELRO_LO <= bv_unsigned a < RELRO_HI -> m a = None.

Lemma relro_clean_munch : forall W m m', relro_clean m -> munch W m m' -> disjoint_from W RELRO_LO (RELRO_HI - RELRO_LO) -> relro_clean m'.
Proof.
  intros W m m' H MU D a Ha. rewrite (MU a); [apply H; exact Ha|].
  eapply disjoint_outside; [exact D| lia].
Qed.

Section Groups.
Variable m : mem.
Variable L : dlay.
Variable s : deflate_state.

Definition dsA_cells (h1 h2 h3 h4 h5 : list byte) : list cell :=
  [C8 (wz (dl_S L));
   C4 (wz (ds_status s)); CB 4 h1;
   C8 (wz (dl_Ab L));
   C8 (wz (ds_pending_buf_size s));
   C8 (wz (dl_Ab L + ds_pending_out s));
   C8 (wz (ds_pending s));
   C4 (wz (ds_wrap s)); CB 4 h2;
   C8 (wz (ds_gzhead s));
   C8 (wz (ds_gzindex s));
   C1 (Z_to_bv 8 (ds_method s)); CB 3 h3;
   C4 (wz (ds_last_flush s));
   C4 (wz (ds_w_size s));
   C4 (wz (ds_w_bits s));
   C4 (wz (ds_w_mask s)); CB 4 h4;
   C8 (wz (dl_Aw L));
   C8 (wz (ds_window_size s));
   C8 (wz (dl_Ap L));
   C8 (wz (dl_Ah L));
   C4 (wz (ds_ins_h s));
   C4 (wz (ds_hash_size s));
   C4 (wz (ds_hash_bits s));
   C4 (wz (ds_hash_mask s));
   C4 (wz (ds_hash_shift s)); CB 4 h5;
   C8 (wz (ds_block_start s));
   C4 (wz (ds_match_length s));
   C4 (wz (ds_prev_match s));
   C4 (wz (ds_match_available s));
   C4 (wz (ds_strstart s));
   C4 (wz (ds_match_start s));
   C4 (wz (ds_lookahead s));
   C4 (wz (ds_prev_length s));
   C4 (wz (ds_max_chain_length s));
   C4 (wz (ds_max_lazy_match s));
   C4 (wz (ds_level s));
   C4 (wz (ds_strategy s));
   C4 (wz (ds_good_match s));
   C4 (wz (ds_nice_match s))].
Definition dsA : Prop := exists h1 h2 h3 h4 h5, rw_cells usegs m (dl_As L) (dsA_cells h1 h2 h3 h4 h5).

Definition dsB_cells (h1 h2 h3 : list byte) : list cell :=
  [C8 (wz (dl_As L + 212));  C4 (wz (ds_l_max_code s));  CB 4 h1; C8 (wz Z_SL_DESC);
   C8 (wz (dl_As L + 2504)); C4 (wz (ds_d_max_code s));  CB 4 h2; C8 (wz Z_SD_DESC);
   C8 (wz (dl_As L + 2748)); C4 (wz (ds_bl_max_code s)); CB 4 h3; C8 (wz Z_SBL_DESC)].
Definition dsB : Prop := exists h1 h2 h3, rw_cells usegs m (dl_As L + 2904) (dsB_cells h1 h2 h3).

Definition dsBi_cells (d1 d2 d3 d4 d5 d6 : word) (h1 h2 h3 : list byte) : list cell :=
  [C8 d1; C4 (wz (ds_l_max_code s));  CB 4 h1; C8 d2;
   C8 d3; C4 (wz (ds_d_max_code s));  CB 4 h2; C8 d4;
   C8 d5; C4 (wz (ds_bl_max_code s)); CB 4 h3; C8 d6].
Definition dsBi : Prop := exists d1 d2 d3 d4 d5 d6 h1 h2 h3, rw_cells usegs m (dl_As L + 2904) (dsBi_cells d1 d2 d3 d4 d5 d6 h1 h2 h3).

Definition dsC_cells : list cell := [C4 (wz (ds_heap_len s)); C4 (wz (ds_heap_max s))].
Definition dsC : Prop := rw_cells usegs m (dl_As L + 5300) dsC_cells.

(* 1.4 (zl14-cmp pilot): bi_used (int, 5944) and slid (int, 5960) are new; high_water moves 5944 -> 5952 and the
   struct grows 5952 -> 5968. bi_used and slid are junk here (h3, h4): no harness call reads them (deflateUsed,
   deflateCopy). The two 4-byte pads after them are zero: 1.4's deflateInit2_ zeroes the whole state. *)
Definition dsD_cells (h0 h1 h2 h3 h4 : list byte) : list cell :=
  [CB 7 h0;
   C8 (wz (dl_Ab L + ds_lit_bufsize s));
   C4 (wz (ds_lit_bufsize s));
   C4 (wz (ds_sym_next s));
   C4 (wz (ds_sym_end s)); CB 4 h1;
   C8 (wz (ds_opt_len s));
   C8 (wz (ds_static_len s));
   C4 (wz (ds_matches s));
   C4 (wz (ds_insert s));
   C2 (wz (ds_bi_buf s)); CB 2 h2;
   C4 (wz (ds_bi_valid s));
   CB 4 h3; C4 (wz 0);
   C8 (wz (ds_high_water s));
   CB 4 h4; C4 (wz 0)].
Definition dsD : Prop := exists h0 h1 h2 h3 h4, rw_cells usegs m (dl_As L + 5881) (dsD_cells h0 h1 h2 h3 h4).

Definition dlt : Prop := u16arr usegs m (dl_As L + 212) (avct (ds_dyn_ltree_fc s) (ds_dyn_ltree_dl s) 573).
Definition ddt : Prop := u16arr usegs m (dl_As L + 2504) (avct (ds_dyn_dtree_fc s) (ds_dyn_dtree_dl s) 61).
Definition dbt : Prop := u16arr usegs m (dl_As L + 2748) (avct (ds_bl_tree_fc s) (ds_bl_tree_dl s) 39).
Definition dblc : Prop := u16arr usegs m (dl_As L + 2976) (av16 (ds_bl_count s) 16).
Definition dheap : Prop := u32arr usegs m (dl_As L + 3008) (av32 (ds_heap s) 573).
Definition ddep : Prop := u8arr usegs m (dl_As L + 5308) (av8 (ds_depth s) 573).

Definition dwin : Prop := u8arr usegs m (dl_Aw L) (av8 (ds_window s) DS_WIN).
Definition dprev : Prop := u16arr usegs m (dl_Ap L) (av16 (ds_prev s) DS_NPREV).
Definition dhead : Prop := u16arr usegs m (dl_Ah L) (av16 (ds_head s) DS_NHEAD).
Definition dpend : Prop := u8arr usegs m (dl_Ab L) (av8 (ds_pending_buf s) DS_PEND).
End Groups.

Record dlens (s : deflate_state) : Prop := mkDLens {
  ln_ltf : arr_len (ds_dyn_ltree_fc s) = 573; ln_ltd : arr_len (ds_dyn_ltree_dl s) = 573;
  ln_dtf : arr_len (ds_dyn_dtree_fc s) = 61;  ln_dtd : arr_len (ds_dyn_dtree_dl s) = 61;
  ln_btf : arr_len (ds_bl_tree_fc s) = 39;    ln_btd : arr_len (ds_bl_tree_dl s) = 39;
  ln_blc : arr_len (ds_bl_count s) = 16;      ln_heap : arr_len (ds_heap s) = 573;
  ln_dep : arr_len (ds_depth s) = 573;
  ln_win : arr_len (ds_window s) = DS_WIN;    ln_prev : arr_len (ds_prev s) = DS_NPREV;
  ln_head : arr_len (ds_head s) = DS_NHEAD;   ln_pend : arr_len (ds_pending_buf s) = DS_PEND
}.

Record DSTx (B : mem -> dlay -> deflate_state -> Prop) (m : mem) (L : dlay) (s : deflate_state) : Prop := mkDST {
  st_A : dsA m L s; st_B : B m L s; st_C : dsC m L s; st_D : dsD m L s;
  st_lt : dlt m L s; st_dt : ddt m L s; st_bt : dbt m L s; st_blc : dblc m L s; st_heap : dheap m L s; st_dep : ddep m L s;
  st_win : dwin m L s; st_prev : dprev m L s; st_head : dhead m L s; st_pend : dpend m L s;
  st_lens : dlens s;
  st_lay : dlay_ok L
}.
Definition DST := DSTx dsB.
Definition DSTi := DSTx dsBi.

Definition zs_priv_cells (L : dlay) (msg dt adler : Z) (p3 : list byte) (resv : word) : list cell :=
  [C8 (wz (msg_ptr msg)); C8 (wz (dl_As L)); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0);
   C4 (wz dt); CB 4 p3; C8 (wz adler); C8 resv].

Definition zs_call_cells (L : dlay) (c : cstrm) (p1 p2 p3 : list byte) (resv : word) : list cell :=
  [C8 (wz (dl_NI L + cs_next_in c)); C4 (wz (cs_avail_in c)); CB 4 p1; C8 (wz (cs_total_in c));
   C8 (wz (dl_NO L + Z.of_nat (length (cs_out_rev c)))); C4 (wz (cs_avail_out c)); CB 4 p2; C8 (wz (cs_total_out c))]
  ++ zs_priv_cells L (cs_msg c) (cs_data_type c) (cs_adler c) p3 resv.
Definition dzs (m : mem) (L : dlay) (c : cstrm) : Prop :=
  exists p1 p2 p3 resv, rw_cells usegs m (dl_S L) (zs_call_cells L c p1 p2 p3 resv).

Definition dzq (m : mem) (L : dlay) (z : zstrm) : Prop :=
  exists p3 resv, rw_cells usegs m (dl_S L + 48) (zs_priv_cells L (zs_msg z) (zs_data_type z) (zs_adler z) p3 resv).

Definition zb8 (l : list Z) : list byte := map (Z_to_bv 8) l.
Definition din (m : mem) (L : dlay) (inp : list Z) : Prop := bytes_at usegs m (dl_NI L) (zb8 inp).
Definition outv (rest0 : list byte) (c : cstrm) : list byte := zb8 (rev (cs_out_rev c)) ++ skipn (length (cs_out_rev c)) rest0.
Definition dout (m : mem) (L : dlay) (rest0 : list byte) (c : cstrm) : Prop := u8arr usegs m (dl_NO L) (outv rest0 c).

Lemma outv_emit : forall rest0 c l, (length (cs_out_rev c) + length l <= length rest0)%nat ->
  outv rest0 (cs_emit c l)
  = firstn (length (cs_out_rev c)) (outv rest0 c) ++ zb8 l ++ skipn (length (cs_out_rev c) + length l) (outv rest0 c).
Proof.
  intros rest0 c l H. unfold outv, cs_emit. destruct c as [ci cn ca o cao cti cto cm cd cad]; cbn [cs_out_rev cset_out_rev] in *.
  set (k := length o) in *.
  assert (Lk : length (zb8 (rev o)) = k) by (unfold zb8; rewrite length_map, length_rev; reflexivity).
  rewrite rev_append_rev, rev_app_distr, rev_involutive, length_app, length_rev.
  unfold zb8 at 1. rewrite map_app. fold (zb8 (rev o)). fold (zb8 l).
  rewrite ?firstn_app, ?Lk, ?Nat.sub_diag, ?firstn_O, ?app_nil_r, ?firstn_all2 by lia.
  rewrite skipn_app, Lk, (skipn_all2 (zb8 (rev o))) by lia. cbn [app].
  replace (k + length l - k)%nat with (length l) by lia. rewrite skipn_skipn.
  subst k. rewrite <- app_assoc. reflexivity.
Qed.

Lemma zb8_length : forall l, length (zb8 l) = length l.
Proof. intros. unfold zb8. apply length_map. Qed.
Lemma outv_length : forall rest0 c, (length (cs_out_rev c) <= length rest0)%nat -> length (outv rest0 c) = length rest0.
Proof. intros rest0 c H. unfold outv. rewrite length_app, zb8_length, length_rev, length_skipn. lia. Qed.

Record dio_sep (L : dlay) (nin nout lo : Z) : Prop := mkDio {
  io_ni : 0 < dl_NI L /\ 0 <= nin /\ dl_NI L + nin <= lo;
  io_no : 0 < dl_NO L /\ 0 <= nout /\ dl_NO L + nout <= lo;
  io_img : dl_NO L + nout <= 0x10000 \/ 0x40000 <= dl_NO L;
  io_io : apart (dl_NI L) nin (dl_NO L) nout;
  io_is : apart (dl_NI L) nin (dl_As L) DS_SIZE;  io_iw : apart (dl_NI L) nin (dl_Aw L) DS_WIN;
  io_ip : apart (dl_NI L) nin (dl_Ap L) (2 * DS_NPREV);  io_ih : apart (dl_NI L) nin (dl_Ah L) (2 * DS_NHEAD);
  io_ib : apart (dl_NI L) nin (dl_Ab L) DS_PEND;
  io_os : apart (dl_NO L) nout (dl_As L) DS_SIZE;  io_ow : apart (dl_NO L) nout (dl_Aw L) DS_WIN;
  io_op : apart (dl_NO L) nout (dl_Ap L) (2 * DS_NPREV);  io_oh : apart (dl_NO L) nout (dl_Ah L) (2 * DS_NHEAD);
  io_ob : apart (dl_NO L) nout (dl_Ab L) DS_PEND
}.

Definition DREP (m : mem) (L : dlay) (s : deflate_state) : Prop := dzs m L (ds_strm s) /\ DST m L s.
Definition DREPq (m : mem) (L : dlay) (s : deflate_state) (z : zstrm) : Prop := dzq m L z /\ DST m L s.

Lemma agree_on_of_munch : forall W m m' A n, munch W m m' -> wmono usegs m m' -> 0 <= A -> A + n <= 2^64 ->
  disjoint_from W A n -> agree_on A (A + n) m m'.
Proof.
  intros W m m' A n MU WM HA Hn D. eapply agree_on_munch; [exact MU| exact WM| exact HA| exact Hn|].
  replace (A + n - A) with n by lia. exact D.
Qed.

Lemma u16arr_bound : forall m A ws, u16arr usegs m A ws -> 0 <= A /\ A + 2 * Z.of_nat (length ws) <= 2^64.
Proof. intros m A ws H. pose proof (u8arr_bound usegs m A _ H) as B. rewrite u16s_length in B. lia. Qed.

Section Frame.
Variables (m m' : mem) (L : dlay) (s : deflate_state).

Lemma dsA_agree : dsA m L s -> agree_on (dl_As L) (dl_As L + 212) m m' -> dsA m' L s.
Proof. intros (h1 & h2 & h3 & h4 & h5 & H) AG. exists h1, h2, h3, h4, h5. apply (rw_cells_agree m); [exact H| exact AG]. Qed.
Lemma dsA_munch : forall W, dsA m L s -> munch W m m' -> wmono usegs m m' -> disjoint_from W (dl_As L) 212 -> dsA m' L s.
Proof.
  intros W H MU WM D. apply dsA_agree; [exact H|]. destruct H as (h1 & h2 & h3 & h4 & h5 & H). pose proof (rw_cells_bound usegs m _ _ H) as B.
  match type of B with context [Z.of_nat ?n] => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in B end.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dsB_agree : dsB m L s -> agree_on (dl_As L + 2904) (dl_As L + 2904 + 72) m m' -> dsB m' L s.
Proof. intros (h1 & h2 & h3 & H) AG. exists h1, h2, h3. apply (rw_cells_agree m); [exact H| exact AG]. Qed.
Lemma dsB_munch : forall W, dsB m L s -> munch W m m' -> wmono usegs m m' -> disjoint_from W (dl_As L + 2904) 72 -> dsB m' L s.
Proof.
  intros W H MU WM D. apply dsB_agree; [exact H|]. destruct H as (h1 & h2 & h3 & H). pose proof (rw_cells_bound usegs m _ _ H) as B.
  match type of B with context [Z.of_nat ?n] => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in B end.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dsBi_agree : dsBi m L s -> agree_on (dl_As L + 2904) (dl_As L + 2904 + 72) m m' -> dsBi m' L s.
Proof. intros (d1 & d2 & d3 & d4 & d5 & d6 & h1 & h2 & h3 & H) AG. exists d1, d2, d3, d4, d5, d6, h1, h2, h3. apply (rw_cells_agree m); [exact H| exact AG]. Qed.
Lemma dsBi_munch : forall W, dsBi m L s -> munch W m m' -> wmono usegs m m' -> disjoint_from W (dl_As L + 2904) 72 -> dsBi m' L s.
Proof.
  intros W H MU WM D. apply dsBi_agree; [exact H|]. destruct H as (d1 & d2 & d3 & d4 & d5 & d6 & h1 & h2 & h3 & H). pose proof (rw_cells_bound usegs m _ _ H) as B.
  match type of B with context [Z.of_nat ?n] => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in B end.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dsC_agree : dsC m L s -> agree_on (dl_As L + 5300) (dl_As L + 5300 + 8) m m' -> dsC m' L s.
Proof. intros H AG. apply (rw_cells_agree m); [exact H| exact AG]. Qed.
Lemma dsC_munch : forall W, dsC m L s -> munch W m m' -> wmono usegs m m' -> disjoint_from W (dl_As L + 5300) 8 -> dsC m' L s.
Proof.
  intros W H MU WM D. apply dsC_agree; [exact H|]. pose proof (rw_cells_bound usegs m _ _ H) as B.
  match type of B with context [Z.of_nat ?n] => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in B end.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dsD_agree : dsD m L s -> agree_on (dl_As L + 5881) (dl_As L + 5881 + 87) m m' -> dsD m' L s.
Proof. intros (h0 & h1 & h2 & h3 & h4 & H) AG. exists h0, h1, h2, h3, h4. apply (rw_cells_agree m); [exact H| exact AG]. Qed.
Lemma dsD_munch : forall W, dsD m L s -> munch W m m' -> wmono usegs m m' -> disjoint_from W (dl_As L + 5881) 87 -> dsD m' L s.
Proof.
  intros W H MU WM D. apply dsD_agree; [exact H|]. destruct H as (h0 & h1 & h2 & h3 & h4 & H). pose proof (rw_cells_bound usegs m _ _ H) as B.
  match type of B with context [Z.of_nat ?n] => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in B end.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dlt_agree : dlt m L s -> agree_on (dl_As L + 212) (dl_As L + 212 + 2292) m m' -> dlt m' L s.
Proof. intros H AG. apply (u16arr_agree m); [exact H|]. rewrite avct_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dlt_munch : forall W, dlt m L s -> munch W m m' -> wmono usegs m m' -> disjoint_from W (dl_As L + 212) 2292 -> dlt m' L s.
Proof.
  intros W H MU WM D. apply dlt_agree; [exact H|]. pose proof (u16arr_bound m _ _ H) as B. rewrite avct_length, Z2Nat.id in B by lia.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma ddt_agree : ddt m L s -> agree_on (dl_As L + 2504) (dl_As L + 2504 + 244) m m' -> ddt m' L s.
Proof. intros H AG. apply (u16arr_agree m); [exact H|]. rewrite avct_length, Z2Nat.id by lia. exact AG. Qed.
Lemma ddt_munch : forall W, ddt m L s -> munch W m m' -> wmono usegs m m' -> disjoint_from W (dl_As L + 2504) 244 -> ddt m' L s.
Proof.
  intros W H MU WM D. apply ddt_agree; [exact H|]. pose proof (u16arr_bound m _ _ H) as B. rewrite avct_length, Z2Nat.id in B by lia.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dbt_agree : dbt m L s -> agree_on (dl_As L + 2748) (dl_As L + 2748 + 156) m m' -> dbt m' L s.
Proof. intros H AG. apply (u16arr_agree m); [exact H|]. rewrite avct_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dbt_munch : forall W, dbt m L s -> munch W m m' -> wmono usegs m m' -> disjoint_from W (dl_As L + 2748) 156 -> dbt m' L s.
Proof.
  intros W H MU WM D. apply dbt_agree; [exact H|]. pose proof (u16arr_bound m _ _ H) as B. rewrite avct_length, Z2Nat.id in B by lia.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dblc_agree : dblc m L s -> agree_on (dl_As L + 2976) (dl_As L + 2976 + 32) m m' -> dblc m' L s.
Proof. intros H AG. apply (u16arr_agree m); [exact H|]. rewrite av16_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dblc_munch : forall W, dblc m L s -> munch W m m' -> wmono usegs m m' -> disjoint_from W (dl_As L + 2976) 32 -> dblc m' L s.
Proof.
  intros W H MU WM D. apply dblc_agree; [exact H|]. pose proof (u16arr_bound m _ _ H) as B. rewrite av16_length, Z2Nat.id in B by lia.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dheap_agree : dheap m L s -> agree_on (dl_As L + 3008) (dl_As L + 3008 + 2292) m m' -> dheap m' L s.
Proof. intros H AG. apply (u32arr_agree m); [exact H|]. rewrite av32_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dheap_munch : forall W, dheap m L s -> munch W m m' -> wmono usegs m m' -> disjoint_from W (dl_As L + 3008) 2292 -> dheap m' L s.
Proof.
  intros W H MU WM D. apply dheap_agree; [exact H|]. pose proof (u32arr_bound usegs m _ _ H) as B. rewrite av32_length, Z2Nat.id in B by lia.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma ddep_agree : ddep m L s -> agree_on (dl_As L + 5308) (dl_As L + 5308 + 573) m m' -> ddep m' L s.
Proof. intros H AG. apply (u8arr_agree m); [exact H|]. rewrite av8_length, Z2Nat.id by lia. exact AG. Qed.
Lemma ddep_munch : forall W, ddep m L s -> munch W m m' -> wmono usegs m m' -> disjoint_from W (dl_As L + 5308) 573 -> ddep m' L s.
Proof.
  intros W H MU WM D. apply ddep_agree; [exact H|]. pose proof (u8arr_bound usegs m _ _ H) as B. rewrite av8_length, Z2Nat.id in B by lia.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dwin_agree : dwin m L s -> agree_on (dl_Aw L) (dl_Aw L + 65536) m m' -> dwin m' L s.
Proof. intros H AG. apply (u8arr_agree m); [exact H|]. rewrite av8_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dwin_munch : forall W, dwin m L s -> munch W m m' -> wmono usegs m m' -> disjoint_from W (dl_Aw L) 65536 -> dwin m' L s.
Proof.
  intros W H MU WM D. apply dwin_agree; [exact H|]. pose proof (u8arr_bound usegs m _ _ H) as B. rewrite av8_length, Z2Nat.id in B by lia.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dprev_agree : dprev m L s -> agree_on (dl_Ap L) (dl_Ap L + 65536) m m' -> dprev m' L s.
Proof. intros H AG. apply (u16arr_agree m); [exact H|]. rewrite av16_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dprev_munch : forall W, dprev m L s -> munch W m m' -> wmono usegs m m' -> disjoint_from W (dl_Ap L) 65536 -> dprev m' L s.
Proof.
  intros W H MU WM D. apply dprev_agree; [exact H|]. pose proof (u16arr_bound m _ _ H) as B. rewrite av16_length, Z2Nat.id in B by lia.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dhead_agree : dhead m L s -> agree_on (dl_Ah L) (dl_Ah L + 65536) m m' -> dhead m' L s.
Proof. intros H AG. apply (u16arr_agree m); [exact H|]. rewrite av16_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dhead_munch : forall W, dhead m L s -> munch W m m' -> wmono usegs m m' -> disjoint_from W (dl_Ah L) 65536 -> dhead m' L s.
Proof.
  intros W H MU WM D. apply dhead_agree; [exact H|]. pose proof (u16arr_bound m _ _ H) as B. rewrite av16_length, Z2Nat.id in B by lia.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dpend_agree : dpend m L s -> agree_on (dl_Ab L) (dl_Ab L + 65536) m m' -> dpend m' L s.
Proof. intros H AG. apply (u8arr_agree m); [exact H|]. rewrite av8_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dpend_munch : forall W, dpend m L s -> munch W m m' -> wmono usegs m m' -> disjoint_from W (dl_Ab L) 65536 -> dpend m' L s.
Proof.
  intros W H MU WM D. apply dpend_agree; [exact H|]. pose proof (u8arr_bound usegs m _ _ H) as B. rewrite av8_length, Z2Nat.id in B by lia.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dzs_agree : forall c, dzs m L c -> agree_on (dl_S L) (dl_S L + 112) m m' -> dzs m' L c.
Proof. intros c (p1 & p2 & p3 & resv & H) AG. exists p1, p2, p3, resv. apply (rw_cells_agree m); [exact H| exact AG]. Qed.
Lemma dzs_munch : forall W c, dzs m L c -> munch W m m' -> wmono usegs m m' -> disjoint_from W (dl_S L) 112 -> dzs m' L c.
Proof.
  intros W c H MU WM D. apply dzs_agree; [exact H|]. destruct H as (p1 & p2 & p3 & resv & H). pose proof (rw_cells_bound usegs m _ _ H) as B.
  match type of B with context [Z.of_nat ?n] => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in B end.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.
Lemma dzq_agree : forall z, dzq m L z -> agree_on (dl_S L + 48) (dl_S L + 48 + 64) m m' -> dzq m' L z.
Proof. intros z (p3 & resv & H) AG. exists p3, resv. apply (rw_cells_agree m); [exact H| exact AG]. Qed.

Definition ag_blocks : Prop :=
  agree_on (dl_As L) (dl_As L + DS_SIZE) m m' /\ agree_on (dl_Aw L) (dl_Aw L + DS_WIN) m m' /\ agree_on (dl_Ap L) (dl_Ap L + 2 * DS_NPREV) m m'
  /\ agree_on (dl_Ah L) (dl_Ah L + 2 * DS_NHEAD) m m' /\ agree_on (dl_Ab L) (dl_Ab L + DS_PEND) m m'.

Lemma DSTx_agree : forall B, (forall lo hi, B m L s -> dl_As L <= lo -> hi <= dl_As L + DS_SIZE -> (agree_on (dl_As L) (dl_As L + DS_SIZE) m m' -> B m' L s)) ->
  DSTx B m L s -> ag_blocks -> DSTx B m' L s.
Proof.
  intros B HB [] (A0 & A1 & A2 & A3 & A4).   assert (G : forall lo hi, dl_As L <= lo -> hi <= dl_As L + 5968 -> agree_on lo hi m m') by (intros lo hi H1 H2; eapply agree_on_sub; [exact A0| lia| lia]).
  constructor.
  - apply dsA_agree; [assumption| apply G; lia].
  - apply (HB (dl_As L) (dl_As L + 5968)); [assumption| lia| lia| exact A0].
  - apply dsC_agree; [assumption| apply G; lia].
  - apply dsD_agree; [assumption| apply G; lia].
  - apply dlt_agree; [assumption| apply G; lia].
  - apply ddt_agree; [assumption| apply G; lia].
  - apply dbt_agree; [assumption| apply G; lia].
  - apply dblc_agree; [assumption| apply G; lia].
  - apply dheap_agree; [assumption| apply G; lia].
  - apply ddep_agree; [assumption| apply G; lia].
  - apply dwin_agree; assumption.
  - apply dprev_agree; assumption.
  - apply dhead_agree; assumption.
  - apply dpend_agree; assumption.
  - assumption.
  - assumption.
Qed.
Lemma DST_agree : DST m L s -> ag_blocks -> DST m' L s.
Proof.
  apply DSTx_agree. intros lo hi H _ _ AG. apply dsB_agree; [exact H|]. eapply agree_on_sub; [exact AG| lia| lia].
Qed.
Lemma DSTi_agree : DSTi m L s -> ag_blocks -> DSTi m' L s.
Proof.
  apply DSTx_agree. intros lo hi H _ _ AG. apply dsBi_agree; [exact H|]. eapply agree_on_sub; [exact AG| lia| lia].
Qed.

Lemma DREP_agree : DREP m L s -> ag_blocks -> agree_on (dl_S L) (dl_S L + 112) m m' -> DREP m' L s.
Proof. intros [Z D] AB AS. split; [eapply dzs_agree; eauto| apply DST_agree; assumption]. Qed.

Lemma DREPq_agree : forall z, DREPq m L s z -> ag_blocks -> agree_on (dl_S L + 48) (dl_S L + 112) m m' -> DREPq m' L s z.
Proof.
  intros z [Z D] AB AS. split; [eapply dzq_agree; [exact Z|]| apply DST_agree; assumption].
  eapply agree_on_sub; [exact AS| lia| lia].
Qed.
End Frame.

Lemma ag_blocks_munch : forall W m m' L, dlay_ok L -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (dl_As L) DS_SIZE -> disjoint_from W (dl_Aw L) DS_WIN -> disjoint_from W (dl_Ap L) (2 * DS_NPREV) ->
  disjoint_from W (dl_Ah L) (2 * DS_NHEAD) -> disjoint_from W (dl_Ab L) DS_PEND -> ag_blocks m m' L.
Proof.
  intros W m m' L HL MU WM D0 D1 D2 D3 D4.
  destruct (lo_s L HL) as (s1 & _ & s2 & _). destruct (lo_w L HL) as (w1 & _ & w2 & _). destruct (lo_p L HL) as (p1 & _ & p2 & _).
  destruct (lo_h L HL) as (h1 & _ & h2 & _). destruct (lo_b L HL) as (b1 & _ & b2 & _). clear HL.
  unfold ag_blocks in *.
  split; [apply (agree_on_of_munch W); [exact MU|exact WM|lia|lia|exact D0]|].
  split; [apply (agree_on_of_munch W); [exact MU|exact WM|lia|lia|exact D1]|].
  split; [apply (agree_on_of_munch W); [exact MU|exact WM|lia|lia|exact D2]|].
  split; [apply (agree_on_of_munch W); [exact MU|exact WM|lia|lia|exact D3]| apply (agree_on_of_munch W); [exact MU|exact WM|lia|lia|exact D4]].
Qed.

Lemma DST_set_strm : forall B m L s c, (B m L s -> B m L (set_strm s c)) -> DSTx B m L s -> DSTx B m L (set_strm s c).
Proof.
  intros B m L s c HB [HA HB0 HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay].
  constructor; [exact HA| exact (HB HB0)| exact HC| exact HD| exact Hlt| exact Hdt| exact Hbt| exact Hblc| exact Hheap| exact Hdep
               | exact Hwin| exact Hprev| exact Hhead| exact Hpend| | exact Hlay].
  destruct Hlens as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13].
  constructor; [exact L1| exact L2| exact L3| exact L4| exact L5| exact L6| exact L7| exact L8| exact L9| exact L10| exact L11| exact L12| exact L13].
Qed.
