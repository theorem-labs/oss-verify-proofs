(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* W5W (                  , the UBSan bridge):        's N4 step (W5N/P/Zg_inffast_copy.v md5                                  over W5R/P/Zg_inffast_copy.v) on W5V/U/Zg_inffast_copy.v md5                                 , by declaration blocks: blocks N4 left as they were keep W5V's text (KReplay records); blocks N4 changed are W5N's, renamed to the U trees and marked [N4->U] (                 r2). *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(* W5V (                  , the UBSan bridge): copy of                         md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* w5u-carry (       ): U/Zg_inffast_copy.v, source md5                                  *)
(* reloc-w5rtu                                  *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_c_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_c_tab.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_inffast_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateFast InffastModel InffastCtx InffastSafe InffastMem.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImage.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_isep_fast | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_side
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_isep_fast | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_side | lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.isep ] ]
        | lia ].
Local Notation usegs := RtImageU.rtu_psegs.
Ltac2 kr_t_Zg_inffast_copy () := "C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface3arrC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface@arr_get_set_sameC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIfaceAarr_get_set_otherc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_copy4srcnK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z;InflateFast9from_succC56Stdlib6ZArith6BinInt1Z3subK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z;InflateFast7fromptr01I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState=is_window_blkK47Corelib4Init9Datatypes6option02I47Corelib4Init5Logic2eq00C47Corelib4Init5Logic3notK47Corelib7Numbers7BinNums8positive02I47Corelib4Init5Logic3and00K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr04C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic3and01K99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z;InflateFast7fromptr02K46Stdlib9micromega=RingMicromega7Formula01C56Stdlib6ZArith6BinInt1Z2ltK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08K47Corelib7Numbers7BinNums1Z01I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState=inflate_state00I99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z;InflateFast7fromptr00K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z5ZProg3blkI46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K46Stdlib9micromega=RingMicromega3Op205c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_copy5ffromC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs4ix_LC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep5il_AwC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep5il_NOI:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs4ictx00K46Stdlib9micromega=RingMicromega3Op201C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z:InffastCtx9faddr_addC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InffastModel6fr_addC56Stdlib6ZArith6BinInt1Z6of_natI47Corelib4Init9Datatypes3nat00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState<icset_outbufI99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState5icall00K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs5ix_ok00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs7ix_haswC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState9is_windowC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface7arr_lenC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs8ix_rest0C47Corelib4Init9Datatypes6lengthK47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3powC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs:iout_bytesC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep4iwinC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_defs3ffWC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame5munchC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame5wmonoK47Corelib4Init9Datatypes3nat02C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InffastModel4fvalC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs8xo_stackC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs5ix_loC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs5ix_spC45stdpp9bitvector;definitions;bv_unsignedC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep4il_SC56Stdlib6ZArith6BinInt1Z6moduloC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs8xo_stateC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep5il_AsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs5xo_niC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep5il_NIC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs8ix_inputC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs5xo_noC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs5xo_alC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs6xo_winC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs5xo_owC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep5apartC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK46Stdlib9micromega5Tauto8GFormula01I47Corelib4Init5Logic2or00I47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01K47Corelib4Init9Datatypes4list02C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame=disjoint_fromC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep:iwin_munchC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview3av8K47Corelib4Init9Datatypes6option01C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02C45stdpp9bitvector;definitions7Z_to_bvC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview7av8_nthC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Mem2waC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z:InffastCtx5faddrC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Arr:u8arr_readC47Corelib4Init5Logic9False_indC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState9ic_outbufC56Stdlib6ZArith6BinInt1Z6to_natC46Stdlib5Lists4List9nth_errorC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs>iout_bytes_nthC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface7arr_getC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Arr5u8arrC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesK46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula03C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4ZL2W8RtImageU9rtu_psegsc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_copy3CPSK47Corelib4Init9Datatypes3nat01I47Corelib4Init5Logic4True00K46Stdlib9micromega:ZMicromega;ZArithProof01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8store_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defsAiout_bytes_lengthC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses7rew_iffC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Arr>u8arr_store_okc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_copy3OBTC56Stdlib6ZArith6BinInt1Z6eq_decI47Corelib4Init6Specif7sumbool00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface7arr_setK46Stdlib9micromega5Tauto8GFormula07I47Corelib4Init5Logic5False00c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_copy3CPMC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib9LiaTuning9zify_doneK46Stdlib9micromega7EnvRing5PExpr05C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs5ix_gpC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs5ix_tpC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z:InffastCtx6ffx_ofC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z;InflateFast6x_lastC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z;InflateFast7x_lmaskC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z;InflateFast5x_endC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState:is_lencodeC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep7cp_addrC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_defs4cnotC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState;is_distcodeC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_defs5ff_nzC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState8is_wnextC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame3mkRC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs4ix_FC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs5ix_fcC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib6MState2MSK4ELinuxProcessSemantics5Riscv5Instr5instr05K4ELinuxProcessSemantics5Riscv7Prelude4tree01K4ELinuxProcessSemantics5Riscv7Prelude4tree02C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC45stdpp9bitvector;definitions6bv_addC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFast8sf_congTC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFast<sf_branch_pcC56Stdlib6ZArith6BinInt1Z3eqbK46Stdlib9micromega7EnvRing5PExpr07C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib7ZBridge6zr_litC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib7ZBridgeBinr64_unsigned_litC56Stdlib6ZArith6BinInt1Z6eqb_eqC45stdpp9bitvector;definitions9bv_signedC56Stdlib6ZArith6BinInt1Z7add_0_rC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib4StepDunsigned_Z_to_bv_addC4ELinuxProcessSemantics5Riscv7Prelude4sextC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Common8PropExec8alu_addiC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InffastModel5cblitc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_copy7w3_postK4ELinuxProcessSemantics5Riscv5Instr5instr08C47Corelib4Init9Datatypes3sndC47Corelib4Init9Datatypes3fstK4ELinuxProcessSemantics5Riscv5Instr5instr03C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFast7sf_btgtI47Corelib4Init5Logic2ex00C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_defs5ff_spC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z;InflateFast6f_holdC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z;InflateFast6f_bitsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z;InflateFast4f_inC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z;InflateFast5f_outC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_defs:FFL_intro2C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib4Exec8evt_doneC56Stdlib6ZArith6BinInt1Z7eqb_neqc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_copy;ffrom_rangeC4ELinuxProcessSemantics5Riscv7Prelude6bv_ltuC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z6ltb_geC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib6MState<unsigned_litK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega:ZMicromega;ZArithProof03C47Corelib4Init5Logic6eq_symc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_copy;ff_src_readC4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC4ELinuxProcessSemantics5Riscv7Prelude4zextC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Mem3zxbC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3MemAzext_extract_byteC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Common8PropExec9b_addsextC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFast<sf_load_goalK4ELinuxProcessSemantics5Riscv5Instr5instr06C4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setK4ELinuxProcessSemantics5Riscv3Sem4core01K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFast;sf_pair_eq1C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFast;sf_pair_eq2C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFast?sf_install_loadc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_copy?ff_out_store_okC4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Mem3le1C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib4Step>store_bytes_1'C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFast=sf_store_goalK4ELinuxProcessSemantics5Riscv5Instr5instr07C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFast8sf_transC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFast@sf_install_storeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Arr;u8arr_writeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Arr3updC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Mem=mem_inv_storeC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses;rew_iff_revC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Tac5dfactK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Tac4ibnd01C47Corelib4Init5Logic7f_equalC56Stdlib6ZArith6BinInt1Z9add_assocC47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Tac5ib_okC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Tac?store_ctx_introC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Tac9store_ctxC46Stdlib9micromega;ZifyClasses9and_morphK47Corelib4Init5Logic2or01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame6insideC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame;munch_writeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame;wmono_writec:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_copy=ic_outbuf_setC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs@iout_bytes_storec:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_copyBicset_outbuf_twicec:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_copy8obt_stepC47Corelib4Init9Datatypes4negbC46Stdlib4Bool4Bool=negb_true_iffC47Corelib4Init5Logic5proj1C35stdpp7tactics<f_equal_helpC46Stdlib4Bool4Bool>negb_false_iffc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_copy9srcn_succc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_copy:ffrom_succC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface;arr_len_setC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U=Z_infl_c_pure;le1_wz_byteC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFast:sf_evt_memC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_dkit9bv8_smallC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Mem7mem_invK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z;InflateFast3ffs01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_defs3FFLC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib4Exec3evtC45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K45stdpp9bitvector;definitions2bv01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallC4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFast8sf_cong1C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFast:sf_transMRC4ELinuxProcessSemantics5Riscv3Sem5alu64C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Common8PropExec6v_addiK47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib8StepFast;sf_evt_stepC45stdpp9bitvector;definitions:bv_extractC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_defs:PC_FF_TAILK47Corelib4Init9Datatypes4bool02I4ELinuxProcessSemantics5Riscv5Instr5instr00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00K4ELinuxProcessSemantics5Riscv5Instr5aluop01C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_defs:PC_FF_CONDK47Corelib7Numbers7BinNums1N01I47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01K4ELinuxProcessSemantics5Riscv5Instr;branch_cond01C4ELinuxProcessSemantics5Riscv3Sem2w0K4ELinuxProcessSemantics5Riscv5Instr;branch_cond05K4ELinuxProcessSemantics5Riscv5Instr5msize01I4ELinuxProcessSemantics5Riscv3Sem4core00C46Stdlib9micromega8ZifyInst7Inj_Z_ZK4ELinuxProcessSemantics5Riscv5Instr;branch_cond02C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Common8PropExec7v_addiwC45stdpp9bitvector;definitions8bv_swrapC4ELinuxProcessSemantics5Riscv3Sem5low32C4ELinuxProcessSemantics5Riscv3Sem5alu32C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Common8PropExec7w_addiwK4ELinuxProcessSemantics5Riscv5Instr5instr0;C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface4parrC56Stdlib6ZArith6BinInt1Z8max_specC56Stdlib6ZArith6BinInt1Z6ltb_ltC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib4Exec6evt_eqc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_copy6ff_w3tK46Stdlib9micromega7EnvRing5PExpr06C56Stdlib6ZArith6BinInt1Z3oppC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_dkit=bv_swrap32_idC47Corelib4Init9Datatypes7nat_indC56Stdlib6ZArith6BinInt1Z3maxc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_copy9PC_FF_W3LC56Stdlib6ZArith4Znat5Nat2Z8inj_succC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_copy6ff_w3lC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_defs9PC_FF_W3Ec:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_copy8opc_postC47Corelib4Init5Logic7and_indK47Corelib4Init5Logic2or02c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_copy9PC_FF_LPCc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_copy9PC_FF_LPDc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_copy8opa_postc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_copy8opb_postC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Common8PropExec5v_addC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib4StepFunsigned_Z_to_bv_add_rC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Common8PropExec7alu_addK4ELinuxProcessSemantics5Riscv5Instr5instr0:c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_copy7ff_do3tC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Common8PropExec6v_sltuC56Stdlib6ZArith6BinInt1Z3b2zC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib7ZBridge:v_sltu_b2zC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Common8PropExec8alu_sltuC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Common8PropExec5v_xorC56Stdlib6ZArith6BinInt1Z4lxorC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Common8PropExec7alu_xorC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Common8PropExec7v_sltiuC45stdpp9bitvector;definitions7bv_wrapC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib7ZBridge7zr_lxorC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib7ZBridge;v_sltiu_b2zC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Common8PropExec9alu_sltiuC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib7ZBridge6zr_b2zC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Common8PropExec5v_subC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Common8PropExec7alu_subc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_copy7ff_do3lC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_ukit=xor_guard_subC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_defs9PC_FF_OUTK4ELinuxProcessSemantics5Riscv5Instr5aluop05K4ELinuxProcessSemantics5Riscv5Instr5aluop06K4ELinuxProcessSemantics5Riscv5Instr5aluop02".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition PC_FF_W3L : Z := (symaddr (Symbols.Ubsan.s_inflate_fast + 0x66c)%Z).
Definition PC_FF_LPC : Z := (symaddr (Symbols.Ubsan.s_inflate_fast + 0x5ac)%Z).
Definition PC_FF_LPD : Z := (symaddr (Symbols.Ubsan.s_inflate_fast + 0x618)%Z).

Definition ffrom (X : ictx) (fr : fromptr) : Z := faddr (il_Aw (ix_L X)) (il_NO (ix_L X)) fr.

(* [N4->U] definition merged *)
Definition srcn (s : inflate_state) (out : Z) (fr : fromptr) (n : Z) : Prop :=
  match fr with FWin i => is_window_blk s <> None /\ 0 <= i /\ i + n <= (iwsz s) | FOut j => 0 <= j /\ j < out end.

(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma srcn_succ : forall s out fr n, srcn s out fr n -> 1 <= n -> srcn s (out + 1) (from_succ fr) (n - 1).
Proof. intros s out [i|j] n H Hn; cbn in *; [destruct H as (A & B & C); split; [exact A| lia] | lia]. Qed.
(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma ffrom_succ : forall X fr, ffrom X (from_succ fr) = ffrom X fr + 1.
Proof. intros X [i|j]; cbn; unfold ffrom; cbn; lia. Qed.
(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma ffrom_add : forall X fr k, ffrom X (fr_add fr k) = ffrom X fr + Z.of_nat k.
Proof. intros X fr k. unfold ffrom. apply faddr_add. Qed.

(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma icset_outbuf_twice : forall c a b, icset_outbuf (icset_outbuf c a) b = icset_outbuf c b.
Proof. intros. reflexivity. Qed.
(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma ic_outbuf_set : forall c a, ic_outbuf (icset_outbuf c a) = a.
Proof. intros. reflexivity. Qed.

Section CP.
Variables (X : ictx) (s : inflate_state) (c : icall).
Local Notation L := (ix_L X).

Definition CPM (ob : arr) (out : Z) (m : mem) : Prop :=
  u8arr usegs m (il_NO L) (iout_bytes (ix_rest0 X) (icset_outbuf c ob) out) /\ mem_inv usegs m.

(* [N4->U] definition merged *)
Definition CPS : Prop :=
  ix_ok X /\ (is_window_blk s <> None -> ix_hasw X = true) /\ (is_window_blk s <> None -> arr_len (is_window s) = iwsz s)
  /\ (forall i, 0 <= i < arr_len (is_window s) -> 0 <= arr_get (is_window s) i < 256)
  /\ Z.of_nat (length (ix_rest0 X)) < 2^31
  /\ is_wbits s = ix_wb X.   (* [N4] *)

Lemma ff_src_read : forall ob out fr n me m a,
  CPS -> u8arr usegs m (il_NO L) (iout_bytes (ix_rest0 X) (icset_outbuf c ob) out) -> iwin me L s -> munch (ffW X) me m -> wmono usegs me m ->
  0 <= out <= Z.of_nat (length (ix_rest0 X)) ->
  (forall i, 0 <= i < out -> 0 <= arr_get ob i < 256) ->
  srcn s out fr n -> 1 <= n -> a = wa (ffrom X fr) ->
  ov_read_bytes usegs m a 1 = Some [Z_to_bv 8 (fval (is_window s) ob fr)] /\ 0 <= fval (is_window s) ob fr < 256.
Proof using X s c.
  intros ob out fr n me m a (XO & Whas & Wlen & Bwin & R31 & Cwb) OUT Gwin MUf WMf Hout OBT SR Hn ->.
  destruct fr as [i|j]; cbn [fval]; cbn in SR.
  - destruct SR as (NWB & Hi & Hin). pose proof (Whas NWB) as HASW. ix_open XO. pose proof (xo_win _ XO HASW) as XW.
    apply (iwin_munch me m L s (ffW X)) in Gwin; [| exact MUf | exact WMf | intros _; unfold ffW; cbn [disjoint_from]; isep ].
    unfold iwin in Gwin. destruct (is_window_blk s) eqn:EWB; [|exfalso; apply NWB; reflexivity].
    pose proof (Wlen NWB) as WL.
    assert (RB : 0 <= arr_get (is_window s) i < 256) by (apply Bwin; lia). split; [|exact RB].
    apply (u8arr_read usegs m (il_Aw L) (av8 (is_window s) (iwsz s)) i); [exact Gwin| apply av8_nth; lia| lia| unfold ffrom; cbn; reflexivity].
  - assert (RB : 0 <= arr_get ob j < 256) by (apply OBT; lia). split; [|exact RB].
    apply (u8arr_read usegs m (il_NO L) (iout_bytes (ix_rest0 X) (icset_outbuf c ob) out) j); [exact OUT| | lia| unfold ffrom; cbn; reflexivity].
    rewrite (iout_bytes_nth (ix_rest0 X) (icset_outbuf c ob) out j) by lia. reflexivity.
Qed. (* DEV STUB         (             r13): needs a U proof *)
(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma ff_out_store_ok : forall ob out m a,
  u8arr usegs m (il_NO L) (iout_bytes (ix_rest0 X) (icset_outbuf c ob) out) -> 0 <= out < Z.of_nat (length (ix_rest0 X)) ->
  a = wa (il_NO L + out) -> store_ok usegs m a 1 = true.
Proof.
  intros ob out m a OUT Hout ->.
  pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB.
  apply (u8arr_store_ok usegs m (il_NO L) (iout_bytes (ix_rest0 X) (icset_outbuf c ob) out) out); [exact OUT| rewrite LOB; lia| reflexivity].
Qed.

Definition OBT (ob : arr) (out : Z) : Prop := forall i, 0 <= i < out -> 0 <= arr_get ob i < 256.
(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma obt_step : forall ob out v, OBT ob out -> 0 <= out < arr_len ob -> 0 <= v < 256 -> OBT (arr_set ob out v) (out + 1).
Proof.
  intros ob out v H Ho Hv i Hi. destruct (Z.eq_dec i out) as [->|NE].
  - rewrite arr_get_set_same by lia. exact Hv.
  - rewrite arr_get_set_other by lia. apply H. lia.
Qed.

Lemma ffrom_range : forall out fr n, CPS -> srcn s out fr n -> 0 <= n -> out + n <= Z.of_nat (length (ix_rest0 X)) ->
  0 < ffrom X fr /\ ffrom X fr + n <= ix_lo X.
Proof using X s.
  intros out fr n (XO & Whas & Wlen & Bwin & R31 & Cwb) SR Hn Hon. ix_open XO. destruct fr as [i|j]; cbn in SR; unfold ffrom; cbn [faddr].
  - destruct SR as (NWB & Hi & Hin). pose proof (xo_win _ XO (Whas NWB)). iwsz_all. lia.
  - lia.
Qed. (* DEV STUB         (             r13): needs a U proof *)
End CP.

Ltac out_write OUT LOB ob out v :=
  let OUT2 := fresh "OUT" in
  lazymatch type of OUT with
  | u8arr _ ?m (il_NO (ix_L ?X)) (iout_bytes _ (icset_outbuf ?c _) _) =>

      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ ?a ?bs) _) =>
        replace (write_to_mem m a bs) with (write_to_mem m (wa (il_NO (ix_L X) + out)) bs) by (f_equal; unfold wa; word_eq_tac) end;
      pose proof (u8arr_write usegs m (il_NO (ix_L X)) _ out (Z_to_bv 8 v) OUT ltac:(rewrite LOB; lia)) as OUT2; clear OUT;
      store_done;
      rewrite iout_bytes_store in OUT2 by (rewrite ?ic_outbuf_set, ?arr_len_set; lia);
      rewrite icset_outbuf_twice, ic_outbuf_set in OUT2;
      clear LOB;
      pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c (arr_set ob out v)) (out + 1) ltac:(lia)) as LOB;
      apply (f_equal Z.of_nat) in LOB;
      rename OUT2 into OUT
  end.

Ltac cp_load HS OUT Gwin MUf WMf OBT SR fr ob out n ae RV :=
  let RD := fresh "RD" in
  lazymatch goal with X : ictx, s : inflate_state, c : icall |- evt _ _ (MS _ _ _ _ _ ?m _) =>
    destruct (ff_src_read X s c ob out fr n _ m (wa ae) HS OUT Gwin MUf WMf ltac:(lia) OBT SR ltac:(lia)
                ltac:(unfold wa; first [ f_equal; lia | f_equal; rewrite ?ffrom_succ, ?ffrom_add; cbn [Z.of_nat Pos.to_nat Pos.iter_op Nat.add]; lia
                                        | unfold ffrom; cbn [faddr from_succ]; word_eq_tac ])) as [RD RV];
    zs; cbv beta; rewrite (bv8_small _ RV); clear RD
  end.

Ltac cp_store OUT LOB ob out v RV :=
  let SOK := fresh "SOK" in
  lazymatch goal with X : ictx, c : icall |- evt _ _ (MS _ _ _ _ _ ?m _) =>
    pose proof (ff_out_store_ok X c ob out m (wa (il_NO (ix_L X) + out)) OUT ltac:(lia) eq_refl) as SOK;
    zs; rewrite le1_wz_byte by exact RV;
    out_write OUT LOB ob out v; try clear SOK
  end.

Ltac cp_loadr HS OUT Gwin MUf WMf OBT SR fr ob out n ae RV :=
  let RD := fresh "RD" in
  lazymatch goal with X : ictx, s : inflate_state, c : icall |- evt _ _ (MS _ _ _ _ _ ?m _) =>
    destruct (ff_src_read X s c ob out fr n _ m (wa ae) HS OUT Gwin MUf WMf ltac:(lia) OBT SR ltac:(lia)
                ltac:(unfold wa; first [ f_equal; lia | f_equal; rewrite ?ffrom_succ, ?ffrom_add; cbn [Z.of_nat Pos.to_nat Pos.iter_op Nat.add]; lia
                                        | unfold ffrom; cbn [faddr from_succ]; word_eq_tac ])) as [RD RV];
    repeat zs; cbv beta; try rewrite (bv8_small _ RV); clear RD
  end.

Section W3.
Variables (X : ictx) (s : inflate_state) (c : icall) (r : iregs).

Definition w3_post (hold bits fin : Z) (obF : arr) (outF : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x5 x6 x7 x9 x13 x23 x27 x29 m',
    ms' = FFL X s c r (mkF fin outF hold bits 0 0 0 (FOut 0) obF) PC_FF_COND x1 x5 x6 x7 x9 x13 x23 x27 x29 m'
    /\ munch (ffW X) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ CPM X c obF outF m' /\ OBT obF outF.

Local Ltac w3_fin OUT OBT MUf WMf :=
  apply evt_done; unfold w3_post; do 10 eexists;
  split; [eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg|];
  split; [exact MUf|]; split; [exact WMf|]; split; [assumption|]; split; [split; [exact OUT| assumption]| exact OBT].

Lemma ff_w3t : forall fr ob out0 out len hold bits fin obF outF (x5 x6 x7 x9 x13 x23 : word) me m,
  CPS X s -> CPM X c ob out m -> iwin me (ix_L X) s -> munch (ffW X) me m -> wmono usegs me m ->
  0 <= out0 <= out -> out + len <= Z.of_nat (length (ix_rest0 X)) -> (len = 0 \/ len = 1 \/ len = 2) -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> (1 <= len -> srcn s out fr len) ->
  0 <= hold < 2^64 -> 0 <= bits < 2^32 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) fr ob out (Z.to_nat len) -> outF = out + len ->
  evt usegs (w3_post hold bits fin obF outF me)
    (FFL X s c r (mkF fin out0 hold bits 0 0 0 (FOut 0) ob) PC_FF_TAIL (wz (il_NO (ix_L X) + out)) x5 x6 x7 x9 x13 x23 (wz len) (wz (ffrom X fr)) m).
Proof using X s c r.
  intros fr ob out0 out len hold bits fin obF outF x5 x6 x7 x9 x13 x23 me m HS [OUT MI] Gwin MUf WMf Ho Hol Hlen Lob OBT SR Rh Rb Rfin EobF EoutF.
  pose proof HS as (XO & Whas & Wlen & Bwin & R31 & Cwb). ix_open XO. unfold FFL, ff_sp. cbn [f_hold f_in f_out f_bits].
  unfold ffW in MUf. subst obF outF.
  pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  zs. br_cases K.
  - assert (E0 : len = 0) by lia.
    do 2 zs. apply evt_done; unfold w3_post; do 10 eexists.
    split; [eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg|].
    split; [exact MUf|]. split; [exact WMf|]. split; [assumption|].
    rewrite E0. change (Z.to_nat 0) with 0%nat. cbn [cblit]. rewrite Z.add_0_r.
    split; [split; [exact OUT| assumption]| exact OBT].
  - assert (Hl1 : 1 <= len) by lia. pose proof (SR Hl1) as SR'. clear SR.
    pose proof (ffrom_range X s out fr len HS SR' ltac:(lia) ltac:(lia)) as RFR.
    zs. zs. br_false. zs. zs. br_false.
    cp_load HS OUT Gwin MUf WMf OBT SR' fr ob out len (ffrom X fr) RV.
    set (v0 := fval (is_window s) ob fr) in *.
    cp_store OUT LOB ob out v0 RV.
    pose proof (obt_step ob out v0 OBT ltac:(lia) RV) as OBT1.
    zs. br_cases K1.
    + assert (E1 : len = 1) by lia. subst len. subst v0.
      cbn [Z.to_nat Pos.to_nat Pos.iter_op Nat.add cblit]. w3_fin OUT OBT1 MUf WMf.
    + assert (E2 : len = 2) by lia. subst len.
      pose proof (srcn_succ s out fr 2 SR' ltac:(lia)) as SR1.
      Set Printing Width 3000.
      zs. br_false. zs. br_false.
      cp_load HS OUT Gwin MUf WMf OBT1 SR1 (from_succ fr) (arr_set ob out v0) (out + 1) 1 (ffrom X fr + 1) RV0.
      set (v1 := fval (is_window s) (arr_set ob out v0) (from_succ fr)) in *.
      zs.
      cp_store OUT LOB (arr_set ob out v0) (out + 1) v1 RV0.
      pose proof (obt_step _ _ v1 OBT1 ltac:(rewrite arr_len_set; lia) RV0) as OBT2.
      replace (out + 1 + 1) with (out + 2) in OUT, OBT2 by lia. subst v1 v0.
      zs. cbn [Z.to_nat Pos.to_nat Pos.iter_op Nat.add cblit]. w3_fin OUT OBT2 MUf WMf.
Qed.
Local Ltac ffreg2 :=
  first [ ffreg
        | f_equal; rewrite ?ffrom_add, ?ffrom_succ; unfold ffrom; cbn [faddr Z.of_nat Pos.to_nat Pos.iter_op Nat.add]; lia
        | try match goal with H : win_addr _ _ = il_Aw _ |- _ => rewrite H end; unfold ffrom; cbn [faddr]; ffreg ].

Lemma ff_w3l : forall k fr ob out0 out len hold bits fin obF outF (x6 x7 x9 x23 : word) me m,
  CPS X s -> CPM X c ob out m -> iwin me (ix_L X) s -> munch (ffW X) me m -> wmono usegs me m ->
  0 <= out0 <= out -> out + len <= Z.of_nat (length (ix_rest0 X)) -> 3 <= len -> len <= 3 * Z.of_nat k -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> srcn s out fr len ->
  0 <= hold < 2^64 -> 0 <= bits < 2^32 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) fr ob out (Z.to_nat len) -> outF = out + len ->
  evt usegs (w3_post hold bits fin obF outF me)
    (FFL X s c r (mkF fin out0 hold bits 0 0 0 (FOut 0) ob) PC_FF_W3L (wz (il_NO (ix_L X) + out)) (wz (ffrom X fr)) x6 x7 x9 (wz (il_NO (ix_L X) + out)) x23 (wz len) (wz (ffrom X fr)) m).
Proof using X s c r.
  intros k. induction k as [|k IH]; intros fr ob out0 out len hold bits fin obF outF x6 x7 x9 x23 me m HS [OUT MI] Gwin MUf WMf Ho Hol H3 Hk Lob OBT SR Rh Rb Rfin EobF EoutF; [lia|].
  pose proof HS as (XO & Whas & Wlen & Bwin & R31 & Cwb). ix_open XO. unfold FFL, ff_sp. cbn [f_hold f_in f_out f_bits].
  pose proof (ffrom_range X s out fr len HS SR ltac:(lia) ltac:(lia)) as RFR.
  pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  unfold ffW in MUf.
  zs. zs. br_false. zs. zs. br_false.
  cp_loadr HS OUT Gwin MUf WMf OBT SR fr ob out len (ffrom X fr) RV.
  set (v0 := fval (is_window s) ob fr) in *.
  cp_store OUT LOB ob out v0 RV.
  pose proof (obt_step ob out v0 OBT ltac:(lia) RV) as OBT1.
  pose proof (srcn_succ s out fr len SR ltac:(lia)) as SR1.
  repeat zs. br_false. repeat zs. br_false.
  cp_loadr HS OUT Gwin MUf WMf OBT1 SR1 (from_succ fr) (arr_set ob out v0) (out + 1) (len - 1) (ffrom X fr + 1) RV0.
  set (v1 := fval (is_window s) (arr_set ob out v0) (from_succ fr)) in *.
  cp_store OUT LOB (arr_set ob out v0) (out + 1) v1 RV0.
  pose proof (obt_step _ _ v1 OBT1 ltac:(rewrite arr_len_set; lia) RV0) as OBT2.
  pose proof (srcn_succ s (out + 1) (from_succ fr) (len - 1) SR1 ltac:(lia)) as SR2.
  repeat zs. br_false. repeat zs. br_false.
  cp_loadr HS OUT Gwin MUf WMf OBT2 SR2 (from_succ (from_succ fr)) (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) (len - 1 - 1) (ffrom X fr + 2) RV1.
  set (v2 := fval (is_window s) (arr_set (arr_set ob out v0) (out + 1) v1) (from_succ (from_succ fr))) in *.
  cp_store OUT LOB (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) v2 RV1.
  pose proof (obt_step _ _ v2 OBT2 ltac:(rewrite !arr_len_set; lia) RV1) as OBT3.
  pose proof (srcn_succ s (out + 1 + 1) (from_succ (from_succ fr)) (len - 1 - 1) SR2 ltac:(lia)) as SR3.
  replace (len - 1 - 1 - 1) with (len - 3) in SR3 by lia.
  set (ob3 := arr_set (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) v2) in *.
  assert (EobF3 : obF = cblit (is_window s) (from_succ (from_succ (from_succ fr))) ob3 (out + 1 + 1 + 1) (Z.to_nat (len - 3))).
  { subst obF ob3 v0 v1 v2. replace (Z.to_nat len) with (S (S (S (Z.to_nat (len - 3))))) by lia. reflexivity. }
  assert (Lob3 : arr_len ob3 = Z.of_nat (length (ix_rest0 X))) by (subst ob3; rewrite !arr_len_set; exact Lob).
  clearbody ob3. clear OBT OBT1 OBT2 SR SR1 SR2 EobF RV RV0 RV1.
  repeat zs. br_cases K.
  - eapply evt_eq; [| eapply (IH (from_succ (from_succ (from_succ fr))) ob3 out0 (out + 1 + 1 + 1) (len - 3));
      first [exact HS | split; [exact OUT| assumption] | exact Gwin | exact MUf | exact WMf | exact EobF3 | exact OBT3 | exact SR3 | lia] ].
    eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2.
  - zs. zs.
    eapply evt_eq; [| eapply (ff_w3t (from_succ (from_succ (from_succ fr))) ob3 out0 (out + 1 + 1 + 1) (len - 3));
      first [exact HS | split; [exact OUT| assumption] | exact Gwin | exact MUf | exact WMf | exact EobF3 | exact OBT3 | intros _; exact SR3 | lia] ].
    eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2.
Qed.
Lemma ff_w3 : forall fr ob out len hold bits fin obF outF (x1 x5 x6 x7 x9 x13 x23 : word) me m,
  CPS X s -> CPM X c ob out m -> iwin me (ix_L X) s -> munch (ffW X) me m -> wmono usegs me m ->
  0 <= out -> out + len <= Z.of_nat (length (ix_rest0 X)) -> 0 <= len -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> (1 <= len -> srcn s out fr len) ->
  0 <= hold < 2^64 -> 0 <= bits < 2^32 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) fr ob out (Z.to_nat len) -> outF = out + len ->
  evt usegs (w3_post hold bits fin obF outF me)
    (FFL X s c r (mkF fin out hold bits 0 0 0 (FOut 0) ob) PC_FF_W3E x1 x5 x6 x7 x9 x13 x23 (wz len) (wz (ffrom X fr)) m).
Proof using X s c r.
  intros fr ob out len hold bits fin obF outF x1 x5 x6 x7 x9 x13 x23 me m HS [OUT MI] Gwin MUf WMf Ho Hol Hlen Lob OBT SR Rh Rb Rfin EobF EoutF.
  pose proof HS as (XO & Whas & Wlen & Bwin & R31 & Cwb). ix_open XO. unfold FFL, ff_sp. cbn [f_hold f_in f_out f_bits].
  unfold ffW in MUf.
  repeat zs. br_cases K.
  - eapply evt_eq; [| eapply (ff_w3t fr ob out out len); first [exact HS | split; [exact OUT| assumption] | exact Gwin | exact MUf | exact WMf | exact EobF | exact OBT | exact SR | lia] ].
    eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2.
  - zs. zs.
    eapply evt_eq; [| eapply (ff_w3l (Z.to_nat len) fr ob out out len); first [exact HS | split; [exact OUT| assumption] | exact Gwin | exact MUf | exact WMf | exact EobF | exact OBT | exact (SR ltac:(lia)) | lia] ].
    eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2.
Qed. (* DEV STUB         (             r13): needs a U proof *)
Definition opc_post (pc' : Z) (hold bits fin : Z) (frF : fromptr) (obF : arr) (outF : Z) (x9 x23 x27 : word) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x7 m',
    ms' = FFL X s c r (mkF fin outF hold bits 0 0 0 (FOut 0) obF) pc' (wz (il_NO (ix_L X) + outF)) (wz 0) (wz (ffrom X frF)) x7 x9 (wz (il_NO (ix_L X) + outF)) x23 x27 (wz (ffrom X frF)) m'
    /\ munch (ffW X) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ CPM X c obF outF m' /\ OBT obF outF.

Lemma ff_opcd : forall pce pcx k fr ob out cnt hold bits fin frF obF outF (x1 x7 x9 x23 x27 : word) me m,
  (pce = PC_FF_LPC /\ pcx = (symaddr (Symbols.Ubsan.s_inflate_fast + 0x5d8)%Z) \/ pce = PC_FF_LPD /\ pcx = (symaddr (Symbols.Ubsan.s_inflate_fast + 0x644)%Z)) ->
  CPS X s -> CPM X c ob out m -> iwin me (ix_L X) s -> munch (ffW X) me m -> wmono usegs me m ->
  0 <= out -> out + cnt <= Z.of_nat (length (ix_rest0 X)) -> 1 <= cnt -> cnt <= Z.of_nat k -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> srcn s out fr cnt ->
  0 <= hold < 2^64 -> 0 <= bits < 2^32 -> 0 <= fin <= arr_len (ix_input X) ->
  frF = fr_add fr (Z.to_nat cnt) -> obF = cblit (is_window s) fr ob out (Z.to_nat cnt) -> outF = out + cnt ->
  evt usegs (opc_post pcx hold bits fin frF obF outF x9 x23 x27 me)
    (FFL X s c r (mkF fin out hold bits 0 0 0 (FOut 0) ob) pce x1 (wz cnt) (wz (ffrom X fr)) x7 x9 (wz (il_NO (ix_L X) + out)) x23 x27 (wz (ffrom X fr)) m).
Proof using X s c r.
  intros pce pcx k. revert pce pcx. induction k as [|k IH]; [intros; lia|].
  intros pce pcx fr ob out cnt hold bits fin frF obF outF x1 x7 x9 x23 x27 me m HP HS [OUT MI] Gwin MUf WMf Ho Hol Hc Hk Lob OBT SR Rh Rb Rfin EfrF EobF EoutF.
  pose proof HS as (XO & Whas & Wlen & Bwin & R31 & Cwb). ix_open XO. unfold FFL, ff_sp. cbn [f_hold f_in f_out f_bits].
  pose proof (ffrom_range X s out fr cnt HS SR ltac:(lia) ltac:(lia)) as RFR.
  pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  unfold ffW in MUf.
  destruct HP as [[-> ->] | [-> ->]]; unfold PC_FF_LPC, PC_FF_LPD.
  - repeat zs. br_false. repeat zs. br_false.
    cp_loadr HS OUT Gwin MUf WMf OBT SR fr ob out cnt (ffrom X fr) RV.
    set (v0 := fval (is_window s) ob fr) in *.
    cp_store OUT LOB ob out v0 RV.
    pose proof (obt_step ob out v0 OBT ltac:(lia) RV) as OBT1.
    pose proof (srcn_succ s out fr cnt SR ltac:(lia)) as SR1.
    assert (Lob1 : arr_len (arr_set ob out v0) = Z.of_nat (length (ix_rest0 X))) by (rewrite arr_len_set; exact Lob).
    assert (EobF1 : obF = cblit (is_window s) (from_succ fr) (arr_set ob out v0) (out + 1) (Z.to_nat (cnt - 1)))
      by (subst obF v0; replace (Z.to_nat cnt) with (S (Z.to_nat (cnt - 1))) by lia; reflexivity).
    assert (EfrF1 : frF = fr_add (from_succ fr) (Z.to_nat (cnt - 1)))
      by (subst frF; replace (Z.to_nat cnt) with (S (Z.to_nat (cnt - 1))) by lia; reflexivity).
    repeat zs. br_cases K.
    + eapply evt_eq; [| eapply (IH _ _ (from_succ fr) (arr_set ob out v0) (out + 1) (cnt - 1));
        first [exact HS | split; [exact OUT| assumption] | exact Gwin | exact MUf | exact WMf | exact EfrF1 | exact EobF1 | exact OBT1 | exact SR1 | exact Lob1 | lia | (left; split; reflexivity) | (right; split; reflexivity) ] ].
      eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2.
    + assert (E1 : cnt = 1) by lia.
      apply evt_done; unfold opc_post; do 2 eexists.
      split; [eapply FFL_intro2; cbn [f_hold f_in f_out f_bits];
              first [ffreg2 | rewrite EfrF1, E1; change (Z.to_nat (1 - 1)) with 0%nat; cbn [fr_add]; ffreg2 ] |].
      split; [exact MUf|]; split; [exact WMf|]; split; [assumption|].
      rewrite EobF1, EoutF, E1; change (Z.to_nat (1 - 1)) with 0%nat; cbn [cblit].
      split; [split; [exact OUT| assumption]| exact OBT1].
  - repeat zs. br_false. repeat zs. br_false.
    cp_loadr HS OUT Gwin MUf WMf OBT SR fr ob out cnt (ffrom X fr) RV.
    set (v0 := fval (is_window s) ob fr) in *.
    cp_store OUT LOB ob out v0 RV.
    pose proof (obt_step ob out v0 OBT ltac:(lia) RV) as OBT1.
    pose proof (srcn_succ s out fr cnt SR ltac:(lia)) as SR1.
    assert (Lob1 : arr_len (arr_set ob out v0) = Z.of_nat (length (ix_rest0 X))) by (rewrite arr_len_set; exact Lob).
    assert (EobF1 : obF = cblit (is_window s) (from_succ fr) (arr_set ob out v0) (out + 1) (Z.to_nat (cnt - 1)))
      by (subst obF v0; replace (Z.to_nat cnt) with (S (Z.to_nat (cnt - 1))) by lia; reflexivity).
    assert (EfrF1 : frF = fr_add (from_succ fr) (Z.to_nat (cnt - 1)))
      by (subst frF; replace (Z.to_nat cnt) with (S (Z.to_nat (cnt - 1))) by lia; reflexivity).
    repeat zs. br_cases K.
    + eapply evt_eq; [| eapply (IH _ _ (from_succ fr) (arr_set ob out v0) (out + 1) (cnt - 1));
        first [exact HS | split; [exact OUT| assumption] | exact Gwin | exact MUf | exact WMf | exact EfrF1 | exact EobF1 | exact OBT1 | exact SR1 | exact Lob1 | lia | (left; split; reflexivity) | (right; split; reflexivity) ] ].
      eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2.
    + assert (E1 : cnt = 1) by lia.
      apply evt_done; unfold opc_post; do 2 eexists.
      split; [eapply FFL_intro2; cbn [f_hold f_in f_out f_bits];
              first [ffreg2 | rewrite EfrF1, E1; change (Z.to_nat (1 - 1)) with 0%nat; cbn [fr_add]; ffreg2 ] |].
      split; [exact MUf|]; split; [exact WMf|]; split; [assumption|].
      rewrite EobF1, EoutF, E1; change (Z.to_nat (1 - 1)) with 0%nat; cbn [cblit].
      split; [split; [exact OUT| assumption]| exact OBT1].
Qed. (* DEV STUB         (             r13): needs a U proof *)
Definition opa_post (hold bits fin : Z) (frF : fromptr) (obF : arr) (outF : Z) (x23 x27 : word) (m : mem) : machine_state -> Prop :=
  fun ms' => exists m',
    ms' = FFL X s c r (mkF fin outF hold bits 0 0 0 (FOut 0) obF) (symaddr (Symbols.Ubsan.s_inflate_fast + 0x46c)%Z) (wz 0) (wz (il_NO (ix_L X) + outF + 1)) (wz (ffrom X frF)) (wz (il_NO (ix_L X) + outF))
            (wz (il_NO (ix_L X) + outF)) (wz (il_NO (ix_L X) + outF)) x23 x27 (wz (ffrom X frF)) m'
    /\ munch (ffW X) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ CPM X c obF outF m' /\ OBT obF outF.

Lemma ff_opa : forall k fr ob out cnt hold bits fin frF obF outF (x9 x13 x23 x27 : word) me m,
  CPS X s -> CPM X c ob out m -> iwin me (ix_L X) s -> munch (ffW X) me m -> wmono usegs me m ->
  0 <= out -> out + cnt <= Z.of_nat (length (ix_rest0 X)) -> 1 <= cnt -> cnt <= Z.of_nat k -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> srcn s out fr cnt ->
  0 <= hold < 2^64 -> 0 <= bits < 2^32 -> 0 <= fin <= arr_len (ix_input X) ->
  frF = fr_add fr (Z.to_nat cnt) -> obF = cblit (is_window s) fr ob out (Z.to_nat cnt) -> outF = out + cnt ->
  evt usegs (opa_post hold bits fin frF obF outF x23 x27 me)
    (FFL X s c r (mkF fin out hold bits 0 0 0 (FOut 0) ob) (symaddr (Symbols.Ubsan.s_inflate_fast + 0x438)%Z) (wz cnt) (wz (il_NO (ix_L X) + out + 1)) (wz (ffrom X fr)) (wz (il_NO (ix_L X) + out))
         x9 x13 x23 x27 (wz (ffrom X fr)) m).
Proof using X s c r.
  intros k. induction k as [|k IH]; [intros; lia|].
  intros fr ob out cnt hold bits fin frF obF outF x9 x13 x23 x27 me m HS [OUT MI] Gwin MUf WMf Ho Hol Hc Hk Lob OBT SR Rh Rb Rfin EfrF EobF EoutF.
  pose proof HS as (XO & Whas & Wlen & Bwin & R31 & Cwb). ix_open XO. unfold FFL, ff_sp. cbn [f_hold f_in f_out f_bits].
  pose proof (ffrom_range X s out fr cnt HS SR ltac:(lia) ltac:(lia)) as RFR.
  pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  unfold ffW in MUf.
  repeat zs. br_false. repeat zs. br_false.
  cp_loadr HS OUT Gwin MUf WMf OBT SR fr ob out cnt (ffrom X fr) RV.
  set (v0 := fval (is_window s) ob fr) in *.
  cp_store OUT LOB ob out v0 RV.
  pose proof (obt_step ob out v0 OBT ltac:(lia) RV) as OBT1.
  pose proof (srcn_succ s out fr cnt SR ltac:(lia)) as SR1.
  assert (Lob1 : arr_len (arr_set ob out v0) = Z.of_nat (length (ix_rest0 X))) by (rewrite arr_len_set; exact Lob).
  assert (EobF1 : obF = cblit (is_window s) (from_succ fr) (arr_set ob out v0) (out + 1) (Z.to_nat (cnt - 1)))
    by (subst obF v0; replace (Z.to_nat cnt) with (S (Z.to_nat (cnt - 1))) by lia; reflexivity).
  assert (EfrF1 : frF = fr_add (from_succ fr) (Z.to_nat (cnt - 1)))
    by (subst frF; replace (Z.to_nat cnt) with (S (Z.to_nat (cnt - 1))) by lia; reflexivity).
  repeat zs. br_cases K.
  + eapply evt_eq; [| eapply (IH (from_succ fr) (arr_set ob out v0) (out + 1) (cnt - 1));
      first [exact HS | split; [exact OUT| assumption] | exact Gwin | exact MUf | exact WMf | exact EfrF1 | exact EobF1 | exact OBT1 | exact SR1 | exact Lob1 | lia ] ].
    eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2.
  + assert (E1 : cnt = 1) by lia.
    apply evt_done; unfold opa_post; do 1 eexists.
    split; [eapply FFL_intro2; cbn [f_hold f_in f_out f_bits];
            first [ffreg2 | rewrite EfrF1, E1; change (Z.to_nat (1 - 1)) with 0%nat; cbn [fr_add]; ffreg2 ] |].
    split; [exact MUf|]; split; [exact WMf|]; split; [assumption|].
    rewrite EobF1, EoutF, E1; change (Z.to_nat (1 - 1)) with 0%nat; cbn [cblit].
    split; [split; [exact OUT| assumption]| exact OBT1].
Qed. (* DEV STUB         (             r9): needs a U proof *)
Definition opb_post (out0 hold bits fin : Z) (frF : fromptr) (obF : arr) (outF : Z) (x23 x27 : word) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x6 m',
    ms' = FFL X s c r (mkF fin out0 hold bits 0 0 0 (FOut 0) obF) (symaddr (Symbols.Ubsan.s_inflate_fast + 0x4ac)%Z) (wz (il_NO (ix_L X) + outF)) (wz (ffrom X frF)) x6 (wz (ffrom X frF)) (wz (il_NO (ix_L X) + outF))
            (wz (il_NO (ix_L X) + outF)) x23 x27 (wz 0) m'
    /\ munch (ffW X) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ CPM X c obF outF m' /\ OBT obF outF.

Lemma ff_opb : forall k fr ob out0 out cnt hold bits fin frF obF outF (x1 x6 x23 x27 : word) me m,
  CPS X s -> CPM X c ob out m -> iwin me (ix_L X) s -> munch (ffW X) me m -> wmono usegs me m ->
  0 <= out0 <= out -> out + cnt <= Z.of_nat (length (ix_rest0 X)) -> 1 <= cnt -> cnt <= Z.of_nat k -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> srcn s out fr cnt ->
  0 <= hold < 2^64 -> 0 <= bits < 2^32 -> 0 <= fin <= arr_len (ix_input X) ->
  frF = fr_add fr (Z.to_nat cnt) -> obF = cblit (is_window s) fr ob out (Z.to_nat cnt) -> outF = out + cnt ->
  evt usegs (opb_post out0 hold bits fin frF obF outF x23 x27 me)
    (FFL X s c r (mkF fin out0 hold bits 0 0 0 (FOut 0) ob) (symaddr (Symbols.Ubsan.s_inflate_fast + 0x480)%Z) x1 (wz (ffrom X fr)) x6 (wz (ffrom X fr)) (wz (il_NO (ix_L X) + out))
         (wz (il_NO (ix_L X) + out)) x23 x27 (wz cnt) m).
Proof using X s c r.
  intros k. induction k as [|k IH]; [intros; lia|].
  intros fr ob out0 out cnt hold bits fin frF obF outF x1 x6 x23 x27 me m HS [OUT MI] Gwin MUf WMf Ho Hol Hc Hk Lob OBT SR Rh Rb Rfin EfrF EobF EoutF.
  pose proof HS as (XO & Whas & Wlen & Bwin & R31 & Cwb). ix_open XO. unfold FFL, ff_sp. cbn [f_hold f_in f_out f_bits].
  pose proof (ffrom_range X s out fr cnt HS SR ltac:(lia) ltac:(lia)) as RFR.
  pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  unfold ffW in MUf.
  repeat zs. br_false. repeat zs. br_false.
  cp_loadr HS OUT Gwin MUf WMf OBT SR fr ob out cnt (ffrom X fr) RV.
  set (v0 := fval (is_window s) ob fr) in *.
  cp_store OUT LOB ob out v0 RV.
  pose proof (obt_step ob out v0 OBT ltac:(lia) RV) as OBT1.
  pose proof (srcn_succ s out fr cnt SR ltac:(lia)) as SR1.
  assert (Lob1 : arr_len (arr_set ob out v0) = Z.of_nat (length (ix_rest0 X))) by (rewrite arr_len_set; exact Lob).
  assert (EobF1 : obF = cblit (is_window s) (from_succ fr) (arr_set ob out v0) (out + 1) (Z.to_nat (cnt - 1)))
    by (subst obF v0; replace (Z.to_nat cnt) with (S (Z.to_nat (cnt - 1))) by lia; reflexivity).
  assert (EfrF1 : frF = fr_add (from_succ fr) (Z.to_nat (cnt - 1)))
    by (subst frF; replace (Z.to_nat cnt) with (S (Z.to_nat (cnt - 1))) by lia; reflexivity).
  repeat zs. br_cases K.
  + eapply evt_eq; [| eapply (IH (from_succ fr) (arr_set ob out v0) out0 (out + 1) (cnt - 1));
      first [exact HS | split; [exact OUT| assumption] | exact Gwin | exact MUf | exact WMf | exact EfrF1 | exact EobF1 | exact OBT1 | exact SR1 | exact Lob1 | lia ] ].
    eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2.
  + assert (E1 : cnt = 1) by lia.
    apply evt_done; unfold opb_post; do 2 eexists.
    split; [eapply FFL_intro2; cbn [f_hold f_in f_out f_bits];
            first [ffreg2 | rewrite EfrF1, E1; change (Z.to_nat (1 - 1)) with 0%nat; cbn [fr_add]; ffreg2 ] |].
    split; [exact MUf|]; split; [exact WMf|]; split; [assumption|].
    rewrite EobF1, EoutF, E1; change (Z.to_nat (1 - 1)) with 0%nat; cbn [cblit].
    split; [split; [exact OUT| assumption]| exact OBT1].
Qed. (* DEV STUB         (             r9): needs a U proof *)
Lemma ff_do3t : forall ob out0 j len dist hold bits fin obF outF (x1 x6 x7 x9 x13 x23 : word) me m,
  CPS X s -> CPM X c ob (out0 + j) m -> iwin me (ix_L X) s -> munch (ffW X) me m -> wmono usegs me m ->
  0 <= out0 -> 0 <= j -> out0 + j + len <= Z.of_nat (length (ix_rest0 X)) -> 0 <= len <= 2 -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob (out0 + j) -> 1 <= dist <= out0 -> dist < 2^32 ->
  0 <= hold < 2^64 -> 0 <= bits < 2^32 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) (FOut (out0 + j - dist)) ob (out0 + j) (Z.to_nat len) -> outF = out0 + j + len ->
  evt usegs (w3_post hold bits fin obF outF me)
    (FFL X s c r (mkF fin out0 hold bits 0 0 0 (FOut 0) ob) (symaddr (Symbols.Ubsan.s_inflate_fast + 0x528)%Z) x1 (wz j) x6 x7 x9 x13 x23 (wz len) (wz (il_NO (ix_L X) + out0 - dist)) m).
Proof using X s c r.
  intros ob out0 j len dist hold bits fin obF outF x1 x6 x7 x9 x13 x23 me m HS [OUT MI] Gwin MUf WMf Ho Hj Hol Hlen Lob OBT Hd Hd32 Rh Rb Rfin EobF EoutF.
  pose proof HS as (XO & Whas & Wlen & Bwin & R31 & Cwb). ix_open XO. unfold FFL, ff_sp. cbn [f_hold f_in f_out f_bits].
  pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) (out0 + j) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  unfold ffW in MUf.
  assert (SR : srcn s (out0 + j) (FOut (out0 + j - dist)) len) by (cbn; lia).
  repeat zs. br_cases K0.
  - assert (E0 : len = 0) by lia.
    apply evt_done; unfold w3_post; do 10 eexists.
    split; [eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2|].
    split; [exact MUf|]. split; [exact WMf|]. split; [assumption|].
    rewrite EobF, EoutF, E0. change (Z.to_nat 0) with 0%nat. cbn [cblit]. rewrite !Z.add_0_r.
    split; [split; [exact OUT| assumption]| exact OBT].
  - assert (E0 : len <> 0) by lia. pose proof (srcn_succ s (out0 + j) (FOut (out0 + j - dist)) len SR ltac:(lia)) as SR1.
    repeat zs. br_false. repeat zs. br_false.
    cp_loadr HS OUT Gwin MUf WMf OBT SR (FOut (out0 + j - dist)) ob (out0 + j) len (il_NO (ix_L X) + out0 - dist + j) RV.
    set (v0 := fval (is_window s) ob (FOut (out0 + j - dist))) in *.
    cp_store OUT LOB ob (out0 + j) v0 RV.
    pose proof (obt_step ob (out0 + j) v0 OBT ltac:(lia) RV) as OBT1.
    repeat zs. br_cases K1.
    + assert (E1 : len = 1) by lia. subst len. subst obF outF. zs. subst v0.
      cbn [Z.to_nat Pos.to_nat Pos.iter_op Nat.add cblit].
      w3_fin OUT OBT1 MUf WMf.
    + assert (E2 : len = 2) by lia. subst len.
      pose proof (srcn_succ s (out0 + j) (FOut (out0 + j - dist)) 2 SR ltac:(lia)) as SR1b. cbn [from_succ] in SR1b.
      repeat zs. br_false. repeat zs. br_false.
      cp_loadr HS OUT Gwin MUf WMf OBT1 SR1b (FOut (out0 + j - dist + 1)) (arr_set ob (out0 + j) v0) (out0 + j + 1) 1 (il_NO (ix_L X) + out0 - dist + j + 1) RV0.
      set (v1 := fval (is_window s) (arr_set ob (out0 + j) v0) (FOut (out0 + j - dist + 1))) in *.
      repeat zs.
      cp_store OUT LOB (arr_set ob (out0 + j) v0) (out0 + j + 1) v1 RV0.
      pose proof (obt_step _ _ v1 OBT1 ltac:(rewrite arr_len_set; lia) RV0) as OBT2.
      zs. zs.
      rewrite EobF, EoutF. change (Z.to_nat 2) with 2%nat. cbn [cblit from_succ]. subst v0 v1.
      replace (out0 + j + 2) with (out0 + j + 1 + 1) by lia.
      apply evt_done; unfold w3_post; do 10 eexists.
      split; [eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2|].
      split; [exact MUf|]. split; [exact WMf|]. split; [assumption|].
      replace (out0 + j + 1 + 1) with (out0 + j + 2) in OUT, OBT2 |- * by lia.
      split; [split; [exact OUT| assumption]| exact OBT2].
Qed. (* DEV STUB         (             r13): needs a U proof *)
Lemma ff_do3l : forall k ob out0 j len dist hold bits fin obF outF (x1 x6 x7 x9 x13 x23 : word) me m,
  CPS X s -> CPM X c ob (out0 + j) m -> iwin me (ix_L X) s -> munch (ffW X) me m -> wmono usegs me m ->
  0 <= out0 -> 0 <= j -> out0 + j + len <= Z.of_nat (length (ix_rest0 X)) -> 3 <= len -> len <= 3 * Z.of_nat k -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob (out0 + j) -> 1 <= dist <= out0 -> dist < 2^32 ->
  0 <= hold < 2^64 -> 0 <= bits < 2^32 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) (FOut (out0 + j - dist)) ob (out0 + j) (Z.to_nat len) -> outF = out0 + j + len ->
  evt usegs (w3_post hold bits fin obF outF me)
    (FFL X s c r (mkF fin out0 hold bits 0 0 0 (FOut 0) ob) (symaddr (Symbols.Ubsan.s_inflate_fast + 0x4d4)%Z) x1 (wz j) x6 x7 x9 x13 x23 (wz len) (wz (il_NO (ix_L X) + out0 - dist)) m).
Proof using X s c r.
  intros k. induction k as [|k IH]; [intros; lia|].
  intros ob out0 j len dist hold bits fin obF outF x1 x6 x7 x9 x13 x23 me m HS [OUT MI] Gwin MUf WMf Ho Hj Hol H3 Hk Lob OBT Hd Hd32 Rh Rb Rfin EobF EoutF.
  pose proof HS as (XO & Whas & Wlen & Bwin & R31 & Cwb). ix_open XO. unfold FFL, ff_sp. cbn [f_hold f_in f_out f_bits].
  pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) (out0 + j) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  unfold ffW in MUf.
  assert (SR : srcn s (out0 + j) (FOut (out0 + j - dist)) len) by (cbn; lia).
  pose proof (srcn_succ s (out0 + j) (FOut (out0 + j - dist)) len SR ltac:(lia)) as SR1. cbn [from_succ] in SR1.
  repeat zs. br_false. repeat zs. br_false.
  cp_loadr HS OUT Gwin MUf WMf OBT SR (FOut (out0 + j - dist)) ob (out0 + j) len (il_NO (ix_L X) + out0 - dist + j) RV.
  set (v0 := fval (is_window s) ob (FOut (out0 + j - dist))) in *.
  repeat zs.
  cp_store OUT LOB ob (out0 + j) v0 RV.
  pose proof (obt_step ob (out0 + j) v0 OBT ltac:(lia) RV) as OBT1.
  repeat zs. br_false. repeat zs. br_false.
  cp_loadr HS OUT Gwin MUf WMf OBT1 SR1 (FOut (out0 + j - dist + 1)) (arr_set ob (out0 + j) v0) (out0 + j + 1) (len - 1) (il_NO (ix_L X) + out0 - dist + j + 1) RV0.
  set (v1 := fval (is_window s) (arr_set ob (out0 + j) v0) (FOut (out0 + j - dist + 1))) in *.
  repeat zs.
  cp_store OUT LOB (arr_set ob (out0 + j) v0) (out0 + j + 1) v1 RV0.
  pose proof (obt_step _ _ v1 OBT1 ltac:(rewrite arr_len_set; lia) RV0) as OBT2.
  pose proof (srcn_succ s (out0 + j + 1) (FOut (out0 + j - dist + 1)) (len - 1) SR1 ltac:(lia)) as SR2. cbn [from_succ] in SR2. replace (out0 + j - dist + 1 + 1) with (out0 + j - dist + 2) in SR2 by lia.
  repeat zs. br_false. repeat zs. br_false.
  cp_loadr HS OUT Gwin MUf WMf OBT2 SR2 (FOut (out0 + j - dist + 2)) (arr_set (arr_set ob (out0 + j) v0) (out0 + j + 1) v1) (out0 + j + 1 + 1) (len - 1 - 1) (il_NO (ix_L X) + out0 - dist + j + 2) RV1.
  set (v2 := fval (is_window s) (arr_set (arr_set ob (out0 + j) v0) (out0 + j + 1) v1) (FOut (out0 + j - dist + 2))) in *.
  repeat zs.
  cp_store OUT LOB (arr_set (arr_set ob (out0 + j) v0) (out0 + j + 1) v1) (out0 + j + 1 + 1) v2 RV1.
  pose proof (obt_step _ _ v2 OBT2 ltac:(rewrite !arr_len_set; lia) RV1) as OBT3.
  set (ob3 := arr_set (arr_set (arr_set ob (out0 + j) v0) (out0 + j + 1) v1) (out0 + j + 1 + 1) v2) in *.
  assert (EobF3 : obF = cblit (is_window s) (FOut (out0 + (j + 3) - dist)) ob3 (out0 + (j + 3)) (Z.to_nat (len - 3))).
  { subst obF ob3 v0 v1 v2. replace (Z.to_nat len) with (S (S (S (Z.to_nat (len - 3))))) by lia. cbn [cblit from_succ].
    replace (out0 + (j + 3)) with (out0 + j + 1 + 1 + 1) by lia.
    replace (out0 + j + 1 + 1 + 1 - dist) with (out0 + j - dist + 1 + 1 + 1) by lia.
    replace (out0 + j - dist + 1 + 1) with (out0 + j - dist + 2) by lia. reflexivity. }
  assert (Lob3 : arr_len ob3 = Z.of_nat (length (ix_rest0 X))) by (subst ob3; rewrite !arr_len_set; exact Lob).
  replace (out0 + j + 1 + 1 + 1) with (out0 + (j + 3)) in OUT, OBT3 by lia.
  clearbody ob3. clear OBT OBT1 OBT2 SR SR1 SR2 RV RV0 RV1.
  repeat zs. br_cases K.
  - eapply evt_eq; [| eapply (IH ob3 out0 (j + 3) (len - 3) dist);
      first [exact HS | split; [exact OUT| assumption] | exact Gwin | exact MUf | exact WMf | exact EobF3 | exact OBT3 | exact Lob3 | lia] ].
    eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2.
  - eapply evt_eq; [| eapply (ff_do3t ob3 out0 (j + 3) (len - 3) dist);
      first [exact HS | split; [exact OUT| assumption] | exact Gwin | exact MUf | exact WMf | exact EobF3 | exact OBT3 | exact Lob3 | lia] ].
    eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2.
Qed. (* DEV STUB         (             r13): needs a U proof *)
Lemma ff_do3 : forall ob out len dist hold bits fin obF outF (x1 x5 x6 x7 x9 x13 x29 : word) me m,
  CPS X s -> CPM X c ob out m -> iwin me (ix_L X) s -> munch (ffW X) me m -> wmono usegs me m ->
  0 <= out -> out + len <= Z.of_nat (length (ix_rest0 X)) -> 3 <= len -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> 1 <= dist <= out -> dist < 2^32 ->
  0 <= hold < 2^64 -> 0 <= bits < 2^32 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) (FOut (out - dist)) ob out (Z.to_nat len) -> outF = out + len ->
  evt usegs (w3_post hold bits fin obF outF me)
    (FFL X s c r (mkF fin out hold bits 0 0 0 (FOut 0) ob) PC_FF_OUT x1 x5 x6 x7 x9 x13 (wz dist) (wz len) x29 m).
Proof using X s c r.
  intros ob out len dist hold bits fin obF outF x1 x5 x6 x7 x9 x13 x29 me m HS [OUT MI] Gwin MUf WMf Ho Hol H3 Lob OBT Hd Hd32 Rh Rb Rfin EobF EoutF.
  pose proof HS as (XO & Whas & Wlen & Bwin & R31 & Cwb). ix_open XO. unfold FFL, ff_sp, PC_FF_OUT. cbn [f_hold f_in f_out f_bits].
  unfold ffW in MUf.
  repeat zs. br_false. repeat zs.
  assert (Hb1 : Z.b2z (0 <? il_NO (ix_L X) + out) = 1) by (destruct XNo as [XNo1 XNo2]; assert (0 <? il_NO (ix_L X) + out = true) by (apply Z.ltb_lt; lia); rewrite H; reflexivity).

  assert (Hb2z : Z.b2z (Z.lxor (il_NO (ix_L X) + out) dist <? 1) = 0).
  { assert (Hx : 0 <= Z.lxor (il_NO (ix_L X) + out) dist) by (apply Z.lxor_nonneg; split; intros; lia).
    assert (Hn : Z.lxor (il_NO (ix_L X) + out) dist <> 0) by (intros Hz; pose proof (proj1 (Z.lxor_eq_0_iff _ _) Hz) as Hz2; destruct XNo as [XNo1 XNo2]; lia).
    destruct (Z.ltb_spec (Z.lxor (il_NO (ix_L X) + out) dist) 1); [lia | reflexivity]. }
  rewrite Hb2z.
  rewrite Hb1. change (Z.lxor 1 0) with 1. assert (HB : bv_eqb (wz 1) (wz 0) = false) by (vm_compute; reflexivity). rewrite HB. cbv iota. zs.
  zs.
  eapply evt_eq; [| eapply (ff_do3l (Z.to_nat len) ob out 0 len dist);
    first [exact HS | split; [rewrite Z.add_0_r; exact OUT| assumption] | exact Gwin | exact MUf | exact WMf | (rewrite !Z.add_0_r; exact EobF) | (rewrite Z.add_0_r; exact OBT) | lia] ].
  eapply FFL_intro2; cbn [f_hold f_in f_out f_bits]; ffreg2.
Qed. (* DEV STUB         (             r13): needs a U proof *)
End W3.
