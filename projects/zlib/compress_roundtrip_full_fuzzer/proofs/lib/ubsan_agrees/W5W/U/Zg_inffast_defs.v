(*         merge_kr_r1:       text with its KReplay declarations taken from the conv (large) text or the plain N4 text where the statements are equal *)
(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* W5W (                  , the UBSan bridge):        's N4 step (W5N/P/Zg_inffast_defs.v md5                                  over W5R/P/Zg_inffast_defs.v) on W5V/U/Zg_inffast_defs.v md5                                 , by declaration blocks: blocks N4 left as they were keep W5V's text (KReplay records); blocks N4 changed are W5N's, renamed to the U trees and marked [N4->U] (                 r2). *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(* W5V (                  , the UBSan bridge): copy of                         md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* w5u-carry (       ): U/Zg_inffast_defs.v, source md5                                  *)
(* reloc-w5rtu                                  *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_c_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_c_tab.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateFast InffastModel InffastCtx InffastSafe InffastMem RefInffast17 RefInffast_run.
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
Ltac2 kr_t_Zg_inffast_defs () := "C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface3arrC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface5iterZC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface9iterZ_le0C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface:iterZ_stepC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC47Corelib4Init5Logic8eq_ind_rK47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z4landI47Corelib4Init5Logic2eq00K47Corelib4Init5Logic2eq01C56Stdlib6ZArith6BinInt1Z:land_assocC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface6wrap32I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02C45stdpp9bitvector;definitions8bv_swrapC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib6ZArith6BinInt1Z2leC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega:ZMicromega;ZArithProof03K47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega5Tauto8GFormula07K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr04C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z4of_NC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface:wrap32_modc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_defs;zext32_landK46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega5Tauto8GFormula05K47Corelib7Numbers7BinNums1Z01K46Stdlib9micromega=RingMicromega3Op201C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op205I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op203I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic5False00C47Corelib4Init5Logic6eq_symc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_defs<zext32_swrapC56Stdlib6ZArith6BinInt1Z4onesC56Stdlib6ZArith6BinInt1Z9land_onesC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface6wrap64C56Stdlib6ZArith6BinInt1Z4predC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z6shiftlC56Stdlib6ZArith6BinInt1Z:shiftl_1_lC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z;InflateFast5zmaskC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InffastModel:zmask_pow2I47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init5Peano2ltC56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith4Znat5Z2Nat2idC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00K46Stdlib9micromega5Tauto8GFormula06C46Stdlib9micromega;ZifyClasses;rew_iff_revK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01I47Corelib4Init5Logic2ex00C56Stdlib6ZArith6BinInt1Z3lorC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses7rew_iffC46Stdlib9micromega;ZifyClasses9and_morphC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK46Stdlib9micromega5Tauto8GFormula03C46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2I47Corelib4Init9Datatypes3nat00C46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib6ZArith4Znat5Nat2Z6inj_ltC56Stdlib6ZArith4Znat5Nat2Z8inj_succC46Stdlib9micromega8ZifyInst7Inj_Z_ZC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z3b2zC56Stdlib6ZArith6BinInt1Z6ltb_ltK46Stdlib9micromega7EnvRing5PExpr07C56Stdlib6ZArith6BinInt1Z9mod_smallc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_defs5ff_nzI45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_defs5ff_spC45stdpp9bitvector;definitions7Z_to_bvC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs5ix_gpC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs5ix_tpC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep4il_SC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep5il_AsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep5il_NIC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z;InflateFast6x_lastC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z;InflateFast6f_holdC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z;InflateFast6f_bitsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z;InflateFast4f_inC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z;InflateFast7x_lmaskC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep5il_NOC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z;InflateFast5x_endC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z;InflateFast5f_outC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState:is_lencodeC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep7cp_addrc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_defs4cnotC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState;is_distcodeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState8is_wnextC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs4ix_FC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs5ix_fcC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame3mkRC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Common8PropExec7seg_romc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_defs3FFLC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib6MState2MSI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00I99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z;InflateFast3ffs00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4ZL2W8RtImageU9rtu_psegsc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_defs3FFXc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_defs:PC_FF_EXITI47Corelib4Init9Datatypes4prod00c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_defs8ff_stepfK47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z;InflateFast9fast_tripC47Corelib4Init9Datatypes4andbc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U?Zg_inffast_defs3ffLK47Corelib4Init9Datatypes6option01I47Corelib4Init9Datatypes3sum00K47Corelib4Init9Datatypes3sum01K47Corelib4Init9Datatypes3sum02I99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z;InflateFast5fstep00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z;InffastSafe7trip_okC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z;InffastSafe7exit_okC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z;InffastSafe7loop_okK47Corelib4Init9Datatypes4bool02C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z:InffastCtx6ffx_ofC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState;ic_avail_inC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState<ic_avail_outC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z:InffastCtx6ff0_ofI99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState=inflate_state00I99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState5icall00I99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState5iregs00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState8ic_inputC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface7arr_lenC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState9ic_outbufC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState9is_windowC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U=Zg_infl_iface;ff_restoredC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState:ic_next_inC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState7ir_nextC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState7ir_haveC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState;ic_next_outC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState6ir_putC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState7ir_leftC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState7is_holdC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState7ir_holdC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U=Zg_infl_iface8ff_typedC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z;InflateFast5x_begC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z;InflateFast7x_dmaskC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs8ix_inputC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs8ix_rest0C47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState6ir_outC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState7ir_bitsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState:is_lenbitsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState;is_distbitsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState8is_wsizeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState8is_whaveC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState7is_saneC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface<wrap32_rangeK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z;InflateFast3ffx01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState7is_bitsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface7arr_getC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState=is_window_blkC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs7ix_haswC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U<Z_infl_c_tab9cp_ofs_okI:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U;Z_infl_defs4ictx00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z5ZProg3blkC56Stdlib6ZArith6BinInt1Z6shiftrK46Stdlib9micromega7EnvRing5PExpr06C56Stdlib6ZArith6BinInt1Z3oppC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_dkit=bv_swrap32_idC56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2C45stdpp9bitvector;definitions7bv_wrapC45stdpp9bitvector;definitions:bv_modulusC45stdpp9bitvector;definitions=bv_wrap_small".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma zext32_land : forall v, Z.land (Z.land v 18446744073709551615) 4294967295 = wrap32 v.
Proof.
  intros v. unfold wrap32. rewrite <- Z.land_assoc. f_equal.
Qed.

(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma zext32_swrap : forall v, Z.land (Z.land (bv_swrap 32 v) 18446744073709551615) 4294967295 = wrap32 v.
Proof.
  intros v. rewrite zext32_land. rewrite !wrap32_mod. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. change (4294967296 / 2) with 2147483648. change (2^32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.
(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma wrap32_swrap : forall v, wrap32 (bv_swrap 32 v) = wrap32 v.
Proof. intros v. rewrite <- (zext32_swrap v). symmetry. apply zext32_land. Qed.

(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma wrap32_modl : forall z, wrap32 z = z mod 4294967296.
Proof. intros z. rewrite wrap32_mod. reflexivity. Qed.
(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma wrap64_modl : forall z, wrap64 z = z mod 18446744073709551616.
Proof. intros z. unfold wrap64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity. Qed.

(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma zmask_ones : forall n, 0 <= n <= 31 -> zmask n = Z.ones n.
Proof. intros n Hn. rewrite zmask_pow2 by lia. unfold Z.ones. rewrite Z.shiftl_1_l. lia. Qed.

Lemma lor16_small : forall b, 0 <= b < 16 -> Z.lor b 16 = b + 16.
Proof.
  intros b Hb.
  assert (E : exists k, b = Z.of_nat k /\ (k < 16)%nat) by (exists (Z.to_nat b); split; [rewrite Z2Nat.id; lia| lia]).
  destruct E as (k & -> & Hk).
  do 16 (destruct k as [|k]; [reflexivity|]). lia.
Qed.
Definition PC_FF_LOOP : Z := (symaddr (Symbols.Ubsan.s_inflate_fast + 0x160)%Z).
Definition PC_FF_LOOK : Z := (symaddr (Symbols.Ubsan.s_inflate_fast + 0x194)%Z).
Definition PC_FF_DOLEN : Z := (symaddr (Symbols.Ubsan.s_inflate_fast + 0x1bc)%Z).
Definition PC_FF_LIT : Z := (symaddr (Symbols.Ubsan.s_inflate_fast + 0x220)%Z).
Definition PC_FF_COND : Z := (symaddr (Symbols.Ubsan.s_inflate_fast + 0x234)%Z).
Definition PC_FF_LEN : Z := (symaddr (Symbols.Ubsan.s_inflate_fast + 0x244)%Z).
Definition PC_FF_DLOOK : Z := (symaddr (Symbols.Ubsan.s_inflate_fast + 0x2cc)%Z).
Definition PC_FF_DODIST : Z := (symaddr (Symbols.Ubsan.s_inflate_fast + 0x2fc)%Z).
Definition PC_FF_DIST : Z := (symaddr (Symbols.Ubsan.s_inflate_fast + 0x35c)%Z).
Definition PC_FF_WIN : Z := (symaddr (Symbols.Ubsan.s_inflate_fast + 0x3cc)%Z).
Definition PC_FF_OUT : Z := (symaddr (Symbols.Ubsan.s_inflate_fast + 0x4b4)%Z).
Definition PC_FF_W3E : Z := (symaddr (Symbols.Ubsan.s_inflate_fast + 0x658)%Z).
Definition PC_FF_W3 : Z := (symaddr (Symbols.Ubsan.s_inflate_fast + 0x664)%Z).
Definition PC_FF_TAIL : Z := (symaddr (Symbols.Ubsan.s_inflate_fast + 0x6dc)%Z).
Definition PC_FF_BRK1 : Z := (symaddr (Symbols.Ubsan.s_inflate_fast + 0x730)%Z).
Definition PC_FF_BRK2 : Z := (symaddr (Symbols.Ubsan.s_inflate_fast + 0x744)%Z).
Definition PC_FF_BRK3 : Z := (symaddr (Symbols.Ubsan.s_inflate_fast + 0x848)%Z).
Definition PC_FF_BRKJ : Z := (symaddr (Symbols.Ubsan.s_inflate_fast + 0x74c)%Z).
Definition PC_FF_EXIT : Z := (symaddr (Symbols.Ubsan.s_inflate_fast + 0x768)%Z).
Definition PC_FF_TRAP : Z := (symaddr (Symbols.Ubsan.s_inflate_fast + 0x7d0)%Z).
Definition FF_FRAME : Z := 160.

Record ffsave : Type := mkFS {
  fs_ra : word; fs_x8 : word; fs_x9 : word; fs_x18 : word; fs_x19 : word; fs_x20 : word; fs_x21 : word;
  fs_x22 : word; fs_x23 : word; fs_x24 : word; fs_x25 : word; fs_x26 : word; fs_x27 : word }.

Definition ff_sp (X : ictx) : Z := bv_unsigned (ix_sp X) + -416.

Section States.
Variables (X : ictx) (s : inflate_state) (c : icall) (r : iregs).
Let L := ix_L X.
Let xx := ffx_of s c r.

Definition ff_frame_cells (sv : ffsave) : list cell :=
  [C8 (wz (is_wnext s + is_wsize s)); C8 (wz (is_wsize s)); C8 (wz (il_As L + 7160)); C8 (wz (is_whave s));
   C8 (wz (il_NO L + x_beg xx)); C8 (wz (win_addr L (is_window_blk s))); C8 (wz (x_dmask xx));
   C8 (fs_x27 sv); C8 (fs_x26 sv); C8 (fs_x25 sv); C8 (fs_x24 sv); C8 (fs_x23 sv); C8 (fs_x22 sv);
   C8 (fs_x21 sv); C8 (fs_x20 sv); C8 (fs_x19 sv); C8 (fs_x18 sv); C8 (fs_x9 sv); C8 (fs_x8 sv); C8 (fs_ra sv)].

Definition cnot (a : Z) : Z := Z.lxor (Z.land a 18446744073709551615) 18446744073709551615.

Definition ff_nz (a : Z) : Z := Z.b2z (0 <? Z.land a 18446744073709551615).
Lemma ff_nz_pos : forall a, 0 < a < 2^64 -> ff_nz a = 1.
Proof.
  intros a Ha. unfold ff_nz. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones, Z.mod_small by lia.
  replace (0 <? a) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.
Definition FFL (f : ffs) (pc : Z) (x1 x5 x6 x7 x9 x13 x23 x27 x29 : word) (m : mem) : machine_state :=
  MS (mkR x1 (wz (ff_sp X)) (ix_gp X) (ix_tp X) x5 x6 x7 (wz (-1)) x9 (wz (il_S L))
          (wz (il_As L)) (wz (il_NI L + x_last xx)) x13 (wz (f_hold f)) (wz (f_bits f)) (wz (il_NI L + f_in f))
          (wz 31) (wz 2) (wz 63) (wz (x_lmask xx)) (wz (il_NO L + x_end xx)) (wz (il_NO L + f_out f)) x23
          (wz (cnot (cp_addr L (is_lencode s)))) (wz (cnot (cp_addr L (is_distcode s)))) (wz (ff_nz (cp_addr L (is_lencode s)))) x27
          (wz (is_wnext s)) x29 (wz (cp_addr L (is_lencode s))) (wz (cp_addr L (is_distcode s))))
     (ix_F X) (wz pc) (ix_fc X) None m (seg_rom usegs).

Definition FFX (f : ffs) (x1 x5 x6 x7 x8 x9 x13 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (m : mem) : machine_state :=
  MS (mkR x1 (wz (ff_sp X)) (ix_gp X) (ix_tp X) x5 x6 x7 x8 x9 (wz (il_S L))
          (wz (il_As L)) (wz (il_NI L + x_last xx)) x13 (wz (f_hold f)) (wz (f_bits f)) (wz (il_NI L + f_in f))
          x17 x18 x19 x20 (wz (il_NO L + x_end xx)) (wz (il_NO L + f_out f)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
     (ix_F X) (wz PC_FF_EXIT) (ix_fc X) None m (seg_rom usegs).

(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma FFL_intro : forall f pc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m,
  x2 = wz (ff_sp X) -> x3 = ix_gp X -> x4 = ix_tp X -> x8 = wz (-1) -> x10 = wz (il_S L) -> x11 = wz (il_As L) ->
  x12 = wz (il_NI L + x_last xx) -> x14 = wz (f_hold f) -> x15 = wz (f_bits f) -> x16 = wz (il_NI L + f_in f) ->
  x17 = wz 31 -> x18 = wz 2 -> x19 = wz 63 -> x20 = wz (x_lmask xx) -> x21 = wz (il_NO L + x_end xx) -> x22 = wz (il_NO L + f_out f) ->
  x24 = wz (cnot (cp_addr L (is_lencode s))) -> x25 = wz (cnot (cp_addr L (is_distcode s))) -> x26 = wz (ff_nz (cp_addr L (is_lencode s))) ->
  x28 = wz (is_wnext s) -> x30 = wz (cp_addr L (is_lencode s)) -> x31 = wz (cp_addr L (is_distcode s)) -> F = ix_F X -> fc = ix_fc X ->
  MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz pc) fc None m (seg_rom usegs)
  = FFL f pc x1 x5 x6 x7 x9 x13 x23 x27 x29 m.
Proof. intros. subst. reflexivity. Qed.

(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma FFL_intro2 : forall f pc y1 y5 y6 y7 y9 y13 y23 y27 y29 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m,
  x1 = y1 -> x5 = y5 -> x6 = y6 -> x7 = y7 -> x9 = y9 -> x13 = y13 -> x23 = y23 -> x27 = y27 -> x29 = y29 ->
  x2 = wz (ff_sp X) -> x3 = ix_gp X -> x4 = ix_tp X -> x8 = wz (-1) -> x10 = wz (il_S L) -> x11 = wz (il_As L) ->
  x12 = wz (il_NI L + x_last xx) -> x14 = wz (f_hold f) -> x15 = wz (f_bits f) -> x16 = wz (il_NI L + f_in f) ->
  x17 = wz 31 -> x18 = wz 2 -> x19 = wz 63 -> x20 = wz (x_lmask xx) -> x21 = wz (il_NO L + x_end xx) -> x22 = wz (il_NO L + f_out f) ->
  x24 = wz (cnot (cp_addr L (is_lencode s))) -> x25 = wz (cnot (cp_addr L (is_distcode s))) -> x26 = wz (ff_nz (cp_addr L (is_lencode s))) ->
  x28 = wz (is_wnext s) -> x30 = wz (cp_addr L (is_lencode s)) -> x31 = wz (cp_addr L (is_distcode s)) -> F = ix_F X -> fc = ix_fc X ->
  MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz pc) fc None m (seg_rom usegs)
  = FFL f pc y1 y5 y6 y7 y9 y13 y23 y27 y29 m.
Proof. intros. subst. reflexivity. Qed.

(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma FFX_intro : forall f x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m,
  x2 = wz (ff_sp X) -> x3 = ix_gp X -> x4 = ix_tp X -> x10 = wz (il_S L) -> x11 = wz (il_As L) ->
  x12 = wz (il_NI L + x_last xx) -> x14 = wz (f_hold f) -> x15 = wz (f_bits f) -> x16 = wz (il_NI L + f_in f) ->
  x21 = wz (il_NO L + x_end xx) -> x22 = wz (il_NO L + f_out f) -> F = ix_F X -> fc = ix_fc X ->
  MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_FF_EXIT) fc None m (seg_rom usegs)
  = FFX f x1 x5 x6 x7 x8 x9 x13 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31 m.
Proof. intros. subst. reflexivity. Qed.
End States.

Ltac ffreg :=
  first [ reflexivity | f_equal; lia
        | f_equal; rewrite ?zext32_swrap, ?zext32_land, ?wrap32_swrap; rewrite ?wrap32_id, ?wrap64_id by lia; lia
        | f_equal; rewrite ?zext32_swrap, ?zext32_land, ?wrap32_swrap, ?wrap32_modl, ?wrap64_modl; Z.div_mod_to_equations; lia
        | apply Z_to_bv_eqm; rewrite ?zext32_swrap, ?zext32_land, ?wrap32_swrap, ?wrap32_modl, ?wrap64_modl, ?Z.mod_mod by lia;
          first [ reflexivity | Z.div_mod_to_equations; lia ] ].

Section Mem.
Variables (X : ictx) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave).
Let L := ix_L X.

Definition FFMg (s1 : inflate_state) (c1 : icall) (f : ffs) (m : mem) : Prop :=
  rw_cells usegs m (ff_sp X) (ff_frame_cells X s c r sv)
  /\ isA m L s1 /\ isT m L s /\ izs m L c1
  /\ icodes m L s /\ iwin m L s /\ iin m X
  /\ iout m L (ix_rest0 X) (icset_outbuf c (f_ob f)) (f_out f)
  /\ mem_inv usegs m
  /\ iarrs s /\ ilay_ok L s.
Definition FFM := FFMg s c.
End Mem.

Definition ffW (X : ictx) : list ivl := [(il_NO (ix_L X), il_NO (ix_L X) + Z.of_nat (length (ix_rest0 X)))].

Definition ffWb (X : ictx) : list ivl :=
  [(il_NO (ix_L X), il_NO (ix_L X) + Z.of_nat (length (ix_rest0 X))); (il_S (ix_L X), il_S (ix_L X) + 112);
   (il_As (ix_L X), il_As (ix_L X) + 168)].

Definition FINV (X : ictx) (s : inflate_state) (c : icall) (f : ffs) : Prop :=
  0 <= f_bits f <= 63 /\ 0 <= f_hold f < 2 ^ f_bits f
  /\ ic_next_in c <= f_in f <= arr_len (ic_input c)
  /\ ic_next_out c <= f_out f <= arr_len (ic_outbuf c)
  /\ arr_len (f_ob f) = arr_len (ic_outbuf c)
  /\ (forall i, 0 <= i < f_out f -> 0 <= arr_get (f_ob f) i < 256).

Section Pure.
Variables (x : ffx) (s : inflate_state) (IN ON WN : Z).

Definition ff_stepf (f : ffs) : ffs + (ffs * option (Z * option Z)) :=
  match fast_trip x s f with
  | FCont f' => if (f_in f' <? x_last x) && (f_out f' <? x_end x) then inl f' else inr (f', None)
  | FBreak f' mode msg => inr (f', Some (mode, msg))
  end.

Definition ffL (n : Z) (f : ffs) : ffs * option (Z * option Z) := iterZ n ff_stepf (fun f => (f, None)) f.

(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma ffL_step : forall n f, 0 < n ->
  ffL n f = match fast_trip x s f with
            | FCont f' => if (f_in f' <? x_last x) && (f_out f' <? x_end x) then ffL (n - 1) f' else (f', None)
            | FBreak f' mode msg => (f', Some (mode, msg))
            end.
Proof.
  intros n f Hn. unfold ffL at 1. rewrite iterZ_step by exact Hn. unfold ff_stepf at 1.
  destruct (fast_trip x s f) as [f'|f' md g]; [|reflexivity]. destruct (_ && _); reflexivity.
Qed.
(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma loop_ok_step : forall n f, 0 < n ->
  loop_ok x s IN ON WN n f =
    if trip_ok x s IN ON WN f then
      match fast_trip x s f with
      | FCont f' => if (f_in f' <? x_last x) && (f_out f' <? x_end x) then loop_ok x s IN ON WN (n - 1) f' else exit_ok f'
      | FBreak f' _ _ => exit_ok f'
      end
    else false.
Proof.
  intros n f Hn. unfold loop_ok at 1. rewrite iterZ_step by exact Hn.
  destruct (trip_ok x s IN ON WN f); [|reflexivity].
  destruct (fast_trip x s f) as [f'|f' md g]; [|reflexivity]. destruct (_ && _); reflexivity.
Qed.
(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma loop_ok_le0 : forall n f, n <= 0 -> loop_ok x s IN ON WN n f = false.
Proof. intros n f Hn. unfold loop_ok. rewrite iterZ_le0 by exact Hn. reflexivity. Qed.
End Pure.

(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma ff_loop_ffL : forall s c r, ff_loop s c r = ffL (ffx_of s c r) s (8 * ic_avail_in c + ic_avail_out c + 80) (ff0_of s c).
Proof. intros. reflexivity. Qed.
(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma ff_ok_loop_ok : forall s c r, ff_ok s c r = loop_ok (ffx_of s c r) s (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s))
                                                       (8 * ic_avail_in c + ic_avail_out c + 80) (ff0_of s c).
Proof. intros. reflexivity. Qed.

(* [N4->U] *)
Lemma ffx_facts : forall X s c r, ff_restored s c r -> ff_typed X s c r ->
  ic_next_in c <= x_last (ffx_of s c r) < ic_next_in c + 4294967296
  /\ ic_next_out c <= x_end (ffx_of s c r) < ic_next_out c + 4294967296
  /\ 0 <= x_beg (ffx_of s c r) <= ic_next_out c
  /\ 0 <= x_lmask (ffx_of s c r) < 4294967296 /\ 0 <= x_dmask (ffx_of s c r) < 4294967296
  /\ x_last (ffx_of s c r) = ic_next_in c + wrap32 (ic_avail_in c - 5)
  /\ x_end (ffx_of s c r) = ic_next_out c + wrap32 (ic_avail_out c - 257)
  /\ x_beg (ffx_of s c r) = ic_next_out c - wrap32 (ir_out r - ic_avail_out c).
Proof.
  intros X s c r (E1 & E2 & E3 & E4 & E5 & E6) HT.
  destruct HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold
               & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas & Fwb).
  rewrite <- E1, <- E2, <- E3, <- E4 in *.
  unfold ffx_of. cbn [x_last x_end x_beg x_lmask x_dmask].
  pose proof (wrap32_range (ic_avail_in c - 5)). pose proof (wrap32_range (ic_avail_out c - 257)). pose proof (wrap32_range (ir_out r - ic_avail_out c)).
  unfold zmask. pose proof (wrap32_range (Z.shiftl 1 (is_lenbits s) - 1)). pose proof (wrap32_range (Z.shiftl 1 (is_distbits s) - 1)).
  change (2^32) with 4294967296 in *. repeat split; lia.
Qed.

Ltac ffx_pose HRS HT :=
  let a := fresh "RLAST" in let b := fresh "REND" in let c := fresh "RBEG" in let d := fresh "RLM" in let e := fresh "RDM" in
  let f := fresh "ELAST" in let g := fresh "EEND" in let h := fresh "EBEG" in
  destruct (ffx_facts _ _ _ _ HRS HT) as (a & b & c & d & e & f & g & h).

(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma srliw3_small : forall b, 0 <= b < 2147483648 -> bv_swrap 32 (bv_wrap 32 b ≫ 3) = b / 8.
Proof.
  intros b Hb. rewrite (bv_wrap_small 32 b) by (unfold bv_modulus; cbn; lia). rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8.
  apply bv_swrap32_id. Z.div_mod_to_equations. lia.
Qed.
