(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Zp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees TreeModel BuildTreeModel RefBuildTree1 RefBuildTree3 GenBitlenModel GenCodesModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit L_libA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Zp_dimgA ZAp_trkit ZA_trrod ZAp_tremit Zp_trbtA_iface Zp_trbtA13 Zp_trbtA1 Zp_trbtA3 Zp_trbtA5 Zp_trbtA2 Zp_trbtA4 Zp_trbtA7 Zp_trbtA8 Zp_trbtA9 Zp_trbtA10 Zp_trbtA11.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZGp_drep ZGp_dkit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zp_trbtA_mid () := "K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<Zp_trbtA_mid5SDA_AC56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic3and00K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7tree_id00K47Corelib7Numbers7BinNums8positive03I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib7Numbers7BinNums1Z01K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7tree_id01K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7tree_id02K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7tree_id03C56Stdlib6ZArith6BinInt1Z6moduloc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<Zp_trbtA_mid5STP_AC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK47Corelib7Numbers7BinNums1N02K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8ZA_trrod>Z_STATIC_LTREEC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8ZA_trrod>Z_STATIC_DTREEc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<Zp_trbtA_mid4XP_AC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8ZA_trrod=Z_EXTRA_LBITSC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8ZA_trrod=Z_EXTRA_DBITSC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8ZA_trrod>Z_EXTRA_BLBITSC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B>Zp_trbtA_iface7bt_descK47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=sd_max_lengthC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=sd_extra_baseK46Stdlib9micromega7EnvRing5PExpr03C56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8MAX_BITSC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8LITERALSC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;MAX_BL_BITSI45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6L_libA5LIB_Ac99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<Zp_trbtA_mid9sdA_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6L_libACLIB_A_static_l_descC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6L_libACLIB_A_static_d_descC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6L_libADLIB_A_static_bl_descC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8ro_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<Zp_trbtA_mid;SDA_A_rangeI47Corelib4Init5Logic2or00K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface=client_staticC47Corelib4Init5Logic3notC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9in_rangesI47Corelib4Init9Datatypes4prod00C46Stdlib5Lists4List2InI47Corelib4Init5Logic2ex00K47Corelib4Init9Datatypes4list02K47Corelib4Init5Logic2or01K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega6VarMap1t03K47Corelib4Init5Logic2ex01K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula08K47Corelib4Init9Datatypes4prod01C47Corelib4Init5Logic7f_equalC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface=CLIENT_STATICC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9RT_STATICK47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01I47Corelib4Init5Logic5False00C56Stdlib6ZArith6BinInt1Z3lebC56Stdlib6ZArith6BinInt1Z3ltbC47Corelib4Init9Datatypes4andbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview4zseqC46Stdlib5Lists4List7forallbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8ZA_trrod:zforall_ltC46Stdlib4Bool4Bool=andb_true_iffC56Stdlib6ZArith6BinInt1Z6leb_leC56Stdlib6ZArith6BinInt1Z6ltb_ltC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_getC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?static_ltree_dlC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?static_dtree_dlC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>extra_blbits_ac99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<Zp_trbtA_mid:SDA_A_al32C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega7EnvRing5PExpr05c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<Zp_trbtA_midCclient_static_sdescC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9ZAp_trkit=shz_or_staticK46Stdlib9micromega=RingMicromega3Op201C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9ZAp_trkit;shz_or_litsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8ZA_trrodEacc_lits_static_ltreeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8ZA_trrodEacc_lits_static_dtreeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9Zp_trbtA2;stree_viewAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9stree_hasC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9ZAp_trkit6shz_orC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem2waC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9stree_LenC45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le2K47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9ZAp_trkit:shz_or_subC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview4avctC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8ZA_trrod@rod_static_ltreeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview;avct_nth_dlK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8ZA_trrod:u16ro_readc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<Zp_trbtA_midEstatic_ltree_dl_rangeK47Corelib4Init5Logic2or02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8ZA_trrod@rod_static_dtreec99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<Zp_trbtA_midEstatic_dtree_dl_rangeC35stdpp7tactics<f_equal_helpK47Corelib4Init9Datatypes4bool02c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<Zp_trbtA_mid=shz_or_sltreeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?static_ltree_fcc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<Zp_trbtA_mid=shz_or_sdtreeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?static_dtree_fc".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition STP_A (t : tree_id) : Z := match t with TL => Z_STATIC_LTREE | TD => Z_STATIC_DTREE | TB => 0 end.
Definition XP_A (t : tree_id) : Z := match t with TL => Z_EXTRA_LBITS | TD => Z_EXTRA_DBITS | TB => Z_EXTRA_BLBITS end.
Definition SDA_A (t : tree_id) : Z := match t with TL => 0xbf100 | TD => 0xbf140 | TB => 0xbf180 end.
Definition sdA_cells (t : tree_id) : list cell :=
  [C8 (wz (STP_A t)); C8 (wz (XP_A t)); C4 (wz (sd_extra_base t)); C4 (wz (sd_elems t)); C4 (wz (sd_max_length t));
   CB 4 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]].

Lemma SDA_A_range : forall t, 0xbf100 <= SDA_A t <= 0xbf180.
Proof.
ltac2:(KReplay.run1 (kr_t_Zp_trbtA_mid ()) [] "p'0h07__arithh14__ffh28__varmaph35__with41ti001tp;1p;2p;3p;4p;7g0000j12Tg000Uj10Tg001:j19Tg001Xj17Tg0037j21Tg003Sj23Tg003nj1@Tg004Nj1>Tg004nj1=Tg005Lj1<Tg005jj1;Tg006Uj28Tg0078j2HTg007Zj2GTg0084j2FTg008`j3CTg009:j3BTg009Yj4ATg00:Kj4?Tg00;6j7DTg00;Zj7ETf0R0#2#2p=4g00<>R1f1R2g00<\P0C?p=6P2g00=CR3g00=bR4P4g00>BR5P0g00>bFDp=5f2R6P3P4P4P5P2P0FEp=:g00?BR4P4g00@e#2#0#0#0#0#0#4#0#0#2R4#2#0#0#2#4#4Tg0000g0000g0000g0000g0000g0000g0000g0000g000Ug0000g0000g0000g000Ug000Ug000Ug000Ug000Ug000Ug0000g00@eO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1#9R3%70R7'1%04R4#0#0#2#4#4Tg0000g0000g0000g0000g0000g0000g0000g000Ug000Ug0000g0000g0000g000Ug000Ug000Ug000Ug000Ug000Ug0000g00@eO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1#9R8,17'3P0g00AJR7#@R9%>7R7%=1R:%<1R;%;1R<1813R=/6=,5<1818R>,6=,5<R?3:1H<5R5P0P6g00B6R@g00BVRA'G1F06=C@Adg00C6=B12CAR2b1b2b311331138RA'3P0b0g00CT#7R@,1311@8'3eP9P7P:P;%24#0#2#4#4Tg0000g0000g0000g0000g0000g0000g000Ug0000g000Ug0000g0000g0000g000Ug000Ug000Ug000Ug000Ug000Ug0000g00@eO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1#9R4,81R1,6=,5<161>,5<5:<P5P2b1b2b311341148'3P0b0g00E7#7R4,131148'3eP9P7P:P;16>>,5<9:<?P5P2b1b2b31188,3AP0b0g00FZ#7R0,131108'3en011000003010101W4o"). Qed.
Lemma SDA_A_al32 : forall t, SDA_A t mod 32 = 0.
Proof.
ltac2:(KReplay.run1 (kr_t_Zp_trbtA_mid ()) [] "p'0h01ti001tp;1p;2p;3g001Xj15Tg0000j10Tg001:j12Tg00H=j21Tg008`j34Tg007Zj23Tg00?BR0P0g00<>R0f0R1#5g00@e#0#0#0#0#0#2'1g00C6R234P11302R2P2P2n011000003000000W0o"). Qed.
Lemma STP_A_range : forall t, 0 <= STP_A t < 2 ^ 32.
Proof.
ltac2:(KReplay.run1 (kr_t_Zp_trbtA_mid ()) [] "p'0h06__sat1h17__arithh24__ffh36__sat0h48__varmaph55__with62Hah71ti001tp;1p;2p;3p;4p;7g00H]j19Tg0000j11Tg001:j17Tg00J<j2OTg00JYj2LTg00KAj2;Tg00K]j3ETg00LAj2DTg007Zj2@Tg003nj1ATg004Nj1RTg004nj1QTg005Lj1PTg005jj1NTg006Uj26Tg000Uj13Tg00Lbj1MTg00M@j3KTg0078j2FTg0084j2GTg008`j3HTg009:j3ITg009Yj4JTg0037j28Tg003Sj2>Tg00:Kj4?Tg00;6j7CTg00;Zj7BTg00C6R0f0R1'8p=0%11#1p=2f2R2f1R3/;1'>p=4g00<>R4P3g00<\P1C?p=:P3g00=CR5g00=bR6P6g00>BR7P1g00>bFCp=5P4P3g00McP1C?p==P2P5P6P6P7P3P1FBp=<g00?BR6P6%91R6#0g00@e#1R5#7R8%25R5#2R9#7R:'OR;746P11L8:R61;08R<%0:1;0;R=[R>[R?%08R@g00NJRAAE8:3UW6R:%0;\A^6@R@P3g00Nf1D08'@P<eO1R<P>g00AJRA#ARB%RARA%Q4RC%P4RD%N4RE1640RF%35#3#1R5#1#2#3#3#3#1#2#2Tg0000g0000g0000g0000g0000g0000g000Ug000Ug0000g0000g0000g0000g000Ug000Ug0000g0000g0000g00@eO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1#7RG,64RH':,5E1648%M95K4R9,=H,5E3<1FE7R7P1P2g00B6RHg00BVR8'@1G12=HH8dAI403CJR3b2b4b5%0G?4G;P1b1b0b3b0g00OLRG,80?4G;eg00CT#9RG#0?4G;eP6P?P:P@P<P>PBPAPCPD%35#3#1#3#1#2#2#2Tg0000g0000g0000g0000g0000g000Ug000Ug0000g0000g000Ug000Ug0000g000Ug000Ug0000g0000g0000g00@eO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1#7R5,64R4,:F,5E1=49,5E5<EP7P3b2b4b5%05?45;P1b1b0b3b0g00Q0R5,80?45;eg00E7#9R5#0?45;eP6P?P:P@P<P>PBPAPCPD1:FF,5E1=F9,5E5<EP7P3b2b4b51800/>=R=P1b1b0b3b0P=eg00FZ#9R=#0?4=;en011000003010101W7o"). Qed.
Lemma STP_A_mod4 : forall t, STP_A t mod 4 = 0.
Proof.
ltac2:(KReplay.run1 (kr_t_Zp_trbtA_mid ()) [] "p'0h01ti001tp;1p;2p;3g00H]j15Tg0000j10Tg001:j12Tg00H=j21Tg008`j34Tg007Zj23Tg00?BR0P0g00<>R0f0R1#5g00@e#0#0#2'1g00C6R234P11302R2P2P2n011000003000000W0o"). Qed.
Lemma XP_A_range : forall t, 0 <= XP_A t < 2 ^ 32.
Proof.
ltac2:(KReplay.run1 (kr_t_Zp_trbtA_mid ()) [] "p'0h06__sat1h17__arithh24__ffh36__sat0h48__varmaph55__with62Hah71ti001tp;1p;2p;3p;4p;7g00RTj19Tg0000j14Tg001:j17Tg00J<j2OTg00JYj2GTg00KAj2=Tg00K]j3DTg00LAj2CTg007Zj2?Tg003nj1@Tg004Nj1RTg004nj1QTg005Lj1PTg005jj1NTg006Uj26Tg000Uj11Tg00Lbj1LTg00M@j3FTg0078j2ETg0084j2HTg008`j3ITg009:j3JTg009Yj4KTg0037j28Tg003Sj2BTg00:Kj4>Tg00;6j7MTg00;Zj7ATg00C6R0f0R1'8p=3%41#4p=0f2R2f1R3/=1'Bp=2g00<>R4P3g00<\P1C>p=<P3g00=CR5g00=bR6P6g00>BR7P1g00>bFMp=5P4P3g00McP1C>p=;P2P5P6P6P7P3P1FAp=:g00?BR6P6%91R6#3g00@e#4R5#7R8%05R5#0R9#7R:'OR;726P11G8:R61=08R<%3:1=0;[R=[R>%38R?g00NJR@AD8:3UW6R:%3;\@^6?R?P3g00Nf1C08'?P<eO1R<P=g00AJR@#@RA%R@R@%Q4RB%P4RC%N4RD1640RE%15#1R5#4#1#1#1RF#0#1#4#0#0Tg0000g0000g0000g0000g0000g0000g0000g0000g000Ug000Ug000Ug0000g000Ug000Ug0000g0000g0000g00@eO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1#7RG,64RH'<,5D1648%L95F4R9,;H,5D3:1ED7R7P1P2g00B6RHg00BVR8'?1H12=IH8dAJ403CKR3b2b4b5%3G?2G;P1b1b0b3b0g00T2RG,80?2G;eg00CT#9RG#3?2G;eP6P>P:P?P<P=PAP@PBPC%1F#1#0#0#0Tg0000g0000g0000g0000g0000g000Ug0000g000Ug000Ug000Ug000Ug0000g000Ug000Ug0000g0000g0000g00@eO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1#7RF,64RG,<E,5D1;G9,5D5:DP7P3b2b4b5%3F?2F;P1b1b0b3b0g00UURF,80?2F;eg00E7#9RF#3?2F;eP6P>P:P?P<P=PAP@PBPC%15#0#0#1#1#4#0#0Tg0000g0000g0000g0000g0000g0000g000Ug0000g0000g0000g0000g000Ug000Ug000Ug0000g0000g0000g00@eO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1#7R5,64R4,<E,5D1;49,5D5:DP7P3b2b4b5%35?25;P1b1b0b3b0g00W8R1,80?21;eg00FZ#9R1#3?21;en011000003010101W7o"). Qed.

Lemma bt_desc_facts : forall t, 2904 <= bt_desc t <= 2952 /\ bt_desc t mod 8 = 0.
Proof. destruct t; cbn [bt_desc]; (split; [lia| reflexivity]). Qed.
Lemma sd_ml_range : forall t, 7 <= sd_max_length t <= 15 /\ 0 <= sd_extra_base t <= 257.
Proof. destruct t; cbn [sd_max_length sd_extra_base]; unfold MAX_BITS, MAX_BL_BITS, LITERALS; lia. Qed.

Lemma sdesc_lib : forall t m, LIB_A m -> ro_cells bsegs m (SDA_A t) (sdA_cells t).
Proof.
  intros t m LB. destruct t; cbn [SDA_A sdA_cells STP_A XP_A sd_extra_base sd_elems sd_max_length];
    unfold LITERALS, L_CODES, D_CODES, BL_CODES, MAX_BITS, MAX_BL_BITS, Z_STATIC_LTREE, Z_STATIC_DTREE, Z_EXTRA_LBITS, Z_EXTRA_DBITS, Z_EXTRA_BLBITS.
  - exact (LIB_A_static_l_desc m LB).
  - exact (LIB_A_static_d_desc m LB).
  - exact (LIB_A_static_bl_desc m LB).
Qed.

Lemma client_static_sdesc : forall t x, SDA_A t <= x < SDA_A t + 32 -> client_static x /\ ~ (0xc3c10 <= x < 0xc4d50).
Proof.
  intros t x Hx. pose proof (SDA_A_range t) as R. assert (C : 0xbf100 <= x < 0xbf120 \/ 0xbf140 <= x < 0xbf160 \/ 0xbf180 <= x < 0xbf1a0) by (destruct t; cbn [SDA_A] in Hx; lia).
  split; [| lia]. split.
  - exists 0xbefc0, 0xbf1c0. split; [left; reflexivity| lia].
  - intros (lo & hi & Hin & Hlh). unfold RT_STATIC in Hin.
    repeat (destruct Hin as [E|Hin]; [injection E as <- <-; lia|]). destruct Hin.
Qed.

Lemma static_ltree_dl_range : forall n, 0 <= n < 288 -> 0 <= arr_get static_ltree_dl n < 16.
Proof. intros n H. ztab_tac 288 (fun i => (0 <=? arr_get static_ltree_dl i) && (arr_get static_ltree_dl i <? 16)) H. lia. Qed.
Lemma static_dtree_dl_range : forall n, 0 <= n < 30 -> 0 <= arr_get static_dtree_dl n < 16.
Proof. intros n H. ztab_tac 30 (fun i => (0 <=? arr_get static_dtree_dl i) && (arr_get static_dtree_dl i <? 16)) H. lia. Qed.
Lemma extra_blbits_range : forall c, 0 <= c < 19 -> 0 <= arr_get extra_blbits_a c < 16.
Proof. intros c H. ztab_tac 19 (fun i => (0 <=? arr_get extra_blbits_a i) && (arr_get extra_blbits_a i <? 16)) H. lia. Qed.

Section Statics.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable Σ : rts RT.

Lemma shz_or_sdesc : forall t, shz_or RT Σ (SDA_A t) 32.
Proof using AF.
  intros t. pose proof (SDA_A_range t). pose proof (SDA_A_al32 t).
  apply (shz_or_static RT AF Σ (SDA_A t) 32); [lia| Z.div_mod_to_equations; lia| reflexivity| intros i Hi; apply (client_static_sdesc t); lia].
Qed.

Lemma shz_or_sltree : shz_or RT Σ Z_STATIC_LTREE 1152.
Proof using AF. apply (shz_or_lits RT AF Σ Z_STATIC_LTREE 1152 1152 acc_lits_static_ltree); first [reflexivity| unfold Z_STATIC_LTREE; lia]. Qed.
Lemma shz_or_sdtree : shz_or RT Σ Z_STATIC_DTREE 120.
Proof using AF. apply (shz_or_lits RT AF Σ Z_STATIC_DTREE 120 120 acc_lits_static_dtree); first [reflexivity| unfold Z_STATIC_DTREE; lia]. Qed.

Lemma stree_viewA_of : forall t, stree_viewA RT Σ t (STP_A t).
Proof using AF.
  intros [| |]; cbn [STP_A].
  - right. split; [unfold Z_STATIC_LTREE; lia|]. split; [reflexivity|]. split; [apply (shz_or_sub RT Σ Z_STATIC_LTREE 1152); [exact shz_or_sltree| lia| lia]|].
    intros mm node MI Hn. split.
    + apply (u16ro_read mm Z_STATIC_LTREE (avct static_ltree_fc static_ltree_dl 288) (2 * node + 1)); [apply rod_static_ltree; exact MI| apply avct_nth_dl; lia| lia| f_equal; lia].
    + cbn [stree_Len]. apply static_ltree_dl_range. lia.
  - right. split; [unfold Z_STATIC_DTREE; lia|]. split; [reflexivity|]. split; [apply (shz_or_sub RT Σ Z_STATIC_DTREE 120); [exact shz_or_sdtree| lia| lia]|].
    intros mm node MI Hn. split.
    + apply (u16ro_read mm Z_STATIC_DTREE (avct static_dtree_fc static_dtree_dl 30) (2 * node + 1)); [apply rod_static_dtree; exact MI| apply avct_nth_dl; lia| lia| f_equal; lia].
    + cbn [stree_Len]. apply static_dtree_dl_range. lia.
  - left. split; reflexivity.
Qed.
End Statics.

Definition btA_slots (L : dlay) (T E Fr dsc mc : Z) (j8 j352 : list byte) : list cell :=
  [C8 (wz (Z.land (dl_As L + 5304) 7 + 3)); CB 136 j8; C8 (wz (Z.land (dl_As L + 5300) 7 + 3)); C8 (wz (Z.land (dl_As L + 3012) 7 + 3));
   C8 (wz (Fr + 32)); C8 (wz mc); C8 (wz Fr); C8 (wz (Z.shiftr Fr 3 + SHB)); C8 (wz (Z.shiftr (dsc + 8) 3 + SHB)); C8 (wz (dsc + 8)); C8 (wz (dl_As L + 2976))]
  ++ g216_slots Fr dsc ++ bt4_slots L T E ++ [CB 16 j352; C8 (wz Fr)].

Notation WFA L T N dsc x9 Fr lo :=
  [(Fr%Z, (Fr + 24)%Z); ((Z.shiftr Fr 3 + SHB)%Z, (Z.shiftr Fr 3 + SHB + 16)%Z); (lo%Z, bv_unsigned x9 + 376);
   ((dsc + 8)%Z, (dsc + 12)%Z); (T%Z, (T + 4 * N)%Z); (dl_As L + 3008, dl_As L + 5968)] (only parsing).

Definition btA_mid_post (L : dlay) (s : deflate_state) (t : tree_id) (T N dsc Fr lo : Z) (hh : list byte)
    (x8 x9 gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists (x5 x6 x7 x12 x13 x16 x17 x23 x28 x29 x30 x31 : word)
                    (FC DL HP DP : arr) (HM mc OL SL node : Z) (h0 h1 h2 h3 h4 js4 j8 j352 : list byte) (m' : mem),
    ms' = MS (al4R L T 1 node x5 x6 x7 x8 x9 (wz (dl_As L + 5304)) (wz 1) x12 x13 x16 x17 x23 x28 x29 x30 x31 gp tp) F (wz ZA_BT_PARTB) fc None m' (seg_rom bsegs)
    /\ munch (WFA L T N dsc x9 Fr lo) m0 m' /\ wmono bsegs m0 m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned x9)
    /\ rw_cells bsegs m' (bv_unsigned x9) (btA_slots L T (sd_elems t) Fr dsc mc j8 j352)
    /\ rw_cells bsegs m' Fr btF_hdr /\ rw_cells bsegs m' (Z.shiftr Fr 3 + SHB) (btF_sh0 js4)
    /\ u8arr bsegs m' T (u16s (avct FC DL N)) /\ u32arr bsegs m' (dl_As L + 3008) (av32 HP 573) /\ u8arr bsegs m' (dl_As L + 5308) (av8 DP 573)
    /\ rw_cells bsegs m' (dl_As L + 5300) [C4 (wz 1); C4 (wz HM)] /\ rw_cells bsegs m' (dl_As L + 5881) (bD_cells L s OL SL h0 h1 h2 h3 h4)
    /\ rw_cells bsegs m' dsc [C8 (wz T); C4 (wz mc); CB 4 hh; C8 (wz (SDA_A t))]
    /\ arr_len FC = N /\ arr_len DL = N /\ arr_len HP = 573 /\ arr_len DP = 573
    /\ 1 <= HM <= 571 /\ 0 <= arr_get HP 1 < N /\ -1 <= mc < sd_elems t
    /\ (forall k, HM - 1 + 1 <= k < 573 -> 0 <= arr_get (arr_set HP (HM - 1) (arr_get HP 1)) k < N)
    /\ (forall i, 0 <= i < N -> 0 <= arr_get DL i < 65536) /\ (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536)
    /\ (forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256)
    /\ 0 <= OL < 2^64 /\ 0 <= SL < 2^64
    /\ gb1_ok t mc 573 (bt_upd s t FC (arr_set DL (arr_get HP 1) (wrap16 0)) (arr_set HP (HM - 1) (arr_get HP 1)) 1 (HM - 1) DP (arr_fill (ds_bl_count s) 0 16 0) OL SL mc) (HM - 1 + 1) 0
    /\ (forall X10 ovf,
          gen_bitlen_loop1 573 (bt_upd s t FC (arr_set DL (arr_get HP 1) (wrap16 0)) (arr_set HP (HM - 1) (arr_get HP 1)) 1 (HM - 1) DP (arr_fill (ds_bl_count s) 0 16 0) OL SL mc)
             t mc (sd_extra_base t) (sd_max_length t) (HM - 1 + 1) 0 = (X10, ovf) -> ovf <> 0 ->
          gb2_ok (sd_max_length t) 573 X10 ovf /\ gb3_ok t mc (Z.to_nat (sd_max_length t)) (gen_bitlen_loop2 573 X10 (sd_max_length t) ovf) (sd_max_length t) 573)
    /\ (forall i, 0 <= i <= mc -> 0 <= Len (gen_bitlen (bt_upd s t FC DL (arr_set HP (HM - 1) (arr_get HP 1)) 1 (HM - 1) DP (ds_bl_count s) OL SL mc) t) t i <= 15)
    /\ build_tree s t = gen_codes (gen_bitlen (bt_upd s t FC DL (arr_set HP (HM - 1) (arr_get HP 1)) 1 (HM - 1) DP (ds_bl_count s) OL SL mc) t) t mc.
