(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Zp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow ZG_dview ZGp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ZGp_dkit () := "C46Stdlib5Lists4List8nil_consC47Corelib4Init5Logic8eq_ind_rC46Stdlib5Lists4List:firstn_nilI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep8dlay_okA00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep5la_wsK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5dl_wsC56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep5la_hsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5dl_hsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep5la_lbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep5dl_lbK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init5Logic3and00K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep4dimg00I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Zp_drep4dlay00K47Corelib7Numbers7BinNums8positive03I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8ZGp_drep5la_alC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extC56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr03K47Corelib4Init5Logic2ex01I47Corelib4Init5Logic2ex00K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz04K47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes3nat01I47Corelib4Init5Logic5False00K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells8cells_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells:cells_sizeC56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem5wr_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells7cell_atK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells8cells_wfC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells;cells_bytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem8bytes_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells=cell_at_splitC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells<cells_wf_appC47Corelib4Init9Datatypes3appC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells?cells_bytes_appC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem3le8C47Corelib5Lists7ListDef5skipnC47Corelib5Lists7ListDef6firstnK47Corelib4Init9Datatypes6option01C47Corelib4Init9Datatypes6lengthC47Corelib4Init3Nat3subC46Stdlib5Lists4List9app_nil_rC46Stdlib5Lists4List8firstn_0C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem:length_le8C46Stdlib5Lists4List:firstn_appC46Stdlib5Lists4List7skipn_0C56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib5Arith8PeanoNat3Nat8sub_diagC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5CellsBcells_bytes_lengthI47Corelib4Init5Peano2le00C56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC46Stdlib9micromega;ZifyClasses;rew_iff_revC46Stdlib5Lists4List:skipn_all2C46Stdlib5Lists4List9skipn_appC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC47Corelib4Init3Nat3addC46Stdlib5Lists4List:length_appC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem@bytes_at_ov_readC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem2waC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem3le4C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells8cell_updC46Stdlib9micromega;ZifyClasses6mkapp2I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00I47Corelib4Init9Datatypes3nat00C56Stdlib6ZArith4Znat5Nat2Z6inj_leC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z3oppC45stdpp9bitvector;definitions;bv_unsignedC45stdpp9bitvector;definitions5bv_eqC45stdpp9bitvector;definitions7Z_to_bvC45stdpp9bitvector;definitions8bv_swrapC45stdpp9bitvector;definitions7bv_wrapC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega7EnvRing5PExpr06K46Stdlib9micromega7EnvRing5PExpr04C56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z4of_NC35stdpp7tactics<f_equal_helpC45stdpp9bitvector;definitions@Z_to_bv_unsignedC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem4sx32K46Stdlib9micromega=RingMicromega3Op205I47Corelib7Numbers7BinNums1N00I47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z9mod_smallC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem4zx32C45stdpp9bitvector;definitions9bv_signedC4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState<unsigned_litC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem3le2C45stdpp9bitvector;definitions:bv_modulusC45stdpp9bitvector;definitions=Z_to_bv_small".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Ltac unfold_ds_sizes_in X := unfold apart, sh_apart in X.

Lemma dlayA_sizes : forall I L, dlay_okA I L -> 512 <= dl_ws L <= 32768 /\ 256 <= dl_hs L <= 65536 /\ 128 <= dl_lb L <= 32768.
Proof.
ltac2:(KReplay.run1 (kr_t_ZGp_dkit ()) [] "h04__x1h14__x2h24__x3h31Hh42H0h52H1h62H2h71Ih81Lh97__arithh:4__ffh;8__varmaph<5__witp;2p;3p;1p;4p;7p;8p10000p4p710p1000Mp4p710R0p8p1000kp4p710P0p8g001Jj2TTg002nj3STg004Mj14Tg0052j18Tg005Pj1<Tg006nj21Tg007Jj3ETg008ij1=Tg00:Gj3CTg00;fj1>Tg00=Dj1@Tg00=dj1RTg00>Dj2?Tg00>bj4QTg00?@j1MTg00?^j1LTg00@Ij27Tg00@lj1ITg00AQj2:Tg00B4j1FTg00BVj2GTg00C8j2HTg00CRj2DTg00D>j3JTg00DXj3KTg00E7j4BTg00Eij2;Tg00FDj4NTg00Foj7ATg00GSj7OTg00H7j8PTf0R0#4#4p=2f2R1f1R2'1/;0p=0g00H[R3P2g00I9P0CNp=3P2g00I`R4g00J?R5P5g00J_R6P0g00K?FAp=5P1P4P5P5P6P2P0FOp=6f3R7P4P5P5P6P1P2P0GPp=9g00K_g00M?1T20AS120g00N^R4#4R8#2#2#2R9#4R:#4R;#8R<%<2R=%2;#2#2R;#8R>,1=30AE712%8:R:%=1R=%4;#8R;,1=30f4R=?C71%89R9%>7R?11?>30g00OCR?#@%R?P31?31P21?37CQ%M3%L3R?1739%I4,:3R@'3,5?173>RA,3@,5?56?R@%F5R5P?173:1:38R8'3,5?173;,38,5?56?R8P5P?173<1:34R4'3,5?134A,5?56?R4P5A6?8@96?4C9C9C91G?6P0P1g00OoR?g00POR6'H1D01=J?6dg00Po=K32CBb:b;b<X03X13X23111>R69091111;90:1A0<16117>90<711=;90:=f5R=11=>509';';[[[^03^13^23P0%>=%==%<=P2P1P7O6b9b6b5b4W3W8W7o"). Qed.

Lemma dlayA_eighths : forall I L, dlay_okA I L -> exists w8 h8 l8 : Z, dl_ws L = 8 * w8 /\ dl_hs L = 8 * h8 /\ dl_lb L = 8 * l8.
Proof.
ltac2:(KReplay.run1 (kr_t_ZGp_dkit ()) [] "h02l8h12h8h22H0h32w8h42H1h53H11h62H6h74__x1h84__x2h94__x3h:4__x4h;4__x5h<4__x6h=4__x7h>4__x8h?4__x9h@1AhA1BhB1ChC1HhD3H10hE3H12hF3H13hG3H14hH2H2hI2H3hJ2H4hK2H5hL2H7hM2H8hN2H9hO1IhP1LhQ7__arithhR4__ffhS8__varmaphT5__withU1qhV2q0hW2q1hX1rhY2r0hZ2r1p;2p;3p;1p;4p;6p;7p;8g001Jj2uTg00QMj3tTg005Pj19Tg004Mj1KTg0052j1sTg008ij10Tg00;fj11Tg00EiR0j24Tg00Rlj26Tg00SIj25Tg00Sfj2UTg00TGj1iTg00T`j22Tg00U@j2CTg00U]j2RTg00VDj2;Tg00V`j2NTg006nj2LTg00WGj2PTg00Wmj2OTg00XSj2_Tg00C8j2WTg00Y4j1@Tg00YSj2VTg00Z<j1^Tg00ZZj2]Tg00=Dj1\Tg00=dj1[Tg00>Dj2JTg00[;j1rTg00>bj4ITg00?@j1qTg00?^j1pTg00@Ij2ZTg00[Yj6oTg00B4j1nTg00@lj1MTg00\=j3STg00\`j3QTg00AQj2YTg00BVj2hTg00CRj2gTg00D>j3HTg00DXj3fTg00E7j4eTg00]Cj4TTg00]]j2dTg00^7j3jTg00^`j2kTg00_Lj3cTg00`5j3lTg00FDj4mTg00Foj7bTg00H7j8aTg00GSj7`Tg00H[R1f1R2f0R3'2g00PoR43Hp=7AH123p=3f2R5=H12/43p=:1d13p=>AH134p=G1L43p=D1V13p=AAj123p=8g00`U,k3p=BAc123p=Fg00OCR6?l23p=EP5g00I`R7g00J?R8P8g00J_R9P1P2g00aAP3Cmg00K?Fbp=<1Y13p=?f3R:P7P8P8P9P5P2P3Gap==P5P7P8P8P9P2P3F`p=Xg00K_g00M?1u23At523%92g00N^R;#KR<#KR=#KR>#sR?'7%02/7?%12/7?'4'4P0%95/7?%05/7?%15/7?'4f6R@#916?5RA%0@RB16?2RC%1@RD16?3RE'33:3:X01#>X11#>X31#>P3f4RF#9/7?f5RG#0/7?%1G/7?'4P017B?17D?f:RD#9RB%0DR0%1DRH/3E7:C7:AX01#>X11#>X31#>P3f8RI#0/7?f9RJ#1/7?P1f=RK#9RL%0K%1K/3E7:C7:AX01#>X11#>X3115B?P1f<RA#9RM15M?,6?%0A%1A/3E7:C3:X01#>X11150?P1f;R0#9RC15C?,6?RN%00RO15O?,6?%10/3E3:3:X0115H?1UB?%G?RB#iRH12C?,CN,3C[1RC?1;4?RC12M?RN#D1;N?'4[1NM?1;?4RM12L?RN,;?1LN4'4[1PL?f>#9RL/5?#G\B1OL?f?#9RL/2?/3L\B15L?P1f@RL#9/2?P1fARN#0/U?fBRE#0RO15O?,6?12O?'C'3\H1RO?fCRO#0RP/2?RQ#D1;Q?'4\C1NP?fD#0RP/2?RQ,;?1LQ4'4\M1PP?fERP#0RQ/5?#G\B1OQ?fF#0RQ/2?/3Q\B15Q?P1fG#0/2?P1fHRQ#1/U?fIRR#1RS15S?,6?12S?'C'3\H1RS?fJRS#1RH/2?RT#D1;T?'4\C1NH?fK#1RH/2?RT,;?1LT4'4\M1PH?fL#1RH/5?#G\B1OH?fM#1RH/2?/3H\B15H?P1fNRH#1/2?P1PGg00ah1_4?'WPCeRCO1%D31;3?'4PKPCO1%DI1;I?'4PPPCO1%DL1;L?'4g00bNRL#@RC#@RP#@RK#@RM#ART%ACRC1V1LRL'8'8#B%^;,]1RU/FT1FUC/8L'8#B%@MRM#ARC%APRP/8L'8#B1FUC1FUP/8L'8#B%@M#ARM,FU%AKRK,FU/8L'8#B18KL,8M#B%\6'E'E'E'E'E'E%[6P1P1P11J1IPF%r1R6CIP51J1@CIP2P1P11J1JPGP6CIP:f7R6,J1CICI%q1%p1RMPMPMP7P8P8P91Z1?R71Z14RK5<MEoRL%n8R8%M<#?RU%M;RP#K#?9S17RC%M=#?RT5Q15<MC=P8PMPMPLP8%?PRV%?=9S17R=%?>R>5Q15<MC=P8PMPMPLP81Y1;R;%?<9S17R7%MP#?RP5Q15<MC=P8PMA<MTKP8PMA<M>KP8PMA<MPKP8A<M;7A<MV=A<MUC5XM5XMC=C=C=C=C=C=1hM9P3P5g00OoRMg00POR9'W1g35=HM9dAf142CebRbSbTX71X81X91X:1X;1X<1X=1X>1X?1g00bm\BRB16?@/CJ,3G[16?G/CJ,3F\B16?F/CJ,3:\B%G0RB16?616?J16?0,3D5:I5:@\B\B[[[[^71^81^91^:1^;1^<1^=1^>1^?1P3PFP0PEPGfSRG#1PA%0GPO%9GPDPNPQPRPSPHO?bQb4b6b5bZbWbGbFbEb5bDbYbVbNbMbLb6bKbXbUbJbIbHb4b2CTCTCTWBWAP2P3O2n2001000000121000000W2W@P2P3O2n2001000000121000000b2WCWPWOo"). Qed.

Ltac lay_openA LAY :=
  let R := fresh "LAYR" in
  pose proof (dlayA_ranges _ _ LAY) as R;
  let a := fresh "Rs" in let b := fresh "Rw" in let c := fresh "Rp" in let d := fresh "Rh" in let e := fresh "Rb" in let f := fresh "RS" in
  destruct R as (a & b & c & d & e & f);
  let Q := fresh "LAYQ" in
  pose proof (dlayA_sizes _ _ LAY) as Q;

  let x := fresh "LRws" in let y := fresh "LRhs" in let z := fresh "LRlb" in
  destruct Q as (x & y & z).

Ltac lia8 :=
  first [ lia
        | lazymatch goal with LAY : dlay_okA _ _ |- _ =>
            let E := fresh "LAYE" in
            pose proof (dlayA_eighths _ _ LAY) as E;
            let a8 := fresh "Lw8" in let b8 := fresh "Lh8" in let c8 := fresh "Ll8" in
            let ea := fresh "ELw8" in let eb := fresh "ELh8" in let ec := fresh "ELl8" in
            destruct E as (a8 & b8 & c8 & ea & eb & ec); lia
          end ].

Ltac below_openA BEL :=
  unfold dlay_below in BEL;
  let a := fresh "Bimg" in let b := fresh "Bs" in let c := fresh "Bw" in let d := fresh "Bp" in let e := fresh "Bh" in let f := fresh "Bb" in
  let g := fresh "BS" in let h := fresh "Blh" in
  destruct BEL as (a & b & c & d & e & f & g & h).

Ltac zsep_with LAY f :=
  let X := fresh "SEP" in
  first [ pose proof (f _ _ LAY) as X | pose proof (f _ _ _ _ _ LAY) as X ];
  unfold_ds_sizes_in X; lia.

Ltac zsep_sh :=
  lazymatch goal with
  | LAY : dlay_okA ?I ?L |- context [shad (dl_S ?L)] =>
      lazymatch goal with
      | |- context [dl_As L] => zsep_with LAY la_zs
      | |- context [dl_Aw L] => zsep_with LAY la_zw
      | |- context [dl_Ap L] => zsep_with LAY la_zp
      | |- context [dl_Ah L] => zsep_with LAY la_zh
      | |- context [dl_Ab L] => zsep_with LAY la_zb
      | IO : dio_sep _ L _ _ _ |- context [dl_NO L] => zsep_with IO io_zo
      | |- _ => zsep_with LAY la_zS
      end
  end.
Ltac zsep_io :=
  lazymatch goal with
  | IO : dio_sep ?I ?L _ _ _ |- _ =>
      lazymatch goal with
      | |- context [dl_NO L] =>
          lazymatch goal with
          | |- context [dl_NI L] => zsep_with IO io_io
          | |- context [dl_As L] => zsep_with IO io_os
          | |- context [dl_Aw L] => zsep_with IO io_ow
          | |- context [dl_Ap L] => zsep_with IO io_op
          | |- context [dl_Ah L] => zsep_with IO io_oh
          | |- context [dl_Ab L] => zsep_with IO io_ob
          | |- context [dl_S L] => zsep_with IO io_oS
          end
      | |- context [dl_NI L] =>
          lazymatch goal with
          | |- context [dl_As L] => zsep_with IO io_is
          | |- context [dl_Aw L] => zsep_with IO io_iw
          | |- context [dl_Ap L] => zsep_with IO io_ip
          | |- context [dl_Ah L] => zsep_with IO io_ih
          | |- context [dl_Ab L] => zsep_with IO io_ib
          | |- context [dl_S L] => zsep_with IO io_iS
          end
      end
  end.
Ltac zsep_blk :=
  lazymatch goal with
  | LAY : dlay_okA ?I ?L |- _ =>
      lazymatch goal with
      | |- context [dl_S L] =>
          lazymatch goal with
          | |- context [dl_As L] => zsep_with LAY la_Ss
          | |- context [dl_Aw L] => zsep_with LAY la_Sw
          | |- context [dl_Ap L] => zsep_with LAY la_Sp
          | |- context [dl_Ah L] => zsep_with LAY la_Sh
          | |- context [dl_Ab L] => zsep_with LAY la_Sb
          end
      | |- context [dl_As L] =>
          lazymatch goal with
          | |- context [dl_Aw L] => zsep_with LAY la_sw
          | |- context [dl_Ap L] => zsep_with LAY la_sp
          | |- context [dl_Ah L] => zsep_with LAY la_sh
          | |- context [dl_Ab L] => zsep_with LAY la_sb
          end
      | |- context [dl_Aw L] =>
          lazymatch goal with
          | |- context [dl_Ap L] => zsep_with LAY la_wp
          | |- context [dl_Ah L] => zsep_with LAY la_wh
          | |- context [dl_Ab L] => zsep_with LAY la_wb
          end
      | |- context [dl_Ap L] =>
          lazymatch goal with
          | |- context [dl_Ah L] => zsep_with LAY la_ph
          | |- context [dl_Ab L] => zsep_with LAY la_pb
          end
      | |- context [dl_Ah L] =>
          lazymatch goal with
          | |- context [dl_Ab L] => zsep_with LAY la_hb
          end
      end
  end.

Ltac zsepA := first [ zsep_sh | zsep_io | zsep_blk ].

Ltac io_openA IO :=
  let a := fresh "IOi" in let b := fresh "IOo" in
  pose proof (io_ni _ _ _ _ _ IO) as a; pose proof (io_no _ _ _ _ _ IO) as b.

Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.slia ::=
  first [ exact I | lia
        | solve [ repeat (match goal with |- _ /\ _ => split end); first [ exact I | lia | zsepA ] ] ].

Ltac open_zs H :=
  let p1 := fresh "zp1" in let p2 := fresh "zp2" in let p3 := fresh "zp3" in let r := fresh "zresv" in
  destruct H as (p1 & p2 & p3 & r & H); unfold zs_call_cells, zs_priv_cells in H; cbn [app] in H.
Ltac open_zq H :=
  let dt := fresh "zdt" in let p3 := fresh "zp3" in let r := fresh "zresv" in
  destruct H as (dt & p3 & r & H); unfold zs_priv_cells in H.
Ltac open_A H :=
  let h1 := fresh "hA1" in let h2 := fresh "hA2" in let h3 := fresh "hA3" in let h4 := fresh "hA4" in let h5 := fresh "hA5" in
  destruct H as (h1 & h2 & h3 & h4 & h5 & H); unfold dsA_cells in H.
Ltac open_B H :=
  let h1 := fresh "hB1" in let h2 := fresh "hB2" in let h3 := fresh "hB3" in
  destruct H as (h1 & h2 & h3 & H); unfold dsB_cells in H.
Ltac open_C H := unfold dsC, dsC_cells in H.
Ltac open_D H :=
  let h0 := fresh "hD0" in let h1 := fresh "hD1" in let h2 := fresh "hD2" in let h3 := fresh "hD3" in let h4 := fresh "hD4" in
  destruct H as (h0 & h1 & h2 & h3 & h4 & H); unfold dsD_cells in H.

Ltac open_win H := unfold dwin in H;
  lazymatch type of H with u8arr _ _ _ (av8 ?a ?n) => let LW := fresh "LW" in pose proof (av8_zlength a n ltac:(lia)) as LW end.
Ltac open_pend H := unfold dpend in H;
  lazymatch type of H with u8arr _ _ _ (av8 ?a ?n) => let LW := fresh "LPB" in pose proof (av8_zlength a n ltac:(lia)) as LW end.
Ltac open_dep H := unfold ddep in H;
  lazymatch type of H with u8arr _ _ _ (av8 ?a ?n) => let LW := fresh "LDEP" in pose proof (av8_zlength a n ltac:(lia)) as LW end.
Ltac open_u16 H := unfold dprev, dhead, dblc, u16arr in H;
  lazymatch type of H with u8arr _ _ _ (u16s (av16 ?a ?n)) => let LW := fresh "L16" in pose proof (av16_zlength a n ltac:(lia)) as LW end.
Ltac open_ct H := unfold dlt, ddt, dbt, u16arr in H;
  lazymatch type of H with u8arr _ _ _ (u16s (avct ?fc ?dl ?n)) => let LW := fresh "LCT" in pose proof (avct_zlength fc dl n ltac:(lia)) as LW end.

Ltac open_DST ST :=
  let HA := fresh "GA" in let HB := fresh "GB" in let HC := fresh "GC" in let HD := fresh "GD" in
  let Hlt := fresh "Glt" in let Hdt := fresh "Gdt" in let Hbt := fresh "Gbt" in let Hblc := fresh "Gblc" in
  let Hheap := fresh "Gheap" in let Hdep := fresh "Gdep" in
  let Hwin := fresh "Gwin" in let Hprev := fresh "Gprev" in let Hhead := fresh "Ghead" in let Hpend := fresh "Gpend" in
  let Hlens := fresh "LENS" in let Hlay := fresh "LAY" in
  destruct ST as [HA HB HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay].

Ltac close_lens LENS :=
  let l1 := fresh in let l2 := fresh in let l3 := fresh in let l4 := fresh in let l5 := fresh in let l6 := fresh in let l7 := fresh in
  let l8 := fresh in let l9 := fresh in let l10 := fresh in let l11 := fresh in let l12 := fresh in let l13 := fresh in
  destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13];
  constructor; [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| exact l10| exact l11| exact l12| exact l13].

Ltac tr_groupsA MUf :=
  lazymatch type of MUf with
  | munch ?W ?ma ?mb =>
      repeat match goal with
      | H : dsA ?sg ma ?L ?s |- _ => apply (dsA_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : dsB ?I ?sg ma ?L ?s |- _ => apply (dsB_munch I sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : dsBi ?I ?sg ma ?L ?s |- _ => apply (dsBi_munch I sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : dsC ?sg ma ?L ?s |- _ => apply (dsC_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : dsD ?sg ma ?L ?s |- _ => apply (dsD_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : dlt ?sg ma ?L ?s |- _ => apply (dlt_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : ddt ?sg ma ?L ?s |- _ => apply (ddt_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : dbt ?sg ma ?L ?s |- _ => apply (dbt_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : dblc ?sg ma ?L ?s |- _ => apply (dblc_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : dheap ?sg ma ?L ?s |- _ => apply (dheap_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : ddep ?sg ma ?L ?s |- _ => apply (ddep_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : dwin ?sg ma ?L ?s |- _ => apply (dwin_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : dprev ?sg ma ?L ?s |- _ => apply (dprev_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : dhead ?sg ma ?L ?s |- _ => apply (dhead_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : dpend ?sg ma ?L ?s |- _ => apply (dpend_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : dzs ?I ?sg ma ?L ?c |- _ => apply (dzs_munch I sg ma mb L W c) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : dzq ?I ?sg ma ?L ?z |- _ => apply (dzq_munch I sg ma mb L W z) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      end
  end.

Ltac cell_eq :=
  first [ reflexivity
        | f_equal; lia
        | apply Z_to_bv_eqm; rewrite ?wrap64_mod, ?wrap32_mod, ?Z.mod_mod by lia; first [ reflexivity | Z.div_mod_to_equations; lia ]
        | apply le4_wz_mod; rewrite ?Z_to_bv_unsigned, ?wrap32_mod; unfold bv_wrap, bv_modulus; cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul];
          Z.div_mod_to_equations; lia
        | apply le2_wz_mod; rewrite ?Z_to_bv_unsigned, ?wrap16_mod; unfold bv_wrap, bv_modulus; cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul];
          Z.div_mod_to_equations; lia ].

Ltac cells_sim_tac :=
  cbn [cells_sim cell_sim];
  repeat match goal with
  | |- _ /\ _ => split
  | |- True => exact I
  | |- _ => solve [cell_eq]
  end.

Ltac close_cells H := eapply rw_cells_sim; [exact H| cells_sim_tac].

Section Lo4.
Variable segs : list Segment.
Lemma rw_cells_read_lo4 : forall (m : mem) A cs k v a,
  rw_cells segs m A cs -> cell_at cs k = Some (C8 v) -> a = wa (A + Z.of_nat k) ->
  ov_read_bytes segs m a 4 = Some (le4 v).
Proof.
ltac2:(KReplay.run1 (kr_t_ZGp_dkit ()) ["Lo4"] "p'0h01nh11Hh21lh34posth42Hbh53Hwfh64__x1h74__x2h81ah92Hch:2_Hh;3preh<4Hsz0h=7__arithh>4__ffh?8__varmaph@5__withA4__x3hB1bhC2cshD4cstrhE5cstr0hF1AhG1EhH3HszhI4WprehJ5cstr1hK1ehL1khM1mhN1ohO1vhP1xi001xhQ1yp&0p;1p;4p;2p;3p;5p;6p;<p;8p;9p;7p;Bg004Mj1JTg00cJj1oTg00chj1eTg00dKj1XTg00=dj1_Tg00dmk40ATg00fMj4hTg00gnj1;Tg00iQR0j12Tg00j1j4\Tg00kMj2OTg00lmj10Tg00D>j31j1jTg00Y4j1ETg00nLj14Tg00omj19Tg011Qj4ITg0130k509Tg00EiR1j23Tg00]]R2j2PTg014Vj2{Tg016;j35Tg016Xj2wTg018@j6vTg018\j1mTg01:6j3GTg01:Tj37Tg01;3j2LTg01;Uj2ATg01<5j2NTg00=Dj1qTg00C8j2HTg01<Lk20HTg000Mj6=l9tTg01<jk20GTg01=Gk10FTg01>hk40ETg01?Gk20DTg01?ck20@Tg01@Ck10?Tg01@hk20>Tg01BSR3j2FTg006nR4j2BTg01Bmk20=Tg01CPk30<Tg01Cml<gTg01DRk40:Tg01E9j1]Tg00>Dj2fTg00[;k108Tg00>bj4kTg00?@k106Tg00?^k105Tg00AQj2WTg00FDj4VTg00B4k104Tg00BVk203Tg00CRk202Tg00DXk301Tg00E7k400Tg01E^j4cTg01FIj4~Tg01Fhj4}Tg01GFj4bTg01HKj2:Tg0052j1dTg00U@R5j2@Tg00YSj2^Tg00Z<j1zTg00ZZj2yTg00_Lj3xTg00^7j3iTg00^`k207Tg00`5j3ZTg00@Ij2[Tg00@lk10;Tg00\`j3YTg01Hbj3aTg01IAj8uTg01Jhj1nTg01LAj1pTg01M[j3sTg00Fok70BTg00H7k80CTg01O<lBrTf3R6f2R7f1R8f0R9'L31p=K%29,@8#np=<f6R:f5R;f4R<P6P7Cb%p9,L831p=>g01ObR=AZ=89757p=6g01QAR>?189p=8As678=1<9p=?A5=89p=TAZ=89p=Q%p9,L8p=`1L78=169p=CP>P<P6P7P8P9E=p=DP>g00H[R?P3P0P4g01Q`P;P<P6P7P8P9M<gp=lP8g00I`R4g00J?R3P3g00J_R@P9g00K?K0Bp=MP?P8g00I9P9CVp=UP6P4P3P3P@P7P8P9L0Cp=R1@89#np=|P>P>P>P?P?P?g01RBP0P0P0P5g01RbP;P<P6P7P8P9MBrp=Sg00N^R5#JR4#JRA#JRB#J#J#J#o#eRC%oB#eRD#X[%_=REp,4segsRFP;P<P6H0AP1PFP:P;P<ChPFP:P;%;<RG#2C\%X=RH1O;<P=%06CKf7RI/<;91C6%_DRJ#XRKPFf9RLP<g00bNRM#ERN#ERO#E#ERPPJP;F>[[P9PFf8RQPIP:ChP1%4IPFPLPQ%9ICIPFf:R:PL%;QRR#2C\PH1OLQP=%0ICKf;RS/<L91CIPKPFf=RTPQPPPJPLF>[[[P9%4LPFf<RUPS%9:CIPFPTPU%;SRV#2C\PH1OUSP=%0:CKf>RW/<U91C:PCf?RX/<TPKPFfARYP9PPPJPTF>X8CPWPT%0URZPZP8I09f@RZ%0WR[=689R\51E%;8R]/8XPEPZPXP[P\D?'3'3X3E,PEX;E,PEP2PE%0XR\=689R[91EY18]ZPEPYPZP\P[D?'3'3X3E,PEX;EPKPFfBR[1<YXPPPJPWF>P9fCR\%0YRZ=689R^51E18][PEP\P[PZP^D?'3'3X3E,PEP2PEfDR2%0[R^=679RZ51E%;7/8\PEP2P\P^PZD?'3'3X3EPKPFfFRZfER^/<\PPPJP[F>P9%02R]=6<9R_91EZ18G^PEPZP^P]P_D?'3'3P1fGR_%0^R]=6;8RG51E%;;/8ZPEP_PZP]PGD?'3PKPFfJRGfIR]/<_PPPJPZF>P9%0_=6I691E]18R]PEPGP]fHRR#0R`A6Q`<D?'3P1%;L/8GPEfKR`PG%0]RaA6La;D?PKPFfNRafMRb/<`PPPJPGF>P9fLRG,8VPEPaPb%0GRVA6UVQD?PE%0b=6TLRL%49RbPFfSRVfRRU%98CIPHfQRQ,O7P=fPRc#0CKPKPFfURdfTRe/<UPPPJPQF>]9]4]5XCE%4LPFPUPQ%0a=6W:#9CIPHfORH#0R:=6XS/OcP=P:CKP11T89#4%47R:%48R='3[Rc13=b1T78#4R=[%46/3:\=1{89P8n2001000000120000000XBEX8EPc^BE^8EP9PY%0Q/QTRTP6O3%4Y%4T'3P1%4[%0U/QW#4PKPFfWRWfVRU/<ePPPJPVF>P9%42%0d/QY#4PJ%0U/Q[RU,TZ#9PFf[RYfZRdP9CIX2JPI%9ZRI%9U55DRV1wZUEvPFPdfYRUPVCIPKfXRV%9_RZ%mWRe%9\R\55DR155DRT5GDRQ97DP,LJ1`JVRc91K9XNKPJAGDVZR=1ADZR:,NV=GD155DPKPJA7DP9PcCCX2JRbPJ%qDRXPKPJ%9R,ADRR,NU%mVRa%92RL55DRf5GD95D997DPPcCCX2J%;_RgPKPJ1NU9=GDf95DX97DPPcCCX0>RhPVPhP>PMPKPJAGD9f95DX97DPPcCCX0>PJP1PbPJA7DPeRb1ADeRf,NP=7D\55DPKPJP9PcCCX2JRh%EP#E#E#ERiPKPJA7DPaRa1NP9=7DL55DPcCCX0>PJPXPKPJA5Da9PcCCX2JPJPbPh1`JWRh,HKA5DbX20HDbE=A7DM\20GD\E=Pf&0FWRWDDA7DP1PDPPPeP\H0EE=AGDM1Rb20DD1E=PKPJA5DXb97DPPhCCe20@VV&0?VE=PgPSDDP:20>_7R_DDP=PDPVPZPg1F9UX0>1FgV%2gR=%2VRh'BPgP=1H?=RbPVPh1H?hRXEl18gVA1?=hRJP>P?%j>P0%j?%28%2951?188920=8940<XQ>XP>PgP=PbPVPhPXM<gPSH0:R0PJ%]URKg00PoRc%2U'BRa%;]R]#]Rj%2],BcR]g00OCRk#qRl%_kRmP?1f?7RnP8&08?Ck&06?Ro&05?RpP?1W?5Rqg00aARr1W?4R4CV,Mp&043R31Uq4,MpCR203p@R@P9P7g00OoRsg00PORt'H20297=1stdB01?c8H00Rtb>b?b@X6?X7?A1?981B87[^6?^7?P9f\#2%;`#2P6O3b=bEbDb<CcP:P_DDC~E=PQPDPVPZP1C}E=PFPY1|dhPPCbPFPYPdPTPVPPP91AD1Rd,::1:UPRU/F9X0>1AD\RY,:f1:R9,FUX0>Pi1ADLRL,:9,:R,FUX0>Pg1:iL,:9,FUX0>1:VPRU1:iYRL,:gRF'F%dARA,@hRQ%dBRB%2YR`'@Rs,@=Ru'BPUPQPVPhPXPPPA1H?AESPFPuPgP=PbPLPsPiPB1H?BPYP`1H?`ESESElP0PJPKPaPjP]1ADIRI#]%2I,Bc1^?O%z5,y?1^?N5x?1^?M5i?5i?g00`U+07=ZklPmP?PnP81f?6CkPoPp1[?c&0;5,W?R5'U,MpP3PpP?P4PrPqCV,MpP31[?A9Y?q1[?B=Y?59Y?4'U,MpCRCRP@Ptb>b?b@X6?X7?XA?1Bc7A1?781@7A1@B<,@6'B[[^6?^7?^A?P9%2R%;G#2f]#2P8P<O5b=bJbEbDb<CcP:P_DDPfPWDDPdAaDe\DD1ADTAaDZ1DDGuE=b4W:WIP8P9O2n2001000000121000000b5b1W9W4W5PHP;P^P2P[M9tW:WHP8P9O2n2001000000121000000W1WGP8P9O2n2001000000121000000W1X3EP8P9O2n2001000000121100000W1X;EP8P9O2n2001000000121100000bKPSP9E=W1W9W:W4W5P8P9O2n2001000000121000000W1P8P9O2n2001000000121000000W1X8CXOCXL>WCXF?WMo"). Qed.
End Lo4.

Ltac rd_lo4 H kn :=
  lazymatch type of H with
  | rw_cells ?segs ?m ?A ?cs =>
      let c := eval cbv beta iota zeta delta [cell_at csize Nat.eqb Nat.ltb Nat.leb Nat.sub Nat.add] in (cell_at cs kn) in
      lazymatch c with
      | Some (C8 ?v) =>
          let k := eval vm_compute in (Z.of_nat kn) in
          let RD := fresh "RD" in
          pose proof (rw_cells_read_lo4 segs m A cs kn v (wa (A + k)) H ltac:(cells_cbv; reflexivity) ltac:(reflexivity)) as RD
      end
  end.

Lemma sx32_wz : forall v, - 2^31 <= v < 2^31 -> sx32 (wz v) = wz v.
Proof.
ltac2:(KReplay.run1 (kr_t_ZGp_dkit ()) [] "h02Hah11Hh22H0h33H10h42H5h57__sat15h67__sat17h74__x1h84__x2h94__x3h:4__x4h;4__x5h<4__x6h=4__x7h>2b1h?2b2h@1nhA1zhB2H1hC3H11hD3H12hE3H13hF2H2hG2H3hH2H4hI2H6hJ2H7hK2H8hL2H9hM2HvhN7__arithhO4__ffhP7__sat14hQ7__sat16hR8__varmaphS5__withT1qhU2q0hV2q1hW1rhX2r0hY2r1hZ1vp&0p;1p;2p;3p;4p;8p;6p;7g004Mj11Tg0052j1@Tg00@lj1HTg01SEj2ITg01Sbj1uTg006nj2ATg00chj1FTg00D>j3>Tg01T?j2=Tg01Tij3wTg00cJj1tTg01UMj2NTg01V3j2bTg01VZj2`k109Tg00C8j2KTg00Sfj2XTg00TGj1ZTg00SIj2:Tg00Rlj2BTg00T`j23Tg00U@j28Tg00U]j2VTg00VDj25Tg00V`j2UTg00EiR0j2JTg00WGj2TTg00Wmj2STg00XSj2RTg01W@j2fTg01Whj3eTg00Y4j14Tg00YSj2sTg01XLj2cTg01Y5j3OTg00Z<j1rTg00ZZj2qTg00_Lj3LTg00^`j2pTg01Y^j2aTg00=Dk10:Tg00`5j3nTg00=dk108Tg00>Dj2MTg00>bj4^Tg00?@k107Tg00?^k106Tg00@Ij2]Tg01ZJj3mTg00B4k104Tg00\=j3_Tg00\`j3PTg00AQj2kTg01Zmk203Tg01[Pk302Tg00BVk201Tg00CRk200Tg00DXj3~Tg00E7j4}Tg01\3j2hTg01\Pj1gTg01\nj8|Tg01]Kj2jTg000Mj6iTg01^:j1{Tg00^7j3dTg00FDj4\Tg00Foj7zTg00[Yj6yTg00H7j8xTg00GSk705Tf2R1f1R2f0R3'5'Jp=lg00H[R4?>23p=0%13#1p=vg00PoR59>43p=C1A511523'Jp=91312/83p=;1A53p=G1s43p=6Ad4239d41p=?%13#1#1#1p=DAd423p=oP4P2g00aAP3C\p=<P2g00I`R6g00J?R7P7g00J_R8P3g00K?Fzp=2P2P6P7P7P8P3Eyp=[1k43p=Ef3R9P6P7P7P8P1P2P3Gxp=7P4P2g00I9P3C\p=YP4P2g01_UP3C\p=WP1P6P7P7P8P2P3K05p=Qg00N^R6#1R:#@R;%H6R<#HR=#H#H#@'IR>#u/A3?l3>g01`<R>%F3R?%F2R@P0%F1?>231=911=92'0R0[1=121=13'0%F9?>12[RAf4RB#F?>91\0Aw123P3n2001000000120000000W?W>W@PA^?@^>?^@>P3%1:R>#1#vR?#1R@#tRA%t?R01NA1RC,=ARD'bRE,NARFPCP41`AE1NA9,=A,03XA4P41`A1RC1b03,`A/03XA4P4P4&09ARGPG1b0CRCP1P4\4/KG%@?R?,I;RG/X;%C;RH#Z1:G;RI,B;13G;RJ'8,0G[1VG;155;RKA9JJ;[1UG;15;515;J1AJ5'J[1TG;%CI\H1SG;10JG\HPIP4PJP4f9%@@RJ,I;RI;;2/XG%CGRL#Zf:RM?;I1RN1:NG,BG13NG'8'0[1VNG155GRNf;RO?;I9RP/3GRQ?9QG[1UPG15G5f<?;IBRP/3GRQ,5G1AQ5'J[1TPGf=RPf5RQ7;IRR/:G#C\L1SRGf>f6RR7;IRS/3G/0S\L1:SGP4f?f7RS7;I/3GP4f@RT/XI%CIRU#ZfARV1:VI,BI13VI'8'0[1VVI155IRWfBRX/3IRY?9YI[1UXI15I5fCRY/3IRZ,5I1AZ5'J[1TYIfDRY/:I#C\U1SYIfERY/3I/0Y\U1:YIP4fF/3IP4PQg00ahRZ1R5I'KPWeO1A933IPP1R5G,KZPNeO1f8RP?9PGPY1R5;,KZPKeRZO1A9TT;1f;?%G?PN[RN\K%G;RYg01`ZR[Ae;?2UW0%GG\[^0Y1f;J%GJPW[RW\KAe;J2V[X0Y%GI\[^0YP2PZO1PWPBPZO1PNg00OCRNg00bNRZ#4RW#4RY#4#4R[#4RJ#4RK#4R?#4R\#4R]#6R^%6KRK1s4ZRZ3?%1@#D#D#D#D#D#DR@#1R_#1#@,c4=O4Z%r:,q4R`%4]R]#65L41c4;Ra=O4^%6?9L4`%r6,q4R`%6[R[5L4%6Y9O4a5?K3?3?g00`URa'p'aAL4`^AL4`K;?Z%6J/o[%@_,c4%6W5O4%4]#6%6\/o[7?^7?Z/pa'a'a&0:N5nN3n&08NP4P41M4BP11M4RC^P2P41M4QP91M4SC^C^&074&064RNPN1]4;Ra=m4ARZ1]45R^'<,2N,[N&047R7%E<R[%E=9_4Z%H:#ERZ5P4'<,2NC7P7PN1k46R6,Y^,2NAm4a0R=,W6,2N5QNP7PNPN1<=^,2N,[NP7%E:R:9P4Z%1<#E9_4==P46'<,2NC7P7PN%E>R>,Y^,2N1W>a,2N5QNP7PNPN1<a^,2N,[NP7A_4a:=P4>,<=,2NC7P7PN%@@R@,]4R=-034/Y[,2N1W[=,2N5QNP7B0246:/<[,2NC7C7C7C7C7C7201N8P3P1g00OoRNg00POR8'K20031=>N8dA~452C}bObRbSX74X84X94X:4X;4X<4X=4g00bmR5\U1BIS/8Q,09[A922GP5\L18SB1BGP/89'0[A9RR;P5\H1B;R/8P,0G[%u@/AS?lS@1hRS/0P[[[[[[^74^84^94^:4^;4^<4^=4P3POPXPMfHfQfIPVPTPPfGPSfNfPO=bNb6b5bPb5bQb6b2b4b3bYbVbEbDbCb3bLbXbUbKbJbIb4bHbWbTbGbFbBb2b1%gA,I;%g0,I;R0/:;R;5;1/30/h;/01e10C1eG|PD1jA1Ei1=AF1jAEEiO4b1%FA1NA2RA#{;>AeWMXZ4o"). Qed.

Lemma zx32_wz : forall v, 0 <= v < 2^32 -> zx32 (wz v) = wz v.
Proof.
ltac2:(KReplay.run1 (kr_t_ZGp_dkit ()) [] "h04__x1h12Hah27__arithh34__ffh46__sat1h58__varmaph65__with71zh82Hvh96__sat0h:1vp;2p;1p;3p;4p;6p;8p;7g006nj25Tg004Mj10Tg0052j17Tg01SEj2;Tg00VDj23Tg00Eij26Tg00cJj1HTg00chj1FTg01UMj1Ej2DTg01T?j2BTg00T`j22Tg00C8j2<Tg01VZj2ZTg00D>j34Tg00=Dj1UTg00=dj1TTg00>Dj2RTg00?@j1QTg00?^j1MTg00@Ij2:Tg00AQj2GTg00FDj48Tg00B4j1ITg00BVj2JTg00CRj2KTg00DXj3CTg00E7j4LTg01a6j3>Tg01W@j2NTg01Whj3OTg00XSj2PTg01ZJj3ATg000Mj6@Tg01\Pj1STg01]Kj2]Tg01\nj8\Tg01aYj1[Tg00Foj7YTg00GSj7WTg00H7j8XTf0R0#0#0#0#0p=1%00#0p=Vf1R1g00I`R2g00J?R3P3g00J_R4P0g00K?FYp=9f2R5P2P3P3P4P1P0FWp=?f3P2P3P3P4P5P1P0GXp==g00H[R2g00PoR6/50R7g00N^R8#0R9#7R:%19R9#7';R;,30'6P2%09R9#HR<#FR=%E<R>P>1D<1R?,B<R@/2;P1P=\2/<>P21Z<1R>120;=425X72P2P1%V9#1#1#1#1#1#1#7RA,20=425X72g00OCRB#URC%TBRB1R21RD%Q2RE%M2RFP21:26g00I91G28R8C8,9FRGP2P8g01_URH1:2AC8,9F5?FRI%I3R3PIC=1JF4R4P0P5g00OoRJg00PORK'<1K05=4JKdAC261CLRKb3b5b6X02130A,67R71561RJ131A'6[^02P0P5P1O2b29>1A%79R9,;:RA,211N:9136:R51569136A[RL[156:RMg01`ZRNAO:91UW1156A\N^1MP1g00ah1P6:'<P5eO1PLPCPBPDPEPFPIP3P2P8PH1:2:=A2<C8,9F9?FGC=P4PKb3b5b6X02131A,6J\7^02P0f5f4O2b2b4b9b49>1AE@%S<,;:,21/2;=421e12>;=421eP@1]<1E@G\%[?=4=?eW8W:o"). Qed.

Lemma signed_wz : forall z, - 2^63 <= z < 2^63 -> bv_signed (wz z) = z.
Proof.
ltac2:(KReplay.run1 (kr_t_ZGp_dkit ()) [] "h02H0h13H10h22H5h32Hah47__sat15h54__x1h64__x2h74__x3h84__x4h94__x5h:4__x6h;4__x7h<1zh=1Hh>2H1h?3H11h@3H12hA3H13hB2H2hC2H3hD2H4hE2H6hF2H7hG2H8hH2H9hI2HzhJ7__arithhK4__ffhL7__sat14hM8__varmaphN5__withO1qhP2q0hQ2q1hR1rhS2r0hT2r1p&0p;1p;2p;3p;4p;6p;7p;8g004Mj10Tg0052j1?Tg00@lj1@Tg01SEj2KTg01Sbj1hTg006nj2<Tg00cJj1rTg01VZj2nTg01V3j2_Tg00Sfj2STg00TGj1fTg00SIj2:Tg00Rlj2CTg00T`j22Tg00U@j29Tg00U]j2UTg00VDj26Tg00V`j2QTg00Eij2DTg00WGj2OTg00Wmj2\Tg00XSj2dTg00C8j2WTg01W@j2lTg01Whj3kTg00Y4j14Tg00YSj2^Tg01XLj2JTg01Y5j3ITg00Z<j1]Tg00ZZj2jTg00_Lj3ETg00^`j2iTg01Y^j2[Tg00=Dk106Tg00`5j3eTg00=dk105Tg00>Dj2GTg00>bj4XTg00?@k104Tg00?^k103Tg00@Ij2VTg01ZJk302Tg00B4j1~Tg00\=j3ZTg00\`j3HTg00AQj2bTg01Zmj2}Tg01[Pj3yTg00BVj2xTg00CRj2wTg00D>j3PTg00DXj3uTg00E7j4tTg01\3j2`Tg01\Pj1sTg01UMj2vTg01T?j2qTg01]Kj2{Tg000Mj6|Tg01c4j2pTg00^7j3RTg00FDj4YTg00Foj7oTg00[Yk600Tg00H7k801Tg00GSj7mTf2R0f1R1f0R2'6'Dp=a%02#0#0#0p=zg00H[R3?P12p=1g00PoR49P32p=F1<401612'Dp=81201/92p=;1<42p=L1^32p=5AR3129R30p==%02#0#0#0#0#0#0#0p=>AR312p=gP3P1g00aAP2CYp=AP1g00I`R5g00J?R6P6g00J_R7P2g00K?Fop=3P1P5P6P6P7P2J00p=c1b32p=Bf3R8P5P6P6P7P0P1P2L01p=7P3P1g00I9P2CYp=TP3P1g01_UP2CYp=MP0P5P6P6P7P1P2Fmp=Ng00N^R5#0R9#?R:%@5R;#@R<#@#@#@#?'KR=#h/<2?a2=P3%09R=#zR>#rR?/n1R@1_?2/10X<3%?>RA,K:RB/S:%F:RC#f1:B:RD,C:12B:RE'9,1B[1UB:164:RFA8EE:[1QB:16:416:E1<E4'D[1OB:%FD\C1\B:11EB\CPDP3PEP3f8RE?;B1/SB%FBRD#fRGf9?;B0RH1:HB,CB12HB'9'1[1UHB164BRHf:?;B8RI/2BRJ?8JB[1QIB16B4RIf;f4RJ7;BRK/2BRL,6B1<L4'D[1OKBf<f5RK7;BRL/:B#F\D1\LBf=RLf6RM7;BRN/2B/1N\D1:NBP3f>RNf7RO7;B/2BP3f?RP/SBf@RQ1:QB,CB12QB'9'1\G1UQBfARG/2BRR?8RB\H1QGBfBRG/2BRR,6B1<R4'D\I1OGBfCRG/:B#F\D1\GBfDRG/2B/1G\D1:GBP3fERI/2BP3PKg00ahRR1d4B'WPHeRSO1A822BPLPSO1A8EEBPI1d4:,WRPFeRRO1A8QQ:1l:A%LAPH[RH\F%L:RFg01`ZRQAk:A1UW3%LB\Q^3FP1PRO1PHg00OCRHg00bNRR#4RF#4RQ#4#4RA#4RS#4RT#4RU#4RV#4RW#5RX%5TRT1^3RRR3=%0>#>#>#>#>#>#>#>R>#0RY#0#?,J3=I3R%]9,j3RZ%4WRW#55E31J3:R[=I3X%5U9E3Z%]5,j3RZ%5ARA5E3%5Q9I3[5=T3=3=g00`UR['i'[AE3ZXAE3ZT;=R%5S/gA%?Y,J3%5F5I3%4W#5%5V/gA7=X7=R/i['['[&06H5eH3e&05HP3P31G3JP01G3MCXP1P31G3KP81G3OCXCX&043&033RHPH1V3:R[>023?RR1V34RX'A,3H,cHRA%~6R6%B;RV%B<9Z3R%@9#BR<5H3'A,3HC7P6PH1b35R5,TX,3H1M5R,3H5NHP6PHPHPAP6%B9R99H3<%0;#B9Z3R=H35'A,3HC7P6PH%B=R=,TX,3H1M=[,3H5NHP6PHPH1A[X,3H,cHP6AZ3[9=H3=,AR,3HC7P6PH%?>R>,V3RR,}3/TV,3H1MVR,3H5NHP6Ay359/AV,3HC7C7C7C7C7C71xH7P2P0g00OoRHg00POR7'W1w20=PH7dAu341CtbKbMbNX53X63X73X83X93X:3X;3g00bmR4\DRD1CBO/9K,18[A811B19OJ1CBE/98'1\DA8MM:P4\C1C:M/9E,1B[%h>/<O?aO>1`MO/1E[[[[[[^53^63^73^83^93^:3^;3P2PEPPPOPIfMfFPNPLPKPGPJfKfLO=bJb4bLb4b0b2b1bTbQbAb@b?b1bHbSbPbGbFbEb2bDbRbObCbBb>b0b=%s?,K:RJ1:J:R:5;1/2J/`:/11e1_?@/11e1v?1R@,q?1{?1E|1p?@/11eWIX<3o"). Qed.

Lemma bv_swrap32_id : forall z, - 2^31 <= z < 2^31 -> bv_swrap 32 z = z.
Proof.
ltac2:(KReplay.run1 (kr_t_ZGp_dkit ()) [] "h02H0h12H5h22Hah37__sat10h44__x1h54__x2h64__x3h74__x4h84__x5h91Hh:2H1h;2H2h<2H3h=2H4h>2H6h?2H7h@2H8hA2HzhB7__arithhC4__ffhD6__sat9hE8__varmaphF5__withG1qhH2q0hI1rhJ2r0hK1zp;1p;2p;3p;4p;7p;6p;8g004Mj13Tg0052j1<Tg00@lj1@Tg01SEj2GTg01Sbj1cTg006nj2ATg00VDj21Tg00Eij26Tg00Sfj2WTg00TGj1UTg00SIj2BTg00Rlj2DTg00T`j2;Tg00U@j20Tg00U]j2bTg00V`j2^Tg00WGj2]Tg00Wmj2\Tg00XSj2aTg00C8j2RTg01W@j2gTg01Whj3fTg00Z<j1YTg00ZZj2XTg00Y4j15Tg00_Lj3ITg00YSj2VTg01XLj2HTg01Y5j3ETg00^`j2TTg01Y^j2FTg00=Dj1eTg00`5j3STg00=dj1{Tg00>Dj2dTg00[;j1zTg00>bj4OTg00?@j1yTg00?^j1xTg00@Ij2NTg00AQj2?Tg00cJj1sTg01ZJj3rTg00B4j1qTg00\`j3KTg00\=j3_Tg01Zmj2pTg01[Pj3oTg00BVj2nTg00CRj2lTg00D>j3QTg00DXj3kTg00E7j4mTg01\3j2[Tg01\Pj1jTg01V3j2iTg00^7j3hTg00FDj4JTg00Foj7tTg00GSj7uTg00[Yj6vTg00H7j8wTf0R0#3#3p=Zg00H[R1g00PoR27Q0p=Cf1R3=Q10p=71A20p=81V10p=9Ah130p=2%30#3#3#3p==P1P3g00I9P0CJp=LP3g00I`R4g00J?R5P5g00J_R6P0g00K?Ftp=4P1P3g01_UP0CJp=Mf2R7P4P5P5P6P3P0Fup=PP1P3g00aAP0CJp=>P3P4P5P5P6P0Evp=`f3R8P4P5P5P6P7P3P0Gwp=:g00N^R4#3R9#<R:%@4R;#@#@#@#<'GR<#c/A0110<'6%39R<#3#ZR=#<R>,G:R?/W:%C:R@#U1B?:RA,D:1;?:RB'0,7?[1b?:112:RC%8B11B:'6[1^?:11:211:B1AB2'6[1]?:%CA\@1\?:17B?\@PAP1PBP1f8RB/03/W?%C?RA#Uf9/07RD1BD?,D?1;D?'0'7[1bD?112?RDf:/08RE/;?RF#811F?'6[1^E?11?2f;f4RE'0RF/;?RG,1?1AG2'6[1]F?f<RFf5RG'0RH/B?#C\A1\H?f=RHf6RI'0RJ/;?/7J\A1BJ?P1f>RJf7RK'0/;?P1PGg00ahRL1a2?'RPDeO1%80110?'6RMPH1a2:,RLPCeRLO1%8B11B:'61g:>%8>PD[RD\C%8:RCg01`ZRBAf:>3UW2%8?\B^2CP3PLO1PDg00OCRD%Y4,X1RLg00bNRC#5RB#5R>#5#5RN#5RO#5RP#9RQ5I11V1CRC'2%9O%9NRN'2%Z=#=#=#=#=#=#=RO#3RR#<,H1%9B5E1%5PRP#5RB#5#9RS%9B/2N'2,2C'2g00`URB'T'F'F12QC%3R#<,H1=E1C1H1:RC=E1S%Y9,X1%9P5I1AI1LN%9>9E1C'2,2Q'2'2'2/TB'F%eD5SD3S%{DP1P11d1EP7%z1RDCOP3P11d1GP8PDCOCO%y1%x1RD1N12RB1?14R4'L,4D1N1:RQ%s=R=5r1RC,M4,4D5PD%q5R5PDPD1>CB,4D,`DP51?1;R;1?19R>5K1%@9,?19_1C=K14'>,4DC:P5PD1?1<R<,LB,4D1M<Q,4D5PDP5PDPD1>QB,4D,`DP5A_1Q>=K1<,>C,4DC:P5PD%<ORO,N1RC,p1/L;,4D1M;C,4D5PDP5Ao14>/>;,4DC:C:C:C:C:1nD6P0P7g00OoRDg00POR6'R1l07=QD6dAk123CmbCbEbFX41X51X61X71X81g00bmR2\A10E81D?I/07'7[%8G11G:'6P2\@1D:G/0K,7?[%cO/AI11IO'61[GI/7K[[[[\M^41^51^61^71^81P0PKPHfEPJPIPGPFPEfCfDO:bBb3bDb3b0b1bJbHb@b?b>b1b=bIbGb<b;b:b0b9%j=,G:RE/B:R:,03/;E/[:/73e1i=3/73eWAXK1o"). Qed.

Lemma le8_lit : forall z, 0 <= z < 2^64 -> Z_to_le_bytes 8 z = le8 (wz z).
Proof.
ltac2:(KReplay.run1 (kr_t_ZGp_dkit ()) [] "h02Hah16__sat1h24__x1h31zh42Hzh57__arithh64__ffh76__sat0h88__varmaph95__witp;2p;1p;3p;4p;7p;8p;6g006nj22Tg004Mj11Tg0052j1<Tg01SEj2ATg00VDj23Tg00Eij2=Tg00cJj1;Tg00chj1ETg00=dj17Tg00Y4j10Tg01c\j24Tg00D>j35Tg00C8j26Tg01UMj2UTg01T?j2TTg01W@j2STg01Whj3RTg00XSj2QTg00=Dj1NTg00>Dj2ITg00?@j1HTg00?^j1FTg00@Ij2:Tg00AQj2DTg00FDj49Tg01ZJj3CTg00GSj7GTg00B4j1BTg00H7j8JTg00BVj2KTg00CRj2@Tg00DXj3LTg00E7j4MTg01dYj2?Tg000Mj6OTg018\j1PTg00Foj7>Tf1R0g00I`R1g00J?R2P2g00J_R3f0R4g00K?F>p=8g00H[R5g00PoR6/24g00N^R7#1R8#<R9%18#1R8#1#1#1R:#<R;'AR<,34'=R=P5P0%;8#E#7R8g00bN#0#0#0#0#0#0#0#0R>f2R?'414>435X3514>0R>,68%;:R:1U:0R@'T1S9;1369RA126;136<[RB[1269RCg01`ZRDAR9;0UW0126<\D^0CP0g00ah1Q69'6PAeO1PBg00OCRB#N%7B1I50%H5%F5RBP1P2P2P3PBP1P2P2P3P51:56g00I91D57R7C9,8BP5P7g01_U1:59=C5:C9,8BFGR:%B2P:GJ1KB3P4P?g00OoRBg00POR3'61@4?=5B3dAL560CMb6b8b9X251260130<'=\=^25P4f5f4O2b5b1b7b1,?0EO%P@958>eW4W3o"). Qed.
Lemma le4_lit : forall z, 0 <= z < 2^64 -> Z_to_le_bytes 4 z = le4 (wz z).
Proof.
ltac2:(KReplay.run1 (kr_t_ZGp_dkit ()) [] "h02Hah16__sat1h24__x1h31zh42Hzh57__arithh64__ffh76__sat0h88__varmaph95__witp;2p;1p;3p;4p;7p;8p;6g006nj21Tg004Mj10Tg0052j1<Tg01SEj2ATg00VDj22Tg00Eij2=Tg00cJj1;Tg00chj1ETg00=dj17Tg00Y4j13Tg01c\j24Tg00D>j35Tg00C8j26Tg01UMj2UTg01T?j2TTg01W@j2STg01Whj3RTg00XSj2QTg00=Dj1NTg00>Dj2ITg00?@j1HTg00?^j1FTg00@Ij2:Tg00AQj2DTg00FDj49Tg01ZJj3CTg00GSj7GTg00B4j1BTg00H7j8JTg00BVj2KTg00CRj2@Tg00DXj3LTg00E7j4MTg01dYj2?Tg000Mj6OTg01LAj1PTg00Foj7>Tf1R0g00I`R1g00J?R2P2g00J_R3f0R4g00K?F>p=8g00H[R5g00PoR6/14g00N^R7#0R8#<R9%08#0R8#0#0#0R:#<R;'AR<,24'=R=P5P0%;8#E#7R8g00bN#3#3#3#3R>f2R?'414>435X3514>0R>,68%;:R:1U:0R@'T1S9;1269RA116;126<[RB[1169RCg01`ZRDAR9;0UW0116<\D^0CP0g00ah1Q69'6PAeO1PBg00OCRB#N%7B1I50%H5%F5RBP1P2P2P3PBP1P2P2P3P51:56g00I91D57R7C9,8BP5P7g01_U1:59=C5:C9,8BFGR:%B2P:GJ1KB3P4P?g00OoRBg00POR3'61@4?=5B3dAL560CMb6b8b9X251160120<'=\=^25P4f5f4O2b5b1b7b1,?0EO%P@958>eW4W3o"). Qed.
Lemma le2_lit : forall z, 0 <= z < 2^64 -> Z_to_le_bytes 2 z = le2 (wz z).
Proof.
ltac2:(KReplay.run1 (kr_t_ZGp_dkit ()) [] "h02Hah16__sat1h24__x1h31zh42Hzh57__arithh64__ffh76__sat0h88__varmaph95__witp;2p;1p;3p;4p;7p;8p;6g006nj21Tg004Mj10Tg0052j16Tg01SEj2ATg00VDj22Tg00Eij2=Tg00cJj1;Tg00chj1ETg00=dj17Tg00Y4j1<Tg01c\j23Tg00D>j34Tg00C8j25Tg01UMj2UTg01T?j2TTg01W@j2STg01Whj3RTg00XSj2QTg00=Dj1NTg00>Dj2ITg00?@j1HTg00?^j1FTg00@Ij2:Tg00AQj2DTg00FDj49Tg01ZJj3CTg00GSj7GTg00B4j1BTg00H7j8JTg00BVj2KTg00CRj2@Tg00DXj3LTg00E7j4MTg01dYj2?Tg000Mj6OTg01f?j1PTg00Foj7>Tf1R0g00I`R1g00J?R2P2g00J_R3f0R4g00K?F>p=8g00H[R5g00PoR6/14g00N^R7#0R8#6R9%08#0R8#0#0#0R:#6R;'AR<,24'=R=P5P0%;8#E#7R8g00bN#<#<R>f2R?'313>434X3513>0R>,58%;:R:1U:0R@'T1S9;1269RA116;126<[RB[1169RCg01`ZRDAR9;0UW0116<\D^0CP0g00ah1Q69'5PAeO1PBg00OCRB#N%7B1I50%H5%F5RBP1P2P2P3PBP1P2P2P3P51:56g00I91D57R7C9,8BP5P7g01_U1:59=C5:C9,8BFGR:%B2P:GJ1KB3P4P?g00OoRBg00POR3'51@4?=4B3dAL560CMb6b8b9X251160120<'=\=^25P4f5f4O2b5b1b7b1,?0EO%P@948>eW4W3o"). Qed.
Ltac fix_litstore :=
  match goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?z)) _) => rewrite (le8_lit z) by lia
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?z)) _) => rewrite (le4_lit z) by lia
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 2 ?z)) _) => rewrite (le2_lit z) by lia
  end.

Ltac zs := zstep; try (fix_litstore; mem_after_store_opt); rewrite ?sx32_wz, ?zx32_wz, ?bv_swrap32_id by lia.

Lemma bv8_small : forall v, 0 <= v < 256 -> bv_unsigned (Z_to_bv 8 v) = v.
Proof.
ltac2:(KReplay.run1 (kr_t_ZGp_dkit ()) [] "h02Hah16__sat1h24__x1h32Hvh47__arithh54__ffh66__sat0h78__varmaph85__with91vp;2p;1p;3p;4p;8p;7g006nj22Tg004Mj10Tg0052j17Tg00VDj21Tg00Eij23Tg00cJj1MTg01W@j2DTg01SEj29Tg01Whj3@Tg00XSj2?Tg00C8j2:Tg00=Dj1<Tg00=dj1;Tg00>Dj2QTg00?@j1PTg00?^j1OTg00@Ij25Tg00AQj2LTg00FDj46Tg00B4j1CTg01ZJj3BTg00H7j8ATg00BVj2ETg00CRj2FTg00D>j3GTg00DXj3HTg00E7j4ITg01\Pj1JTg01gYj1KTg01hBj3>Tg00Foj7=Tg00GSj7NTf1R0g00I`R1g00J?R2P2g00J_R3f0R4g00K?F=p=4f2R5P1P2P2P3P0P4FNp=8g00H[R6g00PoR7/24g00N^R8#0R9#0#0R:#0#0#0#0#0#7R;,14'3R<%M:R=%79R9%7:R:'D1179R>127:199:R?,17[R@[1279RAg01`ZRBA@9:0UW0127?\B^0AP0g00ah1?79':P>eO1P@g00OCR@#<%;@1Q60%P6%O6R@P1P2P2P3P61567g00I91L68R8C6,4@R1P6P8g01_UR>156;C6,4@58@%C2P6P8P>1569=B6=C6,4@98@1GA1E@3P4P5g00OoR@g00POR3':1F45=G@3dAH670CIb5b7b8X261270R7110?'3\<^26P4f5f4O2b4b1b6b1%J=,99,10,37e%K=,10,37e7>0W3W9o"). Qed.

Ltac ld8 ARR a n A idx RNG :=
  let RD := fresh "RD" in
  lazymatch type of ARR with u8arr ?segs _ _ _ =>
    pose proof (u8arr_read segs _ A (av8 a n) idx (Z_to_bv 8 (arr_get a idx)) (wa (A + idx)) ARR (av8_nth a n idx ltac:(lia)) ltac:(lia) eq_refl) as RD end;
  zs; cbv beta; rewrite (bv8_small (arr_get a idx)) by RNG; clear RD.

Ltac ld16 ARR a n A idx RNG :=
  let RD := fresh "RD" in
  lazymatch type of ARR with u8arr ?segs _ _ _ =>
    pose proof (u16arr_read segs _ A (av16 a n) idx (wz (arr_get a idx)) (wa (A + 2 * idx)) ARR (av16_nth a n idx ltac:(lia)) ltac:(lia) eq_refl) as RD end;
  zs; rewrite (zx16_small (arr_get a idx)) by RNG; clear RD.
