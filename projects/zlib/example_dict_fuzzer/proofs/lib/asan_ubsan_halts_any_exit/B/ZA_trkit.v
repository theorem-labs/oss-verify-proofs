(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow ZG_dview ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface ZA_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState FillWinModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_ZA_trkit () := "C46Stdlib5Lists4List:firstn_nilC47Corelib4Init5Logic8eq_ind_rK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes4list00C45stdpp9bitvector;definitions;bv_unsignedC45stdpp9bitvector;definitions7Z_to_bvK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z6shiftrK47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02K47Corelib4Init5Logic2eq01K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells8cells_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells:cells_sizeC56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem5wr_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells7cell_atK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell03I47Corelib4Init5Logic2eq00K47Corelib4Init9Datatypes3nat02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells8cells_wfC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells;cells_bytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells=cell_at_splitI47Corelib4Init5Logic3and00I47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells<cells_wf_appC47Corelib4Init9Datatypes3appC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells?cells_bytes_appC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le2C47Corelib5Lists7ListDef5skipnC47Corelib5Lists7ListDef6firstnK47Corelib4Init9Datatypes6option01C47Corelib4Init9Datatypes6lengthC47Corelib4Init3Nat3subc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8ZA_trkit9le2_bytesC46Stdlib5Lists4List7skipn_0C56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib5Arith8PeanoNat3Nat8sub_diagC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5CellsBcells_bytes_lengthI47Corelib4Init5Peano2le00C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega;ZifyClasses;rew_iff_revC46Stdlib5Lists4List:skipn_all2C46Stdlib5Lists4List9skipn_appC47Corelib4Init3Nat3addC56Stdlib6ZArith6BinInt1Z3addK46Stdlib9micromega=RingMicromega5Psatz02K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega7EnvRing5PExpr01K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr03C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem:length_le2C46Stdlib5Lists4List:length_appC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem@bytes_at_ov_readC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem2waC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem8bytes_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells8cell_updK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega;ZifyClasses6mkapp2C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00I47Corelib4Init9Datatypes3nat00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith4Znat5Nat2Z6inj_leC46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op203C56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addK47Corelib4Init9Datatypes3nat01K47Corelib7Numbers7BinNums1Z01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K46Stdlib9micromega:ZMicromega;ZArithProof01C47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith6BinInt1Z8max_specC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic2or00K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega5Tauto8GFormula06C46Stdlib9micromega;ZifyClasses5mkappK46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula05C56Stdlib6ZArith4Znat5Nat2Z;inj_sub_maxC46Stdlib9micromega8ZifyInst7Inj_Z_ZC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z6moduloC45stdpp9bitvector;definitions5bv_eqC45stdpp9bitvector;definitions7bv_wrapC45stdpp9bitvector;definitions@Z_to_bv_unsignedI47Corelib7Numbers7BinNums1N00c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8ZA_trkit6Z8_eqmC35stdpp7tactics<f_equal_helpC4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le1C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview3av8C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr5u8arrC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_lenC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_setC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A8ZG_dview9av8_writec99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8ZA_trkit6le1_Z8C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface3arrC56Stdlib6ZArith6BinInt1Z3oppC56Stdlib6ZArith6BinInt1Z8eqb_specC56Stdlib6ZArith6BinInt1Z3eqbI47Corelib4Init9Datatypes7reflect00C56Stdlib6ZArith6BinInt1Z8eqb_reflC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z7eqb_neqC45stdpp9bitvector;definitions9bv_signedC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A7ZG_dkit9signed_wzC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbK47Corelib4Init9Datatypes4bool02".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Lemma le2_bytes : forall v : word, le2 v = [Z_to_bv 8 (bv_unsigned v); Z_to_bv 8 (Z.shiftr (bv_unsigned v) 8)].
Proof.
ltac2:(KReplay.run1 (kr_t_ZA_trkit ()) [] "h01vp;1p;2p;3p10000p4p710p1000Op4p710p8g000mj10Tg001Rj14Tg0020j11Tg002Sj15Tg0033j2:Tg003]j22Tg004Cj19Tg004aj27Tg005Aj16Tg005aj33Tg006Aj28Tg006[#0#0#0R0#0#0#0#4R1#1%40R2#1R3#5f0,:1R1,22%90,71,22%63533533'8W0o"). Qed.

Lemma rw_cells_read_c2_b0 : forall m A cs k v a,
  rw_cells bsegs m A cs -> cell_at cs k = Some (C2 v) -> a = wa (A + Z.of_nat k) ->
  ov_read_bytes bsegs m a 1 = Some [Z_to_bv 8 (bv_unsigned v)].
Proof.
ltac2:(KReplay.run1 (kr_t_ZA_trkit ()) [] "p'0h01Hh11nh24posth32Hbh43Hwfh54__x1h64__x2h71ah81lh92Hch:2_Hh;3preh<4Hsz0h=7__arithh>4__ffh?8__varmaph@5__withA4__x3hB1bhC2cshD4cstrhE5cstr0hF1AhG1EhH3HszhI4WprehJ5cstr1hK1ehL1khM1mhN1ohO1vhP1xi001xhQ1yp&0p;1p;4p;2p;3p;5p;6p;<p;8p;9p;7p;Bg000mj1JTg001Rj1qTg0020j1cTg007@j1]Tg002Sj1^Tg007bk40HTg009>j4jTg00:[j19Tg00<:R0j12Tg00<Zj4[Tg00>2j2NTg00?Nj11Tg00@ij30j1gTg00ACj1pTg005Aj1nTg00Abj14Tg00C?j1:Tg00D_k50:Tg00FAR1j23Tg00F\R2j2OTg00G6j2|Tg00HWj36Tg00I4j2xTg00JXj6vTg00K4j1oTg00LJj3ITg00Lhj3ETg00MGj2;Tg00Mij2@Tg00NIj2aTg0033j2`Tg003]j2QTg004Cj1_Tg004ak20LTg005aj3CTg006Aj2FTg00N`k10GTg000Oj6Dm90ATg00P?k20FTg00P[k20DTg00Q;k10CTg00Q`k20BTg00SGR3j2HTg00SaR4j2BTg00T=k20?Tg00T`k30>Tg00U=l<fTg00Ubk40=Tg00VIj1\Tg00Vnj2eTg00WLk10<Tg00Wjj4dTg00XHk109Tg00Xfk108Tg00YQj2YTg00Z4j4STg00Z_k106Tg00[Ak205Tg00[ck204Tg00\Ok303Tg00\nk402Tg00]`j4bTg00^Kk401Tg00^jj4}Tg00_Hj27Tg00__R5j2ATg00`<j2UTg00`ej1{Tg00aCk207Tg00adj3zTg00bMj3hTg00c6k20;Tg00cbj2VTg00dEj1yTg00djj3ZTg00eMj1wTg00fjj3kTg00gIk80@Tg00hlj1mTg00jAj4lTg00kFj4uTg00laj3tTg00n>k70ETg00nbj8sTg00oFmB0ITf3R6f2R7f1R8f0R9';30p=L%29,A8#mp=<1`89,Q7p==f7R:g00olR;f6R<f5R=f4R>ClAC789,;630p=>P;P7P8P9Cup=Kg011GR?AC?89767p=5g012bR@?089p=8At678=0>9p=?A6?89p=WAC?89p=P1`78,Q6=C>9,;=p=r1Q78=C69p>0KAC789,;6p>0JP@P>P6P7P8P9EDp=GP@g013ARAP3P0P4g013_P=P>P6P7P8P9M<fp=iP8g014AR4g014`R3P3g015@RBP9g015`K0Ep=MPAP8g016@P9CSp=XP6P4P3P3PBP7P8P9Gsp=T1A89#mp=~P;P7P8P9Clp>00P@P@P@PAPAPAg016gP0P0P0P5g017GP=P>P6P7P8P9NB0Ip=Rg006[R5#JR4#J#JRC#J#J#J#qRD#cRE%qCRF#cRG#][%^?RHP;P=P>P6H0HP1P;P<P=P>CjP;P<P=%9>RI#2C[%]?RJ1N=>P?%16CL1<:=90E6%^GRK#]RLf9RMP>g017jRN#pROPKPGA=FD=%nGRPG>[[P9P;f8RQP:P<CjP1%4:%::9KMQP;f:R<PM%9QRR#2C[PJ1NMQP?%1:CLf;RS/<M90E:PLf=RTPQPOPKPGA=FDMPPG>[[[P9%4Mf<RU%:<7KSP;PTPU%9SRV#2C[PJ1NUSP?%1<CLf>RW/<U90E<PEf?RX/<TPLfARYP9POPKPGA=FDTPPG>X7EPWPT%1URZPZP8I0:f@RZ%1WR[=589R\50H%98R]/8XPHPZPXP[P\D?'3'3X2H,OHX;H,OHP2PH%1XR\=589R[90HY18]ZPHPYPZP\P[D?'3'3X2H,OHX;HPLfBR[1<YXPOPKPGA=FDWPPG>P9fCR\%1YRZ=589R^50H18][PHP\P[PZP^D?'3'3X2H,OHP2PHfDR2%1[R^=579RZ50H%97/8\PHP2P\P^PZD?'3'3X2HPLfFRZfER^/<\POPKPGA=FD[PPG>P9%12R]=5>9R_90HZ18I^PHPZP^P]P_D?'3'3P1fGR_%1^R]=5=8RI50H%9=/8ZPHP_PZP]PID?'3PLfJRIfIR]/<_POPKPGA=FDZPPG>P9%1_=5:690H]18R]PHPIP]fHRR#1R`A5Q`>D?'3P1%9M/8IPHfKR`PI%1]RaA5Ma=D?PLfNRafMRb/<`POPKPGA=FDIPPG>P9fLRI,8VPHPaPb%1IRVA5UVQD?PH%1b=5TMRM%49RbfSRVfRRU%:83KPJfQRQ,N7P?fPRc#1CLPLfURdfTRe/<UPOPKPGA=FDQPPG>]9]3]4XCH%4M%1a=5W<#:9KUQPJfORJ#1R<=5XS/NcP?P<CLP11W89#4%47R<%48R?'3[Rc13?b1W78#4R?[%46/3<\?1|89P8n2001000000120000000XBHX7HPc^BH^7HP9PY%1Q/PTRTP6O3%4Y%4T'3P1%4[%1U/PW#4PLfWRWfVRU/<ePOPKPGA=FDVPPG>P9%42%1d/PY#4PK%1U/P[RU,WZ#:f[RYfZRd;K9X8KP:%:ZR:%:U56GRV1xZUEvfYRU=KdVPLfXRV%:_RZ%oWRe%:\R\56GR156GRT5IGRQ9EGO,;KPKPGPFPDPVPPErRc90L9XNLPKAIGVZR?1@GZR<,aV=IG156GAEGO9,;K=0LcX8KRbPKPP%:R,@GRR,aU%oV%:2RX56GRa5IG96G99EGO,;K=0LcX8K%9_RM1aU9=IGa96GP9EGO,;K=0LcX1@RfPVPfP@PNAIG9a96GP9EGO,;K=0LcX1@PKP1PbPK1`DWRD,QFRbPGPF%_C-0LDPPH0K5CGA6G9X9EGO,;K=0LcX8KPKPGPbPPH0JRb,FLPe&0GWEDAIGN1Rc20FG1EDA6GPc9EGO,;K=0Lbe20DVV&0CVEDPMPSDGP<20B_7R_DGP?PGPVPZPM1H9UX1@1HMV%2MR?%2VRb'BPMP?1FA?RLPVPb1FAbRKEi18MVA0A?bRcP@PA%g@P0%gA%28%2950A188920?8940>XQ@XP@PMP?PLPVPbPKM<fPSH0=R0Pc%\URPg018IRD%2U'BRC%9]R]#\RF%2],BDR]g018gRa#nRf%^aRgPA1eA7RhP8&0<ACd&09ARi&08ARjPA1YA5Rkg019SRl1YA4RmCS,Mj&063R31Xkm,MjCT205jBRBP9P7g01::Rng01:ZRo'F20497=0nodB03AD8H02Rob>b?b@X5AX6AA0A981B87[^5A^6AP9f\#2%9`#2P6O3b=bEbDb<CbP<P_DGH01EDPQPGPVPZP1C}ED1~db>00YOP;PYPdPTPVPOP91@G1Rd,7<17UORU/H9X1@1@GeRY1@G\R;'717R9,HUX1@%pORQ1@GXRX,79,7R,HUX1@PM17QX,79,HUX1@17VORU17Q;RX,7MR`'H%_5Rn,AbRp%_4R4%2;Rq'ARr,A?Rs'BPUPpPVPbPKPOPn1FAnERP`PsPMP?PLPXPrPQP41FA4P;Pq1FAqEREREiP0PcPPPCPFP]1@G:R:#\%2:,BD1UAQ%{5-07A1UAO5zA1UAN5hA5hAg01;:+0;=CafPgPAPhP81eA6CdPiPj1VAD%y5,YAR5'X,MjP3PjPAPmPlPkCS,MjP31VAn9ZAk1VA4=ZA59ZAm'X,MjCTCTPBPob>b?b@X5AX6AXAA1BD7A0A781A7n1A4>,A6'B[[^5A^6A^AAP9%2R%9I#2f]#2P8P>O5b=bJbEbDb<CbP<P_DGPY%wWDGPdAkGe\DG1@GTAkGZ1DGL0@EDb3W:WIP8P9O2n2001000000121000000b4b0W9W3W4PJP=P^P2P[N90AW:WHP8P9O2n2001000000121000000W0WGP8P9O2n2001000000121000000W0X2HP8P9O2n2001000000121100000W0X;HP8P9O2n2001000000121100000bKPSP9EDW0W9W:W3W4P8P9O2n2001000000121000000W0P8P9O2n2001000000121000000W0X7EXOEXL@WCXFAWMo"). Qed.

Lemma rw_cells_read_c2_b1 : forall m A cs k v a,
  rw_cells bsegs m A cs -> cell_at cs k = Some (C2 v) -> a = wa (A + Z.of_nat k + 1) ->
  ov_read_bytes bsegs m a 1 = Some [Z_to_bv 8 (Z.shiftr (bv_unsigned v) 8)].
Proof.
ltac2:(KReplay.run1 (kr_t_ZA_trkit ()) [] "p'0h01Hh11nh24__x1h34__x2h44posth52Hbh64Hsz0h73Hwfh87__arithh94__ffh:8__varmaph;5__with<1ah=4cstrh>5cstr0h?1lh@1xi001xhA2HchB2_HhC1mhD3prehE4__p1hF4__p2hG4__x3hH1bhI2cshJ1yhK1AhL1EhM2H1hN3HszhO4WprehP5cstr1hQ1ehR1khS1ohT1vhU1zhV2z1p%0p&0p;1p;4p;2p;3p;5p;6p;<p;7p;8p;9p;Bg000mj1QTg001Rk104Tg0020j1{Tg007@j1`Tg002Sj1rTg007bk40WTg009>j4|Tg00:[j1;Tg00<:R0j11Tg00<Zj4qTg00>2j2RTg00?Nj13Tg004Cj1pTg00@ij30k106Tg00ACk102Tg005Aj1}Tg00Abj14Tg00C?j1<Tg00D_k50KTg00laj3FTg00FAR1j28Tg00F\R2j2XTg00G6k20BTg00HWj36Tg00I4k20<Tg00JXj6eTg00_Hj25Tg00__R3j22Tg01;fk10^Tg01<Dk40ZTg00U=l<nTg00T=k20VTg00T`k30UTg00Ubk400Tg00VIj1TTg00Vnj2~Tg00WLk10TTg00Wjj4iTg00XHk10RTg00Xfk10QTg00YQj2hTg00cbj2gTg00[Ak20PTg006Aj2fTg00[ck20NTg00\Ok30MTg00\nk40LTg00]`j4]Tg00hlj1dTg0033j2cTg004aj2aTg00MGj2=Tg00K4j1bTg00LJj3DTg00Lhj3LTg00Mij2ETg00NIj2STg01<gj2OTg01=Dj2\Tg01=ak20FTg01>Cj2yTg00SaR4j2HTg01>_j2wTg00`ek10ETg00aCk20DTg00`<j2^Tg00adk30CTg00bMj3uTg00c6j2tTg005aj3ITg00dEk10ATg01?9k30@Tg01?\k70?Tg00Z_k10>Tg00N`k10HTg000Oj6Pm907Tg00Q`k20;Tg00SGR5j2KTg00^Kk40:Tg00^jk409Tg00eMk108Tg00fjk301Tg00gIk80STg003]j2mTg00jAj4lTg00kFk40bTg00oFlBoTg01@@m<0aTg00djk30`Tg00Z4k405Tg00n>k70_Tg01@ek60]Tg01AIk70[Tg00nbk80\Tf3R6f2R7f1R8f0R9'=30p=V%18,27/29#dp=?1c78/a9,m6p=Af7R:g00olR;f6R<f5R=f4R>ClAI789,=630p=CP;P7P8P9H0bp=Ng011GR?AI?89767p=7g012bR@?089p=:A0789,86p=GAF678=0>9p=vA6?89p=_AI?89p=Z1278/29p=jg013ARA?089p=91fA9p=>P@P@P@PAPAPAg016gP0P0P0P3g017GP=P>P6P7P8P9MBop=WP@PAPAPAP0P0P=P>P6P7P8P9N<0ap>0YPAPAPAPAPAPAP3P9P8P7P3P6P>P=P<P:f8R3f9RBMBop>0XP@PAP9P0P8P7P6P>P=P<P:P3M<np=kg018IRC/H9p=MB0`A89p=@PAP8g019SP9H05p=UP8g014ARDg014`REPEg015@RFP9g015`K0_p=B%19,28p>0J1m78=I69p=zP;P6P7P8Cl=0>9p>0IP@P@P@PAPAPAg00P[P0P0P0P<g01AmP=P>P6P7P8P9MBop>0GP8PDPEPEPFP9J0]p=sP7PDPEPEPFP8P9K0[p=xPAP8g016@P9H05p=YP6PDPEPEPFP7P8P9L0\p=[1a78,m6=I>9,==p>0=P@P>P6P7P8P9EPp=JP@PAP5P0P4g013_P=P>P6P7P8P9M<np>03P;P7%d8P9Clp>0Og006[R4#QR0#Q#QR5#Q#Q#Q$04RG#{RH&045RI#{RJ#`[%r?RKP;P=P>P6H0WP1P;P<P=P>C|P;P<P=%;>RL#1Cq%`?RM1R=>P?%36CV%p4RN9?:=90H6%rJRO#`RPPBP>g017jRQ$02RRPOPJPIPGP=%p5R5CA%}JRSGC[[P9P;P3P:P<C|P1%4:%<:9NB3P;f:R<PB%;3RT#1CqPM1RB3P?%3:CVf;RU??BN90H:PPf=RVP3PRPOPJPIPGPBP5CAPSGC[[[P9%4Bf<RW%<<7NUP;PVPW%;URX#1CqPM1RWUP?%3<CVf>RY??WN90H<PHf?RZ??VNPPfAR[P9PRPOPJPIPGPVP5CAPSGCX<HPYPV%3WR\P\P8I0Kf@R\%3YR]=789R^50K%;8R_/:ZPKAF\Z]P^CG'8X4K,XKXDK,XKP2PK%3ZR^=789R]90K[1:_\PKAF[\^P]CG'8X4K,XKXDKPPfBR]A?[ZNPRPOPJPIPGPYP5CAPSGCP9fCR^%3[R\=789R`50K1:_]PKAF^]\P`CG'8X4K,XKP2PKfDR2%3]R`=779R\50K%;7/:^PKAF2^`P\CG'8X4KPPfFR\fER`??^NPRPOPJPIPGP]P5CAPSGCP9%32R^=7>9R_90K\1:L`PKAF\`^P_CG'8P1fGR_%3`R^=7=8RL50K%;=/:\PKAF_\^PLCGPPfJRLfIR^??_NPRPOPJPIPGP\P5CAPSGCP9%3_=7:690K^1:T^PKfHRT#3Ra9FL^A73a>CGP1%;B/:LPKfKRaPL%3^RbA7Bb=DvPPfNRbfMRc??aNPRPOPJPIPGPLP5CAPSGCP9fLRa,:XPKPbPc%3aRXA7WX3DvPK%3c=7VBRB%49RXfSR3fRRd%<83NPMfQRe,R7P?fPRf#3CVPPfURgfTRh??dNPRPOPJPIPGPeP5CAPSGC]A]5]7XIK%4B%3b=7Y<#<9NdePMfOS00#3RM=7ZU/RfP?PMCVP11_89#4%47RM%48R?'8[Rf18?X1_78#4R?[%46/8M\?20B89P8n2001000000120000000XHKX<KPf^HK^<KP9P[%3e/ZVRVP6O3%4[%4V'8P1%4]%3d/ZY#4PPfWfVRY??hNPRPOPJPIPGP3P5CAPSGCP9%42%3g/Z[#4PO%3Y/Z]RY,_\#<f[R[fZRg;N9X?OP:%<\R:%<Y56JR320<\YEefYRY=Ng3fXR3/5RR\#1Rh,2gRd%13R1=jgNRV'9Re121NRf,2gR?/9VPAPA&06ARMP9X@ARXPM1989$0^XJAX@APdP?PXPXPXPAPAg01BT1289H0Z#>XCAX1APgPg%>gPhPfPXPX%19RX#>X@@P\PfP3P1%>1RfPRPN%>NR\EWJ0YN:0XPVPV%>VM<n%;_RV/:3%1VRh/91R?&06@RdPM%18/9X1:8920V8940UXJ@X@@RXPVPh%>hP3P1PfM9kPUH00P?%TY%1YR?#M%;^Rf#T%1f#Mg018gRf#}R1%rfRhPA1~A7S01P8&0TAS02CiS03&0RARV&0QARZ1hA4R<1hA0Rb1gANRB'@S04'@1@<b/@B'U'B20PZFRiP9P7g01::Rjg01:ZRk'f20N97=0jkdB0MAC8H0LRkb9b:b;X2AX3A128NRj,29Aj98N'9^2A^3AP9f\Rl#1Rmf^S05O2b8b>b=b6C]PePA15YRRe-0J[S06PPf]Rn%d9PRPJPI1cGYS07/a5PSCzS08,=ORoI0IXUAPP%<TRp%b3Rq%<2Rr56JRs56JRt9DJeS099LJR,=OA0P9oXSPPOADJepS0:1EJpRu,Se=DJs56JALJR9,=O=0PoX?OPOPS15gRRv%<^,EJR^'S%bYS0;%<`S0<56JRw5DJ96J99LJR,=O=0PoX?O%;TRx1Sv9=DJw96JS9LJR,=O=0PoX1@RyPYPy1SeYRy,:RS0=12?NRz/O?,\CR{,9NPdPMPXPRPNP\PyP{1O89,\CXCAX1APePzPYP?%>?R{PRPNP\EWS0>PYP?P{K0GM9k1:xY%1xRy/9?R|PdPMPXPxPy%>yRXPYP?P{M9kPWH00R{P|%TgRM%1g#MRd%;LRL#TR}%1L#MRL12mN/OmRm-0FC1yCm1\CmR~/9m'81HmCPAP~PCCG'w%1nRn/2N/On,\CPAp-0R~&0E4-0DA1^AR60CA1^AQ5uARQg01;:Rm't=If1PhPAQ02P8Q01CiPVPZPZPDPEPEPF1sZ>&0A4,hAR4/@B>0@A4RF,U<,BZ5xZ1gACRD,YF,BZ1sZ=5xZK0?&0>ERE1UB<,BZC[PiPkb9b:b;X2AX3AXE~WF1Oj8Rj,99,871HjC/86'w19N8[^2A^3A^E~^F~P9A0A8Cf_#1R~/2N/O~,yCP~P8P7O5b8bVbMb>b=b6C]Q0=P@PR%bg=6J:9DJ996JS9LJR,=OPOPJPI1cGgP5PSJ0=R550PX1@POPJPIQ07Q08CzA6J9:9DJR9LJR,=O=0P5X?O1fPoQ0;&0HYEPADJRw96JS9LJR,=O=0Poe1SvgP9Eeb0PxPWDJPu20;T6RTDJQ0:PJPePpPx1K9vX1@1Kxe1HyzPxPyPXPePzQ0>J03P{P|PMPdP}PLP1PhQ03PVPZ1U<b,BZPEQ04,Y<,BZC[PiPkb9b:b;X2AX3A1998127NRW,H8[^2A^3AP9Pn%;a#1P6O3b8b>b=b6C]PuPTDJH0:EPQ09PJPePpPsH09EPQ06>0OlRP;PlP[PtPePRP81EJsRl,5u15vRRv/K9X1@1EJqR;1EJrRa'515^9,KvX1@&02RRnQ0<,EJRg,59,5^,KvX1@Px15ng,59,KvX1@15eRRv15naRg,5xRo'K12zNRP%p0R0%1aRO'2RS,2yRw'HPvPPPePzQ0>PRPNP\EWPoPwPxPyPXPgPSPnP0%>0PaPO%>OEWEWJ03P{P|PMPdP}PL%<_,EJR_#T%1_#M1^An=uAQ/tm=If1PhPAQ01P81~A6CiPVPZ1YD4,BZPEPZ1Ub<,BZPE1@<B/@B1gA0/@4,@b'Y,BZC[C[PiPkb9b:b;X2AX3AXGA%M7197812WN120>,26'H[[^2A^3A^GAP9%1^%;c#1Q05#1P8P>O5b8bPb>b=b6C]PuPTDJP;&083DJPlB01JqrDJ1EJtB01JpsDJL0SEPAj[?NP9Eeb0b5WBWOP8P9O2n2001000000121000000b7b0WAW5W7Q00P=P`P2P]N907WBWNP8P9O2n2001000000121000000W0WLP8P9O2n2001000000121000000W0X4KP8P9O2n2001000000121100000W0XDKP8P9O2n2001000000121100000bQPUP9EPW0WAWBW5W7P8P9O2n2001000000121000000W0P8P9O2n2001000000121000000W0X<HXTHXR@WIXKAWCo"). Qed.

Ltac rd_c2 H kn b :=
  lazymatch type of H with
  | rw_cells ?segs ?m ?A ?cs =>
      let c := eval cbv beta iota zeta delta [cell_at csize Nat.eqb Nat.ltb Nat.leb Nat.sub Nat.add] in (cell_at cs kn) in
      lazymatch c with
      | Some (C2 ?v) =>
          let k := eval vm_compute in (Z.of_nat kn) in
          let RD := fresh "RD" in
          lazymatch b with
          | 0 => pose proof (rw_cells_read_c2_b0 m A cs kn v (wa (A + k)) H ltac:(cells_cbv; reflexivity) ltac:(reflexivity)) as RD
          | 1 => pose proof (rw_cells_read_c2_b1 m A cs kn v (wa (A + k + 1)) H ltac:(cells_cbv; reflexivity) ltac:(reflexivity)) as RD
          end
      end
  end.

Lemma Z8_eqm : forall x y, x mod 2^8 = y mod 2^8 -> Z_to_bv 8 x = Z_to_bv 8 y.
Proof.
ltac2:(KReplay.run1 (kr_t_ZA_trkit ()) [] "h02b1h12b2h21nh31zh41Hh52H0h61xh71yp;1p;2p;3p;6g000mj14Tg004Cj1:Tg01C8j2=Tg01CUj26Tg0020j12Tg00@ij33Tg0033j20Tg01D5j3<Tg001Rj1;Tg003]j28Tg01DYj25Tg01E?j27Tg000Oj69Tg013AR0f1R1f0R233p=1g006[#4R3#:%43#4R3#:'=R4,611624'1g01EnR4%22R5%21R6g00FAf2R7#2?312f3R8/071081'1R9[10711072'1%28?371[R:f4R;#2?387\9A<712P2n2001000000120000000W1W0W2P:^16^05^24P2%;3R31838R41837R5P01538R61034R4,12X30P01537R:153;/12X30P1116:e10351737E9P41738E9O4b5W4X70X60o"). Qed.

Lemma le1_Z8 : forall (w : word) v, bv_unsigned w mod 2^8 = v mod 2^8 -> le1 w = [Z_to_bv 8 v].
Proof.
ltac2:(KReplay.run1 (kr_t_ZA_trkit ()) [] "h01Hh11vh21wp;1p;2p;3p;8g000mj10Tg001Rj1:Tg0020j13Tg0033j28Tg004Cj15Tg01C8j2BTg01CUj24Tg00@ij31Tg002Sj1=Tg003]j26Tg005aj22j1;j3?Tg005Aj1<Tg006Aj29Tg01FLj3CTg01Ghj87Tg00ACj1ATg01HEj2@Tg01IBj1>Tg006[#0R0#0#0R1#0#0#0#:R2#3g013AR3f1R4,82%50%51'BR0'4f0R5/40513%:1R1#3R3#=R0P0f2R6,82R2,61R7,231614R1,23%<3R8P8P3P0\0R9%;3R:P:P7P1P9\3/9:AC245G71908G7g017j#A/@2A?318R8510e%>6=108eW0W1W2o"). Qed.

Lemma av8_write_le1 : forall m A a n i (w : word) v,
  u8arr bsegs m A (av8 a n) -> 0 <= i < n -> n <= arr_len a -> bv_unsigned w mod 2^8 = v mod 2^8 ->
  u8arr bsegs (write_to_mem m (wa (A + i)) (le1 w)) A (av8 (arr_set a i v) n).
Proof.
ltac2:(KReplay.run1 (kr_t_ZA_trkit ()) [] "h01Ah13ARRh21Eh32Hih42Hnh51ah61ih71lh81mh91nh:1vh;1wp;1p;2p;4p;3p;<p;6g000mj10Tg001Rj11Tg0020j13Tg007@j19Tg01JXj26Tg01L0j42Tg00Saj25Tg01>Cj2>Tg00FAj2<Tg01MHj2;Tg0033j28Tg004Cj14Tg01C8j2:Tg01CUj27Tg00@ij3KTg002Sj1JTg003]j2ITg005Aj1HTg005aj3BTg00__j2?Tg00hlj1@Tg01Ncj3ATg01Ogj4=Tg006Aj2CTg01QBl<DTg01IBj1ETg01Raj3FTg000Oj6GTg006[#0R0#0#0R1#0#0#0#1R2#3R3%11R4#3R5#9[g013AR6g01T=g00olR7f6R8f5R9f4R:f3R;'6C2g018I/5;1>;:'<1;68,59182:%40%41':R1'717;15K6%J5R11I4:R4%H55B5P7f;f:R0f7R2'?#@f0R<3AP0P6f9R=P2P9C=f8R>'6C2X71P7P0P=P>P2P8P4P:P;f2f11C54M<D%E9AF9:<EGW2W4W3W1X:6X;3X66X96W5W0W8o"). Qed.

Ltac pb_store ARR a n A idx v RNG :=
  let SOK := fresh "SOK" in
  pose proof (u8arr_store_ok bsegs _ A (av8 a n) idx (wa (A + idx)) ARR ltac:(lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le1 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av8_write_le1 m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(RNG)) as ARR';
      replace (A + idx) with E in ARR' by lia;
      let LN := fresh "LPB" in pose proof (av8_zlength (arr_set a idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNP" in pose proof (arr_len_set a idx v) as LA;
      clear ARR; store_done; rename ARR' into ARR
  end.

Ltac ct_store_fc ARR fc dl n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok bsegs _ A (avct fc dl n) (2 * idx) (wa (A + 2 * (2 * idx))) ARR ltac:(rewrite avct_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (avct_write_fc bsegs m0 A fc dl n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      unfold u16arr in ARR';
      replace (A + 2 * (2 * idx)) with E in ARR' by lia;
      let LN := fresh "LCT" in pose proof (avct_zlength (arr_set fc idx v) dl n ltac:(lia)) as LN;
      let LA := fresh "LNA" in pose proof (arr_len_set fc idx v) as LA;
      clear ARR; store_done; rename ARR' into ARR
  end.
Ltac ct_store_dl ARR fc dl n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok bsegs _ A (avct fc dl n) (2 * idx + 1) (wa (A + 2 * (2 * idx + 1))) ARR ltac:(rewrite avct_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (avct_write_dl bsegs m0 A fc dl n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      unfold u16arr in ARR';
      replace (A + 2 * (2 * idx + 1)) with E in ARR' by lia;
      let LN := fresh "LCT" in pose proof (avct_zlength fc (arr_set dl idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNA" in pose proof (arr_len_set dl idx v) as LA;
      clear ARR; store_done; rename ARR' into ARR
  end.

Ltac close_lens_with LENS U :=
  let l1 := fresh in let l2 := fresh in let l3 := fresh in let l4 := fresh in let l5 := fresh in let l6 := fresh in let l7 := fresh in
  let l8 := fresh in let l9 := fresh in let l10 := fresh in let l11 := fresh in let l12 := fresh in let l13 := fresh in
  destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13];
  constructor; U; dsred; rewrite ?arr_len_blit, ?arr_len_set, ?arr_len_fill; assumption.

Fixpoint c2s (ws : list word) : list cell := match ws with [] => [] | w :: r => C2 w :: c2s r end.

Definition ctw_z (fc dl : arr) (n : Z) (k : Z) : word := if Z.even k && (k / 2 <? n) then wz 0 else ctw fc dl k.

Ltac mv_group LEM H MUx :=
  lazymatch type of MUx with
  | munch ?W ?ma ?mb => apply (LEM _ ma mb _ _ W) in H; [ | exact MUx | cbn [disjoint_from]; slia ]
  end.

Ltac fix_lit_store :=
  try (lazymatch goal with
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?z)) _) =>
           change (Z_to_le_bytes 8 z) with (le8 (Z_to_bv 64 z)); mem_after_store
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?z)) _) =>
           change (Z_to_le_bytes 4 z) with (le4 (Z_to_bv 64 z)); mem_after_store
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 1 ?z)) _) =>
           change (Z_to_le_bytes 1 z) with [Z_to_bv 8 z]; mem_after_store
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (Z_to_bv 64 ?z))) _) =>
           change (le1 (Z_to_bv 64 z)) with [Z_to_bv 8 z]; mem_after_store
       end).

Ltac br_norm := unfold bv_eqb, bv_ltu, bv_lts, bv_leu; rewrite ?signed_wz, ?unsigned_lit by lia.
Ltac br_solve := br_norm; solve_cond_rec.
Ltac br_true :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with true; [cbv iota| symmetry; br_solve]
  end.
Ltac br_false :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false; [cbv iota| symmetry; br_solve]
  end.
Ltac bool2prop K :=
  repeat first [ rewrite Bool.negb_true_iff in K | rewrite Bool.negb_false_iff in K ];
  first [ apply Z.ltb_lt in K | apply Z.ltb_ge in K | apply Z.leb_le in K | apply Z.leb_gt in K | apply Z.eqb_eq in K | apply Z.eqb_neq in K ].
Ltac br_cases K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K; unfold bv_eqb, bv_ltu, bv_lts, bv_leu in K; rewrite ?signed_wz, ?unsigned_lit in K by lia; bool2prop K
  end.

Ltac shl_norm :=
  rewrite ?Z.shiftl_mul_pow2 by lia;
  change (2 ^ 1) with 2; change (2 ^ 2) with 4; change (2 ^ 3) with 8.

Ltac strip32 :=
  repeat match goal with
  | |- context [bv_swrap 32 ?z] => rewrite (ZG_dkit.bv_swrap32_id z) by lia
  | |- context [sx32 (Z_to_bv 64 ?v)] => rewrite (ZG_dkit.sx32_wz v) by lia
  | |- context [zx32 (Z_to_bv 64 ?v)] => rewrite (ZG_dkit.zx32_wz v) by lia
  end.
Ltac zs2 := zstep; strip32.

Ltac zsb := zstep; cbv beta.

Ltac reg_as e e' := replace (Z_to_bv 64 e) with (Z_to_bv 64 e') in * by (f_equal; lia).

Lemma bv_eqb_wz : forall a b, - 2^63 <= a < 2^63 -> - 2^63 <= b < 2^63 -> bv_eqb (Z_to_bv 64 a) (Z_to_bv 64 b) = (a =? b).
Proof.
ltac2:(KReplay.run1 (kr_t_ZA_trkit ()) [] "p'0h02Hah11ah21bi001bh31Eh41Hh52b1h62b2h71ni011nh81xh91yh:2Hbh;2NEh<2b0h=1ei021eh>1ri031rp;1p;2p;3p;7p;6g000mj16Tg004Cj1@Tg00dEj17Tg01C8j2CTg01UTj1LTg00Saj2=Tg01>Cj2;Tg00FAR0j2<Tg01V1j2ETg01VSj24Tg01W0R1j2BTg001Rj1ATg003]j21Tg0033j23Tg00@ij32Tg01WSj1KTg000Oj7Jj6FTg01X5j18Tg01XNj2ITg0020j15Tg01D5j3HTg01Xoj29Tg006Aj2GTg01YWj2?Tg00JXj6>Tg01[5j3DTg013AR2f1R3f0R432p=0g01::R5g01[b724p=:g006[R6#6R7#@%76#7#7#7#7#@'CR6#LR8/=31;36'<R9f3R:f2R;'E10:;14:;R<'Bf4R=/4:P5P1f5R1/0=%67#6#6#6#6#AR7f7R>,17'3R?f6R@,17,37'4=253P310@1RAP2P@1=841;46'<1173,37f8RB,17,37RC'4g01:Z525]0X121=8@1;@6'<%K?W0P>P4P1FJW=P4O1%8AP01434#:10;3#8RA[1034#814;3#:[R1%:<\A1I34P4n2001000000120000000X92X82P1^92^82P4PCP?10C?RCP;g01EnR?%54R1%53RAP0%5;?23413:;13:3'0R0[13;313;4'0%5:?2;3[R>%5=?2:;\0AH;34P4n2001000000120000000W6W5W7P>^6A^51^7?P4P7f:R?,17R1f9RA,17R>P3O4%57R3?21>P2f;R>,17R0,97R=104>X12P21971R@f<,17,97/04X22P3P11974/0=X231G2@P0P4EFP?1??BE>P>1?>AE>b3b4O1W3%8CeO3b4W;P4O1n10210010300021010211101b<b>117:117;5D7=25<eX:9W0X22X12o"). Qed.

Ltac br_cases_s K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K; rewrite ?bv_eqb_wz in K by lia; bool2prop K
  end.

Tactic Notation "callx" uconstr(SPEC) "drop" ne_hyp_list(HS) :=
  lazymatch goal with
  | |- evt ?segs _ (MS _ _ _ _ _ ?m _) => eapply evt_cut; [ eapply SPEC | clear HS; post_call segs m ]
  end.

Definition shz_or (RT : rt_sig) (Σ : rts RT) (p n : Z) : Prop :=
  forall (m : mem) (E : Z) (a : word), ART RT Σ m -> p <= E < p + n -> a = wz (Z.shiftr E 3 + SHB) ->
  ov_read_bytes bsegs m a 1 = Some [Z_to_bv 8 0].

Section ShzOr.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

End ShzOr.

Ltac solve_load_shzo :=
  first
  [ solve_load_shz
  | match goal with
    | |- context [ov_read_bytes bsegs ?m (Z_to_bv 64 (Z.shiftr ?E 3 + SHB)) 1] =>
        match goal with
        | OR : shz_or ?RT ?Σ ?T ?n, AM : forall m', munch ?W ?m0 m' -> wmono bsegs ?m0 m' -> ART ?RT ?Σ m', MU : munch ?W ?m0 m, WM : wmono bsegs ?m0 m |- _ =>
            rewrite (OR m E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) (AM m MU WM) ltac:(lia) eq_refl)
        | OR : shz_or ?RT ?Σ ?T ?n, HA : ART ?RT ?Σ m |- _ =>
            rewrite (OR m E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) HA ltac:(lia) eq_refl)
        end; fold_lit_load; load_post
    end ].
