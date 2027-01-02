                                                  

(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Canon Stdio.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_iface D_defs D_kit D_libiface D_clx D_rlkit D_cost.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_D_loopdefs () := "c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B:D_loopdefs6cap_okK47Corelib4Init9Datatypes3nat02I47Corelib4Init5Peano2le00K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z3mulI47Corelib4Init5Logic2eq00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums8positive01K47Corelib4Init5Logic2eq01C46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega7Formula01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z2ltK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega:ZMicromega;ZArithProof03K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr05C56Stdlib6ZArith6BinInt1Z=pow_le_mono_rK47Corelib4Init5Logic3and01C47Corelib4Init5Logic8eq_ind_rC46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08I47Corelib4Init9Datatypes3nat00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith4Znat5Nat2Z6inj_leK47Corelib7Numbers7BinNums1Z01C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op203I47Corelib4Init5Logic2ex00K47Corelib4Init9Datatypes3nat01K47Corelib7Numbers7BinNums8positive03I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00K46Stdlib9micromega:ZMicromega;ZArithProof01C56Stdlib5Arith8PeanoNat3Nat6eq_decC47Corelib4Init5Logic3notI47Corelib4Init6Specif7sumbool00K46Stdlib9micromega5Tauto8GFormula03C46Stdlib9micromega;ZifyClasses;rew_iff_revC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC46Stdlib9micromega;ZifyClasses9not_morphK46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega7EnvRing5PExpr03C56Stdlib6ZArith6BinInt1Z4succC56Stdlib6ZArith6BinInt1Z:pow_succ_rC56Stdlib6ZArith4Znat5Nat2Z8inj_succK47Corelib4Init5Logic2ex01C46Stdlib9micromega;ZifyClasses5mkappK46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface3rtsK47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B:D_loopdefs4DCTXC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs7MAINCTXC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs6path_bC45stdpp9bitvector;definitions7Z_to_bvC47Corelib4Init9Datatypes3appC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem8bytes_atC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface6rt_sp0C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface3ARTC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B5D_kit8agree_onC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs8argv_repC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs:main_frameC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B7D_rlkit=MAINCTX_agreeK46Stdlib9micromega7EnvRing5PExpr04C47Corelib4Init3Nat3addC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib5Lists4List:length_appC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B7D_rlkit:path_agreeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3stkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6D_defs3CLXC56Stdlib6ZArith6BinInt1Z6moduloC46Stdlib9micromega;ZifyClasses6mkapp2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9STACK_WINC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Stdio;stdout_initC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface:USTACK_TOPC46Stdlib9micromega8ZifyInst7Inj_Z_ZC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B7D_rlkit@MAINCTX_agree_nw".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition cap_ok (cap : Z) : Prop := exists k : nat, (k <= 10)%nat /\ cap = 65536 * 2 ^ Z.of_nat k.

Lemma cap_ok_range : forall cap, cap_ok cap -> 65536 <= cap <= 67108864.
Proof.
ltac2:(KReplay.run1 (kr_t_D_loopdefs ()) [] "p'0h04__x1h11Hh23Hk0h37__arithh44__ffh58__varmaph65__with74cstrh86__sat1h94__x2h:2Hah;6__sat0h<3caph=1kh>2Hki001xp;1p;2p;3p;4p;5p;6p;<p;7p;8g0000j1eTg001Oj12Tg001nR0j2?Tg002Hj13Tg002mj1@Tg003KR1j11Tg003kj26Tg004Hj2>Tg004ej3:Tg005?R2j2;Tg005ZR3j20Tg0066j1dTg006[j2<Tg0075j4GTg007\j1ITg008Aj1ZTg008aj1YTg009Aj1XTg009_j1WTg00:=j1VTg00:hj28Tg00;Kj4BTg00<6j2UTg00<Xj2RTg00=Dj3QTg00=cj4PTg00>Uj2=Tg00?1j2DTg00?Oj2ETg00@2j1OTg00@Tj4Nj2STg00A<j3TTg00A`j2cTg00BAj2CTg00Bjj3MTg00CSj2KTg00D?j2FTg00Dkj3HTg00EKj4bTg00Eij3aTg00FLj5_Tg00G3j4]Tg00GNj6\Tg00Gll<^Tg00HQj7[Tg00I5j8`Tf0R4#3#3#3#3p=A%34#3p=Lg00IYR5g00J8R6P0P1P3g00JVf5R3f4R1f3R0f2R7f1R8P4M<^p=Jg00K8R9/04p=4P8g00KVR:g00L5R;P;g00LUR<P4g00M5F[p=5P6P8g00MUP4CBp=9P0P:P;P;P<P7P8P4G`p=7%e4g00N<P5g00NVR:#2#2R=#2R>#2#2#2#2#2#2#2R?,?4R@g00O5RA#3RB#3#A#ARC#L#ARD#@RE%@BRF%14'6'>RG9:67';X=510E7%LD#A#A#@RD,07';P4A:61G,;@P21?8?%18,6F,>E9:63f6R2,0E102D';P41?0?f8R0%11,6F,>E5:6P6%13R@,6FRG,>ERH10E4104D';X<610EH10HDPFP@1?3?%dB#3#@RH,0@RIP3P@1<6@P?PH1<6HR3EJP8CGRJPI%I2RK%12RL#4RMg00OZRN#ZRO%YNRP%X6RQ%W6RR%V6RSP61869RTg00PFRU186FCB'51US<R<P4P7g00PmRVg00QMRW'<1R47=:VWdAQ698CPRWb4b5b61=9FRVP4b3b7b2RXPJPIPKPMPOPP1D68RYPRPS1E6ARA,9T,5SRZ%O;R;PZC7P<PWb4b5b6X06%44%48RZ[^06P4%10R0P8O2b3b7b2CN1=9G1?2?10LHR[P2PL1<6LP?PHP3EJP7CGR3P[f7R?#IRL%1?#4R?1SF0R\f9R]#1#4f:#1R^,6F,=9[\VR_%4FR`g00QmRaf;#1Rb=TF8UW:Rc16FbRb#4\a^:`R`P8g00RI1c9F'<PVeO1RV%4^1=9b[Rb1C6:R:1C6>9M6:g00RoR>'K'F=HNOPPP61D67P8PQCbRQPRPSPS1E6B,9T,5SRBP;P6PTPUPACB,5SC7P;PSPBP;186ERUAa6UARU'9,5SC7C7P<PWb4b5b6X06X961=98\Z%471>E7R9,0E[[^06^96P4f<#1RE16FERTP8P1O4b3b8b;b8b7b2b1PFP@PHPXPJPIPKPMPOPPPYPRPS186H,9A,5SRYP;PYC7P<PWb4b5b6X06104H108H[^06P4P0P7O2b3b7b2D_16FH,0GP3P[PLP?P\P_PcP`PVPb1C6=9M6:/K>,F:=HNOPPPQPRPSPBP;PS%@CRC,86,9A,5SP;186D,9U,5SC7C7P<PWb4b5b6X06X96108C109D[\Z^06^96P4PEPTP1P2O4b3b8b;b8b7b2b1C]P]P4E\W1W>P8P4O2n2001000000121000000W1X=5P8P4O2n2001000000121100000W1X<6o"). Qed.

Lemma cap_ok_double : forall cap, cap_ok cap -> cap < 67108864 -> cap_ok (2 * cap).
Proof.
ltac2:(KReplay.run1 (kr_t_D_loopdefs ()) [] "p'0h06__sat1h14__x1h22Hah33Hk0h47__arithh54__ffh68__varmaph75__with81kh91Hh:2Hkh;3Hlth<6__sat0h=4cstrh>1Eh?4__p1h@3caphA1xi001xhB1zhC2E0hD1si011shE1yi021ei031np;1p;2p;3p;4p;6p;8p;<p;7g0000j1HTg001nR0j24Tg002Hj16Tg002mj1:Tg003KR1j10Tg005?R2j2JTg00>Uj22Tg004Hj21Tg001OR3j1=Tg003kj27Tg00S[j2qTg004ej3<j1TTg00T>j1CTg00TWR4j2iTg0066j1NTg005ZR5j28Tg006[j2;Tg0075j4GTg008Aj1`Tg008aj1_Tg009Aj1^Tg009_j1]Tg00:=j1\Tg00Eij3@Tg00;Kj4FTg00@2j1[Tg00U7j6ZTg00<6j2YTg00<Xj2XTg00=Dj3WTg00=cj4VTg00U[j4UTg00GNj8tj6ITg00VFj2LTg00Vcj2rTg00WFj3pTg00Gll<STg00Wcj3oTg007\j1RTg00@Tj2QTg00A<j3PTg00A`j2kTg00?1j2jTg00?Oj2hTg00XLj6gTg00Y0j3fTg00YSj1eTg00:hj2OTg00Z1j3dTg00ZUR6j1lTg00G3j4cTg00[9j4mTg00HQj7nTg00I5j8bTg00[Sl<aTf0R7#=#=p=A%67#6#6#6p=D%67#6p=Mf2R8f1R9/77'1p=9g00J8R:?<97p=3g00IYR;P:P0P1P5g00JVf5R5f4R0f3R<P8P9P7M<Sp=B1O:7p=?P9g00KVR=g00L5R>P>g00LUR?P7g00M5Fnp=>P<P=P>P>P?P8P9P7Gbp=EP;P;P:P:P3P1P1P<P6P8P9P7M<ap=sg00K8R6/87p=5P:P9g00MUP7CFp=K%H7g00N<P;g00NV#A#A#A#A#AR3,47R@g00O5RA#6RB#6#D#DRC#M#DRD#:RE%:BRF%07RG39RH,38'JX8;%MD#D#D#:RD,2811F<#H[P7130H,J@P21493%09R299EFRI,35f6RJ/2Df7RK,1F#H[P714<3f8RL%0099EF'3P:%0599EFRM127D11F9#H[X@:12MDP;%0KRM99EF,1FRN/3H,J@X8;%=JRH14H3%0JRO,7FRP,1E,1F%0HRH99EF'31qJ3A<;J3RQ%CQ'iP4A<;K3R4%C4%=L/43P7A<;L3R4P;P312ID%=8/43];^:@X8;1433R@%0399EF/2D%=3RI/43%NBRB#N#:RQ%6B#:RB'8RRPIPQ1;:QP3PB1;:BRQEBP@18BBR@P3PBPQP3PBPQEBP9CGP@p-0R@g00OZRI#`RS%_IRI%^:%]:RT%\:RUP:%?ERV%:CRC#?5@:g00PF%?DCF,>U%[>RWPUP=P>P>P?P8EZCE1YU?RXP7P8g00PmRYg00QMRZ';1X78=<YZdAW:69CVRZb5b6b7W?11EC/2DP9[^?@P7PRP8O2b4b3CUW;W:f9RRP7P5P<GtW>P7O1%C4%=RR4/43%0RR<%:AR@'LRD/8BP4PD1L7@XA:PRP<1;:<RDCsP3PBPQEBA<;R3R4#C13<BRC#CRYP;P:%T;P1%T:132GA<;971r973pXE;XA;PRP<PDP3PBPQM<S9o4CP7CGPYf:RY/43%0YRC/8BR4PYPC1;:CP3PBPQEBPJCGP4f;R4#R%04R4#5f<#0RY,QF126FRDf=#0#5f>#0R2,7F,26[[%5FRGg00QmR1f?#0R[=PF9UW217F[R[#5\1^2GP9g00RI1k6F';PDeO1R\%52126[[PSPI1j:9R[PTPU1h:ARA%?BR2'K,>UPWPUPUP=P>P>P?P:PAg00\8R?P2CF,>UEgPW%?@9f:A/K2,>UCECEPXPZb5b6b7X1:187B139Bg00\_[1L8@/8B[[^1:P7f@#0P5PJO3b4b0b<b0b=b3bCCUW>P7O1n200110100021110211103bDP:%eOR5A9EF7,3NXB:P:11FP11E7RP,3NXB:14J318OBRNPJPO1;:OP3PBPQEBP8CGR8PN%RKRK%5MRM%0L,QFRL%5<17FC,26[\DRDAPF49V1X2GR<17F4R4#5\1^2GRGP\%5C1264[R4PSPIP[PTP:%?FRCA@:VA5@:P?A@:CA9@:VCF,>UPXPZb5b6b7X1:11FP11F7,1E'3^1:P717FYO1b4b0b<b0b=b317F5P8PNPKPMPLPDP<PGP\P4PSPIP[PTPU1O:6/KA,>URUPWPUCEPXPZb5b6b7X1:%57%59[^1:P7PYP0O2b4b0b<b0b=b39dFOEIPH%lJEICcCmW;PRP7EIW9W:P9P7O2n2001000000121000000W9X8;P9P7O2n2001000000121100000W9X@:o"). Qed.

Section LoopDefs.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable XENV : mem -> Prop.
Variable LIB : mem -> Prop.
Variable argvb : list (list byte).
Variable fs : Fs.
Variable data : list byte.

Definition FD (len : Z) : list (word * FdEntry) := fd_insert fds0 (Z_to_bv 64 3) (FdFile (path_b argvb) (Z_to_bv 64 len)).

Definition LOOPS (Σ : rts RT) (usp buf cap : Z) : Prop :=
  rt_live RT Σ = [(buf, cap)] /\ rt_frames RT Σ = [] /\ CREDIT_DRV - loop_cost cap <= rt_credit RT Σ /\ usp <= rt_sp0 RT Σ.

Definition DCTX (Σ : rts RT) (usp ap path : Z) (c0 c1 c2 c3 c4 c5 c6 c7 : word) (m : mem) : Prop :=
  MAINCTX RT OUT_rep ERR_rep XENV LIB argvb Σ stdout_init usp ap c0 c1 c2 c3 c4 c5 c6 c7 m
  /\ bytes_at bsegs m path (path_b argvb ++ [Z_to_bv 8 0]) /\ ap < path
  /\ path + Z.of_nat (length (path_b argvb)) + 1 <= USTACK_TOP - 10 /\ 0x7fff80000000 <= rt_sp0 RT Σ.

Definition RL (len cap : Z) (c : config) : Prop :=
  exists (Σ : rts RT) (usp ap path buf : Z) (gp t0 t1 t2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (c0 c1 c2 c3 c4 c5 c6 c7 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    ASTA RT Σ (PMfd (FD len) fs)
      (eq (entry_st (Z_to_bv 64 0x8492c) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 buf)
             (Z_to_bv 64 3) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 (Z.min (cap - len) 65536)) a3 a4 a5 a6 a7
             (Z_to_bv 64 path) (Z_to_bv 64 len) (Z_to_bv 64 3) (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) s7 s8 s9 s10 s11
             t3 t4 t5 t6 F fc e_read m)) c
    /\ DCTX Σ usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m /\ LOOPS Σ usp buf cap
    /\ bytes_at bsegs m buf (firstn (Z.to_nat len) data)
    /\ 0 <= len < cap /\ len <= Z.of_nat (length data) /\ cap_ok cap.

Definition RMEM (len cap : Z) (c : config) : Prop :=
  exists (Σ : rts RT) (usp ap path buf n : Z) (gp t0 t1 t2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (c0 c1 c2 c3 c4 c5 c6 c7 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    ASTA RT Σ (PMfd (FD (len + n)) fs)
      (eq (entry_st (Z_to_bv 64 0x848c4) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 buf)
             (Z_to_bv 64 (buf + len)) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 n) a3 a4 a5 a6 a7
             (Z_to_bv 64 path) (Z_to_bv 64 len) (Z_to_bv 64 3) (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 n)
             s8 s9 s10 s11 t3 t4 t5 t6 F fc e_memcpy m)) c
    /\ DCTX Σ usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m /\ LOOPS Σ usp buf cap
    /\ bytes_at bsegs m buf (firstn (Z.to_nat len) data)
    /\ bytes_at bsegs m g_read_stage (firstn (Z.to_nat n) (skipn (Z.to_nat len) data))
    /\ 0 < n <= 65536 /\ 0 <= len /\ len + n <= cap /\ len + n <= Z.of_nat (length data) /\ cap_ok cap.

Definition RGROW (len cap : Z) (c : config) : Prop :=
  exists (Σ : rts RT) (usp ap path buf : Z) (gp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (c0 c1 c2 c3 c4 c5 c6 c7 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    ASTA RT Σ (PMfd (FD cap) fs)
      (eq (entry_st (Z_to_bv 64 0x848ec) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 buf)
             (Z_to_bv 64 (2 * cap)) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 path) (Z_to_bv 64 cap) (Z_to_bv 64 3) (Z_to_bv 64 (2 * cap)) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 buf)
             s8 s9 s10 s11 t3 t4 t5 t6 F fc e_malloc m)) c
    /\ DCTX Σ usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m /\ LOOPS Σ usp buf cap
    /\ bytes_at bsegs m buf (firstn (Z.to_nat cap) data)
    /\ 0 <= len < cap /\ cap <= Z.of_nat (length data) /\ cap < 67108864 /\ cap_ok cap.

Definition RDONE (c : config) : Prop :=
  exists (Σ : rts RT) (usp ap path buf cap : Z) (gp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (c0 c1 c2 c3 c4 c5 c6 c7 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    ASTA RT Σ (PMfd (FD (Z.of_nat (length data))) fs)
      (eq (entry_st (Z_to_bv 64 0x84940) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 buf)
             (Z_to_bv 64 3) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 path) (Z_to_bv 64 (Z.of_nat (length data))) (Z_to_bv 64 3)
             (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11 t3 t4 t5 t6 F fc e_close m)) c
    /\ DCTX Σ usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m /\ LOOPS Σ usp buf cap
    /\ bytes_at bsegs m buf data /\ Z.of_nat (length data) < cap /\ cap_ok cap.

Definition RTOOBIG (c : config) : Prop :=
  exists (Σ : rts RT) (usp ap path buf : Z) (gp t0 t1 t2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (c0 c1 c2 c3 c4 c5 c6 c7 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    ASTA RT Σ (PMfd (FD 67108864) fs)
      (eq (entry_st (Z_to_bv 64 0x84aa8) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 buf)
             (Z_to_bv 64 STDERR_FILE) (Z_to_bv 64 FMT_too_big) (Z_to_bv 64 67108864) a3 a4 a5 a6 a7 (Z_to_bv 64 path)
             (Z_to_bv 64 67108864) (Z_to_bv 64 3) (Z_to_bv 64 67108864) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 buf)
             s8 s9 s10 s11 t3 t4 t5 t6 F fc e_fprintf m)) c
    /\ DCTX Σ usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m /\ LOOPS Σ usp buf 67108864 /\ 67108864 <= Z.of_nat (length data).

End LoopDefs.

Section DTransport.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable XENV : mem -> Prop.
Variable LIB : mem -> Prop.
Variable argvb : list (list byte).
Hypothesis AF : art_facts RT.

Lemma DCTX_agree : forall Σ Σ' usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m m',
  DCTX RT OUT_rep ERR_rep XENV LIB argvb Σ usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m ->
  ART RT Σ' m' -> mem_inv bsegs m' -> wmono bsegs m m' -> stk bsegs m' (rt_sp0 RT Σ - ASTK) (usp - 80) ->
  rt_sp0 RT Σ' = rt_sp0 RT Σ -> CLX OUT_rep ERR_rep XENV LIB stdout_init m' ->
  agree_on (fun x => usp - 80 <= x < USTACK_TOP) m m' ->
  DCTX RT OUT_rep ERR_rep XENV LIB argvb Σ' usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m'.
Proof using AF.
  intros Σ Σ' usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m m' (HC & HB & Hap & Hhi & SPW) ART1 MI1 WM ST1 ESP CLX1 AG.
  pose proof HC as (_ & _ & _ & _ & _ & _ & _ & UA & _).
  split; [exact (MAINCTX_agree RT OUT_rep ERR_rep XENV LIB argvb AF Σ Σ' _ _ usp ap c0 c1 c2 c3 c4 c5 c6 c7 m m' HC ART1 MI1 WM ST1 ESP CLX1 AG)|].
  split; [apply (path_agree m m' usp path); [exact HB| lia| rewrite length_app; cbn [length]; unfold USTACK_TOP in *; lia| exact AG]|].
  rewrite ESP. tauto.
Qed.

Lemma DCTX_agree_nw : forall Σ Σ' usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m m',
  DCTX RT OUT_rep ERR_rep XENV LIB argvb Σ usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m ->
  ART RT Σ' m' -> mem_inv bsegs m' -> stk bsegs m' (rt_sp0 RT Σ - ASTK) (usp - 80) ->
  rt_sp0 RT Σ' = rt_sp0 RT Σ -> CLX OUT_rep ERR_rep XENV LIB stdout_init m' ->
  agree_on (fun x => usp - 80 <= x < USTACK_TOP) m m' ->
  DCTX RT OUT_rep ERR_rep XENV LIB argvb Σ' usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m'.
Proof using AF.
  intros Σ Σ' usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m m' (HC & HB & Hap & Hhi & SPW) ART1 MI1 ST1 ESP CLX1 AG.
  pose proof HC as (_ & _ & _ & _ & _ & _ & _ & UA & _).
  split; [exact (MAINCTX_agree_nw RT OUT_rep ERR_rep XENV LIB argvb AF Σ Σ' _ _ usp ap c0 c1 c2 c3 c4 c5 c6 c7 m m' HC ART1 MI1 ST1 ESP CLX1 AG)|].
  split; [apply (path_agree m m' usp path); [exact HB| lia| rewrite length_app; cbn [length]; unfold USTACK_TOP in *; lia| exact AG]|].
  rewrite ESP. tauto.
Qed.

End DTransport.
