(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/coturn/FuzzStunClient/proofs/lib/Common/SymTac.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 22 of its 319 lines of code are new or changed and 61 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import
  ExitSim PropExec CatExec CatSim SeqExec StreamExec MmapSim WallSim StreamSim
  DrainSim StoreOk Footprint SymExec StepTac ShapeAlg.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_SymTac () := "I47Corelib5Lists7ListDef6Forall00C47Corelib4Init9Datatypes3fstK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes4list00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7SymExec7regs_okc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS6SymTac7pins_okc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS6SymTac7sr_pinsK47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02C47Corelib4Init9Datatypes3sndI47Corelib4Init5Logic2eq00C47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic9False_indC47Corelib4Init5Logic7f_equalC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7SymExec4ridxC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7SymExec6sr_updC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7SymExec;regs_ok_pinC47Corelib4Init5Logic8eq_ind_rK47Corelib4Init5Logic2eq01C47Corelib4Init9Datatypes8list_indK47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec4getrC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7SymExec6edenotI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7SymExec4expr00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7SymExec3envK47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic4True00I47Corelib4Init5Logic5False00K47Corelib4Init5Logic4True01C45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec5v_addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec8v_addi_0C4ELinuxProcessSemantics5Riscv3Sem5alu64C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec7alu_addK47Corelib7Numbers7BinNums1Z01K4ELinuxProcessSemantics5Riscv5Instr5aluop01C4ELinuxProcessSemantics5Riscv3Sem5low32C4ELinuxProcessSemantics5Riscv3Sem5alu32C4ELinuxProcessSemantics5Riscv7Prelude4sextC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec4v_lwC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7SymExec8b_lw_valC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7SymExec;alu32_add_0C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7SymExec9low32_litC45stdpp9bitvector;definitions;bv_unsignedC45stdpp9bitvector;definitions5bv_eqC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec7v_addiwC45stdpp9bitvector;definitions8bv_swrapC45stdpp9bitvector;definitions7bv_wrapC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExecDbv_swrap_add_idemp_rC56Stdlib6NArith6BinNat1N2leK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z2leK46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega;ZifyClasses;rew_iff_revC45stdpp9bitvector;definitions?bv_wrap_bv_wrapC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExecDbv_swrap_add_idemp_lC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec>bv_swrap_wrap'C45stdpp9bitvector;definitions@Z_to_bv_unsignedC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec>low32_unsignedC45stdpp9bitvector;definitions6bv_addC45stdpp9bitvector;definitions?bv_add_unsignedC35stdpp7tactics<f_equal_helpC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec?sext32_unsignedC46Stdlib9micromega;ZifyClasses5mkrelI47Corelib7Numbers7BinNums1Z00I47Corelib7Numbers7BinNums1N00C56Stdlib6ZArith6BinInt1Z4of_NC56Stdlib6ZArith4Znat3N2Z6inj_leI47Corelib4Init5Logic3and00I46Stdlib9micromega:ZMicromega;ZArithProof00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init9Datatypes3nat00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec6v_addic99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS6SymTac8v_addi_ZK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7SymExec5saddr01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7SymExec6a_baseC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7SymExec6bdenotC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7SymExec5a_offC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7SymExec6adenotC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7SymExec=u_Z_to_bv64_0K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7SymExec5sbase01I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS6CatSim6msteps00I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7ExitSim7to_exit00I47Corelib4Init9Datatypes6option00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingK47Corelib4Init9Datatypes6option02I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics4stepK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7ExitSim7to_exit02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS6CatSim:msteps_indI4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS9StreamSim5to_wr00K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS9StreamSim5to_wr02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS9StreamSim7lh_nextC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS6CatSim<msteps_transK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01I47Corelib4Init5Logic2ex00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Section WithFP1.
Context {fx : FPState}.

Fixpoint sr_pins (ps : list (reg * expr)) (sr : list expr) : list expr :=
  match ps with
  | [] => sr
  | (r, e) :: rest => sr_pins rest (sr_upd sr (ridx r) e)
  end.

Definition pins_ok (E : env) (regs : bvmap 5 word) (ps : list (reg * expr))
  : Prop :=
  Forall (fun p => getr regs (fst p) = edenot E (snd p)) ps.

Lemma regs_ok_pins : forall E ps sr regs,
  regs_ok E sr regs -> pins_ok E regs ps -> regs_ok E (sr_pins ps sr) regs.
Proof.
ltac2:(KReplay.run1 (kr_t_SymTac ()) ["WithFP1"] "p'0h01Hh11pi001ph24regsh32srh42Hhh52Hth62e0h71li011lh82H0h93Heqh:2Hph;2Hrh<2psh=1Eh>2IHh?1ah@1ei021ehA3ps'hB1rhC4resti031bi041xp;1p;2p;3p;6p;7p;5p;4p-1R0g0000R1p4p710p8P0g000QR2p4p710p8P0P2p4p7210p8g000nj14Tg001Sj1NTg0028j1=Tg002Vj1<Tg0039R0j2MTg003YR3j1ATg0049j2ITg004ej30Tg006>j35Tg007Vj28Tg008nj1BTg009Nj37TP2j3;Tg009nj3:Tg00:Kj31Tg00:ej6LTg00;Aj2KTP1j39Tg00;`j6>Tg00<=j1GTg00=Sj3FTg00>kj7ETg00@Hj6?Tg00@fj2DTg00A@j5HTg00Abj4@Tg00BBj2CTg00CYj2JTf4R2f3R4g00E1R5f2R6f1R7C@f0R837p=21C461J78512p=3P6P5P7P8C@p=6g00FIg00G^#4R9#N#=R:#<R;/M5R<#AR=P<%A5R>%49#4#4#4#4#=#<R9,I:R:A0278f5R??574f6R@1824RA;06[[]2]3X<=A0478%B<RB9527P7W:W;X2:X3>P0P;P5A0@78f7R0?574f8RC?0A6[[^2:^3>A0078A7<?2RD95C7f9REA7<@?RF/84;06[[^2:^3>[^7=P8A0E78f:RG?574f;RH?0A6[[^2:^3>A0G78P<P;P@P?P2D295H7P1P<P9P4A;;58R1f=RAA:;58RID3X1<P<P;PEPCP0D2RJ91=7f?RKP<P;PGPEPCD2/8@;0?RL[P8P<P;P0P@P?D2RM91=BP<P;PCP0P@D2RN91=BP=PBP3P<p-0P8g00HCg00H_RBn10110100020020000000X6=g00I<PJP8ELPB1KL8b8W0P8O1W0P9PCA;;57RLfBRBA:;57ROD3P9PGP1fDRPPID3X1<=9<7A7<46P<P;PKf>RQPAD251=A7<24P<P;f@RAPKPQD251=P=P=P3P<P=P8P?P8n10110100020020100101X6=PDP<P;fARDPAPKD2P8E>A1=2KP=P<P3P<P<P8P0P7n10110100020020100101X6=PFA6;BDRD=7<AP7E>A1<@DfCRD=6;B91<0P8A6;PD91<CP<fER0=6;PA1=EPR@P9PBPLfLRLPOD3P9PPP1fNROPID3X1<RA=9<HP<P;fIRHfHRFfGR3D2/80=0OPRK]5]4[X1<A1=CDP8P@P=P0P9PDA6;F3R@9;;5fMA:;5@D3P9P0P1fOR1PID3X1<=9<7P<P;fJPHPFD2fFRI'8=010]5]4X7=P9PBA6;3IR39;;5PLA:;53D3A9<AIPI%GH=F0FPPPOP0PPPHPFPDP7FEP8O4PKeW5W4PGP8E?b8W0PEP8E?b0W9P8O1b0P8O1b0W9P8P6P7O3W0W5W4XA=X1<P4P6P7P8O4n200210100000020041104101000000A1=8N18J?=0Q2[X7=PMO1P81D=NO1b0W:W;X2:X3>W>XC=X@5XB;P7P8O2n2001100000121103102X?<P8DHW<W=o"). Qed.

Lemma alu64_add_0 : forall x : word, alu64 ALU_ADD x (Z_to_bv 64 0) = x.
Proof.
ltac2:(KReplay.run1 (kr_t_SymTac ()) ["WithFP1"] "h01bh11xp;1p;2p;3p;6g000nj10Tg0028j19Tg002Vj12Tg00IXj21Tg00J>j28Tg00:Kj37Tg00KVj13Tg00M1j34Tg00MYj25Tg00@Hj66Tg00G^#0#0#0#0#0#0#9R0#2R1P1f0R2g00O3,10R0'8f19712X01%32g00OQ?4201520E6W1o"). Qed.

Lemma aluw_add_0 : forall x : word,
  sext 64 (alu32 ALU_ADD (low32 x) (low32 (Z_to_bv 64 0))) = v_lw x.
Proof.
ltac2:(KReplay.run1 (kr_t_SymTac ()) ["WithFP1"] "h01bh11xp;1p;2p;3p;6g000nj10Tg0028j18Tg002Vj13Tg00IXj22Tg00P=j11Tg00Pej37Tg00QMj36Tg00R8j1<Tg00:Kj35Tg00SOj1;Tg00Tij19Tg00@Hj64Tg00VFj1:Tg00G^#0#0#0#0#0R0#0#8R1#3R2%80R0#3R3g00O3R4,20R5g00OQR6f1R7#1f0R8379601%<7R7552X03P3%18R9A6018=527X03%;8A7695%99E41214#1%:4E4W1o"). Qed.

Lemma aluw_addi_lit : forall (a : word) (k : Z),
  sext 64 (alu32 ALU_ADD (low32 a) (low32 (Z_to_bv 64 k))) = v_addiw a k.
Proof.
ltac2:(KReplay.run1 (kr_t_SymTac ()) ["WithFP1"] "h01zh12b1h22b2h31nh41Hh57__arithh64__ffh78__varmaph85__with91ah:1kp;1p;3p;2p;4p;7p;8p;6p;<g000nj17Tg0028j1ATg002Vj16Tg00:Kj39Tg00Waj20Tg00XKj3VTg00P=j1;Tg00IXj2:Tg00Pej3>Tg00QMj3ETg00Xoj2CTg00ZIj22Tg00[0j21j1XTg00[Vj24Tg00@fj28Tg00\3j3WTg00]ZR0j2UTg00^6j1?Tg00^TR1j2TTg008nj1LTg003Yj1KTg00_0j1ITg00_Nj1HTg00_lj1GTg00`Wj2=Tg00a:j4FTg00aej7JTg00bIj2DTg00bkj2NTg00cWj3OTg00d6j4PTg00dhj4QTg00eSj4RTg00fAj3BTg00ghj2STg00iIj2<Tg00j8j1@Tg00kYj3^Tg00l>j3]Tg00llj8\Tg00mIj1[Tg00@Hj6ZTg00nkl<YTg00oPR2f1R3f0R439p=3P2f4R5f3R6f2R7P3P4EZp=5g00onR8P2P0g010LP1g010jf5P5P6P7P3P4M<Yp=Mg00G^#7#7#7#7#7R1#7R0#AR9#6%64R:%63R;g011J%67?93410671063'3R<[10731074'3%66?973[R=%65?967\<AV734P4n2001000000120000000W2W1X38P=^2;^1:^38P4P9%A1R8g00OQR:%;7R;1:93R=#;R<3>R57E9R>1C73R?1085,28R@,191096RA/47,28RB,:9,09,34X021097RC/43,28RD,19%;61:97#;R65>:,08,28,19/34X02P2P2%X9R:P:P@PDP2\2/8:108;R:108<R@'4,181284/3BX02118CRE1086,44,18,28/3BX02109=R6,18118ARF/44,18,28/3BX021193RG1184,4F,18,28/3BX02118GRG,4ERE,28RF134BX02RH14CG,28PH1183RI14A4,28/3BX02PDPH182D14CI,28AW8C3D5PGP8P9P31U89%?1R1%?0R0'TRIP8P11821P9P01820EMg011eRH#L%KH%I2%H2%G2RHg012Qg0130RBPBg013PRBP21=21g01401=20CFg014WFJ1DHBP4P7g0157RBg015WRH'81N47=9BHdg00O3=O23CPb6b7b8PIP4b5CQCRD5PFAB8CGD5118E,281S8ED5P61<93D5P@%@=D5P:%@7D5A^8;<,08A]8;<D5G\1:9D,091<9DD5109>R>%[5D5109?,3>eO4b4X:2W9o"). Qed.

Lemma bdenot_var : forall E n, bdenot E (SBVar n) = E n.
Proof.
ltac2:(KReplay.run1 (kr_t_SymTac ()) ["WithFP1"] "h01Eh11np;1p;2g000nj10Tg0028j13Tg002Vj12Tg00@fj21Tg00FIg0167g00G^#0#0#0#0#0#0#3#2f1f0O1'1W1W0o"). Qed.

Lemma bdenot_lit : forall E, bdenot E SBLit = Z_to_bv 64 0.
Proof.
ltac2:(KReplay.run1 (kr_t_SymTac ()) ["WithFP1"] "h01Ep;1p;2g000nj10Tg0028j14Tg002Vj12Tg00IXj21Tg00@fj23Tg00FIg00G^#0#0#0#0#0#0#4R0#2g00O3,10'3W0o"). Qed.

Lemma edenot_lit : forall E z, edenot E (ELit z) = Z_to_bv 64 z.
Proof.
ltac2:(KReplay.run1 (kr_t_SymTac ()) ["WithFP1"] "h01Eh11zp;1p;2g000nj10Tg0028j14Tg002Vj12Tg00IXj21Tg00@fj23Tg00FIg00oPg00G^#0#0#0#0#0#0#4R0#2f0,10'3W1W0o"). Qed.

Lemma edenot_var : forall E n, edenot E (EVar n) = E n.
Proof.
ltac2:(KReplay.run1 (kr_t_SymTac ()) ["WithFP1"] "h01Eh11np;1p;2g000nj10Tg0028j13Tg002Vj12Tg00@fj21Tg00FIg0167g00G^#0#0#0#0#0#0#3#2f1f0O1'1W1W0o"). Qed.

Lemma v_addi_Z : forall (x : word) (i : Z),
  v_addi x i = Z_to_bv 64 (bv_unsigned x + i).
Proof.
ltac2:(KReplay.run1 (kr_t_SymTac ()) ["WithFP1"] "h01ih11xp;1p;2g000nj10Tg0028j16Tg002Vj12Tg00Waj21Tg00[Vj25Tg00IXj24Tg00@fj23Tg00G^#0#0#0#0#0#0#6R0#2R1g00oPf1,10f0'5,40,31W0W1o"). Qed.

Lemma adenot_var : forall E n k,
  adenot E (SA (SBVar n) k) = Z_to_bv 64 (bv_unsigned (E n) + k).
Proof.
ltac2:(KReplay.run1 (kr_t_SymTac ()) ["WithFP1"] "h01Eh11kh21np;1p;2g000nj10Tg0028j16Tg002Vj12Tg00Waj21Tg00[Vj25Tg00IXj24Tg00@fj23Tg00FIg0167g00oPg00G^#0#0#0#0#0#0#6R0#2f2f1O1,10f0'5,40'3W1W2W0o"). Qed.

Lemma adenot_lit : forall E k, adenot E (SA SBLit k) = Z_to_bv 64 k.
Proof.
ltac2:(KReplay.run1 (kr_t_SymTac ()) ["WithFP1"] "h01Eh11bh21kh31zp;1p;2p;3p;6g000nj10Tg0028j1?Tg002Vj18Tg00IXj21Tg00Waj2>Tg00[Vj25Tg00:Kj32Tg00@fj27Tg00@Hj63Tg016Vj24Tg017oj26Tg019Hj29Tg01:aj1:Tg01<9j2=Tg01=Qj1<Tg01>hj2;Tg00FIg00oPR0g00G^#0#0#0#0#0#0#?R1#8R2g00O3R3,11R4,>1R5f0R6'5,11f1R7,11R89226X12P0P31567,11=228X301116R1,72P5g01@@E314461646E3g01A_/96R6#:,=7%<6'4=221e1;76=221eW2W0o"). Qed.

End WithFP1.
Ltac sym_env_cbn :=
  cbn [Eplus Nat.ltb Nat.leb Nat.sub Nat.add Z.of_nat nth app fst snd
       a_base a_off e_addr e_width e_val].

Ltac sym_env_norm :=
  sym_env_cbn;
  rewrite ?adenot_var, ?adenot_lit, ?bdenot_var, ?bdenot_lit,
          ?edenot_lit, ?edenot_var, ?u_Z_to_bv64_0;
  sym_env_cbn;
  repeat match goal with
  | |- context [getr ?rs (Z_to_bv 5 ?z)] =>
      let u := eval vm_compute in z in
      let l := constr:(@BV 5 u ltac:(vm_compute; exact I)) in
      replace (Z_to_bv 5 z) with l by (apply bv_eq; vm_compute; reflexivity)
  end.

Section WithFP3.
Context {fx : FPState}.

End WithFP3.
Ltac sym_z_lit k :=
  lazymatch k with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end.

Ltac sym_z_norm :=
  repeat match goal with

  | |- context [Z_to_bv 64 (0 + ?k)] =>
      sym_z_lit k; replace (0 + k)%Z with k by lia
  | |- context [Z_to_bv 64 (?a - ?k1 + ?k2)] =>
      sym_z_lit k1; sym_z_lit k2;
      let v := eval vm_compute in (k1 - k2)%Z in
      replace (a - k1 + k2)%Z with (a - v)%Z by lia
  | |- context [Z_to_bv 64 (?a + ?k1 + ?k2)] =>
      sym_z_lit k1; sym_z_lit k2;
      let v := eval vm_compute in (k1 + k2)%Z in
      replace (a + k1 + k2)%Z with (a + v)%Z by lia
  | |- context [Z_to_bv 64 (?a + Zneg ?p)] =>
      replace (a + Zneg p)%Z with (a - Zpos p)%Z by lia
  end.

Ltac sym_addr_norm :=
  imm_norm; rewrite ?v_addi_Z; sym_env_norm; u_norm; sym_z_norm.

Section WithFP6.
Context {fx : FPState}.

End WithFP6.
Ltac sym_lit_norm :=
  repeat match goal with

  | |- context [wbytes ?m (Z_to_bv 64 ?z) ?bs] =>
      lazymatch z with
      | Zpos _ =>
          let l := constr:(@BV 64 z ltac:(vm_compute; exact I)) in
          replace (Z_to_bv 64 z) with l by bveq
      end
  | |- context [word_to_le_bytes ?n (Z_to_bv 64 ?z)] =>
      lazymatch z with
      | Zpos _ =>
          let l := constr:(@BV 64 z ltac:(vm_compute; exact I)) in
          replace (Z_to_bv 64 z) with l by bveq
      end
  end.

Section WithFP7.
Context {fx : FPState}.

End WithFP7.
Ltac sym_norm :=
  cbn [edenot sr_get nth ridx s_regs s_pc s_log s_next branch_taken];
  rewrite ?alu64_add_0, ?aluw_add_0;
  rewrite ?aluw_addi_lit;
  rewrite ?alu_add, ?alu_sub, ?alu_and, ?alu_or, ?alu_xor,
          ?alu_slt, ?alu_sltu, ?alu_sll, ?alu_srl, ?alu_sra;
  rewrite ?v_add_lit, ?v_sub_lit;
  sym_addr_norm.

Section WithFP8.
Context {fx : FPState}.

End WithFP8.
Ltac sym_mem_norm :=
  cbn [mem_denot e_addr e_width e_val];
  sym_norm; sym_lit_norm.

Section WithFP9.
Context {fx : FPState}.

Lemma msteps_to_exit : forall segs code ms ms',
  msteps segs ms ms' -> to_exit segs code ms' -> to_exit segs code ms.
Proof.
ltac2:(KReplay.run1 (kr_t_SymTac ()) ["WithFP9"] "h02msh11Hh23ms'h32Heh43Hmsh52Hph62Hsh72IHh84codeh93ms1h:3ms2h;4segsp;1p;3p;2p;7g003Yj1>Tg000nj10Tg0028j17Tg002Vj14Tg01C8j33Tg01DQj31Tg01Elj1;Tg01FNj16Tg01GTj15Tg00:Kj32Tg01H6j18Tg01I>j29Tg01J:j2:Tg01KBj7=Tg01L]j7<Tg01N8#>g00G^#0#0#0#0#0#0#7#4R0g01O7R1f3R2f1R3f0R433f4R5f6R6f5R7;14f7R8f2R9716[X21X01A1754P4W1X01%;0%69%5032%81f8/921:1932f9R0?329f:R:?102f;R0?1:7[A10:5f<P0P8P6P5P2P3P4O1F=W3W7W4W6W5X:1X91X01P9P3P4F<W1X21W0W8W;o"). Qed.

Lemma msteps_to_wr : forall segs LH bs ms ms',
  msteps segs ms ms' ->
  StreamSim.to_wr segs LH bs ms' -> StreamSim.to_wr segs LH bs ms.
Proof.
ltac2:(KReplay.run1 (kr_t_SymTac ()) ["WithFP9"] "h02msh11Hh23ms'h33Hmsh42Hph52Hsh62Hwh72IHh82LHh92bsh:3ms1h;3ms2h<4segsp;1p;3p;4p;2p;8p;7g003Yj16Tg000nj11Tg0028j13Tg002Vj12Tg01C8j35Tg01P>j40Tg01Elj1<Tg01FNj1;Tg01GTj1:Tg00:Kj34Tg01H6j17Tg01I>j28Tg01J:j29Tg01QYj8>Tg01L]j7=Tg01N8#6g01O7R0p-0[g00G^#1#1#1R1#3#2#6f4R2f1R3f0R435f5R5f7R6f6R7P5P4C0f8P6P7f2R8C0[X20X00P7P5P2P4C0P4W1X00%11#1#1#3#2R1#<%;8%:134%70f9R1f3R9'8190834f:R:?598f;R;P:P1P9C0f<R1P;P:P5C0[P1P;P:P2C0f=P1P;P6P7P2P9P3P4O1G>W6W7W3W5W4X;0X:0X00P8P3P4F=W1X20X00W9W8W<o"). Qed.

Lemma msteps_lh_next : forall segs LH ms ms',
  msteps segs ms ms' ->
  StreamSim.lh_next segs LH ms' -> StreamSim.lh_next segs LH ms.
Proof.
ltac2:(KReplay.run1 (kr_t_SymTac ()) ["WithFP9"] "p'0h03ms'h12H0h21Hh32HLh42Hmh52LHh61mh72msh84segsi001xp;1p;3p;2p;6p;4g003Yj16Tg01C8j30Tg01S4j32Tg011JR0j21Tg01TOj65Tg01Ulj44Tg01VGj43Tg01N8#6g01O7R1p-0[f3R2f1R3f0R430f4R5?223g01VaP1f6R6?024f5R7P4O1'1X01A2675P4f8R8?074f7P4O1'1P0f9R0?063P8P3O1f:R6?208P4f;R9?082P9P5O1P1f>f<R5;04f=R8P4O1'1X01P7A0897P5P7O1P8P9P6P7P0P3E5P4C4C3W3W4P3P4O2n2001000000120000000W1X61P3P4O2n2001000000120100000W1W2X01X71W5W8o"). Qed.

End WithFP9.
Ltac sym_halted :=
  solve [ reflexivity
        | eassumption
        | (rewrite ?MmapSim.mmap_model_halted, ?MmapSim.munmap_model_halted;
           solve [ reflexivity | eassumption ])
        | (cbn [cfg_model m_halted]; autorewrite with model; solve [ reflexivity | eassumption ]) ].

Ltac sym_no_lazy :=
  cbn [cfg_model];
  repeat first
    [ rewrite MmapSim.mmap_model_lazy
    | apply MmapSim.munmap_model_no_lazy ];
  solve [ reflexivity | eassumption ].

Section WithFP10.
Context {fx : FPState}.

End WithFP10.
Ltac chain_mst :=
  first [ eapply CatSim.msteps_to_wexit
        | eapply MmapSim.msteps_twm
        | eapply MmapSim.msteps_twm_tail
        | eapply MmapSim.msteps_tmw
        | eapply StreamSim.msteps_to_rd
        | eapply msteps_to_wr
        | eapply WallSim.msteps_to_wall_tail
        | eapply WallSim.msteps_to_wallexit
        | eapply DrainSim.msteps_to_rd
        | eapply DrainSim.msteps_to_out
        | eapply msteps_to_exit
        | eapply msteps_lh_next
        | (eapply ShapeAlg.rz_msteps; [ sym_halted | sym_no_lazy | | ])
        | eapply msteps_trans ].

Section WithFP11.
Context {fx : FPState}.

End WithFP11.
Ltac sym_close :=
  first [ reflexivity
        | (f_equal; lia)
        | (apply bv_eq; u_norm; lia)
        | bveq ].

Ltac sym_regs H :=
  getr_resolve; regupd_resolve;
  rewrite <- ?getr_nz by reg_neq_tac;
  rewrite ?(H _);
  repeat match goal with
  | |- context [sr_get ?a ?b] =>
      let v := eval vm_compute in (sr_get a b) in change (sr_get a b) with v
  end;
  sym_norm.

Section WithFP13.
Context {fx : FPState}.

End WithFP13.
Ltac sym_reg H R r v tac :=
  assert (getr R r = v) by (sym_regs H; tac).

Section WithFP14.
Context {fx : FPState}.

End WithFP14.
Ltac list_len l :=
  lazymatch l with
  | nil => constr:(0%nat)
  | @cons _ _ ?t => let n := list_len t in constr:(S n)
  end.

Section WithFP15.
Context {fx : FPState}.

End WithFP15.
Ltac sym_pc_Z :=
  lazymatch goal with
  | |- context [ mkst ?r ?p ?m ?ro ] =>
      lazymatch p with
      | Z_to_bv 64 _ => idtac
      | _ => check_closed_term p;
             let u := vm_eval (bv_unsigned p) in
             replace p with (Z_to_bv 64 u) by bveq
      end
  end.

Section WithFP16.
Context {fx : FPState}.

End WithFP16.
Ltac sym_pc_lit :=
  try lazymatch goal with
  | |- context [ mkst ?r ?p ?m ?ro ] => wlit p
  end.

Section WithFP17.
Context {fx : FPState}.

End WithFP17.
Ltac sym_sc_auto :=
  first [ reflexivity | (repeat split; lia) ].

Section WithFP18.
Context {fx : FPState}.

End WithFP18.
Ltac sym_pin_auto :=
  first
  [ reflexivity
  | multimatch goal with
    | H : regs_ok _ _ _ |- _ =>
        sym_regs H; first [ reflexivity | (f_equal; lia) | (apply bv_eq; u_norm; lia) ]
    end ].

Section WithFP19.
Context {fx : FPState}.

End WithFP19.
Ltac sym_block segs fuel dirs rds ps pvals rvals R H :=
  sym_pc_Z;
  lazymatch goal with
  | |- context [ mkst ?regs (Z_to_bv 64 ?pc) ?mem ?rom ] =>
    let k := list_len pvals in
    let ss0 := constr:(SS pc (sr_pins ps sr_id) (@nil sentry) (32 + k)%nat) in
    let EE := constr:(Eplus regs (pvals ++ rvals)) in
    let ss1 := eval vm_compute in (fst (sym_exec segs fuel dirs rds ss0 [])) in
    let scs := eval vm_compute in (snd (sym_exec segs fuel dirs rds ss0 [])) in
    let Hsc := fresh "Hsc" in
    let Hst := fresh "Hst" in
    let Hms := fresh "Hms" in
    let Heq := fresh "Heq" in
    let Hlf := fresh "Hlf" in
    let msx := fresh "msx" in
    assert (Hsc : scs_denot segs mem EE scs);
    [ unfold scs_denot;
      repeat first [ apply Forall_nil | apply Forall_cons ];
      cbv beta iota delta [sc_denot sc_flat adenot bdenot a_base a_off];
      try sym_norm; try sym_sc_auto
    | assert (Hst : st_ok EE mem rom ss0 (mkst regs (Z_to_bv 64 pc) mem rom));
      [ exists regs; split;
        [ reflexivity
        | split; [ apply regs_ok_pins; [ apply regs_ok_Eplus | ] | exact I ] ];
        unfold pins_ok;
        repeat first [ apply Forall_nil | apply Forall_cons ];
        cbn [fst snd edenot]; sym_env_norm; try sym_pin_auto
      | destruct (sym_exec_sound segs fuel dirs rds ss0 [] ss1 scs EE mem rom _
                    ltac:(vm_compute; reflexivity) Hsc Hst)
          as (msx & Hms & (R & Heq & H & Hlf));
        clear Hsc Hst;
        chain_mst; [ exact Hms | ];
        rewrite Heq; clear Heq Hms msx;
        cbn [s_pc s_log]; try sym_mem_norm;
        norm_pc; sym_pc_lit ] ]
  end.

Section WithFP20.
Context {fx : FPState}.

End WithFP20.
Ltac sym_block_ex segs ms fuel dirs rds ps pvals rvals R H Hms :=
  lazymatch ms with
  | mkst ?regs (Z_to_bv 64 ?pc) ?mem ?rom =>
    let k := list_len pvals in
    let ss0 := constr:(SS pc (sr_pins ps sr_id) (@nil sentry) (32 + k)%nat) in
    let EE := constr:(Eplus regs (pvals ++ rvals)) in
    let ss1 := eval vm_compute in (fst (sym_exec segs fuel dirs rds ss0 [])) in
    let scs := eval vm_compute in (snd (sym_exec segs fuel dirs rds ss0 [])) in
    let Hsc := fresh "Hsc" in
    let Hst := fresh "Hst" in
    assert (Hsc : scs_denot segs mem EE scs);
    [ unfold scs_denot;
      repeat first [ apply Forall_nil | apply Forall_cons ];
      cbv beta iota delta [sc_denot sc_flat adenot bdenot a_base a_off];
      try sym_norm; try sym_sc_auto
    | assert (Hst : st_ok EE mem rom ss0 ms);
      [ exists regs; split;
        [ reflexivity
        | split; [ apply regs_ok_pins; [ apply regs_ok_Eplus | ] | exact I ] ];
        unfold pins_ok;
        repeat first [ apply Forall_nil | apply Forall_cons ];
        cbn [fst snd edenot]; sym_env_norm; try sym_pin_auto
      | destruct (sym_exec_ex segs fuel dirs rds ss0 [] ss1 scs EE mem rom _
                    ltac:(vm_compute; reflexivity) Hsc Hst)
          as (R & H & Hms);
        clear Hsc Hst;
        cbn [s_pc s_regs s_log mem_denot] in Hms ] ]
  end.

Section WithFP21.
Context {fx : FPState}.

End WithFP21.
Ltac sym_chain Hms :=
  sym_pc_Z; chain_mst; [ exact Hms | ]; norm_pc; sym_pc_lit.
