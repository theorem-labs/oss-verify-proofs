(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
                                                  

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require StoreOk.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim StrFun Canon Stdio.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require PrintfFormats.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow IcptSpec R_unwind_chain.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RT_iface () := "C46Stdlib5Lists4List2hdC47Corelib5Lists7ListDef3mapI47Corelib5Lists7ListDef6Forall00C47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3appK47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3lebK47Corelib7Numbers7BinNums8positive02C56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3powI47Corelib4Init5Logic2eq00K47Corelib4Init5Logic2eq01C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr03K47Corelib7Numbers7BinNums1N02K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface5mcostI47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes4bool00K47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00I46Stdlib9micromega:ZMicromega;ZArithProof00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes4bool01c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface4MEMKc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface:MCOST_PRIMK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega:ZMicromega;ZArithProof03K47Corelib4Init9Datatypes4list02K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface8mcost_eqC47Corelib4Init5Logic8eq_ind_rC56Stdlib6ZArith6BinInt1Z6leb_leC47Corelib4Init5Logic5proj2C35stdpp4base6FilterC4ELinuxProcessSemantics?LinuxProcessSem2Fs4pathC47Corelib4Init5Logic8eq_transC4ELinuxProcessSemantics?LinuxProcessSem2Fs2FsI45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9unwind_okC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z6moduloC47Corelib4Init5Logic3notI47Corelib4Init5Logic2or00c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9unwind_chC46Stdlib5Lists4List2InC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A>R_unwind_chain8uw_chainI47Corelib4Init5Logic3and00I47Corelib4Init5Logic2ex00C46Stdlib5Lists4List:in_map_iffK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01K47Corelib4Init5Logic2or01C46Stdlib5Lists4List9in_or_appK46Stdlib9micromega6VarMap1t03K47Corelib4Init5Logic2or02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A>R_unwind_chain7fp_stopc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9ALLOC_RASc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface;SITE_TRACESc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface:USTACK_TOPC46Stdlib5Lists4List8map_consK46Stdlib9micromega=RingMicromega3Op205c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface3rtsc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface8rt_afterc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface3ARTC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface:rt_after_fC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3stkC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5asegsi99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface6rt_sig00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9fdfs_onlyC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS:mat_stableC45stdpp9bitvector;definitions7Z_to_bvI47Corelib4Init9Datatypes4prod00c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface7rt_liveC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9rt_creditc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface7call_okc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface<unwind_ok_chc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface?malloc_contractI4ELinuxProcessSemantics?LinuxProcessSem5State5Model00c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface8LIVE_MAXc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_ifaceBmalloc_contract_okK47Corelib4Init9Datatypes4prod01c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface=free_contractc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface@free_contract_okc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_ifaceBfree_null_contractc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_ifaceEfree_null_contract_okC4ELinuxProcessSemantics?LinuxProcessSem5State5m_fdsC4ELinuxProcessSemantics?LinuxProcessSem5State4m_fsc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface4PMfdI4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Notation mem := (word -> option byte).

Definition SEGTOP_A : Z := 0x61b000.

Definition USTACK_TOP : Z := 0x800000000000.
Definition STACK_WIN : Z := 0x800000.
Definition ASTK : Z := 6144513.
Lemma ASTK_eq : ASTK = stack_max_size - StoreOk.stack_window_reach.
Proof. reflexivity. Qed.

Definition RT_STACK : Z := 0x10000.

Definition LIVE_MAX : Z := 64.
Definition FRAMES_MAX : nat := 16.

Definition MEMK : Z := 64.
Definition MCOST_PRIM : Z := 2 ^ 20.

Definition mcost (n : Z) : Z := if n <=? 64512 then 134217728 else 64 * (2 * n + 1196032).

Lemma mcost_eq : forall n, mcost n = MEMK * (MCOST_PRIM + (if n <=? 64512 then MCOST_PRIM else 2 * n + 16384 + 131072)).
Proof.
ltac2:(KReplay.run1 (kr_t_RT_iface ()) [] "p'0h02Hah16__sat1h24__x1h37__arithh44__ffh56__sat0h68__varmaph75__with81bi001bh91np;1p;2p;3p;4p;7p-1R0p10000p4p710p8P0p1000GR1p4p710p8P0P1p4p7210p8P0p1000cp4p710p8P0p1001DR1p4p710p8P0P1p4p7210p8P0p1001ap4p710p8g002>j14Tg002cj15Tg003Aj2QTg003^j12Tg004Cj23Tg004`j21Tg005=j2BTg005Zj39Tg0064j2;Tg006Nj2>Tg0076j2=Tg007Rj2<Tg007nj3PTg008Rj2OTg0093j1MTg009Sj1LTg00:3j2KTg00:Qj1ETg00:oj1DTg00;Zj27Tg00<=j2CTg00<`j3:Tg00=Cj38Tg00=fj1FTg00>Dj3GTg00>gj4HTg00?Rj7ATg00@6j2ITg00@Xj2JTg00ADj3@Tg00Acj4?Tg00BUj1NTf0R0#2#2p=6%20#2#2#2p=0g00D4R1g00DRR2#4#4#4#4#4#6#0#0#5,Q0R3g00E7R4P4P4P1P0%22R5#2R6#0R7#0#0R8#2#6R9#6#0#0#5%57R7%55R:f2R;'3R<%46#6#4#6#0#0#0#5R6'1'3n0100000020000%45#6R5#5R=,B:R>P4P1P0P>%58R8,1<%59R9'1n0100000020000'1,37591P011>>,37,;11>:=g00EWR</=:R?1<<=1=<>[R@[1<<:RAg00F5RBf1RC9P:=UW01<<>\B^0APCg00FQ1O<:';P?eO1P@g00G7R@#M%L@1K1C%E1%D1R@g00Gcg00HBR?P?g00HbR?P11717RA171:RB1C125:1R217165815:1g00IB%F59G1B1718981217195815819:1ACHg00IiFA1I@?P0P;g00JIR?,;41J0;=94?dA@1<CC?b4b6b7X2113:0R:/16,3711:8/19R9,1>,37591^21P0f5O1b3b1b5b1n0110000020001b8%N0g00Jig00LGR0P4P1P3P0P9n0100000020000'1'3591eW9o"). Qed.
Lemma mcost_nonneg : forall n, 0 <= n -> 0 <= mcost n.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_iface ()) [] "p'0h07__arithh14__ffh28__varmaph35__with44__x1h52Hnh61bi001bh71np;2p;1p;3p;4p;8p;7g007Rj24Tg002>j12Tg002cj15Tg003Aj2TTg003^j11Tg004Cj26Tg004`j2<Tg0093j1BTg009Sj1ATg00Mkj1?Tg00:Qj1>Tg00:oj1UTg00;Zj23Tg00@6j2STg0064j2RTg00@Xj2LTg005Zj3KTg00ADj3ETg00Acj4DTg00NIj2;Tg00O2j1:Tg00OQj3CTg00P:j2FTg00Pfj2GTg00QRj3HTg00:3j2ITg00<=j2JTg00R2j1@Tg00<`j3=Tg00=Cj3MTg00RTj8NTg00BUj1OTg00>gj4PTg00?Rj7QTf0R0#1#1p=7%10#1#1#1p=0g00D4R1f1R2g00S8P0CPp=9P2g00GcR3g00HBR4P4g00HbR5P0g00IiFQp=8g00EWR6/40R7g00DRR8#2#2#2#2#2#7#0#0#5,T2g00E7R9P9P9P1P0%18R:#1R;#0R<#1#0#0#0#0#0#5R=%5<R<%5:R:f3R>'6%2;#7#2#7#0#0#0#5R;'<'6n0100000020000,46P0g00G7R?#BR@%A?RA%?1%>1RB%U1RC1316RD131='9'81SC5REP0f2RFg00JIRG,R91L0F=K9GdAE162CDRGb1b2b3146=P0b0g00S_R=,;1R9%:=#:,;19C19g00T>'F'G=H?@PA1I12PBPCP3P4P4P51J18R8,9D,8C%@4131<131:==18131;5M15=1,9D,8CGNPEPGb1b2b3X4116:2/<;,6<,46\7^41P0P>PFO2b0n0110000020000b6%O2,46eW5X71o"). Qed.
Lemma mcost_le_affine : forall n, 0 <= n -> mcost n <= 128 * n + 134217728.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_iface ()) [] "p'0h04__x1h17__arithh24__ffh38__varmaph45__with52Hnh61bi001bh71np;2p;1p;3p;8p;4p;7g007Rj27Tg002>j13Tg002cj15Tg003Aj2MTg003^j11Tg004Cj22Tg004`j26Tg00NIj2<Tg00O2j1>Tg00OQj3@Tg00P:j2?Tg00Pfj2TTg0093j1STg00QRj3RTg009Sj1LTg00:3j2KTg00:Qj1HTg00:oj1GTg00;Zj24Tg00<=j2FTg00R2j1ETg00<`j3;Tg00=Cj3=Tg00RTj8DTg00@6j2CTg0064j2ITg00@Xj2JTg005Zj3BTg00ADj3ATg00Acj4NTg00BUj1OTg00>gj4PTg00?Rj7QTf0R0#1#1p=:%10#1#1#1p=0g00D4R1f1R2g00S8P0CPp=9P2g00GcR3g00HBR4P4g00HbR5P0g00IiFQp=8g00EWR6/70R7g00DRR8#3#3#3#3#3#:#0#0#5,M2g00E7R9P9P9P1P0%18R:#1R;#0R<#1R=#0#0#0#0#0#5R>%5<R<%5:R:f3R?'2%3;#:#3#:#0#0#0#5R;'6'2n0100000020000%5=R=/2?/6>'7P0g00G7R@g00S_RA,<1RB%>A#>,<19@1Bg00T>'?'T%S@RB3R%L@R@1K12RA%H1RC%G1RDP3P4P4P514161F18R8'9,8D%E4141>R4141==;18==14R4'9,8DGD1CD5R5P0f2R3g00JIRE,I91J03=B9EdAA162CNR6b2b3b4X0112=2/6>RE,7>\7^01P0P?P3O2b1PBP@PAPC141<141:=;18141;5=15;1/94,8DP5P6b2b3b4X0112:0/6;,2<12=0/6>'7^01P0P?O1b1n0110000020101b6%O2/7EeW5X71o"). Qed.

Lemma mcost_prim_le : forall n, 0 <= n -> MEMK * MCOST_PRIM <= mcost n.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_iface ()) [] "p'0h06__sat1h12Hah27__arithh34__ffh46__sat0h58__varmaph65__with74__x1h82Hnh91bi001bh:1nh;1zp;2p;1p;3p;4p;8p;6p;7g007Rj21Tg002>j14Tg002cj15Tg003Aj2UTg003^j10Tg004Cj23Tg004`j22Tg005=j2ETg006Nj2DTg0076j2?Tg007nj3ATg008Rj2^Tg0064j2@Tg0093j1VTg009Sj1TTg00Mkj1NTg00:Qj1MTg00:oj1LTg00;Zj26Tg00=fj1KTg00>Dj3GTg00<`j38Tg00=Cj39Tg00@6j2FTg00@Xj2HTg005Zj3ITg00ADj3JTg00Acj4CTg00NIj2=Tg00O2j1>Tg00OQj3BTg00P:j2OTg00Pfj2PTg00QRj3QTg00:3j2RTg00<=j2STg00R2j1]Tg00RTj8\Tg00BUj1[Tg00Tjj1WTg00VLj6XTg00>gj4YTg00?Rj7ZTf0R0#0#0p=:%00#0#0#0p=7g00D4R1f1R2g00S8P0CYp=<P2g00GcR3g00HBR4P4g00HbR5P0g00IiFZp=;g00EWR6/10R7P1g00JiR8g00LGR9g00E7R:P1g00DRR;#4#4#4#4#4#:#7#7#5,U2R<P9%0;R=#5R>/32%0=#7R?#7#7R@#5RA'2%0@#:#5R@'2RBn0100000020000'2'3RC1389R9/10X;1P<P:P:%5?R?%4=#:R=#5R<,E>R8'3RDP:P1P0P8f3,3>/2A/2@n0100000020000,28,3?'1P01D><RE1?6>RF116<1?68[RG[RH116>RIg00F5RJAA><2UW1R<1168\J^1IRIP2g00FQ1^6>'@PFeO1RFPGg00G7RJ#VRK%TJRL%N1%M1RM%L1RN161?RO161>R>%K=5G1R=581RPA91==981O'<';1FN5RQP0f2RRg00JIRS,@:1H0R=I:SdAJ162CCRSb3b5b61288,3?,1DP0b2b0b4b0PEPHP<PIPFPGg00S_RG,=1RF%>G#>,=19B1Fg00T>'O'P=QJKPL1R12PMPNP3P4P4P516161S1;R;'<,;N%]4A81>;161A591161@591991=981O,<P,;NG\PQPSb3b5b6X71128B,3?,1D\7^71P0f6f5O2b2b0b4b0n0110000020101b9119Ce%[2%W2EXW8X:1o"). Qed.
Lemma mcost_small : forall n, n <= 64512 -> mcost n = 2 * (MEMK * MCOST_PRIM).
Proof.
ltac2:(KReplay.run1 (kr_t_RT_iface ()) [] "h02Hnh11bh21np;1p;2p;3p;4p;6g002>j12Tg002cj13Tg007Rj27Tg003^j11Tg004Cj24Tg004`j2<Tg005=j2;Tg005Zj35Tg0064j29Tg003Aj28Tg00Vjj2:Tg00WJj4?Tg00VLj6>Tg00BUj1=Tf0R0#1#1p=6%10#1#1#1p=0g00D4R1g00DRR2#2#2#2#2#2#6#0#0#3R3,70g00E7R4g00JIR5P4P1P0%12R2#1R6#0R7#1#0#0#0#0#0#3%37R7%32R8f2R9'4%26#6#2#6#0#0#0#3'<'4n0100000020000%22#6#3,;8,47,48R7551X141917f1R7/83R2A54251793[17731893=545[1:73P0C?E>%=7g00Jig00LG'4,48551eW0W2o"). Qed.

Definition e_malloc : Z := 0x56c00.
Definition e_free : Z := 0x56bfc.
Definition e_calloc : Z := 0x56c04.
Definition e_strlen : Z := 0x461e0.
Definition e_strnlen : Z := 0x461e4.
Definition e_memchr : Z := 0x461f8.
Definition e_memset : Z := 0x558a4.
Definition e_memcpy : Z := 0x558a8.
Definition e_asan_memcpy : Z := 0x558ac.
Definition e_asan_memset : Z := 0x55d48.
Definition e_read : Z := 0x46200.
Definition e_fwrite : Z := 0x46204.
Definition e_vprintf : Z := 0x46210.
Definition e_vfprintf : Z := 0x46214.
Definition e_fprintf : Z := 0x4621c.

Definition e_stack_malloc (k : nat) : Z :=
  match k with 0%nat => 0x41020 | 2%nat => 0x41324 | _ => 0x41194 end.

Definition set_shadow_vals : list Z := [0; 1; 2; 3; 4; 5; 6; 7; 0xf1; 0xf2; 0xf3; 0xf5; 0xf8].
Definition e_set_shadow (v : Z) : Z :=
  match v with
  | 0 => 0x589a8 | 1 => 0x589c0 | 2 => 0x589d8 | 3 => 0x589f0 | 4 => 0x58a08 | 5 => 0x58a20 | 6 => 0x58a38
  | 7 => 0x58a50 | 241 => 0x58a68 | 242 => 0x58a80 | 243 => 0x58a98 | 245 => 0x58ab0 | _ => 0x58ac8
  end.

Definition fs_size (k : nat) : Z := Z.shiftl 64 (Z.of_nat k).

Definition ALLOC_RAS : list Z :=
  [0x848b4; 0x84908; 0x8492c; 0x84a5c; 0x84b94; 0x84c28;
   0x84f90; 0x85430; 0x854f8; 0x8581c; 0x85a64; 0x85c00; 0x85c48; 0x85c90; 0x85d1c; 0x862b0; 0x86300; 0x86350; 0x863a0; 0x863d4; 0x9cf24; 0x9d090; 0xa2e24; 0xa3314; 0xa3348].

Definition SITE_TRACES : list (list Z) :=
  map (fun r => [r]) ALLOC_RAS ++ [[0x84f90; 0x85804]; [0x85430; 0x85814]; [0x854f8; 0x85814]; [0x9cf24; 0x85814]; [0xa2e24; 0x8545c; 0x85814]].

Record rt_sig : Type := mkRTS {
  rts : Type;
  ART : rts -> mem -> Prop;
  ARTM : rts -> Model -> Prop;
  rt_live : rts -> list (Z * Z);
  rt_frames : rts -> list (Z * nat);
  rt_allow : rts -> list (Z * Z);
  rt_sp0 : rts -> Z;
  rt_credit : rts -> Z
}.

Definition fdfs_only (PMc : Model -> Prop) : Prop :=
  forall mo mo', m_fds mo' = m_fds mo -> m_fs mo' = m_fs mo -> PMc mo -> PMc mo'.

Definition ASTA (RT : rt_sig) (Σ : rts RT) (PMc : Model -> Prop) (Pm : machine_state -> Prop) : config -> Prop :=
  AST SEGTOP_A (rt_allow RT Σ) Pm (fun mo => ARTM RT Σ mo /\ PMc mo).

Definition CLIENT_STATIC : list (Z * Z) :=
  [(0xbc4c0, 0xbc6c0); (0xc0dd0, 0xc22d8); (0x5e7f90, 0x5f7f90); (0x5f7f90, 0x61a238)].

Definition RT_STATIC : list (Z * Z) :=
  [(0xbc560, 0xbc580); (0xbc5d0, 0xbc600); (0xbc620, 0xbc640); (0xbc660, 0xbc680); (0xbc6a0, 0xbc6c0); (0x5f7fc8, 0x5f7fe0); (0x5f7fe8, 0x5f8000); (0x5f8008, 0x5f8020); (0x5f8028, 0x5f8040); (0x5f8900, 0x5f8908); (0x5f8950, 0x5f8970); (0x5f8978, 0x5f8988); (0x618c18, 0x618c20); (0x619d00, 0x619d08)].

Definition in_ranges (l : list (Z * Z)) (a : Z) : Prop := exists lo hi, In (lo, hi) l /\ lo <= a < hi.
Definition client_static (a : Z) : Prop := in_ranges CLIENT_STATIC a /\ ~ in_ranges RT_STATIC a.

Definition in_live (live : list (Z * Z)) (a : Z) : Prop := exists p n, In (p, n) live /\ p <= a < p + n.

Definition in_fframe (frames : list (Z * nat)) (a : Z) : Prop :=
  exists f k, In (f, k) frames /\ f <= a < f + fs_size k - 8.

Definition in_fframe_shadow (frames : list (Z * nat)) (a : Z) : Prop :=
  exists f k, In (f, k) frames /\ shad f <= a < shad (f + fs_size k).

Definition aclient (live : list (Z * Z)) (frames : list (Z * nat)) (sp : Z) (a : Z) : Prop :=
  (sp <= a < USTACK_TOP) \/ client_static a \/ in_live live a \/ in_fframe frames a \/ in_fframe_shadow frames a.

Definition rt_pres (live : list (Z * Z)) (frames : list (Z * nat)) (sp : Z) (m m' : mem) : Prop :=
  forall a : word, aclient live frames sp (bv_unsigned a) -> m' a = m a.

Definition rt_pres_ex (live : list (Z * Z)) (frames : list (Z * nat)) (sp : Z) (d n : Z) (m m' : mem) : Prop :=
  forall a : word, aclient live frames sp (bv_unsigned a) -> ~ (d <= bv_unsigned a < d + n) -> m' a = m a.

Definition rng_class (RT : rt_sig) (Σ : rts RT) (s n : Z) : Prop :=
  (exists p k, In (p, k) (rt_live RT Σ) /\ p <= s /\ s + n <= p + k)
  \/ (exists f k, In (f, k) (rt_frames RT Σ) /\ f <= s /\ s + n <= f + fs_size k - 8)
  \/ (rt_sp0 RT Σ - STACK_WIN + 64 <= s /\ s + n <= USTACK_TOP - 10)
  \/ (0x10000 <= s /\ s + n <= SEGTOP_A).

Definition call_ok (RT : rt_sig) (Σ : rts RT) (m : mem) (sp : word) (lo : Z) : Prop :=
  stk asegs m lo (bv_unsigned sp) /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ lo + RT_STACK <= bv_unsigned sp
  /\ bv_unsigned sp + 16 <= USTACK_TOP /\ bv_unsigned sp mod 16 = 0.

Definition unwind_ok (ra s0 sp : word) : Prop :=
  In (bv_unsigned ra) ALLOC_RAS
  /\ (bv_unsigned s0 < bv_unsigned sp \/ bv_unsigned s0 mod 8 <> 0 \/ 2^63 <= bv_unsigned s0).

Definition unwind_ch (m : mem) (ra s0 sp : word) : Prop :=
  exists ras, In (bv_unsigned ra :: ras) SITE_TRACES /\ uw_chain USTACK_TOP m (bv_unsigned sp) (bv_unsigned s0) ras.

Lemma unwind_ok_ch : forall (m : mem) ra s0 sp, unwind_ok ra s0 sp -> unwind_ch m ra s0 sp.
Proof.
  intros m ra s0 sp (Hin & Ho). exists []. split.
  - unfold SITE_TRACES. apply in_or_app. left. apply (in_map (fun r : Z => [r]) ALLOC_RAS (bv_unsigned ra) Hin).
  - cbn [uw_chain]. unfold fp_stop. lia.
Qed.

Definition entry_st (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (pc : Z) (m : mem) : machine_state :=
  MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
     F (Z_to_bv 64 pc) fc None m (seg_rom asegs).

Definition ret_st (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v : word) (m' : mem) (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32),
    ms = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 v a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F' (ret_pc ra) fc' None m' (seg_rom asegs).

Definition rt_after (RT : rt_sig) (Σ' : rts RT) (sp lo : Z) (m m' : mem) : Prop :=
  ART RT Σ' m' /\ mem_inv asegs m' /\ wmono asegs m m' /\ stk asegs m' lo sp.

Definition rt_after_f (RT : rt_sig) (Σ' : rts RT) (sp lo : Z) (m m' : mem) : Prop :=
  ART RT Σ' m' /\ mem_inv asegs m' /\ stk asegs m' lo sp.

Lemma rt_after_f_of : forall RT Σ' sp lo m m', rt_after RT Σ' sp lo m m' -> rt_after_f RT Σ' sp lo m m'.
Proof.
ltac2:(KReplay.run1 (kr_t_RT_iface ()) [] "h01Hh12H1h22H2h32H4h42RTh52_Hh62loh71mh82m'h92sph:3Σ'p;1p;6p;3p;2p;4g00mLj1>Tg003^j13Tg00=fj18Tg00Z5j17Tg00ZXj1=Tg00nij6:Tg010Kj35Tg011hj24Tg00b<R0j20Tg013Fj66Tg00cPj49Tg014jj3<Tg016Hj4;Tg017dR1f1R2f0R33<p=2P1f2R4P2P3C;p=1g019C%>3g00D4R5g00DR#3#3#3R6#3#3#3#8#7%86#7#=[R6f5R7f4R8f3R9P4P2P3E:P0f6R:?57214121242A1298'0'0f7R;P:P7P8P9P4E6P3f8R4?5;914181278A18:;'0'0P0141712:7A17;4'0f;R8f:R9f9R<P4P;P:E6P3141;12<4A1498'0P0129<f<R091<8f?R4f>R;f=R:P0P8P9E6P31208A10;4fBfA;5:141:R1f@91:4R:'0P<P1P:P7P3C9C9W3W5P2P3O2n2001000000120000000W0W2P2P3O2n2001000000120000000W0W1P2P3O2n2001000000120000000W0X86W7X65W9W:W4o"). Qed.

Definition icpt_post (RT : rt_sig) (Σ : rts RT) (PMc : Model -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v : word) (lo d n : Z) (m : mem) (Q : mem -> Prop) : config -> Prop :=
  ASTA RT Σ PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms
                    /\ rt_after RT Σ (bv_unsigned sp) lo m m'
                    /\ rt_pres_ex (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) d n m m' /\ Q m').

Section Contracts.
Variable RT : rt_sig.

Definition malloc_post (Σ : rts RT) (PMc : Model -> Prop) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (n lo : Z) (m : mem) : config -> Prop :=
  fun c => exists (Σ' : rts RT) (p : Z),
    ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 p) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) m m'
         /\ wr_at asegs m' p n /\ acc asegs m' p n) c
    /\ rt_live RT Σ' = (p, n) :: rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
    /\ rt_credit RT Σ' = rt_credit RT Σ - mcost n /\ 0 < p /\ p mod 16 = 0 /\ p + n < USTACK_TOP.

Definition malloc_contract : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (n lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  1 <= n <= 0x8000000 -> a0 = Z_to_bv 64 n -> tp = Z_to_bv 64 0x5f8958 ->
  Z.of_nat (length (rt_live RT Σ)) < LIVE_MAX -> mcost n <= rt_credit RT Σ ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo -> unwind_ch m ra s0 sp ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_malloc m)))
            (malloc_post Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 n lo m).

Definition malloc_contract_ok : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (n lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  1 <= n <= 0x8000000 -> a0 = Z_to_bv 64 n -> tp = Z_to_bv 64 0x5f8958 ->
  Z.of_nat (length (rt_live RT Σ)) < LIVE_MAX -> mcost n <= rt_credit RT Σ ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo -> unwind_ok ra s0 sp ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_malloc m)))
            (malloc_post Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 n lo m).

Lemma malloc_contract_ok_of : malloc_contract -> malloc_contract_ok.
Proof.
ltac2:(KReplay.kr_revert (); Std.exact_no_check (KReplay.decode (KReplay.kr_secs ["Contracts"]) "p% p/c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface?malloc_contractp/c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface3rtsp,2RTS  O1p/I4ELinuxProcessSemantics?LinuxProcessSem5State5Model00p-0[p/I45stdpp9bitvector;definitions2bv00S !p/K47Corelib7Numbers7BinNums1N02S #p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1S $O1S %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %p/C4ELinuxProcessSemantics5Riscv7Prelude5bvmapQ #p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1Q %O2Q !Q #p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1Q %p/I47Corelib4Init9Datatypes6option00Q !Q #p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1[p/I47Corelib7Numbers7BinNums1Z00S #Q #p/c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9fdfs_onlyfTO1p/C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS:mat_stablefUO1p/I47Corelib4Init5Logic3and00p/C56Stdlib6ZArith6BinInt1Z2leS !p/K47Corelib7Numbers7BinNums1Z02S &p/K47Corelib7Numbers7BinNums8positive03O1f3O2Q !f3Q &p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O2O2p/I47Corelib4Init5Logic2eq00S 'Q %fMp/C45stdpp9bitvector;definitions7Z_to_bvS (Q $f4O2O3Q 'Q %fTQ (Q $Q &p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O2O3p/C56Stdlib6ZArith6BinInt1Z2ltp/C56Stdlib6ZArith6BinInt1Z6of_natp/C47Corelib4Init9Datatypes6lengthp/I47Corelib4Init9Datatypes4prod00Q #Q #O2p/c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface7rt_liveQ  fZO2O2O1p/c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface8LIVE_MAXO2Q !p/c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface5mcostf7O1p/c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9rt_creditQ  f[O2O2p/c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface3ARTQ  f\f9O3p/C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invp/C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5asegsf:O2p/c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface7call_okQ  f^f;f[f9O5p/c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9unwind_okf]fVf\O3faf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1p/c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface<unwind_ok_chf=f^fWf]f0O5OaUUUUUUUUUUUh02loW0h01nW0h01mW0h02fcW0h01FW0h02t6W0h02t5W0h02t4W0h02t3W0h03s11W0h03s10W0h02s9W0h02s8W0h02s7W0h02s6W0h02s5W0h02s4W0h02s3W0h02s2W0h02a7W0h02a6W0h02a5W0h02a4W0h02a3W0h02a2W0h02a1W0h02a0W0h02s1W0h02s0W0h02t2W0h02t1W0h02t0W0h02tpW0h02gpW0h02spW0h02raW0h03PMcW0h02ΣW0p/c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_ifaceBmalloc_contract_okeh01HW0o")). Qed.

Definition live_remove (p : Z) (live : list (Z * Z)) : list (Z * Z) := filter (fun e => negb (fst e =? p)) live.

Definition free_post (Σ : rts RT) (PMc : Model -> Prop) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (p lo : Z) (m : mem) : config -> Prop :=
  fun c => exists (Σ' : rts RT) (v : word),
    ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms
         /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RT Σ') (rt_frames RT Σ) (bv_unsigned sp) m m') c
    /\ rt_live RT Σ' = live_remove p (rt_live RT Σ) /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
    /\ rt_credit RT Σ' = rt_credit RT Σ.

Definition free_contract : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (p n lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  In (p, n) (rt_live RT Σ) -> a0 = Z_to_bv 64 p -> tp = Z_to_bv 64 0x5f8958 ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo -> unwind_ch m ra s0 sp ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_free m)))
            (free_post Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 p lo m).

Definition free_contract_ok : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (p n lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  In (p, n) (rt_live RT Σ) -> a0 = Z_to_bv 64 p -> tp = Z_to_bv 64 0x5f8958 ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo -> unwind_ok ra s0 sp ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_free m)))
            (free_post Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 p lo m).

Lemma free_contract_ok_of : free_contract -> free_contract_ok.
Proof.
ltac2:(KReplay.kr_revert (); Std.exact_no_check (KReplay.decode (KReplay.kr_secs ["Contracts"]) "p% p/c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface=free_contractp/c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface3rtsp,2RTS  O1p/I4ELinuxProcessSemantics?LinuxProcessSem5State5Model00p-0[p/I45stdpp9bitvector;definitions2bv00S !p/K47Corelib7Numbers7BinNums1N02S #p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1S $O1S %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %p/C4ELinuxProcessSemantics5Riscv7Prelude5bvmapQ #p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1Q %O2Q !Q #p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1Q %p/I47Corelib4Init9Datatypes6option00Q !Q #p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1[p/I47Corelib7Numbers7BinNums1Z00S #Q #Q #p/c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9fdfs_onlyfUO1p/C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS:mat_stablefVO1p/C46Stdlib5Lists4List2Inp/I47Corelib4Init9Datatypes4prod00Q #Q #O2p/K47Corelib4Init9Datatypes4prod01Q #Q #f4f3O4p/c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface7rt_liveQ  fXO2O3p/I47Corelib4Init5Logic2eq00S #Q %fNp/C45stdpp9bitvector;definitions7Z_to_bvS !Q $f5O2O3Q #Q %fUQ !Q $p/K47Corelib7Numbers7BinNums1Z02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O2O3p/c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface3ARTQ  f[f8O3p/C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invp/C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5asegsf9O2p/c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface7call_okQ  f]f:fZf7O5p/c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9unwind_okf\fUf[O3f`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1p/c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface<unwind_ok_chf<f]fVf\f0O5O`UUUUUUUUUh02loW0h01nW0h01pW0h01mW0h02fcW0h01FW0h02t6W0h02t5W0h02t4W0h02t3W0h03s11W0h03s10W0h02s9W0h02s8W0h02s7W0h02s6W0h02s5W0h02s4W0h02s3W0h02s2W0h02a7W0h02a6W0h02a5W0h02a4W0h02a3W0h02a2W0h02a1W0h02a0W0h02s1W0h02s0W0h02t2W0h02t1W0h02t0W0h02tpW0h02gpW0h02spW0h02raW0h03PMcW0h02ΣW0p/c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface@free_contract_okeh01HW0o")). Qed.

Definition free_null_contract : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = Z_to_bv 64 0 -> tp = Z_to_bv 64 0x5f8958 ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo -> unwind_ch m ra s0 sp ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_free m)))
            (fun c => exists v, icpt_post RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v lo 0 0 m (fun _ => True) c).

Definition free_null_contract_ok : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = Z_to_bv 64 0 -> tp = Z_to_bv 64 0x5f8958 ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo -> unwind_ok ra s0 sp ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_free m)))
            (fun c => exists v, icpt_post RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v lo 0 0 m (fun _ => True) c).

Lemma free_null_contract_ok_of : free_null_contract -> free_null_contract_ok.
Proof.
ltac2:(KReplay.kr_revert (); Std.exact_no_check (KReplay.decode (KReplay.kr_secs ["Contracts"]) "p% p/c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_ifaceBfree_null_contractp/c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface3rtsp,2RTS  O1p/I4ELinuxProcessSemantics?LinuxProcessSem5State5Model00p-0[p/I45stdpp9bitvector;definitions2bv00S !p/K47Corelib7Numbers7BinNums1N02S #p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1S $O1S %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %Q %p/C4ELinuxProcessSemantics5Riscv7Prelude5bvmapQ #p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1Q %O2Q !Q #p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1Q %p/I47Corelib4Init9Datatypes6option00Q !Q #p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1[p/I47Corelib7Numbers7BinNums1Z00p/c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9fdfs_onlyfSO1p/C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS:mat_stablefTO1p/I47Corelib4Init5Logic2eq00S #Q %fKp/C45stdpp9bitvector;definitions7Z_to_bvS !Q $p/K47Corelib7Numbers7BinNums1Z01O2O3Q #Q %fRQ !Q $p/K47Corelib7Numbers7BinNums1Z02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O2O3p/c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface3ARTQ  fXf5O3p/C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invp/C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5asegsf6O2p/c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface7call_okQ  fZf7fWf6O5p/c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9unwind_okfYfRfXO3f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1p/c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface<unwind_ok_chf9fZfSfYf0O5O]UUUUUUUUh02loW0h01mW0h02fcW0h01FW0h02t6W0h02t5W0h02t4W0h02t3W0h03s11W0h03s10W0h02s9W0h02s8W0h02s7W0h02s6W0h02s5W0h02s4W0h02s3W0h02s2W0h02a7W0h02a6W0h02a5W0h02a4W0h02a3W0h02a2W0h02a1W0h02a0W0h02s1W0h02s0W0h02t2W0h02t1W0h02t0W0h02tpW0h02gpW0h02spW0h02raW0h03PMcW0h02ΣW0p/c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_ifaceEfree_null_contract_okeh01HW0o")). Qed.

Definition calloc_post (Σ : rts RT) (PMc : Model -> Prop) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (n lo : Z) (m : mem) : config -> Prop :=
  fun c => exists (Σ' : rts RT) (p : Z),
    ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 p) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) m m'
         /\ wr_at asegs m' p n /\ acc asegs m' p n /\ bytes_at asegs m' p (repeat (Z_to_bv 8 0) (Z.to_nat n))) c
    /\ rt_live RT Σ' = (p, n) :: rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
    /\ rt_credit RT Σ' = rt_credit RT Σ - mcost n /\ 0 < p /\ p mod 16 = 0 /\ p + n < USTACK_TOP.

Definition calloc_contract : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (k sz lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  0 <= k < 2^64 -> 0 <= sz < 2^64 -> 1 <= k * sz <= 64512 ->
  a0 = Z_to_bv 64 k -> a1 = Z_to_bv 64 sz -> tp = Z_to_bv 64 0x5f8958 ->
  Z.of_nat (length (rt_live RT Σ)) < LIVE_MAX -> mcost (k * sz) <= rt_credit RT Σ ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo -> unwind_ch m ra s0 sp ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_calloc m)))
            (calloc_post Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (k * sz) lo m).

Definition checked_src (Σ : rts RT) (m : mem) (sp : word) (lo s n : Z) : Prop :=
  (0 < n -> acc asegs m s n /\ rng_class RT Σ s n) /\ (s + n <= lo \/ bv_unsigned sp <= s).

Definition checked_dst (Σ : rts RT) (m : mem) (sp : word) (d n : Z) : Prop :=
  (0 < n -> acc asegs m d n /\ rng_class RT Σ d n)
  /\ (forall i, 0 <= i < n -> aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (d + i)) /\ wr_at asegs m d n.

Definition memcpy_icontract (entry : Z) : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (d s : Z) (bs : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = Z_to_bv 64 d -> a1 = Z_to_bv 64 s -> a2 = Z_to_bv 64 (Z.of_nat (length bs)) ->
  0 <= d <= 2^47 -> 0 <= s <= 2^47 -> Z.of_nat (length bs) < 2^40 -> bytes_at asegs m s bs ->
  checked_src Σ m sp lo s (Z.of_nat (length bs)) -> checked_dst Σ m sp d (Z.of_nat (length bs)) ->
  (d + Z.of_nat (length bs) <= s \/ s + Z.of_nat (length bs) <= d) ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc entry m)))
    (icpt_post RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 d) lo d (Z.of_nat (length bs)) m
               (fun m' => bytes_at asegs m' d bs)).

Definition memset_icontract (entry : Z) : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (d n : Z) (c : byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = Z_to_bv 64 d -> a1 = Z_to_bv 64 (bv_unsigned c) -> a2 = Z_to_bv 64 n ->
  0 <= d <= 2^47 -> 0 <= n < 2^40 -> checked_dst Σ m sp d n ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc entry m)))
    (icpt_post RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 d) lo d n m
               (fun m' => bytes_at asegs m' d (repeat c (Z.to_nat n)))).

Definition memchr_icontract : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (s cz n : Z) (buf : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = Z_to_bv 64 s -> a1 = Z_to_bv 64 cz -> a2 = Z_to_bv 64 n ->
  0 < s <= 2^47 -> 0 <= cz < 256 -> 0 <= n < 2^40 -> bytes_at asegs m s buf -> memchr_ok s cz n buf ->
  (s + Z.of_nat (length buf) <= lo \/ bv_unsigned sp <= s)   ->
  checked_src Σ m sp lo s (memchr_chk cz n buf) ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_memchr m)))
    (icpt_post RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 (memchr_res s cz n buf)) lo 0 0 m
               (fun _ => True)).

Definition strlen_icontract : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (s : Z) (str slack : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = Z_to_bv 64 s ->
  bytes_at asegs m s (str ++ Z_to_bv 8 0 :: slack) -> ~ In (Z_to_bv 8 0) str -> Z.of_nat (length str) < 2^40 ->
  (- (s + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack) ->
  0 < s <= 2^47 -> (s + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= lo \/ bv_unsigned sp <= s) ->
  checked_src Σ m sp lo s (Z.of_nat (length str) + 1) ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_strlen m)))
    (icpt_post RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 (Z.of_nat (length str))) lo 0 0 m
               (fun _ => True)).

Definition strnlen_icontract : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (s n : Z) (buf : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = Z_to_bv 64 s -> a1 = Z_to_bv 64 n ->
  0 < s <= 2^47 -> 0 <= n < 2^40 -> bytes_at asegs m s buf -> strnlen_ok s n buf ->
  (s + Z.of_nat (length buf) <= lo \/ bv_unsigned sp <= s)   ->
  checked_src Σ m sp lo s (strnlen_chk n buf) ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_strnlen m)))
    (icpt_post RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 (strnlen_res n buf)) lo 0 0 m
               (fun _ => True)).

Definition stack_malloc_contract (k : nat) : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> (k = 0 \/ k = 2 \/ k = 1)%nat -> tp = Z_to_bv 64 0x5f8958 ->
  (length (rt_frames RT Σ) < FRAMES_MAX)%nat -> 1 <= rt_credit RT Σ ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc (e_stack_malloc k) m)))
    (fun c => exists (Σ' : rts RT) (f : Z),
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 f) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) m m'
         /\ wr_at asegs m' f (fs_size k - 8) /\ wr_at asegs m' (shad f) (fs_size k / 8)) c
       /\ rt_frames RT Σ' = (f, k) :: rt_frames RT Σ /\ rt_live RT Σ' = rt_live RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ' = rt_credit RT Σ - 1 /\ 0 < f /\ f mod 64 = 0 /\ f + fs_size k < USTACK_TOP).

Definition set_shadow_contract (v : Z) : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (d n : Z) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> In v set_shadow_vals -> a0 = Z_to_bv 64 d -> a1 = Z_to_bv 64 n ->
  0 <= n < 2^20 -> (forall i, 0 <= i < n -> in_fframe_shadow (rt_frames RT Σ) (d + i)) -> wr_at asegs m d n ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc (e_set_shadow v) m)))
    (fun c => exists v0, icpt_post RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v0 lo d n m
               (fun m' => bytes_at asegs m' d (repeat (Z_to_bv 8 v) (Z.to_nat n))) c).

Definition client_consts (m : mem) : Prop :=
  ro_cells asegs m g_GOT_shadow_offset_cell [C8 (Z_to_bv 64 g_shadow_memory_dynamic_address)]
  /\ ro_cells asegs m g_shadow_memory_dynamic_address [C8 (Z_to_bv 64 SHB)]
  /\ ro_cells asegs m g_GOT_detect_uar [C8 (Z_to_bv 64 g_detect_stack_use_after_return)]
  /\ ro_cells asegs m g_detect_stack_use_after_return [C4 (Z_to_bv 64 1)].

Definition ACC_LITS : list (Z * Z) :=
  [(0x20f80, 4); (0x20fa0, 14); (0x20fc0, 12); (0x20fe0, 21); (0x21020, 41); (0x21080, 11); (0x210a0, 12); (0x210c0, 22); (0x21100, 18); (0x21140, 11); (0x21160, 23); (0x21220, 16); (0x21240, 11); (0x21260, 1); (0x21280, 11); (0x212a0, 13); (0x212c0, 11); (0x212e0, 20); (0x21320, 13); (0x21340, 21); (0x213c0, 1024); (0x218c0, 4096); (0x22d00, 512); (0x22f80, 256); (0x230c0, 1152); (0x23660, 120); (0x23700, 116); (0x237a0, 120); (0x23840, 76); (0x238c0, 19); (0x23900, 116); (0x239a0, 120); (0x23b00, 38); (0x23b60, 23); (0x23ba0, 27); (0x23be0, 20); (0x23c20, 25); (0x23c60, 20); (0x23ca0, 19); (0x23ce0, 29); (0x23d20, 36); (0x23d80, 25); (0x23dc0, 26); (0x23e00, 37); (0x23e60, 28); (0x23ea0, 22); (0x23ee0, 28); (0x23f20, 22); (0x23f60, 30); (0x23fa0, 21); (0x23fe0, 23); (0x241e0, 2048); (0x24be0, 128); (0x24060, 62); (0x240c0, 62); (0x24120, 64); (0x24180, 64); (0x24cc0, 30); (0x24d00, 22); (0x24d40, 28)].

Record art_facts : Prop := mkAF {
  af_client_consts : forall Σ m, ART RT Σ m -> client_consts m;

  af_frame : forall Σ (m m' : mem) (sp : Z), ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= sp ->
    (forall a : word, ~ aclient (rt_live RT Σ) (rt_frames RT Σ) sp (bv_unsigned a) -> m' a = m a) ->
    wmono asegs m m' -> ART RT Σ m';

  af_with_fds : forall Σ mo fds, ARTM RT Σ mo -> ARTM RT Σ (with_fds fds mo);
  af_mat_stable : forall Σ, mat_stable (ARTM RT Σ);

  af_acc_live : forall Σ m p n, ART RT Σ m -> In (p, n) (rt_live RT Σ) -> wr_at asegs m p n /\ acc asegs m p n;

  af_live_slack : forall Σ m p n, ART RT Σ m -> In (p, n) (rt_live RT Σ) ->
    exists slack, bytes_at asegs m (p + n) slack /\ (- (p + n)) mod 8 <= Z.of_nat (length slack)
      /\ p + n + Z.of_nat (length slack) <= rt_sp0 RT Σ - STACK_WIN;

  af_acc_stack : forall Σ m a n, ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= a -> a + n <= USTACK_TOP -> acc asegs m a n;

  af_acc_static : forall Σ m a n, ART RT Σ m -> 0 <= a ->
    (forall i, 0 <= i < n -> client_static (a + i) /\ ~ (0xc1110 <= a + i < 0xc2250)) -> acc asegs m a n;

  af_live_range : forall Σ m p n, ART RT Σ m -> In (p, n) (rt_live RT Σ) ->
    0 < p /\ p + n <= rt_sp0 RT Σ - STACK_WIN /\ (p + n <= 0x10000 \/ SEGTOP_A <= p);
  af_live_disj : forall Σ m p1 n1 p2 n2 l1 l2, ART RT Σ m -> rt_live RT Σ = l1 ++ (p1, n1) :: l2 -> In (p2, n2) (l1 ++ l2) ->
    p1 + n1 <= p2 \/ p2 + n2 <= p1;
  af_frames_range : forall Σ m f k, ART RT Σ m -> In (f, k) (rt_frames RT Σ) ->
    0 < f /\ f + fs_size k <= rt_sp0 RT Σ - STACK_WIN /\ (f + fs_size k <= 0x10000 \/ SEGTOP_A <= f)
    /\ forall p n, In (p, n) (rt_live RT Σ) -> f + fs_size k <= p \/ p + n <= f;
  af_sp0_range : forall Σ m, ART RT Σ m -> SEGTOP_A + STACK_WIN <= rt_sp0 RT Σ <= USTACK_TOP;

  af_sp0_win : forall Σ m, ART RT Σ m -> 0x7fff80000000 <= rt_sp0 RT Σ;

  af_frame_release : forall Σ (m : mem) f k fr, ART RT Σ m -> rt_frames RT Σ = (f, k) :: fr ->
    exists (Σ' : rts RT) (fl : Z), rw_cells asegs m fl [C1 (Z_to_bv 8 1)]
      /\ ~ aclient (rt_live RT Σ) (rt_frames RT Σ) USTACK_TOP fl

      /\ 0 < fl /\ fl + 1 <= rt_sp0 RT Σ - STACK_WIN

      /\ ro_cells asegs m (f + fs_size k - 8) [C8 (Z_to_bv 64 fl)]
      /\ forall m', munch [(fl, fl + 1)] m m' -> wmono asegs m m' -> rw_cells asegs m' fl [C1 (Z_to_bv 8 0)] ->
           ART RT Σ' m' /\ rt_frames RT Σ' = fr /\ rt_live RT Σ' = rt_live RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
           /\ rt_credit RT Σ' = rt_credit RT Σ /\ rt_allow RT Σ' = rt_allow RT Σ /\ (forall mo, ARTM RT Σ mo -> ARTM RT Σ' mo);

  af_frames_align : forall Σ m f k, ART RT Σ m -> In (f, k) (rt_frames RT Σ) -> f mod 64 = 0 /\ SEGTOP_A <= f;
  af_frames_disj : forall Σ m f1 k1 f2 k2 l1 l2, ART RT Σ m -> rt_frames RT Σ = l1 ++ (f1, k1) :: l2 -> In (f2, k2) (l1 ++ l2) ->
    f1 + fs_size k1 <= f2 \/ f2 + fs_size k2 <= f1;
  af_fshadow_apart : forall Σ m f k, ART RT Σ m -> In (f, k) (rt_frames RT Σ) ->
    (forall p n, In (p, n) (rt_live RT Σ) -> p + n <= shad f \/ shad (f + fs_size k) <= p)
    /\ (forall f' k', In (f', k') (rt_frames RT Σ) -> f' + fs_size k' <= shad f \/ shad (f + fs_size k) <= f');

  af_got_lib : forall Σ m, ART RT Σ m ->
    ro_cells asegs m 0xbd4c8 [C8 (Z_to_bv 64 0xbc580)] /\ ro_cells asegs m 0xbd4e0 [C8 (Z_to_bv 64 0x618998)];

  af_acc_lits : forall Σ m, ART RT Σ m -> Forall (fun r => acc asegs m (fst r) (snd r)) ACC_LITS;

  af_frames_hi : forall Σ m f k, ART RT Σ m -> In (f, k) (rt_frames RT Σ) -> f + fs_size k <= 0x7fff7000 \/ 0x10007fff8000 <= f
}.

Record rt_contracts : Prop := mkRTC {
  rc_malloc : malloc_contract;
  rc_free : free_contract;
  rc_free_null : free_null_contract;
  rc_calloc : calloc_contract;
  rc_memcpy : memcpy_icontract e_memcpy;
  rc_asan_memcpy : memcpy_icontract e_asan_memcpy;
  rc_memset : memset_icontract e_memset;
  rc_asan_memset : memset_icontract e_asan_memset;
  rc_memchr : memchr_icontract;
  rc_strlen : strlen_icontract;
  rc_strnlen : strnlen_icontract;
  rc_stack_malloc_0 : stack_malloc_contract 0;
  rc_stack_malloc_2 : stack_malloc_contract 2;
  rc_stack_malloc_1 : stack_malloc_contract 1;
  rc_set_shadow : forall v, In v set_shadow_vals -> set_shadow_contract v;
  rc_facts : art_facts
}.

End Contracts.

Definition PMfd (F0 : list (word * FdEntry)) (fs0 : Fs) : Model -> Prop := fun mo => m_fds mo = F0 /\ m_fs mo = fs0.

Lemma PMfd_fdfs_only : forall F0 fs0, fdfs_only (PMfd F0 fs0).
Proof.
ltac2:(KReplay.run1 (kr_t_RT_iface ()) [] "h02E1h12E2h22F0h31Hh42H1h52H2h63fs0h72moh83mo'p;1p;2p;3p;6p;4g003^j12Tg00=fj1<Tg00Z5j17Tg01?=j26Tg009Sj1;Tg01Saj11Tg005Zj30Tg01TUj13Tg01UHj34j29Tg00Xij65Tg00cPj48Tg01;Qj1:Tg00DR#2#2#2#2#2#2#<#7g01Vf'6#;R0g00YGR1g01HQR2f0R3#1f1R4#1500%34f2#3501f5R5f4R6f334g00b<%16f6R7500%36=015f7R8?476P3%17f8R6500%38R9=016%18R8f:R:500f9R;9019P0P8%16P:P7P4E5P1P9%36P;P5P3E5C8W5W4P4P3O2n2001000000120000000W3W1W0X82W71943#:eW6W2o"). Qed.

Definition rt_pres_fp (live : list (Z * Z)) (frames : list (Z * nat)) (sp : Z) (W : list (Z * Z)) (m m' : mem) : Prop :=
  forall a : word, aclient live frames sp (bv_unsigned a) -> outside W (bv_unsigned a) -> m' a = m a.

Definition errno_cell (tp : word) : Z := bv_unsigned tp - 164.

Definition FMT_usage : Z := 0x158af.
Definition FMT_cannot_open : Z := 0x1d843.
Definition FMT_read_error : Z := 0x1d858.
Definition FMT_too_big : Z := 0x1977c.
Definition FMT_emit : Z := 0x14826.

Definition STDERR_FILE : Z := 0xc0e10.

Inductive fp_case : Type :=
| FPusage (argv0 : Z) (s : list byte)
| FPcannot_open (path : Z) (s : list byte)
| FPread_error (path : Z) (s : list byte)
| FPtoo_big.

Definition fp_fmt (c : fp_case) : Z :=
  match c with FPusage _ _ => FMT_usage | FPcannot_open _ _ => FMT_cannot_open
             | FPread_error _ _ => FMT_read_error | FPtoo_big => FMT_too_big end.
Definition fp_arg (c : fp_case) : Z :=
  match c with FPusage a _ | FPcannot_open a _ | FPread_error a _ => a | FPtoo_big => 67108864 end.

Definition fp_str (c : fp_case) : option (Z * list byte) :=
  match c with FPusage a s | FPcannot_open a s | FPread_error a s => Some (a, s) | FPtoo_big => None end.

Definition fp_msg (c : fp_case) : list Z :=
  match c with
  | FPusage _ s => msg_usage (map bv_unsigned s)
  | FPcannot_open _ s => msg_cannot_open (map bv_unsigned s)
  | FPread_error _ s => msg_read_error (map bv_unsigned s)
  | FPtoo_big => msg_too_big
  end.

Definition so_lines (k : nat) : stdout_st := mkStdout true (zeros_out k) false false.

Definition io_ssp (m : mem) : Prop :=
  exists g : word, ro_cells asegs m 0xbd4e0 [C8 (Z_to_bv 64 0x618998)] /\ ro_cells asegs m 0x618998 [C8 g].

Section IO.
Variable RT : rt_sig.

Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.

Variable IO_FP : list (Z * Z).

Definition read_icontract_file : Prop :=
  forall (Σ : rts RT) F0 fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (fd buf count : Z) p off data (lo : Z),
  a0 = Z_to_bv 64 fd -> a1 = Z_to_bv 64 buf -> a2 = Z_to_bv 64 count ->
  buf = g_read_stage   ->
  3 <= fd < 2^32 -> 0 < count <= 65536 -> 0 < buf -> buf + count <= SEGTOP_A -> checked_dst RT Σ m sp buf count ->
  fd_lookup F0 (Z_to_bv 64 fd) = Some (FdFile p off) -> fs_lookup fs0 p = Some data ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  let bs := file_read data off (Z_to_bv 64 count) in
  cps asegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                                    s10 s11 t3 t4 t5 t6 F fc e_read m)))
    (ASTA RT Σ (PMfd (fd_insert F0 (Z_to_bv 64 fd) (FdFile p (off + len_word bs)%bv)) fs0)
       (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (len_word bs) m' ms
          /\ rt_after RT Σ (bv_unsigned sp) lo m m'
          /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(buf, buf + Z.of_nat (length bs))] m m'
          /\ bytes_at asegs m' buf bs)).

Definition read_icontract_dir : Prop :=
  forall (Σ : rts RT) F0 fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (fd buf count : Z) (lo : Z),
  a0 = Z_to_bv 64 fd -> a1 = Z_to_bv 64 buf -> a2 = Z_to_bv 64 count ->
  buf = g_read_stage   ->
  3 <= fd < 2^32 -> 0 < count <= 65536 -> 0 < buf -> buf + count <= SEGTOP_A -> checked_dst RT Σ m sp buf count ->
  fd_lookup F0 (Z_to_bv 64 fd) = Some FdDir ->
  (forall i, 0 <= i < 4 -> client_static (errno_cell tp + i)) ->
  tp = Z_to_bv 64 0x5f8958 -> (exists v, rw_cells asegs m (errno_cell tp) [C4 v]) ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  cps asegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                                    s10 s11 t3 t4 t5 t6 F fc e_read m)))
    (ASTA RT Σ (PMfd F0 fs0)
       (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 (-1)) m' ms
          /\ rt_after RT Σ (bv_unsigned sp) lo m m'
          /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(errno_cell tp, errno_cell tp + 4)] m m')).

Definition fprintf_stderr_icontract : Prop :=
  forall (Σ : rts RT) F0 fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (c : fp_case) (errp : Z) (lo : Z),
  a0 = Z_to_bv 64 errp -> a1 = Z_to_bv 64 (fp_fmt c) -> a2 = Z_to_bv 64 (fp_arg c) ->
  errp = STDERR_FILE ->
  (forall a s, fp_str c = Some (a, s) -> bytes_at asegs m a (s ++ [Z_to_bv 8 0]) /\ ~ In (Z_to_bv 8 0) s
       /\ Z.of_nat (length s) < 131072 /\ checked_src RT Σ m sp lo a (Z.of_nat (length s) + 1)

       /\ bv_unsigned sp <= a
       /\ exists slack, bytes_at asegs m (a + Z.of_nat (length s) + 1) slack
            /\ (- (a + Z.of_nat (length s) + 1)) mod 8 <= Z.of_nat (length slack)
            /\ a + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= USTACK_TOP - 8) ->
  fd_lookup F0 (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) ->
  ERR_rep m -> io_ssp m ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  cpsE asegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                                     s10 s11 t3 t4 t5 t6 F fc e_fprintf m)))
    (evw 2 (fp_msg c))
    (ASTA RT Σ (PMfd F0 fs0)
       (fun ms => exists v m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms
          /\ rt_after RT Σ (bv_unsigned sp) lo m m' /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) IO_FP m m'
          /\ ERR_rep m' /\ (forall so, OUT_rep so m -> OUT_rep so m'))).

Definition fwrite_stderr_icontract : Prop :=
  forall (Σ : rts RT) F0 fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (sa : Z) (s : list byte) (errp : Z) (lo : Z),
  a0 = Z_to_bv 64 sa -> a1 = Z_to_bv 64 (Z.of_nat (length s)) -> a2 = Z_to_bv 64 1 -> a3 = Z_to_bv 64 errp ->
  errp = STDERR_FILE -> 0 < Z.of_nat (length s) <= 64 ->
  (sa = 0x1f9fb \/ sa = 0x158c0)   ->
  bytes_at asegs m sa s -> checked_src RT Σ m sp lo sa (Z.of_nat (length s)) ->
  fd_lookup F0 (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) ->
  ERR_rep m -> io_ssp m ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  cpsE asegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                                     s10 s11 t3 t4 t5 t6 F fc e_fwrite m)))
    (evw 2 (map bv_unsigned s))
    (ASTA RT Σ (PMfd F0 fs0)
       (fun ms => exists v m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms
          /\ rt_after RT Σ (bv_unsigned sp) lo m m' /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) IO_FP m m'
          /\ ERR_rep m' /\ (forall so, OUT_rep so m -> OUT_rep so m'))).

Definition emit0_out (so : stdout_st) : list Z := if so_first so then [48; 10] else [].
Definition emit0_next (so : stdout_st) : stdout_st :=
  if so_first so then so_lines 0 else mkStdout true (so_buf so ++ [48; 10]) false false.

Definition vprintf_emit0_icontract : Prop :=
  forall (Σ : rts RT) F0 fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (so : stdout_st) (ap : Z) (lo : Z),
  a0 = Z_to_bv 64 FMT_emit -> a1 = Z_to_bv 64 ap ->
  rw_cells asegs m ap [C8 (Z_to_bv 64 0)]   ->
  ap = bv_unsigned sp + 24   ->
  (so = stdout_init \/ exists k, (k < 500)%nat /\ so = so_lines k) ->
  fd_lookup F0 (Z_to_bv 64 1) = Some (FdChannel (Z_to_bv 64 1)) ->
  OUT_rep so m -> io_ssp m ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  cpsE asegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                                     s10 s11 t3 t4 t5 t6 F fc e_vprintf m)))
    (evw 1 (emit0_out so))
    (ASTA RT Σ (PMfd F0 fs0)
       (fun ms => exists v m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms
          /\ rt_after RT Σ (bv_unsigned sp) lo m m' /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) IO_FP m m'
          /\ OUT_rep (emit0_next so) m' /\ (ERR_rep m -> ERR_rep m'))).

Record io_contracts : Prop := mkIOC {
  ioc_read_file : read_icontract_file;
  ioc_read_dir : read_icontract_dir;
  ioc_fprintf : fprintf_stderr_icontract;
  ioc_fwrite : fwrite_stderr_icontract;
  ioc_vprintf : vprintf_emit0_icontract
}.

End IO.
