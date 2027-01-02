(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the whole-run lemmas (drain_obs_iff, drain_no_error, drain_omni_corun, drain_omni_cosafe and the two equivalence lemmas) take the premise that the launch has a reader on stdout and the initial state with the whole input, the mmap base and the vDSO run state, the corun and cosafe lemmas are stated at the configuration (OmniRun.coexec, OmniRun.cosafe), and the equivalence lemmas run on the launch's run_segments, as LPS 727298f3's theories/Common/DrainSim.v has them; the documentation comments are written out. *)
(* Modified by Theorem Labs, 2026-11: made from projects/cjson/cjson_read_fuzzer/proofs/lib/AS/DrainSim.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 28 of its 195 lines of code are new or changed and 732 lines of the source are left out. *)


From Stdlib Require Import NArith ZArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence OmniEquivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run OmniRun.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import Fs.ReadWrite.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.AS Require Import SimInv ExitSim PropExec CatSim CatExec SeqExec StreamExec WallSim StreamSim.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_DrainSim () := "C47Corelib4Init9Datatypes3appC47Corelib4Init5Logic8eq_ind_rC46Stdlib5Lists4List8nil_consC47Corelib4Init5Logic6eq_indK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes4list00I47Corelib4Init9Datatypes6option00c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8DrainSim5procsK47Corelib4Init9Datatypes6option02I47Corelib4Init5Logic2eq00K47Corelib4Init9Datatypes4list01K47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4list02C47Corelib4Init9Datatypes8list_indK47Corelib7Numbers7BinNums8positive03C4ELinuxProcessSemantics?LinuxProcessSem2Fs2FsC47Corelib5Lists7ListDef3mapC46Stdlib5Lists4List8flat_mapK4ELinuxProcessSemantics?LinuxProcessSem5State5event01c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8DrainSim8reads_chI4ELinuxProcessSemantics?LinuxProcessSem5State5event00C45stdpp9bitvector;definitions7Z_to_bvc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8DrainSim=reads_ch_consK47Corelib7Numbers7BinNums1Z01C4ELinuxProcessSemantics?LinuxProcessSem3Run9is_prefixC4ELinuxProcessSemantics?LinuxProcessSem3Run=is_prefix_nilC4ELinuxProcessSemantics?LinuxProcessSem3Run?is_prefix_transC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS6CatSimBis_prefix_app_monoc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8DrainSim=drain_from_chC46Stdlib5Lists4List6concatK47Corelib4Init9Datatypes6option01I47Corelib4Init5Logic2ex00c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8DrainSim8out_tailI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS9StreamSim6chunks00I47Corelib4Init5Logic3and00K47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01K47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02K4ELinuxProcessSemantics?LinuxProcessSem5State5event03I4ELinuxProcessSemantics?LinuxProcessSem5State;InputStream00I47Corelib4Init5Logic2or00c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8DrainSimDdrain_from_ch_prefixK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS9StreamSim6chunks01c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8DrainSimAdrain_from_ch_nilK47Corelib7Numbers7BinNums1Z02K4ELinuxProcessSemantics?LinuxProcessSem5State5event02K4ELinuxProcessSemantics?LinuxProcessSem5State;InputStream01c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8DrainSimAdrain_from_ch_outC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z2leC45stdpp9bitvector;definitions;bv_unsignedC47Corelib4Init9Datatypes3fstK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS9StreamSim6chunks02c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8DrainSim9procs_appC46Stdlib5Lists4List9app_assocC4ELinuxProcessSemantics?LinuxProcessSem5State;stream_takeC47Corelib4Init9Datatypes3sndc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8DrainSimCdrain_from_ch_blockC46Stdlib5Lists4List9app_nil_rc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8DrainSimAdrain_from_ch_errC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS6CatSim7fd1chanI4ELinuxProcessSemantics?LinuxProcessSem5State5Model00I47Corelib4Init9Datatypes4prod00C4ELinuxProcessSemantics?LinuxProcessSem5State5m_fdsI4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS6CatSim6msteps00i99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8DrainSim5to_rd00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics4stepK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01k99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8DrainSim5to_rd02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS6CatSim:msteps_indI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8DrainSim7lh_nexti99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8DrainSim6to_out00k99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS8DrainSim6to_out03".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ListNotations.
Open Scope bv_scope.

Section Proc.
Context {A : Type}.
Variable f : A -> byte -> option A.

Fixpoint procs (a : A) (bs : list byte) : option A :=
  match bs with
  | [] => Some a
  | b :: rest => match f a b with Some a' => procs a' rest | None => None end
  end.

Lemma procs_app : forall bs1 bs2 a,
  procs a (bs1 ++ bs2) =
  match procs a bs1 with Some a' => procs a' bs2 | None => None end.
Proof.
ltac2:(KReplay.run1 (kr_t_DrainSim ()) ["Proc"] "p'0h01ai001ah13bs1h23bs2h32IHh42a0h51bh61oi011oi022a'i031xp;1p;3p;2p;5p-1g0000R0p4p710p8p,1AR1p4p300p1000Mp4p710R2p8p1000kp4p710R3p1001Hp4p710p8P3P2p8g001dj13Tg002Ij1<Tg002gj18Tg003Jj15Tg003jR2j1;TP0j32Tg004Lj20Tg005cj17Tg006Ej31Tg006_j16Tg007?j24Tg007Yj39Tg0089j5:Tg008[#3#3#3#<#8R0#5R3P0%;1R4f0R5f2R6f1R7520'0P2P1P41056R6P6%71R8n1011030002101020031^01^23R9X13P2P1P4%60,05P6P8n10110300021010200,44X01X23p,1fP5f4R:O2P4P2P1P2P1P4P5f6R;=20:,05P8n10110300021010200P2P1P4P2P1P4P5105;P8n10110300021010200105:P8n10110300021010200514P5f5P:P5O2X41P5O11448n10110100021010000b6f3990:R:=207,05P2P1P4105:P6P8n10110300021010200514eX01X23X39X13X50P5D:W1o"). Qed.
End Proc.

Definition block_ok (cnt : word) (bs : list byte) : Prop :=
  (1 <= Z.of_nat (length bs))%Z /\ (Z.of_nat (length bs) <= bv_unsigned cnt)%Z.

Definition reads_ch (rch : word) (blocks : list (list byte)) : list event :=
  flat_map (fun bs => map (ReadEv rch) bs) blocks.

Lemma reads_ch_cons : forall rch bs blocks,
  reads_ch rch (bs :: blocks) = map (ReadEv rch) bs ++ reads_ch rch blocks.
Proof.
ltac2:(KReplay.run1 (kr_t_DrainSim ()) [] "h06blocksh12bsh23rchp;1p;4p;2p;3p1009@p4p70R0g009nR1p4p7210p8P0p1000kp4p710p8P0p1000Mp4p710p8P0g0000R2p4p710p8P0p100:Jp4p7210p8g001dj10Tg002Ij13Tg002gj12Tg003Jj11Tg00:gj18TP1j47Tg00;]j26TP2j34Tg007?j25Tg008[#0#0#0R2#0#0#0#3#2%32#2R2#1R1%11g00=7R1#1P2P1f2R2#8f1C7f0,62541'5W0W1W2o"). Qed.

Definition reads (blocks : list (list byte)) : list event :=
  reads_ch (Z_to_bv 64 0) blocks.

Lemma reads_cons : forall bs blocks,
  reads (bs :: blocks) = map (ReadEv (Z_to_bv 64 0)) bs ++ reads blocks.
Proof.
ltac2:(KReplay.run1 (kr_t_DrainSim ()) [] "p;1p;2g001dj10Tg002Ij13Tg00=mj22Tg00>Sj11Tg008[#0#0#0#0#0#0#3g00@2'2#1o"). Qed.

Section Traces.
Context {A : Type}.
Variable cnt : word.
Variable f : A -> byte -> option A.
Variable out : A -> list byte.
Variable ec : word.

Definition out_tail (s : InputStream) (a : A) (fs : Fs.Fs) : list event :=
  match s with
  | IEof => map (WriteEv (Z_to_bv 64 1)) (out a) ++ [ExitEv (Z_to_bv 64 0) fs]
  | ICons _ _ => []
  end.

Definition drain_from_ch (rch : word) (a : A) (fs : Fs.Fs) (s : InputStream)
    (tr : list event) : Prop :=
  (exists blocks s' a',
     chunks cnt s blocks s' /\
     procs f a (concat blocks) = Some a' /\
     is_prefix tr (reads_ch rch blocks ++ out_tail s' a' fs))
  \/ (exists blocks bs s' a',
     chunks cnt s (blocks ++ [bs]) s' /\
     procs f a (concat blocks) = Some a' /\
     procs f a' bs = None /\
     is_prefix tr (reads_ch rch (blocks ++ [bs]) ++ [ExitEv ec fs])).

Definition drain_from (a : A) (fs : Fs.Fs) (s : InputStream)
    (tr : list event) : Prop :=
  drain_from_ch (Z_to_bv 64 0) a fs s tr.

Lemma drain_from_ch_prefix : forall rch a fs s tr tr',
  drain_from_ch rch a fs s tr -> is_prefix tr' tr -> drain_from_ch rch a fs s tr'.
Proof.
ltac2:(KReplay.run1 (kr_t_DrainSim ()) ["Traces"] "p'0h02a'h12s'h21Hh36blocksh42bsh52HCh62Hph73Hp'h85Hprefh92Hnh:1ah;2fsh<3rchh=1sh>2trh?3tr'i001xp;1p;5p;2p;4p;3p;6g009@R0p4p70R1g00@PR2p4p710p8P1p100AFp4p710p8P1g00B@R3p4p710p8P1p100C<p4p710p8p,1AR1p4p300R4g004LR5p6051000p8P4p1000Mp4p710p8g001dj1GTg002Ij1STg002gj1PTg003Jj1LTg00D^j5<Tg003jj1YTg00F=j2?TP5j42Tg00FXj2ETg00G:R5j20Tg006_j1RTg007Yj3JTg0000j3:Tg005cj1XTg00GTj3FTg00Hnj4ATg00;]j2BTg006Ej3@Tg00JIR4j24TP3j6OTg00Jdj4HTg00K?j4CTg00KYj3VTg00L3j3ZTP2j3ITg00LMj2MTg00=7R2f5R3f4R6f3R7'Bf2R8f1R9f0R:3F5:23Ip=8f7R;f6R<P3P6CAA@789/4:'4p=1g00MCR=/0:p=3P6P7P8P9C2=@3:p=;1M89=J2:p=D1B89=:2:9I27,46p=>AI29:p=9P6P7P8P9CA/4:p=KP6P7P81?9:C2p=7A@367A:29:9I28'4p=Q1B89=:2:p=W1B671M89=J2:5:29I23p=5149:,48p=NAJ89:9:67p=6P3P6P7P8C2=@<9/4:p==A@<36A@789/4:'4p=UP<P3P61?78C2=@;9/4:p=T1B671M89=J2:5:2p=[g008[#G#G#GR>#G#G#G#S#P%L2R?P3P6P7P8P9D<g00N?%S>#PR>#LR@#LRAp,3cntRBP<P8P9%Y1RCP1p,1fRDf8RE1?>8RFC21E1:RGP3f9RHP8P9P:P;E8G1X01,01X1=#3X3A'0PBP;%R@RI9J@8RJ9:@7RKP9PCP1PDPH1?>7RLC2PGPCP1PDP:P8%X1RME;RNP<f:ROPKp,2ecRP%R2RQ7DED>G1X01,01X1=#3X4@,0@X3A,0A1987PEP;P<P3P7D<[P:PBP;P8P9PCP1PDPHPFC2PGP<POP8P9P:PEE8G1X01,01X1=#3X3A,0AP5PAPBPEP8P9PCP1PDPOPFC2PGP;f;RRP8P9P:PHE8G1X01,01X1=#3X3A1963POPHPEP;P3D<[RSP:PBPOP8P9PCP1PDf<RTPFC2PGPHf=RUP8P9P:PRE8G1X01,01X1=#3P5P=PBPRP7P9PCP1PDPUPLPGE;RVPOf>RWP7AF9:TD>DKX01,01X1=19EHPWPUPTPRPHD<[RXP:PBPUP3P9PCP1PDf?RYP>P3D7PGPTf@RZP3P9P:PWE8G1X01,01P5P1PBPWP<P8PCP1PDPZ1?><PGE;R[PUfAR\P<AF8:YD>DKX0119TUfBR]P\PZPYPUD<[R^P:PBPZPEP6PCP1PDP]P>PED7PGPYfCR_PEP6P:P\E8G1P4PBP\PHP3CAPCP1PDP_P>PHD7R`1E19RaPZfDRb/BHAF39]EQ19Z\fFRcfERdPbP_P\D<[ReP:PBP_PRP;CAPCP1PDPcP>PTD7Rf1E16RgP_fGRh/BTAFE6dEQP4P1PDPhP>PUD7Ri1E13Rj5@CPbfHRkPUPHP3PcE819bdfJRlfIRmPkPhPdD<[RnP:PCP1PDPm1?>Y1E1;RoE;PhfKRpPZPTPEPmE819hkPBfMRqP8P9PCP1PDfORrPFC2PGPpfPRsP8P9P:fNRtE8G1X01,01X1=#3X3ARu,0APBPtPKP9PCP1PDPsPLC2PGPNfLRvfQRwPKADPrQD>G1X01,01X1=#3X4@,0@X3A,0APAPuP]P=PBPvPbP9PCP1PDPtP>PbD7PGPlPrPbP9P:PqE8G1X01,01X1=PWP1PBPpP_PYPCP1PDPqP>P_D7RuPGPmPtP_PYP:PvE8G1X01POPBPlP]PWCAPCP1PDPv1?>]1E1OE;RxAFWOp9Wq]Ry,9kRz'4P<PxPzP8P2PkPmPyP:P9EOCHCHCCCCCC3VW7W8W6P9P:O2n2001000000121000000W2W5P9P:O2n2001000000121000000W2X01P9P:O2n2001000000121100000W2X1=P9P:O2n2001000000121100000W2X3AP9P:O2n2001000000121100000W2P:O1PBPEPKP9PCP1PDPOPLC2PGPNP;PRPKADPHQD>G1X01,01X1=#3X4@,0@X3A,0AP5PAPBPHPKP9PCP1PDPRPLC2PGPNPEPTPKADPOQD>G1X01,01X1=#3X4@,0@X3APSP:PBPRPKP9POPWPKPPPTPQE59NVNDKX01,01X1=#3X4@,0@P5P@PBPTA:@6JRVP9PCP1PDPWP>P6D7PGPNPRPYPVADPUQD>G1X01,01X1=#3X4@PXP:PBPWA:@<JRXP9PUP\PXPPPYPQE59N[NDKX01,01X1=#3P5P=PBPYP@P;P@P7PID6R[P9PCP1PDP\P>P;D7PGPCP1PDP:P7PMPWP]P[PPPZPQE5F=G1X01,01X1=P^P:PBP\P@PHP@P3PID6R^P9PCP`PGPCP1PDP:P3PMPZPbP^PPP]PQE5F=G1X01,01P5P1PBP]P@POP@P<PID6R5P8PCP1PDPbP>POD7PGPCP1PDP:P<PMP\PdP5PPP_PQE5F=G1X01PeP:PBPbP@PTP@PEPID6ReP6PCPfPGPCP1PDP:PEPMP_PhPePPPdPQE5F=G1P4PBPdP@PUP@PHPID6ReP3CAPCPiPaPCP1PDP9PHC2PMPbPkPePPPcPQE5FUPnP:PBPhP@PYP@PRPID6P;CAPCP1PDPlP>PZPgPCP1PDP6PTPMPhPpP@PZP@PTPID6PPPmPQE5F=GTP4PCP1PDPp1?>\PjE;PCP1PDP3PUPMPkPvP@P\P@PUPID6PPPlPQE5F=19kmPtPqPvPpPmD<[P:A@CuoPCP1PDPEPZPMPpPrP@PbP@PZPID6PPPqPQE5F=P4PCP1PDPHP\PME;PvPsP@PdP@P\PID6PPPtPQE519vqfRRtPwPsPrPqD<[P:PCP1PDPRP_PME;PrfSRRP@PkP@PbPID6PPPwPQE519rsPBfURrP8P9PCP1PDfWRbPFC2PGPRfXRFP8P9P:fVR\E8G1X01,01X1=#3X3A,0APBP\PKP9PCP1PDPFPLC2PGPNfTRLfYPKADPbQD>G1X01,01X1=#3X4@,0@X3ARK,0APAPKPlP@PBPrA:@qJRJP9PCP1PDPbP>PqD7PGPNPRPFPJADP\QD>G1X01,01X1=#3X4@PcP=PBPLP@PvP@PkPID6RJP9PCP1PDP\P>PvD7PGPCP1PDP:PkPMPtPbPJPPPrPQE5F=G1X01,01X1=P]P1PBPRP@PpP@PhPID6RJP_PCP1PDPrP>PpD7PGPCP1PDP:PhPMPwP\PJPPPLPQE5F=G1X01PWPBPtP@PlP@PcPID6RIP]CAPCP1PDPL1?>l1E1WE;RlPCP1PDPWPcPME;RMPrPIPPPRPQD[RQ,9sRR'4RP'4POPlPPP<PMPRP8P2PsPwPQP:P9EOCHCHCHCCCCCCCC3ZW7W8W9P9P:O2n2001000000121000000W2W6P9P:O2n2001000000121000000W2W5P9P:O2n2001000000121000000W2X01P9P:O2n2001000000121100000W2X1=P9P:O2n2001000000121100000W2X4@P9P:O2n2001000000121100000W2X3AP9P:O2n2001000000121100000W2P:O1n200100000021100011000W2X??W>X==X;0X:1W<o"). Qed.

Lemma drain_from_prefix : forall a fs s tr tr',
  drain_from a fs s tr -> is_prefix tr' tr -> drain_from a fs s tr'.
Proof.
ltac2:(KReplay.run1 (kr_t_DrainSim ()) ["Traces"] "p;1p;2p,1Ap4p300p1004Lp6051000p8g001dj10Tg002Ij13Tg00=mj22Tg00NYj11Tg008[#0#0#0#0#0#0#3g00@2'2#1o"). Qed.

Lemma drain_from_ch_nil : forall rch a fs s, drain_from_ch rch a fs s [].
Proof.
ltac2:(KReplay.run1 (kr_t_DrainSim ()) ["Traces"] "h02a'h12s'h26blocksh31ah42bsh52fsh63rchh71sp;1p;4p;2p;3p,1AR0p4p300g004LR1p6051000p8g001dj12Tg002Ij1ATg002gj1?Tg003Jj1=Tg00Hnj48Tg003jj1ITg00F=j2;TP1j43Tg00FXj2@Tg006Ej34Tg006_j1<Tg00;]j27Tg00GTj39Tg0000j35Tg00@Pj36Tg00JIj20Tg00G:j21Tg007Yj3BTg005cj1HTg00LMj2GTg00P?j2FTg007?j2ETg00AFj2DTg00Jdj4>Tg00K?j4:Tg00KYj3CTg008[#2#2#2R1#2#2#2#A#?g009@g00MCR2%A1#?R1#=R3#=R4p,3cntR5f3R6f2R7f1R8C8%I0R9P0p,1fR:f5R;1;17C3f0R<,@0R=34g00=7R>%<>R?f6R@/77f4RA998<55>36'0'0X00,10X12,12X24RB'1P5PA%<3RC9B379536RDP8C8P0P:P@1;16C3=49=P0P:P<P7C3%H0549f7/7Dp,2ec/G;=B>?55>96>?'0'0'0X00,10X12,12X43,13X24,14P4PBPCP2P5P7PCP8C8P0P:PA1;1CR1C3=49=17;CA98<655>96>?'0'0X00,10X12P<P0P5P8PCP8C8P0P:P6P1C3=49=17ACA98<755>96>?'0'0X00P7P5P<PCP<C8P0P:P7P1C31@07R1549R:176CA9<7855>R896>?R?'01F5<P:P?1E911D>8C>C>C:C:C:3CW7W5X30W6o"). Qed.

Lemma drain_from_nil : forall a fs s, drain_from a fs s [].
Proof.
ltac2:(KReplay.run1 (kr_t_DrainSim ()) ["Traces"] "p;1p;2p,1Ap4p300p1004Lp6051000p8g001dj10Tg002Ij13Tg00=mj22Tg00QZj11Tg008[#0#0#0#0#0#0#3g00@2'2#1o"). Qed.

Lemma drain_from_ch_out : forall rch a fs tr,
  is_prefix tr (map (WriteEv (Z_to_bv 64 1)) (out a) ++ [ExitEv (Z_to_bv 64 0) fs]) ->
  drain_from_ch rch a fs IEof tr.
Proof.
ltac2:(KReplay.run1 (kr_t_DrainSim ()) ["Traces"] "h02a'h12s'h26blocksh32Hph41ah52bsh62fsh73rchh82trp;1p;2p;4p;3p,1AR0p4p300g004LR1p6051000p8g001dj16Tg002Ij1ETg002gj1>Tg003Jj1;Tg00S=j1NTg00=mj2DTg00S[j1LTg009nj4JTg00LMj2?Tg006_j1BTg007Yj3:Tg00Hnj49Tg003jj1MTg00F=j2=TP1j45Tg00FXj2CTg006Ej33Tg00;]j27Tg00GTj38Tg00JIj20Tg00G:j21Tg0000j3ATg005cj1ITg00P?j2HTg007?j2GTg00Jdj4@Tg00K?j4<Tg00KYj3FTg00@Pj3KTg00=7R1f1R2f0R33Ap=4AK123p=2g008[R4#6#6#6R5#6#6#6#ER6#>g009@%;1%E5#>R5P1%N4,D6#Lp,3outf2R4O1CJg00@2,D6/?2%B1R65:1'4,23%;5R7#;R8g00MCR9p,3cntR:g00TQR;P4P2C9%M0R<P0p,1fR=f6R>1=54C51C03R?33f4R@f7RA/74f5RB9823'4'2'0'0X00,10X19'1X28RC'1P:P;f3RD%B7RE9:745A7RFP2C9P0P=PA1=5DC5=3<?P0P=P3P4C5%I053<f8/7Fp,2ec/?>=:16'4,2B'0'0'0X00,10X19,19X57,17X28,18P8PCPEP9P:P;PEP2C9P0P=PB1=5ER5C5=3<?17>EA823@'4,2D'0'0X00,10X19P;P0P:P;PEP;C9R9P0P=P@P5C5=3<?17BEA8;3D'4,24'0'0X00PDP9P0P=PDP5C51C0DR553<R=17@EA8;D4'4,22R2'01H:;P=P21G<5P3C@C@C<C<C<3FW3W8W6X40W7o"). Qed.

Lemma drain_from_out : forall a fs tr,
  is_prefix tr (map (WriteEv (Z_to_bv 64 1)) (out a) ++ [ExitEv (Z_to_bv 64 0) fs]) ->
  drain_from a fs IEof tr.
Proof.
ltac2:(KReplay.run1 (kr_t_DrainSim ()) ["Traces"] "p;1p;2p,1Ap4p300p1004Lp6051000p8g001dj10Tg002Ij13Tg00=mj22Tg00UMj11Tg008[#0#0#0#0#0#0#3g00@2'2#1o"). Qed.

Lemma drain_from_ch_block : forall rch a a1 fs s bs tr,
  (1 <= Z.of_nat (length bs))%Z -> (Z.of_nat (length bs) <= bv_unsigned cnt)%Z ->
  fst (stream_take s (length bs)) = bs ->
  procs f a bs = Some a1 ->
  drain_from_ch rch a1 fs (snd (stream_take s (length bs))) tr ->
  drain_from_ch rch a fs s (map (ReadEv rch) bs ++ tr).
Proof.
ltac2:(KReplay.run1 (kr_t_DrainSim ()) ["Traces"] "p'0h02a'i002a'h12s'h21Hh36blocksh42bsh51lh61oh72HCh82Hph95Hprefh:3Hhih;3Hloh<2Hnh=4Hpreh>2Hsh?1ah@2a1hA3bsEhB2fshC3rchhD1shE2tri011xp%0p;1p;2p;3p;5p;4p;9p;6p,1AR0p4p300g004LR1p6051000p8g001dj1NTg002Ij1hTg002gj1YTg003Jj1TTg00S=j1sTg00W0j2PTg00WPj1^Tg00X0j2\Tg00XLj2oTg00Y6j3mTg006Ej37Tg003jR2j1lTg00FXj2@Tg00D^j5ETg00F=j2=Tg00G:R3j20Tg006_j1ZTg007Yj38Tg0000j32TP1j41Tg005cj1nTg00GTj3HTg00Hnj4ITg00;]j2ATg00JIR1j24Tg00YSl9iTg000Mj6MTg00Znj5gTg00C<j5eTg00\Ij4dTg001Hj6cTg00>Sj3bTg00Jdj4OTg00K?j4JTg00KYj3qTg00L3j3pTg00\gj2STg00]aj3VTg00@Pj3GTg00LMj2]Tg00:gj1_Tg009nj4[Tf2R4f1R5f0R6'P'Sp=Rf5R7f4R8f3R9P4P5C1;76p=:g00MCR:1P56,S45V9p=Lg00=7R;1A89AH45652;7G7p=<f6R<P7P8P9P4C1;75/46p=>f7R=1P89,S79V<:P4P5CI/46p=C10:6p=31]45=8;6p=D1A45=2;69G;9,48p=FP=P<P7P8CIA7945/46'4p=6P9P;%_4P5C[=2;6p=5P8P9P4P5CI/46p=QP<P7P81=94C1=7=5/46p=KP8P9P41=56C1p=?A7789A2;569G;4'4p=XP8AV9:4P5P6CIp=UP4P;%_5P6C[p=kA2;56p=BA2;569G;4p=jAH45692;99G;8p=rAG;56p=f1A891]45=8;652;9G;7p=;1456,44p=aA84569289p=9A7<78A7945/46'4p=`1A45=2;69G;9p=Wg008[R>#N#N#NR?#N#N#N#hR@#Yg009@%h?#YR?#TRA%T;RB%s>1P?5#^'\1P?4#^p,3cntR>,o@'\AR8?99mA:=7A9%l0R@P0p,1fRCf8RDP81@0=REE:f:RFPDP=PAP<P?P7CLP8DEg00N?%TARGP>PAPFP?f9RHP4P5P@P0PCf<RI1=?4RJ1@06RKPDf>RLP4P5P6f;RME<F>GCX00,00X1:#3X3G'0P>PAPMP?PFCLRN%ZARO98A4RP92A9RQP5P@P0PCf=RR1=?9RSC1PKP@P0PCP6P4%n0RTE:RUPHf?RVPQp,2ecRW%Z;RX7DIDFG6X00,00X1:#3X4A,0AX3G,0GPIPMPHPDP?PIP=P<C5DEP6P>PNP4P5P@P0PCPRPJC1PKPHPVP4P5P6PIE<G6X00,00X1:#3X3G,0GP3PGP>PAPIP?PMCLRNP4P5P@P0PCPLPJC1PKPFf@RYP4P5P6PRE<G6X00,00X1:#3X3GPLPRPMPFP?PLPHPDC5DES00P6P>PAPLP?PRP4P5P@P0PCPYPJPKPIfBRZP4P5P6PVE<F>GCX00,00X1:#3P3P:P>PAPVP?PLCLR[P9P5P@P0PCfAR\PSPKE:R]PRfCR^P9AH56YDFDQX00,00X1:PZP\PVPLP?PZPRPIC5DES01P6P>PAP\P?PYP7P5P@P0PCP^P?P7PKPVfER_P7P5P6PZE<GKGCX00,00P3P0P>PAPZP?P\CLR`P<P4P@P0PCfDRa1=?<PKE:RbPYfFRcP<AH46^DFDQX00PcP_P^PZP?PcP\PYC5DERdP6P>PAPaP?P^PDP8P@P0PCPcP?PDPKPZfHRePDP8P6P_E<GKGCP1P>PAP_P?PaCLRfPHP7CIP@P0PCfGRgP?PHD?Rh1@05S02P^fIRi/AHAH75cEXfJRjPiPgPcP?PjP_PaC5DES03P6P>PAARg?cPMP=DUP@P0PCPjP?PID?S041@08S05PcfLRk/AIAHD8iEXP1P0PCfKRlP?PRD?S061@07S0757@PgfMRmPRPHP7PjE<fNRnPmPlPjP?PnPiPeC5DES08P6P@P0PCPm1=?VPEE:PjfPRoPYPIPDPmE<P>PoP4P5P@P0PCfSRpPJC1PKP?fTRqfORrPnC5PqP4P5P6fQRsE<G6X00,00X1:#3X3GRt,0GP>PsPQP5P@P0PCPqPSC1PKPUP?fURuPoPrC5PuPQfRRv=DWXS09DFG6X00,00X1:#3X4A,0AX3G,0GPGPtA8Ak\RtP:P>PrA8An^RwP5P@P0PCPvP?PwD?PKP?PpPnPmC5PpPwP5P6PoE<G6X00,00X1:PRP0P>PnA8AmZRwPLP@P0PCPsP?PwD?PKP?PvPmPkC5RxPvPwPLP6PrE<G6X00PHP>PmPtPRCIP@P0PCPo1=?t1@0HE:RwAk?skRy/Bl1AstRtAHRHnRz3jR{'4P>PmPkP\PRPjPiPeP7M9iPwP{P@P2P0P@P0PCPoPkC1R{P0PCP6P?PZD?PTn101101000210100001@0FR|97@6X6@P@1@0rP2P0P@P6P0PCP61=?^R}C1PTn10110100021010000=7@|X6@P5P{PgEMP0PCPo1=?\R{92?kC1P0PCPkP{PoDgEMPwePB1As\Rw,ByR|PxP6PLPFPrDrX5BPB1BwzR~,By1fx6X5BP;PyPlP~P6De1B|zP;PyPwPzCdEcPtAbsk\EMCOCOCJCJCJ3qW9W8P5P6O2n2001000000121000000W2W7P5P6O2n2001000000121000000W2X00P5P6O2n2001000000121101000W2X1:P5P6O2n2001000000121101000W2X3GP5P6O2n2001000000121101000W2P6O1P>PNPQP5P@P0PCPLPSC1PKPUPFPYPQADWRXDFG6X00,00X1:#3X4A,0AX3G,0GP3PGP>PAPRP?PIPQP5P@P0PCPVPSPKPUPMP\PQADWLXDFF>GCX00,00X1:#3X4A,0AX3GQ00P6P>P[PQP5PRP^PQPWPYPXE;9a]UDQX00,00X1:#3X4A,0AP3PAP>PAPYP?PVA2A8PR]P5P@P0PCPZP?P8PKPUPLPaP]ADW\XDFGKGCX00,00X1:#3X4AQ01P6P>P`A2A<PR`P5PYPcP`PWP^PXE;9abUDQX00,00X1:#3P3P:P>PAP^P?PZPAP=PAP9POD9RbP5P@P0PCP_P?P=PKP@P0PCP6P9PTP\PgPbPWPaPXE;F>GKGCX00,00X1:PdP6P>PfPAPHPAP7POD9RfP5P@PhPKP@P0PCP6P7PTP^PiPfPWPcPXE;F>G6X00,00P3P0P>PAPcP?P_PAPFPAP<POD9R3P4P@P0PCPeP?PFPKP@P0PCP6P<PTPaPjP3PWPgPXE;F>GKGCX00Q03P6P>PAPeP?PgPAPIPAPDPOD9R3P8P@Q04PKP@P0PCP6PDC1PTPcPkP3PWPiPXE;F`GCP1P>PAARi?ePAPRPAPHPOD9R3P7DUP@Q06Q02P@P0PCP5PHC1PTPgPmP3PWPjPXE;F`Q08P6P>PAARl?jPAPVPAPMPOD9P=DUP@P0PCPnP?PYQ05P@P0PCP8PIPTPjPoPAPYPAPIPOD9PWPmPXE;F>GKP1P@P0PCPrP{Q07E:P@P0PCP7PRPTPlPsPAP\PAPRPOD9PWPnPXE;F>PvPsPrPnPxDEP6P@P0PCPsP}PEE:P@P0PCPDPYPTPnPqPAPaPAPYPOD9PWPsPXE;F>P1P@P0PCPHP\PTE:PrPuPAP_PAP\POD9Q09CWfVR1PuPpPvP?P1PsPoC5DEP6P@P0PCPMP^PTE:PvfXR^PAPePAPaPOD9PWPuPXE;P>P^P4P5P@P0PCf[RaPJC1PKP?f\RJfWReP1C5RMPJP4P5P6fYR4E<G6X00,00X1:#3X3G,0GP>P4PQP5P@P0PCPJPSC1PKPUP?f]RSP^PeC5PSPQfZRQ=DWXDFG6X00,00X1:#3X4A,0AX3GRS,0GPGPSA8AqiRSPAP>P^A8AekRk=2APRPP5P@P0PCPaP?PkD?PKPUPMPJPPADW4XDFG6X00,00X1:#3X4AP_P:P>PePAA8A1lRPPAPgPOD9RJP5P@P0PCPQP?PPD?PKP@P0PCP6PgPTP?PaP1PuC5PaPJPWP^PXE;F>G6X00,00X1:P\P0P>P1PAA8AujRJPAPcPOD9RaPZP@P0PCP4P?PJD?PKP@P0PCP6PcPTP?PQPuPqC5RcPQPaADWeXRaCWF>G6X00PRP>PuA8A_ORO92ASRQP\CIP@P0PCP^1=?S1@0RE:RSP@P0PCPRP_PTE:R_Ak?4qRR/BpP4PQADW1XR1CWRX'4RW'4P>PuPqA2AiOROP\PvPsPoPHM9iPSPWP@P2P0P@P0PCP^PqC1RWP0PCP6P?PjD?PTn101101000210100001@0LRL97@6X6@P@1@0eP2P0P@P6P0PCP6P?PlD?PTn10110100021010000=7@LX6@P7PWPrEMP0PCP^1=?iRi92?qC1P0PCPqPiP^DgEMPSeP_PXP5PB1A4ORX,BRR_Ajc6aX5BPB1BX1Ra,BR1fc6X5BP;PRPpPaP6De1B_1P;PRPXP1CdEcA8AqO,A4Ab4qOEMCOCOCOCJCJCJCJ3pW9W<P5P6O2n2001000000121000000W2W8P5P6O2n2001000000121000000W2W7P5P6O2n2001000000121000000W2X00P5P6O2n2001000000121101000W2X1:P5P6O2n2001000000121101000W2XAAP5P6O2n2001000000121101000W2X3GP5P6O2n2001000000121101000W2P6O1n200100000021100011000W2W>W=W:W;WEW4XD:WBX@0X?0WCo"). Qed.

Lemma drain_from_block : forall a a1 fs s bs tr,
  (1 <= Z.of_nat (length bs))%Z -> (Z.of_nat (length bs) <= bv_unsigned cnt)%Z ->
  fst (stream_take s (length bs)) = bs ->
  procs f a bs = Some a1 ->
  drain_from a1 fs (snd (stream_take s (length bs))) tr ->
  drain_from a fs s (map (ReadEv (Z_to_bv 64 0)) bs ++ tr).
Proof.
ltac2:(KReplay.run1 (kr_t_DrainSim ()) ["Traces"] "p;1p;2p,1Ap4p300p1004Lp6051000p8g001dj10Tg002Ij13Tg00=mj22Tg00^>j11Tg008[#0#0#0#0#0#0#3g00@2'2#1o"). Qed.

Lemma drain_from_ch_err : forall rch a fs s bs tr,
  (1 <= Z.of_nat (length bs))%Z -> (Z.of_nat (length bs) <= bv_unsigned cnt)%Z ->
  fst (stream_take s (length bs)) = bs ->
  procs f a bs = None ->
  is_prefix tr [ExitEv ec fs] ->
  drain_from_ch rch a fs s (map (ReadEv rch) bs ++ tr).
Proof.
ltac2:(KReplay.run1 (kr_t_DrainSim ()) ["Traces"] "h02a'h12bsh22s'h36blocksh43Hhih53Hloh62Hnh72Hph84Hpreh91ah:2fsh;1lh<3rchh=1sh>2trp;1p;2p;3p;4p;9p;5p;6p,1AR0p4p300g004LR1p6051000p8g001dj1;Tg002Ij1MTg002gj1FTg003Jj1ATg00S=j1^Tg00W0j2>Tg00WPj1JTg00X0j2HTg00XLj2WTg00\gj2BTg00Y6j3PTg006Ej3GTg003jj1NTg005cj1]Tg00LMj29Tg006_j1KTg00Hnj48Tg00F=j2CTg00FXj2ITg00:gj1<Tg00;]j25Tg00GTj3VTg00G:j21Tg007Yj3?Tg0000j34Tg00JIj23Tg00]aj3ETg00P?j2OTg00YSl9QTg007?j2RTg00C<j5STg00_cj2TTg000Mj6UTg00:Jj4\Tg00Jdj4DTg00K?j4@Tg00L3j3[TP1j4ZTg00@Pj3LTg009nj4YTf5R1f4R2f3R3f2R4f1R5CZf0R63Gp=0g00=7R7??56p=:AL756p=XP4P7P5P6CYp=6A4756p=7A47569L74p=21356,34p==g008[R8#;#;#;R9#;#;#;#MR:#Fg009@g00MCR;%M9#FR9#AR<%A7R=%^81>95#J'H1>94#Jp,3cntR8,W:'H1>93,B29P<;=G<3%N0R:P0p,1fR>f7R?P2%]0R@E0p,2ecRA/9?%K7RB':,X2%A<RCP8f:RDP4P5C8P:P0P>f<RE1C941I06RFE0f=RG#<f9RH569f8RI'7RJ15G4f;RK9V56323=X00,10X2;,1;X3C'1P8PK%K<RL9?<4RM94<3RNP5C8P:P0P>PG1C93PFE0P:P0P>P6P4P@E0ROf>RP#<=69D/7H15PN19AE/:B32'33=X00,10X2;,1;X1<,1<X3CRP,1CPCPPPLP<P8PDA4<LMRMP5C8P:P0P>PE1C9LRPPFE015GM19AK/:B52J,3O3=X00,10X2;,1;X1<f6ROP;P8PHA?<IL94<LRJP5C8P:P0P>PKPPPFE0P:P0P>P6PIP@E0%<E=69I/7?15EJ19AD/:B32'33=X00,10X2;1>9O,B?9E<;RJP0P8PIA?<?L94<LRE1>9?,BI9E<;C8P:P0P>PDPPPFE0P:P0P>P6P?P@E0%<KRF=69?/7OR;15KE19AH/:BRE32'33=X00PHP8P?A?<OLRK94<LRMPJC8RGP:P0P>PHPP1I0HRPE0RCP:P0P>PHPOP@E0R@%<D=69ORH/71R>15DM19AI/:BRI32RA'3RM'3P8P?POPLPJP2P3P41O8JM9QPGePCPM1R:PP@PAP5P=PHA2;6EX;=P7PHP1PIP6DS17HB1T7HEUP<P7A69F6X1<PKC\=2>Ie15DK=2>IePAeCDCDCDC@C@C@C@3[W7W6W8W4W5W>W1W=W:X90W<o"). Qed.

Lemma drain_from_err : forall a fs s bs tr,
  (1 <= Z.of_nat (length bs))%Z -> (Z.of_nat (length bs) <= bv_unsigned cnt)%Z ->
  fst (stream_take s (length bs)) = bs ->
  procs f a bs = None ->
  is_prefix tr [ExitEv ec fs] ->
  drain_from a fs s (map (ReadEv (Z_to_bv 64 0)) bs ++ tr).
Proof.
ltac2:(KReplay.run1 (kr_t_DrainSim ()) ["Traces"] "p;1p;2p,1Ap4p300p1004Lp6051000p8g001dj10Tg002Ij13Tg00=mj22Tg00`Aj11Tg008[#0#0#0#0#0#0#3g00@2'2#1o"). Qed.

End Traces.

Lemma fd1chan_with_stdin : forall s m, fd1chan m -> fd1chan (with_stdin s m).
Proof.
ltac2:(KReplay.run1 (kr_t_DrainSim ()) [] "h01Hh11mh21sp;1p100GTp4p710p1004Lp4p710p8g00adj10Tg00MCg00c;f0R0#0P0W0W1W2o"). Qed.

Lemma m_fds_with_stdin : forall s m, m_fds (with_stdin s m) = m_fds m.
Proof.
ltac2:(KReplay.run1 (kr_t_DrainSim ()) [] "h01mh11sp;1p;2g001dj10Tg002Ij16Tg002gj12Tg00d1j21Tg003Jj15Tg00dQj14Tg007?j23Tg00MCg00c;g008[#0#0#0#0#0#0#6#2g00eE'1#5f0#4'3W0W1o"). Qed.

Section Drain.
Context {A : Type}.
Variable segs : list Segment.
Variable cnt : word.
Hypothesis Hcnt : (0 < bv_unsigned cnt <= rw_bytes_max)%Z.
Variable f : A -> byte -> option A.
Variable out : A -> list byte.
Variable ec : word.
Hypothesis Hec : (bv_unsigned ec < 256)%Z.
Variable LH : A -> machine_state -> Prop.

Definition lh_next (a : A) (ms : machine_state) : Prop :=
  exists ms', msteps segs ms ms' /\ LH a ms'.

Definition WrFin (bs : list byte) (ms : machine_state) : Prop :=
  (1 <= length bs)%nat /\
  to_wall segs (Z_to_bv 64 1) ms bs (to_exit segs (Z_to_bv 64 0)).

Inductive to_out : list byte -> machine_state -> Prop :=
| tout_exit : forall ms, to_exit segs (Z_to_bv 64 0) ms -> to_out [] ms
| tout_wr : forall bs ms, WrFin bs ms -> to_out bs ms
| tout_step : forall bs ms ms',
    ms_svc_pending ms = None ->
    RiscvSemantics.step segs ms = MachineOk ms' ->
    to_out bs ms' -> to_out bs ms.

Definition ReadPend (a : A) (ms : machine_state) : Prop :=
  exists buf x8,
  ms_svc_pending ms = Some x8 /\
  bv_unsigned x8 = 63%Z /\
  ms_gpr ms 0 = Z_to_bv 64 0 /\
  ms_gpr ms 1 = buf /\
  ms_gpr ms 2 = cnt /\
  (exists w, read_bytes_map (ms_writable_byte segs ms) buf cnt
             = Some w) /\

  access_okb buf (bv_unsigned cnt) = true /\
  to_out (out a) (advance_past_svc (set_gpr0 ms (Z_to_bv 64 0))) /\

  buf_modeled (out a) /\
  (forall bs,
     (1 <= Z.of_nat (length bs))%Z -> (Z.of_nat (length bs) <= bv_unsigned cnt)%Z ->
     match procs f a bs with
     | Some a' => lh_next a'
         (advance_past_svc (apply_effect ms
            (mkEffect (len_word bs) [(buf, bs)] [])))
     | None => to_exit segs ec
         (advance_past_svc (apply_effect ms
            (mkEffect (len_word bs) [(buf, bs)] [])))
     end).

Inductive to_rd : A -> machine_state -> Prop :=
| trd_here : forall a ms, ReadPend a ms -> to_rd a ms
| trd_step : forall a ms ms',
    ms_svc_pending ms = None ->
    RiscvSemantics.step segs ms = MachineOk ms' ->
    to_rd a ms' -> to_rd a ms.

Lemma msteps_to_rd : forall a ms ms',
  msteps segs ms ms' -> to_rd a ms' -> to_rd a ms.
Proof.
ltac2:(KReplay.run1 (kr_t_DrainSim ()) ["Drain"] "h02msh11Hh23ms'h32H0h42H1h53Hrdh68IHmstepsh71ah84ms''p;3p;2p;1p;6p;7p,1AR0p4p300p1004Lp6051000p8g00f=j33Tg00gUj20Tg001dj11Tg002Ij14Tg002gj1=Tg003jj1;Tg00hnj1:Tg005cj15Tg006Ej32Tg00j4j16Tg00k<j27Tg00l8j28Tg00m@j69Tg00nYj7<Tg0103R1p,4segsR2f1R3f0R433P2f5R5/04f6R6f2R7'0[X21X01f4R8/04P4W1X01g008[#1#1#1#1#1#1#4#=R9#;%:7%5932%61f3R9,72181732A3297f9/09f:R2/05[1028f;f7P6P8P9P3P4O1E9W5W6W4W3W1X81X21X01P7P3P4F<W1X21W0X70o"). Qed.

Lemma msteps_to_out : forall bs ms ms',
  msteps segs ms ms' -> to_out bs ms' -> to_out bs ms.
Proof.
ltac2:(KReplay.run1 (kr_t_DrainSim ()) ["Drain"] "h02msh11Hh23ms'h32H0h42H1h52Hoh68IHmstepsh72bsh84ms''p;1p;3p;2p;6p;7p1011:p6051002p1004Lp6051000p8g001dj11Tg002Ij14Tg002gj13Tg003Jj16Tg00f=j35Tg012Sj20Tg003jj1<Tg00hnj1;Tg005cj1:Tg006Ej32Tg00j4j17Tg00k<j28Tg00l8j29Tg013mj6>Tg00nYj7=Tg008[#1#1#1R0#4#3#6g0103R1p,4segsR2f1R3f0R435P2f5R5/04f6R6f2R7'0[X21X01f4R8/04P4W1X01%10#1#1#4#3R0#<%;7%:032%71f3R0,82191732A5207f9/00f:R2/05[1028f;f7P6P8P0P3P4O1E>W5W6W4W3W1X81X21X01P7P3P4F=W1X21W0W7o"). Qed.

Variable H_LH : forall a ms, LH a ms -> to_rd a ms.

Definition dinv (c : config) : Prop :=
  (M_loop (cfg_model c) /\ exists a, to_rd a (cfg_ms c))
  \/ (fd1chan (cfg_model c) /\ m_halted (cfg_model c) = None /\
      m_vm_lazy (cfg_model c) = [] /\
      exists rest, buf_modeled rest /\
        to_wall_tail segs (Z_to_bv 64 1) (cfg_ms c) rest
          (to_exit segs (Z_to_bv 64 0)))
  \/ on_path segs (Z_to_bv 64 0) c
  \/ on_path segs ec c.

End Drain.

