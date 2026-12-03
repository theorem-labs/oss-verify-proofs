(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (walks over the binary's own segments lifted to the run's segment list; the address check on user-memory reads; munmap; page materialisation). *)
(* Modified by Theorem Labs, 2026-11: made from projects/leptonica/bilateral_fuzzer/proofs/lib/K5/AS/NoReserve.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 59 of its 272 lines of code are new or changed and 758 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Mm Require Import Mmap.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import
  SimInv ExitSim PropExec CatSim MmapSim ShapeAlg DivergeSim LazyFrame SymTac SpinAlg.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_NoReserve () := "C47Corelib7Classes9Morphisms6ProperC47Corelib7Classes?RelationClasses9ReflexiveC47Corelib7Classes9Morphisms:forall_defC4ELinuxProcessSemantics?LinuxProcessSem2Fs4pathC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8eq_transC47Corelib4Init5Logic7f_equalC47Corelib4Init5Logic8eq_ind_rC4ELinuxProcessSemantics?LinuxProcessSem2Fs2FsC47Corelib4Init9Datatypes3appC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC4ELinuxProcessSemantics?LinuxProcessSem5State7PipeBufK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:DivergeSimNmaterialize_model_accesses_nilI4ELinuxProcessSemantics?LinuxProcessSem5State5Model00K47Corelib7Numbers7BinNums8positive03K47Corelib4Init9Datatypes4prod01K47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02C4ELinuxProcessSemantics?LinuxProcessSem5State9m_vm_lazyC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS9LazyFrameEaccesses_outside_lazyC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS9LazyFrameSmaterialize_model_accesses_disjointI47Corelib4Init9Datatypes3nat00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00I47Corelib4Init5Peano2le00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS9LazyFrameDaccess_outside_rangeC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic2or00K47Corelib4Init5Logic2eq01C46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr07C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK46Stdlib9micromega6VarMap1t01K47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02K47Corelib4Init5Logic3and01C46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith4Znat5Nat2Z6inj_leK46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I47Corelib4Init5Logic3and00K47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Logic4True00I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib5Lists4List2InC46Stdlib5Lists4List9in_or_appc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS9NoReserveJaccesses_outside_lazy_inclc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS9NoReserveIaccess_outside_range_monoI47Corelib4Init5Logic5False00I47Corelib4Init9Datatypes6option00C4ELinuxProcessSemantics?LinuxProcessSem5State8m_haltedC4ELinuxProcessSemantics?LinuxProcessSem5State4m_fsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS6CatSim7fd1chanC4ELinuxProcessSemantics?LinuxProcessSem5State=lazy_interiorc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS9NoReserveFmmap_args_ok_noreserveC45stdpp9bitvector;definitions7Z_to_bvC47Corelib4Init5Logic3notK47Corelib7Numbers7BinNums1Z03C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_gprC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapBmmap_off_aligned_bC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap;mmap_anon_bC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall5w_is0C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap>mmap_modeled_bC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z4landC47Corelib4Init9Datatypes4negbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec:bv_eqb_neqC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap?mmap_flags_coreC47Corelib4Init9Datatypes4andbK47Corelib4Init9Datatypes4bool02C4ELinuxProcessSemantics?LinuxProcessSem5State9page_sizeC5ELinuxProcessSemantics?LinuxProcessSem3Sys4Uapi=MAP_ANONYMOUSC5ELinuxProcessSemantics?LinuxProcessSem3Sys4Uapi9PROT_READC5ELinuxProcessSemantics?LinuxProcessSem3Sys4Uapi:PROT_WRITEC5ELinuxProcessSemantics?LinuxProcessSem3Sys4Uapi;MAP_PRIVATEc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS9NoReserve;grant_ok_nrC4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsC4ELinuxProcessSemantics?LinuxProcessSem5State;vm_reservedC4ELinuxProcessSemantics?LinuxProcessSem5State7vm_mapsC47Corelib4Init5Logic3iffC47Corelib7Classes9MorphismsDiff_impl_subrelationC46Stdlib4Bool4Bool=andb_true_iffC47Corelib7Classes9Morphisms:respectfulC47Corelib7Classes9Morphisms@subrelation_reflC47Corelib7Classes9MorphismsFsubrelation_respectfulC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes>Morphisms_Prop@and_iff_morphismC4ELinuxProcessSemantics?LinuxProcessSem5State9alloc_topC56Stdlib6ZArith6BinInt1Z6eqb_eqC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z6ltb_ltC56Stdlib6ZArith6BinInt1Z3lebC56Stdlib6ZArith6BinInt1Z6leb_leC4ELinuxProcessSemantics?LinuxProcessSem5State;region_freeC47Corelib7Classes9MorphismsFreflexive_proper_proxyC47Corelib7Classes9MorphismsBsubrelation_properC47Corelib7Program6Basics4implC47Corelib7Classes?RelationClasses=iff_Reflexivec99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS9NoReserveBgrant_ok_nr_unpackC6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude<errno_ret_inC4ELinuxProcessSemantics?LinuxProcessSem5State>alloc_top_roomK46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing5PExpr04C56Stdlib6ZArith6BinInt1Z3subC6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7PreludeBerrno_ret_in_belowC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap;mmap_errnosC4ELinuxProcessSemantics?LinuxProcessSem5State>stack_max_sizeC4ELinuxProcessSemantics?LinuxProcessSem5State:two_pow_64C4ELinuxProcessSemantics?LinuxProcessSem5StateBstack_max_size_valK46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7MmapSim>munmap_args_okK4ELinuxProcessSemantics?LinuxProcessSem3Run6config01I4ELinuxProcessSemantics?LinuxProcessSem3Run5sstep00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result00C4ELinuxProcessSemantics?LinuxProcessSem3Run?mi_account_stepK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01K4ELinuxProcessSemantics?LinuxProcessSem3Run7step_to01C47Corelib4Init5Logic6eq_symC47Corelib4Init5Logic9False_indK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result02K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result03C4ELinuxProcessSemantics?LinuxProcessSem3Run9sys_inputC4ELinuxProcessSemantics?LinuxProcessSem3Run<apply_effectC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7MmapSim:munmap_effC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7MmapSim=munmap_ok_invC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7MmapSim<munmap_modelc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS9NoReserveJmaterialize_munmap_eff_nilC4ELinuxProcessSemantics?LinuxProcessSem5State:map_removeC4ELinuxProcessSemantics?LinuxProcessSem5State;vm_noaccessC4ELinuxProcessSemantics?LinuxProcessSem5State=maps_subtractC4ELinuxProcessSemantics?LinuxProcessSem5State<vm_start_brkC4ELinuxProcessSemantics?LinuxProcessSem5State6vm_brkC4ELinuxProcessSemantics?LinuxProcessSem5State8vm_limitC4ELinuxProcessSemantics?LinuxProcessSem5State<vm_mmap_baseC4ELinuxProcessSemantics?LinuxProcessSem5State:vm_init_spK4ELinuxProcessSemantics?LinuxProcessSem5State6VmMaps01C4ELinuxProcessSemantics?LinuxProcessSem5State;with_vmmapsC4ELinuxProcessSemantics?LinuxProcessSem5State4m_fdC4ELinuxProcessSemantics?LinuxProcessSem5StateBpage_outside_rangeC4ELinuxProcessSemantics?LinuxProcessSem5StateAm_vm_materializedC46Stdlib5Lists4List6filterK4ELinuxProcessSemantics?LinuxProcessSem5State7VmState01C4ELinuxProcessSemantics?LinuxProcessSem5State4m_ioC4ELinuxProcessSemantics?LinuxProcessSem5State6m_fsysC4ELinuxProcessSemantics?LinuxProcessSem5State6m_procC4ELinuxProcessSemantics?LinuxProcessSem5State5m_limC4ELinuxProcessSemantics?LinuxProcessSem5State6m_timeK4ELinuxProcessSemantics?LinuxProcessSem5State5Model01C4ELinuxProcessSemantics?LinuxProcessSem5Specs<syscall_specC4ELinuxProcessSemantics?LinuxProcessSem5State8m_killedK4ELinuxProcessSemantics?LinuxProcessSem5State5event03C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7MmapSimCmunmap_model_haltedK4ELinuxProcessSemantics?LinuxProcessSem5State5event04C4ELinuxProcessSemantics?LinuxProcessSem5StateIm_killed_of_m_halted_noneK4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7MmapSimCmunmap_no_unmodeledC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7MmapSim=page_round_upC4ELinuxProcessSemantics?LinuxProcessSem3Run@advance_past_svcK4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome01C4ELinuxProcessSemantics?LinuxProcessSem5StateGsyscall_effect_accessesC4ELinuxProcessSemantics?LinuxProcessSem5StateJmaterialize_model_accessesI4ELinuxProcessSemantics?LinuxProcessSem3Run6config00I4ELinuxProcessSemantics?LinuxProcessSem3Run7step_to00K4ELinuxProcessSemantics?LinuxProcessSem3Run7step_to02I4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect00I4ELinuxProcessSemantics?LinuxProcessSem5State5event00K47Corelib4Init5Logic4True01I47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7MmapSim9munmap_okK4ELinuxProcessSemantics?LinuxProcessSem3Run5sstep04c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS9NoReserveEsstep_munmap_inv_lazyK47Corelib4Init5Logic2ex01I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7SpinAlg9srealizes00c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS9NoReserve@node_munmap_lazyC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7SpinAlg;srz_silent1C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8ShapeAlg4TSet".
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require Import FOCore FOStep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Section WithFP1.
Context {fx : FPState}.

Lemma materialize_syscall_effect_nil :
  forall (m : Model) (r : word) (zs us : list (word * word)),
  materialize_model_accesses m
    (syscall_effect_accesses (mkEffectU r [] zs us [] []))
  = Some m.
Proof.
ltac2:(KReplay.run1 (kr_t_NoReserve ()) ["WithFP1"] "h01mh11rh22ush32zsp;1p;2p-1R0p10000p4p710p9P0p1000Sp4p710p9P0p1001?p4p710p9p1001fp4p70R0p1002Vp4p710R1p8P0p10032p4p710R2p8P0p1003Pp4p7210R3p8P0p1003mp4p710R0p8p1004Kp4p70R4P1p8P4P2p8P4P3p8P4P0p8P4p10059p4p710p8p1005Vp4p7210R4P1p8P4P2p8P4P3p8P4P0p8p1006Bp4p70R4P1p8P4P2p8P4P3p8P4P0p8g0078j10Tg007]j15Tg008;j12Tg008^j21Tg009>j14Tg009^j13Tg00;Qg00<G#0#0#0#0#0#0#5#2R01100#4R0f3#3X20W3W1W0o"). Qed.

Lemma materialize_syscall_effect_copyin_disjoint :
  forall (m : Model) (r : word) (a : word) (n : nat),
  accesses_outside_lazy [(a, n)] (m_vm_lazy m) ->
  materialize_model_accesses m
    (syscall_effect_accesses (with_copyins [(a, n)] (mkEffect r [] [])))
  = Some m.
Proof.
ltac2:(KReplay.run1 (kr_t_NoReserve ()) ["WithFP1"] "h04Houth11ah21mh31nh41rp;1p;2p;4p;3g0078j10Tg007]j19Tg008;j14Tg008^j23Tg00<lj42Tg00=Lj18Tg00=lj31Tg00>Lj15Tg00?Dj26Tg00@mj37Tg00;Qg00<G#0#0#0#0#0#0#9#4R0g00BdR11301R2P0P1f1R3f0R4C2%82R531f3#5'6f4P0P1f2P3C2=125;74W0W3X10W4W2o"). Qed.

Lemma materialize_munmap_eff_nil : forall (m : Model) (ms : machine_state),
  materialize_model_accesses m (syscall_effect_accesses (munmap_eff ms))
  = Some m.
Proof. intros m ms. exact (materialize_model_accesses_nil m). Qed.

Lemma access_outside_range_mono : forall (a : word) (n n' : nat) (lo sz : word),
  (n' <= n)%nat ->
  access_outside_range a n lo sz ->
  access_outside_range a n' lo sz.
Proof.
ltac2:(KReplay.run1 (kr_t_NoReserve ()) ["WithFP1"] "h04__x1h14__x2h24__x3h32Hdh42Hah54Hle0h67__arithh74__ffh86__sat1h96__sat2h:8__varmaph;5__with<4__x4h=4cstrh>5cstr0h?1Hh@3HlehA3HnwhB1ahC2lohD1nhE2n'hF2szp;1p;2p;4p;3p;<p;7p;8g0078j14Tg007]j1dTg008;j1STg00DJR0j2=Tg00Ddj4HTg00FLj22Tg00G6R1j13Tg00GVj2:Tg00H3j1ATg00HQj2NTg00HnR2j20Tg00IJR3j2;Tg00Idj27Tg00J>j4GTg00Jej1ETg00KJj2VTg00L2j2DTg00LNj3UTg00M2j1CTg00MQj2@Tg00N:j3BTg00Ncj2RTg00=Lj1QTg00=lj3PTg009>j1OTg00OOj2<Tg00Omj4>Tg00PKj1MTg00Pij1LTg00QTj28Tg00R7j1KTg00R\j1JTg00S>j3?Tg00Saj2ITg00TDj3TTg00Tgj2cTg00UIj2bTg00V5j3aTg00VOj3^Tg00Vnj4]Tg00W`j1\Tg00X>j3YTg00XXj3ZTg00Y2j4[Tg00YMl<XTg00Z2j4WTg00Z]j7_Tg00[Aj8`Tf2R4f1R5':f0R6'0p=1g00BdR7g00[eR8P0P1P2g00\Cf5R2f4R1f3R0P4P5P6M<Xp=FP8P5g00\eP6CWp=6P5g00]LR9g00]kR:P:g00^KR;P6g00^kF_p=5P0P9P:P:P;P4P5P6G`p=9g00<GR9#4R<#4R=#4#4#4#4R>#dR?#SR@1=40P2P1P4P5CHg00_Kf6RA,2?RB%32':RC%A<RD%A>R>'NRE'012?0RF,0C12?4=1FB';f7RFP2P1P0CHP6f8RC,2?RG%3F;1Ef9RH,2?RI%3CRJ;1B12?2=1BI';f:RK,2?RL/:JRM/0E12?FRN,0MA1NBLRB';1=CH%3HRM,0JROPCPJ178JPHPM178MEFP2CGPO%EKROg00_fRH%3KRJ'0RCPOPC1VD>RC1DHD10H>1DHE[[RO10HDRPg00`DRQAUD>5UW4R>10HE\Q^4PRPg00``RQg00aLRR#CRS#C,@81@8S1@8R5B85B8g00ak'R%QQ3PRR%OQRQP81<84P51<80RSC>%M8RT%L8RU188<R<%K9,88RV'6,5U%J:R:PU1889R9=?8V1I8D=T8?RD'6,5UP:A?89<RW/6D,5UC9C91cU;R;P6P4g00bWRDg00c7RX'71b64=aDXdA^8H5C]RXb7b:b;X08X18X281054A150E1:40RD/0E[[^08^18^28P6f?RE#3f>#3f@RY,2?P2PFO5b6b8b9b>b=b5P3A1LMNPBf;RB,2?RL?1MGA1GNLRN';P6A1LJGf<RL,2?RM?1JIR3A1IGMRM1=KB%3BRI,0JRGPKPJ178JPBPI178IEFPFCGPG%ELRG%3L,0HRHPGPHPCPOP>PPPRPQP8P81<81P4%\8C>P5PSC>PTPU188=R=,6<,5UP:PUA?89=/6V,5UP:16WV,5UC9C9P;PXb7b:b;X08X18X28X<81050A151010D1[[^08^18^28^<8P6fA#312?E%3YfB,2?P2PAO6b6b8b9b>b=b53YW3P6O1AZ3M6X3NP6O1n200100000021100010000C[W3WAP5P6O2n2001000000121000000W?W@XF@XC@XE7XD7WBo"). Qed.

Lemma accesses_outside_lazy_incl :
  forall (accs accs' : list (word * nat)) (lazy : list (word * word)),
  (forall x, In x accs' -> In x accs) ->
  accesses_outside_lazy accs lazy ->
  accesses_outside_lazy accs' lazy.
Proof.
ltac2:(KReplay.run1 (kr_t_NoReserve ()) ["WithFP1"] "h03Hinh15Hinclh23Hlzh34Houth41ah54accsh65accs'h74lazyh82loh91nh:2szh;1xp;1p;2p;3p;4g0078j10Tg007]j17Tg008;j16Tg008^j23Tg009>j15Tg00cWj31Tg00?Dj24Tg00<lj42Tg00<G#0#0#0#0#0#0#7#6R0g00BdR1'3R2#5R31300R4#5f0R5f2R6512f1R7f4R8512[^;2f3R9/47P0P1P9P6C2f7R:512P0P0P6P7C2=14:f6f5R4P8P9P6P:P0P1P4P8C2P7O2P5O6W2W0X:0X80X91X401496eW3W1W7X63W5o"). Qed.

Lemma accesses_outside_lazy_app_l :
  forall accs1 accs2 lazy,
  accesses_outside_lazy (accs1 ++ accs2) lazy ->
  accesses_outside_lazy accs1 lazy.
Proof.
ltac2:(KReplay.run1 (kr_t_NoReserve ()) ["WithFP1"] "h04Houth12Hxh25accs1h35accs2h44lazyh51xp;1p;2p;3p;5g0078j10Tg007]j1:Tg008;j18Tg008^j23Tg009>j14Tg0059j32Tg00?Dj29Tg00cWj31Tg00X>j37Tg00cnj56Tg00dLj55Tg00<G#0#0#0#0#0#0#:#8R0g00Bd'3R1#4R21300#4f2R0f1R3521f0R4'9f3R5=210P5P3f4R59114P1f5R0P5P3A1130A1135;74D6W1X51P4D5W0W4X32W2o"). Qed.

Lemma accesses_outside_lazy_app_r :
  forall accs1 accs2 lazy,
  accesses_outside_lazy (accs1 ++ accs2) lazy ->
  accesses_outside_lazy accs2 lazy.
Proof.
ltac2:(KReplay.run1 (kr_t_NoReserve ()) ["WithFP1"] "h04Houth12Hxh25accs1h35accs2h44lazyh51xp;1p;2p;3p;5g0078j10Tg007]j1:Tg008;j18Tg008^j23Tg009>j14Tg0059j32Tg00?Dj29Tg00cWj31Tg00XXj37Tg00cnj56Tg00dLj55Tg00<G#0#0#0#0#0#0#:#8R0g00Bd'3R1#4R21300#4f2R0f1R3521f0R4'9f3R5=210P0P3A1145P1f5R5f4R0P3A1135A1130;74D6W1X51P4D5W0W4X32W2o"). Qed.

Lemma accesses_outside_lazy_shrink :
  forall (a : word) (len n : nat) (lazy : list (word * word)),
  (n <= len)%nat ->
  accesses_outside_lazy [(a, len)] lazy ->
  accesses_outside_lazy [(a, n)] lazy.
Proof.
ltac2:(KReplay.run1 (kr_t_NoReserve ()) ["WithFP1"] "p'0h01Hh13Hinh22a'h31eh42n'h52Hah63Hleh73Hlzh82Hnh94Houth:1ah;4lazyh<3lenh=2loh>1ni001nh?2szi011bi021pp;1p;2p;3p;4p;6p;7g0078j12Tg007]j1BTg008;j1<Tg008^R0j26Tg009>j1ATg00DJj2?Tg00=Lj1;Tg00=lj35Tg00?Dj27Tg00cWj33Tg00<lj48Tg00V5j31Tg00Ddj44Tg003Pj6:Tg00Idj2@Tg00X>j3>Tg00f:j7=Tg002Vj69Tf2R1g00BdR2f1R3f0R4C8p=0g00<G#2#2#2#2#2#2#B#<R51655R6#A1?311652R7f4R8f3R9505%;7R:35/73A0591f9R;f7R<505=57:537P5P5P1P3C8=36<g00IJf;R6=05;f5R==058R>517A37>:f6R>P=P8P9C4P3f<R8f:R?505A05>=R@517P7P2P0P5P2P2P4P4n2001102000120101100X37f=RA=056A05<>P4E:A126>P7P5P0P5P2P5P4P3n2001102000120101100X37f>R0=058f8RB=05<P3E:A150Bf?RC=15;A120;P5fAR0P4P6P?P;C4X25P2PCfBP4P?P;C4X42P0f@RDPCP;PBPAP8P0PDP;PBA050DRD=17DA37D:1@7D3>P>O6F=P?P4E9P6P3E9W8W5P4O1b0P4O1b0W1P4O1A37@:g00ggPBP<P>P=C4P4n010000000W0P4O1n200100000021100010000W7W1X?5X=5X42X25A05=9=57:/71eW9W6W;X>2X<2W:o"). Qed.

Definition mmap_model_noreserve (a n : word) (m : Model) : Model :=
  vm_add_lazy a n (mmap_model a n m).

Lemma mmap_model_noreserve_halted : forall a n m,
  m_halted (mmap_model_noreserve a n m) = m_halted m.
Proof.
ltac2:(KReplay.run1 (kr_t_NoReserve ()) ["WithFP1"] "h01ah11mh21np;1p;2g0078j10Tg007]j15Tg008;j12Tg00hDj11Tg00hfj14Tg00Idj23Tg00<G#0#0#0#0#0#0#5#2R0g00;Q%10f0#4'3W1X20W0o"). Qed.
Lemma mmap_model_noreserve_fs : forall a n m,
  m_fs (mmap_model_noreserve a n m) = m_fs m.
Proof.
ltac2:(KReplay.run1 (kr_t_NoReserve ()) ["WithFP1"] "h01ah11mh21np;1p;2g0078j10Tg007]j14Tg008;j12Tg00i]j11Tg00Idj23Tg00<G#0#0#0#0#0#0#4#2R0g00;Qg004Kf0#1'3W1X20W0o"). Qed.
Lemma mmap_model_noreserve_fd1chan : forall a n m,
  fd1chan m -> fd1chan (mmap_model_noreserve a n m).
Proof.
ltac2:(KReplay.run1 (kr_t_NoReserve ()) ["WithFP1"] "h01Hh11ah21mh31np;1g0078j10Tg007]j13Tg008;j12Tg00jPj11Tg00<G#0#0#0#0#0#0#3#2R0g00;Qf0R1#1P1W0W2X30W1o"). Qed.

Lemma mmap_model_noreserve_lazy : forall a n m,
  m_vm_lazy (mmap_model_noreserve a n m) = lazy_interior a n ++ m_vm_lazy m.
Proof.
ltac2:(KReplay.run1 (kr_t_NoReserve ()) ["WithFP1"] "h01ah11mh21np;1p;2p;3g0078j10Tg007]j18Tg008;j12Tg008^j21Tg009>j17Tg00khj26Tg00>Lj13Tg0059j34Tg00Idj25Tg00<G#0#0#0#0#0#0#8#2R0g00;Q1100R1#7f2f1'6f0#3541'5W1X20W0o"). Qed.

Definition mmap_args_ok_noreserve (ms : machine_state) : Prop :=
  ms_gpr ms 1 <> Z_to_bv 64 0 /\ ms_gpr ms 2 = Z_to_bv 64 3
  /\ ms_gpr ms 3 = Z_to_bv 64 16418 /\ ms_gpr ms 4 = Z_to_bv 64 (-1)
  /\ ms_gpr ms 5 = Z_to_bv 64 0.

Lemma mmap_args_ok_noreserve_gates : forall ms,
  mmap_args_ok_noreserve ms ->
  mmap_off_aligned_b (ms_gpr ms 5) = true /\
  mmap_anon_b (ms_gpr ms 3) = true /\
  w_is0 (ms_gpr ms 1) = false /\
  mmap_modeled_b (ms_gpr ms 2) (ms_gpr ms 3) (ms_gpr ms 5)
  = true.
Proof.
ltac2:(KReplay.run1 (kr_t_NoReserve ()) ["WithFP1"] "h01bh11Hh22H1h32H2h42H3h52H4h62H5h72msp;1p;2p;3p;6p;4g00ldj1RTg007]j1QTg008;j1KTg00M2j1@Tg00nNj2BTg00o4j1HTg00R7j1ETg00H3j1GTg0078j1ATg00oMj1JTg00okj20Tg010ij1?Tg0120j1>Tg0130j17Tg013jj3:Tg00_KR0j25Tg00FLj2ITg014mj2PTg015Mj26Tg00Idj2OTg003mj69Tg015jj2NTg016Hj1MTg016fj4LTg00GVj2FTg018Cj1DTg019Gj28Tg00Y2j4CTg00V5j3;Tf0R1#A#Ap=<f3R2f2R3f1R4'0;;1p=1f4R51023;;4/51p=2g00bWR6g019e7;1p==g00c7R79;61p=3A;647/51p=4g00CC%R1P0g00<GR8#<#<#<R9#QR:#KR;P4g00aL#@R<g00_fR=,B:R>C1#HP;P4%@<R?%E8#G,B:R@P;P4%@?RA%<9#E#A#<#E#A#G,B:R9P;P4%@ARB%J8,B:R8P;P4%@BRCP>C1D2D2D2103CRD#?103ARE#>103<#7#=103??:ED#3'5'4'4P1P;P2P<P>C1#HP;P5P?P@P;P5PAP9P;P5PBP8P;P5PCP>C1D2D2D2P0P;f5R5P?P@C1P;P5PAP9P;P5PBP8P;P5PCP>C1D2D2f6R2/0CRE#?102ARD#>102<#7#=102??:DE#3'5'4'4P1P;f7P?P@C1P;f8RDPAP9P;PDPBP8P;PDPCP>C1D2D2P0P;f9RDPAP9C1P;PDPBP8P;PDPCP>C1D2f:RE/0CR2#?10EAR3#>10E<#7#=10E??:32#3'5'4'4P1P;f;PAP9C1P;f<R3PBP8P;P3PCP>C1D2P0P;f=R0PBP8C1P;P0PCP>C1f>R3/0CR2#?103ARE#>103<#7#=103??:E2#3'5'4'4P1P;f?PBP8C1P;f@PCP>C1fAR8/0CRB#?#3RE108AR2#>#3R3108<R<#7#=RF108?R8?:2B#3R?'5RG'5P;P>1I:1RHg01:E'P/6=#3X0;1O67R7PBP1E9PEeP3PGP;P9g01;=RG,NH/6=#M#3X0;P7P2P5E9P3ePFP?P:P<P>P0CLPFeP;P@g01<<g01=7'FRF,6HfBRH/0A#Dg01>3/FGRG'6'810HC#7RH'8#3X0;P;P91I:@/6FRF%D1/6G'8/8H#3X0;P;P>%D9/6G,8F%71'8#3X0;P7PBP1E9P2P5E9P8PDE9P?eCCCCCCW6W5P4P1O2n2001000000121000000W1W4P4P1O2n2001000000121000000W1W3P4P1O2n2001000000121000000W1W2P4P1O2n2001000000121000000W1W7o"). Qed.

Lemma mmap_noreserve_b_flags : mmap_noreserve_b (Z_to_bv 64 16418) = true.
Proof.
ltac2:(KReplay.run1 (kr_t_NoReserve ()) ["WithFP1"] "p;2g00Idj20Tg00bWg00c7'0o"). Qed.

Definition grant_ok_nr (hint : word) (m : Model) (a : word) (n : Z) : bool :=
  (bv_unsigned a mod page_size =? 0)%Z && (0 <? bv_unsigned a)%Z
  && (bv_unsigned a + n <=? alloc_top (m_vmmaps m))%Z
  && region_free (vm_reserved (m_vmmaps m) ++ vm_maps (m_vmmaps m)) a (Z_to_bv 64 n).

Lemma grant_ok_nr_unpack : forall hint m a n,
  grant_ok_nr hint m a n = true ->
  (bv_unsigned a mod page_size = 0)%Z /\ (0 < bv_unsigned a)%Z /\
  (bv_unsigned a + n <= alloc_top (m_vmmaps m))%Z /\
  region_free (vm_reserved (m_vmmaps m) ++ vm_maps (m_vmmaps m)) a (Z_to_bv 64 n) = true.
Proof.
ltac2:(KReplay.run1 (kr_t_NoReserve ()) ["WithFP1"] "h01Hh11mh21nh35lemmah42H1h52H2h62H3h71Ah81Bh92H4h:1ah;4hintp;1p;4p;2p;3p;8p;6p;=g0078j1BTg007]j1bTg008;j1[Tg01?0j4VTg00FLj21Tg019Gj28Tg01@Oj13Tg008^j2UTg01AFj1>Tg01B@j15Tg00nNj24Tg01C6R0j2KTg00_KR1j22Tg01COR2j3\Tg01D@j2JTg01Daj4HTg01EHj2ZTg01F5j8PTg01Fhj3XTg01G^R3j6WTg00L2j2:Tg00GVj2?Tg01HPj1CTg00Hnj2<Tg015Mj2GTg00V5j3=Tg01IHj2aTg01Ihj2NTg01JEj2`Tg01Jej2MTg01KBj2_Tg00Y2j4LTg014mj2STg0059j3RTg01Kbj3QTg01L\j4^Tg01MOl=]Tg00bWR4f0R5g00c7R63=p=0g01:ER7,S5g00_fR8'Gp=;1N85p=7f2R9f1R:'?%C5'Mp=9f4R;f3R<;R9?Q:5p=FA=456,2:p=6p-0R=P=P0P0P5P0g01N>R>P2GPp=Y%>:=R95p=AAQ9:5==46p=@P=P0P:P5C^p=IP5P:P1P3P9g00^kP<P;f5R3f6R6f7R4f8R2f9R?M=]p=O1S57p=Dg00[eR7?=58p=E1G58p=Tg00<G#B#B#B#B#B#B#bR@#[RAg00;QP<P9P:P5CV#011@9RB#;%7B'8%3<RC99B:'8RB1UAARD%>C%5CP914@:DFRC'8#0%0B/6CRE'K11@<RF#;%7F'8RG%3;RH99F9RF'8RIPD%>H%5HP<14@9DFRH'8#0%0IRI%0HRH'2;\5W31JBCP5O2PE%0G/6FRE,KIP=^8=RI^7=RCP=P=\=P0P=P=P0P0CHRBCHRJP=PIP0P=P=P0P>CHR>CHRKP=PIP0P01Z=0RIPBP>%YIGPRI11@;R>#;RB%7>RL'8RM%33RN99><R>'8#0%0MRM%0>R>'2P5%5N9ADN14@<7@;RNPNg01N\9X=0R=/INM:OW31JGFP5O212EH%0B/6LRE,KMPCPJPKPI11@3RI#;RK%7IRJ'8#0RC%36RM99I;#0RI'2%0K/6JRJ/2IRKPCPJP5PIPI1I=IEW%5M9ADM14@;7@3RMPM1I=MM:OW31JBLP5O212E>/2NP1PKPM11@6RM#D#E1:8M1?M3%34RM#C'<PD%>M%5MP614@3DF'6'2'2P511@4RM#;#0%7M'6%3299M6'6P111@2RM#;#0%7M'6%3?99M4#0f:RM#3R4%545AD14@27@?11@MR2#DR4#E1:821?2?f;RK#3RN#C'<PD%>N%5NPM14@?DF'6'2'2[P5%T4#0%72'6P111@KR2#;#0%72#0f<R2,1@f=R4#379K#0f>RK#3R?%5?5AD14@27@411@KR2#D#E1:821?24f?R?#3RM#C'<PD%>M%5MPK14@4DF'6'2'2[[P511@4#;#0%72#011@?f@R2#379K#0fA#3RK%5K5AD14@?7@2P11G:5#0A=79:[R2A=7:51G9:#0R?[A=7<9\?1a:5P:n2001000000120000000X17X27P2^17^27P5fB,1@#DR2P8P;O3%E2P11N:5#01:9:[R21::51N9:#0R?[1:<9\?1`:5P:n2001000000120000000X17X27P2^17^27P5P8fD,1@R2P3O31:82P11M:5#01<9:[R11<:51M9:#0R2[1<<9\21_:5P:n2001000000120000000X17X27P1^17^27P5fFR1,1@fE'?R2fGR<#3#CR3P6O31<2311@<R3#D#E1:83R81?31fH#3R3#C'<R2%539AD314@17@<R<'2R1'2P;P8P1P9P2P<P5P6CLCLCLb6b0b5b0b4b0W9W6W5W4P:P5O2n2001000000121000000W0P:P5O2n2001000000121000000W0P:P5O2n2001000000121000000b0b0b0W0X27X:AW1W;o"). Qed.

Lemma grant_nr_not_errno : forall hint model a n,
  (0 <= n)%Z -> grant_ok_nr hint model a n = true ->
  errno_ret_in mmap_errnos a = false.
Proof.
ltac2:(KReplay.run1 (kr_t_NoReserve ()) ["WithFP1"] "h01Hh12Hah24__x1h34__x2h44__x3h54__x4h62H0h73Hceh82Hgh92Hnh:2_Hh;3_H0h<3_H1h=7__arithh>4__ffh?6__sat1h@6__sat2hA8__varmaphB5__withC1ahD2a0hE4hinthF5modelhG1np;1p;2p;4p;5p;3p;7p;8g0078j1ATg007]j1_Tg008;j1ZTg00Hnj26Tg01?0j4hTg01OLj5^Tg00FLj20Tg014mj2ITg01@Oj12Tg01HPj15Tg008^j2lTg01AFj19Tg01B@j18Tg0059j3=Tg00nNj2:Tg01Kbj3;Tg00_KR0j23Tg01Q2j2MTg00Idj2]Tg01R:j1\Tg00GVj2KTg00L2j2JTg00H3j1DTg00V5j3>Tg00KJj2[Tg00HQj2YTg00LNj3XTg00oMj1WTg01S7j2VTg00M2j1CTg00MQj2@Tg01SXj3UTg00N:j3BTg00Ncj2TTg00=Lj1rTg00=lj3qTg009>j1pTg00OOj2STg00W`j1oTg00Omj4RTg00PKj1kTg00Pij1jTg00QTj2ETg00Saj2GTg00Z2j4OTg00R\j1gTg00R7j1fTg00S>j3PTg00TDj3dTg01TAj3eTg00Tgj2cTg00UIj2bTg00VOj3aTg00Vnj4iTg01Tdj2QTg01UAj4`Tg00Z]j7mTg00[Aj8nTf0R1#A#Ap=1g00bWR2g00c7R37>1p=4g00[eR4g00_fR57>1p=H1J51p=<f2R6f1R7'K/61p=7g019e9>21p=LP7g00]LR8g00]kR9P9g00^KR:P1g00^kFmp=?P4P7g00\eP1COp=Nf3R;P8P9P9P:P6P7P1Gnp=Fg00<GR8#AR<#AR=#1#1R>#_R?#ZR@g00;Q1651f4RAP;P6P7Ch#4f5RBPAP;P6P1D^10?;RCg01:ERD'I#H%<C%2ARE#597C61l@@RC%9E%8E3=1:?67;;#4'3'3'3P010?ARE/ID#H%<E%2BRF#597E;%9F%8F5=C1:?;7;A#4'3'3g01VORF/MB#LP1f6RB,0?/ID#Hf7RD,0?RE#<f8RG#2RH#597EB%9H%8H5=C1:?B7;D#4'3'3P010?GRH#<f9RE#2RI#597HD%9I%8I5=C1:?D7;G#4'31MFE#LP1f:RE,0?#<f;RG,0?f<RD#2RI#577E%9I%8I5=C1:?E7;G#4'3P010?Df=R0#2RE#577G%9E%8E5=C1:?G7;D#41MF0#LP1f>RD,0?f?RG#2#5770f@R0#2RE#9%8E5=C1:?D7;G#4PFP01]23R3fA#2R2#\%52g01WOR2'Kg01XLR0'Jg01YE%1>#1#1RF#A#1#1#1#1#1#DRG9>42%D<RD%D>R>'[%<D165>1YD>RC#<[[165DREg00`DRIAXD>7UW1165C\I^1Eg00``RE%W8,V4g00aLRI#CR>#CRH#CRJ#C,@45U41@4J1@4H1@4>1@4I5B45B45B45B4g00ak'T%rE3q%pEP4P41S4AP6%o4CRP71S4;CR%k4%j4REP41E4=R=g01ZF1G4GCO,?E%g9R9PEP4%f8,E4RI=P4=g01Zm1G4D=d4?RDCO,?EP9PE1E48R81E4<R<5P4/NI,?EP9PE1G45/N<,?EP9%DFRF,G49e4D,N8,?ECFCFCFCF1cE:P1P6P31b16#4dAa457Cib>bAbBX24X34X44X54A>4;G1K;A/JCA76;A165A1QCF,6A[[[[^24^34^44^54P1P2fF#2#5fDfE,0?P;PAPBfCO8b=b?b@fB,0?1Q0F'6eb6b0C`W<W7P7P1O2n2001000000121000000W0W;P7P1O2n2001000000121000000W0W:P7P1O2n2001000000121000000bDW8W9XG4XC@WFWEo"). Qed.

Section WithSegs.
Variable segs : list Segment.

Lemma sstep_munmap_inv_lazy : forall ms model x8 evs st,
  m_halted model = None ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 215%Z ->
  munmap_args_ok ms model ->
  sstep_cfg segs alloc_forced_cfg (mkCfg ms model) evs st ->
  evs = [] /\
  st = SNext (mkCfg (advance_past_svc (apply_effect ms (munmap_eff ms)))
                    (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model)).
Proof.
  intros ms model x8 evs st Hh Hsvc Hno Hargs Hss.
  inversion Hss; subst; try congruence.
  -
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      Hn : ~ spurious_refusal_cfg _ _ _ _ |- _ =>
      assert (Hx : x = x8) by congruence; subst x; rename Hn into Hns;
      destruct (munmap_ok_inv segs ms x8 model eff model' evs0 Hno Hargs H3) as (Hevs & Hcase);
      subst evs0
    end.
    split; [reflexivity|].
    destruct Hcase as [(e & HIn & -> & ->) | (-> & ->)].
    + exfalso. exact (Hns (munmap_errno_spurious segs ms model x8 e Hno Hargs HIn)).
    + match goal with
      | Hmat : materialize_model_accesses
          (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model) _ = Some _ |- _ =>
        rewrite materialize_munmap_eff_nil in Hmat;
        inversion Hmat; subst
      end.
      reflexivity.
  -
    exfalso.
    match goal with
    | H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      Hmat : materialize_model_accesses ?model' _ = None |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (munmap_ok_inv segs ms x8 model eff model' evs0 Hno Hargs H3)
        as (_ & Hcase);
      destruct Hcase as [(e0 & HIn0 & -> & ->) | (-> & ->)];
      [ match goal with
        | Hn : ~ spurious_refusal_cfg _ _ _ _ |- _ =>
          exact (Hn (munmap_errno_spurious segs ms model x8 e0 Hno Hargs HIn0))
        end
      | rewrite materialize_munmap_eff_nil in Hmat; discriminate ]
    end.
  -
    exfalso.
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      H6 : m_halted ?model' = Some ?code |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (munmap_ok_inv segs ms x8 model eff model' evs0 Hno Hargs H3)
        as (_ & Hcase);
      destruct Hcase as [(? & ? & _ & ->) | (_ & ->)];
      [ rewrite Hh in H6
      | rewrite munmap_model_halted, Hh in H6 ];
      discriminate
    end.
  -
    exfalso.
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      H6 : m_killed ?model' = Some _ |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (munmap_ok_inv segs ms x8 model eff model' evs0 Hno Hargs H3)
        as (_ & Hcase);
      destruct Hcase as [(? & ? & _ & ->) | (_ & ->)];
      [ rewrite (m_killed_of_m_halted_none _ Hh) in H6
      | rewrite m_killed_of_m_halted_none in H6;
        [| rewrite munmap_model_halted; exact Hh] ];
      discriminate
    end.
  -
    exfalso.
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model Unmodeled |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      exact (munmap_no_unmodeled segs ms x8 model Hno Hargs H3)
    end.
Qed.

Lemma node_munmap_lazy : forall ms model x8,
  m_halted model = None ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 215%Z ->
  munmap_args_ok ms model ->
  node_ok segs (mkCfg ms model) unit (fun _ => [])
    (fun _ => mkCfg (advance_past_svc (apply_effect ms (munmap_eff ms)))
                    (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1))
                                  model)).
Proof.
  intros ms model x8 Hh Hsvc Hno Hargs. split.
  - intros []. apply (sstep_cfg_syscall_ns segs alloc_forced_cfg ms model x8 (munmap_eff ms)
                        (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model)
                        (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model) []).
    + apply spurious_refusal_not_refusal. exact (munmap_eff_not_refusal segs ms model x8 Hno).
    + exact Hh.
    + exact Hsvc.
    + apply munmap_ok; assumption.
    + rewrite munmap_model_halted; exact Hh.
    + apply materialize_munmap_eff_nil.
  - intros e st Hss.
    destruct (sstep_munmap_inv_lazy ms model x8 e st Hh Hsvc Hno Hargs Hss)
      as [-> ->].
    exists tt. split; reflexivity.
Qed.

Lemma srz_munmap_lazy : forall ms model x8 T,
  m_halted model = None ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 215%Z ->
  munmap_args_ok ms model ->
  srealizes segs (mkCfg (advance_past_svc (apply_effect ms (munmap_eff ms)))
                   (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model)) T ->
  srealizes segs (mkCfg ms model) T.
Proof.
  intros ms model x8 T Hh Hsvc Hno Hargs Hc.
  eapply srz_silent1; [apply (node_munmap_lazy ms model x8); assumption | exact Hc].
Qed.

Inductive msteps_acc
    : machine_state -> machine_state -> list (word * nat) -> Prop :=
| msta_refl : forall ms, msteps_acc ms ms []
| msta_step : forall ms ms1 ms2 ranges accs,
    ms_svc_pending ms = None ->
    RiscvSemantics.step_accesses segs ms
      = MachineOk (@mkAccessReport machine_state ms1 ranges) ->
    msteps_acc ms1 ms2 accs ->
    msteps_acc ms ms2 (ranges ++ accs).

End WithSegs.

End WithFP1.
Ltac stepacc_pipeline Hfetch Hecall Hdecode :=
  unfold RiscvSemantics.step_accesses;
  cbn [ms_pc ms_pc_val mkst];
  rewrite Hfetch;
  cbv beta iota;
  unfold RiscvSemantics.decode_exec_accesses;
  rewrite Hecall;
  cbv beta iota;
  rewrite Hdecode;
  cbv beta iota zeta delta
    [RiscvSemantics.interp_eff_accesses
     RiscvSemantics.width_bytes RiscvSemantics.width_bytesZ
     Sem.exec Sem.load_val Sem.store_val
     Sem.rget Sem.rset Sem.with_regs Sem.with_pc Sem.with_resv
     Sem.inval_resv Sem.w0 Sem.w1
     Sem.c_regs Sem.c_fregs Sem.c_pc Sem.c_fcsr Sem.c_resv
     ms_regs ms_pc_val ms_svc_pending ms_resv ms_mem ms_rom mkst];
  rewrite ?bv_eqb0_is_x0.
Section WithFP2.
Context {fx : FPState}.

End WithFP2.
