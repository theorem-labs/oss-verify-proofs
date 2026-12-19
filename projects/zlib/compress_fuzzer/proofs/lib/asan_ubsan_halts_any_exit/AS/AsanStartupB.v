(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanStartup.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 36 of its 134 lines of code are new or changed and 79 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Tgt_compress_fuzzer_both.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import PropExec.
Ltac2 kr_c_AsanStartupB () := "C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit:argH0_highI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:AxSymExec33AX23env00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4bool00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit5argH0K47Corelib4Init9Datatypes4bool01C56Stdlib6ZArith6BinInt1Z2leC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP4CEILC45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit;argH0_agreeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS9AxSymRun39env_agreeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP3NX0I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP5xnode00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS6x_stmtC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS?AsanPlanImagesB5ASEGSC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS;AsanTablesB6ASAN_BC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit5LIMITC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP6rseq_zC4ELinuxProcessSemantics?LinuxProcessSem5State7kb_rseqC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=SumsBothCloseJasan_node_x_sound_XIMemsetC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=SumsBothCloseJasan_node_x_sound_XIMemcpyC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=SumsBothCloseIasan_node_x_sound_XMemsetC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=SumsBothCloseIasan_node_x_sound_XMemcpyC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=SumsBothCloseLasan_node_x_sound_XMemIsZeroC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2ASCAsanNodesStartXBothNnode_x_sound_XEnvScan_asan_genC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2ASCAsanNodesStartXBothMnode_x_sound_XPnScan_asan_genC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS?AsanNodesStartX>x_sound_layoutC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=SumsBothCloseKasan_node_x_sound_XIStrncpyC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=SumsBothCloseJasan_node_x_sound_XPopFreeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:AsanSmearBHasan_node_x_sound_XSniffC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS?AsanPlanImagesB7asan_wxC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS?AsanPlanImagesB<asan_in_hullC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS?AsanPlanImagesB<asan_hull_okC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanHeapSortBKasan_node_x_sound_XHeapSort".
Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import
  ShapeAlg SpinAlg AgentLib AsanAcct AsanAcctImagesB AxSymExec3 AxSymExec3Sound AxSymRun3
  AsanPlanCore AsanPlan AsanPlanSound AsanPlanSound2 AsanPlanImagesB AsanInit AsanTablesB
  AsanNodesIface AsanNodesMmA AsanNodesMmB SumsBothClose AsanNodesStartX AsanNodesStartXBoth AsanSmearB AsanHeapSortB.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_AsanStartupB () := "I47Corelib4Init9Datatypes4list00K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00K47Corelib7Numbers7BinNums8positive01C4ELinuxProcessSemantics5Riscv7Prelude5bvmapI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS5cs_ok00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS6alwaysI47Corelib4Init5Logic2eq00c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS<AsanStartupB3XN0K47Corelib4Init9Datatypes6option01C47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS9AxSymRun39env_agreeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP3nxtI47Corelib4Init5Logic3and00C4ELinuxProcessSemantics?LinuxProcessSem5State4m_fsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP2pcC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS6cfg_ofI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7SpinAlg9srealizes00C47Corelib4Init5Logic9False_indC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS:node1_stmtC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS8ext_stmtI4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP6atable00I47Corelib4Init9Datatypes3nat00I47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:AxSymExec33AX23env00K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes4bool00C4ELinuxProcessSemantics?LinuxProcessSem2Fs2FsI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:AxSymExec33AX24expr00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP3acs00I4ELinuxProcessSemantics?LinuxProcessSem5State5Model00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8ShapeAlg4TSetK47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic5False00I47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01I47Corelib4Init9Datatypes4prod00c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS<AsanStartupB3XE0K47Corelib4Init9Datatypes4prod01K47Corelib4Init9Datatypes4list01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS2WpC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8ShapeAlg6t_emitC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS9emit_stmtI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP6spiece00I4ELinuxProcessSemantics?LinuxProcessSem5State5event00c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS<AsanStartupB3XB0C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8ShapeAlg6t_alt2C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS9ext2_stmtC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit:argH0_highC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit5argH0C45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit;argH0_agreeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS6x_stmtC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=SumsBothCloseJasan_node_x_sound_XIMemsetC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=SumsBothCloseJasan_node_x_sound_XIMemcpyC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=SumsBothCloseIasan_node_x_sound_XMemsetC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=SumsBothCloseIasan_node_x_sound_XMemcpyC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=SumsBothCloseLasan_node_x_sound_XMemIsZeroC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2ASCAsanNodesStartXBothNnode_x_sound_XEnvScan_asan_genC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2ASCAsanNodesStartXBothMnode_x_sound_XPnScan_asan_genC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS?AsanNodesStartX>x_sound_layoutC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=SumsBothCloseKasan_node_x_sound_XIStrncpyC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=SumsBothCloseJasan_node_x_sound_XPopFreeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS:AsanSmearBHasan_node_x_sound_XSniffC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanHeapSortBKasan_node_x_sound_XHeapSortC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS?AsanPlanImagesB3APHC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP4CEILC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP3NX0I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanPlan2AP5xnode00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS?AsanPlanImagesB5ASEGSC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS;AsanTablesB6ASAN_BC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit5LIMITC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS?AsanPlanImagesB7asan_wxC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS?AsanPlanImagesB<asan_in_hullC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS?AsanPlanImagesB<asan_hull_ok".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.

Definition XN0 (id : nat) (args : list expr) (cs : acs) : option acs := None.
Definition XE0 (id : nat) (args : list expr) (cs : acs) : option (Z * list spiece * acs) := None.
Definition XB0 (id : nat) (args : list expr) (cs : acs) : option (acs * acs) := None.

Lemma XN0_sound : forall SEGS VSEGS A nx0 LIMIT SINV argH FS0, ext_stmt SEGS VSEGS A nx0 LIMIT XN0 SINV argH FS0.
Proof. intros ? ? ? ? ? ? ? ?. intros id args cs cs' E R FULL model T _ _ H. discriminate H. Qed.
Lemma XE0_sound : forall SEGS VSEGS A nx0 LIMIT SINV argH FS0, emit_stmt SEGS VSEGS A nx0 LIMIT XE0 SINV argH FS0.
Proof. intros ? ? ? ? ? ? ? ?. intros id args cs fd ps cs' E R FULL model T _ H _. discriminate H. Qed.
Lemma XB0_sound : forall SEGS VSEGS A nx0 LIMIT SINV argH FS0, ext2_stmt SEGS VSEGS A nx0 LIMIT XB0 SINV argH FS0.
Proof. intros ? ? ? ? ? ? ? ?. intros id args cs csa csb E R FULL model TA TB _ H. discriminate H. Qed.

(* from here the two startup sections (the launch as AsanInit takes it; SINV0 / argH0 / x_stmt's rz / check's rz);
   asan_node_x_sound_all is proved by a script (the same statement, the same X list), each call filled by
   name. *)
Local Ltac xclose :=
  first [ assumption | exact asan_wx | exact asan_in_hull | exact asan_hull_ok | exact (le_n NX0) | eassumption ].

Section XAll.
  Variable sp : word.
  Variable rdraw : EntryDraw.
  Variable brk0 : word.
  Variables argv envp : list (list byte).
  Variable FS0 : Fs.Fs.
  Hypothesis Hsp : valid_sp sp.
  Hypothesis Hva : valid_argv argv.
  Hypothesis Hve : valid_envp envp.
  Variables uid hw : word.
  Hypothesis Hfit : entry_stack_fits sp argv envp.
  (* the launch, as AsanInit takes it *)
  Variable mbase : word.
  Variable fs : Fs.Fs.
  Variable stdin : InputStream.
  Variable apc : N.
  Variable gid : word.
  Variable groups : list word.
  Variable net : NetQueue.
  Variable kb : KernelBuild.
  Variables nof sigm : word.
  Variable abt : bool.
  Variable urnd : InputStream.
  Variable efn : list byte.
  Variable sigdef : bool.
  Hypothesis Hlaunch : valid_launch (AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef).
  Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase rdraw)
                      (AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef).
  Variable SINV : env -> (word -> option byte) -> Prop.
  Hypothesis SINV_SINV0 : forall E M, SINV E M ->
    SINV0 APH apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef E M.
  Hypothesis SINV_frame : forall E M M', (forall a, argH0 sp rdraw argv envp kb efn E a = true -> M' a = M a) -> SINV E M -> SINV E M'.
  Hypothesis SINV_agree : forall E E' M, env_agree NX0 E E' -> SINV E M -> SINV E' M.
  (* the run reads ASEGS ++ VSEGS (declared last, so callers append it) *)
  Variable VSEGS : list Segment.
  Hypothesis VSEGS_nx : Forall (fun s => seg_executable s = false) VSEGS.

  Theorem asan_node_x_sound_all : forall x,
    x_stmt ASEGS VSEGS ASAN_B NX0 AsanInit.LIMIT (rseq_z (kb_rseq kb)) SINV (argH0 sp rdraw argv envp kb efn) FS0 x.
  Proof.
    ltac2:(KReplay.run1 (kr_c_AsanStartupB ()) [] "p%1p'2g0000p,3apcp,2spp,5rdrawp,4argvp,4envpp,3Hspp,3Hvap,2kbp,3efnO9g001MS10g002kg003Ng003lS11Q11Q11Q11Q11Q11g004QO1O1O1O1O1O1O1S12O1S13g0056S14g005PS15g0060S16p,2spp,5rdrawp,4argvp,4envpp,2kbp,3efnf1f0O8g007HO3g007hg008Dg009^Q12f1O2O2pB1000i201apB1120i211EpB1121g00:Hp,2spp,5rdrawp,4argvp,4envpp,2kbp,3efnO6Q10Q10Q13g00;fg00=CS17f2f1O3Q14Q15Q16p,2spp,5rdrawp,4argvp,4envpp,2kbp,3efnf3f1O8Q16p,2spp,5rdrawp,4argvp,4envpp,2kbp,3efnf2f1O8O3pB1000pB1120i222E'pB1122pB1121g00>\S18Q18g00@9g00A[S19p,5VSEGSg00C:S1:Q17g00DVS1;g00Eng00GJp,2kbO1O1S1<p,4SINVQ16p,2spp,5rdrawp,4argvp,4envpp,2kbp,3efnO6S1=p,3FS0f0O:f0g00H@Q17Q1;Q1<p,4SINVQ1=f2f1p,:SINV_framep,:SINV_agreep,3FS0p,5VSEGSp,8VSEGS_nxO<g00J2Q17Q1;Q1<p,4SINVQ1=f2f1p,:SINV_framep,:SINV_agreep,3FS0p,5VSEGSp,8VSEGS_nxO<g00KdQ17Q1;Q1<p,4SINVQ1=f2f1p,:SINV_framep,:SINV_agreep,3FS0p,5VSEGSp,8VSEGS_nxO<g00MUQ17Q1;Q1<p,4SINVQ1=f2f1p,:SINV_framep,:SINV_agreep,3FS0p,5VSEGSp,8VSEGS_nxO<g00OFQ17Q1;Q1<p,4SINVQ1=f2f1p,:SINV_framep,:SINV_agreep,3FS0p,5VSEGSp,8VSEGS_nxO<g00Q:p,2spp,5rdrawp,4brk0p,5mbasep,4argvp,4envpp,2fsp,5stdinp,3FS0p,3Hspp,3Hvap,3Hvep,3uidp,2hwp,4Hfitp,3apcp,3gidp,6groupsp,3netp,2kbp,3nofp,4sigmp,3abtp,4urndp,3efnp,6sigdefp,7Hlaunchp,4Hlaup,5VSEGSp,8VSEGS_nxp,4SINVp,:SINV_SINV0p,:SINV_frameOQg00S6p,2spp,5rdrawp,4brk0p,5mbasep,4argvp,4envpp,2fsp,5stdinp,3FS0p,3Hspp,3Hvap,3Hvep,3uidp,2hwp,4Hfitp,3apcp,3gidp,6groupsp,3netp,2kbp,3nofp,4sigmp,3abtp,4urndp,3efnp,6sigdefp,4Hlaup,5VSEGSp,8VSEGS_nxp,4SINVp,:SINV_SINV0p,:SINV_framep,:SINV_agreeOQg00U1Q19p,5VSEGSQ1:Q17Q1;Q1<p,4SINVQ1=p,3FS0O9g00VYQ17Q1;Q1<p,4SINVQ1=f2f1p,:SINV_framep,:SINV_agreep,3FS0p,5VSEGSp,8VSEGS_nxO<g00XLQ17Q1;Q1<p,4SINVQ1=f2f1p,:SINV_framep,:SINV_agreep,3FS0p,5VSEGSp,8VSEGS_nxO<g00Z>Q17Q1;Q1<p,4SINVQ1=p,3FS0g00[kg00]Lg00_2f2p,:SINV_framep,5VSEGSp,8VSEGS_nxO=g00`XQ17Q1;Q1<p,4SINVQ1=f2f1p,:SINV_framep,:SINV_agreep,3FS0p,5VSEGSp,8VSEGS_nxO<i231xn01123000<000000000000000000000000pB0123i242AApB2124i252AHpB2125o").
Qed.
End XAll.

Section Startup.

  Variable sp : word.
  Variable rdraw : EntryDraw.
  Variables brk0 mbase : word.
  Variables argv envp : list (list byte).
  Variable fs : Fs.Fs.
  Variable stdin : InputStream.
  Variables uid gid hw : word.
  Variable groups : list word.
  Variable net : NetQueue.
  (* the rest of the launch, as AsanInit takes it *)
  Variables nof sigm : word.
  Variable abt : bool.
  Variable urnd : InputStream.
  Variable kb : KernelBuild.
  Variable efn : list byte.
  Variable sigdef : bool.
  Hypothesis Hsp : valid_sp sp.
  Hypothesis Hbrk : valid_brk ASEGS brk0.
  Hypothesis Hmb : valid_mmap_base mbase.
  Hypothesis Hva : valid_argv argv.
  Hypothesis Hve : valid_envp envp.
  Hypothesis Hfit : entry_stack_fits sp argv envp.
  Hypothesis Huid : valid_id uid.
  #[local] Notation APC := Tgt_compress_fuzzer_both.M.init_pc.
  #[local] Notation INP := (AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef).
  Hypothesis Hlaunch : valid_launch INP.
  Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase rdraw) INP.

  #[local] Notation SINV := (SINV0 APH APC sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef).
  #[local] Notation argH := (argH0 sp rdraw argv envp kb efn).
  #[local] Notation E0a := (AsanInit.E0 sp rdraw brk0 mbase argv envp uid gid hw kb efn).
  #[local] Notation LIM := AsanInit.LIMIT.
  #[local] Notation RZK := (rseq_z (kb_rseq kb)).

  Variable IT0 : itab.
  Hypothesis IT0_ok : itab_sound ASEGS IT0.

  Variable HS_asan : nat -> option acs.
  Variable startup_plan : plan.
  Variable startup_shape : shape.
  Variables KC0 BFUEL FUEL : nat.
  Hypothesis startup_cert :
    check ASEGS IT0 ASAN_B NX0 LIM RZK XN0 XE0 XB0 HS_asan KC0 BFUEL FUEL None (asan_b_init RZK) startup_plan = COk startup_shape.

  Variable HOLES : nat -> env -> Fs.Fs -> TSet.
  Hypothesis HOLES_agree : forall h E E' fs', env_agree NX0 E E' -> HOLES h E fs' = HOLES h E' fs'.
  Hypothesis HOLES_nil : forall h E fs', HOLES h E fs' [].
  (* the run reads ASEGS ++ VSEGS (VSEGS = the vDSO pair: not executable, reserves
     nothing) *)
  Variable VSEGS : list Segment.
  Hypothesis VSEGS_nx : Forall (fun s => seg_executable s = false) VSEGS.
  Hypothesis VSEGS_res : segments_reserved VSEGS = [].
  Hypothesis HOLES_sound : holes_stmt ASEGS VSEGS ASAN_B NX0 LIM HS_asan SINV argH HOLES fs.

  Let AH := argH0_high APC sp rdraw argv envp Hsp Hva kb efn.
  Let AA := argH0_agree sp rdraw argv envp kb efn.
  Let SF := SINV0_frame APH APC sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef.
  Let SA := SINV0_agree APH APC sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef.

End Startup.
