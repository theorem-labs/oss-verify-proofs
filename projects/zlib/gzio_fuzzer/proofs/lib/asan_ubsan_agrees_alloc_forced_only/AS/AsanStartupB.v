(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanStartup.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 35 of its 132 lines of code are new or changed and 80 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/AS/AsanStartupB.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Tgt_gzio_fuzzer_both.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import PropExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AsanStartupB () := KReplay.lz_vm "##MZC99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2AS8AsanInit:argH0_highI:!t1p:AxSymExec33AX23env00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init5Logic2eq00!s@29Datatypes4bool00!wR{5!wR$K!tLA1C56Stdlib6ZArith6BinInt1Z2leC:!thuPlan2AP4CEILC!x,@;bv_unsigned!vB{;!zn%!sQ$!t2r9!zo$Run39env!t1&!vo}3NX0I!t,}5xnode00!u8r=!t1'Sound3APS6x_stmt!wSr?!t6'ImagesB5ASEGS!t3r;AsanTablesB6ASAN_B!~:|LIMIT!ye~6rseq_zC4ELinuxProcessSemantics?!s<25State7kb_rseq!ulr=SumsBothCloseJ!s[$node_x_sound_XIMemset!tF~!tF=cpy!tF~seI!tF6!ue~!ue'!tE:!ud~!ud$L!tE9IsZero!tHrCAsanNodesStartXBothN!tI1EnvScan_!sw$gen!tP~!tP'M!tP1Pn!tO~!#5n$!tO->!tF'layou!yx~oseK!|_7Strn!yz~!yz$!~$7PopF!#>Bt:AsanSmearBH!tC6Sniff!#;0~esB7!s]$wx!t5~gesB<!s]$in_hull!t:~!t:,hull_ok!y@sAsanHeapSortB!za7!sC'".
Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import
  ShapeAlg SpinAlg AgentLib AsanAcct AsanAcctImagesB AxSymExec3 AxSymExec3Sound AxSymRun3
  AsanPlanCore AsanPlan AsanPlanSound AsanPlanSound2 AsanPlanImagesB AsanInit AsanTablesB
  AsanNodesIface AsanNodesMmA AsanNodesMmB SumsBothClose AsanNodesStartX AsanNodesStartXBoth AsanSmearB AsanHeapSortB.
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
  Variable VSEGS : list Segment.
  Hypothesis VSEGS_nx : Forall (fun s => seg_executable s = false) VSEGS.

  Theorem asan_node_x_sound_all : forall x,
    x_stmt ASEGS VSEGS ASAN_B NX0 AsanInit.LIMIT (rseq_z (kb_rseq kb)) SINV (argH0 sp rdraw argv envp kb efn) FS0 x.
  Proof.
    ltac2:(KReplay.run1z (kr_t_AsanStartupB ()) [] "##=2p%1p'2g0000p,3apcp,2spp,5rdrawp,4argvp,4envpp,3Hs!s+$vap,2kbp,3efnO9g001SS10g0037g003Zg0048S11Q!s%1g004]O1!s$/S12O1S13g005BS14g005\S15g006<S16!t^@!tR+f1f0O8g007ZO3g008:g008Vg00:6Q12f1O2O2pB1000i201apB1120i211E!s1$1g00:`!t:IO6Q10!s%$3g00<Dg00=gS17f2f1O3Q14Q15Q!u/L3f1O8!sUM2f1O8O3!uA%!u<'22E'!s2$2!uC+?FS18Q18g00@ig00BQS19p,5VSEGSg00D6S1:Q17g00EXS1;g00G6g00HX!t<$!w`%<p,4SINV!tmLO6S1=p,3FS0f0O:f0g00INQ17Q1;Q!su-=f2f1p,:SINV_frame!s3'agree!sh%!t|'p,8!s-$_nxO<g00KF!swrM>!swrO5!swrPl!swrRf!x?3brk0p,5mbase!xN4fsp,5stdin!s}'!~h/3Hvep,3uidp,2hwp,4Hfit!#3U&3gidp,6groupsp,3net!yH'nofp,4sigmp,3abtp,4urnd!yb%p,6sigdefp,7Hlaunchp,4Hlau!uK6!v4&!ux'SINV0!v:0OQg00Th!ul~!ult!ub\!xv0!uo$ViQ!~\,Q!~W$!yd3!uY%O9g00XW!z+rZP!swr\H!u8<g00^;g00_bg00aNf2!t22!sw5=g00c:!tpoi231xn01123000<0!s#:pB0123i242AApB2124i252AH!s2$5o").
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
  #[local] Notation APC := Tgt_gzio_fuzzer_both.M.init_pc.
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

  Variable HS_both : nat -> option acs.
  Variable startup_plan : plan.
  Variable startup_shape : shape.
  Variables KC0 BFUEL FUEL : nat.
  Hypothesis startup_cert :
    check ASEGS IT0 ASAN_B NX0 LIM RZK XN0 XE0 XB0 HS_both KC0 BFUEL FUEL None (asan_b_init RZK) startup_plan = COk startup_shape.

  Variable HOLES : nat -> env -> Fs.Fs -> TSet.
  Hypothesis HOLES_agree : forall h E E' fs', env_agree NX0 E E' -> HOLES h E fs' = HOLES h E' fs'.
  Hypothesis HOLES_nil : forall h E fs', HOLES h E fs' [].
  Variable VSEGS : list Segment.
  Hypothesis VSEGS_nx : Forall (fun s => seg_executable s = false) VSEGS.
  Hypothesis VSEGS_res : segments_reserved VSEGS = [].
  Hypothesis HOLES_sound : holes_stmt ASEGS VSEGS ASAN_B NX0 LIM HS_both SINV argH HOLES fs.

  Let AH := argH0_high APC sp rdraw argv envp Hsp Hva kb efn.
  Let AA := argH0_agree sp rdraw argv envp kb efn.
  Let SF := SINV0_frame APH APC sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef.
  Let SA := SINV0_agree APH APC sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef.

End Startup.
