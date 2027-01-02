(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [lane P sm]                                    by p04                     , then edited by                             (client swap + choice program + leaks; see its header). *)
(* [    port, ctx20; fl:                              ] driver edits by                                   nu4 (atexit block,                , bad_return 78, __cxa_finalize defined): see its header. *)
(* DSL EDITION by                               (hook H6,                        ):     atexit/__cxa_finalize/__dso_handle and flush-harness items out; trun_cells0 over the DSL statics. *)
(* [comment removed for export]






 *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import DrvAgree Startup_kit STRW_tac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg F_syscalls StdioFiles Startup Exit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks MallocTree MallocHINV Malloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMallocRep RMallocTree RMalloc_iface Stdio_iface F_allocinj RDriver_iface RDriver_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim STree Malloc Monad Stdio Driver Prog.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_RDriver_ctx () := KReplay.lz_vm "##YJI47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes6option00C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees6Common8DrvAgree6m!s>$C:!sqU4D17b2DU5DUImg5psegsC;!sn];RD!sG$_ctx7CANSEC1:trun0_addr!tq_=!t%'iface;trun_cells0!w+25Logic3and00!t?m?allocinj!tC%I!uAndslc!s|t@stdout_ptr!t&%!t%m=harness!s~&!{$V3Lib4Step8rw!tle!z{%:PAEF_BLOCKK!},;4list02I!u%Z5Cells4cell00K!skf4C!#4Z?7Z_to_bv!#4]=Z01!tWg5!vQ<3nat!#5D-!sE71C!sE+5Lists7ListDef6repeat!tpg2!xCB1C56Stdlib6ZArith6BinInt1Z3add!v`@2!tng1!{$e8!{$$EXT!#5#72ex00I!u{A!#5a82eq!s`>!x0$0C!#:H;length!uTe<PDSL_STATICS!#;=WMalloc9!s,%Rep2wz!#7+mPGOT_STDOUT!#6%mP!sx%_CONST!#>rF1K!#:l;1!#>kf?!#6p&_!#>t%!|E;2l!sB?t!sB<6of_natC!|b`:!tq%sizeC4!t7&9micromega;ZifyClasses7rew_iff!sMB9and_morph!sOB6eq_iffK!|W;1!sfB5mkrelC!se78iff_refl!tQCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!sK5:ZM!sV,!xQ$!x4$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#6+<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#<A=!v>$!t8J5!t8E3!t8<!#Lw&2!vfF6!sJF3!y%<8B!sJ&!sH6!{R-CZ!sT$Checker_sou!y^?bool!#P]-!sF81!t@A=!t@0!sR6!|N&4f!{95!#4F%or!tS4!#>s+1!#O7rC!#Iv/!sW%!#;yl9PRELRO_LO!szuHIK!v^;2!#QRw!#=IW7DslSpec5VmRep!#Q/10!#Q/w0".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Ltac rpc := apply ret_pc_even; [lia| reflexivity].

(* ================================================================== *)
(** ** §1 The static chunks [main] keeps for [exit] (and for its own stderr loads) *)
Section CANSEC1. Context {rc : runConstT} {rl : runLaunchT}.
Section CTX.
  Variables (sp0 : word) (argv envp : list (list byte)) (TID : Z).
  Notation usp0 := (bv_unsigned sp0).
  Notation gpv := (Z_to_bv 64 AddrU.l___global_pointer_).
  Notation tpv := (Z_to_bv 64 RATP).

  Definition LO : Z := usp0 - STK_SPAN.

  (** main's frame: 8 unwritten bytes, s7 s6 s5 s4 (the caller's), s3 = envp, s2 = &main, s1 = argc, s0 = argv, ra = into libc_start_main_stage2 *)
  Definition MFRAME (mm : mem) (j8 : list byte) (s7v s6v s5v s4v : word) : Prop :=
    rw_cells psegs mm (usp0 + -128)
      [CB 8 j8; C8 s7v; C8 s6v; C8 s5v; C8 s4v; C8 (Z_to_bv 64 (envp_addr sp0 argv)); C8 (Z_to_bv 64 PMAIN);
       C8 (Z_to_bv 64 (argc argv)); C8 (Z_to_bv 64 (usp0 + 8)); C8 (Z_to_bv 64 PSTAGE2_RET)].

  Definition RSTAT (mm : mem) : Prop :=
    rw_cells psegs mm AddrU.d_builtin_tls [C8 (Z_to_bv 64 AddrU.d_builtin_tls); C8 (Z_to_bv 64 AddrU.d_builtin_tls); C8 (Z_to_bv 64 AddrU.d_builtin_tls); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 TID)]
    /\ rw_cells psegs mm AddrU.d_exit__exit_lock [C4 (Z_to_bv 64 0)]
    /\ rw_cells psegs mm AddrU.a___libc_exit_fini_1 [C8 (Z_to_bv 64 AddrU.d_configuration_table); C8 (Z_to_bv 64 AddrU.d___fini)]
    /\ rw_cells psegs mm AddrU.d___fini [C8 (Z_to_bv 64 AddrU.f___do_fini)]
    /\ rw_cells psegs mm AddrU.d___do_fini____finalized [C1 (Z_to_bv 8 0)]
    /\ rw_cells psegs mm AddrU.a___do_fini_1 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]      (* GOT __cxa_finalize (undefined weak), __deregister_frame_info *)
    /\ rw_cells psegs mm AddrU.d_ofl_head [C8 (Z_to_bv 64 0)]
    /\ rw_cells psegs mm AddrU.d_dummy_file [C8 (Z_to_bv 64 0)]
    /\ rw_cells psegs mm AddrU.d___stdout_used [C8 (Z_to_bv 64 AddrU.d___stdout_FILE)]
    /\ rw_cells psegs mm AddrU.d___stderr_used [C8 (Z_to_bv 64 AddrU.d___stderr_FILE)]
    /\ rw_cells psegs mm AddrU.a_main_1 [C8 (Z_to_bv 64 AddrU.d_stderr)]
    /\ rw_cells psegs mm AddrU.d_stderr [C8 (Z_to_bv 64 AddrU.d___stderr_FILE)].

  Definition rstat_addr (a : Z) : Prop :=
    (AddrU.d_builtin_tls <= a < (addr! (AddrU.d_builtin_tls + 0x24))) \/ (AddrU.d_exit__exit_lock <= a < AddrU.d___stack_chk_guard) \/ (AddrU.a___libc_exit_fini_1 <= a < AddrU.sec_got_hi) \/ (AddrU.d___fini <= a < (addr! (AddrU.d___fini + AddrU.dz___fini)))
    \/ (AddrU.d___do_fini____finalized <= a < (addr! (AddrU.d___do_fini____finalized + AddrU.dz___do_fini____finalized))) \/ (AddrU.a___do_fini_1 <= a < AddrU.a_main_1) \/ (AddrU.d_dummy_file <= a < AddrU.d_ofl_lock) \/ (AddrU.d_ofl_head <= a < (addr! (AddrU.d_ofl_head + AddrU.dz_ofl_head)))
    \/ (AddrU.d___stdout_used <= a < (addr! (AddrU.d___stdout_used + AddrU.dz___stdout_used))) \/ (AddrU.d___stderr_used <= a < (addr! (AddrU.d___stderr_used + AddrU.dz___stderr_used))) \/ (AddrU.a_main_1 <= a < AddrU.a_dsl_vnote_v_1) \/ (AddrU.d_stderr <= a < AddrU.sec_data__rel__ro_hi).

  Ltac tr AG HP A := eapply rw_cells_magree; [exact AG| exact A| intros a Ha; apply HP; unfold rstat_addr; cbn in Ha; lia].

  Lemma RSTAT_agree : forall (P : Z -> Prop) m m', magree psegs P m m' -> (forall a, rstat_addr a -> P a) -> RSTAT m -> RSTAT m'.
  Proof.
    intros P m m' AG HP (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12). unfold RSTAT.
    split; [tr AG HP A1|]. split; [tr AG HP A2|]. split; [tr AG HP A3|]. split; [tr AG HP A4|].
    split; [tr AG HP A5|]. split; [tr AG HP A6|]. split; [tr AG HP A7|]. split; [tr AG HP A8|].
    split; [tr AG HP A9|]. split; [tr AG HP A10|]. split; [tr AG HP A11| tr AG HP A12].
  Qed.

  (** the kinds of memory changes main sees *)
  Lemma RSTAT_heap_pres : forall LB SP m m', rheap_pres LB SP m m' -> RSTAT m -> RSTAT m'.
  Proof.
    intros LB SP m m' HP. apply (RSTAT_agree _ _ _ HP). intros a Ha. right; left.
    unfold rstat_addr, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
  Qed.

  Lemma RSTAT_drv_pres : forall LB SP m m', pdrv_pres LB SP m m' -> RSTAT m -> RSTAT m'.
  Proof.
    intros LB SP m m' HP. apply (RSTAT_agree _ _ _ (pdrv_pres_agree _ _ _ _ HP)). intros a Ha. split.
    - right; left. unfold rstat_addr, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
    - unfold rstat_addr, pstdout_ivs, PLIB_W_LO, PLIB_W_HI in *. cbn. lia.
  Qed.

  Lemma RSTAT_munch : forall W m m', munch W m m' -> wmono psegs m m' -> (forall a, rstat_addr a -> outside W a) -> RSTAT m -> RSTAT m'.
  Proof.
    intros W m m' MU WM HW. apply (RSTAT_agree _ _ _ (magree_of_munch _ _ _ _ MU WM)). intros a Ha. cbn. apply HW. exact Ha.
  Qed.
End CTX.

(* ================================================================== *)
(** ** §2 The stdio FILEs, target_run's statics and the canary cells across memory changes *)

Definition stdout_addr (a : Z) : Prop := (AddrU.d___stdout_FILE <= a < (addr! (AddrU.d___stdout_FILE + AddrU.dz___stdout_FILE))) \/ ((addr! (AddrU.d_stdout__buf + 0x8)) <= a < (addr! (AddrU.d_stdout__buf + AddrU.dz_stdout__buf))).
Definition stderr_addr (a : Z) : Prop := AddrU.d___stderr_FILE <= a < (addr! (AddrU.d___stderr_FILE + AddrU.dz___stderr_FILE)).
Definition trun0_addr (a : Z) : Prop :=          (* DSL edition: the     block + extension, dsl.c's statics, the relro page (incl. the stdout pointer chain) *)
  (PAEF_BLOCK <= a < PAEF_BLOCK + 24) \/ (PAEF_EXT <= a < PAEF_EXT + 4096) \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) \/ (PRELRO_LO <= a < PRELRO_HI).

Lemma stdout_file_agree : forall (P : Z -> Prop) m m' so,
  magree psegs P m m' -> (forall a, stdout_addr a -> P a) -> stdout_file m so -> stdout_file m' so.
Proof.
  intros P m m' so AG HP (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
  exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| split; [exact F4| split; [exact F5| exact F6]]]]].
  - eapply rw_cells_magree; [exact AG| exact F1|]. intros a Ha. apply HP. left. cbn in Ha. lia.
  - eapply rw_cells_magree; [exact AG| exact F3|]. intros a Ha. apply HP. right. cbn in Ha. lia.
Qed.

Lemma stderr_file0_agree : forall (P : Z -> Prop) m m',
  magree psegs P m m' -> (forall a, stderr_addr a -> P a) -> stderr_file0 m -> stderr_file0 m'.
Proof.
  intros P m m' AG HP H. unfold stderr_file0 in *.
  eapply rw_cells_magree; [exact AG| exact H|]. intros a Ha. apply HP. unfold stderr_addr. cbn in Ha. lia.
Qed.

(** [lane P sm] the stderr FILE in the form the harness hands back (Stdio_iface.stderr_wfile0) *)
Lemma stderr_wfile0_agree : forall (P : Z -> Prop) m m',
  magree psegs P m m' -> (forall a, stderr_addr a -> P a) -> stderr_wfile0 m -> stderr_wfile0 m'.
Proof.
  intros P m m' AG HP (flags & mode & e & wend & tail & H & FL & WE & E0). exists flags, mode, e, wend, tail. split; [| split; [exact FL| split; [exact WE| exact E0]]].
  eapply rw_cells_magree; [exact AG| exact H|]. intros a Ha. apply HP. unfold stderr_addr. cbn in Ha. lia.
Qed.
Lemma stderr_wfile0_heap_pres : forall LB SP m m', rheap_pres LB SP m m' -> stderr_wfile0 m -> stderr_wfile0 m'.
Proof.
  intros LB SP m m' HP. apply (stderr_wfile0_agree _ _ _ HP). intros a Ha. right; left.
  unfold stderr_addr, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
Qed.
(* unused in this slice, removed at assembly: stderr_wfile0_munch *)
(** [lane P sm] the relro range: preserved by any agreement covering it (it is client memory, outside every munch list) *)
Lemma harness_cells_agree : forall (P : Z -> Prop) m m',
  magree psegs P m m' -> (forall a, PRELRO_LO <= a < PRELRO_HI -> P a) -> harness_cells m -> harness_cells m'.
Proof.
  intros P m m' AG HP HC a Ha. destruct (AG a ltac:(unfold PRELRO_LO, PRELRO_HI in Ha; lia) (HP a Ha)) as [E _].
  unfold wa in E. rewrite <- (HC a Ha). exact E.
Qed.
Lemma harness_cells_heap_pres : forall LB SP m m', rheap_pres LB SP m m' -> harness_cells m -> harness_cells m'.
Proof.
  intros LB SP m m' HP. apply (harness_cells_agree _ _ _ HP). intros a Ha. right; left.
  unfold PRELRO_LO, PRELRO_HI, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
Qed.
Lemma harness_cells_munch : forall W m m', munch W m m' -> wmono psegs m m' -> (forall a, PRELRO_LO <= a < PRELRO_HI -> outside W a) -> harness_cells m -> harness_cells m'.
Proof. intros W m m' MU WM HW. apply (harness_cells_agree _ _ _ (magree_of_munch _ _ _ _ MU WM)). intros a Ha. cbn. apply HW. exact Ha. Qed.
Lemma trun_cells0_agree : forall (P : Z -> Prop) m m',
  magree psegs P m m' -> (forall a, trun0_addr a -> P a) -> trun_cells0 m -> trun_cells0 m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_RDriver_ctx ()) [] "#&wHp%1p%2p%3p'2g0000S10p-0pB1000g000NS11g0011S12g001OS13Q!s%1g0024S14O1O1S15O1S16O1S17!s7%8O1S19O1g002YQ11Q12Q!sG%:O1S1;O1!t<%S1<Q1<g003;g004FS1=f2f1f0O4Q10g005NS1>f0O1f5f1!s\'i201apB1120g006iS1?f3!t;$8?S1@g008ZS1Af4O1Q!s5$:4S1B!s5,;JS1Cf4!sX$<eS1Df4O1O2O2Q1?f4O1f0Q1Af6!sU'>=S1EQ1=f7g00?CS1Fg00@PS1Gg00A0S1Hg00B5g00C:S1IQ1:g00C`S1JO2S1KO1S1LQ1GQ!sN$D>S1Mg00ECS1NQ!s%$g00EbO1!vX%Og00FAS1PQ1;Q1KQ1OO3O2!se+F`Q1IQ19Q!t'%QO1S1R!sD%Q1Rg00GeS1SQ1HO1O3!s$%S1TO4Q1@Q!u;,HES1UQ!u>$HbS1VQ17O1S1WO2S1X!t:+I@S1YQ1QO1Q!sy+S1ZO4!sp-JES1[!tN'MQ!uI'!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%LO!$\m$!$\q$\!s1,]!s>,!s$aS1^!sKE!s$QS1_!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~1S1`Q!%ap+`!%ap$!%`I+aO4O2Q1@Q1Bf8O1!s0$C!s0%Df8!%d1+8!%e?&f0!%`y%9Q1FQ!%a~0:Q1XQ!%aD,:Q1[Q!t1-!s;$;!sK2;!sK'!tT&<!tT+!s0$Df<!tT,<!tT4=!st2>!st2?!st+!s0$Df?!st'!sE$@!sE+!s0$Df@O1!t9%@!%fr$BfBO1g00KPS1bg00KjS1cQ1;O1S1dQ1dQ1bQ!s/&@g00LJS1eg00LdS1fg00MCS1gQ1;f!s|$OO3S1h!t?$eQ1fQ!sA%0!sA+i!u;&Eg00McS1j!%dt&L!%d},Of1O2S1k!sB90!%g?&Q1Yg00O2S1lQ1J!xx%m!sA'!s/>MQ1^!yG-^!yG1!%gg+n!s,%o!s,%pO4O2O2i212p2pB0121O2i222p1!s4$!w6%CfD!w+%D!w+'D!x?/!vk0Q!vG&!v2'GQ1jQ!t6'!t0'!sW1!vr-2!vr&!si0HQ!vp;!sU$!uA$!t-/!u&&H!u&%H!u&'H!u&2!tH14!x<+q!tK0J!tK<4O2S1r!tN0!s{35!s{+s!v9'!s{$K!s{<5O2S1t!sB4kQ!x#%!t9'!uY&L!uY%L!uY'L!uY/!tV-7!tV+u!s`$q!tV&N!tV<8O2S1v!sB4r!tV7s!st&O!st<9!{D,!s?+t!sq0!uG&P!uG%P!uG'P!uG/u!t6&R!t6<<!t66v!t67S!t6%S!t6%!s9$T!s9%!s,$?fT!#3M$CfV!#3p%!tH$Wg00P:S1w!t''YQ1lg00QPS1xO1O!%pl/y!#53'WQ1x!sX/Q1V!%w&4RhS1zQ1z!s:'z!s+'z!s51!%wN%{!s,%|O!#9>A!t`/}O4Q1DfX!uY%X!#7;3YQ1wQ!u--Z!u-$!s\&[O1g00SMS1~Q1Af[!v6&B!s0+C!s0%!sP$O2S20O2Q1~!sq&[!#9l4[!#8Q&S21!s9,!#8T$S22O2g00ShS23Q1=f]f\!sj'fZfRQ10!#7_$U<S24Q1Ff0!sV$UXS25f0Q!%ui&V4S26g00VTS27Q1T!v2$2O2O2f[f1g00W]S28Q1@Q24!w\5!s%4z!w]1zQ15O1O1S29!wKAS2:f!v2$;Q25f1Q1UQ2:Q26Q1]O1S2<O2S2=O2S2>!zM%!sN1!tf&{O1S2?O1S2@O2S2AO2O2S2Bg00XDS2C!s[$>!sa30f0i231xpB0123Q2@O1S2DO2S2E!vO$XmS2F!s[$;g00YSS2Gp-0Q2;O2Q1e!s1%Q2;O3eO3g00YmS2H!wC$0Q25!t,$!t$'5!s=%g00ZR!tQ$f0O2O1i241y!sJ$4!sP%S2If1f1Q2GQ10!v4%JQ2=Q2Eg00[0S2K!t-&!s%0U!t:/!s1:U!tg'G!tV%[V!ta+\9Q1U!ta&4O2i251m!s]$5i261n!s1$6S2L!w]$:!sh%Q2:O2Q2<Q2Dg00\]S2MQ1f!tb,26!x0$!tZ9f!sj'6f0O1!#:8%3S2NQ1]Q2@!sD'@O2O<OBO<O6f0O4Q2Bp-!t-%Sg00]BS2OO1Q1cQ2O!}5$]n!vS+Pg00^LS2QQ10!sB$^jS2Rg00_NS2S!s;'`9S2Tg00`XS2UQ2Ug00a8S2Vg00aXS2WQ!sQ&Q2TQ!sG$Q!sB$b<S2X!sB;`S2Y!vu%cKS2Z!vI'S2[g00cnS2\g00d!wT%4O2S2]O4g00e8S2^O7S2_Q!t&9Q!s}$Q2]g00eXS2`g00f?S2a!s<$[Q!t9&@O2O3O4Q2^O7O7g00fbS2bQ2U!ug$gDS2c!t+9!uc8Q!t]EQ2`Q!tS2!}I%2?!~;%d!t`0S2eQ!tQR!tN@!t?-!#4JDz!tf$!#4=%S2f!#4@<gO2S2hQ2\Q2]!u2&!v#Nh!tf@8!t;3i!v@2j!v@~13!#;z3!v7+!v->kO2S2l!v-[l!tT:!tQ%4!t;3m!v-2ng00gh!t;7f3O6O7!sL%oO8g00hL!sN,VO2S2pg00hnf0f2Q2Gg00i`S2qg00j@S2rO2Q1eQ!s6%`f0f2O2Q2rO3dg00kL!u%$Jf1O3O4S2si274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x!#JI$:i2;4__!#JW%;!#4v&@Q24Q2:f0O2Q25f0Q!#:W$g00kkS2t!#;44!|\$2O2S2uQ!sF&4Q2g!#5K$v!sP,gQ2iO2S2w!sS%x!sS-k!sS%y!sS,kQ2mO2S2z!sS%{f2!t3'|!#A:$pB112:!s+$;f0!#>OK!s%+|O1S2}!yr9!xa%~f3!uy%3!s~4z!s+4!s/$!sv'S30!s,%!s|53!#@Z$3f1O3S33i2<7__arith!wh$<i2=3Ha0!s3$=Q1>f1O1eO2i2>2Ha!wo$>!s+$0O9Q1~Q21Q22Q!#BP/XQ1ZfZfN!x;,1X!x;,1UQ1XQ26Q27Q1Z!tc$!#B<'Q!#B7+!#?r$WO2S34!wb$35!wb+34Q26Q1\O1S36O2S37O2S38!#A?$!sN11V!&>x$39O2S3:!x/$3;Q2CQ35Q38!sT3!#<}+39O1S3<O2S3=O2Q2F!sW$5Q!#@{$35!#@{'!s=$O3eO3Q!#@v<!#@O&JQ37Q3=Q!#@@^2LQ34!uz$GQ10Q34!}f%!s1$Q34O3eQ36Q3<Q!#?cM2NQ1\Q39!sz'9O2O<S3>!#?N,3!}V+SQ!#?I-Q2PQ!#?8%Q2R!#7Hl!#<+1WO2O3S3?!#6lY3?!so&!xw%@!#6I,Q!#>H%Q2oO8Q2pQ2s!#4{$!#4o$!#4f$!#4^$!#4V534!{A,!yv%Q!#3#6Q33!|m%!|f3!|`2!|W0[Q1afZfM!t<,1[!|W1[!|W'a!|W9!#5S06Q1`O1S3AO2S3BO2S3CO2Q2xQ2CQ2vQ3C!sW2!y7/iO1S3DO2S3E!{u%2v!s%$!#Ir$v!#Ir+vQ2v!{uNBQ3E!{uc2g!s%$!#GF$gO2Q3AQ3D!{fS`Q2i!sk'i!#H32x!{c]j!ywa2g!#;O,w!ywcO4O4Q1~!#T3&20g00lES3FQ!#cj3!#_}2]!#_}6!s-$2fFQ!sh,!#]f0GO!#`,5\!#Z,;GO2S3G!#`05fB!u,$!t$-F!t$/!s>-B!#]P&3H!#Uz+!t=:F!#[D5!s?$!sk$!#[K'S3IO4S3JO2f>Q1~Q3HQ3Jf:!}d1jQ3IfZf9!}d-j!}d1j!}d'!t@13G!tR9C!tR0!~?9!#@?06Q1_O1S3KO2S3LO2S3MO2Q2{!~?$yQ3M!sW2!{h/mO1S3NO2S3O!~?&y!s%$!~?%y!~?,yQ2y!~?NLQ3O!~?dk!s%$!}R%kO2Q3KQ3N!~?S_Q2m!sk'm!~?3{!~?]n!~?bk!~?-z!~?g!~C+!#_F-!#_?/!#`B/[!#`B'!{60wQ1yfZf2!{6-w!{61w!{6'y!#CM;!#LJ73Q!#En6P!#Cm$Q!#Bo+PQ!#Ce$RO2S3S!#Ce%!sF19O2S3T!#C]$UQ2CQ3QQ3S!sL3<O2S3V!#CM%Q!sD$!#CM$Q!#CM+QQ3Q!{=NRQ3V!#CMcPQ3P!#BQ&PO2!#C>%!#BU0U!zTZ!#Rt[3PO2S3W!#BGZWQ!#B<9!#Tl9!#XH<!#UH<n!uU^2~O2!uRU!v8%2O2!uO+!#Sh%3X!~QCQ!|N+3P!#DZ,!zs$Q2tQ!#Qk$!#QD$2{!~s'~f1!sQ%1!tE%!#Q4&3Y!~y/f0f3!|E%Z!#E5TxQ1}fZf1!to,1x!~?1x!~?'}!~?K!~H1!#Q<$!~I5[!u&%\!}[,[!~I&]O2S3^!~I&!sF1!~I$_!u{%`!~I$\Q3^!sL3!~I$a!~I&\!sD$!~I%\!~I,\Q3\!~IN]Q3a!~Id[Q3[!~I'[!~I:`Q!~I~!~I8[O2S3b!~I[b!~I:!{zP!#L@,!xL%Q!{I1Q!{AIO4g00l_!{B%fZ!t/+g00nCS3c!t4+g00oWS3d!{2'g010kS3e!{7'F!}/,1UQ1F!#\L'!#[t+1[!sJ1[!#JO$!zX$f!sM-j!sM1j!#?]$!sM$g!uu'c!~F-!t7$S3hO2S3iO2Q3eQ3fQ3i!s/$gQ3hf0!#D:$!u{9f0O6!#>;&?f[O1ei2?2HC!sD$?i2@3SP!sW%@i2A3SP!#_^$A!#oK$n20010!s#$12!s/&i2B1H!sK$B!sK=!sF%i2C2D!t9%Ci2D2L!t8%D!s^+1!s^;E2L!tW%E!sRC!s+$1!sL7123!sL12!sLC!uFEF2B3!s2$Fi2G2B!uF%G!uFEH2B!uF%H!sR'1!sR:!tREI2HP!s2$Ii2J2AG!s2$Ji2K2m'!s2$K!s+$5i2L1!sO%Lo").
Qed.
Lemma trun_cells1_agree : forall (P : Z -> Prop) m m' bitmap,
  magree psegs P m m' -> (forall a, trun0_addr a -> P a) -> trun_cells1 m bitmap -> trun_cells1 m' bitmap.
Proof.
  ltac2:(KReplay.run1z (kr_t_RDriver_ctx ()) [] "#'9Dp%1p%2p%3p'2g0000S10p-0pB1000g000NS11g0011S12g001OS13Q!s%1g0024S14O1O1S15O1S16O1S17!s7%8O1S19O1S1:g002YQ11Q12Q!sJ%;O1S1<O1!t?%S1=Q1=Q10g003;g004FS1>f3f2f1O4!s>%5NS1?f0O1f6f1!s_'i201apB1120g011ES1@f4f2O2g008?S1Ag012[S1BQ1>g00?CS1Cg00JES1Df5f3O5Q!sJ$3mS1Ef5O1!s5$0;JS1Ff5O1g00<eS1Gf5O1O2O2Q1@f5f4O2f0Q!s{$Q1CQ1Df7f5!sq&0>=S1HQ1>f8Q!t:$@PS1Ig00A0S1Jg00B5S1Kg00C:S1LQ1;g00HbS1MQ!vg$2O1S1Ng00GeS1OQ1JO1O3S1PO4Q1AQ!t#&g00HES1Q!tK$MQ!wA%RO2S1SQ1IQ!t5$F`S1TQ1LQ19f6O2O1!s@%Q!s;'g00C`S1U!sA%!t8,VO3!t:$g00KPS1WQ1:!s%$!tH$9Q!tC,7O1S1XO2S1Y!tC+I@S1Zf0!sx1[O4i212elpB0121O2Q1Wg00KjS1\Q1<O1S1]Q1]!tB%LJS1^g00LdS1_g00MCS1`Q1<f0O2S1ag00ECS1bQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%Xg00EbS1cO1!$a_$d!s/%!s3%e!s3,!s$iS1f!sKE!s$QS1g!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~1S1hO3S1i!%a_+D!%aL'D>S1jQ1hf0O2!%aO-kO4O2i223extpB0122O!s$$Q1AQ1Ef9O1!s0$F!s0%Gf9!%eZ+9f8O2!%g%$f0!tB&:Q1CQ!%dX0;Q!%d@&!%c~'f9!%cx$!%cn&Q!%ci1<Q1YQ1[O4!%c4,Q!%c#&Q!uW+<!uW$!u8$!u14!sG'!tI4:!tIA=!tII=!tI7!vR&=!vR+!s0$Gf=!vR,=f<!vR4>!tt6<!ttA@!ttI@!tt<!su1A!suIA!su5!ui&A!ui+!s0$GfA!ui,Af@!ui/!tH1C!tH8!sG-D!sG1!tg9E!tg<E!tg+!s0$GfE!tg,EfD!tg'!tm,!tF'F!tF'!t@9H!t@7!sO7I!sO3!tg&I!tg+!s0$GfI!tg,IfH!vP/!sw1K!sw,!s>$^Q1_Q!%ke$1O2S1lQ1hO3!sS&L!~a+Q!~\%!w$$!~\'!yq&EfM!t[+!s0$GfM!t[,MfL!t[/!t=-3O2!t:/O!t:34!t:8P!t:+!s0$GfP!t:'!sE$Q!sE+!s0$GfQO!u&$@fQfP!%rQ$EfSO!xw/!w=/!tm%lQ1dO3S1m!s:-a!s:&n!t}&Vg00McS1o!u&'N!u3-d!vj%p!s9'K!}M$;Q1UO2S1qO1S1r!sU00O2!s6'Zg00O2S1sQ1U!#7<$t!sA'!s/>jQ1fg00FAQ1<Q1qQ1fO3!v^0!s$&S1u!s,%v!s,%wO4O2O2i232p!yx%3O2i242p1!s4$!w=%FfU!vl%U!vl'UfT!yz2!ve/!vW%!vI'XQ1oQ!t8'!t2'!w>7!y,$!x:$dO3!si0YQ!w/;!sU$!uC$!t-/!u+&Y!u+%Y!u+'YfX!|$5!tJ-4!tJ&S1x!tM0[!tM<4O2S1y!tP0!s{35!s{+z!v;'!s{$\!s{<5O2S1{!s9'!y@+pQ!x'%!t9'!u[&]!u[%]!u[']f\!}$:7!tX+|!sb$x!tX&_!tX<8O2S1}!tX4y!tX7z!st&`!st<9!{L,!sq+{!sq0!uI&a!uI%a!uI'af`!uI/|!t8&c!t8<<!t86}!t87d!t8%d!t8%!s9$e!s9%!s,$@fefd!#3=$Ffg!#3b%!tJ$hg00P:S1~!t,'ZQ1sg00QPS20O1O!%|,-21O4!s]'Q20!sX/Q1M!&&p4RhS22Q22!s:&!s/%!s8+!s+,!&'<$23!s,%4O!#CfA!t`/5O4Q1Gfi!u[%ifh!#?=3jQ1~Q!u0-kQ20Q!s^'lO1g00SMS26!&%z/lfkO5!vC$Efl!#71'!s0$!s[$O2S27O2Q26!s|&l!#Cw4l!#@^5k!#@^'S28O4S29!sV$!#>&0m!#>&0S2:O2S2;!#<G8m!#<G2S2<O2S2=O2S2>O2g00ShS2?Q1>fnfm!tw'fjfbQ10!&$w$U<S2@Q1Cf0!sV$UXS2Af0!&&>$g00V4S2Bg00VTS2!u[$1!#:I$O2fkf1g00W]S2DQ1AQ2@!xv5!s%3!xn/!s2&5O!xg$E!xeAS2Ff!w?$GQ2Af1Q1QQ2FQ2BQ1bQ!$O#$S2HO2S2IO2S2J!{n%!sS1!&-X'S2KO2O2S2Lg00XDS2M!sP$J!sV30f0i251x!vy$5!sf+1S2NO2S2O!vN$XmS2P!s`$Gg00YSS2Qp-0Q2GO2Q1^!s1%Q2GO3eO3g00YmS2R!wB$0Q2A!t2$!t,&!s4$!&3$$ZR!tV$f0O2O1i261y!sJ$6!sP%S2Sf1f1Q2QQ10!v3%TQ2IQ2Og00[0S2U!t-&!s%0Q!t:/!s1:Q!tg'Q!tV%[V!ta+\9Q1Q!ta&4O2i271m!s]$7i281n!s1$8S2V!w\$F!sh%Q2FO2Q2HQ2Ng00\]S2WQ1_!tb,2B!x/$!tZ9_!sj'Bf0O1!{F&5S2X!x`'!wV'!sN&!&3~+<OBO<O6f0O4Q2Lp-!t=%Og00]BS2YO1Q1\Q2Y!~[$]n!vb+Zg00^LS2[Q10!sB$^jS2\g00_NS2]!s;'`9S2^g00`XS2_Q2_g00a8S2`g00aXS2aQ!sQ&Q2^Q!sG$Q!sB$b<S2b!sB;`S2c!w+%cKS2d!vX'S2eg00cnS2fg00d!xD%4O2S2gO4g00e8S2hO7S2iQ!t&9Q!s}$Q2gg00eXS2jg00f?S2k!s<$eQ!t9%!vW,3O4Q2hO7O7g00fbS2lQ2_!ul$gDS2m!t19!uh8Q!tbEQ2jQ!tX6!#3+$3!~S'n!te0S2oQ!tVR!tS@!tD1!#4b@!#4e%!#4U%S2pO!#4X;qO2S2rQ2fQ2g!u2&!v+Nr!tf@8!t;3s!v@2t!v@~!#=N/!v72!v->uO2S2v!v-[v!tT9!#??%!#>n1S2w!v-2xg00gh!t;7f3O6O7!sL%yO8g00hL!sN,`O2S2zg00hnf0f2Q2Qg00i`S2{g00j@S2|O2Q1^Q!s6%`f0f2O2Q2|O3dg00kL!u%$Uf1O3O4S2}i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x!#L,$<i2=4__!#L;%=!#5$&AQ2@Q2Ff0O2Q2Af0Q!#:u$g00kkS2~!#;G4!|\$2O2S30Q!sF&@Q2qf1O2S31!sP,qQ2sO2S3!sS&3!sS-u!sS%4!sS,uQ2wO2S35!sS%6f!#\o%S37!#VU'12<!s+$=f0!#>gJ!xY,4O1S38!yr9!xa$39f3!uy%3!s~3!#EB2!s;'!sv'S3:!s,%;!s|5<O2O2f3f1O3S3=i2>7__arith!wh$>i2?3Ha0!s3$?Q1?f1O1eO2i2@2Ha!wo$@!s+$0O9Q26Q29Q2>Q!#Bh/SQ28fjf^!x;,1S!x;,1Q!sH$BQ2C!#Dv2l!#^V+1!#Bk-Q!#Bf+!#@O$RO2S3>!wy%?!wy+3>Q2BQ1eO1S3@O2S3AO2S3B!#Ai$!sN11M!&LT$3CO2S3D!xF%EQ2MQ3?Q3B!sT3!#=U+3CO1S3FO2S3GO2Q2P!sW$?Q!#AS$3?!#AS'!s=$O3eO3Q!#AN<!#A#&TQ3AQ3GQ!#@p^2VQ3>!uz$QQ10Q3>!}}%!s1$Q3>O3eQ3@Q3FQ!#@;M2XQ1eQ3C!sz'CO2O<S3H!#?o,3E!#?o'Q!#?j-Q2ZQ!#?Y%Q2\!#7_l!#<H1RO2O3S3I!#7'Y3I!so&!xw%J!#6`,Q!#>d%Q2yO8Q2zQ2}!#5:$!#5-$!#4}$!#4u$!#4m53>!{X,!yv%Q!#3>6Q3=!}+%!|}3!|w6;Q2=g00lES3KQ1:Q2:fW!}/1Y!#Qr'fW!#P_-fjfV!ti,1Y!}C1Y!}C1ZfX!sb/!}@BXO2S3L!}@%M!|B,LQ!}8%NO2S3O!}8&!sF1!w7$P!}0%Q!}0$MQ3O!sL3!|x$R!|x&!sJ$!|x&M!|x,MQ3M!|xNNQ3R!|xdLQ3L!{|'L!|x,LQ3L!|x,!|71Q!|7~!|7EX!|7%S!|7[SQ!|+oL!|+-P!|+cO4Q3KQ1]Q2<fRQ26!#_</RO!#i>/l!#i>2!sF$!#Yp'3TO4fN!|d1DQ3TfjfM!u5,1D!|P1D!|P1!s~$S!s~/!|S8!#@$1BQ1hO1S3UO2S3VO2S3WO2Q33!|%$1Q3W!sW2!{F/sO1S3!}A$Y!|9&1!sT$!|9%1!|9,1Q31!|9NVQ3Y!|9c2q!s%$!#RR$qO2Q3UQ3X!#9|RhQ2s!sk's!#Rj133!|h]t!{/a2q!{/-2!{/e!s$'!{+$!#`3$27!{D&!#l5@n!#l56!s-$4fF!sh-!#it0GO!#l=5m!#f7;GO2S3Z!#l@5fB!}-3F!t$/!s>-B!s>&S3[!}I,!t=:!sj$!#gN1!s?$!sk$!#gU'S3\O4S3]O2f>Q26Q3[Q3]f:!}|1oQ3\fjf9!}|-o!}|1o!}|1!tY'3Z!tR9C!tR0!~@9!#Jm0BQ1gO1S3^O2S3_O2S3`O2Q36!~@$4Q3`!sW2!{i/wO1S3aO2S3b!~@&4!sT$!~@%4!~@,4Q34!~@N_Q3b!~@du!s%$!}S%uO2Q3^Q3a!~@SgQ2w!sk'w!~@36!~@]x!~@bu!~@-5!~@k!|<$!#kA-!#k:/!#lH/l!#lH'!{60~Q21fjf2!{6-~!{61~!{6&21!#CJ;!#Vx73Q!#PD6c!#Cj$d!#B|+c!#Cj%eO2S3f!#Cj%!sF1CO2S3g!#Cj$h!{M$dQ3f!sL3FO2S3i!{=&d!sD$!{=%d!{=,dQ3d!{=NeQ3i!#CjccQ3c!#Cj&cO2!#C[7h!zTZ!#]J[3cO2S3j!#CMZj!#CM:!#_B9!#bv<!#_v<x!uU_9O2!uRU!sa%<O2!uO+!#^>%3k!~QCQ!|N+3c!~H-!zs$Q2~Q!#\A$!#[r$36!sQ'9f1!sQ%1!tE%!#[b'l!~y/f0f3!|E%m!~{G!~?0!~S$fjf1!to,20!~?020!~?'5!~?J!~H2!#[j$!~I5n!u&%o!}[,n!~I&pO2S3q!~I&!sF1!~I$r!u{%s!~I$oQ3q!sL3!~I$t!~I&o!sD$!~I%o!~I,oQ3o!~INpQ3t!~IdnQ3n!~I'n!~I:sQ!~I~!~I8nO2S3u!~I[u!~I:!{zPn!{z-!xL$Q!{I1Q!{AIO4g00l_!{B%fj!t/+g00nCS3v!t4+g00oWS3w!{2'g010kS3x!{7'C!}/,!'$w$!#fz&!#fJ+1D!sJ1D!#JP$!zX$y!sM-o!sM1o!#?]$!sM$z!uu'v!~F-!sD$S3{O2S3|O2Q3xQ3yQ3|!s/$zQ3{f0!#D:$!u{9f0O6!#>;%1@flfkO2ei2A2HC!sF$Ai2B3SP!sY%Bi2C3SP!#j6$C!#z<$n20010!s#$12!s/&i2D1H!sK$D!sK=!sF%i2E2D!t9%Ei2F2L!t8%F!s^+1!s^;G2L!tW%G!sRC!s+$3!sL7125!sL14!sLC!uFEH2B!$+z$Hi2I2LX!s2$I!s^'1!tr?2!tLCi2J2B3!s2$J!s+$1!t^21!t~;!tF;i2K2B!w:%K!w:EL2B!w:%L!sRC!vFEM2HP!s2$Mi2N2AG!s2$Ni2O6bitmap!s6$Oi2P2m'!s2$!sT%7i2Q1!s1%Qo").
Qed.

Lemma stdout_file_heap_pres : forall LB SP m m' so, rheap_pres LB SP m m' -> stdout_file m so -> stdout_file m' so.
Proof.
  intros LB SP m m' so HP. apply (stdout_file_agree _ _ _ _ HP). intros a Ha. right; left.
  unfold stdout_addr, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
Qed.
Lemma stderr_file0_heap_pres : forall LB SP m m', rheap_pres LB SP m m' -> stderr_file0 m -> stderr_file0 m'.
Proof.
  intros LB SP m m' HP. apply (stderr_file0_agree _ _ _ HP). intros a Ha. right; left.
  unfold stderr_addr, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
Qed.
Lemma trun_cells0_heap_pres : forall LB SP m m', rheap_pres LB SP m m' -> trun_cells0 m -> trun_cells0 m'.
Proof.
  intros LB SP m m' HP. apply (trun_cells0_agree _ _ _ HP). intros a Ha. right; left.
  unfold trun0_addr, PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, PRELRO_LO, PRELRO_HI, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
Qed.
Lemma trun_cells1_heap_pres : forall LB SP m m' bitmap, rheap_pres LB SP m m' -> trun_cells1 m bitmap -> trun_cells1 m' bitmap.
Proof.
  intros LB SP m m' bitmap HP. apply (trun_cells1_agree _ _ _ _ HP). intros a Ha. right; left.
  unfold trun0_addr, PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, PRELRO_LO, PRELRO_HI, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
Qed.
Lemma stdout_file_munch : forall W m m' so, munch W m m' -> wmono psegs m m' -> (forall a, stdout_addr a -> outside W a) -> stdout_file m so -> stdout_file m' so.
Proof. intros W m m' so MU WM HW. apply (stdout_file_agree _ _ _ _ (magree_of_munch _ _ _ _ MU WM)). intros a Ha. cbn. apply HW. exact Ha. Qed.
Lemma stderr_file0_munch : forall W m m', munch W m m' -> wmono psegs m m' -> (forall a, stderr_addr a -> outside W a) -> stderr_file0 m -> stderr_file0 m'.
Proof. intros W m m' MU WM HW. apply (stderr_file0_agree _ _ _ (magree_of_munch _ _ _ _ MU WM)). intros a Ha. cbn. apply HW. exact Ha. Qed.
Lemma trun_cells0_munch : forall W m m', munch W m m' -> wmono psegs m m' -> (forall a, trun0_addr a -> outside W a) -> trun_cells0 m -> trun_cells0 m'.
Proof. intros W m m' MU WM HW. apply (trun_cells0_agree _ _ _ (magree_of_munch _ _ _ _ MU WM)). intros a Ha. cbn. apply HW. exact Ha. Qed.
Lemma trun_cells1_munch : forall W m m' bitmap, munch W m m' -> wmono psegs m m' -> (forall a, trun0_addr a -> outside W a) -> trun_cells1 m bitmap -> trun_cells1 m' bitmap.
Proof. intros W m m' bitmap MU WM HW. apply (trun_cells1_agree _ _ _ _ (magree_of_munch _ _ _ _ MU WM)). intros a Ha. cbn. apply HW. exact Ha. Qed.

(** the     counter cells after target_run (                ) across main's tail (free + epilogue): DSL edition *)
Lemma allocinj_cellsN_heap_pres : forall LB SP m m' n, rheap_pres LB SP m m' -> allocinj_cellsN psegs PAEF_BLOCK m n -> allocinj_cellsN psegs PAEF_BLOCK m' n.
Proof.
  intros LB SP m m' n HP (bits & H). exists bits. eapply rw_cells_magree; [exact HP| exact H|].
  intros a Ha. right; left. unfold PAEF_BLOCK, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. cbn in Ha. lia.
Qed.

(* ================================================================== *)
(** ** §3 Into [exit] *)
Section EXITS.
  Variables (sp0 : word) (argv envp : list (list byte)) (TID : Z).
  Notation usp0 := (bv_unsigned sp0).
  Notation gpv := (Z_to_bv 64 AddrU.l___global_pointer_).
  Notation tpv := (Z_to_bv 64 RATP).
  Hypothesis VSP : dvalid_sp sp0 argv envp.
  Hypothesis HT : 0 < TID < 4194304.

  Lemma sp_facts : 0x7fff80000000 <= usp0 <= 0x800000000000 /\ usp0 mod 16 = 0 /\ ATOP <= LO sp0 /\ LO sp0 + STK_SPAN = usp0 /\ AddrU.img_hi <= LO sp0.
  Proof. destruct VSP as ((A & B & C) & HATOP & _). unfold LO, sp_window_lo, sp_window_hi, stack_max_size in *. repeat split; lia. Qed.
(* unused in this slice, removed at assembly: sp_atop *)

  (** [pat_exit code s] from the state at exit's entry *)
  Lemma pat_exit_intro : forall (code : Z) (s : PState) (LB : list block) (SP : Z) (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    stk psegs m lo SP -> lo <= SP - 176 -> AddrU.img_hi <= lo -> 0 <= SP < 2^47 ->    (* [comment removed for export] *)
    RSTAT TID m -> RHEAP s LB m -> stdout_file m (ps_so s) -> stderr_file m -> mem_inv psegs m ->
    pat_exit code s (MS (mkR ra (Z_to_bv 64 SP) gpv tpv t0 t1 t2 s0 s1 (Z_to_bv 64 code) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 PEXIT) fc None m (seg_rom psegs)).
  Proof.
    intros until lo. intros ST LOS LOLO SPR (TD & EXL & GF & FA & FIN & GCX & OFL & SIN & SOU & SEU & _ & _) HP SOF SEF MI.
    destruct (RHEAP_libc_head _ _ _ HP) as (cdt & thr & sec & tm1 & LC).
    pose proof (RHEAP_ssp _ _ _ HP) as [G1 G2].
    unfold pat_exit. do 33 eexists. exists m, lo, TID, (Z_to_bv 64 AddrU.d_builtin_tls), (Z_to_bv 64 AddrU.d_builtin_tls), (Z_to_bv 64 AddrU.d_builtin_tls), (Z_to_bv 64 0), CAN.
    exists cdt, thr, sec, tm1.
    split; [reflexivity|]. rewrite !unsigned_lit by lia. split; [exact ST|]. split; [exact TD|]. split; [exact EXL|]. split; [exact GF|]. split; [exact FA|].
    split; [exact FIN|]. split; [exact GCX|]. split; [exact LC|]. split; [exact OFL|]. split; [exact SIN|]. split; [exact SOU|]. split; [exact SEU|].
    split; [exact SOF|]. split; [exact SEF|]. split; [exact G1|]. split; [exact G2|]. split; [exact MI|].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact HT|]. split; [lia|]. split; [lia|]. rewrite ?unsigned_lit by lia. lia.
  Qed.

  (** main's epilogue (       : a0 = s0; restore; sp += 80; ret) then [jal exit] at         *)
  Lemma main_return : forall (code : Z) (s : PState) (LB : list block) (x1 t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (j8 : list byte) (s7v s6v s5v s4v : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    MFRAME sp0 argv m j8 s7v s6v s5v s4v ->
    stk psegs m (LO sp0) (usp0 + -128) ->
    RSTAT TID m -> RHEAP s LB m -> stdout_file m (ps_so s) -> stderr_file m -> mem_inv psegs m ->
    evt psegs (pat_exit code s)
      (MS (mkR x1 (Z_to_bv 64 (usp0 + -128)) gpv tpv t0 t1 t2 (Z_to_bv 64 code) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrU.f_main + 0x1fc))) fc None m (seg_rom psegs)).
  Proof.
    intros until m. intros FR ST RS HP SOF SEF MI. pose proof sp_facts as SF. unfold LO in *. unfold MFRAME, PMAIN, PSTAGE2_RET in FR.
    do 11 zstep. release_frame FR ST (usp0 + -48). zstep.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_libc_start_main_stage2 + 0x44)))) with (Z_to_bv 64 (addr! (AddrU.f_libc_start_main_stage2 + 0x44))) by (symmetry; rpc).
    zstep.
    apply evt_done. eapply pat_exit_intro; [exact ST| lia| lia| lia| exact RS| exact HP| exact SOF| exact SEF| exact MI].
  Qed.

  (** [li a0,2; jal exit] at        : the common end of read_all's diagnostics *)
  Lemma exit2_tail : forall (s : PState) (LB : list block) (x1 t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem),
    stk psegs m (LO sp0) (usp0 + -128) ->
    RSTAT TID m -> RHEAP s LB m -> stdout_file m (ps_so s) -> stderr_file m -> mem_inv psegs m ->
    evt psegs (pat_exit 2 s)
      (MS (mkR x1 (Z_to_bv 64 (usp0 + -128)) gpv tpv t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrU.f_main + 0x288))) fc None m (seg_rom psegs)).
  Proof.
    intros until m. intros ST RS HP SOF SEF MI. pose proof sp_facts as SF. unfold LO in *.
    zstep. zstep.
    apply evt_done. eapply pat_exit_intro; [exact ST| lia| lia| lia| exact RS| exact HP| exact SOF| exact SEF| exact MI].
  Qed.
End EXITS.
End CANSEC1.
