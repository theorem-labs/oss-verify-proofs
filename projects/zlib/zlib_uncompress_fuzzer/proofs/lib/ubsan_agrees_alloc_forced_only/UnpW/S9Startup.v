(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx.  (* a worker (A1) tool *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunHit. (* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import ModelAmb.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs Vdso State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import SrcO_zlib_zlib_uncompress_fuzzer_repro.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import ShapeAlg Nodes RefNodes FileSim StartupTac ArgvEnv RefLayout MemSplit StoreOk. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require Import S9Img S9StartupDefs S9Startup1 S9Memset S9Startup2 S9Startup3 S9Startup4 S9_code_1470c_15000 S9_code_18000_19000.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import LiaFast.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_S9Startup () := KReplay.lz_vm "#$mdI47Corelib7Numbers7BinNums1Z00C89OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only8ShapeAlg4TSetI45stdpp9bitvector;definitions2bv00K!to=N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!vx,4Init9Datatypes6option00!sH25Logic3and00C56Stdlib6ZArith6BinInt1Z2lt!v0>Z01C!vq@;bv_unsigned!t2<3pow!t3@2I9!y-s4UnpW9S9Startup:main_entry00I!zD}8realizes00!xo;?!s<23Run<run_segmentsC:!tms5WorldVSrcO_!sk$!sp9_repro1M?loaded!t_,!vNt6RunCtx6rc_inp!ugu!xl28Assembly7RC_a1_1!uH|5rc_sp!t,~c_mbK!ypN6config0!uiv8PropExec4mkst!t-~3fx0K!#8$C1K!#5U64True!#4tB4BvWf!u7~7seg_rom!~qK5State8with_tid!s]Q9!s]$vdso!s^K4Vdso=vdso_run_init!saK;StackLayout7ed!tEP!t}%:init_model!#60NA!#4K&_reserved!#3L~!#3L03Hlo!#<?=e!tX~!tX4hi!t<~!t<4al!#?J72eq!#?I=6modulo!|n~9u64_rangeC!tm78eq_ind_r!#Ay;4list!#Aw3!sF-prod!#=iPB!{>%achine_state!#=o~!#=oG7!tb$pc!tW~!tWI5phdrsI!#3/O5Model!#I7-!z@2!#8O2!#GH42!#7#Qm_haltedK!yNA1!#7GQm_vm_lazy!s^Q5m_tid!vSK>Riscv!sE+=!zH000C!#H@~rtup6bwd_rz!~Tu:!t/&Tac3bwd!#3]}6regupd!#O0H;bvmap_empty!#?T@7Z_to_bv!#6/;4of_N!uN~8wrap_memC3!tv%7tactics<f_equal_help!#Tx=N00!uYA5bv_eq!#7376!#73$!uUvMemSplit4cmem!t-~:stack_zero!#8_N?!s]%window_l!#A]Q9in_kernel!}pz:!}p+16p1_run!#??~!#??2J!#Wc82ex!#T]v6CatSim6msteps!#5c{!vq-!#Q/'!t8~!t8%9regs!#I:$!t:~!t:%2J!#Pe~4getr!#\C<sub!tKu7CatExec<cat_argv_ptr!#L{V6ed_top!~CQ7in!tC$!s\Uenvp!#3WTexecfn!#@l;3nat!#V7v7ArgvEnv8envp!w#%!xS&5Lists4List2In!#BUA2!#gt}9rz_!~|%!|Tz8S9Memset=m!s,$304_run!w3vSeqExec6v_jalr!t/u5Hoare6ret_ok!#>1;sym!~%34Zdiv1Z>mod_mod_divide!#IU9x01!~i=mul!yY+!t'/BZminus!t+$idemp_l!w#wtepTac6u_Z2bvI!#\t<0I!ts'9micromega:ZM!s1';!u0%!tc$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#S<<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA!t[F4!v|<8B!uJ&C!yM@CZ!sT$Checker_sou!wY?boo!#SJ4!sF31!t@A=!t@0C!zI<4find!w2I5!vGE7!~^=add!sfE3!#J1}Astore_ok_cmem_wi!#<CA2!#Ke~wfJ_wbytes!#AV|6!t/&!#W3X@word_to_le_!tw{!#?J%5argcN!w5~3wfJ!#9KworeOkB!#PC/reach!#CmP>!sg%max_size!y$}B!t71_val!w<~6wok_!#kL=6of_na!#tCu7Z!w`$s5zeros!#B+z:regs!sJ%!#EV~mset;!#EV$_clob!#T28or!$,195False!sC/!$-=<0!#DH79!sh$_ind!sE83no!#Q|~!#Q|$26p3_run!t7z=!t7+Defs6envp_wC!#8l:6length!#D'?3!sD@!#?YE5!#=&H!#|?82o!#A,4!s@,!#X/~!#X/$36tls_c!t7~!t712!t7~!t703!t7~!t704!#7>uRefNodes:rz_set_tid!|^~!|^,5J_aux!t9~!t90lsm!t9~!t9,4pn_w!#4>~!#4>+D_libc!t:zCS9_code_18000_190008TW_18e68!tB~!tB5F!tB~!tB;E!tB&6!#m:ISys6Kernel4Fork@PID_MAX_ENVELOPE!}mv!#u@'v_addi!~w~?!$4;&!#|A%!t9~=!t9+lazy!#6T~!#6T-5!#EBuWalkTacAgetr_!#z'$s_miss!#Tn<prod!#f2w!tZ&@!tZ0hit!#VIA2!$&sC!#=`~!#=`$46fin_c6!t7~!t707!#7a~!#7a+argc!#8u{!uK48!t7~!t709!~yvDraw!vR$lw!#QOy!t0'4rnd4!t-~8canary_wK!wUy!$RQ8!}Z{!$2M,J_mai!#NC~!#NC,D!t:$!#L373and!$77R7kb_rseq!~U~!~U1v!#DL~!#DL,8aux_base!#{HV?la_sysinfo_ehdr!$/RN;launch_aux!#{SQ8in_hwca!#{TQ6in_u!$M@R6in_g!#LW~!#LW-rnd!xd~!xd/5xfn_w!#`K}?!#gc$!#jJ'!#a^~win_loI!#kT?0!#a]|<!#Zn$_!#ady!u^+9!vj$ini!$Y>~9!$KY$!$ZKw6RunHitE!$TE3_run!#3AO!ts$!$]L$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.

Abbreviation SEGS := SrcO_zlib_zlib_uncompress_fuzzer_repro.M.loaded_segments.
Abbreviation RPH := SrcO_zlib_zlib_uncompress_fuzzer_repro.M.phdrs.
(* [comment removed for export] *)
Local Notation rsegs := SrcO_zlib_zlib_uncompress_fuzzer_repro.M.loaded_segments (only parsing).
Local Notation rpc := SrcO_zlib_zlib_uncompress_fuzzer_repro.M.init_pc (only parsing).
Local Notation rph := SrcO_zlib_zlib_uncompress_fuzzer_repro.M.phdrs (only parsing).
(* a worker port727 (): the entry pc as the launch block sees it (Run.init_machine_state's [entry]). *)
Local Notation ENT := (Z_to_bv 64 (Z.of_N SrcO_zlib_zlib_uncompress_fuzzer_repro.M.init_pc)) (only parsing).

(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma bwd_rz : forall segs model K,
  m_halted model = None -> m_vm_lazy model = [] ->
  bwd segs (fun st => realizes segs (mkCfg st model) K).
Proof.
  intros segs model K Hh Hlazy st st' Hms Hst'. eapply rz_msteps; eassumption.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* a worker port727 (): over the launch (inp / mbase / rdraw); the window starts as the launch's own
   stack_zero (zero from Run.stack_window_lo, unmapped below), not as all zeros. *)
Definition J_main (sp0 : word) (inp : ProcInput) (mbase : word) (rdraw : EntryDraw) (s1v : word)
    : word -> option byte :=
  let J6 := J_tls sp0 (J_aux sp0 inp mbase rdraw
                         (J_lsm sp0 inp (stack_zero (stack_window_lo (in_kernel inp) mbase rdraw))))
              (Z_to_bv 64 0x18a44) (pn_w inp rdraw) s1v (Z_to_bv 64 0x93238)
              (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) in
  wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes J6
    (Z_to_bv 64 (bv_unsigned sp0 - 424)) (word_to_le_bytes 8 (Z_to_bv 64 0x18a4c)))   (* [comment removed for export] *)
    (Z_to_bv 64 (bv_unsigned sp0 - 8)) (word_to_le_bytes 8 (Z_to_bv 64 0)))           (* [comment removed for export] *)
    (Z_to_bv 64 (bv_unsigned sp0 - 16)) (word_to_le_bytes 8 (Z_to_bv 64 0)))          (* [comment removed for export] *)
    (Z_to_bv 64 (bv_unsigned sp0 - 24)) (word_to_le_bytes 8 (Z_to_bv 64 0)))          (* [comment removed for export] *)
    (Z_to_bv 64 (bv_unsigned sp0 - 32)) (word_to_le_bytes 8 (Z_to_bv 64 0)))          (* [comment removed for export] *)
    (Z_to_bv 64 (bv_unsigned sp0 - 40)) (word_to_le_bytes 8 (Z_to_bv 64 0)))          (* [comment removed for export] *)
    (Z_to_bv 64 (bv_unsigned sp0 - 56)) (word_to_le_bytes 8 (Z_to_bv 64 0x18c40)))    (* [comment removed for export] *)
    (Z_to_bv 64 (bv_unsigned sp0 - 64)) (word_to_le_bytes 8 (argv_w sp0)))             (* [comment removed for export] *)
    (Z_to_bv 64 (bv_unsigned sp0 - 72)) (word_to_le_bytes 8 (argc_w inp)))             (* [comment removed for export] *)
    (Z_to_bv 64 (bv_unsigned sp0 - 88)) (word_to_le_bytes 8 (Z_to_bv 64 0x18b90)))    (* [comment removed for export] *)
    (Z_to_bv 64 (bv_unsigned sp0 - 96)) (word_to_le_bytes 8 (Z_to_bv 64 0x21b98)).    (* [comment removed for export] *)

(* [comment removed for export] *)
Record main_entry (sp0 : word) (inp : ProcInput) (mbase : word) (rdraw : EntryDraw) (tid : word)
       (regs : bvmap 5 word) (mem : word -> option byte) : Prop := {
  me_ra  : getr regs 1 = Z_to_bv 64 0x18c50;
  me_sp  : getr regs 2 = Z_to_bv 64 (bv_unsigned sp0 - 48);
  me_gp  : getr regs 3 = Z_to_bv 64 0x10800;
  me_tp  : getr regs 4 = Z_to_bv 64 0x72fb0;
  me_s0  : getr regs 8 = Z_to_bv 64 (bv_unsigned sp0 + 8);
  me_s1  : getr regs 9 = argcN inp;
  me_a0  : getr regs 10 = argcN inp;
  me_a1  : getr regs 11 = Z_to_bv 64 (bv_unsigned sp0 + 8);
  me_a2  : getr regs 12 = Z_to_bv 64 (bv_unsigned sp0 + 16 + 8 * Z.of_nat (length (in_argv inp)));
  me_s2  : getr regs 18 = Z_to_bv 64 0x148cc;
  me_s3  : getr regs 19 = Z_to_bv 64 (bv_unsigned sp0 + 16 + 8 * Z.of_nat (length (in_argv inp)));
  me_szero : forall r : reg, In r [20; 21; 22; 23; 24; 25; 26; 27]%list -> getr regs r = Z_to_bv 64 0;
  me_mem : exists (J : word -> option byte) (s1v : word),
             wfJ sp0 J /\ J = J_main sp0 inp mbase rdraw s1v
             /\ mem = cmem sp0 (wrap_mem inp mbase RPH ENT sp0 rdraw) J (D_main sp0 inp rdraw tid)
}.

Section Assembly.
  (* a worker port727 (): the launch as Common/ArgvEnv's Scaffold has it (VLAUNCH + LOK). *)
  Variable sp : word.
  Variable inp : ProcInput.
  Variables brk mbase : word.
#[local] Instance RC_a1_1 : RunCtx := mkRunCtx inp sp mbase.  (* a worker (A1) tool *)
  Variable draw : EntryDraw.
  Hypothesis Hva : valid_argv (in_argv inp).
  Hypothesis Hve : valid_envp (in_envp inp).
  Hypothesis Hvl : valid_launch inp.
  Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp brk mbase draw) inp.
  Hypothesis Hvsp : valid_sp sp.

  Lemma Hlo : (0x7fff80000000 <= bv_unsigned sp)%Z.
  Proof. destruct Hvsp as [H _]. exact H. Qed.
  Lemma Hhi : (bv_unsigned sp <= 0x800000000000)%Z.
  Proof. destruct Hvsp as [_ [H _]]. exact H. Qed.
  Lemma Hal : (bv_unsigned sp mod 16 = 0)%Z.
  Proof. destruct Hvsp as [_ [_ H]]. exact H. Qed.

  Let J0 : word -> option byte := stack_zero (stack_window_lo (in_kernel inp) mbase draw).
  Lemma HJ0 : wfJ sp J0.
  Proof. exact (wfJ_stack_zero inp sp brk mbase draw Hvl Hlau). Qed.

  (* [comment removed for export] *)
  Ltac side Hva Hve HG :=
    first [ exact Hva | exact Hve | exact Hvl | exact Hlau | exact Hlo | exact Hhi | exact Hal | exact HG
          | exact HJ0 | apply wfJ_const
          | lazymatch goal with |- getr _ _ = _ =>
              gres; first [ assumption | reflexivity | bveq
                          | match goal with H : getr ?rs ?n = _ |- getr ?rs ?n = _ =>
                              rewrite H; unfold envp_w, envp_ptr, argv_w, pn_w, argc_w;
                              first [reflexivity | f_equal; lia | bveq] end ] end
          | idtac ].

  Theorem ref_startup_sec : forall lim K,
    (forall tid regs mem,
       (0 < bv_unsigned tid < 2^22)%Z ->
       main_entry sp inp mbase draw tid regs mem ->
       realizes (run_segments rsegs rc_inp rc_sp rc_mb) (mkCfg (mkst regs (0x148cc : word) mem (seg_rom (run_segments rsegs rc_inp rc_sp rc_mb)))
                             (with_tid tid (with_vdso (vdso_run_init (ed_vdso draw))
                                (init_model (segments_reserved rsegs) brk mbase sp lim inp)))) K) ->
    realizes (run_segments rsegs rc_inp rc_sp rc_mb) (init_config (run_segments rsegs rc_inp rc_sp rc_mb) rpc rph sp brk mbase draw lim inp) K.
  Proof.
    ltac2:(KReplay.run1z (kr_t_S9Startup ()) [] "#0U\p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3g0000S10g000Ng001nS11g002QS12g002oS13Q!s%1g003TS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;g0049Q!sr$4eS1<!si$!sa&=O1S1>Q1;O2S1?Q!sS$5JS1@Q11Q12Q!s}%AO1S1BO1S1CpB1!t}$Dg005lS1Eg006GS1Fg006cS1Gg007AS1HQ1:f2O2S1IO2Q1FQ1Ig007kS1Jg008HS1K!tV/LQ!s6&<Q!tb%MO1S1NO1S1OO2O2O2g008fp,2spp,3inpp,5mbasep,4drawf3f2f1O7g00:TS1Pg00<:S1Qg00=3S1Rg00?DS1Sg00@dS1TO1g00BVS1UQ!s3&D5S1V!s3$O4S1Wg00ETS1Xg00FIS1Yg00GiS1Zf3g00IHS1[Q1:!u+'!u/%<!s273!s2-!uP$\O1S1]O1!s$%S1^!s1'!s$,S1_g00IkS1`g00JGS1a!t;$_O2dO3Q1;ef2g00JjQ1WO1S1bO5g00LMS1cf4g00MDS1dg00N<g00O7!vA&!t$%eg00P3S1fg00PlS1gQ1RO1p,3brk!vr,2spf6!w/%O6O2S1hO2O2f5O3!xo%!s+%i203mempB1120i214regs!s4$1i223tid!s3$2g00QjS1ig00SXS1j!vU-!s%z<!s%O!zB&kO1S1lO1S1m!wY5!sI%n!s?9!s$MS1oQ!|&$!w%$O2S1p!{A$T4S1qQ1jQ1p!v;~!v;&!s%A9O1S1rO1S1sO1S1t!u/'u!u</v!uK1wO1!s$SS1x!up$UbS1yg00WPS1zQ10g00WjS1{!v$'7O1S1|O2S1}Q1GO3g00XJ!v\%1Q1E!vR$GQ1p!#3l%pQ1JQ!#3U%!u@$~O2S20!#3H%YoS21g00ZMS!zT$ZmS23Q1;!#5W$24O1S25Q!{z&Q25Q1PQ1WQ!~d$[MQ!~t$\LS26g00^US27!#4?%!#49/!|E&7S28Q1dQ1eQ1ff0!|p77!|p,O2f6O3i231lpB0123Q1hg00`\S29g00aRS2:Q1@Q1;O1S2;g00alS2<!s6&=O2S2>Q1zQ!sA$bNS2?f0O1Q2=O3S2@Q2:Q25g00cES2AQ!u_%BO2!sX$!s>$eS2Cf1O1Q2BO3S2DQ!su-d]f2!sr&g00eQS2E!v7+f0f4O2f:O3i242st!u3$4Q2Ep-0!~[$4g00fXS2FQ1Wf4f:f3f2O5g00h@Q1Wf0O2S2GQ21Q2EQ1YQ1Zg00iaS2HQ2Hg00kCQ!#:>%Q1[!s1$KQ1\O1S2IQ1`O3S2Jg00l5S2KQ1:Q1GO2S2LO3!sT'L!sL&M!yI%3S2NQ!sQ$g00l[Q26O1O2S2Og00m9!#9P0Q27Q2O!xP&!#6@$6S2PQ1bO5S2QQ!u|16O2f<O3i251m!u{$5g00n]S2RQ1D!uS+Q2NQ!#902!s%2!#4H-3Q1]O1S2S!|T<2T!uW&UQ2PO4!t4,2O!s7&bQ1bQ!tT%!tW$!#=X%2V!sR-UO3!s`/O3Q2P!s%$R!|'$DQ2V!s]'W!sO+O2S2XQ2XQ2U!t<$:Q1;Q2W!sO%Q2X!}$$o:S2YQ11!zL$11!yy$1EQ1zQ11f2O1f1f0O3!s6$0Q1H!y4$2!s/%1O2O3S2Z!tH'[!sL,2f1!sL%2f0O2!sf&1f3O1!sA$3S2\!s\']Q2Z!sE&4O1!t-$!#:b%g00oXf2!tP%S2^f0n20010!s#$12!s-%0i262b2!x@$6i272b1!s2$7i281n!s1$8S2_Q!u[42]!{e$6!s+$7!s+$8S2`f0Q1:!vP-0!#8]$Q2!#@u$4i291HpB2129O8!sH$DQ2PO2!s3+1b!s3$1z!yj6!x{$Q!#>k$2T!#>k'S2aQ!zv&Q2QO3g010<S2b!sh0!yW$!sJ&!{?07O2f=O3!{:%Q21Q1Dg010XS2c!|&$Q2Pg0128g013^g014ZS2d!#5/%1!#5q1O3O1S2e!y?$<Q1BO1pB0!wm$fO4S2g!uW$!tI&!ti/f0!th$!tZ'i2:1o!t_$:g015R!#DE7!#6m$!#78&Hva!s+$lp,4Hlauf:f9f8Q1bp,2J0g017;S2hO>g018iS2iQ1?!s%$Eg019CS2jQ1QQ1RQ1Sg01:e!t@6O3S2kO1Q1UQ!s-%V!s-$O4S2l!#50&1<OS2m!#:\&2aQ!vb,!tV$Q!u~%n!wN%!s[$f0Q!#EA5!#E;-!s//9!#3/<o!y2-o!y2-pQ!x70>;!uR02J!|'$q!th&r!th$O3!}z';g01?`S2s!tu&!#7F$4O1!t;'!s7+!t@$S2tO2!#6~$!#5W6!u@/3!s/13!#C0,2uO1S2vO1S2wO1S2xO1S2y!un;zO2S2{!u%-Q!t|/L!tw-L!tr&|!tr'g01A@S2}!#Bt9<Q!tX%~O1S30!t<$3!tG'2O2S32!tD;K!uD-33!tQ,33!tQ%34!vE?!s%5<!#A^$35!uk&36!v&62S37!t_>5O1S38!tZ-8!tZ$O2Q!#<>$!s]:6O1S39!s]-9!u9&:O2g01A]g01CD!#KI'g01D?S3;!#3#&g01E5!s3/k!s3-FcS3<O5S3=!vgA!u1$>O1S3?!tW-?!tW&@!tW$GB!{9+spO2S3A!sz:2I!sj,2I!sj&B!wV+!x|9<Q1MO1S3C!wG'D!s,%EO2S3FO2S3G!u9>!sa$H!u1-H!wAG!{h$3!t|-3I!s]+!yQ8<Q!vC%J!ts'K!s,%LO2S3M!tn>3!s_&NO1S3O!t?-O!t?2_O2S3PO3Q11Q1!sY$Qg01HeS3RQ3Qf0g01I<S3SQ3Q!t,-=O1S3T!s}-!#:Y%!sN23JO1S3U!sN-U!wd&V!sQ31]O1S3W!sQ-W!sQ&X!sQ4<!#D~$3YO1S3Z!sY-Z!sY&[!sY1!uv-1!uv%S3\!tz4CO1S3]!st-]!sQ&^!sQ32wO1S3_!sQ-!#U=$S3`!tz6!xc%aO1S3b!sY-b!sY&c!tW40O1S3d!sQ-d!sQ&e!t+7~O1S3fO1S3g!sY-g!sY&hQ2AQ3QO1S3iO3!s$5S3jO3S3k!y\,!#C/$2LO3S3l!#V3&;1rpB112;!#Zx$!s$3i2<5regs'pB012<O2Q!#<},Q2jQ!#<>&Q!#<9,UQ!#;|%S3m!#<#12o!#GI$3nQ!#:^4Q!#:Y7O3S3oO2S3pQ!#9152MO2S3qQ32O3S3r!sr833!sm&sO2Q!#6v;38!sL&t!~J?39!sL&uO2Q!#5b;3?!sL&vO2Q!#5452JO2Q!#45;3H!sd&w!tX@!#N3%3xO2Q!#39;3O!sL&yO2Q!~m$3QQ!~`&!z303!#L'%3z!s=1U!s=&{!s=1W!s=&|!s=1Z!s=&}!}^5O3S3~!sT1]!s=%4!tX2_!s=&1!s=1b!s=&2!s=1d!s=&!#4R0!|B$O3S44Q!|-5S45!s/'6Q!{r'!{m?S47!{g%!#G83!{\0g!{\%48f8O2f>O3f0Q1?Q47!|;,!{x+1Q!{j<1Q3oO2!{T51!{T%49!{T%4:!s\3!{F'S4;!sA3!{;81Q!{,91Q!zw91!zw:1Q!zi91Q!z[91Q!zM046!sA,3!#4S'!w\C!wQ,48f<O2fB!w6$!w,23!w,=4!w,:4!w,$Q!#D`34Q!#3G84!v|:4!v|$S4<!w#54!w#$S4=!w&54!w&:4!w&:4!w&$S4>!w,54!w,=6!w,N!sx-5!vQ:5!vQ:5!vQ:5!vQ:5!zO:5!vN&?!vN55!vN$S4@!vQ55!vQ:5!zU:5!vN=7!vNJ!zS0@O2fF!~c%!sn+!v_:8!v_:8!v_:8!v_:8!v_,S4A!sA3!~388!z/:8!v\:8!z/&B!v_58!v_$S4C!vb8:!vbL!sy-9!v7:9!v7:9!v7:9!}C&D!ys59!v7:9!v7:9!v7:9!ym:9!v4&E!v4$S4F!v73;f1O2S4G!sy$S4H!v=?!yw0DO2fJ!yw1;!vN:<!vN:<!vN:<!}@:<!vK:<!vK:<!vK:<!vK:<!vK&I!yY8>!yYH!sw0=!uo:=!uo:=!uo:=!uo:=!uo:=!uo:=!uo:=!#4'<?!ulF!y-0HO2fN!y-1?!u}:@!u}:@!u}:@!u}:@!u}:@!u}:@!u}:@!u}=B!u}H!sr-A!uR:A!#5{-J!sA3!uU8A!uU:A!uU:A!uU:A!uU=C!uUD!xR0LO2fR!xR1C!uf:D!x::D!#<D%K!uf5D!uf:D!uf:D!uf:D!uf=F!ufF!sp-E!u;:E!wx:E!u8,S4L!sY3!u;8E!u;:E!u;=G!u;B!wy0PO2fV!wy1G!uL:H!wa&M!uO5H!wa:H!uL:H!uL:H!uL=J!uLD!sn-I!wG:I!tv:I!tv:I!tv:I!tv=K!tv@!wB0TO2fZ!wB1K!u/:L!u/:L!u/:L!u/:L!u/=N!u/B!sl-M!t\:M!t\:M!t\:M!t\=O!t\>!vc0XO2f^!vc1O!tm:P!tm:P!tm:P!tm=R!tm@!sj-Q!tB:Q!tB:Q!tB=S!tB<!v/0\O2fb!v/1S!tS:T!tS:T!tS=V!tS>!sh-U!t$:U!t$=W!t$:!uS0`O2ff!uS1W!t9:X!t9=Z!t9<!sf-Y!sf=[!sf8!tw0dO2fj!tw1[!sw=^!sw8g01I\S4NQ1WQ48!#V;%]!#V;,fgfmfffefYQ21!sq${Q1;!s}%f!#ce'z!#\d%OO3i2=1bpB012=Q2_Q!$#U'{Q4!$#U04OO2S4PO2O4!$#S$Q2sf]Q3oO2fUO!u0-]Q2tO2!t9/Q1!#y:$z!#kk$1;eO3g01KAQ1Tf^!u1%Q3GQ4Of0!tS-g01LoQ4O!$0q$4Q!t`,2zO2!t?$!tk+QO2Q4PO3d!tl'g01NPQ4OO1ef>f:f6!v-$0Q3F!s\$!sb%{f0Q39O2Q1GO3i2>1z!v$$>S4RQ2b!sI%Q2}Q!$8j$39O2S4SQ3EO2!s]&!sp&f0!sh$!sc'Tg01OoQ10Q4SQ1G!sq,1}!s^%4T!t\&1GQ4R!w,'!u\$UQ1}fjO6Q4Sg01PKQ1pQ1|Q39g01Q1S4V!sQ$!u8+|g01QKS4W!u@&!tS'Q1L!s}&4WQ1L!sB%2O4O4O6O4!sd'GQ4SO3!tn'G!v8/Q2}f0!ua$S4X!vC,!t+&4UQ4Sf0O6!xy&1{Q3F!sL$g01Qh!vL$EQ39O3O6!wi&3!uU$Yg01RPS4ZQ3Fp,2J0!$%B'1Q1CQ1`i2?2J0!s}$?S4[g01T1S4\Q10Q2Ag01TMS4]O1Q22Q4]O1g01U9S4^Q10f1O2S4_g01UWS4`Q10!sE$V5S4ag01VYS4b!s;'WDS4cg01WcS4dQ4dg01XCS4eg01XcS4fQ!sQ&Q4cQ!sG$Q!sB$YGS4gQ10g01Z2S4h!vI$o!uk$ZUS4ig01[<S4j!s>$4O2S4kO4g01[_S4lO7Q2<Q4dO1Q!t/9Q!t&$Q!s}&GO2Q!sx$\?S4m!s?$k!sB&3EO2O3S4nO4Q4lO7O8g01\b!sz,eO2S4og01]Df0f2Q2:g01^6S4pg01^VS4q!|N%!s6$_6f0f2O2Q4qO3dg01_!x}&f1O3O4S4ri2@4__ff!w\$@i2A8__varmap!s8$Ai2B5__wit!s5$Bi2C4__x!$4d$CS4s!su$jQ1of0O2!$Au%2}f1!yu&tO2!#5:,CS4uf0Q1pfnO2i2D7__arith!t&$Di2E;liafast_de!tN%EQ4[Q!y9'Q!y4/Q4_Q!xx&Q4a!w:9!wQ@kQ4i!wW'xO2!w6&S4v!x9Jng01`AS4wg01`h!xL-LO2Q1:O3S4x!x3+Q4oQ4r!w'%!vw%!vn%!vf'y!vf%f!tZ%S4zQ1FQ4tQ20!v_3{!v_%mO2S4|!vW%!vH%O3S4}O!#5b1Fg01aKS4~f0Q3LO2!sw&!~G%!vx^!vCIg01ahS50!vN%!{H'L!{H$51Q4wQ!vAL!si$!v4%~Q4t!uC/!v<,Q!v01Q4YQ4}O6g01bK!$4C&Q1WQ2qQ2fQ3Gg01d8S52Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%}3<!$9[&S53!s1,4O1!s$~!s$~!s$~!s$~!s$~!s$~!s$OS55g01dWS56p,2spg01f=S57Q!s%4!$Gt%!$=H,!#HB$S58g01g^S59Q54Q2LO2S5:O3S5;!$=v0|!sT%<Q!sD%=!sr1_!sD%>!sD&?!$>Z38O1S5@!sL%A!sL&B!sL32S!$DW%5CQ!t^&!$G@@!s%'2yO1S5!$?I$5E!vF4!sy$FO3S5G!$@C52wO1S5H!sN'I!tI04~!#Mr'5JO2S5KO2S5LO3S5M!$A7<kO1S5NO1S5OO1S5PO1S5Q!t,%R!t,%g01hf!$C`&O2S5SO3!sv1~!sV%T!t]&3PO2S5UQ!xX&Q5MQ5RQ5S!s7,GQ5IQ5L!s7,BQ5CQ5F!s7,?Q!wB$!s7,=Q!wy$!s7,;Q!xP$!s7'!yL%58Q5:Q2hO5!s$1g01jFS5V!#?~%qO2eS5W!#PJ&KQ1!vw$X!#H-%2}!vk%g01keO2S5Yf0O2Q4Y!#CT'!#C}/!sW,!$?{&!s%;!$[i4!y9+6O1S5ZO1S5[!y2%\O1!s$?S5]O2Q5XO2S5^f!#E>Q!#H9?mQ10Q!#Du%!#M?&5]O2O3!s3'!tC$_O3Q4iQ!#MR'!#E$D!vG'f!sv%!sn$Q4XO2!#D~$f0Q1pO1S5`!#E,6Q1jQ5^!wJ$e!sp&5Y!si&YO2eg01mRS5ag01nOS5b!sX$g020<!$6p&!sa%!x$24~f0g021^S5cQ55O1S5dO2Q1p!vo'S5e!vre51!vI$k!vIO4~Q4XQ3LO2!xL%112CQ!v:1S5f!v=/4~Q4YQ!u6+S5geQ!s&&O:O>!$Bi+2i!$b0%!$9]$1!$aN%f`Q2p!#^>&!$9m'4OQ1;ef0!$5i1Df0Q57Q2rQ3Gg022>!v\&hO3S5iO3S5jg023^S5kQ!$?%+g025AS5lO3S5!$eA$;S5nf`f1O3O2O2i2F4mem!$Dm$F!wJ&!$Du/!u2;a!#`J,!u2-!u-&S5o!u1%5jQ5kQ5nfa!tA'!t91!$=G1f`!#aI-jO2fp!$=<&!tW;c!tW/!tE4c!tE3!sn<d!sn-S5p!s<&2!uJ,!t$2df2!t$/!u?,5pfnO2ft!u/%!t64f!vW54!t3<ff4!t3%!sl3g!sl55Q4Of1!yM41Q5iO3!sv&gf5O3!#hV-!sa%h!w</rO2fx!$=B&!t?+i!t?57Q4Of3!t?44!t?/jf8!t?%!sD'5!sD/kf9O3!t[3l!t[/vO2f|!#hJ'Df7!se/nf<O3Q!#g{$!sb%o!x30q!s<&=Q4Of9!sw%yp+01@fxfwf!$ex%Q5!y$$!uc/p!uc5>!wj1!u%1?!wA,f{O2p+01BO3i2G2R!#3P$Gi2H4mem!yC%H!t;&!to0!tU$!t+%!te%!$bI+!~W$qQ3GQ5hO3Q2fO4!$f|4!tS%0!tS3!t?$:f1Q2|Q3QeS5r!~z%Q2MQ!~v%sg026mS5tQ1zQ3QQ3wQ2MO3S5u!sP,!$I1$3x!$T?3~O1S5v!#k\$5w!sE3!#@w$x!sE&y!$SL3lO1S5!#lB%5!$L001|!s=&|Q3iO3S5}O3S5~O3S60O3S61O3S62O3S63g027GS64f0Q5uQ!$pQ62[Q2]Q2\!#kA'f4f!zT$Hf4f2O!$oM'Q2^f1!$o@6!vd$6!s+$!$K0$8S65!$o/5[!x\$!$o/066f0Q1>!vv%f1!#i;+H!s<%O2S67!s4&2MO2S68!#iQ'3H!sP$0p-0f0Q64g027dS69!s6%4\Q64Q64i2I1pn0112I0003!u3$!u8&S6:Q64!sB$>0003001012I!s'$i2J1e!uD$JS6;Q1`Q1Lf0O6!t6%8IQ64f0O2S6<pB2129i2K2H!$q#$K!s8%!sc$K!ux$63Q!yX,x!yX%6=!yX,!ww%>!sz$Q6=Q65Q!v7+x!v78xO2S6?Q!v+/I!v+1Q!v#'!s11!v5$!v,;@!sB2!v''00S6A!vI<!vD'B!vD0Q!v8'!v2;>!v2,5!|d&6C!v2-!{0$D!v2&C!v2/5!yC85!yC$E!v2/5vQ!x&2!tdDD!td-y!td&F!~t-!|s$G!td&F!td0y!td8yO2S6H!td0x!wp>:!wI>I!wIDJ!ucQG!uc-{!uc&K!uc-}O3S6L!uc&K!uc0{!uc8{O2S6M!uc0z!wITL!td-|!td&N!#6m,iO3S6O!td&N!td0|!td8|O2S6P!td/1|Q!zmSOf0!s5,!#5],211!|Q'!sF01!sF11!sF~!sFQg028hS6QQ5sO1eQ6QQ5nQ5rO1O1e!#|o%;Q2sf>Q5rO2Q2sfp!s0$!v[&!sB$q!$Hx$!$#j&Q!$A{$MO2f0!#<D%=f0Q32fe!$#&-?!$IV+f3Q3:Q3QeS6R!xI&3u!#<b$6S!#6',wQ3uO3S6T!sK,!#:w$U!xn&T!#6'/wQ3u!xn-!#91'3uO2S6V!#91-!zT%39!xnIS6WQ6U!#7l/!tg%X!tg-1O3S6Y!tg&X!#7l1!tg1?Q!t\/!#7a>I!~o<!~lDZ!uXQ[Q6Y!#7:/!uX%\!uX-0O3S6]!uX&\!#7:1!uX1E!uX/!#7/'!t\M^Q6]!#72/!t\%_!yD-~O3S6`!t\&_!#721!t\1H!t\0xQ!#6$$!t\KQ6`!#6$/!tY%a!tY-}O3S6b!tY&a!#6$1!tY1M!tY0z!v7RQ6b!#5u/!tY%c!tY,!#5u$d!tY&c!#5u1!tY1P!tY/1|Q!#?#F!#>G+!#:@5e!zk]f!u|Qd!#75~!#75~!#752Q6QQ6S!#70+6R!#703@Q6R!#70$r!s0$!#70-s!$HS$!#70-B!s9$!#700=f[O6Q4Jf5Q3@!#6v$g!yJ'v!#6v%h!#6v0vO3S6i!sK,!#6v$j!yo&i!#6v2v!#6v7vO2S6k!#I%;!yo,:!s4$!yo<l!yVDm!yV$?!yVKj!#7r0!uc$n!uc-1O3S6o!uc&n!#7r2v!#7r1k!#7r=@!u1Dp!u1Qo!#7K0!u1$q!u1-0O3S6r!u1&q!#7K2v!#7K1k!#7K-!wc:I!wc?!uUDs!uUQr!#8D0!uU$t!zj-~O3S6u!uU&t!#8D2v!#8D1k!#8D/!w0Ru!#8D0!tY$v!tY-}O3S6w!tY&v!#8D2v!#8D1k!#8D/!znRw!#8D0!tY$x!tY,!#8D$y!tY&x!#8D2v!#8D1k!#G0/!v4Ry!#6y~!#6y~!#6y7h!#6y,g!#6y3BQ6g!#6y$t!s0$!#6y-u!$T2$!#6y'4K!#6r0AfY!#F|-C!#5d%zQ3AO3f7Q3B!#7/${!#LJ&J!#7/%|!#7//2JO3S6}!sK,!#7/$~!xZ&}!#7/12J!#7/62JO2S70!#G#42I!xeK~!#60/!td$71!td-1O3S72!td%71!#601!td1?Q!tY/I!#NJ%!tYL72!#5X/!tY%3!tY-0O3S74!tY&3!#5X1!tY1E!tY/!#E}'!tYM4!#4\/!tY%5!x?-~O3S76!tY&5!#4\1!tY1H!tY0!#U{>l!#73[77!uUQ6!#5X/!uU%8!uU-}O3S79!uU&8!#5X1!uU1M!uU0z!w0T9!#5X/!tY%:!tY,3iO3S7;!tY&:!#5X1!tY1P!tY/!#Ub'!tYM;!#5X~!#5X~!#5X7|!#5X,{!#5X3DQ6{!#5X$v!s0$!#5X-!}2$!#ES0F!s9$!#5_0GfWO6Q4Lf9Q34Q3QeS7<!#:Y&s!#5J$7=!#ES0sO3S7>!sK,62O3S7?!xL&>!#ES2s!#ES7sO2S7@!#5J/!#<d$3!#Q;I7AQ7?!#DW0!tg$B!tg-1O3S7C!tg&B!#DW2s!#5M1@!#5M/p!t\QDQ7C!#D&0!t\$E!t\-0O3S7F!t\&E!#D&2s!#5P1@!#D&E@!#D&>S7G!#3xCH!u[QIQ7F!#D00!u[$J!yG-~O3S7K!u[&J!#D02s!#6R1@!#D05!t\JQ7K!#D00!tY$L!tY-}O3S7M!tY&L!#D02s!#5V1@!#D05!tYLM!#D00!tY$N!tY,!#5V$!#dE%7!#dE2!tY1P!tY/!#D0+!tYLO!#5V~!#5V~!#5V67=!#5V+7<!#5V3FQ7<!#5V$x!s0$!#5V-!z[$!#5V0H!s9$!#5V07fi!#D7-G!%$]+g029A!%]~/!%al@e!%ar/Q1iQ1qp+01A!#}O$HQ2qQ1bQ5Wf8!$cb%;Q3A!to+f0g02:j!t?-O2S7P!tz'Q2R!y#$!$?i%O1S7QQ7QQ4~Q4~Q5JQ4WQ39Q5cg02<VS7RQ22Q1BO1Q!%Y>+O2O1S7SO2S7T!$d?&!sf%!$@\%Q7TO2S7U!$cf&;!#yT%7QO2!$4K+!$4N4g02=6Q10Q!$`e$2O2f!s:$TQ10O1O4!$4kI0!s+3!$^~+9O2S7V!w[$>2Q10Q7VQ!$`D%!&+O%2O3S7WO3Q!sM'U!sq91|!y>$7WO3!$5|Gi2L4__x!$%7$L!uv&!}b%!vZ%!$Y|$!vj$WQ39f1O2S7X!v~0f!tE%Q7X!#}I%12C!s+$Lf0Q7S!$8T%!$[;,8!zP&3AQ7PO3eQ4Mf4O6f2Q1?!sA'p!$D83!&+~6!$D0$!$=a%7Y!$=p,2S7ZO3S7[Q4:!{g,2!$vv-!s;'3!$o\$!$EP5!$?I7!sA/3Q3NO1S7\O1S7]!tM-1S7^O1S7_!s:/!te%`!$/O$3!%Ow23o!s/'v!s/&2J!s8'w!$'q2!$'['3y!#6~%a!%N%/7b!|i&;S7cfMf4O3f0Q7<!#?9,o!#7p%d!s:-v!s:&e!s:,2J!s:&fQ5tQ7>!s+$B!s+$E!s`-!#;t&gQ64O2S7hO2S7iO2S7jO2S7kO2S7lO2S7mO2S7n!sf$dQ7m!#9+%d!#@M/o!#9+0!#B3%oO2S7o!#97/!%WU&!#Kv;4Q4\!#?#-!#8s&00S7p!#?#Cq!#:;Pm!uL$eQ7l!uL&e!uL0v!#;R1k!#Bs/?Q!#@>PQ7l!t=$fQ7k!t=&f!t=/!w~$!t=-70!t=/2!#D2RQ7k!xn&7!#e_%7AQ7j!x|&7i!s:&DQ7i!y2&7h!s:&IQ7h!s:$g!wY%f0!s1$!v8-y!x^8yO2S7r!vC0O!u+S64!#>o-S7s!#>rE0!#>2z!#?:~!#?:'n!#?:%7c!#?:65!#?:'N!#?:3O!#?:47!#?:77!#?:-6!#?:+f2Q6R!#3h0uO3S7t!#3h0!s:$u!#3h0!s:$vQ5tQ6T!s+$X!s+$\!#3h0!sL$w!#3h%xO2S7!y:$zO2S7{O2S7|O2S7}O2S7~!z0$tQ7}!z0&t!#3h2!#t>-7o!#t>/!#3]%!~^&!#rxJ7}!tB$uQ7|!tB&u!~^3!#uZ/k!#|x/?!#w5R7|!t=$vQ7{!t=&v!~^3!uY00!t=/2I!#z#R7{!wd&7z!t=%6WQ7z!wr&7!#f~&[Q7y!x$&7x!s:&^Q7x!ty$w!~^,w!~^3!ty0r!v80O!tyT!~D~!~D~!~DO~!~D,!#w]57!#w]'P!#w]3Q!#w]14D!#wV2?O6Q4AQ!%1w$!%1+%sfTf1O2S80!#II,!%2,%012=S81!sQ+p+01!%C$$81fYf1f0O2Q80fGf!#f3%f1!#Yq$8!#d|,3zf2O3S8!$?V-{f2O!s6/|!sI%!#d#,3}!sI2~!s6140!s621!s622!s623!s624!s6$64O2!s$/S85!s,%6Q64f1!u9,3O3S87Q2b!s6%Q3QQ5mQ64pB1!zg$012;S8!#cM&3z!u~$!u5-wQ3zO3S89!sH,6!uj$:!|F%89!#\n2z!#\n7zO2S8;!|Q,!#\n'T!#X[I8<Q8:!tg-x!tg&=!tg-1O3S8!$D%%8!$D%2!tg1?Q!t\/!#?b'!t\L?Q8!$BS0!t\%@!t\-0O3S8A!t\&@!#\n2!t\0E!t\/5vQ!#xv%!t\LBQ8A!t\-y!t\&C!xE-~O3S8!$D1%8C!#[o2!t\0H!t\0x!v:RQ8!$C~-{!tY&E!tY-}O3S8!#`#%8E!#[o2!tY0M!tY0z!yKRQ8!#^}-|!tY&G!tY,3iO3S8H!tY&G!#[o2!tY0P!tY/!#[o+!tYLH!#[o~!#[o~!#[o2f4f0f2O!$QV$9!uS$!#5x-3!#5x1!s61}!#4@$I!#5x/3!#5x1!s611!s622!s623!s624!s6$!#5x0S8J!s/'K!t|04O3S8L!u#04!u#2!sI$M!u#04!u#2!s611!s622!s623!s624!s6$!u#3N!s,%!#cL%!u#+5O3S8P!#7w&{Q!#7b+{!#7b5{O3S8Q!sH,!#7b$R!{W&Q!#7b2{!#7b7{O2S8S!#7b-!#R=9!s-34Q!#R1+!#jN48T!#B\$!sE;U!sE?!#S0B8V!}T$U!#6@JWQ8!#JG-x!vY&X!vY-1O3S8!$Ei%8!$Ei3{!#9T1S!#9T5!t\LZQ8!$Dm1!t\$[!t\-0O3S8\!t\&[!#9T2{!#9T1S!#9T-!#U,%!t\L]Q8!#Le,5y!t\&^!z7-~O3S8_!t\&^!#9T2{!#9T1S!#9T5!t\JQ8_!tY-{!tY&`!tY-}O3S8a!tY&`!#9T2{!#9T1!tY-z!{=;l!zG`b!uUQa!uU-|!uU&!$Ei'{!#:P%!$Ei%8!$Ei3{!#:P1S!#:P5!tYL!$DF~!$DF~!$DF3f6f0f4!#:P9|f5!#8?1!s61~!#6q$e!#8?/5!#8?1!s612!s623!s624!s6$!#8?-S8f!s/'g!tj06O3S8!$D|-}f6!tm2!sI$i!tm06!tm2!s612!s623!s624!s6$!tm1j!s,%k!#:+/|f7O3S8l!#:+&|!#:+,|!#:+5|O3S8m!sH,!#:+$n!{3&m!#:+2|!#:+7|O2S8o!#Jh/!#WM$W!#4~JpQ8n!tg-x!tg&q!tg-1O3S8!$C~%8q!#8:2|!#8:1!t\-!$g`H!s1'7p!#;I@s!sB>t!#4AZ!vKQuQ8!$Dt-!x4'v!vK-0O3S8!$CA%8v!#:%2|!#:%1o!#LW/!x%RxQ8!$CD-y!t\&y!z4-~O3S8!#[X%8y!#:%2|!#:%1o!#:%/!v:PQ8z!tY-{!tY&{!tY-}O3S8!#_a%8{!#:%2|!#:%1o!#LW/!v7PQ8!$@v,5|!tY&}!tY,!#9,$!$@v%8}!#9,2|!#9,1o!#9,-!{72e!yunQ8~!#9Z~!#9Z~!#9Z38f0f6!#9Z9}f7!#7[1!s6040f7O3S90!#7[/!sI12!s623!s624!s6$!#7[+S91!s/'!#]k-}f8O3S9!t[18!t[2!sI$4!t[0!sI12!s623!s624!s6$!t[/!#]5$96!#96/}f9O3S9!#]5'}!#96,}!#965}O3S9!sH-62O3S9!$Ai%98!#962}!#967}O2S9:!#96/!#VS$Z!#43I9;Q9!$Aw,3x!tg&<!tg-1O3S9=!tg&<!#962!tg0?Q!t\/!#JJ'!t\L>Q9!$>/,5!vE'?!t\-0O3S9@!t\&?!#7G2!t\0E!t\/!$:h;8t!#:V>!#3#F!uULAQ9@!uU-y!uU&B!y>-~O3S9!$>u%9B!#8@2!uU0H!uU0x!w3RQ9!$>r-{!tY&D!tY-!s7$E!tY&D!#8@2!tY0M!tY0z!zDRQ9!$$z,5|!tY&F!tY,3iO3S9!$|L%9F!#8@2!tY0P!tY/!#JG+!tYLG!#7k~!#7k~!#7k3:f0f8!#7k9~f9!#5~1!s611!#4|$H!#5~/!sI13!s624!s6$!#5~&S9I!s/'J!tF0:O3S9K!tI0:!tI2!sI$L!tI0!sI13!s624!s6$!tI,M!s,%N!#7G/~f;O3S9O!#7G&~!#7G,~!#7G5!}@$P!sH,!#7G$Q!zC&P!#7G2~!#7G7~O2S9R!#IW41O!#3:JSQ9Q!tg-x!tg&T!tg-1O3S9!${?%9T!#7G2~!#7G1R!#7G/B!t\QVQ9!${4,5!vE'W!t\-0O3S9X!t\&W!#7G2~!#7G1R!#Gh4!t\MYQ9X!t\-y!t\&Z!xE-!s7$[!t\&Z!#6N2~!#6N1!t\-!$Y^>!#90&s!#90>S9\!#9L^!u|KQ9[!uy-{!uy&]!uy-}O3S9^!uy&]!#7n2~!#7n1R!#I04!tYM^!tY-|!tY&!$}0'~!#7n%!$}0%9_!#7n2~!#7n1R!#7n/!zhPQ9`!#7n~!#7n~!#7n3<f0f:!#7n840f;!#6;1!s612!#5K$a!#6;/!sI14!s6$!#6;$S9b!#6B&c!t40<O3S9d!t70<!t72!sI$!#\H-3!sI24!s6$!t7'f!s,%g!#7J-40f=O3S9h!#7J%40!#7J+40!#7J440O3S9i!sH,!#7J$!$;I%9!$z&240!#7J640O2S9!$z&E7G!#DWb]!#5/JlQ9!$z#0!u`%m!u`-1O3S9!#\]%9!#\]0x!u`2?Q!uU/!#Hd'!t\LoQ9n!#8C/!t\%p!t\-!s7$q!t\&p!#8C1!t\1E!t\/!#l0+!t\LrQ9q!#8C/!t\%s!y>-~O3S9t!t\&s!#8C1!t\1H!t\0x!v:RQ9t!#6{/!tY%u!tY-}O3S9v!tY&u!#6{1!tY1M!tY0z!zD:9\!zD~!zD/Q9v!#7t/!uR%w!uR,!#7t$!$9>%9w!#7t1!uR1P!uR/!#Hd+!tYLx!#7t~!#7t~!#7t3>f0f<!#7t91f=!#6S1!s613!#5u$y!#6S/=!#6S%S9z!#7b&{!sz0>O3S9|!s}0>!s}2!sI$}!s}0>!s}+!%o`$:0!#7P/1f?O3S:1!#7P&1!#7P,1!#7P51O3S:2!sH,62O3S:3!sz%:2!#7P21!#7P71O2S:4!#Gt43_!#3CI:5Q:3!#6W0!tg$6!tg-!s7$7!tg&6!#6W2!tg0?Q!t\/IQ!%AP%!t\L8Q:7!#6W0!tK$9!t\-0O3S:!$9V%:9!#6W2!t\0E!t\/!#h^+!t\L;Q::!#6W0!t\$<!xE-~O3S:!#[Q%:<!#6W2!t\0H!t\0!#h^'!t\JQ:=!#6W0!tY$>!tY-}O3S:!$rW%:>!#6W2!tY0M!tY0z!v7RQ:?!#5^0!tY$@!tY,3iO3S:!$:{%:@!#5^2!tY0P!tY/1|Q!%@,%!tYLA!#5^~!#5^~!#5^3@f0f>!#5^92f?!#4O1!s614!#4'$B!#UI+:C!se0@O3S:D!sh0@!sh2!sI$E!#Ee&:F!#54/2fAO3S:G!#54&2!#54,2!#5452O3S:H!sH,!#54$!%`[$Q:H!#5422!#547!tV$J!#54/!#_,$b!}xKKQ:I!#540!tV$L!tg-!z{$!$tG%:L!#5422!#541J!#De5!t\LNQ:M!#540!t\$O!t\-0O3S:P!t\&O!#5422!#541J!#54/s!t\QQQ:P!#540!t\$R!xE-~O3S:S!t\&R!#5422!#541J!#De5!t\JQ:S!#540!tY$T!tY-}O3S:!#Zq%:T!#5422!#541J!#54/!yKPQ:U!#540!tY$V!tY,!#54$W!tY&V!#5422!#541J!#Cl5!tYLW!#54~!#54~!#543Bf0f@!#5493fA!#4:1A!#Rv+:X!sP0BO3S:Y!sS0B!#Bw&:Z!#4b/3fCO3S:[!#4b&3!#4b,3!#4b53O3S:\!sH,!#4b$!%Y{%:\!#4b23!#4b73O2S:^!#Bp5d!}NK_Q:]!#4b0!tg$`!tg-1O3S:!$:d%:`!#4b23!#4b1^!#4b/B!t\QbQ:a!#4b0!t\$c!t\-0O3S:!$9k%:c!#4b23!#4b1^!#Bp5!t\LeQ:d!#4b0!t\$f!xE-~O3S:!#Y;%:f!#4b23!#4b1!t\-xQ!%=J$!t\KQ:g!#4b0!tY$h!tY-}O3S:!$n%%:h!#4b23!#4b1^!#Bp5!tYLi!#4b0!tY$j!tY,!#4b$!$7F%:j!#4b23!#4b1^!#4b/!yHPQ:k!#4b~!#4b~!#4b3Df0fB!#4b94fC!#3}'l!s>0DO3S:m!vH$!#4;,4fEO3S:n!#4;&4!#4;,4!#4;54O3S:o!sH,!#4;$p!x0&o!#4;24!#4;7!tl$q!#4;-!$Lh%g!}#KrQ:p!#4;0!tg$s!tg-1O3S:!#\J%:s!#4;24!#4;1q!#Aw5!t\LuQ:t!#4;0!t\$v!t\-0O3S:!$9e%:!$9e2!t\1E!t\/!#_^+!t\LxQ:!$9e0!t\%y!xE-~O3S:!$9e%:!$9e2!t\1H!t\0x!v:RQ:!$9e0!tY%{!tY-}O3S:!$9e%:!$9e2!tY1M!tY0zQ!$Kl%!tYL!$9e0!tY%}!tY,!#4;$!$9e%:!$9e2!tY1P!tY/!#Aw+!tYL!$98~!$98~!$984Ff0fD!#4;/64f0i2M2Hr!s;$M!zT$;0!u\>M!u|91!sF31!sF~!sF~!sFdKQ6QQ82O1eO2O6Q4Gf6!$rc,7bO3S;1Q5tQ83Q!$p[&!$pN2!#6&'of0!#7{/v!s612J!sF2w!s62x!s615!sF3y!s6$!$aO0O2!$qt2;!$=v-o!$i[$;!te0!s:&!$=h,2J!s:&5!ub$9!s+$=!s+$!$6l,3!$m_%;6!#;M$;7O2S;8O2S;9O2S;:O2S;;O2S;<O!tS$;3Q;<!~T%;!%[r/!tf$!~T-7o!$jl/!%$m0!$jqJ;<!tB$4Q;!%WQ%;4!tB0v!$l01k!$rR/?Q!$${9A!#=o$!$$p9;=!$[8B;>!u<Q;!u<$5Q;!#cy%;!%]q/!wp$!vX/0!u</2!$thRQ;:!x`&;!$An%8<Q;!xn';8!s:&?Q;8!x|&;!#g>%8BQ;7!ty$6!#A0';!#gR0!$sO17r!w70O!tyS!%%l~!%%l~!%%lH!$pU5!$nZ$8LQ!$ld&!$lW-!~E3{O3S;?!~E1!s:$@!~E1!s:$A!t#$Q!s+$X!s+$[!~E1!sL$!#b;$S;CO2S;DO2S;EO2S;FO2S;GO2S;H!~E&?Q;!$v3%;?!~E3{!~E2S!~E;!$bfJ;H!tB$@Q;!$@\%;@!~E3{!~E2!$kC,?!$ieQQ;G!t=$AQ;!#dN%;A!}F3{!}F2S!}F6!t=LF!wa&;!$De%8WQ;E!wo&;!$}G&ZQ;D!w}&;!$Fh%8]Q;C!ty$B!}F,B!}F3{!}F2S!}F6U!}F~!}F~!}Fs!$gK4!$eb$8hQ!$c~&!$cq-!}F3|O3S;I!}F1!s:$J!}F1!s:$!~G%m!s+$q!s+$v!}F1!sL$L!}F&MO2S;NO2S;OO2S;PO2S;QO2S;R!}F&IQ;!$wz%;I!}F3|!}F2o!}F;!$ZRJ;R!tB$JQ;!$C_%;J!}F3|!}F2!$dO,?!$]qR;Q!t=$KQ;!#jS%;K!}F3|!}F2o!}F0!$]$P;P!wa&;!#7&&pQ;O!wo&;!$GE%8uQ;N!w}&;!#mp%8xQ;M!ty$L!}F,L!}F3|!}F2o!}F0!tyQ!}F~!}F~!}FL!$_74!$]`$93Q!$\6&!$\%-!}F3}O3S;S!}F1!s:$T!}F1!s:$U!t#$8!s+$<!s+$?!}F1!sL$V!}F&WO2S;XO2S;YO2S;ZO2S;[O2S;\!}F&SQ;!$}1%;S!}F3}!}F1!$T$-!}F1!$T,J;\!tB$TQ;!$I&%;T!}F3!$UD/k!$\_/?Q!#F-%!t=L[!t=$UQ;!#kR%;U!}F3!uY00!t=/2!$]vRQ;Z!wa&;!%&Y%9;Q;Y!wo&;!$MJ&>Q;X!w}&;!#qn%9AQ;W!ty$V!}F,V!}F3!ty0r!v80O!tyS!}F~!}F~!}FL!$Xj4!$WM$9KQ!$V5&!$V$-!}F3~O3S;]!}F1!s:$^!}F1!s:$_!t#$P!s+$!}f$9W!}F1!sL$`!}F&aO2S;bO2S;cO2S;dO2S;eO2S;f!}F&]Q;f!xp&]!}F3~!}F2R!}F:!$M]K;f!tB$^Q;e!tB&^!}F3~!}F2R!#;f4!t=Me!t=$_Q;!#qW%;_!}F3~!}F2R!}F/!$Ta;!%z-+!%-sS;g!u9Qd!x]&;c!y^&SQ;c!xk&;!&O1%9VQ;b!xy&;!#up%9YQ;a!uu$`!~B,`!~B3~!~B2!w4-OQ!tyR!~B~!~B~!~BL!$S>4!$R3$9dQ!$Q,&!$Px-!~B240O3S;!%-+-v!s:&i!~B0!s:%j!t#$!s@$9m!s+$!#nF-!$Kj%;k!~B&lO2S;mO2S;nO2S;oO2S;pO2S;q!~B&hQ;!$Mc%;h!~B2!$G~/7o!$G~/!#<b0!$H'J;q!tB$iQ;!#qf%;!$S?0v!$IB1k!$P]/?!$O#QQ;!v8$;jQ;!&Lu%;j!~B2!uY10!t=/2!$QtRQ;o!wa&;!$S3&lQ;n!wo&;!%oH%9oQ;!w}';!%m6%9rQ;l!ty$k!}F,k!}F2!ty1r!v80O!tyS!}F~!}F~!}FL!$Lh4!$Ko$9|Q!$J{&!$Jn-!}F31O3S;r!}F1!s:$s!}F1!s:$tQ5tQ:!sh$:6!s+$9!}F1!sL$u!}F&vO2S;wO2S;xO2S;yO2S;zO2S;{!}F&rQ;!%fE%;r!}F31!}F1!$Cf-!}F1!$CkJ;!v4$;sQ;!#w1%;s!}F3!$E&/k!$KL/?!$F]R;z!t=$tQ;!%gM%;t!}F3!uY00!t=/!#QJ+!t=Ly!wa&;!$V8%:5Q;x!wo&;!#{Q&8Q;w!w}&;!$Y4%:;Q;v!ty$u!}F,u!}F3!ty0r!v80O!tyS!}F~!}F~!}FL!$HP4!$Gl$:DQ!$G5&!$G$-!}F32O3S;|!}F1!s:$}!}F1!s:$~!t#$H!s+$L!s+$O!}F12O3S<0!}F%<1O2S<2O2S<3O2S<!s:$5O2S<6!}F&|Q<6!xp&|!}F32!}F2J!}F;!$?}J<6!tB$}Q<5!tB&}!}F32!}F2!$G^,!#qQ;!#Es+8T!#Es>!$`z_!uZL5!uZ$~Q<!|h'~!~c32!~c2J!#='5!t=L4!x~&<!$[H&KQ<3!y4&<!&UC%:NQ<!#7h$OQ<!#~~$Q:QQ<1Q5tQ<0!~c+<0!~c32!~c2J!#='5b!~c~!~c~!~cs!$F#4!$EX$:YQ!$E6&!$E%-!~c33O3S<7!~c1!s:$8!~c1!s:$9!t#$\!s+$`!s+$c!~c1!sL$:!~c&;O2S<<O2S<=O2S<>O2S<?O2S<@!~c%<7Q<!%7n%<7!~c33!~c2^!~c;!$=~J<@!tB$8Q<!$\b%<8!~c33!~c2^!#='5!t=L?!t=$9Q<!%qy%<9!}F33!}F2^!#RgG8U!#3V_!u6L>!xZ&<!$ad&_Q<=!xh&<!$&5%:bQ<<!xv&<!$%,%:eQ<;!ur$:!~?,:!~?33!~?2!w1-O!ur=!$$}+!ur~!#38~!#38~!#38K!$DU4!$D@$!$D3,!$C~-!#3824O3S<A!#380!s:$B!#380!s:$!#?v$o!s+$s!s+$!#sa0!sL%D!#38%EO2S<FO2S<GO2S<HO2S<IO2S<J!#38%AQ<J!yi&A!#3824!#381q!#38:!$<{J<J!tB$BQ<!$a>%<B!#3824!#381q!#S]5!t=LI!t=$CQ<!$$\%<C!#3824!#381q!#=X5!t=L!#CR$oQ<!$$W%:rQ<G!wo&<!#Dm&uQ<F!w}&<!#~Q%:xQ<E!ty$D!~?,D!~?34!~?2q!#=X5g!}F~!}F~!}Fs!$A`4!$AK~!$AK~!$AK~!$AKP;!&6r$O!'PL$M!s+$;Q3QQ3kQ!+b&0f0Q3Vg02?<S<K!#4G&zQ3{!$@K/!%qR%<!%|K/!sK3}!s73~!s7240!s731!s732!s733!s734!s7%!$B#2O2S<MO2g02?VS<NQ<LQ<MQ2:!u5%O2O3O!&u`&3VQ3jO3!&:2/:Q3V!+D0%f1Q3XQ!v'0|!v'3|O3S<O!v'1!s:$P!v-1|!v-3|!v-3|!v-3|!v-3|!v-3|!v-3|!v-6S<QO2S<RO2Q<KQ<OQ<RQ<NQ<PQ<Q!v5'|!v5%!v7,X!v75;Q3X!v7'2Q3[!v71}!v73}O3S<S!v71!s:$T!v71!s:$U!v:1}!v:3}!v:3}!v:3}!v:3}!v:3}!v:4S<VO2S<WO2S<X!v=&SQ<!xa$<TQ<W!vF$UQ<V!vF'}!vF'!vH,[!vH5<Q3[!vH'3Q3\!vH1~!vH3~O3S<Y!vH1!s:$Z!vH1!s:$[!vH1!s:$\!vK1~!vK3~!vK3~!vK3~!vK3~!%s12<]O2S<^O2S<_O2S<`!vN&YQ<`!s/$ZQ<_!s/$[Q<^!vW$\Q<]!vW'~!vW,!vY,\!vY5=Q3\!vY'4Q3^!vY04!$M^0!%9[%<a!vY0!s:%b!vY0!s:%!#Na-~!s:&!%CO-0!s:&!%C@-1!tC242!s733!s734!s7%!v\,S<fO2S<gO2S<hO2S<iO2S<j!v_&aQ<j!s/$bQ<i!s/$cQ<h!s/$dQ<g!vh$eQ<f!vh&40!vh/!vj,^!vj5>Q3^!vj'5Q3`!vj11!vj31O3S<k!vj1!s:$l!vj1!s:$m!vj1!s:$n!vj1!s:$o!vj1!s:$p!vm11!vm31!vm31!%Wy-<qO2S<rO2S<sO2S<tO2S<uO2S<v!vp&kQ<v!s/$lQ<u!s/$mQ<t!s/$nQ<s!s/$oQ<r!vy$pQ<q!vy'1!vy1!v{,`!v{5?Q3`!v{'6Q3c!v{12!v{32O3S<w!v{1!s:$x!v{1!s:$y!v{1!s:$z!v{1!s:$!%:{/!s:&!%:|/!s:&}!v~1!&JX1!s7%!v~%S<~O2S=0O2S=1O2S=2O2S=3O2S=4O2S=5!w%&wQ=5!s/$xQ=4!s/$yQ=3!s/$zQ=!sJ%{Q=1!s/$|Q=0!w2$}Q<~!w2'2!w23!w4,c!w45@Q3c!w4'7Q3e!w413!w433O3S=6!w41!s:$7!w41!s:$8!w41!s:$9!w41!s:$:!w41!s:$;!w41!s:$<!w41!s:$=!w71!&?p&S=>O2S=?O2S=@O2S=AO2S=BO2S=CO2S=DO2S=E!w:%=6Q=E!s/$7Q=D!s/$8Q=C!s/$9Q=B!s/$:Q=A!s/$;Q=@!s/$<Q=?Q<NQ==Q=>!wC'3!wC5!wE,e!wE5AQ!s6$!wE$8Q3h!wE14!wE34O3S=F!wE1!s:$G!wE1!s:$H!wE1!s:$I!wE1!s:$J!wE1!s:$K!wE1!s:$L!wE1!s:$M!wE1!s:$N!wH&OO2S=PO2S=QO2S=RO2S=SO2S=TO2S=UO2S=V!wH&FQ=V!s/$GQ=U!s/$HQ=T!s/$IQ=S!s/$JQ=R!s/$KQ=Q!s/$LQ=P!s/$MQ=O!wQ$NQ64!wQ'4!wQ7!wS,h!wS5BQ3h!wS&g02@0!+4~+!&{h24draw!&{I+Up+01TfCQ1bQ6zQ2LQ2hfBfAf<f:Q!,fR$6zO2f@f?f8f7f6f5f4!,|\$f0!&uI,q!,R~?3!'vV$=WO1O1S=XO1S=!&uG$2O2S=ZO3S=[Q4!&f;,2Q3z!uG&S=\!s>,3!'wQ,kO1S=!,CW%=^!&u\'=]O2O3S=_!s\&4=Q7!sI$`!s7'@!sP&5!xL$aO3S=b!t1,6!'uW$=c!&vTB!+7@3!&vD1=d!&v?11O2S=eO3S=f!t=,7!'s]$=g!uc&h!sA,8!'pl$=i!v{'IO2S=j!&xN-9Q5{O!,[s@<Q!,wl&!tW1k!sn/:Q5|!sn/2uO1S=lO2S=m!sN/;!'|8,Z!,MC&=nO2S=o!u7$!sQ,<Q3~!x1+p!s>,=Q40!s>+q!s>,!%L0$!s>&r!s>,?Q42!s>+s!s>,@Q4!,Xr&S=t!s>,A!|O$!s>&u!s>,B!u1-OO1S=!'~b%=w!v_0!&{x4!s+5!&|M4<!s;73Q3a!xx%x!wG4!s$E2S=y!vn/C!{a-<!+$V$=z!wI+{O2Q!xA1D!sV,=W!sN+!xT01v!t6%}O!&}m8!+&E+!,Na0=l!st&!,Mt&=^!&~>V5!+&]&5!+&G&5!,OC&=n!s/'!sS'=!sJ'=!&4R$!s$C!#W|$fYfEO3g02AY!#5jDp+01lp+01kfFQ1bQ2sfZ!'P|$!#5n$EfDfCfBfAf@f?f>f=f<f;!,ma$!#5q0Q1?Q!#5#$=\Q=_Q=`Q=bQ=fQ!~<+!~2+3TO2!~/2|O2Q!}+1:Q=n!{9&!}A/!|n+!}'/!|k+!}$01!s;4>!|e,!|z03!s;4@!|_,!|t/!|F$!za1BQ=!#4<9<!|U4r!{[9!{X1!zm$!z]<3u!yq<!yV,!+1:1KQ1m!{s&!y]-S>0!yL0[fD!yL$CB!yLH2Bp+02AfE!yL&p!yL/!yJT!uv+2!sm%7`!v3/3!+~l$=e!s;+4>!wb25!yE76!#75,>1!s>,7!#75,>!#?9,8!#75,>!z_0!#75+>4!s>,:!#75,>5!s>,;!#75,>6!x6;!wF%!wD&Rf<!wD$Dk!wDIPp+02Of=!wD&~!wD/!w4>!tq%!'6l5!#86-!#8&02xO1S>7!zm'S>8!z~<49Q=Z!wG/2!'#S+S>9!x?0!,um<!#?S<1<Q5O!tS%:!t\';O1S><O1S>=O1S>>O1S>?!tn1S>@O3S>A!tt'<Q>@!u&,@!yn/!#A88!tZ-7^O1S>B!uy3S>CO3!#5A51!+X#=3Q>;!sh'S>DO1S>!+X$-!#5y2y!{E4:!#A?>!#=R1!s>5<!tb7!s%q!->;c!s$F!vE,=o!v%05HO!vw$F!z_/I!{_9!w?1S>!'>n/=Q3{!wB4!&Sq$!#E[A>=!t}5S>H!sn/?!#:p6@!#:p6A!#:p6B!#:p6C!#:p6D!#:p,!'?u@t!#9a2!#@fX!#:,'3!sA'!,iT'3!#@]B!#5k%S!#@W%FTQ1WQ1ZfF!,1M%!}T8!#4G&S>I!w5'!#C9$>J!+HT1!s%4g02H:S>K!'M774drawg02IeS>L!sH02J0O3O5!#Kq&!#On4<Q!-%\$!xk'O2S>M!+`~%7ZO2S>NO3!se=3Q3f!se3O!+b=&2KP!tV'!-#P$2S>PO2S>QO3S>R!tc@!s|4S!+dB&sp+01VQ3vO2!|F$!sl;5P!w1%T!sj,U!uO'`O2S>V!sc;!#7a&!s[%WQ5:!uyA=z!sV%S>X!s],Y!s]B<!s]+!sZ,Z!sZ%!xn7!xw/M:!xR0!-7+%!#CgA=dO1S>[!tA-!tE$!tt/!sa3!#3$$!+c=$>\!s\H3Q!sO3!+i?,!+l]%>]!sb;!tC%!#:Z$S>^!so<1KQ!xE$!xo/!#6-2!sd1!tB$>H!udA>?O1S>_!tE6>H!t8$>G!s6'GO2S>`O3Q7`Q3SQ1!+m^$A!s{$4!s_$2AQ1BO1S>aO3S>b!uiA!vY&<O1S>c!ut%!#WM0!tW%!sj+L!uq%S>eO4S>fQ1bp+02kp+031g02Nfg02PZg02RNp+02jp+02if:p+02hQ1!,rs$FQ1GQ1HQ1:f0O2S>gO2Q1FQ>gg02TBO2O2!,@=-!#5+2<Q!#4r+S>h!#4u%ig02UKS>jQ>JQ38O2S>k!,@r/>k!u0$4i2N3H77pB212N!#8Q%!t1%!sr$!,@^%>h!,@^'Q!sz%1;e!s~$!$0i%;Q>i!sa$!+WH/Q2HfJQ2Jf3!+\L$!#6X;>RQ!#3^1Z!#3^+>UQ>VO3Q!~_'!~0'!}\'>eO4!+ZW%cf3p+02oO2S>lO2p+035!'\7'1cf2p+02nO2Q29Q21Q2;Q2?!sW%!s3$1zQ2;f0Q2!-Bq&!wo$nQ2?Q>lO1g02Vm!t0+O6Q2@eQ2@!sp$5Q2Cp+030!-R9%zQ25f0Q2!+Z/&3!sp&CQ1cf4!sP%2!sy$XX!s6,6Q2DeQ2D!-DT13!uA%8!sr&!-Oh/Q!-Oc$3!sG$f2f1O5Q2Gg02ZA!#cmGf1f0Q2HfNQ2Jf7O3S>m!#JG$p+01^!wL$f7Q2h!'>,+N!+GN0f0Q=Z!'>e'LQ2sQ>m!sI$g02[jS>nfNQ3SQ23Q3Q!-Ub$>og02]V!s6%!tF%4Q2AQ>oO1O3S>pQ2MQ2>O4O!'?L,N!'KJ0f0Q37!tE+K!tE&!sI$!t@$>pQ3s!sk7t!sk1>@!sk+J!sk't!sk/t!sk0f7!sc-f!wX'=!#g3$f7O2!uv'J!uv$^6!sl%2Jf7Q2:Q4pg02_aO2Q2:Q2;g02`A!s_&O2O6!ty2w!ty2C!ty+G!ty'w!ty/w!uf7y!sk2!,FY&=fA!sk'y!sk/y!sk7~!'C9$>!sX'~!sX/~!sX640!sX%=!sX&!s6$!sX'40!sX7!'DE%<!sX'1!sX/1!sX72!sX%;!sX'2!sX/2!sX73!sX%:!sX'3!sX/3!sX74!sX%9!sX'4!sX/4!sX'1?Q!'b-$>9Q!#PL/P!#Jo+?!|c&d!#51$!#H?,6!+/1$>q!#HW-=g!#:G9!#FC'c!#:8/1O1O2S>r!t?,C!#Xj19!#Kd6:!#Kd%!s;0;Q3}!s;'=pQ=qQ=rQ=sQ=tQ=u!#J2@!#dC+!#\m'!#c{4x!#If?!s/%}!#Io;!$<@%2HfaQ2JfJO3fBO3g02`c!#5I<!-Qh@!#5b$Q1y!#cL$!#5X'2!#\S$fKQ2h!#];%!#X{73r!#]12tO2!#V:-!#Wp$!wE54!wE75!wE->1Q>2Q>3Q>4Q>5Q!#[j:!wE4!#NHSi!w/;fP!#\_%bL!v}eSfR!#\x&p+02!,tl$fY!#\zK!vF,49!,#^$3!}&3!sJ/?!s4/>q!,\n$!w-+7!#tz$>sg02d5S>t!'s7'!sg+BQ5K!s4,E!|K5{O2S>u!|N5!xD'S>v!s>,<!xG,S>w!s>,=!#b\-x!s>,>!#b\-y!s>,?!#b\-z!s>,@!#b\-{!s>,A!#b\-|!s>,B!#b\-}!ypJ!#o='!~@?!z3-!'n>0!yp0QfC!yp$ea!ypehfgfD!yp,U!yp%nQ2h!#h0L!v7%!#cz8!#JA,!,8e6S>~!zY-!#P}52SO1S?0!#MD'!zt3!#PC=!s2+!#Or&!-W2&!s$,S?!t\1?2!{k0!uE7!sX1!z}/6!,f',!s;+7!#4m%!sq$7UO2S?3!sF/8!#4x69!#4x,!s;+:!#]_6;!#]_6<!#]_6=!#]_6>!#]_6?!#]_J!#:SG!'vV-!s/%!#64?Uf@!{B$gJ!{BezfyfA!{B,g!{B$p+01AQ2h!{?l!#R`-7!yq/!,K20!#l3/5I!{15!#60-?Q!#6T5>q!s<8s!s`0BQ!yv$4F!sE'u!s7%>vQ>wQ>xQ>yQ>zQ>{Q>|Q!#4kK!#4bI!xF5!xD+CO3p+04Vp+01VfD!#afB!s%?!#RU33!-74$S?5O2S?6!#R[FM!,F\9<Q1<Q!+%-0O2S?7O3!,Bb$O3!,B}$O3!,C>$O3!,CW$O3Q5C!s-&R!,G`A!y/42S?8O3Q5TQ5L!#_Z77\O1S?9!sS':!#Ze&!x|,2S?;!#`=;N!t8/<!sc'~O2S?=!s[2>F!sL%>!sL&?!s4$?!#`dB!w]$e!#]0<dO1S?@!uk/S?A!#[Z$!y#$!#^G:!|g+>!vQ0!sf$B!u?'CO2S?CO3Q>r!s9'rO2S?D!#]K=>DO1S?!#nS0?FQ>`!#_F:!sR3G!sR<3Q!u`3!#`F?!v?$!+-U&S?I!s,%J!sb'K!vD%g02i3S?Lg02jUS?M!#W3&3<O2!sO%N!t06<Q?I!tW/!#iQ$3Q?LQ!si,53!si'P!si0<Q!tT,QQ!#a\/GO2Q>aO3S?R!#dv;!#bf/S?!}g&g02l5!-k@'O2S?T!xh?!#=b65!#g'21!t81UQ>bO3S?VO4S?Wp+01Ug02mY!#n9<!#4B&?W!#A&8!#5x-4!'Mt0|f!$QU0}!s62~!s6140!s621!s622!s623!s624f1!%}%6!#=R'Gf!#={&f0Q84Q!%gU'3Q!sK,If!#>r&!#7E%<f3f0O6i2O4H14!$eX$Of0O1Q8!%}7$IQ8J!sf/4!t3-M!t3'}!t30K!t33=f5f0O!t'0!%cJ$eQ8!$?a,Kf6!t'-i!t''~!t'0M!t'3>f7!t'3!%IV$0Q9!$,n,Mf8!t',9!v='40!t'0O!t'3?f9!t'29!v5$9HQ9I!s^/:!t'-L!t''1!t'0Q!t'3@f;!t'3M!t'$aQ9!$D/,Qf<!t'-e!t''2!t'0S!t'3Af=!t'3f!t'$yQ9!#Lo,Sf>!t'-}!t''3!t'0U!t'3Bf?!t'3!%9&$BQ6!$1:,Uf@!t',:E!$zE+!t'/W!t'3CfA!t'264!s}0WfB!s}+n!$ph&!$p~?0!$qF~!$qF~!$qFS!vb%Q4V!,NA%2!#m|$;Q1EQ!,[s%f1O!,JL,1g02oGS?X!#5{<f0O5S?Y!#E@%!#CGq!+xm$O2S?Z!#CDH!#BpR!#B?/?:Q?;O3Q?<Q?=O3Q?>Q!#@qK!#@E-XO2O3Q?BQ!#?d&?DO3Q!#?,&!#>a&!#>=&?KQ?NO3Q?OQ?PO3Q?QQ?RO3Q?SQ?TO3Q!#:W%O4!vy-f1g030oS?[!#{y4!tP%4O!,Qp%i2P3s1v!xi$PO2i2Q1J!s3$QQ!xE?Q?5O5S?\!yC$!y:2!s_A!x$%!-Uf$S?]O5S?^!yj-Q?^Q!yEu?]O2S?_!y;~!y;sW!y;~!y;%!w0$!y7:W!y7,!y0%Q?5g032[S?`!xU,\O2S?a!x%-\Q?\O3S?b!s7'W!t>0\!t><V!t>%S?cO2g0336Q!/<#+O1Q4pQ4p!tF+!viD!s%84p!,`4'!s%t2e!yF'S?d!yI'S?e!yL'S?f!yO'S?g!,lK$O3S?hQ!,ns&g033l!uU$!#Ed$iO3S?j!yt$;O3S?k!yw$UO3S?lg035XS?!-v:'5hO3S?n!#O+231!#Nz&o!t2+7Fg038J!wF'!wQ$!-;-%3!tG%pO3S?!$^@3=Y!sr'r!sr+9B!#PU-sO3S?t!#PX8?!$6&&!sh$u!#7i&!#I4'u!sA'vO3S?w!sk3>X!sF'x!sa3=x!sA'yO3S?z!tN9!#I}$3!#TM3{!su&=kO2S?|O3S?}!sh=3!sh+S?~!sk+@0!sk'aO2S@1O3S@!/5w4^!sT'3!sT'jO2S@4O3S@!$9]@J!u'2@6!y]%@7!s]03L!sD%!zD&@9!s{@N!s{3:!vw02T!s<%;O3S@<!sp?5Z!sp3=!y6+:9!y6-@>O3S@!,yT43Q!,r8%!sc$@Q!sN%A!{246!sI'B!t-,n!t-/CO3S@D!t-4s!s^'EQ!sI%F!t%4D!sI'G!vZ&H!sI3!x]$!sI$!}d,;c!#4x,!sC%JO3S@K!sc3=!z|'@L!sc+=N!#5X/!sE%MO3S@N!tm4K!se'O!wj0=!#A/$@PO3S@Q!vv6?9!vv,!#\I0!,}d%@SO3S@TQ@N!#G-'20101Q>MQ>NO3Q>OQ>QO3Q>SQ!#B>~Q5TQ?i!#<%<O2f0!,{-+!#7CT@T!uH'S@U!uK'S@V!uN$_O3S@W!uQ'S@X!uT'S@Y!uW'S@Z!uZ'S@[!u]'S@\!#8C'@]!#8C'@^!#8C'@_!#8C'@`!ul'S@a!uo'S@b!ur'S@c!uu'S@d!ux1!ur+!s?'!s7,!s[&!s7,!sw&!s7,!t;&!s7,!tW&!s7,_!-#A1!u7'!s7,]!-#A0Q!uo'!s7,!v3&!s7,!vO&!s7,!vk&!s7,!w/&!s7,!wK&!s7,!wg&!s7,!x'&!s7,!xG&!s7,QQ@RQ@!-&8+@NQ@OQ@P!s7,KQ@LQ@M!s7,HQ@IQ@J!s7,FQ!~g$!s7,DQ@EQ@C!s7,AQ@B!s70?Q@@Q@>!s7,<Q@=!s709Q@:Q@!wo-7Q@!va15Q@6!s702Q@3Q@4!s7+?}Q@0Q@1!s7,zQ?{Q?|!s7,wQ?xQ?y!s7,tQ?uQ?v!s7,qQ?rQ?s!s7,nQ?oQ?p!s7,lQ!#??-!s>,!#?g%!s7,!#@'%!s7,hQ5I!z:/!#@w&!s7,f!z%2!#AW&!s7,d!z%2!#B7&!--B5!s$GS@e!sKE!s$%!tA+!#3hVN!#3h+f!#3h+g!#3h+h!#3h+i!#3h+j!#3h+k!#3h+l!#3h+m!#3h+n!#3h+o!#3h+p!#3h+q!#3h+r!#3h+s!#3h+t!#3h+u!#3h:u!#3h2t!#3h2s!#3h2r!#3h2q!#3h2p!#3h2o!#3h2n!#3h2m!#3h2l!#3h2k!#3h2j!#3h2i!#3h2h!#3h2g!#3h2f!#3h2!xG&Q!y^In0112=01!#<6$pB212=Q?aeQ?`Q?bQ?cQ!/c?$?\O2!s1&!#R>]!s%%!$X&>Q!$W}/Q2eO3O5!#=u76!#=u~!#=u@Q?VO4O2Q?ceO4!s$&DO5p+01P!,|%%D!$M^&!/Eq$Q?W!,|y$1ei2R2G!%UX$Ri2S3M!,xN%Si2T3M!,xa%Ti2U3M25!s3$Ui2V3M24!s3$Vi2W3M2!#as$Wi2X3M2!#RO$Xi2Y3M2!-[r$Yi2Z3M2!#^d$Zi2[3M1!tC%[i2\3M18!s3$\i2]3M1!sg%]i2^3M1!sg%^i2_3M1!sg%_i2`2M!sf%`i2a2M!se%ai2b2M!tg%bi2c2M!tf%ci2d2M!s|%di2e2M!s{%ei2f5regs!sq%fOT!/gh$!s+~!s+$i2g!tE$!u+%gOW!t?~!t?$!s+;i2h!tW$!xa%hOP!t,si!t,$!y[%i!t,s!s+Gi2j!tQ$!zy%jOKi2k3HG'pB212ki2l3RZ!s3%li2m6Hlazy!s6%mi2n3Hh!s3%ni2o6model!s6%oQ>kf!-jC&Ni2p4Htid!t2$p!s+$2O@!$-x$!}6%FQ>JQ>f!}''!ul~!ul$!s+Gi2q!v8$!|=%qOJ!t,sr6!t,$c!t-$rOR!t-q!s+Si2s!t^%!-ui$sOS!t@~!t@$!s+Gi2t!td%a!td$tOOi2u3Z2!$]7$ui2v3Z2!y|%vi2w3Z25!s3$wi2x3Z2!-uh$xi2y3Z23!s3$yi2z3Z2!,3,$zi2{3Z2!#<7${i2|3Z2!-q8$|i2}3Z1!%g,$}i2~2Cz!s2$~i302C8pB213!sQ$30i312C!t+$3!sp$31i322G3pB0132i333C!#7f$33i343C!#7L$34i352C2!s2$5i362C1!s2$6i37!z8$!sg%7OFi382B!t/%!tG%8i393B1!tN%!tr$39i3:2B!s2%:!s+%i3;2B!sW%;!s+%i3<2B!uq$3<!s+%Q5ig03?9!#>b'!-f{&Q5!$[%$0Q!-M|-1p!-MoD1p!-K7$@v!-LTt4kQ!-L6Zf0!-L-2Q!-L#5ZQ3F!t{&4sQ!-qF%p+01A!,9P0!sJ'yQ!-n1%p+01@!,9t13S@w!-I`$@v!vR$S@xeQ@xeQ5aQ!-L`'3@d!wD$!-L`,g03BFS@yQ55Q@y!-JI,cf0O1O!-L],8!wG,5eQ!-J}$!tC$5geQ7RQ1BQ5hO2S@zg03BeQ55O1!-KC/cQ@z!sy+S@{eQ@{eO8!#{#%Gf9f1f5O7O9i3=2G!zl%=!sB$d!+wV$n21!#Z{$1012!#[+%!sF$!#>s$G!sL+1!sL>H!sL%i3>1x!#y6'!sQ$13>!sQ+i3?!|#$!tT%?!t$'!sU7212Ji3@3A1'!{O$@O9i3A2Az!sa$Ai3B3A!}K&B!tpCi3C3A!#BS$3C!sSED3A!#Bs$3D!tp7!sS1E3A!~m&E!t$EF2A!vM$3F!t#EG2A!uU%G!sREH2A4!sR$H!sREI2A!#4F$I!t~EJ2A!vT%J!sREK2A!vS%K!sREL2R!sR%L!sREM!yH$!sU%M!yHC!$nn3N!/fu,!09+&eQ2Pg03DL!#M$0!09x/!$I?/4HlauO8O6Q2Q!#AK'9Q28g03F1Q1WQ26Q!0@,@O6i3N2HG!{2$Ni3O2RZ!s2$Oi3P3Ht!#8X$Pi3Q5Hlazy!s5$Qi3R2Hh!s2$Ri3S5model!s5$SQ1g!0KV$@|g03GV!00=$Q1T!0/{$!s-%!0Mx&O6!v7,!0A^,Q@|!0KQA!0KL$e!sd%g03IE!ud3!se1!$'V$!sg'9!sc$i3T3Hsp!u,$Ti3U4Ha!#E;$3Ui3V4Hhi!s4%Vi3W4Hlo!s4%Wi3X2HK!xe$Xi3Y1!s1%Yi3Z3lim!s3$Zo").
Qed.

End Assembly.

(* a worker port727 (): the launch facts are the ruled VLAUNCH + LOK (a worker); the model after the
   vDSO install is Run.init_config's own (with_vdso over init_model). No ProcInput destructuring is needed: the
   Section is over inp. *)
Theorem ref_startup : forall sp brk mbase draw lim inp K,
  valid_sp sp -> valid_brk rsegs brk -> valid_argv (in_argv inp) -> valid_envp (in_envp inp) ->
  valid_launch inp -> entry_launch_ok_va Sv48 (mkEntry sp brk mbase draw) inp ->
  (forall tid regs mem,
     (0 < bv_unsigned tid < 2^22)%Z ->
     main_entry sp inp mbase draw tid regs mem ->
     realizes (run_segments rsegs inp sp mbase) (mkCfg (mkst regs (0x148cc : word) mem (seg_rom (run_segments rsegs inp sp mbase)))
                           (with_tid tid (with_vdso (vdso_run_init (ed_vdso draw))
                              (init_model (segments_reserved rsegs) brk mbase sp lim inp)))) K) ->
  realizes (run_segments rsegs inp sp mbase) (init_config (run_segments rsegs inp sp mbase) rpc rph sp brk mbase draw lim inp) K.
Proof.
  intros sp brk mbase draw lim inp K Hsp Hbrk Hva Hve Hvl Hlau HK.
  apply ref_startup_sec; assumption.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Consumers.
  Variable sp0 : word.
  Variable inp : ProcInput.
  Variable mbase : word.
#[local] Instance RC_a1_2 : RunCtx := mkRunCtx inp sp0 mbase.  (* a worker (A1) tool *)
  Variable rdraw : EntryDraw.   (* [comment removed for export] *)
  Variable tid : word.
  Variable regs : bvmap 5 word.
  Variable mem : word -> option byte.
  Hypothesis ME : main_entry sp0 inp mbase rdraw tid regs mem.

  (* [comment removed for export] *)
  Lemma main_entry_rdn_above : forall segs (a : word) n,
    (bv_unsigned sp0 <= bv_unsigned a)%Z ->
    (bv_unsigned a + Z.of_nat n <= 2^64)%Z ->
    rdn segs mem a n = rdn segs (wrap_mem inp mbase RPH ENT sp0 rdraw) a n.
  Proof.
    intros segs a n Ha Hn. destruct (me_mem _ _ _ _ _ _ _ ME) as (J & s1v & HJ & _ & ->).
    apply rdn_cmem_above; assumption.
  Qed.

  (* [comment removed for export] *)

  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* a worker port727 (): the ruled stack figure: every admissible launch maps [sp0 - 6144513, sp0)
     (MemSplit.wok_lo = sp0 + stack_window_reach - stack_max_size), not the whole 8 MiB below sp0. *)
  Lemma main_entry_store_ok_win : forall segs (a : word) n,
    (bv_unsigned sp0 - 6144513 <= bv_unsigned a)%Z ->
    (bv_unsigned a + Z.of_nat n <= bv_unsigned sp0)%Z ->
    store_ok segs mem a n = true.
  Proof.
    intros segs a n Hlo Hhi. destruct (me_mem _ _ _ _ _ _ _ ME) as (J & s1v & HJ & _ & ->).
    apply store_ok_cmem_win; [exact HJ | unfold wok_lo, stack_window_reach; rewrite stack_max_size_val; lia | lia].
  Qed.

  (* [comment removed for export] *)
  Lemma main_entry_mem_data : forall (a : word),
    (bv_unsigned a < bv_unsigned sp0 - stack_max_size)%Z ->
    mem a = D_main sp0 inp rdraw tid a.
  Proof.
    intros a Ha. destruct (me_mem _ _ _ _ _ _ _ ME) as (J & s1v & HJ & _ & ->).
    apply cmem_at_data. unfold win_lo. exact Ha.
  Qed.

  Lemma main_entry_rdn_data : forall segs (a : word) n,
    (bv_unsigned a + Z.of_nat n <= bv_unsigned sp0 - stack_max_size)%Z ->
    rdn segs mem a n = rdn segs (D_main sp0 inp rdraw tid) a n.
  Proof.
    intros segs a n Ha. destruct (me_mem _ _ _ _ _ _ _ ME) as (J & s1v & HJ & _ & ->).
    apply rdn_cmem_data. unfold win_lo. exact Ha.
  Qed.
End Consumers.
