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
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import ModelAmb.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs Vdso State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import TgtO_zlib_uncompress_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import ShapeAlg Nodes RefNodes FileSim StartupTac ArgvEnv RefLayout MemSplit StoreOk. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require Import U9Img U9StartupDefs U9Startup1 U9Memset U9Startup2 U9Startup3 U9Startup4 U9_code_14730_15000 U9_code_19000_1a000 U9_code_1a000_1b000.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import LiaFast.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_U9Startup () := KReplay.lz_vm "#$mUI47Corelib7Numbers7BinNums1Z00C89OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only8ShapeAlg4TSetI45stdpp9bitvector;definitions2bv00K!to=N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!vx,4Init9Datatypes6option00!sH25Logic3and00C56Stdlib6ZArith6BinInt1Z2lt!v0>Z01C!vq@;bv_unsigned!t2<3pow!t3@2I9!y-s4UnpW9U9Startup:main_entry00I!zD}8realizes00!xo;?!s<23Run<run_segmentsC:!tms5WorldQTgtO_!sk9_!sg$1M?loaded!tZ,!vIt6RunCtx6rc_inp!ubu!xg28Assembly7RC_a1_1!uH|5rc_sp!t,~c_mbK!ykN6config0!uiv8PropExec4mkst!t-~3fx0K!#7{C1K!#5P64True!#4oB4BvWf!u7~7seg_rom!~lK5State8with_tid!s]Q9!s]$vdso!s^K4Vdso=vdso_run_init!saK;StackLayout7ed!tEP!t}%:init_model!#6'NA!#4K&_reserved!#3L~!#3L03Hlo!#<:=e!tX~!tX4hi!t<~!t<4al!#?E72eq!#?D=6modulo!|n~9u64_rangeC!tm78eq_ind_r!#At;4list!#Ar3!sF-prod!#=dPB!{>%achine_state!#=j~!#=jB7!t]$pc!tR~!tRD5phdrsI!~}P5Model!#I$-!z62!#8E2!#G942!#6uQm_haltedK!yDA1!#7=Qm_vm_lazy!s^Q5m_tid!vSK>Riscv!sE+=!z>000C!#H1~rtup6bwd_rz!~Ju:!t/&Tac3bwd!#3S}6regupd!#NyH;bvmap_empty!#?J@7Z_to_bv!#5};4of_N!uN~8wrap_memC3!tv%7tactics<f_equal_help!#Ti=N00!uYA5bv_eq!#7%76!#7%$!uUvMemSplit4cmem!t-~:stack_zero!#8UN?!s]%window_l!#ASQ9in_kernel!}pz:!}p+16p1_run!#?5~!#?52J!#WT82ex!#TNv6CatSim6msteps!#5c{!vq-!#P}'!t8~!t8%9regs!#I0$!t:~!t:%2J!#P[~4getr!#\4<sub!tKu7CatExec<cat_argv_ptr!#LqV6ed_top!~CQ7in!tC$!s\Uenvp!#3WTexecfn!#@l;3nat!#V,v7ArgvEnv8envp!w#%!xS&5Lists4List2In!#BUA2!#ge}9rz_!~|%!|Tz8U9Memset=m!s,$304_run!w3vSeqExec6v_jalr!t/u5Hoare6ret_ok!#>1;sym!~%34Zdiv1Z>mod_mod_divide!#IU9x01!~i=mul!yY+!t'/BZminus!t+$idemp_l!w#wtepTac6u_Z2bvI!#\j<0I!ts'9micromega:ZM!s1';!u0%!tc$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#S2<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA!t[F4!v|<8B!uJ&C!yM@CZ!sT$Checker_sou!wY?boo!#SJ4!sF31!t@A=!t@0C!zI<4find!w2I5!vGE7!~^=add!sfE3!#J1}Astore_ok_cmem_wi!#<CA2!#Ke~wfJ_wbytes!#AV|6!t/&!#W3X@word_to_le_!tw{!#?J%5argcN!w5~3wfJ!#9KworeOkB!#PC/reach!#CmP>!sg%max_size!y$}B!t71_val!w<~6wok_!#kB=6of_na!#t9u7Z!w`$s5zeros!#B+z:regs!sJ%!#EV~mset;!#EV$_clob!#T28or!$+z95False!sC/!$--<0!#DH79!sh$_ind!sE83no!#Q|~!#Q|$26p3_run!t7z=!t7+Defs6envp_wC!#8l:6length!#D'?3!sD@!#?YE5!#=&H!#|582o!#A,4!s@,!#X/~!#X/$36tls_c!t7~!t712!t7~!t703!t7~!t704!#7>uRefNodes:rz_set_tid!|^~!|^,5J_aux!t9~!t90lsm!t9~!t9,4pn_w!#4>~!#4>+D_libc!t:zCU9_code_1a000_1b0008TW_1a144!tB~!tB5F!tB~!tB;E!tB&6!#m:ISys6Kernel4Fork@PID_MAX_ENVELOPE!}mv!#u@'v_addi!~w~?!$41&!#|A%!t9~=!t9+lazy!#6T~!#6T-5!#EBuWalkTacAgetr_!#z'$s_miss!#Tn<prod!#f2w!tZ&@!tZ0hit!#VIA2!$&sC!#=`~!#=`$46fin_c6!t7~!t707!#7a~!#7a+argc!#8u{!uK48!t7~!t709!~yvDraw!vR$lw!#QOy!t0'4rnd4!t-~8canary_wK!wUy!$RB8!}Z{!$2M,J_mai!#NC~!#NC,D!t:$!#L373and!$77R7kb_rseq!~U~!~U1v!#DL~!#DL,8aux_base!#{HV?la_sysinfo_ehdr!$/RN;launch_aux!#{SQ8in_hwca!#{TQ6in_u!$M6R6in_g!#LW~!#LW-rnd!xd~!xd/5xfn_w!#`K}?!#gc$!#jJ'!#a^~win_loI!#kT?0!#a]|<!#Zn$_!#ady!u^+9!vj$ini!$Y4~9!$KO$!$ZAw6RunHitE!$T;3_run!#3AO!ts$!$]B$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.

Abbreviation SEGS := TgtO_zlib_uncompress_fuzzer_ubsan.M.loaded_segments.
Abbreviation RPH := TgtO_zlib_uncompress_fuzzer_ubsan.M.phdrs.
(* [comment removed for export] *)
Local Notation rsegs := TgtO_zlib_uncompress_fuzzer_ubsan.M.loaded_segments (only parsing).
Local Notation rpc := TgtO_zlib_uncompress_fuzzer_ubsan.M.init_pc (only parsing).
Local Notation rph := TgtO_zlib_uncompress_fuzzer_ubsan.M.phdrs (only parsing).
(* a worker port727 (): the entry pc as the launch block sees it (Run.init_machine_state's [entry]). *)
Local Notation ENT := (Z_to_bv 64 (Z.of_N TgtO_zlib_uncompress_fuzzer_ubsan.M.init_pc)) (only parsing).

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
              (Z_to_bv 64 0x19ce4) (pn_w inp rdraw) s1v (Z_to_bv 64 0x944d8)
              (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) in
  wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes J6
    (Z_to_bv 64 (bv_unsigned sp0 - 424)) (word_to_le_bytes 8 (Z_to_bv 64 0x19cec)))   (* [comment removed for export] *)
    (Z_to_bv 64 (bv_unsigned sp0 - 8)) (word_to_le_bytes 8 (Z_to_bv 64 0)))           (* [comment removed for export] *)
    (Z_to_bv 64 (bv_unsigned sp0 - 16)) (word_to_le_bytes 8 (Z_to_bv 64 0)))          (* [comment removed for export] *)
    (Z_to_bv 64 (bv_unsigned sp0 - 24)) (word_to_le_bytes 8 (Z_to_bv 64 0)))          (* [comment removed for export] *)
    (Z_to_bv 64 (bv_unsigned sp0 - 32)) (word_to_le_bytes 8 (Z_to_bv 64 0)))          (* [comment removed for export] *)
    (Z_to_bv 64 (bv_unsigned sp0 - 40)) (word_to_le_bytes 8 (Z_to_bv 64 0)))          (* [comment removed for export] *)
    (Z_to_bv 64 (bv_unsigned sp0 - 56)) (word_to_le_bytes 8 (Z_to_bv 64 0x19ee0)))    (* [comment removed for export] *)
    (Z_to_bv 64 (bv_unsigned sp0 - 64)) (word_to_le_bytes 8 (argv_w sp0)))             (* [comment removed for export] *)
    (Z_to_bv 64 (bv_unsigned sp0 - 72)) (word_to_le_bytes 8 (argc_w inp)))             (* [comment removed for export] *)
    (Z_to_bv 64 (bv_unsigned sp0 - 88)) (word_to_le_bytes 8 (Z_to_bv 64 0x19e30)))    (* [comment removed for export] *)
    (Z_to_bv 64 (bv_unsigned sp0 - 96)) (word_to_le_bytes 8 (Z_to_bv 64 0x22e38)).    (* [comment removed for export] *)

(* [comment removed for export] *)
Record main_entry (sp0 : word) (inp : ProcInput) (mbase : word) (rdraw : EntryDraw) (tid : word)
       (regs : bvmap 5 word) (mem : word -> option byte) : Prop := {
  me_ra  : getr regs 1 = Z_to_bv 64 0x19ef0;
  me_sp  : getr regs 2 = Z_to_bv 64 (bv_unsigned sp0 - 48);
  me_gp  : getr regs 3 = Z_to_bv 64 0x10800;
  me_tp  : getr regs 4 = Z_to_bv 64 0x74250;
  me_s0  : getr regs 8 = Z_to_bv 64 (bv_unsigned sp0 + 8);
  me_s1  : getr regs 9 = argcN inp;
  me_a0  : getr regs 10 = argcN inp;
  me_a1  : getr regs 11 = Z_to_bv 64 (bv_unsigned sp0 + 8);
  me_a2  : getr regs 12 = Z_to_bv 64 (bv_unsigned sp0 + 16 + 8 * Z.of_nat (length (in_argv inp)));
  me_s2  : getr regs 18 = Z_to_bv 64 0x148f8;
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
       realizes (run_segments rsegs rc_inp rc_sp rc_mb) (mkCfg (mkst regs (0x148f8 : word) mem (seg_rom (run_segments rsegs rc_inp rc_sp rc_mb)))
                             (with_tid tid (with_vdso (vdso_run_init (ed_vdso draw))
                                (init_model (segments_reserved rsegs) brk mbase sp lim inp)))) K) ->
    realizes (run_segments rsegs rc_inp rc_sp rc_mb) (init_config (run_segments rsegs rc_inp rc_sp rc_mb) rpc rph sp brk mbase draw lim inp) K.
  Proof.
    ltac2:(KReplay.run1z (kr_t_U9Startup ()) [] "#0U#p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3g0000S10g000Ng001nS11g002QS12g002oS13Q!s%1g003TS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;g0049Q!sr$4eS1<!si$!sa&=O1S1>Q1;O2S1?Q!sS$5JS1@Q11Q12Q!s}%AO1S1BO1S1CpB1!t}$Dg005lS1Eg006GS1Fg006cS1Gg007AS1HQ1:f2O2S1IO2Q1FQ1Ig007kS1Jg008HS1K!tV/LQ!s6&<Q!tb%MO1S1NO1S1OO2O2O2g008fp,2spp,3inpp,5mbasep,4drawf3f2f1O7g00:TS1Pg00<:S1Qg00=3S1Rg00??S1Sg00@_S1TO1g00BQS1UQ!s3&D0S1V!s3$O4S1Wg00EOS1Xg00FDS1Yg00GdS1Zf3g00ICS1[Q1:!u+'3!u2'!s%/!s>/!s/%!uP$\O1S1]O1!s$%S1^!s1'!s$,S1_g00IfS1`g00JBS1a!t;$_O2dO3Q1;ef2g00JeQ1WO1S1bO5g00LHS1cf4g00M?S1dg00N7g00O2!vA&!t$%eg00OnS1fg00PgS1gQ1RO1p,3brk!vr,2spf6!w/%O6O2S1hO2O2f5O3!xo%!s+%i203mempB1120i214regs!s4$1i223tid!s3$2g00QeS1ig00SSS1j!vU1!s%w<!s%O!zB&kO1S1lO1S1m!wY5!sI%n!s?9!s$MS1oQ!|&$!w%$O2S1p!{A$SoS1qQ1jQ1p!v;~!v;&!s%A9O1S1rO1S1sO1S1t!u/'u!u</v!uK1wO1!s$SS1x!up$U]S1yg00WKS1zQ10g00WeS1{!v$'7O1S1|O2S1}Q1GO3g00XE!v\%1Q1E!vR$GQ1p!#3l%pQ1JQ!#3U%!u@$~O2S20!#3H%YjS21g00ZHS!zT$ZhS23Q1;!#5W$24O1S25Q!{z&Q25Q1PQ1WQ!~d$[HQ!~t$\GS26g00^KS27!#4?%!#49/!|E&7S28Q1dQ1eQ1ff0!|p77!|p,O2f6O3i231lpB0123Q1hg00`MS29g00aCS2:Q1@Q1;O1S2;g00a]S2<!s6&=O2S2>Q1zQ!sA$b?S2?f0O1Q2=O3S2@Q2:Q25g00c6S2AQ!u_%BO2!sX$!s>$VS2Cf1O1Q2BO3S2DQ!su-dNf2!sr&g00eBS2E!v7+f0f4O2f:O3i242st!u3$4Q2Ep-0!~[$4g00fIS2FQ1Wf4f:f3f2O5g00h1Q1Wf0O2S2GQ21Q2EQ1YQ1Zg00iRS2HQ2Hg00k4Q!#:>%Q1[!s1$KQ1\O1S2IQ1`O3S2Jg00kfS2KQ1:Q1GO2S2LO3!sT'L!sL&M!yI%3S2NQ!sQ$g00lLQ26O1O2S2Og00lj!#9P0Q27Q2O!xP&!#6@$6S2PQ1bO5S2QQ!u|16O2f<O3i251m!u{$5g00nNS2RQ1D!uS+Q2NQ!#902!#8|'<!s5-!s;+]O1S2S!|T<2T!uW&UQ2PO4!t4,2O!s7&bQ1bQ!tT%!tW$!#=X%2V!sR-UO3!s`/O3Q2P!s%$R!|'$DQ2V!s]'W!sO+O2S2XQ2XQ2U!t<$:Q1;Q2W!sO%Q2X!}$$nkS2YQ11!zL$11!yy$1EQ1zQ11f2O1f1f0O3!s6$0Q1H!y4$2!s/%1O2O3S2Z!tH'[!sL,2f1!sL%2f0O2!sf&1f3O1!sA$3S2\!s\']Q2Z!sE&4O1!t-$!#:b%g00oIf2!tP%S2^f0n20010!s#$12!s-%0i262b2!x@$6i272b1!s2$7i281n!s1$8S2_Q!u[42]!{e$6!s+$7!s+$8S2`f0Q1:!vP-0!#8]$Q2!#@u$4i291HpB2129O8!sH$DQ2PO2!s3+1b!s3$1z!yj6!x{$Q!#>k$2T!#>k'S2aQ!zv&Q2Q!}{$omS2b!sh0!yW$!sJ&!{?07O2f=O3!{:%Q21Q1Dg010IS2c!|&$Q2Pg011ig013Og014KS2d!#5/%1!#5q1O3O1S2e!y?$<Q1BO1pB0!wm$fO4S2g!uW$!tI&!ti/f0!th$!tZ'i2:1o!t_$:g015C!#DE7!#6m$!#78&Hva!s+$lp,4Hlauf:f9f8Q1bp,2J0g016lS2hO>g018ZS2iQ1?!s%$Eg0194S2jQ1QQ1RQ1Sg01:V!t@6O3S2kO1Q1UQ!s-%V!s-$O4S2l!#50&1<@S2m!#:\&2aQ!vb,!tV$Q!u~%n!wN%!s[$f0!#376!s+23!#3R07O1S2o!#3::O1S2p!y?-p!y?-qQ!xD0=l!u_02J!|8$r!tu&s!tu$O3!~/';g01?QS2t!u&&!#7S$4O1!t;'!s7+!t@$S2uO2!#73$!#A&E!#5j-3!#C=,2vO1S2wO1S2x!s7%y!s,%z!un7{O2S2|!u%-Q!t|/L!tw-L!tr&}!tr'g01A1S2~!#C%9<Q!tX$30O1S3!t<%32O1S33!tJ$2O2S34!tG;K!uG-35!tT,35!tT%36!vHN3Q!xj'S37!u{5O2S38!tW>5O1S39!tR-9!tR$O2Q!#<F$!s]:6O1S3:!s]-:!u1&;O2g01ANg01C5!#KQ'g01D0S3<!#3/&g01Df!s3-E\!s3-FTS3=O5S3>!v_A!u1$?O1S3@!tW-@!tW&A!tW$G3!{4+spO2S3B!sz:2I!sj,2I!sj&C!wN+!xw9<Q1MO1S3D!wG'E!s,%FO2S3GO2S3H!u9>!sa$!tE-3I!wAG!{c$3J!s]-J!s]+!yI8<Q!vC%K!ts'L!s,%MO2S3N!tn>3!s_&OO1S3P!t?-P!t?2_O2S3QO3Q11Q1>O1S3Rg01HVS3SQ3Rf0g01HmS3TQ3R!t,-=O1S3U!s}-U!#4H$!sN23KO1S3V!sN-V!wd&W!sQ31]O1S3X!sQ-X!sQ&Y!sQ4<!#E-$3ZO1S3[!sY-[!sY&\!sY1O!#33,O!sI&]!tz4DO1S3^!st-^!sQ&_!tO43!x8&`O1S3a!sY-a!sY&b!sY32xO1S3c!sQ-c!sQ&d!tW4!xP$e!sQ-e!sQ&f!v$6!#4t$gO1S3h!sY-h!sY&iQ2AQ3RO1S3jO3!s$5S3kO3S3l!y\,!#C7$2LO3S3m!#V;&;1rpB112;!#[$$!s$3i2<5regs'pB012<O2Q!#=,,Q2jQ!#<F&Q!#<A,UQ!#<+%S3n!#</12p!#GQ$3oQ!#:Y4Q!#:T7O3S3pO2S3qQ!#9+52!|?$rQ34O3S3s!sr835!sm&tO2Q!#6v;39!sL&u!~J?3:!sL&vO2Q!#5b;3@!sL&wO2Q!#5452JO2Q!#45;3!#Mm%3x!tX@J!sL&yO2Q!#39;3P!sL&zO2Q!~m$3RQ!~`&!z30!~S$O3S3{!s=1V!s=&|!s=1X!s=&}!s=1[!s=&~!}^5O3S4!tA2^!s=&1!s=1a!s=&2!s=1c!s=&!#4;0!|^$O3S44!s=1h!s=&5Q!|-5S46!s/'7Q!{r'!{m?S48!{g%!#G@3!{\0g!{\%49f8O2f>O3f0Q1?Q48!|;,!{x+1Q!{j<1Q3pO2!{T51!{T%4:!{T%4;!s\3!{F'S4<!sA3!{;81Q!{,91Q!zw91!zw:1Q!zi91Q!z[91Q!zM047!sA,3!#4S'!w\C!wQ,49f<O2fB!w6$!w,23!w,=4!w,:4!w,$Q!#DX34Q!#3G84!v|:4!v|$S4=!w#54!w#$S4>!w&54!w&:4!w&:4!w&$S4?!w,54!w,=6!w,N!sx-5!vQ:5!vQ:5!vQ:5!vQ:5!zO:5!vN&@!vN55!vN$S4A!vQ55!vQ:5!zU:5!vN=7!vNJ!zS0@O2fF!~c%!sn+!v_:8!v_:8!v_:8!v_:8!v_,S4B!sA3!~388!z/:8!v\:8!z/&C!v_58!v_$S4D!vb8:!vbL!sy-9!v7:9!v7:9!v7:9!}C&E!ys59!v7:9!v7:9!v7:9!ym:9!v4&F!v4$S4G!v73;f1O2S4H!sy$S4I!v=?!yw0DO2fJ!yw1;!vN:<!vN:<!vN:<!}@:<!vK:<!vK:<!vK:<!vK:<!vK&J!yY8>!yYH!sw0=!uo:=!uo:=!uo:=!uo:=!uo:=!uo:=!uo:=!#4'<?!ulF!y-0HO2fN!y-1?!u}:@!u}:@!u}:@!u}:@!u}:@!u}:@!u}:@!u}=B!u}H!sr-A!uR:A!#5{-K!sA3!uU8A!uU:A!uU:A!uU:A!uU=C!uUD!xR0LO2fR!xR1C!uf:D!x::D!#<D%L!uf5D!uf:D!uf:D!uf:D!uf=F!ufF!sp-E!u;:E!wx:E!u8,S4M!sY3!u;8E!u;:E!u;=G!u;B!wy0PO2fV!wy1G!uL:H!wa&N!uO5H!wa:H!uL:H!uL:H!uL=J!uLD!sn-I!wG:I!tv:I!tv:I!tv:I!tv=K!tv@!wB0TO2fZ!wB1K!u/:L!u/:L!u/:L!u/:L!u/=N!u/B!sl-M!t\:M!t\:M!t\:M!t\=O!t\>!vc0XO2f^!vc1O!tm:P!tm:P!tm:P!tm=R!tm@!sj-Q!tB:Q!tB:Q!tB=S!tB<!v/0\O2fb!v/1S!tS:T!tS:T!tS=V!tS>!sh-U!t$:U!t$=W!t$:!uS0`O2ff!uS1W!t9:X!t9=Z!t9<!sf-Y!sf=[!sf8!tw0dO2fj!tw1[!sw=^!sw8g01IMS4OQ1WQ49!#V;%]!#V;,fgfmfffefYQ21!sq$|Q1;!s}%f!#ce'{!#\d%PO3i2=1bpB012=Q2_Q!$#]'|Q4P!$#]/4PO2S4QO2O4!$#[$Q2tf]Q3pO2fUO6!u0,]Q2uO2!t9/Q1!#y5${!#kk$1;eO3g01K2Q1Tf^!u1%Q3HQ4Pf0!tS-g01L`Q4P!$0y$4R!t`,2{O2!t?$!tk+RO2Q4QO3d!tl'g01NAQ4PO1ef>f:f6!v-$0Q3G!s\$!sb%{f0Q3:O2Q1GO3i2>1z!v$$>S4SQ2b!sI%Q2~Q!$8r$3:O2S4TQ3FO2!s]&!sp&f0!sh$!sc'Ug01O`Q10Q4TQ1G!sq,1}!s^%4U!t\&1GQ4S!w,'!u\$VQ1}fjO6Q4Tg01P<Q1pQ1|Q3:g01PbS4W!sQ$!u8+|g01Q<S4X!u@&!tS'Q1L!s}&4XQ1L!sB%2O4O4O6O4!sd'GQ4TO3!tn'!v80Q2~f0!ua$S4Y!vC,!t+&4VQ4Tf0O6!xy&1{Q3G!sL$g01QY!vL$FQ3:O3O6!wi&3HO2S4Zg01RAS4[Q3Gp,2J0!$%J'1Q1CQ1`i2?2J0!s}$?S4\g01SbS4]Q10Q2Ag01T>S4^O1Q22Q4^O1g01TjS4_Q10f1O2S4`g01UHS4aQ10!sE$UfS4bg01VJS4c!s;'W5S4dg01WTS4eQ4eg01X4S4fg01XTS4gQ!sQ&Q4dQ!sG$Q!sB$Y8S4hQ10g01YcS4i!vI$o!uk$ZFS4jg01ZmS4k!s>$4O2S4lO4g01[PS4mO7Q2<Q4eO1Q!t/9Q!t&$Q!s}&GO2Q!sx$\0S4n!s?$l!sB&3FO2O3S4oO4Q4mO7O8g01\S!sz,fO2S4pg01]5f0f2Q2:g01]gS4qg01^GS4r!|N%!s6%gf0f2O2Q4rO3dg01_S!tO%f1O3O4S4si2@4__ff!w\$@i2A8__varmap!s8$Ai2B5__wit!s5$Bi2C4__x!$4l$CS4t!su$jQ1of0O2!$A}%2~f1!yu&uO2!#5:,CS4vf0Q1pfnO2i2D7__arith!t&$Di2E;liafast_de!tN%EQ4\Q!y9'Q!y4/Q4`Q!xx&Q4b!w:9!wQ@lQ4j!wW'xO2!w6&S4w!x9Jog01`2S4xg01`Y!xL-LO2Q1:O3S4y!x3+Q4pQ4s!w'%!vw%!vn%!vf'!}P%jf!tZ%S4{Q1FQ4uQ20!v_3|!v_%mO2S4}!vW%!vH%O3S4~O!#5b1Fg01a<S50f0Q3MO2!sw&!~G%!vx^!vCIg01aYS5!t_$4o!{H'M!{H$52Q4xQ!vAL!si$!v4$50Q4u!uC/!v<,Q!v01Q4ZQ4~O6g01b<!$4>&Q1WQ2rQ2fQ3Hg01ciS53Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%}3=!$9[&S54!s1,5O1!s$~!s$~!s$~!s$~!s$~!s$~!s$OS56g01dHS5!$Yw$g01enS58Q!s%4!$G|%!$=H,!#HB$S59g01gOS5:Q55Q2LO2S5;O3S5<!$=v0|!sT%=Q!sD%>!sr1a!sD%?!sD&@!$>Z38O1S5A!sL%B!sL&C!sL32S!$DO%5DQ!t^&!$Cq@!$Iq&!$Fi%5EO1S5F!vF4!sy$GO3S5H!$@C53`O1S5I!sN'J!tI050!#Mr'5KO2S5!v?$MO3S5N!$A7<kO1S5OO1S5PO1S5QO1S5R!t,%S!t,%g01hW!$C`&O2S5TO3!sv1~!sV%U!t]&3QO2S5VQ!xX&Q5NQ5SQ5T!s7,HQ5JQ5M!s7,CQ5DQ5G!s7,@Q!wB$!s7,>Q!wy$!s7,<Q!xP$!s7'!yL%59Q5;Q2hO5!s$1g01j7S5W!#?~%rO2eS5X!#PJ&KQ1wO1S5Y!#H-%2~!vk%g01kVO2S5Zf0O2Q4Z!#CT'!#C}/!sW,!$?{&!s%;!$[q4!y3+6O1S5[O1S5\!y7%]O1!s$?S5^O2Q5YO2S5_f!#E>Q!#H9?nQ10Q!#Du%!#M?&5^O2O3!s3'!tC$`O3Q4jQ!#MR'!#E$D!vG'f!sv%!sn$Q4YO2!#D~$f0Q1pO1S5a!#E,6Q1jQ5_!wJ$e!sp'Z!si&ZO2eg01mCS5bg01n@S5c!sX$g01o!$6p'!sa%!x$250f0g021OS5dQ5!wK$eO2Q1p!vo'S5f!vre52!vI$l!vIO50Q4YQ3MO2!xL%112CQ!v:1S5g!v=00Q4ZQ!u6+S5heQ!s&&O:O>!$Bi+2i!$b8%!$9]$1!$aV%f`Q2q!#^>&!$9m'4PQ1;ef0!$5i1Df0Q58Q2sQ3Hg021o!v\&iO3S5jO3S5kg023OS5lQ!$?%+g0252S5mO3S5!$_p$;S5of`f1O3O2O2i2F4mem!$Dm$F!wJ&!$Du/!u2;a!#`J,!u2-!u-&S5p!u1%5kQ5lQ5ofa!tA'!t91!$=G1f`!#aI-jO2fp!$=<&!tW;c!tW/!tE4c!tE3!sn<d!sn-S5q!s<&2!uJ,!t$2df2!t$/!u?,5qfnO2ft!u/%!t64f!vW54!t3<ff4!t3%!sl3g!sl55Q4Pf1!yM41Q5jO3!sv&gf5O3!#hV-!sa%h!w</rO2fx!$=B&!t?+i!t?57Q4Pf3!t?44!t?/jf8!t?%!sD'5!sD/kf9O3!t[3l!t[/vO2f|!#hJ'Df7!se/nf<O3Q!#g{$!sb%o!x30r!s<&=Q4Pf9!sw%yp+01@fxfwf!$f$%Q5jQ1D!uc0p!uc5>!wj1!u%1?!wA,f{O2p+01BO3i2G2R!#3P$Gi2H4mem!yC%H!t;&!to0!tU$!t+%!te%!$bD+!~W$rQ3HQ5iO3Q2fO4!$g+4!tS%0!tS3!t?$:f1Q2}Q3ReS5s!~z%Q2MQ!~v%tg026^S5uQ1zQ3RQ3xQ2MO3S5v!sP,!$I1$3y!$S930O1S5w!#k\$5x!sE3!#@w$y!sE&z!$SL3lO1S5!#lB%5!$L001|!s=&}Q3jO3S5~O3S60O3S61O3S62O3S63O3S64g0278S65f0Q5vQ!$pY62[Q2]Q2\!#kA'f4f!zT$Hf4f2O!$oU'Q2^f1!$oH6!vd$6!s+$7!s+$8S66!$o75[!x\$!$o7067f0Q1>!vv%f1!#i;+H!s<%O2S68!s4&2MO2S69!#iQ'3I!sP$0p-0f0Q65g027US6:!s6%4]Q65Q65i2I1pn0112I0003!u3$!u8&S6;Q65!sB$>0003001012I!s'$i2J1e!uD$JS6<Q1`Q1Lf0O6!t6%8:Q65f0O2S6=pB2129i2K2H!$q/$K!s8%!sc$K!ux$64Q!yX,y!yX%6>!yX,!ww%?!sz$Q6>Q66Q!v7+y!v78yO2S6@Q!v+/J!v+1Q!v#'!s11!v5$!v,;A!sB2!v''00S6B!vI<!vD'C!vD0Q!v8'!v2;?!v2,5!|d&6D!v2-!{0$E!v2&D!v2/5!yC85!yC$F!v2/5wQ!x&2!tdDE!td-z!td&G!td-!|s$H!td&G!td0z!td8zO2S6I!td0y!wp>;!wI>J!wIDK!ucQH!uc-|!uc&L!#5Y,~O3S6M!uc&L!uc0|!uc8|O2S6N!uc0{!wITM!td-}!td&O!#6m,jO3S6P!td&O!td0}!td8}O2S6Q!td/1|Q!zmSPf0!s5,!#5],211!|Q'!sF01!sF11!sF~!sFQg028YS6RQ5tO1eQ6RQ5oQ5sO1O1e!#|o%;Q2tf>Q5sO2Q2tfp!s0$!v[&!sB$q!$Hx$!$#j&Q!$A{$!#J=$!#<D$=f0Q34fe!$#&-?!$IV+f3Q3;Q3ReS6S!xI&3v!#<b$6T!#6',xQ3vO3S6U!sK,!#:w$V!xn&U!#6'/xQ3v!xn-!#91'3vO2S6W!#91-!zT%3:!xnIS6XQ6V!#7l/!tg%Y!tg-2O3S6Z!tg&Y!#7l1!tg1@Q!t\/!#7a>J!~o<!~lD[!uXQ\Q6Z!#7:/!uX%]!uX-1O3S6^!uX&]!#7:1!uX1F!uX/!#7/'!t\M_Q6^!#72/!t\%`!t\-0O3S6a!t\&`!#721!t\1I!t\0yQ!#6$$!t\KQ6a!#6$/!tY%b!zw-~O3S6c!tY&b!#6$1!tY1N!tY0{!v7RQ6c!#5u/!tY%d!tY,!#5u$e!tY&d!#5u1!tY1Q!tY/1|Q!#?#F!#>G+!#:@5f!zk]g!u|Qe!#75~!#75~!#752Q6RQ6T!#70+6S!#703@Q6S!#70$r!s0$!#70-s!$HS$!#70-B!s9$!#700>f[O6Q4Kf5Q3A!#6v$h!yJ'w!#6v%i!#6v0wO3S6j!sK,!#6v$k!yo&j!#6v2w!#6v7wO2S6l!#I%;!yo,;!s4$!yo<m!yVDn!yV$@!yVKk!#7r0!uc$o!uc-2O3S6p!uc&o!#7r2w!#7r1l!#7r=A!u1Dq!u1Qp!#7K0!u1$r!u1-1O3S6s!u1&r!#7K2w!#7K1l!#7K-!wc:J!wc?!uUDt!uUQs!#8D0!uU$u!uU-0O3S6v!uU&u!#8D2w!#8D1l!#8D/!w0Rv!#8D0!tY$w!|E-~O3S6x!tY&w!#8D2w!#8D1l!#8D/!znRx!#8D0!tY$y!tY,!#8D$z!tY&y!#8D2w!#8D1l!#G0/!v4Rz!#6y~!#6y~!#6y7i!#6y,h!#6y3BQ6h!#6y$t!s0$!#6y-u!$T2$!#6y'4L!#6r0BfY!#F|-C!#5d%{Q3BO3f7Q3C!#7/$|!#LJ&J!#7/%}!#7//2JO3S6~!sK,63O3S70!xZ&~!#7/12J!#7/62JO2S71!#G#42I!xeJ70!#60/!td$72!td-2O3S73!td%72!#601!td1@Q!tY/J!#NJ%!tYM3!#5X/!tY%4!tY-1O3S75!tY&4!#5X1!tY1F!tY/!#E}'!tYM5!#4\/!tY%6!tY-0O3S77!tY&6!#4\1!tY1I!tY0!#U{>m!#73[78!uUQ7!#5X/!uU%9!zn-~O3S7!#^K$Q79!#5X1!uU1N!uU0{!w0T:!#5X/!tY%;!tY,3jO3S7<!tY&;!#5X1!tY1Q!tY/!#Ub'!tYM<!#5X~!#5X~!#5X7}!#5X,|!#5X3DQ6|!#5X$v!s0$!#5X-w!$_#$!#ES-F!s9$!#5_0HfWO6Q4Mf9Q36Q3ReS7=!#:Y&t!#5J$7>!#ES0tO3S7?!sK,!#5J$@!xL&?!#ES2t!#ES7tO2S7A!#5J/!#<d$5!#Q;I7BQ7@!#DW0!tg$C!tg-2O3S7D!tg&C!#DW2t!#5M1A!#5M/q!t\QEQ7D!#D&0!t\$F!t\-1O3S7G!t\&F!#D&2t!#5P1A!#D&EA!#D&>S7H!#3xCI!u[QJQ7G!#D00!u[$K!u[-0O3S7L!u[&K!#D02t!#6R1A!#D05!t\JQ7L!#D00!tY$M!zz-~O3S7N!tY&M!#D02t!#5V1A!#D05!tYLN!#D00!tY$O!tY,!#5V$!#dE%7!#dE2!tY1Q!tY/!#D0+!tYLP!#5V~!#5V~!#5V67>!#5V+7=!#5V3FQ7=!#5V$x!s0$!#5V-!~n$!#5V0H!s9$!#5V08fi!#D7-G!%$]+g0292!%]y/!%at@e!%az/Q1iQ1qp+01A!#}O$HQ2rQ1bQ5Xf8!$cb%;Q3B!to+f0g02:[!t?-O2S7Q!tz'Q2R!y#$;!$;X$O1S7RQ7RQ50!s%$KQ4XQ3:Q5dg02<GS7SQ22Q1BO1Q!%Y>+O2O1S7TO2S7U!$d?&!sf%!$@\%Q7UO2S7V!$cf&;!#yT%7RO2!$4K+!$4N4g02<gQ10Q!$`e$2O2f1g02=EQ10O1O4!$4kI1!s+3!$^~+:O2S7W!w[$=cQ10Q7WQ!$`D%!&+W%2O3S7XO3Q!sM&>F!sq91!#;n$7XO3!$5|Gi2L4__x!$%7$L!uv&!}b%!wB&0!$hb&!wI$f1O2S7Y!v~0f!tE%Q7Y!#}I%12C!s+$Lf0Q7T!$8T%!$[;,8!zP&3BQ7QO3eQ4Nf4O6f2Q1?!sA'q!$D83!%d/-!s%$!%cn+S7Z!$=k,2S7[O3S7\Q4!|,-2!$vq-!s;'3!$oW$!$EK5!$?P1!tQ2!%\9$O!tN,]!s,%^!s,%_O1S7`O!$?R02S7a!$/J$3!%Or23p!s/'w!s/&2J!s8'x!$'l2!$'V'3z!#6y%b!%M|/7c!|d&;S7dfMf4O3f0Q7=!#?4,p!#7k%e!s:-w!s:&f!s:,2J!s:&gQ5uQ7?!s+$C!s+$F!s`-!#;o&hQ65O2S7iO2S7jO2S7kO2S7lO2S7mO2S7nO2S7o!sf$eQ7n!#9#%e!#@H/p!#9#0!#B-%pO2S7p!#92/!%WP&!#Kq;5Q4]!#>z-!#8n&00S7q!#>zCr!#:6Pn!uL$fQ7m!uL&f!uL0w!#;M1l!#Bn/@Q!#@9PQ7m!t=$gQ7l!t=&g!t=/!w~$!t=-71!t=/2I!#<dSl!xn&7!#eZ%7BQ7k!x|&7j!s:&EQ7j!y2&7i!s:&JQ7i!s:$h!wY%f0!s1$!v8-z!x^8zO2S7s!vC0P!u+S65!#>j-S7t!#>mE0!#>,z!#?5~!#?5'o!#?5%7d!#?565!#?5'N!#?53O!#?547!#?577!#?5-6!#?5+f2Q6S!#3h0vO3S7u!#3h0!s:$v!#3h0!s:$wQ5uQ6U!s+$Y!s+$]!#3h0!sL$x!#3h%yO2S7!y:${O2S7|O2S7}O2S7~O2S80!z0$uQ7~!z0&u!#3h2!#t9-7p!#t9/!#3]%!~^&!#rsJ7~!tB$vQ7}!tB&v!~^3!#uU/l!#|s/@!#w0R7}!t=$wQ7|!t=&w!~^3!uY01!t=/2I!#yzR7|!wd&7{!t=%6XQ7{!wr&7!#fy&\Q7z!x$&7y!s:&_Q7y!ty$x!~^,x!~^3!ty0s!v80P!tyT!~D~!~D~!~DN80!~D,!#wX57!#wX'P!#wX3Q!#wX14E!#wQ2?O6Q4BQ!%1r$!%1#%tfTf1O2S81!#ID,!%2$%012=S82!sQ+p+01!%B{$82fYf1f0O2Q81fGf1!#A%%1!#Yl$8!#dw,3{f2O3S8!$?Q-|f2O!sI/}!sI%!#cz,3~!sI140!s621!s622!s623!s624!s625!s6$65O2!s$/S86!s,%7Q65f1!u9,3O3S88Q2b!s6%Q3RQ5nQ65pB1!zg$012;S8!#cH&3{!u~$!uE-xQ3{O3S8:!sH,6!sz$;!|F%8:!#\i2{!#\i7{O2S8<!|Q,!#\i'U!#XVI8=Q8;!tg-y!tg&>!tg-!wS$!$C|%8!$C|2!tg1@Q!t\/!#\i'!t\L@Q8!$BN0!t\%A!t\-1O3S8B!t\&A!#\i2!t\0F!t\/5wQ!#xq%!t\LCQ8B!t\-z!t\&D!t\-0O3S8!$D+%8D!#[j2!t\0I!t\0y!v:RQ8!$Cy-|!tY&F!yx-~O3S8!#_z%8F!#[j2!tY0N!tY0{!yKRQ8!#^x-}!tY&H!tY,3jO3S8I!tY&H!#[j2!tY0Q!tY/!#[j+!tYLI!#[j~!#[j~!#[j2f4f0f2O!$QQ$9!uS$!#5x-3!#5x1!s61~!#4@$J!#5x/3!#5x1!s612!s623!s624!s625!s6$!#5x0S8K!s/'L!t|04O3S8M!u#04!u#2!sI$N!u#04!u#2!s612!s623!s624!s625!s6$!u#3O!s,%!#cG%!u#+5O3S8Q!#7w&|Q!#7b+|!#7b5|O3S8R!sH,!#7b$S!{W&R!#7b2|!#7b7|O2S8T!#7b-!#R=9!s-35Q!#R1+!#jI48U!#B\$!sE;V!sE?!#S0B8W!}T$V!#6@JXQ8!#JG-y!vY&Y!vY-2O3S8!$Ed%8!$Ed3|!#9T1T!#9T5!t\L[Q8!$Dh1!t\$\!t\-1O3S8]!t\&\!#9T2|!#9T1T!#9T-!#U,%!t\L^Q8!#Le,5z!t\&_!t\-0O3S8`!t\&_!#9T2|!#9T1T!#9T5!t\JQ8`!tY-|!tY&a!{j-~O3S8b!tY&a!#9T2|!#9T1!tY-{!{=;m!zG`c!uUQb!uU-}!uU&!$Ed'|!#:P%!$Ed%8!$Ed3|!#:P1T!#:P5!tYL!$DA~!$DA~!$DA3f6f0f4!#:P9}f5!#8?1!s6040!#6q$f!#8?/!sI12!s623!s624!s625!s6$!#8?-S8g!s/'h!tj06O3S8!$Dw-~f6!tm2!sI$j!tm0!sI12!s623!s624!s625!s6$!tm1k!s,%l!#:+/}f7O3S8m!#:+&}!#:+,}!#:+5}O3S8n!sH,!#:+$o!{3&n!#:+2}!#:+7}O2S8p!#Jh/!#WM$X!#4~JqQ8o!tg-y!tg&r!tg-2O3S8!$Cy%8r!#8:2}!#8:1!t\-!$g[H!s1'7q!#;I@t!sB>u!#4AZ!vKQvQ8!$Do-!x4'w!vK-1O3S8!$C<%8w!#:%2}!#:%1p!#LW/!x%RyQ8!$C?-z!t\&z!t\-0O3S8!#[X%8z!#:%2}!#:%1p!#:%/K!t\OQ8{!tY-|!tY&|!{g-~O3S8!#_a%8|!#:%2}!#:%1p!#LW/!v7PQ8!$@q,5}!tY&~!tY,3jO3S9!$@q%8~!#9,2}!#9,1p!#9,-!{72f!yunQ90!#9Z~!#9Z~!#9Z38f0f6!#9Z9~f7!#7[1!s611f7O3S91!#7[/!sI13!s624!s625!s6$!#7[+S9!s/+!#7+-~f8O3S94!t[08!t[2!sI$5!t[0!sI13!s624!s625!s6$!t[/!#]5$97!#96/~f9O3S9!#]5'~!#96,~!#965~O3S9!sH-63O3S9!$Ad%99!#962~!#967~O2S9;!#96/!#VS$[!#43I9<Q9!$Ar,3y!tg&=!tg-2O3S9>!tg&=!#962!tg0@Q!t\/!#JJ'!t\L?Q9!$>&,5!vE'@!t\-1O3S9A!t\&@!#7G2!t\0F!t\/!$:c;8u!#:V>!#3#F!uULBQ9A!uU-z!uU&C!uU-0O3S9!$>p%9C!#8@2!uU0I!uU0y!w3RQ9!$>m-|!tY&E!zq-!s7$F!tY&E!#8@2!tY0N!tY0{!zDRQ9!$$z,5}!tY&G!tY,!#8@$!$|G%9G!#8@2!tY0Q!tY/!#JG+!tYLH!#7k~!#7k~!#7k3:f0f8!#7k840f9!#5~1!s612!#4|$I!#5~/!sI14!s625!s6$!#5~&S9J!s/'K!tF0:O3S9L!tI0:!tI2!sI$M!tI0!sI14!s625!s6$!tI,N!s,%O!#7G-40f;O3S9P!#7G%40!#7G+40!#7G44!}@$Q!sH,!#7G$R!zC&Q!#7G140!#7G640O2S9S!#IW41O!#3:JTQ9R!tg-y!tg&U!tg-2O3S9!${:%9!${:0y!tg2@Q!t\/!$YS&!t\MWQ9!${/,5!vE'X!t\-1O3S9Y!t\&X!#7G1!t\1F!t\/!%0^+!t\LZQ9Y!t\-z!t\&[!t\-!s7$\!t\&[!#6N1!t\1I!t\0!$YY>!#90&t!#90>S9]!#9L^!u|KQ9\!uy-|!uy&^!{@-~O3S9_!uy&^!#7n1!uy1N!uy0{!wWRQ9_!tY-}!tY&`!tY,!#7n$!$}'%9!$}'0}!tY2Q!tY/!%0a+!tYLa!#7n~!#7n~!#7n3<f0f:!#7n91f;!#6;1!s613!#5K$b!#6;/!sI15!s6$!#6;$S9c!#6B&d!t40<O3S9e!t70<!t72!sI$!#\H-4!sI25!s6$!t7'g!s,%h!#7J/1f=O3S9i!#7J&1!#7J,1!#7J51O3S9j!sH,!#7J$!$;I%9!$y}241!#7J71O2S9!$y}E7H!#DWb^!#5/JmQ9!$yz0!u`%n!u`-2O3S9!#\]%9n!#8C21!#8C1l!#Hd5!t\LpQ9o!#8C0!t\$q!t\-!s7$r!t\&q!#8C21!#8C1!$yM/!#l0%!t\LsQ9r!#8C0!tK$t!t\-0O3S9u!t\&t!#8C21!#8C1!$xT6!t\JQ9u!#6{0!tY$v!zq-~O3S9w!tY&v!#6{21!#6{1!$xT/!zD99]!zD~!zD/Q9w!#7t0!uR$x!uR,!#7t$!$9>%9x!#7t21!#7t1!$yM6!tYLy!#7t~!#7t~!#7t3>f0f<!#7t92f=!#6S1!s614!#5u$z!#6S/=!#6S%S9{!#7b&|!sz0>O3S9}!s}0>!s}2!sI$~!s}0>!s}':0!s{$:1!#7P/2f?O3S:2!#7P&2!#7P,2!#7P52O3S:3!sH,63O3S:4!sz%:3!#7P22!#7P7!tV$5!#Gt43a!#3CI:6Q:!%S50!tg%7!tg-!s7$8!tg&7!#6W2!tg0@Q!t\/JQ!%AK%!t\L9Q:8!#6W0!tK$:!t\-1O3S:!$9V%::!#6W2!t\0F!t\/!#h^+!t\L<Q:;!#6W0!t\$=!t\-0O3S:!#[Q%:=!#6W2!t\0I!t\0!#h^'!t\JQ:>!#6W0!tY$?!yx-~O3S:!$rR%:?!#6W2!tY0N!tY0{!v7RQ:@!#5^0!tY$A!tY,3jO3S:!$:{%:A!#5^2!tY0Q!tY/1|Q!%@$%!tYLB!#5^~!#5^~!#5^3@f0f>!#5^93f?!#4O1!s615!#4'$C!#UI+:D!se0@O3S:E!sh0@!sh2!sI$F!#Ee&:G!#54/3fAO3S:H!#54&3!#54,3!#5453O3S:I!sH,!#54$J!y%&I!#5423!#5473O2S:K!#54/!#_,$c!}xKLQ:J!#540!tV$M!tg-!z{$!$tB%:M!#5423!#541K!#De5!t\LOQ:N!#540!t\$P!t\-1O3S:Q!t\&P!#5423!#541K!#54/t!t\QRQ:Q!#540!t\$S!t\-0O3S:T!t\&S!#5423!#541K!#De5!t\JQ:T!#540!tY$U!yx-~O3S:!#Zq%:U!#5423!#541K!#54/!yKPQ:V!#540!tY$W!tY,!#54$X!tY&W!#5423!#541K!#Cl5!tYLX!#54~!#54~!#543Bf0f@!#5494fA!#4:1A!#Rv+:Y!sP0BO3S:Z!sS0B!#Bw'[!#4b/4fCO3S:\!#4b&4!#4b,4!#4b54O3S:]!sH,!#4b$!%Yv%:]!#4b24!#4b74O2S:_!#Bp5e!}NK`Q:^!#4b0!tg$a!tg-2O3S:!$:d%:a!#4b24!#4b1_!#4b/C!t\QcQ:b!#4b0!t\$d!t\-1O3S:!$9k%:d!#4b24!#4b1_!#Bp5!t\LfQ:e!#4b0!t\$g!t\-0O3S:!#Y;%:g!#4b24!#4b1!t\-yQ!%=E$!t\KQ:h!#4b0!tY$i!yx-~O3S:!$n%%:i!#4b24!#4b1_!#Bp5!tYLj!#4b0!tY$k!tY,!#4b$!$7F%:k!#4b24!#4b1_!#4b/!yHPQ:l!#4b~!#4b~!#4b3Df0fB!#4b95fC!#3}'m!s>0DO3S:n!vH$!#4;,5fEO3S:o!#4;&5!#4;,5!#4;55O3S:p!sH,!#4;$q!x0&p!#4;25!#4;7!tl$r!#4;-!$Lh%h!}#KsQ:q!#4;0!tg$t!tg-2O3S:!#\J%:t!#4;25!#4;1r!#Aw5!t\LvQ:u!#4;0!t\$w!t\-1O3S:!$9e%:!$9e2!t\1F!t\/!#_^+!t\LyQ:!$9e0!t\%z!t\-0O3S:!$9e%:!$9e2!t\1I!t\0y!v:RQ:!$9e0!tY%|!yx-~O3S:!$9e%:!$9e2!tY1N!tY0{Q!$Kl%!tYL!$9e0!tY%~!tY,3jO3S;!$9e%:!$9e2!tY1Q!tY/!#Aw+!tYK;!$98~!$98~!$984Ff0fD!#4;/65f0i2M2Hr!s;$M!zT$;!u\?M!u|91!sF31!sF~!sF~!sFd!$t[$3O1eO2O6Q4Hf6!$rc,7cO3S;2Q5uQ84Q!$p[&!$pN2!#6&'pf0!#7{/w!s612J!sF2x!s62y!s615!sF3z!s6$!$aO0O2!$qt2;!sY/p!$i[$;!#a$-w!s:&!$=h,2J!s:&6!ub$:!s+$>!s+$!$6l,3!$m_%;7!#;M$;8O2S;9O2S;:O2S;;O2S;<O2S;=O!vS$;4Q;=!~T%;!%[m/!tf$!~T-7p!$jl/!%$m0!$jqJ;=!tB$5Q;!%WL%;5!tB0w!$l01l!$rR/@Q!$${9B!#=o$!$$p9;>!$[8B;?!u<Q<!u<$6Q;!#cy%;!%]l/!wp$!vX/1!u</!%5L+!t=L;!x`&;!$An%8=Q;!xn';9!s:&@Q;9!x|&;!#g>%8CQ;8!ty$7!#A0';!#gR0!$sO17s!w70P!tyS!%%l~!%%l~!%%lH!$pU5!$nZ$8MQ!$ld&!$lW-!~E3|O3S;@!~E1!s:$A!~E1!s:$B!t#$R!s+$Y!s+$\!~E1!sL$!#b;$S;DO2S;EO2S;FO2S;GO2S;HO2S;I!~E&@Q;!$v3%;@!~E3|!~E2T!~E;!$bfJ;I!tB$AQ;!$@\%;A!~E3|!~E2!$kC,@!$ieQQ;H!t=$BQ;!#dN%;B!}F3|!}F2T!}F6!t=LG!wa&;!$De%8XQ;F!wo&;!$}G&[Q;E!w}&;!$Fh%8^Q;D!ty$C!}F,C!}F3|!}F2T!}F6V!}F~!}F~!}Fs!$gK4!$eb$8iQ!$c~&!$cq-!}F3}O3S;J!}F1!s:$K!}F1!s:$!~G%n!s+$r!s+$w!}F1!sL$M!}F&NO2S;OO2S;PO2S;QO2S;RO2S;S!}F&JQ;!$wz%;J!}F3}!}F2p!}F;!$ZRJ;S!tB$KQ;!$C_%;K!}F3}!}F2!$dO,@!$]qR;R!t=$LQ;!#jS%;L!}F3}!}F2p!}F0!$`cP;Q!wa&;!#7&&qQ;P!wo&;!$GE%8vQ;O!w}&;!#mp%8yQ;N!ty$M!}F,M!}F3}!}F2p!}F0!tyQ!}F~!}F~!}FL!$_74!$]`$94Q!$\6&!$\%-!}F3~O3S;T!}F1!s:$U!}F1!s:$V!t#$9!s+$=!s+$@!}F1!sL$W!}F&XO2S;YO2S;ZO2S;[O2S;\O2S;]!}F&TQ;!$}1%;T!}F3~!}F1!$T$-!}F1!$T,J;]!tB$UQ;!$I&%;U!}F3!$UD/l!$\_/@Q!#F-%!t=L\!t=$VQ;!#kR%;V!}F3!uY01!t=/!#;f+!t=L[!wa&;!%&Y%9<Q;Z!wo&;!$MJ&?Q;Y!w}&;!#qn%9BQ;X!ty$W!}F,W!}F3!ty0s!v80P!tyS!}F~!}F~!}FL!$Xj4!$WM$9LQ!$V5&!$V$-!}F240O3S;!#o]-w!s:&_!}F0!s:%`!t#$Q!s+$!}f$9X!}F0!sL%a!}F&bO2S;cO2S;dO2S;eO2S;fO2S;g!}F&^Q;g!xp&^!}F2!$MX/7p!$MX/!}F0!$M]K;g!tB$_Q;f!tB&_!}F2!$Nt0l!$V^/@!$POR;f!t=$`Q;!#qW%;`!}F2!uY11!t=/2!%72;5Q!%z%+!%-sS;h!u9Qe!x]&;d!y^&TQ;d!xk&;!&O+%9WQ;c!xy&;!#up%9ZQ;b!uu$a!~B,!#v+0!$WX17s!w40PQ!tyR!~B~!~B~!~BL!$S>4!$R3$9eQ!$Q,&!$Px-!~B31O3S;i!~B1!s:$j!~B1!s:$k!t#$!s@$9n!s+$q!~B1!sL$l!~B&mO2S;nO2S;oO2S;pO2S;qO2S;r!~B&iQ;!$Mc%;i!~B31!~B2l!#<b:!$H'J;r!tB$jQ;!#qf%;j!~B31!~B2l!#QJ5!t=L!v8$;kQ;!&Lp%;k!~B31!~B2l!#<b5!t=Lp!wa&;!$S3&mQ;o!wo&;!%oH%9pQ;!w}';!%m6%9sQ;m!ty$l!}F,l!}F31!}F2l!#<b5^!}F~!}F~!}Fs!$Lh4!$Ko$9}Q!$J{&!$Jn-!}F32O3S;s!}F1!s:$t!}F1!s:$uQ5uQ:!sh$:7!s+$:!}F1!sL$v!}F&wO2S;xO2S;yO2S;zO2S;{O2S;|!}F&sQ;!%fE%;s!}F32!}F1!$Cf-!}F1!$CkJ;!v4$;tQ;!#w1%;t!}F3!$E&/l!$KL/@!$F]R;{!t=$uQ;!%gM%;u!}F3!uY01!t=/!#QJ+!t=Lz!wa&;!$V8%:6Q;y!wo&;!#{Q&9Q;x!w}&;!$Y4%:<Q;w!ty$v!}F,v!}F3!ty0s!v80P!tyS!}F~!}F~!}FL!$HP4!$Gl$:EQ!$G5&!$G$-!}F33O3S;}!}F1!s:$~!}F13O3S<0!t#$I!s+$M!s+$P!}F1!sL$1!}F%<2O2S<3O2S<4O2S<!s:$6O2S<7!}F&}Q<!#S<%;}!}F33!}F2K!}F;!$?}J<7!tB$~Q<6!tB&~!}F33!}F2!$G^,!#qQ;!#Es+8U!#Es>!$`z_!uZL6Q5uQ<0Q<!|h&<0!~c33!~c2K!#='5!t=L5!x~&<!$[H&LQ<4!y4&<3!s:&OQ<!#7h$PQ<2!s:&RQ<!xq$!yB$!ty&1!~c33!~c2K!#='5c!~c~!~c~!~cs!$F#4!$EX$:ZQ!$E6&!$E%-!~c34O3S<8!~c1!s:$9!~c1!s:$:!t#$]!s+$a!s+$d!~c1!sL$;!~c&<O2S<=O2S<>O2S<?O2S<@O2S<A!~c%<8Q<!%7n%<8!~c34!~c2_!~c;!$=~J<A!tB$9Q<!$\b%<9!~c34!~c2_!#='5!t=L@!t=$:Q<!%qy%<:!}F34!}F2_!#RgG8V!#3V_!u6L?!xZ&<!$ad&`Q<>!xh&<!$&5%:cQ<=!xv&<!$%,%:fQ<<!ur$;!~?,;!~?34!~?2!w1-P!ur=!$$}+!ur~!#38~!#38~!#38K!$DU4!$D@$!$D3,!$C~-!#3825O3S<B!#380!s:$C!#380!s:$!#?v$p!s+$t!s+$!#sa0!sL%E!#38%FO2S<GO2S<HO2S<IO2S<JO2S<K!#38%BQ<K!yi&B!#3825!#381r!#38:!$<{J<K!tB$CQ<!$a>%<C!#3825!#381r!#S]5!t=LJ!t=$DQ<!$$\%<D!#3825!#381r!#=X5!t=L!#CR$pQ<!$$W%:sQ<H!wo&<!#Dm&vQ<G!w}&<!#~Q%:yQ<F!ty$E!~?,E!~?35!~?2r!#=X5h!}F~!}F~!}Fs!$A`4!$AK~!$AK~!$AK~!$AKP;2!$AK%!sY%!s+$;Q3RQ3lQ!+a}0f0Q3Wg02>mS<L!#4G&{Q3|!$@K/!%qR%<!%|K/!sK3~!s7240!s731!s732!s733!s734!s735!s7%!$B#2O2S<NO2g02?GS<OQ<MQ<NQ2:!u5%O2O3O!$}T&3WQ3kO3!&:2/:Q3W!+D'%f1Q3YQ!v'0}!v'3}O3S<P!v'1!s:$Q!v-1}!v-3}!v-3}!v-3}!v-3}!v-3}!v-3}!v-6S<RO2S<SO2Q<LQ<PQ<SQ<OQ<QQ<R!v5'}!v5%!v7,Y!v75;Q3Y!v7'2Q3\!v71~!v73~O3S<T!v71!s:$U!v71!s:$V!v:1~!v:3~!v:3~!v:3~!v:3~!v:3~!v:4S<WO2S<XO2S<Y!v=&TQ<!xa$<UQ<X!vF$VQ<W!vF'~!vF'!vH,\!vH5<Q3\!vH'3Q3]!vH04!$J'0!%E}%<Z!vH0!s:%[!vH0!s:%\!vH0!s:%]!vK0!t/142!s733!s734!s735!s7%!vK/S<^O2S<_O2S<`O2S<a!vN&ZQ<a!s/$[Q<`!s/$\Q<_!vW$]Q<^!vW&40!vW,!vY,]!vY5=Q3]!vY'4Q3_!vY11!vY31O3S<b!vY1!s:$c!vY1!s:$d!vY1!s:$e!vY1!s:$f!v\11!v\31!v\31!v\31!%dU0<gO2S<hO2S<iO2S<jO2S<k!v_&bQ<k!s/$cQ<j!s/$dQ<i!s/$eQ<h!vh$fQ<g!vh'1!vh/!vj,_!vj5>Q3_!vj'5Q3b!vj12!vj32O3S<l!vj1!s:$m!vj1!s:$n!vj1!s:$o!vj1!s:$p!vj1!s:$q!vm1!&FW1!s735!s7%!vm'S<rO2S<sO2S<tO2S<uO2S<vO2S<w!vp&lQ<w!s/$mQ<v!s/$nQ<u!s/$oQ<t!s/$pQ<s!vy$qQ<r!vy'2!vy1!v{,b!v{5?Q3b!v{'6Q3d!v{13!v{33O3S<x!v{1!s:$y!v{1!s:$z!v{1!s:${!v{1!s:$!%:{/!s:&!%:|/!s:&~!v~1!&;^1!s7%!v~%S=0O2S=1O2S=!s5$3O2S=4O2S=5O2S=6!w%&xQ=6!s/$yQ=5!s/$zQ=4!s/${Q=3!s/$|Q=!sS%}Q=1!w2$~Q=0!w2'3!w23!w4,d!w45@Q3d!w4'7Q3f!w414!w434O3S=7!w41!s:$8!w41!s:$9!w41!s:$:!w41!s:$;!w41!s:$<!w41!s:$=!w41!s:$>!w71!&=o&S=?O2S=@O2S=AO2S=BO2S=CO2S=DO2S=EO2S=F!w:%=7Q=F!s/$8Q=E!s/$9Q=D!s/$:Q=C!s/$;Q=B!s/$<Q=A!s/$=Q=@Q<OQ=>Q=?!wC'4!wC5!wE,f!wE5AQ3f!wE'8Q3i!wE15!wE35O3S=G!wE1!s:$H!wE1!s:$I!wE1!s:$J!wE1!s:$K!wE1!s:$L!wE1!s:$M!wE1!s:$N!wE1!s:$O!wH&PO2S=QO2S=RO2S=SO2S=TO2S=UO2S=VO2S=W!wH&GQ=W!s/$HQ=V!s/$IQ=U!s/$JQ=T!s/$KQ=S!s/$LQ=R!s/$MQ=Q!s/$NQ=P!wQ$OQ65!wQ'5!wQ7!wS,i!wS5BQ3i!wS&g02?a!+4y+!&{c24draw!&{D+Up+01TfCQ1bQ6{Q2LQ2hfBfAf<f:Q!,fU$6{O2f@f?f8f7f6f5f4!,|_$f0!&uD,r!,Ry?3!'vQ$=XO1O1S=YO1S=!&uG$2O2S=[O3S=\Q4<!uG,2Q3{!uG&S=]!s>,3!'wL,kO1S=!,CR%=_!&u\'=^O2O3S=`!s\&4>Q7aO3S=a!s7'A!+;0&!xL$bO3S=c!t1,6!'uR$=d!&vTB!&vQ,!&v=$O1S=e!s,%f!&v:3=gO3S=h!t6,7!'sQ$=i!u\&j!sA,8!'p`$=k!vt'IO2S=l!&xG-9Q5|O!,[_@<Q!,wh&!tW1m!sn/:Q5}!sn/2vO1S=nO2S=o!sN/;!'|+,[!,M7&=pO2S=q!u7$!sQ,<Q40!x&+r!s>,=Q4!+ja&S=s!s>,!%L%$!s>&t!s>,?Q4!,XN&S=u!s>,@Q44!s>+v!s>,A!|H$!s>&w!s>,B!u1-PO1S=x!u4&y!v_0!+<71!s+8!+<g-!sP2!+<y0!,bo%=!,bh5!s$D2S={!vn/C!{Z-<!+$J$=|!wI+}O2Q!xA1D!sV,=X!sN+~!uc0v!t6$>0O!&}f8!+&9+!,NU0=n!st%>!,MQ&=_!&~7V!+&Q'!+&;'5!,O7&=!'#0&=!s\'=!sA+!%{1$!s$C!#Wu$fYfEO3g02AJ!#5cDp+01lp+01kfFQ1bQ2tfZ!'Pp$!#5g$EfDfCfBfAf@f?f>f=f<f;!,m]$!#5j0Q1?Q!#4x$=]Q=`Q=aQ=cQ=hQ!~<+!~2+3UO2!~/2!x9$!}+0:Q=p!{9&!}A/!|n+!}'01!s;4=!|h,!|}03!s;4?!|b,!|w05!s;4AQ!|F$!za1BQ=!#3L/1!#6/:<Q1r!{[9!{X1!zm$!z]<3v!yq<!yV,!,Uy01KQ1m!{s&!y]-S>2!yL0[fD!yL$C3!yLH2Bp+02AfE!yL&p!yL/!yJT!uv+2!sm%7a!v3/3!+~`$=g!s;+4?!wb25!yE76!#75,>!s>-7!#75,>4!s>,8!#75,>5!s>,9!#75,>!&|3,:!#75,>!+{w,;!#75,>8!x6;!wF%!wD&Rf<!wD$D\!wDIPp+02Of=!wD&~!wD/!w4>!tq%!'6`5!#8<6!,q{$S>9!zq>4:Q=[!w:/2!'#?+S>:!x20!,uO<!#??6!s%+=|!tD%S>;O1S><!s4'=O1S>>O1S>?!tk1S>@O3S>A!tq'=Q>@!u#,A!y^/!#@y8!tQ2<Q7!-?U5!t8%BO3!#5851!+Wj=!t$$!u<'O1S>CO1S>DO1S>E!t&/!vs/9Q5z!{D4:!#A>>!':b4!+S=1<!sS4!s%t!->6c!s$F!vE,=!{;15IO!v|$F!zk/J!{^9!w?1S>G!w,/=Q3|!wB4!&Si$!x\=<Q>>!tx3S>!'?f/?!#:j6@!#:j6A!#:j6B!#:j6C!#:j6D!#:j,!'?h@u!#9[2!#@`X!#:#'3!sA'!,iB'!&M|%O!#@QBS!#@Q%FEQ1WQ1ZfF!,1;%!#3@:!#4S+S>I!s1'!#C8%J!+HG1!s%4g02GkS>K!'M&74drawg02IVS>L!sH02J0O3O!+as&!#Of5<Q3!xp0O2S>M!+`q%7[O2S>NO3!se=3Q3g!se3O!+b0&2KA!tV'!-#C$2S>PO2S>QO3S>R!tc@!s|4!+c-%!'+4%VQ3wO2!|F$!sl;5Q!w1%T!sj,!+cB&7aO2S>V!uO?<Q5P!tQ3WQ5;!sZ5><!sF'X!sF8!sz/!#8v&!sz,Y!sZ%!xa7!xj/Lk!xE0!-6r%!#CY<<Q!#RC4!tl/!#<D5!tr+e!sY'S>Z!sfH3Q!sO3!+i#,!+lE%>[!sb;!t}%!'KV$S>\!so<1KQ!x:$!xd/!#5{2!sd1!tB$>H!unA>?O1S>]!tE6>H!t8$>G!s6'GO2S>^O3Q7aQ3TQ1B!s{$A!s{$4!s_$2AQ1BO1S>_O3S>`!uiA!#<D$a!tH-!tJ'4!s]'L!ud%S>bO4S>cQ1bp+02kp+031g02NWg02PKg02R?p+02jp+02if:p+02hQ1!,ri$FQ1GQ1HQ1:f0O2S>dO2Q1FQ>dg02T!+[,$!,?p,!#4q2<Q!#4Z+S>!,vU%>fg02U<S>gQ>JQ39O2S>h!,@M/>h!u0$4i2N3H77pB212N!#8>%!t1%>!-%%':Q>e!,@9'Q!sz%1;e!s~$!$0I%;Q>f!sa$!+V{/Q2HfJQ2Jf3!+\#$!#6@;>RQ!#3F1Z!#3F+>UQ!~i$!~='!}}'!}Q'>bO4!+Z2%cf3p+02oO2S>iO2p+035!'[j'1cf2p+02nO2Q29Q21Q2;Q2!w^$oO!s3$1zQ2;f0Q2!-BT&!wo$nQ2?Q>iO1g02V^!t0+O6Q2@eQ2@!sp$5Q2Cp+030!-Qt%zQ25f0Q2!+Yb&3!sp&CQ1cf4!sP%2!sy$XI!s6,6Q2DeQ2D!-D713!uA%8!sr&!-OK/Q!-OF$3!sG$f2f1O5Q2Gg02Z2!#cMGf1f0Q2HfNQ2Jf7O3S>j!#J-$p+01^!wL$f7Q2h!'=e+N!+G%0f0Q=[!'>E'LQ2tQ>j!sI$g02[[S>kfNQ3TQ23Q3R!-UE$>lg02]G!s6%!tF%4Q2AQ>lO1O3S>mQ2MQ2>O4!,7A%!tE&!'K&/f0Q!v/+=fK!tE&!sI$!t@$>mQ3t!sk7u!sk1>@!sk+J!sk'u!sk/u!sk0f7!sc-f!tO+!#fk$f7O2!uv'J!uv$]g!sl%2Jf7Q2:Q4qg02_RO2Q2:Q2;g02`2!s_&O2O6!ty2x!ty2!yc'=fG!ty'x!ty/x!uf7z!sk2!,F4&=fA!sk'z!sk/z!sk640!'Bq$>!sX&!s6$!sX'40!sX7!'CK%=!sX'1!sX/1!sX72!sX%<!sX'2!sX/2!sX73!sX%;!sX'3!sX/3!sX74!sX%:!sX'4!sX/4!sX75!sX%9!sX'5!sX/5!sX'1?Q!'af$>:Q!#PC/P!#JW+@!|c&d!#51$!#H+,6!+-d$>n!#HD-=i!#::9!s%'!#Qs$!-K322S>p!tB,D!#XT19!#KO6:!#KO%!s;0;Q3~!s;'=rQ=sQ=tQ=uQ=vQ=w!#Iz@!#d,+!#\W'!#ce4y!#IV?!s/%!#c8<!$;{%2HfaQ2JfJO3fBO3g02`T!#5L<!-QN@!#5e$Q1y!#c6$!#5['2!#\=$fKQ2h!#\}%!#Xe73s!#\s2uO2!#V4-!#Wg$!wE54!wE75!wE->3Q>4Q>5Q>6Q>7Q!#[T:!wE4!#N8Sj!w/;fP!#\I%b=!v}eSfR!#\b&p+02!,tJ$fY!#\dK!vF,4!-l;%3!},3!sJ/@!s4/>n!,\L$!w-+7!#t]$>qg02cfS>r!'rm'!sg+CQ5!su-F!|K5|O2S>s!|N5!xD'S>!#qM,<!xG,S>!#qM,=!#bF-!#qM,>!#bF-!#qM,?!#bF-x!s>,@!#bF-y!s>,A!#bF-z!s>,B!#bF-{!ypJ!#o#'!~@?!z3-!'my0!yp0QfC!yp$eR!ypehfgfD!yp,U!yp%nQ2h!#grL!v7%!#cd8!#N|'!s2$5E!#6y1!#6}%|!z^-!#Pz52SO1S>}!#M?'!zy3!#P@<!s855\!tO3S>~!t\0?0!{p0!#P&7!sX0!{&/6!,ef,!s;+7!#4r%!sq$7VO2S?1!sF/8!#4}69!#4},!s;+:!#]T6;!#]T6<!#]T6=!#]T6>!#]T6?!#]TJ!#:XG!'v>-!s/%!#69?Uf@!{G$g;!{GezfyfA!{G,g!{G$p+01AQ2h!{Dl<Q!,@a$S?2!ys0!#kx/5J!zz5!#5~-@Q!#6J5>n!s<8q!s`0CQ!yg$4G!sE's!s7%>tQ>uQ>vQ>wQ>xQ>yQ>zQ!#4aK!#4XI!x75!x5+CO3p+04Vp+01VfD!#aGB!s%?!#RN33!-6`$S?3O2S?4!#RTFM!,F09!#ZL$!#[6/O2S?5O3!,B6$O3!,BQ$O3!,Bj$O3!,C'$O3Q5D!s-&S!,G4A!y/42S?6O3Q5UQ5M!#_H:!+$~$S?7!sX'8!#ZV&!y%,2S?9!#`0;N!t=/:!sc'|O2S?!#`e2>F!sL%<!sL&?0O2S?=!#`WB!wb$b!#\y<aO1S?!#k[-2S??!#[X$!y+$!#^8:!sj'!#H|5?@!u?'BO2S?AO3Q>p!s9'pO2S?B!#]<=>DO1S?C!sx1DQ>^!#_7:!sR3E!sR<3Q!u`3F!#`7>!#:@&7_!sY'S?G!s,%H!sg'I!vI%g02hdS?Jg02jFS?K!#W6&3=O2!sO%L!t56<Q!sv%!ss'!{f%4Q?JQ!si,54!si'N!si0<Q!tT,OQ!#aR/GO2Q>_O3S?P!#dl;!#b\/S?Q!wf%g02kf!-jv'O2S?R!xm?!vL/!v~%7O1S?!/#H:2S?TQ>`O3S?UO4S?Vp+01Ug02mJ!#mz<!#4J&?V!#A$8!#6$-4!'Jk/3}f!$Tz0~!s6140!s621!s622!s623!s624!s625f1!%|b6!#=K'Gf!#>1&f0Q85Q!%g6'3R!sK,If!#?$&!#7M%<f3f0O6i2O4H14!$e9$Of0O1Q8!%|p$JQ8K!sf/4!t3-N!t3'~!t30K!t33=f5f0O!t'0!%c'$fQ8g!s^/6!t'-j!$te&0!t'0M!t'3>f7!t'3!%I7$1Q9!v=-Mf8!t',9!v='41!t'0O!t'3?f9!t'29!v5$9IQ9J!s^/:!t'-M!t''2!t'0Q!t'3@f;!t'3N!t'$bQ9!$Ch,Qf<!t'-f!t''3!t'0S!t'3Af=!t'3g!t'$zQ9{!s^/>!t'-~!t''4!t'0U!t'3Bf?!t'2:!%8c$CQ6!$1:,Uf@!t',:F!$y~+!t'/W!t'3CfA!t'265!s}0WfB!s}+n!$pI&!$p_?0!$q#~!$q#~!$q#S!vb%Q4W!,Mu%2iQ1;!s%$EQ!,[O%f1O!,J$,1g02o8S?W!#5{<f0O5S?X!#EH%!#COq!+xI$O2S?Y!#CLH!#BxR!#BG/?8Q?9O3Q?:Q?;O3Q?<Q!#@tK!#@H-XO2O3Q?@Q!#?g&?BO3Q!#?0&!#>d&!#>@&?IQ?LO3Q?MQ?NO3Q?OQ?PO3Q?QQ?RO3Q!#:W%O4!vy-f1g030`S?Z!#{o4!tP%4O!,QL%i2P3s1v!xi$PO2i2Q1J!s3$QQ!xE?Q?3O5S?[!yC$!y:2!s_A!x$%!-UB$S?\O5S?]!yj-Q?]Q!yEu?\O2S?^!y;~!y;sW!y;~!y;%!w0$!y7:W!y7,!y0%Q?3g032LS?_!xU,[O2S?`!x%-[Q?[O3S?a!s7'V!t>0[!t><V!t>%S?bO2g032gQ!/;c+O1Q4qQ4q!tF+!viD!s%84q!,_h'!s%t2e!yF'S?c!yI'S?d!yL'S?e!yO'S?f!,l#$O3S?gQ!,nO&g033]!uU$!#Ed$hO3S?i!yt$9O3S?j!yw$VO3S?kg035IS?!/9k$O1Q5iO3S?m!#O/232!#N}&n!t2+77g038;!wF'!wQ$!-:b%3!tG%oO3S?p!sr3=Z!sr'q!sr+93!#PX-rO3S?s!#P[8>}!#H5&O2S?t!#7i&!#I2'u!sA'uO3S?v!sk3>;!sF'w!sa3=z!sA'xO3S?y!tN9!#I~$3!#TU3z!su&=mO2S?{O3S?|!sh=3!sh+S?}!sk,~!sk'bO2S@0O3S@1!sk4^!sT&@!$/u&=lO2S@3O3S@4!u'@K!u'2@5!y]%@6!s]03M!sD%7!sD&8!s{37]!sg'9!vc02T!s<%:O3S@;!tY?5[!tY3<!xz,j!xz-@=O3S@>!sr6!,qX%!sc$?Q!sN%!,yD33!#WZ&@A!t-+:_!t-/BO3S@!,yV31s!s^'DQ!sI%E!t%4E!sI'!#66$S@G!sI3?!#gS%S@H!tL+;T!#4d,!sC%IO3S@J!sc3=Y!sc'K!sc+=?!#5D/!sE%LO3S@M!tm4L!se'N!wj0=x!s<%OO3S@P!u$4!,|F&@Q!s\0!,}#%@RO3S@SQ@M!#Fm'20101Q>MQ>NO3Q>OQ>QO3Q>SQ!#A}~Q5UQ?h!#;h<O2f0!,zI+!#7&T@S!uH'S@T!uK'S@U!uN$^O3S@V!uQ'S@W!uT'S@X!uW'S@Y!uZ'S@Z!u]'S@[!#8&'@\!#8&'@]!#8&'@^!#8&'@_!ul'S@`!uo'S@a!ur'S@b!uu'S@c!ux1!ur+!s?'!s7,!s[&!s7,!sw&!s7,!t;&!s7,!tW&!s7,^!,~\1!u7'!s7,\!,~\0Q!uo'!s7,!v3&!s7,!vO&!s7,!vk&!s7,!w/&!s7,!wK&!s7,!wg&!s7,!x'&!s7,!xG&!s7,PQ@QQ@R!s7,MQ@NQ@O!s7,JQ@KQ@L!s7,GQ@HQ@I!s7,EQ!~b$!s7,CQ@DQ@B!s7,@Q@A!s70>Q@?Q@!wo-;Q@<!s708Q@9Q@:!s7,6Q@7!t404Q@5!s701Q@2Q@3!s7+?|Q?~Q@!{q,?yQ?zQ?{!s7,vQ?wQ?x!s7,sQ?tQ?u!s7,pQ?qQ?r!s7,mQ?nQ?o!s7,kQ!#>~-!s>,!#?N%!s7,!#?j%!s7,gQ5J!z:/!#@^&!s7,e!z%2!#A>&!s7,c!z%2!#Av&!-,]5!s$GS@d!sKE!s$%!tA+!#3hVM!#3h+e!#3h+f!#3h+g!#3h+h!#3h+i!#3h+j!#3h+k!#3h+l!#3h+m!#3h+n!#3h+o!#3h+p!#3h+q!#3h+r!#3h+s!#3h+t!#3h:t!#3h2s!#3h2r!#3h2q!#3h2p!#3h2o!#3h2n!#3h2m!#3h2l!#3h2k!#3h2j!#3h2i!#3h2h!#3h2g!#3h2f!#3h2e!#3h2!xG&Q!y^In0112=01!#<6$pB212=Q?`eQ?_Q?aQ?bQ!/bb$?[O2!s1&!#Q}]!s%%!$WR>Q!$WM/Q2eO3O5!#=u74!#=u~!#=u@Q?UO4O2Q?beO4!s$&DO5p+01P!,{D%D!$MF&_!$ny$?V!,|<$1ei2R2G!%Tx$Ri2S3M!,wi%Si2T3M!,w|%Ti2U3M25!s3$Ui2V3M24!s3$Vi2W3M2!#aZ$Wi2X3M2!#R6$Xi2Y3M2!-[5$Yi2Z3M2!#^K$Zi2[3M1!tC%[i2\3M1!/E8$\i2]3M1!sg%]i2^3M1!sg%^i2_3M1!sg%_i2`2M!sf%`i2a2M!se%ai2b2M!tg%bi2c2M!tf%ci2d2M!s|%di2e2M!s{%ei2f5regs!sq%fOT!/g3$!s+~!s+$i2g!tE$!u+%gOW!t?~!t?$!s+;i2h!tW$!xa%hOP!t,si!t,$!y[%i!t,s!s+Gi2j!tQ$!zy%jOKi2k3HG'pB212ki2l3RZ!s3%li2m6Hlazy!s6%mi2n3Hh!s3%ni2o6model!s6%oQ>hf!-i^&Ni2p4Htid!t2$p!s+$2O@!$-X$!}6%FQ>JQ>c!}''!ul~!ul$!s+Gi2q!v8$!|=%qOJ!t,sr6!t,$c!t-$rOR!t-q!s+Si2s!t^%!-u+$sOS!t@~!t@$!s+Gi2t!td%a!td$tOOi2u3Z2!$\w$ui2v3Z2!y|%vi2w3Z25!s3$wi2x3Z2!-u'$xi2y3Z23!s3$yi2z3Z2!,2H$zi2{3Z2!#<7${i2|3Z2!-pS$|i2}3Z1!%fM$}i2~2Cz!s2$~i302C8pB213!sQ$30i312C!t+$3!sp$31i322G3pB0132i333C!#7f$33i343C!#7L$34i352C2!s2$5i362C1!s2$6i37!z8$!sg%7OFi382B!t/%!tG%8i393B1!tN%!tr$39i3:2B!s2%:!s+%i3;2B!sW%;!s+%i3<2B!uq$3<!s+%Q5jg03>j!#>b'!-f>&Q5iQ2!,7a$!-M?,1p!-M2D1p!-JR$@u!-Kot4lQ!-KQZf0!-KI2Q!-KB5[Q3G!t{&4tQ!-pa%p+01A!,8k0!sJ'zQ!-mL%p+01@!,9713S@v!-H{$@u!vR$S@weQ@weQ5bQ!-K{'3@U!wD$!-K{,g03B7S@xQ56Q@x!-Id,df0O1O!-Kx,8!wG,5fQ!-J@$!tC$5heQ7SQ1BQ5iO2S@yg03BVQ56O1!-J^/dQ@y!sy+S@zeQ@zeO8!#zf%Gf9f1f5O7O9i3=2G!zl%=!sB$d!+vv$n21!#Z{$1012!#[+%!sF$!#>s$G!sL+1!sL>H!sL%i3>1x!#xu'!sQ$13>!sQ+i3?!|#$!tT%?!t$'!sU7212Ji3@3A1'!{O$@O9i3A2Az!sa$Ai3B3A!}K&B!tpCi3C3A!#BS$3C!sSED3A!#Bs$3D!tp7!sS1E3A!~m&E!t$EF2A!vM$3F!t#EG2A!uU%G!sREH2A4!sR$H!sREI2A!#4F$I!t~EJ2A!vT%J!sREK2A!vS%K!sREL2R!sR%L!sREM!yH$!sU%M!yHC!$nV3N!/f8,!08O&eQ2Pg03D=!#M$0!09C/!$Hw/4HlauO8O6Q2Q!#AK'9Q28g03EbQ1WQ26Q!0?P@O6i3N2HG!{2$Ni3O2RZ!s2$Oi3P3Ht!#8X$Pi3Q5Hlazy!s5$Qi3R2Hh!s2$Ri3S5model!s5$SQ1g!0Jy$@{g03GG!0/`$Q1T!0/F$!s-%!0MC&O6!v7,!0A%,Q@{!0JtA!0Jo$e!sd%g03I6!ud3!se1!$'=$!sg'9!sc$i3T3Hsp!u,$Ti3U4Ha!#E;$3Ui3V4Hhi!s4%Vi3W4Hlo!s4%Wi3X2HK!xe$Xi3Y1!s1%Yi3Z3lim!s3$Zo").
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
     realizes (run_segments rsegs inp sp mbase) (mkCfg (mkst regs (0x148f8 : word) mem (seg_rom (run_segments rsegs inp sp mbase)))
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
