(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx. (* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import base decidable list.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.LinuxProcessSem Require Import Vdso.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Cases Require MmapBase.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.StoreOk OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Frame OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeAlg OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ModelAmb OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.DrawDefs OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8ReadBase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8ReadStage OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8World OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8StartupDefs OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8Startup OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8StartupFacts OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8PilotOOM.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Walk Arr SysStep ITree Nodes InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import PState. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import KInv. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import KLink. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import KEv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.ProgDeps. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM13. Import MM13. Import MM13.MallocBlocks. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM12. Import MM12. Import MM12.Malloc_iface. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM02. Import MM02. Import MM02.Malloc_ifaceP.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import PImg RMallocRep RMallocTree RMalloc_iface RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require RunHit.  (* a worker (A1) miss kit *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Mr.MrFeasNull OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Mr.MrRoom OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Mr.MrRulesS8.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP8 Require Import S8HeapPre S8HBase S8HConv S8TrTail S8MainPreH S8RdLib S8RdInv S8RdRules.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_S8RdFrontB () := KReplay.lz_vm "#$-BI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C;9OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW4MrP87S8HBase2OF9frame_modK!tb;4list02!u&<4prod00I!vZ=Z!vx/!sd81C!wc@7Z_to_bvC56Stdlib6ZArith6BinInt1Z3sub!x'>Z!w^/!uU81I9!w7y7S8World:main_!w4$!xL~MrP8:S8RdFrontB6FRONTB7RC_a1_1!x125Logic3and00!vx<2leC4ELinuxProcessSemantics?!s<25State<sp_window_lo!xEA;bv_unsigned!t3\hi!uM82eq!uL>6modulo!yI@1I:!}:~7S8RdInv7rd_base!~Q~!~Q27outsideC8!t>t7StoreOk9mem_grows!yn>t!#6%F1K!zr<1C!sA8not!vh~!vh06in_rng!z>84True00!tr88eq_ind_r!#4~<addC!#4@t6Common7RunDraw:atop_range!t;v3Lib8RunConst4ATOPK!}_;1C4!v#&9micromega9SatDivModCZ_mod_nonneg!s,&!vX<7div_mod!vy=mul!sC=di!#9[<=mod_pos_bound!sMAneg!sM25!uL$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!z#=1!x/z9LiaTuning9zify_doneI!ws5:ZM!s1';!v,%!tQ$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!#3d-!#8O53!t6K!#?C<3nat!sEC1!vBN1I!#@U@!w676VarMap1t!uG8!sD,1!sD@2I!sD?!tF75Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!u`8!t|34K!t|L1!y}>5PExpr!{BF3Op2!#;43!uO3!sF=!#JW&2!uQF5!t~E1!t~I3!t<F3!sqI!tcF4!t<F7!yP<8B!sJ&!sH6!|}-CZ!sT$Checker_sou!z,?bool!#LK>!sF$1!t@A=!t@0!sR6!|u&4f!{`5!#8Q$5False00!#8Ry6M!#HB$!#Hy&_lit!#;D;>pow_pos!#=>B3pow!sC<:pow!sg&!y,E7!sIE3C:!#N/~S8MainPreH6me_stk!wOz5Frame3stk!#MDJ3Run<run_segments!v#{7PlainS84PImg5psegs!#J~u6RunCtx6rc_inp!xC~!xC0!#SE&!uG}5rc_sp!t-~rc_mb!zT~me9stk_carve!#4p5;ZifyClasses;rew_iff_re!#H9<6of_nat!sqB5mkrel!#My8!t0%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#D<?0!#Wt9x!#8,{4Step8rw_cellsI!y;zCells4cell00K!t2~!t2&5!#UZ~!#UZ,S=store_ok_mono!wiz3Mem2waC!#c&y9S8StartupGmain_entry_!uO+win!}_34Znat5Nat2Z9i!#>&'!#:3I>Riscv!sE+8!t7'K!#_V~!#_V31C!t=~!y8$ConvAwr_at_of!vm+!#XS9x!t_~!t_&!uv$!#hV$!~I$C!#ii~rld!}@$!w+~!w+,=!#4l&_cons!#3e~!#3e%!#bZ86!#`f$!ui~!ui,@!ui&8_of!s/$C!ul~s5csize!#Dk~inS8:RM!sG$Rep6RERRNO!x9~!x9'2!#Du~!#Du-8me_errno!t?~!t?0:me_mem_inv!uZ~!uZ4rauxv!#A@'5Lists4List2In!#59~!#59'6rd_ivs!uj~!uj0;me_none_gen!#CC8or!#lw97f_equal!s],!vM%7ListDef6Forall!sd4!#Db,fst!sC=snd!#83z>!#>r'Facts<D_!#9O,!w@~!#z}-@!#8B$!#t~%_iv!#6x~!#C{';pristine_in!#VV~!#VV2tid".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* kitfix4 alias stage: Module SS := OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8Startup expanded *)
(* kitfix4 alias stage: Module SF := OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8StartupFacts expanded *)
(* kitfix4 alias stage: Module W0 := OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8World expanded *)

(* [comment removed for export] *)
Lemma cells_outside_iv : forall lo hi : Z,
  forallb (fun c : Z * nat => (hi <=? fst c) || (fst c + Z.of_nat (snd c) <=? lo)) OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8StartupFacts.D_main_cells = true ->
  forall a : Z, lo <= a < hi -> Forall (fun c : Z * nat => a < fst c \/ fst c + Z.of_nat (snd c) <= a) OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8StartupFacts.D_main_cells.
Proof.
  intros lo hi H a Ha. apply Forall_forall. intros c Hc.
  pose proof (proj1 (forallb_forall _ _) H c Hc) as Hb. cbv beta in Hb.
  apply orb_true_iff in Hb. destruct Hb as [Hb|Hb]; apply Z.leb_le in Hb; lia.
Qed.

Section FRONTB.
Context {rc : runConstT}.
(* a worker port727 (): over the launch input (av / ev are notations of it) and its mmap base, as MainPreH;
   brk / Hvl / Hlau are the launch facts MainPreH's me_rauxv reads (RefLayout's 727 layout). *)
Variables (sp0 : word) (inp : ProcInput) (mbase : word) (rdraw : EntryDraw) (tid : word).
#[local] Instance RC_a1_1 : RunCtx := mkRunCtx inp sp0 mbase.  (* a worker (A1) tool *)
Local Notation av := (in_argv inp) (only parsing).
Local Notation ev := (in_envp inp) (only parsing).
Variables (regs0 : bvmap 5 word) (mem0 : word -> option byte).
Hypothesis Hva : valid_argv av.
Hypothesis Hve : valid_envp ev.
Hypothesis Hvsp : valid_sp sp0.
Hypothesis ME : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8Startup.main_entry sp0 inp mbase rdraw tid regs0 mem0.
Hypothesis HCAN : CAN = DrawDefs.canary_w rdraw.
Hypothesis HSEC : SECRET = bv_unsigned (DrawDefs.secret_w rdraw).
Hypothesis HATOP : ATOP = bv_unsigned sp0 - 8388608.
Variable brk : word.
Hypothesis Hvl : valid_launch inp.
Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp0 brk mbase rdraw) inp.

Let SP := bv_unsigned sp0.

(* [comment removed for export] *)
(* a worker port727 (): the stack below the call is the ruled window [SP - 6144513, SP) (MainPreH me_stk,
   S8Startup main_entry_store_ok_win); rd_base's stack field starts there (a worker's RdInv, a worker's form). *)
Lemma rd_base_at_call : forall M : word -> option byte,
  OF.frame_mod mem0 M [(Z_to_bv 64 (SP - 8388608), 8388608)] -> OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8World.main_frame SP M ->
  rd_base SP tid M.
Proof.
  ltac2:(KReplay.run1z (kr_t_S8RdFrontB ()) [] "#,m^p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;Q10Q11Q15!sY%;O1S1<pB1000g002]p,4mem0f0g004OS1=g004oS1>Q!sg$5OS1?O2S1@g005mS1AQ1:Q1?g006MS1BQ19g0073S1Cp,2SPg007PS1DQ!u14!s%F!u2$EO1!s$AS1FO1S1GO2S1HO2S1IQ1GO4g007nS1JQ1@O1O3S1KO3g008NS1Lg00:;S1M!tq$f1O3p,4Hvspg00<2S1Ng00<MS1Og00<ig00=dS1PQ19p,3sp0O2S1QO2S1RQ1NQ1OQ1Qg00>NO2S1Sg00?IS1T!v2%?cS1UQ1QQ1DQ!w[%VO2S1Wg00@CS1XO3S1YO2S1ZO2!ss$RQ1Zg00@aS1[Q!to$rc!tt$p,3tidf4O5f0!sM%!sV$SQ1YQ!sQ98!sQ%!sH%N!x,%BPS1\f0Q1KO2S1]Q1TQ1<f=f1O1!xg'1O1O3!y#%i201apB1120g00D@S1^!sL';O2!tE:<O5f:!y'$!t,'?!t,:!t$%Q!s{,>O2!tu%EeS1_Q!w9$f!w5$`Q!yYOg00FAS1a!s4$aQ14!y=%b!y`EcO2S1df3f1g00FfS1eg00GAS1fg00GZf1Q!yt%3O1S1gg00IIS1hg00IeS1iQ1?Q1H!s+$f!y1%f0!u<&2O2S1jO2Q1_Q1jg00JCS1kf0Q1GO2!s$$1i211zpB0121S1lg00J`S1m!v~$O1!z$'!|WY!s%5a!s%:!sA>!s%5!#3}%nO1S1o!vq;p!s?9!s$OS1qg00LMS1r!v,&O2!v+$!s5'!v6~!v6&aQ1pO1S1s!t|E!s$AS1tO2S1uO2S1vg00N2S1w!yI$QO2!|?$?!|\$Q1QO3S1xeS1yQ1xg00NLS1z!sB&VO2S1{!uz$X!s9$!v/&X!sA&|!s4'U!sW/}O2S1~!}3+000S!~8$O=S21!sO-22!{#$T!te$VQ1XO3S23O1S24!tp0kg00O^S25Q1Vg00P;S26!sm/7O2Q1}O2!~O'S28g00PXS29!sM/:!{{$!u1&2;!{Q$~!s:$}!s:$O2!se'<g00Q?S2=!se/>!sQ$!tu$2S2?!se$!s7%}!v4&}!sB$!sm,@g00QfS2A!sm/BQ23!uj&27!uj$!sU'Cg00RLS2D!sU/E!sU,1}!wI%!sW+Fg00S2S2Gg00SNS2H!s_/IeS2JQ2Ip-0p-0!sf$!s%+=g00U9S2Kg00UeS2Lg00VQS2M!#9D$W:S2N!s1&c!s-%XD!}=%2S2Og00XbS2P!s@%YKS2QQ!s%-g00YjS2R!zF&2SO1S2TO1S2UO2S2VO3Q!t7$Q!sh$Q2TO2S2W!s:1SO2!s71QQ!sw$2S2X!s9'RO2S2YO3O3S2ZO3O3g00ZIS2[O2Q1JQ2KO1!s:$[5S2\!s5$g00[US2]!se$]!u5%\3S2^Q1?O1f2g00\QS2_Q1?f4O2S2`O4f1!sQ%Q!s=%3O2S2af4Q!s[&O4O4g00\oS2b!s7$g00]MS2cg00^1S2d!s;'^\S2eg00_;S2fQ2fg00_[S2gg00`;S2hQ!sQ&Q2eQ!sG$Q!sB%_S2i!tx%aJS2j!x,$!tS$kg00amS2lQ!s<&2!#6&,2mO2S2n!tj$bTS2oO7g00c4S2pQ2fO1Q2c!t?:cVS2q!sB7Q!tr9Q!tm'd:S2r!tW$qO2S2sg00d]S2t!tm'!#8C$!tm&uO2S2vO4Q!th&eDS2w!t,7f6O6O7Q!u,A!ti@!v=-!{#&xg00ehS2yQ!u#&cO2S2z!t\&!t:a!sw%!#8tj!s%;!#8ld2{O2S2|Q2tQ2k!up&S2}!usavQ2lg00fOS2~!s7$n!v/'GO2S30O3!w&2g00g2S31!s{9!zEUQ!tF&kQ30O3S32!uV$x!uV'33Q!y|:7O6O7O6O8!s$'g00gV!sQ,gO2S34g00h8f0f2Q1wg00hjS35g00iJS36O2S37Q1TQ!s9%jf0f2O2Q36O3dg00jV!u~$Xf1O3O4S38i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x3!s4$7i284__x4!s4$8i294__p!s^%9i2:4__p!s^%:!#8h6TQ1?f0f3O3!#D8&qf3O2f5O2Q1_f3!|;%39Q1OQ2{f3!#?2&f6Q1Cf7!#E=$3S3:!se'Cf5!s;$f6O2f:O2g00k5S3;!#>\-!s+>125!s+$6!s+$7!s+$8!s+$9!s+$:f0Q!#I9';O2S3<Q1kQ1H!z2&=O2S3>Q1uQ1Q!#CN,3<p,2SPf8f9f:fEp,5HATOPO;i2;7__arith!w?$;!#H1'!sz$!t5$:O2S3?!#H2$3?Q3=!#G~$S3@ei2<2H5!s`$<i2=2H4!s2$=i2>2H3!s2$>i2?2H2!s2$?i2@2H1!s2$@i2A2H0!s2$Ai2B6__sat!sB%Bi2C6heq_SP!s6$Ci2D1H!s1$D!tc%Q1IO2S3Ag00kRS3B!t|$!#IK+vQ1yQ1xQ1{Q20g00m=!#4S&!#77$3C!s6$8O1S3DO2S3E!#Ab%3C!#Cx'3D!#Ju%Xg00meQ3C!s9$S3F!#A$&!#?~%3G!sX'CO2S3HQ1hg00nB!sX%f1O3pB0000i2E2Ha!zJ$ES3IQ!sP$!sa'!s{/!sF$JQ22Q28Q2:Q2<Q2>Q2@Q2BQ2CQ2EQ2FQ2JQ2I!{&$!#>:$Q!#>3%!#=O%1O2S3KQ!#=<%!#56XkQ2t!#81uFO1!s$SS3LO2!#5,'M!#7]C!#8#,q!#:t[XO2S3NQ2tQ3!tJ'!s^A32Q2yg00nf!sl,!yg%9O3S3O!sk&O7O8O8Q34Q38!#5e$!#5Y$!#5P$!#5H$S3P!tR$Of0Q3LO2S3Q!#41%1!#Wx%!#KN$Cf2!~X&R!}W&R!yb$!za1!#3_$S3Sf0!~f%CfGO3!~O'!ss+H!{W&H!si&S3Te!~:%!~4%!~-%!~$%!}z%!}t%!}j'F!}z%!uE%Fi2G!s6%!t7%G!~$%!}{%O2O6Q1geQ2GO4Q1\f1!#Y1$3UeO!#7T$E!s+$0Q1:Q1d!#X?%A!#X?A:Q1O!#J1%`O2S3Vf4f1Q1eQ1g!|x$!#VG'l!#32;!}'G!#9;,!}13!#G`,!v^$Wf1!#G`+S3X!}Fgx!#C?2!#?6Q!#>P84O6S3Y!tOBx!{F%oIS3Z!{W&!#@t,!#?8$!{>A!#=X$!#=4$!vf-Of0!{?&f3Q1_f2Q1kQ1Cf1!{C&[!#Zn'Q!#<93!#;y09f0!#:[%3<O2!#;?':O!#:8$;Q3@!{:N!zr/Q3AQ!#9_@Q3EQ3GQ3IQ!#7dI3PQ!}J,DfH!}J+!}/P!s+$F!s+$!|s>!|i83V!|i&B!|iE_Q1`Q1HO2S3\f5!|g~!|g6!|HcxQ2y!#7l-!|HX33Q3Y!{K^_f1Q1C!#bz'!#6w%3[f2O2f3!{AI3>!{9~!{9tEfI!{9~!{9:\!{9&C!{9@g00ol!#k'%3sp0p,3inpp,5mbasep,5rdraw!#kB$p,5regs0!ss'<p,2M!#Gk'fBf3Q!#qM%!#A^0!#f:'S3]O2S3^!|+`!{~8!#Ch,!#P6G!#?{%]!#K|$_!#Rn/!{;A!#7N$!{#%!uE%`f0O2!zd%f0Q1QO!#I3$;!sM%Q1Q!sN$Q1QO2!z^[1OQ3^!sh%O?g011[S3ag013<S3bg0145S3cg015`S3dg017A!x<7O3S3eO1g0191S3fQ!s3&:QS3g!s3$O4S3hfB!u+&1D!#Z\&!s%8a!s54a!s;'!s/$2uO1S3i!#FM>!s$/S3jO2S3kQ3^O4g01<1Q3hfC!yh+!sE%lQ3^!#bS,UO1S3mO1S3nO1S3of0!yq6g01=XS3p!vd$lQ1CQ3^g01>CS3qQ3oO1S3rO2S3sO2S3t!sL/!uy$5O1S3uO2S3vO2S3wg01>cS3x!#=J'Q1?f0i2H1x!y8$H!s9%Q1?g01?HQ1Of1f0!#q8$I1y!sJ$I!sP%S3yQ3l!t=$w!zN$lO2Q3sQ3vg01?fS3z!t3'!s%/C!t?$!t:'!s19C!sS'w!tV%@LS3{!td+@oS3|Q1C!tg&4O2i2J1m!sc$Ji2K1n!s1$KQ3^!u|$!tk%^O2S3}Q3rQ3ug01ASS3~g01B8S4!#VL,3qQ3q!te:40!sr'qf0O1!#4c%HS41Q3oQ3u!sD'uO2O<S42OBO<!~w~!~w>jO2S43O3S44!~z$!sE$3_!sE'uO2S45O3S46!#3;T!t&$7!yx$`!sq&8!#3G+!#lZ$!#3I&3w!#39M!#;O%!#:s'teO7Q1NQ3a!|Y%3lQ3s!|k$BWS49Q2\Q1;O1S4:Q4:g01C1S4;Q3hfDQ3sQ1=g01DVS4<g01F:S4=Q3of0!#k+$4<O1O3S4>O4i2L4junk!u`$L!#=h&!tB%D!tB'Q49Q!t5$Q!t0%EQ3sQ4>O4!s\'!#~+9EO5f0!ss&F!ss;H!ss4!sG2I!sG1!t::I!t:$!s[+K!s['!#:L~!#:LN1DQ1EO1S4?O2O3S4@Q2lQ!z?O!#sT$Cf0Q4?O2S4AQ48O3!z79!sS'!#6{$!sV%BQ3vO3S4C!#:eZ4C!#GJ%3v!s+$!xE$NQ3lf0!wb&1f6Q4Bf0O6!sD&MQ3lQ4BO4!s`0!wh%Of0Q1=Q4<Q!zZ%4!zZ/!sw+2Q4Bf1O6!s[&NQ4B!s\03!s\1!t,$0!#8T$f1O2S4D!}q$kf2Q3qf1O1O2!vI%2S4Eg01G^Q3bQ3cQ3dQ1MO1Q3f!s-&g!s-$O4S4Ff2!#Ak&Sg01ITS4Gf3O1fDg01K2!#BYSp,2MEQ4FQ!sm&2!v<%f3!#3o%3k!#?z$0121!#;X8LlS4Hf4O1!#XC%3qf4O!ue$IQ1zQ1Q!#yE$4J!#Xc&QO2Q!#~6+WO2S4K!#a5/4LQ21!s_,MQ!#}d&!s:$kQ25Q1VQ26!sI,NO2!sp$!#zx'4OQ29!sF,PQ!#Z5$4KQ1_Q1W!#}D04QQ2=!sS,RQ!#}2/W!#cF%W!#}204SQ2A!s[,T!#|T+4N!#}'-4UQ2D!sN,V!#||,WQ1Q!sN,WQ2GQ2H!sQ,XeS4YQ4XQ1!#O$v!#:,%!#oA'4Z!#O''4Z!#NNH!tg'OQ47f!$-h&Cf1Q3jO2f!#^p-!#N5'f0f>Q1Qf<!#^k+!yz$=O2ei2M2H7!s=$Mi2N2H6!s2$N!#3%9!~u%Gi2O4cstr!s4$O!#3'/!t%%3O2e!#iY&BQ19f3O2O2S4[Q3Bf3!#796!{5&4I!#Nj/4JQ4LQ4MQ4OQ4PQ4QQ4RQ4SQ4TQ4UQ4VQ4WQ!wv0!s%%=Q2KQ2L!$#s/3mO2Q2ZO3Q!$#R$!sJ8n!$$P+V!s/'!$$s'N!s+$OQ2XO3Q!$$R$O3!sv+!$$J&O3!#_/2!s+$3W!$#e-!$$-+af4Q2`O4O4!yp`!#f`$!#{{%nO2S4\!#{`J!#h%Vs!t<-4O2S4]!#h%G4]!#kR,t!#j&'!#}Ua!#`T$2kQ4\O3!t/$v!urK!#=VEvQ43!s}&k!s}h|!tqm4]Q2l!tw,!#}B5!xMX!yc&!$#H'4^!#fQDyQ!#m01!s$'!#\SK7!s+$8Q!~$0OQ1Xf3O2S4_!#zy+2O2Q1Of2!yZ%2!#=w&f5O2!#?+$!#z`%3j!#]%%!#n2$6O2Q!#{%+X!s6$1_f6!#n%8!s+;!#zz7f0Q3qf?O1!#zO/f@f:f<f=f>fZ!#zK':!#7&&!tU'?O2S4`Q1_f?!tX&!#C#$M!#70HP!#n]$!#J[$Pi2Q!s6%!#zm$Q!#7H6NQ4_!#~U$!t=&O2S4aO6!#7b$!#7]%!#@%$O2S4bO2e!#@/11k!ug%!sH$Q1Q!#@;=!#8#,!#7sV!#nY7!#nO$a!#61b!#3=&2x!~>&!$4a'!uN$!{d+c!#=;+c!{6O!{,1k!#m3$f!zo,1!#da&!yr;f0Q1QQ3qf=O1f>f;!#dY'!sf%=Q3qf<!wI+!yLN!y+7!sy$3Q3qf2!sy,Q4[Q!y1'1kQ4b!sF2O=O!}m%?!s+$@!s+$K!s+$0Q!#HY$4DQ4E!$01&1MQQ4FfS!#Fx'O4Q36!#cZ,!u~'K!#cf&1NQ!#OT6Pf2g01P@Q1MfP!#c>72mO1S4dO1S4eO1S4fO1S4gO2S4hQ!$@I0!s%~!s%23o!#_0D!s$QS4i!#R?~!$$$E!#9?E!#Rg0!wK%jO3S4!#9X&!|dC!|R&2{f0O2S4l!#68$!#Fv$!su%m!|T1!#l%&TO2!|A-XQ4h!#fD]!w,5!#bt$1kQ4hQ3qQ4iO1S4nO2S4oQ3FO2S4!sG-!tw%q!s?&rQ!#bb2!ua$HQ1OQ3yQ4oQ4qQ!#ax8k!#axEk!sS'!#_y$!#as%Q3|!#4#$!#an%!sT$J!}k%S4s!tt$h!sZ&4hO2Q4nQ4gQ3~Q!#aZK1Q4iQ4g!sk'gO2O<OBS4tQ3FQ3F!t_'FO2!#aS'!#qSR!zqX!$0=-!#8dD4kQ!z`%uQ2t!#@h,!zfF!$-a$1kQ4m!uu$!$5'2!zZ+R!zZ+4r!#s[Y!#ai14pef0!x3$i!#^4~!#^4?!#RA$4!#qDO47!#]n%!|0$v!#d|:!#lI$4hO2S4w!#][[we!~$=4o!#[b'x!s6$q!s6+y!}fG4t!#:B%2SP!{P%!sf+z!#j&~!#j&-!zq%!#ueQkQ4v!wE$!#uc-!wD14y!#iB\4xeO4O7g01R7S4{!#f\+4FfQQ4Bg01RQS4|!|#%0O2!#fj&f5Q1LQ!$ji&P!sY-Q!sT'6O2O4fNg01TAS4}Q1MfY!#zg8n!#;w$~O1S50O1S51O2S52Q3o!sN-a!s+1a!#uw/4e!#<x=53O5Q!tO%Z!#uN+DO2S54!t2$k!s9&uO2S55!sS+[!t|6bO1S56!s}%7O2S58Q3oQ3C!s[+\!uY92Q2u!s\%9!td':O2S5;!u[I!s5$!sa'!u[9<!tQ+]!tQ8!#y%+S5=O2S5>!ur/1DQ17O!w>$?!so+^!so24f!se%@O2S5A!se$X!sS+_!uo9aQ2m!tu/BO2S5C!sb2`!sb250!sS%!wj$E!sS2aQ3^!s9'g01UfS5FQ1Mfb!z;$=Q3ofGO2S5G!#h]$g01WYS5H!#^-$!$Am$5IO1S5J!#h~%!s/?!s]'5?O2O1S5K!s?4<!s?%L!s?33C!s?%M!sX45!s?%N!s?43O2O1!#re,5OO3S5PO3S5QO3S5RO3S5SO3S5TO3S5UO3S5VO3S5WfC!#9N~!#9N?3_Q2l!#=4&@Q45!#X9+!#pII3`Q1kQ4A!#z?$!#pG?3^!sQ$B!}b&XO3S5Y!#5UGi2R!#T-$!t_%R!#5]/5Yg01Y=S5Z!t3'?!#5$%df0Q5W!#o[&Q!z$%cQ3^Q5JQ5Vg01YYS5[!s<+1Xf1fC!z`'!#>%~!#>%C3_!#>%Q3`!#=w@3^O2S5\!#9dL!w'2\e!#Hy?3^Q3rO2S5]!tK%2S5^!sA-!x_$_!sA+`!#>5@5]Q5_!#Hu_4s!$',%!$&z&Q42OB!tN$!#4Y$!#>x~!#>x0!$FL%_!|k$S5a!#?-W!$%K&5b!#?1<5`!xKN!#?115^e!#}j~!#RQi!{{+!#JPF!#R-03]O2S5c!#JR8gO2S5d!ve&!s[%3^!#R1N!|:1!$@~k1!#NQ~!zH%!#NCX5c!zM$!#NC;e!#Uw-5_!sN$!vlNi2S!#8=$9!s6$Si2T7!$`P$!$`a$T!w5/O8!$,b~!$,bN5DO2O3S5eQ2lQ5a!#<7Q1Cf0!si$S5fQ5b!#<9@5EQ5_O3S5g!#7w[gQ!#;w$5EQ!#;w'ef0Q5V!#;w1d!t<$JQ5UQ!#;r$!s7$1Xf3fDQ!#Cg%!#;r~!#;rC5e!#;rQ5f!#;r@5EO2S5h!vy\h!#;r@5E!#;r%i!#;W'j!sA-uO2S5k!sA+l!#;rAiQ5k!#;rb5E!xA$w!x~%O2!#;z~!#;zL5e!#;z%m!#;zW5f!vj&n!#;z=l!#;z]j!#;z~!#;zj!|'+!#;zT!#4;$o!#818hO2S5!$v^$!#;z&5E!#;z~!#;z~!#;zKm!#;z]o!#;z@f!#;z/k!#;zR!s+$S!s+$!#;e~!#;e^B!#;e$qQ2lQ5m!#;eWBO2S5rQ5n!#;eACQ5kO3S5s!#7j[s!#;e&CQ!#;e'ff0Q5U!#;e1e!t<$JQ5T!#;e%!s7$1Xf5fEQ!#X{%!#;e~!#;eDq!#;eRr!#;eACO2S5t!vy\t!#;eAC!#;e%u!#;J'v!sA-uO2S5w!sA+x!#;eAuQ5w!#;ecC!xA$!#;e$C!#;e~!#;eOq!#;e%y!#;eXr!vj&z!#;e=x!#;e]v!#;e~!#;ekq!#;e\BO2S5{!#7t8iO2S5|!ve&!#;e%C!#;e~!#;e~!#;eKy!#;e]{!#;e8Q!#TG-5w!#;]~!#;]~!#;]=@!#;]$}Q2lQ5y!#;]W@O2S5~Q5z!#;]AAQ5wO3S60!zF[60!#;]&AQ!#;]'gf0Q5T!#;]1f!t<$JQ5S!#;]%!s7$1Xf7fFQ!#n>%!#;]~!#;]D}!#;]R~!#;]AAO2S61!vy\1!#;]AA!#;]$6!$Xx'63!sA-uO2S64!sA+5!#;]@62Q64!#;]cA!xA$!#;]$A!#;]~!#;]O}!#;]$66!#;]X~!vj&7!#;]<65!#;]\63!#;]~!#;]k}!#;]\@O2S68!#;]8jO2S6!#`d$!#;]'A!#;]~!#;]~!#;]J!zH%!#;]X68!#;]:!#T&,64!#;]~!#;]~!#;]==O2O3S6:Q2lQ6!$kWW5=O2S6;Q67!#;]A>Q64O3S6<!#7b[<!#;]&>Q!#;]'hf0Q5S!#;]1gQ5>Q5KQ5R!#;]%!s7%?f9fGQ!$'\%!#;]~!#;]C6:!#;]Q6;!#;]A>O2S6=!vy\=!#;]A>!#;]%>!#;B'?!sA-uO2S6@!sA+A!#;]A>Q6@!#;]c>!xu$!#;]$>!#;]~!#;]N6:!#;]%B!#;]W6;!vj&C!#;]=A!#;]]?!#;]~!#;]j!|'+!#;]U=O2S6D!#;]8kO2S6E!ve&!#;]%>!#;]~!#;]~!#;]KB!#;]]D!#;]:!#Sz,6@!#;]~!#;]~!#;]=:!#;]$FQ2lQ6B!#;]W:O2S6GQ6C!#;]A;Q6@O3S6H!#7b[H!#;]&;Q!#;]'if0Q5R!#;]1hQ5;Q5LQ5Q!#;]%!s7%<f;fHQ!$A^%!#;]~!#;]DF!#;]RG!#;]A;O2S6I!vy\I!#;]A;!#;]%J!#;B'K!sA-uO2S6L!sA+M!#;]AJQ6L!#;]c;!xu$!#;]$;!#;]~!#;]OF!#;]%N!#;]XG!vj&O!#;]=M!#;]]K!#;]~!#;]kF!#;]\:O2S6P!#;]8lO2S6!$p;$!#;]';!#;]~!#;]~!#;]KN!#;]]P!#;]9!#Sz-6L!#;]~!#;]~!#;]=7!#;]$RQ2lQ6N!#;]W7O2S6SQ6O!#;]A8Q6LO3S6T!#7b[T!#;]&8Q!#;]'jf0Q5Q!#;]1iQ58Q5MQ5P!#;]%!s7$3Cf=fI!s0$!#;]~!#;]GR!#;]RS!#;]A8O2S6U!vy\U!#;]A8!#;]%V!#;B'W!sA-uO2S6!&;c&S6Y!#;]AVQ6X!#;]c8!xu$!#;]$8!#;]~!#;]OR!#;]%Z!#;]XS!vj&[!#;]=Y!#;]]W!#;]~!#;]kR!#;]\7O2S6\!#;]8mO2S6]!ve&!#;]%8!#;]~!#;]~!#;]KZ!#;]]\!#;]:!#Sz,6X!#;]~!#;]~!#;]<3!$Jp$6^Q2lQ6Z!#;]V3DO2S6_Q6[!#;]A4Q6XO3S6`!#7b[`!#;]&!%OV$;Q4Ffkf0Q5P!#;]1jQ54Q5NQ5O!#;]%!s7%5f?fJQ!$lE%!#;]~!#;]D^!#;]R_!#;]A4O2S6a!vy\a!#;]A4!#;]%b!#;B'c!sA-uO2S6d!sA+e!#;]AbQ6d!#;]c4!xu$!#;]$4!#;]~!#;]O^!#;]%f!#;]X_!vj&g!#;]=e!#;]]c!#;]~!#;]k^!#;][!#4;$h!#;]8nO!sj%!#;Z'4!#;Z~!#;Z~!#;ZKf!#;Z]h!#;Z:!#Sw,6d!#P9~!#P9~!#P9=1!#;Z$iQ2lQ6f!#P9W1O2S6jQ6g!#;ZA2Q6dO3S6k!#7_[k!#;Z&2Q!#;Z'lf0Q5O!#;Z+[Q1MfkQ52Q53fAfKQ!%%t%!#;I~!#;IDi!#;IRj!#;IA2O2S6l!vh\l!#;IA2!#;I%m!#;-'n!sA-uO2S6!%3N'6p!#;IAmQ6o!#;Ic2!xd$!#;I$2!#;I~!#;IOi!#;I%q!#;IXj!vj$!#;F=p!#;F]n!#;F~!#;Fki!#O}\1O2S6r!#;F8o!#;F22!#;F~!#;F~!#;FKq!#;F]r!#;F:!#S`,6o!#;Fm6df0O!%kO$D!#a'&!#H0&qg01[OS6sQ5NO1O1O2Q5OO4eO7Q6X!s]4iQ!#]F%qQ6sQ5M!sX'P!sX&L!sX4hQ!#rW%!sX%L!sX'Q!sX&@!sX4gQ!$/h%!sX%K!sX'R!sX&4!sX4fQ!$Dy%!sX%JO1O1S6tO2Q5S!s[%5w!s[4e!s[$CQ!sN%T!sN&k!sN4d!sN$E!sN&U!sN&_!sN4cQ!%+`$!sN%V!sN&!va5bQ!%2i%!t{%G!uU'W!sX%!sK'!%?x,GO2O4ei2U2C!%Xk$Ui2V2C!%[\$Vi2W2C!%[n$Wi2X2C!z2%Xi2Y2C!&`\$Yi2Z2C!%N\$Zi2[2C!&`X$[i2\2C!#8J$\i2]3Cr!&Y?$]f8f7f6f5f4f3f2f1f0O9i2^5mf_rai2_5mf_s0i2`!s/$1i2a!s/$2i2b!s/$3i2c!s/$4i2d!s/$5i2e!s/$6i2f!s/$7n300010!s#$19112^12_12`12a12b12c12d12e12fO4Q4{Q1:Q1!%Cl'g01]2!%;q'^df0O!%9z,O4i2g4errv!uF$gQ5Ig01`Hp,!&@%WJ!&@%0Pf@O=O4g01b9!sxlf>O>g01c!&AuYp,3HvafJfF!t$&4HCANp,4HSEC!t6'!sK$efEp,3brk!s4$lp,4Hlau!tQ%f?OH!#>p'g01e]Q1>!s4%O2S6uQ1A!s4%f2f1!ux$f4S6v!&ff&f3!%y9$_!%bj$O2g01g`!vAZO!vA1UfEf2g01iTS6wQ1TQ!t\-!&_/Ka!'4F$6xO1!s$;S6y!su4a!%Fa0!s8'!sm5S6z!s3/{O4S6|!vS,4f3O4S6}O3S6~Q!u=BaQ!ss070!u\7!&A^3!s2,5!sc/!tv2O1S72!s,%3O4S74Q6}O3!t`:aQ!sR'5!s6&!tK,!v21!t55!s^%6O4S77!t2A!sz;!uM24d!t17!t;/8!vF=!sw8~O1S7!%Kj,S7:!s}7;O4S7<!u:?!v3;:O1S7=!sx5>!tw<!sT'S7?!sW/@O4S7A!tQE!tE%!sa0B!|1N!v'/O1S7CO1S7D!s2%!'@-,S7FO4S7G!t^K!sa0H!ur97DO1S7I!tN1JO4S7K!t5H!sk%!sf2L!ur:aQ7C!sJ'M!sW/NO4S7O!uNK!sa0!%PU3!x~3!sA1!%TB$O1S7QO1S7R!so,S!s|,!s7%TO4S7U!u|M1aQ!sk5V!tm:!zv-!tS/W!sf3XO4S7Y!tSK!sv%!sk$S7Z!sn/[!vd4!sE0\O4S7]!wGJ1a!s/67Q!u11!t+/^Q1cO4S7_!t/%3;!&d2$!s$3S7`!%zz%39O2f1!tU&!#7v-5f4O4S7aO3S7bg01inS7c!tz$?!s+$!#<%%Q1?f0f0i2h1pn200112h000120121121i2i1epB012iS7d!t006f5O4S7ef0O6S7!':E&6{f5O3S7gQ!t==1!t87!t3'h!t307f6O4S7if1O6S7j!t3'yf7O3S7k!s6,8O3S7l!#[_%6y!se$!'D#$f8!#>6$8f9!vZ%m!ty,:O3S7n!&$/+:!sQ%:Q1c!&%^/12Ei2j2lo!tt$j!sW&!tU$!sW$7f8!t&%o!t&,9O3S7p!t`'{!t`+Q6y!t6+f0!s]%q!tQ,;!sA%;!tQ&S7r!tN'k2hi!tN$k!so,9!sT%9Q6{!sT%s!#UA~!#UA:!&vq[6yO2!#Y%0!s[AkQ!'4C'!ug$!#RB%!&1zC!&1MH!'59'S7tO7S7u!#SCF!wQ+0!wQ%0!wQ&!x@,!#EN&!x@+v!#WP0fDf:!#WM+!s\'C!s\%C!s\+!%lvZ!ty$Ef:f0f1!&$Q%!s:'9f0f5!s:'f0!#\^%!s0-i2l2IN!sF$lf0O1!#5I+74Q7a!#5Z-77!s73<!s73A!s73G!s73K!s73O!s73U!s73Y!s73]!s73_!s7%!#6K<x!uM1eO3S7y!uP1e!uP3e!uP3e!uP3e!uP3e!uP3e!uP3e!uP3e!uP3e!uP3e!uP<S7z!yd,!'4M%5!yd&f0!uf-iO3S7{!#7V+7dQ74!#7%+8f7O4S7|!#86$}Q!#57$73!#7%$~!s^-h!s^09f8O4S80f1O6S81!s^'0f9O3S82!s6,:O3S83!#6#%70Q!#7a,!#5~'!uX$S84!tL,<O3S85!uX,<!sQ%<!#7a5!#7[/!tO$!#63$f:!s|%6!s|,;O3S87!tZ'3!~?,70!t0+!#7[%88!tK,=!sA%=!}c'89!tH-k!si,!#8''7!&I\$8:!#7U~!#7Us70!#7U[!ug$!#7U3!#6aN70!#6a+!v]%Q!#6H3F!#6H6E!s\%E!wc+;!#6H`<!#6H5;f0f7!#6H>!#6B77!}3$!#3_0i!#3_2i!#3_2i!#3_2i!#3_2i!#3_2i!#3_2i!#3_2i!#3_2i!#3_<8<!u:1|O3S8=!u=1|!u=3|!u=3|!u=3|!u=3|!u=3|!u=3|!u=3|!u=3|!u=:S8>!y8,!#CL&!#5t37Q80O3S8?!#5t07!#5<+:f9O4S8@f0O6S8AQ!#3P%6!#5<$B!#5t0!s^-;f:O4S8C!#5t$D!s^'5!#40$E!s6,<O3S8F!#4@&!{v,f!#4?,=!uH%G!tL,>O3S8H!uX,>!sQ%>!#5tC5!#4R'f<!s|%I!s|,=O3S8J!tZ'6!}R-5!t0+!#5t&KQ1NQ!&H{&!}0'L!#5m65!#6=+76!sN%M!#5m~!#5mt5!#5m\6!#5mc5!#5m,!v]$!#5m4H!#5m6G!s\%G!wc+N!#5m`>!#5m5=f0f9!#5mS<!}+$!#3E/!s72G!s73K!s73O!s73U!s73Y!s73]!s73_!s7%!#3E8O!u#1@O3S8P!u&1@!u&3@!u&3@!u&3@!u&3@!u&3@!u&3@!u&3@!u&8S8Q!xj,!#PE'!#5G2<Q8CO3S8R!#5G0<!#4g+<f;O4S8S!#5G$TQ!~{&;!#4g$U!#5G0!s^-=f<O4S8V!#5G$W!s^'8!#3[$X!s6,>O3S8Y!#3k&8Q!#5G,!#3j'?!uH%Z!tL,!wF$[!uX,@!sQ%@!#5GC8!#4+'f>!s|%\!s|,?O3S8]!tZ';!}+-8!t0+!#5G&^!tK,A!sA%A!|i+_!#5N68f!'S&$f?Q7!#F^%`!#5N~!#5Nt8!#5N\;!#5Nc8!#5N,!v]$!#5N4J!#5N6I!s\%I!wc+a!#5N`@!#5N5?f0f;!#5NSA!}3$!#390C!#392C!#392C!#392C!#392C!#392C!#392C!#399b!tl1SO3S8c!to1S!to3S!to3S!to3S!to3S!to3S!to3S!to6S8dQ7r!#4j+AQ8VO3S8e!#4j0A!#42+>f=O4S8f!#4j$gQ!~F&@!#42$h!#4j0!s^-?f>O4S8!#bd$8!#bd&7>!~~%k!s6,@O3S8!#bd&7>Q!#4j,!#35'A!u2%m!tL,BO3S8!#bd,B!sQ%B!#4jC>!#3H'f@!s|%o!s|,AO3S8!#b^&7@!|H->!t0+!#4j&qQ7w!#4Q6>!#4y+7!t0&r!#4Q~!#4Qt>!#4Q\@!#4Qc>!#4Q,!v]$!#4Q4L!#4Q6K!s\%K!#4Q's!#4Q`B!#4Q5Af0f=!#4QSG!|r$!~O1V!~O3V!~O3V!~O3V!~O3V!~O3V!~O8t!tY1fO3S8u!t\1f!t\3f!t\3f!t\3f!t\3f!t\3f!t\4S8vQ89!#4'+GQ8iO3S8w!#4'0G!#3K+@f?O4S8x!#4'$y!}_'F!#3K$z!#4'0!s^-Af@O4S8{!#4'$|!s^'B!~?%!#_v'B!#3M$~!~O'BQ!#4',!~N+C!u2$90!tL,DO3S9!+4E'Xf!'i;$fD!#4'CB!~z+fB!s|%!#`b'FfCO3S9!#`b'F!{z-B!t0+!#4'%94Q8;!#4'6B!#iz+7!'b=$95!#4'~!#4'tB!#4'\F!#4'cB!#4',!v]$!#4'4N!#4'6M!s\%M!#4'&96!#4'`D!#4'5Cf0f?!#4'SK!|r$!~<1!#^%2!s72Y!s73]!s73_!s7%!~<297!tF1xO3S98!tI1x!tI3x!tI3x!tI3x!tI3x!tI2S99Q8L!#3]+KQ8{O3S9:!#3]0K!~},BfAO4S9;f0O6S9<!}9'J!~}$9=!#3]0!s^-CfBO4S9>f1O6S9!$Z%&7H!}q%@!s6,DO3S9A!~%'HQ!#3],!~$+E!u2%B!tL,FO3S9C!yl,F!sQ%F!#3]CH!~T+fD!s|%!#^['JfEO3S9E!tZ'J!{T-H!t0+!#3]&FQ8N!#3]6H!#g7+7J!sQ%G!#3]~!#3]tH!#3]\J!#3]cH!#3],J!#3]8P!#3]6O!s\%O!xo$S9HO2S9I!#3``F!#3`5Ef0fA!#3`SO!|u$!~+1{!~+3{!~+3{!~+3{!~+4J!t309;O3S9K!t609;!t62!s72]!s73_!s7%!t6,S9LQ8_!#3:+OQ9>O3S9M!#3:0O!~Z,DfCO4S9N!#3:$O!|n'N!~Z%P!#3:0!s^-EfDO4S9Q!#3:$R!s^'L!}N%S!s6,!~\$!%6P&7LQ!#3:,!}]+G!u2%U!tL,HO3S9V!yI,!'yU$fH!#3:CL!~1+f!#>g%!#\N'NfGO3S9X!tZ'N!{1-L!t0+!#3:&YQ8a!#3:6L!#d\+7N!sQ%Z!#3:~!#3:tL!#3:\N!#3:cL!#3:,N!#3:8R!#3:6Q!s\%Q!#?q'[!#37`H!#375Gf0fC!#37SU!|r$!}n1>!}n3>!}n3>!}n2\!sx1NO3S9]!s{1N!s{3N!s{3N!s{-S9^Q7w!~i,UQ9QO3S9_!~i1U!~1,FfEO4S9`!~i%a!|E'T!~1%b!~i1!s^-GfFO4S9c!~i%d!s^'P!|}%e!s6,!~3$f!}5'PQ!~i-!}4+I!u2%!#Z/'TfJO3S9h!xx,J!sQ%J!~iDP!}`+fH!s|%i!s|,IO3S9j!tZ'T!z`-P!t0+!~i'kQ8s!~i7P!#aw+7T!sQ%l!~i~!~ivP!~i]T!~idP!~i-T!~i9T!~i7S!s\%S!xo&!~faJ!~f6If0fE!~fTY!|o$!}X1Q!}X3Q!}X0m!se1`O3S9n!sh1`!sh3`!sh+S9oQ8;!~@,YQ9cO3S9p!~@1Y!}`,HfGO4S9q!~@%r!{t'X!}`%s!~@1!s^-IfHO4S9t!~@%u!s^'V!|T%v!s6,!}b$w!|d'VQ!~@-!|c+K!u2%x!tL,LO3S9y!xO,L!sQ%L!~@DV!}7+f!#I5%z!s|,KO3S9{!tZ'X!z7-V!t0+!~@'|Q96!~@7V!#_f+7X!sQ%}!~@~!~@vV!~@]X!~@dV!~@-X!~@9V!~@7U!s\%U!~@hL!~@6Kf0fG!~@T]!|o$!}E1c!}E-~!sR1qO3S:0!sU1q!sU&S:1Q8N!}r,]Q9tO3S:2!}r1]!}:,JfIO4S:3!}r$:!$@L'\!}:$:5!}r1!s^-KfJO4S:6!}r$:7!s^'[!|-$:8!s6,LO3S:9!|>'[Q!}r-!|=+M!u_$::!tL,NO3S:!x%-N!sQ%N!}rD[!|i+fL!s|%!#WW'\fMO3S:=!tZ'\!yi-[!t0+!}r&:>Q9I!}r7[!#]U+7\!sQ%?!}r~!}rv[!}r]\!}rd[!}r-\!}r9X!}r7W!s\%W!}rhN!}r6Mf0fI!}rT_!|o$!}2&@!s?0:3O3S:AQ3;Q8a!}I,_Q:6O3S:B!}I1_!|i,LfKO4!}F%C!zz&1c!|f%D!}F1!s[-MfLO4!}C%!$=1'^!{W%F!s6,!|e$G!{g'^Q!}C-!{f+O!{;%H!tI,PO3S:I!wR,P!sQ%P!}CD^!|:+f!#R2$:J!s|,OO3S:K!tZ&1c!y:-^!t0+!}C'LQ9[!}C7^fOO2Q9HO2S:!$=$~!$=$u^!}<37t!|b[^!|b,!wX%!|b5Z!|b7Y!s\%Y!|bhP!|b6Of0fK!|bJ3;!|8$sf0n!%$f&0!sE,n21!s<'211!%%1&!sF01!sF11!sF~!sF~!sF~!sFUQ6wQ6~Q7`g01jKS:N!$jE%40O2S:OQ:!$?I$_f4g01jl!sA%f0O3S:!,#M&kQ:P!%5?$kI!sF,O1O2S:Qf4O2O2i2m1c!tY$mg01kfS:RO3f1Q7bQ7fQ7gQ7jQ7kQ!$jZ17mQ7nQ:NQ!tV/;Q!tG':Q!$Z0$!s~%Q:R!+GR/!#4V&7oQ!$iw17q!sz3<!sz/<!sz2S:S!#4F/7sg01mZS:TQ6yQ6{Q37f:f0O!%3&$!$cjY!wm,Q!$a@$7yQ7z!tv36!tv/6!tv2f0Q7{Q7}Q7~Q81Q82Q!$]f184Q85!sy3=!sy/=!vmE86Q!$]1188!sz3>!sz/>!vm4U!vm08:Q:TQ70Q73Q37f<!vh-!$X2b!$Uy$8=Q8>!tq38!tq/8!vh58?Q8AQ8BQ8DQ8EQ!$RZ18GQ8H!sy3?!sy/?!vhFIQ!$Q}18K!sz3@!sz/@!vh4V!vh1M!vh$5Q76Q37f>!vh-!$M,b!$K/$8PQ8Q!tq3:!tq/:!vh6RQ8TQ8UQ8WQ8XQ!$G{18ZQ8[!sy3A!sy/A!vhF\Q!$GF18^!sz3B!sz/B!vh4W!vh1`!vh$8Q7;Q37f@!vh-!$BGb!$@\$8cQ8dQ:Sf0Q8eQ8gQ8hQ8jQ8kQ!$=O18mQ8!#5Y3C!uB/C!v>FoQ!$<r18!#5Y3D!sz/D!v>4X!v>1r!v>$>Q7@Q37fB!v>-!$84b!$6\$8uQ8vQ:Uf0Q8wQ8yQ8zQ8|Q8}Q!$3b190Q91!uB3E!uB/E!v>E92Q!$3,194!sz3F!sz/F!v>4Y!v>095!v>$BQ7FQ37fD!v>-!$-Gb!$,&$98Q99Q:Vf0Q9:Q9<Q9=Q9?Q9@Q!$&C19BQ9C!uB3G!uB/G!v>FDQ!$%f19F!sz3H!sz/H!v>4Z!v>1G!v>$HQ7JQ37fF!v>-!#|}b!#{s$9KQ9LQ:Wf0Q9MQ9OQ9PQ9RQ9SQ!#yG19UQ9V!uB3I!uB/I!v>FWQ!#xj19Y!sz3J!sz/J!v>4!#Li09Z!v>$LQ7NQ37fH!v>-!#t+b!#s5$9]Q9^Q:Xf0Q9_Q9aQ9bQ9dQ9eQ!#pt19gQ9h!uB3K!uB/K!v>FiQ!#p?19k!sz3L!sz/L!v>4\!v>1l!v>$PQ7TQ37fJ!v>-!#k\b!#jx$9nQ9oQ:Yf0Q9pQ9rQ9sQ9uQ9vQ!#hr19xQ9y!uB3M!uB/M!v>FzQ!#h=19|!sz3N!sz/N!sz5!v;-}!v;$VQ7XQ37fL!v;-!#cWb!#c-$:0Q:1Q:Zf0Q:2Q:4Q:5Q:7Q:8Q!#a;1::Q:;!u?3O!u?/O!v;E:<Q!#`^1:!#CT3P!sz/P!v;?:?!v;$[Q7\Q37fN!v;-!#[xb!#[b$!#[T$:[f0Q:BQ:CQ:DQ:EQ:FQ!#Z31:HQ:I!u?3Q!u?/Q!v;FJQ!#YV1:L!sz3R!sz/R!v;@!#Do$^Q1cQ37fP!v;-!#UQh:\!#UQ~!#UQ~!#UQ~!#UQ~!#UQ>O!+7e$!xl%l!s+$!sZ%!+aS$jg01oSQ6vfPO2eg021D!%Z}n=i2n3SOK!yA$ni2o2F!%e:$oi2p2S!%e:$p!y_-!%@E$L!+/4$n20!uH'12112H!uf'!sR%p!sL'1!sL-!s/%!sx$0i2q3ST!s3%qi2r3AGv!s3$ri2s4AGhi!s4$si2t2A!+<-$ti2u2FG!t-$ui2v2F!vX%v!t:+0!t:3!+cA9;O5ei2w4SPa!w=%wi2x4SP!%AP%x!uY+!sw4!uY%i2y4SP!%CN%y!sT=i2z1!uL%zi2{2MF!sW${i2|2FM!s2$|i2}1!s1%}o").
Qed.

(* [comment removed for export] *)
(* a worker port727 (): the model after the openat is a worker's PilotOOM model1g over the launch (model0 =
   Run.init_config's with_vdso over init_model, tid set, fd 3 inserted); brk / mbase moved up. The launch's channel
   reader (Hcr) is minv's last conjunct, which KLink's KL_init reads. *)
Variables (content : list byte).
Hypothesis Htid : 0 < bv_unsigned tid < 2 ^ 22.
Hypothesis Hbrk : valid_brk psegs brk.
Hypothesis Hcr : in_channel_reader inp = true.
Variables (AI AIm : nat -> list bptr -> PState -> Model -> Prop) (j0 : nat).
Hypothesis RMF : rule_malloc_first AI j0.
Variables (fde : FdEntry) (G : PState -> Model -> Prop).

Abbreviation MODEL1g := (S8PilotOOM.model1g sp0 inp rdraw tid brk mbase fde).
Hypothesis GOK : frame_ok G.
Hypothesis GM1 : forall s, G s MODEL1g.
Hypothesis MINV1 : minv MODEL1g.

Lemma first_malloc_gen : forall (A K : ShapeAlg.TSet) (R : bvmap 5 word) (M : word -> option byte) (pp : word),
  OP.getr R 1 = Z_to_bv 64 0x14928 -> OP.getr R 2 = Z_to_bv 64 (SP - 128) ->
  OP.getr R 3 = Z_to_bv 64 0x10800 -> OP.getr R 4 = Z_to_bv 64 0x73030 ->
  OP.getr R 8 = Z_to_bv 64 2 ->                          (* [comment removed for export] *)
  OP.getr R 10 = Z_to_bv 64 65536 -> OP.getr R 18 = pp ->
  OP.getr R 20 = Z_to_bv 64 3 -> OP.getr R 21 = Z_to_bv 64 65536 ->
  OF.frame_mod mem0 M [(Z_to_bv 64 (SP - 8388608), 8388608)] -> OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8World.main_frame SP M ->
  A [] -> K [] ->
  (* [comment removed for export] *)
  (forall (M' : word -> option byte) (s' : PState) (mo' : Model)
          (y1 y5 y6 y7 x8 x9 y11 y12 y13 y14 y15 y16 y17 x18 x19 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31 : word),
     rd_base SP tid M' -> RHEAP s' [] M' -> OWN [] G s' mo' ->
     realizes (run_segments psegs rc_inp rc_sp rc_mb) (mkCfg (MS (mkR y1 (Z_to_bv 64 (SP - 128)) (Z_to_bv 64 0x10800) (Z_to_bv 64 RATP) y5 y6 y7 x8 x9
                                    (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17 x18 x19 (Z_to_bv 64 3) (Z_to_bv 64 65536)
                                    x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                               bvmap_empty (Z_to_bv 64 0x14b7c) fc0 None M' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))) mo') A) ->
  (* [comment removed for export] *)
  (forall (pb : bptr) (buf : Z) (M' : word -> option byte) (s' : PState) (mo' : Model)
          (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 x24 x25 x26 x27 y28 y29 y30 y31 : word),
     rd_inv SP tid content G pb buf 65536 0 M' s' mo' -> AI j0 [pb] s' mo' ->
     (forall a : word, SP <= bv_unsigned a -> M' a = mem0 a) ->
     realizes (run_segments psegs rc_inp rc_sp rc_mb) (mkCfg (MS (mkR y1 (Z_to_bv 64 (SP - 128)) (Z_to_bv 64 0x10800) (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 2) (Z_to_bv 64 buf)
                                    y10 y11 y12 y13 y14 y15 y16 y17 pp (Z_to_bv 64 0) (Z_to_bv 64 3) (Z_to_bv 64 65536)
                                    (Z_to_bv 64 0x22f29) (Z_to_bv 64 buf) x24 x25 x26 x27 y28 y29 y30 y31)
                               bvmap_empty (Z_to_bv 64 0x149a0) fc0 None M' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))) mo') K) ->
  realizes (run_segments psegs rc_inp rc_sp rc_mb) (mkCfg (OP.mkst (fx := OP.fx0) R (Z_to_bv 64 0x194cc) M (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))) MODEL1g) K.
Proof.
  intros A K R M pp G1 G2 G3 G4 G8 G10 G18 G20 G21 FM MF HA0 HK0 KNULL KSOME.
  destruct Hvsp as (SPlo & SPhi & SPal). unfold sp_window_lo, sp_window_hi in *. fold SP in SPlo, SPhi, SPal.
  pose proof (rd_base_at_call M FM MF) as BASE.
  assert (AG : forall a : word, bv_unsigned a < 0x94000 -> M a = mem0 a).
  { intros a Ha. destruct FM as [FE _]. apply FE. cbn [OF.outside]. split; [|exact I]. unfold OF.in_rng. rewrite unsigned_lit by lia. lia. }
  assert (AGhi : forall a : word, SP <= bv_unsigned a -> M a = mem0 a).
  { intros a Ha. destruct FM as [FE _]. apply FE. cbn [OF.outside]. split; [|exact I]. unfold OF.in_rng. rewrite unsigned_lit by lia. lia. }
  assert (AGv : forall a : word, bv_unsigned a < SP - 8388608 -> M a = mem0 a).  (* a worker (A1) route (A) *)
  { intros a Ha. destruct FM as [FE _]. apply FE. cbn [OF.outside]. split; [|exact I]. unfold OF.in_rng. rewrite unsigned_lit by lia. lia. }
  pose proof (main_entry_RHEAP sp0 inp mbase rdraw tid regs0 mem0 Hva SPlo ME HCAN HATOP M AG AGv) as [HH _].  (* a worker (A1) route (A): + AGv *)
  (* [comment removed for export] *)
  apply rz_mkR. unfold mkR_of.
  rewrite (G1 : reg_get R (Z_to_bv 5 1) = _), (G2 : reg_get R (Z_to_bv 5 2) = _), (G3 : reg_get R (Z_to_bv 5 3) = _),
          (G4 : reg_get R (Z_to_bv 5 4) = _), (G8 : reg_get R (Z_to_bv 5 8) = _), (G10 : reg_get R (Z_to_bv 5 10) = _),
          (G18 : reg_get R (Z_to_bv 5 18) = _), (G20 : reg_get R (Z_to_bv 5 20) = _), (G21 : reg_get R (Z_to_bv 5 21) = _).
  forget_regs R. clear G1 G2 G3 G4 G8 G10 G18 G20 G21.
  pose proof BASE as [ST UP FRM (errv & ERR) MI AUX IMG TIDC].
  (* a worker port727 (): the launch's mmap base is in Linux's band (a worker's S0PilotOOM mbase_lo). *)
  assert (Hmb : mmap_base_min <= bv_unsigned mbase).
  { destruct Hlau as (_ & _ & Hb). exact (proj1 (MmapBase.valid_launch_base_sv48_in_band _ _ Hb)). }
  assert (HOWN : OWN [] G (ps_init (reservedZ psegs ++ RunHit.vdso_resvZ rc_inp rc_sp rc_mb) ATOP) MODEL1g).  (* a worker (B1) *)
  { apply (OWN_init_vm G MODEL1g brk mbase sp0 S8PilotOOM.LIM inp);
      [reflexivity | reflexivity | exact MINV1 | reflexivity | exact Hbrk | | | exact Hmb | exact Hcr | apply GM1].
    - unfold sp_window_lo, sp_window_hi. fold SP. lia.
    - rewrite HATOP. reflexivity. }
  (* a worker port727 (): the malloc call's stack bound is the ruled window's low end SP - 6144513 (>= ATOP). *)
  lazymatch goal with |- realizes _ (mkCfg (MS ?RR _ _ _ _ _ _) _) _ =>
    eapply (RMF RR M MODEL1g G (SP - 6144513) SP errv brk S8PilotOOM.LIM A K) end.  (* a worker (A1) route (A): mbase sp0 inp = the RunCtx's *)
  1:{ apply call_pre_intro.
      - exact HH.
      - exact HOWN.
      - exact GOK.
      - exact AUX.
      - simp_regs; rewrite unsigned_lit by lia; lia.
      - simp_regs; rewrite unsigned_lit by lia; exact ST.
      - rewrite HATOP. fold SP. lia.
      - simp_regs; rewrite unsigned_lit by lia; unfold RMALLOC_STACK; lia.
      - simp_regs; rewrite rerrno_lit'; exact ERR.
      - exact MI.
      - simp_regs; reflexivity. }
  1: simp_regs; reflexivity. 1: reflexivity. 1: reflexivity.
  1: unfold S8PilotOOM.LIM; rewrite MmapSim.source_alloc_limit_val; lia.
  1: exact HA0. 1: exact HK0.
  intros R' M' mo' s' r MR OR HAI.
  destruct MR as (KEPT & MI' & ST' & [errv' ERR'] & AUX' & HP & _ & _ & HR).
  revert HP ST' ERR'. simp_regs. rewrite !unsigned_lit by lia. rewrite rerrno_lit'. intros HP ST' ERR'.
  assert (BASE' : rd_base SP tid M')
    by (eapply rd_base_heap; [exact BASE | exact HP | lia | exact MI' | exact ST' | exact ERR' | exact AUX']).
  destruct r as [q|]; cbn [own_ret] in OR.
  2:{ (* [comment removed for export] *)
    destruct HR as [Ha0 HH'].
    pose proof OR as [(L' & _ & HKL' & _) _].
    pose proof (kl_halt _ _ _ HKL') as Hh'.
    pose proof (ns_nolazy _ _ _ _ _ _ _ (nodes_sound (run_segments psegs rc_inp rc_sp rc_mb)) mo' (kl_minv _ _ _ HKL')) as Hl'.
    use_kept KEPT. rewrite Ha0. forget_regs R'.
    rewrite ret_pc_even by (first [lia | reflexivity]).
    apply rz_evt; [exact Hh' | exact Hl' |].
    step. if_true. apply evt_done.
    eapply KNULL; [exact BASE' | exact HH' | exact OR]. }
  (* [comment removed for export] *)
  destruct HR as (nb & junk2 & Ha0 & _ & HH' & NBLK & _).
  pose proof OR as [(L' & _ & HKL' & _) _].
  pose proof (kl_halt _ _ _ HKL') as Hh'.
  pose proof (ns_nolazy _ _ _ _ _ _ _ (nodes_sound (run_segments psegs rc_inp rc_sp rc_mb)) mo' (kl_minv _ _ _ HKL')) as Hl'.
  pose proof (RHEAP_block_range_proof _ _ _ (q, nb, 65536) HH' ltac:(left; reflexivity)) as (N1 & N2 & N3 & N4 & N5).
  cbn [blk_addr blk_size fst snd] in N1, N2, N3, N4, N5.
  (* [comment removed for export] *)
  assert (ABOVE : forall a : word, SP <= bv_unsigned a -> M' a = mem0 a).
  { intros a Ha. rewrite <- (AGhi a Ha). pose proof (bv_unsigned_in_range _ a) as UA. change (bv_modulus 64) with (2 ^ 64) in UA.
    destruct (HP (bv_unsigned a) UA ltac:(left; lia)) as [E _]. unfold wa in E. rewrite Z_to_bv_bv_unsigned in E. exact E. }
  use_kept KEPT. rewrite Ha0. forget_regs R'.
  rewrite ret_pc_even by (first [lia | reflexivity]).
  apply rz_evt; [exact Hh' | exact Hl' |].
  step.
  lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    let C := fresh "C" in assert (C : c = false);
    [ unfold bv_eqb; rewrite !unsigned_lit by lia; apply Z.eqb_neq; lia | rewrite C; cbv iota; clear C ] end.
  do 5 step.
  if_true. do 2 step. apply evt_done.
  eapply KSOME; [|exact HAI | exact ABOVE].
  constructor.
  - exact HH'.
  - exact OR.
  - exists junk2. split; [exact NBLK | reflexivity].
  - lia.
  - exact BASE'.
Qed.
End FRONTB.

(* [comment removed for export] *)
Section FRONTF.
Context {rc : runConstT}.
(* a worker port727 (): as FRONTB, over the launch input. The read loop's AmbIn and file system are the
   launch's: stdin0 = ModelAmb.amb_of inp (the run's vDSO run inside, a worker's ModelAmb edition), fs0 = in_fs inp;
   MODEL1 (a worker's model1g over the launch) is then RS.modelG's model by conversion (ModelAmb init_model_amb). *)
Variables (sp0 : word) (inp : ProcInput) (mbase : word) (rdraw : EntryDraw) (tid : word).
#[local] Instance RC_a1_2 : RunCtx := mkRunCtx inp sp0 mbase.  (* a worker (A1) tool *)
Local Notation av := (in_argv inp) (only parsing).
Local Notation ev := (in_envp inp) (only parsing).
Variables (regs0 : bvmap 5 word) (mem0 : word -> option byte).
Hypothesis Hva : valid_argv av.
Hypothesis Hve : valid_envp ev.
Hypothesis Hvsp : valid_sp sp0.
Hypothesis ME : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8Startup.main_entry sp0 inp mbase rdraw tid regs0 mem0.
Hypothesis HCAN : CAN = DrawDefs.canary_w rdraw.
Hypothesis HSEC : SECRET = bv_unsigned (DrawDefs.secret_w rdraw).
Hypothesis HATOP : ATOP = bv_unsigned sp0 - 8388608.
Variable brk : word.
Hypothesis Hvl : valid_launch inp.
Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp0 brk mbase rdraw) inp.
Local Notation stdin0 := (ModelAmb.amb_of inp (vdso_run_init (ed_vdso rdraw))) (only parsing).
Local Notation fs0 := (in_fs inp) (only parsing).
Variables (path : list byte) (content : list byte).
Hypothesis Hfile : fs_lookup fs0 path = Some content.
Hypothesis Htid : 0 < bv_unsigned tid < 2 ^ 22.
Hypothesis Hbrk : valid_brk psegs brk.
Hypothesis Hcr : in_channel_reader inp = true.
Variables (AI AIm : nat -> list bptr -> PState -> Model -> Prop) (j0 : nat).
Hypothesis RMF : rule_malloc_first AI j0.

Let SP := bv_unsigned sp0.
Abbreviation MODEL1 := (S8PilotOOM.model1g sp0 inp rdraw tid brk mbase (FdFile path (Z_to_bv 64 0))).
Abbreviation GRD := (G_rd path stdin0 fs0 tid).

Lemma model1_G_rd : forall s, GRD 0 s MODEL1.
Proof. intros s. unfold G_rd. reflexivity. Qed.

Lemma first_malloc_rz : forall (A K : ShapeAlg.TSet) (R : bvmap 5 word) (M : word -> option byte),
  OP.getr R 1 = Z_to_bv 64 0x14928 -> OP.getr R 2 = Z_to_bv 64 (SP - 128) ->
  OP.getr R 3 = Z_to_bv 64 0x10800 -> OP.getr R 4 = Z_to_bv 64 0x73030 ->
  OP.getr R 8 = Z_to_bv 64 2 ->
  OP.getr R 10 = Z_to_bv 64 65536 ->
  OP.getr R 20 = Z_to_bv 64 3 -> OP.getr R 21 = Z_to_bv 64 65536 ->
  OF.frame_mod mem0 M [(Z_to_bv 64 (SP - 8388608), 8388608)] -> OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8World.main_frame SP M ->
  A [] -> K [] ->
  (* [comment removed for export] *)
  (forall (M' : word -> option byte) (s' : PState) (mo' : Model)
          (y1 y5 y6 y7 x8 x9 y11 y12 y13 y14 y15 y16 y17 x18 x19 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31 : word),
     rd_base SP tid M' -> RHEAP s' [] M' -> OWN [] (GRD 0) s' mo' ->
     realizes (run_segments psegs rc_inp rc_sp rc_mb) (mkCfg (MS (mkR y1 (Z_to_bv 64 (SP - 128)) (Z_to_bv 64 0x10800) (Z_to_bv 64 RATP) y5 y6 y7 x8 x9
                                    (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17 x18 x19 (Z_to_bv 64 3) (Z_to_bv 64 65536)
                                    x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                               bvmap_empty (Z_to_bv 64 0x14b7c) fc0 None M' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))) mo') A) ->
  (* [comment removed for export] *)
  (forall (pb : bptr) (buf : Z) (M' : word -> option byte) (s' : PState) (mo' : Model)
          (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 x18 x24 x25 x26 x27 y28 y29 y30 y31 : word),
     rd_inv SP tid content (GRD 0) pb buf 65536 0 M' s' mo' -> AI j0 [pb] s' mo' ->
     realizes (run_segments psegs rc_inp rc_sp rc_mb) (mkCfg (MS (mkR y1 (Z_to_bv 64 (SP - 128)) (Z_to_bv 64 0x10800) (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 2) (Z_to_bv 64 buf)
                                    y10 y11 y12 y13 y14 y15 y16 y17 x18 (Z_to_bv 64 0) (Z_to_bv 64 3) (Z_to_bv 64 65536)
                                    (Z_to_bv 64 0x22f29) (Z_to_bv 64 buf) x24 x25 x26 x27 y28 y29 y30 y31)
                               bvmap_empty (Z_to_bv 64 0x149a0) fc0 None M' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))) mo') K) ->
  realizes (run_segments psegs rc_inp rc_sp rc_mb) (mkCfg (OP.mkst (fx := OP.fx0) R (Z_to_bv 64 0x194cc) M (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))) MODEL1) K.
Proof.
  intros A K R M G1 G2 G3 G4 G8 G10 G20 G21 FM MF HA0 HK0 KNULL KSOME.
  (* a worker port727 (): minv's channel-reader conjunct is the launch's (ia_channel_reader of amb_of inp). *)
  assert (MINV : minv MODEL1).
  { apply (minv_modelG path stdin0 fs0 tid ltac:(rewrite Hfile; discriminate) Htid Hcr 0).
    destruct Hvsp as (SPlo & SPhi & _). cbn [vm_init_sp]. exact (conj SPlo SPhi). }
  eapply (first_malloc_gen sp0 inp mbase rdraw tid regs0 mem0 Hva Hve Hvsp ME HCAN HSEC HATOP brk Hvl Hlau content
            Hbrk Hcr AI j0 RMF (FdFile path (Z_to_bv 64 0)) (GRD 0) (frame_ok_G_rd path stdin0 fs0 tid 0) model1_G_rd MINV
            A K R M (OP.getr R 18));
    try eassumption; try reflexivity.
  intros pb buf M' s' mo' y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 x24 x25 x26 x27 y28 y29 y30 y31 RI HAI _.
  eapply KSOME; eassumption.
Qed.
End FRONTF.
