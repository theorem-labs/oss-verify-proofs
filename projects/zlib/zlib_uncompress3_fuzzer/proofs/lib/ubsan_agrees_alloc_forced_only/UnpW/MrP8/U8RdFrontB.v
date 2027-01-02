(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx. (* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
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
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.StoreOk OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Frame OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeAlg OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ModelAmb OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.DrawDefs OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8ReadBase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8ReadStage OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8World OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8Startup OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupFacts OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8PilotOOM.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Walk Arr SysStep ITree Nodes InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import PState. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import KInv. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import KLink. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import KEv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.ProgDeps. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM13. Import MM13. Import MM13.MallocBlocks. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM12. Import MM12. Import MM12.Malloc_iface. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM02. Import MM02. Import MM02.Malloc_ifaceP.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import PImg RMallocRep RMallocTree RMalloc_iface RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require RunHit.  (* a worker (A1) miss kit *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Mr.MrFeasNull OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Mr.MrRoom OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Mr.MrRulesU8.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP8 Require Import U8HeapPre U8HBase U8HConv U8TrTail U8MainPreH U8RdLib U8RdInv U8RdRules.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_U8RdFrontB () := KReplay.lz_vm "#$-BI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C;9OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW4MrP87U8HBase2OF9frame_modK!tb;4list02!u&<4prod00I!vZ=Z!vx/!sd81C!wc@7Z_to_bvC56Stdlib6ZArith6BinInt1Z3sub!x'>Z!w^/!uU81I9!w7y7U8World:main_!w4$!xL~MrP8:U8RdFrontB6FRONTB7RC_a1_1!x125Logic3and00!vx<2leC4ELinuxProcessSemantics?!s<25State<sp_window_lo!xEA;bv_unsigned!t3\hi!uM82eq!uL>6modulo!yI@1I:!}:~7U8RdInv7rd_base!~Q~!~Q27outsideC8!t>t7StoreOk9mem_grows!yn>t!#6%F1K!zr<1C!sA8not!vh~!vh06in_rng!z>84True00!tr88eq_ind_r!#4~<addC!#4@t6Common7RunDraw:atop_range!t;v3Lib8RunConst4ATOPK!}_;1C4!v#&9micromega9SatDivModCZ_mod_nonneg!s,&!vX<7div_mod!vy=mul!sC=di!#9[<=mod_pos_bound!sMAneg!sM25!uL$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!z#=1!x/z9LiaTuning9zify_doneI!ws5:ZM!s1';!v,%!tQ$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!#3d-!#8O53!t6K!#?C<3nat!sEC1!vBN1I!#@U@!w676VarMap1t!uG8!sD,1!sD@2I!sD?!tF75Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!u`8!t|34K!t|L1!y}>5PExpr!{BF3Op2!#;43!uO3!sF=!#JW&2!uQF5!t~E1!t~I3!t<F3!sqI!tcF4!t<F7!yP<8B!sJ&!sH6!|}-CZ!sT$Checker_sou!z,?bool!#LK>!sF$1!t@A=!t@0!sR6!|u&4f!{`5!#8Q$5False00!#8Ry6M!#HB$!#Hy&_lit!#;D;>pow_pos!#=>B3pow!sC<:pow!sg&!y,E7!sIE3C:!#N/~U8MainPreH6me_stk!wOz5Frame3stk!#MDJ3Run<run_segments!v#{7PlainU84PImg5psegs!#J~u6RunCtx6rc_inp!xC~!xC0!#SE&!uG}5rc_sp!t-~rc_mb!zT~me9stk_carve!#4p5;ZifyClasses;rew_iff_re!#H9<6of_nat!sqB5mkrel!#My8!t0%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#D<?0!#Wt9x!#8,{4Step8rw_cellsI!y;zCells4cell00K!t2~!t2&5!#UZ~!#UZ,S=store_ok_mono!wiz3Mem2waC!#c&y9U8StartupGmain_entry_!uO+win!}_34Znat5Nat2Z9i!#>&'!#:3I>Riscv!sE+8!t7'K!#_V~!#_V31C!t=~!y8$ConvAwr_at_of!vm+!#XS9x!t_~!t_&!uv$!#hV$!~I$C!#ii~rld!}@$!w+~!w+,=!#4l&_cons!#3e~!#3e%!#bZ86!#`f$!ui~!ui,@!ui&8_of!s/$C!ul~s5csize!#Dk~inU8:RM!sG$Rep6RERRNO!x9~!x9'2!#Du~!#Du-8me_errno!t?~!t?0:me_mem_inv!uZ~!uZ4rauxv!#A@'5Lists4List2In!#59~!#59'6rd_ivs!uj~!uj0;me_none_gen!#CC8or!#lw97f_equal!s],!vM%7ListDef6Forall!sd4!#Db,fst!sC=snd!#83z>!#>r'Facts<D_!#9O,!w@~!#z}-@!#8B$!#t~%_iv!#6x~!#C{';pristine_in!#VV~!#VV2tid".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* kitfix4 alias stage: Module SS := OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8Startup expanded *)
(* kitfix4 alias stage: Module SF := OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupFacts expanded *)
(* kitfix4 alias stage: Module W0 := OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8World expanded *)

(* [comment removed for export] *)
Lemma cells_outside_iv : forall lo hi : Z,
  forallb (fun c : Z * nat => (hi <=? fst c) || (fst c + Z.of_nat (snd c) <=? lo)) OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupFacts.D_main_cells = true ->
  forall a : Z, lo <= a < hi -> Forall (fun c : Z * nat => a < fst c \/ fst c + Z.of_nat (snd c) <= a) OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupFacts.D_main_cells.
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
Hypothesis ME : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8Startup.main_entry sp0 inp mbase rdraw tid regs0 mem0.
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
  OF.frame_mod mem0 M [(Z_to_bv 64 (SP - 8388608), 8388608)] -> OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8World.main_frame SP M ->
  rd_base SP tid M.
Proof.
  ltac2:(KReplay.run1z (kr_t_U8RdFrontB ()) [] "#,m>p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;Q10Q11Q15!sY%;O1S1<pB1000g002]p,4mem0f0g004OS1=g004oS1>Q!sg$5OS1?O2S1@g005mS1AQ1:Q1?g006MS1BQ19g0073S1Cp,2SPg007PS1DQ!u14!s%F!u2$EO1!s$AS1FO1S1GO2S1HO2S1IQ1GO4g007nS1JQ1@O1O3S1KO3g008NS1Lg00:;S1M!tq$f1O3p,4Hvspg00<2S1Ng00<MS1Og00<ig00=dS1PQ19p,3sp0O2S1QO2S1RQ1NQ1OQ1Qg00>NO2S1Sg00?IS1T!v2%?cS1UQ1QQ1DQ!w[%VO2S1Wg00@CS1XO3S1YO2S1ZO2!ss$RQ1Zg00@aS1[Q!to$rc!tt$p,3tidf4O5f0!sM%!sV$SQ1YQ!sQ98!sQ%!sH%N!x,%BPS1\f0Q1KO2S1]Q1TQ1<f=f1O1!xg'1O1O3!y#%i201apB1120g00D@S1^!sL';O2!tE:<O5f:!y'$!t,'?!t,:!t$%Q!s{,>O2!tu%EeS1_Q!w9$f!w5$`Q!yYIg00FAS1a!s4$!s++4!y=%b!s,%c!ycAdO2S1ef3f1g00FfS1fg00GAS1gg00GZf1Q!yw%3O1S1hg00IIS1ig00IeS1jQ1?Q1H!s+$g!y4%f0!u?&2O2S1kO2Q1_Q1kg00JCS1lf0Q1GO2!s$$1i211zpB0121S1mg00J`S1n!w%$O1!z''!|ZY!s%5a!s%:!sA>!s%5!#4$%oO1S1p!vq;q!s?9!s$OS1rg00LMS1s!v,&O2!v+$!s5'!v6~!v6&aQ1qO1S1t!t|E!s$AS1uO2S1vO2S1wg00N2S1x!yI$QO2!|B$?!|_$Q1QO3S1yeS1zQ1yg00NLS1{!sB&VO2S1|!uz$X!s9$!v/&X!sA&}!s4'U!sW/~O2S20!}6+000S21g00O=S22!sO-23!{#$T!te$VQ1XO3S24O1S25!tp0lg00O^S26Q1Vg00P;S27!sm/8O2Q1~O2!~R'S29g00PXS2:!sM/;!{{$!u1&2<Q1NQ20!s:$~!s:$O2!se'=g00Q?S2>!se/?!sQ$!tu$2S2@!|8$!s7%~!v4&~!sB$!sm,Ag00QfS2B!sm/CQ24!uj&28!uj$!sU'Dg00RLS2E!sU/F!sU,1~!wI%!sW+Gg00S2S2Hg00SNS2I!s_/JeS2KQ2Jp-0p-0!sf$!s%+=g00U9S2Lg00UeS2Mg00VQS2N!#9G$W:S2O!s1&c!s-%XD!}=%2S2Pg00XbS2Q!s@%YKS2RQ!s%-g00YjS2S!zF&2TO1S2UO1S2!tf$WO3Q!t7$Q!sh$Q2UO2S2X!s:1TO2!s71RQ!sw$2S2Y!s9'SO2S2ZO3O3S2[O3O3g00ZIS2\O2Q1JQ2LO1!s:$[5S2]!s5$g00[US2^!se$^!u5%\3S2_Q1?O1f2g00\QS2`Q1?f4O2S2aO4f1!sQ%Q!s=%3O2S2bf4Q!s[&O4O4g00\oS2c!s7$g00]MS2dg00^1S2e!s;'^\S2fg00_;S2gQ2gg00_[S2hg00`;S2iQ!sQ&Q2fQ!sG$Q!sB%_S2j!tx%aJS2k!x,$!tS$lg00amS2mQ!s<&2!#6&,2nO2S2o!tj$bTS2pO7g00c4S2qQ2gO1Q2d!t?:cVS2r!sB7Q!tr9Q!tm'd:S2s!tW$rO2S2tg00d]S2u!tm'!#8C$!tm&vO2S2wO4Q!th&eDS2x!t,7f6O6O7Q!u,A!ti@!v=-!{#&yg00ehS2zQ!u#&dO2S2{!t\&!t:a!sw%!#8tj!s%;!#8ld2|O2S2}Q2uQ2l!up&S2~!usawQ2mg00fOS30!s7$o!v/'GO2S31O3!w&2g00g2S32!s{9!zEUQ!tF&lQ31O3S33!uV$y!uV'34Q!y|:7O6O7O6O8!s$'g00gV!sQ,hO2S35g00h8f0f2Q1xg00hjS36g00iJS37O2S38Q1TQ!s9%jf0f2O2Q37O3dg00jV!u~$Xf!u{$S39i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x3!s4$7i284__x4!s4$8i294__p!s^%9i2:4__p!s^%:!#8h6TQ1?f0f3O3!#D8&rf3O2f5O2Q1_f3!|;%3:Q1OQ2|f3!#?2&f6Q1Cf7!#E=$3S3;!se'Cf5!s;$f6O2f:O2g00k5S3<!#>\-!s+>125!s+$6!s+$7!s+$8!s+$9!s+$:f!#=X$PQ19f;O2S3=Q1lQ1H!z2&>O2S3?Q1vQ1Q!#CN,3=p,2SPf8f9f:fEp,5HATOPO;i2;7__arith!w?$;!#H1'!sz$!t5$:O2S3@!#H2$3@Q3>!#G~$S3Aei2<2H5!s`$<i2=2H4!s2$=i2>2H3!s2$>i2?2H2!s2$?i2@2H1!s2$@i2A2H0!s2$Ai2B6__sat!sB%Bi2C6heq_SP!s6$Ci2D1H!s1$D!tc%Q1IO2S3Bg00kRS3C!t|$!#IK+wQ1zQ1yQ1|Q21g00m=!#4S&!#77$3D!s6$8O1S3EO2S3F!#Ab%3D!#Cx'3E!#Ju%Xg00meQ3D!s9$S3G!#A$&!#?~%3H!sX'DO2S3IQ1ig00nB!sX%f1O3pB0000i2E2Ha!zJ$ES3JQ!sP$!sa'!s{/!sF$KQ23Q29Q2;Q2=Q2?Q2AQ2CQ2DQ2FQ2GQ2KQ2J!{&$!#>:$Q!#>3%!#=O%1O2S3LQ!#=<%!#56XlQ2u!#81uFO1!s$SS3MO2!#5,'N!#7]C!#8#,r!#:t[XO2S3OQ2uQ3!#7o+!#74?3Q2zg00nf!sl,!yg%9O3S3P!sk&O7O8O8Q35Q39!#5e$!#5Y$!#5P$!#5H$S3Q!tR$Of0Q3MO2S3R!#41%1!#W{%!#KN$Cf2!~X&S!}W&S!yb$!za1!#3_$S3Tf0!~f%CfGO3!~O'!ss+H!{W&H!si&S3Ue!~:%!~4%!~-%!~$%!}z%!}t%!}j'F!}z%!uE%Fi2G!s6%!t7%G!~$%!}{%O2O6Q1heQ2HO4Q1\f1!#Y4$3VeO!#7T$E!s+$0Q1:Q1e!#XB%A!#XBA:Q1O!#J1%`O2S3Wf4f1Q1fQ1h!|x$!#VG'm!#32;!}'G!#9;,!}13!#G`,!v^$Xf1!#G`+S3Y!}Fgy!#C?2!#?6Q!#>P84O6S3Z!tOBy!{F%oIS3[!{W&!#@t,!#?8$!{>A!#=X$!#=4$!vf-Of0!{?&f3Q1_f2Q1lQ1Cf1!{C&\!#Zn'Q!#<93!#;y09f0!#:[%3=O2!#;?':O!#:8$;Q3A!{:N!zr/Q3BQ!#9_@Q3FQ3HQ3JQ!#7dI3QQ!}J,DfH!}J+!}/P!s+$F!s+$!|s>!|i83W!|i&B!|iE_Q1`Q1HO2S3]f5!|g~!|g6!|HcyQ2z!#7l-!|HX34Q3Z!{K^_f1Q1C!#bz'!#6w%3\f2O2f3!{AI3?!{9~!{9tEfI!{9~!{9:!#j@&C!{9@g00ol!#k-%3sp0p,3inpp,5mbasep,5rdraw!#kE$p,5regs0!ss'<p,2M!#Gk'fBf3Q!#qP%!#A^0!#f:'S3^O2S3_!|+`!{~8!#Ch,!#P6G!#?{%^!#K|$`!#Rn/!{;A!#7N$!{#%!uE%af0O2!zd%f0Q1QO!#I3$;!sM%Q1Q!sN$Q1QO2!z^[1OQ3_!sh%O?g011[S3bg013<S3cg0145S3dg015`S3eg017A!x<7O3S3fO1g0191S3gQ!s3&:QS3h!s3$O4S3ifB!u+&1D!#Z\&!s%8a!s54a!s;'!s/$2vO1S3j!#FM>!s$/S3kO2S3lQ3_O4g01<1Q3ifC!yh+!sE%mQ3_!#bS,VO1S3nO1S3oO1S3pf0!yq6g01=XS3q!vd$mQ1CQ3_g01>CS3rQ3pO1S3sO2S3tO2S3u!sL/!uy$5O1S3vO2S3wO2S3xg01>cS3y!#=J'Q1?f0i2H1x!y8$!#Lt$?Q1?g01?HQ1Of1f0!#q8$I1y!sJ$I!sP%S3zQ3m!t=$x!zN$mO2Q3tQ3wg01?fS3{!t3'!s%/C!t?$!t:'!s19C!sS'x!tV%@LS3|!td+@oS3}Q1C!tg&4O2i2J1m!sc$Ji2K1n!s1$KQ3_!u|$!tk%_O2S3~Q3sQ3vg01ASS40g01B8S41!tm,3rQ3r!te:41!sr'rf0O1!#4c%HS42Q3pQ3v!sD'vO2O<S43OBO<!~w~!~w>kO2S44O3S45Q2u!sE&3`!sE'vO2S46O3S47!#3;T!t&$8!yx$a!sq&9!#3G+!#lZ$!#3I&3x!#39M!#;O%!#:s'ueO7Q1NQ3b!|Y%3mQ3t!|k$BWS4:Q2]Q1;O1S4;Q4;g01C1S4<Q3ifDQ3tQ1=g01DVS4=g01F:S4>Q3pf0!#k+$4=O1O3S4?O4i2L4junk!u`$L!#=h&!tB%D!tB'Q4:Q!t5$Q!t0%EQ3tQ4?O4!s\'!#~/9EO5f0!ss&F!ss;H!ss4!sG2I!sG1!t::I!t:$!s[+K!s['!#:L~!#:LN1DQ1EO1S4@O2O3S4AQ2mQ!z?O!#sT$Cf0Q4@O2S4BQ49O3!z79!sS'!#6{$!sV%CQ3wO3S4D!#:eZ4D!#GJ%3w!s+$!xE$NQ3mf0!wb&1f6Q4Cf0O6!sD&MQ3mQ4CO4!s`0!wh%Of0Q1=Q4=Q!zZ%4!zZ/!sw+2Q4Cf1O6!s[&NQ4C!s\03!s\1!t,$1!#8T$f1O2S4E!}q$lf2Q3rf1O1O!#zj$O2S4Fg01G^Q3cQ3dQ3eQ1MO1Q3g!s-&h!s-$O4S4Gf2!#Ak&Sg01ITS4Hf3O1fDg01K2!#BYSp,2MEQ4GQ!sm&2!v<%f3!#3o%3l!#?z$0121!#;X8LlS4If4O1!#XC%3rf4O!ue$JQ1{Q1Q!#yE$4K!#Xc&QO2Q!#~6+WO2S4L!#a5/4MQ22!s_,NQ!#}d&!s:$lQ26Q1VQ27!sI,OO2!sp$!#zx'4PQ2:!sF,QQ!#}D$4LQ1_Q1W!#}D04RQ2>!sS,SQ!#}2/W!#cF%W!#}204TQ2B!s[,U!#|T+4O!#}'-4VQ2E!sN,W!#||,WQ1Q!sN,XQ2HQ2I!sQ,YeS4ZQ4YQ1!#O$v!#:,$!#oA+4[!#O''4[!#NNH!tg'OQ48f!$-h&Cf1Q3kO2f!#^p-!#N5'f0f>Q1Qf<!#^k+!yz$=O2ei2M2H7!s=$Mi2N2H6!s2$N!#3%9!~u%Gi2O4cstr!s4$O!#3'/!t%%3O2e!#iY&BQ19f3O2O2S4\Q3Cf3!#796!{5&4J!#Nj/4KQ4MQ4NQ4PQ4QQ4RQ4SQ4TQ4UQ4VQ4WQ4XQ!wv0!s%%=Q2LQ2M!$#s/3nO2Q2[O3Q!$#R$!sJ8o!$$P+W!s/'!$$s'O!s+$PQ2YO3Q!$$R$O3!sv+!$$J&O3!#_/2!s+$3X!$#e-!$$-+bf4Q2aO4O4!yp`!#f`$!#{{%oO2S4]!#{`J!#h%Vt!t<-4O2S4^!#h%G4^!#kR,u!#j&'!#}Ua!#`T$2lQ4]O!#y2$w!urK!#=VEwQ44!s}&l!s}g!#}U%!tqh4^Q2m!tw,!#}B5!#|~XO!$#H04_!#fQDzQ!#m01!s$'!#\SK7!s+$8Q!~$0OQ1Xf3O2S4`!#zy+2O2Q1Of2!yZ%2!#=w&f5O2!#?+$!#z`%3k!#]%%!#n2$6O2Q!#{%+X!s6$1_f6!#n%8!s+;!#zz7f0Q3rf?O1!#zO/f@f:f<f=f>fZ!#zK':!#7&&!tU'?O2S4aQ1_f?!tX&!#C#$M!#70HP!#n]$!#J[$Pi2Q!s6%!#zm$Q!#7H6NQ4`!#~U$!t=&O2S4bO6!#7b$!#7]%!#@%$O2S4cO2e!#@/11l!ug%!sH$Q1Q!#@;=!#8#,!#7sV!#nY7!#nO$b!#61b!#3=&2y!~>&!$4a'!uN$!{d+d!#=;+d!{6O!{,1l!#m3$f!zo,1!#da&!yr;f0Q1QQ3rf=O1f>f;!#dY'!sf%=Q3rf<!wI+!yLN!y+7!sy$3Q3rf2!sy,Q4\Q!y1'1lQ4c!sF2O=O!}m%?!s+$@!s+$K!s+$0Q!#HY$4EQ4F!$01&1MQQ4GfS!#Fx'O4Q37!#cZ,!u~'K!#cf&1NQ!#OT6Pf2g01P@Q1MfP!#c>72nO1S4eO1O1S4fO1S4gO2S4hQ!$@F0!s%~!s%23p!#_'B!s$SS4i!#R<~!$#}E!#9<D!#Rd1!wK%jO3S4k!#8}&8!#YtG2|f0O2S4l!#65$!#Fs$!su%m!|Q1!#k~&TO2!|>-XQ4h!#fA]!w,5!#bq$1lQ4hQ3rQ4iO1S4nO2S4oQ3GO2S4p!sG,!tw%q!s?&rQ!#b_2!ua$HQ1OQ3zQ4oQ4qQ!#au8l!#auEl!sS'!#_v$!#ap%Q3}!#3|$!#ak%!sT$J!}h%S4s!tt$h!sZ&4hO2Q4nQ4gQ40Q!#aWK2Q4iQ4g!sk'gO2O<OBS4tQ3GQ3G!t_'GO2!#aP'!#qPR!zqX!$0:-!#8aD4kQ!z`%u!{#$P!zfN!$-^$1lQ4m!uu$!$5$2!zZ+R!zZ+4r!#sXY!#af14pef0!x3$i!#^1~!#^1?!#R>$!~8+!~6H48!#]k%!|0$v!#dy:!#lF$4hO2S4w!#]X[we!~$=4o!#[_'x!s6$q!s6+y!}fG4t!#:?%2SP!{P%!sf+z!#j#~!#j#-!zq%!#ubQlQ4v!wE$!#u`-!wD14y!#i?\4xeO4O7g01R7S4{!#fY+4GfQQ4Cg01RQS4|!|#%0O2!#fg&f5Q1LQ!$ji&P!sY-Q!sT'6O2O4fNg01TAS4}Q1MfY!#zd8oO1S4~O1O1S50O1S51O2S52Q3p!sN-!#uY-!$`=6!#?5$!#<};53O5Q!tT%Z!#uP+EO2S54!t7$l!s9&vO2S55!sS+[!u%6!$gx$56O1S57O2S58Q3pQ3D!s[+\!u^92Q2v!sa%9!td':O2S5;!u`42!s%1!s8+aQ!sa'!u[9<!tQ+]!tQ8!#y'+S5=O2S5>!ur/1DQ17O!wC$?!so+^!so24f!se%@O2S5A!se$X!sS+_!uo9aQ2n!tG,BO1S5CO2S5D!se2`!se250!sX%!wm$F!sS2aQ3_!s9'g01UfS5GQ1Mfb!zC$>Q3pfGO2S5H!#hb$g01WYS5I!#^3$!$Ar$5JO1S5K!#i'%!s/?!s]'5?O2O1S5L!s?4<!s?%M!s?33D!s?%N!sX45!s?%O!s?43O2O1!#rj,5PO3S5QO3S5RO3S5SO3S5TO3S5UO3S5VO3S5WO3S5XfC!#pa~!#pa@`Q2m!#=<&AQ46!#X>+!#pNI3aQ1lQ4B!#zD$!#pL?3_!sQ$C!}e&YO3S5Z!#5]Gi2R!#T3$8!s6$R!#5e/5Zg01Y=S5[!t3'?!#50%df0Q5X!#o`&Q!z$%cQ3_Q5KQ5Wg01YYS5\!s<+1Xf1fC!z`'!#>1~!#>1C3`!#>1Q3a!#>#@3_O2S5]!#9lL!w'2]e!#I%?3_Q3sO2S5^!tK%2S5_!sA-!x_$`!sA+a!#>=@5^Q5`!#H}_4s!$'2%!$'#&Q43O!$mV$!#4Y$!#?$~!#?$0!$FQ%`!|k$S5b!#?6W!$%P&5c!#?9<5a!xKN!#?915_e!#}o~!#RYj`!#JXM!#R603^O2S5d!#JZ8gO2S5!v[%!#R9&3_!#R9N!|:1!$A'k1!#NY~!zH%!#NKX5d!zM$!#NK;e!#V#-5`!sN$!vlNi2S!#8=$!t\%Si2T7!$`U$!$`f$T!w5/O8!$,g~!$,gN5EO2O3S5fQ2mQ5b!#<7Q1Cf0!si$S5gQ5c!#<9@5FQ5`O3S5h!#7w[hQ!#;w$5FQ!#;w'ef0Q5W!#;w1d!t<$KQ5VQ!#;r$!s7$1Xf3fDQ!#Cg%!#;r~!#;rC5f!#;rQ5g!#;r@5FO2S5i!vy\i!#;r@5F!#;r%j!#;W'k!sA-vO2S5l!sA+m!#;rAjQ5l!#;rb5F!xA$x!x~%O2!#;z~!#;zL5f!#;z%n!#;zW5g!vj&o!#;z=m!#;z]k!#;z~!#;zj!|'+!#;zT!#4;$p!#818hO2S5q!ve&!s[%5F!#;z~!#;z~!#;zKn!#;z]p!#;z@f!#;z/l!#;zR!s+$S!s+$!#;e~!#;e^C!#;e$rQ2mQ5n!#;eWCO2S5sQ5o!#;eADQ5lO3S5t!#7j[t!#;e&DQ!#;e'ff0Q5V!#;e1e!t<$KQ5U!#;e%!s7$1Xf5fEQ!#X{%!#;e~!#;eDr!#;eRs!#;eADO2S5u!vy\u!#;eAD!#;e%v!#;J'w!sA-vO2S5x!sA+!#gpA5vQ5x!#;ecD!xA$!#;e$D!#;e~!#;eOr!#;e%z!#;eXs!vj&{!#;e=y!#;e]w!#;e~!#;ekr!#;e\CO2S5|!#7t8iO2S5}!ve&!#;e%D!#;e~!#;e~!#;eKz!#;e]|!#;e8Q!#TG-5x!#;]~!#;]~!#;]=!$V}$5~Q2mQ5z!#;]W@O2S60Q5{!#;]AAQ5xO3S61!zF[61!#;]&AQ!#;]'gf0Q5U!#;]1f!t<$KQ5T!#;]%!s7$1Xf7fFQ!#nA%!#;]~!#;]D~!#;]Q60!#;]AAO2S6!~A\62!#;]AA!#;]$63!#;B&64!sA-vO2S65!sA+6!#;]@63Q65!#;]cA!xA$!#;]$A!#;]~!#;]O~!#;]$67!#;]W60!vj&8!#;]<66!#;]\64!#;]~!#;]k~!#;]\@O2S69!#;]8jO2S6!$H?'!#;]$A!#;]~!#;]~!#;]J!zH%!#;]X69!#;]:!#T&,65!#;]~!#;]~!#;]==O2O3S6;Q2mQ6!$k\W5=O2S6<Q68!#;]A>Q65O3S6=!#7b[=!#;]&>Q!#;]'hf0Q5T!#;]1gQ5>Q5LQ5S!#;]%!s7%?f9fGQ!$'_%!#;]~!#;]C6;!#;]R<!#;]A>O2S6>!vy\>!#;]A>!#;]%!$8''6@!sA-vO2S6A!sA+B!#;]A?Q6A!#;]c>!xu$!#;]$>!#;]~!#;]N6;!#;]%C!#;]X<!vj&D!#;]=B!#;]]@!#;]~!#;]j!|'+!#;]U=O2S6E!#;]8kO2S6!$Dt$!#;]'>!#;]~!#;]~!#;]KC!#;]]E!#;]:!#Sz,6A!#;]~!#;]~!#;]=:!#;]$GQ2mQ6C!#;]W:O2S6HQ6D!#;]A;Q6AO3S6I!#7b[I!#;]&;Q!#;]'if0Q5S!#;]1hQ5;Q5MQ5R!#;]%!s7%<f;fHQ!$Aa%!#;]~!#;]DG!#;]RH!#;]A;O2S6J!vy\J!#;]A;!#;]%K!#;B'L!sA-vO2S6M!sA+N!#;]AKQ6M!#;]c;!xu$!#;]$;!#;]~!#;]OG!#;]%O!#;]XH!vj&P!#;]=N!#;]]L!#;]~!#;]kG!#;]\:O2S6Q!#;]8lO2S6!{^%!#;]';!#;]~!#;]~!#;]KO!#;]]Q!#;]9!#Sz-6M!#;]~!#;]~!#;]=7!#;]$SQ2mQ6O!#;]W7O2S6TQ6P!#;]A8Q6MO3S6U!#7b[U!#;]&8Q!#;]'jf0Q5R!#;]1iQ58Q5NQ5Q!#;]%!s7$3Df=fI!s0$!#;]~!#;]GS!#;]RT!#;]A8O2S6V!vy\V!#;]A8!#;]%W!#;B'X!sA-vO2S6Y!sA+Z!#;]AWQ6Y!#;]c8!xu$!#;]$8!#;]~!#;]OS!#;]%[!#;]XT!vj&\!#;]=Z!#;]]X!#;]~!#;]kS!#;]\7O2S6]!#;]8mO2S6^!ve&!#;]%8!#;]~!#;]~!#;]K[!#;]]]!#;]:!#Sz,6Y!#;]~!#;]~!#;]<3!$Jp$6_Q2mQ6[!#;]V3EO2S6`Q6\!#;]A4Q6YO3S6a!#7b[a!#;]&!%O[$<Q4Gfkf0Q5Q!#;]1jQ54Q5OQ5P!#;]%!s7%5f?fJQ!$lH%!#;]~!#;]D_!#;]R`!#;]A4O2S6b!vy\b!#;]A4!#;]%c!#;B'd!sA-vO2S6e!sA+f!#;]AcQ6e!#;]c4!xu$!#;]$4!#;]~!#;]O_!#;]%g!#;]X`!vj&h!#;]=f!#;]]d!#;]~!#;]k_!#;][!#4;$i!#;]8nO!sj%!#;Z'4!#;Z~!#;Z~!#;ZKg!#;Z]i!#;Z:!#Sw,6e!#P9~!#P9~!#P9=1!#;Z$jQ2mQ6g!#P9W1O2S6kQ6h!#;ZA2Q6eO3S6l!#7_[l!#;Z&2Q!#;Z'lf0Q5P!#;Z+\Q1MfkQ52Q53fAfKQ!%%|%!#;I~!#;IDj!#;IRk!#;IA2O2S6m!vh\m!#;IA2!#;I%n!#;-'o!sA-vO2S6p!sA+q!#;IAnQ6p!#;Ic2!xd$!#;I$2!#;I~!#;IOj!#;I%r!#;IXk!vj$!#;F=q!#;F]o!#;F~!#;Fkj!#O}\1O2S6s!#;F8o!#;F22!#;F~!#;F~!#;FKr!#;F]s!#;F:!#S`,6p!#;Fm6ef0O!%kT$D!#a'&!#H0&rg01[OS6tQ5OO1O1O2Q5PO4eO7Q6Y!s]4iQ!#]F%rQ6tQ5N!sX'Q!sX&M!sX4hQ!#rW%!sX%M!sX'R!sX&A!sX4gQ!$/h%!sX%L!sX'S!sX&5!sX4fQ!$Dy%!sX%KO1O1S6uO2Q5T!s[%5x!s[4e!s[$DQ!sN%U!sN&l!sN4d!sN$F!sN&V!sN&`!sN4cQ!%+`$!sN%W!sN&!va5bQ!%2i%!t{%H!uU'X!sX%!sK'!%@$,GO2O4ei2U2C!%Xp$Ui2V2C!%[a$Vi2W2C!%[s$Wi2X2C!z2%Xi2Y2C!&`a$Yi2Z2C!%Nd$Zi2[2C!&`]$[i2\2C!#8J$\i2]3Cr!&YD$]f8f7f6f5f4f3f2f1f0O9i2^5mf_rai2_5mf_s0i2`!s/$1i2a!s/$2i2b!s/$3i2c!s/$4i2d!s/$5i2e!s/$6i2f!s/$7n300010!s#$19112^12_12`12a12b12c12d12e12fO4Q4{Q1:Q1:!v?&Qg01]2!%;q'^df0O!%9z,O4i2g4errv!uF$gQ5Jg01`Hp,!&@-WJ!&@-0Pf@O=O4g01b9!sxlf>O>g01c!&AzYp,3HvafJfF!t$&4HCANp,4HSEC!t6'!sK$efEp,3brk!s4$lp,4Hlau!tQ%f?OH!#>p'g01e]Q1>!s4%O2S6vQ1A!s4%f2f1!ux$f4S6w!&fk&f3!%y>$_!%bo$O2g01g`!vAZO!vA1UfEf2g01iTS6xQ1TQ!t\-!&_4Na!'8d&6yO1!s$;S6z!%DA2!s20!s%-!sm3S6{!s51|O4S6}!vX,4f3O4S6~O3S70Q!uBEaQ!sx27!'+u4!&Ag0!s;%56!sX,2!sg1!&f2$74O4S75Q6~O3!tV:aQ!sR'6!s6&!uz5!t'1!sT%7O4S78!t$A!vl8!u4,B!s|3!t+,9!uv=!s5+!sD1!%Nm$!sh,:O1S7;O1S7<!t,5=O4S7>!u3?!t42!u}%!sp6?!wo?!tN%@!sR'A!s_/BO4S7C!tQE!so%!sa0D!tB7!sN%@O1S7E!sM%!&gZ,S7GO4S7H!t=K!sa0I!uY97!'@_1S7JO4S7K!t2H!s%2aQ7:!sn,L!s}1M!tN67LO1S7N!sM/OO4S7P!uXK!sa0Q!~h7!z}2!sD+cO1S7RO1S7S!sh,T!u%/!s9%UO4S7V!v+QaQ!sp7W!tm:!tv/aQ!t],!s\%X!s51YO4S7Z!t]KaQ7XO1S7[!si/\!vd4!sE0]O4S7^!wGJ!u?6!sy%R!u,/!s$1S7_Q1dO4S7`!t4%3<!&cg$!s$3S7a!%zW%3:O2f1!tZ&!#7I-5f4O4S7bO3S7cg01inS7d!u#$?!s+$!#;Y%Q1?f0f0i2h1pn200112h000120121121i2i1epB012iS7e!t006f5O4S7ff0O6S7!'9z&6|f5O3S7hQ!t==1!t87!t3'i!t307f6O4S7jf1O6S7k!t3'zf7O3S7l!s6,8O3S7m!#[7%6z!se$!'C\$f8!#=f$8f9!vZ%n!ty,:O3S7o!&#d+:!sQ%:Q1d!&%;/12Ei2j2lo!tt$j!sW&!tU$!sW$7f8!t&%p!t&,9O3S7q!t`'|!t`+Q6z!t6+f0!s]%r!tQ,;!sA%;!tQ&S7s!tN'k2hi!tN$k!so,9!sT%9Q6|!sT%t!#Tq~!#Tq:!&vN[6zO2!#XY0!s[AlQ!'3x'!ug$!#Qr%!&1WC!&1&H!'4n'S7uO7S7v!#RsF!wQ+0!wQ%0!wQ&!x@,!#D~&!x@+w!#W$0fDf:!#V}+!s\'C!s\%C!s\+!&R\N!s+$!#SD%!ty$Ef:f0f1!&$-%!s:'9f0f5!s:'f0!#\6%!s0-i2l2IN!sF$lf0O1!#5N+75Q7b!#5_-78!s73>!s73C!s73H!s73K!s73P!s73V!s73Z!s73^!s73`!s7%!#6K<y!uM1fO3S7z!uP1f!uP3f!uP3f!uP3f!uP3f!uP3f!uP3f!uP3f!uP3f!uP3f!uP<S7{!yd,!'4&%5!yd&f0!uf-jO3S7|!#7V+7eQ75!#7%+8f7O4S7}!#86$~Q!#57$74f7O3S80!s^-i!s^09f8O4S81f1O6S8!'5:%Q71f9O3S83!s6,:O3S84!#6#%71Q!#7a,!#5~';!uH$85!tL,<O3S86!uX,<!sQ%<!#7a5!#7[/!tO$!#63$f:!s|%7!s|,;O3S88!tZ'4!~?,71!t0+!#7[%89!tK,=!sA%=!}c'8:!tH-k!si,!#8''74!sN%;!#7U~!#7Us71!#7U[!ug$!#7U3!#6aN71!#6a+!v]%Q!#6H3F!#6H6!'6r$fE!wc+<!#6H`<!#6H5;f0f7!#6H>!#6B78!}3$!#3_0j!#3_2j!#3_2j!#3_2j!#3_2j!#3_2j!#3_2j!#3_2j!#3_2j!#3_<8=!u:1}O3S8>!u=1}!u=3}!u=3}!u=3}!u=3}!u=3}!u=3}!u=3}!u=3}!u=:S8?!y8,!#CL&!#5t38Q81O3S8@!#5t08!#5<+:f9O4S8Af0O6S8BQ!#3P%7!#5<$C!#5t0!s^-;f:O4S8D!#5t$E!s^'6!#40$F!s6,<O3S8G!#4@&6Q!#5t,!#4?'=!uH%H!tL,>O3S8I!uX,>!sQ%>!#5tC6!#4R'f!vT$S8J!s|,=O3S8K!tZ'7!}R-6!t0+!#5t&LQ1NQ!&HX&!}0'M!#5m66!#6=+77!sN%N!#5m~!#5mt6!#5m\7!#5mc6!#5m,!v]$!#5m4H!#5m6G!s\%G!wc+O!#5m`>!#5m5=f0f9!#5mS>!}+$!#3E/!s72H!s73K!s73P!s73V!s73Z!s73^!s73`!s7%!#3E8P!u#1AO3S8Q!u&1A!u&3A!u&3A!u&3A!u&3A!u&3A!u&3A!u&3A!u&8S8!'u\'X!#PE+!#5G2>Q8DO3S8S!#5G0>!#4g+<f;O4S8T!#5G$UQ!~{&=!#4g$V!#5G0!s^-=f<O4S8W!#5G$X!s^'9!#3[$Y!s6,>O3S8Z!#3k&9Q!#5G,!#3j'?!uH%[!tL,@O3S8\!uX,!'Pj$f@!#5GC9!#4+'f>!s|%]!s|,?O3S8^!tZ'=!}+-9!t0+!#5G&_!tK,A!sA%A!|i+`!#5N69f?!sN%?Q7!#7h%a!#5N~!#5Nt9!#5N\=!#5Nc9!#5N,!v]$!#5N4J!#5N6I!s\%I!wc+b!#5N`@!#5N5?f0f;!#5NSC!}3$!#390D!#392D!#392D!#392D!#392D!#392D!#392D!#399c!tl1TO3S8d!to1T!to3T!to3T!to3T!to3T!to3T!to3T!to6S8eQ7s!#4j+CQ8WO3S8f!#4j0C!#42+>f=O4S8g!#4j$hQ!~F&B!#42$i!#4j0!s^-?f>O4S8!#bd$8!#bd&7?!~~%l!s6,@O3S8!#bd&7?Q!#4j,!#35'A!u2%n!tL,BO3S8!#bd,B!sQ%B!#4jC?!#3H'f@!s|%p!s|,AO3S8!#b^&7B!|H-?!t0+!#4j&rQ7x!#4Q6?!#4y+7B!sQ%s!#4Q~!#4Qt?!#4Q\B!#4Qc?!#4Q,!v]$!#4Q4L!#4Q6K!s\%K!#4Q't!#4Q`B!#4Q5Af0f=!#4QSH!|r$!~O1W!~O3W!~O3W!~O3W!~O3W!~O3W!~O8u!tY1gO3S8v!t\1g!t\3g!t\3g!t\3g!t\3g!t\3g!t\4S8wQ8:!#4'+HQ8jO3S8x!#4'0H!#3K+@f?O4S8y!#4'$z!}_'G!#3K${!#4'0!s^-Af@O4S8|!#4'$}!s^'D!~?%!#_v'DfBO3S90!~O'DQ!#4',!~N+C!u2$91!tL,DO3S9!#h|,D!sQ%D!#4'CD!~z+f!~y%9!#`b'GfCO3S9!#`b'G!{z-D!t0+!#4'%95Q8<!#4'6D!#iz+7!'ar$96!#4'~!#4'tD!#4'\G!#4'cD!#4',!'Us$!#4'3N!#4'6M!s\%M!#4'&97!#4'`D!#4'5Cf0f?!#4'SK!|r$!~<1!#^%2!s72Z!s73^!s73`!s7%!~<298!tF1yO3S99!tI1y!tI3y!tI3y!tI3y!tI3y!tI2S9:Q8M!#3]+KQ8|O3S9;!#3]0K!~},BfAO4S9<f0O6S9=!}9'J!~}$9>!#3]0!s^-CfBO4S9?f1O6S9@!s^'I!}q%A!s6,DO3S9B!~%'IQ!#3],!~$+E!u2%C!tL,FO3S9D!yl,F!sQ%F!#3]CI!~T+fD!s|%!#^['JfEO3S9F!tZ'J!{T-I!t0+!#3]&GQ8O!#3]6I!#g7+7J!sQ%H!#3]~!#3]tI!#3]\J!#3]cI!#3],J!#3]8P!#3]6O!s\%O!xo$S9IO2S9J!#3``F!#3`5Ef0fA!#3`SP!|u$!~+1|!~+3|!~+3|!~+3|!~+4K!t309<O3S9L!t609<!t62!s72^!s73`!s7%!t6,S9MQ8`!#3:+PQ9?O3S9N!#3:0P!~Z,DfCO4S9O!#3:$P!|n'O!~Z%Q!#3:0!s^-EfDO4S9R!#3:$S!s^'M!}N%T!s6,!~\$!%6$&7MQ!#3:,!}]+!#=i%V!tL,HO3S9W!yI,!'y2$fH!#3:CM!~1+fF!s|%!#\N'OfGO3S9Y!tZ'O!{1-M!t0+!#3:&ZQ8b!#3:6M!#d\+7O!sQ%[!#3:~!#3:tM!#3:\O!#3:cM!#3:,O!#3:8R!#3:6Q!s\%Q!#?q'\!#37`H!#375Gf0fC!#37SV!|r$!}n1?!}n3?!}n3?!}n2]!sx1OO3S9^!s{1O!s{3O!s{3O!s{-S9_Q7x!~i,VQ9RO3S9`!~i1V!~1,FfEO4S9a!~i%b!|E'U!~1%c!~i1!s^-GfFO4S9d!~i%e!s^'Q!|}%f!s6,!~3$g!}5'QQ!~i-!}4+I!u2%!#Z/'UfJO3S9i!xx,J!sQ%J!~iDQ!}`+fH!s|%j!s|,IO3S9k!tZ'U!z`-Q!t0+!~i'lQ8t!~i7Q!#aw+7U!sQ%m!~i~!~ivQ!~i]U!~idQ!~i-U!~i9T!~i7!+3Q$fS!xo&!~faJ!~f6If0fE!~fTZ!|o$!}X1R!}X3R!}X0n!se1aO3S9o!sh1a!sh3a!sh+S9pQ8<!~@,ZQ9dO3S9q!~@1Z!}`,HfGO4S9r!~@%s!{t'Y!}`%t!~@1!s^-IfHO4S9u!~@%v!s^'W!|T%w!s6,!}b$x!|d'WQ!~@-!|c+K!u2%y!tL,LO3S9z!xO,L!sQ%L!~@DW!}7+f!#I5%{!s|,KO3S9|!tZ'Y!z7-W!t0+!~@'}Q97!~@7W!#_f+7Y!sQ%~!~@~!~@vW!~@]Y!~@dW!~@-Y!~@9V!~@7U!s\%U!~@hL!~@6Kf0fG!~@T^!|o$!}E1d!}E,:0!sR1rO3S:1!sU1r!sU&S:2Q8O!}r,^Q9uO3S:3!}r1^!}:,JfIO4S:4!}r$:!$@L']!}:$:6!}r1!s^-KfJO4S:7!}r$:8!s^'\!|-$:9!s6,LO3S::!|>'\Q!}r-!|=+M!u_%;!tL,NO3S:<!x%,N!sQ%N!}rD\!|i+fL!s|%!#WW']fMO3S:>!tZ']!yi-\!t0+!}r&:?Q9J!}r7\!#]U+7]!sQ%@!}r~!}rv\!}r]]!}rd\!}r-]!}r9X!}r7W!s\%W!}rhN!}r6Mf0fI!}rT`!|o$!}2&A!s?0:4O3S:BQ3<Q8b!}I,`Q:7O3S:C!}I1`!|i,LfKO!}F&D!zz&1d!|f%E!}F1!s[-MfLO4!}C%!$=1'_!{W%G!s6,!|e$H!{g'_Q!}C-!{f+!#Q4$:I!tI,PO3S:J!wR,P!sQ%P!}CD_!|:+fN!s|%K!s|,OO3S:L!tZ&1d!y:-_!t0+!}C'MQ9\!}C7_fOO2Q9IO2S:!$=$~!$=$u_!}<37u!|b[_!|b,!wX%!|b5Z!|b7Y!s\%Y!|bhP!|b6Of0fK!|bJ3<!|8$tf0n!%$>&0!sE,n21!s<'211!%$a&!sF01!sF11!sF~!sF~!sF~!sFUQ6xQ70Q7ag01jKS:O!$jE%41O2S:PQ:!$?I$_f4g01jl!sA%f0O3S:QO!'c}%Q:Q!%4o$kI!sF,O!sg$Rf4O2O2i2m1c!tY$mg01kfS:SO3f1Q7cQ7gQ7hQ7kQ7lQ!$jZ17nQ7oQ:OQ!tV/;Q!tG':R!$Z0$!s~%Q:S!+G//!#4V&7pQ!$iw17r!sz3<!sz/<!sz2S:T!#4F/7tg01mZS:UQ6zQ6|Q38f:f0O!%2Z$!$cjY!wm,Q!$a@$7zQ7{!tv36!tv/6!tv2f0Q7|Q7~Q80Q82Q83Q!$]f185Q86!sy3=!sy/=!vmE87Q!$]1189!sz3>!sz/>!vm4V!vm08;Q:UQ71Q74Q38f<!vh-!$X2b!$Uy$8>Q8?!tq38!tq/8!vh58@Q8BQ8CQ8EQ8FQ!$RZ18HQ8I!sy3?!sy/?!vhFJQ!$Q}18L!sz3@!sz/@!vh4W!vh1N!vh$6Q77Q38f>!vh-!$M,b!$K/$8QQ8R!tq3:!tq/:!vh6SQ8UQ8VQ8XQ8YQ!$G{18[Q8\!sy3A!sy/A!vhF]Q!$GF18_!sz3B!sz/B!vh4X!vh1a!vh$9Q7=Q38f@!vh-!$BGb!$@\$8dQ8eQ:Tf0Q8fQ8hQ8iQ8kQ8lQ!$=O18nQ8!#5Y3C!uB/C!v>FpQ!$<r18!#5Y3D!sz/D!v>4Y!v>1s!v>$!st$38fB!v>-!$84b!$6\$8vQ8wQ:Vf0Q8xQ8zQ8{Q8}Q8~Q!$3b191Q92!uB3E!uB/E!v>E93Q!$3,195!sz3F!sz/F!v>4Z!v>096!v>$DQ7GQ38fD!v>-!$-Gb!$,&$99Q9:Q:Wf0Q9;Q9=Q9>Q9@Q9AQ!$&C19CQ9D!uB3G!uB/G!v>FEQ!$%f19G!sz3H!sz/H!v>4[!v>1H!v>$IQ7JQ38fF!v>-!#|}b!#{s$9LQ9MQ:Xf0Q9NQ9PQ9QQ9SQ9TQ!#yG19VQ9W!uB3I!uB/I!v>FXQ!#xj19Z!sz3J!sz/J!v>4!#Li09[!v>$MQ7OQ38fH!v>-!#t+b!#s5$9^Q9_Q:Yf0Q9`Q9bQ9cQ9eQ9fQ!#pt19hQ9i!uB3K!uB/K!v>FjQ!#p?19l!sz3L!sz/L!v>4]!v>1m!v>$QQ7UQ38fJ!v>-!#k\b!#jx$9oQ9pQ:Zf0Q9qQ9sQ9tQ9vQ9wQ!#hr19yQ9z!uB3M!uB/M!v>F{Q!#h=19}!sz3N!sz/N!sz5!v;-~!v;$WQ7YQ38fL!v;-!#cWb!#c-$:1Q:2Q:[f0Q:3Q:5Q:6Q:8Q:9Q!#a;1:;Q:<!u?3O!u?/O!v;E:=Q!#`^1:!#CT3P!sz/P!v;?:@!v;$\Q7]Q38fN!v;-!#[xb!#[b$!#[T$:\f0Q:CQ:DQ:EQ:FQ:GQ!#Z31:IQ:J!u?3Q!u?/Q!v;FKQ!#YV1:M!sz3R!sz/R!v;@!#Do$_Q1dQ38fP!v;-!#UQh:]!#UQ~!#UQ~!#UQ~!#UQ~!#UQ>O!+7B$!xl%l!s+$!sZ%!+a0$jg01oSQ6wfPO2eg021D!%ZUn=i2n3SOK!yA$ni2o2F!%dj$oi2p2S!%dj$p!y_-!%@E$L!+-l$n20!uH'12112H!uf'!sR%p!sL'1!sL-!s/%!sx$0i2q3ST!s3%qi2r3AGv!s3$ri2s4AGhi!s4$si2t2A!+;c$ti2u2FG!t-$ui2v2F!vX%v!t:+0!t:3!+bv9;O5ei2w4SPa!w=%wi2x4SP!%AP%x!uY+!sw4!uY%i2y4SP!%CN%y!sT=i2z1!uL%zi2{2MF!sW${i2|2FM!s2$|i2}1!s1%}o").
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

Abbreviation MODEL1g := (U8PilotOOM.model1g sp0 inp rdraw tid brk mbase fde).
Hypothesis GOK : frame_ok G.
Hypothesis GM1 : forall s, G s MODEL1g.
Hypothesis MINV1 : minv MODEL1g.

Lemma first_malloc_gen : forall (A K : ShapeAlg.TSet) (R : bvmap 5 word) (M : word -> option byte) (pp : word),
  OP.getr R 1 = Z_to_bv 64 0x14958 -> OP.getr R 2 = Z_to_bv 64 (SP - 128) ->
  OP.getr R 3 = Z_to_bv 64 0x10800 -> OP.getr R 4 = Z_to_bv 64 0x74300 ->
  OP.getr R 8 = Z_to_bv 64 2 ->                          (* [comment removed for export] *)
  OP.getr R 10 = Z_to_bv 64 65536 -> OP.getr R 18 = pp ->
  OP.getr R 20 = Z_to_bv 64 3 -> OP.getr R 21 = Z_to_bv 64 65536 ->
  OF.frame_mod mem0 M [(Z_to_bv 64 (SP - 8388608), 8388608)] -> OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8World.main_frame SP M ->
  A [] -> K [] ->
  (* [comment removed for export] *)
  (forall (M' : word -> option byte) (s' : PState) (mo' : Model)
          (y1 y5 y6 y7 x8 x9 y11 y12 y13 y14 y15 y16 y17 x18 x19 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31 : word),
     rd_base SP tid M' -> RHEAP s' [] M' -> OWN [] G s' mo' ->
     realizes (run_segments psegs rc_inp rc_sp rc_mb) (mkCfg (MS (mkR y1 (Z_to_bv 64 (SP - 128)) (Z_to_bv 64 0x10800) (Z_to_bv 64 RATP) y5 y6 y7 x8 x9
                                    (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17 x18 x19 (Z_to_bv 64 3) (Z_to_bv 64 65536)
                                    x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                               bvmap_empty (Z_to_bv 64 0x14bac) fc0 None M' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))) mo') A) ->
  (* [comment removed for export] *)
  (forall (pb : bptr) (buf : Z) (M' : word -> option byte) (s' : PState) (mo' : Model)
          (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 x24 x25 x26 x27 y28 y29 y30 y31 : word),
     rd_inv SP tid content G pb buf 65536 0 M' s' mo' -> AI j0 [pb] s' mo' ->
     (forall a : word, SP <= bv_unsigned a -> M' a = mem0 a) ->
     realizes (run_segments psegs rc_inp rc_sp rc_mb) (mkCfg (MS (mkR y1 (Z_to_bv 64 (SP - 128)) (Z_to_bv 64 0x10800) (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 2) (Z_to_bv 64 buf)
                                    y10 y11 y12 y13 y14 y15 y16 y17 pp (Z_to_bv 64 0) (Z_to_bv 64 3) (Z_to_bv 64 65536)
                                    (Z_to_bv 64 0x241f9) (Z_to_bv 64 buf) x24 x25 x26 x27 y28 y29 y30 y31)
                               bvmap_empty (Z_to_bv 64 0x149d0) fc0 None M' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))) mo') K) ->
  realizes (run_segments psegs rc_inp rc_sp rc_mb) (mkCfg (OP.mkst (fx := OP.fx0) R (Z_to_bv 64 0x1a7a4) M (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))) MODEL1g) K.
Proof.
  intros A K R M pp G1 G2 G3 G4 G8 G10 G18 G20 G21 FM MF HA0 HK0 KNULL KSOME.
  destruct Hvsp as (SPlo & SPhi & SPal). unfold sp_window_lo, sp_window_hi in *. fold SP in SPlo, SPhi, SPal.
  pose proof (rd_base_at_call M FM MF) as BASE.
  assert (AG : forall a : word, bv_unsigned a < 0x95000 -> M a = mem0 a).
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
  { apply (OWN_init_vm G MODEL1g brk mbase sp0 U8PilotOOM.LIM inp);
      [reflexivity | reflexivity | exact MINV1 | reflexivity | exact Hbrk | | | exact Hmb | exact Hcr | apply GM1].
    - unfold sp_window_lo, sp_window_hi. fold SP. lia.
    - rewrite HATOP. reflexivity. }
  (* a worker port727 (): the malloc call's stack bound is the ruled window's low end SP - 6144513 (>= ATOP). *)
  lazymatch goal with |- realizes _ (mkCfg (MS ?RR _ _ _ _ _ _) _) _ =>
    eapply (RMF RR M MODEL1g G (SP - 6144513) SP errv brk U8PilotOOM.LIM A K) end.  (* a worker (A1) route (A): mbase sp0 inp = the RunCtx's *)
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
  1: unfold U8PilotOOM.LIM; rewrite MmapSim.target_alloc_limit_val; lia.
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
Hypothesis ME : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8Startup.main_entry sp0 inp mbase rdraw tid regs0 mem0.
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
Abbreviation MODEL1 := (U8PilotOOM.model1g sp0 inp rdraw tid brk mbase (FdFile path (Z_to_bv 64 0))).
Abbreviation GRD := (G_rd path stdin0 fs0 tid).

Lemma model1_G_rd : forall s, GRD 0 s MODEL1.
Proof. intros s. unfold G_rd. reflexivity. Qed.

Lemma first_malloc_rz : forall (A K : ShapeAlg.TSet) (R : bvmap 5 word) (M : word -> option byte),
  OP.getr R 1 = Z_to_bv 64 0x14958 -> OP.getr R 2 = Z_to_bv 64 (SP - 128) ->
  OP.getr R 3 = Z_to_bv 64 0x10800 -> OP.getr R 4 = Z_to_bv 64 0x74300 ->
  OP.getr R 8 = Z_to_bv 64 2 ->
  OP.getr R 10 = Z_to_bv 64 65536 ->
  OP.getr R 20 = Z_to_bv 64 3 -> OP.getr R 21 = Z_to_bv 64 65536 ->
  OF.frame_mod mem0 M [(Z_to_bv 64 (SP - 8388608), 8388608)] -> OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8World.main_frame SP M ->
  A [] -> K [] ->
  (* [comment removed for export] *)
  (forall (M' : word -> option byte) (s' : PState) (mo' : Model)
          (y1 y5 y6 y7 x8 x9 y11 y12 y13 y14 y15 y16 y17 x18 x19 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31 : word),
     rd_base SP tid M' -> RHEAP s' [] M' -> OWN [] (GRD 0) s' mo' ->
     realizes (run_segments psegs rc_inp rc_sp rc_mb) (mkCfg (MS (mkR y1 (Z_to_bv 64 (SP - 128)) (Z_to_bv 64 0x10800) (Z_to_bv 64 RATP) y5 y6 y7 x8 x9
                                    (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17 x18 x19 (Z_to_bv 64 3) (Z_to_bv 64 65536)
                                    x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                               bvmap_empty (Z_to_bv 64 0x14bac) fc0 None M' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))) mo') A) ->
  (* [comment removed for export] *)
  (forall (pb : bptr) (buf : Z) (M' : word -> option byte) (s' : PState) (mo' : Model)
          (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 x18 x24 x25 x26 x27 y28 y29 y30 y31 : word),
     rd_inv SP tid content (GRD 0) pb buf 65536 0 M' s' mo' -> AI j0 [pb] s' mo' ->
     realizes (run_segments psegs rc_inp rc_sp rc_mb) (mkCfg (MS (mkR y1 (Z_to_bv 64 (SP - 128)) (Z_to_bv 64 0x10800) (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 2) (Z_to_bv 64 buf)
                                    y10 y11 y12 y13 y14 y15 y16 y17 x18 (Z_to_bv 64 0) (Z_to_bv 64 3) (Z_to_bv 64 65536)
                                    (Z_to_bv 64 0x241f9) (Z_to_bv 64 buf) x24 x25 x26 x27 y28 y29 y30 y31)
                               bvmap_empty (Z_to_bv 64 0x149d0) fc0 None M' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))) mo') K) ->
  realizes (run_segments psegs rc_inp rc_sp rc_mb) (mkCfg (OP.mkst (fx := OP.fx0) R (Z_to_bv 64 0x1a7a4) M (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))) MODEL1) K.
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
