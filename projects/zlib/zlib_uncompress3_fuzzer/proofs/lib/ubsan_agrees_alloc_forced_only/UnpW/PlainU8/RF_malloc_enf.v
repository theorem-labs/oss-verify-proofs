(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx.  (* a worker (A1) tool *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. Import MM15.F_malloc_fast. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM11. Import MM11. Import MM11.F_malloc_enframe. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocFacts_A. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocKit_A.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import Malloc_fp. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM08. Import MM08. Import MM08.F_malloc_enf.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require PM21. Import PM21. Import PM21.RF_get_meta. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocKit_B. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require PM22. Import PM22. Import PM22.RMallocKit_B2. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RF_enframe. Import PM22.RMallocKit_A. Import PM22.RMalloc_fp.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require PM01.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RF_malloc_enf () := KReplay.lz_vm "#$UfI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1C99OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only6M!s9$:!s,%Tree3memI!t7u4Spec!t<&6mstate00!uGv3Lib4Step8rw_cells!wM;?!s<23Run<run_segmentsC:!u|uUnpW7PlainU84PImg5psegsC8!xHuRunCtx6rc_inp!t/}5rc_s!t-~5rc_mb!wR~!wR$:R!zY%Rep4RCTX!t>~!t>3?rctx_head!zn&!tI~!tI26RMLOCK!#4'+4Init9Datatypes4list02I!}]y5Cells4cell00K!t2~!t2&2!vxv!#5$%4MM159!vv+2wz!#9[=Z01!w8B1C56Stdlib6ZArith6BinInt1Z3addC!#;%?;bv_unsigned!tS@3!w9~!w9'!u?=2le!tl@2I!vA15Logic3and!#9,w!#:=->c_mmap_counter!t<~lloc3ctx!vD>t!xy=pow!xyAD!xy-_in_range!sYA:bv_modulus!#=3~<evt_step_genI!#=7I>Riscv!sE+=machine_!#?3%!yG82eq!#?M{6MState2MS!t/z5Frame3mkR!#4h~M15=F_m!sG&ree3sxv!y<A7Z_to_bv!#:I~!#:I1>renframe_entry!#6?;6option02!#GSvCommon8PropExec7seg_romK!#K:C1!}_B!vn&_obligation_1K!#J]?5Instr5instr06!sRHmsize03!#9r<bool01!#K}H9bvmap_set!{cz3Mem4sx32K!t^H4tree0!sSP1!y[D!sH3!#3Z+1I!sbC0C!#5,X:fetch_wordI!wpA0!x8B2!tPZ8is_ecall!tN=prod00I!z`M!#7D,!#>'5!u@>!t8$!zRCDecodeC:d!s-$_anyC!x#78eq_ind_r!~z~!~z'6v_addi!~VA9bv_!#=5$!#;JY>!#;J&result!wYC3Sem4core!sO=!#<cBaccess_report!#<c3!#FG2!{k[=ov_read_bytes!y4<3nat!#Z'-!sE7!#6F;!vyR!sn[!vP2!#7}A!wh,!#7-I4sext!#CZDextract!#HA=N!t@=!uX36BvBase@le!wf%_to_wor!#K_A6b!{y$I!wt@!yG\memory_!w3%!skZ@range_meets_vvar!yQj3!snj2C!#Np~6c!x;$!#=e}3le4!t,~@sext!{P'_!t:}4Step@!#b=&!#4V$a!#Nf=mul!tXz8RunConst6SECRET!#Qa~loc;c_init_done!#YB~!#YB0pw!uM~lloc@!#Le$_meta_head!t>~lloc<c_avail!t?$!t:~llocB!t:/!#Wx$!t@~llocG!t@0are!tE~!tE-Bc!t?&!sK$shift!yM~!yM&!uY,!yM~!yM'!t>0tail!yQ~!yQ5areas!#9v~s7cell_at!t3~ls5csize!#9{}2wa!#8X;6of_n!uW|4StepD!#`~'!#VQ&ad!zWw!#L]29b_addsex!uT|Exec3ev!t-{8StepFast;sf_!#b|&!#YyM8!sRHaluop!#}_w!u:08sf_congTC!#K3C5alu64!#S5;trans!yV~!yV'8alu!#S7$!v9y!#f&%;lit_add_lit!xKN3!ww~!ww$:sf!w1%MR!y2~!y20!zC~!zC%7sf_btg!~o~ec7evt_cutC;!#;Qt!$'10M21;RF_get_meta<runlock_pos!tL~!tLCspec!|@~ate<!#9G'li!#LR<>pow_pos_nonneg!#qA74True00!sj<:pow!sf+!sJ&9micromega:ZM!s1';!s_%!ua$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKin!#fM=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!#mh>!uO$!smJ5!t_E7!w$<8B!uN&C!yQ@CZ!sT$Checker_sound!sXA=!sX0C!ye<4find!#<5+7Classes9MorphismsNReflexive_partial_app_m!sF&!sa?:respectful!sM-Program6Basics4flip!sD=impl!#fqJ<MemImageType7S!$:l$00!tp?@r!uS,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;&!#76~e6ret_pc!#C776eq_sym!#Ay~te;!tO%_even!tT<ind!tT~ate=!#LM&plus!$D6~p@!t8'lit_self!#:_;7add_0_r!#|{M4!#Bc~Fast?sf_install_load!t>~!t>+load8_direc!#Nl~!t>$=sf_addr_ztobv!zN87f_equal!w~<9add_assoc!t|~!t|$6!t|$!#HH~!#HH'refl!#HH~8ev!#g/~!#g/'!$3a0;sx32_wz_sxv!#D#?2!#AcE8!#?WD2".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache. Import PM01. Import PM01.RunDraw.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Unset Keyed Unification.

(* [comment removed for export] *)
Section CANSEC1.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *) Context {rc : runConstT}.
Lemma renf_glue_walk : forall (sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' nw gw iw rav s0v s1v s2v s3v s4v : word)
    F fc (m : mem) (st : mstate),
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m RCTX (rctx_head_cells st) ->
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m RMLOCK [C4 (wz 0)] ->
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
  48 <= bv_unsigned sp ->
  0 <= c_mmap_counter (ctx st) < 2^32 ->
  evt (run_segments psegs rc_inp rc_sp rc_mb) (fun ms' => ms' = MS (mkR rav sp gp tp t0 t1 t2 s0v s1v gw iw nw (wz (sxv (c_mmap_counter (ctx st)))) a4 a5 a6 a7 s2v s3v s4v s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                F (Z_to_bv 64 renframe_entry) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb)))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw (Z_to_bv 64 RMLOCK) a0 a1 a2 a3 a4 a5 a6 a7 gw iw s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x1b458) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  ltac2:(KReplay.run1z (kr_t_RF_malloc_enf ()) [] "#&0fp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%~!s%0g002;Q!u'$2gS1;!tz$!tr&<O1S1=Q1:O2S1>Q10Q11Q!ty%?O1S1@g003Lg0055g006]S1Ag008Bg009;g00:fp,4RCa1O1g00<G!s4/=g!s4+O4S1Bf1g00?Gg00A7p,2rcf0O2O4Q1AQ1Bf2g00C2S1Cg00DdS1Dg00EDS1Eg00FhS1Fg00HLS1Gg00J8S1HO!t4%JVS1IQ1EO1O3S1J!sv+3g00K6S1Kg00KSS1LQ19fYO2g00L=S1M!x%1;!v0+NO1S1OO1S1PO1S1QO1S1RO2Q1DQ!tZ$L[S1Sf6O1!s8%Q1Sf7!s3/8!s3/9!s3/:!s3/;O1Q!u-+!s$-4g00N?S1Tg00N[S1UQ!tQ%VQ!u8%ZO2!u:$O9S1WQ1TQ1Hg00OTS1Xg00QBS1Yf4!u@%Z!sO$ReS1[Q1Zg00SAS1\Q1U!xo/]!s6$!x_$^O2S1_!t-&S^Q19f\O2Q!t5'!tO&\O2S1`O2Q1[Q1`g00TQQ19O1!s^&U:Q1Bg00VcS1ag00WjS1bQ1af0g00XDS1cg00YeS1df@f^f]f\f[fZfYf?f>fBfAfCQ!xQ$[FS1eQ1XQ1Yf7!ty%f!s,%gfTfSfRfQf=f<f;fOfNfMfLfKfJfIfHfGfFfEOOf:g00]7S1hQ19g00]]O2S1if9g00_WS1jQ1:O1S1kf8g00`9Q1BO1S1lO7O3i203ms'pB0120S1mQ1dfCQ!sp$Q1K!v#&]O2Q1RO2O2S1n!u=+XfB!sO'U!yv1!s%22!s+'2!s2-;Q!#3<$oO1S1pO1!s$'S1q!s3,!s$/S1rO2S1sfWfVfU!v8+PfAf@!v89fDOOf9!tr=!tf;;Q!|%%tO1S1u!tN,v!s,%w!s6'x!tk+2S1yf8Q1kf7Q1lg00adS1zQ1?!tE$;!t612!tB72!t`4!sY/<O1S1{O1S1|O1S1}!tb,~O!vE320!s951g00bGS22Q1?Q21O2O3S23g00c:S24g00cfg00dRS25Q1zQ1=!u-$|O1S26Q22!s7&!t$$!sa$7!sL-oO1S28!sL,!ta$2O3!sI$1Q1OO1S29Q!so%!s/$!sj%:O5S2;!sX$4O1S2<Q!|?$e2S2=!sq$:Q27g00ebS2>Q1G!|0&6!uH%?O1S2@O1S2Ag00gBS2B!sX$!s+?g00go!{r%2Cg00h\S2DQ1:fDO2S2EQ2CO4S2FQ!s;%RO2S2G!s;$!s8&XO2S2H!sx'C!s<&LO2!s`&I!sP+\O2S2J!tP1!sV'@O2S2K!sY&L!s;&VO2S2M!sQ3HO2S2N!sQ&OO4!t-+CO2S2P!u^7!sa'P!td+Q!s8%Q1sO2S2R!sO3J!sO+S!t,+ZO2S2T!t#9N!sV+U!s8&TO2S2V!sN3FO2S2W!sQ&XO4S2YO4O4S2ZQ1k!wn=!se'Q!t5+[!s8&BO2S2\!sN3K!sN+]O4S2^!s=&[O2S2_!t%9O!sY+`!s8&UO2S2a!sN3GO2S2b!sQ&cO4S2d!v@'Q1nO2S2e!u8?AO2S2f!se&g!s;&WO2S2h!sQ3I!t`+iO4S2j!s=&YO2S2k!t+9M!sY+l!s8&SO2S2m!sN3EO2S2n!sQ&oO4S2pO4S2qO4O4O5!#5t5;Q!#5-/2r!#5-+O7S2sg00i>S2tg00iXS2uQ1!}<$v!t>$@Q23O2S2wO2Q1bQ2vg00j:S2xQ1BQ1yO2Q2wO3dQ!se$k<S2yg00k\S2zO2S2{!sZ$yg00l<S2|Q23O1Q2z!sW%Q2ug00m<S2}g00m\S2~g00nHS30O2S31O1S32Q2DQ31g00nfS33Q2~Q30Q2;Q2<O4O2S34!tf%32g00oFS35!t2%34O3dg0107S36Q1:g010US37Q1sg012?S38Q29Q2:O2S39O2!xp$bg012gS3:Q1aO1Q3:Q2}g013oS3;!wI$u!#E:&5O!tl$<O1pB1000S3=O2S3>Q!sb,g014XS3?Q3>O1S3@Q3:!s1&A!uo$15_S3BQ3<O1S3C!sD$@O1S3Dg016?S3EQ1Bf8f0g017DS3FQ!s%'g017cS3G!#8Z'3HO4S3Ig018BS3JQ3@g019JS3KQ3>Q33Q3;Q3=g01:QS3LQ!#72/1;:S3MQ1?Q19g01;eS3N!s1%<NS3OQ1?g01<lS3Pf0O1O4O3!~G=!s+%XQ2V!#6a%TQ2UO4S3!#4^%f^O2S3R!{d4\!{2%3SQ2HQ2SO4S3TO4S3UQ2n!}E:!#7k$S3VQ2RQ!#7L$!#7B'QQ2MQ2OO4S3WO4S3XO4!#4NBm!su&YQ2EQ2lO4S3Z!u&&]O2S3[!sR'[Q2hQ!~1$3\!#3@+!#B90_!#B9+3!sd$^!tD:P!tD&_Q2kQ2]O4Q2_Q2d!}~$4O5S3`f;g01=lS3a!t0$y!t9&2<O2S3bO3f:Q1kO5f9O4Q1DQ2}!{P%>QS3cO2S3dQ33Q1:Q3cf1Q3HO4Q1Ig01?0S3eO1O3S3fO3O2Q2yQ!z6$@5S3gQ1Bf0Q3HO3g01A=S3h!zX&ig01BES3j!s6&kn010!s#$20!{j$li211xi222bsn10112100021112201Q3J!zN$?!s+$>f0f1i231ai24<access_valuei25?!s6%ed_range!ss&3000120124125O2S3mQ3j!|b&nQ3h!s1&oi261ri276report!sc%60003111270000Q2}!{|%!}g'f0Q3JQ1aQ1cQ3;Q1>f1f4i281ci296c_regsi2:7c_f!s1%;4c_pci2<6c_fcsri2=!sM$svn0112800015012912:12;12<12=!t%+3!sKC:f1f2!sKC@f1f1!sKB2uQ1:O1f1f0!sP>f0Q1lO7O2i2>6resulti2?2m'n200112>!wA$112812?S3pQ3j!#5>%h!s-$!w&2>!w&$!vo+!#3x,Q!#D#%fO1O1!}J=!s+%o!}P'!|/$!}M$qQ3[Q2jO4S3r!}c$!sV/[!~l$!|W-S3sO4S3t!~^93V!}:$IO4S3uQ2JQ3W!~2;^!~2-vO2S3w!sj'TQ2TQ2YO4S3xO4O4S3yO5f:Q2rf9Q1kf8!vw&S3zO3i2@1bpB012@Q36!t61rQ39O2!#:$&!#9?,Q!#9M/Q3@Q3AQ2uQ3CQ3DQ3I!|f$@Q!#8<0Q3LQ3`f;Q2r!#3',S3{Q!~Q&3l!}X7mQ3nQ3o!|A8!xdKzO3!uY,!tv$O1S3|Q2DQ3Cg01CMQ1FQ2@O1S3}O1O2Q3|!uhN!}`%!ug,{Q1DQ!#5@,!#A56!#Nj4;Q!#QK0S3!#N5-2S40!#6-&Q!#6%$!#5~+Q3gQ1BQ!sH%3Q3iQ!#5`2!vx~i2A1o!v}$A!yX&2A!yH3!},6f0Q!zV:!wv/2t!sk22s!zP$!#>_&Q3N!s+$OQ1?Q3Pg01E1!x7$!#>X$g01FP!s6%6Q!#@N$7!vE&4g01H<!s8%!#Te/2Q!w?/S4!#\S+Q1Gg01Iig01JFp,2rcO1g01Km!#PA+42O2O1!#]/+FQ1GQ4!s9/3}!sv+g01MXS43f6g01OD!sl+O2!#]p,Q!sF&Q4!sF:!tc$R`!sD,1!sD4TR!sD?VI!sD:!tH&X;!thAYk!sFA[[!sF2!#`55!s$+S44Q!#E0,!s%1H!tr'S45!s1,6Q3}Q3HQ40f5!#I:$!t-$Q2!w6&O2S47!#JJ%!sA%g01]MQ44Q46O2Q47O3e!z$$cQ3H!#I3%cQ3Hg01_2Q!~p$!sG%1:g01`UQ1KQ41g01b3S48Q46!uO%S49!sc%1:Q40Q49O3eO<O6!#7`1!#S&$4:!#6[%g01bSS4;!#6m'6Q!#B:%sQ3MQ29Q19Q2:O3!{4$dDS4<Q1s!#JH%3O6!#7\&GQ1eQ2?!v1%=!ty%f1S4>Q1B!}4$!#al$!}<$!#9n4QQ!#G+5DQ1:f=!#Oj%Q2\!#G0$4?O4Q2f!#:V3!sT$?O2S4@!#:`$4A!#G%0D!tv,!#Y\$8!x2,BO2S4CQ!#V~$!#GD:3YQ2KQ2lO4Q!#F~+!t|1<!#Qh&4DQ2EQ2i!#Wv,_O2S4E!s~6!sd+>O2S4F!ue&P!#G#3f;Q1if:Q1kf9!#4Z$!#4U$0S4G!vv,!#=r4!#=a$!t@80O2S4H!t@&!#JB$O4Q3wQ!#=Q$!#5t4!#5o%g01gQS4I!xKHq!vM,4D!x%$!v5&K!sT1[Q4F!uk,!s:%!#Wd%Q1gO2S4JQ2c!wh9!x[0!uZ1;!yX+P!uW+!z''4?!#@;&!ue&1i!ue60!sy'!#Zu4^Q!#Yx9Q4!zx,a!u,&S4KQ2eQ!#W?$f9Q!#Vv-Q!#dy8!#f:7!s8+!#gy%S4L!{1,M!s1'!s9,NQ!#dC$4NO2O3S4Og01i=S4Pg01iiS4Q!#cp,{O1S4R!#cp+!sv$!#cp&=Q!#d3'28!s<'29Q1H!#c~%1H!t0%!}_$TQ2<!y%-!v[-!u~&!vU/gQ2R!y/$Q2kQ2p!wW&!#iO7!v++wO1S4UO1S4VO1S4W!uh,XO2S4Y!#Zt-Q2tQ!#Z_'4OO2S4Z!#Z_&Q!#ZZ$2rO2Q4ZO3dQ!#ZE&Q2|Q4O!#Z@-!#Yv&Q!#Yq'!u^$O4O2S4[!#Yq&Q35!s^%4[!#Yl$jUS4\!{/$:!#?u,!uq$!}gJ4J!}]2S4]Q!#HD'!s_&SQ4!#V/$!{=24Y!#@r0i2B1t!{B$Bg01l>S4^Q4Q!#8B/4SO3S4_O3S4`!#[j$lfS4a!x,$`!#9J+4:!xc%2!#I//!s9%g01mDS4b!#9#%4SO3Q!#9`$!sF$6O5!#Ij24XQ2<!#Ij,1:f0!#F=5!xY/cO2S4d!#C8-1:Q4dO2!#:f%4YQ3bO3S4eg01o0!t1+6!#;q&eQ4dQ1:eO3Q!#5#$4G!w`6!w382R!w32S4f!w64!~84!#qO-!#HY:!s;8!s/%}!un%g!~F3!s$/S4h!s95i!~e'i!}[%jg020ZS4k!~]-3O1!~Z-h!#oL0;!~}$O1S4l!}H7!#4Q4tO!tn<mQ22Q4lQ4m!t[%nO2S4o!#380!w,%r!#6O&dO2S4pQ3s!#8M$4fO4S4qf:!#3&?2!w676!tf;!tj%rO2S4s!|@/S4t!#3G0jO2S4u!#3G14YO2Q4u!#3G3j!#3GAo!#3G'v!#3G/jO1Q4vO3dg021F!#3>2!v=3eO2!v:0f:!{h-MQ4l!s2$n!#Fd$w!#Lb2!t&'!vo$!sE:4tO2Q!#4u:!t]&UQ4HQ!#b@63Z!#Al54C!#5'%h!#>S&!#aR13_!#Wh2O4S4xO4f;Q4w!#AC/2!#4~$!~/%f0O5g0231S4y!t{@p!t{+!s|%f0!s{1i2C1y!t$$CQ4wQ4sg024ZS4zQ4XQ4r!{%$n!xF$0Q4rO2O5O4!tI$6BQ1Bg027fS4{!$/`%Q4dQ3v!$%\,CQ1sQ1s!#~'/BfAQ1g!#~+9:f9f8ORQ4GQ4tg029d!t%CW!t'RQ36Q30Q1r!s+$bQ30f0Q1CO3i2D1z!v$$D!uf&1CO2Q4:g02;bQ1rg02=MS4|Q!$,\%8O1S4}O2S4~Q1[Q1HQ1]O2S50!$,W%4}O2!s?'\Q1]!s7$S51O2!#mY$!#m_%52!$-/&!sd$3g02>5S54g02>QS55!s`%f1O3pB0000i2E2Ha!tw$ES56Q53Q54!si&!t'0!sF$7Q1Ig02?5S58O1Q3BQ58O1g02?aS59Q30!s3$@?S5:!s3+]S5;g02AAS5<!s;'AlS5=g02BKS5>Q5>g02BkS5?g02CKS5@Q!sQ&Q5=Q!sG$Q!sB%oS5AQ30g02DZS5B!vu$HO2S5Cg02E=S5DQ!s<&rO2S5EO4g02EdS5FO7Q!s}9Q!sx$Q5Eg02FDS5Gg02FkS5H!s<$!ss%!vi$IQ19O3S5JO4Q5FO7O7g02GN!sz,?O2S5Kg02H0f0f2Q2tQ2yQ25!#5N%yg02Hbf0f2O2Q25!#4W$IN!u:%f1O3O4S5Li2F4__ffpB212Fi2G8__varmap!s8$Gi2H5__wit!s5$H!$3g,r!y6&r!w~$O2f0i2I7__arith!sT$Ii2J6__sat0!s6$Ji2K!s6%1!s6$KO2S5M!#Q\$!{;,AQ1Bf9f0Q1JO4!{8%f5Q4:Q5MO6OUQ1aQ!}i1]!$4I,D!|f6CfBQ4BfP!|f8;!|f$0OS!s{1!#d~1`!#d~'f_!t<+E!t:&X!t<-DfC!#Q|/9!#:V&fQ!tO8<!tO$1OSg02ImS5NQ1ap-!|k&!s2%i2L2ms!{x$L!#O2$!sG+O1S5Og02JhS5P!s?%!sH%!{[$KOp-0!s%%g02KmS5QO4S5RO4S5SQ4>Q1BO1Q5NQ3Bg02LKS5TO1!tN5!tH%!~M'UQ1b!}>$TO1O1S5VQ!tH'!sZ5Q5OQ5SO4S5WQ4>g02MJ!sa'Q5U!sx'XQ5P!s=-Q5VQ5WO4S5Yg02N7Q5XQ!s1%mS5Z!sO0WQ5Z!tJ=S!sD+Q5Rg02Od!s1$Qg02PUO3!#HL$O3Q4>O4!#8[$QFS5[!t0+1BO2O8!#SGC!s+0iQ2h!#;z$3[Q2[O4S5\!#RG%aO2S5]!sO'LQ2nQ2lO4O4!#m,3!#<m&2a!#WT$5^Q2\Q2`O4Q!#WH'3Y!#Y%5;!wY%_!s,%`O2S5aQ2]O4S5bO4S5cO4S5d!#ySBM!tD&eQ2PQ2!yI$f!u:&!sy$g!sX34@!#>e%bQ2IO4O4S5h!sW&bO2S5i!sW1gQ2W!#|W$5j!#UB+3V!#|<'5kO4S5!v:$S5mf>Q1if=Q1kf<!#Ct$5n!#YQ'5oQ5[!xq05oO2f2Q1cQ1d!~#6a!#p#+5pf`!~++F!~&%!vm$HO1fY!~4-EfD!w,0:!#Eb'5q!$=W%!~72OOS5rf=g02R2Q4dO1S5sf<Q1kf;!u9$f0O;i2M5lemm!#;R$Mf0g02SWS5tQ1:Q5sQ4dg02T3Q4cQ4~Q52Q56Q57Q1IQ!#;Q-Q!#;L%Q!#;G%Q5;!#9k8!#:&?CQ!#:g'4cO2S5u!#9j%!s^BuQ5GQ!#:?,Q5KQ5L!#9A$!#95$!#9+24c!#9+$4c!#9+'!#8y$!#8o$!#8e$!#@O&HO2O3O4!#Oq&dQ5sO3g02U]!s6&1:Q!#cIH!s+0!$'>$!}[$RQ3VO4S5vQ5iQ5jO4!$'I+5fQ!{Q5!$+Y%S5w!}56<!#Kl'2S5x!#cm$5yO4S5zO4S5{!}/C!#3@$S5|!~p$[O4S5}Q!#39/N!#39%S5~!|o&cO2!sn03S!}=$!#323!$'7$S60O4S61!sj$62f?Q1if>Q1kf=!#c9063!|P<bO2S64!|S$S65O2S66fa!|X+G!|V2Z!|X-FfEQ5`!$Fs'!|B0OOf>f0!~E/!#V2'!#UM$5oQ5rf=Q4d!|W,!#_|P!#_m+O1S67O!#Pg26!#^{$?Q68O2O3S69Q4PQ!#_e'!#_]-!sd$!#_]+1UQ1pO1S6:!sI&6:!sD$4SO4S6;!#S=5!s+6O!#6x&Q2J!#6u$6<!z@-F!z/-H!yy$6=!#6m%Q4p!sq05wQ2RQ2U!{G%5kO4S6>!#jU:5^Q2W!yG$S6?Q!#ix2!#d]&5q!#jY&6@!yc'O!$#b&5pO2S6A!s`1o!#;#&S6BQ3[Q3\O4S6!sh$DO4S6Ef=!#Up6;Q4VO1S6F!|Z-6G!#6:-!#U@/69O2S6H!#U@2dO2Q6H!#U@269!#U@@6!$<T'6I!#U@-!s^$6IO3d!#SeA!vp&\!}k-oQ6=!#=~&!wm3^!wm$!w@$JQ4EQ!}S%K!wp<e!~9$!y0$L!#4J55!#>m%6MQ2T!#<x&6N!wk&66O2S6O!s[1XQ4H!y?0O4O4f>Q6G!}@0!#Tj'^Q4QfEQ4_O3S6PfEQ!#bP$6P!#3'2EO2!#bD%fEQ4bfE!#b@&g02V9S6QfEO1O6O5!~<,!y$$!xY/!~<C!$R`7!s5%oO1S6R!~@5S!s95T!~S'T!~S%U!~S0!tK&<O1S6V!#_c-!sq$!~`06RO1S6W!~`'W!~`-X!~`<!~A3E!~1-6>O4S6YQ1kQ!|A%Z!|A6;Q!|91[!|9=UO2S6\!|926GO2Q6\!|94U!|9BX!|9+]!|90UO1Q6]!|9Z4H!|9-!{o16NQ!z{5!#Dv&6^!#5?+_!{%'[!{%>D!{%&`fD!{%'`!{%3D!{%,DQ4bfD!#jC'6QfD!z|4Zf=Q!wD/!#::E!{&/8O1S6aO1S6b!zX'c!zk5d!zk'd!zk%e!zk4O!zc0c!#:E35O1S6f!zc'f!zc-g!zc0!z6%!zi0!#8l,6@!wB$!#8S$6AQ6C!w<$=!#fj9;Q4UO1S6hO1S6i!zm/j!zm=eO2S6k!zm3[O2Q6k!zm4e!zmBg!zm+l!zm0eO1Q6l!zmQ6BO4S6m!zb'S6n!vI4!#7E,6M!{=$!~4%6OQ!z_,j!z_>F!z_&ofF!z_'o!z_3F!z_,FQ4bfF!z_/F!z_&!#qx$37Q5qQ!$Oi$4SO2S6pO2S6qQ!#q~,5`!#BP&S6r!#Z0&LQ19Q5qO2S6s!s7$bQ!#ro&f0O2!s[,D!t8&5qQ6r!#rE%5qO!#s~&6sO2g02WeS6tQ5qO1O6Q1KQ6s!u8$g02YRS6uQ6s!s@%!t4,!sL&6pO2O2Q5qO3e!sE&6q!s5&!#us$5q!vQ&vQ4bQ5q!v''!su+6vQ5q!#sP/6!$OB&!x0D!#R8%S6w!x3,S6x!x64!#:QE!~S-!#s'$S6y!~='z!~P5{!~P'{!~P%|!~P4t!~P0z!#~N0!$d%&!$c8$!~H&}!#:,5!{6%!s2&JQ4EQ5bO4S6~!#7'$6xO4S70f>!#9w6!~0/71!{</!~01|O2S72!~03jO2Q72!~04|!~0B}!~0'73!~00|O1Q73!~0LvQ5iQ6^O4S7!#C#4eQ2R!#BO$75!x~,5w!~0,!#C2;|Q2NQ2[O4!#;#,!s+%CQ5x!#I^%!#O5$S76O!$HU9c!#WT'O2S77!so1c!#OP-60O4S78O4S79O4f?Q71!#O?/!#3e/Q5`!|;$Q5`f0!#:d'63Q!xP$!x1/!{7:2!{@4!#:m12Q6yO1S7:!{847;!s95<!{K&7<!{K$7=Q24g02Z3S7>Q!$l>/!#{G/!sq$!sW$?!sI']!sD-:!{q,2!zp%}O1S7@Q!$/3$7@!sb%AO5S7B!{y92EQ6~O4S7C!{k,D!{k6!{n%hO1S7EO!{s-F!#]N/7G!{v07=O2S7!#L&271O2Q7!#L&37=!{vA!u8$!{v%!#L&/!s^$7I!#lk$Z_S7JQ1BQ1lf<!#yu%66!$,'+7AO3O3S7KQ45Q3C!$F},9Q!$^O&!y^$2S7Lf!zo$!$X2%!$ND,!$HT'7?f0!vo0!|p/!|_%5yO4S7M!|T%79O4O5f?!tg&71Q3bO3!{+$O5f=O4!{'&!$H{&7GO2S7Ng02\OS7OQ1Bf<Q65!$}L+?!$}Y-@!s3/A!s3/B!s3/C!s3/D!$D~8S7P!$Dt<!s%^4!$%/'S7Q!|45!#L>47!#L>47TfDQ7Kf8Q!$F&3!uG%!$1p$2^?S7UQ7KQ1KQ64Q1M!#DI$7VO2S7W!s<$5Q48Q7TO1O2!#?j%7K!#=',5!|P$S7XO2S7Y!s?&7W!sS8!#?-$66O2S7Z!}0%2Q7YQ4<Q66!}C$A!$3C$!s|&O6g02_mS7[Q30!#5n'O1S7\Q7X!u&'KQ1R!ss&S7]Q5t!{o$]Q7Xg02`JS7^!sM$!sJ$3O4O6!s}$`mS7_Q64Q7V!sB$T!#bL%7VO2O5O5O:g02bTS7`Q7NO1O;!#5u,Df>Q!~3/!#5uB!#5~1!#>R36a!w}'a!x85b!s95c!#6#&c!#4j$dQ24Q!#5z-!#IQ'1UQ!sg$!sM$e!#5u6a!#5u0^!#5m%1^!sZ%fO5S7!#J20!#5\$!#;,/fQ5gQ6wO4S7h!#AO'7iO4S7j!#>k7!#5v0k!#5v0l!#5v0dO2S7m!#5v2FO2Q7m!#5v3d!#5vA!#Ix'7n!#5v/dO1Q7nO3dQ!#5q@f!~X%oQ45Q7LfC!#5SBe!#5S42nQ7MO4S7p!#5E6F!#5EBlO2S7qQ!#5@,7PQ7SfCQ7o!~N:C!~N%Q7UQ7o!~I-6O1S7rO2S7s!~I-S!~I/o!~I01^O2S7tO2S7u!~I's!sS87Z!yY%2Q7u!~>-f!~>+!sD$6Q!~9+7\Q7t!~10!sf%S7v!~1'vQ7tQ!~++1^!~+'Q!~#&r!~#$S!~#'r!~#'Q7`Q7q!}z2jf>Q!z7/!#@qK!}z:12Q1Q!}U%w!s,%x!}o5y!s95z!~&'z!}#%{!~&3!%,h-!sg$!sM$|!~&7x!#@y3PO1S7}!#@y&}!sb%~O5S80!#@y;5cO4S81!z[$iO4S82!#@y8!v<2v!uH&83O1S84O1S8!$Y6'O2S86!~C08!#J307{O2S88!~C3kO2Q88!~C4{!~CA!uR$!~C$89!~C0{O1Q89!~CE~!~C$8:!~C&B!~CC|!~C+!~2%!#5r/}Q5]Q76O4S8;Q77Q78O4S8<!~T1k!~TB87O2S8=!~T3RfBQ8:!~T:B!~T,8:!~T-PO1S8>O2S8?!~T-R!~T-8:!#=w0}O2S8@O2S8A!s?&8?!sS87Z!y{%2Q8A!~T-~!#=l+}!~T48@!#=_0!sf$S8B!~T&8BQ8@!~T,7}!~T28>!s=$R!~T&8>!~T/8=!~T1!{1$!zH/!#=PE!~E/!#LG-bO1S8C!~/48D!s95E!~B&8E!}7$8F!#=F3:!}|,!sg$!sM$G!~B6!t@$!~B16O1S8!$TJ&8!$TJ$8IO5S8J!~B0!~1%!zf&hQ6OQ5lO4S8KO4S8L!#==7!}x1M!}x1N!}x08FO2S8O!}x286O2Q8O!}x38F!}xBJ!}x+P!}x/!s^$8P!}xD8I!}x%Q!}x&A!}xB8G!#==75zO4S8RQ1kQ!}g286!}gCNO2S8S!}g3QfAQ8Q!}g:A!}g-Q!}g-7O1S8TO2S8U!}g-Q!}g/Q!}g08HO2S8VO2S8W!}g'U!sS87Z!yH%2Q8W!}g,8I!}g+!sD$!}g2V!}g0!sf%S8X!}g'XQ8V!}g,8H!}g3T!}g$Q!}g'T!}g0S!}g2Lf>Q!z7/!#==E!}g:1;Q18!}F%Y!}Y5Z!s95[!}l'[!|a%\!}l4W!}N-Z!}l']!}l7Y!}l0!#Hm$!s/$!sZ%^O5S8_!}d0!$6_$!}S%`!#Vj:!#<U$!#JS+2S8b!}[1c!}[1\O2S8d!}[3MO2Q8d!}[4\!}[B_!}[+e!}[0\O1Q8e!}[E^!}[%f!}[&@!}[C]!}[+!}J%!s2&;Q77Q61O4S8g!}[1M!}[CcO2S8h!}[245f@Q8f!}[:@!}[-f!}[-}O1S8iO2S8j!}[,45!}[/f!}[06fO2S8kO2S8l!}['j!sS87Z!y?%2Q8l!}[-^!}[+!sD$!}[2k!}[0!sf%S8m!}['mQ8k!}[,6f!}[3iQ1RQ45!}['i!}[0h!}[2`f>Q!z7/!#RnH!#Go&!#}8-S8n!}?5o!}?'o!|<%p!#GI3!%NY,!sg$!sM$q!}?4]O!#it%5S8r!||6!s2&!#;b'O4S8s!#;_8!}&0t!}&1u!}&1pO2S8v!}&3bO2Q8v!}&4p!}&Br!}&+w!}&0pO1Q8w!}&;4_O3S8x!|w&?!|wCq!|w+!$9d$!|f3b!|fCuO2S8y!|f23Gf?Q8x!|f:?!|f-xQ65!|S,3G!|S/x!#QG0HO2S8zO2S8{!u_$!sK47Z!$i1&8{!|K,!$ht&!si&!|K3z!|K0!sf%S8|!|K'|Q8z!#Q?,!#;$21RQ1RQ3G!|K&1R!|K0y!|K2sf>Q!yX/!|K:;!|H4!|`:7!%Z4&8}!|Y5!%Xs490!|l&90!|E$91!#sa0!#:d-!%Wv-!sA2}!#Em0V!#;#%1V!s{%2O4S93!}%&!$H[$!#P_7;Q83!tm14O2S95!#sT;91O2S96!|l3tO2Q96!|l391!|lA!tp$!|l$97!|l/!s^$97O!#sT=!$Bu-5~Q4HQ!$AU$f?Q95!#q9=!#;W-92O3O3S98fb!{/&98!vF&6!tc$9!s?5!zf&HO2S9:O2S9;Q99!sK75!wR$S9<O2S9=Q9;!sK67Z!ww%2Q9=Q4b!|:&92!|:,V!|:49<!|:1!sf$S9>!|:&9>Q9<!|:-V!|:,!sk/:Q64Q6uQ64O1!sD$6tfb!$0'/63!yN%!xz/!|94!|?+!#e]@!|E7!s/%6V!|/3!s$5S9?!s95@!|T'!#sU$9AQ!$q$+H!|6,!sa$!|6&!$pn2!u625!tH7BQ!$p_$9B!t5%CO2S9D!|fB!#3J1!v@/u!t35!t;,EO2S9!#tj09!#tj09AO2S9!#tj295O2Q9!#tj39A!}4BD!}4+!#tj/!s^$9!$An$!$lU062f?f0!|l6C!#:H%95!$o{+9CO3O3Q9FQ4zQ94Q9E!vg$C!#7L%9E!$lE$g02d<!z/&!ud%1aQ9G!t_%!s1$Q5nO3eO4OB!s$3i2N3sfEpB212N!s9%Q5sf0O6i2O1H!s>$O!tq&O!s+$0O6OB!sV'Q2Ag02eaQ2?Q!$k#%^O2Q!$ji'!s4$!$ji%_!$j^0!$iv%!$jF$1^!$jF+!t4$E!$j=/!sb012E!$Un/30!$Uq2g02gZQ30f1O2Q!$j>+h8!$U$8!$V6Zg02h\!tM$3O2S9!$Uc&S9K!scA9JQ5GQ!$im%IQ1?O3!$VF+1jQ5>!$Wt<!t&J!$W?+O8!$WA:i2P4__x1!w6$P!u>$!$WR%f0!w|$f0!w?$O!%vZ+!vo$1[f1!$Wi%!wZ-Pf0Q5_f6O2!$iw&Q7__sat49!s7$Qi2R!s7%5!$XF$Ri2S!s7&!$j2$Si2T!s7&!sj%TO2O6OB!$X7&mQ1c!%u8%!%tv7CO2!%seT!%rX,O7O3ei2U3SPR!tN$Ui2V3CTR!v?$Vi2W4SP48!s4$Wi2X2F!s@%Xi2Y2LK!s2$Yi2Z2CH!s2$Zi2[2s!%-L$[i2\1m!s1$\i2]2fc!s2$]i2^1F!s1$^i2_3s4v!s3$_i2`3s3!s3%`i2a3s2!s3%ai2b3s1!s3%bi2c3s0!s3%ci2d3ra!s3%di2e2iw!s2$ei2f2g!s2%fi2g2n!s2%gi2h3ra!%y5$hi2i2t6!s2$ii2j2t5!s2$ji2k2t!$%r$ki2l2t!$;<$li2m3s1!yS%mi2n3s1!}p%ni2o2s9!s2$oi2p2s!vQ%pi2q2s7!s2$qi2r2s!t<%ri2s2s!t<%si2t2s!t<%ti2u2a!sV%ui2v2a!sV%vi2w2a!sV%wi2x2a!sV%xi2y2a!tl%yi2z2a!#4d$zi2{2a!tw%{i2|2a!tv%|i2}2t!sJ%}i2~2t!sJ%~i302t!sJ$30i312tp!s2$1i322g!s2%2i332s!s2%3o").
Qed.

(* [comment removed for export] *)
Definition renf_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (o m0 : mem) (C : Z -> Prop) (st1 : mstate) (g b : aptr) (idx n : Z)
    (r : mstate * optr) (ms' : machine_state) : Prop :=
  exists st' p t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    r = (st', Some p)
    /\ ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (conc st' p)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (ret_pc ra) fc None m' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))
    /\ mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m' /\ stk (run_segments psegs rc_inp rc_sp rc_mb) m' lo (bv_unsigned sp)
    /\ rmrep st' m' /\ ticks_ok st' /\ rpres_except C m0 m'
    /\ enf_leaf o st1 g b idx n st' p.

(* [comment removed for export] *)
Lemma renf_implT :
  forall (sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' ra s0v s1v s2v s3v s4v : word) (F : bvmap 5 word) (fc : bv 32)
         (o m0 m1 : mem) (s : PState) (st1 : mstate) (g b : aptr) (r : region) (idx n lo : Z) (C : Z -> Prop),
  let mr := get_meta_rec st1 g in
  let stride := get_stride mr in
  let ctr := c_mmap_counter (ctx st1) in
  rmrep st1 m1 -> ticks_ok st1 -> unk_agree st1 o m1 ->
  mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m1 -> stk (run_segments psegs rc_inp rc_sp rc_mb) m1 lo (bv_unsigned sp + -48) -> ATOP <= lo -> lo <= bv_unsigned sp - 48 ->
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m1 (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 ra] ->
  rpres_except C m0 m1 -> (forall a, lo <= a < bv_unsigned sp -> C a) ->
  (forall a, r_base r + snd b + 16 + stride * idx - 4 <= a < r_base r + snd b + 16 + stride * idx + stride - 4 -> C a) ->
  0 <= ctr < 2^32 ->
  slot_ok st1 g b r idx n ->
  rimplT o (enframe_full st1 g idx n ctr (fun st2 p => ret (havoc p n st2, Some p))) s
        (fun res s' ms' => s' = s /\ renf_post ra sp gp tp s0v s1v s2v s3v s4v s5 s6 s7 s8 s9 s10 s11 F fc lo o m0 C st1 g b idx n res ms')
        (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 RMLOCK)
                 a0 a1 a2 a3 a4 a5 a6 a7 (pw st1 (Some g)) (wz idx) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 0x1b458) fc None m1 (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  intros until C. intros mr stride ctr MR TK UA MI ST CLO LO FR PE CST CSL CTR SO.
  destruct SO as [Hmem Hr Hk B0 B16 IDX LI32 SPAN S16 SMOD S31 N0 NS NOGRP HDR0 Q16 SSL MSL AVr FRr FBr MPL SCr].
  fold mr in Hmem, IDX, LI32, SPAN, S16, SMOD, S31, NS, NOGRP, HDR0, Q16, AVr, FRr, FBr, MPL, SCr.
  fold stride in SPAN, S16, SMOD, S31, NS, NOGRP, HDR0, Q16.
  assert (SPAN1 : snd b + 16 + stride * (idx + 1) <= round_up_pg (r_len r)).
  { eapply Z.le_trans; [|exact SPAN]. apply Z.add_le_mono_l. apply Z.mul_le_mono_nonneg_l; lia. }
  clear SPAN. rename SPAN1 into SPAN.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  atop_facts.
  (* [comment removed for export] *)
  destruct (rslot_facts st1 m1 o g b r idx MR UA Hr Hk B0 ltac:(lia) SPAN S16 B16 SMOD HDR0)
    as (x3 & x2 & x1 & WRs & Y & E3 & E2 & E1 & CB & R4 & PEND & RC & RI1).
  fold mr in WRs, Y, E3, E2, E1, PEND. fold stride in WRs, Y, E3, E2, E1, PEND.
  pose proof (rmeta_chunk_facts st1 m1 g MR MSL) as (MM & G0 & GC & GI1 & GI2 & GDJ & GRG).
  atop_facts.
  set (G := conc st1 g) in *.
  pose proof (GDJ (fst b) r Hr Hk) as GR.
  change (get_meta_rec st1 g) with mr in MM. unfold meta_cells in MM. rewrite Hmem in MM.
  unfold pw at 3 in MM. cbn [oconc] in MM. unfold meta_word in MM.
  set (B := conc st1 b) in *.
  pose proof (byte_range x3) as X3. pose proof (byte_range x2) as X2. pose proof (byte_range x1) as X1.
  assert (SK : 0 <= stride * idx) by (apply Z.mul_nonneg_nonneg; lia).
  rewrite Z.mul_add_distr_l, Z.mul_1_r in SPAN.
  (* [comment removed for export] *)
  pose proof (bytes_at_read (run_segments psegs rc_inp rc_sp rc_mb) m1 _ _ 0 1 Y ltac:(lia) ltac:(cbn; lia)) as RD4. cbv [take drop Z.to_nat Pos.to_nat Pos.iter_op Nat.add] in RD4.
  pose proof (bytes_at_read (run_segments psegs rc_inp rc_sp rc_mb) m1 _ _ 1 1 Y ltac:(lia) ltac:(cbn; lia)) as RD3. cbv [take drop Z.to_nat Pos.to_nat Pos.iter_op Nat.add] in RD3.
  pose proof (bytes_at_read (run_segments psegs rc_inp rc_sp rc_mb) m1 _ _ 2 2 Y ltac:(lia) ltac:(cbn; lia)) as RD2. cbv [take drop Z.to_nat Pos.to_nat Pos.iter_op Nat.add] in RD2.
  rewrite Z.add_0_r in RD4.
  replace (B + 16 + stride * idx - 4 + 1) with (B + 16 + stride * idx - 3) in RD3 by lia.
  replace (B + 16 + stride * idx - 4 + 2) with (B + 16 + stride * idx - 2) in RD2 by lia.
  rewrite <- (le2_lohi (bv_unsigned x2) (bv_unsigned x1)) in RD2 by lia.
  (* [comment removed for export] *)
  unfold enframe_full, enframe_read_off. change (get_meta_rec st1 g) with mr. fold stride. cbv zeta.
  assert (Hp0 : slot_start' mr idx = (fst b, snd b + (16 + stride * idx))).
  { unfold slot_start'. rewrite Hmem. cbn [default from_option id]. unfold aadd, UNIT. cbn [fst snd]. fold stride. reflexivity. }
  rewrite Hp0. unfold aadd. cbn [fst snd].
  apply rimplT_rd8. rewrite E3.
  change ((stride - IB - n) / UNIT) with ((stride - 4 - n) / 16). set (slack := (stride - 4 - n) / 16).
  set (K := fun off : Z => let '(st2, p) := enframe_at st1 g idx n off in @ret (mstate * optr) (havoc p n st2, Some p)).
  set (off0 := if bv_unsigned x3 =? 0 then Z.land ctr 255 else Z.land (bv_unsigned x2 + 256 * bv_unsigned x1 + 1) 255).
  set (off := fold_off off0 slack).
  assert (OFF0 : 0 <= off0 < 256).
  { subst off0. destruct (bv_unsigned x3 =? 0).
    - split; [apply Z.land_nonneg; lia|]. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia.
    - split; [apply Z.land_nonneg; lia|]. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
  assert (SL0 : 0 <= slack) by (subst slack; apply Z.div_pos; lia).
  pose proof (fold_off_le_slack off0 slack OFF0 SL0) as OFF. fold off in OFF.
  assert (FIT : 16 * off + n + 4 <= stride) by (subst slack; Z.div_mod_to_equations; lia).
  match goal with |- rimplT _ _ _ ?Q ?ms => 
  assert (GOAL : rimplT o (K off) s Q ms) end.
  2:{ assert (OFFa : bv_unsigned x3 = 0 -> fold_off (Z.land ctr 255) slack = off).
      { intros E0. unfold off, off0. rewrite (proj2 (Z.eqb_eq _ _) E0). reflexivity. }
      assert (OFFb : bv_unsigned x3 <> 0 -> fold_off (Z.land (bv_unsigned x2 + 256 * bv_unsigned x1 + 1) 255) slack = off).
      { intros E0. unfold off, off0. rewrite (proj2 (Z.eqb_neq _ _) E0). reflexivity. }
      clearbody off.
      destruct (Z.eqb_spec (bv_unsigned x3) 0) as [E0|NE0]; cbn [negb].
      - rewrite (OFFa E0). exact GOAL.
      - apply rimplT_rd16. unfold aadd; cbn [fst snd]. rewrite E2, E1. rewrite (OFFb NE0). exact GOAL. }
  subst K. cbv beta. rewrite surj_pair_let. apply rimplT_ret.
  (* [comment removed for export] *)
  pose proof MR as (WF' & CX & GL & _). destruct GL as (LK & _). destruct CX as (CH & _).
  eapply evt_cut.
  { eapply (renf_glue_walk sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' (Z_to_bv 64 n) (pw st1 (Some g)) (wz idx) ra s0v s1v s2v s3v s4v F fc m1 st1);
      [exact CH| exact LK| exact FR| lia| exact CTR]. }
  intros ms' ->.
  unfold renframe_entry.
  eapply evt_mono.
  { eapply (renframe_walk ra sp gp tp t0 t1 t2 s0v s1v a4 a5 a6 a7 s2v s3v s4v s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (pw st1 (Some g)) (Z_to_bv 64 n)
              (pw st1 (m_prev mr)) (pw st1 (m_next mr)) F fc m1 B stride n idx ctr (m_avail mr) (m_freed mr)
              (m_last_idx mr) (m_freeable mr) (m_sizeclass mr) (m_maplen mr) (bv_unsigned x3) (bv_unsigned x2 + 256 * bv_unsigned x1)).
    all: lazymatch goal with
         | |- rw_cells _ _ (bv_unsigned (pw _ _)) _ => unfold pw; cbn [oconc]; fold G; rewrite (wz_unsigned G) by lia; exact MM
         | |- mem_inv _ _ => exact MI
         | |- wr_at _ _ _ _ => exact WRs
         | |- ov_read_bytes _ _ _ 2 = _ => exact RD2
         | |- ov_read_bytes _ _ _ _ = Some [b8 0] => exact RD4
         | |- ov_read_bytes _ _ _ _ = _ => exact RD3
         | |- bv_unsigned (Z_to_bv 64 _) = _ => apply unsigned_lit; lia
         | |- _ => idtac end.
    all: try (unfold pw; cbn [oconc]; fold G; rewrite (wz_unsigned G) by lia).
    all: try lia.
    - subst stride. unfold get_stride, UNIT. reflexivity.
    - intros off' O1 O2. pose proof (Q16 off' O1 O2). lia. }
  (* [comment removed for export] *)
  intros ms' PO. cbv beta in PO. unfold ren3_post in PO.
  destruct PO as (w0 & w1 & w2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & w3 & w4 & w5 & w6 & m' & -> & EM & MI').
  split; [reflexivity|].
  fold slack in EM. fold off0 in EM. fold off in EM. fold slack off0 off.
  set (res := enframe_at st1 g idx n off) in *.
  (* [comment removed for export] *)
  assert (S31n : stride - 4 - n < 2^31) by lia.
  destruct (renframe_mrep st1 m1 g b r idx n off MR TK Hmem Hr Hk B0 ltac:(clear -IDX LI32; lia) ltac:(unfold stride, mr in SPAN; clear -SPAN S16; lia) S16 S31n NOGRP (proj1 OFF) N0 FIT (Q16 off (proj1 OFF) FIT))
    as (MRr & TKr & CONCr & FSTr & SNDr).
  fold stride B res in MRr, TKr, CONCr, FSTr, SNDr.
  change (conc st1 b) with B in MRr, CONCr. change (get_stride (get_meta_rec st1 g)) with stride in MRr, CONCr, SNDr.
  fold res in MRr, TKr, CONCr, FSTr, SNDr.
  set (P0 := B + 16 + stride * idx) in *.
  rewrite <- EM in MRr.
  destruct (rmrep_havoc (fst res) m' (snd res) n MRr TKr) as [MR' TK'].
  (* [comment removed for export] *)
  assert (PE0 : rpres_except (fun a => P0 - 4 <= a < P0 + stride - 4) m1 m').
  { rewrite EM. apply (rpres_enframe _ m1 m1 P0 stride off n idx B (rpres_except_refl _ _) (proj1 OFF) N0 FIT); [unfold P0; lia| unfold P0; lia|].
    intros x Hx. exact Hx. }
  assert (ST' : stk (run_segments psegs rc_inp rc_sp rc_mb) m' lo (bv_unsigned sp + -48)).
  { eapply rpres_except_stk; [exact PE0| exact ST|]. intros a Ha. cbv beta. unfold P0. lia. }
  assert (FR' : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m' (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 ra]).
  { eapply rpres_except_rw_cells; [exact PE0| exact FR|]. cbn [cells_size csize Nat.add Z.of_nat]. intros a Ha. cbv beta. unfold P0. lia. }
  release_frame FR' ST' (bv_unsigned sp).
  unfold renf_post. exists (havoc (snd res) n (fst res)), (snd res). do 14 eexists. exists m'.
  split; [reflexivity|].
  split. { unfold wz. rewrite conc_havoc. rewrite <- CONCr. unfold res. rewrite conc_enframe_at. reflexivity. }
  split; [exact MI'|]. split; [exact ST'|]. split; [exact MR'|]. split; [exact TK'|].
  split.
  { rewrite EM. apply (rpres_enframe C m0 m1 _ stride off n idx B PE (proj1 OFF) N0 FIT); [unfold B; lia| unfold B; lia|].
    intros x Hx. apply CSL. unfold B in Hx. lia. }
  exists off. split; [exact (proj1 OFF)|]. split; [exact FIT|].
  split. { clear - FSTr SNDr. destruct (snd res) as [p1 p2]. cbn [fst snd] in FSTr, SNDr. subst. reflexivity. }
  split; [reflexivity|]. split; [reflexivity|].
  unfold off, off0, slack, enf_off0. fold mr. fold stride. rewrite E3, E2, E1. reflexivity.
Qed.
End CANSEC1.
