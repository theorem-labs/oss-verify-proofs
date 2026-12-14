(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx. (* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. Import MM15.F_malloc_fast. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM11. Import MM11. Import MM11.F_malloc_enframe. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocFacts_A. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocKit_A.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import Malloc_fp. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM08. Import MM08. Import MM08.F_malloc_enf.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require Import RMallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require PM21. Import PM21. Import PM21.RF_get_meta. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require Import RMallocKit_B. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require PM22. Import PM22. Import PM22.RMallocKit_B2. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require Import RF_enframe. Import PM22.RMallocKit_A. Import PM22.RMalloc_fp.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require PM01.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RF_malloc_enf () := KReplay.lz_vm "#$U<I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1C:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW6M!s>$:!s,%Tree3memI9!t;tSpec!t;&6mstate00C!t5t3Lib4Step8rw_cells!wO;?!s<23Run<run_segments!w7z7PlainU94PImg5psegsC8!t8s6RunCtx6rc_inp!t-|5rc_s!t,~rc_mb!wN~inU9:R!zS%Rep4RCTX!t=~!t=2?rctx_head!zh&!tH~!tH16RMLOCK!#3~+4Init9Datatypes4list02I!}Ux5Cells4cell00K!t1~!t1%2C;!#67~4MM159!vx+2wz!#9X=Z01!w:B1C56Stdlib6ZArith6BinInt1Z3addC!#:~?;bv_unsigned!tS@3!w<~!w<&!u>=2le!tk@2I!v@15Logic3and!#8~v!#:5->c_mmap_counter!t;~loc3ctx!vB>t!xv=pow!xvAD!xv-_in_range!sYA:bv_modulus!#=&}<evt_step_genI!#=-I>Riscv!sE+=machine_!#?%%!yD82eq!#?Cz6MState2MS!t-y5Frame3mkR!#4f~!#4f%=F_m!sL&ree3sxv!y=A7Z_to_bv!#:H~!#:H0>renframe_entry!#6<;6option02!w\u6Common8PropExec7seg_romK!#K3C1!}^B!vl&_obligation_1K!#JV?5Instr5instr06!sRHmsize03!#9n<bool01!#KvH9bvmap_set!{dy3Mem4sx32K!t]H4tree0!sSP1!yYD!sH3!#3Y+1I!sbC0C!#5+X:fetch_wordI!woA0!x7B2!tPZ8is_ecall!tN=prod00I!z_M!#7C,!#>#5!u@>!t8$!zQCDecodeC:d!s-$_anyC!x#78eq_ind_r!~x~!~x&6v_addi!~TA9bv_!#=2$!#;HY>!#;H&result!wXC3Sem4core!sO=!#<aBaccess_report!#<a3!#FA2!{j[=ov_read_bytes!y3<3nat!#Yz-!sE7!#6D;!vyR!sn[!vP2!#7{A!wh,!#7+I4sext!#CWDextract!#H<=N!t@=!uX36BvBase@le!wf%_to_wor!#KYA6b!{y$I!wt@!yG\memory_!w3%!skZ@range_meets_vvar!yQj3!snj2C!#Nj}6c!x:$!#=b|3le4!t+}@sext!{M'_!t9|4Step@!#b-&!#4R$a!#N_=mul!tWy8RunConst6SECRET!#QX~oc;c_init_done!#Y:~!#Y:4pw!uP~loc@!#L^$_meta_head!t=~loc<c_avail!t>$!t9~locB!t9/!#Wo$!t?~locG!t?0are!tD~!tD,Bc!t>&!sK$shift!yH~!yH%!uW,!yH~!yH&!t=0tail!yL~!yL4areas!#9l~7cell_at!t2~s5csize!#9q|2wa!#8O;6of_n!uU{4StepD!#`m'!#VA&ad!zQv!#LN29b_addsex!uR{Exec3ev!t,z8StepFast;sf_!#bi&!#YfM8!sRHaluop01!u9~Fast8sf_congTC!#JyC5alu64!#Rz;trans!yR~!yR&8alu!#R|$!v7x!#em%;lit_add_lit!xHN3!wt~Fast:sf!w-%MR!y-~!y-/!z>~!z>$7sf_btg!~g~c7evt_cut!#ERy!$&f+M21;RF_get_meta<runlock_pos!tK~!tKBspec!|9~te<!#9:'li!#L;<>pow_pos_nonneg!#p|74True00!sj<:pow!sf+!sJ&9micromega:ZM!s1';!s_%!u`$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKin!#f1=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!#mK>!uO$!smJ5!t_E7!w$<8B!uN&C!yQ@CZ!sT$Checker_sound!sXA=!sX0C!ye<4find!#<++7Classes9MorphismsNReflexive_partial_app_m!sF&!sa?:respectful!sM-Program6Basics4flip!sD=impl!#fVJ<MemImageType7S!$:F$00!tp?@r!uS,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;&!#75~6ret_pc!#C,76eq_sym!#Ap~e;!tN%_even!tS<ind!tS~te=!#L=&plus!$Cd~@!t7'lit_self!#:[;7add_0_r!#|ZM4!#BZ~ast?sf_install_load!t=~!t='load8_direc!#N[~Fast=sf_addr_ztobv!zI87f_equal!w{<9add_assoc!t{~Fast6!t{$!#H;~!#H;&refl!#H;}8ev!#fh~!#fh/!$3<0;sx32_wz_sxv!#Cy?2!#A]E8!#?QD2".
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
          F (Z_to_bv 64 0x1b39c) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  ltac2:(KReplay.run1z (kr_t_RF_malloc_enf ()) [] "#&0Hp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%~!s%0g002;Q!u'$2gS1;!tz$!tr&<O1S1=Q1:O2S1>Q10Q11Q!ty%?O1S1@g003Lg0059g006`S1Ag008Dg009=g00:gp,4RCa1O1g00<G!s4/=f!s4+O4S1Bf1g00?Eg00A4p,2rcf0O2O4Q1AQ1Bf2g00BnS1Cg00D_S1Dg00E?S1Eg00FbS1Fg00HES1Gg00J5S1HO!t4%JSS1IQ1EO1O3S1J!sv+3g00K3S1Kg00KPS1LQ19fYO2g00L:S1M!x%1;!v0+NO1S1OO1S1PO1S1QO1S1RO2Q1DQ!tZ$LXS1Sf6O1!s8%Q1Sf7!s3/8!s3/9!s3/:!s3/;O1Q!u-+!s$-4g00N;S1Tg00NWS1UQ!tQ%VQ!u8%ZO2!u:$O5S1WQ1TQ1Hg00OPS1Xg00Q=S1Yf4!u@%Z!sO$R_S1[Q1Zg00S;S1\Q1U!xo/]!s6$!x_$^O2S1_!t-&SXQ19f\O2Q!t5'!tO&\O2S1`O2Q1[Q1`g00TKQ19O1!s^&U4Q1Bg00V\S1ag00WcS1bQ1af0g00X=S1cg00Y]S1df@f^f]f\f[fZfYf?f>fBfAfCQ!xQ$[=S1eQ1XQ1Yf7!ty%f!s,%gfTfSfRfQf=f<f;fOfNfMfLfKfJfIfHfGfFfEOOf:g00]2S1hQ19g00]XO2S1if9g00_QS1jQ1:O1S1kf8g00`3Q1BO1S1lO7O3i203ms'pB0120S1mQ1dfCQ!sp$Q1K!v#&]O2Q1RO2O2S1n!u=+XfB!sO'U!yv1!s//;!s;1!s8/4O1S1oO1S1pO1!s$5S1q!s51rO2S1sfWfVfU!v8+PfAf@!v89fDOOf9!tr4;!s%'!s5>!|%$tO1S1u!tP/vO1S1w!tw22S1xf8Q1kf7Q1lg00a]S1yQ1?!tB$;!us12!v#7!vE5!sY/<O1S1zO1S1{O1S1|!t],}!tX21S1~!s9420g00b@S21Q1?Q20O2O3S22g00c3S23g00c_g00dKS24Q1yQ1=!u-${O1S25Q21!s7'~!{_$3S26!sL-oO1S27!sL-}!sL%!sI$1Q1OO1S28Q!so%!s/$!sj%9O5S2:!sX$4O1S2;Q!|<$dkS2<!sq$:Q26g00e[S2=Q1G!|,&6!uH%>O1S2?O1S2@g00g:S2A!sX$!s+?g00gg!{o%2Bg00hTS2CQ1:fDO2S2DQ2BO4S2EQ!s;%RO2S2F!s;$!s8&XO2S2G!sx'B!s<&LO2!s`&H!sP+\O2S2I!tP1!sV'@O2S2J!sY&K!s;&VO2S2L!sQ3HO2S2M!sQ&NO4!t-+CO2S2O!u^7!sa'P!td+P!s8%Q1sO2S2Q!sO3J!sO+R!t,+ZO2S2S!t#9N!sV+T!s8&TO2S2U!sN3FO2S2V!sQ&WO4S2XO4O4S2YQ1k!wn=!se'Q!t5+Z!s8&BO2S2[!sN3K!sN+\O4S2]!s=&[O2S2^!t%9O!sY+_!s8&UO2S2`!sN3GO2S2a!sQ&bO4S2c!v@'Q1nO2S2d!u8?AO2S2e!se&f!s;&WO2S2g!sQ3I!t`+hO4S2i!s=&YO2S2j!t+9M!sY+k!s8&SO2S2l!sN3EO2S2m!sQ&nO4S2oO4S2pO4O4O5!#5q5!#4I-wO1S2qO1S2rO1S2s!#3Y'2S2t!#5F+O7S2ug00i6S2vg00iPS2wQ1@O1S2x!tV$@Q22O2S2yO2Q1bQ2xg00j2S2zQ1BQ1xO2Q2yO3dQ!se$k4S2{g00kTS2|O2S2}!sZ${g00l4S2~Q22O1Q2|!sW%Q2wg00m4S30g00mTS31g00n@S32O2S33O1S3!w|$33g00n^S35Q31Q32Q2:Q2;O4O2S36!tf%34g00o>S37!t2%36O3dg00ooS38Q1:g010MS39Q1sg0126S3:Q28Q29O2S3;O2!y0$bg012^S3<Q1aO1Q3<Q30g013fS3!#5'$w!#EO&5O1O1S3>O1pB1000S3?O2S3@Q!sb,g014OS3AQ3@O1S3B!su$!s1$C!uo$15VS3DQ3>O1S3E!sD$BO1S3Fg0166S3GQ1Bf8f0g017;S3HQ!s%'g017ZS3I!#8r'3JO4S3Kg0189S3LQ3Bg019AS3MQ3@Q35Q3=Q3?g01:HS3NQ!#7J/1;1S3OQ1?Q19g01;\S3P!s1%<ES3QQ1?g01<cS3Rf0O1O4O3!~_=!s+%WQ2U!#6y%SQ2TO4S3S!{8&^O2S3T!{|4[!{J%3UQ2GQ2RO4S3VO4S3WQ2m!}]:!#8'$S3XQ2QQ!#7d$!#7Z'PQ2LQ2NO4S3YO4S3ZO4!#4fBl!su&[Q2DQ2kO4S3\!u&&]O2S3]!sR'ZQ2gQ!~I$3^!#3X+!#BN0_!#BN+3_O2S3`!tD:O!tD&aQ2jQ2\O4Q2^Q2c!~>$4O5S3bf;g01=cS3c!t0$x!t9&2;O2S3dO3f:Q1kO5f9O4Q1DQ30!{P%>HS3eO2S3fQ35Q1:Q3ef1Q3JO4Q1Ig01>gS3gO1O3S3hO3O2Q2{Q!z6$?lS3iQ1Bf0Q3JO3g01A4S3j!zX&kg01B<S3l!s6&mn010!s#$20!{j$ni211xi222bsn10112100021112201Q3L!zN$A!s+$@f0f1i231ai24<access_valuei25?!s6%ed_range!ss&3000120124125O2S3oQ3l!|b&pQ3j!s1&qi261ri276report!sc%60003111270000Q30!{|%!}g'f0Q3LQ1aQ1cQ3=Q1>f1f4i281ci296c_regsi2:7c_f!s1%;4c_pci2<6c_fcsri2=!sM$svn0112800015012912:12;12<12=!t%+3!sKC:f1f2!sKC@f1f1!sKB2wQ1:O1f1f0!sP>f0Q1lO7O2i2>6resulti2?2m'n200112>!wA$112812?S3rQ3l!#5>%j!s-$!w&2>!w&%!vo'!#3x,Q!#D?%fO1O1!}J=!s+%n!}P'!|/$!}M$sQ3]Q2iO4S3t!}c$!sV/Z!~l$!|W-S3uO4S3v!~^93X!}:$HO4S3wQ2IQ3Y!~2;^!~2-xO2S3y!sj'VQ2SQ2XO4S3zO4O4S3{O5f:Q2tf9Q1kf8!vw&S3|O3i2@1bpB012@Q38!t61rQ3;O2!#:$&!#9?,Q!#9M/Q3BQ3CQ2wQ3EQ3FQ3K!|f$BQ!#8<0Q3NQ3bf;Q2t!#3',S3}Q!~Q&3n!}X7oQ3pQ3q!|A9!xdJ|O3!uY,!tv$O1S3~Q2CQ3Eg01CDQ1FQ2?O1S40O1O2Q3~!uhN!}`%!ug,}Q1DQ!#5@,!#P@<qO1S4!#Mu-2S42!#5m&Q!#5h$!#5e+Q3iQ1BQ!sH%3Q3kQ!#5G2!v_~i2A1o!vd$A!y?&2@!y/3!|l6f0Q!z=:!w]/2v!sk22u!z7$!#>F&Q3P!s+$QQ1?Q3Rg01Dg!wv$!#>?$g01FE!s6%6Q!#@5$7!vE&4g01H0!s8%!#En1!w?/S43!#\O'Q1Gg01I\g01J9p,2rcO1g01K_!#P@+44O2O1!#]'+FQ1GQ44!s9-40!sv+g01MIS45f6g01O9!sl+O2!#]l,Q!sF&Ph!sF:!tc$RS!sD,1!sD4TD!sD?V:!sD:!tH&Wk!thAYZ!sFA[I!sF2!#`15!s$+S46Q!#Do,!s%1J!tr'S47!s1,8Q40Q3JQ42f5!#Hy$!t-$Q2C!w6%O2S49!#J1%!sA%g01]:Q46Q48O2Q49O3e!z$$eQ3J!#Hr%eQ3Jg01^^Q!~W$!sG%1:g01`@Q1KQ43g01a]S4:Q48!uO%S4;!sc%1:Q42Q4;O3eO<O6!#7G1!#S%$4<!#6B%g01b=S4=!#6T'6Q!#Ay%sQ3OQ28Q19Q29O3!{4$cmS4>Q1s!#J/%3O6!#7C&GQ1eQ2>!v1%?!ty%eYS4@Q1B!}4$!#ah$!}<$!#9U4SQ!#Fk5CQ1:f=!#Oi%Q2[!#Fo$4AO4Q2e!#:=3!sT$?O2S4B!#:G$4C!#Fh0C!tv,!#Y[$8!x2,DO2S4EQ!#V}$!#G':3[Q2JQ2kO4Q!#Fe+!t|1<!#Qg&4FQ2DQ2h!#Wu,_O2S4G!s~6!sd+>O2S4H!ue&O!#Ff3f;Q1if:Q1kf9!#4Z$!#4U$0S4I!vv,!#=Y4!#=H$!t@8!z[$!#ZE$!#J%&O4Q3yQ!#=8$!#5t4!#5o%g01g8S4K!xKHs!vM,4F!x%$!v5&J!sT1ZQ4H!uk,!s:%!#Wc%Q1gO2S4LQ2b!wh9!x[0!uZ1;!yX+O!uW+!z''4A!#?z&!ue&1i!ue60!sy'!#Zt4]Q!#Yw9Q4?!tF+`!u,&S4MQ2dQ!#W>$f9Q!#V]-Q!#dx8!#gv7!s8+!#gu%S4N!{1,O!s1'!s9,PQ!#dB$4PO2O3S4Qg01hcS4Rg01iOS4S!#co,zO1S4T!#co+!sv$!#co&=Q!#d2'27!s<'28Q1H!#c}%1H!t0%UO4S4VQ2;!y%-!v[-!u~&!vU/fQ2Q!y/$Q2jQ2o!wW&!#iK6!#Z@+S4WO2S4X!#ZC-Q2vQ!#Z-'4QO2S4Y!#Z-&Q!#Z%$2tO2Q4YO3dQ!#Yl&Q2~Q4Q!#Yg-!#YE&Q!#Y@'!uF$O4O2S4Z!#Y@&Q37!s^%4ZO3dg01j;S4[!zo$:!#?],!uY$!}OJ4L!}E2S4\Q!#Gk'!s_&UQ4JQ!#cR$!z}04X!#@Z0i2B1t!{&$Bg01kcS4]Q4S!#8&/4UO3S4^O3S4_!#[9$lKS4`!wm$_!#92+4<!xK%2!#HV/!s9%g01liS4a!#8g%4UO3Q!#9H$!sF$6O5!#I924WQ2!#I9-1:f0!#pr82rO1S4b!xa,cO2S4d!#C$-1:Q4dO2!#:V%4XQ3dO3S4eg01nT!t9+6!#;a&eQ4dQ1:eO3Q!#4o$4I!wh6!w;82Q!w;2S4f!w>4!~$4;!}q-!#p47!s;;!s/%|!un%g!~63!s$/S4h!s95i!~U'i!}K%jg020=S4k!~M-3O1!~J-h!#o;0;!~m$O1S4l!#dj6!#4A4tO!tn<mQ21Q4lQ4m!t[%nO2S4o!#3$0!w,%t!#6?&dO2S4pQ3u!#8=$4fO4S4qf:!#K}6!vg/!s556!tf;!tj%rO2S4s!|H/S4t!#3O0jO2S4u!#3O14XO2Q4u!#3O3j!#3OAo!#3O'v!#3O/jO1Q4vO3dg020i!#3F2!v=3eO2!v:0f:!{h-OQ4l!s2$n!#FT$w!#LR2!t&'!vo$!sE:4tO2Q!#4}:!t]&WQ4JQ!#ao63\!#A\54E!#53%g!#>C&!#a%13a!#W?2O4S4xO4f;Q4w!#A3/2!#5-$!~/%f0O5g022SS4y!t{@p!t{+!s|%f0!s{1i2C1y!t$$CQ4wQ4sg024;S4zQ4WQ4r!{%$n!xF$2Q4rO2O5O4!tI$5bQ1Bg027ES4{!$/L%Q4dQ3x!$%H,CQ1sQ1s!#}o/BfAQ1g!#}p9:f9f8ORQ4IQ4tg029B!t%CW!t'RQ38Q32Q1r!s+$bQ32f0Q1CO3i2D1z!v$$D!uf&1CO2Q4<g02;?Q1rg02<iS4|Q!$,H%8O1S4}O2S4~Q1[Q1HQ1]O2S50!$,C%4}O2!s?'\Q1]!s7$S51O2!#m0$!#m6%52!$,s&!sd$3g02=QS54g02=mS55!s`%f1O3pB0000i2E2Ha!tw$ES56Q53Q54!si&!t'0!sF$7Q1Ig02>QS58O1Q3DQ58O1g02?=S59Q32!s3%[S5:!s3'@9S5;g02@]S5<!s;'AHS5=g02AgS5>Q5>g02BGS5?g02BgS5@Q!sQ&Q5=Q!sG$Q!sB$CKS5AQ32g02D6S5B!vu$HO2S5Cg02DYS5DQ!s<&rO2S5EO4g02E@S5FO7Q!s}9Q!sx$Q5Eg02E`S5Gg02FGS5H!s<$!ss%!vi$IQ19O3S5JO4Q5FO7O7g02Fj!sz,?O2S5Kg02GLf0f2Q2vQ2{Q24!#5N%{g02H>f0f2O2Q24!#4W$Hj!u:%f1O3O4S5Li2F4__ffpB212Fi2G8__varmap!s8$Gi2H5__wit!s5$H!$3S,r!y6&r!w~$O2f0i2I7__arith!sT$Ii2J6__sat0!s6$Ji2K!s6%1!s6$KO2S5M!#QL$!{;,AQ1Bf9f0Q1JO4!{8%f5Q4<Q5MO6OUQ1aQ!}i1_!$45,D!|f6CfBQ4DfP!|f8;!|f$0OS!s{1!#dU1`!#dU'f!t<,E!t:&X!t<-DfC!#Ql/9!#:V&fQ!tO8<!tO$1OSg02IIS5NQ1ap-!|k&!s2%i2L2ms!{x$L!#Nz$!sG+O1S5Og02JDS5P!s?%!sH%!{[$Jkp-0!s%%g02KIS5QO4S5RO4S5SQ4@Q1BO1Q5NQ3Dg02KgS5TO1!tN5!tH%!~M'UQ1b!}>$TO1O1S5VQ!tH'!sZ5Q5OQ5SO4S5WQ4@g02Lf!sa'Q5U!sx'XQ5P!s=-Q5VQ5WO4S5Yg02MSQ5XQ!s1$NIS5Z!sO0WQ5Z!tJ=S!sD+Q5Rg02O@!s1$Qg02P!{d$!s$$3Q4@O!$;9$2PbS5[!t0+1BO2O8!#S7C!s+0hQ2g!#;z$3]Q2ZO4S5!#vn&aO2S5!#<Q'KQ2mQ2kO4O4!#l\3!#<m&2`!#WD$5^Q2[Q2_O4Q!#W8'3[!#Xq5;!wY%_!s,%`O2S5aQ2\O4S5bO4S5cO4S5d!#y&B!#L@$S5eQ2OQ2PO4S5!$+Y&!sy$g!sX34B!#>e%aQ2HO4O4S5h!sW&bO2S5i!sW1fQ2V!#|-$5j!#U2+3X!#{k'5kO4S5l!sp%mf>Q1if=Q1kf<!#Ct$5n!#YA'5oQ5[!xq05oO2f2Q1cQ1d!~#6a!#oV+5pf`!~++F!~&%!vm$HO1fY!~4-EfD!w,0:!#Eb'5q!$=C%!~72OOS5rf=g02QNQ4dO1S5sf<Q1kf;!u9$f0O;i2M5lemm!#;R$Mf0g02S2S5tQ1:Q5sQ4dg02SNQ4cQ4~Q52Q56Q57Q1IQ!#;Q-Q!#;L%Q!#;G%Q5;!#9k8!#:&?CQ!#:g'4cO2S5u!#9j%!s^BuQ5GQ!#:?,Q5KQ5L!#9A$!#95$!#9+24c!#9+$4c!#9+'!#8y$!#8o$!#8e$!#@O&HO2O3O4!#Oq&dQ5sO3g02U7!s6&1:Q!#c9H!s+0R!z$$!}[$TQ3XO4S5vQ5iQ5jO4!$&x+5fQ!{Q5!$+0%S5w!}56<!#Kl'2S5x!#c]$5yO4S5zO4S5{!}/C!#3@$S5|!~p$ZO4S5}Q!#39/M!#39%S5~!|o&cO2!sn03U!}=$!#323!$&f$S60O4S61!sj$62f?Q1if>Q1kf=!#c%063!|P<bO2S64!|S$S65O2S66fa!|X+G!|V2Z!|X-FfEQ5`!$F_'!|B0OOf>f0!~E/!#V2'!#UM$5oQ5rf=Q4d!|W,!#_lP!#_]+O1S6!#m%'!s9,8!#T0%68O2O3S69Q4RQ!#_U'!#_M-!sd$!#_M+1UQ1pO1S6:!sI&6:!sD$4UO4S6;!#S=5!s+6N!#6x&Q2I!#6u$6<!z@-E!z/-H!yy$6=!#6m%Q4p!sq05wQ2QQ2T!{G%5kO4S6>!#jE:5^Q2V!yG$S6?Q!#ih2!#dM&5q!#jI&6@!yc'O!$#9&5pO2S6A!s`1n!#;#&S6BQ3]Q3^O4S6CO4S6DO4S6Ef=!#Up5!#\%+O2S6F!#62-!#U8/69O2S6G!#U82dO2Q6G!#U8269!#U8@!wh$O4O2S6H!#U8-!s^$6HO3d!#S]A!vh&\!}c-nQ6=!#=v&!we3^!we$!w8$IQ4GQ!}K%J!wh<e!~1$!y$$K!#4B55!$CV%6LQ2S!#<p&6M!wc&66O2S6N!s[1WQ4J!y70O4O4f>Q6F!}80!#Tb']Q4SfEQ4^O3S6OfEQ!#bP$6O!~{3EO!#7]%2fEQ4afE!#b@&g02USS6PfEO1O6O5!~4,!xx$!xY/!~4C!#`/-!#]t1oO1S6Q!~85R!s95S!~K'S!~K%T!~K0!tK&<O1S6U!#_[-!sq$!~X06QO1S6V!~X'V!~X-W!~X<!~93D!~%-6>O4S6XQ1kQ!|9%Y!|96!ui'2qO1S6ZO1S6[O!|I-\!|I=TO2S6]!|I26FO2Q6]!|I4T!|IBW!|I+^!|I0TO1Q6^!|IZ4J!|I-!|#16MQ!{35!#D~&6_!#5G+`!{9'\!{9>D!{9&afD!{9'a!{93D!{9,DQ4afD!#jS'6PfD!{44Yf=Q!wD/!#:BE!{:/8O1S6bO1S6c!zh'd!z{5e!z{'e!z{%f!z{4O!zs0d!#:M35O1S6g!zs'g!zs-h!zs0!zF%!zy0!#8t,6@!wB$!#8[$6AQ6C!w<$!#8$6!z]1i!z]=fO2S6j!z]3\O2Q6j!z]4f!z]Bh!z]+k!z]0fO1Q6k!z]Q6BO4S6l!zR'S6m!v94!#7E,6L!{,$!~4%6NQ!zO,i!zO>F!zO&nfF!zO'n!zO3F!zO,FQ4afF!zO/F!zO&!#qx$39Q5qQ!$O8$4UO2S6oO2S6pQ!#q~,5`!#BH&S6q!#Z$&LQ19Q5qO2S6!#bH&!#ro&f0O2!s[,D!t8&5qQ6q!#r=%5qO!#s~&6rO2g02W>S6sQ5qO1O6Q1KQ6!#sr$g02XjS6tQ6r!s@%!t4,!sL&6oO2O2Q5qO3e!sE&6p!s5&!#us$5q!vQ&uQ4aQ5q!v''!su+6uQ5q!#sH/6!$Ni&!x0D!#R0%S6v!x3,S6w!x64!#:QE!~C-!#r{$S6x!~,'y!~@5z!~@'z!~@%{!~@4t!~@0y!#~60!$ch&!$bw$!~8&|!#:,5!{6%!s2&IQ4GQ5bO4S6}!#6s$6wO4S6~f>!#x=86ZO1S70!~8-71!{D/!~81{O2S72!~83iO2Q72!~84{!~8B|!~8'73!~80{O1Q73!~8LvQ5iQ6_O4S7!#C/4eQ2Q!#BW$75!y-,5w!~8,!#C:;|Q2MQ2ZO4!#:w,!s+%BQ5x!#I^%!#O5$S76O!$H+9c!#WT'O2S77!so1b!#OP-60O4S78O4S79O4f?Q71!#O?/!#3m/Q5`!|C$Q5`f0!#:\'63Q!xX$!x1/!{?:2!{H4!#:e12Q6xO1S7:!{@47;!s95<!{S&7<!{S$7=Q23g02YKS7>Q!$l,/!#{G/!sq$!sW$?!sI']!sD-:!{y,28!sd$|O1S7@Q!$-{$7@!sb%AO5S7B!|%92DQ6}O4S7C!{s+7D!{s6;Q!{k1E!#]F/7F!{n07=O2S7!#L&271O2Q7!#L&37=!{nA!u0$!{n%!#L&/!s^$7H!#lc$Z7S7IQ1BQ1lf<!#ym%66!$,'+7AO3O3S7JQ47Q3E!$Fe,9Q!$]v&!yV$2S7KfDQ!|b%!$Mk1!$H<'7?f0!vg0!|h/!|W%5yO4S7L!|L%79O4O5f?!tg&71Q3dO3!z|$O5f=O4!z{&!$Hc&7FO2S7Mg02[fS7NQ1Bf<Q65!$}0+?!$}=-@!s3/A!s3/B!s3/C!s3/D!$Df8S7O!$D\<!s%^4!$@%+7P!|+5!#L>47!#L>47SfDQ7Jf8Q!$Ej3!uG%!$1p$2]US7TQ7JQ1KQ64Q1M!#D9$7UO2S7V!s<$5Q4:Q7SO1O2!#?j%7J!#=',5!|H$S7WO2S7X!s?&7V!sS8!#?-$66O2S7Y!}$%2Q7XQ4>Q66!};$A!$3C$!s|&O6g02_BS7ZQ32!#5f'O1S7[Q7W!u&'KQ1R!ss&S7\Q5t!{o$\Q7Wg02__S7]!sM$!sJ$3O4O6!s}$`BS7^Q64Q7U!sB$S!#bD%7UO2O5O5O:g02ahS7_Q7MO1O;!#5m+!~R$!~3/!#5mB!#5v1!#>R36!#X5%S7`!x85a!s95b!#5w&b!#4b$cQ23Q!#5r-!#IA'1UQ!sg$!sM$d!#5m6`!#5m0^!#5e%1^!sZ%eO5S7f!#5e/!#5T$!#:}/fQ5gQ6vO4S7g!#AO'7hO4S7i!#>k8!v1/v!uL%jO1S7kO1S7l!uc+2S7m!#6;0n!#6;0cO2S7o!#6;2EO2Q7o!#6;3c!#6;Af!#6;'p!#6;/cO1Q7pO3dQ!#66@e!~u%qQ47Q7KfC!#5pBd!#5p42mQ7LO4S7r!#5b6E!#5bBnO2S7sQ!#5],7OQ7RfCQ7q!~k:C!~k%Q7TQ7q!~f-6O1S7tO2S7u!~f-R!~f/q!~f01^O2S7vO2S7w!~f'u!sS87Y!yv%2Q7w!~[-e!~[+!sD$6Q!~V+7[Q7v!~N0!sf%S7x!~N'xQ7vQ!~I+1^!~I'Q!~D&t!~D$R!~D't!~D'Q7_Q7s!~?2if>Q!z7/!#A-K!~?:12Q1Q!{L%y!s,%z!~45{!s95|!~G'|!}D%}!~G3!%,l-!sg$!sM$~!~G7z!#A63PO1S80!~O&8!%/Y$81O5S82!#A6;5cO4S83!z[$hO4S84!#A68!}y/85!}y086!}y1}O2S87!}y3mO2Q87!}y4}!}yA!u0$!}y$88!}y0}O1Q88!}yD81!}y$89!}y&B!}yC~!}y+!}h%!#5m/}Q5]Q76O4S8:Q77Q78O4S8;!~21m!~2B86O2S8<!~23QfBQ89!~2:B!~2,89!~2-!x`$=O2S8>!~2-Q!~2-89!~2080O2S8?O2S8@!s?&8>!sS87Y!yY%2Q8@!~2,81!~2+!sD$!~218?!~20!sf%S8A!~2&8AQ8?!~2,80!~228=!~2$Q!~2&8=!~2/8<!~21!zg$!zH/!#=KE!}{/!#L:-cO1S8B!}e48C!s95D!}x&8D!|m%E!#=A3:!}Z,!sg$!sM$F!}x6!t@$!}x16O1S8G!}x'G!sb%HO5S8I!}x0!}g%!zf&gQ6NQ5lO4S8JO4S8K!#T}:7kO1S8LO!~$-M!~$1N!~$08EO2S8O!~$285O2Q8O!~$38E!~$BI!~$+P!~$/!s^$8P!~$EH!~$%Q!~$&A!~$B8F!#<{75zO4S8RQ1kQ!}o285!}oCNO2S8S!}o3PfAQ8Q!}o:A!}o-Q!}o-7O1S8TO2S8U!}o-P!}o/Q!}o1GO2S8VO2S8W!}o'U!sS87Y!yP%2Q8W!}o-H!}o,G!}o5V!}o1!sf$S8X!}o'XQ8V!}o-G!}o3T!}o$P!}o'T!}o0S!}o2Kf>Q!z7/!#<{E!}o:1;Q18!}N%Y!}a5Z!s95[!}t'[!|i%\!}t4V!}V-Z!}t']!}t7Y!}t0!#Hp$!s/$!sZ%^O5S8_!}l0!$6Z$!}[%`!#<U7!}S1a!}S1b!}S1\O2S8c!}S3MO2Q8c!}S4\!}SB_!}S+d!}S0\O1Q8d!}SE^!}S%e!}S&@!}SC]!}S+!}B%!s2&:Q77Q61O4S8f!}S1M!}SCbO2S8g!}S247f@Q8e!}S:@!}S-e!}S-|O1S8hO2S8i!}S,47!}S/e!}S06gO2S8jO2S8k!}S'i!sS87Y!y7%2Q8k!}S-^!}S+!sD$!}S2j!}S0!sf%S8l!}S'lQ8j!}S,6g!}S3hQ1RQ47!}S'h!}S0g!}S2`f>Q!z7/!#RiH!#GM&!#}3-S8m!}75n!}7'n!|4%o!#G#3!%N;,!sg$!sM$p!}74]O!#io%5S8q!|t6!s2&h!#;b&O4S8r!#Qq;;Q7j!to%!%Cw-8t!}71u!}71oO2S8v!}73aO2Q8v!}74o!}7Bq!}7+w!}70oO1Q8w!}7;4^O3S8x!}+&?!}+Cp!}++!$9d$!|s3a!|sCuO2S8y!|s23If?Q8x!|s:?!|s-xQ65!|`,3I!|`/x!#Q20HO2S8zO2S8{!u_$!sK47Y!$i9&8{!|X,!$h|&!si&!|X3z!|X0!sf%S8|!|X'|Q8z!#Q&,H!|X21RQ1RQ3I!|X&1R!|X0y!|X2rf>Q!yX/!|X:;!|U4!|m:!#Px$O1S8!%XO48!%XO490!|y&9!#Oo$91!#si0!#:i-~!#:i+!sA3}!#Ez0V!#;+%1V!s{%2O4S93!}6&!$H[$!#:s4!$rA+94O2S95!#sJ;91O2S96!|b3tO2Q96!|b391!|bA!tf$!|b$97!|b/!s^$97O!#sJ=!$Bk-5~Q4JQ!$AK$f?Q95!#q/=!#;Z-92O3O3S98fb!z}&98!v<&6!tc$9!s?5!z\&HO2S9:O2S9;Q99!sK75!wH$S9<O2S9=Q9;!sK67Y!wm%2Q9=Q4a!|0&92!|0,V!|049<!|01!sf$S9>!|0&9>Q9<!|0-V!|0,!sk/:Q64Q6tQ64O1!sD$6sfb!$/q/63!yD%9!#O#>!|5+!#e[@!|;7!s/%6U!{}3!s$5S9?!s95@!|J'!#sK$9AQ!$pv+H!|+,!sa$!|+&!$pd2!u625!tH7BQ!$pU$9B!t5%CO2S9D!|\A!#378!s>%u!t35!t;,EO2S9!$=W/S9G!}41AO2S9H!}4295O2Q9H!}44A!}4BD!}4+I!}40AO1Q9I!}4$!$lK062f?f0!|l6C!#:>%95!$oq+9CO3O3Q9FQ4zQ94Q9E!vg$C!#7B%9E!$l;$g02cO!z/&!ud%1aQ9!#wC%!s1$Q5nO3eO4OB!s$3i2N3sfEpB212N!s9%Q5sf0O6i2O1H!s>$O!tq&O!s+$0O6OB!sV'Q2@g02e3Q2>Q!$ju%^O2Q!$j_'!s4$!$j_%_!$jT0!$il%!$j<$1^!$j<+!t4$E!$j3/!sb012E!$Ud/32!$Ug2g02g0Q32f1O2Q!$j4+gN!$Tv8!$V+Zg02h2!tM$3O2S9!$UY&S9K!scA9JQ5GQ!$ic%IQ1?O3!$V<+1jQ5>!$Wj<!t&J!$W5+O8!$W7:i2P4__x1!w6$P!u>$!$WH%f0!w|$f0!w?$O!s?-1!s?%1!$W_%!wZ-Pf0Q5_f6O2!$im&Q7__sat49!s7$Qi2R!s7%5!$X<$Ri2S!s7&!$j$$Si2T!s7&!sj%TO2O6OB!$X,&mQ1c!%tr%!%tX7CO2!%sGT!%r=,O7O3ei2U3SPR!tN$Ui2V3CTR!v?$Vi2W4SP48!s4$Wi2X2F!s@%Xi2Y2LK!s2$Yi2Z2CH!s2$Zi2[2s!%-J$[i2\1m!s1$\i2]2fc!s2$]i2^1F!s1$^i2_3s4v!s3$_i2`3s3!s3%`i2a3s2!s3%ai2b3s1!s3%bi2c3s0!s3%ci2d3ra!s3%di2e2iw!s2$ei2f2g!s2%fi2g2n!s2%gi2h3ra!%xo$hi2i2t6!s2$ii2j2t5!s2$ji2k2t!$%p$ki2l2t!$;:$li2m3s1!yS%mi2n3s1!}p%ni2o2s9!s2$oi2p2s!vQ%pi2q2s7!s2$qi2r2s!t<%ri2s2s!t<%si2t2s!t<%ti2u2a!sV%ui2v2a!sV%vi2w2a!sV%wi2x2a!sV%xi2y2a!tl%yi2z2a!#4d$zi2{2a!tw%{i2|2a!tv%|i2}2t!sJ%}i2~2t!sJ%~i302t!sJ$30i312tp!s2$1i322g!s2%2i332s!s2%3o").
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
            F (Z_to_bv 64 0x1b39c) fc None m1 (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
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
