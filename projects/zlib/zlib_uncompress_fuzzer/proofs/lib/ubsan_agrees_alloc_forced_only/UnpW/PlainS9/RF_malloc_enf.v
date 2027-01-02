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
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. Import MM15.F_malloc_fast. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM11. Import MM11. Import MM11.F_malloc_enframe. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocFacts_A. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocKit_A.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import Malloc_fp. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM08. Import MM08. Import MM08.F_malloc_enf.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require PM21. Import PM21. Import PM21.RF_get_meta. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocKit_B. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require PM22. Import PM22. Import PM22.RMallocKit_B2. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RF_enframe. Import PM22.RMallocKit_A. Import PM22.RMalloc_fp.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require PM01.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RF_malloc_enf () := KReplay.lz_vm "#$U<I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1C:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW6M!s>$:!s,%Tree3memI9!t;tSpec!t;&6mstate00C!t5t3Lib4Step8rw_cells!wO;?!s<23Run<run_segments!w7z7PlainS94PImg5psegsC8!t8s6RunCtx6rc_inp!t-|5rc_s!t,~rc_mb!wN~inS9:R!zS%Rep4RCTX!t=~!t=2?rctx_head!zh&!tH~!tH16RMLOCK!#3~+4Init9Datatypes4list02I!}Ux5Cells4cell00K!t1~!t1%2C;!#67~4MM159!vx+2wz!#9X=Z01!w:B1C56Stdlib6ZArith6BinInt1Z3addC!#:~?;bv_unsigned!tS@3!w<~!w<&!u>=2le!tk@2I!v@15Logic3and!#8~v!#:5->c_mmap_counter!t;~loc3ctx!vB>t!xv=pow!xvAD!xv-_in_range!sYA:bv_modulus!#=&}<evt_step_genI!#=-I>Riscv!sE+=machine_!#?%%!yD82eq!#?Cz6MState2MS!t-y5Frame3mkR!#4f~!#4f%=F_m!sL&ree3sxv!y=A7Z_to_bv!#:H~!#:H0>renframe_entry!#6<;6option02!w\u6Common8PropExec7seg_romK!#K3C1!}^B!vl&_obligation_1K!#JV?5Instr5instr06!sRHmsize03!#9n<bool01!#KvH9bvmap_set!{dy3Mem4sx32K!t]H4tree0!sSP1!yYD!sH3!#3Y+1I!sbC0C!#5+X:fetch_wordI!woA0!x7B2!tPZ8is_ecall!tN=prod00I!z_M!#7C,!#>#5!u@>!t8$!zQCDecodeC:d!s-$_anyC!x#78eq_ind_r!~x~!~x&6v_addi!~TA9bv_!#=2$!#;HY>!#;H&result!wXC3Sem4core!sO=!#<aBaccess_report!#<a3!#FA2!{j[=ov_read_bytes!y3<3nat!#Yz-!sE7!#6D;!vyR!sn[!vP2!#7{A!wh,!#7+I4sext!#CWDextract!#H<=N!t@=!uX36BvBase@le!wf%_to_wor!#KYA6b!{y$I!wt@!yG\memory_!w3%!skZ@range_meets_vvar!yQj3!snj2C!#Nj}6c!x:$!#=b|3le4!t+}@sext!{M'_!t9|4Step@!#b-&!#4R$a!#N_=mul!tWy8RunConst6SECRET!#QX~oc;c_init_done!#Y:~!#Y:4pw!uP~loc@!#L^$_meta_head!t=~loc<c_avail!t>$!t9~locB!t9/!#Wo$!t?~locG!t?0are!tD~!tD,Bc!t>&!sK$shift!yH~!yH%!uW,!yH~!yH&!t=0tail!yL~!yL4areas!#9l~7cell_at!t2~s5csize!#9q|2wa!#8O;6of_n!uU{4StepD!#`m'!#VA&ad!zQv!#LN29b_addsex!uR{Exec3ev!t,z8StepFast;sf_!#bi&!#YfM8!sRHaluop01!u9~Fast8sf_congTC!#JyC5alu64!#Rz;trans!yR~!yR&8alu!#R|$!v7x!#em%;lit_add_lit!xHN3!wt~Fast:sf!w-%MR!y-~!y-/!z>~!z>$7sf_btg!~g~c7evt_cut!#ERy!$&f+M21;RF_get_meta<runlock_pos!tK~!tKBspec!|9~te<!#9:'li!#L;<>pow_pos_nonneg!#p|74True00!sj<:pow!sf+!sJ&9micromega:ZM!s1';!s_%!u`$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKin!#f1=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!#mK>!uO$!smJ5!t_E7!w$<8B!uN&C!yQ@CZ!sT$Checker_sound!sXA=!sX0C!ye<4find!#<++7Classes9MorphismsNReflexive_partial_app_m!sF&!sa?:respectful!sM-Program6Basics4flip!sD=impl!#fVJ<MemImageType7S!$:F$00!tp?@r!uS,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;&!#75~6ret_pc!#C,76eq_sym!#Ap~e;!tN%_even!tS<ind!tS~te=!#L=&plus!$Cd~@!t7'lit_self!#:[;7add_0_r!#|ZM4!#BZ~ast?sf_install_load!t=~!t='load8_direc!#N[~Fast=sf_addr_ztobv!zI87f_equal!w{<9add_assoc!t{~Fast6!t{$!#H;~!#H;&refl!#H;}8ev!#fh~!#fh/!$3<0;sx32_wz_sxv!#Cy?2!#A]E8!#?QD2".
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
          F (Z_to_bv 64 0x1a0fc) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  ltac2:(KReplay.run1z (kr_t_RF_malloc_enf ()) [] "#&0Dp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%~!s%0g002;Q!u'$2gS1;!tz$!tr&<O1S1=Q1:O2S1>Q10Q11Q!ty%?O1S1@g003Lg0059g006`S1Ag008Dg009=g00:gp,4RCa1O1g00<G!s4/=f!s4+O4S1Bf1g00?Eg00A4p,2rcf0O2O4Q1AQ1Bf2g00BnS1Cg00D_S1Dg00E?S1Eg00FbS1Fg00HES1Gg00J5S1HO!t4%JSS1IQ1EO1O3S1J!sv+3g00K3S1Kg00KPS1LQ19fYO2g00L:S1M!x%1;!v0+NO1S1OO1S1PO1S1QO1S1RO2Q1DQ!tZ$LXS1Sf6O1!s8%Q1Sf7!s3/8!s3/9!s3/:!s3/;O1Q!u-+!s$-4g00N;S1Tg00NWS1UQ!tQ%VQ!u8%ZO2!u:$O5S1WQ1TQ1Hg00OPS1Xg00Q=S1Yf4!u@%Z!sO$R_S1[Q1Zg00S;S1\Q1U!xo/]!s6$!x_$^O2S1_!t-&SXQ19f\O2Q!t5'!tO&\O2S1`O2Q1[Q1`g00TKQ19O1!s^&U4Q1Bg00V\S1ag00WcS1bQ1af0g00X=S1cg00Y]S1df@f^f]f\f[fZfYf?f>fBfAfCQ!xQ$[=S1eQ1XQ1Yf7!ty%f!s,%gfTfSfRfQf=f<f;fOfNfMfLfKfJfIfHfGfFfEOOf:g00]2S1hQ19g00]XO2S1if9g00_QS1jQ1:O1S1kf8g00`3Q1BO1S1lO7O3i203ms'pB0120S1mQ1dfCQ!sp$Q1K!v#&]O2Q1RO2O2S1n!u=+XfB!sO'U!yv1!s+8!s/%!s2/4O1S1oO1S1pO1S1qO1!s$3S1r!s51sO2S1tfWfVfU!v;+PfAf@!v;9fDOOf9!tu4;!s%4!#561;Q!|+%uO1S1vO1S1w!tO%x!ts5O1O2S1yf8Q1kf7Q1lg00a]S1zQ1?!tB$!t08!vKG!sM+<O1S1{O1S1|O1S1}!v/,~!tZ3S20!s951g00b@S22Q1?Q21O2O3S23g00c3S24g00c_g00dKS25Q1zQ1=!u-$|O1S26Q22!s7&!t$$!sa$7!sL-oO1S28!sL,!ta$2O3!sI$1Q1OO1S29Q!so%!s/$!sj%:O5S2;!sX$4O1S2<Q!|?$dkS2=!sq$:Q27g00e[S2>Q1G!|0&6!uH%?O1S2@O1S2Ag00g:S2B!sX$!s+?g00gg!{r%2Cg00hTS2DQ1:fDO2S2EQ2CO4S2FQ!s;%RO2S2G!s;$!s8&XO2S2H!sx'C!s<&LO2!s`&I!sP+\O2S2J!tP1!sV'@O2S2K!sY&L!s;&VO2S2M!sQ3HO2S2N!sQ&OO4!t-+CO2S2P!u^7!sa'P!td+Q!s8%Q1tO2S2R!sO3J!sO+S!t,+ZO2S2T!t#9N!sV+U!s8&TO2S2V!sN3FO2S2W!sQ&XO4S2YO4O4S2ZQ1k!wn=!se'Q!t5+[!s8&BO2S2\!sN3K!sN+]O4S2^!s=&[O2S2_!t%9O!sY+`!s8&UO2S2a!sN3GO2S2b!sQ&cO4S2d!v@'Q1nO2S2e!u8?AO2S2f!se&g!s;&WO2S2h!sQ3I!t`+iO4S2j!s=&YO2S2k!t+9M!sY+l!s8&SO2S2m!sN3EO2S2n!sQ&oO4S2pO4S2qO4O4O5!#5q5!#4R7!#5L%S2rO1S2sO1S2tO1S2u!#3k'2S2v!#5X+O7S2wg00i6S2xg00iPS2yQ1!}f$z!th$@Q23O2S2{O2Q1bQ2zg00j2S2|Q1BQ1yO2Q2{O3dQ!se$k4S2}g00kTS2~O2S30!sZ$}g00l4S31Q23O1Q2~!sW%Q2yg00m4S32g00mTS33g00n@S34O2S35O1S36Q2DQ35g00n^S37Q33Q34Q2;Q2<O!sL$8!tf%36g00o>S39!t2%38O3dg00ooS3!#EG$10MS3;Q1tg0126S3<Q29Q2:O2S3=O2!yB$bg012^S3>Q1aO1Q3>Q32g013fS3?!ws$y!#Ed&5!w+$3@O1pB1000S3AO2S3BQ!sb,g014OS3CQ3BO1S3D!su$!s1$E!uo$15VS3FQ3@O1S3G!sD$DO1S3Hg0166S3IQ1Bf8f0g017;S3JQ!s%'g017ZS3K!#9+'3LO4S3Mg0189S3NQ3Dg019AS3OQ3BQ37Q3?Q3Ag01:HS3PQ!#7\/1;1S3QQ1?Q19g01;\S3R!s1%<ES3SQ1?g01<cS3Tf0O1O4O3!~q=!s+%XQ2V!#73%TQ2UO4S3!#4/&^O2S3V!|64\!{\%3WQ2HQ2SO4S3XO4S3YQ2n!}o:!#8=$S3ZQ2RQ!#7v$!#7l'QQ2MQ2OO4S3[O4S3\O4!#4xBm!su&]Q2EQ2lO4S3!#4O&]O2S3!#4O'[Q2hQ!~[$3`!#3j+!#Bc0_!#Bc+3aO2S3b!tD:P!tD&cQ2kQ2]O4Q2_Q2d!~P$4O5S3df;g01=cS3e!t0$y!t9&2<O2S3fO3f:Q1kO5f9O4Q1DQ32!{P%>HS3gO2S3hQ37Q1:Q3gf1Q3LO4Q1Ig01>gS3iO1O3S3jO3O2Q2}Q!z6$?lS3kQ1Bf0Q3LO3g01A4S3l!zX&mg01B<S3n!s6&on010!s#$20!{j$pi211xi222bsn10112100021112201Q3N!zN$C!s+$Bf0f1i231ai24<access_valuei25?!s6%ed_range!ss&3000120124125O2S3qQ3n!|b&rQ3l!s1&si261ri276report!sc%60003111270000Q32!{|%!}g'f0Q3NQ1aQ1cQ3?Q1>f1f4i281ci296c_regsi2:7c_f!s1%;4c_pci2<6c_fcsri2=!sM$svn0112800015012912:12;12<12=!t%+3!sKC:f1f2!sKC@f1f1!sKB2yQ1:O1f1f0!sP>f0Q1lO7O2i2>6resulti2?2m'n200112>!wA$112812?S3tQ3n!#5>%l!s-$!w&2>!w&%!vo'!#3x,Q!#DQ%fO1O1!}J=!s+%o!}P'!|/$!}M$uQ3_Q2jO4S3v!}c$!sV/[!~l$!|W-S3wO4S3x!~^93Z!}:$IO4S3yQ2JQ3[!~2;^!~2-zO2S3{!sj'XQ2TQ2YO4S3|O4O4S3}O5f:Q2vf9Q1kf8!vw&S3~O3i2@1bpB012@Q3:!t61sQ3=O2!#:$&!#9?,Q!#9M/Q3DQ3EQ2yQ3GQ3HQ3M!|f$DQ!#8<0Q3PQ3df;Q2v!#3',S40Q!~Q&3p!}X7qQ3rQ3s!|A9!xdJ~O3!uY,!tv$O1S41Q2DQ3Gg01CDQ1FQ2@O1S42O1O2Q41!uhN!}`%!ug+40Q1DQ!#5@,!#PR<rO1S43!#N/,2S44!#5m&Q!#5h$!#5e+Q3kQ1BQ!sH%3Q3mQ!#5G2!v_~i2A1o!vd$A!y?&2A!y/3!|l6f0Q!z=:!w]/2x!sk22w!z7$!#>F&Q3R!s+$SQ1?Q3Tg01Dg!wv$!#>?$g01FE!s6%6Q!#@5$7!vE&4g01H0!s8%!#F$1!w?/S45!#\d'Q1Gg01I\g01J9p,2rcO1g01K_!#PR+46O2O1!#]@+FQ1GQ46!s9-42!sv+g01MIS47f6g01O9!sl+O2!#^%,Q!sF&Ph!sF:!tc$RS!sD,1!sD4TD!sD?V:!sD:!tH&Wk!thAYZ!sFA[I!sF2!#`F5!s$+S48Q!#Do,!s%1L!tr'S49!s1,:Q42Q3LQ44f5!#Hy$!t-$Q2!w6&O2S4;!#J1%!sA%g01]:Q48Q4:O2Q4;O3e!z$$gQ3L!#Hr%gQ3Lg01^^Q!~W$!sG%1:g01`@Q1KQ45g01a]S4<Q4:!uO%S4=!sc%1:Q44Q4=O3eO<O6!#7G1!#S;$4>!#6B%g01b=S4?!#6T'6Q!#Ay%tQ3QQ29Q19Q2:O3!{4$cmS4@Q1t!#J/%3O6!#7C&GQ1eQ2?!v1%A!ty%eYS4BQ1B!}4$!#a}$!}<$!#9U4UQ!#Fk5DQ1:f=!#O{%Q2\!#Fo$4!s3$f!#:=3!sT$?O2S4D!#:G$4E!#Fh0D!tv,!#Ym$8!x2,FO2S4GQ!#W7$!#G':3]Q2KQ2lO4Q3!#T69<!#Qy&4HQ2EQ2i!#X/,_O2S4I!s~6!sd+>O2S4J!ue&P!#Ff3f;Q1if:Q1kf9!#4Z$!#4U$0S4K!vv,!#=Y4!#=H$!t@80O2S4L!t@&!#J%$O4Q3{Q!#=8$!#5t4!#5o%g01g8S4M!xKHu!vM,4H!x%$!v5&K!sT1[Q4J!uk,!s:%!#Wu%Q1gO2S4NQ2c!wh9!x[0!uZ1;!yX+P!uW+!z''4C!#?z&!ue&1i!ue60!sy'!#[-4^Q!#Z19Q4A!tF+a!u,&S4OQ2eQ!#WP$f9Q!#V]-Q!#e28;!#W[0!s8/q!zy%P!{+,Q!s1'!s9,RQ!#dO$4RO2O3S4Sg01hcS4Tg01iOS4U!#c|,{O1S4V!#c|+!sv$!#c|&=Q!#d?'28!s<'29Q1H!#d2%1H!t0%WO4S4XQ2<!x|-!vV-!uy&!vP/gQ2R!y&$Q2kQ2p!wR&!#iX6!#Z;+S4YO2S4Z!#Z>-Q2xQ!#Z%'4SO2S4[!#Z%&Q!#Y|$2vO2Q4[O3dQ!#Yg&Q31Q4S!#Yb-!#Y@&Q!#Y;'!uF$O4O2S4\!#Y;&Q39!s^%4\O3dg01j;S4]!zj$:!#?X,!uY$!}JJ4N!}@2S4^Q!#Gf'!s_&WQ4LQ!#c_$!zx04Z!#@U0i2B1t!z}$Bg01kcS4_Q4U!#7}/4WO3S4`O3S4a!#[4$lKS4!#97$a!#9,+4>!xK%2!#HQ/!s9%g01liS4c!#8b%4WO3Q!#9C$!sF$6O5!#I424YQ2<!#I4,1:f0!#q&82tO1S4d!xa,eO2S4f!#B{-1:Q4fO2!#:Q%4ZQ3fO3S4gg01nT!t9+6!#;\&gQ4fQ1:eO3Q!#4j$4K!wh6!w;82R!w;2S4h!w>4!}{4;!}l-!#qK:!s;8!s/%}!un%i!~63!s$/S4j!s95k!~U'k!}K%lg020=S4m!~M-3O1!~J-j!#oH0;!~m$O1S4n!#dw9!uN+wO!td8oQ22Q4nQ4o!tQ%pO2S4q!~v1!v{%v!#60&fO2S4rQ3w!#8-$4hO4S4sf:!#Kn6!vK5!t_+7!t_7!te'tO2S4u!|9/S4v!#3@0lO2S4w!#3@14ZO2Q4w!#3@3l!#3@Aq!#3@'x!#3@/lO1Q4xO3dg020i!#372!v83gO2!v50f:!{Y-QQ4n!s2$p!#F@$y!#L>2!t&'!vj$!sE:4vO2Q!#4n:!t]&YQ4LQ!#a[63^!#AH54!#so&h!#>/&!#`m13c!#W'2O4S4zO4f;Q4y!#@w/2!#4w$!}x%f0O5g022SS4{!t{@r!t{+!s|%f0!s{1i2C1y!t$$CQ4yQ4ug024;S4|Q4YQ4t!z|$p!xF$4Q4tO2O5O4!tI$5bQ1Bg027ES4}!$/M%Q4fQ3z!$%I,CQ1tQ1t!#}m/BfAQ1g!#}n9:f9f8ORQ4KQ4vg029B!t%CW!t'RQ3:Q34Q1s!s+$bQ34f0Q1CO3i2D1z!v$$D!uf&1CO2Q4>g02;?Q1sg02<iS4~Q!$,I%8O1S50O2S51Q1[Q1HQ1]O2S52!$,D%50O2!s?'\Q1]!s7$S53O2!#lt$!#lz%54!$,t&!sd$5g02=QS56g02=mS57!s`%f1O3pB0000i2E2Ha!tw$ES58Q55Q56!tA'!t'/!sF$9Q1Ig02>QS5:O1Q3FQ5:O1g02?=S5;Q34!s3%[S5<!s3'@9S5=g02@]S5>!s;'AHS5?g02AgS5@Q5@g02BGS5Ag02BgS5BQ!sQ&Q5?Q!sG$Q!sB$CKS5CQ34g02D6S5D!vu$HO2S5Eg02DYS5FQ!s<&sO2S5GO4g02E@S5HO7Q!s}9Q!sx$Q5Gg02E`S5Ig02FGS5J!s<$!ss%!vi$KQ19O3S5LO4Q5HO7O7g02Fj!sz,AO2S5Mg02GLf0f2Q2xQ2}Q25!#5N%}g02H>f0f2O2Q25!#4W$Hj!u:%f1O3O4S5Ni2F4__ffpB212Fi2G8__varmap!s8$Gi2H5__wit!s5$H!$3T,s!y6&s!w~$O2f0i2I7__arith!sT$Ii2J6__sat0!s6$Ji2K!s6%1!s6$KO2S5O!#Q8$!{;,AQ1Bf9f0Q1JO4!{8%f5Q4>Q5OO6OUQ1aQ!}i1a!$46,D!|f6CfBQ4FfP!|f8;!|f$0OS!s{1!#dA1`!#dA'f_!t<+E!t:&X!t<-DfC!#QX/!#Vd'fQ!tO8<!tO$1OSg02IIS5PQ1ap-!|k&!s2%i2L2ms!{x$L!#Nf$!sG+O1S5Qg02JDS5R!s?%!sH%!{[$Jkp-0!s%%g02KIS5SO4S5TO4S5UQ4BQ1BO1Q5PQ3Fg02KgS5VO1!tN5!tH%!~M'WQ1b!}>$VO1O1S5XQ!tH'!sZ5Q5QQ5UO4S5YQ4Bg02Lf!sa'Q5W!sx'ZQ5R!s=-Q5XQ5YO4S5[g02MSQ5ZQ!s1$NIS5\!sO0YQ5\!tJ=U!sD+Q5Tg02O@!s1$Sg02P!{d$!s$$3Q4BO!$;:$2PbS5]!t0+1BO2O8!#R{C!s+0iQ2h!#;z$3_Q2[O4S5!#vZ&aO2S5!#<Q'LQ2nQ2lO4O4!#lH3!#<m&2a!#W0$5`Q2\Q2`O4Q!#V|'3]!#X]5;!wY%a!s,%bO2S5cQ2]O4S5dO4S5eO4S5f!#xnBM!tD&gQ2PQ2QO4S5h!u:&`O2S5i!sX34D!#>e%bQ2IO4O4S5!$+[&!tR$!t=2gQ2W!#{r$5l!#Tv+3Z!#{W'5mO4S5n!sp%of>Q1if=Q1kf<!#Ct$5p!#Y,'5qQ5]!xq05qO2f2Q1cQ1d!~#6a!#oB+5rf`!~++F!~&%!vm$HO1fY!~4-EfD!w,0:!#Eb'5s!$=A%!~72OOS5tf=g02QNQ4fO1S5uf<Q1kf;!u9$f0O;i2M5lemm!#;R$Mf0g02S2S5vQ1:Q5uQ4fg02SNQ4eQ51Q54Q58Q59Q1IQ!#;Q-Q!#;L%Q!#;G%Q5=!#9k8!#:&?EQ!#:g'4eO2S5w!#9j%!s^BwQ5IQ!#:?,Q5MQ5N!#9A$!#95$!#9+24e!#9+$4e!#9+'!#8y$!#8o$!#8e$!#@O&HO2O3O4!#Ob&fQ5uO3g02U7!s6&1:Q!#b}H!s+0S!z$$!}[$VQ3ZO4S5xQ5kQ5lO4!$&d+5hQ!{Q5!$'t%S5y!}56<!#Kl'2S5z!#cI$5{O4S5|O4S5}!}/C!#3@$S5~!~p$[O4S60Q!#39/N!#39%S6!#hk$:fcO2!sn03W!}=$!#323!$&R$S62O4S63!sj%4f?Q1if>Q1kf=!#bm065!|P<bO2S66!|S$S67O2S68fa!|X+G!|V2Z!|X-FfEQ5b!$F]'!|B0OOf>f0!~E/!#U{'!#U>$5qQ5tf=Q4f!|W,!#_XP!#_N+O1S6!#=/'!s9,:!#Sy%6:O2O3S6;Q4TQ!#_F'!#_>-!sd$!#_>+1UQ1pO1S6<!sI&6<!sD$4WO4S6=!#S85!s+6O!#6x&Q2J!#6u$6>!z@-F!z/-H!yy$6?!#6m%Q4r!sq05yQ2RQ2U!{G%5mO4S6@!#j1:5`Q2W!yG$S6AQ!#iT2!#d9&5s!#j5&6B!yc'O!#~}&5rO2S6C!s`1o!#;#&S6DQ3_Q3!t0$EO4S6FO4S6Gf=!#Uk5!#[r+O2S6H!#62-!#U8/6;O2S6I!#U82fO2Q6I!#U826;!#U8@!wh$O4O2S6J!#U8-!s^$6JO3d!#S]A!vh&^!}c-oQ6?!#=v&!we3`!we$!v-$KQ4IQ!}K%L!wh<g!~1$!y$$M!#4B55c!w`&NQ2T!#<p&6O!wc&68O2S6!$G|1XQ4L!y70O4O4f>Q6H!}80!#Tb'_Q4UfEQ4`O3S6QfEQ!#bA$6Q!~{3EO2!#b5%fEQ4cfE!#b1&g02USS6RfEO1O6O5!~4,!xx$!xY/!~4C!#_x-!#]e1oO1S6S!~85T!s95U!~K'U!~K%V!~K0!tK&<O1S6W!#_L-!sq$!~X06SO1S6X!~X'X!~X-Y!~X<!~93E!~%-6@O4S6ZQ1kQ!|9%[!|96!ui'2sO1S6\O1S6]O!|I-^!|I=VO2S6_!|I26HO2Q6_!|I4V!|IBY!|I+`!|I0VO1Q6`!|IZ4L!|I-!|#16OQ!{35!#D~&6a!#5G+b!{9'^!{9>D!{9&cfD!{9'c!{93D!{9,DQ4cfD!#jD'6RfD!{44[f=Q!wD/!#:BE!{:/8O1S6dO1S6e!zh'f!z{5g!z{'g!z{%h!z{4O!zs0f!#:M35O1S6i!zs'i!zs-j!zs06!#v/3!#8t-6B!wB$!#8[$6CQ6E!w<$!#8$6!z]1k!z]=hO2S6l!z]3^O2Q6l!z]4h!z]Bj!z]+m!z]0hO1Q6m!z]Q6DO4S6n!zR'S6o!v94!#7E,6N!{,$!~4%6PQ!zO,k!zO>F!zO&pfF!zO'p!zO3F!zO,FQ4cfF!zO/F!zO&!#qi$3;Q5sQ!$N|$4WO2S6qO2S6rQ!#qo,5b!#BH&S6s!#Z$&LQ19Q5sO2S6t!s7$!tZ$!tW$f0O2!s[,D!t8&5sQ6s!#r-%5sO!#so&6tO2g02W>S6uQ5sO1O6Q1KQ6t!u8$g02XjS6vQ6t!s@%!t4,!sL&6qO2O2Q5sO3e!sE&6r!s5&!#ud$5s!vQ&wQ4cQ5s!v''!su+6wQ5s!#s9/65!wj'!x0C!#R0%S6x!x3,S6y!x64!#:QE!~C-!#rl$S6z!~,'{!~@5|!~@'|!~@%}!~@4u!~@0{!#~#0!$cf&!$bu$!~8&~!#:,5!{6%!s2&KQ4IQ5dO4S70!#6s$6yO4S71f>!#x-86\O1S72!~8-73!{D/!~81}O2S74!~83kO2Q74!~84}!~8B~!~8'75!~80}O1Q75!~8LxQ5kQ6aO4S76!#C/3!$$e$QO4S77!y-,5y!~8,!#C:;~Q2NQ2[O4!#:w,!s+%CQ5z!#I^%!#O5$S78O!$Gp9c!#WT'O2S79!so1c!#OP-62O4S7:O4S7;O4f?Q73!#O?/!#3m/Q5b!|C$Q5bf0!#:\'65Q!xX$!x1/!{?:2!{H4!#:e12Q6zO1S7<!{@47=!s95>!{S&7>!{S$7?Q24g02YKS7@Q!$l'/!#{8/!sq$!sW$A!sI']!sD-<!{y,2!zx%}O1S7BQ!$-l$7B!sb%CO5S7D!|%92EQ70O4S7E!{s,F!{s6;Q!{k1G!#]F/7H!{n07?O2S7!#L&273O2Q7!#L&37?!{nA!u0$!{n%!#L&/!s^$7J!#lc$Z7S7KQ1BQ1lf<!#ym%68!$+t+7CO3O3S7LQ49Q3G!$FQ,9Q!$]b&!yV$2S7Mf!zg$!$WE%!$MW,!$H$'7Af0!vg0!|h/!|W%5{O4S7N!|L%7;O4O5f?!tg&73Q3fO!z|%O5f=O4!z{&!$HO&7HO2S7Og02[fS7PQ1Bf<Q67!$}1+?!$}>-@!s3/A!s3/B!s3/C!s3/D!$DR8S7Q!$DH<!s%^4!#b/+7R!|+5!#L>47!#L>47UfDQ7Lf8Q!$EV3!uG%!$1a$2]US7VQ7LQ1KQ66Q1M!#D9$7WO2S7X!s<$7Q4<Q7UO1O2!#?j%7L!#=',7!|H$S7YO2S7Z!s?&7X!sS8!#?-$68O2S7[!}$%2Q7ZQ4@Q68!};$C!$34$!s|&O6g02_BS7\Q34!#5f'O1S7]Q7Y!u&'KQ1R!ss&S7^Q5v!{o$^Q7Yg02__S7_!sM$!sJ$3O4O6!s}$`BS7`Q66Q7W!sB$U!#bD%7WO2O5O5O:g02ahS7aQ7OO1O;!#5m,Ff>Q!~3/!#5mB!#5v1!#>R36!#X5%S7b!x85c!s95d!#5w&d!#4b$eQ24Q!#5r-!#IA'1UQ!sg$!sM$f!#5m6b!#5m0^!#5e%1^!sZ%gO5S7h!#5e/!#5T$!#:}/hQ5iQ6xO4S7i!#AO'7jO4S7k!#>k8!ut'2rO1S7lO1S7mO1S7n!u^+2S7o!#660p!#660eO2S7q!#662GO2Q7q!#663e!#66Ah!#66'r!#66/eO1Q7rO3dQ!#61@g!~p%sQ49Q7MfC!#5kBf!#5k42nQ7NO4S7t!#5]6G!#5]BpO2S7uQ!#5X,7QQ7TfCQ7s!~f:C!~f%Q7VQ7s!~a-6O1S7vO2S7w!~a-T!~a/s!~a01^O2S7xO2S7!$k-&7w!sS87[!yq%2Q7y!~V-g!~V+!sD$6Q!~Q+7]Q7x!~I0!sf%S7z!~I'zQ7xQ!~D+1^!~D'Q!~?&v!~?$T!~?'v!~?'Q7aQ7u!~:2kf>Q!z7/!#A%K!~::12Q1Q!}m%!$<-$7|!~/5}!s95~!~B'~!}?$80!~B3!%,e-!sg$!sM$1!~B7|!#A13PO1S82!~J&82!sb%3O5S84!#A1;5eO4S85!z[$jO4S86!#A18!}y/87!}y088!}y080O2S89!}y3oO2Q89!}y380!}yA!u0$!}y$8:!}y/!s^$8:!}yD8!#=k$8;!}y&B!}yB81!}y+!}h%!vP00Q5_Q78O4S8<Q79Q7:O4S8=!~21o!~2B88O2S8>!~23SfBQ8;!~2:B!~2,8;!~2-!x`$?O2S8@!~2-S!~2-8;!~2082O2S8AO2S8!%:a&8@!sS87[!yY%2Q8B!~2,83!~2+!sD$!~218A!~20!sf%S8C!~2&8CQ8A!~2,82!~228?!~2$S!~2&8?!~2/8>!~21!zg$!zH/!#=FE!}{/!#L5-eO1S8D!}e48E!s95F!}x&8F!|m%G!#=<3<!}Z,!sg$!sM$H!}x6!t@$!}x16O1S8I!}x'I!sb%JO5S8K!}x0!}g%!zf&iQ6PQ5nO4S8LO4S8M!#Tx:7mO1S8NO!~$-O!~$1P!~$1GO2S8Q!~$287O2Q8Q!~$4G!~$BK!~$+R!~$0GO1Q8R!~$EJ!~$%S!~$&A!~$CH!#<{75|O4S8TQ1kQ!}o287!}oCPO2S8U!}o3RfAQ8S!}o:A!}o-S!}o-7O1S8VO2S8W!}o-R!}o/S!}o1IO2S8XO2S8Y!}o'W!sS87[!yP%2Q8Y!}o-J!}o,I!}o5X!}o1!sf$S8Z!}o'ZQ8X!}o-I!}o3V!}o$R!}o'V!}o0U!}o2Mf>Q!z7/!#<{E!}o:1;Q18!}N%[!}a5\!s95]!}t']!|i%^!}t4X!}V-\!}t'_!}t7[!}t0!#Hk$!s/$!sZ%`O5S8a!}l0!$6U$!}[%b!#<U7!}S1c!}S1d!}S1^O2S8e!}S3OO2Q8e!}S4^!}SBa!}S+f!}S0^O1Q8f!}SE`!}S%g!}S&@!}SC_!}S+!}B%!s2&<Q79Q63O4S8h!}S1O!}SCdO2S8i!}S249f@Q8g!}S:@!}S-g!}S-}O1S8jO2S8k!}S,49!}S/g!}S06iO2S8lO2S8m!}S'k!sS87[!y7%2Q8m!}S-`!}S+!sD$!}S2l!}S0!sf%S8n!}S'nQ8l!}S,6i!}S3jQ1RQ49!}S'j!}S0i!}S2bf>Q!z7/!#RdH!#GM&!#}--S8o!}75p!}7'p!|4%q!#G#3!%N4,!sg$!sM$r!}74!}w$Q4WO5S8s!|t6!s2&j!#;b&O4S8t!#Ql;;Q7l!to%!%C^-8v!}71w!}71qO2S8x!}73cO2Q8x!}74q!}7Bs!}7+y!}70qO1Q8y!}7;4`O3S8z!}+&?!}+Cr!}++!$9_$!|s3c!|sCwO2S8{!|s23Kf?Q8z!|s:?!|s-zQ67!|`,3K!|`/z!#Q20HO2S8|O2S8}!u_$!sK47[!$h}&8}!|X,!$hh&!si&!|X3|!|X0!sf%S8~!|X'~Q8|!#Q&,H!|X21RQ1RQ3!$?a'R!|X0{!|X2tf>Q!yX/!|X:;!|U4!|m:!#Px$O1S9!%X5491!s952!|y&9!#Oo$93!#sd0!#:i,!sd$!#~y,!sA/0!#Ez0V!#;+%1V!s{%4O4S95!}6&!$HV$!#:s4!$r,+96O2S97!#sE;93O2S98!|b3vO2Q98!|b393!|bA!tf$!|b$99!|b/!s^$99O!#sE=!$Bf-61Q4LQ!$AF$f?Q97!#q&=!#;Z-94O3O3S9:fb!z}&9!#rZ&6!u}$;!s?5!z\&HO2S9<O2S9=Q9;!sK77!wH$S9>O2S9?Q9=!sK67[!wm%2Q9?Q4c!|0&94!|0,V!|049>!|01!sf$S9@!|0&9@Q9>!|0-V!|0,!sk/<Q66Q6vQ66O1!sD$6ufb!$/l/65!yD%9!#O#>!|5+!#eV@!|;7!s/%6W!{}3!s$5S9A!s95B!|J'!#sF$9CQ!$pb+H!|+-A!|+,!$pP2!u625!tH7DQ!$pK$9D!t5%EO2S9F!|\A!v10!#3O1v!t35!t;,GO2S9!$=R/S9I!}41CO2S9J!}4297O2Q9J!}44C!}4BF!}4+K!}40CO1Q9K!}4$!$lF064f?f0!|l6C!#:>%97!$ol+9EO3O3Q9HQ4|Q96Q9G!vg$E!#7B%9G!$l6$g02cO!z/&!ud%1aQ9!#w>%!s1$Q5pO3eO4OB!s$3i2N3sfEpB212N!s9%Q5uf0O6i2O1H!s>$O!tq&O!s+$0O6OB!sV'Q2Ag02e3Q2?Q!$jp%^O2Q!$jZ'!s4$!$jZ%_!$jO0!$ig%!$j7$1^!$j7+!t4$E!$j-/!sb0!sC$!$U_,34!$Ub2g02g0Q34f1O2Q!$j/+gN!$Tq8!$V#Zg02h2!tM$3O2S9!$UT&S9M!scA9LQ5IQ!$i^%KQ1?O3!$V7+1jQ5@!$We<!t&J!$W0+O8!$W2:i2P4__x1!w6$P!u>$!$WC%f!$oX$f0!w?$O!%v8+!vo$1[f1!$WZ%!wZ-Pf0Q5af6O2!$ih&Q7__sat49!s7$Qi2R!s7%5!$X7$Ri2S!s7&!$i{$Si2T!s7&!sj%TO2O6OB!$X$&mQ1c!%tn%!%tT7CO2!%s@T!%r6,O7O3ei2U3SPR!tN$Ui2V3CTR!v?$Vi2W4SP48!s4$Wi2X2F!s@%Xi2Y2LK!s2$Yi2Z2CH!s2$Zi2[2s!%-6$[i2\1m!s1$\i2]2fc!s2$]i2^1F!s1$^i2_3s4v!s3$_i2`3s3!s3%`i2a3s2!s3%ai2b3s1!s3%bi2c3s0!s3%ci2d3ra!s3%di2e2iw!s2$ei2f2g!s2%fi2g2n!s2%gi2h3ra!%xk$hi2i2t6!s2$ii2j2t5!s2$ji2k2t!$%k$ki2l2t!$;5$li2m3s1!yS%mi2n3s1!}p%ni2o2s9!s2$oi2p2s!vQ%pi2q2s7!s2$qi2r2s!t<%ri2s2s!t<%si2t2s!t<%ti2u2a!sV%ui2v2a!sV%vi2w2a!sV%wi2x2a!sV%xi2y2a!tl%yi2z2a!#4d$zi2{2a!tw%{i2|2a!tv%|i2}2t!sJ%}i2~2t!sJ%~i302t!sJ$30i312tp!s2$1i322g!s2%2i332s!s2%3o").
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
            F (Z_to_bv 64 0x1a0fc) fc None m1 (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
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
