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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. Import MM15.F_malloc_fast. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM11. Import MM11. Import MM11.F_malloc_enframe. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocFacts_A. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocKit_A.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import Malloc_fp. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM08. Import MM08. Import MM08.F_malloc_enf.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import RMallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require PM21. Import PM21. Import PM21.RF_get_meta. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import RMallocKit_B. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require PM22. Import PM22. Import PM22.RMallocKit_B2. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import RF_enframe. Import PM22.RMallocKit_A. Import PM22.RMalloc_fp.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require PM01.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RF_malloc_enf () := KReplay.lz_vm "#$UfI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1C99OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only6M!s9$:!s,%Tree3memI!t7u4Spec!t<&6mstate00!uGv3Lib4Step8rw_cells!wM;?!s<23Run<run_segmentsC:!u|uUnpW7PlainS84PImg5psegsC8!xHuRunCtx6rc_inp!t/}5rc_s!t-~5rc_mb!wR~!wR$:R!zY%Rep4RCTX!t>~!t>3?rctx_head!zn&!tI~!tI26RMLOCK!#4'+4Init9Datatypes4list02I!}]y5Cells4cell00K!t2~!t2&2!vxv!#5$%4MM159!vv+2wz!#9[=Z01!w8B1C56Stdlib6ZArith6BinInt1Z3addC!#;%?;bv_unsigned!tS@3!w9~!w9'!u?=2le!tl@2I!vA15Logic3and!#9,w!#:=->c_mmap_counter!t<~lloc3ctx!vD>t!xy=pow!xyAD!xy-_in_range!sYA:bv_modulus!#=3~<evt_step_genI!#=7I>Riscv!sE+=machine_!#?3%!yG82eq!#?M{6MState2MS!t/z5Frame3mkR!#4h~M15=F_m!sG&ree3sxv!y<A7Z_to_bv!#:I~!#:I1>renframe_entry!#6?;6option02!#GSvCommon8PropExec7seg_romK!#K:C1!}_B!vn&_obligation_1K!#J]?5Instr5instr06!sRHmsize03!#9r<bool01!#K}H9bvmap_set!{cz3Mem4sx32K!t^H4tree0!sSP1!y[D!sH3!#3Z+1I!sbC0C!#5,X:fetch_wordI!wpA0!x8B2!tPZ8is_ecall!tN=prod00I!z`M!#7D,!#>'5!u@>!t8$!zRCDecodeC:d!s-$_anyC!x#78eq_ind_r!~z~!~z'6v_addi!~VA9bv_!#=5$!#;JY>!#;J&result!wYC3Sem4core!sO=!#<cBaccess_report!#<c3!#FG2!{k[=ov_read_bytes!y4<3nat!#Z'-!sE7!#6F;!vyR!sn[!vP2!#7}A!wh,!#7-I4sext!#CZDextract!#HA=N!t@=!uX36BvBase@le!wf%_to_wor!#K_A6b!{y$I!wt@!yG\memory_!w3%!skZ@range_meets_vvar!yQj3!snj2C!#Np~6c!x;$!#=e}3le4!t,~@sext!{P'_!t:}4Step@!#b=&!#4V$a!#Nf=mul!tXz8RunConst6SECRET!#Qa~loc;c_init_done!#YB~!#YB0pw!uM~lloc@!#Le$_meta_head!t>~lloc<c_avail!t?$!t:~llocB!t:/!#Wx$!t@~llocG!t@0are!tE~!tE-Bc!t?&!sK$shift!yM~!yM&!uY,!yM~!yM'!t>0tail!yQ~!yQ5areas!#9v~s7cell_at!t3~ls5csize!#9{}2wa!#8X;6of_n!uW|4StepD!#`~'!#VQ&ad!zWw!#L]29b_addsex!uT|Exec3ev!t-{8StepFast;sf_!#b|&!#YyM8!sRHaluop!#}_w!u:08sf_congTC!#K3C5alu64!#S5;trans!yV~!yV'8alu!#S7$!v9y!#f&%;lit_add_lit!xKN3!ww~!ww$:sf!w1%MR!y2~!y20!zC~!zC%7sf_btg!~o~ec7evt_cutC;!#;Qt!$'10M21;RF_get_meta<runlock_pos!tL~!tLCspec!|@~ate<!#9G'li!#LR<>pow_pos_nonneg!#qA74True00!sj<:pow!sf+!sJ&9micromega:ZM!s1';!s_%!ua$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKin!#fM=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!#mh>!uO$!smJ5!t_E7!w$<8B!uN&C!yQ@CZ!sT$Checker_sound!sXA=!sX0C!ye<4find!#<5+7Classes9MorphismsNReflexive_partial_app_m!sF&!sa?:respectful!sM-Program6Basics4flip!sD=impl!#fqJ<MemImageType7S!$:l$00!tp?@r!uS,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;&!#76~e6ret_pc!#C776eq_sym!#Ay~te;!tO%_even!tT<ind!tT~ate=!#LM&plus!$D6~p@!t8'lit_self!#:_;7add_0_r!#|{M4!#Bc~Fast?sf_install_load!t>~!t>+load8_direc!#Nl~!t>$=sf_addr_ztobv!zN87f_equal!w~<9add_assoc!t|~!t|$6!t|$!#HH~!#HH'refl!#HH~8ev!#g/~!#g/'!$3a0;sx32_wz_sxv!#D#?2!#AcE8!#?WD2".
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
          F (Z_to_bv 64 0x1a180) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  ltac2:(KReplay.run1z (kr_t_RF_malloc_enf ()) [] "#&0'p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%~!s%0g002;Q!u'$2gS1;!tz$!tr&<O1S1=Q1:O2S1>Q10Q11Q!ty%?O1S1@g003Lg0055g006]S1Ag008Bg009;g00:fp,4RCa1O1g00<G!s4/=g!s4+O4S1Bf1g00?Gg00A7p,2rcf0O2O4Q1AQ1Bf2g00C2S1Cg00DdS1Dg00EDS1Eg00FhS1Fg00HLS1Gg00J8S1HO!t4%JVS1IQ1EO1O3S1J!sv+3g00K6S1Kg00KSS1LQ19fYO2g00L=S1M!x%1;!v0+NO1S1OO1S1PO1S1QO1S1RO2Q1DQ!tZ$L[S1Sf6O1!s8%Q1Sf7!s3/8!s3/9!s3/:!s3/;O1Q!u-+!s$-4g00N?S1Tg00N[S1UQ!tQ%VQ!u8%ZO2!u:$O9S1WQ1TQ1Hg00OTS1Xg00QBS1Yf4!u@%Z!sO$ReS1[Q1Zg00SAS1\Q1U!xo/]!s6$!x_$^O2S1_!t-&S^Q19f\O2Q!t5'!tO&\O2S1`O2Q1[Q1`g00TQQ19O1!s^&U:Q1Bg00VcS1ag00WjS1bQ1af0g00XDS1cg00YeS1df@f^f]f\f[fZfYf?f>fBfAfCQ!xQ$[FS1eQ1XQ1Yf7!ty%f!s,%gfTfSfRfQf=f<f;fOfNfMfLfKfJfIfHfGfFfEOOf:g00]7S1hQ19g00]]O2S1if9g00_WS1jQ1:O1S1kf8g00`9Q1BO1S1lO7O3i203ms'pB0120S1mQ1dfCQ!sp$Q1K!v#&]O2Q1RO2O2S1n!u=+XfB!sO'U!yv1!s++!s/%!s2;4O1S1oO1S1pO1S1qO1!s$3S1r!s51sO2S1tfWfVfU!v;+PfAf@!v;9fDOOf9!tu7!{y2;!s84!|+$uO1S1vO1S1w!tU/xO1S1yO1S1zO1S1{!sB+2S1|f8Q1kf7Q1lg00adS1}Q1?!tK$!t65!t?/!s+82!sY1<O1S1~O1S20O1S2!ta,22!vG/!s9%3!s954g00bGS25Q1?Q24O2O3S26g00c:S27g00cfg00dRS28Q1}Q1=Q1UQ!t:%9Q25!s7'3!{k$3S2:!sL,!x8$2;!sL-2!sL%!sI$1Q1OO1S2<Q!so%!s/$!sj%=O5S2>!si$4O1S2?Q!|H$e2S2@!sq$:Q2:g00ebS2AQ1G!|9&6!uH%BO1S2CO1S2Dg00gBS2E!sX$!s+?g00go!{{%2Fg00h\S2GQ1:fDO2S2HQ2FO4S2IQ!s;%RO2S2J!s;$!s8&XO2S2K!sx'F!s<&LO2!s`&L!sP+\O2S2M!tP1!sV'@O2S2N!sY&O!s;&VO2S2P!sQ3HO2S2Q!sQ&RO4!t-+CO2S2S!u^7!sa'P!td+T!s8%Q1tO2S2U!sO3J!sO+V!t,+ZO2S2W!t#9N!sV+X!s8&TO2S2Y!sN3FO2S2Z!sQ&[O4S2\O4O4S2]Q1k!wn=!se'Q!t5+^!s8&BO2S2_!sN3K!sN+`O4S2a!s=&[O2S2b!t%9O!sY+c!s8&UO2S2d!sN3GO2S2e!sQ&fO4S2g!v@'Q1nO2S2h!u8?AO2S2i!se&j!s;&WO2S2k!sQ3I!t`+lO4S2m!s=&YO2S2n!t+9M!sY+o!s8&SO2S2p!sN3EO2S2q!sQ&rO4S2sO4S2tO4O4O5!#5z5;Q!#5-/2u!#5-+O7S2vg00i>S2wg00iXS2xQ1@O1S2y!t>$@Q26O2S2zO2Q1bQ2yg00j:S2{Q1BQ1|O2Q2zO3dQ!se$k<S2|g00k\S2}O2S2~!sZ$|g00l<S30Q26O1Q2}!sW%Q2xg00m<S31g00m\S32g00nHS33O2S34O1S35Q2GQ34g00nfS36Q32Q33Q2>Q2?O4O2S37!tf%35g00oFS38!t2%37O3dg0107S39Q1:g010US3:Q1tg012?S3;Q2<Q2=O2S3<O2!xp$bg012gS3=Q1aO1Q3=Q31g013oS3>!wI$x!#EC&5O1O1S3?O1pB1000S3@O2S3AQ!sb,g014XS3BQ3AO1S3C!su$!s1$D!uo$15_S3EQ3?O1S3F!sD$CO1S3Gg016?S3HQ1Bf8f0g017DS3IQ!s%'g017cS3J!#8Z'3KO4S3Lg018BS3MQ3Cg019JS3NQ3AQ36Q3>Q3@g01:QS3OQ!#72/1;:S3PQ1?Q19g01;eS3Q!s1%<NS3RQ1?g01<lS3Sf0O1O4O3!~G=!s+%[Q2Y!#6a%WQ2XO4S3!#4^%f^O2S3U!{d4_!{2%3VQ2KQ2VO4S3WO4S3XQ2q!}E:!#7k$S3YQ2UQ!#7L$!#7B'TQ2PQ2RO4S3ZO4S3[O4!#4NBp!su&\Q2HQ2oO4S3]!u&&]O2S3^!sR'^Q2kQ!~1$3_!#3@+!#BB0_!#BB+3`O2S3a!tD:S!tD&bQ2nQ2`O4Q2bQ2g!}~$4O5S3cf;g01=lS3d!t0$|!t9&2?O2S3eO3f:Q1kO5f9O4Q1DQ31!{P%>QS3fO2S3gQ36Q1:Q3ff1Q3KO4Q1Ig01?0S3hO1O3S3iO3O2Q2|Q!z6$@5S3jQ1Bf0Q3KO3g01A=S3k!zX&lg01BES3m!s6&nn010!s#$20!{j$oi211xi222bsn10112100021112201Q3M!zN$B!s+$Af0f1i231ai24<access_valuei25?!s6%ed_range!ss&3000120124125O2S3pQ3m!|b&qQ3k!s1&ri261ri276report!sc%60003111270000Q31!{|%!}g'f0Q3MQ1aQ1cQ3>Q1>f1f4i281ci296c_regsi2:7c_f!s1%;4c_pci2<6c_fcsri2=!sM$svn0112800015012912:12;12<12=!t%+3!sKC:f1f2!sKC@f1f1!sKB2xQ1:O1f1f0!sP>f0Q1lO7O2i2>6resulti2?2m'n200112>!wA$112812?S3sQ3m!#5>%k!s-$!w&2>!w&%!vo'!#3x,Q!#D#%fO1O1!}J=!s+%r!}P'!|/$!}M$tQ3^Q2mO4S3u!}c$!sV/^!~l$!|W-S3vO4S3w!~^93Y!}:$LO4S3xQ2MQ3Z!~2;^!~2-yO2S3z!sj'WQ2WQ2\O4S3{O4O4S3|O5f:Q2uf9Q1kf8!vw&S3}O3i2@1bpB012@Q39!t61sQ3<O2!#:$&!#9?,Q!#9M/Q3CQ3DQ2xQ3FQ3GQ3L!|f$CQ!#8<0Q3OQ3cf;Q2u!#3',S3~Q!~Q&3o!}X7pQ3qQ3r!|A9!xdJ}O3!uY,!tv$O1S40Q2GQ3Fg01CMQ1FQ2CO1S41O1O2Q40!uhN!}`%!ug,~Q1DQ!#5@,!#A56!s%%rO1S4!#Mt-2S43!#5m&Q!#5h$!#5e+Q3jQ1BQ!sH%3Q3lQ!#5G2!v_~i2A1o!vd$A!y?&2D!y/3!|l6f0Q!z=:!w]/2w!sk22v!z7$!#>F&Q3Q!s+$RQ1?Q3Sg01E1!wv$!#>?$g01FP!s6%6Q!#@5$7!vE&4g01H<!s8%!#TR1!w?/S44!#\C'Q1Gg01Iig01JFp,2rcO1g01Km!#P$+45O!sc$!sZ'FQ1GQ45!s9-4!#];+g01MXS46f6g01OD!sl+O2!#]`,Q!sF&Q4!sF:!tc$R`!sD,1!sD4TR!sD?VI!sD:!tH&X;!thAYk!sFA[[!sF2!#_}5!s$+S47Q!#Do,!s%1K!tr'S48!s1,9Q41Q3KQ43f5!#Hy$!t-$Q2G!w6%O2S4:!#J1%!sA%g01]MQ47Q49O2Q4:O3e!z$$fQ3K!#Hr%fQ3Kg01_2Q!~W$!sG%1:g01`UQ1KQ44g01b3S4;Q4!#`+$1S4<!sc%1:Q43Q4<O3eO<O6!#7G1!#Ri$4=!#6B%g01bSS4>!#6T'6Q!#Ay%tQ3PQ2<Q19Q2=O3!{4$dDS4?Q1t!#J/%3O6!#7C&GQ1eQ2B!v1%@!ty%f1S4AQ1B!}4$!#a\$!}<$!#9U4TQ!#Fk5GQ1:f=!#OQ%Q2_!#Fo$4BO4Q2i!#:=3!sT$?O2S4C!#:G$4D!#Fh0G!tv,!#YC$!x2-EO2S4FQ!#Ve$!#G':3\Q2NQ2oO4Q!#Fe+!t|1<!#QO&4GQ2HQ2l!#W],_O2S4H!s~6!sd+>O2S4I!ue&S!#Ff3f;Q1if:Q1kf9!#4Z$!#4U$0S4J!vv,!#=Y4!#=H$!t@80O2S4K!t@&!#J%$O4Q3zQ!#=8$!#5t4!#5o%g01gQS4L!xKHt!vM,4G!x%$!v5&N!sT1^Q4I!uk,!s:%!#WK%Q1gO2S4MQ2f!wh9!x[0!uZ1;!yX+S!uW+!z''4B!#?z&!ue&1i!ue60!sy'!#Z\4aQ!#Y_9Q4@!tF+d!u,&S4NQ2hQ!#V~$f9Q!#V]-Q!#d`8!#d6-!#dQ1q!zy%O!{+,P!s1'!s9,QQ!#c}$4QO2O3S4Rg01i=S4Sg01iiS4T!#cR,~O1S4U!#cR+!sv$!#cR&=Q!#cm'2;!s<'2<Q1H!#c`%1H!t0%!}Z$WQ2?!x|-!vV-!uy&!vP/jQ2U!y&$Q2nQ2s!wR&9!#k-9zO1S4X!uX,YO2S4Z!#ZF-Q2wQ!#Z1'4RO2S4[!#Z1&Q!#Z+$2uO2Q4[O3dQ!#Yo&Q30Q4R!#Yj-!#YH&Q!#YC'!uN$O4O2S4\!#YC&Q38!s^%4\!#Y>$jUS4]!zr$:!#?`,!ua$!}RJ4M!}H2S4^Q!#Gn'!s_&VQ4!#UY$!{$24Z!#@]0i2B1t!{,$Bg01l>S4_Q4T!#8,/4VO3S4`O3S4a!#[<$lfS4!#9?$a!#95+4=!xS%2!#HY/!s9%g01mDS4c!#8j%4VO3Q!#9K$!sF$6O5!#I<24YQ2?!#I<,1:f0!#Eg5!xY/dO2S4e!#B{-1:Q4eO2!#:Q%4ZQ3eO3S4fg01o0!t1+6!#;\&fQ4eQ1:eO3Q!#4j$4J!w`6!w382U!w32S4g!w64!}{4;!}l-!#oo7!s;;!s/$!#oQ$S4h!~63!s$/S4i!s95j!~U'j!}K%kg020ZS4l!~M-3O1!~J-i!#nv0;!~m$O1S4mQ!#sI8!uN+wO!td8nQ25Q4mQ4n!tQ%oO2S4p!~v1!v{%u!#60&eO2S4qQ3v!#8-$4gO4S4rf:!#vp<2!w%1!s+%7!t_7!te'sO2S4t!|1/S4u!#380kO2S4v!#3814ZO2Q4v!#383k!#38Ap!#38'w!#38/kO1Q4wO3dg021F!#3/2!v83fO2!v50f:!{Y-PQ4m!s2$o!#F@$x!#L>2!t&'!vj$!sE:4uO2Q!#4f:!t]&XQ4KQ!#a[63]!#AH54F!#4t%k!#>/&!#`m13b!#W'2O4S4yO4f;Q4x!#@w/2!#4o$!}x%f0O5g0231S4z!t{@q!t{+!s|%f0!s{1i2C1y!t$$CQ4xQ4tg024ZS4{Q4YQ4s!z|$o!xF$3Q4sO2O5O4!tI$6BQ1Bg027fS4|!$/+%Q4eQ3y!$%$,CQ1tQ1t!#}L/BfAQ1g!#}M9:f9f8ORQ4JQ4ug029d!t%CW!t'RQ39Q33Q1s!s+$bQ33f0Q1CO3i2D1z!v$$D!uf&1CO2Q4=g02;bQ1sg02=MS4}Q!$,$%8O1S4~O2S50Q1[Q1HQ1]O2S51!$+{%4~O2!s?'\Q1]!s7$S52O2!#lt$!#lz%53!$,S&!sd$4g02>5S55g02>QS56!s`%f1O3pB0000i2E2Ha!tw$ES57Q54Q55!si&!t'0!sF$8Q1Ig02?5S59O1Q3EQ59O1g02?aS5:Q33!s3$@?S5;!s3+]S5<g02AAS5=!s;'AlS5>g02BKS5?Q5?g02BkS5@g02CKS5AQ!sQ&Q5>Q!sG$Q!sB%oS5BQ33g02DZS5C!vu$HO2S5Dg02E=S5EQ!s<&sO2S5FO4g02EdS5GO7Q!s}9Q!sx$Q5Fg02FDS5Hg02FkS5I!s<$!ss%!vi$JQ19O3S5KO4Q5GO7O7g02GN!sz,@O2S5Lg02H0f0f2Q2wQ2|Q28!#5N%|g02Hbf0f2O2Q28!#4W$IN!u:%f1O3O4S5Mi2F4__ffpB212Fi2G8__varmap!s8$Gi2H5__wit!s5$H!$33,s!y6&s!w~$O2f0i2I7__arith!sT$Ii2J6__sat0!s6$Ji2K!s6%1!s6$KO2S5N!#Q8$!{;,AQ1Bf9f0Q1JO4!{8%f5Q4=Q5NO6OUQ1aQ!}i1`!$3m,D!|f6CfBQ4EfP!|f8;!|f$0OS!s{1!#dA1`!#dA'f_!t<+E!t:&X!t<-DfC!#QX/9!#:V&fQ!tO8<!tO$1OSg02ImS5OQ1ap-!|k&!s2%i2L2ms!{x$L!#Nf$!sG+O1S5Pg02JhS5Q!s?%!sH%!{[$KOp-0!s%%g02KmS5RO4S5SO4S5TQ4AQ1BO1Q5OQ3Eg02LKS5UO1!tN5!tH%!~M'VQ1b!}>$UO1O1S5WQ!tH'!sZ5Q5PQ5TO4S5XQ4Ag02MJ!sa'Q5V!sx'YQ5Q!s=-Q5WQ5XO4S5Zg02N7Q5YQ!s1%mS5[!sO0XQ5[!tJ=T!sD+Q5Sg02Od!s1$Rg02PUO3!#H=$O3Q4AO4!#8[$QFS5\!t0+1BO2O8!#R{C!s+0lQ2k!#;z$3^Q2^O4S5!#vZ&aO2S5!#<Q'OQ2qQ2oO4O4!#lH3!#<m&2d!#W0$5_Q2_Q2cO4Q!#V|'3\!#X]5;!wY%`!s,%!t?$bQ2`O4S5cO4S5dO4S5e!#xnBP!tD&fQ2SQ2!x,$g!u:&`O2S5!#Ob1FQ4C!#>e%eQ2LO4O4S5i!sW&bO2S5j!sW1jQ2Z!#{r$5k!#Tv+3Y!#{W'5lO4S5m!sp%nf>Q1if=Q1kf<!#Ct$5o!#Y,'5pQ5\!xq05pO2f2Q1cQ1d!~#6a!#oB+5qf`!~++F!~&%!vm$HO1fY!~4-EfD!w,0:!#Eb'5r!$<x%!~72OOS5sf=g02R2Q4eO1S5tf<Q1kf;!u9$f0O;i2M5lemm!#;R$Mf0g02SWS5uQ1:Q5tQ4eg02T3Q4dQ50Q53Q57Q58Q1IQ!#;Q-Q!#;L%Q!#;G%Q5<!#9k8!#:&?DQ!#:g'4dO2S5v!#9j%!s^BvQ5HQ!#:?,Q5LQ5M!#9A$!#95$!#9+24d!#9+$4d!#9+'!#8y$!#8o$!#8e$!#@O&HO2O3O4!#Ob&eQ5tO3g02U]!s6&1:Q!#b}H!s+0!$&Y$!}[$UQ3YO4S5wQ5jQ5kO4!$&d+5gQ!{Q5!$'t%S5x!}56<!#Kl'2S5y!#cI$5zO4S5{O4S5|!}/C!#3@$S5}!~p$^O4S5~Q!#39/Q!#39%S60!|o&cO2!sn03V!}=$!#323!$&R$S61O4S62!sj%3f?Q1if>Q1kf=!#bm064!|P<bO2S65!|S$S66O2S67fa!|X+G!|V2Z!|X-FfEQ5a!$F<'!|B0OOf>f0!~E/!#U{'!#U>$5pQ5sf=Q4e!|W,!#_XP!#_N+O1S6!#ga'!s9,!$Cq$?Q6!$C$$6:Q4SQ!#_F'!#_>-!sd$!#_>+1UQ1pO1S6!#_F&6!#_F$4VO4S6<!#S85!s+6R!#6x&Q2M!#6u$6=!z@-I!z/-H!yy$6>!#6m%Q4!$2X05xQ2UQ2X!{G%5lO4S6?!#j1:5_Q2Z!yG$S6@Q!#iT2!#d9&5r!#j5&6A!yc'O!#~}&5qO2S6B!s`1r!#;#&S6CQ3^Q3_O4S6DO4S6EO4S6Ff=!#Uk6!ws%yO1S6GO1S6H!|b-6I!#6B-!#UH/6:O2S6J!#UH2eO2Q6J!#UH26:!#UH@!wx$O4O2S6K!#UH-!s^$6KO3d!#SmA!vx&]!}s-rQ6>!#>-&!wu3_!wu$!wH$LQ4HQ!}[%M!wx<f!~A$!y8$N!#4R55b!wp&OQ2W!#=$&6P!ws&67O2S6Q!s[1[Q4K!yG0O4O4f>Q6I!}H0!#Tr'_Q4TfEQ4`O3S6RfEQ!#bI$6R!#332EO2!#b=%fEQ4cfE!#b9&g02V9S6SfEO1O6O5!~D,!y0$!xY/!~DC!#\,1!y^/oO1S6T!~H5U!s95V!~['V!~[%W!~[0!tK&<O1S6X!#_\-!sq$!~h06TO1S6Y!~h'Y!~h-Z!~h<!~I3H!~9-6?O4S6[Q1kQ!|I%\!|I6;Q!|91]!|9=WO2S6^!|926IO2Q6^!|94W!|9BZ!|9+_!|90WO1Q6_!|9Z4K!|9-!{o16PQ!z{5!#D~&6`!#5G+a!{%']!{%>D!{%&bfD!{%'b!{%3D!{%,DQ4cfD!#j<'6SfD!z|4\f=Q!wD/!#:BE!{&/8O1S6cO1S6d!zX'e!zk5f!zk'f!zk%g!zk4O!zc0e!#:M35O1S6h!zc'h!zc-i!zc0!z6%!zi0!#8t,6A!wB$!#8[$6BQ6D!w<$!#8$7;Q!#7x$j!ze/k!ze=gO2S6l!ze3]O2Q6l!ze4g!zeBi!ze+m!ze0gO1Q6m!zeQ6CO4S6n!zZ'S6o!vA4!#7=,6O!{5$!~+%6QQ!zW,k!zW>F!zW&pfF!zW'p!zW3F!zW,FQ4cfF!zW/F!zW&!#qi$3:Q5rQ!$O+$4VO2S6qO2S6rQ!#qo,5a!#BP&S6s!#Z0&LQ19Q5rO2S6t!s7$!tZ$!tW$f0O2!s[,D!t8&5rQ6s!#r6%5rO!#so&6tO2g02WeS6uQ5rO1O6Q1KQ6t!u8$g02YRS6vQ6t!s@%!t4,!sL&6qO2O2Q5rO3e!sE&6r!s5&!#ud$5r!vQ&wQ4cQ5r!v''!su+6wQ5r!#sA/64!wj'!x0C!#R8%S6x!x3,S6y!x64!#:IE!~K-!#rt$S6z!~5'{!~H5|!~H'|!~H%}!~H4u!~H0{!#~/0!$cD&!$bS$!~@&~!#9}5!{6%!s2&LQ4HQ5cO4S70!#6{$6yO4S71f>!#9o6!~0/72!{</!~01}O2S73!~03kO2Q73!~04}!~0B~!~0'74!~00}O1Q74!~0LwQ5jQ6`O4S75!#Bw3fQ2U!#BG$76!x~,5x!~0,!#C&;}Q2QQ2^O4!#:w,!s+%FQ5y!#I^%!#O5$S77O!$Gp9c!#WT'O2S78!so1f!#OP-61O4S79O4S7:O4f?Q72!#O?/!#3e/Q5a!|;$Q5af0!#:\'64Q!xP$!x1/!{7:2!{@4!#:e12Q6zO1S7;!{847<!s95=!{K&7=!{K$7>Q27g02Z3S7?Q!$kY-!#{80!sq$!sW$@!sI']!sD-;!{q,2<Q1UQ2!t;$AQ!$-l$7A!sb%BO5S7C!{y92HQ70O4S7D!{k,E!{k6!uw/xO1S7FO1S7GO1S7!#Bt-7!#Gu/S7J!|-07>O2S7K!|-272O2Q7K!|-37>!|-A!uH$!|-%L!|-/!s^$7L!#l{$Z_S7MQ1BQ1lf<!#z,%67!$,++7BO3O3S7NQ48Q3F!$Fi,9Q!$]z&!yn$2S7OfDQ!|z%!$Mo1!$H@'7@f0!w#0!}$/!|o%5zO4S7P!|d%7:O4O5f?!tg&72Q3eO3!{<$O5f=O4!{;&!$Hg&7JO2S7Qg02\OS7RQ1Bf<Q66!$}$+?!$}5-@!s3/A!s3/B!s3/C!s3/D!$Dj8S7S!$D`<!s%^4!#mS'S7!#L347!#L347V!s95WfDQ7Nf8Q!$En3!uG%!$1q$2^?S7XQ7NQ1KQ65Q1M!#DQ$7YO2S7Z!s<$6Q4;Q7WO1O2!#?z%7N!#=;,6!|`$S7[O2S7\!s?&7Z!sS8!#?>$67O2S7]!}@%2Q7\Q4?Q67!}S$B!$3D$!s|&O6g02_mS7^Q33!#5~'O1S7_Q7[!u&'KQ1R!ss&S7`Q5u!{o$`Q7[g02`JS7a!sM$!sJ$3O4O6!s}$`mS7bQ65Q7Y!sB$W!#b\%7YO2O5O5O:g02bTS7cQ7QO1O;!#6,,Ef>Q!~3/!#6,B!#661!#>b36c!w}'d!x85!#I~47!#I~&7!#I~$7gQ27Q!#62-!#IY'1UQ7!#I|%S7h!#6,6d!#6,0^!#5}%1^!sZ%iO5S7j!#5}/!#5l$!#;=/gQ5hQ6xO4S7k!#A_'7lO4S7m!#>{7!#5v0n!#5v0o!#5v0gO2S7p!#5v2IO2Q7p!#5v3!#J0A!uA$!#5v$q!#5v/gO1Q7qO3dQ!#5q@i!~X%rQ48Q7OfC!#5SBh!#5S42qQ7PO4S7s!#5E6I!#5EBoO2S7tQ!#5@,7SQ7VfCQ7r!~N:C!~N%Q7XQ7r!~I-6O1S7uO2S7v!~I-V!~I/r!~I01^O2S7wO2S7x!~I'v!sS87]!yY%2Q7x!~>-i!~>+!sD$6Q!~9+7_Q7w!~10!sf%S7y!~1'yQ7wQ!~++1^!~+'Q!~#&u!~#$V!~#'u!~#'Q7cQ7t!}z2mf>Q!z7/!#A%K!}z:12Q1Q!}U%z!s,%!#IM47|!s95}!~&'}!}#%~!~&3!%,;-!sg$2O3S80!~&7{!#A121PO1S81!~2&8!sb&2O5S83!#A1;5dO4S8!#<z$lO4S85!#A18;Q7GO1S8!$Z_'O2S87!~%088!~%1~O2S89!~%3nO2Q89!~%4~!~%A!u8$!~%$8:!~%0~O1Q8:!~%D82!~%$8;!~%&B!~%B80!~%+!}p%!#5X/~Q5^Q77O4S8<Q78Q79O4S8=!~:1n!~:B88O2S8>!~:3UfBQ8;!~::B!~:,8;!~:-!xh$?O2S8@!~:-U!~:-8;!~:08!x-$AO2S8!%:H&8@!sS87]!ya%2Q8B!~:,82!~:+!sD$!~:18A!~:0!sf%S8C!~:&8CQ8A!~:,81!~:28?!~:$U!~:&8?!~:/8>!~:1!zo$!zH/!#=6E!~'/!#L=-dO1S8D!}m48E!s95F!~$&8F!|u%G!#=+3!~$-!sg$!sM$H!~$6!t@$!~$16O1S8I!~$'I!sb%JO5S8K!~$08!#QQ,!#<{$5mO4S8LO4S8M!#<{7!}x1N!}x1O!}x08GO2S8P!}x287O2Q8P!}x38G!}xBK!}x+Q!}x/!s^$8Q!}xEJ!}x%R!}x&A!}xCH!#<{75{O4S8SQ1kQ!}g287!}gCOO2S8T!}g3TfAQ8R!}g:A!}g-R!}g-7O1S8UO2S8V!}g-T!}g/R!}g1IO2S8WO2S8X!}g'V!sS87]!yH%2Q8X!}g-J!}g,I!}g5W!}g1!sf$S8Y!}g'YQ8W!}g-I!}g3U!}g$T!}g'U!}g0T!}g2Mf>Q!z7/!#<{E!}g:1;Q18!}F%Z!}Y5[!s95\!}l'\!|a%]!}l4Y!}N-[!}l'^!}l7Z!}l0!#HS$!s/$!sZ%_O5S8`!}d0!$6U$!}S%a!#V`;;Q7FO1S8bO1S8cO!}c-d!}c1e!}c1]O2S8f!}c3NO2Q8f!}c4]!}cB`!}c+g!}c0]O1Q8g!}cE_!}c%h!}c&@!}cC^!}c+!}R%!s2&<Q78Q62O4S8i!}c1N!}cCeO2S8j!}c248f@Q8h!}c:@!}c-h!}c,2!yQ$kO2S8l!}c,48!}c/h!}c06hO2S8mO2S8n!}c'l!sS87]!yG%2Q8n!}c-_!}c+!sD$!}c2m!}c0!sf%S8o!}c'oQ8m!}c,6h!}c3kQ1RQ48!}c'k!}c0j!}c2af>Q!z7/!#R\H!#G]&!#}--S8p!}G5q!}G'q!|D%r!#G73!%Mr,!sg$!sM$s!}G4]O!#ir%5S8t!}+6!s2&i!#;j&O4S8u!#;g8!}&0v!}&1w!}&1rO2S8x!}&3dO2Q8x!}&4r!}&Bt!}&+y!}&0rO1Q8y!}&;4`O3S8z!|w&?!|wCs!|w+!$9b$!|f3d!|fCwO2S8{!|f23Jf?Q8z!|f:?!|f-zQ66!|S,3J!|S/z!#Q50HO2S8|O2S8}!u_$!sK47]!$hx&8}!|K,!$hc&!si&!|K3|!|K0!sf%S8~!|K'~Q8|!#Q,,H!|K21RQ1RQ3J!|K&1R!|K0{!|K2uf>Q!yX/!|K:;!|H4!|`:7!#sL&90!|Y491!s952!|l&92!|E$93!#s_0!#:l,!sd$!#~|,!sA/0!#Eu0V!#;/%1!$/k$94O4S95!}%&!$HY$!#PM68b!th/6O2S97!#sM;93O2S98!|g3vO2Q98!|g393!|gA!tk$!|g$99!|g/!s^$99O!#sM=!$Bn-60Q4KQ!$AN$f?Q97!#q2=!#;R-94O3O3S9:fb!{&&9!#rb&65O2S9;!s?5!za&HO2S9<O2S9=Q9;!sK76!wM$S9>O2S9?Q9=!sK67]!wr%2Q9?Q4c!|5&94!|5,V!|549>!|51!sf$S9@!|5&9@Q9>!|5-V!|5,!sk/<Q65Q6vQ65O1!sD$6ufb!$/t/64!yI%9!#O#>!|:+!#eF@!|@7!s/%6X!|&3!s$5S9A!s95B!|O'B!{R%CQ!$pj+H!|1-A!|1,!$pX2!u625!tH7DQ!$pS$9D!t5%EO2S9F!|aB!#G47!s+%v!t35!t;,GO2S9H!#:u/9I!}41CO2S9!$A_297O2Q9!$A_39C!}4BF!}4+!$A_/!s^$9!$A_$!$lN063f?f0!|l6C!#:C%97!$ot+9EO3O3Q9HQ4{Q96Q9G!vg$E!#7G%9G!$l>$g02d<!z/&!ud%1aQ9I!t_%!s1$Q5oO3eO4OB!s$3i2N3sfEpB212N!s9%Q5tf0O6i2O1H!s>$O!tq&O!s+$0O6OB!sV'Q2Dg02eaQ2BQ!$jx%^O2Q!$jb'!s4$!$jb%_!$jW0!$io%!$j?$1^!$j?+!t4$E!$j6/!sb0!sC$!$Ug,33!$Uj2g02gZQ33f1O2Q!$j7+h8!$Ty8!$V/Zg02h\!tM$3O2S9L!$U\%S9M!scA9LQ5HQ!$if%JQ1?O3!$V?+1jQ5?!$Wm<!t&J!$W8+O8!$W::i2P4__x1!w6$P!u>$!$WK%f0!w|$f0!w?$O!%uw+!vo$1[f1!$Wb%!wZ-Pf0Q5`f6O2!$ip&Q7__sat49!s7$Qi2R!s7%5!$X?$Ri2S!s7&!$j'$Si2T!s7&!sj%TO2O6OB!$X0&mQ1c!%tU%!%t;7CO2!%s#T!%ql,O7O3ei2U3SPR!tN$Ui2V3CTR!v?$Vi2W4SP48!s4$Wi2X2F!s@%Xi2Y2LK!s2$Yi2Z2CH!s2$Zi2[2s!%-6$[i2\1m!s1$\i2]2fc!s2$]i2^1F!s1$^i2_3s4v!s3$_i2`3s3!s3%`i2a3s2!s3%ai2b3s1!s3%bi2c3s0!s3%ci2d3ra!s3%di2e2iw!s2$ei2f2g!s2%fi2g2n!s2%gi2h3ra!%xR$hi2i2t6!s2$ii2j2t5!s2$ji2k2t!$%[$ki2l2t!$;5$li2m3s1!yS%mi2n3s1!}p%ni2o2s9!s2$oi2p2s!vQ%pi2q2s7!s2$qi2r2s!t<%ri2s2s!t<%si2t2s!t<%ti2u2a!sV%ui2v2a!sV%vi2w2a!sV%wi2x2a!sV%xi2y2a!tl%yi2z2a!#4d$zi2{2a!tw%{i2|2a!tv%|i2}2t!sJ%}i2~2t!sJ%~i302t!sJ$30i312tp!s2$1i322g!s2%2i332s!s2%3o").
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
            F (Z_to_bv 64 0x1a180) fc None m1 (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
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
