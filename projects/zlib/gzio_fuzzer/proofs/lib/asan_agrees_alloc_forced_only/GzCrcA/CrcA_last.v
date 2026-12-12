(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool Btauto.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Image ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface ZChecksum DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit X_atexit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_trkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require ZA_trrod.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzCrcA Require Import CrcA_kit CrcA_bytes CrcA_lanes CrcA_braid.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzCrcA Require Export CrcA_lastA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzCrcA Require Import CrcA_lastB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_CrcA_last () := KReplay.lz_vm "##>1I47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4list!sF45Logic2eq!s`>3nat00C!sE;6lengthK!se@2!sEA1C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only6GzCrcA:CrcA_lanes2CM:braid_lastK!v;A2!sFB1C9!ttvstA9last_tail!t0{7!t0$x2C46Stdlib9micromega;ZifyClasses7rew_iffK!yz?1!sD@2!sD=8positive!sKI1!sKG3!uHB5mkrelC5!sK&6ZArith6BinInt1Z6of_natC!{|77iff_sym!sc34Znat5Nat2Z7inj!vN1!|d21I!tm5:ZM!tx,!sx$!xW$00K!sR56VarMap1t!sp8!sD,!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#3l<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!z1/!uO8!sF=6option02!uQF3!v|<8B!sJ&C!yM@CZ!sT$Checker_sou!wY?bool00K!sFA1!t@A=!t@0C!zI<4find!||<3add!}fEapp!}%>8inj_succ!sJ>9is_nonneg!tY<2le!|}@3!sD@2!yeI3!zWE2!sIE3".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation wz := (Z_to_bv 64).

Section LAST.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (m : mem).
Hypothesis HA : ART RT Σ m.
Hypothesis MI : mem_inv asegs m.
Hypothesis ORc : shz_or RT Σ CRCA_CTAB 1024.

(** [CM.braid_last] through the two halves' values. *)
Lemma braid_last_halves : forall (c0 c1 c2 c3 c4 : Z) (bs : list Z), length bs = 20%nat ->
  CM.braid_last [c0; c1; c2; c3; c4] bs = last_tail (last_x2 c0 c1 c2 bs) c3 c4 bs.
Proof.
  ltac2:(KReplay.run1z (kr_t_CrcA_last ()) [] "#%D?p%1p%2p%3p%4p'2g0000S10Q!s%-g000NS11Q10O1g000nS12g001HS13g001gS14Q10f0O2g002GS15Q!s%[g002fS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@O1S1AO1S1BO1S1CO1S1DO1S1EO1S1FO1S1GO1S1HO1S1IO3S1JQ!uL$Q1JQ12!u`%3ES1Kg004kS1LQ10f8Q!s-%7!s-&6!s-&5!s-&4g005KS1M!v=$O3S1NO3!s$%f1!v/$5kS1Og007MS1Pf8f7f6f1O4f5f4f1O4O3i203LENpB1120f1!tZ$3Q!vr$Q!s~'2Q1IO3g008mS1Q!sI'6!s<$!u3+9TS1Rg00:2S1Sg00:PS1TQ1Tg00;5S1U!s1&ZS1V!v~%WO1S1X!s2%YO3S1Zg00<?S1[!t,$0!t6%!xd$<dS1\!t8%O1!sD$3g00=D!s9%Q1\f1O1Q1\f!u|$!s_%f1f0!u'$=a!s1$2O3i211ypB0121i221x!s1$2S1]!uC$Rg00>DS1^!sy$R!ul$Q1YQ!s7&YO2S1_O<f0O4Q1Zp-0Q1Mg00>^S1`O1!x<$`!t|$?JS1a!zo'?hS1b!s3'@FS1cg00@jS1d!s;'AUS1eg00B4S1fQ1fg00BTS1gg00C4S1hQ!sQ&Q1eQ!sG$Q!sB%XS1i!wA%DCS1j!u+'S1kg00DfS1lQ!s<&!u1$mO4g00EMS1nO7g00EmS1oQ1f!tR$FOS1p!t77f2O6S1qO8g00G3!sH,gO2S1rg00GUf0f2Q1^g00HGS1sg00HgS1tO2!wN$sg00IGf0f2O2Q1tO3dg00J!xN%Rf1O3O4S1ui234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__p1!x/$6!wQ$Zf1pB1000!{0$6f0!y2'K!|:&9Q!|bD!|U'!s$'!{g/OQ1Pf9f8f7!s<+4f6!s\-4!}&%i277__arith!tz$7i284LEN0!s4$8!u$$!#52$!#5&$!~d'!},/!t^$2f0O3S1v!}4&!uE3<!s-&;!s-&:!u]5!uE5!s@$3f1O3S1w!uL+<f;f:Q1wO4f9f8!s/$O3!~o&!th71!t%,S1x!tn+!~w+5Q16O1!u+0SQ1VO1Q!~F%yQ!~A3Q!~</]!sh,!s]'^!sk-!}N,!}C+y!}C%Q!}>/Q!}9&Q!}4&Q1c!{F7Q!|n9Q!|i$!|N'!tG'S1zQ1lQ1mO4Q1nO7Q!|O&Q1qO8Q1rQ1u!{#%!zs%!zj%!zb-y!zbC=!xKE!xC5N!x7+=f<f;Q1NO4f:f9!s/$!zS%!zH%!z@S6Q1vO3S1{!zA:@!s-&?!s-&>!u<5!zA:7Q1wO3S1|!u1+@f?f>Q1|O4f=f<!s/$!zB@5Q1xO3S1}!z=57!z83TQ!#9i&~!z@%20!z@D7Q1~!z6'~!z1520!z1~!tB+!z%]20!z%CA!x3E!x':8Q1NO3S2!#5m+Af@f?Q21O4f>f=!s/$!z6_:Q1{O3S22!z6:D!s-&C!s-&B!uI5!u1:;Q1|O3S23!u1+DfCfBQ23O4fAf@!s/$!z6@9Q1}O3S24!z658!z63U!z6'25!z6&6!z6D8Q25!z6&25!z666!z6~!tB+!z6^6!z6CE!x3E!x':<Q21O3S27!x'+EfDfCQ27O4fBfA!s/$!z6_>Q22O3S28!z6:H!s-&G!s-&F!uI5!u1:?Q23O3S29!u1+HfGfFQ29O4fEfD!s/$!z6@=Q24O3S2:!z659!#5F5!#5I'2;O1S2<!z>&=!z>D9Q2<!z>'<!z>6=!z>~!tB+!z>^=!z>CI!x;E!x3:@Q27O3S2>!x3+IfHfGQ2>O4fFfE!s/$!z>_BQ28O3S2?!z>:L!s-&!s6'J!uI5!u1:CQ29O3S2@!u1+LfKfJQ2@O4fIfH!s/$!z>@AQ2:O3S2A!z>5:!z>3WO1S2B!z1&C!z1D:Q2B!z1'B!z16C!z1~!tB+!z1^C!z1CM!x-E!w~:DQ2>O3S2D!w~+MfLfKQ2DO4fJfI!s/$!z1_FQ2?O3S2E!z1:P!s-&O!s-&N!uI5!u1:GQ2@O3S2F!u1+PfOfNQ2FO4fMfL!s/$!z1@EQ2AO3S2G!z15;!#5I5!#<\+HO1S2I!z>&J!z>D;Q2I!z>'I!z>6J!z>~!tB+!z>^J!z>CQ!x;E!x3:HQ2DO3S2K!x3+QfPfOQ2KO4fNfM!s/$!z>_JQ2EO3S2L!z>:T!s-&S!s-&R!uI5!u1:KQ2FO3S2M!u1+TfSfRQ2MO4fQfP!s/$!z>@IQ2GO3S2N!z>5<!#Cq5!z>,OO1S2P!z>&Q!z>D<Q2P!z>'P!z>6Q!z>~!tB+!z>^Q!z>CU!x;E!x3:LQ2KO3S2R!x3+UfTfSQ2RO4fRfQ!s/$!z>_NQ2LO3S2S!z>:X!s-&W!s-&V!uI5!u1:OQ2MO3S2T!u1+XfWfVQ2TO4fUfT!s/$!z>@MQ2NO3S2U!z>5=!#5V4!#Co$VO1S2W!z9&X!z9D=Q2W!z9'W!z96X!z9~!tB+!z9^X!z9CY!x6E!x-:PQ2RO3S2Y!x-+YfXfWQ2YO4fVfU!s/$!z9_RQ2SO3S2Z!z9:\!s-&[!s-&Z!uI5!u1:SQ2TO3S2[!u1+\f[fZQ2[O4fYfX!s/$!z9@QQ2UO3S2\!z95>!#5Q4!z9%]O1S2^!z9&_!z9D>Q2^!z9'^!z96_!z9~!tB+!z9^_!z9C]!x6E!x-:TQ2!vc$`!x-+]f\f[Q2`O4fZfY!s/$!z9_VQ2ZO3S2a!z9:`!s-&_!s-&^!uI5!u1:WQ2[O3S2b!u1+`f_f^Q2bO4f]f\!s/$!z9@UQ2\O3S2c!z95?!z93XO1S2d!z1&e!z1D?Q2d!z1'd!z16e!z1~!tB+!z1^e!z1Ca!x-E!w~:XQ2`O3S2f!w~+af`f_Q2fO4f^f]!s/$!z1_ZQ2aO3S2g!z1:d!s-&c!s-&b!uI5!u1:[Q2bO3S2h!u1+dfcfbQ2hO4faf`!s/$!z1@YQ2cO3S2i!z15@!#Co5W!#Cl$j!z6&k!z6D@Q2j!z6'j!z66k!z6~!tB+!z6^k!z6Ce!x3E!x':\Q2fO3S2l!x'+efdfcQ2lO4fbfa!s/$!z6_^Q2gO3S2m!z6:h!s-&g!s-&f!uI5!u1:_Q2hO3S2n!u1+hfgffQ2nO4fefd!s/$!z6@]Q2iO3S2o!z65A!#Cg5H!z6%p!z6&q!z6DAQ2p!z6'p!z66q!z6~!tB+!z6^q!z6Ci!x3E!x':`Q2lO3S2r!x'+ifhfgQ2rO4fffe!s/$!z6_bQ2mO3S2s!z6:l!s-&k!s-&j!uI5!u1:cQ2nO3S2t!u1+lfkfjQ2tO4fifh!s/$!z6@aQ2oO3S2u!z65B!#Cd5!z6&v!z6&w!z6DBQ2v!z6'v!z66w!z6~!tB+!z6^w!z6Cm!x3E!x':dQ2rO3S2x!x'+mflfkQ2xO4fjfi!s/$!z6_fQ2sO3S2y!z6:p!s-&o!s-&n!uI5!u1:gQ2tO3S2z!u1+pfofnQ2zO4fmfl!s/$!z6@eQ2uO3S2{!z65C!#5F5O!z6%|!z6&}!z6DCQ2|!z6'|!z66}!z6~!tB+!z6^}!z6Cq!x3E!x':hQ2xO3S2~!x'+qfpfoQ2~O4fnfm!s/$!z6_jQ2yO3S30!z6:t!s-&s!s-&r!uI5!u1:kQ2zO3S3!$#U+tfsfrQ31O4fqfp!s/$!z6@iQ2{O3S32!z65D!#5F5!z6%33!z6%34!z6DDQ33!z6&33!z6534!z6~!tB+!z6]34!z6Cu!x3E!x':lQ2~O3S35!x'+uftfsQ35O4frfq!s/$!z6_nQ30O3S36!z6:x!s-&w!s-&v!uI5!u1:oQ31O3S3!$#U+xfwfvQ37O4fuft!s/$!z6@mQ32O3S38!z65E!#5F5!#gd$39!z6&:!z6DEQ39!z6'9!z66:!z6~!tB+!z6^:!z6Cy!x3E!x':pQ35O3S3;!x'+yfxfwQ3;O4fvfu!s/$!z6_rQ36O3S3<!z6:|!s-&{!s-&z!uI5!u1:sQ37O3S3=!u1+|f{fzQ3=O4fyfx!s/$!z6@qQ38O3S3>!z65F!#5F5!z6&?!z6&@!z6DFQ3?!z6'?!z66@!z6~!tB+!z6^@!z6C}!x3E!x':tQ3;O3S3A!x'+}f|f{Q3AO4fzfy!s/$!z6_vQ3<O3S3B!z69p+01A!s1,!$=3&~!uO5!u7:wQ3=O3S3C!u7'!sx$!sr$f~Q3CO4f}f|!s/$!zB@uQ3>O3S3D!zB5G!#5R5]!zB%E!zB&F!zBDGQ3E!zB'E!zB6F!zB~!tB+!zB^F!zBBp+01B!xBK!x::xQ3AO3S3G!x:/B!x?,Q3GO4f~f}!s/$!zT_zQ3BO3S3H!zT=E!s1,D!s1,C!ud;!uI:{Q3CO3S3I!uI/E!s{$!su%3IO4!u],!s5$!zf@yQ3DO3S3J!zf5H!#6&5!zf&K!zf&L!zfDHQ3K!zf'K!zf6L!zf~!tB+!zf^L!zfFF!xTQ!xI:|Q3GO3S3M!xI/F!xN,Q3M!xI%C!sn%3M!zra~Q3HO3!zo=I!s1,H!s1,G!um;!uL9p!|v%IO3S3N!uO/I!s~$!sx%3N!uO%!uc%!s5$!zr@}Q3J!u0-!ys$!t#+!sz%!tn-!#3/'!#:\&!#At&!#I4&!#PL&!#Wd&!#^|&!#f<&!#mT&!#tg&!#|&&!$'E&!$2e&!$:,&!tF'!$H`&!$Ox&!$W'&!$^o&2!vS5!s$AS3O!vG%!y#'OO4O2!x`6!vP3p!#3e+!#;I'!#Bg&!#J#&!#Q?&!#XW&!#_o&!#g/&!#nG&!#uZ&!#|u&!$+8&!$3X&!$:x&!$B3&!$IS&!$Pk&!$X'&!$_N&!$kQ&1f0!uxE!s$+!#4[35!s%a4!tQ$O2S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\O1S3]O1S3^O1S3_O1S3`O1S3aO1S3bO1S3cO1S3dO1S3e!}/-g00JRS3fQ!s%_1\Q!u4%gQ1!$`y+!s0~!s0~!s05YO3S3h!#9fB3eQ10Q3ff0!sb,!|/$2S3iQ!s%`gO1S3jO1S3kO1S3lO1S3mO1S3nO1S3oO1S3pO1S3qO1S3rO1S3sO1S3tO1S3uO1S3vO1S3wO1S3xO1S3yO1S3zO1S3{O1S3|O1S3}O1g00JoS3~!u]$!u`%0!za$\!xO$ig00KTS40Q3dQ3}Q!sO=Q40Q3cQ3|!sJCbQ3{!sJCaQ3z!sJC`Q3y!sJC_Q3x!sJC^Q3w!sJC]Q3v!sJC\Q3u!sJC[Q3t!sJCZQ3s!sJCYQ3r!sJCXQ3q!sJCWQ3p!sJCVQ3o!sJCUQ3n!sJCTQ3m!sJCSQ3l!sJCRQ3k!sJCQQ3j!sJCPQ3g!#DY&gO2O<!s$K!#E'3hg00L8!#7|%2O2S41!|g$L]S42Q1RQ1\Q41!~z$-!tY%!#EW0g00M9!s>$!#E_$f!s8$W!#8r%O4!#Eo`kg00N5g00N\!s6$!$Fw%2S43!#E{3!t-Ug00O?S44Q10Q!s+~!s+A3Q1zO!s'~!s'/!#IS7!$|z83O6O8!#Im<i294__x!${\$9!#I{+10Q!yM$f0O!$}&$0Q!#=5U!s%-f1!#<T~!#<T^!s0_YO3f3!#MC'!#MI&9!#MO=O!s1,N!s1,M!s1,L!s1,K!#K%>!#KQ,!#Ff~!#Ff_f4!#FN=!s$2S4!#mG'!vF$!v@$!v:%45!#Iz$L!v3%45O4O3Q1\!#5D%4O2O1f1f2O!{;%7i2:4cstr!s4$:!#P3-i2;1l!s1$;i2<1z!s1$<!%1b$n10112;0102012112<12;!sR'=3b1!|,%=!sTF>3b1!t@%>!sTF?3b17!s3$?!sTF@3b16!s3$@!sTFA3b1!#U2$A!sTFB3b14!s3$B!sTFC3b13!s3$C!sTFD3b1!#En$D!sTFE3b1!#4C$E!sTFF3b10!s3$F!sTFG2b!x9%G!sSFH2b!x8%H!sSFI2b!x7%I!sSFJ2b!x6%J!sSFK2b!x5%K!sSFL2b!x4%L!sSFM2b!x3%M!sSFN2b!x2%N!sSFO2b!x1%O!sSFP2b!x0%P!sS>f0O!sx%0i2Q2bs!s2$Qi2R2c!ug%Ri2S2c!uF%Si2T2c!t}%Ti2U2c!sb%Ui2V2c!t;%Vo").
Qed.

Lemma crcA_last : forall (q T2 T3 : Z) (blk : list byte) (L0 L1 L2 L3 L4 : word) (c0 c1 c2 c3 c4 : Z)
    (ra sp gp tp t0 t1 s1 a0 a2 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t4 : word) (F : bvmap 5 word) (fc : bv 32),
  length blk = 20%nat -> 0 < q -> q mod 4 = 0 -> q + 20 < 2^47 -> 0 <= T2 < 2^64 -> 0 <= T3 < 2^64 ->
  lane L0 c0 -> lane L1 c1 -> lane L2 c2 -> lane L3 c3 -> lane L4 c4 ->
  bytes_at asegs m q blk -> acc asegs m q 20 ->
  evt asegs (fun ms' => exists (t0' t1' a0' a2' a3' a4' a7' : word),
      ms' = MS (mkR ra sp gp tp t0' t1' (wz T2) L2 s1 a0' (wz (q + 20)) a2' a3' a4' (wz SHB) (wz CRCA_CTAB) a7'
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz T3) t4 L3
                    (wz (CM.braid_last [c0; c1; c2; c3; c4] (map (fun b : byte => bv_unsigned b) blk))))
               F (wz CRCA_LBX) fc None m (seg_rom asegs)
      /\ bv_unsigned a2' = (T2 + T3 * -20) mod 2^64)
    (MS (mkR ra sp gp tp t0 t1 (wz T2) L2 s1 a0 (wz q) a2 L1 L4 (wz SHB) (wz CRCA_CTAB) a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz T3) t4 L3 L0)
        F (wz CRCA_LB) fc None m (seg_rom asegs)).
Proof using AF HA MI ORc.
  intros until fc. intros LEN PQ Q4 QH RT2 RT3 HL0 HL1 HL2 HL3 HL4 BY ACC.
  rewrite (braid_last_halves c0 c1 c2 c3 c4 _ ltac:(rewrite length_map; exact LEN)).
  eapply evt_cut; [apply (crcA_last1 RT AF Σ m HA MI ORc q T2 T3 blk L0 L1 L2 L3 L4 c0 c1 c2 c3 c4); assumption |].
  intros ms1 (t0' & t1' & a0' & a3' & a7' & A & -> & RA & MA).
  apply (crcA_last2 RT AF Σ m HA MI ORc q T2 T3 A _ blk L2 L3 L4 c3 c4); assumption.
Qed.
End LAST.
