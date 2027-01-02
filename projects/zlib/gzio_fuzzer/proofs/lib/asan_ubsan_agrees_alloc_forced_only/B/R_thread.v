(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: copied from projects/simdjson/fuzz_dump/proofs/lib/B/R_thread.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
(* reloc_lits: moved to the unpatched link (gzio5a) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_small.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_R_thread () := KReplay.lz_vm "#$'6I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!uQ=Z00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8R_thread9tsd_cells!to25Logic3and!tJq3Lib4Step8rw!tG%!t+s6ImageA5bsegs!vUz@g_tsd_key_initedK!xM;4list02I!u[r5Cells4cell00K!t'~4C!}K@7Z_to_bv!}N>Z!}%/!v<81!{C{!wl+!v@~!#3W>1Z!uR|7pth_tsd!uP~!u2|Bg_p!s0%!wf$mainC56Stdlib6ZArith6BinInt1Z2le!sB>t!sB<3pow!#3`r3Mem7mem_inv!#5jsExec3evt!w:q7R_small9leaf_post!xBz3tpA!#7psMState2MS!t$s5Frame3mkRK!#=-B2!tJo6Common8PropExec7seg_romC!#<k68eq_ind_r!tP~c7v_auipc!|W<6shiftl!#8U@9bv_signedK!#CJC1!sqAD!#9H%_obligation_1!#@'72eq00!~_=ad!#=+2!s],!tRB;bv_un!uG%!#A3wF!t+'_!ud'add_r!tdA6!sM%!#EqH4sext!w{Econcat!yw~c7b!yw&!vfr8!vf$ast;sf_evt_stepK!v:@5Instr5instr02K!vfItree!sSQ1!#3ZC1!x2;?!s<2>!t,$!sE+:fetch_word!#Jn;4bool!#M?-!sF82!tPZ8is_ecall!tN=prod00I!wPM!tz>!sr$1!{XBDecodeC:d!s-$_any!z&|8sf_congTK!v]Y>machine_result01I!snY=!sn'state!#N`p!}w36v_addi!#5^wD!#5^6!x]A3Sem5alu64!~KHaluop!#FHp!v?38alu!vA$!#4+M8I!#M%@0!}VZ=ov_read_bytes!|g<3nat!#NU=!sE$1!#9_Iz!#9_C:bv_extract!#Z^?!#5mK6BvBase@le!u^%_to_wor!#=Bs!#L{$6c!t3$!#Jlv3zxb!s~wAzext!w:'!vB$!}ux@!#Zb&!z2%!#?/p!wG,7cell_atI!zn@0!tKy5csize!wkw2wa!#HD<of_n!#Bw~ec9b_addsext!#;u{<sf_load_goal!#5tM6!sRHmsize!#8%p!u40?sf_install!u<$I!#:6C4core00K!sOJ!#6`I9bvmap_se!wo}7sf_refl!t_I6bv_eqb!#=>D2w0!xdN5!sRG;branch_cond01C!~p<fst!sC=snd!#Sx76eq_sym!sB<ind!#P~<eq!#7qw4sx32!#9rwle4!s~w@s!#9r-le4!~'N3!#K}A1!yeN3!|<|!#I|&1!}F~f_btg!#`;zH!#eU&getspecific_spe!#[L<>pow_pos_nonneg!#Z-74True!#Z0=:pow!sf9!xU,:comparison!sp>7!sL%eI4!sG&9micromega:ZM!s1';!s\%!vU$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKin!#U1=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!~;?!uO$!smJ5!t_E7!w$<8B!uN&C!yQ@CZ!sT$Checker_sound!sXA=!sX0C!ye<4find!u8E3!sIE5!#:%<mul!#3@p!#m]&<sx32!s1%_A".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Notation mem := (word -> option byte).

Definition tpA : Z := 0x604d18.
Definition pth_tsd : Z := 0x604cc0.
Definition g_pthread_tsd_main : Z := 0x6260c0.
Definition g_tsd_key_inited : Z := 0xd15e0.
Definition g_tsd_key : Z := 0xd15e4.

Lemma pthread_getspecific_spec : forall ra sp gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (tsdp k v : Z),
  rw_cells bsegs m pth_tsd [C8 (Z_to_bv 64 tsdp)] ->
  rw_cells bsegs m (tsdp + 8 * k) [C8 (Z_to_bv 64 v)] ->
  (0 <= k < 2^32)%Z -> (0 <= tsdp)%Z -> (tsdp + 8 * k + 8 <= 2^64)%Z -> (0 <= v < 2^64)%Z ->
  mem_inv bsegs m ->
  evt bsegs (leaf_post ra sp gp (Z_to_bv 64 tpA) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc v m)
    (MS (mkR ra sp gp (Z_to_bv 64 tpA) t0 t1 t2 s0 s1 (Z_to_bv 64 k) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0xc37ec) fc None m (seg_rom bsegs)).
Proof.
  intros until v. intros TS TK HK HT HTK HV MI. unfold tpA, pth_tsd in *.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  do 5 zstep.
  replace (Z_to_bv 64 (tsdp + (k ≪ 32 mod 18446744073709551616) ≫ 29)) with (Z_to_bv 64 (tsdp + 8 * k)).
  2:{ f_equal. rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mod_small by lia.
      rewrite Z.shiftr_div_pow2 by lia. replace (k * 2 ^ 32)%Z with ((8 * k) * 2 ^ 29)%Z by lia.
      rewrite Z.div_mul by lia. reflexivity. }
  assert (HQ : (0 <= tsdp + 8 * k)%Z) by lia. clear HK. set (q := (tsdp + 8 * k)%Z) in *. clearbody q.
  do 2 zstep.
  finish.
Qed.

Definition tsd_cells (TCX : Z) (m : mem) : Prop :=
  rw_cells bsegs m g_tsd_key_inited [C1 (Z_to_bv 8 1)]
  /\ rw_cells bsegs m g_tsd_key [C4 (Z_to_bv 64 0)]
  /\ rw_cells bsegs m pth_tsd [C8 (Z_to_bv 64 g_pthread_tsd_main)]
  /\ rw_cells bsegs m g_pthread_tsd_main [C8 (Z_to_bv 64 TCX)].

Lemma asan_tsd_get_spec : forall ra sp gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (TCX : Z),
  tsd_cells TCX m -> (0 <= TCX < 2^64)%Z ->
  mem_inv bsegs m ->
  evt bsegs (leaf_post ra sp gp (Z_to_bv 64 tpA) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc TCX m)
    (MS (mkR ra sp gp (Z_to_bv 64 tpA) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x5aa78) fc None m (seg_rom bsegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_R_thread ()) [] "#$ryp%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15!s2%6O1S17O1S18O1S19Q!s%yg002;Q!tn$2gS1:!te$!t]&;O1S1<Q19O2Q10Q11Q!td%=O1S1>!sc%3LS1?!sD'5O1S1@O1S1AO1pB1!uy$Bg003nS1Cg004Lf0f1O2g005mS1Dg006HS1Eg007fS1Ff2g009CS1Gg00:kS1Hg00;KS1Ig00<hg00>ES1JQ1@g00>kS1K!t{%2S1LO1S1Mg00?IS1NQ1IO1O3S1OO4Q1DQ1EQ!t+&?iS1PQ1HQ!sz$AJQ1JQ18g00BgS1QO2S1RO1S1SQ!sk-T!sk3CES1U!sk+DdS1V!sn+FAS1WO2O1!sh/XO4!se'Q1W!s`%Q!s['f1!sU1O4O2O2Q!v=$GkS1YQ1Qf2!vT$HGS1Z!tQ$HcS1[Q1K!ww/\!s6$!yK$]O2S1^O!s\%I@S1_Q1Ff4!s5$J\S1`Q1Fg00L5S1afUfTfS!u7+MUO2S1bfOfNfEfDfCfBfAf@f?f>f=f<f7f6f4f5ODg00O0S1cg00PJS1d!sn'bfRfQfP!sg$MfLfKfJfIfHfGfF!sw8;f:f9f8OOf7!tS%!uM'!s%%:!s%-!s8+!s+5!zl$eO1S1fO1S1gO1!s$'S1h!s3/i!s1,jO2S1kf6g00QdQ19O1S1lf5g00RFS1mQ1FO1O7O3!{2%!s+%f0!x8&4Q1GQ!yw15Q1PQ!yE15Q1UQ!xn-5!xn64!xn:!sY&6!s|56!s|26!s|65!s|5!sg$!ye$6O2Q1Zf6Q!y;%Q!y6%8O2Q!y1$Q1afYfXfWQ1bfSfR!x-8;f:f8f9ODQ1cQ1d!sW,V!xx%!xuQOOf;Q1kf:Q1lf9Q!wDC8!v359!v329!v368!v3:!sW$:!sg2:!sg69!sg3!vr,:!vr%:!vr1<!vr/]f\f[Q1bfWfV!v38?f>f<f=!vr+!sW+Z!v}%!vzQOOf?Q1kf>Q1lf=!vrD<!uv2=!uv6<!uv==!uv%=!uv1?O2g00SjS1n!#9%$THQ1kg00Ulg00VLS1oQ11!~9'!}|$p!}T%qg00W4S1rQ1q!~q$!~e/!s/%!#5O%s!~1,tO1S1ug00WWS1v!s`$uO2O3S1wO2!#3_,!sc,xO1S1yO1S1zO2S1{O2!tv%XJS1|Q19f0!#4DQ:!sM1!t-$}!tp,~!s1+20!s1'!s$,S21O2S22O3i201bpB0120S23Q!v]$!#7K'XdS24Q1{Q1j!w2$23g00YAS25Q19Q2!wE$|!s1%Q22O3e!u:&!s[$g00Y[S26!uK$kO2!#8u%ZEQ1jQ1{O2O6g00\1S27!sI%g00\VS28Q1=!tM%]A!s1$q!x$$yO1S29Q1wQ1JQ29Q1QO2O5O3O3S2:g00]iQ1kQ1wO2O6!td':Q22Q19eO3g00_MS2;!|0&af`f_Q1bf[fZ!{I8CfBf@fAODQ1d!sT,^!|8%!|5QOOfCQ1kfBQ1lfA!|,'Q1r!uS$!z/52!xY42Q1t!x&/<!x=5=Q1vQ1=Q2=!zE$2>g00a2!t3$<!t3$pO1S2?!sL$!s7$!sk$2O3!vP$S2@!sK$4O1S2AQ1cg00a^S2B!vd$!s+?g00bK!#:r$2Cg00c8S2DQ19fDO2Q2CO4Q!s5%TO2S2E!s8/\O2S2F!sr'C!s<&L!s]&S2G!sP+_O2S2H!tJ1!sV'P!sV+I!s8&XO2S2J!sN3H!sN+KO4S2L!t'+aO2S2M!uU7!sa'R!sa+N!s8&ZO2S2O!sN3J!sN+PO4S2Q!s=&^O2S2R!t%9N!sY+S!s8&VO2S2T!sN3F!sN+UO4S2VO4O4Q1l!wa=!s_'S!s_+W!s8&[O2!sK3K!sK+XO4S2Y!s=%Q1bO2S2Z!t#9O!sZ+[!s8&WO2S2\!sN3G!sN+]O4S2^!w>+`O2S2_!u2?Q!sa+`!t`&22O2S2a!sO3I!sO+b!t,+]O2S2c!t#9M!sV+d!s8&UO2S2e!sN3E!sN+fO4!s$%fC!#7L3:Q!#Cr+O2S2g!~G2O7Q25Q1?Q1>O1S2h!t'$>Q2>O2S2i!#6@$2hg00cZS2jQ1FQ1kO2Q2iO3dQ25g00d\S2kg00e<S2lO2S2m!sZ$!s9$\S2nQ2>O1Q2l!sW%Q1?g00f\S2og00g<S2pQ1CO2S2qO1S2rQ2DQ2qg00ghS2sQ!sD$Q2@Q2AO4O2S2t!ta&rg00hHS2u!t,&tO3dg00i9S2vQ!#O<&j[S2wg00kcS2xQ1c!zP=!s+%fQ2e!~c&cQ2dO4Q!xr,!xT&fYO2S2yQ2bO4S2z!x@+!zL${!sS'YQ2HQ2^O4O4S2|!{rC!#4#$S2}Q2FQ2GO4S2~Q2ZQ2LO4S30Q!~_3!~G'0O2S31Q2PO4Q2RQ!}/%O4fDQ2gfCQ1lfB!#@},2i211tpB0121!#9r$f0O5Q!#?x&ljS32Q22Q1oQ29Q1r!s+$K!#8?6g!#8'/33O1S34Q1vQ29Q34O2O3S35O2S36O2!wR$!#?$<!#?-7!s+%~!#9=2O1S37!s1,8O2S39O3!#>\%3:!#>\-Q24Q21Q36O2O2Q3:!z8$9Q39!#>R'3!s4$!#>R-!#>J$2!sW$6!#>M%nMS3;!sp+6g0107g010_S3<Q22Q28!vE$8Q3!#>&$3=g011K!sA$9!s;%!#>,&3=Q39!#>,$Q!#>$'bfaf`Q1bf\f[!#=>7DfCfAfBOD!xk'!yd-!y19a!y#H!#=w3!xR/!#=w42!s>933!wc/>!wv5?!s95@!#>J%3@!y@%Ag0130Q3<!#>M%!#>E-!sf$2O3!sA7>!sA&35O4S3BQ2A!~@-!vDDD!x}'S3C!vO7!zj<!uz+!#SV%S3DO1S3EO1S3F!u^+2S3G!}94Q25Q!#6`'3AO2S3H!#6`&Q!#6[$2gO2Q3HO3dQ!#6F&Q2nQ3A!#6A-!#5|&Q!#5w'!uu$O4O2S3I!#5w&Q2u!s^%3I!s^$!#5m%Q2wQ!#5cGUQ2T!#5c%RQ2SO4S3J!vh$Q!#5K'cO2S3K!sW'~Q2_!#4b%!s'$M!#5NB!#6j$S3N!#6m&S3OQ2ZQ2zO4S3PQ!#6N+!s+%WQ31Q2XO4!#6\+O4fEQ3GfDQ1lfC!#5D-!#5?%!}+$!#5?+Q32!}<$!#5:-Q!#4i%1Q!zO%QO2S3R!#4i+?!#Do$3SQ1?g013\S3TQ1AO1S3UQ3Sg014<S3VQ1FfCf0g015AS3Wg015`S3XO1!vM'g016?S3YQ1@Q18g016jS3Z!s1%7SS3[Q1@g0181S3\f0O1O4O3S3]O2S3^Q1li221xi232bsn10112200021112300!{7&!#4z%6!t1$LO2O2S3_O2S3`!#5~+a!#5~238Q3R!#5~$!sB%?Q3UO1S3bQ2DQ3Ug0191S3cQ1MO1O2Q3bQ1|Q!v,$Q!ux$f0Q!tp$!te63`O3i241o!tL$4!#9d&1:NQ1LO1S3d!w+&3SQ31Q!tv,Q25!s:$`!{5%3!#EX%Q3dO2!sM$eQ!vh'Q!vc$Q!v^$Q3\Q1HQ1AQ1LQ1N!wm$O3!vj%g01;f!tE$O6Q!wv%BQ39Q3WQ!wm%g01=LS3e!s@&8Q1OQ3XQ1M!sI'Q39f=!#Af&IO1!tb$IQ1MO2S3f!#9Q%!sA%g01?2S3g!sj%O2Q3fO3eQ25g01@PS3h!tE+!uV%!s6+g01@oS3i!w4%!sY$!vQ%BKS3j!wv%g01CbS3k!sg&O1S3l!#:w/lO3eO<O6!#:{2!#5G$m!x^+;!xk+6Q!#RF$39!#:r,Q!#:r$ng01DBS3o!sD$9!s>%6!w]%g01EhS3p!vR&n!vI,UQ3]!x:$3S3qO5S3r!w~&!x\&rQ3`Q3S!#;U/cfbfaQ1bf]f\!#Qo7EfDfBfC!#;U'!#3k-!#388C!#381S3s!#3;8!#;X9!#8A-!#Rc7pO1S3t!#;+2uO!#;?3v!#;?&v!#3n$wg01GNS3xg01H:Q2l!#Rn,eO1S3y!#;4,u!#;4$S3z!#;R22?!#;M$QO5S3{!#;M0!s+-!#7c%!s8%!#;G&1A!#39-f0O2!#67%0!}U&|O2S3}Q2PO4O4Q3KQ3L!#OB$!vd&!#K54!#;K+S3~O2S40!#7C3S41!#;Q0wO2S42!#;Q13GO2Q42!#;Q3w!#;QA{!#;Q&43!#;Q/wO1Q43O3dg01HfS44!z2$!tb%fC!zy0qQ3!#Z@$wQ2og01JOS45Q1BO2S46Q2sQ!s4$g01K8S47g01KaS48!wq$9Q3zf0!#;=<!s+%]Q2\!#<J%HQ2[O4S49!z{$Y!#<J'dO2S4:!x''O!x'$zO4S4;!#ScD!#=N$S4<!#=Q'4=Q2Z!#=Q$!#=G+!s+%}!|2$G!#L[%L!|2$4>O4O5fF!~s'G!y='AO2S4?O3fEQ1lO5fDO4!yH&2!#??%41O2S4@f0g01LQS4AQ4@O1O;!#<n+40Q!#cu%}O1S4BQ1rQ4BQ1zQ1v!s/%!{P$4CO2S4D!#<v'2o!s/$9O2S4EQ2s!s4%Q3_Q2k!#5x$N2S4F!t~$_g01N_S4GO3f0!u;&40Q4?O3S4Hn010!s#$20001O4!ss,!{5,!#vP$4I!t'%Q!s~%4IQ1RO3S4J!#DN9:Q3D!~U02S4K!sR7:Q3EO1S4L!sP/M!tg00S4NO4S4O!#;Y'!#=N2~Q4D!#h3$!v?$!v47!u/&3_!u/$f0Q!t33O4Q!t0-25Q4EQ4O!|G%!s1$!sE$!#M<340O2!tL'3;!tY+6!w2,28!x:$8Q4CO3O3S4PQ3o!wK$B!s9%6!u&C|Q4GO3Q4PQ!wy0101O4S4Q!tj$E!#95/dfcfb!#d8&!#d$6FfEfCfD!#Md+!s+-!}8&!s8%WQ3}Q2XO4O4Q4:Q!}''4>O4fFQ40!{f$fD!#92D!#Ms1!sA/fO1!s$?S4R!#9#%4R!{w%Sg01ODg01P0!#8S%!#8q'3y!#M=,!#FP$!s/$!s<$4!~k$T!#8i;!up2!#8i$4IO2S4U!u{>N!u{2!#LO14SO2S4V!#7|1!yO%V!#7|24S!#7|@!u4$!#7|$W!#7|-!s^$4W!#LO%4E!yg$!#LOIKQ2J!#7'%_Q2I!#5q/}!#I%'PbQ!z]$f0O3O2Q2G!v,$!#7J$eO2S4X!vd'=!vd$QO!#d+E!#8K$S4Y!#8N+ZQ2Z!#8N$!#8D'!s+%3NQ3C!#\|%!#8R$O4O4fGg01Q?!tj,fFQ1lfE!#Lq5!|9$f0O5g01Q\Q2kQ4JQ2lQ25Q1C!#5C+Q1|!s6-!~F'!xt$[O3S4\dQ4\g01R8S4]!sP/1C!x6%g01RTS4^f0!sc&1RO2S4_O2!xH$i251z!ta$5!tI'Q!tD,QQ4_O3S4`dQ4`Q!t/&Q!t&+Q4^!t>'f0!sw&!sr'mQ4_f0O6i261HpB2126Q4[f0O6!s3&!sh+4[Q!t]+e!s='J!s5%O4!zL'lQ4JO3Q4]!s4&2k!#zZ+ffefdQ1bf`f_!#pn7HfGfEfFODS4a!zBFbQ2y!zB&MQ2`!xl/3NQ4U!xf$!z-+fO2S4b!z-'Z!zn$Y!#=G$c!z1C!{Q1S4d!z-$~O4S4eQ!{'+!t%&<!z1$SO4!{9,O4S4ffH!#7I$f0Q4K!#9B3fGQ1lfF!#|Q0!#:X,!#T&42A!#T&%2A!#59$gO2S4h!#:q'!#Ps,!#Np%Ff0Q3W!s%-X!#6-+i!vG'Q!#wL&!#P%,=Q!#S\,4jO2S4k!#Qj8!~X'S1Q1RO1S4lO2S4m!#SH'4n!#SH54hO2O2Q!sB%!#S@&Q3cQ1S!#S;;!tO;!t:+!#S6%Q4lQ!#S+-!tZ,!#S+%4m!#S+'4m!sE$e!uy;g01TJ!uN$!#Rs'Ub!s6%!#Rs&!#IL7!#eO+4oO2S4pQ!w5$!#S3$EQ4oQ1TQ3XQ1SQ4iQ4pf<!#S-5SO2S4q!#S-/Q3g!s`%O2Q4q!#RN%3hQ4i!#Rw'4iQ3i!vf%!#Rm&Q!#Rh$4oQ!#Rc-4r!#Rc'4pQ4r!#Rc33m!wn'!#RX$!s3$!#RX64g!#@B$sQ!#RS'!s9$!#RS%Q!#RN$EQ4s!tl$UQ4j!#RI%4tO5S4u!wK&!wZ&uQ4m!#RI/4aQ!|[$4M!|B2!#Q;B!#em4:!s>45!wq,vO!#?;3w!s95x!#?N&x!};%yQ3xg01WGg01X3S4z!#eU5!sn$!sT${!sD7v!#es%4gO5S4|!#?a/!#4Z-!#4&74m!#4&5}fH!zV6!#Gg+S4~O2S5!#434S5!#P|04yO2S5!#P|24MO2Q5!#P|34y!#?~A|!#?~&5!#P|/!s^$53O3dQ!#Pw0F!yJ&4t!~4&2wQ!#Pb,Q47Q!#PX'4{!#PXDPQ2O!#8$%{Q2NO4!vn,4<Q4U!vh$!#97'g!#|M'4dQ4:Q2~!v{$5!#@?C!#:C12ZQ3OO4S55Q!#:-'!s~&YQ3CQ2[!#B+%Y!x,%O5fI!#J9&MQ4?O3fH!#PO$G!#PO351O2S56f0Q4AQ56O1O;!|D-}fHQ!xS4Q!$-+5!{u+!|S8!|A2!#Zw4!#5L$!#Zu1!s$;S57!s958!|d&58!|6$59g01XS!#Hq3KQ!sc$!#I4&1!tC$S5:Q1!#u~9!$5G4S5;Q1vQ5:Q5;!t:%<O2S5=!}+&!|I:!ut0!vU>yO1S5!#r93!tR5?O2S5@!}54!}2059O2S5A!}2250O2Q5A!}2359!}2A!uW$!}2%B!}2/!s^$5B!#[0$Y?!|s&!#J1-!{V/!{%84m!{%4fIf0!zs$fG!#|C071y!z~$7!{G&50Q28Q5:!s2$<O3O3Q5@g01ZaQ4~Q5?!wn$!#;d$CQ5?O2O5O!#>#&1R!s+$!#ED&gfffeQ1bfaf`!$767IfHfFfG!$@x$!uRJ31!uR6Q5@!uS5!#?K%g01\B!#Fx$!#ew$f`f_Q4I!$8zPQ1WQ1QfEf9f8g01^2S5CQ!$N+%6O1S5DO2Q1Z!|$$\O2S5E!$AH$Q!s?/[Q1\!s7$S5FO2S5G!$S#%5H!s/%!sY&!sg%Ig01^ZS5Jg01_6S5K!sc%f1!uO$000i282Ha!u[$8Q5IQ5J!tA'FO2!$Cc'!sC$!ty%]O2S5LQ!ti+1]!ti,^!sY'S5M!s/'N!s|&!tI%1]!tI,!tC%S5O!tF0!sk,!tF%S5Pf1!#mJ$_Zg01`@!uT'O2Q5EeS5QO1S5RQ5Mf4Q!s3%SQ5HQ1Ng01`aS5TO1Q3TQ5TO1g01aMS5UQ1C!s3%kS5V!s3'bIS5Wg01bmS5X!s;'cXS5Yg01d7S5ZQ5Zg01dWS5[g01e7S5\Q!sQ&Q5YQ!sG$Q!sB%[S5]Q1Cg01fFS5^!#OQ&S5_g01fiS5`Q5_O4g01gPS5aO7S5bQ!su9Q!sp$Q!s`$h0S5cg01hWS5d!s<$!t%%!x[$eQ1=O3O4Q5aO7O7g01i:!sw,[O2S5fg01i\f0f2Q25Q2kQ4z!#3=%kg01jNf0f2O2Q4z!#3@$k:!u/%f1O3O4S5gi294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;!$IJ'!us&hQ5GO2S5if0i2<7__arith!sR$<i2=7__sat15!s7$=i2>!s7&3!s7$>i2?!s7&2!s7$?!s='@!s=&4!s7$@!se%Q5ieQ5LQ5NQ5OQ5PQ!y:$Q1NQ!y$/Q!x{&Q!xv&!wJCQ5`!w:'!$%N7!#<[7!s;/:Q!#9?D!s$%S5jO2S5k!x?&Q5fQ5g!w?%!w3%!w&'!}f%jO2f0!vi%!v6%!vB/!wL'WO2!v3sg01kYS5l!v>$!s+%kg01l<!z]-K!$`b$5mO2S5nQ5_!#8a$nO3!vn$!{0%eQ18!z}+!ud?24Q24Q5jg01l_Q5m!ys&oO2Q5mO2Q1^!v%C!sh%1WQ!s[1ef7f6OZQ4lg01m<!vu$!#7G'!x3%s!w`%pO1S5qO2!#5^+!s4$!#7I/qO2S5rO2S5s!#5c&t!#7I%!#5i-5q!#5i2!#7-0r!#7-2!x+45SQ5t!x2EW!x29!#3}CQ5c!wi-1Q5p!$T_%!#3m$!wp=DQ5hQ5s!wS2=!wY5!s+$!}m&O2O6OBOBi2A3sfE!s;$AQ4J!#]b+OB!s;%!s-;!#>z+`f_f^!$XC&!#=$6BfAf?f@!$Xt'!sW+!$OkUfCOOfBQ1kfAQ1lf@!#?'-ei2B2MI!xM$Bi2C2HT!s2$Ci2D2T!xe%Di2E2TS!s2$Ef1f0O2n20!#\K$1012!#\T%!sF$6i2F1K!s1$F!sQ+1!sQ;G2K!tI%G!sREH3TCX!s3$Hi2I1m!s1$Ii2J2fc!s2$Ji2K1F!s1$Ki2L2t6!s2$Li2M2t5!s2$Mi2N2t4!s2$Ni2O2t!#A|$Oi2P3s11!s3$Pi2Q3s1!tG%Qi2R2s9!s2$Ri2S2s8!s2$Si2T2s7!s2$Ti2U2s!t<%Ui2V2s!t<%Vi2W2s!t<%Wi2X2s!t<%Xi2Y2s!#Mn$Yi2Z2a!sn%Zi2[2a!sn%[i2\2a!sn%\i2]2a!sn%]i2^2a!sn%^i2_2a!sn%_i2`2a!u7%`i2a2a!u6%ai2b2s!s>%bi2c2s!s>%ci2d2t!sb%di2e2t!sJ%ei2f2t!sJ%fi2g2gp!s2$gi2h2s!s2%hi2i2r!#By$io").
Qed.

Definition thread_cells (TCX T : Z) (m : mem) : Prop :=
  tsd_cells TCX m /\ rw_cells bsegs m (TCX + 0x98) [C8 (Z_to_bv 64 T)].

Definition frame_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (v : Z) (W : list (Z * Z)) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 v) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch W m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp).

Lemma get_current_thread_spec : forall ra sp gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (TCX T lo : Z),
  thread_cells TCX T m -> (0 < TCX)%Z -> (TCX + 0xa0 <= 2^64)%Z -> (0 <= T < 2^64)%Z ->
  stk bsegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 16)%Z ->
  (TCX + 0xa0 <= lo \/ bv_unsigned sp <= TCX + 0x98)%Z ->
  (0x627000 <= lo)%Z ->
  mem_inv bsegs m ->
  evt bsegs (frame_post ra sp gp (Z_to_bv 64 tpA) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc T
               [(bv_unsigned sp - 16, bv_unsigned sp)]%Z lo m)
    (MS (mkR ra sp gp (Z_to_bv 64 tpA) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x61f2c) fc None m (seg_rom bsegs)).
Proof.
  intros until lo. intros [TS TT] HT0 HT1 HT ST LO SEP ILO MI.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (LO0 : (0 <= lo)%Z) by (destruct ST as [? _]; assumption).
  destruct TS as (KI & K & TS & T0).
  unfold g_tsd_key_inited, g_tsd_key, pth_tsd, g_pthread_tsd_main in *.
  carve_frame 16%nat ST.
  do 3 zstep.
  call asan_tsd_get_spec.
  1:{ unfold tsd_cells, g_tsd_key_inited, g_tsd_key, pth_tsd, g_pthread_tsd_main.
      split; [exact KI|split; [exact K|split; [exact TS|exact T0]]]. }
  1:{ lia. }
  1:{ assumption. }
  zstep.
  assert (C1 : bv_eqb (Z_to_bv 64 TCX) (Z_to_bv 64 0) = false).
  { unfold bv_eqb. rewrite !unsigned_lit by lia. apply Z.eqb_neq. lia. }
  rewrite C1; cbv iota.
  do 4 zstep.
  release_frame FR ST (bv_unsigned sp). finish.
Qed.
