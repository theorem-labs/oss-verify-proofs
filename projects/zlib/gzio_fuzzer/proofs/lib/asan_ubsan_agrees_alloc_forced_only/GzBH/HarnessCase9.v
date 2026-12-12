(* SPDX-License-Identifier: MIT *)
                                                  
(* reloc_lits: moved to the unpatched link (gzA2gzB-a2) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit R_cache_defs R_isPoisoned.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAW Require Import GzCreditA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBW Require Import GzWriteContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessB HarnessProP HarnessDefsP HarnessKitB HarnessKitEB HarnessWalkS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_HarnessCase9 () := KReplay.lz_vm "#$_II47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes4list00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!t?G1!t?<6option00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4GzBH<HarnessWalkS6hframe!t3o3Lib3Mem7mem_inv!t&s6ImageA5bsegsC56Stdlib6ZArith6BinInt1Z2le!yK>Z01!s`<3add!sa@2!sa=pow!x@25Logic3and00!t{>t!wHw8bytes_atK!{=A2C!}8@7Z_to_bv!slB1!u9o1A6Shadow4shad!t$x5sh_okC!wu78eq_ind_r!xX=div!xX82eq!#4]-!s@2!z4=6shift!t?=?!sF%_div_pow!zB=>pow_pos_nonneg!ts84True!zN>:pow!sf9!xc,:comparison!sp>7!sL%eI4!sG&9micromega:ZM!s1';!s\%!xH$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#8}<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sou!vG?bool!|?4!sF31!t@A=!t@0C!y7<4findK!#7F;1K!|:=1!#7Fr5Cells8cells_wfI!t,x4cell00K!t'~4!v7y;!v7%bytes!t0s4Step8ro_!t2$!#;B@=!#;B%_small!yq69SatDivModCZ_div!#65%!s,&!#4y?2!#4[E8!sJF5!~zE2!~zI5!}><!#Ee&2!t:E7!#8[;4of_N!w6A:bv_modulu!w_B;bv_unsigned!#<w8or!#:6=6!t3$o!v5I1!xfCmod!xfD!w|33!vE=land!vc>ne!#Fu<9land_!sI@=mod_pos_bound!|ks8StepFast;sf_evt_stepI!#MM9?!s<2>Riscv!sE+=machine_state!#Lyp3Lib6MState2MS!#4ssFrame3mkR!#Dp<sub!#OB{DefsP4JT_P!t1o6Common8PropExec7seg_romK!#ToC1!~'AD!#6d&obligation_1K!#Sr?5Instr5instr05!sRG;branch_co!#>&$!#TxF4tree02!sSO1!#6BC1!#VDH6bv_eqbC!|JY:fetch_word!#B;A2!t0Z8is_ecall!#Cc<prod00I!x7M!#D7=!sr$!vYCDecodeC:d!s-$_any!#56{8sf_cong!y`<!v]B>!#53&result!uQC3Sem2w0!|VA6bv_add!yvI4sext!v=|<sf_!}#&pc!#Sk76eq_sym!sB<i!#;K=3eqb!#DEsExec3evt!#61~6!wg$i!x5A9bv_!#@h$!#\v?3!#G?wD!#B4&_!#7;&!yhD3Sem5alu64!#7ZGaluop!#Mhp!w,38alu!w/$!#9;M8!#31~_congT!{R89False!{U$!tOr7ZBridgeBinr64!#GU'_lit!t9{6zr_lit!#JDD!#F}<6eqb_eqK!#UI?!#[x/!#LLD5Psatz06!sOK4!u7>3Pol!#YcE!sp&2!#:p;3nat!sEC1!u|N1!#P{?3!#M;75!z:$!#H$p!#5I5srli!~yN7!#:_Iz!#:_q!#3L7!u2L!#3L$9!t_~c5!#73$!#8EvF!#8E6_r!#J]~7!#7K%!v|N:!#F&Y=ov_read!#\?%!#W%Cextract!#<m=N!#C7<!tZ36BvBase@le!tM%_to_wor!x6t3Mem3sxb!#Us<add_assoc!tIs!#`C$6c!#`>w3MemAsext!w]'!ve$!{lx@!#aL&!yD%at!vGy7cell_atI!#8K?0!tKy5csiz!#~0w2wa!#=l<of_n!vnu!w|$=wa_of!#4g&!#wx;trans!#5#~9b_add!#Mm~t<sf_load_goal!#67M6!sRHmsiz!#oRu!u4+?sf_install!u<$I!#JuC4core00K!sOJ!#YQI9bvmap_se!wo}7sf_refl!#]0S2C!#XQ;negb!{D85proj2!#ht'4Bool!s'$>negb_f!#K#$ff!#9hwzxb!#8@wz!#8@3!#6+;snd!sC=fs!xT}:sf!#3]$MR!}CN3!z4~f_btgt!#x@~1!y\xle8!s~w8load_u64!#>myw!#>m0!w>~!#i[H!#7i%4!yx|;sf_pair_eq1!t3~!t3+2!x#tExec8evt_done!#625=negb_tru!#61$!#6n63not!$4a<eqb_n!#Wg7!#xR27!uSs!#u$%<!#[1z!#cU6nd!#U2N:!t]~!#a,%!t_J!#<d/4!#qJLlt!#|J<3lt!#N=<6ltb_!$C0p1B<R_isPoisoned<!xd,64!#_jD6!u>=opp!tv~9sxb!$/x%!t3n!$Kd4<byte_call_!#>Cp!t90Case95C9_RA!t2~se9@ZA_GZSETPARAMS!#}sp!v\=se_st!|`T!#f_<9ltb_spec0!#R^;7reflect!$18=3le!#ENs!#i<&=!~E%_zero!#^Bp!#7K,A!#7K-_wrap!#3@=eb_le!sFAg!#:1=div_mo!#vN=mul!#hX;!$Hx-!#<}s9LiaTuning9zify_done!#ikM3!#kNJ5!sOK7!#66D5!}-|DefsP:loopP_exit!t7~!t7,join".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

(** gzsetparams' entry and the return address of the harness's call. *)
Definition ZA_GZSETPARAMS_P : Z := 0x9b1a0.
Definition C9_RA : Z := 0x8701c.

(** One input byte's inline check and load facts, at [a] (its byte [e], its shadow byte [bsh]). *)
Ltac c9_byte_facts a e bsh BY SHB0 SR DR EB BB :=
  unfold shad, SHB in SHB0;
  assert (SR : ro_cells bsegs _ (a / 8 + 2147450880) [C1 bsh])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact SHB0]);
  assert (DR : ro_cells bsegs _ a [C1 (Z_to_bv 8 e)])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact BY]);
  clear SHB0 BY;
  assert (EB : bv_unsigned (Z_to_bv 8 e) = e) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia);
  assert (BB : bv_unsigned bsh < 8) by (lazymatch goal with SHOK : sh_ok bsh _ |- _ => destruct SHOK as [?H|?H]; lia end).

(** No byte left: `beqz s3` to `li a2,2; li a1,1`, the handle from the frame's cell at sp1 + 72, the call (the
    states and the frame are HarnessWalkS's [byte_case_st], [byte_call_st] and [hframe]). *)
Lemma c9_walk_0 : forall (sp1 usp f dp k b : Z) (hd w8 : word) (j0 j16 j1 : list byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f hd w8 j0 j16 j1 -> mem_inv bsegs m -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt bsegs
    (eq (byte_call_st C9_RA ZA_GZSETPARAMS_P sp1 usp f dp k 1 b [] [] hd (wz 1) gp tp t0 t1 t2 (wz 2) a4 a5 a6 a7 s6v
           s10v s11v t3 t4 t5 t6 F fc m))
    (byte_case_st 0x86af4 sp1 usp f dp k b [] ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros HF MI S0 SH. unfold hframe in HF.
  unfold byte_case_st, byte_call_st, case_st, entry_st, ZA_GZSETPARAMS_P, C9_RA.
  change (zlen (@nil Z)) with 0.
  zstep. if_true. zstep. zstep. zstep. lstep. zstep. apply evt_done. reflexivity.
Qed.

(** One byte [e], the last: its UBSan pointer check (walked, not taken) and inline shadow check, the byte into a1,
    `li a2,2`, then `bne s5,a2` not taken (the input left with the operation byte is 2), `li s3,0`, the call. *)
Lemma c9_walk_1 : forall (sp1 usp f dp k b e : Z) (bsh : byte) (hd w8 : word) (j0 j16 j1 : list byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f hd w8 j0 j16 j1 -> mem_inv bsegs m -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  0 <= e < 256 -> 0 < dp -> dp + 2 <= 2 ^ 47 ->
  bytes_at bsegs m (dp + 1) [Z_to_bv 8 e] -> bytes_at bsegs m (shad (dp + 1)) [bsh] -> sh_ok bsh (dp + 1) ->
  evt bsegs
    (eq (byte_call_st C9_RA ZA_GZSETPARAMS_P sp1 usp f dp k 2 b [e] [] hd (wz e) gp tp t0 t1 t2 (wz 2) a4 a5 a6 a7 s6v
           s10v s11v t3 t4 t5 t6 F fc m))
    (byte_case_st 0x86af4 sp1 usp f dp k b [e] ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 F fc
       m).
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessCase9 ()) [] "#-MKp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3g0000S10Q!s%4g000NS11g0011S12g001OS13Q!s%$g0024S14O1O1S15O1S16O1S17O1S18Q11Q12Q!sS'Q!sB%9O1S1:O1S1;O1S1<O1S1=Q1=g002YS1>Q18O1S1?Q!s%&=!s%\g0039Q!u&$3eS1@!tR$!tz&AO1S1BQ1=O2!tu'!tb$CO1S1D!sc%4JS1E!t]$pB1!v?$Fg004lf0fSfQfKfJfIfHfGO8g006Qg007mS1Gf1O2g009JS1Hg009fS1IfUO2Q!s5$:DS1JfVg00:aS1K!v<-@!v?$!s$+2g00;?S1LQ!sL&!u0&M!s6$@!s%'!u?$NO1S1OO1S1PO1S1QO2S1R!sh%\S1SQ1HQ1IfQ!s8$<7S1TfQQ!tJ,!wN$UO1S1VO1S1WO2O2Q1TQ!u,+Q1JfVQ1MO2Q!s}&<SS1XQ1Gf7Q1JfW!ss$4!u'&>0S1YQ18g00>PS1ZQ17fT!s@$?6S1[!xN&\O3O4Q!sk%8g00?VQ1JfX!sp,O1Q!sm$fTQ!sS%g00A0fUQ1JfY!sM-2g00BKS1]!zl%BiS1^Q1JfZ!sJ,S1_Q1LQ!vY,!vi&`O2S1aO2!s`%CFS1bQ10f0Q!sh%[!sh,!s0$!z}$cO2S1dO3i201zpB012!sb$`S1e!|@$^Q1_Q!sL%f!tj$D:S1g!s;$!t=$hg00DZ!s6%g00ECS1i!th$!w{$j!w>%!w2$S1k!x#%!sB$!s?'RO2!zL'l!s/'m!sN'!s\$ng00EkS1og00FGS1p!t,%f1O3pB0000i212Ha!u2$1S1qQ1nQ1o!si'!t-+pB1!sF$rf1Q1eg00Fkg00GQ!t7'O2Q1keS1sO1S1tQ1lQ1[g00H2S1uO1Q1>Q1uO1g00H^S1vQ10!s3$I<S1w!s3+ZS1xg00J>S1y!s;'JiS1zg00KHS1{Q1{g00KhS1|g00LHS1}!ws%M3S1~!w7$IO2S!wJ$MVS21Q!s<&`O2!yH$N=S22O7g00N]Q!t3&Q1|O2S23g00O?f0f2!uV%P1S24g00PQS25O2S26Q1bQ!s9$Q1f0f2O2Q25O3dg00Q]!tJ%f1O3O4S27i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4!w4'`O2f0i257__arith!sD$5i267__sat18!s7$6i27!s7&7!s7$!s+%6S28O3O!tu$10Q1hQ1fO3g00R<S29Q1S!xE$oO2S2:!|x&;Q1JQ1dQ!#4#/!s%G@!s%O!|m%2;O1S2<O1S2=O1S2>!#5/$S2?!s/'@!#5C&S2A!#5P,!s$8S2BO2S2C!~s&W!~s&Q29!u\%g00RWS2DQ2DO4S2Ef2O4Q1Sg00S3S2FQ1Yg00TRS2Gg00UoS2HfWO1Q1[Q2GO1O3S2IO1!vD+2Cg00WLS2JQ2IO1O4O2eg00XnS2K!sH'Q2IO4S2LeQ2LQ29Q!w'+<Q1Jf\!#4,,2M!u+%Q!#5c$YO2S2N!u7+Ef4!ty$Q!tt$Q2GQ2HQ2N!tk1O!tk+<Q2MQ2JQ2O!tf&Q!ta%!s>%OO4S2PeQ2Pg00ZLQ17fZg00[8S2QQ1Jf]!te/RQ1c!#8/%IQ2R!s1+1cO2S2!#9,%!#5c%_!s_/T!sI$!#30,000Q!#4v%!sx$kQ2S!#4`&L!s='S2U!#4k'2V!s\'!#4'$!#4S$c!#4S+!#4M$!#4J/!se,!#4J$Q1jQ1mQ1qQ1rQ1tQ1lf4Q1sO1Q2V!{w$[Q!#491[iS2WQ10f!u<$XQ!#49+\GS2Y!#3#+zQ1{!s%$|g00\kS2Z!sB7Q1x!s=9}Q10Q20Q21g00]OS2[!t^$4O2S2\O4Q22O7S2]!sfB\g00^2S2^!#5'&WO2!sc&O7g00^YS2_Q1{O1Q!tn:!t1EQ2^g00_;S2`!t1$!t7%MO2S2aQ17!z`%!t?$O8Q23Q!#4%%2!#5+$!#4{$i284__x1!wy$8!sg$!#?Y&0O2S2bQ1Tf!u5&2!sB,!wJ$cQ1Tf1!xI$!xK08f0fbf@O2!#5h&9!#5W$20!s7$9!#5W$!#5c-i2:!#5z%!sC%:!sO%i2;!s`&1!s7$;!tO,ZO2S2dQ1TfZ!zd%g00_^Q17!#?>$O2e!}L$!sH%g00`<!sB+eO3!#6t$g00`eS2eQ17!~<&ZO2O2fZO3g00aOS2f!#7E%!sJ$!tB%gQ1IO3!tW$!|4'2g!#=y$2g!|9&h!s6$g00aiS2iQ1Jf^!#?u-cO2!sZ$!s\&!t&$[O2S2j!sf&kf4!tG'j!t=%!~_%`!}~/l!sS&!#?#&2lO2Q!~W2b!sW/n!~W6S2o!}@5!}66Q!}#,Q!|z9!{vFbIS2pQ20!|S+qQ!{j'!{PE!{E'!uj$r!si+s!{A=!{9-!#DI&!x$$Tf1!sm&t!zs1!wQ&aO2f5!z{'!zj5!z_%i2<1H!t0$<f!u+$!x~/jO2Q2k!xM&iQ!#6q%S2u!sA$O2Q2mQ!w?1g00c0S2vQ1Jfc!w{/w!sa&x!xT'w!xT/!ys%e!sW/y!xT8zf2Q1sO1S2{Q1lp-0p-0!xUY!#4\:Z!#7#9caS2|!sB7f3O6S2}Q2sO7Q!sI:4O6O7!y;+!x[Ei2=4__p!#4|$=i2>4__p2!s4$>!uk-SQ1Sf1!#50%!v}$~O2!#DR$!y%0!s+$=!s+$>f0!x<&1Jff!w7-3!si%!yR&bO2S31!#Ih'!s1$31f6O4!ye-:!ye5!s+$9!yf,n20110!s#$2!s/$!s'$Q2hQ1]!{y$!yl%!#Ln$!{F+2iQ!~u'32O3!#LP$Q!#LK$2uO2g00dES33Q2Tg00dcQ1`!#O^%eA!sv$`Q2Q!zm'!yy'T!#3]4a!uv/4!z/6Q2!#F{$:!#Fa,!tE$Q1KQ2;O1S35O2Q2uO3g00ed!u,%!{}5Q2xQ2zQ!zs$!zj4!#K_%!zo+!#=gC^Q!#3?'!y];!#A-&cO2f0!wyG!#8Y%!v;$3!#7x%3!#82$!vw$fKS36Q1GQ1bg00h0S37g00i7S38g00jQS39Q1ZQ1<!#IM,!#HZ'!#ID@9O1O1S3:O1S3!vq$<!#HD13=O1S3>!s8+2S3?!t;%g00kkS3@f!#Jl7!#I|'3AO1S3BO1S3C!sz'DO2O2S3EfVfUfTfSfR!sy%f!z4$F!s3&dO2S3Gf\!s5&^O2!u\'MO2S3H!s4&2BO2S3IfNfMfLfK!sJ'IO2S3J!s4'JQ1gfbQ1`O2!sW$O2S3!sQ&f`O2S3LQ3HfJ!uP+lHO2S3M!se+fa!#RR'!sZ$aO2S3N!#[E$fFfEfDOOfC!wL4!v,/3!wX4@!s>15O1S3OO1S3PO1S3QO1S3RO1!s$=S3SO2S3TfBQ2_Q1!wp$UfAg00mkS3VQ1GO1O7O2Q39fWQ!w503FQ3GfQfPfOQ!vZ5!}O,WQ3KQ!v;'!v-+34O2S3XQ!uxF!uW/!uf/!s+'3:!u@%Y!s,%Z!uT/[!s3/\O2S3]fBQ3UfAQ!uT&g00oOS3^Q1C!tB$!w#;!tZ/3!s87!|7;!z{$_!tP%`!s,%a!s,%b!tk/cO1!s$AS3dg0102S3eQ1CQ3dO2O3S3fg010eS3gg011QS3hQ3^Q1B!v^&!x{%iO1S3jQ3e!s?&!t;$2O3!sQ'I!sA-b!sA-2Q1@Q!}4%kO1S3l!zV1@Q!uG%!tn'mQ3eQ3lQ3m!ti%nO4S3o!sZ$!zW$pQ38g012CS3qQ1=Q!s+@g0130!zP&rg013]S3sQ1=fDO2Q3rO4Q!s5%!~#$t!s8/RO2S3u!sr'r!s<%Q3M!s^&S3v!sQ+VO2S3w!tK1!sW+K!t71PO2S3x!sL2fH!s|+yO4!sR+WO2S3z!uQ7!s^'!t''S3{!t>'GO2S3|!tU4N!sP+}!t-+TO2S3~!u-:HO2S40!sZ%41!s<'IO2S42!tU3F!t''43O4!u7%U!w^=!s\'L!s\+!t_&Q3FO2S45!tZ4X!sP&!u0+UO2S46!u0:L!w81OO2S47!tK3G!tK+8!s~,Q3EO2!u%>Q3W!s]+9!so&QO2S4:!t,3I!sN+;!tW+SO2S4<!v&9J!sV+=!s8&NO2S4>!sN3E!sN+?!w0%O4fCQ24!{Q%4?S4@Q1<Q3WQ3JO3S4A!#5^6!#5[93YO1S4B!#3>94CO2S4D!#9P6@Q3[O1S4E!sS,!x7$Gn0!#C}&0000S4H!#641O7Q1eQ1EQ1DO1S4I!u[$DQ3fO2S4JO2Q1bQ4Ig014lS4KQ1GQ3]O2Q4JO3dQ1eQ24g015nS4LO2S4M!#dT&16NS4NQ3fO1Q4L!sR&1Eg017NS4Og017nS4PQ10O2S4QO1S4RQ3sQ4Qg018ZS4SQ!sD$Q3oQ3pO4O2S4T!t\&Rg019:S4U!t,&TO3dg019kS4V!wK%;MS4WQ37Q38!{j=!s+$4?Q4>!zi%4<Q!#3W$z!z79!#>|-c!#>|-!{R'4:Q4;!|0-XO2S4X!t=14!ss/feO2S4YO2S4Z!t<8fbO2S4[!z/+\O4Q!}&+41Q42Q!|J%!~ME!#6W$S4]Q!#4H4!#Ar%n!uA+O4Q!#6K+}Q3xQ!#5k-!#>7&@feQ!#CE$!}h249Q3uQ4=O4Q!#52+{Q47Q!#4K&O4fDf0fCQ3UfB!zI,O2i2?1ypB012?!|a%Q!|\'g01<US4^O3g01=:S4_!s>$]g01=_S4`Q3l!s7$nO3O3Q!sD'!tz'pO2S4aO3!{u-101Q4Hg01>JS4bQ4AQ3\Q4CQ4FQ3pQ3lQ3n!#LY%4CO2!s1'FO2O9O4g01@0S4cQ24Q4AQ4L!sF&!#Ae'!#kN&!s6%Q2e!u<%O2S4dO3S4edQ4eg01@LS4f!sP/!#N=$!|R$@hS4g!#VE%<Q3JO2S4hO2!|_$!#NJ/1I!t?,IQ4hO3S4idS4jQ4iQ!t,&I!t$+Q4g!t<'f0!su14MQ4hf0O!#KY$<Q4d!s3-!sc+4dQ!tV+e!s='A!s5%O4!s7'LQ4AO3Q4f!s4&!uI$AES4k!#L,$!}V'9Q!#Jd&Q3@ff!yi&S4lfXfW!#E}$Q4Y!{w&fO2S4mf^!#E^$Q3IfPfOfNfMQ!#IV1d!#IV/4nQ4[Q3HfLQ!#I?-c!#I?&3F!#}X+fFOOfEQ3TfDQ3UfC!z]/S4o!#3ZE3Q47!#;E%~!#3Z$!~e2!}0+4n!#;o'!|?%!#3C'!~t$p!s~1]!s\'mO2S4q!ss,45!~<&r!}p/!#3#$!}p%O4S4s!#3&A!#5_%S4tQ!#4>9Q2wO2S4u!#3,,!#6'&4\!#5V+S4v!tx'lO2S4!#Bv049Q4<Q3{!#4z/4Q3xQ48O4S4x!t~'yfE!~b%f0Q4DQ!#:j2!we53i2@1b!{1$@Q1]!#8Z$B^S4zQ4^g01DAS4{Q12Q3BO1S4|Q3^Q4|Q1KQ2@O1S4}Q3eQ4|Q4}O2O3S4~O2S50O2!uv$b!tW%!u~$g01DiS51!#M1&5!#Xk&@S53!tH%!zK-IQ50!y|$53!}f$=Q52!}f&=Q52Q52!|U$!sV'4h!sV&g01EGS54!sh+6g01G1S55g01GYS56Q4^Q4`!u:$<Q4~O3O3S57g01HES58!sD$|!s>%6!t='7Q52Q1=eO3Q!#VF$4oQ!w0$4G!vo2Q!#Ma8!#M[4!#MF:!s%$!#w~+O1S59!#@b35:!s95;Q!#M0$5;!wN$5<g01IjS5=Q56!#M'+3_O1S5>!#L`+!sq$!#L{8!tG$2O3Q4~O4S5?Q3p!}~,!|#/4vQ!zm5!{2%52O2S5@!zx+!zg+5AfE!#Cj5!#Bj,5BO2S5C!zp4Q1eQ!#BQ'5<O2S5D!#BQ&Q!#BL$4GO2Q5DO3dQ!#B<&Q4NQ5<!#B7-!#Ar&Q!#Am'!uY$O4O2S5E!#Am&Q4U!s^%5E!#Ah$JVS5F!zj$=Q!#AfJ8Q3x!#@}%6!#52%p!#3O2!#Af4e!#Af7!~d%!#5I'ZO2S5G!t=1t!#AE/gO2S5HO2S5I!t<-|!#4;4!#AQ$;!wg'J!#5PB!#7U$S5KQ!#6U-!u>1!#]r%!~P$O2S5L!#5\+!#8,'4r!#7o+S5M!#Af2g!#Af'S5N!u_1!#L:&0O2S5OQ4!#Bb/4]Q4:Q3yO4S5P!uK%fFQ5CfEQ3UfD!#Aw0A1tpB012A!~K%f0O5!~I,!zj$!zH4Q!#Y+A@!s24!s%2!#Zl61@Q3i!~71Q!s3/!#]e?!sI%S!~g'S!~g%TQ3gQ!#Xg-3CO1S5U!~G-R!~b0!~}0Q!sA,!#XO/!#NJ33BO1S5V!t^5W!#Xf%5W!t^%XO4S5Y!#3S%!vy$!#F2-4uQ5!sM$Z!~|4!vx;@Q3<O1S5[O!v0:\O2S5]!sv7!wX4!#^~&S5^O1S5_O1S5`O1S5a!su,bO2S5c!#P215d!#4WATO2S5e!#4W15CO2Q5e!#4W3T!#4WAY!#4W'f!#4W/TO1Q5f!su$VQ!#4O4!~2/5MQ!|]55@!|S+!|B,f0!|A6!#K5/5Z!#JZ%5CQ!#Js'5X!#Js,5CQ!#Jh55dQ4bQ5ZQ5BQ5\Q5b!#Jc%5X!#Hr%5\!#Jc'5b!#Jc$Q5Z!tD$eQ24f0!ut%24!yT&5L!yT$f0O3!sK$!sA-!#3V%0O2S5g!sL,!#H#@j!#H#&5hf\f[fZfYfX!#6V%iO2S5i!s3&jO2S5jfbQ3G!#H1%TfSfRfQ!#H12h!#H1/5kQ4mQ3HfP!#H1/g!#H1&5H!#Hw$fLfKfJOOfIQ3TfHQ3UfG!#H1/5l!#9}E=Q4<!#9<%XQ!#a>,!|-$m!#8-2!#=W%k!#H;'wQ4t!#9p,]O2S5n!t<7rQ4:!#8j%o!sm'!v?$!#;;'rQ5I!sH&qO4Q!#:_'!#9z%!#RM%S5r!#TPBu!sl&s!t6'!w\$t!u<3!vx/!#kb'5uO2S5vO!#`21[O2S5!#dD34q!t8&xQ46Q4]!tn%y!tE'hO2S5!#XR0!|]%5K!#>+8!#>N$S5{Q3~Q3{O4S5|!ul'}fI!#I:%1Q5]Q!#3r2!xn53i2B1KpB112Bf1!{]62yO!#GY$S5~Q25O3g01L8!{cBi!{c'60!{a'fW!{V&hO2S61Q5ifaQ3F!{Y&!{W$fP!{Y3g!{Y062Q4YQ3HfO!{Y0f!{Y'4m!{W,fIOOfHQ3TfGQ3UfF!{Y/!{VF;!y6'Q3z!{V%5!#id96!#B>+!xK'Q!{x25{Q5tQ5x!x=/!#P;%{O!#\<=!{i+61O2S63!tI35g!z?,!#CO13rQ4Z!u7&~!{|&!ss'0!#\,45@!}W$!#B7+5KQ4<!#B7%O4O4fHQ5]!vi53!#Y},@!s%~!s%V!$ElD!s$eS64!#[O'64!#[~%5!zi$5O3S66dQ66!$'x%65!#[W/!sR%!{&+h!#3c,67O2S68O2S69f0!$L#%!#[w$f1Q64f0!#Pm$!so/5vO2Q!t\$25!#[K$10Q69!tA/f0!sG,!st&0Q67g01LWS6:!s1%NBS6;Q67Q2QQ67!$+v-67!$+v4j!u+/<!$-7$6=!$E12!$9U-i!$Tw&;O1S6>O2S6?Q!$S2'6>O2!$EP/!sH%@!$EP'6A!s/'B!$ES/6>!$ES2S6C!$EV/!sk,!$Rz%6DQ!$6m$m!u;/E!ui0E!$6j4o!sT/F!$/a7{Q6Af5!$6m$6G!$<>wg01OaS6HQ!$;d%aO3Q21Q!$D6$2aQ12Q1PO1O3S6I!$/X'!$6D&Y!$G5X^Q!$F}+6JQ!$F<A!$H+DQ!u5+!$=p%!vv,KO3S6L!u/'!sq@6L!th$!uo+<O3S6M!$Fw,!$9%BS6N!tL$HQ1Jf0!$^g+!$_'%1O!$Ft+Q1Jf2!tv/O!sM%6O!yu$!xv1!$98$S6Pf0fqfJfKO3!$3V,;!$3\@!sJ%i2C!$F}%!u-%CO2O2!~Z/67!~R-1!$:z'!~O'1f0O2S6Q!sF&bQ10f2f!y+$R!|V'S!s>&1f0O3S6T!sd,2f!uZ$U!sd$S6!$OZ&6V!sX&3f2O3!s;%g01PD!t=%f1n20!#?Z&12!s-%0i2D1m!w6$Di2E1n!s1$E!u%&6S!vJ$D!s+$Ef0Q6<Q64f1!u&'!s6%!$G''k!wH/W!}f0WO2S6X!#4T/!~0&!#4B=!~d%n!s|/Y!s|0Y!~d5p!sT/Z!~d:1l!$?V&YQ1ug01Pdg01QP!}v%R9!s-&!uY$!#cb'g01SCS6[!sC%SlS6\Q6\g01TKS6]!#9k$^O2O3Q!sJ$Q6\Q!s=$2O3g01TjO2!#3q&O3!$SC+1UVS6_!tZ$!$;{$f1Q2XO4!$IJ_!}v&!$R}$@!v,+`Q6KO3Q2p!~6&64!$RX'!#42_!t=%6`!#5D'!#51n6`!sr4}O8!#3DD!s+$=!xV'!#rp$Jf!#tF-!zx$!#3d$1!#3d32O2f4!#3<1!$ET1f0g01V4S6afqf6fJfKO5!#3O,!#3I@B!s+$<!s2-!s8&!#T4%B!~M&5~Q4LO3!#l3'VQQ5!#?A$2!$45$6bQ3^Q6bQ1`Q3e!s/%O2O3S6!{a$Q!#kx2Q1gQ5u!$jU$6dO2S6e!#ky&!#AF%3!vQ+!#Mz'gf!$f{%2Q!sU+!#vq$!sI,!s^$!sJ$S6f!$HE%<Q5gO2S6gQ6:Q30Q6;Q30Q2QQ!$Hj&!$B}%0!#@P1!#@o%S6h!~}>6?Q6BQ6CQ!#>o$!#3x&!#3m-2i!#3m92{Q6AQ!#>B$6NQ6Pf0fofHfI!#8ZT!s+$!#8O,!v1/6g!vU+fO3eQ55g01X4S6iQ5gg01X`S6j!wz$<Q6cO3S6kO3S6lg01YKQ5gQ!x3$!s}'6lQ6f!#nq/5lQ5}fIQ5c!#PN1!#nqQ!#n}32!$F0%S6m!#H%4n!s95o!#b~%6o!z:%pg01[0Q6i!#b]5!sf$!#bx,!#c;,!t<$2O3Q6cO4S6q!#n\/!#V7-5yQ!#TH4!#M\%eO2!#TP'!#T-&fI!w['!#cs,!#a6+O2S6r!#T13!#`z/6pO2S6sO!#`z1!z0$s!#`z26p!#`z@!uP$O4O2S6tO!#`z,!s^$6tO3dQ!#nNR3!#Vs$r!#R%%vO4Q!#Zg2!#nN6i!#Tv0!#zo&Q3z!vb$!#Y7'^O2S6v!sv0!#Z>'!#V<$kO2S6wO2S6!$>P,63!#Xa$6y!#TW-!#[X%]!#Xj%6z!#nTB!#]x$S6{Q!#\]-!x^&8!#Sr,!#U5&5q!#]q+S6|!uo03@fk!#XT'}O2S6!$>u049Q5OQ5{!#Tj-5oQ46Q44O4S70!yi&JQ6rfIQ3UfH!#ds3AQ55Q6iQ5vQ6kO3Q6ef0O5!#6_%1^Q5u!#57$71Q10!#ZQ86}f]!#b~&Q5jQ6wfc!#Y\$Q3I!$K9+JQ6uQ5HQ3HfQ!#Ys/h!#Ys&61!$+I&fLfKOOfJQ3T!u/6S7!#Yv,!wZ/6|Q!vA5!xi/0O2S73O2S74!vV+!vEB!#9:'!#:v%[!$QG%Q71O2S75Q3I!#:[7JQ6h!$QS$76O2S7!sp'@S78!$#V27!$34'IO2S79!x`$7:Q!sP9!{h%7;!sE$eQ1=Q7;O!$$'&7;Q7;O3eQ7:g01]>Q2B!tx$O6!sk,!t:%75O2Q!t:%Q54Q71!s3%6Q55Q56Q!uP%3S7<g01^j!s6&!#82+7<Q7;!#82/72!wYVQ6hO2S7=O2!wWH!#8}<@!#8}6!#pm0!s++3k!#8a,7>!#8t37?!s95@!#9/%7@O2O3S7Ag01`N!$$m+!#9/-!sf$!#u%8!t<$!$%$,K!t[$S7B!sI&7BO2O3O4S7C!#9J/!vrJ77!vg9!#9J2!#9M$`O1S7D!u\+2S7E!{g4!#9R/7AO2S7F!#9R16rO2Q7F!#9R27A!#9R@!uX$O4O2S7G!#9R-!s^$7G!#9RV4!$$r$r!#5h%vO4S7HQ!#8]1!#9U7j!#9U/7!$Jh'7JQ4X!vp$!#9X'_O2S7K!sy06{!#3m/lO2S7LO2S7M!tB,5!$Bn%7N!#8N-!#9X%!#8N$7OO4S7P!#n5B!#<+$S7QQ6x!uJ;fi!#Pn,7RO!$Cn,!#<\'6y!#<++S7S!#9r2l!#9r&7TO2S7!tb1!#9r%o!#;t-5sQ3wQ4]O4S7V!z9&KQ7EfJQ3UfI!#9r856Q7=Q3IO3Q77!#9r'=Q4zQ77Q4{Q!$7[+I!$7S%1I!}9%WO2S7X!#6|+E!$Vq$7Y!s1$?Q7Yg01a:S7ZQ1GfIf!#RI+!#i?&4`Q17!$8+$b?S7[!s1&hS7\Q17g01cFS7]f0O1O4S7^O3S7!xl$`Q3Ui2F1xi2G2bsn10112F!$k0$12G00!t-%g01dFS7afe!wM%b!#8R+c!#8$36Q7X!wm$7cg01e^S7d!#99$!$sz%b!|B$6!sR&!uz%!$Cp&JQ1^Q7!%'V$S7e!#9n%!sB%bQ!v/-Q!v&%JQ73!v'-!uF$!u;;Q7aff!u6%g!#;T/EQ1?O1S7h!sN$?g01fAS7iQ2H!uf$1O2Q7h!tN2f0!t;<7gO3i2H1o!t1$H!v>&!v[%!xP&7YQ5OQ!tU+@Q1e!uJ$b!#3E$!s1$Q7bO3e!xH+Q!xC$Q!x>$Q7]!%2]%e!%0L$1O4O3g01g^!u$$6!v<&!#HQ&7fO2S7j!vG,g01iDS7k!sK%7f!%0~'!tr%!%0}'7lQ6]!s='!sd&Q7jf=Q!$T#$2GO1Q3s!sb,O2S7m!#=Z%!sE%g01jjS7nQ!sr$O2Q7mO3eQ1eg01lHS7o!#ZU+S7p!ut$!s9+g01lgS7q!wP,3eQ4c!zO%nCS7r!y[$fg01oZS7s!sn+t!tu$g020:S7uQ7fQ7tg021]S7v!z<$f!s:%!#qi%7fO2!s~$0Q7tQ7f!s2&1JQ7eQ1JQ2BQ!t'+O2!sJ$dQ!z\$!s>+!$P'$6!s-$<O!{C%f!{C$!$KL-!#@G17O2!|:'54!|G+6!$'s%77!$AW+7WO3S7wO3S7xg022;S7y!sG$|!sA$!#@[$7Yg023aS7zQ1GfHQ7x!wz+1?Q7_!z&$GS7{O5S7|!{{,d!vS%}!$M$%7YQ7|Q7}Q7Y!#AJ+!#GQ17Tf^!#GS&Q6wQ7Lfd!$&b$Q3I!$kf&Q3JQ7IQ61Q3HfR!#GQ/i!#GQ%S7~Q5i!$l/$!#GV$OOfKQ3T!#6i5!#7C%!#9M-7SQ!#7u4!uN&jO2!#7}'!#7l>!$97<!#BP33aO1S80!#B$%81!#B;382!#B;%82O2O3S83g025GS84g0263S85Q25!#B'5!sq$!sW$!#Bd35>O2O3Q7WO5S87!#B%/!v$D7b!ux7!#Ay2@Q!#Aq+S88O2S89!wE4S8:!#Aw/83O2S8;!#Aw17EO2Q8;!#Aw283!#Aw@!uN$O4O2S8<!#Aw-!s^$8<O3dg026_S8=Q1!#V+'fI!|6'jQ7wO!#8U'Q7{!#6k,4WQ4Og028HS8>Q1FO2S8?Q4SQ!s4$g0291S8@g029ZS8A!wU$=Q86f0!#@A6!v|/]Q3w!#C#%w!#C#$8BQ!#B+1!#C#7k!$D~5S8CQ4p!ws$!#B|'`O2S8D!sv07Q!#B|/m!|P$8E!t<,5p!#AR3!#Bv$!#AR%8FO4S8G!#USB!#EP$S8HQ!#C~-!uA/6<!#Bg-!#En'7N!#E;+S8I!#Bg2m!$Dr+8J!vm19!vH36=!vA,5s!#E@-6{Q3zQ4tO4S8!uM$O4O5fL!x|'EQ4aO3fKQ3UO5fJO4!#C'%F!#HJ%8:O2S8Lf0g02:JS8MQ8LO1O;!#@V/!%-@$eO2S8NO2S8O!ts$!#V31!vZ4!xp/8CQ5I!x@0Q3?O2S8PQ8F!$-d:!w8>!$#I$M!yK-!w?30!#IT&!vz2!su23JO2S8Q!xQ&R!z+&!ua$S!w0+!vw'fLQ3T!vj$fJ!#W`/8T!uy,!yg/8IQ!xI55O!t#789!t#5!#AF&!#9k2!uE4!#L|-7JQ4q!us+PQ7O!v~;!#K077~!#Jq840!#_w&!#6X1!vS+dO2S8U!#6b6!#:_e8O!#:_5S8VfKQ!#7F3!$LsN3!sG4!s8/VO1S8W!#8Y$X!#8b&Y!#;/2!s$3S8Z!#;?&Z!#:f$[Q3gg02;kS8\!#;76YO!$X>:!tL$!$LZ8!#<i+]O1S8^!$LA%8^!tB%_O4S8`!#;i%!vG$!$u0%2<]S8a!$<y%8OQ3JO3O1S8b!#;R33!v_73Q!$LC+S8!%%Z%S8d!s:,!|L$f!st7!#WF$_O1S8gO1S8h!s[,iO2S8j!$L/18k!yO4!#<f0[O2S8l!#<f189O2Q8l!#<f3[!#<fA`!#<f'm!#<f/[O1Q8m!$L/;!~OD!#4g-!#6I$fO2S8nO2S8o!#7w,!~l'S8pfLf0!#3o5!~n$!$LO&!x2/4^O3O1!#8C%89!$L_+8_!$L_,89!$L_68kQ4bQ8bQ88Q8eQ8i!$L_%8_!#J/%8eO!$L_&!wm%qO9O4Q!%L2'8N!%L$48NO2Q1T!sB$!#xW%TQ2i!#R+&!sF$O2!#9;%!#6=$8pfL!uQ4o!z]&Q8fQ!y53!#6/5f?!tb'n!tb&!%_y%!#i]6!#5g3!s+/5KQ4X!#@a%n!#@a%!#5z%faO2S8s!s[1!#@k6m!#@k7tQ5tQ6!#7F'!tO6r!#B+&S8u!#@r/oO2S8vO2S8!$Db'rQ7M!sR&xO4!#<`+!#@x%o!yg%yO!$yNCz!sl&z!t@0!zc${O2S8!$yc91Jfl!#<x3!#C013rQ6!$Jz%8}Q40!{X$O!$y{3o!#AG,!#d70!#9Z'gO2S90Q7Q!#>,-8HQ4pQ5{O4S91!#9k%NQ3TfMQ3UfL!#=@/9!$Hr98rQ!x@+8tQ5w!wh'!tF%bO2S93Q8yO4S9!#@=:zQ!vCA!#`G'95O2S96!vN68}Q5G!v=&S97Q8!#g7374!ut+!uc-!|E273!|E?!v54!$y''cQ24!sl,3J!#8j&98Q4LQ!$y|:8aQ4gf0f0O2!#6`%!sv%S99g02=;S9:!sP/!sb$IO2S9;!sU&S9!$z2&9;!$8c$9=!$%_%9=Q9<!$8Z&2=VS9>Q!s^$26O4!${%0!t1/4hQ4h!t]+!$zy&!u=$!$zy198!$zy0!#3+Q{Q4!#K+$!zM$vO4S9?Q93!sQ1!~z7n!~z79@Q5p!xN$!~z5!}O2p!|6$9A!t2,8E!sk&B!yh/!~f&!yh&C!~fD!#5K%S9DQ!#3k-!{42m!~Q5!|L+xQ40!|L0!~@,p!~@,9E!uT1!~@'hO2S9FQ8H!#4{-8u!{}$oO4S9G!{[&OQ3TfNQ3UfM!~@1H!w}9!w^/9@Q5m!w-'!tF%cO2S9IQ!v@=!v/>6EO2S9J!v'9!#3Q+!ui249Q8Q!u_+!uN%S9KO4S9LfOQ!${w&!}x6S9M!up5!$5[-=Q4zQ9!#_$$!tu$!#gT6M!#jX56j!#e6&^O3S9NO2S9O!#gl>!#@d,!s2$7fjO2S9P!xR%QO2S9R!#j='9S!#j=295!#a%&9SQ7d!#5|+!#j<-95!sQ&!#j</6!$Cl$!uP7N!#i~0!u8SkO2S9T!u8%UO2S9V!#j?-!#j7&Q7iQ2HQ9PO1S9W!#j6;!tK:S9XQ!s~+!#j4%g02>8S9Y!sz&Z!x$,5O!sS,!#j=&9R!#j='!u?%9ZO2Q9RO3e!x5-!#jE5Q9P!#jF/2?PS9[!tC$!#jJ'MQ9J!#m`-k!s;%6E!#j:%9W!#j6,9\Q6]Q9W!#\b'9Jf@!#j249WO2S9]!#j-/Q7nQ!se$O2Q9]O3eQ!#il2Q7qQ!v}$!#ic&Q!#i^$6E!#hT+S9^!tD$Q7uQ6EQ9^Q!#iO$6E!s5&!#F;$6E!#iO'9^Q6E!#iO'fmQ1J!z8+!s}-_O2!st$d!$Tz+!#iZ>6E!#iZA96!#iZ/!{d'!#iZ&96Q7wO3S9`Q7yQ96!#iG2Q!#iB$LQ9`!#iB-9N!#iB%9aO5S9b!{?<i!#6z$O2S9c!#iU+9bQ9c!#iU/9HQ9LfOQ8j!#3m1!#gDB!#SZ9!%[&&O1S9!#P6+9eO1!s$1S9f!#S?%9fO2O3S9gQ84Q85Q4L!$&8+1NO1S9h!#S&+!so$!sU$i!$=&25U!#gV+9j!#gV/!#8j=!v^&8!va/f0O2!#N?%@S9k!}Z&lO2!#9=&!#93,9KO4fO!xk'!#Ta-!#RO'O2S9m!#7k3S9n!#R>/9gO2S9o!#R>2jO2Q9oO3dS9p!#RA/9g!#RA&S9q!#RD8!u|$O4O2S9r!#RD-!sa$9r!sa$sQ!#h&0M!z^'J!#h&09aQ9lQ!#Rp$!#gn,Q8@Q!#gd'9i!#gdC5oQ5G!#A{$7K!#A{%tQ9I!sQ1!#A{6o!#A{7uQ5nQ8H!#<x$!#=a09D!sl/fq!{s%!$+w'rQ8!%,Z$S9w!#=]-!#A{$!#=]$S9x!#A{D!#DB$S9yQ!#C$-!#>r/Y!#At,S9z!z?-B!#@'2!#Aw+q!#Aw,{!tD0!#?4%u!#Jl/zQ5wQ5sO4S9|O4S9}O4S9~O4O5fP!#Uj&jQ4aO3S:0fO!#gK$N!#gK39nO2S:1f0Q8MQ:1!#gF,4zQ4^!$'U0M!$'U&M!}J$:2O2S:3O2S:4!uA$bQ4O!s/$=O2S:5Q4S!s4%f0Q9UO4!s6+Q3H!s7$S:6!#?#':7!#?#21IQ:3!v-$:8Q:7Q1eQ!sz-!sj$QO4S:9!{R%:5Q:9Q:9!%<V2!sj':Q!%<T$!u#%;!$;='!%<M-:!uM$<O3S:=Q!%<K'!s<%>!#7Q$!tQ/:=!tQ$!tF$5!#y96!yW4!{c/9uQ6x!{3+PQ!z;=!z&>!$\t$!#yY$:?!#E}+!z1/4!#S\$S:@O4Q!yr2!#Hk'iO2S:A!y|+9!$Kd&PQ3T!yU$fN!#fa5!uR>!#@H%kQ9TO1O2!}l-!u_'9~!t-$9m!t-2Q!$P0D!#6q$!#f6&:!%YC3S:C!#9e%:C!zj%DQ!%?A2BO1S:E!#9b+!sl$!#f%56!#z7$:2O4S:F!#9_<!uu19V!uh6!sV0!~v$!wZ'9}!w4&!#9P2!u`%gO1S:G!#9X,:H!w[4!#9U/:DO2S:I!#9U19mO2Q:IO3dS:J!#9U/:D!#9U':K!#9U8!ur$O4O2S:L!#9U-!sa$:!sa%MQ5F!}@$5!$=WJ5sQ5!#yV%8D!#8p$:N!#8&2!#8p7p!#8p6:O!sP%g02A6Q!#4+%O!~Q$P!{C$O4Q8S!wO1y!#9//r!|Z%Q!tI,8!#`@%:R!|g/!#9/$!#7r$S:S!#9/C!#;N%S:TQ!#:4-!#9//F!#9/-:U!yg-w!uM,S!uM1!y~+!#9F1r!#9F+:W!t[0!#9F%z!#;M-9DQ5mQ6{O4S:XO4S:Y!zN$QQ:HfPQ3UfO!#h{3A!#5_0UO4Q:6!$=f08{Q:3!#Q^'!#8`0!#FB4l!t}'Z!#8z-!#5>'o!#5>'[Q:ZO4S:\!#94+]!#941fn!#8G%Q:]!#902:?!#9t%^!#90+^Q:^!#90/!#IL$8{O2!so'54!s{'!#91&8{Q!#8{$_Q58Q8{!#8{&!#8x5_!v?&^!#8xJ!{k/:OQ7M!z|+PQ!z+=!ys8:[!#8f,!yh-40!yQ$S:`O4S:aQ!y=2!#8i'jO2S:b!yG+:X!#8i%QQ3T!y36!uCE!te&ZO2!}I-:SO4S:c!uN3!{l%:`O4Q:WQ!zU=!#9'H!#uM913Q1N!#90&d!#9C4!#L=4:!#L=&:!#L=$:g!#9V/!$ap-:e!#9N0KQ5VO1!sF-d!sF&!#9X$h!#9X/!v//!wi%!uy+!#8x2@Q!#8p+S:iO2S:j!we4!#8s0gO2S:k!#8s1:HO2Q:kO3dS:l!#8s0!#KJ+:m!#8s9h!#8s'n!#8s/gO1Q:n!sa$o!#8sS6{Q5m!#8s%s!#8s%p!#7n2!#8s7q!#8s7qQ:P!{6$!#aZ'fO2S:r!z81T!#8f/s!#4&$!#rz'rQ9A!su&t!|g/!#8f$!#7:$S:u!#8fD!#9T&vQ!#9k-:V!s=&w!#LY-:R!}l$uO4S:x!#8B4s!#8B,y!t70!#8B$9D!#DI/yQ5n!#DI%zO4S:{!yp$RQ:jfQQ3UfP!#8B>!#5Y%vQ:<O3Q:ZO4Q:\!#8M$eQ!~='!$\$$:ZQ:Z!#W<%!s5'!$\7/!#5^>!xV-:qQ8E!w~'8PQ!v|=!vk2!y-1fp!#iY4UQ:xO4S:|Q!vW2!#5\'kO2S:}!va+:z!#5\%RQ3T!vM6S:~!uDE!tf/!#;P-m!x3&;0O2!uf':r!uf2!tz%!w{%S;1!w~7!$/UB!#5Y-!$_8:@!sY33!%U8-;2!s3/3O1!s$AS;4!#66%;4O2O3S;5Q3gQ!$/a'!tx%3_O1S;6!#5{-!t%$!#6C+!#I--!tQ$!$/n813Q!&5h-S;7!$/p%;7!tL%8O4S;9!#6p%!vb$!#vm13HQ3HO3O1S;:!#6p3!v6/!s%-!%}r;;;O2S;<!sn:!sq$5^!sR'=!s],>O2S;?!#m?1;@!z44S;A!#8-/;5O2S;B!#8-2jO2Q;BO3dS;C!#8-/;5!#8-';D!#8-8!vK$O4O2S;!%bR/!sa$;E!sa$Fg02B0S;G!#8,+!vy-;:!#WE%:j!$-J+;8!$-J,:j!$-J5S;H!|t7;IQ;I!t6&;AO2!$awS7QQ5n!#9Q$93!#9Q$;JQ!#8Y1!#9Q7r!#9Q6;KQ5OQ9D!#BK$!#^]0:v!#9G/tO2S;LO2S;!$@X,9v!sn&N!#8E-!#9J%u!~I%O!#9JD!#;s$S;PQ!#:O-!#5]1q!#5]4!#4J'tQ40!#4$%S;Q!#9^2t!#9^+;R!tK0!#9^%y!#;X-:TQ6v!#EA$;S!sx%TO4fSQ;HfRQ3UfQ!#9^5;0Q;0f0O5!$6X8!s+/!wv/;K!#6S;n!u$'UO2!wh-!vm'!tb%f0!ta;?Q;HQ;@Q4bQ;:Q:iQ;;Q;>!$5g%;!$qO$0Q;;O!$5g&;>O2O9S;VO4O5!$&_%;:!&#,,M!#;g%0Q1M!$rm&HO2S;WO3S;XdQ;X!$&q&MQ99Q!$&J2M!si$S;Y!$&J&;Z!sG&;Y!$&J$;[!$&J%;[Q;Z!$&V&>Q!sY$26O4Q;W!$&E9;WQ;W!$&E3!u6$O3eO4S;\!#3?&LQ;:O3S;]!$&K\8!$E|$r!yM&!}<$^!|N3!}<8s!}<8_Q8w!zD$O!$&K3;P!}<0uO2S;`O2S;a!t5,:!$Il%;b!{{/!}<&!{{&c!}<E!#3^$S;dQ;!$Ks<r!}<4!{3,NQ40!zi&S;e!}<3u!}<-f!vm1!#@C&mO2S;gQ:T!#Ds/vQ7K!#Ds$;h!#@T%TQ3TfSQ3UfR!#6^0i!}&:!wd-;_!}&<o!tn'jO2S;k!wY'9FQ;cO4S;l!va,;eQ!u<2!#3R$!u2'!ty'S;mfT!$%y';<Q!#;`4n!u@5!$%y34^Q7XO2S;o!u0$!#WD2;j!#h~/J!s7$S;p!#Vp';q!#h~5!#xN$S;rQ;q!#h~3JQ;UO4S;s!#Vt';sQ;s!#h~2!sj't!#h~%!tt%u!#h~-7wO3S;v!#hp+7WO3S;w!#Vv4;v!tC$Q;s!#Vv/;iQ!vd$;?!vH2!#SLA!%rJ$S;x!#@e0y!#CZ&y!#B4$z!#Rj/!&KR'3j!#e56!$+$%7WO4S;{!#R[/!y5A8R!y57fT!#B=3@Q!#B'-|O2S;}!y84!#Ao0zO2S;~!#Ao1;?O2Q;~O3dS<0!#Ao0z!#Ao'<1!#Ao9{!#Ao&<2!#Ao/zO1Q<2!sa$3!#RwS8uQ7K!#Rw%U!#66$<!|m$!sQ0!#666t!#666<5Q:P!vq$O4Q:A!sl0;d!#66/vO2S<6O2S<!&I&,:s!sn&8!#4u-!#66$!#4u%<9!#66C!#8X%S<:Q!#7;-!#661s!#663!#4?+bQ40!#3r%S<;!#662v!#66+<!&I^0:w!yi$v!#8D-;PQ8DQ8zO4S<!%by%fUQ;}fTQ3UfS!#S%>;v!#3N$;p!#Rv,;j!#Rv';jQ;j!#Rv+!s5$!#RvJ!xU/<5Q9A!w}'8PQ!w&1<;Q!u]2!#8m'nO2S<>!ug+!uV-3T!uV6S<?!tXE!#8Y:pO2S<@!w<%AO2S<B!z#-!u$F!w_-!tv'S<C!wQ7!#4s3!$-:-!#aG4!s%G!s_$3P!#5M/<D!s5/!s$1S<E!s95F!#5}%<FO2O3S<Gg02CTS<H!#5i3KQ!sf$!#6+&2Q;6O1S<I!s@$DO1S<JQ3eQ<IQ<J!sr%KO2S<L!#6<%!v5$!#5\413Q3=!t_/MO2S<N!xW4S<O!#5d/<GO2S<P!#5d2}O2Q<PO3dS<Q!#5d/<G!#5d+R!#5d8!ty$!#5d$S!#5d-!sa$<S!sa$TQ!#PP-!uJ$!#P-$;}Q4`Q<IQ1<Q<KO3O3S<U!zm8VQ<V!si&<O!#P'U8zQ8D!#6]%S!#6]%W!#5o2!#6]7u!#6]7XQ5O!{+$O4Q:b!|T1:!#6]/wO2S<YO2S<!&BD,;!$T}%<[!#5D-!#6]%!#5D%\!#6]C!#9#%S<]Q<7!u:;ft!#p|&<^!#6`,!~F+8Q40!}v$S<_O4S<`!#6c2w!#6c,a!vs1!~&$;P!#Fh/dQ8sQ9DO4S<b!u?%cO4fVQ<UfUQ3!xL$!#6f3<AQ<A!#P1H!w|/<X!#4R;qO2S<d!u'%eO2S<f!wt-<\O4S<gQ3UQ<cO4S<hfVf0!tm;?Q<UQ<Ng02D@S<iQ;|Q<M!}h$K!#Of%<MO2O5S<jO4!#v2-<6!$0C0KQ;xO1S<kQ!$0K$<k!~P%lO2S<m!#v['4OQ7Y!$0H$<nQ4S!s4%!$F}2T!$IO%!s%2^!#4W0o!#h$'!$DS+<Q!%5,'<pO2S<q!$F;10!$G`$<e!#G_$!tM%!#9]$oO2S<r!sA$S<s!#Gi'<t!#w[2vQ<m!|=$!sA%!$Gv,g02EaS<uf!%TP$!$Gw&!ua7f0Q!tk:S<v!tn%!tS+!$H,%fn!vd&!sv/5O!sS2@Q1e!sH0<>Q<AO4S<w!#4r$<nQ<wQ<wO3e!vX2g02G>S<x!u5&4g02HVS<y!s6$!$H$&S!v#0k!zE%zQ<o!sV$J3S<{!sM$fv!$H9$g02KYS<|Q<oflO2!$HN%<ufmO1!s3'!sC$k!sC-!~@0KQ1UO1S<}!}`$!s[+uQ<6!s4/;LO1S<~!s7'~!ss86>!sk3!t82:O1S=0!sK2fn!sX/3IO1S=!u3-!zj6!s%X<oO1!s$QS=2fj!vV,~!$LC+!s$;S=3Q!tiV!s%h=2!uHE!s$QS=4!we'<oQ<zfRQ!$Nu3!}E&2S=5!#FR%!$Ny+=3Q=4O2Q=5!%9|$Q7oQ<oO2S=!$Kx$oQ<oQ7q!sj'1!sL&!$O'&fvQ7sQ=4O1S=7O2O1S=8!#G^'<zQ=8O3e!$Ms$!#<d&!#_$$<6O2!#3L&54!#3X&!$M]&<6!$=C+<lO3S=9O3S=:Q7y!sB$|!s<$!#SN$!~H/!$Mt$SQ=:Q<oQ1?Q<p!~q$GS=;O5!~d%=<!~Y&!sb%!s5$Q<n!#IDH!#:>09v!#9n&8PQ!#=i0<`Q!#<>4<r!#<>'!#<,%==O4fVQ3T!#:>5S=>Q<hfVQ<N!sD2!#s6<!#G0-!#s94!#V#0!#Uu-S=!%Rx4=@!s95A!#GB%=AO2O3S=BQ84g02M6!%7n8!si$!sO$C!#s@+3O!#s8-=!%SY&<lO5S=D!#VX/!#=]$!vC&!#GP23Q!'->+S=EO2S=F!ve4S=G!#GK/=BO2S=H!#GK1<NO2Q=HO3dS=I!#GK/=B!#GK'=J!#GK8!u&$O4O2S=K!#GK-!sa$=K!sa$L!$NN1T!{O'YQ!{A%MQ<oQ=;foQ1!$NK?=C!$NKC9DQ8!#U7$Q:r!#G4$=N!#FF2!#G47v!#G46=O!#Bf;!$<2$=PO2S=QO2!{C$O4S=RQ:}!|F1]!#G\/x!s^%!$+F'rQ;a!t;&T!#F=-!#GY$!#Q5$S=UO4S=V!#G\A!#I~%S=WQ<!&d#91Jfu!#G\&=!&{R,!~8,[Q40!~8$S=YO4S=Z!#G\2x!#G\+=[!tQ0!#G\%d!#Ip-<:Q93Q9yO4S=\!#Rq$O5fW!xq'N!$N}$=]fV!$N}$U!$N}3=GO2g02MbS=^!#5A/TQ!yP'O5S=_Q<rQ<eQ<ef0O7!#M]G!y0/=OQ5O!x3&Q:}Q=U!#5$-=ZQ!ub5!#Dg$pO2S=`!ul+!u[%S=aO4fWQ=F!uN$fU!#J96eQ<eg02OGS=!$eM$=Q!u<2O5O;!#ez3?!#E{$=c!#ez'=cQ=!$^P&!sQ/!w&%=F!w&&d!#DZ$=c!$=6J!v>2:Q!v>'8P!v>+!u_&3T!u_4S=eO2S=!#d?&!z|%!v6;!#X^B!#86C!s%$9!$:v3!#7f-g!s95h!#7y&h!#7P$iQ!#X8+!$d_%!#7S+g!#X=+!#X5$!tX28]!t'1j!#XN%=j!t'%kO2S=l!$Ms5=R!vp3S=m!vs;!$_I0=iO2S=!$_I2=FO2Q=oO3dS=!$_I0=i!#7y+!$_I9!tq$!#7y$!$_I/!sa$=r!sa$s!#XF/!uB2!#36$=dO2S=t!y?3!zR,!#Xm&=k!#Ep$u!|96!t2,!v/$!sJ?=n!#Y3$!#hjO9yQ9!%uz$Q90!#8}%v!#7g2!#8}7w!#8}7wQ:P!~i$O4S=xQ:V!v:1W!#8X/y!#6B$!$72'rQ<!&f>%=z!#79-!#8X%v!s|%{!#Y3C!#;G%S=|Q!#9]-!#8U1v!#wz4!~J+TQ40!~J$S=}O4S=~!#8R2y!#8R+>!#=%0!#5n'qO2S>1Q<:!#Z2/]Q9I!#Z2$>2!uF$>3O4fXQ=ufWQ3UfV!#6#5!#4~'=dQ=Q!#uJ/?!s7$!#YVH!xG/=w!#=n;s!uN'4O2!x9'>5!}W$!wA&!u%%f0!u$;?Q=uQ3TQ<iQ=EQ3S!~b$k!#YH%3SO2O5S>6!#YH'0frQ!%7EF!u62:s!tl&!ti5Q3T!tj6S>!t#I74!t#Q!$yS%g02PlS>8Q1GQ=fQ=eQ1e!}N$eO2O4Q=PfGO6OBi2I3sfEpB212IOB!s-9Q;:!$'y+!sK;!sS+98!$+N,!$oT$gO2S>9f0O6i2J2H!&L&$J!'\?38nO!%==$n!%==0!&N2%!sF$O2!sY0>9!sL%>9!sY2!&4n%!sF$!x:%!%6k-!%64-!%5/7!zM4fh!zE%:!$qZ%!%5I@>:!%5IPf0!'_=,e!$v\%S>;!uS&;!uS2!&C?$S>!tj'!'_T$!%6/1!u3/kO2S>=O2S>>!%6D&>?Q25!%6D@!#R~%!so/mO2S>@O2S>AO2!%6b%!&Sp+!%@o%!sQ%lO2S>B!sy2!'b|$!s\2!$3l1>!#}x$S>C!sM&!#;v&gQ>@!sA&D!%8$%!&:f$!sE$>C!s:$!sq,>D!t5+!%7X%RJQ!s{$1!&Jb06Q!s`$g02RkS>EQ6RO1S>F!t+&>EQ6TO!&aj&6U!tH-S>GQ>F!tm+f3f2!'4g'!tA&S!&JO&0!&JO6!#4O$!#H-%!td%>GpB1!s;$112Ff0!uj%!&J3%q!#A>&O2S>H!xt&I!&=6%>HO!&Wa3s!sW/J!&=S5S>K!&JE5t!s]/L!&?D->LO!&JE3v!sT/M!&>`9!&JE+!'ebj6JQ2}!&FI+g02Se!sf9qO6!&F`P!}B&f0O2S>Nf!'<#'f!%2i%6a!uU/!&FF0Q!'oS'sO2S>O!#47%Of9O!&AE-!'_Q=!#6g%4!}60>BO2S>PO2g02TIQ>BQ2QQ!&NS%S>Q!&O+&Z!xr5r!we/R!xr8S!&D:>!#Q[$!si,!'lU%>U!y%'T!y%5w!sW,!t?8V!&Dc/!y+ssO7S>WQ!'ypfQ!&Y\/!'q:ESQ>NQ2~O2S>XQ1SQ!'y5&!&Y11!'q@-uO2S>Yf;O!'qC-!&GUP6!%ET<!y[%>>O2!%E\&25!$B=+>?!s5%!%E\'25Q>?!%E\'25Q!$B7F!$G618|!$Fl&8PQ!$J[0;QQ!$I61!#Ey'lO2S>Z!$I@'!$I/$O4fSQ3T!$GI5S>[!t[ID!$HI5!s\6!$L#<>HO2S>\!$K{87K!$X}&!$K^4!sk%>AO2!uL2S>]O4S>^fSQ9M!uR5!$>y/g02Um!tX&6ZO2S>_!#x=/35!#x5%35O2O3S>!&M:$1!&>+233Q>H!sK$S>aO2S>b!t600Q6Z!#=C%!#Jy+3f0!s}%2Q!sU+!&Qa033Q6Z!sJ&S>!'s$&<Q>_O2S>dQ6:Q6ZQ6;Q6ZQ>QQ!#3p=>UQ!~u2!&PZ&yfRfSO!&PZl33Q>d!uN+cO!&PZ%2WPS>eQ>_!#l_+>`O3S>fO3S>gg02X<!sD$|!s>$!s{+>gQ>c!$6C/>[Q!xJ$8f!xJ2!$@{A1!#j=1!#Yc32!$0[%S>h!#Y43>i!s95!$A>$CQ>!#XB$>kQ5=Q>e!#YJ%!%:U-!sd$!$Ab+!$md-!t:$2O3Q>`O4S>l!%#v;!$Rt7>b!$RZ7>]!~8$!#R^%!%:4-!%=&+>mO2S>n!|-4!#Yi/>kO2S>!%:43fO2Q>o!%eL2>k!%eL@>!#Yc'>p!#Yc-!s^$>p!&>,J!$Kq15O!$KL1!#409!$Ns<>RO2S>q!$No8!#57+!$L<4!#L64nO2S>rO2S>sO2!$FJ1S>tO4fTQ>!$L=5!&;U,>eQ>\Q>fO3Q>b!&NI,2iQ!#Ek'uQ!#SK'!$O7I74!vD6!t_>!#4<&!}%+!t06!$ZE<>uO2S>v!zZ<S>wfSQ!z;4!#uE<!~-5!#db7!sJ53Q1O!}j/!#ua->yO1!s$AS>z!~B'z!~B%{!%r=$Ya!~D7y!~D1!#uv,!tF$!$iJ;1!$?o,S>|Q!$iJ$>|!tA%}O4S>~!~v&!vW$!#Rn&g02ZSS?0!w9$vQ>AO3O1S?1!~W4!#5_1!s;13;!uw>?2O2S?3!sx:!#3Z$!'uS1S?4O2S?5!$Tt1?6!#3qA{O2S?7!#3q1>nO2Q?7!#3q3{!#3qA~!#3q&?8!#3q/{O1Q?8!%r?;!|P>!~K0iQ!#Ib%S?9O2S?:!#?k%!|n5S?;fTf0!~Q;!%r@&?!%r0&>n!$jd+>}!$jd,>n!%r06?6Q4bQ?1Q>mQ?2Q?4!$cG%>}!#_j%?2O!$cG&?4!'?i%!#Wr$?1Q4L!#3c%!#3X$!#FW&g02[@S?<f0Q4{!tJ$!#a_$!%fp-!s_'@!s_/Q?<Q?9!%gD3!#W&/?<Q>uQ>@O2S?=!sM&!sD&!sd$Q>rO2S?>!#V[,!sE'=!#WW-8aQ?>!t5+1!$d8%!sy$!#W$1?<!#U|$!sd&T!&z4%??!t+'T!sF&!sU+!sG$!tO-S?@Q??!sF,3!+Tz'!#W1'[]!#W1CD!s+$!&zP&?@!&zP1!uq$Q2Q!yq'!#Og&R!#Q'1!#V1%O!&n,<!#Cs'!#Od%!#Og4!&wn$!+L9$2O2f!+4w'!&wua!#O<$!&wu%!+bQ%!&w_&S?A!#PC'?A!+<4DK4__x!|4%K!u='Tf0!#V-$Tf1f!#OX1!s+$K!#O^'tO2S?B!#S8%x!#S81S?C!#V0U!{s&AO2S?Dg02\=S?EQ>@Q>IQ>K!'3_+2>O1S?FO2S?G!'3_+?FO!'3_0!sH%H!u<'S?I!s/'J!'3_/?F!'3_3?K!'3_/!sk,!'3_%?L!#\f2!#\%%S?M!yn'M!yn/?C!#VC1?N!yW&6GQ?IQ!#VCW!#U|D!'3f@2]e!yk$!'3X,2>O1O3S?OO2Q21!'2l+!zUG?O!#Vk'S?P!#VnF!#Vc$1Hg02^HQ?HO1!z<+!w:$O2S?Q!#Vt7vO2S?Rf<!#Vt`!z-%!sr$SQ?EQ>u!z%&?GQ?JQ?KQ!xW2?MQ!x#g!#Zr<!+GO$!}|'P!#ZSI2bQ2~O2Q!vK5!}T$z!}T2fI!vU`!#:+/SQ?D!$uM3?!s5&!%xl-?1!%xl7<?!#>\8!$^d>iQ!#g4'!#I|%!$^T6!st0!$dI<>JO2S?T!$dE88s!#?]&!$_G1!#Kd7!$qt%!$_^1S?UO4S?VfUQ!$q<&?3Q!#CF2!$Z-4!#X-&!$nA'?;fTQ?5!$nAB@!#I93!#E{1!s%8!sJ:!&l7-!s$CS?W!s95X!#IW%?XO2O3S?YQ!$`N7?W!$/7<3!t{7!s+$2?O!tZ:O1S?Z!$/Z%?!&>9$?[O2S?\!#I_%!vk$8j!$o>@?YO2S?]!#GZ1?5O2Q?]!#GZ2?Y!#GZ@!tI$!#GZ$^!#GZ-!s^$?^!#GZ5?VfUf0!$jW:?!#F7%?5!$-~+?[O3O3Q8jQ<iQ?4Q8i!uw$[Q8qO5O4!$Y++>q!%zp@S!%zp/!%xE:<B!zd'S?_!$x-2>R!%qV&?_Q7d!#l8+!%z/->R!sQ&!%z//>JQ1!%z/9T!%z/H<f!#Go-!%y_1<@O1S?`O!%y_/9X!s[,!&dJ&9Y!sR&a!vG,5O!sN,!%y7&<!%8B%!%y7'?aO2!v<$!%y7B<@!%y7,Q9[!t>$!$X0,?T!uc-!%y2$S!v=$YQ2GQ?`!%y2,?bQ6]Q?!%t~+?TfFQ!$Q;3?`O2S?!$=G%!$Q7,!se$O2Q?cO!%y29!vP$!%y21>J!%x3,?d!tD$Q7uQ>JQ?d!%y2%>J!s5&!#M=$>J!%y2'?dQ>J!%y2+sQ9_O2!s_$d!#xK+!%xu>>J!%xuA>q!%xu/!zR'!$R>&>q!$~[$?eQ7yQ>qQ!%xu8RQ?e!v$+9aO5S?fQ;k!#;7%7YQ!s5$!%xG/<?!}u$Q8j!$p|29gQ!%v>=!#;>79k!zF&g!#;67?UO4fUQ9m!$nY4?hQ9pQ9qQ!%t83S!#3E&T!%t83?gQ1!%t8V!$g\>i!#Mn+!#;h%!$gL+!#=J9!$k6<>L!sl$!#=G$S?i!$k//93!vA'!$UO1!#=J7p!t`&!$Uf-S?jO4S?kO4O5fVQ:!$i'$O5fT!$J/3?hO2S?l!%r-$?l!%r-,!%qZ'!%/O0!$fn&!#e]$3H!$Gg$?m!#6G+n!sg'8Q?nQ!%q<4<AO4S?!#gZ%:5Q?oQ?oO3eQ::Q:;O6Q:=Q!%pL9<AO4Q?o!$HB/=>!x8K9kQ<dO1!x,8?kO4fVQ9m!$Xp2:DQ!%l31!$VJ$!t</!x/%<_!wy%?jO4!ss$:H!$VD3Q:JQ:KQ!%inI!$JR2P!$Mj;!s\0!$Qh<>T!z60p!$Qa/:V!v6'!$N]1!z68q!z6'!$Nj,S?q!uq$WQ:H!$Nj<!x?0eO4Q?m!%g+0;L!%g+<!$@B0=X!s7$S?r!z=,s!#=^1ft!%eg&?s!zL3<^!z}&t!zL,tQ?t!%6b/!#7/$;L!%fX/t!%fX0;L!%fX$?uQ58Q;L!%fX<?u!uk&t!{+1!$OA0!yt0!wm$=Y!w_%!w%=Q:gQ!%aD1!ss/!$S}$!se,j!wh4Q:lQ:mQ!%_VC=xQ>ZQ!$Gc<!$GR$:w!|p%=}O4Q!$FW1!yh8r!yh&!$Fd&>2O4S?!zP$fXQ:j!$FSE!wS&`!%\R$!yB$?r!%0Z,=Q!#>u%=Q=QQ=Q!%0Z+!s5$!#y=07!u%0>5!uk5=~Q>0Q!tq%S?w!tt7Q;5Q!%V/'!sI$;@!u?4S?xQ;CQ;DQ;F!$Os/!sW%H!$EW6?yQ?y!#7k&x!%$zU:TQ9!'zC$Q9F!$Nm$?zQ>Z!sQ1!$Nm6x!$Nm6?{Q5O!x&$O4Q;g!y#3!sl-fzO2S?|O2S?!$P&'rQ<!'rh$S?~!$MT-!$Nm$!$aE%@0!z0;!sl+!$Q7%S@1Q!$Or-!u:1fw!$Nm4!$I&'zQ40!$I&&!s]/3@fz!$Ng'!tE0!{32>O!{+%]!$Q,-=WQ8U!#6]%O4S@2O4fYQ;HfXQ3UfW!{:6>4Q>!$NKI!w}/?{!|h5!s2$7ft!u2%S@3!|s&!wo%!vt'!tb%f0!ta;!%R-&!%QV%;\Q!%O#^:vQ8U!z<%:A!z<%@!yN4!z<8y!z<7@5Q;a!w:$O!%O#3@1!z<0{!u{%!+bD'rQ=S!sk&7!xx/!z9&!$Qk$@8!z9E!+'x%@9Q!{>/!z92x!z94!x%,~Q40!w_&S@:!z<3{!$U}+@;!tK0!$7&'sO2Q=W!$V|/|Q8S!$V|$@<!z;%fZQ3TfYQ3UfX!#3X/@=!w}9!w^/@!%=F<u!tk'>!{d&O4Q<>Q@8O4S@?!v[,@:Q!u62!|O2?!'AX$@@!uB+!u1'S@AfZQ;n!u45!$6r/Q!%Nb9@>!%Nb1@>O4S@!#UZ+@C!sg'rQ@C!#F93JQ@3O4S@D!#>k'@DQ@DO3eQ;tQ;uO6Q;vQ!%Mm9@3O4Q@D!#>3/@=Q!uH%?!uH2Q;zQ!%LJ1!vaA8RQ!vN6fZQ;}!vK4Q<0Q<1Q!%J\U;PQ8!|:%!yx$!}k$EQ<!#HO1!}k7z!}k8FQ:P!u'$O4Q<!%dp0@!'S]0|O2S@GO2S@H!t5,=y!sn&I!|U/!}n%!|U'J!}nD!#45%S@KQ!~s/!}n2y!}n4!{z,7!}n$!+5I$@L!}n3|!}n-M!tK0:!$^w0>Y!sK%NQ=|!#47-@1Q:rQ;dO4S@O!xG&[Q;}fZQ3UfY!#AF>;v!{[%@B!#A;,!}W$!#A+$@>Q@>!#A;+!s5$!%JoJ!xh/@FQ<7!x8'8PQ!w=1@LQ!up2!#4`'tO2S@P!ug+!uV-3T!uV6!tUE!#4L:v!wI'Q!#5z%!z1%!twF!wV-!tm'S@R!wH7Q<GQ!%Gz'!sI$<N!u;4S@SQ<QQ<RQ!%F/1!sW%U!ul6S@TQ@T!sP&@S!#CrU;dQ:r!}o&}!}o&U!}%3!}o8{!}o8VQ5O!v4$O4Q=`!wV1!$7P/f}O2S@WO2S@!+c4'rQ?}!sn&Y!|V/!}o&!|V&Z!}oE!#=M&[Q!~t/!}o2z!}o4!yE,IQ40!x{&S@\!}o3}!}o-]!tK0!z}'!#:O&!'R[$@1!#45-@9Q9!#=d$S@^!t0%_O4f\Q<Uf[Q3!xV$!}o4@QQ@Q!#C{H!x-/@V!{^<w!u8'`O2!wx-@ZO4S@aQ3UQ@_O4S@bf\f0!tg;!%Er%Q!%EQ2@GQ!%E$,!%Du=Zf0Q<oO4!%BG:Q@`!%D44uO2S@c!sA$S@d!#=;+e!#U72|!%7f&!sA%!#jK-<uftO1O!%D/8<v!tF%!t'+!%Cd&t!uH65O!sS2!%Cd3@PQ@QO4S@!+Q&%<nQ@fQ@fO!%Cd3Q<x!te&4Q<y!s1$!#jP&Y!uM0!%CZ$@g!v[&{!sH$f|!%C3/rO!%CP,sO!%CP0qO!%CP6zQ!%CH4@G!s4/?|O1S@h!s7&!s/+!sk1!%CH=zQ!%C@4t!s3+!%C8-=2fp!ts+@h!%AmE@iQ!%?R$t!%?R$@gfXQ!%?R6tO1O2S@j!#mA3!sh$O2Q@jO3eQ!%?G4!wb%3!%?G0|Q!%??%@k!#<-+gQ@k!%??9@G!%??/|!%??0@G!%6n$@lQ7yQ@G!%?1BYQ@l!%0n&!y}&m!yr&!z%&mQ@f!%>}J!#3C1<Z!~y'8PQ!#6x0@\Q!#5S4@c!#5C'!#52&nO4f\Q3T!#3I5Q@bf\Q<N!sA2Q=BQ!%<T1!#4?%!sr%=F!sr4S@oQ=IQ=JQ!%:f3!+YX&@W!vv&p!%:f%uQ1!%:fb<:Q9!,5H$Q>Z!#<+%q!#;>2!#<+7|!#<+7r!#7T;!%:-$@sO2S@t!#9I%O4S@uQ>1!x/1[!#<T/~!s^%!&HX,@!'JI%@w!#;8-!#<Q$!#;8&xO4S@y!#<TA!#>v%S@zQ!#=Y-!#<T1{!#<T4!yv+YQ40!yv&S@{!#<T2~!#<T,|!tK0!#<T1!#a[$!#:n%Q@9!#HQ/KQ9FQ<]O4S@}O!%:w&]Q=]f\!#o`$[!#o`3@oO2Q!%:d1ZQ!yN'O5S@~!{O$`Q@`!%:dK!y-/@rQ5O!x1&Q>1Q@!&Z3/@{Q!uf:fv!uV-!uE%SA0O4f]Q=F!uF$f[!#>z6`Q@`Q!%:\'!u42!%:\9@`O4SA1!#R/'A1QA!#5P$!#Qw0=d!#;D$A1!%:NJ!v$2=S!v$'8P!v$+!uL&3T!uL4SA2O2SA!&Dh&!zd%!u{;Q=iQ!%7r7@u!t<3SA!t?<5Q=pQ=qQ!%6N=@uQ=t!u43=u!wZ6!sf,A!sJCA5!%6&U<]Q9F!#4A$;g!#4A$A6!#3'2!#4A7}!#4A6A7Q:P!z2$O4!%6#2@!'2K/p+01@O!#d1,rQ@H!~R4!#3n%!~R%A!#^zE!#6]%@!&]?91Jf|!#3h3!yu,wQ40!yu'!#3e0!t}$!#f58!|}+wO2Q@K!#J7/[Q:A!#5}%O4SA9O4f^Q=uf]Q3Uf\!}36!|70t!%5m1@t!%5mJ!x2/A7!#8u;y!uE%!#3,%!|b%!w+'!t{%f0!tz;!%5g&!%5K/xQ!%5KF!tl2=y!tM<Q3T!tN6!s|H74!s|Q!$5<&!%5C$A3QA2Q!%5C$A2O2O4Q@sfMO6!%4gC!%5<NOB!$dK/!$?~8O7O3eQ8aQ!$^~$?:Q>sO3O1!t5/Q>afA!tk,!s|&:~!vH9!&O31!$tj+!&Ni3!s\0!&QQ6>_!|V,!&UC-6v!&^`&!&T~4!s`&P!$eL%!&QK18f!&GU4!uv%!%5k%P!%4&%!uv,i2L2H!zT%Li2M2H!,iI$M!$X7$!$X5'10121!$X5,!,gb01!,gb-OB!'h0%g02^efeQ2Q!'OM'!$Q>$7!$X<2!%8z%O!+SB?95!sj/95!sj/><O!%/U5!$M-Ys!,s3T<}!,|c+!$MDE2~!$Pm$<}O!%$^2>=!,zn+!s+$!$WZ<2!|`5Q6df<!s=,!t@$Bn0112@01!$b+$f0O!,{&$Bi2N2b!,hJ$NOB!{f,A!|+/i2O3RB!,k'$Oi2P2EL!s2$Pi2Q2B!sZ%Qi2R2E!s2%Ri2S2DR!s2$Si2T2S!s2%Ti2U2E!v$%U!#5=-g02`Jg02b5g02cY!+>c,1MfXQ1YQ10fW!x6$0O1O3SA:!s3'!&%g&fWO2!+>P+Q3!,bK'fCfBfAf@f?f>f=f<f;f:OQO2g02eHQ3\!t;,fXQA:!+?>-!,C{+!so<OO3ei2V4SHOK!w0$Vi2W4SHB!|1%Wi2X2BY!s2$Xi2Y3DLO!s3$Yi2Z2DP!s2$Zi2[2RE!s2$[i2\2S!,x:$\i2]2S!so%]i2^2M!x;%^i2_2HF!s2$!'zQ$Di2`2fc!s2$`i2a1!sC%ai2b2t6!s2$bi2c2t5!s2$ci2d2t!zJ%di2e2t!#7c$ei2f4s11v!s4$fi2g4s10!s4%gi2h3s6!s3%hi2i2a7!s2$ii2j2a!t3%ji2k2a!t3%ki2l2a!t3%li2m2a!#3h$mi2n2a!#3h$ni2o2a!uX%oi2p2t!sJ%pi2q2t!sJ%qi2r2t!sJ%ri2s2t!%l0$si2t2g!s2%ti2u2r!-?O$ui2v2j!sb%vi2w3j1!tk%wi2x2j!so%xi2y2w!%9e$yi2z2hd!s2$zi2{3bsh!s3${i2|1e!s1$|!s+$@i2}1k!s1$}i2~2d!tL%~i301fpB0130i313us!s>$31i323s!,xn$32o").
Qed.

(** Two bytes [e1], [e2] or more: each byte's UBSan pointer check (walked, not taken) and inline shadow check;
    the second byte's slow path clobbers a3 (the shadow base's register), so a3 is any word at the call. *)
Lemma c9_walk_2 : forall (sp1 usp f dp k b e1 e2 : Z) (d2 : list Z) (bsh1 bsh2 : byte) (hd w8 : word)
    (j0 j16 j1 : list byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f hd w8 j0 j16 j1 -> mem_inv bsegs m -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  0 <= e1 < 256 -> 0 <= e2 < 256 -> 0 < dp -> dp + zlen (b :: e1 :: e2 :: d2) <= 2 ^ 47 ->
  zlen (b :: e1 :: e2 :: d2) < 2 ^ 31 ->
  bytes_at bsegs m (dp + 1) [Z_to_bv 8 e1] -> bytes_at bsegs m (shad (dp + 1)) [bsh1] -> sh_ok bsh1 (dp + 1) ->
  bytes_at bsegs m (dp + 2) [Z_to_bv 8 e2] -> bytes_at bsegs m (shad (dp + 2)) [bsh2] -> sh_ok bsh2 (dp + 2) ->
  evt bsegs
    (fun ms => exists a3' : word,
       ms = entry_st (wz C9_RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) hd (wz e1) (wz e2) a3' a4 a5 a6 a7
              (wz (zlen d2)) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (zlen (b :: e1 :: e2 :: d2))) s6v (wz JT_P)
              (wz (dp + 3)) (wz dp) s10v s11v t3 t4 t5 t6 F fc ZA_GZSETPARAMS_P m)
    (byte_case_st 0x86af4 sp1 usp f dp k b (e1 :: e2 :: d2) ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4
       t5 t6 F fc m).
Proof.
  intros until m. intros HF MI S0 SH RE1 RE2 DP DLO DLEN BY1 SHB1 SHOK1 BY2 SHB2 SHOK2. unfold hframe in HF.
  unfold byte_case_st, case_st, entry_st, ZA_GZSETPARAMS_P, C9_RA.
  assert (ZL : zlen (b :: e1 :: e2 :: d2) = zlen d2 + 3) by (unfold zlen; cbn [length]; lia).
  assert (ZL1 : zlen (e1 :: e2 :: d2) = zlen d2 + 2) by (unfold zlen; cbn [length]; lia).
  assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
  assert (E31 : (dp + 1) ≫ 3 = (dp + 1) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (E32 : (dp + 2) ≫ 3 = (dp + 2) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  c9_byte_facts (dp + 1) e1 bsh1 BY1 SHB1 SR1 DR1 EB1 BB1.
  c9_byte_facts (dp + 2) e2 bsh2 BY2 SHB2 SR2 DR2 EB2 BB2.
  assert (EL1 : Z.land (dp + 1) 7 = (dp + 1) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  assert (EL2 : Z.land (dp + 2) 7 = (dp + 2) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound (dp + 1) 8 ltac:(lia)) as RB81.
  pose proof (Z.mod_pos_bound (dp + 2) 8 ltac:(lia)) as RB82.
  rewrite ZL1.
  zstep.
  let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
  (* `li a0,-1; beq s8,a0,877f8`: dp + 1 is not 2^64 - 1 *)
  zstep. zstep.
  let K2 := fresh "K" in if_cases K2; [exfalso; zify_cond K2; rewrite ?unsigned_lit in K2 by lia; lia | clear K2].
  zstep. rewrite E31. zstep. zstep. rewrite (sxb_small bsh1) by lia. zstep.
  destruct SHOK1 as [H0 | (H1 & H2)];
    [rewrite H0; if_false | ifT; zstep; rewrite EL1; zstep; ifF_s; zstep].
  all: zstep; zstep; zstep; zstep.
  all: let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
  (* `li a2,-1; beq s8,a2,877f8`: dp + 2 is not 2^64 - 1 *)
  all: zstep; zstep.
  all: let K3 := fresh "K" in if_cases K3; [exfalso; zify_cond K3; rewrite ?unsigned_lit in K3 by lia; lia | clear K3].
  all: zstep; rewrite ?E32; zstep; zstep; rewrite (sxb_small bsh2) by lia; zstep.
  all: destruct SHOK2 as [H3 | (H4 & H5)];
    [rewrite H3; if_false | ifT; zstep; rewrite EL2; zstep; ifF_s; zstep].
  all: zstep; zstep; zstep; lstep; zstep; rewrite ?EB1, ?EB2.
  all: replace (zlen (b :: e1 :: e2 :: d2) + -3) with (zlen d2) by lia.
  all: apply evt_done; eexists; reflexivity.
Qed.

(** gzsetparams' return: a negative result goes to the exit with -1 in s10 (the both image's result register),
    any other to the join. *)
Lemma c9_walk_ret : forall (rr : Z) (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 : word) F fc (m : mem),
  - 2 ^ 63 <= rr < 2 ^ 63 ->
  evt bsegs
    (eq (if rr <? 0
         then MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rr) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 (wz (-1)) s11
                      t3 t4 t5 t6) F (wz loopP_exit) fc None m (seg_rom bsegs)
         else MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rr) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                      t3 t4 t5 t6) F (wz loopP_join) fc None m (seg_rom bsegs)))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rr) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz C9_RA) fc None m (seg_rom bsegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessCase9 ()) [] "#$\jp%1p%2p%3p%4p%5p'2g0000S10g000NS11g0011S12g001OS13Q!s%1g0024S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%yg0039Q!tq$3eS1<!th$!t`&=O1S1>Q1;O2Q11Q12Q!td%?O1S1@!sc%4JS1A!sD'6O1O1O1pB1000g00;\S1Bg009JS1Cg02^Hg00;?S1Dg00:aS1E!t=/FQ1EQ1<!s%1!sB$!s$%S1GO1S1HO2S1IO1S1JfQO2g00<7S1KfQQ1IO2!s7$fKS1Lg007mS1Mg00CFS1Ng00h0S1Og00P1S1PQ1Og02[@S1QfRg009fS1RO2S1Sg00i7S1Tg00jQS1UfQfPfOfNfMfLfKfJfIg00>PS1VQ1:f!sZ$WfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:Q!sQ$g01DiS1X!uL%2S1Yf8f7f6f5f4OOS1Zf3!sO%Q!v7&!s%2<!s/-<!s/-<Q17!vC,[O1S1\!s4']!v^,!s$&2S1^f2g00^YS1_Q1;O1S1`f1g00mkS1aQ1MO1O7Q1TQ!uq7Q!ubCf9!uL1b!uL9<!s+43Q!u,'!s$3S1cO2S1df2Q1`f1Q!ts+n010!s#$20101O2Q!t<8<!vP-!s%2[!t3/e!tD3fO2S1g!tD2g00oOS1hQ1?!zo-3!t;13!s%7!ui8!sG5!s2+!{~&iO1S1j!tj3k!s3/l!sD1!s$5S1mg0102S1n!u-$mO2O3S1og010eg02g3Q1hQ1>!vT'!~Y$pO1Q1n!s<'lO1O2O!sN+R!sA-kO1S1q!sD+2!u4$!u,$rO1S1sQ1q!sT$sQ!sL%S1tO4S1u!sc$5O1S1vQ1Tg012CS1wQ1;Q!s+@g0130!zw&xg013]S1yQ1;f4O2Q1xO4Q!s5%DO2S1z!s8/KO2S1{!sr'x!s<&<!s]&S1|!sP+OO2S1}!tJ1!sV'@!sV+~!s8&HO2S20!sN38!sN'21O4S22!t'+QO2S23!uU7!sa'B!sa+!sZ'IO2S25!sN3:!sN+6!t++MO2S27!s~9>!sV+8!s8&FO2S29!sN36!sN&O4S2:O4O4Q1`!w[=!s\'C!t++;!s8&JO2S2<!sN3;!sN+=!u++NO2S2>!s~9?!sV+?!s8&GO2S2@!sN37!u++O4S2A!s<&PO2S2B!u-?A!t-+C!s8%Q1WO2!sL39!sL+D!u++LO2S2E!s|9=!sV+F!s8&EO2S2G!sN35!sN+H!u1%O4f3Q1P!{P$2ZSS2IQ1:Q1W!#5/&RO2S2JO3S2K!#5B<!#3R$!#8M3S2!u%$M!#9_<<Q!#5_32!wc$O!#6l,000S2P!#763g00C`S2QQ1AQ1@O1S2R!u[$@Q1oO2S2SO2Q1NQ2Rg014lS2TQ1MQ1gO2Q2SO3dQ2QQ1Pg015nS2UO2S2VQ1N!s9%6NS2WQ1oO1Q2U!sR'Ag017Ng017nS2XQ10O2S2YO1S2ZQ1yQ2Yg018ZS2[Q!sD$Q1uQ1vO4O2S2\!tY&Zg019:S2]!t&&\O3dg019kS2^!#3r$;MS2_Q1OQ1T!{i=!s+$2HQ2G!#3v$2EQ2FO4Q!z7+2CQ25Q2DO4S2`!yV+!x9$aQ2A!|pE!#4w$S2bQ1{Q!#4X$}Q22O4Q!#3Q1!#39&!xQ%fSO2O2Q!~~$27Q!~+%O4f4f0f3Q1`f2!x,,O2i201ypB0120!z@%Q!z;'g01<US2cO3g01=:S2d!s>$gg01=_S2eQ1s!s7$tO3O3Q!sD'!y}'vO2O3!#=D0Q2Pg01>JQ2KQ1fQ2LQ2NQ1v!sn$t!xL$0Q2LO2!s1'NO2O9O4g02gefR!{l$g02hHS2fQ1K!s8&Q1!yy$QfS!s5&PQ!sE%T!sW&1AES2g!z5$N!xB$PQ1Of1!#@|%UfTfSfR!#A++!vb&VO2S2h!#A9&!#A68Q1Y!#A7+OOf7Q1^f6Q1`f5Q!#B42!t65!t+C!#B<-!t'%d!t'4!#AD4!zoD1Q20!zo%1}Q1~!zV+SO2S2i!sL'bQ2E!z1$!sF+!}S$j!zh929!zh&k!z/$8!z`/24Q2<!zK$!#9KE2@!so&lQ2>Q2?O4Q2a!so';Q1{Q2=!tb-TO2S2m!sq:!}M%S2n!|&&2hO2!}X+2`!{{&7!{[02hQ!#6e$oQ2MQ!#5V2!wE4O3f1Q1KfU!#7H%pQ2o!z?$QQ1Pf0O2S2q!#4}$!|c'!yr$WO2!t5$f0O3S2r!tP$!sK4YO2S2s!t]&t!sQ%uQ!{/0!yo$YfXfWfV!yw,!sf&ZO2S2v!#IB2!z%1Q1Y!z&,OOf;Q1^f:Q1`f9!#3%-!ylE1|!yF$xO4Q2iQ2b!wh+WO2S2w!wb4!z@%S2xQ2B!zC$S2y!sZ+!up$z!xD:<!s`&{Q23Q24O4Q!zS+2k!yK$8!z$H1{!so&|Q2aQ2;!tL+!~W$!#D5&2lQ1}!zF$!sF+XO2S2~!tl:5!s{%30!z2'vO2Q2CO4Q!ze+2n!|2$F!#>7';!z@%f1!z18!wT3S31O3i211KpB1121f1!yR6X!yw&S32g00PQS33O3S34g01@LS35!sV$t!z6+f0Q33O3i221bpB0122f0g02hkS36Q1Ig00`eS37!|/$sO2O2S38g02iHQ2sO1S39O6S3:!tV&38!ss$S3;Q35Q10Q!s_&vO2S3<Q10!sN'6!#RR9!s%~!s%a9!#B82!s$~!s$&S3=O1S3>f0O2S3?!wm&31z!wm$3S3@f0g00aiS3AfZQ1DQ!#YJ%9O1S3BO2S3CO2S3Dg02jnS3EfZO1O6!wI,3>Q3DO2S3F!t&$!we$0Q1B!sH+f1!tJ%G!sF&Cf2f1O2!#[7$S3HQ1C!sI%!sX,!sG$S3I!xv&J!sR%Q3JQ1Cf3f2!sd'g02lW!sc%f1n20!{_'1!{`$000i241m!u`$4i251n!s1$5S3K!tu&3H!{j$4!s+$5S3Lf0!uG$Af\!yr&3=!vd%MO2S3Nf1O3S3OQ1C!sM$NO2g00BKS3!#HG$1B^Q2cg01DAQ12Q1jO1S3QQ1hQ3Q!#]?6<Q1G!ws1RO1S3SQ1nQ3QQ3SO2O3S3TO2S3UO2Q1;!vB$;f0Q1YO3!|x%S3VQ!tN$!#[w&0:DS3WQ1RQ3UO2O2Q3VQ2Q!sG$Y!w+&;Q1Y!si$e!#BK%3W!|t'JO2!s^&g01EG!sm+6g01G1g01GYS3XQ2cQ2e!uM$:Q3TO!wn$Yg01HEQ2c!u3$TO3!y>&;Q3Y!t?$;eO3Q1L!#9w2]f\f[fZ!#:#+!#43%^O2S3Z!#A,2!#:#0Q1Y!#A'+OOf?Q1^f>Q1`f=!#9w-S3[!#7r<!s+%~Q2B!#9w%wQ2!#UV+[O2S3\!#7O3!#:K$S3]Q2mQ2bO4S3^!sZ+]O2S3_!#819>!s`&`Q2jQ2kO4Q!#:J'2{Q2aQ24O4S3aO4S3!s~$c!#:$B}!u-&}Q2l!tR+ZO2S3d!t#'|Q2iQ2;O4S3eO4S3f!sL&\O2S3g!tx:7!tx&h!#:'%3!sz$iQ2nO4Q!#:a'30Q23Q2CO4S3j!#:1$S3kf?Q2M!wP2Q!#^@8!#]Y1!#^O@3Q3R!|@/!#]]3S3m!s95nQ!#][$3n!|a%og01IjQ3X!#]Y0rO1!#]V-!sp$!#]V83!#]q&3TO4S3pQ1v!#@s+!wx/3fQ!v~23hQ3i!x+-!#N6$Y!#W-'Q2~Q!vg'!{69S3qQ2QQ!#S/'3oO2S3r!#S/&Q!#S&$2MO2Q3rO3dQ!#Rr&Q2WQ3!#Rm/!#RS&Q!#RN'!uB$O4O2S3s!#RN&Q2]!s^%3s!#RI$JV!u'$;Q!#RDJCQ23!zd&~Q30O4!v4,3h!{o$n!#AY,^O2Q3f!#IcD!}g23\Q!};$!}123`!w''VQ1:f_O2O!#ZG30!wE-zQ3a!wE&@Q1^f?Q1`f>!#RQ061tpB0126!#52$f0O5g02PlS3tQ1MQ3[Q!wj%1OQ3qO2O4OBi273sfEpB2127!s+$1i281H!s1$8!s7%!s+'012!#Bu&32!wt$S3uQ!#BV62U!#8W&f0Q38Q!#B&$v!#B&+!sc%w!#B&&!#Aw-?!sd,3S3xf0Q3DQ!#=y2F!sK$!#=n3G!s=&Kf1!#=#+S3yQ1Kf0f1!#=e+I!tP&z!#=\&zQ1Kf2f3!#=\,m7!#=\>!#VZ$i291x!s1$9S3{!#=W&ypB1120!s+$9S3|Q3OQ1KQ3NQ3>O2g01L8S3}!#Ld5!#9i1fT!y4&]O2S3~!#9i>fEQ1Y!#Sn+OOf>Q1^f=Q1`f<!#LdP2?!#7c33dQ3e!|,/!|3,m!#6w'!~}%!#3k,bQ!#:A13]!#7Z&~O2!#Mf$2wQ2y!#7F%40f>Q2O!u'53g00ECS41Q1FQ1HO2S42Q1KQ1RQ1FO2S43Q1C!s4$HO!s?+I!xn+44!s/'5!sN'!s\$6g00EkS47g00FGS48!t,%f1!z=$000i2:2Ha!xM$:S49Q46Q47!si'IO2S4:!t$%!xX$:S4;g00c0f_Q3MO2!sO%f_!s0'!s;-Q3Afa!s6$S4<O2S4=!sn+!z:&Wf`!sF$g02RkS4>!y=$0Q3MQ1RO3S4?O!}A%0faQ3Wg02n8S4@Q3Mg00BiS4!t-'O2Q4<O2O3!#zj'ed!sA$Q2Qg00FkS4Bg02nU!vW+3MO2eO3Q1BQ4=Q1KQ4<!sp&g00RWg02o;fb!u3&CeQ4Cf0Q47Q46f6!|s%i2;1!vT%;!vQ$:!v=$;f7Q2QQ4Bg00GQ!wL'O2Q43eS4DO1Q44p-0!s%%!~8'0g00>0g00H2S4Eg030_g01QPS4F!sC$1SCS4G!s1&lS4HQ!s%'g01TKS4I!#<[%4JO1O2S4KQ!s`'R9!s-&b!t8$!#zk&Q!su$Q4JO2S4LO3!s6'HQ!sr$2S4MO3O3g01Pd!sr'31K!s-%24!wk%!sm,IO2O3!sN%Q!tK'Q4LQ!sl%!sn$Tj!v{&?6S4NQ4EO1!{X$2YS4O!s5$g01UV!v'%[iS4PQ10f2O2f1Q!s2%3O2O4g00I<S4QQ10O1g00\GS4Rg00J>S4S!s;'JiS4Tg00KHS4UQ4Ug00KhS4Vg00\kS4WQ!sQ&Q4TQ!sG$Q!sB$IZS4X!sB:LHS4Y!tk%M3S4Z!vl$RO2S4[g00MVS4\g00]OS4]!sA$!$%^%2S4^!u'$N=S4_O7g00caS4`!t47f5O6O7Q1_Q4UO1Q4R!sK7!s=:g02SeS4a!sY9!uK8Q!uF$Q!uA%!{N%bg00bIS4cQ4[O4Q4_O7O6!t_,!sm@!um%4O2S4dQ4cg01Oa!yE&!sA$4b!sJ'!#{q%!yH$^O3!t7'8!upD!tN@^g00^2S4e!uH'>O2S4f!t+&!t&adQ4e!v1,S4g!suDW!t4Tg02]e!yw%_;S4h!wb,!#7m$iQ12!#Qj$3S4jO2Q4\Q4d!uU'!yh:6!yh1!sK97O6O8!s$'g00N]!sM,VO2S4kg00O?f0f!#lK$PQ33!#?J&g00Q1f!}^$Q33O3dg00Q!xU%Rf1O3O4S4li2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>i2?4__x!#Bi$?i2@4__x2!s4$@i2A4__x!#Ao$Ai2B4__p!sP%Bi2C4__p!sP%Ci2D4__p!sP%D!#6q4Q1B!#:Y%1O2f3O2Q4?g01V4S4m!#Ae%!#9p$2Q3WQ4@Q3Mf4!sP%!#9]&Q1Kf3!z#$!s0%!#o%$!s}%J!sS$8O2f:!#;;-!s+812?!s+$@!s+$A!s+$B!s+$C!s+$Df0Q4mQ1KfgQ1I!#:a$3Afg!}l&n!#71%!s8'Q4nfgf5f6f:fAfEO;i2E7__arith!w$$Ei2F7__sat14!s7$Fi2G!s7&3!s7$Gi2H2z!sT%HQ4mei2I2H!#GI$Ii2J2H0!s2$J!#Gg$i2K!se&2!s7$K!sk%!t&%O2!#H-,!#H:5n0112201!#om$f0O1!sJ-2i2L1N!sO$Lf!zP$>Q2pO1!#kr&qQ!#kI$!#j|I!#jrB!#qu-!#jq$d!#jq631!xq$!#f@$34Q3:Q!#d`+<Q3@f0fZg01LW!s,$NBfZQ42Q45Q49Q4;Q!#Ci$3BO2Q!#C['!s4$!#@&%C!#C[+o!z%&!#Bs$!#CC$3B!#CC+!#C=$!#C:/!se,!#C7$f1Q4DO1S4pQ4of4Q!#?l+Q10Q!#<z%Q!#<s%!#<Z%1O2S4qQ!#<V%!#5=;!#9f9g!#9+-!#5xP!#4Q83O6!#7IGj!#9C&7S4r!tQ,!#74TQ4[!#6_1!tLF!#7Z$iQ1:!#:t+7O8O8Q4kQ4l!{7$<!s+$=!s+$>!#58$!#4l$!#4J&Kf!#??$Q!#45+Bf2Q1Kf1!$A$%S4s!#4k+2!#4'$2!xd$!xf-!#3`0Bf0!#4D%aO2S4tfaf;f?O!~\%Ei2M!}u&5!s7$M!}u-!~%0!sD%!tR%u!#hX0fZO2S4v!#h7$3KQ!#fN%f\f1O3S4w!#f6$f\O2Q!#OzI!#OpB!}h/!#Oo$d!#Oo5S4xQ1TQ!#N3$M!#N35!}O1p!#Hm'!|&8!{xE!y=@f!yj1!|1Cr!#=PB4!#=P$!yuHB012C!#;J,!wU$0O2Q4sf4!yM;!#9{$!#9u$!yL$4f?O!y;%E!y;5!#88BQ3uQ3vQ!#X_-3xf0fZQ!yd-4v!#X+$3{Q3|Q4wQ1Kf\!#<S%LQ1MQ4xQ!#SI8!#ci3<!#cZG!s%<!#dJ15!#ca34y!s93!sC/z!s95{!#d9%4{O2O3S4|g02CT!#ci5!sc$!$B>0p!si%}!sE$yO1S4~Q1nQ4}Q4~!st$50O2S51!#d<%!vA$!{x6S52!#cF/4|O2S5!#CV%!#cF+OO2Q53!#cF24|!#cF@!tL$O4O2S54O!#cF,!s^$54!s^$^Q!#cA-3kf?f0!#mL5!yH$0!$3_%2OQ2eQ4}Q1:Q50O3O3Q1dg02D@Q2NQ1cQ4}Q50!$3@%1cO2O5O4Q!#aE$4xQ!ui%1OQ52!#aE$!zeA!#?w@!#?r+i2N1ri2O1ln10212212N01021112O11125!sX'212NOBQ!$473Q1SQ1TQ!$Op+g033@O2!$<W3!sL$b!sL-4i!sL6!$2o7!s\-2b5!s\6O3ei2P2RR!uP$P!s+$4i2Q2fc!s2$Qi2R1F!s1$Ri2S2t6!s2$Si2T2t5!s2$Ti2U2t4!s2$Ui2V2t!#HE$Vi2W3s1!vv%Wi2X3s1!#@@$Xi2Y2s9!s2$Yi2Z2s8!s2$Zi2[2s7!s2$[i2\2s!t<%\i2]2s!t<%]i2^2s!t<%^i2_2s!t<%_i2`2s!wg%`i2a2a!sn%ai2b2a!sn%bi2c2a!sn%ci2d2a!sn%di2e2a!sn%ei2f2a!sn%fi2g2a!u7%gi2h2s!s2%hi2i2s!uB%ii2j2t!sV%ji2k2t!sJ%ki2l2t!sJ%li2m2tp!s2$mi2n2g!s2%ni2o2s!s2%oi2p2r!#\A$pi2q2rr!s2$qo").
Qed.

Section Case9.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable hops : h_ops (@M St).
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable cl_push : Cl -> Z * nat -> Cl.
Variable wr_ok : St -> Z -> Prop.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Variable hpot : option G -> Z.
Variables (pc_of stack_of : gz_fn -> Z).
Hypothesis GBIND : forall A B (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
Hypothesis LAWS : env_laws bsegs addr env frame client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis PUSH : cl_push_laws addr env frame client cl_live cl_frames cl_push.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis CRED : credit_budget fk_of cr_of.
Hypothesis LV24 : forall fn, (lv_of fn <= 24)%nat.
Hypothesis STKB : forall fn, 0 <= stack_of fn /\ stack_of fn + 368 <= FUZZ_STACK_GZ.
Hypothesis HPOT0 : forall (s : St) (m : mem) (file : Z) (r : option G),
  gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file r -> api_ok r -> 0 <= hpot r.
(** Every env lets its writes through (the instance's [gA_wr_env]; plain HarnessCase's [L_wr_env]). *)
Hypothesis L_wr_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> wr_ok s fd.
(** gzsetparams' entry at the instance's table, and its B contract in the refund form. *)
Hypothesis PC9 : pc_of FGzsetparams = ZA_GZSETPARAMS_P.
(** The write side's credit terms (GzAW.GzCreditA) and deflateParams' constant, which gzsetparams' charge and
    refund read. *)
Variables (crC crK : Z) (crphi : DS -> Z) (crPHI0 crKP : Z).
Hypothesis GZSP : gzsetparams_stmtAr gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
  iblocks env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of crC crK crphi crPHI0 crKP.
(** CR_SETP_A: gzsetparams' charge within the handle's potential, which the amortized
    tally carries, and the table's entry; and its refund covers the potential of the handle it returns. *)
Hypothesis CR_SETP_A : forall f : option G, gz_room f 0 -> api_ok f ->
  cr_flusho crC crK crphi crPHI0 (cr_of FGz_init) f + crKP + cr_of FGz_error <= hpot f + cr_of FGzsetparams.
Hypothesis HPOT_BACK : forall (s : St) (m : mem) (file : Z) (f : option G),
  gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file f -> api_ok f ->
  hpot f <= cr_backo crC crK crphi f.

Local Notation case_stmtA :=
  (case_stmtA gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
     cl_push RT nstep cr_of hpot).

Lemma case9A : case_stmtA 9.
Proof.
  intros k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp b d' ra t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v
    s11v t3 t4 t5 t6 F fc PMc cf HK HB HW FRM ROOM FDO MST HA.
  change (wz (jtP 9)) with (wz 0x86af4) in HA.
  pose proof (hw_call_preA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                cl_push RT fk_of cr_of lv_of hpot stack_of CRED LV24 STKB HPOT0 (1 - k) fs c s0st m00 Σ0 lo usp tp rsav
                sp1 f vsh
                s m Σ r file dp (b :: d') FGzsetparams ltac:(lia) HW)
    as (EN & GZF & MOK & API & SKB & AL & AR & COK & BF & BC & BL).
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & HC & DATA & DRNG & ACC & _ & DPOS & DLO & DLEN & S1 & S2 & S3 & S4
                    & S5 & _ & _ & _ & _ & _ & MI & STK & _).
  destruct HC as ((j0 & j16 & j1 & w8 & FR1 & _) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ERRC0).
  change (hframe m sp1 f (wz file) w8 j0 j16 j1) in FR1.
  pose proof STK as (LO0 & _ & _).
  unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  assert (ROOM0 : gz_room r 0).
  { destruct ROOM as (RM & _). eapply gz_room_monoA; [| exact RM].
    assert (E61 : 2 ^ 61 = 2305843009213693952) by reflexivity. rewrite E61. lia. }
  assert (WRF : wr_okf wr_ok s r) by (intros g _ _; exact (L_wr_env _ _ _ _ _ _ _ _ (proj1 EN))).
  (* the kit's premise, from the case's own operation byte *)
  assert (ZPOS : 0 < zlen (b :: d')) by (unfold zlen; cbn [length]; lia).
  assert (MAIN : forall (pre rest : list Z) (lv st : Z),
    b :: d' = pre ++ rest -> in_int lv -> in_int st ->
    evt bsegs (fun ms => exists a3' : word,
       ms = MS (mkR (wz C9_RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) (wz lv) (wz st) a3' a4 a5
                    a6 a7 (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) (wz (zlen (b :: d'))) s6v
                    (wz JT_P) (wz (dp + zlen pre)) (wz dp) s10v s11v t3 t4 t5 t6)
                F (wz ZA_GZSETPARAMS_P) fc None m (seg_rom bsegs))
      (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 (wz 2147450880) a4 a5 a6 a7
               (wz (zlen d')) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) (wz (zlen (b :: d'))) s6v (wz JT_P)
               (wz (dp + 1)) (wz dp) s10v s11v t3 t4 t5 t6)
          F (wz 0x86af4) fc None m (seg_rom bsegs)) ->
    implMA bsegs node nstep obsF
      (gbind gops (gzsetparams gops gfuel r lv st) (fun x => let (f0, r0) := x in gret gops (f0, r0 <? 0))) s
      (at_joinA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT
         cr_of hpot k (fs ++ [FGzsetparams]) c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh (dp + zlen pre) rest) cf).
  { intros pre rest lv st EPR HLV HST WALK.
    assert (ZPR : 0 < zlen (pre ++ rest)) by (rewrite <- EPR; exact ZPOS).
    rewrite GBIND. rewrite EPR in HW.
    eapply (call_branchEAr addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
              cl_push RT AF nstep Hnobs fk_of cr_of lv_of hpot pc_of stack_of LAWS CLAWS PUSH L_csub CRED LV24 STKB
              HPOT0 FGzsetparams (cr_flusho crC crK crphi crPHI0 (cr_of FGz_init) r + crKP + cr_of FGz_error)
              (fun x => cr_backo crC crK crphi (fst x))
              (gzsetparams gops gfuel r lv st) _ fst (fun x => snd x <? 0) _ _ _ 0 k fs c s0st m00 Σ0 lo
              usp gp tp rsav sp1 f vsh s m Σ r file dp pre rest C9_RA (wz (zlen (b :: d'))) s6v (wz dp) s10v s11v F fc
              PMc _ cf HK ZPR HW FRM ROOM FDO MST HA (GZSP r file lv st HLV HST ROOM0 API) (CR_SETP_A r ROOM0 API)).
    - exact (fun GZ _ x s' m' a0' H =>
               res_api_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r 0 x a0' GZ (proj1 H)).
    - exact (fun x s' m' a0' H => proj2 (proj2 H)).
    - intros x s' m' a0' (H & _).
      destruct (res_api_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r 0 x a0' GZF H)
        as (GZ' & _ & API').
      exact (HPOT_BACK s' m' file (fst x) GZ' API').
    - intros x s' m' a0' (_ & SK & _) SZ. exact (SK SZ).
    - lia.
    - intros [f0 r0]. apply GRET.
    - rewrite PC9. eapply evt_mono; [exact WALK |].
      intros ms (a3' & ->).
      exists t0, t1, t2, (wz lv), (wz st), a3', a4, a5, a6, a7, t3, t4, t5, t6.
      split; [reflexivity |]. split; [| constructor].
      split; [split; [exact GZF | reflexivity] |]. split; [rewrite gzw_wz; reflexivity |].
      split; [rewrite gzw_wz; reflexivity | split; [exact WRF | exact ERRC0]].
    - apply bv_eq; vm_compute; reflexivity.
    - intros [r' rr] s' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' m' (((A0E & _) & RNG & _) & _).
      cbn [fst snd] in A0E, RNG |- *. subst a0'. rewrite gzw_wz.
      apply (c9_walk_ret rr). exact RNG. }
  destruct d' as [|e1 [|e2 d2]].
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op calls_of].
    replace (dp + zlen [b] - zlen (@nil Z)) with (dp + zlen [b]) by (change (zlen (@nil Z)) with 0; lia).
    apply (MAIN [b] [] 1 2); [reflexivity | unfold in_int; lia | unfold in_int; lia |].
    eapply evt_mono;
      [exact (c9_walk_0 sp1 usp f dp (Z.of_nat k) b (wz file) w8 j0 j16 j1 ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v
                s10v s11v t3 t4 t5 t6 F fc m FR1 MI ltac:(lia) ltac:(lia)) |].
    intros ms' <-. exists (wz 2147450880). reflexivity.
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op calls_of].
    replace (dp + zlen [b; e1] - zlen (@nil Z)) with (dp + zlen [b; e1]) by (change (zlen (@nil Z)) with 0; lia).
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    assert (Z1 : 0 < zlen [b; e1]) by (unfold zlen; cbn [length]; lia).
    destruct (ACC Z1 1 ltac:(unfold zlen; cbn [length]; lia)) as (bsh & SHB0 & SHOK).
    pose proof (bytes_at_nth1 bsegs m dp (gz_bytes [b; e1]) 1 (Z_to_bv 8 e1) DATA eq_refl) as BY.
    change (Z.of_nat 1) with 1 in BY.
    apply (MAIN [b; e1] [] e1 2); [reflexivity | unfold in_int; lia | unfold in_int; lia |].
    eapply evt_mono;
      [exact (c9_walk_1 sp1 usp f dp (Z.of_nat k) b e1 bsh (wz file) w8 j0 j16 j1 ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6
                a7 s6v s10v s11v t3 t4 t5 t6 F fc m FR1 MI ltac:(lia) ltac:(lia) ER DPOS
                ltac:(unfold zlen in *; cbn [length] in *; lia) BY SHB0 SHOK) |].
    intros ms' <-. exists (wz 2147450880). reflexivity.
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op calls_of].
    replace (dp + zlen (b :: e1 :: e2 :: d2) - zlen d2) with (dp + zlen [b; e1; e2]) by (unfold zlen; cbn [length]; lia).
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER1. cbv beta in ER1.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail DRNG))) as ER2. cbv beta in ER2.
    assert (Z1 : 0 < zlen (b :: e1 :: e2 :: d2)) by (unfold zlen; cbn [length]; lia).
    destruct (ACC Z1 1 ltac:(unfold zlen; cbn [length]; lia)) as (bsh1 & SHB1 & SHOK1).
    destruct (ACC Z1 2 ltac:(unfold zlen; cbn [length]; lia)) as (bsh2 & SHB2 & SHOK2).
    pose proof (bytes_at_nth1 bsegs m dp (gz_bytes (b :: e1 :: e2 :: d2)) 1 (Z_to_bv 8 e1) DATA eq_refl) as BY1.
    pose proof (bytes_at_nth1 bsegs m dp (gz_bytes (b :: e1 :: e2 :: d2)) 2 (Z_to_bv 8 e2) DATA eq_refl) as BY2.
    change (Z.of_nat 1) with 1 in BY1. change (Z.of_nat 2) with 2 in BY2.
    apply (MAIN [b; e1; e2] d2 e1 e2); [reflexivity | unfold in_int; lia | unfold in_int; lia |].
    eapply evt_mono;
      [exact (c9_walk_2 sp1 usp f dp (Z.of_nat k) b e1 e2 d2 bsh1 bsh2 (wz file) w8 j0 j16 j1 ra gp tp t0 t1 t2 a0 a1
                a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 F fc m FR1 MI ltac:(lia) ltac:(lia) ER1 ER2 DPOS
                ltac:(unfold zlen in *; cbn [length] in *; lia) DLEN BY1 SHB1 SHOK1 BY2 SHB2 SHOK2) |].
    intros ms' (a3' & ->). exists a3'. reflexivity.
Qed.

End Case9.
