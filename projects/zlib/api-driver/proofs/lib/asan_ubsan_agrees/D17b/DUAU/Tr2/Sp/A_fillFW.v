(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET r1 (                    ,                    ,            's APPROVAL       ; retarget          ,          
   a6ae4f0b): PATHS ONLY. retarget_r5 found no literal of the old image (its .rt output was byte-identical); namecheck /
   decscan / codebound clean; addr-audit v3 OK. dsl_fill is BYTE-EQUAL to 11-15 on the AU pin (                    
   asan-ubsan dsl_fill      ). D17b.DU.Sp.H_fill stays (placed in      ; image-free uses only: fb_list, fb_last, xs_eq,
   le1_fill, xorshift_next_range, set_rng_wf, upd_at_app). NOTE ON A NAME: AddrAU.a___asan_memcpy_2 below is NOT memcpy:
   it is the .got slot that holds d___asan_shadow_memory_dynamic_address (AddrAU's datum comment 38ab0d..., =        ),
   the cell dsl_fill loads the shadow base's address from; the walk's load checks it. Nothing else differs. *)
(*                             (      ): over                                                               1 border Require(s) re-pointed at the twin's D17b/ texts, 3 line(s) changed; nothing else differs *)
(*        DRAFT (          ;             's seat s3, lent to the Both/ layer; walker-3): the WALK of dsl_fill on the
   both image, a NEW text of the both layer (no ASan text of this name): the statement [dsl_fill_specA] and its
   proof. The statement's pieces (the entry constant A_DSL_FILLF, the write set fillWA, the post dsl_fill_postA) are
   in Both/DUA/Sp/A_fillF.v. The statement is ROW 1 of                            , written here with WHOLE paths.
   TWO TEMPLATES (the layer's rule 11): DU/Sp/H_fill.dsl_fill_spec / fill_loop give the content (the bytes fb_list
   and the last rng word fb_last; the xorshift and byte lemmas xs_eq, le1_fill; the head-recursive done / rest
   invariant) and the two UBSan checks' "not taken"; DUA/Sp/A27_fillA.a27A_floop (the inline ASan loop this function
   replaces) gives the footprint form and the shadow reasoning (V's rng field behind its shadow byte each round, the
   destination byte's shadow with the partial granule out of line, the shadow facts carried over the stores by the
   munch).
   THE BOTH CODE, by the listing (                                          l.92697-     ):
     +0x00 add sp,-16 ; sd ra,8(sp) ; +0x08 beqz a2 -> +0xb0                          nb = 0: nothing to do
     +0x0c and a3,a0,7 ; bnez -> unimp                                                UBSan check 1: V 8-aligned
     +0x14 li a4,0 ; auipc ; ld a3 (the shadow base's GOT cell) ; add a0,a0,168 ; ld a5,(a3) ; not a6,a1
     +0x2c lui a3 ; srl a7,a0,3 ; add a7,a7,a5 ; add t0,a3,-739 ; mv a3,a1           shadow(V+168) ; 0x4f6cdd1d
     +0x40 lbu t1,(a7) ; bnez -> report                                               LOOP: shadow(V+168)
     +0x48 ld t1,(a0) ; srl ; xor ; sll ; xor ; srl ; xor ; sd t1,(a0)                xorshift, the rng word stored
     +0x68 bltu a6,a4 -> unimp                                                        UBSan check 2: q + i no wrap
     +0x6c srl t2,a3,3 ; add t2,t2,a5 ; lb t2,(t2) ; bnez -> +0xa0                    the byte's shadow
     +0x7c mul t1,t1,t0 ; add a4,1 ; add a2,-1 ; add a3,1 ; srl t1,24 ; sb t1,(a1) ; add a1,1 ; bnez a2 -> +0x40
     +0x9c j +0xb0 ; +0xa0 and t3,a3,7 ; blt t3,t2 -> +0x7c ; (else report)
     +0xb0 ld ra,8(sp) ; add sp,16 ; ret *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import A_u16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.   (* lts_land7, sxb_small, shr3_lit *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32.          (* shz0_munch, shz_munch (qualified) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_fill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_fillF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_A_fillFW () := KReplay.lz_vm "##f3I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00C;9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr27ShadowA3shzC:!syd6DAUImg5psegs!uY25Logic2ex!uQ/!s@-3and!uNt;shz_last_okC9!t%Z3Lib3Arr4u8ro!tor9s!s-$_of!t#uz_bytesC56Stdlib6ZArith6BinInt1Z2le!{U>Z01!s`>t!sB<3add!sC<6shiftr!tE@!|OH!tj=3subC!yw78eq_ind_r!sa=div!sC=pow!{9:q!#3>-!{931K!s[;!u:=?!vE%_div_pow2K!#34:4list01I4!so&9micromega:ZM!s1';!t+%!yj$!}34!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4ki!w_%!tXK!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool!z{4!sF31!t@A=!t@0C!y7<4fin!~x=;div_le_mono!viI5!zh@3!sD@2!zhF8!xcE!}O=!#=]&2!skE3!sIE4!v0I!#3W<6of_na!#7[<6to!sF74Znat5Z2Nat2id!#44A!ua7!#44:2!uGD5Psatz06!sOK!wQ=3nat!sEC1!u2N1!#=@q4nshz!w@9Nat2Z9is_nonneg!#9@9x!#;T>eqb!sC<8eqb_spec!#3#;7reflect!#C:92or00!yk=moduloK!s`;1!s@<2!#=W76!#=W$!t><7div_mod!sc83no!#@B=mul!sC<=mod_pos_bou!tL>!sM$neg!sM25!yW$8PreOmega!#5?%0_r_ext!sL>mod!sL'!{iK4!#3O=3Pol!w7/!#BV53!#5jE7!#4ZD5!y@85False!#K~tSHBC!#7&;lengthI!~X@0!yD3Peano2lt!#JM`Mem3mrd!skd2w!#>-+5Lists4List9nth_error!t0d8bytes_at!vf<3app!sC,!tT%7ListDef6repeatC!#S`?7Z_to_b!#H&+5!|I$8!w1$Nat3Nat4pre!}p33Nat3add!ux7:!xK%_!tj$!sE5=!tf%_!sL%!#?{5;ZifyClasses7rew_iff!~~>ax!sjB5mkrel!#K?8iff_refl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!wX?!#O/6!#:5,7inj_!sIA<inj_pred_max!#9|<max_spec!u$B;!wl&_rev!#4YE6!sJF5!sJF!#B}E7!wV?@!#BY$_!#B@$_eq!vO>6inj_lt!y\87iff_sym!wYC!{-/!xD6;lt_ge_case!#Z@3!#5Q%e!#J0=!#FV&1!}'7@!#4D'_!~u'!sK5>!sK,app1!v+De!~s7sub!zy@!sF/!t#5;inj_sub_!~5/!tq<!}G79SatDivModCZ_div!#C#%!s,&!{Q<>pow_po!#CV&!#;p74True!#B4=:pow!#D>>!sf%1!#8f_9LiaTuning9zify_done!#?lJ5!sOK7!x0?8sub_diag".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* the loop's head (+ 0x40) and the exit (+ 0xb0: ld ra ; add sp,16 ; ret) *)
Definition A_FILL_L : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_fill + 0x40)).
Definition A_FILL_X : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_fill + 0xb0)).

(* A CALLER's LEMMA (ROW 1, difference 6): the contract asks the shadow fact over exactly the bytes it fills. A caller
   that fills a part [P', P' + len') of a block [P, P + len) whose shadow fact it holds gets the part's fact here.
   Image-free but for the segments. (The same fact stands as a local lemma in Both/DUA/Zi/A_uwbodyF.v; this text
   does not stand on the Zi cone, so it carries its own, under its own name.) *)
Lemma fill_shz_sub : forall (m : word -> option byte) (P len P' len' : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len ->
  0 <= P -> P <= P' -> 0 < len' -> P' + len' <= P + len ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P' len'.
Proof.
  ltac2:(KReplay.run1z (kr_t_A_fillFW ()) [] "#0B$p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1g002;Q10Q11Q!sG%9O1S1:O1S1;pB1000g002]S1<Q!s%'g003;S1=g004NS1>f4f3f2O4g005^!sI+68S1?g006SS1@f5f4f0O3g007nS1AQ1>f6g0094S1Bf5!tV$:MS1C!sO'O4O2i201rpB0120g00;fS1Dg00<BS1Ef5O2Q1Df6f4O2g00<`S1FQ1Ef4!s>$g00=<S1Gf6!sO%Gf8f7O2O2Q1=Q1>f:f7f6O4!uV%!s+5f0!u<$?Q1@f7f6f0O3Q!u&%8Q1Bf7O1Q1C!s@'O!tA$!sR$8f7f1!sR+9Q1Bf8!sR%!s@&O4Q1DQ1Ef9!u5%:f8O2Q!u0%!s0$DQ1Gf:!sE%Gf<f;!u'->f;f:!u'A@f:f9f3!tQ+<Q1Bf;!tQ%;f:f4!tQ-<!tQ%=f;O2S1H!tT&;!tT+=!sH%Gf?f>O2!w+$=YS1If@g00>9S1Jg00>WS1KQ!y|'LO2S1M!vZ$Ig00?<S1NQ1GfAf@O2Q1J!sO%2Q!sO%O!sO$!sU%O!yJ%?YS1P!s1%@7S1QfDg00@TS1R!sd$2!t8+S!sj&TO2!wq%g00A1S1UQ1<f0Q1QfE!sX$!{8$VO2S1WO3!wl$U!tm%Q!th%EfD!th/S1X!t#$Q1QQ1XQ!s`%Y!s`1fC!sI'fC!sH&ZO3!t#3CfB!t#1[!t#,[!s]&\O3S1]O2S1^O2O2i211z!{U$1Q!u|$!sS$!st$DfC!st1_Q!uq,!tI'!uj$!s<$WO3S1`!sA+f0Q!u;%!t5$!t02fB!sq0`!sw/!uz$!sC$YO3S1a!sx0!uk$]O2!sz6!u+&BfA!u+1b!t96a!u80C!sH&!vp+f0Q1\O3!t5/g00AKS1c!s\,D!vo&dQ1d!ws0QQ1_!sB&eQ1eO3S1f!t>0B!sD&gQ1gO3S1h!s`-b!sB&iQ1iO3S1jO2S1k!{o$AfS1l!sN$dO2Q1cQ1fQ1kQ!s:&e!s:&hQ1j!s:'gO2!s1'iO2O4O4O4!yD$b!y-$g00B@S1m!s6%g00BiS1ng00CIS1oO1g00D5S1pQ!s3'US1qQ1<!s3$E3S1r!s3+QS1sg00F5S1t!s;'F`S1ug00G?S1vQ1vg00G_S1wg00H?S1x!}%%HjS1y!tq$EO2S1zg00IMS1{Q!s<&LO!#83$J4S1|O7g00JTQ!t3&Q1wO2S1}g00K6f0f2Q1lg00KhS1~g00LHS20O2!v|$!s6$hf0f2O2Q20O3dg00MT!tG%!#5|$S21i224__ffpB2122i238__varmap!s8$3i245__wit!s5$!#5'%!tr$f0i257__arith!sD$5S22O3O6Q1IfB!}>&m!s0$Q!s?+!y@$!s@%!s1%!sA,fD!sZ+D!s?/!{s'3!z51f2!z%$!s6,1!ys$!{6,i!{6'!sI,4Q!#4O/f3Q!#3}/f!{y01!{y+!#8h%!#3#$4f0!sG&6Q1QfG!z}$O3S2!sn-6!}T,HfG!}T/!sT&!sQ,5Q1QfF!s=+!tu'!se'FfE!se6!uL17!sU,IfH!t<:23!t?-!sT&GfF!t'8!uf&K!u3$!uf,9!s`,KfJ!s`6S24!td,9Q1QfJ!uO18!sh,JfI!tJ:!sg':Q1QfK!sg'24!td&OfLfK!td-<Q1QfM!t61!#5t,NfM!v08!#7>&Q!#4,$25!s6$Df0f?O2i262g0pB0126!sQ,O!sQ$!sN%Q1QfR!s6$f0O2S26i273g0'!sZ$7g00N3S27f!s[%!#4A&!#:T&OfNO!#=?328O!}o%<f=Q28O3S29eS2:Q29!sf+fP!sR&;!sR+?Q2;O3S2<eS2=Q2<!t:3SfR!t:/S2>!si&?!si+AQ2?O3S2@eS2AQ2@!t=,T!sR&B!sR+CQ2BO3S2CeS2DQ2CQ1nQ1oO1Q!#63%Q!#6-%Q!#6%%Q1s!#4j+uQ1v!s%$wQ1x!t1$zg00NXS2E!#5S&!wR$FO4Q1|O7S2GQ1}Q21!#4L$!#4@$!#47&FQ1E!sV&Hf0!#4/&Ii286heq_g!s9%8i29!s6%l!s6$9i2:7!sF%'!s7$:i2;!s7%l!s7%;Q!w:%!vl%!v/%!ua&!#Hg$!ug1g00O?S2J!#8&$O]S2KQ1<f2O2S2Lf!v-+O4S2MQ!#96+P;S2N!v89!vO>g00P_S2!#CY$3O2S2PQ1{Q!s7&2!xR+Q!v_+Rg00QBS2SQ1vO1Q2RO8!vq;i2<4__x1!{%$<i2=4__x!#>K$=!ur'Df0f!zp$Df1f2O2!#G@'12<!s+$=f0fTfVfHO!s|%5!wL%!wB%!w7%!w+%O5f>f1O6f@f9O6Q1Df@f>O2S2T!#@n2RfQ!{$1U!}>-f?f0O2i2>2gl!ty$>!se3PfO!se1V!se/0Q1QQ2>!~u%2i2?3!xv$012?Q27Q2VQ!t=$!|d,2V!{z&W!{z+>Q2WO3S2XeS2YQ2X!|N,Q!sR&Z!sR+@Q2ZO3S2[eS2\Q2[!}e3TfS!~y6]!sf+BQ2]O3S2^eS2_Q2^!t:,U!sR&`!sR+DQ2`O3S2aeS2bQ2aQ2I!wT;Q!u/%!ta%!t#%!sY%1!#QF+!~I4!{[$!s+'!{\$4O2S2cf2!{\,f1!sA&!zl$dO4!~w+!{eYQdS2e!t?$PQ2QO3S2f!{h$!s:%!{n%K!xY+g!s9'!tg$hO3S2i!|%&Q!{y'!t?BRGS2j!t'$f!#4R&!ya,kO3S2l!tO$!sJ%iQ2k!#Oc$|O7!|y=!|q%!|i%i2@4__x3!s4$@i2A4__x!sH%A!wE1DQ1G!}6'Gf2f!#>E%D!yQ&!}G$!tl/m!s?&3!#T]$!s?'!}l7!s+$@!s+$Af0fVfWfTfUfGO5!}|L6!}|%>f@O2S2n!}=&!#<F,@!#Jx%7!}X3QfP!u/1o!}X+26!}B+fQQ!s?$!}A-o!{Y&pO!#;T,pO3S2qeS2rQ2q!|,,R!sR&sO!#;=,sO3S2teS2uQ2t!}A3UfT!}A6vO!#;Q,vO3S2weS2xQ2w!t:,!#3%&y!sR+EQ2yO3S2zeS2{Q2z!}A@!u/$!ta%!t#%!sY%!};:M!|`_Q1zQ2EQ!#9#'!{|HQ!#9l%l!{NP!u6'F!#KE$!#9:$Q2m!#9;9UfVfI!#9;E?f2!z=$3!#9;&?O2!yw'GQ1NfB!#U'12|!sB$!w]$0!sJ&C!#WF0O3!#Sp&!z%+!#6\&}O!#7p,}O3S2~eS30Q2~!xm,!#Y+%31!sR+BQ31O3S32eS33Q32!z%3VfU!z%534!sf+DQ34O3S35eS36Q35!t:,W!sR&7!sR+FQ37O3S38eS39Q38!yNE!xZA!#6X$!#55$!#6r$Q2kO3S3:g00RjS3;Q3:!yU'!xvNU!wi,!#5&%!wi+3<Q3<O3!y$2HfGO!s|%5S3=!y%;g00SQS3>g00T1S3?Q2|O1O1g00TQS3@Q2|Q!wu%!wO%!vm%!vG0!#e/%ToS3AQ1og00UOS3Bg00V;S3C!sD%VdS3D!s1%WMS3EQ!s%$g00WlS3FO1O1S3GO1S3HO2S3IQ!s^$Q!sY$Q3GO2S3J!s:1EQ!s]$2S3K!s9'FO2S3LO3S3MO3S3NO3S3Og00XKS3PO2!xA'O3!#=$2Lf!#=31df4!#=%,4!s='c!s=/!#Xy$!#3Q]!#<l+4O1S3QO2S3R!#Eu,K!s%$!#b;'3SO1S3TO2S3U!#4+2!tMW3U!t:$P!srg2QQ1{Q3R!#5lO1z!s[$!{r'S3VO8O8!#5sH!#>;$!#>37!#>#$Q1Df4!#65&!#=g%!#Z%$!|P$!#=y<!s+/!#>,:EfFfHfGf5f6f7O7!#6rA2O6!}t&3>Q3?!tP%Q2]Q2!#eb/O1O1Q2|O3e!sT+g00Y7S3W!#Fd$!sE&S3XeQ3X!#7Z/A!#fU13YQ1!#7Z+2|!#7G'!#N]/!#6R0WfV!#6R5!#HX+EQ3ZO3S3[eS3\Q3!#HX+f!#hk$S3!#HD+GQ3]O3S3^eS3_Q3^g00ZKS3`Q3WfYfXO2S3aO1S3b!w[&3>Q3a!u0%cQ3=i2B4cstr!v_$B!vw;!vm&3Y!vX$3@Q3Y!uV0!tt%!tN$Q3bQ3c!y9'!#>Pp!{b%!|V+S3d!{e+3V!#>%PDf1f0O2S3e!zk0!#F#1!#>?9HfGf7!#>?/B!zQS?Q31!zQ43Y!zQ/Q3W!#Xq$!s@&S3feQ3fg00[0!u='?Q1@fUfT!#tO,XQ1BfUO1Q1C!s@'O4!#F^%0Q1~!#8h$[JS3gfBfDO2S3hfOQ1En010!s#$20000S3iQ1cQ1@fTfSQ3i!t-+WQ1BfT!t-%!sA'O4S3jg00[gS3k!s|%g00\IS3l!#?M&fDO3Q3hO2Q3gfCfEO2S3mQ1~Q!sI+DfFO3Q1@fXfW!tv%f1fS!tg4O3f1!|6'fGO3S3ng00\lS3o!s=&SQ1E!#cN%?!xL$!w'%!#Qu$DfS!s7$K!#NK'1S3pO1S3q!#Kz$Fg00]FS3r!}c&ZfY!}c1VO2S3sfS!sU%@fYfXfTO3fO!tM&T!tM$g00]fS3t!s;&U!tb:U!tb%UQ!tM%S3uQ1FQ3sfUO2O2f0O3i2C2R!#a#$Cf0O1!sj5T!sj%TQ!u9+Q!u4+[fZ!u44fT!#e{&!t<&!sS'\f[!sS5!tp$@f[fZfVO3f0!tK2W!tK%W!tK7_f^!sv/S3v!sy%X!y5$^@!v:&Y!v::!w>$DfY!v:+w!t+0^f]!t+1x!t+%YO2S3yO2Q1cQ3wQ3yf1g00^ZS3zQ1<fN!#7V+Mf0!#7U%>!#j6-`f_!t#1{!xc&|fD!~+'fLQ3|O3Q!sz%M!#8R-!sn+bfa!sn1}!#fa%!#PG$!sQ%!v2&S3~f@!#31+~!sl,af`!sl040!sW%41!y{$_6S42Q!tq&g00_WS4!#z&'V!vx$S44O1S45!s<&40Q1Gg00`0S46Q1VQ41O2Q3rQ!t$&!tp%1!$'~$`MS47!s@'Q2H!wi'EQ3rQ!uG&S4!$$R%48!sg&!se+a4S49!sN'Q1F!ta&2S4:!sp$!s7$!x@+cfb!ua1;!t-&!$$8$Q4!#tG$!t-/[S4=Q!sN&Q44!uo'!v['dfc!sx1!#_5$!v5$!sk+bAS4?Q!sA'!sk+!te+efd!sk1@!sP&@!sk'Q1QQ!s<'!s`/ffe!s`1A!sJ+42!sJ&ifhO!}'3Q!ws+!sJ%jfi!sn1BQ1GQ!x+%1QQ4!#zc$!x4&B!x42Q47!s;'!x/3!t+%kfj!t+1!$$d%4D!xE&D!xE0Q49Q!sI&Q!x58lfk!sv1!#j'%4F!x5&F!x50Q4=Q!sI&!x06mfl!ss1G!x03Q4?Q!s<'!x'5nfm!sf1H!sP&H!x'0H!x'5ofn!s`1I!x'-fn!wo1fo!wX/fo!wW,!s2+!wV-!s:&!wU2fp!vF&J!w>&J!w>3!sH&!w=2fq!s^&K!v~&K!v~3!sH&!v}/fr!vf6!s;'!ve-fs!s9$fs!vM-!s:&!sG&t!v5/w!v52x!v50x!v5-x!v56x!v58y!uU&L!v5&L!v54y!v58z!s^&M!v5&M!v54z!v55{!v57{!v55|!v5%|!v5/|!v5/!#5J&!#uM3|f{!yn/!#IH$4NO!#IH&jQ4NO3S4OeQ4O!#Iq+}!sO&P!sO+lQ4PO3S4QeQ4Q!t42p+01Ap+01!$6654R!si+nQ4RO3S4SeQ4S!si+p+01!$%\$S4T!sR+pQ4TO3S4UeQ4UQ3`Q3W!t4/S4VO1!#K'+4V!t?$!sM+Dp+01CO2S4W!sM0WO1S4X!vG&!s%:3AQ1oQ3B!#W=3EQ3HO1S4YO1S4ZO2S4[Q!#XU&bgS4\!s1%cPS4]!s1%d1S4^!~0+_!sr&4YO2S4`O3S4a!t3&!sb$Q!s]$Q4^Q15!sX%bQ3IO3Q3NO3O3O3Q!#X<@!#Wr&2!#n$%6O2S4c!#n9$!#nZ,5O2S4df3!s;08O2S4ef7!s5&9O2S4f!#XZH!s=9g00dOS4g!#N6UFQ3;Q1z!#e'&6S4h!#eeI!#`'$!#`7$h!#Ye%3pO2S4iO3S4jQ2kO3Q3;!sJ%g00e3S4k!tC'UO3S4lQ2g!#nw-!#Y4A!s=:!u$X!t}%SO2S4m!#zi,!#JW'4nO2S4oO3S4p!u@1Q!u;+!#\Q'3p!yY%qO3S4rQ2P!uKN!u%@4qQ3;Q!#]Ah4pQ1{Q4j!#]Agg!#l/X!s[/S4s!#]A$!#]EVi2D4__x5!s4$Di2E4__x!#qm$Ei2F4__x7!s4$Fi2G4__x8!s4$Gi2H4__x9!s4$HQ!#4H=44g00eVS4t!#8T$S4u!#C?/4f7!#6~0!#;S%f8O!#u{$!#9['!s^16!s^;:O2f!#;{-!#7A$:f9O3Q!#w+$7!#3@$v!sm%9O!#NS$!$L6&Ff5f6!#_j9!#_vC!s+$D!s+$E!s+$F!s+$G!s+$Hf0fMfFp+01Ep+01C!#8D'FfEf~fLfKfRfSfufUO>!#Y1$i2I5cstr!$/6$I!#Y@@i2J2r!x_%Ji2K2q!xq%Ki2L3H1!sW%Li2M3H1!#a]$Mi2N3H16!s3$Ni2O3H1!#ZL$Oi2P3H14!s3$Pi2Q2r!ss%Qi2R2q!yx%Ri2S3H1!t@%Si2T3H1!sL%Ti2U3H1!sM%Ui2V3H1!u9%Vi2W2H!u,%Wi2X2r!sK%Xi2Y2q!sJ%Yi2Z2H!t~%Zi2[2H!t}%[i2\2H!t|%\i2]2H!t{%]i2^2H!tz%^i2_2!vM&_i2`1q!s1$`i2a2H!tx%ai2b2H!tw%bi2c2H!tQ%ci2d2H!sa%di2e1H!s1$ei2f2Eg!s2$!$A`$fO4O3i2g2R!#[z$gi2h2R!$0I$h!#^t$n20!#Z1&12!s/&!sF$ef0O1!sD-!sC%11!sF'ff0O1Q43Q3nO1Q!#Xk&Q1E!#UX8Q1EO!#gs&!#V]5X!#V{$!#MP0!#Ci$!#@Y&EO2S4w!#Sx%!tL$i2i1bi2j1ei2k1nn10212i12!t}%112j1112k!v%$i!w/%!#Ec+1GQ2yg00f3S4xO2S4yO2!sD'GQ4y!#go$gFS4zQ1:Q1CfVfUfOO3O2!tp%RQ1!#\m$7O1S4{O2S4|O2g00gfS4}g00hES4~f0Q!sg+WfVfP!$AM&UQ1;g00h]S50Q1>fYg00ibS51Q1GQ1GQ3]Q!tf$52Q3>f1O!#b7$3g00jfS53!sy&XfWfQO3f1O3!#3N&i2l1i!}}$l!t]$kDS54!#b+%GQ2`!s}$!#b0%!#`&$Q3mfP!#`'5O4fJ!vL&52!v</1GQ1IfYQ1LO2!tt&5Q3>!u`,YfXfR!vI+4|O2Q4}Q!v+1ZfYfSO3O2S56!v/'Q!v&%\Q!u}+1If[!t6,!v%0Q!u|+[fZfTO3S57!v#/!uz'!u-3Z!sv0Q56!ts;57!wq,!th&]!th0\!ux/8!tk:\f[fUO3S59!tk5Q!w`%\Q55!vU&!wX'gfGfIO2fT!w^90!uH&!tD$!t}'9!w6@^f]fW!z</!uI&`!uI0!$Lf$S5:!uL&;!uL:_f^fX!z71!uI&3z!tJ$zQ1:g00lNS5<!s1&kS5=!s1%mJS5>Q19!~4%5?g00n0S5@Q3W!#aB$O1S5AO3S5BQ3A!uS$>Q19!#3'$nQ1:O1S5CO3S5DO3!uc%!v-&!t~$0!u}+pB012kS5Ef1g00nQS5F!vL'BO2S5G!s4'DO2O2S5Hg00nhS5I!sI%Q!t-$6!yU0^!xc/J!yX$H!w=,!ut-Q!ud$Q5?Q!uO%_f^!uO%KO3S5L!u,/!t$%`!t$/M!t$$F!x0+!u}/YO2Q5C!$PG%!ua1f0Q5Kg00oGS5N!tM'K!u;-!v@$Q5FQ5K!t$6X!t$7Q1c!~e'J!|]/!ut%!ub&<!vP&!st-!{2,LfNO2fY!{25!t<%S5O!~g%P!tB+S5Q!}D3!t0%L!t09MfOO2fZ!t0=!#4=$2S5S!{d0c!{d&!w6$!{O4!tB&!x61`f_!sK%S5T!t[9NfPO2f[!t[=!~n$V!|K5S5W!#;7+IQ3x!}D&X!}j&<fLQ5XO3S5YeS5ZQ5Y!sS&5:!sH+NQ5:O3S5[eS5\Q5!$CB,3!#Vv%5!#yi+PQ5]O3S5^eS5_Q5!$C/,c!sR&!$C/+RQ5`O3S5aeS5bQ5ag00oiS5c!{&0d!s]&d!{,&e!z+'!vY$dfcO2S5fO1S5g!$,d,5hO1S5iO2S5j!z1&!yx%eQ1Gg010PS5kQ1EQ1N!sv$!sg$l!#>n+O2!s20!yW%mg010mS5n!#IZ&DQ1<f0i2m1x!|;$m!s9%Q1<g011RS5oQ3eO1i2n1y!sG$n!sM%S5pQ5j!t^'<f0!sd'G!wA$!tg&f0!tR/!#4#&qQ5lO1S5r!#b\,5sO1S5tO2g0120S5uQ!#KW5G!t80!s19G!sS'l!u:%2V!uE+39Q1G!#Ci$!$pL$o1m!s]$o!th'vQ5e!uG$!yW%eO2Q5iQ5tg013]S5wQ4}!t],3>Q3>!tU:4}!sj&!#6x&!vT'xQ5hQ5sQ5u!~%$}!sx/g014BS5y!t$&3>!xW%4bS5zQ5gQ5rQ!tQ%!sZ+5@!sO&5qg015ES5{Q5fQ5l!u8'lO2O!$4Q'!#EN+!{7%!wC,|OBO<OBQ4|Q4|!sE&!yG%}!#FB%!s@$O3eS5~O<f4O4S60Q5m!#^?$!#o@$S61O1S6!#FP'>Q61!t,$63!sM&ffeO2S64O1S65!sM-!s7$6O2S67g015mS68!{?,3WfgffO2S69O1S6:!u--6;O2Q3o!#dD&EQ6!$YT'!zA&6;O2S6<Q6;!$]8'DQ6;!#HH%!sO$6<Q1E!#>B%!|_/3WfhfgO2S6=O1S6>!{0/S6?Q!z^5!#`V14aQ3O!#_&I!#_0&5Q4dO4!$NE2d!$8-h5O2S6@Q3;Q2g!#XOg!#[x&4nO1S6AO2S6B!t,$!$7qg6@Q1{Q6B!#Xy&6C!su`!$83$!#^8%gQ2Q!#]6'!$8sN2f!#]k'!#ZSX!s+$DQ!yT3UQ1<f3f!$d7+5!${o$D!#Ww$!|;&1Gf5f4!#8&$!s7'4f5O2!#XA?!#X;=f0fWfYQ1Ifj!#:C$6DQ4xQ1Ifh!s6&Ef6f8fHfAO!#UN$5i2p2z!#T^$!$n$$^!s+$!#X,%i2q3UL!#T6$!#Tl$!$6-61cQ5QQ5WQ1PQ4}Q5FQ!#EL+OO2S6FO2Q5E!sE'A!#FK1!#D2-5R!#Cx5Q!#>F$!#>&$!#=[$!#=5%16OS6G!#=5/b!#E9,6H!#=2/bfaO2S6IO1S6J!#=2,6KO1S6!v>$M!#=2-6H!tr$!#3L,!sb%N!#3C0O!#4r-PO2S6Q!sl%!#=-2!#9O&DQ5pQ6MQ6QQ!#;`^5vQ6H!ts$lQ1<Q6HO2Q6LQ6PQ!#:yM5xQ6K!sZ$!#:a5Q!#:\0Q5zQ6JQ6O!#:W=Q5{Q6IQ6N!td'N!#:R7!#:B15}O<Q!#9y$62Q63Q65Q67Q!#9/1efdO2S6R!sn,O2S6S!#9+2S!#9+2SO2S6TQ6S!#9+-S!#9+/T!#9+566!xV1!sP%!ta1ifhO2S6VO1S6W!td/X!td3X!td3XO2S6YQ6X!td/X!td0Y!#:j;jfiO2S6ZO1S6[!tF/\O2S6]Q1<p-0!s%%Q!yw6!s%1!#t`>!s%'4!t9$^O1S6_O1S6`O1S6aO1S6bO2S6c!#t70!#tY&6!}#$dO3S6e!t+06`O2S6f!s:1_O2S6g!s:1^O2S6h!t+34[O3S6i!tC4IO3S6j!#uG'!s$%S6k!#=N&!u`2!u,+!tl+!ta+!tV+!tK+!t=,`!s8'jQ3MO3S6l!t=1m!t=46m!s73k!#?/1!s$%!#w9=!$fb3:O2S6nf;!$o@,6o!s5/!#w`-!s+-4ff5!sZ/pf;!s~0;O2S6qf7!so0!#x<&4cf;Q4e!#x$Gg017:S6r!sB;^S6s!sB:8BS6t!sB7f=O6S6u!#@XGKQ12Q3SO1S6v!|'%wQ3;!#v2&!sJ+!#{r$6x!$YD$6y!#>P&7Q!tm9!#@uAyQ1{!#yt+S6z!sVBw!#zL/S6{!tI$!#AQA!vs9!u#;!vi:>O6S6|!#ulC!vQ32Q3Q!vQ%}!vQ&~!u3'70!vT=!tS:?O6S71!tSG!vB,72O7S73!#Fnbe!s+-h!$_7%e!wZ&2k!}E%{g018f!un$!$n2$SO2Q18O3S74!#G<f3R!v~$h!#I7mK!#I7$75O2S76!#I7m}!#~n+!y#%4qQ76O3S77!$p|-S7!#~_`6x!t633UQ3RO3S79!t61:!t6`76Q1{Q4q!v:g4qQ1{!$$c5!z?Gf!#L4,kO3S7;!z7$Q!yw+!$#9+!#Kl`!s+$E!s+$F!s+$G!s+$Hi2r5__x1!#DA$ri2s!s5$!#vC$si2t4__p!s4%ti2u4__p!#Hg$ui2v4__p!#t_$v!#?XNoQ1?f;!#M3%:Q1Nf8!#@T,7<!#AJ,7!#up%7=!sU,EO3S7>O2!#BC&f!sB'3Q1Nf!#VS,!sn&f>!sF,!sb$?!#N4'G!#NE$!sN$Gf!#Y>-7@!#gD'!sb$7f6!#O6':f4!s2+>!sk$N!%KE$!sf/A!sI4;f:!sI/!#Oy$=f>!tZ$f?f=!tc/9f:O2S7BQ1Gf;!s~/C!#M4'1!$%N@!#PQU!s+$!$%f5!s+$r!s+$s!s+$t!s+$u!s+$v!#qd$6\!#F<%!#Fp$\!s1+!#F5'lfkO2S7DO1S7E!uI/FO2f1Q6[Q7EfXfYfZf[Q1Ifl!#Qm$7Gf3Q4xQ6Df2f4f7f8f:fFfGfHfIOG!#R#&w2z!$#k$w!s+$]!#R3:!#R+$O4!#R-<!#lj,5FQ5AQ6F!#QK,eQ5GQ!#n9+AO3O6Q5PQ!#pa+O!s9$4}Q5S!#p=0V!#te'2f0!#o7-!#qj'TO2!s1'UO2O2S7H!t#'TQ5U!t#%~f1Q7H!#qB@af`O2O1S7I!#sF&4~f3!#p~9!#lG+PfRO2f]!#lG:O!%Jw+kf0Q7I!v#,!t7$!tk$2Q5FQ7I!t5?OfQO2f\!t5A!#UB-!#lR+4A!y'&J!}P+TQ7JO3S7KeQ7K!#lO+g!sO&L!sO+VQ7LO3S7MeQ7MQ6G!#N#%!|~%W!#V3$7!#kG$FQ3?Q1NfUfWO2S7OO1S7Pf7O2S7QO1S7RO2S7S!sa&U!#}R'7!{6%T!~Y'Q1GQ7N!#VF+7OO2S7U!sQ-VO2S7WQ!sY$!#V0+U!#9+%!#Tc,!s9+Q1<Q5!$a6&1f0O3O!#7E$!#l<%Q7SQ7W!#VZb7N!u/$!vk$7NO2Q7RQ7V!#VZQ7Q!sZ$!#VZH7PQ7UQ5wQ1<!sP,3?!sy/!t:$!vi%!|O+mS7Xg019IS7YQ7OQ7!$Jf&7OO2O<f7!w3&!#l2+!w@&Z!#W&%7TQ7T!sZ'TO2O<Q5cQ4~f7!#\&%64O1S7[!#[y,7!#53%!t$'GQ6U!#V+/7]Q5n!u<&4~!u-$Fg01:6S7^!t`,7ZQ7\!ut$qQ66O1S7_!sl,!vUL[Q7_!#Z1B4Q66!#Z1&6!#Z1=f4O4Q7]Q!#uK1i!|Y&!$0&$S7a!#5r&@Q6VO1S7b!v;/cO1S7dO2S7e!#_6-7a!vG$Y!#8G-f!#t{&7g!#^n@7e!si'!zg1qQ6WO1S7h!s|/iO1S7j!va%!{j`a!t@$!y0%aO2Q7dQ7j!{jScQ7i!x;LbQ7h!x;CVQ6W!x;'WO2O<S7k!x>8S7l!#_L-~O<f9O4Q7gQ3`f9O!$QQ+f9O!$Qw%6!$R7+6W!s9%!#=F$!#yB$EQ7EO2S7n!#^H'fZf\O2S7o!#^01!s7$!#5Z$!#5Q%oO2S7pQ7o!#Cd-o!#^0-7p!#^04f[f]O2S7qO2S7r!uj$!#_j0ofnO2S7sO1S7t!xt/uO2S7v!tc1u!tc3!sK$wQ7u!tc/u!tc0w!tc+S7x!#_p2pf!uM$yO1S7z!tL/{O2S7|!sg$vQ7xQ!s2$!#GDA!#]62!#\j-LO3S7}!#]`94[!#\y$7~!sE27}!#\W5!#td=!#[;%f4Q4cO4!#\g14ff9!#tz,9!#\ZDe!sW0!#\f,!#\@'!t?'9!#\m%7O2S80!$UQH!#XUg;O6!#XRL4mQ2PO3S81!#[m`81!#[m/Q72!#[=F!#TNT4m!%85%!#UXg!#TH36B!v,$!t0l!#SN$!#xs'!#X]`PQ1{Q4m!#TBYi!$X--!$X4%m!#[l%h!$Ws,!#TBx!s+$t!#34BoQ1?f9!#D7%2Q1Nf4f0O2S8!%_h+DQ82!#4{,f!$fk$S8!$@t+<f9Q!#QT$7!$S<$!#QT-!sF22!sF3Df9!%w0%f4f!%^7'Q!#S\&6O2Q4vO2!s7&9f6O2f8!$U$+!#QZutf0!#Q+'fafc!#U{$>Q3WfrfqO2S84O1S85!s:&tfsO2S86O1S87f`fbfaQ3>fCO1f5Q4xfcf6fNfOfQfRO?!#Px&x2z!$Qq$x!s+$\!s+$!#Q+5i2y5cst!$Rv%y!s+$!#Q;/i2z3Hi!#|N$z!#QH>!vt'!$8|'!#Kc$Q!%6~$f!$N1'GQ6HQ3>f!wg&S88eQ88!$}O$!#CT+e!#CT$89!$IY+!sx'RfT!sx$4O2S8:O1O2S8;!sc$!$>Q,gQ51f0!$>D=gO3!#O^8!t,$f_!#O^;3f5O3S8<O!%I0'P!tE$!$?R96RO1S8=O3S8>!$C+/^!$?/&8?O3S8@Q8:O3Q1!vh%;f0Q8<O3i2{1!$8;${!#Pm,;!v;&A!|-+QQ8AO3S8BeS8CQ8B!$6M&d!sH+SQ5dO3S8DeS8EQ8D!su,!$Tk$gffO!$nX38F!sf+UQ8FO3S8GeS8HQ8G!#Cc&!}n,WQ6!}n$IeS8JQ8I!#Qs%4}Q7b!x%&WfXO2S8KO1S8L!#Q6'6Y!#@@%8KO2S8M!#Pt$!#E1%UQ4}O1Q3!#^]%O1!#EM$g01:X!sf&!$Cz$!$:X&!s|$4}!#Q+$g01;5!$<0%!wv%!$>M&8NQ7bQ6YQ7kQ8LQ8M!#O<C7XQ7YQ8KQ8!#To&8KO2O<!#NJ'8!#K5&9O1S8O!#K5,8PO!#NJ&8O!#NJ$<!#NJ/8Q!#NJ4Q7^f8!sY+!#P#&8!sw%RQ8P!#J{&:O1S8S!#NTT8OQ8S!#I?B9Q6:!xZ':!#NT>5O4S8TQ8Q!#NW/6D!#NM$8UQ!#NM+ZO1S8V!v>/WO1S8!y2$Y!#NM-8U!sj$]!vJ/!#NJ$8Z!#NJ@8Y!sf'!#NJ3[O1S8!$#x-8\O1S8]!#NJd8U!t@$!y2%UO2Q8XQ8]!#NJQ8WQ8\!x1LVQ8[!x1CZQ6!$J_&6[O2O<S8^!$-mC~O<f:O4S8_Q8ZQ3`f:O!#NJ,!#6u%`Q3`!x=&a!#NP&[O2S8b!$Aw%mflO2S8cO1S8d!se+Q!s7%eO2S8f!#Nd+\f]O2S8gO2S8h!#M&/8gO!#M&0!sK%iQ8g!#?,-g!#M&-8i!#M&+8j!#Nj+]f^O2S8kO2S8!v2%!tN$7{O2S8m!#NI0{!st+7|Q7{!#N>-{!#N>/|!t:-n!#N>2qfpO2!w1,!sL%o!tr$mQ8nQ!s2%!s%2!#MT2`!$+x3JO3S8p!#N4$8q!#N4:!$|-&3J!sP&rO3S8s!#Na;!sS%I!t6-KO3S8tO!$|L&S8u!s^&!s/+!tt58pQ3M!sY+!tc@!sV%t!tl&v!s[=[Q8sO3S8w!u2D3KO!$~J4!s$1!%WnC!#P'$df3!#P'95!sO'c!s=/!#Oyt!#J&?!%e%$!$+?'S8x!#K7C3;Q!$+oE!$+BB!so%!$$~+8y!$+Bt!upF79!tO+!u#CQQ3;!sV,!#RrY79!#Rr0!tAF!vB-!$/^G!#~q,!wHF!$}-+8|!$IUn!#5\-1Nf4!#;t-!%hf+0Q8}!#6~-}!#O,-0!#^f+!st3f3O2S8~!sQ+2Q8~!sn/~!sn%!#Oh/6Q!#OH$5!%\m1!#Oh&3f4!#Nq9!$Jl?!#7I%uftO2S90O1S91fcfdf5f3f4f6fPO!#L\$!#w^$!#MdA!s+$!#M[5!s+$!#MTA4}Q8=!#GN%S!#LQ$S9!uV$!#In'!&/v%93!v4+RQ93O3S94eQ94!#?`&9!sE+TQ89O3S95eQ95!#Ih2hfgO!#Ih39!$q}&<fVQ96O3S97eS98Q97!#h3&!$b'+XQ7`O3S99eS9:Q99!#Ih+5@Q6=O1S9;!uH&VfWO2S9<O1S9=!#Ip+?!#;r%9<O2S9>!#IpA8NQ9;!s[$!#A#@=Q6>!#A#&>O2O<Q9=Q9>!#IXI9<Q9!%={&9<!#IX+!wj&V!uH&XfYO2S9?O1S9@!uH,]!uH'?O2O3S9A!uHC!#CI$8^Q9@Q7XQ9?O1!twK?Q9?!tw'?!tw%f4O4Q9A!#KX%:Q7cO!#K@&:O1Q7fO2S9B!#K38:!sL'!#K3':!y/$!#m4$7lO<f7O4Q9B!#IX/7G!#IX$9CQ!#IX'7DO1S9D!#IX,9EO1S9FO2S9G!#IX-9CQ!#yo+!&=y/!#I`&9H!#I`@9G!sn'!#I`27!tB$I!#4j,9JO1S9K!#I`d9C!t@$!wA%CO2Q9FQ9K!#I`Q9EQ9J!#I`J9DQ9I!{_B7DQ7E!}]'E!$QLG~O<f<O4Q9HQ3`f<O!#IZ,<!xk%mQ7nQ3`Q7s!sC+7tO2Q8hQ8jQ!#Gi$!#FF-!#oa'87!w@/L!#8V19!$%%'!|?'LO2S9MQ9L!#8Y,9L!#H5-9M!#q24Q9!#H#09N!tS/fdfeO2S9OO2S9P!tO1O!tO3!sK$QQ9O!tO/O!tO0Q!#I^+9R!#Jr+ef!|f$SO2S9T!$QP'Q!yx6!s%-!#pX2i!#F?,L!#H=+9U!#Fi;6j!#G\$9VO3S9W!sV&X!sV<4`Q9V!t$-Y!#r+;4`Q!#Ii-9Z!t|?!#I',S9[!tL66l!sE+\!tA?!#I-,S9]!sP&!s/?!st'!tD+!tw+!uR+!v,+!vf+!s/,X!sS4Z!sw4\!tUF!t^[!#Kb9!s$S!#v&7!#tc&!#uu1ef:!#L3,:!#v4+!s=-S9^!#v,;80!#M$-S9_f:!$lp$:!#L~+!s1'6nf6!sR/`!#M6v!#IoC!%H}'T!#47$a!#J#I!#w29<!#w2B!t/%!#Im+9bO7S9c!#M4r!#OQC!$R%'!un&d!#Oa1S9e!uq<!$V|A!sr%!uY-f!#Od~!#Od;!$TD+9g!#RVG~!#Od`6~!$XG09hQ!#RV~!#RV>7!#Q8M!sS+O7S9i!#RVX7!#RV0!#R%H!yZF9a!sy'!#RuB!$Sx+!#RH&!#zs{!&sh$t!s+$u!#=aH!#R?03f2O2S9jO2S9k!#MB%9Q9j!#?>%f:!s:+1EO3S9lO2S9m!#S/4!#Aw/n!#N5'9Q9n!sq'<Q!sd%o!sd59!sd/pO2S9q!sg&2Q9p!#@r-pQ1EO2S9r!#Sy&!sp28f7O2S9sO2S9!%{G&4Q9sO3O2S9u!sm's!#UU-4!uR&v!#Tr,<f!#Oa'f!&0N&:f9O2S9w!#U%-S9x!sL&6!&&v$1!$OY~!$OY$!$OS%!%B3%!#f9&yfxO2S9yO1S9!$5Q-9!#f}&DQ1Nfg!%rQ$EO2f1f3!sa&wfvO2S9|O1S9}Q9zfefffgfhf7f5f2f4f6f8f>fSO!#Uz$5i2|2z!%PI$|!s+$[!s+$!#Vp_i2}3HN!#}S$}!#V}C5g!#|P'S!%;H%!$zn$!$JE&V!#W;$~Q4!%04$!#{<8f0O3S:0Q3!#{3,a!#{3&:1O3Q7Q!#},:7[!#},:TfVO2fa!%<=;:2O3f7O3!#x5%k!u1&92!t{AQ9=O3S:3Q!tg9:0Q!t#3g01;Xf6Q9!|7&4~!s3&g01<@S:4Q92f6O!sD,7!v^&TfU!v^$:5O2Q:4Q:5f!&G1&!tj:8LO3S:6!vh0b!$#n'!$%H+VfXO2S:7O1S:8f8O2S:9!w$;9~!w$;UfWO2fb!$%/=8!s+$0!#{2$9~O2!$%20!t1+@O3S::!tn,WfYO2O1!~H$:;O3S:<!$$w-!w706!tk9!si$fd!tk>:!wi+{!te0:3f9O3S:=!tA+!t~3!ts%YfZ!we%>O3S:?!u4,X!s?%f:O2S:@O3!&,;'!t6&g01<ZS:!u+%?O2S:B!uT5:6!to6!sO-Q:B!s~/l!s9%O2S:CQ:=g01=<S:D!w#'=f9Q!#_z$!#_^$!#aY+!&uG$S:!#7/+ZQ:EO3S:FeS:GQ:F!sS+fm!sR&H!sR+\Q:HO3S:IeS:JQ:IQ6GQ4~f!#bu&Zf[O2S:KO1S:!s`$M!#\I%=O1!#Rk%:KO2S:NO2S:O!#\T8=!sW'!#\T'=O1O2S:PQ:LQ:N!#^;I:KQ:!$&f&:KO2O<S:Q!#`7$:MQ!tKD!t<%7XQ!uD%RQ:Q!%=}%:S!sd$!#`~&5@!#zL$:T!u{&[f\O2S:UO1S:V!#a-'!#W5'8e!#]Y/!v4&UO2O3S:W!#aCB:TQ5qQ8e!#a:$!#[1=8c!t8$!#Yt$eO2O<Q:V!uF$U!#avK:UQ:!$$=&!tp$<O<f8O4S:XQ:W!uy07yO1S:Y!uy&^f_O2S:ZO1S:[O3S:\!u|&7|!ug'Z!ug%]!ugDYQ5qQ7z!ugD7yQ7z!#]r&z!ug%[!ug$Z!ugMZQ:Z!ug'Z!ug%S:^f:O4S:_Q:]!#de%@!#cM&sO1S:`!#cM,:aO!#d}&@O1Q1GQ7!#@H-2S:b!z79@!sY+!{\'@O1O2Q:a!#c3&tO1S:c!#kV,!#aOI:`Q:c!v[CsQ7!&ak&7t!$1<>=O4S:dQ:b!$Xm2r!%9',:!%O7,84O1S:f!vB/gO1S:hO2S:i!#fi-:e!#fi+1NQ85!|70!#B:+:j!#fy&:k!#fy@:i!s~'!#fy285O1S:!%P',S:mO1S:n!#fyd:e!t@$!y[%eO2Q:hQ:n!#fyQ:gQ:m!xPLfQ:l!~nC4!vo$!~n%5!xP<S:o!#f|2BO4S:pQ:kQ3`fBO!#g#,B!vW%qQ3`!xU&r!sC&85O2S:sQ3`Q90O1S:t!s?&9!sX$u!#eV+bfcO2S:vO2S:w!#Jv/:!&hm'!#3:&!sK$xQ:v!#Kb,:v!#eV-:x!#eV+:y!#eV+cfdO2S:zO2S:{Q1!$Y63xfwO2S:|O1S:}!y'/~O2S;0!tf1~!tf3!sK$1Q:!#zB-:~!tf/;1!tf,;!#8C&9{O2S;3!sF$0Q;2Q!s2%!v9+jfkO2S;4O2S;5!tQ0;4!tQ2!sK%6Q;4!tQ-;4!tQ06!tQ-7!v9,kflO2S;8O2S;9!y|,!&T8T4s!#T0'4s!&jfQ!&de&F!&|y=7Q3>fNO1f@O!&SP-!#Lzk!s+$}i2~4HN'!#M%$~i303L!$Kc$30!#M6<S;:O5O6Q:<Q!#Bb+@Q:;!#Bc/!#B<$!#An,!#Dq%7qO1S;;f=O2S;<Q3?Q8gO1S;=!#9A$1GQ7r!#A=+;>Q8iO2!#9<7Q;<Q;>!#3=J;;Q7r!#;`I7qQ7!&t0&7qO2O<!#Aa-OBQ;=Q8i!ssJ8gQ8g!#4:&g!#|/%!#B5$!#?@$!#<Z$!#9]$!#4%/:qQ:rQ:sQ:tQ:uQ9PQ9RQ9TQ!|E/efgO2S;?!#WM1;?!|B3?O2S;@Q;?!|B/?!|B0@!#sV4fffh!#:/$!#3L3zfy!$<v0S;AO2S;B!tW1A!tW3!sK$CQ;A!tW/A!tW0C!}s-D!#;j+!tF%{fzO2S;EO1S;F!#?T/;G!sd$BQ;DQ!s2&5Q;7Q!~H$!%-''!%--G1!%FcB6bO1S;HO1S;IO1S;JO2S;K!#q|&gQ4`O3S;L!#qv&;M!sv<;JO1S;NO2S;OQ!sX-P!sX=NO1S;QO2S;R!sX/S!sX&!sa+!s/,!sA5M!sJ<!t?6QO1S;TO2S;U!t?/V!t,4!s/+V!tH<!t,+;O!s/'!vV'!%J'1;IO2S;WO3S;X!ta0;HO2S;Y!#vQ+!w=&j!sL'J!$BF$;ZO3O3S;[!#rz'!$@z6!so+6d!tV36fO3S;\!s7-hO3S;]!s}%^!v#+_!sz4WQ!sE-`!sE4R!uz3!t0+;!u/$a!sn-!u4BW!sh4YO3S;b!uK'f!u'&c!si+S;d!sl4U!sU'!%LP&;\!s~'`Q8rO3S;e!ul%f!tW;R!si?!%Mx&S;g!wMC!w3,cO3S;hQ!u10i!yf'i!yf6!t'=RQ!u/3!u{6R!vi4OO3S;!ym';KQ6i!wQ5!xM+!xu6!{I+!x?-!sj1!#{<~!#zI1<Q6qO4f<!%h3&!#{Q1!&yI,S;kf<Q4c!#{?;!#|>&!%Oj&<O2S;l!t'$!$rP4!#|D'!sC/<!#{]+!s=-S;m!$Im~!$Im=!%Ky/6O2S;n!#y+,pO1S;oO2S;pO3S;!%D2&S;r!#{EF!sV+!#|N=|Q9b!#v<~!#v<;!%R=1!%Nj%;s!%E3$;t!ua+!%SKH2Q6A!sh%v!uq$t!uqD!%O4B!so%!#y_+;w!vFu!#{yC!v='!uS'x!#|1I9h!uSBx!uS2y!xs~!xsC;p!u_&6vO2S;zO3S;{!th+|!$#<F!sV+O7S;}!$+|Q@O6S;~!$#,~!$#,>!${$'!uo$<0!uo'<!%VlG!sV+O7S<2!uoRAO6!$~Pf!%tR%Q!$#+I!zWF!%xxh!}x%!$$lK!w4AQQ2E!srj!%%x-<0!%V&/<3!uhan!%z[0<4!sua!xG$;p!su+5!su+!vKAf!{?$!x3'S<6O8!s$9!$+g{si315__x12pB013!%Um%!s+$u!s+$vi324__p!t9$32!#NfT!$&|06f5O2S<7O2S<8!#P_$f9Q<7O3O2Q!$+G,!$+,';!$+,+!%UL';!$'5$<9!$+-,!sW+=!$+^,9r!s;+!$Z>:8f6O2S<:O2S<!%Wg&3Q<:!tB'AQ!%V[%!t5&!$,%&6!$,%%Q1?fC!s:+!tf%<!#TB$DQ1Ef!$Va+Af8!$,#'Af@O3Q1Ff9f!$zv+@!$,<%!'yq%!#Tg'<=O3S<>Q2TQ2n!#Y|$f<f=O2S<?f>!%V6]!$,mrspB1!yZ$!%VN2!s>$2!$-,&fofpO2S<@!$,m-n!s:%A!s:-!#VP$p+01@f~O2O1S<B!#n1,1EO2S<C!sf&mfnO2S<D!s=&Ef5f3f1Q<B!sl,Bp+01AO2O1fmfnfofpf9Q3>fPO1f7!$-d':f=f@fAfBf\f^f_OL!|x$5i332z8pB213!}2%Z!s+$!#a$q!s+$~p!#`qB<FO5O6!$#r0!$%_9VfXO2fc!$,a;<GO3f9O3g01=aS<H!sr&<Gf9!$,l&=Q4}Q4~f:!%X2+Q;:!%Ue%:3O2!%V3+9=O3O6!tk5!&HB0c!tK+IO3Q:;O3Q!tG&:Q<IQ:;!tH'@!tH%Q:@!tI-<!%YS&::!tI0@!tI'i342LipB0134f0O1Q:4Q9~f8O2!#d1>!%&#$=Q:!%'2+!#b2&N!$`9C!#}B2:NQ!#}w'4Q:L!%a@&:N!#dk+<J!s{,:4!sv$Dg01>DS<K!sj$RQ:Q!#c`/!$^/$<J!#bxQ:wQ:yQ!#n&$!#lK-!s20!#_qZ!#SY1!%|V+!%|M-LO3S<!s'$M!#V$&<N!sa4!%}B'!%GM,8pO3O3S<!&<Y&S<!#]?36dQ!sE-Q!s}6!tD-R!sE4c!u03;]Q3I!#Te%!#]#@!u#'!#Xa+gO3S<S!sf;;e!tT&T!ur<<S!sz'[!${;$<U!so+S<!#`E&!s/,T!s/3!v5/!t~&\Q!sk-!sV'!v#'!vO+!vw+<N!#XDJ!#W|C!#W-&;!#X%$!&$[,!#X-4!sC/;!#W;+!&%F-<W!#X@59_f;!#Y%$!&%-'cf;Q!$T/~!$T/<!#Gq$!$SwFuQ;wO7S<X!#S2~!#S26!$Rz%!#RzD6|Q!$RJv!$TzB!#Z2$!$}ME71!#Z2`!$P,<;~!$O[f!&x[%e!w;&!%Mjj!#]J%v!#JS'Y!sua!x}$!#QKK!'Q+,!$QQ0!#Kl~2sp!#K]3p!#KUU!#I9%!$Q\&:!$Q\,;Q!%yv-!#J=%7<O2S<Z!#Km'!%zf$S<[!%zA$9l!sX-!sM+;!sM+\Q1?f?Q!#Km+9u!#Jp$!$P6&Ff4Q7@O2S<]!sc&>f?!#JB'>f7O3Q1D!$QH$!s;&8f9!$P2K!#IOq!#II<;8!#I+$!#H[&!#xY%}f|!#I+$^!#I+1Q<Ef1f5f3Q<^Q<Bfkflfmfn!$&4+!#HZ&=f>f?f@!%xb&!s+$!#H@~!#H@;!#DL%9Q!$}f$PQ4}Q8L!#G>%0Q8W!$LT%>!$+i$!$LT<;=O!#Hw/fg!$IK'S<_Q5FQ;;!'%Z$!sf9:LO!#I_9!%f5$<`fg!#Ib<aO3f2O!&eY$134i352Hi!s2$!',=$lQ4~Q8L!$|7$:4Q9@Q9@O!$Lh0!tK8Yf[O2S<bff!tK=cg01>fS<dQ:!&jb&:?O2S<e!%-X$!$Kw0!v''Q:LO2O3S<f!$KQ04}!sm$!$RM&<f!s^'aQ<dQ:L!%L4$!$S#13F!sX8f0!sP-3k!uD%!'Z:+Yf[O3Q<bO2Q<`!'ZT/[f]!}e&!x]:!$Dq$_!%}R%<gO3S<h!xn0j!v>+i!$RD-^f`O2S<jO1Q3?Q8kO1S<kO2S<lO3S<mQ:!wL3f1fj!wB6O2!'[y,\f^O3S<n!x>0<iQ<dQ<l!wY&<hO2S<o!wY0f0!t>/f!tV$pO2S<q!wX2<g!v~,!yD/<p!uZ$Q<d!uX,_faO2O1Q:!yP$r!wv%Q!sy+k!$ON,I!$Nz$<!'~b+]Q<sO3S<teS<uQ<!'~b+fp!sR&!'~N+_Q<vO3S<weS<xQ<!'~N+!%29%sfrO!%293<!'~b+aQ<yO3S<zeS<{Q<z!t:,t!sR&!&2r+cQ<|O3S<}eS<~Q<}!%2C+3F!ut0bfdO2S=0O1S=1!s:&afbO2S=2O1S=3O2S=4Q3?Q:zO1S=5O2S=!&3v'Q1E!$0F+!$E>'=0O2S=!$;U&=2O2S=8O2S=9Q:{O!s5$:!%3;D3FQ1EQ4wQ=6Q=:Q!&iA9?=S=;!$7',!s@$!$3]'!%VB$!#T_$!&kE%g01?]Q=4Q=9!$7zJ=1Q=7!$7,I=0Q=0!w`&=0O2O<Q=3Q=8!seK2Q=!&t5&=2O2O<S=<OBS==Q=5Q:{!$N2JzQ:!y6':z!sm%>OB!#U_'=3Q=3!#U`$=8Q!wc%?!#U\4Q<KQ=3Q7XQ!x{%@Q=!uE%@Q=!$Qm&=AQ=?!$Th06O1S=B!yJ$vO1S=C!yE+9MQ:xO3S=D!xlC=BQ5qQ87!$TBD6Q8!%;+&87!w7%CQ7X!tJ$!vMKvQ:v!vM'v!$TB%?O4S=EQ=D!uS09|O1S=!|L$9SO1S=G!$W449}!$M{/9TO3S=H!uhDFQ5qQ9}!uhD9|!t0$!t|$9}!uh%GQ7X!t_$!uhJ9SQ9!'Py&9S!uh&AO4S=IQ=H!$T@$!uZ$OO1S=JQ!&c2'vfuO2S=KO1S=L!$Q6,=MO2Q1FQ9Q!$P~/3>Q!sR%N!$Q-8O2S=!$[|8Q=J!uJ$O!uJMOQ9!&0q&9O!v6%M!$QQ%=NO1S=P!$U?T=LQ=P!wWB=KQ=!&4@&=!&b6>f<O4S=QQ=O!$U?2y!$U?,=RQ!$U?'9yO1S=S!w//TO1S=UO2S=V!$U?-=RQ1GQ;3!w-04|O2S=W!$U#@=V!sf'!$U#29zO1S=X!#lq,=YO1S=Z!$U#d=R!t@$!vR%RO2Q=UQ=Z!$U#Q=TQ=Y!x8LSQ=X!|iCyQ9!#66&9zO!%<zJIO4S=[Q=WQ3`Q:|O1S=\!#q,$Q:}O2S=]Q3`Q;EO1S=^!s?&;FO2S=_!#cw-!s20!$HI'mfoO2S=`O2S=a!#O}/=!%IK'!#<Y&!sK$bQ=`!$Fs,=`!$Fs-=b!$Fs+=c!s^&<AO2S=d!tE/Q1G!+`i$f4O2S=e!#QH1!s7$!tI0eO2S=fQ=e!tI/e!tI0f!$Io4!'%a$3O2!&se$!tP0!#p>'Ep+01D!$I|1=gO2S=!%bP0=!%bP2!sK%iQ=!%bP-=!%bP/=!%bP,=j!$I|1p+01!'Mc$O2O1S=k!#4h0!z|%hQ=jQ!s2$!$Ip_;X!#hn$=!&ej$S=n!sH4a!sH&o!sH&p!sH&!s/,n!s/4!sJ=!tH0!#gx0;!#ip'!&hO-L!#eD$S=qO!#g1'=r!st4!$EK'!$Da&!#iQ+!#g1,!#h++!sA%jQ8r!#fT1!t/%s!t/<!#h$/S!s[0t!td=a!tm3!$FB'!ul+<S!w/&u!t\4v!t#3!$Jk13EQ;TO1S=wO2S=xO3S=y!t,'U!tH3!v7,!%B-'[Q6j!w'%z!tH2{!x-'{!tQ<;UO3S=|!ui4!$K@,!s}4}!s}'}!s}3!so,X!v?3!#p1/!vH$~!u'$>0!t$,>1!wJ4!uw=!y#+;]!sw%>2!tv1>3!tv't!s/E!sS+!tR+!s/,3!td<!ve,RO3S>4!sF'O!ve4cQ6g!y03>5!t0'5!vg4x!t93!t'?gQ!$O_$!t,0!syOK!sy6!vm,!sy3!vJ5!xo?YQ!xQ%!te:!z1,!$L;&6f!vJ+!vF&6!s[4!u#5!$OA4[!#4,'!sq-7!sq4!~;+!~246fQ7}!sf28!sf4OQ=o!sE+9!txZ!#4w-!sq&:!w''!ut'!#66'!#7PF!sJ~!sJ5!tg'!ty+!u3,!v/'!vW+!wH+!sS,!s/=!veJ7~O!ze7!tJ+!|v=!#9gAL!s~7!sc,XQ=!%w6:!}\,!#5`4eQ!#8t+!sc9j!tmE6g!{E5!sn&!#5FF!~u5!#8S4!t:,!#9b,!s8&j!%Ts%!tP9!w~/=!'#&&S>;!wN';!sN4!#>@H9W!uhLv!s84!#>T&!|Vn!$Xqi!s$~!s$H!$%CC4cf2!$ZA&2c!$Xr,2df<Q6p!%VE><Q!$Yu%!$%e'!$YL,!s?-!$ZW+!$Y`a!%RN=zQ!%Qy~!%Qy=!$Q|%n!$Wa$><!#zQ&!#{uE!sS+!%R+Y><!%O:0!$Zk~!$ZkDe!u~$xQ6wO3Q;vO3S>=!v'H!$Ts$!sS+!v'[=!%R?1!$U#~!$U#E6@O3S>>!uxH!$RV$!sS+!ux[>!ux1!$Zuv!'0YB!'4+-;pQ6BO3S>?!$/\F!'2rv!}uMz!wv&@!wvIv!wv$@!uND;~Q!$apH!$/Vg6w!$1Af;pQ3;Q;z!srg!&Z'->?!$34k;n!s}-@!&\%lB!$X@/!zJD!'U3+!z#C!'4N-O!$X\9!$3p~p!$XU9!$XD`!#_g,>AO2S>B!#_,$f8Q>!%&H->!$R^$S>!$VQ&8!$W_2!s`+:!s`->C!$4m6!#a]$=f9O2f<O2S>D!#`L&f2Q>D!tE/!$S=$!%^P96f4O2S>!tf$F!sg&>Q>E!sg/E!#aR,f>!u'$S>G!st,f!+X>&;!$Y-,AQ!$Za/!t?+7f6O2S>!%Ni+?Q>H!$Yc2?!v8,!s7&f!&,p'f?f>!s2+<f:!s>,Q<!%_|+?Q!'1I$Df>!+z<$Df=f!%0h+1Ef=!$6jW!$70~!$YY;!$YS'wfxO!&aY&!s7$ufvO2S>I!yp&J!w-&>IO2f7f;f3f1f9!#f6+Hp+01GO2O1S>K!s=,Jp+01IO2O1fufvfwfx!%`h,:f<fAfBfHfcfdfefg!$Y++62z9pB213!&_H$Wp!$Y8b!$7pg!$'U%<lQ<gO2O3!'0H%!$2~-!$5D3flO2S>LQ5C!%Xe$!$/z%>L!&X}'!$-r$;Q<qO2!t,$r!$+H%`faO2S>MO1S>NO2f0O!v+%eQ<o!$Wh+<gO3S>OO6Q<mg01@DS>P!$1I$Q<iQ<l!$0s/:4f0Q<r!$Xd+uQ<tQ!$/G$!$-e$!$-?':4Q=5Q=!+tJ%:{Q=9!%<b-!$$D/5!sF$>!$'o%==O<Q!$$8$!#}i$!#{,$!#w1$!#qp$=\Q=]Q=^Q=_!#q2+hfiO2S>Q!~92!s7$!|k%!#mF$>QO2S>RQ>Q!#3R-Q!#m~->R!#od4fifj!#o]2fkfmO2S>!'[E2>!'[E2>SO2S>TQ>!'[E->!'[E/>!'[E5flfn!tB4nfoO2S>U!tB3U!tB3UO2S>VQ>U!tB/U!tB0V!tB3<@O!#r79Cp+01B!#r71>WO2S>X!tW1W!tW3!sK$YQ>W!tW/W!tW0!'\T+S>Z!#r7+4X!#q{/>[!sS$XQ>ZQ!s2$!$[z]!#X'&<SQ>2O3S>\!#X|']!sS3!#Xj+!$ZN,4aO3O3S>!%7:'>!%1b&>!%1k4b!#Zx3!$Ys,<!#qc&>`!#Zl:Y!s]6!tX+!#dZ3a!sf4KQ!tv-b!tv'b!t6=!']+,!%3c/S>c!s[4O!vE3!ue>!#sK/p!#X\1!#`^9!u1-!%6_&>d!tT<!xH/!vA+!tB,q!t>CXQ!wM3!vO5!y9+!yB>!u{,cQ4[!va0e!sd'e!sd3!vO/>\!sY-f!w<=!#jf&6hQ4`!t60g!t,4!#qz6!&9h$S>h!v0:!#aG->h!vW3!t3+!y/6!v%+!#zJ,!yd2!%<a&!s/,!z{'!ui6!#hZ'X!ti6!uO+<LO3S>j!xTA!sq7!sZ'!uU0]!%<=~!%<=2!$c:'!%<=/;kf;!%<$2!#`C&!%;W&<Wf;Q6o!$b^v!%7LB!$[c%!%7<+S>k!#UIW;t!#^o6S>l!#Vup!$c3B!#V=$!$c3,S>mQ!$dbt<!&\-G!%2b,!#[;=!#_4v!%7CCQQ!%7C0!xbY{!&4gV!u@R!%B0A!%6l$!%B0-!'fWc!yZ%!'c{h!|n%!%65in!{B$!%3K'>n!suas!#[0+;q!%5D/>o!#_;C3!#Z?H!,P0%!'5[$Q!+hj0!#ZD~!#ZD6!#Z>[3oQ<[Q1?Q7!$fB-!$f,$<!#W90!%3j'2!%3j&1?f>!#Xv0!%2U'4!%2U+Q1DQ<:!#G}$!$fl%!#Hf-9w!#H=&f6Q9w!#X^,<!#Ww/5!#Ww,!%2[+=f;!s2+!%2R&>!%#H$!#Ho'3Q<>Q1Df:Q1Gf;f!s}$!#W_~!#W_H!#WY9sftO!#WY%>!+Y6$NQ>K!$g[1f3f1Q=kQ>Kfsftfufvf9!&8m/:f?f@fFfafbO!+`n$5p!#Vk~!#VkF<oQ>O!%,l$!ze$!+a:'<nO!'4{0<hQ<lO3S>p!$_]/B!$_H&S>q!&/o+>qQ:CQ>p!%kh+<gQ<l!#U[>4~Q=4Q=!+i~$Q!$[Y%!$Oh9!#UR%!#Ud'!#U[O!$H#:=aQ=cQ!$Fl$!#PE,!s2/g01@gS>rp+01!,/:%1DQ!$E^$!#]f&!,/u%>s!s4'Qp+01G!,%L/!s+%Q!so%HQ1VfzO3Q!sY2I!,&#0>!+e/%!sA$!s^$!|^/S>t!t^-Q>tO2!sv/!sa,Kp+01!,|2/S>u!tk9!s[,!#_Y&!s[/v!t>0v!t>;!#_}&!|;/!t;4g01AXQ1SQ4{O!'kJ'S!t++!s<-!'m]2!t@'SO2S>wg01B@S>xg01B\!sv%f1!z_$000i372HapB0137Q>wQ>x!t,'!sz/137Q42Q!v2&!,7Q1p+01L!vd$!v&1yQ!,7W->!,-o$O2Q3r!s3,O!,/p+!s;'!,7W7p+01M!t7$!t21!,/V%>!v&&>{!y5149Q!sI&!,7]7p+01N!t%$!s|1!,/;$S>}!w3%>!&xC$!s|,=Q!sI&!,7c4p+01O!s~$!sy1~!y/&!,7i/!s<'!,7i3p+01P!sq$!sl0?!,?z%?0!sl'g01C@S?1g01C\S?2Q!sI&S?3eQ?3!,<a'p+01Sp+01R!z34!x<6T!sU$!tI14!x<0?4!x<-!s3+!x</!s;&!x<<U!t7$!t215!u2&6!x<%?6!x<4!sI&!x<<V!t%$!s|17!s|&!-DZ%?8!x<4!sI&!x<9W!s~$!sy19!x<7!s<'!x<8X!sq$!sl1:!x<&:!sl+?1Q?2Q!s?&S?;eQ?;Q42p+01Y!ws1p+01Z!wY/!s7&!w['!s5/!w]-!s=,!w_2p+0!-BA&?<!wE&<!wE3!sK,!wG2p+01\!sd&!%A&%?=!w,3!sK,!w//p+01]!vm6!s>-!vo-p+01^!t7&>!s3$!vZ1!sF/?eQ??!v\&]!v\5^!v\3^!v\'?>!vR4^!vR;!-A`%?@!vR&@!vR7_!vR;`!sd&A!vR&A!vR7`!vR8a!vR:a!vR8!-Bu$!s0$!vO5!-C:%?BeQ?B!%0jP!s%M!#\,1!+E57!s%G=wO1S?CO1S?DO1S?EO1S?FO1S?GO1S?HO1S?IO1S?JO1S?KO1S?LO1S?MO1O1S?NO1S?OO1S?PO1S?QO1S?RO2S?S!tg0?QO2S?T!s:1PO2S?!$R^3!sC&N!#t?$C!#AG$DmS?V!s1%E!+c3$!w$$W!sT'GO2S?XO3S?!#`g&!sU$Q?W!%yb$?Z!t51b!%y7$?[!sT36c!tD'!sQ,6gO3S?\!sQ34[O3S?]Q3JO3O3S?^!#_F3!#`v6?!%}|0?DO2S?_!u{:CO2S?`O3S?aQ=y!t5%b!#c0&?c!xs9?HO2S?dQ!sP-e!sP:IO2S?!+JN0?EO2S?g!t_3?_O3Q=|!tQ%!#en&S?i!t#:JO2S?jQ!sP-k!v#4f!tp/l!sE&!ty;!zk%?RO1S?mO1S?nO2S?o!tu4SO3S?p!t[1LO2S?q!s:1KO2S?r!xA3?dO3S?s!s=3!sZ&FO2S?tO3S?u!sH'!ym'!y_+!yK,f!y_+!ys,gO3!%LD'O3S?v!yEE!uY'!uK+!u@+!u5+!tB+?X!tB,u!uR4`!t_5=xO3Q!tT%S?w!t[4S?x!t^4t!s/'!y9'?!$XD'!&28'c!$P^;!sn,r!sw3!x2,g!z%-y!sf1!y]+!z85?jQ!sT3!z&/!s/&!&-|3!#3<$z!t\3!$R&/!uC$S?{!uHA!t%'!~@+!t2,!yK$!$Rs&?gQ!sqC!sh'!sZ,`!wr$S?}!tNF!uC4!wr+=x!w`F!z0'!{\&mO2S?~!sC'S!uR4U!ym,!#6z3!x9$!sW0b!zF0!|M+!#6['!#uo&3J!}5-!u%-!s$1!v#D!vN>!#3^'?nO1O2S@0!uQ4~O3S@1!v,1MO2S@2!t0'q!uT4d!v,/!|b6!xZ=!|_8!$[}@!~a3_Q?j!tN,gQ;U!sc5!~26j!sl4!#4k,!$lG%@!so5!#7Q&!#7c'!sx+!vj+!v\+!vQ5!y;,f!vQ0!#5jE!zL4!#?@'!#</2O!#?++!t?-j!zT6!tS-!#8N3?_!sk5;U!{,6[Q!#>D4O!vW>!#=X3?!%^K3!yg$!wC/!#xK~!#xK-!&4b$>O2f6!s2&EO2O4fI!#x>1:!sD&I!-b0$!+_<7@O2f8!s2&G!sl$4!sF0CO2!$Zi0!$[J9!sT%?O2!,Wz'F!tb0!s:%BO2!+`@13!sl6AO2!+&='H!sl$5!sF0DO2f=!tb1O!,Y,YQ2G!#mo'!$PHY!-Q~-;o!#4_$!+Xz'!sc@@4Q2EQ!-V4'!,XN~!,XN%4i!#q:+4rQ@4!,Yqd!v_oKQ7!+b|$@5!v_I5!v_~!v_9o!v_-lQ@5!v_~!v_V2!v_+6!v_'!&1i9KO6!,_V~!,_V54o!+]l$@7!,_3:76O3Q@6!vq~!vqO;x!zBH;x!zB~!zB8!vs0i!$]D$@8!vs;6xO3Q;x!vsN!$/j[>m!$/m;hQ!&A,_!&<ySLO6!$-gx!$+MBQQ!&GWI!u-9MO6!$-U`!&=RSN!&=Rh!$-C%!$,Og!$-C%!&>Fg!,79$9d!srg!$d=$!$e1K!,qC9>nO6!}9D!$/7N!uAZ1{Q;n!uA&S@9!t?D!&>Aa!$2k$x!wNm!+o0h!y6%76!tfhzQ!,qak@8Q1{Q@7!srg!'M7%@!srg4oQ1{Q4i!tfj1{Q4o!sr3!&Cm<!s$G!$jY~0131i385__x13!s5$8i39!s5$!&D-$9i3:!s5$5!s5$:i3;!s5$6!s5$;i3<!s5$7!s5$<i3=!s5$8!s5$=i3>!s5$9!s5$>i3?5__x20!s5$?i3@!s5$1!s5$@i3A!s5$!&En$Ai3B!s5$!td%Bi3C!s5$!td%Ci3D!s5$!td%!uc%!%ydc!s%M!#sS,!/%t$Ff!$-\1!,ux&!'x$$!,ud$>O2fJ!#tN,!sl/!-5[$fJ!sl:7!sl,<O2fK!sl:KO2fN!sd4!#zi$f9!&E<0!sx,@O2fL!sx:!-44$fL!tf9Q1NQ<?!sz7FO2fM!sz-!$mG1H!#|;,@:O2S@!$=&&KQ@!$=&-@!$=&$S@!,G{&KQ!$pn1!s`+M!s`-!sU+M!sU3!tQ+EfAO2S@=O!$=T&:Q@=!$=o&T!$qU8fHfFO2S@>!s[+<Q@>!s['V!s:+!tB=CO2S@!/'x+>Q@!&xO&fXQ!$q6%!sA%Qf?O3S@@Q@!$q@&HfQ!$?,'K!s2-NfJO3Q!,}k&!s;&R!$?N%O!/0E0!s[+!sF'L!/2_0!$pm$O!-~$$DfRf!-7P+Sf!+o{'fRfS!s2+QfR!s2+P!te%DQ1GfNfOO2S@AQ1GfMfP!uQ%FQ1E!-sl$DfO!s/&!s9+FQ@AfP!$5#0!s+~!s+s!$s/k38!s+$9!s+$:!s+$;!s+$!t-$3!t-$3>!s+$?!s+$!t:$3!t:$3B!s+$C!s+$!tF%!&NX=p!$2Q&UO!$t1-p+01Rp!$2h&!s=0S!sT1F!$/Q/fp+01!-I{0@!/Da%@!-Gj%!$$c$d!s3/f!s3%@C!sr0dp+01!-L>0@!-Hi$!/73$IQ@!/@&&I!sy&LO2!$k:+!sf'!%mV$!s:%!tn'O1Q1QQ!su&!uc$!$&y%d!s8+S!sH$B!s6+T!sH&f!s8+U!ss$!t4$!t>+ffWfUfSf5f6f;!$vb%GfHfPfRfTfVfXf]f^fafbf!sU$@p!-?9&Bp!$m=&Ep!%_2&Jp!$:C&Vp!$4<&Xp+01YO!,~0$5!|^$G!+TC%VO2ei3E3H27pB213Ei3F3H26!s3$Fi3G3H!$H/%Gi3H3H24!s3$Hi3I3H!#?;$3Ii3J3H!#?N$3Ji3K3H!#?a$3Ki3L3H2!'3T$Li3M3H1!$xv$M!tZ$!$y6$!s2%N!s+$O!s+$P!s+$S!s+$T!s+$U!s+$V!s+$W!s+$a!s+$b!s+$c!s+$d!s+$ei3N6__sat!t8%Ni3O7!s6$!--@$3Oi3P!s7&!tt%Pi3Q!s7&!u:%Qi3R!s7&!uX%Ri3S!s7&!uv%!ti$!$K:~!$K:BS@EO5O6Q<m!&Rs%!$y574~Q!&&R$pB012kQ@E!$Kr8!-+Q,1!-+Q<!&/#<:VO!&4^0fO!'Z117oO1Q:>O!&4a+<cQ3FO3O3eQ=;Q:>!sD$g01F?Q:>O1O6Q<e!${|+:>O3S@F!&V02?Q<cO3!sD$Q!$|5$!s9$Q:>!&2\/:4f0Q:L!u~+!&,K+!/Vf$S@G!#:P'YQ@GO3S@HeQ@!,Xt&7!sE,[Q7!sE$IeQ@I!$NI/!$|r$<kQ<kO2S@JQ1DQ8lQ8lO2S@K!$|x8<kQ8l!'9:JkQ8!u1'8kO2O<S@L!sh&@L!&#d$@JQ!t9>7X!&3&$@MQ!s`%!s/$!&V/%@KQ5cQ:\Q:]Q:^f;O4!'Od%!%}4'3W!&/l$S@NO1S@OQ=3O!%}533>Q!sE%!%x],S@QO2Q=8O3S@R!%}@B@OQ5qQ@P!%}@C@NQ@P!v-&@P!&+;'!&%t%=O4Q@R!%|Z%>NQ:g!#9p$!${h%MO2Q:jO2S@S!$R}8>NQ7XQ>M!%{gK>MQ>M!t]&>M!t]$!'LA$:o!&'S$Q@S!%z72u!%z7,@TQ!%z7+0O1S@UQ3!%z7'@VO1S@WO2S@X!%z7-@TQ1GQ9!%~?04|O2S@Y!%z7@@X!sf'!%z731O1S@Z!x-/[O1S@\!%z7d@T!t@$!wz%TO2Q@WQ@\!%z7Q@VQ@[!%z7J@UQ@Z!%z7B0Q9!'W,&91!%z7KEO4Q@YQ3`Q86O!'P3&87O2Q3`Q9|!s9+9}O2!'C?/!'@+/!s2-!%,H'lfmO2S@]!#J'1@!-$/'!{,&@]O2S@^Q@]!#Ll-]Q!%'o,@^Q!%,H2DO!-VI'!'La2KQ1<!&Es$!/2|G!$gN$!$k:'!#Vr?!t>$Df0!#:,$112<f0f7O!sV%!&I'X!$`FceQ@F!#;R+3!#U~$5f:f0f7f1O8i3T2Ei!sn$T!sH%!-CD/10211!-CD+212{Q8=f0O6Q8Of1O6i3U3HN'!sg$Ui3V2HN!s2$V!+pa%fQ51Q8;O1O3f7Q8:Q!,or'!&BE$8>O2S@_!s4'?O2S@`O!,Bv%!&>e+S!'pU$f5O2S@a!#>-,!&KI%!&ka%Q@a!-5P:_O!,C04Q!+o]$!+oA$!+n_$!+nC'4~Q:9!+G0'!&3Z':7O2S@bQ!+js'@cQ7f!$b`::9Q@c!'[8K8Q@b!&9$J7Q:!&9l&:7O2O<!+ld+8ROBQ7cQ7fQ!,6[L!+o:$!~r9Q!+kh$!+fS/8`Q8aQ8bQ8dQ!+ee,!s}$W!-k6$O!%7<-@d!~H3d!~H3dO2S@eQ@d!~H/d!~H0e!~H,7!vF$!#3V']f_O2S@f!t43f!t43fO2S@gQ@f!t4/f!t40g!#3V3j!#3V$!+F0,!#^{G!$2y1!%,04<SQ=~O3S@!%/%3!s[>6fQ!sV%!sX:!'I_4!%3|'!%l&+!+d{'I!&%n1!tSBf!sg6!$MU$!sc+S@!$C`&@i!tjQ8w!tTJ!uO>[!to-N!uOD!&o&5!sg-!'Mo$O!$7_B!%0TF!+Aw0!%0Y2:!%0YB9^!+AW-:!$5'R!#}_:kQ!+?J]!#}C=u!#}'w9gQ!,jh>9h!#{#f!'6w$!&h|%a!%[oN!#wsf!#wFf!'64P7;!uU&!#pp~!#pp1!+;lQ<[Q!+;/,!%Yq'1!%Yq+f!#iN&1!#h22!'4}'4!'4}0!%$[%<]Q!+9,'!+9S&!,7`%!#fy0;!#m<$H!s2%!'fD%7BQ7C!#en]!+9sm=0!#bo'@!%PF$f1Q@PQ91fafb!+hk$Q3>fDO1f3!%#Q%;fOfPfQfRfSOE!xI$!+h~~;Q4~Q8:Q5FQ8=Q@`O2O2eQ@_!#XP+8=!,^h$!#D9$@O2!,`p%8>Q8?O3O6!/A>$GQ1GQ5`!,\I'4O1!%VI-pB2135!s+'0!&fQ'O4O4i3W2UL!sB$!%Yw$W!-Y>%_Q58!-Yi%!&fK+JfLO2fW!-Y>7ei3X2UB!t/$X!s+$W!-dE'1!sS&!-dE1i3Y2U!|3$3Y!sR=Q3je!ty%Z3NL!#H#$Zi3[2N!u-%[i3\2M!#`C$\i3]2M!#``$]i3^2M!#`}$^i3_3E!/lV$3_i3`3E!/w`$3`!-f:Bi3a2El!sR$a!sREb2E!#zT$b!uG=i3c2EQ!tf$!#cK$!,>m$!+@C$!-lr$6i3d2L!#zq$di3e2L!#{4$ei3f2L!#{O$fi3g2P!t<%gi3h1U!s1$hi3i2RL!s2$i!u#C!s+$0!sL712m!uM-j4len!vO%ji3k2P!s2%ki3l3len!s3$li3m1P!s1$!-M5%o").
Qed.

Section FillA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  (* THE LOOP from round [i] of [nb] (k = nb - i rounds left), the bytes written so far [done], the rest [rest];
     the continuation holds at the exit. The stack fact rides along (the stepper keeps it over the stores); the
     shadow facts are re-made at each round's memory from the munch. *)
  Lemma fill_loopA : forall (k : nat) (Qp : machine_state -> Prop)
      (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (spf lo vA qA nb i : Z)
      (done rest : list byte) (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    vA mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= vA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA v ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc_wf v ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8arr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m qA (done ++ rest) ->
    0 < qA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng qA nb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= qA ->
    (qA + nb <= vA \/ vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE <= qA) ->
    Z.of_nat k = nb - i -> 0 <= i < nb -> length done = Z.to_nat i -> Z.of_nat (length (done ++ rest)) = nb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo spf ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m qA nb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of vA)
      (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG qA nb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of qA)
      (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz qA nb)) ->
    (forall (m' : word -> option byte) (y6 y7 y11 y13 y14 y28 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' vA
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_rng v
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_fill.fb_last k (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_rng v))) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' qA
         [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat nb)
            (done ++ map (Z_to_bv 8)
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_fill.fb_list k
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_rng v)))] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(vA + 168, vA + 176); (qA, qA + nb)] m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo spf ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Qp
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 spf) x3 x4 (Z_to_bv 64 1332534557) y6 y7 x8 x9
               (Z_to_bv 64 (vA + 168)) y11 (Z_to_bv 64 0) y13 y14
               (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (Z_to_bv 64 (18446744073709551615 - qA))
               (Z_to_bv 64 (Z.shiftr vA 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 21))
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 x29 x30 x31)
            F (Z_to_bv 64 A_FILL_X) fc None m'
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Qp
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 spf) x3 x4 (Z_to_bv 64 1332534557) x6 x7 x8 x9
            (Z_to_bv 64 (vA + 168)) (Z_to_bv 64 (qA + i)) (Z_to_bv 64 (nb - i)) (Z_to_bv 64 (qA + i)) (Z_to_bv 64 i)
            (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (Z_to_bv 64 (18446744073709551615 - qA))
            (Z_to_bv 64 (Z.shiftr vA 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 21))
            x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 A_FILL_L) fc None m
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    induction k as [|k IH]; intros until x31;
      intros AL VIM RV V WF MI QA Q0 QAM QIM SEP KE IR LD LDR ST SZV SZQ FV FVS FQ FQS K; [lia|].
    unfold A_FILL_L, A_FILL_X in *. unfold VSIZE in *.
    pose proof (wf_rng v WF) as RR. unfold zu64 in RR.
    pose proof (munch_refl [(vA + 168, vA + 176); (qA, qA + nb)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (QB47 : 0 <= qA /\ qA + nb <= 2 ^ 47) by (unfold amem_rng, SHB in QAM; lia).
    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    pose proof FVS as FVS0. pose proof FQS as FQS0.
    pose proof SZV as SZV'. unfold shz0 in SZV'. rewrite N81 in SZV'. unfold shadow_of in SZV'.
    rewrite N81 in FVS. unfold shadow_of in FVS, FQS. change (Z.of_nat 81) with 81 in FVS.
    (* the shadow facts ride through the stores by MU *)
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 168, vA + 176); (qA, qA + nb)] x).
    { intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    assert (SZQh : id (shz psegs m qA nb)) by exact SZQ. clear SZQ.
    assert (SZVh : id (shz0 psegs m vA 648)) by exact SZV. clear SZV.
    rewrite length_app in LDR.
    vat_open V.
    (* +0x40 lbu t1 = shadow(V+168) ; +0x44 bnez (not taken) *)
    shz_rd SZV' 21. zstep. zstep. if_false. clear SZV'.
    (* +0x48 ld t1 rng ; srl ; xor ; sll ; xor ; srl ; xor ; +0x64 sd rng *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. rewrite (xs_eq (mv_rng v)) by lia.
    pose proof (xorshift_next_range (mv_rng v) RR) as XR.
    set (x' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.xorshift_next (mv_rng v)) in *.
    zstep.
    (* +0x68 bltu a6,a4 -> unimp: UBSan check 2, never *)
    zstep. brF_f K0. clear K0.
    (* +0x6c srl t2,a3,3 ; +0x70 add t2,t2,a5 *)
    zstep. zstep.
    (* +0x74 lb t2 = shadow(q + i): q's shadow facts at the current memory, then the read *)
    lazymatch goal with M : munch _ m ?mf |- _ =>
      assert (SZQf : shz psegs mf qA nb)
        by (unfold id in SZQh; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_u32.shz_munch;
            [| | | exact BAND| exact SZQh| exact M]; clear - QB47 IR; lia) end.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      destruct (shz_read psegs mc qA nb (qA + i) ltac:(clear - QB47 IR; lia) ltac:(clear - QB47 IR; lia)
                  ltac:(clear - QB47 IR; lia) SZQf ltac:(clear - QB47 IR; lia)) as (ks & RDP & AOK) end.
    unfold shadow_of in RDP. clear SZQf.
    assert (QSin : Z.shiftr qA 3 + SHB <= Z.shiftr (qA + i) 3 + SHB
                   /\ Z.shiftr (qA + i) 3 + SHB + 1 <= Z.shiftr qA 3 + SHB + Z.of_nat (nshz qA nb)).
    { clear - QB47 IR. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      assert (qA / 8 <= (qA + i) / 8) by (apply Z.div_le_mono; lia).
      assert ((qA + i) / 8 <= (qA + nb - 1) / 8) by (apply Z.div_le_mono; lia). lia. }
    set (QS := Z.shiftr (qA + i) 3 + SHB) in *.
    set (SQB := Z.shiftr qA 3 + SHB) in *. set (NQB := Z.of_nat (nshz qA nb)) in *.
    lazymatch type of RDP with mrd ?s ?mm (wa QS) = _ =>
      assert (RDQ : ov_read_bytes s mm (wa QS) 1 = Some [Z_to_bv 8 ks]) by (rewrite ov_rdn, rdn_unfold, RDP; reflexivity) end.
    zstep.
    destruct (Z.eqb_spec ks 0) as [KS0|KSN].
    (* a whole granule: shadow byte 0, +0x78 bnez not taken ; +0x7c mul *)
    1: (subst ks; zstep; if_false; zstep).
    (* the last, partial granule: bnez taken ; +0xa0 and t3,a3,7 ; +0xa4 blt t3,t2 back to the mul *)
    2: (assert (KR' : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia);
        rewrite (sxb_small ks) by lia;
        zstep; brF_t K3; clear K3;
        zstep; zstep;
        rewrite (lts_land7 (qA + i) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia);
        zstep).
    (* +0x80 add a4,1 ; +0x84 add a2,-1 ; +0x88 add a3,1 ; +0x8c srl t1,24 *)
    all: zstep; zstep; zstep; zstep.
    (* +0x90 sb byte -> q + i : a symbolic-index store into the bytes *)
    all: pose proof (u8arr_store_ok psegs _ _ _ i (wa (qA + i)) QA ltac:(rewrite length_app; lia) ltac:(f_equal; lia)) as SOK.
    all: zstep; rewrite (le1_fill x') by lia.
    all: pose proof (u8arr_write psegs _ _ _ i (Z_to_bv 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.fill_byte x')) QA
                       ltac:(rewrite length_app; lia)) as QA2; clear QA; store_done; try clear SOK.
    all: destruct rest as [|x0 rest']; [cbn [length] in LDR; lia|].
    all: replace (Z.to_nat i) with (length done) in QA2 by lia; rewrite upd_at_app in QA2.
    (* +0x94 add a1,1 ; +0x98 bnez a2 *)
    all: zstep; zstep.
    all: destruct (Z.eq_dec (nb - i) 1) as [LAST|MORE].
    (* the last round: bnez not taken ; +0x9c j +0xb0 *)
    1,3: brF_f Br; clear Br; zstep; assert (k = 0%nat) by lia; subst k; cbn [fb_last fb_list map] in K;
         replace (nb - i + -1) with 0 by lia;
         destruct rest' as [|? ?]; [| cbn [length] in LDR; lia];
         pose proof (rw_cells_of_u8arr _ _ _ _ QA2) as QC2; rewrite length_app in QC2; cbn [length] in QC2;
         replace (length done + 1)%nat with (Z.to_nat nb) in QC2 by lia;
         eapply K; [unfold set_rng; vat_close; exact V| exact QC2| exact MU| exact WM| exact MI| exact ST].
    (* another round *)
    all: brF_t Br; clear Br.
    all: replace (qA + i + 1) with (qA + (i + 1)) by lia; replace (nb - i + -1) with (nb - (i + 1)) by lia.
    all: eapply (IH Qp RNG spf lo vA qA nb (i + 1)
                   (done ++ [Z_to_bv 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.fill_byte x')]) rest'
                   (set_rng v x'));
           [ exact AL | exact VIM | exact RV | unfold set_rng; vat_close; exact V | apply set_rng_wf; [exact WF| lia]
           | exact MI | rewrite <- app_assoc; cbn [app]; exact QA2 | exact Q0 | exact QAM | exact QIM | exact SEP
           | lia | lia | rewrite length_app; cbn [length]; lia
           | rewrite <- app_assoc; cbn [app]; rewrite length_app; cbn [length] in LDR |- *; lia
           | exact ST
           | unfold id in SZVh; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_u32.shz0_munch;
               [| | | exact BAND| exact SZVh| exact MU]; unfold VSIZE; lia
           | unfold id in SZQh; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_u32.shz_munch;
               [| | | exact BAND| exact SZQh| exact MU]; lia
           | exact FV | exact FVS0 | exact FQ | exact FQS0 |].
    all: intros m' y6 y7 y11 y13 y14 y28; cbn [fb_last fb_list map] in K; specialize (K m' y6 y7 y11 y13 y14 y28);
         cbn [mv_rng set_rng].
    all: intros V' BS' MU' WM' MI' ST'; eapply K; [| | | | exact MI'| exact ST'].
    all: try (unfold set_rng in V' |- *; vmcbn_in V'; exact V').
    all: try (rewrite <- app_assoc in BS'; exact BS').
    all: try (eapply munch_trans; [exact MU| exact MU']).
    all: try (eapply wmono_trans; [exact WM| exact WM']).
  Qed.

  (* THE STATEMENT (ROW 1 of                            ): every name of another text by its whole path *)
  Lemma dsl_fill_specA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (sp vA : Z)
      (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (qA nb : Z) (junk : list byte) (lo : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    (* V: its cells, well formed, 8-aligned, in high memory above the image, its shadow zero *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA v ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc_wf v ->
    vA mod 8 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= vA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE ->
    (* the nb bytes at qA: writable, apart from V; their address facts and shadow only when there is a byte *)
    0 <= nb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m qA
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat nb) junk] ->
    (qA + nb <= vA \/ vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE <= qA) ->
    (0 < nb ->
     0 < qA /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng qA nb
     /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= qA
     /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m qA nb) ->
    (* the machine: memory, the stack with room for the 16-byte frame, the shadow base *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp ->
    lo + 16 <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= lo ->
    (sp <= vA \/ vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE <= sp - 16) ->
    (sp <= qA \/ qA + nb <= sp - 16) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    (* the footprint *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (sp - lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of vA)
      (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE)) ->
    (0 < nb ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG qA nb
     /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of qA)
          (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz qA nb))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_fillF.dsl_fill_postA
         x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 x30 x31 F fc x1 sp vA v qA nb lo m)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA)
            (Z_to_bv 64 qA) (Z_to_bv 64 nb) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_fillF.A_DSL_FILLF) fc None m
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until x31. intros V WF AL RV VIM SZV NB0 QC SEPQ QF MI ST LO LOA SEPV SEPS SHB0 FSTK FIMG FV FVS FQF.
    unfold VSIZE in *.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (LJ : length junk = Z.to_nat nb) by (destruct QC as [[W _] _]; cbn in W; destruct W as [W _]; exact W).
    pose proof (rw_cells_bound _ _ _ _ QC) as QB. cbn [cells_size csize Nat.add] in QB.
    assert (Hn' : 0 <= nb < 2^64) by lia.
    pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR in GOT, SHV.
    (* the facts the post keeps, at the entry memory: remade at the last memory from the munch *)
    assert (SHBh : id (shbase_ok psegs m)) by exact SHB0.
    assert (SZVh : id (shz0 psegs m vA 648)) by exact SZV.
    assert (BANDW : forall x, SHB <= x < HIGHMEM_LO -> outside (fillWA sp vA qA nb) x).
    { intros x Hx. unfold fillWA. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO in *.
      destruct (Z_lt_le_dec 0 nb) as [NP|NZ];
        [destruct (QF NP) as (_ & QAM & _ & _); unfold amem_rng, SHB, HIGHMEM_LO in QAM|];
        repeat split; try exact I; lia. }
    pose proof (munch_refl (fillWA sp vA qA nb) m) as MU. pose proof (wmono_refl psegs m) as WM. unfold fillWA in MU.
    vat_open V.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_fillF.A_DSL_FILLF.
    (* +0x00 add sp,-16 ; +0x04 sd ra,8(sp) *)
    zstep. carve_frame 16%nat ST. zstep.
    (* +0x08 beqz a2 *)
    zstep.
    destruct (Z.eq_dec nb 0) as [N0|NP].
    - (* nothing to fill: +0xb0 ld ra ; add sp,16 ; ret *)
      brF_t K0. clear K0.
      zstep. release_frame FR ST sp. zstep. zstep.
      apply evtF_done. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_fillF.dsl_fill_postA.
      do 14 eexists. split; [reflexivity|].
      split; [unfold fillWA; exact MU|]. split; [exact WM|]. split; [exact MI|].
      subst nb. change (Z.to_nat 0) with 0%nat in *. cbn [fb_last fb_list map].
      split; [vat_close; exact V|].
      split; [destruct junk; [exact QC| cbn in LJ; lia]|].
      split; [exact ST|].
      split; [split; [exact GOT| exact SHV]|].
      split; [| intros H0; lia].
      unfold id in SZVh. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_u32.shz0_munch;
        [| | | exact BANDW| exact SZVh| unfold fillWA; exact MU]; unfold VSIZE; lia.
    - brF_f K0. clear K0.
      assert (NPp : 0 < nb) by lia.
      destruct (QF NPp) as (Q0 & QAM & QIM & SZQ). destruct (FQF NPp) as (FQ & FQS).
      assert (QB47 : 0 <= qA /\ qA + nb <= 2 ^ 47) by (unfold amem_rng, SHB in QAM; lia).
      assert (SZQh : id (shz psegs m qA nb)) by exact SZQ.
      (* +0x0c and a3,a0,7 ; +0x10 bnez -> unimp: UBSan check 1, V is 8-aligned *)
      zstep. zstep. rewrite (land7_mod8 vA) by lia. brF_f K1. clear K1.
      (* +0x14 li a4,0 ; +0x18 auipc ; +0x1c ld the GOT cell ; +0x20 add a0,168 ; +0x24 ld the shadow base ;
         +0x28 not a6,a1 *)
      zstep. zstep. zstep. zstep. zstep. zstep. rewrite (lxor_ones64 qA) by lia.
      (* +0x2c lui ; +0x30 srl a7,a0,3 ; +0x34 add a7,a7,a5 ; +0x38 add t0 ; +0x3c mv a3,a1 *)
      zstep. zstep. zstep. zstep. zstep.
      shr3_lit vA 168.
      replace (Z.shiftr vA 3 + 21 + SHB) with (Z.shiftr vA 3 + SHB + 21) by lia.
      replace (Z_to_bv 64 qA) with (Z_to_bv 64 (qA + 0)) by (f_equal; lia).
      replace (Z_to_bv 64 nb) with (Z_to_bv 64 (nb - 0)) by (f_equal; lia).
      (* the loop, from the memory after the frame's store *)
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
        eapply (fill_loopA (Z.to_nat nb) _ RNG (sp + -16) lo vA qA nb 0 [] junk v mx);
          [ exact AL | exact VIM | exact RV | vat_close; exact V | exact WF | exact MI
          | cbn [app]; apply (u8arr_of_rw_cells _ _ _ _ _ QC) | exact Q0 | exact QAM | exact QIM | exact SEPQ
          | lia | lia | reflexivity | cbn [app]; lia
          | exact ST
          | unfold id in SZVh; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_u32.shz0_munch;
              [| | | exact BANDW| exact SZVh| unfold fillWA; exact MU]; unfold VSIZE; lia
          | unfold id in SZQh; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_u32.shz_munch;
              [| | | exact BANDW| exact SZQh| unfold fillWA; exact MU]; lia
          | exact FV | exact FVS | exact FQ | exact FQS | ] end.
      intros m' y6 y7 y11 y13 y14 y28 V' BS' MU' WM' MI' ST'.
      unfold A_FILL_X.
      (* the frame and the shadow base's two cells at the loop's last memory: the loop's writes miss them *)
      lazymatch type of FR with rw_cells ?sg _ ?a ?cs =>
        assert (FR' : rw_cells sg m' a cs)
          by (eapply rw_cells_transport; [exact FR| exact MU'| exact WM'|
                cbn [disjoint_from cells_size csize Nat.add length]; repeat split; try exact I; lia]) end.
      clear FR. rename FR' into FR.
      assert (GOT' : rw_cells psegs m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a___asan_memcpy_2
                       [C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address)])
        by (eapply rw_cells_transport; [exact GOT| exact MU'| exact WM'|
              cbn [disjoint_from cells_size csize Nat.add]; repeat split; try exact I; lia]).
      assert (SHV' : rw_cells psegs m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address
                       [C8 (Z_to_bv 64 SHB)])
        by (eapply rw_cells_transport; [exact SHV| exact MU'| exact WM'|
              cbn [disjoint_from cells_size csize Nat.add]; repeat split; try exact I; lia]).
      clear ST. rename ST' into ST.
      (* +0xb0 ld ra ; +0xb4 add sp,16 ; +0xb8 ret *)
      zstep. release_frame FR ST sp. zstep. zstep.
      apply evtF_done. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_fillF.dsl_fill_postA.
      assert (MUT : munch (fillWA sp vA qA nb) m m').
      { unfold fillWA. eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU'].
        unfold sub_fp. intros xx Hxx. cbn [outside] in *. clear - Hxx. intuition lia. }
      do 14 eexists. split; [reflexivity|].
      split; [exact MUT|]. split; [exact (wmono_trans psegs _ _ _ WM WM')|]. split; [exact MI'|].
      split; [exact V'|].
      split; [cbn [app] in BS'; exact BS'|].
      split; [exact ST|].
      split; [split; [exact GOT'| exact SHV']|].
      split.
      + unfold id in SZVh. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_u32.shz0_munch;
          [| | | exact BANDW| exact SZVh| exact MUT]; unfold VSIZE; lia.
      + intros _. unfold id in SZQh. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_u32.shz_munch;
          [| | | exact BANDW| exact SZQh| exact MUT]; lia.
  Qed.
End FillA.
