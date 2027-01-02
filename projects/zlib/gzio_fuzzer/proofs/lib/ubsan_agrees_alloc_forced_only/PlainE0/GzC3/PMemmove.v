(* SPDX-License-Identifier: MIT *)
(** * GzC3.PMemmove — musl's memmove (gzio 0x2b34c) between two disjoint runs: c3's [mmv_call]

    memmove returns at once when [dst = src].  Otherwise it compares [src - dst - n] with [-2n] (unsigned): for
    two disjoint runs with n > 0 that holds, and it tail-calls memcpy (the kit's [P.F_memcpy.memcpy_spec]),
    which leaves [dst] holding [src]'s bytes.  With n = 0 every path returns without a store.  memmove has no
    frame.  The caller's world by [GzEnvLaws.env_laws]: memcpy writes only [dst], inside a block the gz layer
    owns.  (Overlapping runs, musl's byte and word loops in both directions, are not needed by gzio: gzvprintf
    moves [in]'s second half down onto its first, which do not overlap.) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac SysStep Mem Cells Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzLeaf GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require F_memcpy.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzC3 Require Import GzPrintf PGzPrintf.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PMemmove () := KReplay.lz_vm "##HCI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2ltK!s{?1!s`<3pow!sa@2!sD=8positive!sKI3!u5>e!to=add!v182or00C!s@78eq_ind_r!s{<6modulo!tC=sub!sC<4land!t%=shiftl!sd=ones!u,83not!t`=mu!sz=:mod_unique!x:@!wH=>pow_pos_nonneg!w784True!zC>:pow!sf&K!ww8eq01!t$29Datatypes:comparison!t2>7!sL%eK!sm;4list02I4!sg&9micromega:ZM!s1';!s|%Proof00K!sRM2!sR6=Ring!sU+5Psatz06!sOK5!sOK7!sOK2!v:<3nat!sEC1!v+N!sRO3!wxB!y/=!sF%!wl76VarMap1!x^9!sD,!sb75Tauto8GFormula08I!v}C7!sQ'0C!su;5eKind!u@=uni!t\?4kind!vt8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp2!z?=!v>%!t[F7!#5<=N!t/>6option!}}8!v]36!ugI3!t|E4!sIE!x>G3!z5<8B!sJ&!sH6!}F-CZ!sT$Checker_sou!zj?bool00K!sFA1I!#87:0!tZA=!tZ0!sR6!}t&4find!wPI!yNF3!#<f76!#>m$!#=h<eq_dec!ua26Specif7sum!vI'!ttB!#7F%!x}?3Pol!u?8!#4{+3!#BIF!#3JF7!x&85Fals!#=|>9mod_small!tu@!#EH<7sub_0!#B{=8!t0$am!#DB<?!#BB$_mul_pow2!t{=land_ones".
Open Scope Z_scope.

Lemma outside_in_mm : forall W x lo hi, outside W x -> In (lo, hi) W -> x < lo \/ hi <= x.
Proof.
  induction W as [|[a b] W IH]; intros x lo hi Ho Hin; [destruct Hin|].
  cbn in Ho. destruct Ho as [H1 H2]. destruct Hin as [E|Hin]; [injection E as <- <-; lia | exact (IH _ _ _ H2 Hin)].
Qed.

(** memmove's test [src - dst - n <= -2n] (unsigned) holds for two disjoint runs, n > 0: the bltu that would
    skip memcpy is not taken. *)
Lemma mm_cond_c3 : forall D S n, 0 < n < 2 ^ 32 -> 0 <= D -> D + n <= 2 ^ 64 -> 0 <= S -> S + n <= 2 ^ 64 ->
  (D + n <= S \/ S + n <= D) ->
  ~ (Z.land (0 - Z.land (n ≪ 1) 18446744073709551615) 18446744073709551615
     < Z.land (S - Z.land (n + D) 18446744073709551615) 18446744073709551615).
Proof.
  ltac2:(KReplay.run1z (kr_t_PMemmove ()) [] "#$FSp%1p%2p%3p'2g0000S10Q!s%$g000NS11g000iS12g001ES13f0O2Q12f0g001cS14g002@S15g002^S16g003CS17O1O1S18Q15Q16!s%1!sB$!s$%S19O1S1:O2S1;O2O2S1<g003hS1=Q13f3O2S1>Q1=g004DS1?f4f2O2Q14Q!t&,!si$@O1S1AO2S1BO2Q!sd%4O2S1C!s3$?f5f4O2Q1BO2g004aS1D!s?&7f5O2f6!s\&?f6!s6$7O2!sP$5;S1E!v/%5YS1Fg0069S1GQ13g006VS1Hg0074S1If6!t`$7O1O2S1Jg007TQ1AO1S1KO2S1LO2S1M!tQ$!sw%82S1N!vl$Q1HQ1Gf8!s-$?f7f9O2S1OQ1KO!ue$!sf$PO2O1i201zpB0120Q!tg$Q1FQ1J!s|'Q!sw$!s:$GQ!wu'BO2S1QQ!sg%!sb4Gf7!tE&6f8O2S1R!t>&SO2S1T!t$:!s/$If7!ui,!sO$!t=+Uf0!t<8R!sv3U!tS&8!tz+!s^3g008KS1Vf6!xf-!tA$!tg:f0!tS&W!sx&!t1'!s-$O!tw1X!tu5!t8$!v%$Y!t--QQ!sR/g008hS1Z!tC'YO2S1[Q1Bg009LS1\!tq$!sD$B!sD&]g009jS1^!u:$!{Z$_!t$$3!t<&`!zv%!sB$!s?';O2pB1!}Q$a!s/'b!sN'!s\$cg00:RS1dg00:nS1e!t,%f1O3pB0000i212Ha!u,$1S1fQ1cQ1d!si'!t-+pB1!sF$gQ!to&!|[$hQ!td,!s7$i!tg'B!tg,j!s/'k!t&'!tR%A!tR,!tL'l!tL1B!tL3mf1g00;RS1ng00;lg00<R!ub'O2Q1`eS1oO1S1pQ1jf4Q!s3%qQ1ap-!#4g%=3S1rg00=SS1sg00>?S1tg00>kS1u!sI%?TS1v!s1%@=!xR$!vi$wg00@fS1x!sA%AOS1yQ1yg00AnS1z!#4`${O2S1|O3Q!sM$Q1zO2S1}O3g00BMS1~O2Q1rQ!tH$C9S20Q1}Q1tQ!tI$!s2$!sb$~!#3f%CeS21Q1sO1O3!sj$DES22!s7$g00DeS23Q10f1O2S24g00ECS25Q10!sE$EaS26g00FES27!s;'G0S28g00GOS29Q29g00GoS2:g00HOS2;Q!sQ&Q28Q!sG$Q!sB$I3S2<!sB;WS2=!v2%JBS2>!u@$3O2S2?g00JeS2@g00KLS2A!sA$7O2S2BO4g00KoS2CO7S2DQ!t,9Q!t$$Q2BQ!sk$LOS2!}<$!t4&8O2S2Fg00M2S2GQ19!vG$4Q2CO7O7S2Hg00MPS2IQ29!uu$N2S2J!t79!uq8!teB?g00NVS2Kg00O=S2L!s<$!tp%FQ2GQ1@O1O3S2Mg00O`S2N!uD'FO3S2OO3S2P!t~&!t9BPQ2@Q2M!uS+g00PCS2Q!sZ7f3O6O7O8g00Pg!sG,:O2S2Rg00QIf0f2Q!|T$R;S2Sg00R[S2T!z3$S;S2UQ!s;$SUf0f2O2Q2TO3dg00T!x1%3f!w-$S2Vi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x!#5}$5i264__p!s4%6!}Y%Q1<Q1DQ11!~d'!#5z$Vf1!x]&WO2S2X!#5Z$2X!#7U%f2!#32/5!s+$6f0!sn$2!sh$!sn'=!#34%S2YO2Q1=Q2Y!zm$O2f=f<O3i277__arith!u&$7i286__sat6!s6$8i29!s6%4!s6$9i2:!s6%3!s6$:!s<';!s<%5!s6$;!sb%Q1_Q1bQ1fQ1gQ1hQ1kQ1lQ1mQ1pQ1jQ1qQ1a!x]$!~T%Q!~K&Q24Q!~7&!y=B!z@%?Q2OO3g00T`S2Zg00UGS2[!sA$!z@%M!|P'\!#;s&3S2\Q2P!|M+Q2RQ2V!xE%!x9%!x0%!x$%!sk$U!sh$!#;$$Vf!}E']O2Q1?Q1V!w6$!t-'S2^!wI&2]O2O2O3!wo%f0f=O1!w/%!vA%!v]%!vi/!v_/O6!tF']Q1FQ1[!xo%3g00UjS2_!ta'!xY$7!ta&`!#>I,f!#@f&9!s-$?f8f!{~$a!#>7-!#=`/V!#>U'g00VfS2b!tQ'!s<$3S2cQ1NQ2cO1O2Q!sD+!sx%3S2d!sD$dO1!#>j&!tm'9!#:V'!t_$:!t_&9f;O2S2e!t_3f!w9'!sA%3S2f!#?z&B!uU+!t+,;!{N+g!t/&<Q!#A&'!#@e43!si,!sW,!#BT5S2h!sY%f;!sX1W!sz3!sG1!#Cx0!{lE!~l'!s%%rQ1s!#;n'g00WF!s-&oQ!{+/!#<d&y!s%${O1S2i!z<%jO3!#<S&!sI$2iO2S2k!s:'|!s`-z!sX%lO3O3!#<{%!tO2Q2j!s/'kQ1}!sM,!#=C,Q!#=>+XPS2m!sT$3Q10f!wZ$nf1!s5&3O2O4S2o!~?,6!#:$U!~;%BQ2A!v7%Xn!}/+pO3S2qQ2Z!#95+Q!#;X%!t:<J!tQ\pQ2BO3Q2K!tY%!#O:'2S2r!#;0H!sn%r!sn$S2s!sq$p!sa&S2t!u4F!t,@!sw%!v$'S2u!suD!#>X9DQ!#<l95O6S2vO7S2wQ!#?a+YSS2x!t~V!#>7$!vZ'O6O8!s$%!#7G@i2<4__x2!s4$<i2=4__x3!s4$=!#<]0!s%$!#5#%?!#>,%1BO3Q!#Rb'3f1!#<P$!s6&2!#EG$y!zy$!s;'3!s_'2S2z!#<e&!#TR$2{!#SG$!#4K,4!#4K%f5O2g00Z7S2|!#=V'!s+;!#=n&<!s+$=!#=z+2fAQ1;O2S2}fCfBfAf7f;f<f@O8!#9PLQ1Ff;!#85&ZTS2~!s5$!#4ZQ!#3-1!#3g&2lQ1}O3S30!#313!#=z+!#3&$nf1g00[7S31!y&$O4!~xjrO3S32!{d133!|[a?!su$B!su+4!|[[!t4C!{i-S35!}0;4O6!~}/!t:934!#K3E!#H9-!|~G!|v%!|h4!|%$!#N_$36!ys$!#\l%!s8$7Q11Q2{!#\j$1Q1>Q12f!#RW$!#FM,!{i=6f0Q2}fAfBf<f=f@O6!{UMO3O6Q1Gf;Q13!{Y$[Uf;O1O6Q1F!{]$!{o%\6!{jJ!#F13!z}&!z{,!#5SVMQ2ZQ2?!#5S'!wK;!#4o&BQ13O3Q!#3S&f0!v/N2O6Q1?f:f<O2S38f0O6i2>1E!xC$>f0!#CG$2fO1!#Aj%38Q2h!#5}+<f:O2f;!#5h';!s6$<O2!#B53!sD%=!#Cd04!s]&=f;!s]'!#Bx$Gf!t,&>O2O2S39!s<$!sy%Y!#B5R!zW'!#4Y31|Q!#4K5S3:!#4N+!#@1Du!#3Tf!#>&'3;!su,!#<$\!#M$$rQ2qO3S3<!#<6/!~2L=!vV-!wT$1f0O2S3=!~2&>!#:|/2!#IO'Gf3!#;x$4!xT$2Q!#;,9!#:y1f0fEfDfCf>fAO5!{&MQ1FQ39!#<t$3>Q2~!s4%!#H>aQ!#GN/!s/%v!s+$wQ2lO3!#:y%?!#G-5!ySO!#E3HrO3S3@!#9m/!z3C!#;'D!z$/!#:VO35Q2vO7S3A!#9lB!{`G!zi%B!#G%,pO3O3S3B!#G`G3!#:W8!{MO!#DI51=Q2y!#Oo$!{`&2O2S3C!{`&C!#Cr+4O2S3Df6O2S3E!#Z`-f4Q1?f5!s@%FO2S3G!#D>$3G!#;3>!#C|CC!#C|$3HfEfCfDf7f>fAfB!#C|NO3O6i2?1H!up$?!#84$!#6n%;O2f=O2Q1Z!|U'!#k~&?Q1BQ39O2S3I!|kJ!|nL}!#Q+>3?!#Py=!|sc!#DK%p!|eK4!#8<_!}{&!#QIJ!|p/!#f@n!tS$!|~%MQ3BO3S3J!||IJ!||2!#Ek:6!#ec$!}AYi2@4__p!#O-$@!y^4=Q36f2O2Q37!zu&4f3!#?<%Q3E!#dx0!zt%GO2S3K!}6&K!}6&f8!}:U!s+$@!#e:/!t0$1GfDQ1?fCfE!#;;$S3L!#3D$3L!#e@%Q!}i-?f@fBO9!}iM!#@uP!#dx3o!#dxH3BQ2Z!y0'\Q3J!#dHI!#>s8!#dZ&f0Q3CO2S3MQ1?Q2^!w['MO!#dB,!#>H3CfDO3!v?M!#dR'3IQ3>O3Q!#dE%!wd'>!#E=$?!wb%NO!#{n-!#@Q&>!#TO&!#E6[!w??!#359t!#Cvf!~&+<!#ri+6!#Cq[3=!#W~$!#n&$!v`'2!#;O$!{2$!#C]8!x55FfEfDf8O4!x7MQ1FQ3N!}Y$!#KT$A2H!#L@$A!#:M+n2001000010211000!s'$!sa$8!~f%2~!s1%!#D5S!#IsPx!#9hX!#bu,O6!#C/e!#KJgr!#:4I!#`p+!#9u]32!#9gH2!#Ce9!#Cga!#32%6!#a+$!{0'Q1>Q2z!#Cf%3Df7O2!#9A+3F!#96%F!#CFD!#CL@2}fBfCfAf7f=f>f?f@!#8YNO3O6!uH$>f0O1i2B1si2C1ei2D1n!|#$12B!|#%12C1112D!s_$B!$2/+!#r{$!|p&!sC$?!sC$Y!|J+!s1$!#5RK!#C9&3?!#CJ-!$'o42k!$'o'!#CR8!#a,DH!#K:fO!z:H2O!z:4!#xoD1<!yH,2W!#6D%W!yH3!#xS%f<O2!xgQQ1Jg00\X!$;`+!#]>h!vSF!#|&$!$8w'!#>V@!#B]&!sU'!#]'O!u^$Sg00]AS3OQ1RQ1A!u]~!u]7A!uXFi!uKOS3P!uN%HQ1TQ1KO2Q3O!s1$AQ!sA'L!s9$J!s9/HQ1M!sT,M!sA,i2E4Hsep!z8$Ei2F3HS!#GW$Fi2G3HS!#@N$Gi2H3HD!s@%Hi2I3HD!s@%Ii2J2Hn!s2$J!s+$Di2K1S!s1$Ki2L1D!s1$Lo").
Qed.

Section MM.
Context {St ptr DS IS Cl : Type}.
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Hypothesis Hlaws : env_laws psegs addr env frame client.
Variable mmv_stk : Z.

Theorem mmv_call_ok : mmv_call psegs gops addr env frame mmv_stk.
Proof.
  unfold mmv_call, call_contract. intros O Dst Src n dst src Kx Hn Ld Ls Hsep Hin Hdj.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as (Hdst & Hsrc & Ea0 & Ea1 & Ea2). subst a0 a1 a2.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  destruct Hin as (p & k & Hpk & Hp1 & Hp2).
  pose proof (u8arr_bound psegs _ _ _ Hdst) as BD. pose proof (bytes_at_bound _ _ _ _ Hsrc) as BS.
  unfold gz_bytes in BD, BS. rewrite length_map in BD, BS. unfold zlen in Ld, Ls. rewrite Ld in BD. rewrite Ls in BS.
  rewrite gret_mret. apply implM_ret.
  destruct (Z.eq_dec n 0) as [E0|N0].
  - (* n = 0: no byte moves, and every path returns *)
    destruct dst as [|x dst]; [|cbn in Ld; lia]. destruct src as [|y src]; [|cbn in Ls; lia].
    rewrite E0 in *. clear Ld Ls.
    repeat (first [ let K := fresh "K" in br K | zstep ]).
    all: apply evt_done; unfold gz_post; do 18 eexists; split; [reflexivity|].
    all: split; [exact Hfc|]. all: split; [exact Henv|]. all: split; [apply Lrefl|].
    all: split; [intros x _; split; [reflexivity | exact (fun H => H)]|].
    all: split; [reflexivity | exact Hdst].
  - (* n > 0: two disjoint runs differ, the test sends them to memcpy *)
    zstep. brf Ke; [exfalso; lia|].
    do 5 zstep. brf Kc.
    2:{ exfalso. exact (mm_cond_c3 Dst Src n ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hsep Kc). }
    zstep.
    eapply evt_mono.
    { eapply F_memcpy.memcpy_spec with (src := gz_bytes src) (junk := gz_bytes dst).
      - rewrite unsigned_lit by lia. exact Hsrc.
      - rewrite unsigned_lit by lia. unfold gz_bytes. rewrite length_map. lia.
      - rewrite !unsigned_lit by lia.
        replace (Z.to_nat n) with (length (gz_bytes dst)) by (unfold gz_bytes; rewrite length_map; lia).
        exact (rw_cells_of_u8arr psegs _ _ _ Hdst).
      - rewrite !unsigned_lit by lia. lia.
      - exact Hmi. }
    intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI'
                & RW & _).
    subst ms'. rewrite !unsigned_lit in MU, RW by lia.
    destruct (Lown c s m m' O sp tp lo Henv) as [Henv' Hfr'].
    { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside fst snd] in Hx. destruct Hx as [Hx1 Hx2].
      pose proof (outside_in_mm _ _ _ _ Hx2 (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) O (p, k) Hpk))
        as Hx3.
      cbn [fst snd] in Hx3. cbn. split; [lia | exact I]. }
    { exact WM. }
    { exact MI'. }
    unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr'|].
    split; [exact (disj_all_keeps psegs _ _ _ _ MU WM Hdj)|].
    split; [reflexivity | exact (u8arr_of_rw_cells psegs _ _ _ _ RW)].
Qed.

End MM.
