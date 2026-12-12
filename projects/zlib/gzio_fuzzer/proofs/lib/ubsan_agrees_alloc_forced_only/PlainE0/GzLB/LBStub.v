(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad MSafe Malloc Driver Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.Spec Require Import LB_Logic LB_Raw.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzI Require IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzLB Require Import LBLogicS LBDrv LBPrim LBInst LBHandle.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_LBStub () := KReplay.lz_vm "##TwI47Corelib4Init9Datatypes4list00!sF=prod00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only6GzInst4GzSt4gptr!tF,7Numbers7BinNums1Z00C:!tDh7PlainE04GzLB8LBHandle5iroom!uo25Logic3and!v245Peano2le00C!vL;6lengthK!sF;3nat02!sEA1!tF,5Lists7ListDef6Forall00C56Stdlib6ZArith6BinInt1Z2leK!vo?1!u/<3snd!s}<3add!wQw5LBDrv6szsumGC!ul:3map!z<j4Spec4Prog4bptr!uIw6LBInst3gpz!wP@2!sD=8positive!sKI3!w`}8SUMMAX_G!}>z!|z$S7mspecLSI!#3it3GSt!#3LtSpec6LB_Raw7LBUDGET!#6=;3sum!#4vx6LBStub3ISs!{/~3QIp!u4~9i_init2_s!#9Wu8g_m!sG$!t&v6g_free!t$v7!t$$sh!#7Q<ap!wY~b5ibl_s!#:A;!#>n$1!~p~cS;!~p&_preI4ELinuxProcessSemantics?!s<25State5Model!}#|Inst7mal_okP!xij3GzI9IInstance=GI_STATE_SIZE!u<~=gm_!}2'LSK!#A;;1!tR~:!vh&_ofC4!#?a%9micromega;ZifyClasses;rew_iff_rev!#@4;6of_nat!#;zF1!t>B5mkrelI!#C,?!#Bd34Znat5Nat2Z6inj_!#Bj-!vu-2eq!tND7!uf&!t1>9is_nonnegI!sr5:ZM!s},!s`$!x$$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#KW<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr02!stD3Op203!spE1K!urA!sF=6option02!v{<8B!uI&C!yL@CZ!sT$Checker_sou!wX?bool00K!sFA1I!{t;0!tZA=!tZ0C!zb<4find!{G@3!sD@!xRF3!ylF5!#Ksn6Driver9MAX_INPUT".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition ISs (ptr : Type) : Type := ptr.
Definition i_init2_s (St ptr : Type) (mal : Z -> Monad.M St (option ptr)) (fre : option ptr -> Monad.M St unit)
    (fresh : ptr -> Z -> Monad.M St (list Z)) : Monad.M St (ISs ptr + Z) :=
  IInstance.gi_init2_of mal.
Definition i_inflate_s (St ptr : Type) (i : ISs ptr) (inb : list Z) (ao : Z)
    : Monad.M St (ISs ptr * Z * list Z * Z * option (list Z)) :=
  Monad.mret (i, 0, [], Z_DATA_ERROR, None).
Definition i_reset_s (ptr : Type) (i : ISs ptr) : ISs ptr := i.
Definition i_end_s (St ptr : Type) (fre : option ptr -> Monad.M St unit) (i : ISs ptr) : Monad.M St Z :=
  IInstance.gi_end_of fre i.
Definition ibl_s (i : ISs gptr) : list (gptr * Z) := IInstance.iblocks i.

Lemma I_BND_s : forall i, (length (ibl_s i) <= 6)%nat /\ Forall (fun xb => 0 <= snd xb) (ibl_s i)
  /\ szsumG (map gpz (ibl_s i)) <= 131072.
Proof.
  intros i. unfold ibl_s, IInstance.iblocks, IInstance.GI_STATE_SIZE. split; [cbn; lia|].
  split; [repeat constructor; cbn; lia| unfold szsumG, gpz; cbn; lia].
Qed.

Lemma I_RESET_s : forall i, ibl_s (i_reset_s gptr i) = ibl_s i.
Proof. reflexivity. Qed.

Section WithCeiling.
Context {CE__ : Ceiling}.

Lemma I_INFL_s : forall Q i inb ao,
  mspecLS LBUDGET Q (i_inflate_s GSt gptr i inb ao)
    (fun r s mo => Q s mo /\ ibl_s (fst (fst (fst (fst r)))) = ibl_s i
                   /\ (forall m, snd r = Some m -> zlen m <= 4096)).
Proof.
  intros Q i inb ao. unfold i_inflate_s. apply mspecLS_ret. intros s mo H.
  split; [exact H|]. split; [reflexivity|]. intros m E. discriminate E.
Qed.

Lemma I_INIT_s : forall X, iroom X -> mspecLS LBUDGET (QIp X) (i_init2_s GSt gptr g_malloc g_free g_fresh)
  (fun r => QIp (match r with inl i => ibl_s i | inr _ => [] end ++ X)).
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_LBStub ()) [] "##IAp%1p%2p'2g0000S10g000PS11g0010S12g002HS13O2S14O1S15g002ff0O1g004IS16g004dS17g005>S18Q14f1O2g005^S19Q!s%gg006=O1!s$QS1:O2Q!to$6\S1;Q14Q14g007=S1<g007YS1=g0087Q12Q13f0O3O2i202xbpB0120S1>f1O3Q!sU$8TS1?g0091S1@g00:RS1A!s{$1g00:nQ!vE%Bg00<DS1Cf1O4!vE$=cS1Dg00>AS1EQ!s%[g00>fS1F!uoE!s$%S1GO1S1H!wQ$?KS1IO2!s2$@nS1Jg00BSS1Kg00ClS1Lg00EOS1Mg00EnS1NQ12O1!uH&Og00GMS1Pp,4CE__f!sn%HlQ1KQ!y:$JQ!sA&!uf$Km!s4/MGO5S1QQ1OQ!sh+g00NbS1R!v\$MQ!t=,Q15f0g00O?!yy&P`S1SQ14O1i211ri221ii231zn200112100021012!s'$3S1Tf3O3O2!x-$1O6f0Q17Q!zT%3O2Q!y&&Q!x}&>f4!xM$Q1?Q1@Q!x>&BQ1Cf4O4O1Q1HO2Q!vY%!s]05!s];5!s]1Q1J!vD$L!uv0f6O2Q!v22Q!v,&Tf7!u73!tC'7!tC;8!tC1g00Q@!tE-QQ!xW$RiS1U!u<$!tV+;f1f0O4S1Vg00S_S1Wf;g00UBS1XO2O2i242mo!tZ$4i251s!s1$5!sh-9O2!u=::!u=,g00Ve!sX0KQ1UQ!tD$XN!st-<f2f1O4Q1Wf<Q1XO2!x|$Xi!s4$g00ZO!x=,<O2S1Y!#399:!{s3ZO2!}}%[:S1[Q1YO1S1\Q!}O$[ZS1]Q!s%,!|r$S1^!sb'_!vq$\?S1`g00\dS1a!zj$7Q1[!s{%]CS1bQ1YQ1\g00]eS1c!sH$\O2S1dQ1ZQ1_Q!s:&_O2O<g00^?!sh$Y!zR&<Q!t]$!~Q-!tX'!tU'eO2S1fQ1`Q!tN1Q!tI'Q1dQ1:Q1e!t9'eO2O<f8O4S1gQ1fg00^f!v\&=O2S1hO1S1i!si$=!sr$hO1O2S1j!sd$Sg00_KS1kO1Q10Q1k!}H$`7S1lQ13!#83%`US1mQ13!sB$a3S1ng00aWS1o!s;'bBS1pg00baS1qQ1qg00cAS1rg00caS1sQ!sQ&Q1pQ!sG$Q!sB$dES1tQ13g00e0S1u!ta$FO2S1vg00eSS1wg00f:S1x!ub+4g00f]S1yO7g00g=S1zQ1qO1Q!t49Q!t/$Q1vQ1wQ!sm&_O2O4Q1yO7O8g00g_!s_,rO2S1{g00hAf0f2Q1cg00i3S1|g00iSS1}!v0$j3Q!s8$jMf0f2O2Q1}O3dg00k9!t0$=f1O3O4S1~i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!|b$!sr%<f0!up$Q1<f1!u3$pB1000pB1129f0!xC$!x^$?O2O1f!~1$:7__arith!s}$:i2;4cstr!s4$;i2<3XL0!s3$<O4f4Q!yQ$Q1iQ!y,&3Q1SQ!y'2kX!s>$!y-$2O2f1g00l6S20!vY$O4Q!y:&Q1n!wO9!wf>g00lTS21!wq'!wn%HO2O3!w~$!y0%E!|;%2S2!x-'Q!xkN!s[+O8Q1{Q1~!wY%!wM%!wD%!w<%i2=4__x!#5-$=!v-'<Q1?f0!tc$f1!wT&f2!wS1!s+$=f0Q1I!#7e2?O4O1f6O3!wW%!wO%!wH%!w23Q!vq&Q!}',m7!vqT!vc'=O2!{a-!#4&1!#?j4^O1!s$7S23O2S24!w>+!tH?24!w6$1!tT-D!t:7G!t235O2!sW-!xZ$O3!w|'7!w|;Q16!#55%23!#6d$23Q1?Q25!sm-2O2f!{X%:!sV,1X!#7<%XQ1?g00m[!sX1eO6O4i2>1H!xz$>!#;k$!#;f$O9i2?2XS!s4$?i2@2XN!s2$@f1f0O2n2001000010!#@Q$!y<$012>i2A2XL!s2$A!sR+1!sR;B1X!s1$Bo").
Qed.

Lemma I_END_s : forall X i, mspecLS LBUDGET (QIp (ibl_s i ++ X)) (i_end_s GSt gptr g_free i) (fun _ => QIp X).
Proof. intros X i. exact (gm_i_end_LS X i). Qed.

End WithCeiling.
