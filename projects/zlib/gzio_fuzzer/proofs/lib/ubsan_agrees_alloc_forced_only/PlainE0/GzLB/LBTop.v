(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad MSafe Malloc Driver Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.Spec Require Import LB_Logic LB_Raw.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzWrite GzRead GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzD Require Import DrvGzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzEq Require GzEqStmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzLB Require Import LBLogicS LBDrv LBInst LBHandle LBCore LBOpen LBHarness
  LBEmit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzLB Require LBWrite LBRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_LBTop () := KReplay.lz_vm "##d~I47Corelib4Init9Datatypes4list00!sF=prod00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only6GzInst4GzSt4gptr!tF,7Numbers7BinNums1Z00C:!tDh7PlainE04GzLB8LBHandle5iroom!t1zLogicS7mspecLSI!v\u3GSt!v?uSpec6LB_Raw7LBUDGET!y0<3sum!wiy6LBInst3QIp!z6v8g_m!sG$!t&v6g_free!t$v7!t$$shC!wU<appK!~DA1!tfj!y=$5MSafe4assn!y9<6option00I4ELinuxProcessSemantics?!s<25State5Model!#4C35!|c$3and!sA:2eq00!v?=fst!sC=sndK!u=C1C56Stdlib6ZArith6BinInt1Z2l!xbk2Gz6GzDe!sd$enK!#5v>2!sD=8positive!sKI3I!u4tgzs!#4Ot!{x&9Gz!y9$sL3GDS!w@t6g_size!wB@1!#5OyCore:gz_init_LS!#;H~e4hinv!v\t8GZ_WRITE!t$m7GzWrite7!v7&!#4vponad1M!w0~le4gops!yH~:gz_load_L!{tu7GZ_READ!t#pRead7!u'&!v6~;gz_avail!v7sRead8!t''!xG~!xG%ok!u6w!wF%ok!u5w9LBHarness8run_p!u6m3GzD9Drv!#3s%emit_out!wJzEmit;!t2'!#76y7LBWrite9gzputc!t4~!t4,s!t4~rite;gzfwrite!t6z6LBRead9gzre!#5M$!t3~gzseek!t3~!t3%ge!xk|!t3&;gzun!t5~!t5&!uB%!yy~!yy$>gzsetparam!t9~!t9$:gzflush_!#Tyk2Gz5GzOps6gz_arg!#SOx!}D-printf!yu~!yu%offset!t5~!t5%rewind!t5~!t5%direc!uD~!uD&buffer!t5~ead=gzclearer!t7~Read:gzf!#7:}!{9'Dgz_seek_pending_hinv!t?~e<gz_comp!t7$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section Top.
Context {RN__ : RunRnd}.
Context {ISof : Type -> Type}.
Variable i_init2_of : forall (St ptr : Type),
  (Z -> Monad.M St (option ptr)) -> (option ptr -> Monad.M St unit) -> (ptr -> Z -> Monad.M St (list Z)) ->
  Monad.M St (ISof ptr + Z).
Variable i_inflate_of : forall (St ptr : Type), ISof ptr -> list Z -> Z -> Monad.M St (ISof ptr * Z * list Z * Z * option (list Z)).
Variable i_reset_of : forall ptr : Type, ISof ptr -> ISof ptr.
Variable i_end_of : forall (St ptr : Type), (option ptr -> Monad.M St unit) -> ISof ptr -> Monad.M St Z.
Variable ibl : ISof gptr -> list (gptr * Z).
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.

Hypothesis I_BND : forall i, (length (ibl i) <= 6)%nat /\ Forall (fun xb => 0 <= snd xb) (ibl i)
  /\ szsumG (map gpz (ibl i)) <= 131072.
Hypothesis I_INIT : forall (CE__ : Ceiling) X, iroom X ->
  mspecLS LBUDGET (QIp X) (i_init2_of GSt gptr g_malloc g_free g_fresh)
    (fun r => QIp (match r with inl i => ibl i | inr _ => [] end ++ X)).
Hypothesis I_END : forall (CE__ : Ceiling) X i,
  mspecLS LBUDGET (QIp (ibl i ++ X)) (i_end_of GSt gptr g_free i) (fun _ => QIp X).
Hypothesis I_INFL : forall (CE__ : Ceiling) Q i inb ao,
  mspecLS LBUDGET Q (i_inflate_of GSt gptr i inb ao)
    (fun r s mo => Q s mo /\ ibl (fst (fst (fst (fst r)))) = ibl i
                   /\ (forall m, snd r = Some m -> zlen m <= 4096)).
Hypothesis I_RESET : forall i, ibl (i_reset_of gptr i) = ibl i.

Section AtCeiling.
Context {CE__ : Ceiling}.
Local Notation G := (gzst gptr GDS (ISof gptr)).
Local Notation gops := (LBHandle.gops i_init2_of i_inflate_of i_reset_of i_end_of vsnprintf).
Local Notation hinv := (LBHandle.hinv ibl).

Theorem run_LS_top : run_LS_stmt (fun cfg payload => target_run_p gops ghops gfuel payload [cfg]).
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_LBTop ()) [] "##hHp%1p'2p,6I_INITp,4CE__O1g0000S10g000PS11g0010S12g002HS13O2S14O1S15g002ff0!sY$4IS16g005nS17g007GS18g008jS19p,4ISofQ12O1Q!sh%:g009IS1;!tF&f1O2p,:i_init2_ofQ17Q!tC$:h!ti/<DS1<!s7/=^O5Q1:Q!sp+g00?9S1=Q14Q!tI4Q15f0p,3ibl!u/&?VQ14O1i201ri211ii221zn200112000021012110122f2O3O2pB0120O6pB1000i231XpB1123p,5I_END!tm+Q15!tN16!uL$8!tW$!t~'Q!ty$!tb,f1!t3$,8i_end!v$+Q!um-f0O4!sj0f2!te$00!te%121!t`'!xL$FL!vP/@6Q17O1!th10Q13!v@&!ts+1!s%+!x/6>!sZ'O2S1?!s;&@g00AMS1A!sC+1S1BO2S1Cf3p,<i_inflate!uM+f2f1f0O5Q1CQ!yO$Aog00BeS1Df6!sA$2Q1Dg00C@S1E!vo$3iblg00CZS1F!xM4FQ!th,!s4$?!s='@Q1B!x/$!s$%1!w8&5O1O3!sX,EQ1Bg00D7!sW&3O3g00DTS1G!sK'f0O2!s<$E6S1Hg00ERQ13f1O2g00FhS1Ig00GFS1JQ!s%Cg00GkO1!s$9S1KO1O2!y}'41m!xC$4O2O2i252mo!zH$5i261s!s1$6!zY'i272ao!sU$7i283inb!s3$8!y3%i291Q!s1$9Q!}}$HP!|z%IhS1L!vr/O3S1M!v4$3g00KL!zG$!sH0f0O4g00LdO3S1Ng00MB!z'&!sL&!~40!xr2!sB$reset!s3$!{Y+!wb%p,9vsnprintf!|j$BND!yF&<!{T%i2:1g!uk$:i2;1Y!s1$;Q15Q1MQ1N!{21M!zc&Og00NhS1P!tv3!x~$2g00PJS1QQ1GQ1Mf!{F$RO6g00Qdg00S>S1S!|O$!v&5g00TR!utg!un,O7S1Tf1O6Q1OQ!u%:3Q!t|'!{O$MQ13f0O!ub$UO6i2<1p!v7$<!#4b&!xi$:!s+$!vK+3g00V4!x%~Dp,5gfue!w%%WZS1V!x9$>i2=3len!tq$=!x;%!x61!#4B4M!#4'-W!xF&X!v>;2Q1VQ!x2&Y3Q!x,<Q1T!tr+1f0O8Q!sz=3!sz$!w:/!#3z,W!wH'3O2O6!#8~,!uW$!wB3g00ZL!w?~!w?,1Q1Vf0O!w'8!w$+!y}<1!ui+f0O2O6S1Yg00\!voJ0O7!t&>!wi%U!vK'S1Z!vN&!vH3]M!#3d~f7p,7I_RESE!xy1>!vQCYg00_!v%O!uW2g00`!xs{!tD$g00b3!t`/!uj+0O1!uN$!#@=2f7!#<n$!sC%!s+$3!uq$!{P%g00cQ!#?f&1f0O3i2>1l!sN$>!sT-3Q1AQ1MO1S1[!#3m$e8!u_~l!x:,f3!#8|%?i2?1c!tb$?i2@1f!s1$@i2A2md!s2$A!xH-3Q1[!u[-f^!t|~!t|8!tZ$!{p%@!tl@!s4$3g00hD!tr~!tr,9f5f4!tv+Ai2B1!#7]$Bi2C2sz!s2$Ci2D3bu!w&%D!u<@3g00il!u1~!u1,8f6!u30B!t[$=!tmA!tp%kQ!#3y~!tb->i2E2wh!tV$Ei2F3of!vd%F!tu>g00m6!z`~!z`/!xl0!xHDn[!xH~!xHC?!tmC10B!z7~!z7g11g!tp~!tp/!tl,!t`%!#4&$>!vaD3R!#7o~!#7o8G2f!#9Z$G!tm@!#5w&0g0159O1g016R!vm~!vm:i2H4arg!#N]$Hi2I3fmt!s3$I!u5>g018:!t{w!te&;!tJA9a!#5G~!#O$,!tR>;H!ws~l!wg+!}>DHf0Q1IQ1JQ1KO1O1O2g01<o!wcx4!te0000!t_$C!vGA>V!ws~!wsG!#4]'@?!#?k~!#?k,7!#6Q1!v@%B!vL@Mg01Ae!to~!to,5!yp-!#R$2g01CV!tT~!tT,6!#?;+J5flus!#?>$J!te/OPi2K6H_LOOKpB212Ki2L7H_AVAIL!s7$Li2M!sG$AD!s6$Mi2N6H!#gW$B212Ni2O7!#bA$'!s7$Oi2P6I_END!s6%Pi2Q!sG$IT!s7%Qo").
Qed.

End AtCeiling.

(** GzEq/PDCanonRow's [RUN_LS_ALL], at every ceiling. *)
Theorem run_LS_all : forall CE : Ceiling,
  @run_LS_stmt CE (run_g (@GzEqStmt.pops CE ISof i_init2_of i_inflate_of i_reset_of i_end_of vsnprintf) ghops gfuel).
Proof. intros CE. exact (@run_LS_top CE). Qed.

End Top.
