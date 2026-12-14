(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad MSafe Malloc Driver Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.Spec Require Import LB_Logic LB_Raw.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzWrite GzRead GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzD Require Import DrvGzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzEq Require GzEqStmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzLB Require Import LBLogicS LBDrv LBInst LBHandle LBCore LBOpen LBHarness
  LBEmit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzLB Require LBWrite LBRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_LBTop () := KReplay.lz_vm "##dLI47Corelib4Init9Datatypes4list00!sF=prod00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only6GzInst4GzSt4gptr!tE,7Numbers7BinNums1Z00C:!tCg7PlainE04GzLB8LBHandle5iroom!t0yLogicS7mspecLSI!vYt3GSt!v<tSpec6LB_Raw7LBUDGET!y'<3sum!wex6LBInst3QIp!z0u8g_m!sG$!t%u6g_free!t#u7!t#$shC!wQ<appK!~;A1!tei!y8$5MSafe4assn!y4<6option00I4ELinuxProcessSemantics?!s<25State5Model!#4935!|\$3and!sA:2eq00!v>=fst!sC=sndK!u=C1C56Stdlib6ZArith6BinInt1Z2l!x`j2Gz6GzDe!sc$enK!#5l>2!sD=8positive!sKI3I!u3sgzs!#4Gs!{t&9Gz!y6$sL3GDS!w=s6g_size!w?@1!#5FxCore:gz_init_LS!#;:~4hinv!vYs8GZ_WRITE!t#l7GzWrite7!v4&!#4moonad1M!w+~e4gops!yB~gz_load_L!{lt7GZ_READ!s~oRead7!u%&!v3};gz_avail!v4rRead8!t&'!xB~!xB$ok!u4v!wB%ok!u3v9LBHarness8run_p!u4l3GzD9Drv!#3g%emit_out!wFyEmit;!t1'!#7#x7LBWrite9gzputc!t3~!t3+s!t3~ite;gzfwrite!t5y6LBRead9gzre!#5@$!t2~zseek!t2~!t2$ge!xf{!t2&;gzun!t4~!t4%!u@%!ys~rite>gzsetparam!t8~rite:gzflush_!#TTj2Gz5GzOps6gz_arg!#S'w!};-printf!yo~!yo$offset!t4~!t4$rewind!t4~!t4$direc!uB~!uB%buffer!t4~ad=gzclearer!t6~ead:gzf!#7+|!{2'Dgz_seek_pending_hinv!t>~<gz_comp!t6$".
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
  ltac2:(KReplay.run1z_chk (kr_t_LBTop ()) [] "##hHp%1p'2p,6I_INITp,4CE__O1g0000S10g000PS11g0010S12g002GS13O2S14O1S15g002ef0!sY$4GS16g005kS17g007CS18g008eS19p,4ISofQ12O1Q!sh%:g009DS1;!tF&f1O2p,:i_init2_ofQ17Q!tC$:b!ti/<=S1<!s7/=VO5Q1:Q!sp+g00?0S1=Q14Q!tI4Q15f0p,3ibl!u/&?MQ14O1i201ri211ii221zn200112000021012110122f2O3O2pB0120O6pB1000i231XpB1123p,5I_END!tm+Q15!tN16!uL$8!tW$!t~'Q!ty$!tb,f1!t3$,8i_end!v$+Q!um-f0O4!sj0f2!te$00!te%121!t`'!xL$FL!vP/?mQ17O1!th10Q13!v@&!ts+1!s%+!x/6>!sZ'O2S1?!s;&@g00ACS1A!sC+1S1BO2S1Cf3p,<i_inflate!uM+f2f1f0O5Q1CQ!yO$Aeg00B[S1Df6!sA$2Q1Dg00C6S1E!vo$3iblg00CPS1F!xM4FQ!th,!s4$?!s='@Q1B!x/$!s$%1!w8&5O1O3!sX,EQ1Bg00Cm!sW&3O3g00DJS1G!sK'f0O2!s<%lS1Hg00EHQ13f1O2g00F]S1Ig00G;S1JQ!s%Cg00G`O1!s$9S1KO1O2!y}'41m!xC$4O2O2i252mo!zH$5i261s!s1$6!zY'i272ao!sU$7i283inb!s3$8!y3%i291Q!s1$9Q!}}$HE!|z%I\S1L!vr/O3S1M!v4$3g00K?!zG$!sH0f0O4g00LVO3S1Ng00M4!z'&!sL&!~40!xr2!sB$reset!s3$!{Y+!wb%p,9vsnprintf!|j$BND!yF&<!{T%i2:1g!uk$:i2;1Y!s1$;Q15Q1MQ1N!{21M!zc&Og00NYS1P!tv3!x~$2g00P:S1QQ1GQ1Mf!{F$RO6g00QSg00RlS1S!|O$!v&5g00T?!utg!un,O7S1Tf1O6Q1OQ!u%:3Q!t|'!{O$MQ13f0O!ub$UO6i2<1p!v7$<!#4b&!xi$:!s+$!vK+3g00U`!x%~Dp,5gfue!w%%WES1V!x9$>i2=3len!tq$=!x;%!x61!#4B4M!#4'-W!xF&X!v>;2Q1VQ!x2&X]Q!x,<Q1T!tr+1f0O8Q!sz=3!sz$!w:/!#3z,W!wH'3O2O6!#8~,!uW$!wB3g00Z5!w?~!w?,1Q1Vf0O!w'8!w$+!y}<1!ui+f0O2O6S1Yg00[[!voI0O7!t&>!wi%U!vK'S1Z!vN&!vH3]!#3d~Df7p,7I_RESE!xy1>!vQCYg00^Y!v%N!uW2g00`1!uQz!tD$g00aW!t`/!uj+0O1!uN$!#@=2f7!#<n$!sC%!s+$3!uq$!{P%g00c!wS'!sO$3i2>1l!sN$>!sT-3Q1AQ1MO1S1[!#3m$dZ!u_~l!x:,f3!#8|%?i2?1c!tb$?i2@1f!s1$@i2A2md!s2$A!xH-3Q1[!u[-f?!t|~!t|8!tZ$!{p%@!tl@!s4$3g00gd!tr~!tr,9f5f4!tv+Ai2B1!#7]$Bi2C2sz!s2$Ci2D3bu!w&%D!u<@3g00iK!u1~!u1,8f6!u30B!t[$=!tmA!tp%jo!#3y~!tb->i2E2wh!tV$Ei2F3of!vd%F!tu>g00lS!z`~!z`/!xl0!xHDn7!xH~!xHC?!tmDo]!z7~!z7g11A!tp~!tp/!tl,!t`%!#4&$>!vaC12k!#7o~!#7o8G2f!#9Z$G!tm@!#5w&0g014QO1g015i!vm~!vm:i2H4arg!#N]$Hi2I3fmt!s3$I!u5>g017P!t{w!te&;!tJA96!#5G~!#O$,!tR>:\!ws~l!wg+!}>DHf0Q1IQ1JQ1KO1O1O2g01<B!wcx4!te0000!t_$C!vGA=h!ws~!wsG!#4]'?P!#?k~!#?k,7!#6Q1!v@%B!vL@Mg01A5!to~!to,5!yp-!#R$2g01Be!tT~!tT,6!#?;+J5flus!#?>$J!te/OPi2K6H_LOOKpB212Ki2L7H_AVAIL!s7$Li2M!sG$AD!s6$Mi2N6H!#gW$B212Ni2O7!#bA$'!s7$Oi2P6I_END!s6%Pi2Q!sG$IT!s7%Qo").
Qed.

End AtCeiling.

(** GzEq/PDCanonRow's [RUN_LS_ALL], at every ceiling. *)
Theorem run_LS_all : forall CE : Ceiling,
  @run_LS_stmt CE (run_g (@GzEqStmt.pops CE ISof i_init2_of i_inflate_of i_reset_of i_end_of vsnprintf) ghops gfuel).
Proof. intros CE. exact (@run_LS_top CE). Qed.

End Top.
