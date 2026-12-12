(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Malloc/MallocNat.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocRep MallocTree.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Monad Prog.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MallocNat () := KReplay.lz_vm "##aDI47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4Spec6M!s>$6mstate00C!t&u1M!s{v6active!t$v4optr!wG,4Init9Datatypes6option!vGx4aptr!xKo5STree4steq!yLx2ev00!vI<4bool00C!sF<negbC56Stdlib6ZArith6BinInt1Z3eqb!w&v7m_avail!t%v<get_meta_recK!}x?1!{wwta_fin!wT=prod!zux7m_freed!t%wdequeueK!t%u5lhead01K!~HC!sH=!vq%!shE2!x]wm_next!t$v:set_!#6\%!up<and!}Tw9mask_upto!uOwm_last_idx!t+yfreeable!#5&;4lan!|5w5m_mem!t#v@group!x|&!vW$35stdpp!{A&;from_!s2%!#@B=N!#8T=2id!#6&=N!|m/!#6H53!sD=8positive03!v8v8optr_!#:BxDset_!w@4!#;o;su!#<4=lt!sC>ad!wB?Z!#4gw9span_loop!#66;3nat02!sEA1!xgG!u6w4UNIT!vq=mu!#?Av:size_class!t+v;m_size!t,{>!{'$ate!{:%!#5Vvguard!y$G!#BXv=decay_bounces!#@9n!#I6$5stree02!#A;u2ev06!s~v<undef_reason!#6~p!v2'bi!#<9k!#4H&!s,%Nat2kS!t%|b!t%}KFC:!t%y<WithCeiling2:!#K0$_nat!uA{:steq_trans!t1{B!#4D0!uD~!uD&!zpo!{p-9!t'$refl!u5{9guard!v?u:!s,%Tree8!v@%ym!v>u;!w>$_assoc!#7Bt!#YR$!#A^wtry!#WQ$".
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Lemma steq_trans {E A R} (t1 t2 t3 : stree E A R) : steq t1 t2 -> steq t2 t3 -> steq t1 t3.
Proof.
  intros H1 H2. apply strel_eq_steq. apply strel_eq_steq in H1. apply strel_eq_steq in H2.
  eapply strel_trans_eq; [exact H1| exact H2].
Qed.

Lemma steq_sbind {E A R S} (t1 t2 : stree E A R) (f1 f2 : R -> stree E A S) :
  steq t1 t2 -> (forall r, steq (f1 r) (f2 r)) -> steq (sbind t1 f1) (sbind t2 f2).
Proof.
  intros Ht Hf. apply strel_eq_steq. eapply (strel_sbind (RR := eq)); [apply strel_eq_steq; exact Ht|].
  intros r1 r2 ->. apply strel_eq_steq. apply Hf.
Qed.

Lemma eruns_steq {E A O R} (sel : O -> E -> option A) (upd : O -> E -> A -> O) (t1 t2 : stree E A R) :
  steq t1 t2 -> forall o, steq (eruns sel upd o t1) (eruns sel upd o t2).
Proof.
  induction 1 as [r|e k1 k2 Hk IH]; intros o; cbn [eruns].
  - constructor.
  - destruct (sel o e) as [a|]; [apply IH|]. constructor. intros a. apply IH.
Qed.

Definition kS {X Y : Type} : X -> Y -> Malloc.M (option (X * Y)) := fun x y => SRet (Some (x, y)).
Definition bS {T : Type} : Malloc.M (option T) := SRet None.
Definition KF {X Y R : Type} (k : X -> Y -> Malloc.M R) (bail : Malloc.M R) (r : option (X * Y)) : Malloc.M R :=
  match r with Some (x, y) => k x y | None => bail end.

Definition kS1 {X : Type} : X -> Malloc.M (option X) := fun x => SRet (Some x).
Definition KF1 {X R : Type} (k : X -> Malloc.M R) (bail : Malloc.M R) (r : option X) : Malloc.M R :=
  match r with Some x => k x | None => bail end.

End WithCeiling0.

Ltac nat_leaf := cbn [sbind KF KF1 kS kS1 bS]; lazymatch goal with |- steq ?x ?x => apply steq_refl end.
Ltac nat_vis := cbn [sbind]; apply steq_vis; intros ?.
Ltac nat_case :=
  lazymatch goal with
  | |- steq _ (sbind (match ?c with _ => _ end) _) => destruct c
  end.

Ltac nat_call NAT :=
  eapply steq_trans; [apply NAT|];
  eapply steq_trans; [| apply steq_sym; eapply steq_trans; [eapply steq_sbind; [apply NAT| intros ?; apply steq_refl]| apply sbind_assoc]];
  apply steq_sbind; [apply steq_refl|];
  intros [[? ?]|]; cbn [KF sbind].
Ltac nat_call1 NAT :=
  eapply steq_trans; [apply NAT|];
  eapply steq_trans; [| apply steq_sym; eapply steq_trans; [eapply steq_sbind; [apply NAT| intros ?; apply steq_refl]| apply sbind_assoc]];
  apply steq_sbind; [apply steq_refl|];
  intros [?|]; cbn [KF1 sbind].

Section WithCeiling1. Context {CE__ : Ceiling}.
Lemma guard_nat {X Y R} tag c (K : Malloc.M R) (K' : Malloc.M (option (X * Y))) bail f :
  steq K (sbind K' f) -> steq bail (f None) ->
  steq (guard tag c K bail) (sbind (guard tag c K' bS) f).
Proof. intros HK HB. unfold guard. destruct c; [exact HK|]. nat_vis. cbn [sbind bS]. exact HB. Qed.

Lemma guard_nat1 {X R} tag c (K : Malloc.M R) (K' : Malloc.M (option X)) bail f :
  steq K (sbind K' f) -> steq bail (f None) ->
  steq (guard tag c K bail) (sbind (guard tag c K' bS) f).
Proof. intros HK HB. unfold guard. destruct c; [exact HK|]. nat_vis. cbn [sbind bS]. exact HB. Qed.

Lemma queue_nat {R} h m st (k : mstate -> Malloc.M R) bail :
  steq (queue h m st k bail) (sbind (queue h m st kS1 bS) (KF1 k bail)).
Proof.
  unfold queue. apply guard_nat1; [|nat_leaf]. apply guard_nat1; [|nat_leaf].
  nat_case; cbv zeta; [destruct (m_prev _)|]; nat_leaf.
Qed.

Lemma free_meta_nat {R} m st (k : mstate -> Malloc.M R) bail :
  steq (free_meta m st k bail) (sbind (free_meta m st kS1 bS) (KF1 k bail)).
Proof. unfold free_meta. apply queue_nat. Qed.

Lemma activate_group_nat {R} m st (k : mstate -> Z -> Malloc.M R) bail :
  steq (activate_group m st k bail) (sbind (activate_group m st kS bS) (KF k bail)).
Proof. unfold activate_group. apply guard_nat; [|nat_leaf]. cbv zeta. nat_leaf. Qed.

End WithCeiling1.
Ltac nat_auto cal :=
  first [ nat_leaf
        | cal
        | nat_vis; nat_auto cal
        | nat_case; nat_auto cal
        | progress (cbv zeta); nat_auto cal ].

Section WithCeiling2. Context {CE__ : Ceiling}.
Lemma am_take_nat {R} st (k : mstate -> optr -> Malloc.M R) bail :
  steq (am_take st k bail) (sbind (am_take st kS bS) (KF k bail)).
Proof. unfold am_take. nat_auto fail. Qed.

Lemma am_carve_nat {R} st p (k : mstate -> optr -> Malloc.M R) bail :
  steq (am_carve st p k bail) (sbind (am_carve st p kS bS) (KF k bail)).
Proof. unfold am_carve. cbv zeta. apply am_take_nat. Qed.

Lemma am_finish_nat {R} st nu (k : mstate -> optr -> Malloc.M R) bail :
  steq (am_finish st nu k bail) (sbind (am_finish st nu kS bS) (KF k bail)).
Proof. unfold am_finish, bad_answer. nat_auto ltac:(apply am_carve_nat). Qed.

Lemma am_after_brk_nat {R} st nu (k : mstate -> optr -> Malloc.M R) bail :
  steq (am_after_brk st nu k bail) (sbind (am_after_brk st nu kS bS) (KF k bail)).
Proof. unfold am_after_brk, bad_answer. nat_auto ltac:(apply am_finish_nat). Qed.

Lemma alloc_meta_nat {R} st (k : mstate -> optr -> Malloc.M R) bail :
  steq (alloc_meta st k bail) (sbind (alloc_meta st kS bS) (KF k bail)).
Proof.
  unfold alloc_meta, bad_answer.

  generalize (if c_init_done (ctx st) =? 0 then upd_ctx (fun c => set_init_done 1 (set_secret (s_secret st) c)) st else st) as st'. intros st'.
  cbv zeta.
  nat_auto ltac:(first [apply am_take_nat | apply am_after_brk_nat]).
Qed.

Lemma ta_fin_nat {R} st m mask (k : mstate -> Z -> Malloc.M R) (bail : Malloc.M R) :
  steq (ta_fin st m mask k) (sbind (ta_fin st m mask kS) (KF k bail)).
Proof. unfold ta_fin. cbv zeta. nat_leaf. Qed.

Lemma try_avail_nat {R} sc st (k : mstate -> Z -> Malloc.M R) bail :
  steq (try_avail sc st k bail) (sbind (try_avail sc st kS bS) (KF k bail)).
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_MallocNat ()) [] "#$I1p%1p%2p'2p200g0000S1!s-$NS11Q11Q!s4$1jS12f4O1pB1000!s+%Q12f3O1g003?S13f2f3O2g004Yg0061S14g006SS15g007kS16g009DS17Q10f6Q14Q15Q12f7O1f0g00:\S18Q12f8!s|$;<S19g00;ZS1:g00<7S1;g00=RS1<f5f0O2S1=O1S1>g00?2S1?O2O1S1@g00?PS1Af7f5f0Q1>f4O5Q!t^$@jS1B!uN$5O2S1C!t=&Q18!t^$CO1S1DQ!t>$AJS1EQ1=O1Q1?O2S1F!u%'DQ13g00BeS1Gg00D@S1Hf6O1f0f5O3S1If6!v$$E[S1JQ1Cg00F=S1K!tF%Q1GQ1H!ul$1f6O3S1Lf0O4!sX$F]S1M!tU&Ni201xi212m1n10112000021012100!tZ+g00G?S1O!tx&JQ1CQ!t9'g00HYS1Pf7!s?$!vR&Qf6O3!tA%Q1N!t%5n010!s#$!s<$S1RQ!vQ'Q12f9O1f0!s8$CQ1!xs$;!v^&!s9&O2S1Sg00J7Q1:Q1EQ1<f1!tH%TO1S1Ug00JUS1Vg00L2S1WQ1TO1O1O2Q19!wA%MP!s:$!w>$O1O2S1X!uf'SQ1O!sC$S1Y!u^$!tT%!vz+Pf:Q1Qf2!uX%!tM&2f0!y1%ZO4!s[5!tl$4S1[Q1UO4S1\i222mn!v72200Q1\!v:3]!v:0=O1f1!s80?!v:&C!uO%NnS1^f2Q1V!uF'0g00OLS1_!uK&`g00PeS1af2g00RIS1bQ1Bg00RdS1c!v}&dQ1dg00SBQ1dO1S1e!uB$c!st%S^g00T<g00TZS1fO1O4S1gQ1_!v$%!vm$hO1S1iO5O2Q1?i231a!ud2300O1S1j!sG$O2S1k!u='9g00U?Q1YQ1Q!vs%l!uB'CQ!wZ&!wQ'>!wQ-S1mQ1[!vs7!sc+`!zw/V[!~s$XC!tG$!s1$`g00Y=S1nQ1WQ1hO1g00YZS1oQ!u]$2S1pg00Z8g00[US1qQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%pg00\4O1!s$~!s$~!s$~!s$~!s$~!s$~!s$WQ1n!#<3'Q1iQ1af3Q1bQ1d!s%$eQ!#;;'3f2O2O1!#;5%!#;04Q1og00\SS1r!#9@$1O2S1sQ1ng00]8S1tg00^PS1uQ1ug00^mg00`KS1vQ1h!tY%tO2S1wQ1sO2O2Q1wO4S1xO2Q1pQ1x!#>s/1Q!#:N'f2O3f1O4Q1[i241g!th/112400S1y!sc3[!s7-100S1zg00ajS1{f@f0f!#I'+cLS1|fB!t=$r!s%%g00deQ!u\,!s$&S1}!#BY$f0!#BQ%S1~Q1AfBg00eJS20Q1v!#CM$!vg$f1O2S21f2f0f?O5f>O5i254maskpB0125i263st4!s3$6f<O5i273st3i282m3n20!u^'120127128i291pi2:3st2i2;2m2!sL&9!sL$112:12;!s`01129!t:$<3st1!sU3<12!#BX$!#IV%Ff4Q1I!uU$g00fkS22Q!#KP$7g00hES23g00i]S24O1Q10f4pB0000O5!#Cy0i2=5step!#Ha%=!ws'9!#G^11S25f3f4!t@$i2>1m!xL2>00g00k?S26!tW%!{3$!#Di$0O2S27O1S28!#M?,Q28O1S29f0Q18Q29Q1@Q1AQ28!#LT%g00lWS2:!si,;O5!#LE$!sT$!#I>,!sk%!#I:&29Q!#FG-29!#FC-29Q1zQ1{Q28!yu,Q1|Q28Q1}Q!y?$Q28Q!x~%Q2;O5g00n2Q!u7%<O5!y&%!x{%S2=Q2<O5S2>!x;37128!xcK!x\;29Q1FQ!uy'!x_&4Q!xZ'!tv$3Q!xQ&Q2<!xR'S2?!xU1!xLE@!t5+!xS%4!xN8oMS2A!sM&6f3f2O5O6O!wv$5!x-$8!s%$!xq&f9!zq&:!#M{$Af9f7f2Q1;Q1<f7f2O2S2BO1S2Cf6!xJ+!sV%!s`$D!#N1%2B!#Ql&2D!#Ql-!#Q2%8O1f2f7O3S2Ef8O2!#PE1!sL&9O1f3f8O3S2F!#P==!t--O!tG&!st2Pf9Q1Qf8!#Q+N2G!#M^/;!#Q+3=!ui&SQ!#P'/!#O{9<!#O{/ZO4Q1\!#OGF2H!#O52!#OG1A!#OG+!#M9'!#M#<@!tU0!#L|7!#8?C2IQ1{fB!}C0fD!}B+fD!}A&fAO5f@!}51f>O5!#6}6!}-c!zA&2Df6Q2E!z8$!}'+f9!}&-f6!#6U8!|~CQ!#5|'28!|4%!#4q$AQ28!|1$2CQ!#5E0!yW/!#5E3!xE/!#5E32IQ!#4L{2D!#4L+!vG%4Q!#4&RQ!#3X'9f6f5!#3X&g010hS2Jf8f6f1!#3:%6!#=B$KO1f5f4O6!#3+0K!#3+%!#3%0Lf7!~q52E!~aLK!~a88Q1Qf7!~aN!su$!#57$!#5u&:!#5H+!~o,!}@'<!#3%3>!#3%O=!#3%ZL!tU0@!#3%3B!#3%OA!#3%fMQ1{fC!#3%0E!#3%+E!#3%&BO5fA!#3%1?!#3%{;O1!#aI+8f3O2!#:D'Nf7Q2F!s3&O!#3B+:!#3B-7!#=E+P!|AC!#37/!yN'!~f+!~t:L!~t?M!~t~N!~t-!u|$4S2Q!~wF!~i,:f7f6O5S2R!#?F&C!zC-!|O'<!zW0=!|@4?!|@Em!|&PS!#;s2!|&2C!|&PB!|&gTQ1{fD!|&1F!|&,F!|&'CO5fB!|&2@!|&v!zg/<!z\?S!z\?T!z\w!yt+<f9f8!#F9+!wV%!#6XK?!#6XX!sy$!z[+!{%'A!zo0B!#8U3D!yz4F!yzPE!yzgUQ1{fG!yz1I!yz,I!yz'FO5fE!yz2C!yza!yf0!vK-!#5R3!yW2U!yWb!yC,Af>f=!yC,!wq%!#493E!wj3!x62H!w|,:Q1^f3Q!#nL'!x3EG!x3gVQ1{fI!x31K!x3,K!x3'HO5fG!x32E!x3M!ww0E!~_6!wi+V!wiN!wU,EfBfA!wU&1!vA'!vw-4!vwOH!vwe!s|$!x}4J!xk0K!x}%{fL!wE1N!wE,N!wE'KO5fJ!wE2H!wE9!w10J!w12!vz9!vf,JfGfF!#5Z0g012XS2W!u:&MQ1{fM!u$1O!u$,O!u$'LO5fK!#Xf2XfIO!}s1M!#Yl,2;!#Y,%Y!t_,MQ!s[%S2ZO6S2[!sc22>!sQ-fJ!sP%\O6S2]g014;S2^!t{&!tJ'!u>,!ss5YQ!v]2N!t++Q28!uf+!#[\3!#aq+3!#aq+_f3!#[q%Q!#[g4`Q2<f0O6!u4,NfKfJO5S2aO6i2?1r!sQ$?S2bO6S2cQ!uG$5fS2d!u%3YQ2ZQ2bg017IS2e!sE+Q2YO4!tz$4Q27!zD,O!tC,O!x2,Q!x2,Q!uH/4!uH,ff4f0fNO5fM!zI2K!uB%!vX-O!vXI!sy$!vC9!v@4OfLfK!zZ+27!{A'!#;~,Q!sT,Q!uQ,S!uQ,S!uQ/6!uQ,gf6f0fPO5fO!uQ2MQ1JQ27f0O2S2h!u\2Q!u\I!t+$!u\<Q!s}%!u/+fNfM!}900g018e!sE&T!uC,T!uC/7!uC,if7f0fQO5!tN'!s7$!tN$fP!t7,TfQfPO5S2jQ2JfT!sM&!s;$6Q!y^'fTfPO4!w$,T!sh4Q1M!#d5%kO6O5eO;!sT-!sR-!wV,V!u9,V!u9/9!u9,lf9f0fSO5fR!wV2P!wV%!#7W&0!$-W$O2S2m!wc2T!wcI!t9$!wc>!s}$j!uQ$!tW01f0O2i2@1z!#:9'1!#6Q$>12@!sK$9f0O1!vi,NfJ!vi/NfJ!#3s2<Q2a!t8$!sL-!#3%,!va,P!va,PQ!#3q$fMO5fL!vL2JQ2k!v52!#5&02`!tD$!sK$!tI%i2A1o!#;:$A01!#ND&1!sw$?O:g01:Gp,4CE__!tq&MQ2]Q2c!#6Z/]!#6Z2!s4,!#4I$!tT1!#jO&nO6S2oQ2\O6!sx$!#5C0>Q!sB$!s%$^!#9+'!sb%!sm$e!vS6fKfJf0O6O4!u9-;i!t]/!#6G%nQ2\O8O8O7O8O8i2B2a0!sZ$B!s+$>!xa%!x\63pB2129!sL$;!s+$:!sR?0!y6,!sL89!sF$!sx+!wA%<!sxB!z&&DQ1!#k40;!#W>%<O1f0f8!#im%:O1f4f9O3S2p!#cP1;!#W4-8!#cP8!xK0!t0$!#?D$!#U6'p!#a+8!w],;f8f7O5S2q!#7v&!x&':Q2O!|5/:Q2O!t>0:Q2QQ!#UY$eg01=G!sO,!#Y=3!sY$!tz02<Q2qO6S2!#<O$3!s?$!tJ';f7!tI/;f7Q2r!~W'BO7!td0P!td3?!td'i2C1bn0112C01!#DP$!x>$C!|e7212A!sR7!t:,7Q!#L`17Q2@!vi,7f4f3!#9#$!tw%3!#3}05f2f3!#\d%s!uU/5Q2s!s~05!#rM+3!x/&!t3'5f2f1!t3&!u<2300!u<%!t$,4g01>`S2tf4f3f2!zy$!u914Q2tQ28f3f2!#C~&!t;,4!sW%!vj&D4bail!uP$Di2E1!#|n$Ei2F2st!s2$Fi2G2sc!s2$Gi2H1R!s1$Ho").
Qed.

Lemma ag_tail_nat {R} lay st sc m p cnt ai (k : mstate -> optr -> Malloc.M R) (bail : Malloc.M R) :
  steq (ag_tail lay st sc m p cnt ai k) (sbind (ag_tail lay st sc m p cnt ai kS) (KF k bail)).
Proof. unfold ag_tail. cbv zeta. nat_leaf. Qed.

Section AG.
Variable lay : layout_hook.
Variable rec : forall R, mstate -> Z -> Z -> (mstate -> Z -> Malloc.M R) -> Malloc.M R -> Malloc.M R.
Hypothesis rec_nat : forall R st sc req (k : mstate -> Z -> Malloc.M R) bail,
  steq (rec R st sc req k bail) (sbind (rec _ st sc req kS bS) (KF k bail)).

Lemma alloc_group_nat {R} st sc req (k : mstate -> optr -> Malloc.M R) bail :
  steq (alloc_group R lay (rec R) st sc req k bail)
       (sbind (alloc_group _ lay (rec _) st sc req kS bS) (KF k bail)).
Proof.
  unfold alloc_group, bad_answer. cbv zeta. nat_call (@alloc_meta_nat); [|nat_leaf].
  nat_case; [|nat_leaf]. nat_case.
  -
    match goal with |- steq _ (sbind (let '(_, _) := ?p in _) _) => destruct p as [cnt' needed] end.
    nat_vis. nat_case; [nat_vis; nat_leaf|]. nat_case.
    + nat_call1 (@free_meta_nat); nat_leaf.
    + nat_case. cbv zeta. apply ag_tail_nat.
  -
    nat_call rec_nat; [|nat_leaf]. nat_case.
    + nat_call1 (@free_meta_nat); nat_leaf.
    + nat_case; [|nat_vis; nat_leaf]. cbv zeta. apply ag_tail_nat.
Qed.
End AG.

Lemma alloc_slot_nat lay fuel : forall R st sc req (k : mstate -> Z -> Malloc.M R) bail,
  steq (alloc_slot lay fuel st sc req k bail) (sbind (alloc_slot lay fuel st sc req kS bS) (KF k bail)).
Proof.
  induction fuel as [|f IH]; intros R st sc req k bail.
  - cbn [alloc_slot]. nat_vis. nat_leaf.
  - cbn [alloc_slot]. nat_call (@try_avail_nat); [|nat_leaf]. nat_case; [nat_leaf|].
    eapply steq_trans; [apply (alloc_group_nat lay (fun R => @alloc_slot R lay f) IH)|].
    eapply steq_trans; [| apply steq_sym; eapply steq_trans; [eapply steq_sbind; [apply (alloc_group_nat lay (fun R => @alloc_slot R lay f) IH)| intros ?; apply steq_refl]| apply sbind_assoc]].
    apply steq_sbind; [apply steq_refl|]. intros [[st2 go]|]; cbn [KF sbind]; [|nat_leaf].
    nat_case; [|nat_leaf]. cbv zeta. nat_call1 (@queue_nat); nat_leaf.
Qed.
End WithCeiling2.
