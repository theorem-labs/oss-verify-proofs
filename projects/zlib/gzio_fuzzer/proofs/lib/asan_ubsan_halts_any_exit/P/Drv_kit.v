(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Drv_kit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 9 of its 315 lines of code are new or changed and 6 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 4 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP MonadX.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.MallocP Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim STree Malloc Monad Stdio ZApi ZHarness ZInst ZTarget Target Driver Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Layout Exit Printf_stdio_iface Zlib_iface Driver_iface.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Drv_kit () := KReplay.lz_vm "##v1I47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes6option00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Stdio9stdout_st00C:!t#c1P7Drv_kit<WithCeiling08agree_on!t0|;!u=&addrC!v>d1P4Exit!s{'file!w]25Logic2ex00!ww<4list!sF4!s`%3and00!txe3Lib4Step8rw_cells!szi5Image5psegs!{`>Z!{;I1!wYg6Layout:file!ua%!w@=bool!v}g!|70o_activeC56Stdlib6ZArith6BinInt1Z3add!vK@1!t`j6Prelim7zlength!u^p6so_buf!szp8so_first!wXtlbf_nl!}S:q00!wr<4landC!#8E?;bv_unsigne!xE-!~C82I!}+iCells4cell00K!syt5!u<<3nat!~%/!sE71!uzB1C!sF+5Lists7ListDef6!xi$nC!#:w;!{+v8to_bytes!xo<2leK!#3F@!v-3!#8B+1K!#7z;1!#;%{>!#80&_agre!#44<2lt!sB<6of_natC!yqn:!tb%size!vN9or01C4!t_&9micromega;ZifyClasses7rew_iff!sMB9and_morph!sOB6eq_iff!x-:q!t^D5mkrelC!se78iff_refl!tQCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!}u@0I!sj5:ZM!su,!y@$!x{$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#>B<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#7z<!v>%!t8J5!t8E3!t8<!#L#&2!x9<8B!v;&C!zb@CZ!sT$Checker_sound!#7jA1!sxA=!sx0C!{><4fi!t94!#55+2!#LE~derr!#LEk;Stdio_iface<!t&&wfile!u8{1<upd_so_keep!#Kbe!t4,5!sx$!#Rji4Prog6PState!#Rf|16but_so!#H~p!w#%C!v#n5ps!sxr9set_so_ps!vz|Bs!{A$writev!z,k!w--<!t-/!{/o:!tz$_bind!u#kMonad5m!syt4mget!sxrr!sxr1MK!xeo!#^^,1!#OKh6Decode4sret!#WJl!vl&sys!#PFiNodes4node05!|Wp:TIOCGWINSZC!voo9dec_ioctl!vrrunr!~No9!~N%!|Xh!s|,8!s|%if!tyvsys!s|v!vuy!#3Um!zl$>!~^&writefn!{pqout_pieces!#Xk;8list_!#7om!uL0f!uM$x!#='{D!v\1!#=,%!#dn;ltb!sC=sub!uzp=STDOUT_BUFSIZ!t%qafter_last_nl!#Z+<to_nat!xj<3app!#_;:5skipn!y'xvprintf".
Open Scope Z_scope.

Notation psegs := Image.psegs.
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Rnd.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Definition agree_on (P : Z -> Prop) (m m' : mem) : Prop :=
  forall a, 0 <= a < 2^64 -> P a ->
    m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).

Lemma agree_on_refl : forall P m, agree_on P m m.
Proof. intros P m a _ _. auto. Qed.
Lemma agree_on_trans : forall P m1 m2 m3, agree_on P m1 m2 -> agree_on P m2 m3 -> agree_on P m1 m3.
Proof. intros P m1 m2 m3 H1 H2 a Ha HP. destruct (H1 a Ha HP) as [E1 W1]. destruct (H2 a Ha HP) as [E2 W2]. split; [congruence|auto]. Qed.
Lemma agree_on_mono : forall (P P' : Z -> Prop) m m', agree_on P m m' -> (forall a, P' a -> P a) -> agree_on P' m m'.
Proof. intros P P' m m' H HP a Ha Hp. apply H; auto. Qed.

Lemma agree_on_of_munch : forall W m m', munch W m m' -> wmono psegs m m' -> agree_on (fun a => outside W a) m m'.
Proof.
  intros W m m' MU WM a Ha Ho. split; [| intros H; apply WM; exact H].
  apply MU. unfold wa. rewrite unsigned_lit by lia. exact Ho.
Qed.

Lemma agree_of_heap_pres : forall LB SP m m', rheap_pres LB SP m m' -> agree_on (rclient_addr LB SP) m m'.
Proof. intros LB SP m m' H. exact H. Qed.
Lemma agree_of_lx_pres : forall LB SP X m m', lx_pres LB SP X m m' -> agree_on (lx_client LB SP X) m m'.
Proof. intros LB SP X m m' H. exact H. Qed.
Lemma agree_of_drv_pres : forall LB SP m m', rdrv_pres LB SP m m' -> agree_on (lx_client LB SP DRVW) m m'.
Proof. intros LB SP m m' H. exact H. Qed.

Lemma bytes_at_agree : forall P m m' A bs,
  agree_on P m m' -> bytes_at psegs m A bs -> (forall a, A <= a < A + Z.of_nat (length bs) -> P a) ->
  bytes_at psegs m' A bs.
Proof.
  intros P m m' A bs HP (H0 & H1 & HB) HR. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite <- (HB i Hi). unfold mrd.
  destruct (HP (A + Z.of_nat i) ltac:(lia) ltac:(apply HR; lia)) as [E _]. rewrite E. reflexivity.
Qed.

Lemma wr_at_agree : forall P m m' A n,
  agree_on P m m' -> wr_at psegs m A n -> (forall a, A <= a < A + n -> P a) -> wr_at psegs m' A n.
Proof.
  intros P m m' A n HP (H0 & H1 & HW) HR. split; [exact H0|]. split; [exact H1|].
  intros i Hi. destruct (HP (A + i) ltac:(lia) ltac:(apply HR; lia)) as [_ W]. apply W. apply HW. exact Hi.
Qed.

Lemma rw_cells_agree : forall P m m' A cs,
  agree_on P m m' -> rw_cells psegs m A cs -> (forall a, A <= a < A + Z.of_nat (cells_size cs) -> P a) ->
  rw_cells psegs m' A cs.
Proof.
  intros P m m' A cs HP [[Hwf HB] HW] HR. split; [split; [exact Hwf|]|].
  - eapply bytes_at_agree; eauto. rewrite cells_bytes_length by assumption. exact HR.
  - eapply wr_at_agree; eauto.
Qed.

Lemma stk_agree : forall P m m' lo hi,
  agree_on P m m' -> stk psegs m lo hi -> (forall a, lo <= a < hi -> P a) -> stk psegs m' lo hi.
Proof.
  intros P m m' lo hi HP ST HR. destruct ST as (H0 & H1 & HW). split; [exact H0|]. split; [exact H1|].
  intros i Hi. destruct (HP i ltac:(lia) ltac:(apply HR; lia)) as [E W]. destruct (HW i Hi) as [W0 [b Hb]].
  split; [apply W, W0|]. exists b. unfold mrd in *. rewrite E. exact Hb.
Qed.

Definition stdout_addr (a : Z) : Prop := (RSTDOUT <= a < RSTDOUT + 232) \/ (RSTDOUT_BUF <= a < RSTDOUT_BUF + 1024).
Definition stderr_addr (a : Z) : Prop := RSTDERR <= a < RSTDERR + 232.
Definition ssp_addr (a : Z) : Prop := (got_ssp <= a < got_ssp + 8) \/ (ssp_guard <= a < ssp_guard + 8).
Definition lxs_addr (a : Z) : Prop :=
  (LX_GOT_STDERR <= a < LX_GOT_STDERR + 8) \/ (LX_STDERR_PTR <= a < LX_STDERR_PTR + 8).

Definition zls_addr (a : Z) : Prop :=
  (ZL_RELRO_LO <= a < ZL_RELRO_HI) \/ (ZL_GOT_LO <= a < ZL_GOT_HI) \/ (ZH_STATICS <= a < ZH_STATICS + 16) \/ (ZL_MREPL <= a < ZL_MREPL + 4).

Lemma stdout_file_agree : forall P m m' so,
  agree_on P m m' -> (forall a, stdout_addr a -> P a) -> stdout_file m so -> stdout_file m' so.
Proof.
  ltac2:(KReplay.run1z (kr_t_Drv_kit ()) [] "#%2gp%1p%2p'2g0000S10p-0pB1000g000NS11g0011S12g001OS13Q!s%1g0024S14O1O1S15O1S16O1!s4%7O1S18O1S19g002YQ11Q12Q!sG%S1:O1!t9%S1;Q1;g003;g004Tf3f2f1O3Q10g0066f0O1f6f1!sV'i201apB1120g007[S1<f4f2O2g0090S1=Q19!s%$!s/,g009JS1>Q1:O1S1?Q1?!sE$?Q1?g009jS1@g00:ES1Ag00;YS1Bf9g00<kS1C!ud/=IS1D!ux-!s25D!s%'3Q!v6'E!s,%F!v8%!s$9S1Gg00=nS1Hf3g00?DS1I!uy%?dS1Jf7O1g00A;S1KQ!tb-!tK7!s;/DQ!tFAO1S1L!sw47!sE/MO2S1Ng00AXS1On010!s#$20100Q!ts$Q!tn%Q1KQ1Lg00B6S1P!u3%CLS1Qf7O1O2S1RO2Q!sh00!sh4L!sG:g00D`S1S!sL%C!us7!v#8!s/%!zX$T!uG'UO!v%<V!t&1D!x>1!s/+!sh>W!u43LQ1M!s|$4O1f2!uD+F6S1X!uD/!y<&Y!s6$D!s%~!zU'Z!u;;!s$GS1[!u_01f1O;O4Q!|W$GMS1\!u]%GgS1]g00HES1^Q18f3O2!w&1T!sy,_!y6$O3S1`Q1@Q1AQ1Bf9!yj%HoS1ag00IOS1bg00JbS1cg00L5S1dQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%Dg00LTO1!s$~!s$~!s$~!s$~!s$~!s$&S1e!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~1O1S1ff0O2g00M3S1gQ1bO1O3S1hO4Q1@Q1\!#l\$MSS1iQ1:g00N2S1jQ10Q!#hq&f0O3g00NRS1k!s;'1O3!#c\$OhS1lQ1RQ1MO2!su$IQ!#k_'PDS1mO3!s=$>Q10O1Q1Qf8O1Q1g!s5$O3!#n}$O2!s$'i218bufbytespB0121O2i224tail!s6$!sJ$34mode!s6$3O2i245flag!sW%4Q1<f5f4O2f0!#oY1Q!#oL0!#d}+;Q1GQ1Hf3!#k?+9O1Q1NQ!#lJ<9!#lJ&Q1P!vM&9!#l@$n!#l@?9!#l@>Q1S!sG%VQ!#jSHQ1X!sW%YQ!#hK;Q!#g`-;!sn$!xm/Q!xh$Q!xc+9!xc'Q!x^%9!x^+Q1lQ1n!xY2!tL$!xT5:!xT?!xH'!x@'!x8'!wsH<!ws&4!vr,:!wsC:!ws5:!ws%o!ws@:!wsC:!wsS:!wsD\!sP$]Q!#m1$4O2Q!#lr'!u{0!x5B:!x52:!x51o!x52:!x59;!x5UQ1<f9f8!}6/!x8:>!x8&6!w7,<!x8C<!x85<!x8%p!x8@<!x8C<!x8S<!x8R6!x89>!x8D<!x82<!x81p!x82<!x89=!x8O!w|??!w|&7!v{,=!w|C=!w|5=!w|%q!w|@=!w|C=!w|H!#7~'X!sW%!w|N7!w|9?!w|D=!w|2=!w|1q!w|2=!w|9>!w|MQ1<f=f<!}-%!x#7A!x#&9!v~,?!x#C?!x#5?!x#%r!x#@?!x#C?!x#H5!x#,?!x#R9!x#9A!x#D?!x#2?!x#1r!x#2?!x#9@!x#G!wk6B!wk&:!vj,@!wkC@!wk5@!wk%s!wk@@!wkC@!wkH!#7e'X!sW%!wk62!wk::!wk9B!wkD@!wk2@!wk1s!wk2@!wk9A!wkEQ1<fAf@!|d+!tq'D!wn&<!vm,B!wnCB!wn5B!wn%t!wn@B!wnCB!wnH8!wn,B!wn:4!wn:<!wn9D!wnDB!wn2B!wn1t!wn2B!wn9C!wn?!t],E!wZ&=!vY,C!wZCC!wZ5C!wZ%u!wZ@C!wZCC!wZH!#72'X!sW%!wZ65!wZ:=!wZ9E!t0$aQ1bQ1cQ1ff1O2Q!#O`'!wq>!um$!$>c$k!s6'!wq-u!wq2C!wq9D!wq=Q1<fEfD!|Y%!tz$G!ww&?!vv,E!wwCE!ww5EO1!t-%!wt<E!wtCE!wtH;!wt,E!wt:7!wt:@!wt9H!wt34!wtJF!wt$4!wt+F!wt1P!sM/!x$2F!x$9G!x$?!uF4A!uF9I!uF35!uFJG!uF$5!uF+G!uF9G!uF6G!uF9H!uF;Q1<fIfH!zF%!uL1C!uL9L!uL38!uLJJ!uL$8!uL+J!uL9J!uL6J!uL9K!uL=!t|'M!t|39!t|JK!t|$9!t|+K!t|9K!t|6K!t|9L!t|9Q1<fMfL!~h-O!u&3;!u&JN!u&$<!u&+N!u&9N!u&6N!u&9O!u&;!tP:O!tP$=!tP+O!tP9O!tP6O!tP9P!tP7Q1<fQfP!zt+!tV4Q!tV$?!tV+Q!tV9R!tV6R!tV9S!tV9!sv1S!sv6S!sv9T!sv5Q1<fUfT!uL%!s|-U!s|6V!s|9W!s|5g00PdS1v!$Ql4!#H=&!#HF3\!#a94[O!#:%A!sG$!#:%0[O1O2S1wO!#:+>!s^$!#:+>!sG$!#W2N!sW$!#a9J\!#C<C!u<$!#C<,[!ya1w!w_2[!w_9\O!#\&S!s-&4fQQ!x+0!w{:[!w{&T!vz,Z!w{CZ!w{5Z!w{%x!w{@Z!w{CZ!w{SZO!#R0PTO!#:;7[!x=DZ!x=2Z!x=1x!x=2Z!x=9[!x=UfM!x5$!x+:Z!x+&S!w',Y!x+CY!x+5Y!x+%y!x+@Y!x+CY!x+HO!x+,Y!x+RS!x+9Z!x+DY!x+2Y!x+1y!x+2Y!x+9Z!x+MfI!w|-!tv'Y!ws&R!vr,X!wsCX!ws5X!ws%z!ws@X!wsCX!wsHN!ws,X!ws:JO;S1{!wv8R!wv9Y!wvDX!wv2X!wv1z!wv2X!wv9Y!wvEfEg00Q>S1|!tj&X!wj&Q!vi,W!wjCW!wj5W!wj%}!wj@W!wjCW!wjHM!wj,W!wj:IO;S1~!wj8Q!wj/S20!wm,X!t6$!#D~,EO!#D~,S21O4S2!#CZ<!uy$fE!x2+W!x2%S2!x5+}!x5$S24!x8,W!x89X!x85S25O2S26O2S27O2S28O2g00QYS29fZfY!x8&~fVfA!t`$!tB%Gf0O2S2:g00SAS2;f0!x%$Gg00S]S2<g00T=S2=Q1{!t~$!yB$fWf1g00UT!sl,1O2S2>Q2;f!xj%G!$as0!$ee$!$cP/S2?O2S2@O2O2S2A!sq'L!sq%B!sq&N!sE%Cg00UnS2DQ1@Q!t612<Q1eO1S2EO2S2FO2S2GO2Q2Ag00VUS2H!sV$G!s\210f0i251x!{^$5Q2?O1S2IO2S2J!vW$W>S2K!s[$>g00WdS2Lp-0Q2>!|w$!s1%Q2>O3eO3g00X>S2M!vv$0Q2;!t,$!t$';!s=%g00Xc!tQ$f0O2O1i261y!sJ$6!sP%S2Nf1f1Q2LQ10!u|%OQ2FQ2Jg00YAS2!|[%!s%2K!t:/!s1:K!tg'L!tV%Yg!ta+ZJQ1K!ta&4O2i271m!s]$7i281n!s1$8S2Q!vR$G!sh%Q1!w#$EQ2Ig00ZnS2Rg00[SS2S!tg,2<!w`$!t_82S!so&2<f0O!#8s&5S2TQ1eQ2?!sD'?O2O<OBO<O6f0O4Q2!zx%gg00\2S2UO1Q1>Q2UO1g00\^!vU+Vg00]<S2W!|0$g00]ZS2Xg00^>S2Y!s;'^iS2Zg00_HS2[Q2[g00_hS2\g00`HS2]Q!sQ&Q2ZQ!sG$Q!sB%lS2^!sB:aPS2_!vw%b;S2`!vK'S2ag00b^S2bg00cE!s>$4O2S2cO4g00chS2dO7Q!t#9Q!sz$Q2cg00dHS2eg00doS2f!s<$aQ!t6%!vL$3O4Q2dO7O7S2gg00eRS2hQ2[O1Q2gO8g00f4!t1,\O2S2ig00fVf0f2!w=$Ig00gHS2j!#9G&g00ghf0f2O2Q2jO3dg00hT!u8$Of1O3O4S2ki294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1!xf$<!sr$@Q2:Q2;f0Q!~q%Q2A!#5/$pB112<f0f3!xK%li2=7__arith!st$=i2>3Ha0!s3$>O3O2i2?2Ha!t'$?!s+$0O8Q1|Q20Q28f=!s1$2Q27Q!#5q+LQ21fVf9!tZ&!#48$0O2S2mQ!#5l'L!{<$=!#8S/F!#8S-!#5y3i3Q2AQ2CQ!#4h%B!#42+!ss$1fO1S2nO2S2oO2S2pO2!sT$H!sQ$p!sW2!|\/MO1S2qO2S2rO2Q2K!sQ$BQ!#4T%B!#4T+BQ2BO3eO3Q!#4O<!#4$&OQ2oQ2rQ!#3q^2Q!ty$L!#32&LO2Q2nQ2qQ2RQ!#3$KTQ1fQ1M!sk'M!~h3C!s=$gQ!~c/Q2VQ!~R&Q2X!|X9!~48!}-B`!u>'S2sQ2bQ2c!|t&!}fCQ2eQ!}\&s!sm'M!}\2tQ!}W+tO8Q2iQ2k!|T%!|H%!|?%!|71!zQ'N!|7%C!|7/Q2l!{|%!{u,!{o63Q26f5!s1$4Q25f1f0O4!s$3i2@3INA!s_$@i2A2BL!s2$A!#8~$n20!#B4&12!s/&i2B1H!sK$Bi2C2BP!s2$C!sW=!sR'D3BUF!s3$D!sS'11!sS;E2F!tX%E!t#+!sR<F2FC!s2$F!s~EG4bufb!s4$G!t$7125!sT+!s+$2!sLH3!sLH4!sLCi2H2H!vo%Hi2I2AG!s2$Ii2J2so!s2$Ji2K2m'!s2$K!s+$7i2L1!s[%Lo").
Qed.

Lemma stderr_wfile_agree : forall P m m',
  agree_on P m m' -> (forall a, stderr_addr a -> P a) -> stderr_wfile m -> stderr_wfile m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_Drv_kit ()) [] "##f&p%1p'2g0000S10p-0pB1000g000NS11g0011S12g001OS13Q!s%1g0024S14O1O1S15O1S16O1!s$%S17O1S18g002YQ11Q12Q!sD%S19O1!t6%S1:Q1:g004Tf2f1f0O3Q10g00iMS1;f0O1f5f1!sT'i201apB1120g00k2S1<f3O1g0090S1=Q18!s%$!s//0!s%$!s/,g009JS1>Q19O1S1?Q1?g009jS1@g00:ES1Ag00;YS1Bf9g00<kS1C!uf/=IS1DQ1D!s:'D!s%-!s823Q!v8'E!s,%F!v:'!s$7S1Gg00=nS1Hf4f1f2f2Q!tI-!t84!s//!s5+5!t0?!t4%I!s|7!s25!s5+F!swCJg00AXS1K!t#'!uk&Lf3!s8$D!s%~!t:'M!tsA!s$AS1Nf0O;S1OO4g00GMS1P!zD%GgS1Qg00HES1RQ17f4O!w[2E!sk,SO2Q1KO3S1TO2i214tailpB0121O2i224wend!s6$2O2i231e!s3$3O2i244mod!s6%4O2i255flags!s7$5Q1<f4O1f0!{DDQ!{7$Q1@Q1AQ1Bf;Q1GQ1OO4Q1TO2!tZ'!tR'!tM'!tE'!t&Q<!t&$Hf5!zj'IQ1JQ1KQ!xg%!vq$O4Q!vi$Q1QQ!v_%5O2Q!vH+!taCQ1<f8!uo/!tbC>!tb&7!tbP7!tbI!tPH?!tP&8!tP64!tP<8!tPGQ1<f<!v+%!tQ@A!tQ&:!tQ66!tQ<:!tQA!t??B!t?&;f1f3f3!t?07!t?<;!t??Q1<f@!ub/!t@1D!t@&=f1f5f5!t@09!t@<=!t@9!t-6E!t-&>f2f6f6!t-0:!t-<>!t-7Q1<fD!u@%!t/-G!t/&@f4f8f8!t/0<!t/<@!t/1!su,H!su&Af5f9f9!su0=Q1Nf1!su7A!su/Q1<fH!tv%!sy$J!sy&Cf7f;f;!sy0?Q1Nf3!sy7D!sy/g00PdS1U!#=-F!wH3P!#4hO!s-$5fEQ!t;0!t2CO!uY&I!#34OIO!#4pMfA!ta$!tXCN!tX&H!tX6D!tX<H!tXGf=!tP1!tG1M!tG&Gf1f?f?!tG0C!tG<G!tG?f9!t?$!t61L!t6&Ff:f>f>!t60B!t6<F!t67f5g00Q>!t#&K!t#&Ef9f=f=!t#0AQ1Nf5O;S1V!t&5E!zh2QYfMfL!sv&VfJf1!sU$@g00OhS1WQ1Gf0O2S1Xg00SAS1Yf0g00A;S1ZQ1Gg00S]S1[g00T=!u`@6O;O1O1O2O2O2fKf1g00Un!vI$!t3$1O2S1\Q1Yf1Q!t%$Q!s|$L5S1]Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Zg00LTO1!s$~!s$~!s$~!s$~!s$~!s$&S1^O1S1_O2S1`O2S1a!#?v%!#4h0!#Px13Q!#Nh0S1bO2S1cO2O2S1dg00VU!si$a!so30f0i261xpB0126Q1bO1S1eO2S1fO2g00W>!sX$\g00WdS1gp-0Q1\O2Q1P!s1%Q1\O3eO3g00X>!#;V&Y!t#$!sz'Y!s=%g00Xc!tK$f0O2O1i271y!sJ$7!sP%f1f1Q1gQ10f1O2Q1`Q1fg00YA!s}'!s%/Z!t10!s19Z!sS'g!tM%Yg!tX+ZJQ1Z!tX&4O2i281m!s]$8i291n!s1$9!v@$G!se%Q1GO2Q1_Q1eg00Zng00[SS1h!ta-[!s%$!tY9h!sl'[f0O!#=j&6Q1^Q1b!sA'bO2O<OBO<O6f0O4Q1d!tz%M3g00\2S1iO1Q1>Q1iO1g00\^!vH&g00]<Q10!s<$]Zg00^>S1j!s8'^iS1kg00_HS1lQ1lg00_hS1mg00`HQ!sN&Q1kQ!sD$Q!s?%lS1n!sB:aPS1o!th%b;S1p!v;'S1qg00b^g00cE!s;$4O2S1rO4g00chS1sO7Q!s|9Q!sw$Q1rg00dHg00d!s6%qQ!t,&bO2O3O4Q1sO7O7S1tg00eRQ1lO1Q1tO8g00f4!t$,m!v3$fVf0f2Q1gg00?DS1ug00gHS1v!z}$Q!s6%hf0f2O2Q1vO3dg00hT!t?$Kf1O3O4i2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1!xL$!#Em$@Q1XQ1Yf0Q!}E%Q1d!#_[$pB112=f0f3f1O2i2>7__arith!sq$>i2?3Ha0!s3$?Q1;f1O1eO2i2@2Ha!t-$@!s+$0O8f0O4!s$,i2A2FL!sB$Ai2B2FC!s2$B!{S%n21010!s#$12!s/&i2C1H!sK$!sQ%1!sQ'01!sQ,126!u'$!sL+2!sLH3!sLH4!sLH5!sLCi2D2HP!s2$Di2E2AG!s2$Ei2F2m'!s2$F!s+$8i2G1!sO%Go").
Qed.

Lemma ssp_cells_agree : forall P m m' c,
  agree_on P m m' -> (forall a, ssp_addr a -> P a) -> ssp_cells m c -> ssp_cells m' c.
Proof.
  intros P m m' c AG HP [H1 H2]. unfold ssp_cells, ssp_addr, got_ssp, ssp_guard in *. split.
  - eapply rw_cells_agree; [exact AG| exact H1|]. intros a Ha. apply HP. cbn in Ha. lia.
  - eapply rw_cells_agree; [exact AG| exact H2|]. intros a Ha. apply HP. cbn in Ha. lia.
Qed.

Lemma lx_statics_agree : forall P m m',
  agree_on P m m' -> (forall a, lxs_addr a -> P a) -> lx_statics m -> lx_statics m'.
Proof.
  intros P m m' AG HP (A1 & A2). unfold lx_statics.
  unfold lxs_addr, LX_GOT_STDERR, LX_STDERR_PTR in *.
  Ltac tr AG HP A := eapply rw_cells_agree; [exact AG| exact A| intros a Ha; apply HP; cbn in Ha; lia].
  split; [tr AG HP A1| tr AG HP A2].
Qed.

Lemma zl_statics_agree : forall P m m',
  agree_on P m m' -> (forall a, zls_addr a -> P a) -> zl_statics m -> zl_statics m'.
Proof.
  intros P m m' AG HP (N1 & N2 & MRP). unfold zl_statics, zls_addr in *.
  assert (TR : forall a : word, P (bv_unsigned a) -> m a = None -> m' a = None).
  { intros a Pa E. pose proof (bv_unsigned_in_range 64 a) as Ra. change (bv_modulus 64) with (2^64) in Ra.
    destruct (AG (bv_unsigned a) Ra Pa) as [E' _]. unfold wa in E'. rewrite Z_to_bv_bv_unsigned in E'. congruence. }
  split; [intros a Ha; apply TR; [apply HP; left; exact Ha| apply N1; exact Ha]|].
  split; [intros a Ha; apply TR; [apply HP; right; left; exact Ha| apply N2; exact Ha]|].
  eapply rw_cells_agree; [exact AG| exact MRP|]. intros a Ha. apply HP. right; right; right. unfold ZL_MREPL in *. cbn in Ha. lia.
Qed.

Lemma stderr_wfile0_agree : forall P m m',
  agree_on P m m' -> (forall a, stderr_addr a -> P a) -> stderr_wfile0 m -> stderr_wfile0 m'.
Proof.
  intros P m m' AG HP (flags & mode & e & wend & tail & F1 & F2 & F3 & F4).
  exists flags, mode, e, wend, tail. split; [| split; [exact F2| split; [exact F3| exact F4]]].
  eapply rw_cells_agree; [exact AG| exact F1|]. intros a Ha. apply HP. unfold stderr_addr. unfold file_cells in Ha. cbn in Ha. lia.
Qed.

Lemma rauxv_ok_agree : forall P m m' B,
  agree_on P m m' -> (forall a, B <= a -> P a) -> (forall a, RAUXV_CELL <= a < RAUXV_CELL + 8 -> P a) ->
  rauxv_ok m B -> rauxv_ok m' B.
Proof.
  intros P m m' B AG HP HC (av & vs & r & rnd & C & A1 & A2 & H).
  exists av, vs, r, rnd. split; [|split; [|split; [|exact H]]].
  - eapply rw_cells_agree; [exact AG| exact C|]. intros a Ha. apply HC. cbn in Ha. lia.
  - eapply bytes_at_agree; [exact AG| exact A1|]. intros a Ha. apply HP. lia.
  - eapply bytes_at_agree; [exact AG| exact A2|]. intros a Ha. apply HP. cbn in Ha. lia.
Qed.

Lemma stdout_addr_client : forall LB SP X a, stdout_addr a -> ~ rin_ivs X a -> lx_client LB SP X a.
Proof.
  intros LB SP X a Ha Hx. split; [exact Hx|]. right; right. unfold stdout_addr, ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO, RMallocRep.RATP, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP in *. lia.
Qed.

Lemma adp_cells_agree : forall P m m' k,
  agree_on P m m' -> (forall a, drv_addr a -> P a) -> adp_cells k m -> adp_cells k m'.
Proof.
  intros P m m' k AG HP (A1 & A2 & A3 & A4 & A5 & A6).
  unfold adp_cells, drv_addr, RINIT_FLAG, RIN_CB, RATX_FIN, RATX_LOCK, RATX_HEAD, RATX_A0 in *.
  split; [eapply rw_cells_agree; [exact AG| exact A1| intros a Ha; apply HP; cbn in Ha; lia]|].
  split; [eapply rw_cells_agree; [exact AG| exact A2| intros a Ha; apply HP; cbn in Ha; lia]|].
  split; [eapply rw_cells_agree; [exact AG| exact A3| intros a Ha; apply HP; cbn in Ha; lia]|].
  split; [eapply rw_cells_agree; [exact AG| exact A4| intros a Ha; apply HP; cbn in Ha; lia]|].
  split; [eapply rw_cells_agree; [exact AG| exact A5| intros a Ha; apply HP; cbn in Ha; lia]|].
  eapply rw_cells_agree; [exact AG| exact A6| intros a Ha; apply HP; cbn in Ha; lia].
Qed.
Lemma rdrv_statics_agree : forall P m m',
  agree_on P m m' -> (forall a, drv_addr a -> P a) -> rdrv_statics m -> rdrv_statics m'.
Proof. intros P m m' AG HP [k Hk]. exists k. eapply adp_cells_agree; [exact AG| exact HP| exact Hk]. Qed.
Lemma drv_addr_client : forall LB SP X a, drv_addr a -> ~ rin_ivs X a -> lx_client LB SP X a.
Proof.
  intros LB SP X a Ha Hx. split; [exact Hx|]. right; right. unfold drv_addr, RINIT_FLAG, RATX_FIN, ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO, RMallocRep.RATP, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP in *. lia.
Qed.
Lemma stack_client : forall LB SP X a, SP <= a -> ~ rin_ivs X a -> lx_client LB SP X a.
Proof. intros LB SP X a Ha Hx. split; [exact Hx| left; exact Ha]. Qed.
Lemma block_client : forall LB SP X b a, In b LB -> blk_addr b <= a < blk_addr b + blk_size b -> ~ rin_ivs X a -> lx_client LB SP X a.
Proof. intros LB SP X b a Hb Ha Hx. split; [exact Hx| right; left]. exists b. auto. Qed.

Lemma implM_get_bind : forall {A} (f : PState -> M PState A) s Q ms,
  implM psegs (f s) s Q ms -> implM psegs (mbind mget f) s Q ms.
Proof. intros A f s Q ms H. unfold implM, mbind, mget in *. cbn. exact H. Qed.
Lemma implM_ret_bind : forall {A B} (a : A) (f : A -> M PState B) s Q ms,
  implM psegs (f a) s Q ms -> implM psegs (mbind (mret a) f) s Q ms.
Proof. intros A B a f s Q ms H. unfold implM, mbind, mret in *. cbn. exact H. Qed.

Lemma bytes_at_read1 : forall m A bs (i : Z) b a,
  bytes_at psegs m A bs -> 0 <= i -> nth_error bs (Z.to_nat i) = Some b -> a = wa (A + i) ->
  ov_read_bytes psegs m a 1 = Some [b].
Proof.
  intros m A bs i b a HB Hi Hn ->.
  destruct (@nth_error_split _ bs (Z.to_nat i) b Hn) as (l1 & l2 & E & Hl1).
  replace i with (Z.of_nat (Z.to_nat i)) at 1 by lia.
  rewrite (bytes_at_ov_read psegs m A bs (Z.to_nat i) 1 HB) by (rewrite E, length_app; cbn; lia).
  f_equal. rewrite E at 1. rewrite skipn_app, skipn_all2, Hl1, Nat.sub_diag by lia. reflexivity.
Qed.

Lemma to_bytes_length : forall l, length (to_bytes l) = length l.
Proof. intros. unfold to_bytes. apply length_map. Qed.

Lemma to_bytes_nth : forall (l : list Z) i c, nth_error l i = Some c -> nth_error (to_bytes l) i = Some (Z_to_bv 8 c).
Proof. intros l i c H. unfold to_bytes. rewrite nth_error_map, H. reflexivity. Qed.

Lemma znth_nth_error : forall (l : list Z) (i : Z), 0 <= i < zlength l -> nth_error l (Z.to_nat i) = Some (znth l i).
Proof.
  intros l i Hi. unfold znth, zlength in *. replace (i <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  destruct (nth_error l (Z.to_nat i)) as [x|] eqn:E.
  - f_equal. symmetry. apply nth_error_nth. exact E.
  - apply nth_error_None in E. lia.
Qed.

Fixpoint tall {R} (P : R -> Prop) (t : itree node (exc R)) : Prop :=
  match t with
  | Ret Unr => True
  | Ret (Ok r) => P r
  | Vis _ k => forall rsp, tall P (k rsp)
  | Pick k => forall bs, tall P (k bs)   (* gzio: every choice *)
  end.

Lemma tall_mono : forall {R} (P P' : R -> Prop) t, tall P t -> (forall r, P r -> P' r) -> tall P' t.
Proof.
  induction t as [[|r]|n k IH|k IH]; cbn; intros H HP.
  - exact I.
  - apply HP. exact H.
  - intros rsp. eapply IH; [apply H| exact HP].
  - intros bs. eapply IH; [apply H| exact HP].
Qed.

Lemma tall_ebind : forall {A B} (P : A -> Prop) (Q : B -> Prop) (t : itree node (exc A)) (f : A -> itree node (exc B)),
  tall P t -> (forall a, P a -> tall Q (f a)) -> tall Q (ebind t f).
Proof.
  induction t as [[|a]|n k IH|k IH]; cbn; intros f H HF; [exact I| apply HF; exact H| |].
  - intros rsp. apply IH; [apply H| exact HF].
  - intros bs. apply IH; [apply H| exact HF].
Qed.

Lemma impl_tall : forall {R} (t : itree node (exc R)) (P : R -> Prop) (Q : R -> machine_state -> Prop) ms,
  impl psegs (at_node psegs) t (epost Q) ms -> tall P t ->
  impl psegs (at_node psegs) t (epost (fun r ms' => Q r ms' /\ P r)) ms.
Proof.
  intros R t. induction t as [[|r]|n k IH|k IH]; cbn; intros P Q ms H HP.
  - exact H.
  - eapply evt_mono; [exact H|]. cbn. intros ms' HQ. split; [exact HQ| exact HP].
  - eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. apply IH; [apply Hk| apply HP].
  - destruct H as [bs H]. exists bs. apply IH; [exact H| apply HP].
Qed.

Section Keeps.
  Context {St B : Type} (f : St -> B).

  Definition keeps {A} (c : M St A) : Prop := forall s, tall (fun p => f (snd p) = f s) (c s).

  Lemma keeps_ret : forall {A} (a : A), keeps (mret a).
  Proof. intros A a s. reflexivity. Qed.
  Lemma keeps_unr : forall {A}, keeps (munr (A:=A)).
  Proof. intros A s. exact I. Qed.
  Lemma keeps_get : keeps mget.
  Proof. intros s. reflexivity. Qed.
  Lemma keeps_upd : forall g, (forall s, f (g s) = f s) -> keeps (mupd g).
  Proof. intros g Hg s. cbn. apply Hg. Qed.
  Lemma keeps_sys : forall {A} n (dec : resp -> option A), keeps (msys n dec).
  Proof. intros A n dec s. cbn. intros rsp. destruct (dec rsp); cbn; [reflexivity| exact I]. Qed.
  Lemma keeps_bind : forall {A C} (m : M St A) (k : A -> M St C), keeps m -> (forall a, keeps (k a)) -> keeps (mbind m k).
  Proof.
    intros A C m k Hm Hk s. unfold mbind. eapply tall_ebind; [apply Hm|]. cbn. intros [a s1] E. cbn in E.
    eapply tall_mono; [apply Hk|]. cbn. intros [c s2] E2. cbn in E2 |- *. congruence.
  Qed.
  Lemma keeps_getk : forall {C} (k : St -> M St C), (forall s0, keeps (k s0)) -> keeps (mbind mget k).
  Proof. intros C k Hk s. unfold mbind, mget. cbn. apply Hk. Qed.
  Lemma keeps_loop : forall {X R} fuel (body : X -> M St (X + R)), (forall x, keeps (body x)) -> forall x, keeps (mloop fuel body x).
  Proof.
    induction fuel as [|fuel IH]; intros body HB x; cbn; [apply keeps_unr|].
    apply keeps_bind; [apply HB|]. intros [x'|r]; [apply IH; exact HB| apply keeps_ret].
  Qed.
  Lemma keeps_if : forall {A} (b : bool) (m1 m2 : M St A), keeps m1 -> keeps m2 -> keeps (if b then m1 else m2).
  Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
End Keeps.
Arguments keeps {St B} f {A} c.

End WithCeiling0.
Ltac keeps_step :=
  first [ apply keeps_ret | apply keeps_unr | apply keeps_sys | apply keeps_get
        | apply keeps_getk | apply keeps_bind | apply keeps_if
        | apply keeps_upd; [intros; reflexivity] ].
Ltac keeps_tac :=
  repeat (intros; cbn beta;
          first [ solve [auto]
                | keeps_step
                | lazymatch goal with
                  | |- keeps _ (match ?x with _ => _ end) => destruct x
                  end ]).

Section WithCeiling1. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Lemma implM_keepsf : forall {B A} (f : PState -> B) (c : M PState A) s Q ms,
  implM psegs c s Q ms -> keeps f c -> implM psegs c s (fun r s' ms' => Q r s' ms' /\ f s' = f s) ms.
Proof.
  intros B A0 f c s Q ms H K. unfold implM in *.
  eapply impl_epost_mono; [eapply impl_tall; [exact H| apply K]|]. cbn. intros [a s'] ms' [HQ E]. split; [exact HQ| exact E].
Qed.

Definition but_so (s : PState) : PState := set_so_ps stdout_init s.

Lemma upd_so_keeps : forall g, keeps but_so (upd_so ps_so set_so_ps g).
Proof. intros g. unfold upd_so. apply keeps_upd. intros [? ? ? ?]; reflexivity. Qed.

Lemma stdio_writev_keeps : forall fd buf s0, keeps but_so (stdio_writev (St:=PState) fd buf s0).
Proof. intros fd buf s0. unfold stdio_writev. apply keeps_loop. intros x. unfold wv_body. keeps_tac. Qed.

Lemma stdout_writefn_keeps : forall l, keeps but_so (stdout_writefn ps_so set_so_ps l).
Proof.
  ltac2:(KReplay.run1z (kr_t_Drv_kit ()) [] "##:mp%1p'2g009JS10g0000S11O1g00lOg003;S12Q12pB1000g00n5S13g00oGS14Q14g010\S15g00_HS16g012<S17!sA%3PS18g014bS19f0O4O5i201gpB1120g0168Q11Q10Q11O!s--3Q!t'$Q15Q!sy$7dS1:Q14f2f1!sm'12s0!sn$1i223buf!s3$2i232fd!s2$3g019>S1;!st-2!sw%:US1<!s='2g01;hQ14O1!u,%=:S1=!sA%Q18f0O1O3i241spB0124O5S1>!sB$!si%6!sz$0?Dg01>L!s9%O2S1?g00D`S1@f0O1!sS/Q!v>$Q18Q19!tM%?[S1Ag00?dS1Bf0!wG$CLS1C!s2&F6S1D!s2&PDS1EO4i252so!t`$5S1FO4S1G!t&$<!u;%A4S1H!ud%BH!t=$Hg01CZg00<kS1Ig0024S1JO1g01DmO2S1Kg01FES1LO4S1MQ1H!s%$?f0!u#2Q1AQ!tu%Q!tp%Q1EQ!u]%O4!t`'NO4S1Og01G\!v1,Pi261ri271ei281vn0112600021012710128S1Q!sj$6S1RO5S1SpB!zV%TO5S1UQ!wa&6g00chS1VO3S1Wn010!s#$20100S1X!v%+!xb%Q!wx4Q!yh$Q1IQ1J!u?+f5O4S1Y!wj5Q!we$gHg00M3!zd&!wW$!un4ZO4S1[!u&'\O5S1]!sB'^O5S1_!sB'`O5S1a!sB'bg01Hn!zR'5O3!{m12Q1>O5eS1c!s2$!{:/!uD%XQ1`g01JD!s@1!z;&UQ1W!s\7GQ1Tf2Q1F!},4Q1GO5e!s/$!s]/H!s8$MQ1Rg01KY!s@1KQ1LO6!so1HQ1M!so$!yd%!t22QO5S1df0Q11f6Q1N!tU6OO5e!vC$7!uA%1g01Lo!sJ/O4!s[4P!s['!}u$!y}$4!y}1Q1dei29!wG&9O9!sj4S!sj'!sC7UO5eg01NE!s=1VO5!sQ4WO5e!sh6X!v}7!zj+^Q!xX<YQ1\f3!zx53!t14Y!t1%f5Q1Z!vx6[!uW?]!sC?_!sC?a!sC?!}I2bO5O5ei2:2H0pB212:i2;1H!s1$;!sc2g01O[!s4$8Q!#9E&ei2<1l!t<$<o").
Qed.

Lemma stdout_vprintf_keeps : forall ps, keeps but_so (stdout_vprintf ps_so set_so_ps ps).
Proof.
  ltac2:(KReplay.run1z (kr_t_Drv_kit ()) [] "##<ep%1p'2g009JS10Q10g0000S11O1O1S12g019>S13g00oGS14Q14g010\S15g00_HS16Q16g012<S17!sD%3PS18g014bS19g003;S1:g00?DS1;Q!s1%dS1<f0O1f0g01?[S1=g00gHg00M3S1>Q11O1g00F6S1?f0!s2$D`S1@f0O1O4n010!s#$20000i202sopB0120S1AO4S1B!tc%Q7S1CQ14Q18Q19f1O4pB0000g00lOS1DQ1AO1!sQ%ROQ10!tE$Q12g00n5S1E!sa$4Q15Q16Q!sp/0O4O5S1Fi212ps!tI$1g01N!sX0g00chS1GO5S1HQ!st=Q1>!tJ'O1O4O5e!tY-Q1FQ13!sa16g01S1!t\,2O4S1I!tr32!ud'Q1DQ1:Q1:pB1!s5$!tX27!uN2i221gpB1122g01TM!t\,!uU21O[S1J!sd431l!sd$3!u/5Q!w`':US1K!s@$:!s=$K!sO':g01;hQ14O1!yd%=:S1L!sP'8!xn$3i241!w<%!wM$M!sB$;g01>!sP%6O2S1Ng01V;S1Og01VXg01W5g00B6S1PQ11g00CLS1Q!sw$2O2Q!s<$f6O2O2S1RQ!uN/6O4S1SQ1;Q1NQ!zN%!u$'!uK%!s?%Og00AXg01XPS1Tf6O1O2S1U!sq/g00MS!tL$1YkS1VQ!sN&1f6O3S1WO4S1XQ!uf&6Q1GO3S1Y!{U1S1Z!w}2!uu$=Q!|`%g01ZKS1[Q11Q!uU%g01Zh!s5$!t>$8!t>$8O3O3!uC+!|f&!|R'\O4S1]!yT%S1^O5S1_!t?<Q!t:/f7!s|=`O4S1a!uC-100S1b!uT01S1c!sV'dO5S1e!tT'ff1!}e&!z}2B!|?$6!z'1!yl%MQ1dg01Hn!s@+O3!sf1:Q1M!sf$:g01JDS1g!t'1RQ1SQ1bf2f6!tI6S!sa$!sY2!us&_Q1a!{g7ZQ1^!sZ4UQ1XQ1Yf2Q1W!t66X!t6$!#3J4YO5eO9!s=4Z!v0%f4Q1\!st6]O5ei251a!w/$5!sg6_O5ef3Q1`!sd6a!tB9b!s=9cO5e!t5<e!sC?!|n/BQ1fO5!u,$62H0pB2126i271H!s1$7!sc4I!ux&1!t,<!#6#+g00Ho!#5:&f2f1O3O4!t:$82IH!sg$8!#80$i292p!z]%9f1O5i2:2_!sH%:!t14g01[F!t3+!#5r$!ud%1o").
Qed.

Lemma but_so_eq : forall s s', but_so s' = but_so s -> ps_m s' = ps_m s /\ ps_brk s' = ps_brk s /\ ps_fa s' = ps_fa s.
Proof. intros [? ? ? ?] [? ? ? ?] E. unfold but_so, set_so_ps in E. cbn in E. injection E as -> -> ->. cbn. auto. Qed.

Definition RHEAP_frame_stmt : Prop := forall s LB m m' W,
  RHEAP s LB m -> munch W m m' -> wmono psegs m m' -> Forall (rclient_write_ok LB) W -> RHEAP s LB m'.
Definition RHEAP_block_range_stmt : Prop := forall s LB m b, RHEAP s LB m -> In b LB -> rblock_range (blk_addr b) (blk_size b).
Definition RHEAP_blocks_nodup_stmt : Prop := forall s LB m, RHEAP s LB m -> List.NoDup (map blk_id LB).
Definition RHEAP_blocks_disjoint_stmt : Prop := forall s LB m b1 b2,
  RHEAP s LB m -> In b1 LB -> In b2 LB -> blk_id b1 <> blk_id b2 ->
  blk_addr b1 + blk_size b1 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b1.

Lemma RHEAP_ssp : forall s LB m, RHEAP s LB m -> ssp_cells m rr_guard.
Proof.
  intros s LB m (st & LB0 & _ & _ & MR & _). destruct MR as (_ & _ & (G1 & G2 & G3 & G4 & G5) & _).
  unfold ssp_cells, got_ssp, ssp_guard. unfold RMallocRep.RGOT_SSP, RMallocRep.RSSP_GUARD in G4, G5. split; [exact G4| exact G5].
Qed.

Lemma bptr_eqb_eq : forall p q : bptr, bptr_eqb p q = true <-> p = q.
Proof.
  intros [[r o] z] [[r' o'] z']. unfold bptr_eqb, aptr_eqb. cbn [fst snd].
  rewrite !andb_true_iff, N.eqb_eq, !Z.eqb_eq. split; [intros [[-> ->] ->]; reflexivity| intros E; injection E as -> -> ->; auto].
Qed.

Lemma lb_remove_head : forall pb D n LB, List.NoDup (map blk_id ((pb, D, n) :: LB)) -> lb_remove pb ((pb, D, n) :: LB) = LB.
Proof.
  intros pb D n LB ND. cbn [map] in ND. inversion ND as [|x l NI ND']; subst. clear ND.
  unfold lb_remove. cbn. replace (bptr_eqb pb pb) with true by (symmetry; apply bptr_eqb_eq; reflexivity). cbn.
  induction LB as [|b LB IH]; [reflexivity|]. cbn.
  destruct (bptr_eqb (blk_id b) pb) eqn:E.
  - exfalso. apply NI. left. apply bptr_eqb_eq in E. exact E.
  - cbn. f_equal. apply IH; [intros Hin; apply NI; right; exact Hin| inversion ND'; assumption].
Qed.
End WithCeiling1.
