(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Drv_kit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 9 of its 315 lines of code are new or changed and 6 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/P/Drv_kit.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 6 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP MonadX.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.MallocP Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim STree Malloc Monad Stdio ZApi ZHarness ZInst ZTarget Target Driver Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.P Require Import Layout Exit Printf_stdio_iface Zlib_iface Driver_iface.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Drv_kit () := KReplay.lz_vm "#$M7I47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes6option00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec5Stdio9stdout_st00C;!t1m7PlainE01P7Drv_kit<WithCeiling08!s^$_on!tB~!tB3;!ua&addrC:!tEw4Exit!t5'file!xE25Logic2ex00!x_<4list!sF4!s`%3and00C!xxn3Lib4Step8rw_cells!t+s5Image5psegs!|\>Z!|7I1!x#y6Layout:file!u}%!wf=bool!wKq!}E0o_activeC56Stdlib6ZArith6BinInt1Z3add!vg@1!tjt6Prelim7zlength!urz6so_buf!t+z8so_first!x$~lbf_nl!~S:q00!xB<4landC!#:,?;bv_unsigne!xm-!#3C72I!}zsCells4cell00K!t'~5!uP<3nat!#3%-!sE71!v6B1C!sF+5Lists7ListDef6!y/$nC!#<s;!{^~io8to_bytes!y5<2leK!#4>@!v83!#9`+1K!#9@;1!#<k~!#<k1>!#9V&!sg%!ua>t!sB<6of_natC!z?x:!tl%size!vj9or01C4!ti&9micromega;ZifyClasses7rew_iff!sMB9and_morph!sOB6eq_iff!xJ:q!t^D5mkrelC!se78iff_refl!tQCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!~C@0I!sj5:ZM!su,!yJ$!y,$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#?V<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#8H<!v>%!t8J5!t8E3!t8<!#NI&2!x9<8B!v;&C!zb@CZ!sT$Checker_sound!#8-A1!sxA=!sx0C!{><4fi!t94!#55+2!#NK~!#NK5err!#NK};Stdio_iface<!t<&wfile!#96r3Mem8bytes_at!wB+!#?H$4List9nth_error!#:y<to_nat!z:D1!u3w2wa!#8r8eq_ind_rC4ELinuxProcessSemantics?!s<2>Riscv!sE+=ov_read!#@l%!u0sArr?!vx+_split!#CH;3app!#9sA;!#=S%_rev!#N;<max!#;/>@!#@1$_!x=%_eq!vw87iff_sym!t534Znat5Nat2Z7inj_iff!sI>9is_nonneg!t}<8max_specI!~R;!#9O6!#<=:2!#6cC5Psatz06!sOK2!tLN1!s{K4!#83=3Pol!#G9-!#SE5!#:+6!#>U+!sDA!#<uF6!sJF3!#:mH!#L?,7!#E2&MorphismsMtrans_co_!}}$v_impl!#EM$ism!s`5?Relation!s6&=eq_Tran!#Yp$!t8?NReflexive_partial_app!t9>!sa,:respectfulI!#3kI<MemImageType7Segment00!t4?@r!to,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!w1E<eq_R!sU=!t4,?eq!u8&!t`'!y=&;setoid_ring>Algebra_syntax8equalit!sS96Ncring;eq_not!tc%5!tO+!{|&6PosDef3Pos3add!#3u;7pos_sub!#6==ul!sC=!s`@o!#7g,!ud0!u7%_initial4Zops!u`?>!sT$plus_com!szH2Zr!x2E8symmetry!x]IS!sT%ic!sU,!#W:05skipnC3!#[Z$7tactics<f_!x=$_help!#9R13Nat!vb05!va$8PeanoNa!sFH8sub_diag!#@V6:!ta$_all2!#9F2!sj$2le!#]z4!#:O,6inj_le!#AY7!t%&pp!#@ov@!#B|&_!#?x%!vX7!{?/!vX7!{_6!#=F2!sIA8inj_succ!vz8!#\Q$!ux$!#HT~!#HT/1<upd_so_keeps!#HUx!tF'5!t2$!#tts4Prog6PState!#tp~!#tp216but_so!#j&z!w_%C!vMx5ps!t&|9set_so_ps!wR~!wR3Bstdio_writev!{3&!w^y<!t8/!|?~kit:!u>$_bind!uCuMonad5m!t'~4mget!t&|r!t&|1MK!yQy!$&H,1!#qWr6Decode4sret!#z:v!w<&sys!#r\sNodes4node05!}kz:TIOCGWINSZC!w?y9dec_ioctl!wB|unr!#3v~it9!#3v$get!t6~kit8!t6%if!uE~!uE,sys!t6~!t6,!we~!we0!#5Ow!|4$>!#4N%writefn!}B{out_pieces!#`;;8list_!#:9w!u`0f!ua$x!#@7~!#@71D!w&1!#@9%!#RR;ltb!uyz=STDOUT_BUFSIZ!t3{after_last_nl!x;~out_vprintf!#FTx4bptr!#wI<prod!#<eu6M!s>$4cptr!#gn73if!ugp!t?&<!s,%!#pI$8bptr_eqb!$G2=N!$Fg-!v;81!~K<4and!#[=,N!{i+Nat1N3eq!#[Z=eqb!#YdD>iff!#cO/!st&4Bool!s'$=andb_true!$'C$!sx3>!#_f'_Prop@and_iff!#cgGF!#bY2!#b%:!#eU3iff!#aK,!v?;6eqb_eq!vB<!sF'!yU77!#\;%!wb<3fs!#pa=snd".
Open Scope Z_scope.

Notation psegs := Image.psegs.
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd.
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
  ltac2:(KReplay.run1z (kr_t_Drv_kit ()) [] "#%2gp%1p%2p'2g0000S10p-0pB1000g000NS11g0011S12g001OS13Q!s%1g0024S14O1O1S15O1S16O1!s4%7O1S18O1S19g002YQ11Q12Q!sG%S1:O1!t9%S1;Q1;g003;g004^f3f2f1O3Q10g006Rf0O1f6f1!sV'i201apB1120g008IS1<f4f2O2g00:0S1=Q19!s%$!s/,g00:JS1>Q1:O1S1?Q1?!sE$?Q1?g00:jS1@g00;ES1Ag00<cS1Bf9g00>?S1C!ud/>]S1D!ux-!s25D!s%'3Q!v6'E!s,%F!v8%!s$9S1Gg00?BS1Hf3g00@jS1I!uy%AJS1Jf7O1g00BkS1KQ!tb-!tK7!s;/DQ!tFAO1S1L!sw47!sE/MO2S1Ng00CHS1On010!s#$20100Q!ts$Q!tn%Q1KQ1Lg00CfS1P!u3%EFS1Qf7O1O2S1RO2Q!sh00!sh4L!sG:g00FdS1S!sL%C!us7!v#8!s/%!zX$T!uG'UO!v%<V!t&1D!x>1!s/+!sh>W!u43LQ1M!s|$4O1f2!uD+HDS1X!uD/!y<&Y!s6$D!s%~!zU'Z!u;;!s$GS1[!u_01f1O;O4Q!|W$IeS1\!u]%J?S1]g00J]S1^Q18f3O2!w&1T!sy,_!y6$O3S1`Q1@Q1AQ1Bf9!yj%KGS1ag00KgS1bg00MDS1cg00NaS1dQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%Dg00O@O1!s$~!s$~!s$~!s$~!s$~!s$&S1e!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~1O1S1ff0O2g00O_S1gQ1bO1O3S1hO4Q1@Q1\!#l\$P?S1iQ1:g00P^S1jQ10Q!#hq&f0O3g00Q>S1k!s;'1O3!#c\$R^S1lQ1RQ1MO2!su$IQ!#k_'S:S1mO3!s=$>Q10O1Q1Qf8O1Q1g!s5$O3!#n}$O2!s$'i218bufbytespB0121O2i224tail!s6$!sJ$34mode!s6$3O2i245flag!sW%4Q1<f5f4O2f0!#oY1Q!#oL0!#d}+;Q1GQ1Hf3!#k?+9O1Q1NQ!#lJ<9!#lJ&Q1P!vM&9!#l@$n!#l@?9!#l@>Q1S!sG%VQ!#jSHQ1X!sW%YQ!#hK;Q!#g`-;!sn$!xm/Q!xh$Q!xc+9!xc'Q!x^%9!x^+Q1lQ1n!xY2!tL$!xT5:!xT?!xH'!x@'!x8'!wsH<!ws&4!vr,:!wsC:!ws5:!ws%o!ws@:!wsC:!wsS:!wsD\!sP$]Q!#m1$4O2Q!#lr'!u{0!x5B:!x52:!x51o!x52:!x59;!x5UQ1<f9f8!}6/!x8:>!x8&6!w7,<!x8C<!x85<!x8%p!x8@<!x8C<!x8S<!x8R6!x89>!x8D<!x82<!x81p!x82<!x89=!x8O!w|??!w|&7!v{,=!w|C=!w|5=!w|%q!w|@=!w|C=!w|H!#7~'X!sW%!w|N7!w|9?!w|D=!w|2=!w|1q!w|2=!w|9>!w|MQ1<f=f<!}-%!x#7A!x#&9!v~,?!x#C?!x#5?!x#%r!x#@?!x#C?!x#H5!x#,?!x#R9!x#9A!x#D?!x#2?!x#1r!x#2?!x#9@!x#G!wk6B!wk&:!vj,@!wkC@!wk5@!wk%s!wk@@!wkC@!wkH!#7e'X!sW%!wk62!wk::!wk9B!wkD@!wk2@!wk1s!wk2@!wk9A!wkEQ1<fAf@!|d+!tq'D!wn&<!vm,B!wnCB!wn5B!wn%t!wn@B!wnCB!wnH8!wn,B!wn:4!wn:<!wn9D!wnDB!wn2B!wn1t!wn2B!wn9C!wn?!t],E!wZ&=!vY,C!wZCC!wZ5C!wZ%u!wZ@C!wZCC!wZH!#72'X!sW%!wZ65!wZ:=!wZ9E!t0$aQ1bQ1cQ1ff1O2Q!#O`'!wq>!um$!$>c$k!s6'!wq-u!wq2C!wq9D!wq=Q1<fEfD!|Y%!tz$G!ww&?!vv,E!wwCE!ww5EO1!t-%!wt<E!wtCE!wtH;!wt,E!wt:7!wt:@!wt9H!wt34!wtJF!wt$4!wt+F!wt1P!sM/!x$2F!x$9G!x$?!uF4A!uF9I!uF35!uFJG!uF$5!uF+G!uF9G!uF6G!uF9H!uF;Q1<fIfH!zF%!uL1C!uL9L!uL38!uLJJ!uL$8!uL+J!uL9J!uL6J!uL9K!uL=!t|'M!t|39!t|JK!t|$9!t|+K!t|9K!t|6K!t|9L!t|9Q1<fMfL!~h-O!u&3;!u&JN!u&$<!u&+N!u&9N!u&6N!u&9O!u&;!tP:O!tP$=!tP+O!tP9O!tP6O!tP9P!tP7Q1<fQfP!zt+!tV4Q!tV$?!tV+Q!tV9R!tV6R!tV9S!tV9!sv1S!sv6S!sv9T!sv5Q1<fUfT!uL%!s|-U!s|6V!s|9W!s|5g00SZS1v!$Ql4!#H=&!#HF3\!#a94[O!#:%A!sG$!#:%0[O1O2S1wO!#:+>!s^$!#:+>!sG$!#W2N!sW$!#a9J\!#C<C!u<$!#C<,[!ya1w!w_2[!w_9\O!#\&S!s-&4fQQ!x+0!w{:[!w{&T!vz,Z!w{CZ!w{5Z!w{%x!w{@Z!w{CZ!w{SZO!#R0PTO!#:;7[!x=DZ!x=2Z!x=1x!x=2Z!x=9[!x=UfM!x5$!x+:Z!x+&S!w',Y!x+CY!x+5Y!x+%y!x+@Y!x+CY!x+HO!x+,Y!x+RS!x+9Z!x+DY!x+2Y!x+1y!x+2Y!x+9Z!x+MfI!w|-!tv'Y!ws&R!vr,X!wsCX!ws5X!ws%z!ws@X!wsCX!wsHN!ws,X!ws:JO;S1{!wv8R!wv9Y!wvDX!wv2X!wv1z!wv2X!wv9Y!wvEfEg00T4S1|!tj&X!wj&Q!vi,W!wjCW!wj5W!wj%}!wj@W!wjCW!wjHM!wj,W!wj:IO;S1~!wj8Q!wj/S20!wm,X!t6$!#D~,EO!#D~,S21O4S2!#CZ<!uy$fE!x2+W!x2%S2!x5+}!x5$S24!x8,W!x89X!x85S25O2S26O2S27O2S28O2g00TOS29fZfY!x8&~fVfA!t`$!tB%Gf0O2S2:g00VIS2;f0!x%$Gg00VeS2<g00WES2=Q1{!t~$!yB$fWf1g00Xf!sl,1O2S2>Q2;f!xj%G!$as0!$ee$!$cP/S2?O2S2@O2O2S2A!sq'L!sq%B!sq&N!sE%Cg00Y@S2DQ1@Q!t612<Q1eO1S2EO2S2FO2S2GO2Q2Ag00YgS2H!sV$G!s\210f0i251x!{^$5Q2?O1S2IO2S2J!vW$ZPS2K!s[$>g00[6S2Lp-0Q2>!|w$!s1%Q2>O3eO3g00[PS2M!vv$0Q2;!t,$!t$';!s=%g00\5!tQ$f0O2O1i261y!sJ$6!sP%S2Nf1f1Q2LQ10!u|%OQ2FQ2Jg00\SS2!|[%!s%2K!t:/!s1:K!tg'L!tV%]9!ta+]\Q1K!ta&4O2i271m!s]$7i281n!s1$8S2Q!vR$G!sh%Q1!w#$EQ2Ig00^@S2Rg00^eS2S!tg,2<!w`$!t_82S!so&2<f0O!#8s&5S2TQ1eQ2?!sD'?O2O<OBO<O6f0O4Q2!zx%gg00_DS2UO1Q1>Q2UO1g00`0!vU+Vg00`NS2W!|0$g00`lS2Xg00aPS2Y!s;'b;S2Zg00bZS2[Q2[g00c:S2\g00cZS2]Q!sQ&Q2ZQ!sG$Q!sB$d>S2^!sB;bS2_!vw%eMS2`!vK'S2ag00f0S2bg00fW!s>$4O2S2cO4g00g:S2dO7Q!t#9Q!sz$Q2cg00gZS2eg00hAS2f!s<$aQ!t6%!vL$3O4Q2dO7O7S2gg00hdS2hQ2[O1Q2gO8g00iF!t1,\O2S2ig00ihf0f2!w=$Ig00jZS2j!#9G&g00k:f0f2O2Q2jO3dg00k!tI$1Of1O3O4S2ki294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1!xf$<!sr$@Q2:Q2;f0Q!~q%Q2A!#5/$pB112<f0f3!xK%li2=7__arith!st$=i2>3Ha0!s3$>O3O2i2?2Ha!t'$?!s+$0O8Q1|Q20Q28f=!s1$2Q27Q!#5q+LQ21fVf!|#%!#48&0O2S2mQ!#5l'L!{<$=!#8S/F!#8S-!#5y3lEQ2AQ2CQ!#4h%B!#42+!ss$1fO1S2nO2S2oO2S2pO2!sT$H!sQ$p!sW2!|\/MO1S2qO2S2rO2Q2K!sQ$BQ!#4T%B!#4T+BQ2BO3eO3Q!#4O<!#4$&OQ2oQ2rQ!#3q^2Q!ty$L!#32&LO2Q2nQ2qQ2RQ!#3$KTQ1fQ1M!sk'M!~h3C!s=$gQ!~c/Q2VQ!~R&Q2X!|X9!~48!}-B`!u>'S2sQ2bQ2c!|t&!}fCQ2eQ!}\&s!sm'M!}\2tQ!}W+tO8Q2iQ2k!|T%!|H%!|?%!|71!zQ'N!|7%C!|7/Q2l!{|%!{u,!{o63Q26f5!s1$4Q25f1f0O4!s$3i2@3INA!s_$@i2A2BL!s2$A!#8~$n20!#B4&12!s/&i2B1H!sK$Bi2C2BP!s2$C!sW=!sR'D3BUF!s3$D!sS'11!sS;E2F!tX%E!t#+!sR<F2FC!s2$F!s~EG4bufb!s4$G!t$7125!sT+!s+$2!sLH3!sLH4!sLCi2H2H!vo%Hi2I2AG!s2$Ii2J2so!s2$Ji2K2m'!s2$K!s+$7i2L1!s[%Lo").
Qed.

Lemma stderr_wfile_agree : forall P m m',
  agree_on P m m' -> (forall a, stderr_addr a -> P a) -> stderr_wfile m -> stderr_wfile m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_Drv_kit ()) [] "##f&p%1p'2g0000S10p-0pB1000g000NS11g0011S12g001OS13Q!s%1g0024S14O1O1S15O1S16O1!s$%S17O1S18g002YQ11Q12Q!sD%S19O1!t6%S1:Q1:g004^f2f1f0O3Q10g00l_S1;f0O1f5f1!sT'i201apB1120g00nVS1<f3O1g00:0S1=Q18!s%$!s//0!s%$!s/,g00:JS1>Q19O1S1?Q1?g00:jS1@g00;ES1Ag00<cS1Bf9g00>?S1C!uf/>]S1DQ1D!s:'D!s%-!s823Q!v8'E!s,%F!v:'!s$7S1Gg00?BS1Hf4f1f2f2Q!tI-!t84!s//!s5+5!t0?!t4%I!s|7!s25!s5+F!swCJg00CHS1K!t#'!uk&Lf3!s8$D!s%~!t:'M!tsA!s$AS1Nf0O;S1OO4g00IeS1P!zD%J?S1Qg00J]S1RQ17f4O!w[2E!sk,SO2Q1KO3S1TO2i214tailpB0121O2i224wend!s6$2O2i231e!s3$3O2i244mod!s6%4O2i255flags!s7$5Q1<f4O1f0!{DDQ!{7$Q1@Q1AQ1Bf;Q1GQ1OO4Q1TO2!tZ'!tR'!tM'!tE'!t&Q<!t&$Hf5!zj'IQ1JQ1KQ!xg%!vq$O4Q!vi$Q1QQ!v_%5O2Q!vH+!taCQ1<f8!uo/!tbC>!tb&7!tbP7!tbI!tPH?!tP&8!tP64!tP<8!tPGQ1<f<!v+%!tQ@A!tQ&:!tQ66!tQ<:!tQA!t??B!t?&;f1f3f3!t?07!t?<;!t??Q1<f@!ub/!t@1D!t@&=f1f5f5!t@09!t@<=!t@9!t-6E!t-&>f2f6f6!t-0:!t-<>!t-7Q1<fD!u@%!t/-G!t/&@f4f8f8!t/0<!t/<@!t/1!su,H!su&Af5f9f9!su0=Q1Nf1!su7A!su/Q1<fH!tv%!sy$J!sy&Cf7f;f;!sy0?Q1Nf3!sy7D!sy/g00SZS1U!#=-F!wH3P!#4hO!s-$5fEQ!t;0!t2CO!uY&I!#34OIO!#4pMfA!ta$!tXCN!tX&H!tX6D!tX<H!tXGf=!tP1!tG1M!tG&Gf1f?f?!tG0C!tG<G!tG?f9!t?$!t61L!t6&Ff:f>f>!t60B!t6<F!t67f5g00T4!t#&K!t#&Ef9f=f=!t#0AQ1Nf5O;S1V!t&5E!zh2TOfMfL!sv&VfJf1!sU$@g00R^S1WQ1Gf0O2S1Xg00VIS1Yf0g00BkS1ZQ1Gg00VeS1[g00WE!u`@6O;O1O1O2O2O2fKf1g00Y@!vI$!t3$1O2S1\Q1Yf1Q!t%$Q!s|$NaS1]Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Zg00O@O1!s$~!s$~!s$~!s$~!s$~!s$&S1^O1S1_O2S1`O2S1a!#?v%!#4h0!#Px13Q!#Nh0S1bO2S1cO2O2S1dg00Yg!si$a!so30f0i261xpB0126Q1bO1S1eO2S1fO2g00ZP!sX$\g00[6S1gp-0Q1\O2Q1P!s1%Q1\O3eO3g00[P!#;V&Y!t#$!sz'Y!s=%g00\5!tK$f0O2O1i271y!sJ$7!sP%f1f1Q1gQ10f1O2Q1`Q1fg00\S!s}'!s%/Z!t10!s19Z!sS'g!tM%]9!tX+]\Q1Z!tX&4O2i281m!s]$8i291n!s1$9!v@$G!se%Q1GO2Q1_Q1eg00^@g00^eS1h!ta-[!s%$!tY9h!sl'[f0O!#=j&6Q1^Q1b!sA'bO2O<OBO<O6f0O4Q1d!tz%O_g00_DS1iO1Q1>Q1iO1g00`0!vH&g00`NQ10!s<%lg00aPS1j!s8'b;S1kg00bZS1lQ1lg00c:S1mg00cZQ!sN&Q1kQ!sD$Q!s?$d>S1n!sB;bS1o!th%eMS1p!v;'S1qg00f0g00fW!s;$4O2S1rO4g00g:S1sO7Q!s|9Q!sw$Q1rg00gZg00hA!s6$qQ!t,&bO2O3O4Q1sO7O7S1tg00hdQ1lO1Q1tO8g00iF!t$,m!v3$ihf0f2Q1gg00@jS1ug00jZS1v!z}$Q!s6$k:f0f2O2Q1vO3dg00kf!t?$Kf1O3O4i2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1!xL$!#Em$@Q1XQ1Yf0Q!}E%Q1d!#_[$pB112=f0f3f1O2i2>7__arith!sq$>i2?3Ha0!s3$?Q1;f1O1eO2i2@2Ha!t-$@!s+$0O8f0O4!s$,i2A2FL!sB$Ai2B2FC!s2$B!{S%n21010!s#$12!s/&i2C1H!sK$!sQ%1!sQ'01!sQ,126!u'$!sL+2!sLH3!sLH4!sLH5!sLCi2D2HP!s2$Di2E2AG!s2$Ei2F2m'!s2$F!s+$8i2G1!sO%Go").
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
  ltac2:(KReplay.run1z (kr_t_Drv_kit ()) [] "##|Wp%1p%2p%3p'2g000NS10g0011S11g001OS12Q!s%1g0024S13O1O1O1S14!s/%!s3%5g002YS16Q10Q11Q!sD%S17O1S18pB1000S19g0!s-$:g00:JS1;Q!sG%<Q1:Q17Q15g010Eg00<cS1=f5f4f3O4g00R^S1>g00CHS1?f3O2g00IeS1@Q18g011bQ17f5g012@S1Af4O1O3g012`S1BQ17f3O2O3Q1@Q15f3g013BS1Cg00BkS1Df7f5O2!sY&4YS1EQ15Q1CQ1Df8f6O2O1!s7$@Q16Q1<O1S1Fg0157S1GQ1=f:f0g00NaS1Hg00O@S1IO1O4Q1BQ1<g00KGS1JQ17f6g00O_S1K!un&LO!tf$i201apB0120g016<Q17f7Q1Af6O1f5f1O5g00:0S1MQ1<!s%$!s/&g00:jS1N!ti$<f9g017`S1OQ17f1Q!tB%7f0O3O3!ut$g00^eS1Pg00P^S1Q!sN$O2S1RQ1Af8O1O3O2i214post!t_$1O2i223pre!s5$2O2Q!tT4Q!tO+:Q!tJ18!tJ-Q1PQ!t6%9!t6%!t-'!t#%!sH$FQ!vo%;!wC&:f8!wC%HQ!vq/!uP'Q!v_'f0!t^9<!t^2:!t^8;!t^1!sn6=!sn&2!sn&;!sn3!vh$!v;$Af<!su/!uM0?!uM&>f<!uM>;!uM3!tT'?!tT&4!sO&=!tT84!tT%>!tT%!sd,@!sd&5!sd&>f1!sd65!sd%?O1!s?&!u2'C!u2&Bf@!u2>?!u20!tF$B!tF&7!sI&@f3!tF68!tF%B!};&8=S1S!sG$:g00VeS1TQ1AfC!#3[$UfCO3S1V!sG'18hS1WQ1?fCO2S1XfCO3g00[PS1YQ1:!s%$@Q1:O1Q1:f0i231x!we$3!s>-!t9%\!~E%:f1!v{$1i241y!sR$4!sX'UQ1Xg00^@S1Z!u7$:!s%'T!s%$:f0!sQ'!s1-Pg00[6S1[!sP%f0O!{a'3!uP&Q1XQ1Z!sE$!s{+A!sj0T!s:$!u_$0!sc'S1\g019ES1]fCfCQ!t/$!u~%^O<S1_O<!s>%^O<g00Y@S1`!w@09O2S1a!v|'!v0&!t:$aO1S1bQ1XO3S1cQ1Y!tg'@Q1PO1!sJ$!v]'P!uX$1:2!sf+f1!sI$!u_$!xZ&!vs%g01:O!s1$2O3!vy/S1dQ1aQ1b!u;%Q1b!y'%!v:$\!s,%_O<f0O4Q1cg01;2S1e!u=&:O2S1fO1Q1>Q1?!tj$fO1S1gO2g01;WS1hQ1?fE!s5$<9S1iQ1Ng00VIS1j!s@&!u2'W!s6&S1kfE!|T+>fEQ1?!sL,kQ1?!{R$2!sX&FO2S1lQ1:p-0!x/'Jg00_DS1mg01<SS1ng01=?S1o!zw%=hS1p!sO$H!|`+1S1qO2S1rQ!sL$Q!sG,IO1O2S1s!s9'IO2S1tO3!vr$>QS1uO!#4P$mQ1n!sd4qO1O2Q!tH'?=S1v!s1&f!s-%@GS1wQ13!t4%xQ1rO3Q1tO3S1yO3Q!t+2y!s7&KQ1mO!#3Q';!s4$g01@eS1z!|b%`0S1{Q1:f2O2S1|f1g01AC!yO$O4S1}g00`NS1~!s8$g00`lS20g00aPS21!s;'b;S22g00bZS23Q23g00c:S24g01AaQ!sN&Q22Q!sD$Q24g00cZS25!sB91BE!s?7f4O6g00d>S26!s{:dbS27!uO%fWS28!v}$3O2S29g01BiS2:Q!s<&2!vk'2;O4g00g:S2<O7S2=O7Q!th9Q!tF9Q!tA$Q2;g00f0S2>g00eMS2?!t6$?O2S2@O4Q2<O7!shB9Q2:Q!sS+O7O7g00hdS2AQ23O1Q20!teV@Q2>Q2;!tP+!sr'=O8O8g00iF!sd,4O2S2Bg00ihf0f2Q1[g00@jS2Cg00jZS2D!|q%!s6$k:f0f2O2Q2DO3dg00kf!uh%f1O3O4S2Ei254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x!#6I$9i2:4__p!sB%!}{/iQ1Nf!~V&f0f1O3S2F!~t+1!~t-f0!~s->Q1?!{Z$2G!sD&2f3O3!#G3$!s++128!s+$9!s+$!sh$jQ1?fHO2fHf1f2fDO5i2;7__arith!u>$;i2<2z3!s2$<i2=2H!s2%=i2>4cstr!s4$>i2?3Hl0!s3$?O4Q!#;y&Q!#<=$DO1O1S2HfDO3g01CPS2IQ1F!sJ$FO1S2Jg01DJS2K!s6$!#>H%H!#>H%GfEO2S2LO1S2M!#>N-!sL1!t:&E!t:%NO2S2OO1S2P!sY,g01E:S2QQ19Q15Q1PQ1Fi2@1n!v1$@S2Ri2A4addr!s7$AS2!#>Z$9O1S2Tg01F5S2UQ15Q2R!s?$5O1S2VQ2U!sr%!#:P'2JO4S2WO4S2X!tv%O1Q2QQ1;g01F\S2YO1Q19Q2S!#Kx%2Z!sb$;Q2Y!u6%[!s{$9Q2SQ2TQ2XO4S2\Q1Gg01G[S2]!sR'Q2Z!si'^!sY$!s=+Q2[Q2\O4S2_g01HHS2`Q2^Q!s4$I>S2a!sR0\Q2a!t>'X!s2$!u[$2W!s2$!uS$!wl$J5S2b!wl$O4!s$&3Q1GO4Q1=g01JdS2c!t#+1=O2O8fHQ2cQ19fHO2Q2MQ2PQ2]!y3$5!w,$0S2d!u1$:!#NV$KP!#8u$L=!}9%g00>?S2eQ13!#Aw&!s%%f1f0!s0+2Q2eg01Le!#>0$S2fO1g01MFS2g!s9%i2B2y'n011240003001012B!s'$!sm/g!}1$2Q1wQ2fO1!sW9i2C2x!ss%3!sB,C!s'$!#?R/2hg01MgS2ig01NDS2jg01NaS2k!#@c&g01O>S2lO9O2S2mQ2VO4S2nQ2`Q2dQ2n!wH$:!wW$VQ2b!z4$!w=%CQ2LQ2O!yp$!v2&!vp$4Q2m!vp'!#Ei+2mO4Q1Dg01Og!vx%Q!vs'2hQ2iQ2jQ!td,Q2lg01PRO:fG!x-$:fGO2fEQ2Ng01Q9!t$-g01Qd!s[&NfEf0O6O;O7!}-'!s-+2c!y`$!#?G'2oO>!#IL/DQ1LO3S2pO2S2qQ2q!sY$FQ2qO2O9i2D5lemm!#Qx$Df0Q1E!}'$!#R\%P?S2rQ1!tF+g01RSS2s!s9$AfDO1fEO3O3S2tO2!#4,'f0Q2qO3i2E1o!t#$Eg01S1!tc$!t&&O1S2uQ2uQ2t!tw&C!tw&vQ1[!sP%!};%Q2u!#7H%<fE!#KV%:!sZ'f6O3S2wO3S2xO3Q2I!s`$@!t/&yQ2K!s1$Q!u;0Q!u6+EO1fFO3S2zO3!sJ>!tD&;!vq'f7O3S2{O3S2|O3S2}O3!yF$P!#Q2$i2F1l!yK$FS2~!#4o+U!#QQ%2yQ2yO4S30!tB%O1S31!}v$PQ2~!#4%%32!#5Y%!sh-30O4S33Q2`Q32Q33!#3N%2~Q30!s2$!t,+b!um$!#3Q$S34Q31O4!uQ,oQ2zQ2}!u&&!t/0!un%O1S35Q2]!t5&34Q35O4!v+'!z2&!#8f$2fFQ2|f0O;O;Q2p!s%$c!tU$pO2O9!yn&2!yn$!#U%%Q!yV0:O3S36!s:%g01SNS3!sB'Q1fO2Q2w!#Eu$!xG&!wn1f0O3Q2p!#KS%F!t5'L!sU:!x8&!u]&Q3!xP,Q!xP$O2S38O2Q2{!#G;%!t%2P!th+P!t,=Q1L!t-3f0!s{8@!s{'I!swIf0!sk9!|?$2vO2g01Se!tr+!#>d$2g01TE!#>r'O6Q1ff1O6Q36g01Tj!wR/Q1Sg01UIS39Q1f!sh+Q1>Q1g!#MA%DO2S3:O2!#Pc+39Q1TQ1>g01UcS3;!sa$g!#Op&gO2S3<!tc'3:!#S/D\Q1]fDfD!#Ro%DO2O<S3=O<Q!#R^+!tk+!#RT'gQ3!yb$>!#RL@d!tl&!ta,1\!th%=O<f1O4S3?Q3>Q1eQ38O!#QJ,38!v%%h!#P>%!#E2$!#Cx%F!#Dt&Q1lfF!#Q-,F!#Q-/l!#Q-2GO2S3@!#9a'!#NQ&!#NK&Q1}Q!#Ms%!#IT;=!#I&+!#J\B!#I_,O8Q2BQ2E!#HJ$!#H>$!#H5$!#H,$!#G}$!td&2FQ1>f1f2O2!#Fz4f0f!w$%!|Q$?O2O1f4O!#FR$;!#Fd$!#F^$!#FV$!#FO&O4O6!~h0Q2xO3g01VE!zP02wO4O6O2O8!#Et%G!#Et%FQ2H!#]e0g01Vc!sI$fFf!{X'!#30'A!~{&2xQ1<Q39g01XHS3A!~a+!#<3'3B!uC&0O2O2i2G2bs!v-$G!}f&3A!y[$QQ17Q2wO2O2S3C!s?$9Q3B!#[#'@Q1S!s9$A!tZ2O2S3D!sl'H!t;&6O2S3EO1S3FO2S3G!},&DQ3:!#?;&O2S3HQ1D!|l$D!zS$!sW$I!sG/JO2S3K!}V7Q3;Q3DQ3Hg00\SS3L!sF$P!}A-:g01X_S3M!#^O&T!#@l$Y?S3N!}y-3=!#9D+!#Ds&!~L$!tV+OBQ3GQ3KQ!t47Q!t/1Q3N!}K,3FQ3JQ!#`,%!sY+H!sS':Q1Df0!t6,!#3=$g01YbQ3EQ3I!tW&3IO2O<OBO<Q!~-+!w-%7O2S3O!~80O!~8%!sH'<O2S3P!sH0PO1S3Q!~]+G!~]2G!~A+3@fG!~]-G!~]/3@!~]3HO2!v3,1:!#[G3!#\6'v!s+$xQ1s!#Zv%!#Zs'!#Zb&!#39+z!sR$|f1Q!#ZY$3O2O4!#3MC!#U{E8!#Y1$>]!z&+R!#V53!t+W;Q2:Q29!sr4!s[>g00hAS3SQ!#50%?Q!z;/S3TO3Q2>Q!sG&;!s/&3RQ3TO3O3!#5['!#5]Hi2H4__x!#<^$H!wu,!#Us,!wH$>Q1Df2!tV,Q1Df3Q1Df4!|#-!#6C-!#VE6Hf0Q3Q!#6P+@O2O1f1f4f5O5!#6T4i2I5cstr!#V$$I!#6c0Q39!~P$CO2!{C&Q2xO2g01ZF!#Go$2wO3O6fEf2O6O8O6O2i2J1H!sg$Ji2K3Hl!#YK$Ki2L1E!s1$L!#Oc$n200100!#Ne$!s/$0!#=\$Ji2M2l!}Q%M!sR+1!sR,!#OG$!sR'N2!t1&N!sR=i2O1e!tc$Of4f0O6!sc'P2Hn!s2$Pi2Q2Hi!s2$Qi2R2HB!s2$R!s+$0i2S1b!s1$Si2T1!sN%T!s+$Gi2U1A!s1$Ui2V1m!s1$Vo").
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
  ltac2:(KReplay.run1z (kr_t_Drv_kit ()) [] "##:mp%1p'2g00:JS10g0000S11O1g01Zeg003;S12Q12pB1000g01\]S13g01^AS14Q14g01_`S15g00bZS16g01aRS17!sA%c0S18g01dLS19f0O4O5i201gpB1120g01elQ11Q10Q11O!s--3Q!t'$Q15Q!sy$gjS1:Q14f2f1!sm'12s0!sn$1i223buf!s3$2i232fd!s2$3g01iNS1;!st-2!sw%k7S1<!s='2g01lTQ14O1!u,%n0S1=!sA%Q18f0O1O3i241spB0124O5S1>!sB$!si%6!sz$0@jg01oL!s9%O2S1?g00FdS1@f0O1!sS/Q!v>$Q18Q19!tM$20eS1Ag00AJS1Bf0O1g00EFS1C!s2&HDS1D!s2&S:S1EO4i252so!t`$5S1FO4S1G!t&$<!u;$22HS1H!th$23f!t=$Hg025Bg00>?S1Ig0024S1JO1g026_O2S1Kg028AS1LO4S1MQ1H!s%$?f0!u#2Q1AQ!tu%Q!tp%Q1EQ!u]%O4!t`'NO4S1Og029b!v1,Pi261ri271ei281vn0112600021012710128S1Q!sj$6S1RO5S1SpB!zV%TO5S1UQ!wa&6g00g:S1VO3S1Wn010!s#$20100S1X!v%+!xb%Q!wx4Q!yh$Q1IQ1J!u?+f5O4S1Y!wj5Q!we$jZg00O_!zd&!wW$!un4ZO4S1[!u&'\O5S1]!sB'^O5S1_!sB'`O5S1a!sB'bg02;>!zR'5O3!{m12Q1>O5eS1c!s2$!{:/!uD%XQ1`g02<f!s@1!z;&UQ1W!s\7GQ1Tf2Q1F!},4Q1GO5e!s/$!s]/H!s8$MQ1Rg02>M!s@1KQ1LO6!so1HQ1M!so$!yd%!t22QO5S1df0Q11f6Q1N!tU6OO5e!vC$7!uA%1g02@5!sJ/O4!s[4P!s['!}u$!y}$4!y}1Q1dei29!wG&9O9!sj4S!sj'!sC7UO5eg02A]!s=1VO5!sQ4WO5e!sh6X!v}7!zj+^Q!xX<YQ1\f3!zx53!t14Y!t1%f5Q1Z!vx6[!uW?]!sC?_!sC?a!sC?!}I2bO5O5ei2:2H0pB212:i2;1H!s1$;!sc2g02CE!s4$8Q!#9E&ei2<1l!t<$<o").
Qed.

Lemma stdout_vprintf_keeps : forall ps, keeps but_so (stdout_vprintf ps_so set_so_ps ps).
Proof.
  ltac2:(KReplay.run1z (kr_t_Drv_kit ()) [] "##<ep%1p'2g00:JS10Q10g0000S11O1O1S12g01iNS13g01^AS14Q14g01_`S15g00bZS16Q16g01aRS17!sD%c0S18g01dLS19g003;S1:g00@jS1;Q!s1$AJS1<f0O1f0g020eS1=g00jZg00O_S1>Q11O1g00HDS1?f0!s2$FdS1@f0O1O4n010!s#$20000i202sopB0120S1AO4S1B!tc$2DkS1CQ14Q18Q19f1O4pB0000g01ZeS1DQ1AO1!sQ%FMQ10!tE$Q!ul$\]S1E!sa$4Q15Q16Q!sp/0O4O5S1Fi212ps!tI$1g02A]!sX/g00g:S1GO5S1HQ!st=Q1>!tJ'O1O4O5e!tY-Q1FQ13!sa1!t~$o!t\,2O4S1I!tr32!ud'Q1DQ1:Q1:pB1!s5$!tX27!uN2i221gpB1122g02HU!t\,!s_0g02CES1J!sd431l!sd$3!u/5Q!w`&1k7S1K!s@$:!s=$K!sO':g01lTQ14O1!yd%n0S1L!sP'8!xn$3i241!w<%!wM$M!sB$;g01o!sP%6O2S1Ng02JUS1Og01NDg02K2g00CfS1PQ11g00EFS1Q!sw$2O2Q!s<$f6O2O2S1RQ!uN/6O4S1SQ1;Q1NQ!zN%!u$'!uK%!s?%Og00CHg02LWS1Tf6O1O2S1U!sq/g00P?!tL$12@S1VQ!sN&1f6O3S1WO4S1XQ!uf&6Q1GO3S1Y!{U1S1Z!w}2!uu$=Q!|`%g017`S1[Q11Q!uU%g01RS!s5$!t>$8!t>$8O3O3!uC+!|f&!|R'\O4S1]!yT%S1^O5S1_!t?<Q!t:/f7!s|=`O4S1a!uC-100S1b!uT01S1c!sV'dO5S1e!tT'ff1!}e&!z}2B!|?$6!z'1!yl%MQ1dg02;>!s@+O3!sf1:Q1M!sf$:g02<fS1g!t'1RQ1SQ1bf2f6!tI6S!sa$!sY2!us&_Q1a!{g7ZQ1^!sZ4UQ1XQ1Yf2Q1W!t66X!t6$!#3J4YO5eO9!s=4Z!v0%f4Q1\!st6]O5ei251a!w/$5!sg6_O5ef3Q1`!sd6a!tB9b!s=9cO5e!t5<e!sC?!|n/BQ1fO5!u,$62H0pB2126i271H!s1$7!sc4I!ux&1!t,<!#6#+g00KG!#5:&f2f1O3O4!t:$82IH!sg$8!#80$i292p!z]%9f1O5i2:2_!sH%:!t14g02N<!t3+!#5r$!ud%1o").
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
  ltac2:(KReplay.run1z (kr_t_Drv_kit ()) [] "##LJp%1p%2p'2g02ObS10g02Q=S11g02Q]S12g0000S13Q!sA$S:S14g00IeS15g00@jS16g02SSS17f1f0O2g00jZS18O3Q15Q10!s<$3O2i201qpB1120f0Q12Q!t2$U<S19Q13!s%$0Q14!s[$6Q17g02UZS1:!sQ$3f2f1O4S1;f0O2Q!t+,Q!s8$3O2!t$%i211z!s1$1f0Q!t$01!so%!t1/Q!t+'!s/$9Q13f4f3O4f2O4S1<!t94<!t9%!u5'!t--!sz@8f7O4f6O4S1=!sE+!v5$4S1>!t22=Q1>!uF+!u;1!t3&g02V:S1?Q1?g02VXS1@f;f2O2S1Ag02W5S1Bf:f1O2S1CO2S1DQ1Bf9f0O2S1E!t=&g00:jS1F!u-'D!s<$S1G!s7'E!s7&HO2O2g01CPS1Ip-0Q14g02WRS1J!sQ'?!s%$@f<f3O2S1KQ1B!t_'LO2S1MQ1C!u\+!t@+M!t/&N!s7'C!s7&OO2S1Pf0!v0'!vn4<f;O4S1Qf:O4S1R!sH63f2O4!yG%SO3S1TQ1Tg01Jd!u7$TO2S1UO9i225lemmapB0122g02XCS1V!v'$!vF$4Q1G!u$-A!to&WQ1OO2O2Q!v/'Q1JQ1P!sP$!sS+K!sS&X!s7'L!s7&YO2S1Z!si$S1[g02XdS1\Q1NQ1Zf0Q1OQ1Og02YVS1]!w6'1HH!wA+ZIO3S1^Q1OO4S1_O6Q!uU$Q1UO9!u?%Q1V!t{$C!u:&W!tQ$9!wZ$3S1`!u03[!u0-9!x4$3S1aQ!tx%b!tx&cQ1\Q1ZQ1b!s/$XQ1af0Q1Y!s%$!tw&Q1^Q1YO4O6!u=%Q!tm8g02[!t[%!tm%O!tG$3!zq$3S1d!tm3c!tm'a!sO&!u>&eO2S1f!tm&g!td$bQ1fg01E:S1hp-0!s%%i231B!|]$3!vk%F5!s?%!t/$4O4S1i!t-$\!t1$!uB/aO4!uV$ef0O;!uJCYS1j!}-%!se$H!t|&9f0O3S1k!uM3g!tB$fQ1dO2S1lQ!u$-!t{+Q!th,f!th1fO!vX%d!th%!xp4j!~O%g00T4S1m!va'`!t=$Q1kO2S1nQ1TpB100!|y=;f:O4f9O4S1o!sE62f1O4!#4v$pO3S1qQ1l!sx'n!uV+!t+<=f<O4!~'%rQ1<O3f0!zF,>f5O3S1s!ve&=f4O3O2!sF,?f6O3S1t!sF&!sU&uQ1u!t><Af@O4f?O4Q1=O3!tw%!#3n%9fAf8O3g014YS1vQ19f9!s\$!t'$Bf9O3S1wQ1w!t'<2fDO4fCO4Q1R!t''!s+%i241r!w_$!#7h$3!t:%S1xQ1v!y9$!so$!t%=<!w,$!t%1i251o!s{$5Q!so2!sl2Qf0!s`+0121g00[6S1y!sL$oO2fBf0O6i261H!sG$6!s7%!s261f0O2n20010!s#$12!s/&!sFIQ1qg02\9S1z!tJ$!#=-13f0f0i271pi281c!sn$127!sn$0128121i291e!ss$9Q1RQ1Sf0O6!yx$!sx;!#==-f1f0i2:1n!t%3:121!t=7!t8'rQ1<f1O6!x+&<f3O3!tA'9!tA19!tA09f1f1!t<S!xm4>f=O4f<O4!sB65f4O!#@B&6Q1sQ1t!xz$9f7!z},@f7O3S1{Q1{!#89/2f:O3Q1wO2Q1xO2!zr/!zm0!|y&|!y|&7!tP$!sq1:f:O3S1}!sX&1f9!}d%!s}-!zi%!sk1!sh%!s\'9!s\'!s4$0f8!#A?$0121Q!#4r%!t;$!sN$S1~!sO&8!|\$20!s`+7f7O3!sX$~Q20Q1y!s[$O2!s0$3f8O2O4!s2&7O2O4f@!{K-!s2;0O1pB2!s0:i2;1E!sO$;O4O2!s$'!#DG,!#A[%g02\VS2!y8'2!yO+oO3S22O!s9%!sB2pO3S23!v9%Bg02]3S24!sL'!sZ$!s4+!sL$!sN$!s;$!t&+!s4-p!sI'8O3Q1qO2e!#F>0oQ1p!sE0i2<2z'!uT$<i2=2o!s2%=i2>2r!s2%>!~Z-!{='1!{Q%!sF$8!sF9!{]+!y5%!s2%5!z:%!sxb7o").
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
