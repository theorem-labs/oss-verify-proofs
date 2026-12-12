(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Drv_kit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 9 of its 315 lines of code are new or changed and 6 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/P/Drv_kit.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP MonadX.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.MallocP Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim STree Malloc Monad Stdio ZApi ZHarness ZInst ZTarget Target Driver Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.P Require Import Layout Exit Printf_stdio_iface Zlib_iface Driver_iface.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Drv_kit () := KReplay.lz_vm "#$5LI47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes6option00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Stdio9stdout_st00C;!t'g7PlainE01P7Drv_kit<WithCeiling08!s^$_on!t<~!t<,;!uU&addrC:!t?q4Exit!t/'file!x,25Logic2ex00!xG<4list!sF4!s`%3and00C!x`h3Lib4Step8rw_cells!s~m5Image5psegs!|8>Z!{kI1!wms6Layout:file!uq%!wT=bool!w9k!|s0o_activeC56Stdlib6ZArith6BinInt1Z3add!v[@1!tdn6Prelim7zlength!uft6so_buf!s~t8so_first!whxlbf_nl!}{:q00!x&<4landC!#9=?;bv_unsigne!xU-!~k82I!}PmCells4cell00K!s}x5!uD<3nat!~Q/!sE71!v&B1C!sF+5Lists7ListDef6!xu$nC!#;w;!{@z8to_bytes!x{<2leK!#3f@!v23!#8v+1K!#8V;1!#;u~!#;u'>!#8l&!sg%!u[>t!sB<6of_natC!z,r:!tf%size!v^9or01C4!tc&9micromega;ZifyClasses7rew_iff!sMB9and_morph!sOB6eq_iff!x>:q!t^D5mkrelC!se78iff_refl!tQCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!~1@0I!sj5:ZM!su,!yD$!y#$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#>r<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#86<!v>%!t8J5!t8E3!t8<!#M;&2!x9<8B!v;&C!zb@CZ!sT$Checker_sound!#7zA1!sxA=!sx0C!{><4fi!t94!#55+2!#6Rl3Mem8bytes_at!t^+!#<R$4List9nth_error!#87<to_nat!wVD1!u,q2wa!#608eq_ind_rC4ELinuxProcessSemantics?!s<2>Riscv!sE+=ov_read!#=v%!u&mArr?!vl+_split!#@F;3app!#7'A;!#:c%_rev!#Jm<max!#8?>@!#=;$_!x1%_eq!vq87iff_sym!t534Znat5Nat2Z7inj_iff!sI>9is_nonneg!t}<8max_specI!{b;!#6_6!#9M:2!#3sC5Psatz06!sOK2!tLN1!s{K4!#5C=3Pol!#D=-!#Ow5!#7<6!#;e+!sDA!#:,F6!sJF3!#7}H!#I=,7!#BB&MorphismsMtrans_co_!}w$v_impl!#B]$ism!s`5?Relation!s6&=eq_Tran!#V>$!t8?NReflexive_partial_app!t9>!sa,:respectfulI!#3eI<MemImageType7Segment00!t4?@r!to,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!w1E<eq_R!sU=!t4,?eq!u8&!t`'!y=&;setoid_ring>Algebra_syntax8equalit!sS96Ncring;eq_not!tc%5!tO+!{|&6PosDef3Pos3add!#3u;7pos_sub!#6==ul!sC=!s`@o!#7g,!ud0!u7%_initial4Zops!u`?>!sT$plus_com!szH2Zr!x2E8symmetry!x]IS!sT%ic!sU,!#T805skipnC3!#XL$7tactics<f_!x=$_help!#9R13Nat!vb05!va$8PeanoNa!sFH8sub_diag!#@J6:!ta$_all2!#9F2!sj$2le!#Zl4!#:O,6inj_le!#AM7!t%&pp!#@cp@!#Bj&_!#?l%!vR7!{9/!vR7!{Y6!#=@2!sIA8inj_succ!vt8!#YI$!ur$!#W2~!#W2%1<upd_so_keeps!#g;r!t@'5!t+$!#pdm4Prog6PState!#p`~!#p`+16but_so!#fDt!wG%C!v;r5ps!s|v9set_so_ps!w:~!w:,Bstdio_writev!za&!wFs<!t2/!{g{:!u2$_bind!u7oMonad5m!s}x4mget!s|vr!s|v1MK!y,s!#}H,1!#mAl6Decode4sret!#uXp!v|&sys!#n@mNodes4node05!}/t:TIOCGWINSZC!w#s9dec_ioctl!w&vunr!#3-z9!#3-$get!t0{8!t0%if!u9~eps_sys!t0~eps_!wM~!wM&!#4Yq!{\$>!#3^%writefn".
Open Scope Z_scope.

Notation psegs := Image.psegs.
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Rnd.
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
  ltac2:(KReplay.run1z (kr_t_Drv_kit ()) [] "#%2gp%1p%2p'2g0000S10p-0pB1000g000NS11g0011S12g001OS13Q!s%1g0024S14O1O1S15O1S16O1!s4%7O1S18O1S19g002YQ11Q12Q!sG%S1:O1!t9%S1;Q1;g003;g004Xf3f2f1O3Q10g006Ff0O1f6f1!sV'i201apB1120g0087S1<f4f2O2g009XS1=Q19!s%$!s/,g00:2S1>Q1:O1S1?Q1?!sE$?Q1?g00:RS1@g00:mS1Ag00<ES1Bf9g00=[S1C!ud/>9S1D!ux-!s25D!s%'3Q!v6'E!s,%F!v8%!s$9S1Gg00>^S1Hf3g00@@S1I!uy%@`S1Jf7O1g00B;S1KQ!tb-!tK7!s;/DQ!tFAO1S1L!sw47!sE/MO2S1Ng00BXS1On010!s#$20100Q!ts$Q!tn%Q1KQ1Lg00C6S1P!u3%DPS1Qf7O1O2S1RO2Q!sh00!sh4L!sG:g00EhS1S!sL%C!us7!v#8!s/%!zX$T!uG'UO!v%<V!t&1D!x>1!s/+!sh>W!u43LQ1M!s|$4O1f2!uD+GBS1X!uD/!y<&Y!s6$D!s%~!zU'Z!u;;!s$GS1[!u_01f1O;O4Q!|W$H]S1\!u]%I7S1]g00IUS1^Q18f3O2!w&1T!sy,_!y6$O3S1`Q1@Q1AQ1Bf9!yj%J?S1ag00J_S1bg00L6S1cg00MMS1dQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%Dg00MlO1!s$~!s$~!s$~!s$~!s$~!s$&S1e!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~1O1S1ff0O2g00NKS1gQ1bO1O3S1hO4Q1@Q1\!#l\$NkS1iQ1:g00OJS1jQ10Q!#hq&f0O3g00OjS1k!s;'1O3!#c\$QDS1lQ1RQ1MO2!su$IQ!#k_'Q`S1mO3!s=$>Q10O1Q1Qf8O1Q1g!s5$O3!#n}$O2!s$'i218bufbytespB0121O2i224tail!s6$!sJ$34mode!s6$3O2i245flag!sW%4Q1<f5f4O2f0!#oY1Q!#oL0!#d}+;Q1GQ1Hf3!#k?+9O1Q1NQ!#lJ<9!#lJ&Q1P!vM&9!#l@$n!#l@?9!#l@>Q1S!sG%VQ!#jSHQ1X!sW%YQ!#hK;Q!#g`-;!sn$!xm/Q!xh$Q!xc+9!xc'Q!x^%9!x^+Q1lQ1n!xY2!tL$!xT5:!xT?!xH'!x@'!x8'!wsH<!ws&4!vr,:!wsC:!ws5:!ws%o!ws@:!wsC:!wsS:!wsD\!sP$]Q!#m1$4O2Q!#lr'!u{0!x5B:!x52:!x51o!x52:!x59;!x5UQ1<f9f8!}6/!x8:>!x8&6!w7,<!x8C<!x85<!x8%p!x8@<!x8C<!x8S<!x8R6!x89>!x8D<!x82<!x81p!x82<!x89=!x8O!w|??!w|&7!v{,=!w|C=!w|5=!w|%q!w|@=!w|C=!w|H!#7~'X!sW%!w|N7!w|9?!w|D=!w|2=!w|1q!w|2=!w|9>!w|MQ1<f=f<!}-%!x#7A!x#&9!v~,?!x#C?!x#5?!x#%r!x#@?!x#C?!x#H5!x#,?!x#R9!x#9A!x#D?!x#2?!x#1r!x#2?!x#9@!x#G!wk6B!wk&:!vj,@!wkC@!wk5@!wk%s!wk@@!wkC@!wkH!#7e'X!sW%!wk62!wk::!wk9B!wkD@!wk2@!wk1s!wk2@!wk9A!wkEQ1<fAf@!|d+!tq'D!wn&<!vm,B!wnCB!wn5B!wn%t!wn@B!wnCB!wnH8!wn,B!wn:4!wn:<!wn9D!wnDB!wn2B!wn1t!wn2B!wn9C!wn?!t],E!wZ&=!vY,C!wZCC!wZ5C!wZ%u!wZ@C!wZCC!wZH!#72'X!sW%!wZ65!wZ:=!wZ9E!t0$aQ1bQ1cQ1ff1O2Q!#O`'!wq>!um$!$>c$k!s6'!wq-u!wq2C!wq9D!wq=Q1<fEfD!|Y%!tz$G!ww&?!vv,E!wwCE!ww5EO1!t-%!wt<E!wtCE!wtH;!wt,E!wt:7!wt:@!wt9H!wt34!wtJF!wt$4!wt+F!wt1P!sM/!x$2F!x$9G!x$?!uF4A!uF9I!uF35!uFJG!uF$5!uF+G!uF9G!uF6G!uF9H!uF;Q1<fIfH!zF%!uL1C!uL9L!uL38!uLJJ!uL$8!uL+J!uL9J!uL6J!uL9K!uL=!t|'M!t|39!t|JK!t|$9!t|+K!t|9K!t|6K!t|9L!t|9Q1<fMfL!~h-O!u&3;!u&JN!u&$<!u&+N!u&9N!u&6N!u&9O!u&;!tP:O!tP$=!tP+O!tP9O!tP6O!tP9P!tP7Q1<fQfP!zt+!tV4Q!tV$?!tV+Q!tV9R!tV6R!tV9S!tV9!sv1S!sv6S!sv9T!sv5Q1<fUfT!uL%!s|-U!s|6V!s|9W!s|5g00R@S1v!$Ql4!#H=&!#HF3\!#a94[O!#:%A!sG$!#:%0[O1O2S1wO!#:+>!s^$!#:+>!sG$!#W2N!sW$!#a9J\!#C<C!u<$!#C<,[!ya1w!w_2[!w_9\O!#\&S!s-&4fQQ!x+0!w{:[!w{&T!vz,Z!w{CZ!w{5Z!w{%x!w{@Z!w{CZ!w{SZO!#R0PTO!#:;7[!x=DZ!x=2Z!x=1x!x=2Z!x=9[!x=UfM!x5$!x+:Z!x+&S!w',Y!x+CY!x+5Y!x+%y!x+@Y!x+CY!x+HO!x+,Y!x+RS!x+9Z!x+DY!x+2Y!x+1y!x+2Y!x+9Z!x+MfI!w|-!tv'Y!ws&R!vr,X!wsCX!ws5X!ws%z!ws@X!wsCX!wsHN!ws,X!ws:JO;S1{!wv8R!wv9Y!wvDX!wv2X!wv1z!wv2X!wv9Y!wvEfEg00RZS1|!tj&X!wj&Q!vi,W!wjCW!wj5W!wj%}!wj@W!wjCW!wjHM!wj,W!wj:IO;S1~!wj8Q!wj/S20!wm,X!t6$!#D~,EO!#D~,S21O4S2!#CZ<!uy$fE!x2+W!x2%S2!x5+}!x5$S24!x8,W!x89X!x85S25O2S26O2S27O2S28O2g00S5S29fZfY!x8&~fVfA!t`$!tB%Gf0O2S2:g00TiS2;f0!x%$Gg00UES2<g00UeS2=Q1{!t~$!yB$fWf1g00W@!sl,1O2S2>Q2;f!xj%G!$as0!$ee$!$cP/S2?O2S2@O2O2S2A!sq'L!sq%B!sq&N!sE%Cg00WZS2DQ1@Q!t612<Q1eO1S2EO2S2FO2S2GO2Q2Ag00XAS2H!sV$G!s\210f0i251x!{^$5Q2?O1S2IO2S2J!vW$XjS2K!s[$>g00YPS2Lp-0Q2>!|w$!s1%Q2>O3eO3g00YjS2M!vv$0Q2;!t,$!t$';!s=%g00ZO!tQ$f0O2O1i261y!sJ$6!sP%S2Nf1f1Q2LQ10!u|%OQ2FQ2Jg00ZmS2!|[%!s%2K!t:/!s1:K!tg'L!tV%[S!ta+\6Q1K!ta&4O2i271m!s]$7i281n!s1$8S2Q!vR$G!sh%Q1!w#$EQ2Ig00\ZS2Rg00]?S2S!tg,2<!w`$!t_82S!so&2<f0O!#8s&5S2TQ1eQ2?!sD'?O2O<OBO<O6f0O4Q2!zx%gg00]^S2UO1Q1>Q2UO1g00^J!vU+Vg00^hS2W!|0$g00_FS2Xg00_jS2Y!s;'`US2Zg00a4S2[Q2[g00aTS2\g00b4S2]Q!sQ&Q2ZQ!sG$Q!sB%XS2^!sB:c<S2_!vw%cgS2`!vK'S2ag00dJS2bg00e1!s>$4O2S2cO4g00eTS2dO7Q!t#9Q!sz$Q2cg00f4S2eg00f[S2f!s<$aQ!t6%!vL$3O4Q2dO7O7S2gg00g>S2hQ2[O1Q2gO8g00g`!t1,\O2S2ig00hBf0f2!w=$Ig00i4S2j!#9G&g00iTf0f2O2Q2jO3dg00j@!u8$Of1O3O4S2ki294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1!xf$<!sr$@Q2:Q2;f0Q!~q%Q2A!#5/$pB112<f0f3!xK%li2=7__arith!st$=i2>3Ha0!s3$>O3O2i2?2Ha!t'$?!s+$0O8Q1|Q20Q28f=!s1$2Q27Q!#5q+LQ21fVf9!tZ&!#48$0O2S2mQ!#5l'L!{<$=!#8S/F!#8S-!#5y3j_Q2AQ2CQ!#4h%B!#42+!ss$1fO1S2nO2S2oO2S2pO2!sT$H!sQ$p!sW2!|\/MO1S2qO2S2rO2Q2K!sQ$BQ!#4T%B!#4T+BQ2BO3eO3Q!#4O<!#4$&OQ2oQ2rQ!#3q^2Q!ty$L!#32&LO2Q2nQ2qQ2RQ!#3$KTQ1fQ1M!sk'M!~h3C!s=$gQ!~c/Q2VQ!~R&Q2X!|X9!~48!}-B`!u>'S2sQ2bQ2c!|t&!}fCQ2eQ!}\&s!sm'M!}\2tQ!}W+tO8Q2iQ2k!|T%!|H%!|?%!|71!zQ'N!|7%C!|7/Q2l!{|%!{u,!{o63Q26f5!s1$4Q25f1f0O4!s$3i2@3INA!s_$@i2A2BL!s2$A!#8~$n20!#B4&12!s/&i2B1H!sK$Bi2C2BP!s2$C!sW=!sR'D3BUF!s3$D!sS'11!sS;E2F!tX%E!t#+!sR<F2FC!s2$F!s~EG4bufb!s4$G!t$7125!sT+!s+$2!sLH3!sLH4!sLCi2H2H!vo%Hi2I2AG!s2$Ii2J2so!s2$Ji2K2m'!s2$K!s+$7i2L1!s[%Lo").
Qed.

Lemma stderr_wfile_agree : forall P m m',
  agree_on P m m' -> (forall a, stderr_addr a -> P a) -> stderr_wfile m -> stderr_wfile m'.
Proof.
  intros P m m' AG HP (flags & mode & e & wend & tail & FC & FL). exists flags, mode, e, wend, tail. split; [| exact FL].
  eapply rw_cells_agree; [exact AG| exact FC|]. intros a Ha. apply HP. unfold stderr_addr. unfold file_cells in Ha. cbn in Ha. lia.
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
  ltac2:(KReplay.run1z (kr_t_Drv_kit ()) [] "##|Wp%1p%2p%3p'2g000NS10g0011S11g001OS12Q!s%1g0024S13O1O1O1S14!s/%!s3%5g002YS16Q10Q11Q!sD%S17O1S18pB1000S19g0!s-$:g00:2S1;Q!sG%<Q1:Q17Q!sm$k9g00<ES1=f5f4f3O4g00QDS1>g00BXS1?f3O2g00H]S1@Q18g00lPQ17f5g00lnS1Af4O1O3g00mNS1BQ17f3O2O3Q1@Q15f3g00n0S1Cg00B;S1Df7f5O2!sY&oAS1EQ15Q1CQ1Df8f6O2O1!s7$@Q16Q1<O1S1Fg00o_S1GQ1=f:f0g00MMS1Hg00MlS1IO1O4Q1BQ1<g00J?S1JQ17f6g00NKS1K!un&LO!tf$i201apB0120g010dQ17f7Q1Af6O1f5f1O5g009XS1MQ1<!s%$!s/&g00:RS1N!ti$<f9g012BS1OQ17f1Q!tB%7f0O3O3!ut$g00]?S1Pg00OJS1Q!sN$O2S1RQ1Af8O1O3O2i214post!t_$1O2i223pre!s5$2O2Q!tT4Q!tO+:Q!tJ18!tJ-Q1PQ!t6%9!t6%!t-'!t#%!sH$FQ!vo%;!wC&:f8!wC%HQ!vq/!uP'Q!v_'f0!t^9<!t^2:!t^8;!t^1!sn6=!sn&2!sn&;!sn3!vh$!v;$Af<!su/!uM0?!uM&>f<!uM>;!uM3!tT'?!tT&4!sO&=!tT84!tT%>!tT%!sd,@!sd&5!sd&>f1!sd65!sd%?O1!s?&!u2'C!u2&Bf@!u2>?!u20!tF$B!tF&7!sI&@f3!tF68!tF%B!};%12_S1S!sG$:g00UES1TQ1AfC!#3[$UfCO3S1V!sG'13JS1WQ1?fCO2S1XfC!~$$YjS1YQ1:!s%$@Q1:O1Q1:f0i231x!we$3!s>-!t9%ZO!s9%f1!v{$1i241y!sR$4!sX'UQ1Xg00\ZS1Z!u7$:!s%'T!s%$:f0!sQ'!s1-Pg00YPS1[!sP%f0O!{a'3!uP&Q1XQ1Z!sE$!s{+A!sj0T!s:$!u_$0!sc'S1\g013gS1]fCfCQ!t/$!u~%^O<S1_O<!s>%^O<g00WZS1`!w@09O2S1a!v|'!v0&!t:$aO1S1bQ1XO3S1cQ1Y!tg'@Q1PO1!sJ$!v]'P!uX$14T!sf+f1!sI$!u_$!xZ&!vs%g0151!s1$2O3!vy/S1dQ1aQ1b!u;%Q1b!y'%!v:$\!s,%_O<f0O4Q1cg015TS1e!u=&:O2S1fO1Q1>Q1?!tj$fO1S1gO2g0169S1hQ1?fE!s5%[S1iQ1Ng00TiS1j!s@&!u2'W!s6&S1kfE!|T+>fEQ1?!sL,kQ1?!{R$2!sX&FO2S1lQ1:p-0!x/'Jg00]^S1mg0175S1ng017aS1o!zw%8JS1p!sO$H!|`+1S1qO2S1rQ!sL$Q!sG,IO1O2S1s!s9'IO2S1tO3!vr$93S1uO!#4P$mQ1n!sd4qO1O2Q!tH'9_S1v!s1%:H!s-&iS1wQ13!t4%xQ1rO3Q1tO3S1yO3Q!t+2y!s7&KQ1mO!#3Q';!s4$g01;GS1z!|b%^JS1{Q1:f2O2S1|f!sE$e!yO$O4S1}g00^hS1~!s8$g00_FS20g00_jS21!s;'`US22g00a4S23Q23g00aTS24g01<CQ!sN&Q22Q!sD$Q24g00b4S25!sB91<g!s?7f4O6g00bXS26!s{:c<S27!uO%e1S28!v}$3O2S29g01=KS2:Q!s<&2!vk'2;O4g00eTS2<O7S2=O7Q!th9Q!tF9Q!tA$Q2;g00dJS2>g00cgS2?!t6$?O2S2@O4Q2<O7!shB9Q2:Q!sS+O7O7g00g>S2AQ23O1Q20!teV@Q2>Q2;!tP+!sr'=O8O8g00g`!sd,4O2S2Bg00hBf0f2Q1[g00@@S2Cg00i4S2D!|q%!s6%Tf0f2O2Q2DO3dg00j!}2%?f1O3O4S2Ei254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x!#6I$9i2:4__p!sB%!}{/iQ1Nf!~V&f0f1O3S2F!~t+1!~t-f0!~s->Q1?!{Z$2G!sD&2f3O3!#G3$!s++128!s+$9!s+$!sh$jQ1?fHO2fHf1f2fDO5i2;7__arith!u>$;i2<2z3!s2$<i2=2H!s2%=i2>4cstr!s4$>i2?3Hl0!s3$?O4Q!#;y&Q!#<=$DO1O1S2HfDO3g01>2S2IQ1F!sJ$FO1S2Jg01>lS2K!s6$!#>H%H!#>H%GfEO2S2LO1S2M!#>N-!sL1!t:&E!t:%NO2S2OO1S2P!sY,g01?\S2QQ19Q15Q1PQ1Fi2@1n!v1$@S2Ri2A4addr!s7$AS2!#>Z$9O1S2Tg01@WS2UQ15Q2R!s?$5O1S2VQ2U!sr%!#:P'2JO4S2WO4S2X!tv%O1Q2QQ1;g01A>S2YO1Q19Q2S!#Kx%2Z!sb$;Q2Y!u6%[!s{$9Q2SQ2TQ2XO4S2\Q1Gg01B=S2]!sR'Q2Z!si'^!sY$!s=+Q2[Q2\O4S2_g01BjS2`Q2^Q!s4$C`S2a!sR0\Q2a!t>'X!s2$!u[$2W!s2$!uS$!wl$DWS2b!wl$O4!s$&3Q1GO4Q1=g01EFS2c!t#+1=O2O8fHQ2cQ19fHO2Q2MQ2PQ2]!y3$5!w,$0S2d!u1$:Q15g01F2!#8u$F_!}9%g00=[S2eQ13!#Aw&!s%%f1f0!s0+2Q2eg01GG!#>0$S2fO1g01GhS2g!s9%i2B2y'n011240003001012B!s'$!sm/g!}1$2Q1wQ2fO1!sW9i2C2x!ss%3!sB,C!s'$!#?R/2hg01HIS2ig01HfS2jg01ICS2k!#@c&g01I`S2lO9O2S2mQ2VO4S2nQ2`Q2dQ2n!wH$:!wW$VQ2b!z4$!w=%CQ2LQ2O!yp$!v2&!vp$4Q2m!vp'!#Ei+2mO4Q1Dg01JI!vx%Q!vs'2hQ2iQ2jQ!td,Q2lg01K4O:fG!x-$:fGO2fEQ2Ng01K[!t$-g01LF!s[&NfEf0O6O;O7!}-'!s-+2c!y`$!#?G'2oO>!#IL/DQ1LO3S2pO2S2qQ2q!sY$FQ2qO2O9i2D5lemm!#Qx$Df0Q1E!}'$!#R\%NkS2rQ1!tF+g01M5S2s!s9$AfDO1fEO3O3S2tO2!#4,'f0Q2qO3i2E1o!t#$Eg01MS!tc$!t&&O1S2uQ2uQ2t!tw&C!tw&vQ1[!sP%!};%Q2u!#7H%<fE!#KV%:!sZ'f6O3S2wO3S2xO3Q2I!s`$@!t/&yQ2K!s1$Q!u;0Q!u6+EO1fFO3S2zO3!sJ>!tD&;!vq'f7O3S2{O3S2|O3S2}O3!yF$P!#Q2$i2F1l!yK$FS2~!#4o+U!#QQ%2yQ2yO4S30!tB%O1S31!}v$PQ2~!#4%%32!#5Y%!sh-30O4S33Q2`Q32Q33!#3N%2~Q30!s2$!t,+b!um$!#3Q$S34Q31O4!uQ,oQ2zQ2}!u&&!t/0!un%O1S35Q2]!t5&34Q35O4!v+'!z2&!#8f$2fFQ2|f0O;O;Q2p!s%$c!tU$pO2O9!yn&2!yn$!#U%%Q!yV0:O3S36!s:%g01N0S3!sB'Q1fO2Q2w!#Eu$!xG&!wn1f0O3Q2p!#KS%F!t5'L!sU:!x8&!u]&Q3!xP,Q!xP$O2S38O2Q2{!#G;%!t%2P!th+P!t,=Q1L!t-3f0!s{8@!s{'I!swIf0!sk9!|?$2vO2g01NG!tr+!#>d$!s;$g!#>r'O6Q1ff1O6Q36g01OL!wR/Q1Sg01OkS39Q1f!sh+Q1>Q1g!#MA%DO2S3:O2!#Pc+39Q1TQ1>g01PES3;!sa$g!#Op&gO2S3<!tc'3:!#S/D\Q1]fDfD!#Ro%DO2O<S3=O<Q!#R^+!tk+!#RT'gQ3!yb$>!#RL@d!tl&!ta,1\!th%=O<f1O4S3?Q3>Q1eQ38O!#QJ,38!v%%h!#P>%!#E2$!#Cx%F!#Dt&Q1lfF!#Q-,F!#Q-/l!#Q-2GO2S3@!#9a'!#NQ&!#NK&Q1}Q!#Ms%!#IT;=!#I&+!#J\B!#I_,O8Q2BQ2E!#HJ$!#H>$!#H5$!#H,$!#G}$!td&2FQ1>f1f2O2!#Fz4f0f!w$%!|Q$?O2O1f4O!#FR$;!#Fd$!#F^$!#FV$!#FO&O4O6!~h0Q2xO3g01Pg!zP02wO4O6O2O8!#Et%G!#Et%FQ2H!#]e0g01QE!sI$fFfE!xM+!#30%A!~{&2xQ1<Q39g01RdS3A!~a+!#<3'3B!uC&0O2O2i2G2bs!v-$G!}f&3A!y[$QQ17Q2wO2O2S3C!s?$9Q3B!#[#'@Q1S!s9$A!tZ2O2S3D!sl'H!t;&6O2S3EO1S3FO2S3G!},&DQ3:!#?;&O2S3HQ1D!|l$D!zS$!sW$I!sG/JO2S3K!}V7Q3;Q3DQ3Hg00ZmS3L!sF$P!}A-:g01S;S3M!#^O&T!#@l$S[S3N!}y-3=!#9D+!#Ds&!~L$!tV+OBQ3GQ3KQ!t47Q!t/1Q3N!}K,3FQ3JQ!#`,%!sY+H!sS':Q1Df0!t6,!#3=$g01T>Q3EQ3I!tW&3IO2O<OBO<Q!~-+!w-%7O2S3O!~80O!~8%!sH'<O2S3P!sH0PO1S3Q!~]+G!~]2G!~A+3@fG!~]-G!~]/3@!~]3HO2!v3,1:!#[G3!#\6'v!s+$xQ1s!#Zv%!#Zs'!#Zb&!#39+z!sR$|f1Q!#ZY$3O2O4!#3MC!#U{E8!#Y1$>9!z&+R!#V53!t+W;Q2:Q29!sr4!s[>g00f[S3SQ!#50%?Q!z;/S3TO3Q2>Q!sG&;!s/&3RQ3TO3O3!#5['!#5]Hi2H4__x!#<^$H!wu,!#Us,!wH$>Q1Df2!tV,Q1Df3Q1Df4!|#-!#6C-!#VE6Hf0Q3Q!#6P+@O2O1f1f4f5O5!#6T4i2I5cstr!#V$$I!#6c0Q39!~P$CO2!{C&Q2xO2g01Tb!#Go$2wO3O6fEf2O6O8O6O2i2J1H!sg$Ji2K3Hl!#YK$Ki2L1E!s1$L!#Oc$n200100!#Ne$!s/$0!#=\$Ji2M2l!}Q%M!sR+1!sR,!#OG$!sR'N2!t1&N!sR=i2O1e!tc$Of4f0O6!sc'P2Hn!s2$Pi2Q2Hi!s2$Qi2R2HB!s2$R!s+$0i2S1b!s1$Si2T1!sN%T!s+$Gi2U1A!s1$Ui2V1m!s1$Vo").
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
  ltac2:(KReplay.run1z (kr_t_Drv_kit ()) [] "##:mp%1p'2g00:2S10g0000S11O1g01UAg003;S12Q12pB1000g01W3S13g01XQS14Q14g01YjS15g00a4S16g01[VS17!sA%\nS18g01^DS19f0O4O5i201gpB1120g01_^Q11Q10Q11O!s--3Q!t'$Q15Q!sy$aVS1:Q14f2f1!sm'12s0!sn$1i223buf!s3$2i232fd!s2$3g01c4S1;!st-2!sw%dWS1<!s='2g01enQ14O1!u,%gDS1=!sA%Q18f0O1O3i241spB0124O5S1>!sB$!si%6!sz$0@@g01hZ!s9%O2S1?g00EhS1@f0O1!sS/Q!v>$Q18Q19!tM%imS1Ag00@`S1Bf0O1g00DPS1C!s2&GBS1D!s2&Q`S1EO4i252so!t`$5S1FO4S1G!t&$<!u;%kJS1H!ud%lb!t=$Hg01n8g00=[S1Ig0024S1J!x[$oOO2S1Kg020kS1LO4S1MQ1H!s%$?f0!u#2Q1AQ!tu%Q!tp%Q1EQ!u]%O4!t`'NO4S1Og022F!v1,Pi261ri271ei281vn0112600021012710128S1Q!sj$6S1RO5S1SpB!zV%TO5S1UQ!wa&6g00eTS1VO3S1Wn010!s#$20100S1X!v%+!xb%Q!wx4Q!yh$Q1IQ1J!u?+f5O4S1Y!wj5Q!we$i4g00NK!zd&!wW$!un4ZO4S1[!u&'\O5S1]!sB'^O5S1_!sB'`O5S1a!sB'bg023\!zR'5O3!{m12Q1>O5eS1c!s2$!{:/!uD%XQ1`g025>!s@1!z;&UQ1W!s\7GQ1Tf2Q1F!},4Q1GO5e!s/$!s]/H!s8$MQ1Rg026_!s@1KQ1LO6!so1HQ1M!so$!yd%!t22QO5S1df0Q11f6Q1N!tU6OO5e!vC$7!uA%1g028A!sJ/O4!s[4P!s['!}u$!y}$4!y}1Q1dei29!wG&9O9!sj4S!sj'!sC7UO5eg029c!s=1VO5!sQ4WO5e!sh6X!v}7!zj+^Q!xX<YQ1\f3!zx53!t14Y!t1%f5Q1Z!vx6[!uW?]!sC?_!sC?a!sC?!}I2bO5O5ei2:2H0pB212:i2;1H!s1$;!sc2g02;E!s4$8Q!#9E&ei2<1l!t<$<o").
Qed.

Lemma stdout_vprintf_keeps : forall ps, keeps but_so (stdout_vprintf ps_so set_so_ps ps).
Proof.
  intros ps. unfold stdout_vprintf, stdout_towrite. apply keeps_bind; [apply upd_so_keeps|]. intros _.
  induction ps as [|pc ps IH]; cbn [out_pieces]; [apply keeps_ret|].
  apply keeps_bind; [| intros; exact IH].
  unfold stdout_fwritex, stdout_towrite, rd_so. pose proof upd_so_keeps. pose proof stdout_writefn_keeps. keeps_tac.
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
