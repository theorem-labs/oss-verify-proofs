(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkP/RegsFull.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 81 of its 162 lines of code are new or changed and 58 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzW/RegsFull.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
(** * GzW.RegsFull: the machine keeps an [mkR]-shaped register file

    [rfull R]: [R] is [Lib.Frame.mkR x1 .. x31] for some values.  Every step of the machine keeps it: a register
    write is [bvmap_set] at a key [mkR] already holds (x0's writes are dropped).  So a run that starts from an
    [mkR] register file ends at one ([msteps_rfull]), whatever the run is.  The proof follows the shape of
    the source's [Lib.RegsEquiv] (its exec_eqv_core / decode_exec_eqv / step_accesses_eqv), for a one-place
    predicate.

    Why: a contract proved in another framework says only that its final register file keeps the callee-saved
    registers ([keeps_cs]); the source's machine proofs continue from an [mkR] file. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad
  Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Frame Exec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RegsFull () := KReplay.lz_vm "#$%\C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I!ut@5Instr5instr00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only3GzW8RegsFull5rfullI!t#u8eff_full00!xOA3Sem4execK!sMEcore01K!t|~01!t|Frset!ztI4sextC!y>@9bv_conca!sNB7Z_to_bv!{i>Z01!sjA6bv_add!y^v>core!v`$_rsetK!{<M1!sRN2!sRN3!v%Fnd!}W<4boo!zzH5is_x!sNF2w!sKF7reg_get!u2Enot!tBG!v|O4!#4:F;branch_cond!v=G<!sV&taken!t[N5!#5oGmsize!#6CB3Sem3eff00K!sNI7!sNJ1!~cJzext!#4c~!u#C!vw06!uSJ8!zBA:bv_extract!#='?!#6NE:inval_resv!|}Flow32!vl~l08!#5vuD!#5v+!ud,!w|N7!{uHaluop!#4cGalu64!tNN8!sRN9!sRN:!tzI3!#8HH!uv%!#5JN;!sRN<!sRN=!sRN>!sRN?!{`~l0!y$O@!tX~l05!tXNA!#8yHul!|&I7mul_di!}TOB!sRNC!t|G6awidth00C!#@-;negb!uCE;amo_aligned!#8GI6!s|E9with!#4q%!#LOA!#H|~l!#:kB!w?0DC56Stdlib6ZArith6BinInt1Z3eqb!#;4@;bv_uns!ve&!#Da?2!v1D2!#9VuC!#9V+!wb-!v:LE!#9UHmo!|QJamo_val!tPNF!tPHcsr!tPIAcsr_write_illegal!w}B1!|+J3!#JP<prod!#UI-!#N^5!u0F9csr_slice!sRF!sN$_get!#G$D!#SC$0!~;Kfcsr!tOLs!#KxB5bv_or!w%J!#Cd~l03!}4v<!#Cd,f!~<~!~<'fcsr!vC~l!#SoOG!sRNH!~DG4ffmt!#[}Gf!#Z#C3Sem7nan_box!#XE~l_f!#XEPI!sRNJ!#5rGfma!#5rEFpu>rmode_of_field!#;];4lan!sD=6shiftr!#\}?2I!t[D5!t[$00K!#6U@!#PUE7unbox_s!uwE6fp_neg!#55Efp_format!u?E6fflags!wGG6fp_fma!tNE6fwrit!#8WE6accrue!{Hv@!{H-!t[%!#A|;lo!#9$E6c!#9QFFpu;!vn%_bits!|:NK!#H,Gfari!|;I6fp_add!sOIsub!sOImul!sOI!#KNPL!s{E7fp_sqr!#4YNM!vqIsgn!#BzH8sgnj_val!zmv9!zm+!uWNN!uWG9fminmax!yMI9fp_!sV%!tVNO!w/Icmp!tSI5fp_eq!sNIlt!sNJe!uGNP!uGG7fcvt_ty!#euB!#>[-1!sQM2!uNE:fp_convert!xHIof_in!sRJto!sRMencode!#UJ;3fst!#J}+6Floats9Spec!s1$:spec_float!y4G<round_scaled!#Vf<andb!#8B;7testbi!uUF8int_wrap!#96<sub!#?TAl!v9=snd!zWNQ!|xImvdir!zVI!t#&R!v$Ffp_clas!#:tNS".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Definition rfull (R : bvmap 5 word) : Prop :=
  exists x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
         x29 x30 x31 : word,
    R = mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
            x29 x30 x31.

Lemma rfull_mkR : forall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
    x27 x28 x29 x30 x31,
  rfull (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
             x29 x30 x31).
Proof. intros. do 31 eexists. reflexivity. Qed.

Lemma rfull_set : forall R (k : reg) v, rfull R -> is_x0 k = false -> rfull (bvmap_set k v R).
Proof.
  intros R k v (x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18
                & x19 & x20 & x21 & x22 & x23 & x24 & x25 & x26 & x27 & x28 & x29 & x30 & x31 & ->) H0.
  pose proof (bv_unsigned_in_range 5 k) as Rz. unfold bv_modulus in Rz. cbn in Rz.
  destruct (Z.eq_dec (bv_unsigned k) 0%Z) as [E0|N0].
  { exfalso. assert (k = 0) as -> by (apply bv_eq; rewrite E0; reflexivity). vm_compute in H0. discriminate H0. }
  unfold bvmap_set, bv_key, mkR.
  assert (Cz : (bv_unsigned k = 1 \/ bv_unsigned k = 2 \/ bv_unsigned k = 3 \/ bv_unsigned k = 4 \/ bv_unsigned k = 5
               \/ bv_unsigned k = 6 \/ bv_unsigned k = 7 \/ bv_unsigned k = 8 \/ bv_unsigned k = 9 \/ bv_unsigned k = 10
               \/ bv_unsigned k = 11 \/ bv_unsigned k = 12 \/ bv_unsigned k = 13 \/ bv_unsigned k = 14
               \/ bv_unsigned k = 15 \/ bv_unsigned k = 16 \/ bv_unsigned k = 17 \/ bv_unsigned k = 18
               \/ bv_unsigned k = 19 \/ bv_unsigned k = 20 \/ bv_unsigned k = 21 \/ bv_unsigned k = 22
               \/ bv_unsigned k = 23 \/ bv_unsigned k = 24 \/ bv_unsigned k = 25 \/ bv_unsigned k = 26
               \/ bv_unsigned k = 27 \/ bv_unsigned k = 28 \/ bv_unsigned k = 29 \/ bv_unsigned k = 30
               \/ bv_unsigned k = 31)%Z) by lia.
  repeat destruct Cz as [E | Cz]; try (rewrite E; simpl; do 31 eexists; reflexivity).
  rewrite Cz; simpl; do 31 eexists; reflexivity.
Qed.

Definition core_full (c : core) : Prop := rfull (c_regs c).

Local Ltac core_tac :=
  unfold core_full, rset, fset, with_regs, with_fregs, with_pc, with_fcsr, with_resv,
         accrue, fwrite, inval_resv in *; simpl in *.

Lemma core_full_rset : forall r v c, core_full c -> core_full (rset r v c).
Proof.
  intros r v [R F p f s] H. core_tac. destruct (is_x0 r) eqn:E; simpl; [exact H|]. apply rfull_set; assumption.
Qed.
Lemma core_full_fset : forall r v c, core_full c -> core_full (fset r v c).
Proof. intros r v [R F p f s] H. core_tac. exact H. Qed.
Lemma core_full_with_pc : forall v c, core_full c -> core_full (with_pc v c).
Proof. intros v [R F p f s] H. core_tac. exact H. Qed.
Lemma core_full_with_fcsr : forall v c, core_full c -> core_full (with_fcsr v c).
Proof. intros v [R F p f s] H. core_tac. exact H. Qed.
Lemma core_full_with_resv : forall v c, core_full c -> core_full (with_resv v c).
Proof. intros v [R F p f s] H. core_tac. exact H. Qed.
Lemma core_full_accrue : forall fl c, core_full c -> core_full (accrue fl c).
Proof. intros fl [R F p f s] H. core_tac. exact H. Qed.
Lemma core_full_fwrite : forall fmt r v c, core_full c -> core_full (fwrite fmt r v c).
Proof. intros fmt r v c H. destruct fmt; apply core_full_fset; exact H. Qed.
Lemma core_full_inval_resv : forall a c, core_full c -> core_full (inval_resv a c).
Proof.
  intros a [R F p f s] H. core_tac. destruct s as [r|]; [destruct (Z.eqb _ _)|]; simpl; exact H.
Qed.
Lemma core_full_if : forall (b : bool) c1 c2, core_full c1 -> core_full c2 -> core_full (if b then c1 else c2).
Proof. intros [] c1 c2 H1 H2; assumption. Qed.

Inductive eff_full : eff -> Prop :=
| FullDone : forall c, core_full c -> eff_full (EDone c)
| FullIllegal : forall c, eff_full (EIllegal c)
| FullDefinedIllegal : forall c, eff_full (EDefinedIllegal c)
| FullEcall : forall c, eff_full (EEcall c)
| FullEbreak : forall c, eff_full (EEbreak c)
| FullFault : forall c, eff_full (EFault c)
| FullLoad : forall n a k, (forall v, eff_full (k v)) -> eff_full (ELoad n a k)
| FullStore : forall n a v k, eff_full k -> eff_full (EStore n a v k).

Local Ltac solve_core HR :=
  repeat first [ apply core_full_rset | apply core_full_fset | apply core_full_with_pc
               | apply core_full_with_fcsr | apply core_full_with_resv | apply core_full_accrue
               | apply core_full_fwrite | apply core_full_inval_resv | apply core_full_if
               | match goal with |- core_full (match ?X with _ => _ end) => destruct X end ];
  exact HR.

Local Ltac full_struct HR :=
  repeat first
    [ apply FullDone; solve_core HR
    | apply FullIllegal | apply FullDefinedIllegal | apply FullEcall | apply FullEbreak | apply FullFault
    | apply FullLoad; intros ?
    | apply FullStore
    | match goal with |- eff_full (match ?X with _ => _ end) => destruct X end
    | match goal with |- eff_full (match ?X with _ => _ end _) => destruct X end ].

Local Ltac unfold_exec :=
  cbv beta iota zeta delta [exec rget fget fread c_regs c_fregs c_pc c_fcsr c_resv
                            with_pc load_val store_val exec_csr resolve_rm frm_of].

Lemma exec_full_core : forall R F pc fc rv sz i,
  rfull R -> eff_full (exec sz i (Core R F pc fc rv)).
Proof.
  ltac2:(KReplay.run1z (kr_t_RegsFull ()) [] "#%nap%1p%2p%3p%4p%5p%6p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1>Q1=Q!sq&!sI$?O1S1@g003LS1AQ1=O1Q1=g003nS1Bg004Zf6O1Q!s2$63S1Cg007QS1Df3f0g0088S1Ef8f7f6f5f4O5O3O1f1!t3$5O1S1FQ!u10!uJ$G!u&%HO1S1Ig008aS1Jg00:?S1Kf1g00:fS1LQ1?Q1<g00;Q!s1$H!sn-1!up+M!s,%N!t]$<9S1OQ1Ng00<_S1PO2O5O3S1QQ1Ef;f:g00==S1RQ1<f9f6O3S1Sf8f7O5S1TO3g00=bS1Uf1Q1QQ1Tf4O4O2Q1CQ1Df6g00?Df1f0O2!su&f9!sc'VO3O1ei203immpB0120i212rd!s2$1!s\'FQ1IQ1JQ1Kf1Q!tU&Q1QO3S1WQ1TO3Q!tK%W!tK7@0!sm'!t<%!t5%!t/4!w5%1Q!w,'XO1!tA,S!u0&!tK,LQ1XQ1<f0O3O3!uE'Y!tX+SQ1Y!tX5\!tXH!t[%NO1S1Z!tQ&2!tG&;f8O3S1[Q1Ef=f<g00AHS1\Q1<!sG%g00AmS1]!zL%BMS1^f1O1g00C5S1_g00CZS1`f=f1O2n010!s#$20000S1a!uL$N!uL&S1b!xH$DDS1c!t%%DiS1dO2O3f:f9O5S1e!uf%2Q1[Q1ef6!uf-8g00ENf2!uN$3!t~&!xk%O5S1f!uw-i223rs1!s3$2!v+&!s^&g00F:!v3-!wh%!zz&g!wh&Ef?f>Q!uk'Flf3!s3%Q1^f2O1Q1_Q1`f?f2O2S1h!ul3i!sS,1!sS-1O2S1j!sS3kO3!wP&=!vK$g!xq+!s='f:O3S1l!s_1f<f;O5f8!v<+:g00G[f3!u^&4!u;&!vB%O5S1m!v>033rs!v8%3!vD%i241c!s1$4!sk,g00HGS1n!uG$!vQ%ZQ1n!tA$ng00I3S1o!~N$I[S1p!vl$8O1S1q!u3%!vT7Bf2!y?3!y<,1O3S1rO3S1s!wd$qO1S1tg00JCS1uQ1Kf4!sz%f5!s[$q!yq+vg00JkS1w!s;/xi253sgnn01125!t=,EfCfB!v~&Af>O3f@f?O5S1yO3O1i261v!v%$6O3Q!uM&9O1S1zQ!tf&zO1S1{Q!ta7z!tL+|Q1w!s6/}!tU3!t<$!t70?!t/$@!t#8?!so+~!t#$!s6+20!t#E<!t#$=!t#'f!sK3i272sz!sn$7000401!s$%O1f4g00KVS21Q!xE5!{F,A!{F$2!xH4bO3S23Q1t!tI&!|X&f4Q1vQ1x!u01S2!zv$BfA!wc&@f=O3f?f>O5S25O3S26!u&'!sy$JQ26Q1Uf3Q24Q25f;O4O!{=%6O4Q21Q1zQ23Q!wq+!tL-|Q!wW3S27Q!t3%8!t3,{!t3$8!t3&7!t39?!t3$@!t35~Q!wc3S29!t3&:!t3,@!t3$:!t3&9!t39<!t3$!x1'3f0!sn&;!sn,=!sn$;!sn$!sF$!sm1i281m!t]$801!xR,!#3H%<g00M4f!~],5Q1EfAf@!#3N$O5S2<!#9[2!#6[%i296signe!#<T$9i2:3sz!sI%:!sx1n!#3O4Q!#3J%M`S2=!y{63!y{+@f3!#3B4rO3S2>g00NHS2!#@7%O1S2@!sq$!#4/4@!#4/4S2AO4Q1ug00OOS2BQ2>Q1Ef@f?!zF&>f;O3f=f<O5S2CO2O1S2DO4Q2=!yx$>Q!tG$Q2@!s5$AO4Q!sE+?Q!tk$P<S2EQ2AO1!sA,<!s`$A!s7$!}183g00PdS2F!v4-i!|b&G!tB-qQ1k!u7$Q2BQ2G!#:_'l!#8K%2HO2S2IO1S2J!y9$Ig00RBS2KQ2GQ2Hf8O3O2S2LO5Q2F!u:$!t,/z!t,%2JQ!sH+?!sH$EQ1kO1S2M!sB0<!tQ$k!s:'!z/<:g00Sj!#:Q-m!yv33!y|-:!#:6/TVS2N!yb-!#@c$g00UBS2Of3Q1k!vG&PQ2H!#?<&!s3$f8!#?<,:g00U!tSA!{K+;2op!s2$;!sV-!tT,!#?4$MO1S2Q!#Cq'2Q!t\+wQ2Q!#=t'S2R!tf/R!tf7VV!tf5i2<5shamt!tW$<!to/!ti>F!t\5!|#'0!#@1,0!|#5SO3S2T!ty/T!ty7WB!va:3!tp@!x-3Q!#K3,WnS2Ug00XV!z#$aO1!#>f&?!va%O3S2V!#D6%Q1[!#D7%2W!tx+VQ2W!#Dq3YB!#Dq+f!xY:!sH+!v`7!tq'Q2Uf3Q2MQ1wQ15!td0X!vN/X!vN7Yn!vN:!x@U!t^42EQ2SO1S2Y!t\%Z!t\/Z!t\7ZZ!x+Y!{X%7O1O1S2[Q!s%%!tl,EfAf@!#6@%?f<O3!#9>&\f:!tN+<g00[F!#8s/!#9^-!}3+=4suc!#Ex$=i2>4pr!#9d%>i2?2f!#OR$?!#9c0!yt-!xx$!xv/\2!xvMg00\^Q1Ef7f6!uF&5f2O3f4f3O5S2]O!#5&&2g00^<!sQ&f5!sG'^!t/$g00^hQ!sT2`FQ!sE,a2S2_!xQ4g00a^S2`Q1<!}s%2SO4S2a!xF/a!xF7bH!xFX!tQ6!y|-`Q1?!z#&YO4O3S2b!tW/b!tW7c4!tWWg00c`S2cQ1]!#KH'g00dMS2dg00dkS2e!#GK&!#4y0A!#4y4O2O1!so'C!s+$!#?\$eYS2f!#J1%!#@|$O5S2gO1Q2cQ1of6!#Hg&!#?04C!#?06h!#D7$g00fAS2ig00fmS2j!sc$!#@`4D!#@`4O2S2k!#Iu%~Q1EfDfC!z3&Bf?O3fAf@O5S2lO3O2!#I8+S2m!#I`%2h!#DU%2iQ!sp&f0Q!sV5ni2@2wdn0112@!tL$101!tZ01O1!vB$gOS2o!#Hh%!#D>$O5!v?&C!vE&0Q2mQ2n!ss1O1f5!#GG%!#JQ5B!#V152p!#Gn%2iQ!vS%2hO2S2q!#H#%~!#K~$2S2r!#Ge2r!#Ge$!sI$f<!#Ge6p!v6-q!#Gk&!sv's!#Gm2s!#Gm&!su3i2A1a!u_$A01!u_%i2B1b!s9$B!s9$001pB212B!#5;,hm!#5;DC2rl!s2$Ci2D2aq!s2$Di2E1w!s1$E!si1!|$0Q1FQ2dQ2ef5!w47C!w45!{y8Q!{t%!z5$fBfAO5S2t!sN&oQ1A!{/%fAg00iYS2ug00j6S2v!#@h$2S2wQ!s3$!tR,4!tR+Ff4!x`5xO2O2g00j`S2yi2F1xi2G1rn10112F00021112G00!z$%Q1oi2H1kpB112Hf7!#H3%!|j6E!|j5S2zQ2E!~&7E!~&7{O1S2|O3!#H|&zQ2{O3!{J1!#TZ+_Q!~M$k@S2}Q1=O1S2~!vi&!}v&Cf@O3!vs&30O2S31O3S32O1S33!#3x'7!#3x%2zQ1@!#Jb&xf0!t8&5Q1d!{%$!t'$FfE!t'&DfAO3fCfBO5S34O2S35O3S36O1S37O4!z|%S38!#Uh'2z!|n$!uQ%xf0Q!sM/9!u^3i2I2ok!s:$I!#33<Q!#3-$!yR&f@O5O1!yK,@Q2uQ!y7+2zO2O2Q2y!xY6!zT5!xj&!xe&8!v6+!x>0!xk,F!xk63:O!w6$;!uk+Q3:O3S3<!xA85Q1_Q35O3O1S3=!we+8!we'x!we,!tO+5!tO+Gf5!tO5>!x4+6!x40GfF!x4&EfBO3fDfCO5S3?O2!tL%@!w_'O3S3A!x-'x!x-,!t$$!sM1B!#8#3!x$-!wr%!#7f+!vx,0Q3;Q!v043=O1O1f7!#Oc&zQ2|Q33Q1JQ32Q1U!{f%31g00kbS3CQ2~Q30f>O3O!zI$D!#P&+zQ2{Q33Q3D!#P&%!#6D'!#9G13AQ!u;3!tQ%!#Yh$zQ38!wH$F!|/+37!t_$6Q1U!|5%35Q!tZ&4f?!tZ'EO5!#8h2zQ39!vk$F!{s-Q!sP/!tx1!#89,1!#89&!#8M=>g00mI!#D=$!#7d%6Q2g!#A=>C!#8I$!#8D%!s`0g00n!#8KQE!#8KPGfF!#8O$!#=}'!#4D+!|z6G!|z7F!|+6!#8X+H!#8X53Gg00naS3HQ1?f9f0!~9:H!t=7IO1!#XP$!}o%~Q2BQ3GQ1EfHfG!|j&FfCO3fEfDO5S3JO2S3KO3O1O4i2J3ol!#Jm$JO3S3L!|q&3F!|q-GQ3HQ1<!th$3I!t<,f0Q!so'!sh,M!#B5B!#6$%!w/&fB!#B053LQ!sn3O1f6!#B02!#:c+F!#:c53N!wO,3F!u9$?f8!v{2!si,G!si7OO1O4S3P!#;2+!v~%FQ3?O2S3QO3S3RO1S3S!uz'!}P,3FQ3PQ3S!}Q$R!#32%~Q3QQ2K!si%f@O3S3TO4O2!}Q43N!wH-!u5%<!u5$3OO4S3U!#iH,!tU%VO1S3W!tU,!~3'3FQ3UQ3W!tU$V!tU$!sZ$Q!tG3!~H<!~43@g00oK!#OM&!}T&7Q2t!~6L!s+$;!sh3g0107S3X!#Qv'g010cS3YQ3XQ1]f3g011WS3ZQ2d!~E&O1S3[Q3[!t|$;0003!x-%!#xP$!#Lc3127Q2<O1S3\Q1Ag012_S3]g013?S3^Q3^O2S3_Q1og013]S3`!y7$3]Q!sC$!z[%!w>%7g014IS3afA!#S1$S3bQ1]g0155S3c!u$&8Q!t{+6!t{%dQ3d!t{3g015^S3eg016JS3f!sy%!si$=f8!zk,6!zk+Df6!zk5gg0176S3h!xd$bQ3gO3Q!#zp$3bQ1c!s/$gO2!#@o%!tO,1O4Q2lO2Q2li2K6writes!sJ$K!}5&0O3O1i2L1pi2M2loi2N3lenn200112L00012112M12Ng017ZS3iQ2\O1S3j!#@r1L00!~q5g018BQ!#hG$!#wa$O5O1S3kQ3`!#7s$AQ3_O1S3l!s1%!xC$!s/%of0!wg88Q3afB!wb'mQ1]Q!w]+9!w],!#Zb$3nQ3n!w]3Q3eQ3f!sj%!wS&9!wS,7!#9Z,7!wS5oQ!wN&mQ3o!wN,m!wN'o!wN:30O2Q30!wD5!w27Q3iQ2!vH$p!w,5O!u,$_!v;-C!vG89Q3afC!vG'q!vG0:!vG,8!vG%rQ3r!vG:C!vG-:!vG,8!#7L,8!vG5s!vG'qQ3s!vG,q!vG's!vG;4O2Q34!vGI!v&%!up%JQ1Kf:Q3afD!uk't!uk0;!uk,9!uk%uQ3u!uk3S3v!un&D!un-;!un,9!#9Q,9!un5w!un'tQ3w!un,t!un'w!un9S3x!#9r%yQ3?!ut1S3z!#\|$:!s|$zg019`S3{Q3vQ!sU$g01;@S3|Q!sk$f@O3f@O5O4O2i2O2!#tf%Oi2P1z!s1$P!v?$2!vp+1!vp%P12P!sF$Lf0O1g01<gS3}!~O&~i2Q1o!zM%Q01!zM+pB212Q!#9L=:g01>E!#^m4i2R3csr!t?$R!#9M3!#`M-!#90,Q!#9'+!x<&2uQ2vQ15f1O2Q1PO2O1S40Q40!#91GQ3\!#3w'Q!#8e>Q3b!yc08!tM36!tM-1Q41!|[:!#8Q1!#k0$<f6O3S42!yQ'bQ42!#82442!#82@!#3bJ!#7aGQ!#7K+!#7CP!#788!vE+7!vE-3Q43!#7CH!vE'7O3S44!#7%+44!#7%444!#7%h!#6y`!#6n8!u}+8!u}-5Q45!#6yH!u}'8O3S46!#6_+46!#6_446!#6_z!#6T8!uQ+9!uQ-7Q47!#6_348!#6_8!uT'9O3S49!#6E+49!#6E449!#6E94:!#6E$4;!#6E44<!#6E,4<Q3{Q48Q!sP$Q3|Q!sa$!#6;-!#65$!#60LQ3~!#5vY?1!#me9Ri2S4u!$C@&S!#5w8g01?]S4=!#5|+4=Q1C!s+$!zS$!#RF$RQ1<Q2A!$,7$4>!#lE&1@HS4?f4g01@oS4@!u@$2\O!$6044!$Ht$uQ4?!#kH$!sK0i2T3fmt!u`$T!w:&1O1f3!#OE&!$'u$!$$T%4A!#j6%4?f3Q!tD'CO3S4B!#j#14Bg01AYS4C!sP/f9!#j054A!tp,3f0!sw&D!#j$14DQ4C!sF&!sm1i2U1f!u8$U!#Zb'!wl,C;!wl:!#vb/!s+$T!sP-!w_:!#]8-!$/~&Q2EQ1hO1!#ex+>Q1h!{O&!vs+Q2DO!vx&!$-8-`f>f1O2S4EO1!$->44E!$->/!uV8g!uV@!#Ob-T!z<0DSS4F!u^-!s%%!$D{'!$L~$4GO1S4Hg01E?S4IQ2vQ4Gf0O2S4Jg01F0S4Kg01FNS4LQ2vQ1?fBO2g01FnS4M!$N_$4NO2Q4M!s|$!t#'O1S4OO2O2!#O`$GLS4P!#Jy$4P!#:Q%4P!#:Q3Q4FQ3_f9g01H6S4Q!s?&4=Q3^f8!tN%g01HVS4R!#Cr$6O2S4SO1O2!#fm%4SO2!w_-000S4T!sh1Q!sc'4O2S4U!sc/U!sc5VO4Q!tX,Tg01I@S4Wg01IiS4Xf8O1Q4VO2S4Y!sP0WQ!sC'TO2S4ZQ!sp2ZQ4Y!#U]%;!$6O-S4[!v1%g01JUS4\!#S#$K@S4]Q4Xf:O1f2f1!uI&:!uI0If7O2S4^!uI/^!uI3!$$C$ug01KiS4_f<f;f1g01LRS4`f0Q1EfLfK!#]c%JfGO3fIfHO5O2S4aO4O1i2V2fl!#6t%F00012012612Vi2W2a'i2X2z'!sF0112W12XQ3iQ3?O1S4bi2Y2md!#=d1Y!#=d%4PQ4[!#=j@!s4%!v<$Q!v7%<O1f4!v7+<!v70Kf9O2S4c!v7/c!v7:Q4_f>f=f1Q!v,'NfM!v,&LfIO3fKfJ!v,%dO4!#=8'!v#0!us7!#=L,!u#%=O1f5!u#+=!u#0Lf:O2S4e!u#/e!u#8!v#'O2S4f!v5-C!vA/!#A;$4_fAf@!uO-QfP!uO&OfLO3fNfMO5O2!uL;!u8'4\Q1JQ4_fBfA!st-RfQ!st&PfMO3fOfNO5S4gO2S4hO4g01M;S4i!s\'hQ3|Q1O!~1%N_S4j!~?+O<S4kQ4gO1O2g01OeS4lf0O1O2O2Q4gfKO3O5!#8o%Ui2Z2z!#8/$Z!#>O10!#>O'UpB212L!sL$!#>{E!sR+G!#?%$}Q34O1S4m!#?11G!#?1&!#`;+1PS!#`;:i2[2r!#>s$[i2\3rs!#7d$\!#7p3!#:N%!s+$!#`H6Q?S4n!#8&/4HQ4IQ4JQ4KQ!#7Q'@O2Q!#7D$!#72&Q!#7,A!|_&nQ4ff8g01QlQ4Xf7!}L%!zf$7!zf0Ef!{o$o!zf/o!#6C4p!sc:4O2S4q!sc/q!sc5r!yR$RU!tX-pQ!s<&S>!s<8g!s<4!#6g6s!{{&9f8!{,'3JO2S4t!{h;Q3iQ30O1S4u!#4i=sQ!}@F;f:!|J-JfI!|J&HfEO3fGfFO5S4vO2S4w!}FL<f;!sz-KfJ!sz&IfFO3fHfGO5S4xO2S4yO4Q4i!sW'y!}A+Q!}<'Q4kQ4x!w`$!}2/xfD!}2/!|X8!}+9!|X+2lO1!|UB>g01TP!#tx=[!|@B!s`1!|6+!|38<!|3Yg01U<Q4Xf6!|'-6!{F0A!{F%z!{F/z!{F3O3S4{!y&&8f7!x-'2l!#7-<!#V+4!z</{!z<G:f9!{Y+!ts$|!y{L!zw-!#O;$}!yb%!s>&}!yb93?!yb3!#O=$!ybbC!ybD:g01Uf!#Gj9[!yX5!#Gj/VR!#Gg0J!xV$cf3Q4?f2Q4@g01W?S4~Q1?f4!xe&@f1O2S50O1S51!s:+0O2S52O1S53O4O1S54Q2\O!so'~Q1<f4Q50Q52O4S55!sC$!y@1Q4=g01WjS56!tU&0!#Ng&!sg$?f5!z7+2O2S57O!tM$22O1O4O1Q25!t>%3!t>&5Q57Q22O4!s@$!zU21f3Q4Cf2Q!tw$f:O4!s5&5!s5&!#Kx,000!$GP-1YG!$9;;!}j=!sX-g01Z3S58!wC/g01ZcQ4Xf3O1Q58Q1]f4Q2yQ3Z!#8%'!vD'Q3^f3!z9&5!}2,50!#9R359!sU33!sU,2!sU5!u|$!|lE7f6!|1+!xf$;!|lL!~a&|!|b%!s4'!|b:4!|b44f?O3S5<!|eS!x'-[O!x'd\;S5=!|H05=Q3]Q1]!#F#$5>f4g01\h!x>+9Q5:O3g01]P!s:5^8!s:2!x`+3!#=a$Q5>!t,+!wZ&!s2&!#a5+6!#mC$f1Q1dQ1_!si$6!xH,?Q5;!#_V,!wk5!sw&J!#hG$5?Q4|!#]O$!s3&Q5!$B]+!w;%B!w;9B!w;7^`!w;d_LS5@Q5@!#;2>>!#;2M1A!x0$o!sy$AQ4=!$5,$}!s0$!s-=j!#4U$`:O2S5A!s6,eO2S5Bi2]1!#\|$]00060!s#-S5C!tB-C!#<Z1aPS5DQ4Xf0O1Q4Xf1O1f2!}s&0!#E+16O2S5E!#<d,5E!#<d34!}a&3!#;O$!#Cx<1A!ye&3^O2S5F!v0,5FO1S5Gf7Q2jQ5FQ4Q!sM%Q3ZQ4M!%%i$5HO4O2S5I!sJ32yQ!sB'J!sf:;O1S5K!sJ%L!sf7!sB&MQ2}!t[&NQ5N!v|9!u;+!#@W6b=S5O!|r&f4f1!vp&!$GD,!#yN+H!#yN4O2!#S?'5!#E#$!#F1;i2^4bits!{{3512^Q!#G{3L00i2_2sf!s>2_01!z]86!z]D5AQ5B!v@:!xA$!sx&5Gf8Q5IQ5JQ5LQ5MQ!vy\iS5P!vy1!#9h0!#\{&8O2S5QO1O2S5R!zv'QO2S5S!zy25!#5$%!#{E&2uf2Q5HO!$XM,1OQ1?f1O2O3S5T!s5$<!#?|$U!#{a15VQ4w!#5O31!#Wm/!wlEQ3i!#IN,!wn-0i2`2d!x-3`01Q3iQ1y!sX4!#FG,!~m'O!xZ+!~~,!#4M99!xn_S5W!x&/Q!#3u34!#3u'5RQ!w\4!#3W+!{hA!y}39!y}eQ!}s,6!}s7:!}s+Jf:!}s@=f1Q!#`s$S5X!u47!y$9b!#z[5!}hI8!}ho:!viKS5Y!vl?P!vl1!}f7If:O2S5Z!}f%[!}f'ZO2S5\!}f:=Q5VQ4a!|{Qb!|{934!|{7!|u5!#QR&5W!|[@!{^<!u|$!{^,[Q!uT44S5]Q!yC9!wf3;!wfM^!{TD5O1f8!{T7<!{T+Lf<!{T>7f?f1Q!#fB$S5_!{TL3iQ1EfIfH!#YS%GfDO3fFfEO5S5`!w]4!{r8!w]+]!#Jm@!te9!#JS5!#fT-OfN!ti&MfJO3fLfKO5S5aO2S5bO4S5c!#Jy$@f1Q5b!#Jy85a!{@%d!#J|-5afH!#T`$i2a2f!#Ec$a!#K#Hi2b2f!#ta$b!ys$5YQ5G!y8'C!yA+f!#5>D6O1f9!xh7=!xh+Mf=!xh;5c!#ky?!xZ44vO1S5e!xD5!wL$5F!t}-C!u1D7O1f:!u17>!u1+Nf>!zs>9!#k8/PfO!xX&NfKO3fMfLO5O2S5f!#nWA!u\0!#LM&!$+}$!ye%g01cUQ!#tp$g01dAg01d^S5gQ4\g01eF!sB&f;Q2y!#u++!sl$g01f5f1g01fSg01g4!ue5?!ue+Of?!ue62S5hg01g_S5if0Q4M!#yM$2!zE%iQ!sD$h<!s?'f!sZ$Q5!%@31Q1PO4O4S5jO3O2S5kQ4`g01h\Q!u>$Q5jO3S5lQ!|%%m!#Sy&@Q5kQ5m!|#0!{o$Q5l!{p4!{d%!#OV71!#OV'!$,e/}Q5`O1S5n!#]O1!$,m+!s>1U!$,q%Q!#Pi$!|K%!#ARC!#6v%^!#;-G7!#;-;Jf;O2S5!#lN-5!#lN3!#;$'>Q5V!z[+MfL!z[&KfHO3fJfIO5!$aa$!#;EK3iQ3J!#6Q6!#;_4_!#Dh&=Q5^!#3aUP!#9K&9!v'-5!v'0Lf=O2S5p!v'/p!v'<@Q5VQ5b!ufP!#3neP!#5y&:!u>-!#hf0Mf>O2S5!#q--5q!u><A!u>$f!u>O!#3X,!t^%7O1f;!t^-!#rf0Nf?O2S5r!t^/r!t^6!#_`B1KfDQ!#M&'4!#M&$5TQ!#Lc2!za+SfR!za&QfNO3fPfO!za?!#<f01KfE!t<,5!t<<S5s!t?+TfS!t?&RfOO3fQfPO5S5tO2S5u!#\=$EQ5sQ5u!#=,9t!#a$25tfM!$gY$!#<J$!s+$O!#488!#jd1!#4dN!#4\<!#4D,!#{e3U!#5%G!#l<+5!#l<C<g01i9!#^j;!#l>/i2c3sr!%0[$ci2d3ds!%9F$d!#^x1ieS5vQ!#c5+JQ5v!#lT%=Q3cf2Q!%Wt$!%,3'!$7>%0O2S5wO1O3S5x!%,4%Kf1Q5w!s3$!z~-1!#hf%cf2Q4?f1Q4@Q2YO1S5y!s^%!s;$2S!s^3000i2e3di!$Tu$e!ss&1Q5vQ56!tu&!t%'!tL$2!tu1j!$9m$CO3S5z!sF&j!s6&{!to8!#oA'!$eQ/!$kk%50!{B3|O1O!$=z%5}!sa%5|!s6&~!u@1!u91!#mw$=Q!#o3,5zQ!tc3O1f2Q1Uf1Q!w$$f8O4!s5&w!s5&!sV$!$;?&0!sx3}Q!tT3!#an$Cf1Q!wB$!sx$!s5$!wD$!sx2!u+'!$<G'!%2N-1jR!#s]9!#f'4e!sP-!z#/!yo%OQ1<g01k>Q4Xf2O!$21&2!#5|/!%$G$60!#5|,6!#o83O2O2S61Q!%>^&1Q!s3$!%>^21ki!t]&!%8f0!#u`0!sH&i2f1i!t5$f000S21121120!s-33!s-%212041124!s1$312051127129!sE07!sE+4112;!sB0!s4+<!s403!t02!sM;5112?12>12=!s:%!s^-000!sb13!sb5E12D12C!s:%6!s731237!sY%!s=3!sp0R!s4,S!s4&T!u40T!uw+!su&!sE+312\12[6!s=5[!sm0[5!sH3!s7Id12c!sj+4112e!sH+3!t-,i2g2H!$Za$g!s+$f!s+$7i2h2r!%\#$hi2i2f!#6_$ii2j2p!s2%ji2k1F!s1$ki2l1!sl%lo").
Qed.

Section WithSegs.
Variable segs : list Segment.

Lemma interp_eff_full : forall t, eff_full t -> forall m,
  match interp_eff_accesses segs t m with
  | MachineOk r => core_full (fst (access_value _ r))
  | _ => True
  end.
Proof.
  intros t H. induction H; intros m; cbn [interp_eff_accesses access_value accessed_ranges fst snd]; auto.
  (* at an unread range is Unmodeled when it meets the vDSO vvar page, else a Fault. *)
  - destruct (ov_read_bytes segs m a (width_bytes n)) as [bs|];
      [| destruct (range_meets_vvar segs a (width_bytes n)); exact I].
    specialize (H0 (bv_extract 0 n (le_bytes_to_word bs)) m).
    destruct (interp_eff_accesses segs (k _) m) as [r| |]; cbn in *; exact H0.
  - destruct (store_ok segs m a (width_bytes n)); [| try (destruct (range_meets_vvar segs a (width_bytes n))); exact I].
    specialize (IHeff_full (write_to_mem m a (Z_to_le_bytes (width_bytes n) (bv_unsigned v)))).
    destruct (interp_eff_accesses segs k _) as [r| |]; cbn in *; exact IHeff_full.
Qed.

Lemma decode_exec_full : forall ms w, rfull (ms_regs ms) ->
  match decode_exec_accesses segs ms w with
  | MachineOk a => rfull (ms_regs (access_value _ a))
  | _ => True
  end.
Proof.
  intros ms w HR. destruct ms as [R F pc svc rv fc m ro]. simpl in HR.
  unfold decode_exec_accesses. destruct (is_ecall w); [simpl; exact HR|].
  destruct (decode_any w) as [[i isz]|]; [| destruct (is_defined_illegal w); exact I]. simpl.
  pose proof (interp_eff_full _ (exec_full_core R F pc fc rv (Z_to_bv 64 isz) i HR) m) as K.
  destruct (interp_eff_accesses segs (exec _ i (Core R F pc fc rv)) m) as [[[c m1] rs]| |]; simpl in *; try exact I.
  exact K.
Qed.

Lemma step_accesses_full : forall ms, rfull (ms_regs ms) ->
  match RiscvSemantics.step_accesses segs ms with
  | MachineOk a => rfull (ms_regs (access_value _ a))
  | _ => True
  end.
Proof.
  intros ms HR. unfold RiscvSemantics.step_accesses.
  destruct (fetch_word segs (ms_pc ms)); [apply decode_exec_full; exact HR|].
  destruct (fetch_word_ov segs (ms_mem ms) (ms_pc ms)); [apply decode_exec_full; exact HR|].
  destruct (fetch_tail_any segs (ms_mem ms) (ms_pc ms)); [apply decode_exec_full; exact HR|].
  (* fetch_failure answers MachineUnmodeled (a pc in the vDSO text) or MachineFault: never MachineOk. *)
  unfold fetch_failure.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; cbn; exact I.
Qed.

Lemma step_full : forall ms ms', rfull (ms_regs ms) -> RiscvSemantics.step segs ms = MachineOk ms' -> rfull (ms_regs ms').
Proof.
  intros ms ms' HR E. pose proof (step_accesses_full ms HR) as K.
  rewrite <- drop_step_accesses in E. unfold drop_access_report in E.
  destruct (RiscvSemantics.step_accesses segs ms) as [a| |]; try discriminate E.
  injection E as <-. exact K.
Qed.

Lemma msteps_rfull : forall ms ms', msteps segs ms ms' -> rfull (ms_regs ms) -> rfull (ms_regs ms').
Proof.
  intros ms ms' H. induction H as [ms|ms ms1 ms2 [_ S1] _ IH]; intros HR; [exact HR|].
  apply IH. exact (step_full ms ms1 HR S1).
Qed.

(** the register file of a run's end, as [mkR] of its registers *)
Lemma rfull_eta : forall R, rfull R ->
  R = mkR (reg_get R 1) (reg_get R 2) (reg_get R 3) (reg_get R 4) (reg_get R 5) (reg_get R 6) (reg_get R 7)
          (reg_get R 8) (reg_get R 9) (reg_get R 10) (reg_get R 11) (reg_get R 12) (reg_get R 13) (reg_get R 14)
          (reg_get R 15) (reg_get R 16) (reg_get R 17) (reg_get R 18) (reg_get R 19) (reg_get R 20) (reg_get R 21)
          (reg_get R 22) (reg_get R 23) (reg_get R 24) (reg_get R 25) (reg_get R 26) (reg_get R 27) (reg_get R 28)
          (reg_get R 29) (reg_get R 30) (reg_get R 31).
Proof.
  intros R (x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18
            & x19 & x20 & x21 & x22 & x23 & x24 & x25 & x26 & x27 & x28 & x29 & x30 & x31 & ->).
  reflexivity.
Qed.
End WithSegs.
