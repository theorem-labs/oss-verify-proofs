(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Lib/RegsEquiv.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Frame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RegsEquiv () := KReplay.lz_vm "#$HGC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I!ut@5Instr5instr00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib9RegsEquiv8regs_eqvI!t+w7eff_eqv00!xUA3Sem4execK!sMEcore01K!t}~v01!t}Frset!z{I4sextC!yE@9bv_conca!sNB7Z_to_bv!{p>Z01!sjA6bv_add!yex=core_eqv_!v=$!t1w;!t1+mkK!|MM1!sRN2!sRN3C!~C15Logic8eq_ind_r!y_E7reg_get!{aE3eff!xKHnd!#4$;4bool!}EG5is_x!sNF2w0!t`Enot!spG!wjO4!#69F;branch_cond!ukG<!sV&taken!t[N5!#7nGmsize!#8BB!xW+0!y#J7!#43Izext!#64~v07!vPN6!uTJ8!ysA:bv_extract!#>[?!#7wE:inval_resv!|+Flow32!vm~qv08!#6=wC!#6='!uf,!w~N7!{PHaluop!#3lGalu64!tNN8!sRN9!sRN:!tzI3!#8iH!uv%!#4}N;!sRN<!sRN=!sRN>!sRN?!{b~qv0!y%O@!tY~qv05!tYNA!#8VHul!|+I7mul_di!}VOB!sRNC!t|G6awidth00C!#?9;negb!uCE;amo_aligned!#8KI6!s|E9with!#4s%!#N'A!#JR~qv06!#7UwB!#7U'!u_-!xPLDC56Stdlib6ZArith6BinInt1Z3eqb!#<I@;bv_uns!wv&!#D}?2!wBD!#GxNE!#9YHmo!|SJamo_val!tPNF!tPHcsr!tPIAcsr_write_illegal!vnB1!|-J3!#I]<prod!#W#-!#P55!u0F9csr_slice!sRF!sN$_get!#F_D!#Ts$0!~=Kfcsr!tOLse!#SJA5bv_or!w%J!#Cj~qv03!#S%~qv_if!#4D~!#4D&fcsr!vF~qv!#3FOG!sRNH!~HG4ffmt!#]YGf!#[ZC3Sem7nan_box!#Yx~qv_fs!#VSB!v%0I!sRNJ!#5wGfmaop!#RNCFpu5rmod!~nEFpu>!sP$_of_field!#:};4lan!sD=6shiftr!#_'?!#:r<!#6Z$!#P`E7unbox_s!uME6fp_neg!#5:Efp_format!vtE6fflags!vuG6fp_fma!tNE6fwrit!#8\E6accrue!{Ix?!{I,!t\%!#@s;lo!#9-E6c!#9WFFpu;!vo%_bits!|;NK!#H5Gfari!#?5E!ws&add!sOIsub!sOImul!sOI!#KVPL!s{E7fp_sqr!#4ZNM!vqIsgn!#C$H8sgnj_val!#prx!zn'!uXNN!uXG9fminmax!yNI9fp_!sV%!tVNO!w0Icmp!tSI5fp_eq!sNIlt!sNJe!uGNP!uGG7fcvt_ty!#e[B!#>^-1!sQM2!uNE:fp_convert!xHIof_in!sRJto!sRMencode!#US;3fst!#K++6Floats9Spec!s1$:spec_float!y4G<round_scaled!#Vo<andb!#8C;7testbi!uUF8int_wrap!#97<sub!#?+Al!v9=snd!zWNQ!|xImvdir!zVI!t#&R!v$Ffp_clas!#:uNS!#L%x!#Ih%_ind!v/;?!s<2>!tk$!sE+>machine_result!#EW<!snB=access_repor!z}>!smBCinterp_eff_!sx%esI!#y&63a!#tS>!t4B<!t{&value!t,82eq!$,h=4lis!uZ]=memory!uV&!skZ?!v<&d_rang!vC:5False!u?4!sC%4True00K!v|<1K!uvA1K!vX;!s@9!t?%!#ZMJ4!sNJ5!#ZU=N!wj]ov_read_byte!wj[;width!siQ6BvBase@le!s^%_to_wor!#5r;!~=R1K!~=h!y1C2!|I<3nat!#77<!uDR2!snj3!xOZ@!}2$_meets_vvar!snZ8store_ok!#4~Z!#d^$to_mem!z$R=Z_to_!z,'!#8LZ!vo'state!$<+y6ms_eqv!vBZ7ms_reg!~&[8ms_f!sf^9ms_pc_val!sgZ>ms_svc_pending!u|`s!vc_!#UU>!seB6ms!z`O!sd6ro!sdL3Run<syscall_args!#F7<ad!#^==of_natK!#5#?1!sEA2".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Definition regs_eqv (R R' : bvmap 5 word) : Prop := forall r, reg_get R r = reg_get R' r.

Lemma regs_eqv_refl : forall R, regs_eqv R R.
Proof. intros R r. reflexivity. Qed.
Lemma regs_eqv_sym : forall R R', regs_eqv R R' -> regs_eqv R' R.
Proof. intros R R' H r. symmetry. apply H. Qed.

Lemma reg_get_set : forall (R : bvmap 5 word) (k r : reg) v,
  reg_get (bvmap_set k v R) r = if bv_eqb k r then v else reg_get R r.
Proof.
  intros R k r v. destruct (bv_eqb k r) eqn:E.
  - apply bv_eqb_eq in E. subst. apply reg_get_set_same.
  - apply reg_get_set_other. intros ->. rewrite bv_eqb_refl in E. discriminate.
Qed.

Lemma regs_eqv_set : forall R R' (k : reg) v,
  regs_eqv R R' -> regs_eqv (bvmap_set k v R) (bvmap_set k v R').
Proof. intros R R' k v H r. rewrite !reg_get_set. destruct (bv_eqb k r); [reflexivity|apply H]. Qed.

Definition core_eqv (c c' : core) : Prop :=
  regs_eqv (c_regs c) (c_regs c') /\ regs_eqv (c_fregs c) (c_fregs c') /\
  c_pc c = c_pc c' /\ c_fcsr c = c_fcsr c' /\ c_resv c = c_resv c'.

Inductive eff_eqv : eff -> eff -> Prop :=
| EqvDone : forall c c', core_eqv c c' -> eff_eqv (EDone c) (EDone c')
| EqvIllegal : forall c c', eff_eqv (EIllegal c) (EIllegal c')
| EqvDefinedIllegal : forall c c', eff_eqv (EDefinedIllegal c) (EDefinedIllegal c')
| EqvEcall : forall c c', eff_eqv (EEcall c) (EEcall c')
| EqvEbreak : forall c c', eff_eqv (EEbreak c) (EEbreak c')
| EqvFault : forall c c', eff_eqv (EFault c) (EFault c')
| EqvLoad : forall n a k k', (forall v, eff_eqv (k v) (k' v)) -> eff_eqv (ELoad n a k) (ELoad n a k')
| EqvStore : forall n a v k k', eff_eqv k k' -> eff_eqv (EStore n a v k) (EStore n a v k').

Lemma core_eqv_mk : forall R R' F F' pc fc rv, regs_eqv R R' -> regs_eqv F F' ->
  core_eqv (Core R F pc fc rv) (Core R' F' pc fc rv).
Proof. intros. repeat split; assumption. Qed.

Local Ltac core_tac :=
  unfold core_eqv, rset, fset, with_regs, with_fregs, with_pc, with_fcsr, with_resv,
         accrue, fwrite, inval_resv in *; simpl in *.

Lemma core_eqv_rset : forall r v c c', core_eqv c c' -> core_eqv (rset r v c) (rset r v c').
Proof.
  intros r v [R F p f s] [R' F' p' f' s'] H. core_tac. destruct H as (HR & HF & -> & -> & ->).
  destruct (is_x0 r); simpl; repeat split; auto using regs_eqv_set.
Qed.
Lemma core_eqv_fset : forall r v c c', core_eqv c c' -> core_eqv (fset r v c) (fset r v c').
Proof.
  intros r v [R F p f s] [R' F' p' f' s'] H. core_tac. destruct H as (HR & HF & -> & -> & ->).
  repeat split; auto using regs_eqv_set.
Qed.
Lemma core_eqv_with_pc : forall v c c', core_eqv c c' -> core_eqv (with_pc v c) (with_pc v c').
Proof. intros v [R F p f s] [R' F' p' f' s'] H. core_tac. destruct H as (HR & HF & -> & -> & ->). repeat split; auto. Qed.
Lemma core_eqv_with_fcsr : forall v c c', core_eqv c c' -> core_eqv (with_fcsr v c) (with_fcsr v c').
Proof. intros v [R F p f s] [R' F' p' f' s'] H. core_tac. destruct H as (HR & HF & -> & -> & ->). repeat split; auto. Qed.
Lemma core_eqv_with_resv : forall v c c', core_eqv c c' -> core_eqv (with_resv v c) (with_resv v c').
Proof. intros v [R F p f s] [R' F' p' f' s'] H. core_tac. destruct H as (HR & HF & -> & -> & ->). repeat split; auto. Qed.
Lemma core_eqv_accrue : forall fl c c', core_eqv c c' -> core_eqv (accrue fl c) (accrue fl c').
Proof. intros fl [R F p f s] [R' F' p' f' s'] H. core_tac. destruct H as (HR & HF & -> & -> & ->). repeat split; auto. Qed.
Lemma core_eqv_fwrite : forall fmt r v c c', core_eqv c c' -> core_eqv (fwrite fmt r v c) (fwrite fmt r v c').
Proof. intros fmt r v c c' H. destruct fmt; apply core_eqv_fset; exact H. Qed.
Lemma core_eqv_inval_resv : forall a c c', core_eqv c c' -> core_eqv (inval_resv a c) (inval_resv a c').
Proof.
  intros a [R F p f s] [R' F' p' f' s'] H. core_tac. destruct H as (HR & HF & -> & -> & ->).
  destruct s' as [r|]; [destruct (Z.eqb _ _)|]; simpl; repeat split; auto.
Qed.
Lemma core_eqv_if : forall (b : bool) c1 c1' c2 c2',
  core_eqv c1 c1' -> core_eqv c2 c2' -> core_eqv (if b then c1 else c2) (if b then c1' else c2').
Proof. intros [] c1 c1' c2 c2' H1 H2; assumption. Qed.

Local Ltac solve_core HR HF :=
  repeat first [ apply core_eqv_rset | apply core_eqv_fset | apply core_eqv_with_pc
               | apply core_eqv_with_fcsr | apply core_eqv_with_resv | apply core_eqv_accrue
               | apply core_eqv_fwrite | apply core_eqv_inval_resv | apply core_eqv_if
               | match goal with |- core_eqv (match ?X with _ => _ end) _ => destruct X end ];
  apply (core_eqv_mk _ _ _ _ _ _ _ HR HF).

Local Ltac eqv_struct HR HF :=
  repeat first
    [ apply EqvDone; solve_core HR HF
    | apply EqvIllegal | apply EqvDefinedIllegal | apply EqvEcall | apply EqvEbreak | apply EqvFault
    | apply EqvLoad; intros ?
    | apply EqvStore
    | match goal with |- eff_eqv (match ?X with _ => _ end) _ => destruct X end
    | match goal with |- eff_eqv (match ?X with _ => _ end _) _ => destruct X end ].

Local Ltac unfold_exec :=
  cbv beta iota zeta delta [exec rget fget fread c_regs c_fregs c_pc c_fcsr c_resv
                            with_pc load_val store_val exec_csr resolve_rm frm_of].

Lemma exec_eqv_core : forall R R' F F' pc fc rv sz i,
  regs_eqv R R' -> regs_eqv F F' ->
  eff_eqv (exec sz i (Core R F pc fc rv)) (exec sz i (Core R' F' pc fc rv)).
Proof.
  ltac2:(KReplay.run1z (kr_t_RegsEquiv ()) [] "#+F#p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q!s%,=Q!sw&!sO$?O1S1@g003LS1AQ1=O1Q1=g003nS1Bg004ZS1Cf8f7O2Q1Cf7f6O2Q!s@$68S1Dg007WS1Ef4f0g008>S1Ff;f9f7f6f5O5O3Q!sC%Q1Ff:f8!s>,O2f2!tY$5O1S1GQ!u]0!uv$H!uV%IO1S1Jg008gS1Kg00:FS1Lf1g00:mS1MQ1?Q1<g00;X!s1$I!sn-1!vD+N!s,%O!tu$<@S1PQ1Og00<fS1QO2O5O3S1RQ1Ff>f<g00=DS1SQ1<f:f7O3S1Tf9f8O5S1UO3Q1Lf1Q!sT%=f;Q!sC,VO3g00=iS1W!sH&UQ1Vg00?LS1Xf>f=f<!sW+f5f4O9S1Y!vE%DQ1Ef7g00@mf1f0O2S1Z!t^&f:!t/'[!vo%7Q!sB%=f;!sB,\O3O2ei203immpB0120i212rd!s2$1!s{%Q1GQ1JQ1K!u;&!uZ%Q1RO3S1]Q!uU-]Q1VO3Q!u@%]!u@%Q!t{4AY!t{'^Q!tl-^Q!t]&!tV%!tP4!x[%1Q!xS'_O1!tb,T!um&!tl,MQ1_Q1<f0O3O3S1`!ui'a!t|+T!wS+!sC+b!u4+TQ1aQ1bQ!wI/`!wI,!uI2BE!uI'c!uI/c!uIB!uL%OO1S1dg00C1S1e!|Z%COS1ff?f1O2S1g!}9$Dg00D9S1hQ1Lf3!u_&=f:O3S1iQ1FfAf?g00DaS1jQ1!v$&g00EFS1k!s|%EfS1lf2O1g00FNS1mf0n010!s#$20000S1n!vX$OQ1<f1O3S1oO3S1pg00G3S1q!sx%GXS1rO2S1sO3f<f;!}R$1Q!th+!t\$@f>Q!tW-Q!tR$Q!tM%Q1mQ1ff@f2O2S1t!tR3uQ1oO3Q!t,1O2i221b!vb$2!xg&2!u|&<f9O3S1v!tF@1!tF&g!t=3w!ui,0O3S1x!tJ&S1yf;f:O5S1z!yK%2Q!t2%?f=Q!sC,{!yK%!sC%zQ1{Q1Xf@f?f>!sM+f7f6!yK'ff@!xE%|f7f1O1O6!y_&9g00H=f2!y7$3S1}!uE&f<!t8'~!yp%9Q!sB%?!zW%!sB$20!z#-i233rs1!s3$3!z4&!s}&g00Hi!z;-!|a%!#5A$2!vA$e!vN$ffA!wd$22!z;%!xL$FfCfAQ!yd'I[S23f4!w$,!xs$!yj524!xk7C!t,%5!sS36O!{B'?Q1MQ21!zI&O3S27!s@'f<O3S28!sb1f>f=O5!zG&FfBf@!tF&!tt7Q1ffBf3O2!tN39!t{7B!t{%:!sS3;O3Q27Q!tX;S2<O2!zp'!vv,1O2S2=!vv9!t{%29Q1n!t&AQ!t&/K!ug43!u=42!ua4>!|'42=!sJ3?!wU+>!wU,0O3!s=,f;O3S2@!s_3Af=f<O5!#4G%Q!s6,XfBfAf@!s:+f9f8O9!|$%B!v:%Bf9!|$&2:f9f2!|3-;g00JJf3!{6&4S2C!ur&!#7N$O5S2D!|5%;Q!sB%A!}A%!sB%E!|5043rs!vc%4!|;%i251c!s1$5!t2,g00K6S2F!vM$!|H%d!x>,C!u&%G!x>&2Fg00KbS2Hf5g00LJS2!#?E$8O1S2JQ1pQ16Q2JO1S2K!#62%!z\&f5!w%$J!#48&2Lg00M2S2!s;0Ni263sgnn01126!w7,OQ1FfFfD!w^&Bf?O3S2PfAf@O5S2QO3O1i271v!uU$7S2RO3Q!tj&9O1S2S!tj'SO1S2T!tj8S!tU+UQ2!s60V!t^3WQ!tB%!t='X!t=&?!t5$@!t,71?!su+YQ2!s60Z!t,3[!t,2\!t,&<!t,$=!t,'f0!sN2]O3i282sz!sw$8000401!s$%Q2FQ2Hf5Q2I!w7$!#:V:D!~l%^!{Y1Q1oO3S2_Q!xE-!w[%EfCQ!wO,`!t\,O3S2a!t<$SQ2_Q!w:-2WQ!sO3b!v\&2_!v\/2[!sO4c!u~&2_!u~2!sN2d!ux5!#3X'2F!{2%Q2Hf0!v-&2_Q!yJ'!t~&!xA,2_Q!wH-2_Q2]O3!w$<0Q2aQ2bQ2cQ!tT9f4g00M]S2e!wO6!#4Z&G!#3y2fQ1xO3S2g!wI,!#5]%f4Q2LQ2N!y[3h!we'!|B%Af>O3S2if@f?O5S2jO3S2k!vR'!s|/!s`%DfBQ!sT,lO3S2m!sT0KQ2kQ2mQ1W!sZ%2jQ2lQ1XfEfDfC!sd+f<f;O9S2nO5O!#=F$7O5Q2e!w-$g!y-,!uD-UQ!}$5oQ!u$%p!tR,!s`,2oQ!tp%q!sD0KQ2pQ2q!tp&o!tp&!tX51?Q2g!z7,!tX-YQ!}S5r!tX&s!t:+!s`-2r!tX&t!sD0KQ2sQ2t!tX&r!tX=<!tX$!{@'3f0!t;&u!su,!sC0!t:$v!sC0KQ2uQ2v!t:$!sf$!t95i291m!uN$901!{$-!~^$1O2S2wf;!#CF/=g00O<f4!#9/'5S2x!y=&!#D>$O5S2y!#:;$=Q!sB%C!#;R$!sB%z!#JK2!#CC%i2:6signe!#NV$:i2;3sz!sI%;!t?/!}n$!#:@0!#CG'!}1%4g00OhS2{!|g,24!#4i%|g00PPS2}!#I]$Q9S2~!~W$6O4Q1hg00QWS30Q2|!#@A&28!#?u$S31O2O1S32O4Q2{!zv$|Q!so$Q2~!s5$6O4Q!sE'1?Q!t;$RDS33Q26O1!sA,<!s`$6!s7$!#3G;!t3%!u7+9!u7%34!tA-JQ2;O4S35Q1hQ30Q34!#AZ&!u',6!u'%7O4S38!u-&!sk0S!sk&9Q!sK%:!u4&34Q33Q2;O1S3;!sB&<!u5&34Q2!s:'=!u85S3>!#DB1!#D9'!uR1!uD21n!wK$!uA&!w6'?!w6+!u-2!sU$!sE'!u$+1nO1S3@!s?,!t}$1n!s7$!w46!tz-!#8`1!tq'35Q!tS139!tE3;!t=22;!t=;!t+'38Q3:Q3<Q!v_7O2f3g00RlS3A!xr->!#8K$3B!xr1?!vT,B!xo+@!#D<%3CO2S3DO1S3E!sL0Af?!sL-FO2S3GO1S3HQ1KQ3DQ3Gg00TKS3IQ3BQ3CQ3F!#FW/@!#FW+S3JO4O3S3KO6Q3A!vD$B!yy1?O4Q3EQ3HQ!sK'1?!s~$3Q2?O1S3L!sE3<!sj$?!s=-!#4X5!#GmBV!#3?+4S3MQ!#G^+3MQ!#GO/!s+$4!#4@,;!#GC/V`S3N!#3~3!#LO-L!wy$WLS3Of!z-$1oO3Q31!#V6/!sB$2;!sB&6!#UK$!|8'!#UF%3Of3Q2?!xZ&PQ3C!#TH&3PQ3F!#T8&!s@$Q3FQ3JO5O3!v%/!uv,X!uv0Q!uv/Q!uv6!#72'<2op!s2$<!sf,Q!uw,!#S[$NO1S3R!#SV'!v+3Q!v#'2MQ3R!#RA%S3S!v4=!sB%!v4A!ss+!#^3$3T!v>/T!v>/T!v>G`!v>/U!v>/U!v>'i2=5shamt!t`$=!vG/!vA>G!v4Df!y5>!#D62B!#D613V!vH+S3W!#T/60O2S3X!tJ7!t-5!#Wu33Y!tj,!t,/!z`3!sm'0!tu%3X!sn3ZO3S3[!wi/[!wi/[!wi11ffB!u/%\f9f0!~5%!w}7YL!w}/]!w}/]!{=04!wt@!#RG2g!vM2!#jd,Z8S3^g00Z`S3_Q3@!#_6&?!{;%`!#V+$!#6T$1i!#`a$S3a!xL0!su'Q3^Q3_Q33Q1uO1Q!sc,@f>!sc-b!{n8!sk6wO1!t],!{}$O3S3c!sx+v!#^~%3d!wL+!sC$?f=!sC-e!w\+cQ3dQ3e!#`q/v!#`q+S3f!wt%!#`k6[L!#`k'3gQ!#`\+3gQ!#`M/!w^/!sX'!|LG!uu-f4Q3@Q2MQ15!wN+h!vi$!|d2!sZ2;Q!sM'6!w$Cf3Q3L!t1,!vz+i!{8/i!{8/i!#3{E\8!z|/j!z|/j!z|0!#3rc!vL433Q2fO1S3k!vGI3Q3VO1S3l!vO-S3m!#3w1!#3n3!so8YO1S3n!tF/!so/!wC;33Q3ZO1S3o!wA%p!wA/p!wA/p!wA1!#3JB\d!wL/q!wL/q!#3JN!#;R$7O1O1S3rQ!s%%!w\&K!#SH&!#T&$@f=O3S3s!#Lz%3t!#K&&!s9,uQ1X!#S>$!s=+!}W$9S3vO!#qE&=g00]P!#ND/3wQ!#N5+3wQ!#M~-!#=l'>4suc!#a1$>i2?4pr!#N+%?i2@2f!#ut$@!#N'/!#5y+K!~t&3f!tV+9g00^<!~O,x!~O/x!~OEg00^hQ!#{I$!vA&6f!xT$yf5f4O5S3zQ1Ff9f7Q!s9,{O2!tN&3g00`GS3|!sj&f6!sJ'}!tU%3Q!sB%!#|g%!sB%~!td$g00a3Q3zQ!sv2bRS40Q!sg,40Q!sX,c>S41!}+Cg00cjS42Q1<!#>$'4!|y3!sE'2;Q3VO4!|i'43!|iC!s_/Y!s~,!s_/!|Y&!sP%3Q2?Q3ZO4S44!|I-44!|I-!s@$!|INdT!|I-45!|I-45!|IN!viE!~m,42Q1?!#4r%kO4!#4j=!sP+;Q3l!sP%!vz&6!#4eK!sj/n!t</!sj/!#4`2!s[%!#4c$oO4O3S47!w8/7!w8/7!w8Qe@!w8/8!w8/8!w8Mg00elS4!#r]$k!w@01ffCf0O2S4:!v3'kQ2Hg00fYS4;g00g7S4<f5Q3YO!#|L$geS4=Q!#b;$!#O{$O5S4>O1Q49!#h2'1?Q3Y!#^X$g00hMS4?g00i9S4@!t6$!#hH0f1!#Do14AO2S4B!we%2YQ2QO3S4CO2!#fc+!#ef%3Y!sp$hQ4?Q!sW&!#j6%S4D!sV/i2A2w!#eh$A!t6$10!tD11!uq%Q4;Q!ug$!#H[3w!ts3EO2O1Q!v'%D!#S$&O5S4F!v'44E!#a]%4?Q!uy8Q1ffEf2O2S4!#f{24HO2S4I!v',`O3S4JO2S4K!#lk'4L!v1+4E!v1-I!v1+!s\$MO2S4N!s\,O!#iA%!v1:!{\+!v3%4!#Iq34!#y-1!v0$!y}&!yb&f0!vA&!vC+O5S4P!vA+6!vA'H!vA<!#zv+Ff3O2S4Q!tD3S4RQ!#mK$YQ1FfGfE!#9O%Cf@O3S4SfBfAO5S4TO3!y+/S4U!vT'H!vT-!ss%f0Q!sV5V!yYE!uh+E!#=g$!uh%W!uhA!u60FfDQ!u&,X!tR3Y!u&A!sV4Z!xRAf0g00i[S4[Q4>Q4FO2Q49Q1D!t}&0Q4UQ!un3!sB,YQ!t-3O2f!#jw&!{^0IQ4CO2S4\!#i#'4L!#j>%4\Q4Kg00k:S4]!sP%Q4J!#jO%YQ2QQ2`Q1XfF!#mu$!#sz%f=f<O9S4^O5O4!#ji3!{n24DO2S4_!tJ,O!sE$KQ4_Q4NQ!tE&DQ4M!#jZ'!tD$!t+3i2B1a!ug$B01!vo+122!s4$001pB2122!#jl$0O2f;!#80%!#CK+lb!#CK/4`!#CK,4`!#CK8C2rl!s2$Ci2D2aq!s2$Di2E1w!s1$E!#CF/!#8;2!#8>,Ef1O2S4a!#8>-!~>&6Q1nO2O1S4b!{$&G!{&'O5S4cO1S4d!sX&1A!}Y%fAg00mNS4eg00mkS4f!#ZD$2S4gQ!s3$!}~3!#8<4hO2O2g00nUS4ii2F1xi2G1rn10112F00021012G00!z4%Q2Hi2H1kpB11!|]%{Q1?Q1nQ33!#7]31ffG!uh%j!tE3kO1O3!#f;%1nQ4k!#5c2!#>`+mQ4?g00o5S4lQ1=O1S4mQ4TO2!#?I$n!~:41nQ1@!tg&4hf0!sq&4Q1r!zN$mQ1FfHfF!#4U%DfAO3S4ofCfBO5S4pO2S4q!t'%rO4!~%'!~V&1nQ1=!u/&!t'$!sJ/!u91i2I2ok!s:$I!#4b>!xp,!#:64F!#:6$s!v^3t!yB%u!#8-,!yB+vO1!y?4Q4eQ!y';!wn%3O2S4!#<V3xO2O2Q4i!x~/1!x~$S4y!y%+!x|24t!x|:F!x|%z!t43{!x|-4tQ4{!x|AQ4mQ4X!xo%!#8$4t!xl-x!xl:GfEQ!x`,|O2S4}!x`%~!x`44t!x`-xf0Q!sJ/!#8+3!xZ<S50!#ak4E!$BS$!~l/uQ!~F+!w$An!vQ/3Y!vQ4!|$6!v:4!{G6!ue5r!ueWQ!ue-!#C]:4a!#@PLH!{J'O5S51!{H5B!{H94!z:+Hf4O2S5!$9e253!{H=54!wF37!v[+!{H0!}f,Gf2!$=S355O1S56!wu,xQ55!vj3S57!zh,mQ4qO3S58O1S59!x5+7!x5'x!x5,53!{I+5!{I0IfG!#57%EfBO3S5:fDfCO5S5;O2S5<O3S5=O1S5>!xM'S5?!xt,x!xt,!t1$!sM/@!xwP!x61G!$,{&O5S5A!x6+54Q!uw2}O3S5BO1S5C!uwYHfFQ!uk,DO2S5EO3S5FO1S5G!uD,H!uk>!sM-I!ukOO2f0Q4[Q4cQ4vO2Q4y!{>6!yq18!uF+!yq0!#7I+Hf3O2S5J!yt3KO1O3S5L!u/+Q5KO3S5M!yw3N!vE,mQ5<O3O1S5O!v{+8!v{&53!v{,!tU+5!tU+If5!{H5P!wJ+6!wJ0JfH!zC&FfCO3S5QfEfDO5S5R!#=V%5S!#3d+S5T!wP&53!wP-Pf0Q!sM1U!wP?!w#+!ug2E!t>%V!ug@!u@<IfGQ!u4,W!u4'X!te/Y!u4<!sM0Z!u4?!yP%!#Iy+!y7,0Q5LQ!xD5[Q!x2$5[Q5VO1O2f7!#~%%4xQ56Q59Q5CQ1KQ58Q5BQ1W!#3f&Q4}Q4]Q4mQ4pQ4|Q1XfHfGfF!#;`'f?f>O9O4O5O3S5\!#~b'4xQ55!s~&5\!#~b%!#H^'Q!#L,05TQ!wt3!sB,YQ5!#L,47!#L,&xQ5?Q5HQ1@!uG&!#46%Q5G!uF$=Q5FQ1W!~T%5<Q5E!uF&5;Q5DQ1XfI!uH%!~d&f@f?O9S5]!uI'^O6!w[&!#K}'xQ5@Q5IQ1=!uc&!tB-!sV/!uj1!s4$2!s4'!#KJ$!s:-!#K^/Ff0O2f=!#K^%4zf=!#\h/?g00oWf5!#Jp,6S5_Q4P!#Kk$?Q5_Q4W!#\l>C!s+$D!s+$E!sp1g010CQ!#Kg:4j!#?p0!#KO&I!#7[&O5S5`O1S5aQ!#H@>g010oS5bQ1?f8f0!#;p9J!#;p6cO1!$0$$!#T?&30Q4hQ5RO2S5dO3O1O4i2J3ol!#jd$J!#Hf9Q5bQ1<!tL$5c!sx,f0Q!sl'!se'!}B4!#7l,Q!#HmCH!u;7eO2O1S5f!#@H,!v]+g!#Br35e!#6m5!#8D+I!$Ud55!uV%!v|?I!tg7iO1O4S5j!w#25hQ5WO2S5kO3S5lO1S5m!v?'S5n!w%+5e!#5,,!w%0iO4S5o!w+/!sq$pO1S5q!sq,r!w5AS5s!#GH4G!#GH35fQ!z?4!vc/!v<34A!yk65!yk'tO3S5uO1S5v!y',!ugC4A!yj1!sk$wO1S5x!ypJ!ua-!#GD&4k!#F~>J!y^'O5!#AE35h!yY6!#Fx+Jf4!xz5y!vC&9!yY2!z8,J!z87z!yY%{!#<H'!vm&yQ1FfKfI!#>+%GfDO3S5|fFfEO5S5}O2S5~!}01S60!w-'h!w--!tg%<!tg$5zO4S6!#Od&5f0Q!sk52!}xE!vc+I!#;#$!vcD5yQ!uY:JfHQ!uM+63O2S64!t`35!uM9!u>0!s\56!u>?!#D~&5`Q5g!#aZ360Q!u}3!sB,5Q!t%3O2f6!#<S%!|F3jQ!{m,Q5n!#<j,!sC&Q5mQ1KQ5uQ5l!#?3$2YQ5tQ5kQ3I!|d%Q5WQ1XfJ!#<m$!#Ak%fAf@O9S67O4S68O5O3!#<k3!||3oQ!|\,Q5rQ!#=&+!sC&Q5q!tZ$wQ5p!tZ$!}A$Q5kQ!t03!#=E;!#=1/Hf0O2f?!#ai&ffHf1!s7$!#=7-Ag011Y!#zy$!#<G'7S69Q51!#=9$AQ69Q5A!#=9K!s+$<!sx3g012ES6:!#~M,!#wV1kQ2Hg0131S6;Q6:Q1kf4g013eS6<Q4;!#8^%O1S6=Q6!$F0$<0003!ym%f1O2S6>g014ES6?Q!$O[%?!$KK%6@O1Q1Ag014mS6Ag015MS6BQ6BO2S6C!tI%5kS6Df1O1Q6AQ!sC$!z2%!#Gf%g016WS6EfA!$$<%6FQ1kg017CS6G!u%&7Q!t|+5!t|%HQ6H!t|3S6Ig017lS6Jg018XS6K!s|%!sl$=f7Q!#Kp1f3!#4h16Lg019DS6MQ1<Q6FQ6LO3!$qI%6FQ1q!s/$LO2!#7_%!tK-O4Q2QO2Q2Qi2K6writes!sJ$K!|`&0O3O1i2L1pi2M2loi2N3lenn200112L00012112M12Ng019hS6NQ3!ub$O!#Vt1L00!#?i76>Q!wj%!$Ta%!wj%P!wj$Q!wU$Q!wP?!uX$kQ6GQ6IQ6JQ!v\C!#]1$5O2S6!#rM1S6RQ!va,R!va6R!va61O4Q2`O2Q2`!vW5!vE7Q6NQ36O1S6S!v@C!#<6'!{l+3!yi,1!yi%TQ6T!{g40O2!#<[46?Q2yO1S6U!vx02!vx:7Q6EfB!{E'V!w''!tU$8!tU,6!tU%WQ6W!{@5X!wX&B!wX-8!wX,6!wX+Ff6O2S6Y!wX3Z!wX'VQ6Z!wX,V!wX'Z!wX9S6[Q4TO2Q4T!w[NtO1S6\!zuI!vn&zO1S6]!vnK!vc+!v6%[Q4XO2Q4X!trNuO1S6^!yOEf0g01:PQ6@Q6PO2S6_!|T'!tz$O1S6`!u,&1D!u6+f0!u188Q6EfC!xy'a!xy09!xy,!$9l$6bQ6b!xy5c!xy&C!xy-!$xH,7!xy+Gf7O2S6d!xy3e!xy'aQ6e!xy,a!xy'e!xy;fQ4pO2Q4p!w,M2jO1S6g!w,5!vHF!v=+!uh%fQ4|O2Q4|!tLNlO1S6h!tL5O2f0Q6C!tH,1D!tT89Q6EfD!wv'i!wv0:!wv,8!wv%jQ6j!wv5k!wv&D!wv-:!wv,8!#P6,8O2S6l!wv3m!wv'iQ6m!wv,i!wv'm!wv;nQ5;O2Q5;!vPK!ux9!um+!u@%nQ5DO2Q5D!s|I!w1%!w'%KQ1Lf:Q6EfE!vr'o!vr0;!vr,9!vr%pQ6p!vr5q!vr&E!vr-!$R],9!#RA,9!#Kf36r!vo'oQ6r!vo,o!vo'r!vo;s!#Ov$6tQ5R!ut1S6u!$8_$:Q!uI,!tt%s!#S?$6vQ5W!s[3w!$9/$!s[$6uQ6wg01;oS6x!sc$tQ6v!#GR$g01=PS6y!st$RQ5WQ67O4Q67O7O5O3i2O2!$jr%Oi2P1z!s1$P!w&$2!w[+1!w[%P12P!sF$Lf0O1g01?8S6zQ3tQ3uO2S6{i2Q1o!|B%Q01!|B+pB212Q!u8$!#G>2!$:z61@W!$:z,6|!$:z,6|!$Yz+R3csr!t]$R!#G$3!$?;-!#Fc-!#=[34eQ4fQ15f1O2Q1QO2O1S6}Q6}!yP3!#=f9U!#9nS!#=S/!tM+6!tM-~Q6~!zw470!#=^7!$Q@%<f6O3S71!#=A+71!#=A471!z]:72!#=AR!#=9M!#=1S!ua%72!#=1R!#=%GQ!#<t+!#<lP!#<a8!x/+7!x/,73Q7!#I\3S74!#<l7!x/+7O3S75!#<O+75!#<O475!x/;6!#<OR!#<G`!uC%76!#<GR!#<?`!#<48!wI+8!wI-7Q77!wI58!#<?7!wI+8O3S79!#;z+79!#;z479!wI;:!#;zp!t{%7:!#;zd!#;o8!vU+9!vU-;Q7;!vU5<!#;z7!vU+9O3S7=!#;`+7=!#;`47=!vU;>!#;`$7?!#;`47@!#;`3!tZ%7>!#;`$7A!#;`47B!#;`,7@Q7BQ6xQ7<Q7?Q7A!#;J&y!sj$!#;V4!#;P$!#;KLQ6{!#;6O!#;'+AC!#;',7C!#;',7C!$O#/Ri2S4u!%Py&S!#;+8g01AoS7D!#Zn;7DQ!$|U$!#p`$!%9C%g01BZS7Ef4g01CAS7F!uK$3tO!%8K+7GO!%8s37!%Vj$!sN1HO3i2T3fmt!uq$T!wY&1!tJ3!$zY$!$uI$S7I!tX%!sy$Q!tN'uO!%6s-7J!tN&7I!tN2!sN2K!tG1!#Tj'7D!uy,!#g<$?Q7IQ!uP-7IQ7H!z_&!u/30Q7JQ!t&5f3!#cl%!uG&!$wF%7L!uG,3!uG+1O3S7M!%0]+!sH56O3S7N!sH0KQ7MQ7Ng01CkS7O!su/Q36Q1X!$Jc&!%'d%f:f9O9S7P!%2\57L!vY,3f0!t`&Q!t>,!sC0!t[$R!sC0KQ7QQ7RQ7O!sf&Q36Q!t91i2U1f!vE$U!#}F'!#Cg7EN!{b/S!{b/S!$y{<!s+$!$\W,Q!{U62!{U/!$$k+!%0O+Q33Q22!$=g,2|Q22!xh432O1!sk;!%,+%tO!va$T!sn&34Q1tO3S7U!sq37O1S7V!#t&2g!txA!t3$f0!tw-34f0!tv5?O1Q!t'-!{P-!$'a-7TQ!tf3S7W!sd&W!tq$!{7$!%&d-1gO1!%&a71g!%&a2!x],1|f8f!%&]<1F:!xh/X!xh/X!%&]AT!#5D/FfS7Y!xp-!s%%!%TJ'!%bl$7ZO1S7[!$@_-3O2S7\!wB&1Ag01GRS7]!#h@$H<S7^Q4fQ7Zf1O2S7_g01HmS7`g01IKS7aQ4fQ1?fDO2g01IkS7b!%ds$7cO2Q7b!tJ$!tM'O1S7dO2O2S7e!#>+-Q7YQ6Cf8g01JIS7f!s?&7DQ6Bf7!t0%g01JiS7g!vj$2S7h!$>x$!td%i!x8-000S7j!sc1Q7gQ5JO1O2!$?V%5JO2!sZ3kO4Q!tJ,jg01KSS7lg01L<S7mf7O1Q7kO2S7n!sP0lQ!sC'jO2S7oQ!sp2oQ7n!%4V%<!%4V/!ux$g01LhS7p!w6%MSS7qQ7mf9O1f2f1!u=&9!u=,1ffJf6O2S7r!uF-7r!uF3!$nY$hg01N<S7sf;f:f1g01NeS7tf0Q1FfNfL!#y5%JfGO3S7ufIfHO5S7vO2S7wO!x6$xi2V2fl!#>4%F00012012712VS7yi2W2a'i2X2z'!sI0112W12XQ6NQ5;O1S7zi2Y2md!#Fn1Y!#H4$!z-$Q!y+9Q!y#9!v'&Gf5O2S7{!v'/{!xK5|!sc54w!sZ-4w!sZ5}!x50|!xX/}O2S7~!xu:|O2S80Q!sf180Q7~!xu7S8!#Of&!xs$Q!xnEI!xn$82!u5-82!xn:Q!xi'Q!xd'MfKQ!xX+83O2S84O4!#Gc'!xO0!x@<DO1S85!x:5S8!$mX2!$Y3+!xTL|Q7j!wA3o!vj3j!s73o!|r87y!u:87z!zF6!u25G!u2B!x%Pf3O1O2S8!zA%<f!wA$8!w|67x!wRL!u>C!#7c'0O2S89Q7`Q!#7Y'CO2Q!#7L$dO2O2!u[%!#kR$7]!ul/!#R\0!ww&9!}M38!zb0H!zb%:!zb/:!|q48;!sc55!{>/5!{>4S8<!xh0;!}0&8O1Q8<O2S8=!}M5!sC$;O2S8>Q!sf2>Q8=!}M9?!xJ6:!xJ0:!#7=17O2S8@!ui/@!}M7S8A!}P&<f;!}P-OfM!#76%KfHO3S8BfJfIO5O2S8C!}YTRO1S8D!#6m=!xE2!uf2!tr:NfLQ!tf/E!tfTWO1S8F!tf5O2f0Q7]!tV$!#XK>!w[5<O1f4!w[+<!w[0Lf9O2S8G!w[/G!w[9H!ug&>f=!ug-QfO!w[&MfJO3S8IfLfK!us%J!usQ!u=<!tI:PfNQ!t=/K!t=O!#XF,!vD%=O1f5!vD+=!vD0Mf:O2S8L!vD/L!#9H7!u,'O2S8M!u;,!wl+!uG$!#Z\$7sfAf@!uF-TfR!vi&PfMO3S8NfOfNO5O2!uO;!s{FSfQQ!soE!v+'7pQ1KQ7sfBfA!sk-UfS!th&QfNO3S8OfPfOO5S8PO2S8QO4!sZ5TfRQ!sN,RO2S8SO4g01ONS8T!sS&8QQ8SQ6yQ1P!#FB$Q3S8U!wB%g01QPS8VQ8RO1O2g01R9S8Wf0O1O2O2Q8PQ8RQ1XfUfTfS!t<+!x~$9O4O6!#Pv%Ui2Z2z!#Os$Z!#ZA;UpB212L!sL$!#ZmE!sR+G!#Zs$z!$Nd$O2S8X!#Z~1G!#Z~&Q4sf>!#LO%4zf>!#Le%4Qf>f3!$791Rg!$7938Y!$79,8Y!$79&i2[2r!#[1$[i2\3rs!um%\!#L~3!#Rn%!s+$!$7F6SSS8Z!#M8/!#Lx'25!#>$3^Q7_!#;v/B!#;v0S8[!}{1ZQ8Mf7g01T@S8\Q7mf6O1f0!}#&6Q7hQ!#Ko38]!sE+!}F+4Q!#En-Q!#;G4^!y}$TiS8_!t4,8]Q!s?&URS8`!s?7V;S8a!s?4!#Ak5!|v%8f7!{U'5!{E$bO4O1S8c!}`9NQ4TO1S8!#IX?!vR9Q!vM7!#4N-Ef4O2S8e!#4N-e!v75f!sc57\!#J7-\!sZ5gO4Q!vf0fQ!s:%`!s:6a!s:4!v\HWO2S8h!#5;<NQ4XO1S8i!#Gw6j!#Ek12!#Ek3!vsF8fQ8]!u`6]!u`6]!u`6]!u`8!xy:!xq8!u>-7^Q!#Ea1A!#EaS!ua/8!ua&7!yV-!#P30Ff5O2S8k!#HO$l!yY'kO2S8m!y$3n!si:!zA$o!zA/o!ye5p!w'+!t\%8nQ!s:%`!s:6a!s:4!#E^6q!yh&9f8!yh+}O2S8r!yh@pO1S8s!#D-F!vj&!t6663O2S8t!t6@|O1S8u!#CV=qQ!#>hE!#QZ4!#<~$IfFO3S8vfHfGO5S8wO2S8x!#>nO!t%1LfJQ!su,yO2S8z!#>tK!#G2%w!#>N$!s4%84O4Q8T!sB+Q84!#>/'Q!#>&&Q8VQ83!yR$!#=x,7vQ83Q1XfNfMfL!#TF'fEfD!#=x0!#=FAU!#=F64TQ4XO2!#=C;2wf<!#bw&^f<!#bw/?g01Vd!$c\18{!$c\,8{!$c\/[!#<{A!sp0!#<q+!#bh+g!#<nD>!#<n2|!x]/g01WPS8}Q7mf5!~g-5!#<f6O3!y2&7f6!y2'2Q!#E^>O!#:t?!tX0Q!tS7!#3Q-A!#UQ$~!#3Q-~!#3Q2!tq8`!tq?S!}:7!#6q;=!#6qZ}!#=A@Bf4O2S90!uS-90!uS5S9!#;o54TO2S9!uY>\!#4}L!t-8XO2S93!t-=^!#4u<91!#4uF:f9!#7J';O2S94!#4YO!se/DO2S95!#4IK!#5<$8b!#4I$!s4&h!#4I$!sB'Q8h!#4I85W!#4I2!#~H+!#44`31Q36!#44=!#p,,!#oz+X!#oz-96!#oz,96!#oz/[!#3w4!#oz/Xf!#Ie/!$Z02h!{$$Gf4!#yo&g01YSS97Q1?f5Q7g!u<$7gQ2GO1S98O4O1Q2jO3!sV%97Q1<f5f0Q2GO4!s?$!{M21!t26Q!t,,Q2:O1S99!s1$BO1S9:O4O1S9;!&,E$9<!t70Q2:Q2BO4S9=!sF&>!t>3S9?!#D]1!%T0-!tX;!tP$!xi$!uW8Q2:f0!uW;!t?/K!t0&!se$2!t0,4!uW$=O1S9@Q7gQ3XO1S9A!ub%BQ3t!t?%2!t?&4Q2=Q3XO4S9C!sC$!tC1!t319BQ3u!sf+C!s3$!sV4g01Z>S9D!sa&0!uU&;!ub/=!uV6!sV+9<Q!w342f3Q7O!tQ&tQ3uQ3vO5!s9&C!s9-!s^$!#x`'!%W1$:f!%W1':!{f0=g01[\!%F2/9E!%F2,9E!%F2/!#<a<!sh-g01\HS9F!{s?!#<90]8S9GQ7mf4O1Q9FQ1kf5Q4iQ6<!#Ex'!#Fo$9H!#8T%4!#8T'!#3J$S9IQ4g!#GE19J!sT298!#8t'2!#_}3S9K!$qm$7sf6f5f1Q!#8j$S9L!#6PBQ!u4-!tp399!tB,!#ha49M!sU3:!sU,B!sU5N!tq3!#9U;S9O!}R;!u0<9MQ9JO4Q!uh:!sx-!s]%3!wu+4!wu7!uQ&3!uQ'@!uQ,=!uQ5P!sU3A!sU+3X!sU5QO4!#;iF!#@^,4pO2S9R!#;iO!se/|O2S9S!#;iK!#>H$94!#;i$!s4&5!#;i$!sB'Q95!#;i9D!#;i3;Q5DQ5]O4S9T!#;lR!~bD]d!~b1U!~b/U!~bX^PS9V!~bB1k!zE'V!s5+O2S9Wf5g01_=S9X!z]+JQ9KO3g01_eS9Y!s=5`MS9Z!s=2!zN+3!#X|+!%7X$kQ1=f1Q1rQ!&A#%7!yq,[Q9!%6~$9\!y?;!u//9Wf5Q!tw-MQ9NO3Q!tr-!s8'Z!s82!tm<9[Q93!$DR,!~82]!~8>!thBJ!th4J!th4J!th6!v%:!tY-!t>%4!t>&!~y$PQ9Q!t>+!s80Z!s82!t>5W!uC,!uO1f!$H;&6!vE$R!vE;!sZ>S!sZ;!}{$!tC&K!$R5$9[Q94!$FF$!s3%5!$Ev$!s@&Q95Q9T!$<4'!}F%2!}F92!}FMa5!}F1^!}F/^!}FXaaS9_Q9_!#h[3G!#RkD@!#Rk19`!sT$D!y~$_!s2%O1f6Q4l!s0$!s-=@!#AV$bOO2S9a!s6+c:O2S9bi2]1!$ET$]00060!s#-S9c!tB-c!#?$1ceS9dQ7m!#Gi$mf1O1f2!#9G%0Q8lQ!#__2!#<6'3f8!#L8%O1S9e!y`81A!yc&6BO2S9f!um,9fO1S9gf6Q4@Q9fQ7f!sM%Q6<Q7b!&y3$9hO4O2S9i!sJ34iQ!sB'j!sf:;O1S9k!sJ%l!sf7!sB&mQ4l!t[&nQ9n!va;o!u>+!#Qy3g01dRS9p!}O&f4f1f0!#<n%!$my1f!&i61O2!$1s'5!#^<3!#_?$HfEO3S9qfGfFO5S9rO2S9s!w:%t!w:7i2^4bits!|R+0!|R%612^!#fq4L00i2_2sf!s>2_01!zg85!zgD9aQ9b!ve;u!xi%!s{&9gf7Q9iQ9jQ9lQ9mQ!wI@v!wI@e>S9w!wI1!#AL0!$-n&7O2S9x!#XE-x!#XE35!#5K%!$n2&4ef2Q9hO!%{%,1PQ1?f1O2O3S9!#?o$!$@3$9!%_+29{Q9s!#;\$|!ww01!ww%!woLQ6NQ2QO1S9}!wt40i2`2d!x43`01!$^/4!#^Q/!#4>/!#3-;Q!#3%=!v|+6!#uf-6!#uf3!#3>2!#pv<!y9,!}+>Q!}#H!$<5$7!tZ$!wZ-O2O5S9~!}18KfIQ!|}+:0O2S:1!ty;!x%9i!x%5!|l@!{{/!{K>Q!{FD6d!wH/d!{=>9{Q:1!#=b31!uLR!zO$`O1S:2!zO5!zI7h!zI5S:!&1^2!#[>+!zcm87Q!$<q2O4Q!#:S<!z>G~Q!#7#8!~-L!y'~!y',f5!y&,!%[h%!y%1!#4Cb!#4;6!#45J!xj-!#ip4?!#ipM!#:I67!#:I_:4!s{,:4!#5cTY!}A/Y!#5c4S:!#>8&3f9f1Q!#xt=!xwJ!#5f@!%%j+Jf8!#5f7:6!#5f';f1Q!#wd<!y29s!{GRcQ!#>I18!#>IK:7!#5|_lO1O2S:8!wd'lO2S:9!|#3S::!#6,%;Q9{Q8x!#6,P!v,6!|N5!|99!|`4!#pM1!zV/!zb;!yt3t!ytb!y33z!y3Qu!y3]!x[@!wj2z!wjQ!td6!#;-4!wj9!#;83!#t1,!w]'!#4Z%D!#4Z&D!#4Z<9!#4Z`;!#4N@4!#4N':8Q!{P44S:<!yC+!~XA!}i39!}iM=!#4iG6!#4i6:!#4i'Lf:!#4i8>!z\+=f1Q!$M\$S:?!z_MD!z_R!x%,8!x%a@!vr3:!vrMA!#5]G6!#L{;Jf:O2S:B!#5f$C!w>&:BO2S:D!#5f4E!|z&=!|z$C!|zQ!w#6!$W|4!|z9!|J7!{Y2!{$3z!{$E!zP@!yg3E!yg%F!ygMF!ygQ!xv/!xF@!wL2E!wLQ!td6Q!$`n3!wL8!#53$DQ:;!#53?!#46;!zH$!#46+CQ!yx44S:GQ!}j9!|23;!|2MH!#3~C5O1f8!#3~6<!#3~'Nf<!#3~8I!y=&7f?f1Q!$V#$S:J!y=L6NQ9rO1!yBP!y#3GQ!zV9!yg-!u{?!u:3K!u:%K!u:O:0!u:I!y[+G!#t0@!v`9!sK3!tq8!#sT5!$VE-RfP!#_?%NfKO3S:LfMfLO5S:MO2S:NO4S:O!s]5QfOQ!sQ,PO2S:QO4S:R!#tB$@f1Q:NQ:Q!#tB8:P!#6`$S!#tE-:MQ:PQ1XfRfQfP!t-+fIfHO9S:T!$1H$i2a2f!#hk$a!s+$!#t`Ci2b2f!$y;$b!}3$:AQ9g!x{&!}c%!y+$!xu%!|$@6O1f9!|$7=!|$+Of=!|$9UQ1hQ:O!#DSM6NQ8wO1S:V!#4S5!u+H!tC&R!tCRyO1S:W!tC5!ya$9f!t?,!#p]'!vQ=7O1f:!vQ7>!vQ+Pf>!vQ9X!}?&9!$\n/SfQ!zp&OfLO3S:YfNfMO5O2S:Z!#HTO!vW>!tI9RfPQ!t=/[!t=O!#rp&!%<?$!|`%g01ejQ!$ko$g01fVg01g3S:\Q7pg01g[!sB&f;Q4i!$l'+!sl$g01hJf1g01hhg01iI!w&5?!w&+Qf?!w&62S:]g01j4S:^f0Q7b!%$>$2!}F%^Q!sD%Q!s?'f!sZ$Q:]!so1Q1QO4O4S:_O3O2S:`Q7tg01k1Q!u>$Q:_O3S:aQ!#3X$!$=?%8f@Q!sP$Q:aQ!#3G$c!$$`&!s@$:bQ:c!#3E/:SQ8WQ:a!#36/!~v'!~j%!#v2A!%<]/zQ9rQ!#cV$!#Q=%!%<h5!s>1U!%<l%Q!#wH$!#3T$!#LKC!#9jE!#Es+7!#Es;Kf;O2S:!$[R-:!$[R3O5S:f!#AG%>Q9{!zy+PfN!|D&LfIO3S:gfKfJO5!&8-$!{&01!~}A5}!#:z6!#FO4_00!v#U!u39OfMQ!u#]63!u#9F!u#5!#<~'H!#8qUw!#As&9f!$Lp:Mf=O2S:h!x2/h!x27i!u}&@Q9{Q:N!uiP!#8~]!tE1Q!tEQ!#9$dw!#<S&:f!$M}:Nf>O2S:j!v`/j!v`7k!uA&A!uA$Z!yKQ!v@=!s}1[!s}O!#8O,!u`%7O1f;!u`-!$__0Of?O2S:l!u`/l!#h~5!$9qB1LfDQ!#w]'4!#w]$9yQ!#w>3:m!}#+VfT!#34%RfOO3S:nfQfP!}3?!tF:!sz-UfSQ!snE!#F,01LfE!u2,5!u2>o!t6+WfU!u2&SfPO3S:pfRfQO5S:qO2S:r!$0P$EQ!sY-VfTQ!sM,sO2S:t!$0j$!sM$:rQ:t!#FH9sO!$;d1:qQ:sQ1XfWfVfU!t#+fNfM!&E;&!#Eb$!s+$Of!$PdF!#:vN!#:k<!#:S,!$tz3U!#;8G!$R<'2jQ2l!$_J>!$3P+!'TV61kN!$3[/:u!$3[,:u!$3[/!$RI/i2c3sr!',=$ci2d3ds!'A1$d!$3i1l:S:vQ!$>1+!$Oy3:v!$Oy%!$Mj%!'2@13Q2=O1!&}3%!sC%2=!s3$!}6-1!$NR27FQ3n!%Nc%!s8%3Y!s[3000i2e3dir!s;$e!sp&1!$S:$!teD1|O1O3S:w!%Mq$:x!sI&|!s6&y!tn1S:z!tq5lO1S:{!sW&|!tw&V!s6&}!tz1S:~!tv3S;!&`o5?f0O2S;1!w$M!|@$!w#-!%PY%!tM1!u31:{!%P|$;2!u',!s6$!s\2S;4!v{4!u'/K!tk&3!t,&2Q!+#y$!w--;1!w-$;5!'&E'1Q;1!s3$!xp8!t`$1!v}$oO1S;6!s^%!s;$3Z!s^3000!to1!t_9;5!''^%!tL'F!tLA;6!sV%!tD+F!tDE9D!tJ&0!wp1:w!vz&7!yx,!s6$8!tP2!w23!su+:zQ!yS42!uY%!$W8,;7Q!sy4!sB':xQ!{73!+3K$W!v;&!'-f'!s9&1!s9-!s^$!%P^+!tD22Q;!$XB::|Q!{l3!tD$7O!w%&!tD,!s9$!xM$!tD9!s41O!+#e%0O2f8!$BR%!'0l,1!$a>'lg!$a>,;9!$a>,;9!$a>/!$BJ4e!s`,Q!#5U11ff=!}\%!'0V'h!xJ&PQ1<g01mSS;;!#KP%!v,$Bf3Q!$Wv5O2O2Q!'J`/!sj&Q!se5!#@a->f1O2S;<!#@a,;<!#@a3!t'$!'K$61!t302!t3+2!t3,;!%Ao-;:!t&7S;=Q!'K5&1Q;=Q!'J}&!s3%!'?/&!'O[%>!wt$6!wi09g01n>!w,&3S;>!'?B,;>!'?B/!$ey0!sX&i2f1!$qO$f000S21121120!s-33!s-%312041125!s1$41205112812:!sE08!sE+4112<!sB0!s4+=!s404!t02!sM;5112@12?12>!s:%!s^-0101!sT1!sb5E12D12C!s:%6!s731247!sY%!s=3!sp0R!s4,S!s4&T!u40T!uw+!su&!sE+412\12[6!s=5[!sm0[5!sH3!s7Id12c!sj+4112e!sH+3!t-,i2g2HF!xx$gi2h2H!&#S$h!s+$f!s+$8i2i2r!'~`$ii2j2f!#@y$ji2k2p!s2%ki2l2F'!s2$li2m1!sy%mi2n2R!s=%ni2o1!t+%oo").
Qed.

Definition ms_eqv (ms ms' : machine_state) : Prop :=
  regs_eqv (ms_regs ms) (ms_regs ms') /\ regs_eqv (ms_fregs ms) (ms_fregs ms') /\
  ms_pc_val ms = ms_pc_val ms' /\ ms_svc_pending ms = ms_svc_pending ms' /\
  ms_resv ms = ms_resv ms' /\ ms_fcsr ms = ms_fcsr ms' /\
  ms_mem ms = ms_mem ms' /\ ms_rom ms = ms_rom ms'.

Lemma ms_eqv_sym : forall ms ms', ms_eqv ms ms' -> ms_eqv ms' ms.
Proof.
  intros ms ms' (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
  repeat split; auto using regs_eqv_sym; congruence.
Qed.

Definition res_eqv (r r' : machine_result machine_state) : Prop :=
  match r, r' with
  | MachineOk a, MachineOk b => ms_eqv a b
  | MachineFault, MachineFault => True
  | MachineUnmodeled, MachineUnmodeled => True
  | _, _ => False
  end.

Definition ares_eqv (r r' : machine_result (access_report machine_state)) : Prop :=
  match r, r' with
  | MachineOk a, MachineOk b => ms_eqv (access_value _ a) (access_value _ b)
                                /\ accessed_ranges _ a = accessed_ranges _ b
  | MachineFault, MachineFault => True
  | MachineUnmodeled, MachineUnmodeled => True
  | _, _ => False
  end.

Section WithSegs.
Variable segs : list Segment.

Lemma interp_eff_eqv : forall t t', eff_eqv t t' -> forall m,
  match interp_eff_accesses segs t m, interp_eff_accesses segs t' m with
  | MachineOk r, MachineOk r' =>
      core_eqv (fst (access_value _ r)) (fst (access_value _ r'))
      /\ snd (access_value _ r) = snd (access_value _ r')
      /\ accessed_ranges _ r = accessed_ranges _ r'
  | MachineFault, MachineFault => True
  | MachineUnmodeled, MachineUnmodeled => True
  | _, _ => False
  end.
Proof.
  ltac2:(KReplay.run1z (kr_t_RegsEquiv ()) [] "#$F<p%1p%2p%3p'2g00KbS10Q10g0068S11f1f0O2S12g01njQ!sB'2iS13g000\S14g001_S15Q!s%1g002DO1O1O1S16!s/%O1S17O1S18g003LS19Q13Q14Q!sG%S1:O1pB1000S1;g020KS1<g021Sg014mS1=g017CS1>Q1;O2S1?O1S1@p-0g022ZS1Ap,4segsf2f0O3S1BQ1<Q!sG$Q!sB/1O3g023eS1Cg01Z>S1Dg01fVS1EQ!t&$g024@S1FQ1?f1O2S1GO3S1HQ!sF'Q!sA%!v:$IO3S1JO2Q1Cg025DS1K!sh$1k1S1L!sV'!sg$MQ!s7,!s]$NO3Q1Kg025^S1Og026>S1PO1g027CS1Q!tN+RQ!s3%!t@$SO3O2O2S1Tg028JS1UQ1Ui201xi212r'n1011200003111210000!v#71!vC%VQ1Ug028gS1W!so$26result!sn/0122!sn2VQ!tG$Q1W!sO7i231r!tX23!s?%41mpB1124i252t'pB0125i261t!s1$6!vA$>Q1D!z=%!wV%9CS1XQ1Df3f2!w3$Q!w-$f0!u;%Y!s5$OQ!v\&9^S1Z!s3$Q!s-&O3S1[O2f1Q1XQ1YQ1[g02:>S1\!sl$O2Q1\!sg'!sZ+2O4O4!vY6g00D9S1]f3O!vc$!sI6Q!sD&1O3Q1T!vI%!w_JQ1]f2!t#%S1^!w%%!sd2!wU6^!wU@!wP7e!w5$4i271H!s1$7i282c!wW%8i291c!s1$9!wW';g02:XS1_!v1819hS1`!u0'!uN8!sD%!v1X`f1!v1'a!v1Ka!v1[!ux%!us2Q!un;4ES1b!un@b!un]b!un,c!unKc!un~!un,2;4S1d!un@d!un]d!un,e!unKe!un~!un/\S1f!un@f!un]f!un,g!unKg!un~!un,0geS1h!un@h!un]h!un,i!unKi!ungg02<DS1jQ18Q13f1O1Q10pB1120Q13f2!s623O1Q11f2f0O!#AU$1O2i2:1v!sI$:Q13f4O1!ve$!u\4f4!u['!sC9!v[Zf3!vZ,k!vZKk!vZT!#=J$!u]';g02<b!tP'0f5g02=gS1lf6O1O4Q19Q1OQ1:O1S1mO1!s6$m!tN-!s5,O1S1nf!tj&Q1n!uO-7g00PPS1oQ17g00Q9S1pf9g02>jS1q!wC$4S1rO1f3O3S1sg02?jS1tQ1@g02A2S1uQ1?Q1Ig02B9S1vQ1=Q18g02BYS1wO2S1xg01JIS1y!xn$wf9Q1lf:!u9%SO3O3O2S1zg02C8!tz&{g02D@!s3&|i2;6report!vR2;0000g00EFS1}Q1ng02EHS1~!uR+Q1lf8O!x^$|Q1{n0!xN$00!si$S20i2<2bs!s|,21112<01!vc4nf1!v[8Q!vV$Q1pf:Q!vL'O1f4O3Q!vA$Q!v<'Q1vQ1xQ!uz+:Q1lf;!uz121Q1{Q1|!u\7Q!uW$Q!uR,8Q1lf9!uR;!uI7!{XI!uf'!yC86Q!xx+22Q1z!t~>2!tR6S23!|JJ!sO&!|JL101f0Q1mf4Q1rf3O2!uH-s!~-7!x$31!{N$2!x'+!vKH22!uEK2!uET!tz-8Q!tf,n!w]'!t%&f!#4\7:!uT,=Q1qf4!zV&7O3S25!uT@S26!sx79!sx,<Q1qf3!sx&6O3S27!u}K7!u}V!tZ+!zM&f1!|iB=Q1lf>!|i28!|i?!t13!un-;!un,>Q1qf5!un&8O3S29!tXB>Q1lf?!tX2:!tX?!}ZI!tu'25Q!uO?S2;!w_K;!w_Ti2=2H!#:O$=f0Q1@Q26Q29!z`9CQ1D!#U024O2S2<O3Q!#U0%!#P{$!#Tm+2<O3S2=Q!#Tp%!#PG+Q!sd+>Q!#TW'2?!{9?@!y]VAQ1lfB!~u%A!x-+!x'?!u\6!t+'!uh$5O2S2B!t6&2A!u@&!s<$CO3O3S2DO2S2EO3S2F!v5<!sE$G!v59Q!sh%H!v6+!v3=!x$0?!u332BO3Q1HO2S2I!tS7BO3S2JQ1M!tS12CQ1R!{M%K!xd96O2S2LO3S2M!sA3!x5$N!sd%O!tC7!s]$P!s7-N!vT%Q!u~0!x41BQ1lfC!x4%!#[$&!tR$SO3!wP'!s>'!tO$T!xV%O2f0!u567O2S2UO3!s>33O2!u/%V!u/6!sI%8O2O3Q2=!{478O2S2WQ2>!sk%X!sk<9O2S2YO3S2ZQ2JO3S2[!st5!sK$\Q2CO3S2]!wN9:O2S2^O3Q2MO2S2_!w67!sE$PO3S2`!w$>FQ1lfG!w$%a!tP&!t+$b!w$,aQ2S!vv/!uQ7;!v>$!tL,U!xK%c!uV5<O2Q2WO3S2dQ1X!uS6=O2S2e!wl/2Y!vx%f!u^7eO3Q2ZO3S2g!u^>IQ1lfJ!u^%h!tX&!t7$i!u^,hQ2\O3S2jO3S2kO2f5Q1XQ2gQ2kf1g00C1S2l!|<,!#^L,!tE<JQ1lfK!tE%m!#LF$!t:%mQ2bO3O3i2>1lpB012>!#_F-2jO2Q2if0O6O4O4i2?2H3!sM$?i2@2H2!s2$@!#a6$n211!~t$10!~}&00!sF$=i2A2H1!s2$A!sR=!yz&2F!#5U9G!#5K,R!xF%nO2S2o!#6Q$!wY'2G!w\-oO3!#3c1H!#5;&n!||%O2!#Pz$=!s+$1f0O1Q1Uf0Q1U!s?&S2pQ2p!#5U$401!#5U$20000f1O1i2B2m0pB212B!so-3!so%!#A:48!#>J+;Q1qf2!#>J%5O3S2q!#<Y@27!#;`8!sZ>S2r!#:UU?Q1lf@!#?Z/!#>`>s!tQ@!#8s/p!w,,S2tQ1Wf0Q1W!w0+u!w020!w0-!w&/!#?\,q!#?\?!vR?!sZ;S2v!t--s!sR@!uS+2tQ2pQ2u!u4G!yb4101!sJ/2!y\'<!y\%~!#MQ,lf7!#Nn$}!s%$!xI+}!#N-%!#QY6w!sN31!sN7!#KvJw!#D>Jw!#D>Sf0Q1_Q1_i2C1bn0112C01!tl%!v4$Ci2D1o!s`%D01!#Oz$>0!vW%D!|}6g00LJS2xf6f5f4O3!#^P:2xf7f6!sH$!#^TV!t/&3!t/%S2y!vAKy!vAQ!#^X1!y;%7i2E2k!#l|$Ei2F1k!s1$Fi2G1a!s1$Gi2H1n!s1$HQ!#_$1!s%$2Q1!#^F7!vN;f!vEPB!v+J!sO&U!#^&S!#]|$FP!tl'0!|7,4!|7<<!#Ne36g02GPS2zf2f8g02HTS2{!#Xp%g00mkS2|f9f7O2O2O3S2}O3S2~!#Wh@!|s01!ud0}!#[X;6Q2zf3f9Q!tM%:O1Q2|f:f8!tH%O3S30Q!#[/@!tE4!wqI!v;=5Q!uf$31!ufQS3!#X,J3!#X,Tf0f2Q2zf1f7!vI&8!vI%8f6!wk&33!#<u85Q33!{A/31!#fLS4!si$S34!uWK4!{ETQ2~!#ZLJ8Q2zf5f;!v#&<!v#%<f:!yJ,!#ZRA3!#ZR77Q2zf4f:!s~&;!s~%;f9!s~,!#ZXJ37!uwU!t`,<!#@JI<Q1lf=!#X~03!#ZXZ9Q2zf6f<!ut&=!ut%=f;!ut,9!#Y5?!#Z+R35Q!t{?S3:!w3K:!|]Ti2I9IHeff_eq!#p5$I!#C<$36Q3!#Z3,!#XXW@Q1lfAO1O4S3;!#XXa!#XN'3;Q!#XD%3<O2S3=O3S3>!#XD:!sE%?!#XD9!sh%@!#XDJI!#XD-2IQ!#WR$!#Vr$!#VK62AQ!#V,-AQ!#U{/2VQ!#T_$2[Q!#St$!#ST$!#S;?EQ1lfF!vq%AQ!#S1,3A!#S102cQ!#RD$!#Qq$!#QX?HQ1lfI!s{%BQ!#QN,3B!#QN$3CO3S3D!#QN,3Df1Q!#QII2h!#Q5-h!#Q5%pB!#Q023C!#Q0/!sG$?!s+$!#P|C!s+$!#PvD3>!#PvA3;!#Pv&3EO2S3F!#Pv03?!yp-F!#Pv23@!ym'E!#Pv0I!s+$!#Pv5IS3GQ3G!z/%!#Pv4!#J^,!si%!#Pp13!#On@Q3!#Lv,!#Oz9!#g|>S3H!t-@!#35/G!uZ,S3I!#OK0IS3J!u]20!u]:!uS4!#4{:!uS1!#N{,!u'&U!#N{>If0Q3IQ3GQ3J!tdG!wg4!#N{4IQ1_!#L+,1!#L+&!w<-!#Kg,OhS3Kf7!#Ki%4!#Ki:3Kf8!#Kk%4!#KkW!t3+3!t3%S3L!#9BJL!#=OS!#Km-!zn%7!s+$E!s+$F!s+$:!s+$!yC%Hf2!}h$<!sR-5!s+$6o").
Qed.

Lemma ms_reg_eqv : forall ms ms' r, ms_eqv ms ms' -> ms_reg ms r = ms_reg ms' r.
Proof. intros ms ms' r (HR & _). unfold ms_reg. rewrite (HR r). reflexivity. Qed.

Lemma decode_exec_eqv : forall ms ms' w, ms_eqv ms ms' ->
  ares_eqv (decode_exec_accesses segs ms w) (decode_exec_accesses segs ms' w).
Proof.
  intros ms ms' w Heqv. pose proof (ms_reg_eqv ms ms' 17 Heqv) as H17.
  destruct ms as [R F pc svc rv fc m ro], ms' as [R' F' pc' svc' rv' fc' m' ro'].
  destruct Heqv as (HR & HF & Hpc & Hsvc & Hrv & Hfc & Hm & Hro); simpl in *; subst.
  unfold decode_exec_accesses. destruct (is_ecall w).
  - simpl. rewrite H17. repeat split; assumption.
  - destruct (decode_any w) as [[i isz]|]; [| destruct (is_defined_illegal w); exact I]. simpl.
    pose proof (interp_eff_eqv _ _ (exec_eqv_core R R' F F' pc' fc' rv' (Z_to_bv 64 isz) i HR HF) m') as K.
    destruct (interp_eff_accesses segs (exec _ i (Core R F pc' fc' rv')) m') as [[[c m1] rs]| |];
    destruct (interp_eff_accesses segs (exec _ i (Core R' F' pc' fc' rv')) m') as [[[c' m1'] rs']| |];
    simpl in *; try exact K; try contradiction.
    destruct K as ((H1 & H2 & H3 & H4 & H5) & -> & ->). repeat split; simpl; auto.
Qed.

Lemma step_accesses_eqv : forall ms ms', ms_eqv ms ms' ->
  ares_eqv (RiscvSemantics.step_accesses segs ms) (RiscvSemantics.step_accesses segs ms').
Proof.
  intros ms ms' Heqv. pose proof Heqv as (_ & _ & Hpc & _ & _ & _ & Hm & _).
  unfold RiscvSemantics.step_accesses, ms_pc. rewrite <- Hpc, <- Hm.
  destruct (fetch_word segs (ms_pc_val ms)); [apply decode_exec_eqv; exact Heqv|].
  destruct (fetch_word_ov segs (ms_mem ms) (ms_pc_val ms)); [apply decode_exec_eqv; exact Heqv|].
  destruct (fetch_tail_any segs (ms_mem ms) (ms_pc_val ms)); [apply decode_exec_eqv; exact Heqv|].
  (* fetch_failure answers MachineUnmodeled for a pc in the vDSO text first *)
  unfold fetch_failure. repeat match goal with |- context [if ?b then _ else _] => destruct b end; exact I.
Qed.

Lemma mi_account_step_eqv : forall ms ms' mo, ms_eqv ms ms' ->
  match mi_account_step segs ms mo, mi_account_step segs ms' mo with
  | MachineOk (a, mo1), MachineOk (b, mo2) => ms_eqv a b /\ mo1 = mo2
  | MachineFault, MachineFault => True
  | MachineUnmodeled, MachineUnmodeled => True
  | _, _ => False
  end.
Proof.
  intros ms ms' mo Heqv. pose proof (step_accesses_eqv ms ms' Heqv) as H.
  unfold mi_account_step.
  destruct (RiscvSemantics.step_accesses segs ms) as [a| |];
  destruct (RiscvSemantics.step_accesses segs ms') as [b| |]; cbn in H; try exact H; try contradiction.
  destruct H as [Hv <-].
  destruct (materialize_model_accesses mo (accessed_ranges _ a)); [|exact I].
  split; [exact Hv|reflexivity].
Qed.

Lemma syscall_args_eqv : forall ms ms', ms_eqv ms ms' -> syscall_args ms = syscall_args ms'.
Proof. ltac2:(KReplay.run1z (kr_t_RegsEquiv ()) [] "##=Pp%1p'2g02IQS10Q10g02JXf1f0O2g023eS11g004ZS12g02L4S13f2O1Q13f1O1O2Q11Q!sA$M3S14!sA%4!sA+g025DS15g002iS16g000\S17g001_S18Q!s%1g002DS19O1O1O1S1:!s,%;!s6'<g02N3S1=!t6%=!t6$3!tQ$5g003LS1>Q1<O1S1?g02O4S1@!sQ%@!sQ/Q!sD$P:S1A!sD%A!sD16Q17Q!tD%S1Bg02Q9S1C!sQ%C!sQ1<Q1>!sW'!t|$O1pB1000S1Dg02R8S1E!s_%E!s_'5Q!sA$S6S1F!sA%F!sA%O2!s$,!uG$25^!uD&Gg02T4S1Hf3O1Q1Hf2O1O3f0Q12Q13f4!wW%3!wW,Q14f5!wR%4!s<+!t~%=!s?%=!s?$!v0,Q1@!s?%@!s?4A!s?%A!s?1BQ1C!s?%C!s?1DQ1E!s?%E!s?'!s<%F!s<%F!s<%!ue/g00C1S1IQ1<g00COS1JQ13f5O1g00<@S1KQ!yK%:!y?$!y7$S1LO1S1Mg02TmS1Ng01Ik!sE$L!sE%Og02UJS1Pg02UjS1QO1O2O2S1RO2S1S!v'$5Q!vz$B9S1TQ1<f0Q!s-$Q!tN%7O1Q1KQ1MQ1NQ1OQ!sq$VIS1UQ!st$!sv&VO2!s]BQ1UQ!s[+S1W!s`'X!s`IWO1S1Y!s['Z!s[IYO1S1[!s['\!s[I[!uL,]!~`$9!zA'^O3S1_O3S1`O3S1aO3S1bO3O3!s}06O1Q!v~%c!s>5VO2S1d!s>5XO2S1e!s>5ZO2S1f!s>5\O2S1g!s>5]O2S1hQ1^O3!s$,S1iO3i201bpB0120Q!y|$Q!yw+!te&j!x}+!s~'!u7&f0Q!u^'iO3!sj;!u9$k!sj;Q!ul'f0Q1a!tf%!su@!up$l!suDQ!vT'f0Q1`!uh'!t$@!vZ$m!t$MQ!wG'f0Q1_!vu,!t3@!wO$n!t3VQ!xE'f0!x52!t>-g02:>!s}-S!s/'j!s/'k!s/'l!s/'m!s/'n!s~2O2Q1hf!u&$1O6Q1gf!vC$!s2$ff!wQ$!s2$ef!xT$!s2$df!yL$!s2$cf!{W$!s2$!ub%H!zK%Hf5O1O3ei212_H!u0$1i222HR!s2$2!#<R$n20110!s#$12!s/&i231!sW%3i243ms'!s3$4i252ms!s2$5o").
Qed.

Lemma sys_input_eqv : forall ms ms' x8, ms_eqv ms ms' -> sys_input segs ms x8 = sys_input segs ms' x8.
Proof.
  intros ms ms' x8 Heqv. pose proof (syscall_args_eqv ms ms' Heqv) as Ha.
  destruct ms as [R F pc svc rv fc m ro], ms' as [R' F' pc' svc' rv' fc' m' ro'].
  destruct Heqv as (HR & HF & Hpc & Hsvc & Hrv & Hfc & Hm & Hro); simpl in *; subst.
  unfold sys_input. rewrite Ha. reflexivity.
Qed.

Lemma apply_effect_eqv : forall ms ms' eff, ms_eqv ms ms' ->
  ms_eqv (apply_effect ms eff) (apply_effect ms' eff).
Proof.
  intros [R F pc svc rv fc m ro] [R' F' pc' svc' rv' fc' m' ro'] eff
         (HR & HF & Hpc & Hsvc & Hrv & Hfc & Hm & Hro); simpl in *; subst.
  unfold apply_effect, set_reg; simpl. repeat split; simpl; auto using regs_eqv_set.
Qed.

Lemma advance_past_svc_eqv : forall ms ms', ms_eqv ms ms' ->
  ms_eqv (advance_past_svc ms) (advance_past_svc ms').
Proof.
  intros [R F pc svc rv fc m ro] [R' F' pc' svc' rv' fc' m' ro']
         (HR & HF & Hpc & Hsvc & Hrv & Hfc & Hm & Hro); simpl in *; subst.
  unfold advance_past_svc, ms_pc; simpl. repeat split; auto.
Qed.

(* the vDSO call arm of the sstep
   (Run.v l.604-615 vdso_post, l.683-720 the three arms) needs vdso_post to keep ms_eqv. *)
Lemma set_reg_eqv : forall ms ms' r v, ms_eqv ms ms' -> ms_eqv (set_reg ms r v) (set_reg ms' r v).
Proof.
  intros [R F pc svc rv fc m ro] [R' F' pc' svc' rv' fc' m' ro'] r v
         (HR & HF & Hpc & Hsvc & Hrv & Hfc & Hm & Hro); simpl in *; subst.
  unfold set_reg. destruct (bv_eqb r 0); [repeat split; simpl; auto|].
  repeat split; simpl; auto using regs_eqv_set.
Qed.

Lemma vdso_write_regs_eqv : forall rs vs ms ms', ms_eqv ms ms' ->
  ms_eqv (vdso_write_regs ms rs vs) (vdso_write_regs ms' rs vs).
Proof.
  induction rs as [|r rs IH]; intros [|v vs] ms ms' H; cbn [vdso_write_regs]; try exact H.
  apply IH. apply set_reg_eqv. exact H.
Qed.

Lemma vdso_with_mem_eqv : forall ms ms' m, ms_eqv ms ms' -> ms_eqv (vdso_with_mem ms m) (vdso_with_mem ms' m).
Proof.
  intros [R F pc svc rv fc m0 ro] [R' F' pc' svc' rv' fc' m0' ro'] m
         (HR & HF & Hpc & Hsvc & Hrv & Hfc & Hm & Hro); simpl in *; subst.
  unfold vdso_with_mem; simpl. repeat split; auto.
Qed.

Lemma vdso_set_pc_eqv : forall ms ms' pc, ms_eqv ms ms' -> ms_eqv (vdso_set_pc ms pc) (vdso_set_pc ms' pc).
Proof.
  intros [R F pc0 svc rv fc m ro] [R' F' pc0' svc' rv' fc' m' ro'] pc
         (HR & HF & Hpc & Hsvc & Hrv & Hfc & Hm & Hro); simpl in *; subst.
  unfold vdso_set_pc; simpl. repeat split; auto.
Qed.

Lemma vdso_read_regs_eqv : forall ms ms', ms_eqv ms ms' -> vdso_read_regs ms = vdso_read_regs ms'.
Proof. intros ms ms' H. unfold vdso_read_regs. apply map_ext. intros r. apply ms_reg_eqv. exact H. Qed.

Lemma vdso_tail_eqv : forall ms1 ms1' lo fr eff ra, ms_eqv ms1 ms1' ->
  ms_eqv (vdso_set_pc (apply_effect (vdso_with_mem ms1 (vdso_write_frame segs (ms_mem ms1) lo fr)) eff) ra)
         (vdso_set_pc (apply_effect (vdso_with_mem ms1' (vdso_write_frame segs (ms_mem ms1') lo fr)) eff) ra).
Proof.
  intros ms1 ms1' lo fr eff ra H. pose proof H as (_ & _ & _ & _ & _ & _ & Hm & _). rewrite <- Hm.
  apply vdso_set_pc_eqv, apply_effect_eqv, vdso_with_mem_eqv, H.
Qed.

Lemma vdso_post_eqv : forall ms ms' mo f eff, ms_eqv ms ms' ->
  ms_eqv (vdso_post segs ms mo f eff) (vdso_post segs ms' mo f eff).
Proof.
  intros ms ms' mo f eff H.
  pose proof (vdso_read_regs_eqv ms ms' H) as Er.
  assert (Era : forall r, ms_reg ms r = ms_reg ms' r) by (intros r; apply ms_reg_eqv; exact H).
  assert (Esp : ms_sp ms = ms_sp ms') by (destruct H as (HR & _); unfold ms_sp; apply HR).
  assert (Eb : ms_read_byte ms = ms_read_byte ms').
  { destruct H as (_ & _ & _ & _ & _ & _ & Hm & Hro). unfold ms_read_byte. rewrite Hm, Hro. reflexivity. }
  unfold vdso_post. rewrite Er, ?Era, Esp, Eb. cbv zeta.
  apply vdso_tail_eqv, vdso_write_regs_eqv, H.
Qed.

Definition cfg_eqv (c c' : config) : Prop :=
  ms_eqv (cfg_ms c) (cfg_ms c') /\ cfg_model c = cfg_model c'.

Lemma cfg_eqv_sym : forall c c', cfg_eqv c c' -> cfg_eqv c' c.
Proof. intros c c' [H1 H2]. split; [apply ms_eqv_sym; exact H1| congruence]. Qed.

Definition to_eqv (X X' : step_to) : Prop :=
  match X, X' with
  | SError, SError => True
  | SNext c, SNext c' => cfg_eqv c c'
  | _, _ => False
  end.

Lemma sstep_eqv : forall ms ms' mo evs X, ms_eqv ms ms' ->
  sstep segs (mkCfg ms mo) evs X ->
  exists X', sstep segs (mkCfg ms' mo) evs X' /\ to_eqv X X'.
Proof.
  intros ms ms' mo evs X Heqv Hst.
  pose proof (mi_account_step_eqv ms ms' mo Heqv) as Hres.
  pose proof Heqv as (_ & _ & Hpc0 & Hsvc & _ & _ & _ & _).
  inversion Hst; subst.
  -
    match goal with H : mi_account_step segs ms mo = _ |- _ => rewrite H in Hres end.
    destruct (mi_account_step segs ms' mo) as [[ms1' mo1]| |] eqn:E; simpl in Hres; try contradiction.
    destruct Hres as [Hres Hmo]. subst mo1.
    exists (SNext (mkCfg ms1' model')). split; [apply sstep_instr; auto; congruence|]. split; [exact Hres| reflexivity].
  - match goal with H : mi_account_step segs ms mo = _ |- _ => rewrite H in Hres end.
    destruct (mi_account_step segs ms' mo) as [[ms1' mo1]| |] eqn:E; simpl in Hres; try contradiction.
    exists SError. split; [apply sstep_instr_fault; auto; congruence| exact I].
  - match goal with H : mi_account_step segs ms mo = _ |- _ => rewrite H in Hres end.
    destruct (mi_account_step segs ms' mo) as [[ms1' mo1]| |] eqn:E; simpl in Hres; try contradiction.
    exists SError. split; [apply sstep_instr_unmodeled; auto; unfold ms_pc in *; congruence| exact I].
  -
    match goal with H : mi_account_step segs ms mo = _ |- _ => rewrite H in Hres end.
    destruct (mi_account_step segs ms' mo) as [[ms1' mo1]| |] eqn:E; simpl in Hres; try contradiction.
    eexists. split.
    + apply (sstep_vdso_call segs ms' mo fn n eff model' model'' evs);
        [assumption| congruence| exact E| unfold ms_pc in *; congruence| assumption
        | rewrite <- (sys_input_eqv ms ms' _ Heqv); assumption| assumption| assumption| assumption].
    + split; [apply vdso_post_eqv; exact Heqv| reflexivity].
  -
    match goal with H : mi_account_step segs ms mo = _ |- _ => rewrite H in Hres end.
    destruct (mi_account_step segs ms' mo) as [[ms1' mo1]| |] eqn:E; simpl in Hres; try contradiction.
    exists SError. split; [|exact I].
    apply (sstep_vdso_materialization_fault segs ms' mo fn n eff model' evs0);
      [assumption| congruence| exact E| unfold ms_pc in *; congruence| assumption
      | rewrite <- (sys_input_eqv ms ms' _ Heqv); assumption| assumption| assumption| assumption].
  -
    match goal with H : mi_account_step segs ms mo = _ |- _ => rewrite H in Hres end.
    destruct (mi_account_step segs ms' mo) as [[ms1' mo1]| |] eqn:E; simpl in Hres; try contradiction.
    exists SError. split; [|exact I].
    apply (sstep_vdso_unmodeled segs ms' mo fn); [assumption| congruence| exact E| unfold ms_pc in *; congruence|].
    match goal with Hu : vdso_call_unmodeled _ ms mo fn |- _ =>
      destruct Hu as [Hu0 | [(n0 & Hn & Hs) | (n0 & eff0 & mo0 & evs1 & Hn & Hs & Hr)]] end;
      [left; exact Hu0
      | right; left; exists n0; rewrite <- (sys_input_eqv ms ms' _ Heqv); split; assumption
      | right; right; exists n0, eff0, mo0, evs1; rewrite <- (sys_input_eqv ms ms' _ Heqv); repeat split; assumption].
  -
    exists (SNext (mkCfg (advance_past_svc (apply_effect ms' eff)) model'')). split.
    + apply (sstep_syscall segs ms' mo x8 eff model' model'' evs);
        [assumption| congruence| rewrite <- (sys_input_eqv ms ms' x8 Heqv); assumption| assumption| assumption].
    + split; [| reflexivity]. apply advance_past_svc_eqv, apply_effect_eqv, Heqv.
  -
    exists SError. split; [|exact I].
    apply (sstep_syscall_materialization_fault segs ms' mo x8 eff model' evs0);
      [assumption| congruence| rewrite <- (sys_input_eqv ms ms' x8 Heqv); assumption| assumption| assumption].
  -
    exists (SNext (mkCfg ms' model')). split.
    + apply (sstep_exit segs ms' mo x8 eff model' evs0 code);
        [assumption| congruence| rewrite <- (sys_input_eqv ms ms' x8 Heqv); assumption| assumption| assumption].
    + split; [exact Heqv| reflexivity].
  -
    exists (SNext (mkCfg ms' model')). split.
    + apply (sstep_killed segs ms' mo x8 eff model' evs0 sig);
        [assumption| congruence| rewrite <- (sys_input_eqv ms ms' x8 Heqv); assumption| assumption].
    + split; [exact Heqv| reflexivity].
  - exists SError. split; [|exact I].
    apply (sstep_syscall_unmodeled segs ms' mo x8);
      [assumption| congruence| rewrite <- (sys_input_eqv ms ms' x8 Heqv); assumption].
Qed.

Lemma sstep_cfg_eqv : forall c c' evs X, cfg_eqv c c' ->
  sstep segs c evs X -> exists X', sstep segs c' evs X' /\ to_eqv X X'.
Proof.
  intros [ms mo] [ms' mo'] evs X [Hms Hmo] Hst; simpl in Hms, Hmo; subst.
  apply (sstep_eqv ms ms'); assumption.
Qed.

Lemma star_eqv : forall c tr c1, star segs c tr c1 ->
  forall c', cfg_eqv c c' -> exists c1', star segs c' tr c1' /\ cfg_eqv c1 c1'.
Proof.
  intros c tr c1 H. induction H as [c | c evs c2 tr c3 Hst Hstar IH]; intros c' Heqv.
  - exists c'. split; [apply star_refl| exact Heqv].
  - destruct (sstep_cfg_eqv c c' evs (SNext c2) Heqv Hst) as (X' & Hst' & HX).
    destruct X' as [c2'|]; simpl in HX; [|contradiction].
    destruct (IH c2' HX) as (c3' & Hstar' & H3).
    exists c3'. split; [eapply star_step; eassumption| exact H3].
Qed.

Lemma obs_trace_eqv : forall c c' tr, cfg_eqv c c' -> obs_trace segs c tr -> obs_trace segs c' tr.
Proof.
  intros c c' tr Heqv (tr' & c1 & Hstar & Hp).
  destruct (star_eqv c tr' c1 Hstar c' Heqv) as (c1' & Hstar' & _).
  exists tr', c1'. split; assumption.
Qed.

Lemma reaches_error_eqv : forall c c', cfg_eqv c c' -> reaches_error segs c -> reaches_error segs c'.
Proof.
  intros c c' Heqv (tr & c1 & evs & Hstar & Hst).
  destruct (star_eqv c tr c1 Hstar c' Heqv) as (c1' & Hstar' & H1).
  destruct (sstep_cfg_eqv c1 c1' evs SError H1 Hst) as (X' & Hst' & HX).
  destruct X'; simpl in HX; [contradiction|].
  exists tr, c1', evs. split; assumption.
Qed.

Lemma unmodeled_at_eqv : forall c c', cfg_eqv c c' -> unmodeled_at segs c -> unmodeled_at segs c'.
Proof.
  intros [ms mo] [ms' mo'] [Hms Hmo] Hun; simpl in Hms, Hmo; subst.
  unfold unmodeled_at in *. cbn [cfg_ms cfg_model] in *. destruct Hun as (Hh & Hcase).
  pose proof Hms as (_ & _ & Hpc0 & Hsvc & _ & _ & _ & _).
  assert (Epc : ms_pc ms = ms_pc ms') by (unfold ms_pc; exact Hpc0).
  assert (Hu : mi_account_step segs ms mo' = MachineUnmodeled -> mi_account_step segs ms' mo' = MachineUnmodeled).
  { intros Hstep. pose proof (mi_account_step_eqv ms ms' mo' Hms) as Hres. rewrite Hstep in Hres.
    destruct (mi_account_step segs ms' mo') as [[? ?]| |]; simpl in Hres; try contradiction. reflexivity. }
  (* unmodeled_at has three cases at (Run.v l.1181-1192) *)
  split; [exact Hh|].
  destruct Hcase as [(Hnone & Hstep & Hv) | [(Hnone & Hstep & fn & Hv & Hc) | (x8 & Hsome & Hspec)]].
  - left. split; [congruence|]. split; [exact (Hu Hstep)| rewrite <- Epc; exact Hv].
  - right; left. split; [congruence|]. split; [exact (Hu Hstep)|]. exists fn. split; [rewrite <- Epc; exact Hv|].
    destruct Hc as [Hc0 | [(n0 & Hn & Hs) | (n0 & eff0 & mo0 & evs1 & Hn & Hs & Hr)]];
      [left; exact Hc0
      | right; left; exists n0; rewrite <- (sys_input_eqv ms ms' _ Hms); split; assumption
      | right; right; exists n0, eff0, mo0, evs1; rewrite <- (sys_input_eqv ms ms' _ Hms); repeat split; assumption].
  - right; right. exists x8. split; [congruence|]. rewrite <- (sys_input_eqv ms ms' x8 Hms). exact Hspec.
Qed.

Lemma reaches_unmodeled_eqv : forall c c', cfg_eqv c c' ->
  reaches_unmodeled segs c -> reaches_unmodeled segs c'.
Proof.
  intros c c' Heqv (tr & c1 & Hstar & Hun).
  destruct (star_eqv c tr c1 Hstar c' Heqv) as (c1' & Hstar' & H1).
  exists tr, c1'. split; [exact Hstar'| eapply unmodeled_at_eqv; eassumption].
Qed.

Lemma all_traces_error_eqv : forall c, all_traces_error segs c ->
  forall c', cfg_eqv c c' -> all_traces_error segs c'.
Proof.
  intros c H. induction H as [c Hprog Hnext IH]; intros c' Heqv.
  constructor.
  - destruct Hprog as (evs & to & Hst).
    destruct (sstep_cfg_eqv c c' evs to Heqv Hst) as (X' & Hst' & _). eauto.
  - intros evs c2' Hst'.
    destruct (sstep_cfg_eqv c' c evs (SNext c2') (cfg_eqv_sym _ _ Heqv) Hst') as (X & Hst & HX).
    destruct X as [c2|]; simpl in HX; [|contradiction].
    apply (IH evs c2 Hst). apply cfg_eqv_sym. exact HX.
Qed.

Theorem behaviour_eqv : forall ms ms' mo, ms_eqv ms ms' ->
  (forall tr, obs_trace segs (mkCfg ms mo) tr <-> obs_trace segs (mkCfg ms' mo) tr) /\
  (reaches_error segs (mkCfg ms mo) <-> reaches_error segs (mkCfg ms' mo)) /\
  (all_traces_error segs (mkCfg ms mo) <-> all_traces_error segs (mkCfg ms' mo)) /\
  (reaches_unmodeled segs (mkCfg ms mo) <-> reaches_unmodeled segs (mkCfg ms' mo)).
Proof.
  intros ms ms' mo Heqv.
  assert (H1 : cfg_eqv (mkCfg ms mo) (mkCfg ms' mo)) by (split; [exact Heqv| reflexivity]).
  pose proof (cfg_eqv_sym _ _ H1) as H2.
  split; [| split; [| split]]; [intros tr|..]; split; intros H.
  - exact (obs_trace_eqv _ _ tr H1 H).
  - exact (obs_trace_eqv _ _ tr H2 H).
  - exact (reaches_error_eqv _ _ H1 H).
  - exact (reaches_error_eqv _ _ H2 H).
  - exact (all_traces_error_eqv _ H _ H1).
  - exact (all_traces_error_eqv _ H _ H2).
  - exact (reaches_unmodeled_eqv _ _ H1 H).
  - exact (reaches_unmodeled_eqv _ _ H2 H).
Qed.

End WithSegs.

Lemma reg_of_nat : forall r : reg, exists n, r = Z_to_bv 5 (Z.of_nat n) /\ (n < 32)%nat.
Proof.
  intros r. exists (Z.to_nat (bv_unsigned r)). pose proof (bv_unsigned_in_range 5 r) as Hr.
  unfold bv_modulus in Hr. simpl in Hr. split; [|lia].
  rewrite Z2Nat.id by lia. apply bv_eq. rewrite Z_to_bv_unsigned. symmetry.
  apply bv_wrap_small. unfold bv_modulus. simpl. lia.
Qed.

Definition mkR_init (sp : word) : bvmap 5 word :=
  mkR w0 sp w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0.

Lemma init_regs_mkR : forall sp : word,
  regs_eqv (bvmap_set 2 sp (bvmap_set 10 (Z_to_bv 64 0) bvmap_empty)) (mkR_init sp).
Proof.
  intros sp r. destruct (reg_of_nat r) as (n & -> & Hn).
  do 32 (destruct n as [|n]; [vm_compute; reflexivity|]). lia.
Qed.

(* launch takes (segs pc ph sp mbase draw inp) and the stack image
   reads the inputs and the mmap base. *)
Definition init_ms (segs : list Segment) (pc : N) (ph : PhdrInfo) (sp mbase : word) (draw : EntryDraw)
    (inp : ProcInput) : machine_state :=
  MS (mkR_init sp) bvmap_empty (Z_to_bv 64 (Z.of_N pc)) (Z_to_bv 32 0) None
     (wrap_mem inp mbase ph (Z_to_bv 64 (Z.of_N pc)) sp draw) (seg_rom segs).

Lemma init_machine_state_eqv : forall segs pc ph sp mbase draw inp,
  ms_eqv (init_machine_state segs pc ph sp mbase draw inp) (init_ms segs pc ph sp mbase draw inp).
Proof.
  intros. rewrite init_mkst. unfold mkst, init_ms, MS, regupd. cbn [fp_regs fp_csr fx0].
  split; [apply init_regs_mkR|]. repeat split; apply regs_eqv_refl.
Qed.

Theorem init_behaviour_eqv : forall segs pc ph sp mbase draw inp mo,
  let c0 := mkCfg (init_machine_state segs pc ph sp mbase draw inp) mo in
  let c0' := mkCfg (init_ms segs pc ph sp mbase draw inp) mo in
  (forall tr, obs_trace segs c0 tr <-> obs_trace segs c0' tr) /\
  (reaches_error segs c0 <-> reaches_error segs c0') /\
  (all_traces_error segs c0 <-> all_traces_error segs c0') /\
  (reaches_unmodeled segs c0 <-> reaches_unmodeled segs c0').
Proof. intros. apply behaviour_eqv. apply init_machine_state_eqv. Qed.
