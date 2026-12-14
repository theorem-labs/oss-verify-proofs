(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.ClsW.Lib Require Import PropExec MState Frame.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RegsEquiv () := KReplay.lz_vm "#$-CC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I!ut@5Instr5instr00C:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only4ClsW3Lib9RegsEquiv8regs_eqvI!t:~!t:&7eff_eqv00!xqA3Sem4execK!sMEcore01K!u3~!u331!u3Frset!{MI4sextC!yo@9bv_conca!sNB7Z_to_bv!|B>Z01!sjA6bv_add!z7~!z7'=core_eqv_!vK$!t?~!t?&;!t?+mkK!};M1!sRN2!sRN3C!#3105Logic8eq_ind_r!y{E7reg_get!|3E3eff!xgHnd!#4n;4bool!}oG5is_x!sNF2w0!t`Enot!spG!wjO4!#7#F;branch_cond!ukG<!sV&taken!t[N5!#8\Gmsize!#90B!xW+0!y#J7!#4OIzext!#6^~!#6^27!v^N6!ubJ8!z%A:bv_extract!#?W?!#8IE:inval_resv!|:Flow32!v{~!v{48!#6g~!#6g%C!#6g'!v&,!xBN7!{zHaluop!#4>Galu64!tNN8!sRN9!sRN:!tzI3!#9;H!uv%!#5ON;!sRN<!sRN=!sRN>!sRN?!{~~!{~4!y7O@!tg~!tg45!tgNA!#9DHul!|HI7mul_di!}rOB!sRNC!t|G6awidth00C!#@#;negb!uCE;amo_aligned!#9'I6!s|E9with!#57%!#O_A!#Kj~!#Kj36!#85~!#85%B!#85'!u{-!xlLDC56Stdlib6ZArith6BinInt1Z3eqb!#=E@;bv_uns!x:&!#F/?2!w^D!#I&NE!#:9Hmo!|oJamo_val!tPNF!tPHcsr!tPIAcsr_write_illegal!vnB1!|JJ3!#Jg<prod!#Xw-!#Q[5!u0F9csr_slice!sRF!sN$_get!#GiD!#VO$0!~YKfcsr!tOLse!#TpA5bv_or!w%J!#Df~!#Df33!#TO~!#TO3if!#4n~!#4n8fcsr!vp~!vp4!#3~NG!sRNH!#3$F4ffmt!#_mGf!#]`C3Sem7nan_box!#[~~!#[~3fs!#XKB!v70I!sRNJ!#6eGfmaop!#TFCFpu5rmod!#3\DFpu>!sP$_of_field!#;k;4lan!sD=6shiftr!#a??!#;`<!#7H$!#RJE7unbox_s!uME6fp_neg!#6$Efp_format!vtE6fflags!vuG6fp_fma!tNE6fwrit!#9JE6accrue!{W~!{W'?!{W,!tj%!#Ao;lo!#:&E6c!#:SFFpu;!v}%_bits!|INK!#IMGfari!#@1E!x%&add!sOIsub!sOImul!sOI!#LnPL!s{E7fp_sqr!#4hNM!vqIsgn!#C|H8sgnj_val!#sf~!#sf&!z|'!ufNN!ufG9fminmax!y\I9fp_!sV%!tVNO!w>Icmp!tSI5fp_eq!sNIlt!sNJe!uGNP!uGG7fcvt_ty!#goB!#?0-1!sQM2!uNE:fp_convert!xHIof_in!sRJto!sRMencode!#Vy;3fst!#L6+6Floats9Spec!s1$:spec_float!y4G<round_scaled!#X=<andb!#8Q;7testbi!uUF8int_wrap!#9E<sub!#?HAl!v9=snd!zWNQ!|xImvdir!zVI!t#&R!v$Ffp_clas!#;'NS".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition regs_eqv (R R' : bvmap 5 word) : Prop := forall r, reg_get R r = reg_get R' r.

Lemma regs_eqv_refl : forall R, regs_eqv R R.
Proof. intros R r. reflexivity. Qed.
Lemma regs_eqv_sym : forall R R', regs_eqv R R' -> regs_eqv R' R.
Proof. intros R R' H r. symmetry. apply H. Qed.
Lemma regs_eqv_trans : forall R1 R2 R3, regs_eqv R1 R2 -> regs_eqv R2 R3 -> regs_eqv R1 R3.
Proof. intros R1 R2 R3 H1 H2 r. etransitivity; [apply H1|apply H2]. Qed.

(* [comment removed for export] *)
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

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition core_eqv (c c' : core) : Prop :=
  regs_eqv (c_regs c) (c_regs c') /\ regs_eqv (c_fregs c) (c_fregs c') /\
  c_pc c = c_pc c' /\ c_fcsr c = c_fcsr c' /\ c_resv c = c_resv c'.

(* [comment removed for export] *)
Inductive eff_eqv : eff -> eff -> Prop :=
| EqvDone : forall c c', core_eqv c c' -> eff_eqv (EDone c) (EDone c')
| EqvIllegal : forall c c', eff_eqv (EIllegal c) (EIllegal c')
| EqvDefIllegal : forall c c', eff_eqv (EDefinedIllegal c) (EDefinedIllegal c')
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

(* [comment removed for export] *)
Local Ltac solve_core HR HF :=
  repeat first [ apply core_eqv_rset | apply core_eqv_fset | apply core_eqv_with_pc
               | apply core_eqv_with_fcsr | apply core_eqv_with_resv | apply core_eqv_accrue
               | apply core_eqv_fwrite | apply core_eqv_inval_resv | apply core_eqv_if
               | match goal with |- core_eqv (match ?X with _ => _ end) _ => destruct X end ];
  apply (core_eqv_mk _ _ _ _ _ _ _ HR HF).

Local Ltac eqv_struct HR HF :=
  repeat first
    [ apply EqvDone; solve_core HR HF
    | apply EqvIllegal | apply EqvDefIllegal | apply EqvEcall | apply EqvEbreak | apply EqvFault
    | apply EqvLoad; intros ?
    | apply EqvStore
    | match goal with |- eff_eqv (match ?X with _ => _ end) _ => destruct X end
    | match goal with |- eff_eqv (match ?X with _ => _ end _) _ => destruct X end ].

(* [comment removed for export] *)
Local Ltac unfold_exec :=
  cbv beta iota zeta delta [exec rget fget fread c_regs c_fregs c_pc c_fcsr c_resv
                            with_pc load_val store_val exec_csr resolve_rm frm_of].

(* [comment removed for export] *)
Lemma exec_eqv_core : forall R R' F F' pc fc rv sz i,
  regs_eqv R R' -> regs_eqv F F' ->
  eff_eqv (exec sz i (Core R F pc fc rv)) (exec sz i (Core R' F' pc fc rv)).
Proof.
  ltac2:(KReplay.run1z (kr_t_RegsEquiv ()) [] "#+F#p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q!s%,=Q!sw&!sO$?O1S1@g003LS1AQ1=O1Q1=g003nS1Bg004ZS1Cf8f7O2Q1Cf7f6O2Q!s@$6FS1Dg0083S1Ef4f0g008ZS1Ff;f9f7f6f5O5O3Q!sC%Q1Ff:f8!s>,O2f2!tY$5O1S1GQ!u]0!uv$H!uV%IO1S1Jg009CS1Kg00;0S1Lf1g00;WS1MQ1?Q1<g00<B!s1$I!sn-1!vD+N!s,%O!tu$<jS1PQ1Og00=PS1QO2O5O3S1RQ1Ff>f<g00=nS1SQ1<f:f7O3S1Tf9f8O5S1UO3Q1Lf1Q!sT%=f;Q!sC,VO3g00>SS1W!sH&UQ1Vg00@DS1Xf>f=f<!sW+f5f4O9S1Y!vE%DQ1Ef7g00B3f1f0O2S1Z!t^&f:!t/'[!vo%7Q!sB%=f;!sB,\O3O2ei203immpB0120i212rd!s2$1!s{%Q1GQ1JQ1K!u;&!uZ%Q1RO3S1]Q!uU-]Q1VO3Q!u@%]!u@%Q!t{5_!t{'^Q!tl-^Q!t]&!tV%!tP4!x[%1Q!xS'_O1!tb,T!um&!tl,MQ1_Q1<f0O3O3S1`!ui'a!t|+T!wS+!sC+b!u4+TQ1aQ1bQ!wI/`!wI,!uI2CK!uI'c!uI/c!uIB!uL%OO1S1dg00D7S1e!|Z%DUS1ff?f1O2S1g!}9$Dg00E?S1hQ1Lf3!u_&=f:O3S1iQ1FfAf?g00EgS1jQ1!v$&g00FLS1k!s|%FlS1lf2O1g00GTS1mf0n010!s#$20000S1n!vX$OQ1<f1O3S1oO3S1pg00H9S1q!sx%H^S1rO2S1sO3f<f;!}R$1Q!th+!t\$@f>Q!tW-Q!tR$Q!tM%Q1mQ1ff@f2O2S1t!tR3uQ1oO3Q!t,1O2i221b!vb$2!xg&2!u|&<f9O3S1v!tF@1!tF&g!t=3w!ui,0O3S1x!tJ&S1yf;f:O5S1z!yK%2Q!t2%?f=Q!sC,{!yK%!sC%zQ1{Q1Xf@f?f>!sM+f7f6!yK'ff@!xE%|f7f1O1O6!y_&9g00ICf2!y7$3S1}!uE&f<!t8'~!yp%9Q!sB%?!zW%!sB$20!z#-i233rs1!s3$3!z4&!s}&g00Io!z;-!|a%!#5A$2!vA$e!vN$ffA!wd$22!z;%!xL$FfCfAQ!yd'JaS23f4!w$,!xs$!yj524!xk7C!t,%5!sS36O!{B'?Q1MQ21!zI&O3S27!s@'f<O3S28!sb1f>f=O5!zG&FfBf@!tF&!tt7Q1ffBf3O2!tN39!t{7B!t{%:!sS3;O3Q27Q!tX;S2<O2!zp'!vv,1O2S2=!vv9!t{%29Q1n!t&AQ!t&/K!ug43!u=42!ua4>!|'42=!sJ3?!wU+>!wU,0O3!s=,f;O3S2@!s_3Af=f<O5!#4G%Q!s6,XfBfAf@!s:+f9f8O9!|$%B!v:%Bf9!|$&2:f9f2!|3-;g00KPf3!{6&4S2C!ur&!#7N$O5S2D!|5%;Q!sB%A!}A%!sB%E!|5043rs!vc%4!|;%i251c!s1$5!t2,g00L<S2F!vM$!|H%d!x>,C!u&%G!x>&2Fg00LhS2Hf5g00MPS2!#?E$8O1S2JQ1pQ16Q2JO1S2K!#62%!z\&f5!w%$J!#48&2Lg00N8S2!s;0Ni263sgnn01126!w7,OQ1FfFfD!w^&Bf?O3S2PfAf@O5S2QO3O1i271v!uU$7S2RO3Q!tj&9O1S2S!tj'SO1S2T!tj8S!tU+UQ2!s60V!t^3WQ!tB%!t='X!t=&?!t5$@!t,71?!su+YQ2!s60Z!t,3[!t,2\!t,&<!t,$=!t,'f0!sN2]O3i282sz!sw$8000401!s$%Q2FQ2Hf5Q2I!w7$!#:V:D!~l%^!{Y1Q1oO3S2_Q!xE-!w[%EfCQ!wO,`!t\,O3S2a!t<$SQ2_Q!w:-2WQ!sO3b!v\&2_!v\/2[!sO4c!u~&2_!u~2!sN2d!ux5!#3X'2F!{2%Q2Hf0!v-&2_Q!yJ'!t~&!xA,2_Q!wH-2_Q2]O3!w$<0Q2aQ2bQ2cQ!tT9f4g00NcS2e!wO6!#4Z&G!#3y2fQ1xO3S2g!wI,!#5]%f4Q2LQ2N!y[3h!we'!|B%Af>O3S2if@f?O5S2jO3S2k!vR'!s|/!s`%DfBQ!sT,lO3S2m!sT0KQ2kQ2mQ1W!sZ%2jQ2lQ1XfEfDfC!sd+f<f;O9S2nO5O!#=F$7O5Q2e!w-$g!y-,!uD-UQ!}$5oQ!u$%p!tR,!s`,2oQ!tp%q!sD0KQ2pQ2q!tp&o!tp&!tX51?Q2g!z7,!tX-YQ!}S5r!tX&s!t:+!s`-2r!tX&t!sD0KQ2sQ2t!tX&r!tX=<!tX$!{@'3f0!t;&u!su,!sC0!t:$v!sC0KQ2uQ2v!t:$!sf$!t95i291m!uN$901!{$-!~^$1O2S2wf;!#CF/=g00PPf4!#9/'5S2x!y=&!#D>$O5S2y!#:;$=Q!sB%C!#;R$!sB%z!#JK2!#CC%i2:6signe!#NV$:i2;3sz!sI%;!t?/!}n$!#:@0!#CG'!}1%4g00Q<S2{!|g,24!#4i%|g00QdS2}!#I]$RMS2~!~W$6O4Q1hg00RkS30Q2|!#@A&28!#?u$S31O2O1S32O4Q2{!zv$|Q!so$Q2~!s5$6O4Q!sE'1?Q!t;$SXS33Q26O1!sA,<!s`$6!s7$!#3G;!t3%!u7+9!u7%34!tA-JQ2;O4S35Q1hQ30Q34!#AZ&!u',6!u'%7O4S38!u-&!sk0S!sk&9Q!sK%:!u4&34Q33Q2;O1S3;!sB&<!u5&34Q2!s:'=!u85S3>!#DB1!#D9'!uR1!uD21n!wK$!uA&!w6'?!w6+!u-2!sU$!sE'!u$+1nO1S3@!s?,!t}$1n!s7$!w46!tz-!#8`1!tq'35Q!tS139!tE3;!t=22;!t=;!t+'38Q3:Q3<Q!v_7O2f3g00T@S3A!xr->!#8K$3B!xr1?!vT,B!xo+@!#D<%3CO2S3DO1S3E!sL0Af?!sL-FO2S3GO1S3HQ1KQ3DQ3Gg00UmS3IQ3BQ3CQ3F!#FW/@!#FW+S3JO4O3S3KO6Q3A!vD$B!yy1?O4Q3EQ3HQ!sK'1?!s~$3Q2?O1S3L!sE3<!sj$?!s=-!#4X5!#GmBWd!#Gm,3MQ!#G^+3MQ!#GO/!s+$4!#4@,;!#GC/XPS3N!#3~3!#LO-L!wy$Y<S3Of!z-$1oO3Q31!#V6/!sB$2;!sB&6!#UK$!|8'!#UF%3Of3Q2?!xZ&PQ3C!#TH&3PQ3F!#T8&!s@$Q3FQ3JO5O3!v%/!uv,Y!uv0Q!uv/Q!uv6!#72'<2op!s2$<!sf,Q!uw,!#S[$NO1S3R!#SV'!v+3Q!v#'2MQ3R!#RA%S3S!v4=!sB%!v4A!ss+!#^3$3T!v>/T!v>/T!v>FZ!#M}-3U!v>/U!v>'i2=5shamt!t`$=!vG/!vA>G!v4Df!y5>!#D62B!#D613V!vH+S3W!#T/60O2S3X!tJ7!t-5!#Wu33Y!tj,!t,/!z`3!sm'0!tu%3X!sn3ZO3S3[!wi/[!wi/[!wi11ffB!u/%\f9f0!~5%!w}7[!w:-S3]!w}/]!{=04!wt@!#RG2g!vM2!#jd,[hS3^g00\PS3_Q3@!#_6&?!{;%`!#V+$!#6T$1i!#`a$S3a!xL0!su'Q3^Q3_Q33Q1uO1Q!sc,@f>!sc-b!{n8!sk6wO1!t],!{}$O3S3c!sx+v!#^~%3d!wL+!sC$?f=!sC-e!w\+cQ3dQ3e!#`q/v!#`q+S3f!wt%!#`k6]<!#`k'3gQ!#`\+3gQ!#`M/!w^/!sX'!|LG!uu-f4Q3@Q2MQ15!wN+h!vi$!|d2!sZ2;Q!sM'6!w$Cf3Q3L!t1,!vz+i!{8/i!{8/i!#3{E]h!z|/j!z|/j!z|0!#3rc!vL433Q2fO1S3k!vGI3Q3VO1S3l!vO-S3m!#3w1!#3n3!so8YO1S3n!tF/!so/!wC;33Q3ZO1S3o!wA%p!wA/p!wA/p!wA1!#3JB^T!wL/q!wL/q!#3JN!#;R$7O1O1S3rQ!s%%!w\&K!#SH&!#T&$@f=O3S3s!#Lz%3t!#K&&!s9,uQ1X!#S>$!s=+!}W$9S3vO!#qE&=g00_@!#ND/3wQ!#N5+3wQ!#M~-!#=l'>4suc!#a1$>i2?4pr!#N+%?i2@2f!#ut$!s~0!#5y,K!~t&3f!tV+9g00_l!~O,x!~O/x!~OEg00`XQ!#{I$!vA&6f!xT$yf5f4O5S3zQ1Ff9f7Q!s9,{O2!tN&3g00bES3|!sj&f6!sJ'}!tU%3Q!sB%!#|g%!sB%~!td$g00c1Q3zQ!sv2d^S40Q!sg,40Q!sX,eJS41!}+Cg00f6S42Q1<!#>$'4!|y3!sE'2;Q3VO4!|i'43!|iC!s_/Y!s~,!s_/!|Y&!sP%3Q2?Q3ZO4S44!|I-44!|I-!s@$!|INf`!|I-45!|I-45!|IN!viE!~m,42Q1?!#4r%kO4!#4j=!sP+;Q3l!sP%!vz&6!#4eK!sj/n!t</!sj/!#4`2!s[%!#4c$oO4O3S47!w8/7!w8/7!w8QgL!w8/8!w8/8!w8Mg00h8S4!#r]$k!w@01ffCf0O2S4:!v3'kQ2Hg00heS4;g00iCS4<f5Q3YO!#|L$j1S4=Q!#b;$!#O{$O5S4>O1Q49!#h2'1?Q3Y!#^X$g00jYS4?g00kES4@!t6$!#hH0f1!#Do14AO2S4B!we%2YQ2QO3S4CO2!#fc+!#ef%3Y!sp$hQ4?Q!sW&!#j6%S4D!sV/i2A2w!#eh$A!t6$10!tD11!uq%Q4;Q!ug$!#H[3w!ts3EO2O1Q!v'%D!#S$&O5S4F!v'44E!#a]%4?Q!uy8Q1ffEf2O2S4!#f{24HO2S4I!v',`O3S4JO2S4K!#lk'4L!v1+4E!v1-I!v1+!s\$MO2S4N!s\,O!#iA%!v1:!{\+!v3%4!#Iq34!#y-1!v0$!y}&!yb&f0!vA&!vC+O5S4P!vA+6!vA'H!vA<!#zv+Ff3O2S4Q!tD3S4RQ!#mK$YQ1FfGfE!#9O%Cf@O3S4SfBfAO5S4TO3!y+/S4U!vT'H!vT-!ss%f0Q!sV5V!yYE!uh+E!#=g$!uh%W!uhA!u60FfDQ!u&,X!tR3Y!u&A!sV4Z!xRAf0g00kgS4[Q4>Q4FO2Q49Q1D!t}&0Q4UQ!un3!sB,YQ!t-3O2f!#jw&!{^0IQ4CO2S4\!#i#'4L!#j>%4\Q4Kg00mTS4]!sP%Q4J!#jO%YQ2QQ2`Q1XfF!#mu$!#sz%f=f<O9S4^O5O4!#ji3!{n24DO2S4_!tJ,O!sE$KQ4_Q4NQ!tE&DQ4M!#jZ'!tD$!t+3i2B1a!ug$B01!vo+122!s4$001pB2122!#jl$0O2f;!#80%!#CK+oJ!#CK/4`!#CK,4`!#CK8C2rl!s2$Ci2D2aq!s2$Di2E1w!s1$E!#CF/!#8;2!#8>,Ef1O2S4a!#8>-!~>&6Q1nO2O1S4b!{$&G!{&'O5S4cO1S4d!sX&1A!}Y%fAg0106S4eg010SS4f!#ZD$2S4gQ!s3$!}~3!#8<4hO2O2g011=S4ii2F1xi2G1rn10112F00021012G00!z4%Q2Hi2H1kpB11!|]%{Q1?Q1nQ33!#7]31ffG!uh%j!tE3kO1O3!#f;%1nQ4k!#5c2!#>`+mQ4?g011]S4lQ1=O1S4mQ4TO2!#?I$n!~:41nQ1@!tg&4hf0!sq&4Q1r!zN$mQ1FfHfF!#4U%DfAO3S4ofCfBO5S4pO2S4q!t'%rO4!~%'!~V&1nQ1=!u/&!t'$!sJ/!u91i2I2ok!s:$I!#4b>!xp,!#:64F!#:6$s!v^3t!yB%u!#8-,!yB+vO1!y?4Q4eQ!y';!wn%3O2S4!#<V3xO2O2Q4i!x~/1!x~$S4y!y%+!x|24t!x|:F!x|%z!t43{!x|-4tQ4{!x|AQ4mQ4X!xo%!#8$4t!xl-x!xl:GfEQ!x`,|O2S4}!x`%~!x`44t!x`-xf0Q!sJ/!#8+3!xZ<S50!#ak4E!$BS$!~l/uQ!~F+!w$An!vQ/3Y!vQ4!|$6!v:4!{G6!ue5r!ueWQ!ue-!#C]:4a!#@PLH!{J'O5S51!{H5B!{H94!z:+Hf4O2S5!$9e253!{H=54!wF37!v[+!{H0!}f,Gf2!$=S355O1S56!wu,xQ55!vj3S57!zh,mQ4qO3S58O1S59!x5+7!x5'x!x5,53!{I+5!{I0IfG!#57%EfBO3S5:fDfCO5S5;O2S5<O3S5=O1S5>!xM'S5?!xt,x!xt,!t1$!sM/@!xwP!x61G!$,{&O5S5A!x6+54Q!uw2}O3S5BO1S5C!uwYHfFQ!uk,DO2S5EO3S5FO1S5G!uD,H!uk>!sM-I!ukOO2f0Q4[Q4cQ4vO2Q4y!{>6!yq18!uF+!yq0!#7I+Hf3O2S5J!yt3KO1O3S5L!u/+Q5KO3S5M!yw3N!vE,mQ5<O3O1S5O!v{+8!v{&53!v{,!tU+5!tU+If5!{H5P!wJ+6!wJ0JfH!zC&FfCO3S5QfEfDO5S5R!#=V%5S!#3d+S5T!wP&53!wP-Pf0Q!sM1U!wP?!w#+!ug2E!t>%V!ug@!u@<IfGQ!u4,W!u4'X!te/Y!u4<!sM0Z!u4?!yP%!#Iy+!y7,0Q5LQ!xD5[Q!x2$5[Q5VO1O2f7!#~%%4xQ56Q59Q5CQ1KQ58Q5BQ1W!#3f&Q4}Q4]Q4mQ4pQ4|Q1XfHfGfF!#;`'f?f>O9O4O5O3S5\!#~b'4xQ55!s~&5\!#~b%!#H^'Q!#L,05TQ!wt3!sB,YQ5!#L,47!#L,&xQ5?Q5HQ1@!uG&!#46%Q5G!uF$=Q5FQ1W!~T%5<Q5E!uF&5;Q5DQ1XfI!uH%!~d&f@f?O9S5]!uI'^O6!w[&!#K}'xQ5@Q5IQ1=!uc&!tB-!sV/!uj1!s4$2!s4'!#KJ$!s:-!#K^/Ff0O2f=!#K^%4zf=!#\h/?g012?f5!#Jp,6S5_Q4P!#Kk$?Q5_Q4W!#\l>C!s+$D!s+$E!sp1g012kQ!#Kg:4j!#?p0!#KO&I!#7[&O5S5`O1S5aQ!#H@>g013WS5bQ1?f8f0!#;p9J!#;p6cO1!$0$$!#T?&30Q4hQ5RO2S5dO3O1O4i2J3ol!#jd$J!#Hf9Q5bQ1<!tL$5c!sx,f0Q!sl'!se'!}B4!#7l,Q!#HmCH!u;7eO2O1S5f!#@H,!v]+g!#Br35e!#6m5!#8D+I!$Ud55!uV%!v|?I!tg7iO1O4S5j!w#25hQ5WO2S5kO3S5lO1S5m!v?'S5n!w%+5e!#5,,!w%0iO4S5o!w+/!sq$pO1S5q!sq,r!w5AS5s!#GH4G!#GH35fQ!z?4!vc/!v<34A!yk65!yk'tO3S5uO1S5v!y',!ugC4A!yj1!sk$wO1S5x!ypJ!ua-!#GD&4k!#F~>J!y^'O5!#AE35h!yY6!#Fx+Jf4!xz5y!vC&9!yY2!z8,J!z87z!yY%{!#<H'!vm&yQ1FfKfI!#>+%GfDO3S5|fFfEO5S5}O2S5~!}01S60!w-'h!w--!tg%<!tg$5zO4S6!#Od&5f0Q!sk52!}xE!vc+I!#;#$!vcD5yQ!uY:JfHQ!uM+63O2S64!t`35!uM9!u>0!s\56!u>?!#D~&5`Q5g!#aZ360Q!u}3!sB,5Q!t%3O2f6!#<S%!|F3jQ!{m,Q5n!#<j,!sC&Q5mQ1KQ5uQ5l!#?3$2YQ5tQ5kQ3I!|d%Q5WQ1XfJ!#<m$!#Ak%fAf@O9S67O4S68O5O3!#<k3!||3oQ!|\,Q5rQ!#=&+!sC&Q5q!tZ$wQ5p!tZ$!}A$Q5kQ!t03!#=E;!#=1/Hf0O2f?!#ai&ffHf1!s7$!#=7-Ag014A!#zy$!#<G'7S69Q51!#=9$AQ69Q5A!#=9K!s+$<!sx3g014mS6:!#~M,!#wV1kQ2Hg015YS6;Q6:Q1kf4g016MS6<Q4;!#8^%O1S6=Q6!$F0$<0003!ym%f1O2S6>g016mS6?Q!$O[%?!$KK%6@O1Q1Ag017US6Ag0185S6BQ6BO2S6C!tI%8SS6Df1O1Q6AQ!sC$!z2%!#Gf%g019?S6EfA!$$<%6FQ1kg019kS6G!u%&7Q!t|+5!t|%HQ6H!t|3S6Ig01:TS6Jg01;@S6K!s|%!sl$=f7Q!#Kp1f3!#4h16Lg01;lS6MQ1<Q6FQ6LO3!$qI%6FQ1q!s/$LO2!#7_%!tK-O4Q2QO2Q2Qi2K6writes!sJ$K!|`&0O3O1i2L1pi2M2loi2N3lenn200112L00012112M12Ng01<PS6NQ3!ub$O!#Vt1L00!#?i76>Q!wj%!$Ta%!wj%P!wj$Q!wU$Q!wP?!uX$kQ6GQ6IQ6JQ!v\C!#]1$5O2S6!#rM1S6RQ!va,R!va6R!va61O4Q2`O2Q2`!vW5!vE7Q6NQ36O1S6S!v@C!#<6'!{l+3!yi,1!yi%TQ6T!{g40O2!#<[46?Q2yO1S6U!vx02!vx:7Q6EfB!{E'V!w''!tU$8!tU,6!tU%WQ6W!{@5X!wX&B!wX-8!wX,6!wX+Ff6O2S6Y!wX3Z!wX'VQ6Z!wX,V!wX'Z!wX9S6[Q4TO2Q4T!w[NtO1S6\!zuI!vn&zO1S6]!vnK!vc+!v6%[Q4XO2Q4X!trNuO1S6^!yOEf0g01=8Q6@Q6PO2S6_!|T'!tz$O1S6`!u,&1D!u6+f0!u188Q6EfC!xy'a!xy09!xy,!$9l$6bQ6b!xy5c!xy&C!xy-!$xH,7!xy+Gf7O2S6d!xy3e!xy'aQ6e!xy,a!xy'e!xy;fQ4pO2Q4p!w,M2jO1S6g!w,5!vHF!v=+!uh%fQ4|O2Q4|!tLNlO1S6h!tL5O2f0Q6C!tH,1D!tT89Q6EfD!wv'i!wv0:!wv,8!wv%jQ6j!wv5k!wv&D!wv-:!wv,8!#P6,8O2S6l!wv3m!wv'iQ6m!wv,i!wv'm!wv;nQ5;O2Q5;!vPK!ux9!um+!u@%nQ5DO2Q5D!s|I!w1%!w'%KQ1Lf:Q6EfE!vr'o!vr0;!vr,9!vr%pQ6p!vr5q!vr&E!vr-!$R],9!#RA,9!#Kf36r!vo'oQ6r!vo,o!vo'r!vo;s!#Ov$6tQ5R!ut1S6u!$8_$:Q!uI,!tt%s!#S?$6vQ5W!s[3w!$9/$!s[$6uQ6wg01>eS6x!sc$tQ6v!#GR$g01@TS6y!st$RQ5WQ67O4Q67O7O5O3i2O2!$jr%Oi2P1z!s1$P!w&$2!w[+1!w[%P12P!sF$Lf0O1g01BJS6zQ3tQ3uO2S6{i2Q1o!|B%Q01!|B+pB212Q!u8$!#G>2!$:z61D7!$:z,6|!$:z,6|!$Yz+R3csr!t]$R!#G$3!$?;-!#Fc-!#=[34eQ4fQ15f1O2Q1QO2O1S6}Q6}!yP3!#=f9U!#9nS!#=S/!tM+6!tM-~Q6~!zw470!#=^7!$Q@%<f6O3S71!#=A+71!#=A471!z]:72!#=AR!#=9M!#=1S!ua%72!#=1R!#=%GQ!#<t+!#<lP!#<a8!x/+7!x/,73Q7!#I\3S74!#<l7!x/+7O3S75!#<O+75!#<O475!x/;6!#<OR!#<G`!uC%76!#<GR!#<?`!#<48!wI+8!wI-7Q77!wI58!#<?7!wI+8O3S79!#;z+79!#;z479!wI;:!#;zp!t{%7:!#;zd!#;o8!vU+9!vU-;Q7;!vU5<!#;z7!vU+9O3S7=!#;`+7=!#;`47=!vU;>!#;`$7?!#;`47@!#;`3!tZ%7>!#;`$7A!#;`47B!#;`,7@Q7BQ6xQ7<Q7?Q7A!#;J&y!sj$!#;V4!#;P$!#;KLQ6{!#;6O!#;',c!#;',7C!#;',7C!$O#/Ri2S4u!%Py&S!#;+8g01EOS7D!#Zn;7DQ!$|U$!#p`$!%9C%g01F:S7Ef4g01FaS7F!uK$3tO!%8K+7GO!%8s37!%Vj$!sN1HO3i2T3fmt!uq$T!wY&1!tJ3!$zY$!$uI$S7I!tX%!sy$Q!tN'uO!%6s-7J!tN&7I!tN2!sN2K!tG1!#Tj'7D!uy,!#g<$?Q7IQ!uP-7IQ7H!z_&!u/30Q7JQ!t&5f3!#cl%!uG&!$wF%7L!uG,3!uG+1O3S7M!%0]+!sH56O3S7N!sH0KQ7MQ7Ng01GKS7O!su/Q36Q1X!$Jc&!%'d%f:f9O9S7P!%2\57L!vY,3f0!t`&Q!t>,!sC0!t[$R!sC0KQ7QQ7RQ7O!sf&Q36Q!t91i2U1f!vE$U!#}F'!#Cg7I!$qd-7S!{b/S!$y{<!s+$!$ez,Q!{U62!{U/!$$k+!%0O+Q33Q22!$=g,2|Q22!xh432O1!sk;!%,+%tO!va$T!sn&34Q1tO3S7U!sq37O1S7V!#t&2g!txA!t3$f0!tw-34f0!tv5?O1Q!t'-!{P-!$'a-7TQ!tf3S7W!sd&W!tq$!{7$!%&d-1gO1!%&a71g!%&a2!x],1|f8f!%&]<1I!$oP-7X!xh/X!%&]AT!#5D/JTS7Y!xp-!s%%!%TJ'!%bl$7ZO1S7[!$@_-3O2S7\!wB&1Ag01K@S7]!#h@$KjS7^Q4fQ7Zf1O2S7_g01L[S7`g01M9S7aQ4fQ1?fDO2g01MYS7b!%ds$7cO2Q7b!tJ$!tM'O1S7dO2O2S7e!#>+-Q7YQ6Cf8g01N7S7f!s?&7DQ6Bf7!t0%g01NWS7g!vj$2S7h!$>x$!td%i!x8-000S7j!sc1Q7gQ5JO1O2!$?V%5JO2!sZ3kO4Q!tJ,jg01OAS7lg01OjS7mf7O1Q7kO2S7n!sP0lQ!sC'jO2S7oQ!sp2oQ7n!%4V%<!%4V/!ux$g01PVS7p!w6%QAS7qQ7mf9O1f2f1!u=&9!u=,1ffJf6O2S7r!uF-7r!uF3!$nY$hg01QjS7sf;f:f1g01RSS7tf0Q1FfNfL!#y5%JfGO3S7ufIfHO5S7vO2S7wO!x6$xi2V2fl!#>4%F00012012712VS7yi2W2a'i2X2z'!sI0112W12XQ6NQ5;O1S7zi2Y2md!#Fn1Y!#H4$!z-$Q!y+9Q!y#9!v'&Gf5O2S7{!v'/{!xK5|!sc54w!sZ-4w!sZ5}!x50|!xX/}O2S7~!xu:|O2S80Q!sf180Q7~!xu7S8!#Of&!xs$Q!xnEI!xn$82!u5-82!xn:Q!xi'Q!xd'MfKQ!xX+83O2S84O4!#Gc'!xO0!x@<DO1S85!x:5S8!$mX2!$Y3+!xTL|Q7j!wA3o!vj3j!s73o!|r87y!u:87z!zF6!u25G!u2B!x%Pf3O1O2S8!zA%<f!wA$8!w|67x!wRL!u>C!#7c'0O2S89Q7`Q!#7Y'CO2Q!#7L$dO2O2!u[%!#kR$7]!ul/!#R\0!ww&9!}M38!zb0H!zb%:!zb/:!|q48;!sc55!{>/5!{>4S8<!xh0;!}0&8O1Q8<O2S8=!}M5!sC$;O2S8>Q!sf2>Q8=!}M9?!xJ6:!xJ0:!#7=17O2S8@!ui/@!}M7S8A!}P&<f;!}P-OfM!#76%KfHO3S8BfJfIO5O2S8C!}YTRO1S8D!#6m=!xE2!uf2!tr:NfLQ!tf/E!tfTWO1S8F!tf5O2f0Q7]!tV$!#XK>!w[5<O1f4!w[+<!w[0Lf9O2S8G!w[/G!w[9H!ug&>f=!ug-QfO!w[&MfJO3S8IfLfK!us%J!usQ!u=<!tI:PfNQ!t=/K!t=O!#XF,!vD%=O1f5!vD+=!vD0Mf:O2S8L!vD/L!#9H7!u,'O2S8M!u;,!wl+!uG$!#Z\$7sfAf@!uF-TfR!vi&PfMO3S8NfOfNO5O2!uO;!s{FSfQQ!soE!v+'7pQ1KQ7sfBfA!sk-UfS!th&QfNO3S8OfPfOO5S8PO2S8QO4!sZ5TfRQ!sN,RO2S8SO4g01S<S8T!sS&8QQ8SQ6yQ1P!#FB$ToS8U!wB%g01ULS8VQ8RO1O2g01V5S8Wf0O1O2O2Q8PQ8RQ1XfUfTfS!t<+!x~$9O4O6!#Pv%Ui2Z2z!#Os$Z!#ZA;UpB212L!sL$!#ZmE!sR+G!#Zs$z!$Nd$O2S8X!#Z~1G!#Z~&Q4sf>!#LO%4zf>!#Le%4Qf>f3!$791Vc!$7938Y!$79,8Y!$79&i2[2r!#[1$[i2\3rs!um%\!#L~3!#Rn%!s+$!$7F6WOS8Z!#M8/!#Lx'25!#>$3^Q7_!#;v/B!#;v0S8[!}{1ZQ8Mf7g01X<S8\Q7mf6O1f0!}#&6Q7hQ!#Ko38]!sE+!}F+4Q!#En-Q!#;G4^!y}$XeS8_!t4,8]Q!s?&YNS8`!s?7Z7S8a!s?4!#Ak5!|v%8f7!{U'5!{E$bO4O1S8c!}`9NQ4TO1S8!#IX?!vR9Q!vM7!#4N-Ef4O2S8e!#4N-e!v75f!sc57\!#J7-\!sZ5gO4Q!vf0fQ!s:%`!s:6a!s:4!v\HWO2S8h!#5;<NQ4XO1S8i!#Gw6j!#Ek12!#Ek3!vsF8fQ8]!u`6]!u`6]!u`6]!u`8!xy:!xq8!u>-7^Q!#Ea1A!#EaS!ua/8!ua&7!yV-!#P30Ff5O2S8k!#HO$l!yY'kO2S8m!y$3n!si:!zA$o!zA/o!ye5p!w'+!t\%8nQ!s:%`!s:6a!s:4!#E^6q!yh&9f8!yh+}O2S8r!yh@pO1S8s!#D-F!vj&!t6663O2S8t!t6@|O1S8u!#CV=qQ!#>hE!#QZ4!#<~$IfFO3S8vfHfGO5S8wO2S8x!#>nO!t%1LfJQ!su,yO2S8z!#>tK!#G2%w!#>N$!s4%84O4Q8T!sB+Q84!#>/'Q!#>&&Q8VQ83!yR$!#=x,7vQ83Q1XfNfMfL!#TF'fEfD!#=x0!#=FAU!#=F64TQ4XO2!#=C;2wf<!#bw&^f<!#bw/?g01Z`!$c\18{!$c\,8{!$c\/[!#<{A!sp0!#<q+!#bh+g!#<nD>!#<n2|!x]/g01[LS8}Q7mf5!~g-5!#<f6O3!y2&7f6!y2'2Q!#E^>O!#:t?!tX0Q!tS7!#3Q-A!#UQ$~!#3Q-~!#3Q2!tq8`!tq?S!}:7!#6q;=!#6qZ}!#=A@Bf4O2S90!uS-90!uS5S9!#;o54TO2S9!uY>\!#4}L!t-8XO2S93!t-=^!#4u<91!#4uF:f9!#7J';O2S94!#4YO!se/DO2S95!#4IK!#5<$8b!#4I$!s4&h!#4I$!sB'Q8h!#4I85W!#4I2!#~H+!#44`31Q36!#44=!#p,,!#oz+\6!#oz,96!#oz,96!#oz/[!#3w4!#oz/\b!#Ie/!$Z02h!{$$Gf4!#yo&g01]OS97Q1?f5Q7g!u<$7gQ2GO1S98O4O1Q2jO3!sV%97Q1<f5f0Q2GO4!s?$!{M21!t26Q!t,,Q2:O1S99!s1$BO1S9:O4O1S9;!&,E$9<!t70Q2:Q2BO4S9=!sF&>!t>3S9?!#D]1!%T0-!tX;!tP$!xi$!uW8Q2:f0!uW;!t?/K!t0&!se$2!t0,4!uW$=O1S9@Q7gQ3XO1S9A!ub%BQ3t!t?%2!t?&4Q2=Q3XO4S9C!sC$!tC1!t319BQ3u!sf+C!s3$!sV4g01^:S9D!sa&0!uU&;!ub/=!uV6!sV+9<Q!w342f3Q7O!tQ&tQ3uQ3vO5!s9&C!s9-!s^$!#x`'!%W1$:f!%W1':!{f0=g01_f!%F2/9E!%F2,9E!%F2/!#<a<!sh-g01`RS9F!{s?!#<90aBS9GQ7mf4O1Q9FQ1kf5Q4iQ6<!#Ex'!#Fo$9H!#8T%4!#8T'!#3J$S9IQ4g!#GE19J!sT298!#8t'2!#_}3S9K!$qm$7sf6f5f1Q!#8j$S9L!#6PBQ!u4-!tp399!tB,!#ha49M!sU3:!sU,B!sU5N!tq3!#9U;S9O!}R;!u0<9MQ9JO4Q!uh:!sx-!s]%3!wu+4!wu7!uQ&3!uQ'@!uQ,=!uQ5P!sU3A!sU+3X!sU5QO4!#;iF!#@^,4pO2S9R!#;iO!se/|O2S9S!#;iK!#>H$94!#;i$!s4&5!#;i$!sB'Q95!#;i9D!#;i3;Q5DQ5]O4S9T!#;lR!~bDan!~b1U!~b/U!~bXbZS9V!~bB1k!zE'V!s5+O2S9Wf5g01cGS9X!z]+JQ9KO3g01coS9Y!s=5dWS9Z!s=2!zN+3!#X|+!%7X$kQ1=f1Q1rQ!&A#%7!yq,[Q9!%6~$9\!y?;!u//9Wf5Q!tw-MQ9NO3Q!tr-!s8'Z!s82!tm<9[Q93!$DR,!~82]!~8>!thBJ!th4J!th4J!th6!v%:!tY-!t>%4!t>&!~y$PQ9Q!t>+!s80Z!s82!t>5W!uC,!uO1f!$H;&6!vE$R!vE;!sZ>S!sZ;!}{$!tC&K!$R5$9[Q94!$FF$!s3%5!$Ev$!s@&Q95Q9T!$<4'!}F%2!}F92!}FMe?!}F1^!}F/^!}FXekS9_Q9_!#h[3G!#RkD@!#Rk19`!sT$D!y~$_!s2%O1f6Q4l!s0$!s-=@!#AV$fYO2S9a!s6+gDO2S9bi2]1!$ET$]00060!s#-S9c!tB-c!#?$1goS9dQ7m!#Gi$mf1O1f2!#9G%0Q8lQ!#__2!#<6'3f8!#L8%O1S9e!y`81A!yc&6BO2S9f!um,9fO1S9gf6Q4@Q9fQ7f!sM%Q6<Q7b!&y3$9hO4O2S9i!sJ34iQ!sB'j!sf:;O1S9k!sJ%l!sf7!sB&mQ4l!t[&nQ9n!va;o!u>+!#Qy3g01h\S9p!}O&f4f1f0!#<n%!$my1f!&i61O2!$1s'5!#^<3!#_?$HfEO3S9qfGfFO5S9rO2S9s!w:%t!w:7i2^4bits!|R+0!|R%612^!#fq4L00i2_2sf!s>2_01!zg85!zgD9aQ9b!ve;u!xi%!s{&9gf7Q9iQ9jQ9lQ9mQ!wI@v!wI@iHS9w!wI1!#AL0!$-n&7O2S9x!#XE-x!#XE35!#5K%!$n2&4ef2Q9hO!%{%,1PQ1?f1O2O3S9!#?o$!$@3$9!%_+29{Q9s!#;\$|!ww01!ww%!woLQ6NQ2QO1S9}!wt40i2`2d!x43`01!$^/4!#^Q/!#4>/!#3-;Q!#3%=!v|+6!#uf-6!#uf3!#3>2!#pv<!y9,!}+>Q!}#H!$<5$7!tZ$!wZ-O2O5S9~!}18KfIQ!|}+:0O2S:1!ty;!x%9i!x%5!|l@!{{/!{K>Q!{FD6d!wH/d!{=>9{Q:1!#=b31!uLR!zO$`O1S:2!zO5!zI7h!zI5S:!&1^2!#[>+!zcm87Q!$<q2O4Q!#:S<!z>G~Q!#7#8!~-L!y'~!y',f5!y&,!%[h%!y%1!#4Cb!#4;6!#45J!xj-!#ip4?!#ipM!#:I67!#:I_:4!s{,:4!#5cTY!}A/Y!#5c4S:!#>8&3f9f1Q!#xt=!xwJ!#5f@!%%j+Jf8!#5f7:6!#5f';f1Q!#wd<!y29s!{GRcQ!#>I18!#>IK:7!#5|_lO1O2S:8!wd'lO2S:9!|#3S::!#6,%;Q9{Q8x!#6,P!v,6!|N5!|99!|`4!#pM1!zV/!zb;!yt3t!ytb!y33z!y3Qu!y3]!x[@!wj2z!wjQ!td6!#;-4!wj9!#;83!#t1,!w]'!#4Z%D!#4Z&D!#4Z<9!#4Z`;!#4N@4!#4N':8Q!{P44S:<!yC+!~XA!}i39!}iM=!#4iG6!#4i6:!#4i'Lf:!#4i8>!z\+=f1Q!$M\$S:?!z_MD!z_R!x%,8!x%a@!vr3:!vrMA!#5]G6!#L{;Jf:O2S:B!#5f$C!w>&:BO2S:D!#5f4E!|z&=!|z$C!|zQ!w#6!$W|4!|z9!|J7!{Y2!{$3z!{$E!zP@!yg3E!yg%F!ygMF!ygQ!xv/!xF@!wL2E!wLQ!td6Q!$`n3!wL8!#53$DQ:;!#53?!#46;!zH$!#46+CQ!yx44S:GQ!}j9!|23;!|2MH!#3~C5O1f8!#3~6<!#3~'Nf<!#3~8I!y=&7f?f1Q!$V#$S:J!y=L6NQ9rO1!yBP!y#3GQ!zV9!yg-!u{?!u:3K!u:%K!u:O:0!u:I!y[+G!#t0@!v`9!sK3!tq8!#sT5!$VE-RfP!#_?%NfKO3S:LfMfLO5S:MO2S:NO4S:O!s]5QfOQ!sQ,PO2S:QO4S:R!#tB$@f1Q:NQ:Q!#tB8:P!#6`$S!#tE-:MQ:PQ1XfRfQfP!t-+fIfHO9S:T!$1H$i2a2f!#hk$a!s+$!#t`Ci2b2f!$y;$b!}3$:AQ9g!x{&!}c%!y+$!xu%!|$@6O1f9!|$7=!|$+Of=!|$9UQ1hQ:O!#DSM6NQ8wO1S:V!#4S5!u+H!tC&R!tCRyO1S:W!tC5!ya$9f!t?,!#p]'!vQ=7O1f:!vQ7>!vQ+Pf>!vQ9X!}?&9!$\n/SfQ!zp&OfLO3S:YfNfMO5O2S:Z!#HTO!vW>!tI9RfPQ!t=/[!t=O!#rp&!%<?$!|`%g01j4Q!$ko$g01j`g01k=S:\Q7pg01ke!sB&f;Q4i!$l'+!sl$g01lTf1g01m2g01mS!w&5?!w&+Qf?!w&62S:]g01n>S:^f0Q7b!%$>$2!}F%^Q!sD%[!s?'f!sZ$Q:]!so1Q1QO4O4S:_O3O2S:`Q7tg01o;Q!u>$Q:_O3S:aQ!#3X$!$=?%8f@Q!sP$Q:aQ!#3G$c!$$`&!s@$:bQ:c!#3E/:SQ8WQ:a!#36/!~v'!~j%!#v2A!%<]/zQ9rQ!#cV$!#Q=%!%<h5!s>1U!%<l%Q!#wH$!#3T$!#LKC!#9jE!#Es+7!#Es;Kf;O2S:!$[R-:!$[R3O5S:f!#AG%>Q9{!zy+PfN!|D&LfIO3S:gfKfJO5!&8-$!{&01!~}A5}!#:z6!#FO4_00!v#U!u39OfMQ!u#]63!u#9F!u#5!#<~'H!#8qUw!#As&9f!$Lp:Mf=O2S:h!x2/h!x27i!u}&@Q9{Q:N!uiP!#8~]!tE1Q!tEQ!#9$dw!#<S&:f!$M}:Nf>O2S:j!v`/j!v`7k!uA&A!uA$Z!yKQ!v@=!s}1[!s}O!#8O,!u`%7O1f;!u`-!$__0Of?O2S:l!u`/l!#h~5!$9qB1LfDQ!#w]'4!#w]$9yQ!#w>3:m!}#+VfT!#34%RfOO3S:nfQfP!}3?!tF:!sz-UfSQ!snE!#F,01LfE!u2,5!u2>o!t6+WfU!u2&SfPO3S:pfRfQO5S:qO2S:r!$0P$EQ!sY-VfTQ!sM,sO2S:t!$0j$!sM$:rQ:t!#FH9sO!$;d1:qQ:sQ1XfWfVfU!t#+fNfM!&E;&!#Eb$!s+$Of!$PdF!#:vN!#:k<!#:S,!$tz3U!#;8G!$R<'2jQ2l!$_J>!$3P+!'TV61oX!$3[/:u!$3[,:u!$3[/!$RI/i2c3sr!',=$ci2d3ds!'A1$d!$3i020DS:vQ!$>1+!$Oy3:v!$Oy%!$Mj%!'2@13Q2=O1!&}3%!sC%2=!s3$!}6-1!$NR27FQ3n!%Nc%!s8%3Y!s[3000i2e3dir!s;$e!sp&1!$S:$!teD1|O1O3S:w!%Mq$:x!sI&|!s6&y!tn1S:z!tq5lO1S:{!sW&|!tw&V!s6&}!tz1S:~!tv3S;!&`o5?f0O2S;1!w$M!|@$!w#-!%PY%!tM1!u31:{!%P|$;2!u',!s6$!s\2S;4!v{4!u'/K!tk&3!t,&2Q!+#y$!w--;1!w-$;5!'&E'1Q;1!s3$!xp8!t`$1!v}$oO1S;6!s^%!s;$3Z!s^3000!to1!t_9;5!''^%!tL'F!tLA;6!sV%!tD+F!tDE9D!tJ&0!wp1:w!vz&7!yx,!s6$8!tP2!w23!su+:zQ!yS42!uY%!$W8,;7Q!sy4!sB':xQ!{73!+3K$W!v;&!'-f'!s9&1!s9-!s^$!%P^+!tD22Q;!$XB::|Q!{l3!tD$7O!w%&!tD,!s9$!xM$!tD9!s41O!+#e%0O2f8!$BR%!'0l,1!$a>&211!$a>,;9!$a>,;9!$a>/!$BJ4e!s`,Q!#5U11ff=!}\%!'0V'h!xJ&PQ1<g021]S;;!#KP%!v,$Bf3Q!$Wv5O2O2Q!'J`/!sj&Q!se5!#@a->f1O2S;<!#@a,;<!#@a3!t'$!'K$61!t302!t3+2!t3,;!%Ao-;:!t&7S;=Q!'K5&1Q;=Q!'J}&!s3%!'?/&!'O[%>!wt$6!wi09g022H!w,&3S;>!'?B,;>!'?B/!$ey0!sX&i2f1!$qO$f000S21121120!s-33!s-%312041125!s1$41205112812:!sE08!sE+4112<!sB0!s4+=!s404!t02!sM;5112@12?12>!s:%!s^-0101!sT1!sb5E12D12C!s:%6!s731247!sY%!s=3!sp0R!s4,S!s4&T!u40T!uw+!su&!sE+412\12[6!s=5[!sm0[5!sH3!s7Id12c!sj+4112e!sH+3!t-,i2g2HF!xx$gi2h2H!&#S$h!s+$f!s+$8i2i2r!'~`$ii2j2f!#@y$ji2k2p!s2%ki2l2F'!s2$li2m1!sy%mi2n2R!s=%ni2o1!t+%oo").
Qed.

Lemma exec_eqv : forall sz i c c', core_eqv c c' -> eff_eqv (exec sz i c) (exec sz i c').
Proof.
  intros sz i [R F p f s] [R' F' p' f' s'] (HR & HF & Hp & Hf & Hs); simpl in *; subst.
  apply exec_eqv_core; assumption.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition ms_eqv (ms ms' : machine_state) : Prop :=
  regs_eqv (ms_regs ms) (ms_regs ms') /\ regs_eqv (ms_fregs ms) (ms_fregs ms') /\
  ms_pc_val ms = ms_pc_val ms' /\ ms_svc_pending ms = ms_svc_pending ms' /\
  ms_resv ms = ms_resv ms' /\ ms_fcsr ms = ms_fcsr ms' /\
  ms_mem ms = ms_mem ms' /\ ms_rom ms = ms_rom ms'.

Lemma ms_eqv_refl : forall ms, ms_eqv ms ms.
Proof. intros ms. repeat split; apply regs_eqv_refl. Qed.
Lemma ms_eqv_sym : forall ms ms', ms_eqv ms ms' -> ms_eqv ms' ms.
Proof.
  intros ms ms' (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
  repeat split; auto using regs_eqv_sym; congruence.
Qed.
Lemma ms_eqv_trans : forall a b c, ms_eqv a b -> ms_eqv b c -> ms_eqv a c.
Proof.
  intros a b c (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8) (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  repeat split; eauto using regs_eqv_trans; congruence.
Qed.

(* [comment removed for export] *)
Definition res_eqv (r r' : machine_result (access_report machine_state)) : Prop :=
  match r, r' with
  | MachineOk a, MachineOk b => ms_eqv (access_value _ a) (access_value _ b) /\ accessed_ranges _ a = accessed_ranges _ b
  | MachineFault, MachineFault => True
  | MachineUnmodeled, MachineUnmodeled => True
  | _, _ => False
  end.

Section WithSegs.
Variable segs : list Segment.

Lemma interp_eff_accesses_eqv : forall t t', eff_eqv t t' -> forall m,
  match interp_eff_accesses segs t m, interp_eff_accesses segs t' m with
  | MachineOk r, MachineOk r' =>
      core_eqv (fst (access_value _ r)) (fst (access_value _ r')) /\ snd (access_value _ r) = snd (access_value _ r')
      /\ accessed_ranges _ r = accessed_ranges _ r'
  | MachineFault, MachineFault => True
  | MachineUnmodeled, MachineUnmodeled => True
  | _, _ => False
  end.
Proof.
  intros t t' H. induction H; intros m; cbn [interp_eff_accesses access_value accessed_ranges fst snd]; auto.
  - destruct (ov_read_bytes segs m a (width_bytes n)) as [bs|];
    [|destruct (range_meets_vvar segs a (width_bytes n)); exact I].
    specialize (H0 (bv_extract 0 n (le_bytes_to_word bs)) m).
    destruct (interp_eff_accesses segs (k _) m) as [r| |]; destruct (interp_eff_accesses segs (k' _) m) as [r'| |];
      cbn [access_value accessed_ranges] in *; try exact H0; try contradiction.
    destruct H0 as (H1 & H2 & H3). rewrite H3. auto.
  - destruct (store_ok segs m a (width_bytes n)); [|exact I].
    specialize (IHeff_eqv (write_to_mem m a (Z_to_le_bytes (width_bytes n) (bv_unsigned v)))).
    destruct (interp_eff_accesses segs k _) as [r| |]; destruct (interp_eff_accesses segs k' _) as [r'| |];
      cbn [access_value accessed_ranges] in *; try exact IHeff_eqv; try contradiction.
    destruct IHeff_eqv as (H1 & H2 & H3). rewrite H3. auto.
Qed.

Lemma ms_reg_eqv : forall ms ms' r, ms_eqv ms ms' -> ms_reg ms r = ms_reg ms' r.
Proof. intros ms ms' r (HR & _). unfold ms_reg. rewrite (HR r). reflexivity. Qed.

Lemma decode_exec_accesses_eqv : forall ms ms' w, ms_eqv ms ms' ->
  res_eqv (decode_exec_accesses segs ms w) (decode_exec_accesses segs ms' w).
Proof.
  intros ms ms' w Heqv. pose proof (ms_reg_eqv ms ms' 17 Heqv) as H17.
  destruct ms as [R F pc svc rv fc m ro], ms' as [R' F' pc' svc' rv' fc' m' ro'].
  destruct Heqv as (HR & HF & Hpc & Hsvc & Hrv & Hfc & Hm & Hro); simpl in *; subst.
  unfold decode_exec_accesses. destruct (is_ecall w).
  - simpl. rewrite H17. repeat split; assumption.
  - destruct (decode_any w) as [[i isz]|]; [| destruct (is_defined_illegal w); exact I]. simpl.
    pose proof (interp_eff_accesses_eqv _ _ (exec_eqv_core R R' F F' pc' fc' rv' (Z_to_bv 64 isz) i HR HF) m') as K.
    destruct (interp_eff_accesses segs (exec _ i (Core R F pc' fc' rv')) m') as [[[c m1] acc]| |];
    destruct (interp_eff_accesses segs (exec _ i (Core R' F' pc' fc' rv')) m') as [[[c' m1'] acc']| |];
    simpl in *; try exact K; try contradiction.
    destruct K as ((H1 & H2 & H3 & H4 & H5) & -> & ->). repeat split; simpl; auto.
Qed.

Lemma step_accesses_eqv : forall ms ms', ms_eqv ms ms' ->
  res_eqv (RiscvSemantics.step_accesses segs ms) (RiscvSemantics.step_accesses segs ms').
Proof.
  intros ms ms' Heqv. pose proof Heqv as (_ & _ & Hpc & _ & _ & _ & Hm & _).
  unfold RiscvSemantics.step_accesses, ms_pc. rewrite <- Hpc, <- Hm.
  destruct (fetch_word segs (ms_pc_val ms)); [apply decode_exec_accesses_eqv; exact Heqv|].
  destruct (fetch_word_ov segs (ms_mem ms) (ms_pc_val ms)); [apply decode_exec_accesses_eqv; exact Heqv|].
  destruct (fetch_tail_any segs (ms_mem ms) (ms_pc_val ms)); [apply decode_exec_accesses_eqv; exact Heqv|].
  unfold fetch_failure.
  (* : a pc in the vDSO text is MachineUnmodeled; split every test, both sides agree *)
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; exact I.
Qed.

(* [comment removed for export] *)
Lemma mi_account_step_eqv : forall ms ms' mo, ms_eqv ms ms' ->
  match mi_account_step segs ms mo, mi_account_step segs ms' mo with
  | MachineOk (a, moa), MachineOk (b, mob) => ms_eqv a b /\ moa = mob
  | MachineFault, MachineFault => True
  | MachineUnmodeled, MachineUnmodeled => True
  | _, _ => False
  end.
Proof.
  intros ms ms' mo Heqv. pose proof (step_accesses_eqv ms ms' Heqv) as K. unfold mi_account_step.
  destruct (RiscvSemantics.step_accesses segs ms) as [r| |]; destruct (RiscvSemantics.step_accesses segs ms') as [r'| |];
    simpl in K; try exact K; try contradiction.
  destruct K as [Hv <-]. destruct (materialize_model_accesses mo (accessed_ranges _ r)); [auto| exact I].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma syscall_args_eqv : forall ms ms', ms_eqv ms ms' -> syscall_args ms = syscall_args ms'.
Proof. intros ms ms' (HR & _). unfold syscall_args, ms_gpr. rewrite !HR. reflexivity. Qed.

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

(* : helpers for the three vDSO arms of [sstep] / [sstep_cfg] and the vDSO shapes of [unmodeled_at].
   [vdso_post] reads registers only through [ms_reg] (x0 reads as 0) and [ms_sp] (x2), so [ms_eqv] states
   agree on everything it reads. *)
Lemma vd_unmodeled_eqv : forall ms1 ms2 mo, ms_eqv ms1 ms2 ->
  mi_account_step segs ms1 mo = MachineUnmodeled -> mi_account_step segs ms2 mo = MachineUnmodeled.
Proof.
  intros ms1 ms2 mo H E. pose proof (mi_account_step_eqv ms1 ms2 mo H) as K. rewrite E in K.
  destruct (mi_account_step segs ms2 mo) as [[a b]| |]; [hnf in K; contradiction | hnf in K; contradiction | reflexivity].
Qed.

Lemma vd_set_reg_eqv : forall ms1 ms2 r v, ms_eqv ms1 ms2 -> ms_eqv (set_reg ms1 r v) (set_reg ms2 r v).
Proof.
  intros ms1 ms2 r v H. unfold set_reg. destruct (bv_eqb r 0); [exact H|].
  destruct H as (HR & Hf & Hp & Hs & Hrv & Hfc & Hm & Hrom). simpl.
  repeat split; simpl; auto using regs_eqv_set; try (apply regs_eqv_set; exact HR).
Qed.

Lemma vd_write_regs_eqv : forall rs vs ms1 ms2, ms_eqv ms1 ms2 ->
  ms_eqv (vdso_write_regs ms1 rs vs) (vdso_write_regs ms2 rs vs).
Proof.
  induction rs as [|r rs IH]; intros [|v vs] ms1 ms2 H; cbn; try exact H.
  apply IH, vd_set_reg_eqv, H.
Qed.

Lemma vd_tail_eqv : forall ms1 ms2 m eff ra, ms_eqv ms1 ms2 ->
  ms_eqv (vdso_set_pc (apply_effect (vdso_with_mem ms1 m) eff) ra)
         (vdso_set_pc (apply_effect (vdso_with_mem ms2 m) eff) ra).
Proof.
  intros ms1 ms2 m eff ra H. destruct H as (HR & Hf & Hp & Hs & Hrv & Hfc & Hm & Hrom).
  unfold vdso_set_pc, apply_effect, vdso_with_mem, set_reg. simpl.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end;
    simpl; repeat split; simpl; auto using regs_eqv_set; try (apply regs_eqv_set; exact HR).
Qed.

Lemma vd_post_eqv : forall ms1 ms2 model f eff, ms_eqv ms1 ms2 ->
  ms_eqv (vdso_post segs ms1 model f eff) (vdso_post segs ms2 model f eff).
Proof.
  intros ms1 ms2 model f eff H. pose proof H as H0. destruct H as (HR & Hf & Hp & Hs & Hrv & Hfc & Hm & Hrom).
  assert (Esp : ms_sp ms1 = ms_sp ms2).
  { unfold ms_sp. first [ (apply HR; reflexivity)
                        | (pose proof (ms_reg_eqv ms1 ms2 2 H0) as E; unfold ms_reg in E; exact E) ]. }
  assert (Erg : vdso_read_regs ms1 = vdso_read_regs ms2).
  { unfold vdso_read_regs. apply map_ext. intros r. apply ms_reg_eqv, H0. }
  assert (Erb : ms_read_byte ms1 = ms_read_byte ms2).
  { unfold ms_read_byte. rewrite Hm, Hrom. reflexivity. }
  unfold vdso_post. cbv zeta. rewrite (ms_reg_eqv ms1 ms2 1 H0), Esp, Erg, Erb.
  match goal with
  | |- ms_eqv (vdso_set_pc (apply_effect (vdso_with_mem (vdso_write_regs ms1 ?rs ?vs) _) _) _) _ =>
      pose proof (vd_write_regs_eqv rs vs ms1 ms2 H0) as Hw
  end.
  pose proof Hw as Hw0. destruct Hw as (_ & _ & _ & _ & _ & _ & Hwm & _).
  rewrite Hwm. apply vd_tail_eqv, Hw0.
Qed.

Lemma vd_call_unmodeled_eqv : forall ms1 ms2 model fn, ms_eqv ms1 ms2 ->
  vdso_call_unmodeled segs ms1 model fn -> vdso_call_unmodeled segs ms2 model fn.
Proof.
  intros ms1 ms2 model fn H Hun. unfold vdso_call_unmodeled in *.
  destruct Hun as [Hun | [(k & Hk & Hsp) | (k & e & m' & ev & Hk & Hsp & Hor)]].
  - left; exact Hun.
  - right; left. exists k. rewrite <- (sys_input_eqv ms1 ms2 _ H). exact (conj Hk Hsp).
  - right; right. exists k, e, m', ev. rewrite <- (sys_input_eqv ms1 ms2 _ H). exact (conj Hk (conj Hsp Hor)).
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
  pose proof Heqv as (_ & _ & _ & Hsvc & _ & _ & _ & _).
  assert (Epc : ms_pc ms = ms_pc ms') by (unfold ms_pc; destruct Heqv as (_ & _ & Hp & _); exact Hp).
  inversion Hst; subst.
  - match goal with Ha : mi_account_step segs ms mo = _ |- _ => rewrite Ha in Hres end. destruct (mi_account_step segs ms' mo) as [[ms1' mo1']| |] eqn:E; simpl in Hres; try contradiction.
    destruct Hres as [Hres <-].
    exists (SNext (mkCfg ms1' model')). split; [apply sstep_instr; auto; congruence|]. split; [exact Hres| reflexivity].
  - match goal with Ha : mi_account_step segs ms mo = _ |- _ => rewrite Ha in Hres end. destruct (mi_account_step segs ms' mo) as [[ms1' mo1']| |] eqn:E; simpl in Hres; try contradiction.
    exists SError. split; [apply sstep_instr_fault; auto; congruence| exact I].
  - exists SError. split; [|exact I].
    apply sstep_instr_unmodeled; first [assumption | congruence | eapply vd_unmodeled_eqv; eassumption | rewrite <- Epc; assumption].
  - (* : sstep_vdso_call *)
    eexists. split.
    + eapply sstep_vdso_call;
        first [ eassumption | congruence | eapply vd_unmodeled_eqv; eassumption
            | rewrite <- Epc; eassumption | rewrite <- (sys_input_eqv ms ms' _ Heqv); eassumption
            | eapply vd_call_unmodeled_eqv; eassumption ].
    + split; [apply vd_post_eqv, Heqv | reflexivity].
  - exists SError. split; [|exact I].
    eapply sstep_vdso_materialization_fault;
      first [ eassumption | congruence | eapply vd_unmodeled_eqv; eassumption
            | rewrite <- Epc; eassumption | rewrite <- (sys_input_eqv ms ms' _ Heqv); eassumption
            | eapply vd_call_unmodeled_eqv; eassumption ].
  - exists SError. split; [|exact I].
    eapply sstep_vdso_unmodeled;
      first [ eassumption | congruence | eapply vd_unmodeled_eqv; eassumption
            | rewrite <- Epc; eassumption | rewrite <- (sys_input_eqv ms ms' _ Heqv); eassumption
            | eapply vd_call_unmodeled_eqv; eassumption ].
  - (* [comment removed for export] *)
    exists (SNext (mkCfg (advance_past_svc (apply_effect ms' eff)) model'')). split.
    + apply (sstep_syscall segs ms' mo x8 eff model' model'' evs);
        [assumption| congruence| rewrite <- (sys_input_eqv ms ms' x8 Heqv); assumption| assumption| assumption].
    + split; [| reflexivity]. apply advance_past_svc_eqv, apply_effect_eqv, Heqv.
  - (* [comment removed for export] *)
    exists SError. split; [|exact I].
    apply (sstep_syscall_materialization_fault segs ms' mo x8 eff model' evs0);
      [assumption| congruence| rewrite <- (sys_input_eqv ms ms' x8 Heqv); assumption| assumption| assumption].
  - (* [comment removed for export] *)
    exists (SNext (mkCfg ms' model')). split.
    + apply (sstep_exit segs ms' mo x8 eff model' evs0 code);
        [assumption| congruence| rewrite <- (sys_input_eqv ms ms' x8 Heqv); assumption| assumption| assumption].
    + split; [exact Heqv| reflexivity].
  - (* [comment removed for export] *)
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
  pose proof Hms as (_ & _ & Hpc & Hsvc & _ & _ & _ & _).
  assert (Epc : ms_pc ms = ms_pc ms') by (unfold ms_pc; exact Hpc).
  split; [exact Hh|].
  destruct Hcase as [(Hnone & Hstep & Hv) | [(Hnone & Hstep & fn & Hfn & Hu) | (x8 & Hsome & Hspec)]].
  - left. split; [congruence|]. split; [exact (vd_unmodeled_eqv ms ms' mo' Hms Hstep)|]. rewrite <- Epc. exact Hv.
  - right; left. split; [congruence|]. split; [exact (vd_unmodeled_eqv ms ms' mo' Hms Hstep)|].
    exists fn. split; [rewrite <- Epc; exact Hfn| exact (vd_call_unmodeled_eqv ms ms' mo' fn Hms Hu)].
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

(* [comment removed for export] *)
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

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma reg_of_nat : forall r : reg, exists n, r = Z_to_bv 5 (Z.of_nat n) /\ (n < 32)%nat.
Proof.
  intros r. exists (Z.to_nat (bv_unsigned r)). pose proof (bv_unsigned_in_range 5 r) as Hr.
  unfold bv_modulus in Hr. simpl in Hr. split; [|lia].
  rewrite Z2Nat.id by lia. apply bv_eq. rewrite Z_to_bv_unsigned. symmetry.
  apply bv_wrap_small. unfold bv_modulus. simpl. lia.
Qed.

(* [comment removed for export] *)
Definition mkR_init (sp : word) : bvmap 5 word :=
  mkR w0 sp w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0 w0.

Lemma init_regs_mkR : forall sp : word,
  regs_eqv (bvmap_set 2 sp (bvmap_set 10 (Z_to_bv 64 0) bvmap_empty)) (mkR_init sp).
Proof.
  intros sp r. destruct (reg_of_nat r) as (n & -> & Hn).
  do 32 (destruct n as [|n]; [vm_compute; reflexivity|]). lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Definition init_ms (segs : list Segment) (pc : N) (ph : PhdrInfo) (sp mbase : word) (rnd : EntryDraw)
    (inp : ProcInput) : machine_state :=
  MS (mkR_init sp) bvmap_empty (Z_to_bv 64 (Z.of_N pc)) (Z_to_bv 32 0) None
     (wrap_mem inp mbase ph (Z_to_bv 64 (Z.of_N pc)) sp rnd) (seg_rom segs).

Lemma init_machine_state_eqv : forall segs pc ph sp mbase rnd inp,
  ms_eqv (init_machine_state segs pc ph sp mbase rnd inp) (init_ms segs pc ph sp mbase rnd inp).
Proof.
  intros. rewrite init_mkst. unfold mkst, init_ms, MS, regupd. cbn [fp_regs fp_csr fx0].
  split; [apply init_regs_mkR|]. repeat split; apply regs_eqv_refl.
Qed.

(* [comment removed for export] *)
Theorem init_behaviour_eqv : forall segs pc ph sp mbase rnd inp mo,
  let c0 := mkCfg (init_machine_state segs pc ph sp mbase rnd inp) mo in
  let c0' := mkCfg (init_ms segs pc ph sp mbase rnd inp) mo in
  (forall tr, obs_trace segs c0 tr <-> obs_trace segs c0' tr) /\
  (reaches_error segs c0 <-> reaches_error segs c0') /\
  (all_traces_error segs c0 <-> all_traces_error segs c0') /\
  (reaches_unmodeled segs c0 <-> reaches_unmodeled segs c0').
Proof. intros. apply behaviour_eqv. apply init_machine_state_eqv. Qed.
