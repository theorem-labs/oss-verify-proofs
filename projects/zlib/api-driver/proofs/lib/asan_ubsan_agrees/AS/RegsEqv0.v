(*                        , TRIAL NOT-OFFICIAL (orders-1811): AS/RegsEqv0 = our text +         's own edits to theories/Common/RegsEqv0.v, 3-way merged (proposal md5         ); the old text is kept aside *)
(*                        , TRIAL NOT-OFFICIAL (orders-1811): AS/RegsEqv0 r7 at           interp_eff_accesses' failed read / store split on range_meets_vvar; fetch_failure splits on vdso_text_at; sstep_eqv covers the three vDSO-call steps *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_RegsEqv0 () := KReplay.lz_vm "#$%bC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I!ut@5Instr5instr00C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees2AS8RegsEqv09regs_eqv!sui8!su'I!stg7eff!tj$0!y+A3Sem4execK!sMEcore01K!tmp1!tmFrset!{BI4sextC!yd@9bv_conca!sNB7Z_to_bv!|7>Z01!sjA6bv_add!y5h=core_eqv_!v,$!syg;!sy+mkK!|LM1!sRN2!sRN3C!~B15Logic8eq_ind_r!~`<4bool!{NG5is_x!sNF2w!sKF7reg_get!|FE3eff!y@Hnd!sKEnot!u7G1!y7h<rget_i!}`%!x8N4!#72F;branch_cond!x+G<!sV&taken!t[N5!#8gGmsize!#9;B!x<+0!xdJ7!#4eIzext!#6Vp7!v@N6!uDJ8!z]A:bv_extract!#?D?!#8AE:inval_resv!~5Flow32!v]q8!|NhC!#6_'!uF,!w^N7!zxHaluop!#5UGalu64!tNN8!sRN9!sRN:!tzI3!#93H!uv%!#:3N;!sRN<!sRN=!sRN>!sRN?!{Bq!xqO@!tIq5!tINA!#7^Hul!{dI7mul_di!}6OB!sRNC!t|G6awidth00C!#@Z;negb!uCE;amo_aligned!#7cI6!s|E9with!#4S%!#N+A!#I|q6!#6mgB!#6m'!u?-!x0LDC56Stdlib6ZArith6BinInt1Z3eqb!#;A@;bv_uns!wV&!#E~?2!vzD!#GZNE!#8qHmo!|3Jamo_val!tPNF!tPHcsr!tPIAcsr_write_illegal!vnB1!{fJ3!#J^<prod!#V`-!#OO5!u0F9csr_slice!sRF!sN$_get!#EGD!#S}$0!}uKfcsr!tOLse!#RdA5bv_or!w%J!#Bbq3!#RCqif!#3lvfcsr!unq!~^OG!sRNH!}`G4ffmt!#[{Gf!#Z4C3Sem7nan_box!#XRqfs!#T$B!uq0I!sRNJ!#5#Gfmaop!#P>CFpu5rmod!}vEFpu>!sP$_of_field!#:,;4lan!sD=6shiftr!#]M?!#9z<!#5b$!#N`E7unbox_s!uME6fp_neg!#4BEfp_format!vtE6fflags!vuG6fp_fma!tNE6fwrit!#7dE6accrue!{9h?!{9,!tL%!#?k;lo!#7~E6c!#8OFFpu;!v_%_bits!|'NK!#FeGfari!#>,E!wc&add!sOIsub!sOImul!sOI!#J-PL!s{E7fp_sqr!#4JNM!vqIsgn!#AxH8sgnj_val!#nTh!z^'!uHNN!uHG9fminmax!y>I9fp_!sV%!tVNO!vxIcmp!tSI5fp_eq!sNIlt!sNJe!uGNP!uGG7fcvt_ty0!#f0G!#>-$1!sQM2!uNE:fp_convert!xHIof_in!sRJto!sRMencode!#Ss;3fst!#Il+6Floats9Spec!s1$:spec_float!y4G<round_scaled!#U7<andb!#83;7testbi!uUF8int_wrap!#9#<sub!#>dAl!v9=snd!zWNQ!|xImvdir0!#m`NR!v$Ffp_clas!#:eNS".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition regs_eqv (R R' : bvmap 5 word) : Prop := forall r, reg_get R r = reg_get R' r.
(* [comment removed for export] *)
Definition regs_eqv0 (R R' : bvmap 5 word) : Prop := forall r, is_x0 r = false -> reg_get R r = reg_get R' r.

Lemma regs_eqv_refl : forall R, regs_eqv R R.
Proof. intros R r. reflexivity. Qed.
Lemma regs_eqv_sym : forall R R', regs_eqv R R' -> regs_eqv R' R.
Proof. intros R R' H r. symmetry. apply H. Qed.
Lemma regs_eqv_trans : forall R1 R2 R3, regs_eqv R1 R2 -> regs_eqv R2 R3 -> regs_eqv R1 R3.
Proof. intros R1 R2 R3 H1 H2 r. etransitivity; [apply H1|apply H2]. Qed.
Lemma regs_eqv0_refl : forall R, regs_eqv0 R R.
Proof. intros R r _. reflexivity. Qed.
Lemma regs_eqv0_sym : forall R R', regs_eqv0 R R' -> regs_eqv0 R' R.
Proof. intros R R' H r Hr. symmetry. apply H, Hr. Qed.
Lemma regs_eqv0_trans : forall R1 R2 R3, regs_eqv0 R1 R2 -> regs_eqv0 R2 R3 -> regs_eqv0 R1 R3.
Proof. intros R1 R2 R3 H1 H2 r Hr. etransitivity; [apply H1, Hr|apply H2, Hr]. Qed.
Lemma regs_eqv_eqv0 : forall R R', regs_eqv R R' -> regs_eqv0 R R'.
Proof. intros R R' H r _. apply H. Qed.
(* [comment removed for export] *)
Lemma rget_if_eqv0 : forall R R', regs_eqv0 R R' -> forall r,
  (if is_x0 r then w0 else reg_get R r) = (if is_x0 r then w0 else reg_get R' r).
Proof. intros R R' H r. destruct (is_x0 r) eqn:E; [reflexivity| apply H, E]. Qed.
Lemma is_x0_lit : forall z, (1 <= z < 32)%Z -> is_x0 (Z_to_bv 5 z) = false.
Proof. intros z Hz. unfold is_x0. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.pow_pos Pos.iter Z.mul Pos.mul]. rewrite Z.mod_small by lia. apply Z.eqb_neq. lia. Qed.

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
Lemma regs_eqv0_set : forall R R' (k : reg) v,
  regs_eqv0 R R' -> regs_eqv0 (bvmap_set k v R) (bvmap_set k v R').
Proof. intros R R' k v H r Hr. rewrite !reg_get_set. destruct (bv_eqb k r); [reflexivity|apply H, Hr]. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition core_eqv (c c' : core) : Prop :=
  regs_eqv0 (c_regs c) (c_regs c') /\ regs_eqv (c_fregs c) (c_fregs c') /\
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

Lemma core_eqv_mk : forall R R' F F' pc fc rv, regs_eqv0 R R' -> regs_eqv F F' ->
  core_eqv (Core R F pc fc rv) (Core R' F' pc fc rv).
Proof. intros. repeat split; assumption. Qed.

Local Ltac core_tac :=
  unfold core_eqv, rset, fset, with_regs, with_fregs, with_pc, with_fcsr, with_resv,
         accrue, fwrite, inval_resv in *; simpl in *.

Lemma core_eqv_rset : forall r v c c', core_eqv c c' -> core_eqv (rset r v c) (rset r v c').
Proof.
  intros r v [R F p f s] [R' F' p' f' s'] H. core_tac. destruct H as (HR & HF & -> & -> & ->).
  destruct (is_x0 r); simpl; repeat split; auto using regs_eqv0_set.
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
  regs_eqv0 R R' -> regs_eqv F F' ->
  eff_eqv (exec sz i (Core R F pc fc rv)) (exec sz i (Core R' F' pc fc rv)).
Proof.
  ltac2:(KReplay.run1z (kr_t_RegsEqv0 ()) [] "#+F9p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q!s%,=Q!sw&!sO$?O1S1@g003LS1AQ1=O1Q1=g003nS1Bg004Zf8f7O2g005if7f6O2Q!s?$77S1Cg008FS1Df4f0g008mS1Ef;f9f7f6f5O5O3Q!sC%Q1Ef:f8!s>,O2f2!tX$5O1S1FQ!u\0!uu$G!uU%HO1S1Ig009VS1Jg00:eS1Kf1g00;LS1LQ1?Q1<g00<7!s1$H!sn-1!vC+M!s,%N!tu$<_S1OQ1Ng00=ES1PO2O5O3S1QQ1Ef>f<g00=cS1RQ1<f:f7O3S1Sf9f8O5S1TO3Q1Kf1Q!sT%=f;Q!sC,UO3g00>HS1V!sH&TQ1Ug00?[S1Wf>f=f<!sW+f5f4O9S1X!vE%CQ1Df7g00@lf1f0O2S1Y!t^&f:!t/'Z!vo%7Q!sB%=f;!sB,[O3O2ei203immpB0120i212rd!s2$1!s{%Q1FQ1IQ1J!u;&!uZ%Q1QO3S1\Q!uU-\Q1UO3Q!u@%\!u@%Q!t{4AX!t{']Q!tl-]Q!t]&!tV%!tP4!x[%1Q!xS'^O1!tb,S!um&!tl,LQ1^Q1<f0O3O3S1_!ui'`!t|+S!wS+!sC+a!u4+SQ1`Q1aQ!wI/_!wI,!uI2BD!uI'b!uI/b!uIB!uL%NO1S1cg00C0S1d!|Y%CNS1e!s1&nS1ff1O1g00DVS1gg00E;S1hf?f1O2S1in010!s#$20000S1j!}h$Cg00EeS1kQ1Kf3!v7&=f:O3S1lQ1EfAf?g00FMS1mQ1!vX'0!vX$NQ1<f1O3S1nO3S1og00G2S1p!|D%GWS1qO2S1rO3f<f;!}R$1Q!t8+!t+$@f>Q!t#-Q!uE$Q1ff2O1Q1gQ1hf@f2O2S1s!u63tQ1nO3Q!t,1O2i221b!vb$2!xg&2!u'&<f9O3S1u!tF8j!uH,0O3S1v!t%&S1wf;f:O5S1x!y&%2Q!si%?f=Q!sC,y!y&%!sC%xQ1yQ1Wf@f?f>!sM+f7f6!y&'!u]'1!u]-!wm$z!u]3{g00H<S1|!st$7f1O4S1}O6!yn&9g00INf2!yF$3S1~!uT&f<!th&20!z#%9Q!sB%?!zf%!sB%1!z6-i233rs1!s3$3!zC&!s}&g00J:!zJ-!|p%!#5P$2!wp$d!uF$!x'5A!x'$23!uL224!z;%!x|$EfCfAQ!{/'JlS25!#8#$!su5C!su%6!su37O!zy'?Q1LQ22!zX&O3S28!s@'f<O3S29!sb1f>f=O5!zV&EfBf@!tF&25f4!tQ,3!tQ+Bf3O2!tN3:!t{7B!t{%;!sS3<O3Q28Q!tX;S2=O2!{#'!vv1!yD,A!yD$2>!t&3?!vv9!uD%2:f0!tJAQ!tJ/J!v/43Q24Q2?!w3+>!w3,0O3!s=,f;O3S2@!tk3Af=f<O5!#3\%Q!s6,WfBfAf@!s:+f9f8O9!|69B!up%B!t'3CQ1|!sm$9!|1$2DO6Q2<!s;,2O4S2E!|F+;g00K[f3!{I&4S2F!ue&!#7p$O5S2G!|H%;Q!sB%A!~+%!sB%H!|H043rs!vV%4!|N%i251c!s1$5!t2,g00LGS2I!uM$!|[%c!xQ=C!u_%J!u_3K!xQ&2Ig00M3S2Lf5g00M[S2M!}Q$8O1S2NQ1oQ16Q2NO1S2O!#6u%!{8&f5!x#$!#5D'2Pg00NCS2Q!s;/Ri263sgnn01126!tO,SQ1EfFfD!x\&Bf?O3S2TfAf@O5S2UO3O1i271v!uv$7S2VO3Q!tj&9O1S2W!tj'WO1S2X!tj8W!tU+YQ2Q!s6/Z!t^3[Q!tB%!t='\!t=&?!t5$@!t,71?!su+]Q2Q!s6/^!t,3_!t,2`!t,&<!t,$=!t,'f0!sN2aO3i282sz!sw$8000401!s$%Q2IQ2Lf5Q2M!w7$!#;A:D!#3H$b!xq1Q1nO3S2cQ!xE-!w[%EfCQ!wO,d!t\,O3S2e!t<$WQ2cQ!w:-2[Q!sO3f!v\&2c!v\/2_!sO4g!u~&2c!u~2!sN2h!ux5!#3l'2I!{2%Q2Lf0!v-&2cQ!yJ'!t~&!xA,2cQ!wH-2cQ2aO3!w$<0Q2eQ2fQ2gQ!tT9f4g00NnS2i!wO,2KQ1vO3S2j!w$,!#49%f4Q2PQ2R!y:3k!wD'!{y%Af>O3S2lf@f?O5S2mO3S2n!v1'!s|/!s`%DfBQ!sT,oO3S2p!sT0JQ2nQ2pQ1V!sZ%2mQ2oQ1WfEfDfC!sd+f<f;O9S2qO5O!#=Y$7O5Q2i!ve$j!xe,!uD-YQ!|_5rQ!u$%s!tR,!s`,2rQ!tp%t!sD0JQ2sQ2t!tp&r!tp&!tX51?Q2j!yn,!tX-]Q!}25u!tX&v!t:+!s`-2u!tX&w!sD0JQ2vQ2w!tX&u!tX=<!tX$!zw'3f0!t;&x!su,!sC0!t:$y!sC0JQ2xQ2y!t:$!sf$!t95i291m!uN$901!z_-!#8@5D!#8@$!#D122{Q1|!xV$;!#:y$|!#:d'=g00P=f4!#9Z'5S2}!yh&!#ET$O5S2~!#:f$=Q!sB%C!#<Z$!sB$30!#K@2!#D%%i2:6signe!#OK$:i2;3sz!sI%;!t?/!}x$!#:k0!#Cd'!};%4g00PiS31!|q$og00QQS32!#JD$R:S33!~S$7O4Q1kg00RXS34Q1o!#@P&29!#@,$S35O2O1S36O4Q31Q!#9>$!so$Q33!{J$7O4Q!sE'1?!t;%SES37Q27O1!sA,<Q1oQ27!s7$!#3C;!t3%!~t+:!#6v$38!tA-NQ2<O4S39Q1kQ34Q38!#Aj&!u',:!u'%;O4S3<!u-&!sk0W!sk&=Q!sK%>!u4&38Q37Q2<O1S3?!sB&@!u5&38Q2<!s:&A!u85S3B!#Dr1!#DH'!uR1!uD1f0!wJ$!u@&!w5'C!w5+!u,1!sT$!sD'!t~'f0O1!s;,<Q38f0!s6$!w,6!ts-!#8U0!tj,9Q!tM2=!t@3?!t<1!v5$C!xD>0Q3<Q3>Q3@Q!vX7O2f3g00SmS3D!xk-4!#8a$3E!xk1?!vN,E!xh+@!#DR%3FO2S3GO1S3H!sL0Af?!sL-IO2S3JO1S3KQ1JQ3GQ3Jg00U<S3LQ3EQ3FQ3I!#GJ/@!#GJ+S3MO4O3S3NO6Q3D!vD$E!yr1?O4Q3HQ3KQ!sK'1?!sK$7Q2?O1S3O!sE3<Q3EQ2?!s=-!#4n52CQ!#H2&!#G}1VU!#G},3PQ!#Gn+3PQ!#G_/!s+$4!#3},;!#GS/WAS3Q!#3c3!#LQ-K!ws$WmS3R!#PA$nO3Q3!#Vg03Rf4Q2<!sB&:!#U|$!|&'!#Uw%3Rf3!t$$!xS$SQ3F!#UB&3SQ3I!#U2&!s@$Q3IQ3MO5O3!uz+!ur,X!ur0T!ur/T!ur6!#6k'<2op!s2$<!sf,Q!us,!#Sz$MO1S3U!#Su'!v$3Q!u{&2QQ3U!#R_%S3V!v0=!sB%!v0A!ss+!#^`$3W!v:/W!v:/W!v:CYA!v:/X!v:/X!v:'i2=5shamt!t]$=!vC/!v=>F!v0CK!u{=2C!u{+S3Y!#T$:0!#T$,0O2S3Z!#=;13[!tI6Q2!vV$!tI'!t,/!w,23[O3S3\!v{/\!v{/\!v{1!tf6B!tf%]!tf3^!#Ra+!w>$_O6!wb7m!wb/`!wb/`!zv04!wY@!#R42j!v32!#js,ZYS3ag00[AS3b!#9/&!#_j%?!zy%c!#VR$!#6/$1l!#`t$S3d!x60!sy'Q3aQ!so$Q1tO1Q!sc,@f>!sc-e!{T8!sk6j!t]/!{c$O3S3f!sx+u!#_&%3g!wx+!sC$?f=!sC-h!x0+fQ3gQ3h!#aM/u!#aM+S3i!xH%{Q!#`l1[m!#`l'3jQ!#`]+3jQ!#`N/!w_/!sX'!|2G!ur-f4!wO'2QQ15!wO+k!vj$!|O2!s^2?Q!sM':!w%Cf3Q3O!t1,!v{+l!{e/l!{e/l!#3bB\Y!z~/m!z~/m!z~0!#3Yc!vM837Q2KO1S3n!vHI7Q2CO1S3o!vP-S3p!#4+1!#3Z3!so6f0O1!tB/!sk/!w@;37Q3[O1S3q!w>%r!w>/r!w>/r!w>13^Q!#3F9]E!wF/s!wF/s!#3FN!#;/$7O1O1S3tQ!s%%!wV&J!#S1&!#Sk$@f=O3S3u!#L8&v!#JN&!s9,wQ1W!#S#$!s=+!}O$9S3xO!#qP&=g00^1!#MZ/3yQ!#MK+3yQ!#M<-!#=I'>4suc!#`r$>i2?4pr!#MB%?i2@2f!#v#$@!#MA/!#5u+J!~l&3i!tV+9g00^]!~J,z!~J/z!~JEg00_IQ!#{T$!vA&6f!xN${f5f4O5S3|Q1Ef9f7Q!s9,}O2!tN&3g00`XS3~!sj&f6!sJ&4!tU&3Q!sB%!#|r%!sB%!td%g00aDQ3|Q!sv2bSS42Q!sg,42Q!sX,c?S43!|~Cg00ckS44Q1<!#=a&4!|n3!sD&!#=d%4!|^'45!|^C!s_,!~\%!s}%!s^/!|Q&!sO%!#=@&4S46!|A-46!|A-!s@$!|AHd!#DY-47!|A-47!|AN!vaE!~_,44Q1?!#4d,nO4!#4\=!sT+?Q3o!sP%!vw&8!#4WK!sj/!#4Z$!t@-!sn/!#4Z2!s_%!#4]$qO4O3S49!w:/9!w:/9!w:Ke!#EY-4:!w:/:!w:Mg00emS4;Q1e!#l9,!#D_:Cf0!#s734<!vO'eQ2Lg00fZS4=g00g8S4>f5f0O2O1g00gfS4?Q!#b;$!#Oe$O5S4@O1Q4;!#gi'1?f0!#^W$g00hNS4Ag00i:S4BQ1=f1O2S4C!w^%2]Q2UO3S4DO2!#ex+!#d{$f0!tb$kQ4AQ!sV&!#iJ%S4E!sU/i2A2wdn0112A!uH$101!uV01!uM%Q4=Q4>f5Q2{O2O1Q!u?%D!#Q~&O5S4F!u?3Q2{!#`q%4AQ!u6$!#j66Ef2O2S4G!vt3HO2S4I!ua,dO3S4JO2S4K!#k^'4L!#gd+{!uh-I!uh+!s\$MO2S4N!s\,O!#h4%!uh:!{/+!uj%4Q4<!uj$!y8&!xW&f0!u{&F!u}'O5S4P!u{+6!u{&4H!u{<!#z#+Ff3O2S4Q!u{1O2S4RQ!#kx$]Q1EfGfE!#8\%Cf@O3S4SfBfAO5S4TO3!xE/S4U!v6&4H!v6-!ss%f0Q!sV5V!xrE!uh+E!#<t$!uh%W!uhA!u60FfDQ!u&,X!tR3Y!u&A!sV4Z!x4Af0g00i\S4[Q4@Q4FO2Q4;Q1C!t}&0Q4UQ!un3!sB,YQ!t-3O2f!#im'!{@/IQ4DO2S4\!#gu'4L!#i4%4\Q4Kg00jkS4]!sP%Q4J!#iE%]Q2UQ2dQ1WfF!#lk$!#rO%f=f<O9S4^O5O4!#i_4!{P14EO2S4_!tJ,O!sE$JQ4_Q4NQ!tE&EQ4M!#iP'!tD$!t+3i2B1a!ug$B01!vo+122!s4$001pB2122!#5l6D!#5l4!#i\+0O4!#iY/lC!#B}/4`!#B},4`!#B}8C2rl!s2$Ci2D2aq!s2$Di2E1w!s1$E!#Bx/!#7s2F!#}-<E!#6P$a!#4'2b!#7y-!~f&6!#7o$S4c!{m&G!{o'O5S4dO1S4e!sW&1A!t>%fAg00loS4fg00mLS4g!#Yt$2S4hQ!s3%!tN$iO2g00n6S4ji2F1xi2G1rn10112F00021012G00!z[%Q2Li2H1kpB112Hf6!#dn$f0Q37!uY7Gf1!#:Q4kO1O3!#e>$f0Q4k!#5g/!x,$!#>;&gQ4Ag00nVS4lQ1=O1S4mQ4TO2!#>|$n!~\3!#:\$!ta%1f!so'4Q1q!zn$mQ1EfHfF!#4u%DfAO3S4ofCfBO5S4pO2S4q!t%%rO4!~I'!#:s-!u'%1f0Q!sH/!}`1i2I2ok!s:$I!#5$>!xH'!#:66F!#:6$!$9a24t!xs%u!#8L,!xs+vO1!xp4Q4fQ!x\'!#8I6G!#8I$w!t63xO2O2Q4j!xu/1!xu$S4y!xx+!xs1Q4t!xt:F!z#%!#t=24{!xw,Q4tQ4{!vi3!xx1Q4mQ4X!xk%!#8F4t!xi+Q4x!xj:GfEQ!x^,|O2S4}!x^%~!x^3!sw$!x_&!sw%!sJ/!#8J3!xZ<S50!#aADE!#4r6!~b/uQ!~=+!wFB!#Tu$!vs+f0!|l4!|E5!v[5!{f5!v-6r!v-WQ!v--!#C]&4b!#@q>H!{M'O5S51!{K5B!{K94!v|+Hf4O2S5!#46253!{K=54!w'37!v=+!{K0!}i,Gf2!#5A355O1S56!wV,xQ55!vL3S57!zk,gQ4qO3S58O1S59!wo+7!wo'x!wo,53!{L+5!{L0IfG!#58%EfBO3S5:fDfCO5S5;O2S5<O3S5=O1S5>!x/'S5?!xV,x!xV,!t1$!sM/@!xYP!x61G!$,:&O5S5A!x6+54Q!uw2}O3S5BO1S5C!uwYHfFQ!uk,DO2S5EO3S5FO1S5G!uD,H!uk>!sM-I!ukOO2f0Q4[Q4dQ4vO2Q4y!{>6!yq18!uF+!yq0!#7L+Hf3O2S5!$<o25KO1O3S5L!u/+Q5KO3S5M!yw3N!vE,gQ5<O3O1S5O!v{+8!v{&53!v{,!tU+5!tU+If5!{H5P!wJ+6!wJ0JfH!zC&FfCO3S5QfEfDO5S5R!#=U%5S!#3F+S5T!wP&53!wP-Pf0Q!sM1U!wP?!w#+!ug2E!t>%V!ug@!u@<IfGQ!u4,W!u4'X!te/Y!u4<!sM0Z!u4?!yP%!#JB+!y7,0Q5LQ!xD5[Q!x2$5[Q5VO1O2f7!#}&%4xQ56Q59Q5CQ1JQ58Q5BQ1V!#3f&Q4}Q4]Q4mQ4pQ4|Q1WfHfGfF!#;c'f?f>O9O4O5O3S5\!#}c'4xQ55!s~&5\!#}c%!#I#'Q!#LN05TQ!wt3!sB,YQ5!#LN47!#LN%4xQ5?Q5H!wb$D!~H+5>Q5G!uF$=Q5FQ1V!~T%5<Q5E!uF&5;Q5DQ1WfI!uH%!~d&f@f?O9S5]!uI'^O6!w[&!#LF&4xQ5@Q5I!x,$D!#5R,Q5GQ!sV/!uj1!s4$2!s4'!#Kk$!s:-!#L#?F!#L#8FfEf=!#L#%4{!s8,1!#L9,?g00o8f5!#K@,6S5_Q4P!#L;$?Q5_Q4W!#\t>C!s+$D!s+$E!sp1g00odQ!#L7:4k!#@%0!#KW&I!#8/&O5S5`O1S5aQ!#Hk<g010PS5bQ1?f8!#J]1!#<B+J!#<B6cO1!$/S$!#U2&34f1Q5RO2S5dO3O1O4i2J3ol!#jc$J!#I87Q5bQ1<!tI$5c!su,f0Q!sj'!sc'!}i4!t[,!#I?EH!u87eO2O1S5f!#@o,!vX+g!#B{35e!#7<5!#8k+I!$U]55hQ!vyCI!tg7iO1O4S5j!v|1Q5hQ5WO2S5kO3S5lO1S5m!v?'S5n!#<4'5e!#5T,h!w%/iO4S5o!w+/!sq$pO1S5q!sq,r!w5AS5s!#GrDG!#GrA5fQ!zX3!w%0!vZ2f1!z,5!sJ$!z-$tO3S5uO1S5v!yH,!v+Bf1!z-1!sj$wO1S5x!z4J!u}-!#Gi'k!#Gi>J!yz'O5!#B035h!yu6!#Gc+Jf4!y>5y!vA&9!yu2!zT,J!zT7z!yu%{!#=3'!vl&yQ1EfKfI!#>o%GfDO3S5|fFfEO5S5}O2S5~!}L1S60!w,'h!w,-!tg%<!tg$5zO4S6!#PR&5f0Q!sk52!~<E!vc+I!#;j$!vcD5yQ!uY:JfHQ!uM+63O2S64!t`35!uM9!u>0!s\56!u>?!#Ei&5`Q5g!#bf360Q!u}3!sB,5Q!t%3O2f6!#=>%!|D3jQ!{l,Q5n!#=U,!sC&Q5mQ1JQ5uQ5l!#?v$2]Q5tQ5kQ3L!|c%Q5WQ1WfJ!#=X$!#BV%fAf@O9S67O4S68O5O3!#=V3!|{3oQ!|\,Q5rQ!#=m+!sC&Q5q!tZ$wQ5p!tZ$!}A$Q5kQ!t03!#>0;!#=t?H!#=t8HfGf?!#bu&!s\'!#Xx+H!#^n4!s\,!#>@-Ag011:!#|+$!#=P'7S69Q51!#>B$AQ69Q5A!#>BK!s+$<!sx3g011fS6:!$#X,!#xi1eQ2Lg012RS6;Q6:Q1ef4g013FS6<Q4!#9l&O1S6=Q6=!v]$<0003!uY%f1O2S6>g013fS6!|v$C!$cf&O5S6@O1Q1Ag014NS6!s-$nS6BQ6BO2S6C!tI%5LS6D!vc$6AQ!sC$!z|%!#IC%g0168S6EfA!$%G%6FQ1eg016dS6G!u%&7Q!t|+5!t|%HQ6H!t|3S6Ig017MS6Jg0189S6K!s|%!sl$=f7f3g018eS6LQ1<Q6Ff3O3!$r=%6FQ1pQ1<f3O2!#8-%!t$-O4Q2UO2Q2Ui2K6writes!sJ$K!}/&0O3O1i2L1pi2M2loi2N3lenn200112L00012112M12Ng019IS6MQ35O1S6N!#X-1L00!#@T76>Q!wG%!$T_%!wG%O!wG$Q!w2$Q!w,?!uW$eQ6GQ6IQ6JQ!v93Q!#P`5Ef5O2S6P!#8w16QQ!v_'Q6Q!v`4Q6Q!va61O4Q2dO2Q2d!vW5!vE7Q6MQ3:O1S6R!v@C!#<]'!{I+3!yF,1!yF%SQ6S!{D40O2!#=&46?Q2~O1S6T!vx02!vx:7Q6EfB!zz'U!w''!tU$8!tU,6!tU%VQ6V!zu5W!wX&B!wX-8!wX,6!#K[,6O2S6X!wX3Y!wX'UQ6Y!wX,U!wX'Y!wX9S6ZQ4TO2Q4T!w[NvO1S6[!zuI!vn%30O1S6\!vnK!vc+!v6%ZQ4XO2Q4X!trNwO1S6]!yOEf0g01:1Q6@Q6OO2S6^!|T'!tz$O1S6_!u,&1C!u6+f0!u188Q6EfC!xy'`!xy09!xy,!$:T$6aQ6a!xy5b!xy&C!xy-9!xy,7!#Go,7O2S6c!xy3d!xy'`Q6d!xy,`!xy'd!xy;eQ4pO2Q4p!w,M2mO1S6f!w,5!vHF!v=+!uh%eQ4|O2Q4|!tLNoO1S6g!tL5O2f0Q6C!tH,1C!tT89Q6EfD!wv'h!wv0:!wv,8!wv%iQ6i!wv5j!wv&D!wv-!$}|,8!#>z,8O2S6k!wv3l!wv'hQ6l!wv,h!wv'l!wv;mQ5;O2Q5;!vPK!ux9!um+!u@%mQ5DO2Q5D!s|I!w1%!w'%JQ1Kf:Q6EfE!vr'n!vr0;!vr,9!vr%oQ6o!vr5p!vr&E!vr-;!vr,9!#S+,9!#L536q!vo'nQ6q!vo,n!vo'q!vo;r!#PD$6sQ5R!ut1S6t!$9G$:Q!uI,!tt%r!#T&$6uQ5W!s[3v!$9o$!s[$6tQ6vg01;@S6w!sc$sQ6u!#Gy$g01<QS6x!st$RQ5WQ67O4Q67O7O5O3i2O2!$jp%Oi2P1z!s1$P!w&$2!w[+1!w[%P12P!sF$Lf0O1g01=iS6yQ3vQ3wO2S6zi2Q1o!|B%Q01!|B+pB212Q!u8$!#Ge2!$;e31?8!$;e,6{!$;e,6{!$Z@+R3csr!tZ$R!#FZ3!$@$-!#F=-!#=X34fQ4gQ15f1O2Q1PO2O1S6|Q6|!yM3!#=c9T!#9kS!#=P/!tM+6!tM-}Q6}!zt5~!#=[7!$Qt%<f6O3S70!#=>+70!#=>470!zZ:71!#=>R!#=6M!#=-T!ua$71!#=-R!#<~GQ!#<q+!#<iP!#<^8!x/+7!x/,72Q72!x/473!#<i7!x/+7O3S74!#<L+74!#<L474!x/;5!#<LR!#<D`!uC%75!#<DR!#<<`!#<18!wI+8!wI-6Q76!wI57!#<<7!wI+8O3S78!#;w+78!#;w478!wI;9!#;wp!t{%79!#;wd!#;l8!vU+9!vU-:Q7:!vU5;!#;w7!vU+9O3S7<!#;]+7<!#;]47<!vU;=!#;]$7>!#;]47?!#;]3!tZ%7=!#;]$7@!#;]47A!#;],7?Q7AQ6wQ7;Q7>Q7@!#;G&x!sj$!#;S4!#;M$!#;HLQ6z!#;3O!#;',d!#;',7B!#;',7B!$Oj/Ri2S4u!%Qi&S!#;+8g01@PS7C!#ZH;7!~7$4!#c8%!%9H&g01A;S7Df4g01AbS7E!$T@$vO!%8P+7FO!%8x37!%WZ$!sN1GO3i2T3fmt!uq$T!wY&1!tJ3!$zi$!$u`$S7!$H@&7Df4Q!tN'wO!%6x-7I!tN&7H!tN2!sN2J!tG1!#Tg'7C!uy,!#g`$?Q7HQ!uP-7HQ7G!z_&!u/30Q7IQ!t&5f3!#d8%!uG&!$w]%7K!uG,3!uG+5O3S7L!%1'+!sH5:O3S7M!sH0JQ7LQ7Mg01BLS7N!su/Q3:Q1W!$L;&!%'m%f:f9O9S7O!%3&57K!vY,3f0!t`&P!t>,!sC0!t[$Q!sC0JQ7PQ7QQ7N!sf&Q3:Q!t91i2U1f!vE$U!#~U'!#Cd4C_!{_/R!{_/R!$z:<!s+$T!#C],!{R64!{R/!$%w+!%0U+Q37Q23!$;%,1oQ23!xe436O1!sk;!%/4$1sO1O3S7S!sn&38Q1sO3S7T!sq3;O1S7U!#tg2i!txA!%-A'!tw+38!$<z'!t'-CO1Q!t'-!{M-!$+m-7SQ!tf3S7V!sd&V!tq$!{4$!%&q-1iO1!%&n71i!%&n2!xZ,1zf8f1O1!%&m61DK!xe/W!xe/W!%&mAT!#5>/E7S7X!xm-!s%%!%T}'!%cV$7YO1S7Z!w6'hfEf3O2S7!$aX'Ag01EcS7\!#gl$FMS7]Q4gQ7Yf1O2S7^g01G>S7_g01G\S7`Q4gQ1?fDO2g01H<S7a!%e]$7bO2Q7a!tJ$!tM'O1S7cO2O2S7d!#=~-Q7XQ6Cf8g01HZS7e!s?&7CQ6Bf7!t0%g01I:S7!#b8$2S7gQ4i!x'-000S7h!sY1Q7fQ5JO1O2!$@U%5JO2!sZ3iO4Q!t@,hg01IdS7jg01JMS7kf7O1Q7iO2S7l!sP0jQ!sC'hO2S7mQ!sp2mQ7l!%4V%<!%4V/!un$g01K9S7n!w+%KdS7oQ7kf9O1f2f1!u=&9!u=,1hfJf6O2S7p!uF-7p!uF3!$o-$kg01LMS7qf;f:f1g01M6S7rf0Q1EfNfL!#yI%JfGO3S7sfIfHO5S7tO2S7uO!x+$vi2V2fl!#=|%F00012012712VS7wi2W2a'i2X2z'!sI0112W12XQ6MQ5!~A$xi2Y2md!#F^1Y!#G|$!y|$Q!xz9Q!xu9!v'&Gf5O2S7y!v'/y!xK5z!sc54w!sZ-4w!sZ5{!x50z!xX/{O2S7|!xu:zO2S7}Q!sf2}Q7|!xu7S7~!ul&!xs$Q!xnEI!xn$80!u5-80!xn:Q!xi'Q!xd'MfKQ!xX+81O2S82O4!#GS'!xO0!x@<DO1S83!x:5S84!#7p14a!#3W'!xTKzQ7h!wA3m!vj3h!s73m!|r87w!u:87x!zF6!u25G!u2C!x%Of3O!w4$5!wz%f3O2S86!w|67v!wRL!u>C!#7Y'0O2S87Q7_Q!#7O'CO2Q!#7B$cO2O2!u[%!#k?$7\!ul/!#RL0!ww&9!}M38!zb0H!zb%8!zb/8!|q489!sc552!#7N-2!sZ5:!xh/89!}0&8O1Q8:O2S8;!}M5!sC$9O2S8<Q!sf2<Q8;!}M88=!xJ6:!xJ0:!#7=17O2S8>!ui/>!}M7S8?!}P&<f;!}P-OfM!#76%KfHO3S8@fJfIO5O2S8A!}YTRO1S8B!#6m=!xE2!uf2!tr:NfLQ!tf/C!tfTWO1S8D!tf5O2f0Q7\!tV$!#X;>!w[5<O1f4!w[+<!w[0Lf!xe$E!w[/E!w[9F!ug&>f=!ug-QfO!w[&MfJO3S8GfLfK!us%H!usQ!u=<!tI:PfNQ!t=/I!t=O!#X6,!vD%=O1f5!vD+=!vD0Mf!|H$!#AX-8J!#9H7!u,'O2S8K!u;,!wl+!uG$!#ZL$7qfAf@!uF-TfR!vi&PfMO3S8LfOfNO5O!#9v;!s{FSfQQ!soE!v+'7nQ1JQ7qfBfA!sk-UfS!th&QfNO3S8MfPfOO5S8NO2S8OO4!sZ5TfRQ!sN,PO2S8QO4g01M_S8R!sS&8OQ8QQ6xQ1O!#F8$O4S8S!wB%g01OQS8TQ8PO1O2g01P:S8Uf0O1O2O2Q8NQ8PQ1WfUfTfS!t<+!x~$9O4O6!#Pf%Ui2Z2z!#Of$Z!#Z1;UpB212L!sL$!#Z]E!sR+G!#Zc$y!$Oc$O2S8V!#Zn1G!#Zn&Q4sf>f2O1O6Q4zf>!#LX%4Qf>f3!s1$!$6[+Ph!$6[38W!$6[,8W!$6[&i2[2r!#Zy$[i2\3rs!um%\!#Lt3!#Ra%!s+$!$6h6QTS8!#M-0!#Ln'26!#>$3]Q7^!#;v/B!#;v0S8Y!}{1XQ8Kf7g01RAS8ZQ7kf6O1f0!}#&6Q!#Ko68[!sE+!}F+4Q!#En-Q!#;G4\!y}$RjS8]!t4,8[Q!s?&SSS8^!s?7T<S8_!s?4!#Ak5!|v%8f7!{U'5RO2S8`O4O1S8a!}`9MQ4TO1S8b!#IX>!vR9Q!vM7!#4N-Ef4O2S8c!#4N-c!v75d!sc57[!#J7-[!sZ5eO4Q!vf0dQ!s:%^!s:6_!s:4!v\HWO2S8f!#5;<MQ4XO1S8g!#Gw6h!#Ek12J!zi3!vsF8dQ8[!u`6[!u`6[!u`6[!u`8!xy:!xq8!u>-7]Q!#Ea1A!#EaS!ua/8!ua&7!yV-!#P30Ff5O2S8i!#HO$j!yY'iO2S8k!y$3l!si:!zA$m!zA/m!ye5n!w'+!t\%8lQ!s:%^!s:6_!s:4!#E^6o!yh&9f8!yh+}O2S8p!yh@pO1S8q!#D-F!vj&!t6663O2S8r!t6@|O1S8s!#CV=oQ!#>hE!#QZ4!#<~$IfFO3S8tfHfGO5S8uO2S8v!#>nO!t%1LfJQ!su,wO2S8x!#>tK!#G2%u!#>N$!s4%82O4Q8R!sB+Q82!#>/'Q!#>&&Q8TQ81!yR$!#=x,7tQ81Q1WfNfMfL!#TF'fEfD!#=x0!#=FAU!#=F64TQ4XO2!#=C;2zf<!#bj&bf<!#=N%1!$d/&1Te!$d/18y!$d/,8y!$d//[!#<{A!sp0!#<q+!#b^+i!#<nD>!#<n2z!x]/g01UQS8{Q7kf5!~g-5!#<f6O3!y2&7f6!y2'2U!#E^>N!#:t?!tX0Q!tS7!#3Q-A!#UQ$|!#3Q-|!#3Q2!tq8d!tq?R!}:7!#6q;=!#6qZ{!#=A@B!#5~$}!uS/}!uS5S8~!#;o44TO2S90!uY=[!#4}M!t-7XO2S91!t-=]!#4u=~!#4uF:f9!#7J';O2S9!#LIP!se/DO2S93!#4IK!#5<$8`!#4I$!s4&f!#4I$!sB'Q8f!#4I85W!#4I2!#~8+!#44`35Q3:!#44=!#ox,!#op+V!%r},S94!#op,94!#op/[!#3w4!#op/Vg!#Ie/!#Aw%>!#3r&k!{$$Gf4!#y_&g01WTS95Q1?f5Q7!$\_$7fQ2JO1S96O4O1Q2mO3!sV%95Q1<f5f0Q2JO4!s?$!{M21!t26Q!t,,Q2;O1S97!s1$BO1S98O4O1S99!&,[$9:!t70Q2;Q2BO4S9;!sF&<!t>3S9!&DB23Z!ud<!tX+!tP$!xi$!uW8Q2;f0!uW;!t?/J!t0&!se$2!t0,4!uW$>O1S9>Q7fQ3ZO1S9?!ub%@Q3v!t?%2!t?&4Q2>Q3ZO4S9A!sC$!tC1!t319@Q3w!sf+A!s3$!sV4g01X?S9!#c1$Gf0!uU&9!ub/;!uV6!sV+9:Q!w342f3Q7N!tQ&vQ3wQ3xO5!s9&A!s9-!s^$!#xS'O3Q3]f:!w5$6Q2Bf:!{f0=g01YM!%G,/9C!%G,,9C!%G,/!#<a<!sh-g01Z9S9D!{s?!#<90ZiS9EQ7kf4O1Q9DQ1ef5Q4jQ6<!#Ex'!#Fo$9F!#8T%4!#8T'!#3J$S9GQ4h!#GE19H!sT296!#8t'2!#w949I!$r%$7qf6f5f1Q!#8j$S9J!#6PBQ!u4-!tp397!tB,;!tB5K!sU38!sU,B!sU5L!tq3!#9U;S9M!}R;!u0<9KQ9HO4Q!uh:!sx-!s]%3!wu+4!wu7!uQ&3!uQ'>!uQ,!#hx3S9N!sU3?!sU+3Z!sU5OO4!#;iF!#@^,4pO2S9P!#;iO!se/|O2S9Q!#;iK!#>H$92!#;i$!s4&3!#;i$!sB'Q93!#;i9D!#;i3;Q5DQ5]O4S9R!#;lR!~bD[U!~b1S!~b/S!~bX\AS9T!~bB1e!zE'T!s5+O2S9Uf!sh$nS9V!z]+HQ9IO3g01]VS9W!s=5^>S9X!s=2!zN+3!#X|+!%8W$eQ1=f1Q1qQ1g!sL$7!yq,YQ90O3O1S9Z!y?;!u//9Uf5Q!tw-KQ9LO3Q!tr-!s8'X!s82!tm<9YQ91!$DB,!~82[!~8>!thBH!th4H!th4H!th6!v%:!tY-!t>%4!t>&!~y$NQ9O!t>+!s80X!s82!t>5U!uC,!uO1f!$H'&6!vE$P!vE;!sZ>Q!sZ;!}{$!tC&J!$Q}$9YQ92!$F6$!s3%3!$Ef$!s@&Q93Q9R!$;|'!}F%2!}F92!}FM^f!}F1\!}F/\!}FX_RS9]Q9]!#h[3K!#RkD@!#Rk19^!sT$C!y~$]!s2%O1f6Q4l!s0$!s-=B!#AV$`@O2S9_!s6,kO2S9`i2]1!$ED$]00060!s#-S9a!tB-a!#?$1aVS9bQ7k!#Gi$kf1O1f2!#9G%0Q8jQ!#__2!#<6'3f8!#L8%O1S9c!y`81A!yc&6BO2S9d!um,9dO1S9ef6Q4BQ9dQ7e!sM%Q6<Q7a!&yj$9fO4O2S9g!sJ34jQ!sB'h!sf:;O1S9i!sJ%j!sf7!sB&kQ4l!t[&lQ9l!va;m!u>+!#Qy3g01bCS9n!}O&f4f1f0!#<n$f5O2S9o!$1X'5!#]y3!#^|$HfEO3S9pfGfFO5S9qO2S9r!vw%s!vw7i2^4bit!sB'!$RX'612^!#fV4L00i2_2s!$X92_01!zL85!zLD9_Q9`!vJ;t!xN%!s{&9ef7Q9gQ9hQ9jQ9kQ!w-@u!w-AoS9v!w-1!#A10!$-S&7O2S9!$8F-9!$8F3!w[%1K!$m\'4ff2Q9fO!%{;,1OQ1?f1O2O3S9!#?T$!%fl$9y!$j+19zQ9r!#;A${!ww01!ww%!woLQ6MQ2UO1S9|!wt40i2`2d!x43`01!$]\4!#^6/!#3{/!~k<Q!~f>!v|+6P!vs-6P!vs4!~{2!#p[<!y9,!|i>Q!|d8Q!$wL5If7!tZ$!wZ-O2O5S9}!}18KfIQ!|},~O2S:!#]e;!x%9!$`O5!|l@!{{/!{K>Q!{FD6!#v\-6c!{=>9zQ:0!#=G31!uLR!zO$dO1S:1!zO5!zI7!#ut6:2!#ut2>!#<&2!zce85Q!$<V2O4Q!#:8<!z>G}Q!#7#8!~-L!y'~!y',f5!y&$9o!xz4!#4<b!#446!#4-J!xc-!#iN4?!#iNM!#:B67!#:B_:3!s{,:3!#5\TX!}:/X!#5\4S:!#5_+9f1Q!#xR=!xpJ!#5_@!%%5+Jf8!#5_7:!#?j+;f1Q!#wB<!y29q!{@RaQ!#>B18!#>BK:6!#5u_kO1O2S:7!wd'kO2S:8!|#3S:9!#5~%;Q9zQ8v!#5~P!v,6!|N5!|99!|`4!#p'1!zV/!zb;!yt3r!ytb!y33x!y3Qs!y3]!x[@!wj2x!wjQ!td6!#;#4!wj9!#;13!#sg,!w]'!#4Z%!${{&!uQ$!#4Z99!#4Z`:!#4N@4!#4N':7Q!{P44S:;!yC+!~XA!}i39!}iM<!#4iG6!#4i6:!#4i'Lf:!#4i8=!z\+=f1Q!$M:$S:>!z_MB!z_R!x%,8!x%a?!vr3:!vrM@!#5]G6!#Lt;Jf:O2S:A!#5f$B!w>&:AO2S:C!#5f4D!|z&=!|z$A!|zQ!w#6!$WZ4!|z9!|J7!{Y2!{$3x!{$E!zP@!yg3C!yg%E!ygMD!ygQ!xv/!xF@!wL2C!wLQ!td6Q!$`L3!wL8!#53$CQ::!#53?!#46;!zH$!#46+BQ!yx44S:FQ!}j9!|23;!|2MG!#3~C5O1f8!#3~6<!#3~'Nf<!#3~8H!y=&7f?f1Q!$U]$S:I!y=L6MQ9qO1!yBP!y#3FQ!zV9!yg-!u{?!u:3I!u:%J!u:P~!u:I!y[+F!#sf@!v`9!sK3!tq8!#s25!$U{-RfP!#_8%NfKO3S:KfMfLO5S:LO2S:MO4S:N!s]5QfOQ!sQ,OO2S:PO4S:Q!#sx$@f1Q:MQ:P!#sx8:O!#6`$R!#s{-:LQ:OQ1WfRfQfP!t-+fIfHO9S:S!$0~$i2a2f!#hI$a!s+$!#t>Ci2b2f!$xg$b!}3$:@Q9e!x{&!}c%!y+$!xu%!|$@6O1f9!|$7=!|$+Of=!|$9TQ1kQ:N!#DSM6MQ8uO1S:U!#4S5!u+H!tC&Q!tCRwO1S:V!tC5!ya$9d!t?,!#p;'!vQ=7O1f:!vQ7>!vQ+Pf>!vQ9W!}?&9!$\L/SfQ!zp&OfLO3S:XfNfMO5O2S:Y!#HTO!vW>!tI9RfPQ!t=/Z!t=O!#rN&!%;e$!|`%g01c[Q!$kM$g01dGg01ddS:[Q7ng01eL!sB&f;Q4j!$ka+!sl$g01f;f1g01fYg01g:!w&5?!w&+Qf?!w&62S:\g01geS:]f0Q7a!%#j$2!}F%]Q!sD$hB!s?'f!sZ$Q:\!so1Q1PO4O4S:^O3O2S:_Q7rg01hbQ!u>$Q:^O3S:`Q!#3X$a!$$2&@Q!sP$Q:`Q!#3G$b!$$>&!s@$:aQ:b!#3E/:RQ8UQ:`!#36/!~v'!~j%!#uhA!%<'/yQ9qQ!#cO$c!{R%!%<65!s>1U!%<:%Q!#v~$!#3T$!#LKC!#9jE!#Es+7!#Es;Kf;O2S:d!#Y>,:d!#cR4S:e!#AG%>Q9z!zy+Pf!'7/%fLfIO3S:ffKfJO5!&8c$!{&01!~}A5}!#:z6!#FO4_00!v#U!u39OfMQ!u#]63!u#9D!u#5!#<~'G!#8qUv!#As&9f!$LN:Mf=O2S:g!x2/g!x27h!u}&@Q9zQ:M!uiP!#8~]!tE1P!tEQ!#9$dv!#<S&:f!$M[:Nf>O2S:i!v`/i!v`7!&2i&A!uA$Y!yKQ!v@=!s}1Z!s}O!#8O,!u`%7O1f;!u`-!$_=0Of?O2S:k!u`/k!#nz5!$9OB1KfDQ!#wV'4!#wV$9xQ!#w73:l!}#+VfT!#34%RfOO3S:mfQfP!}3?!tF:!sz-UfSQ!snE!#F,01KfE!u2,5!u2>n!t6+WfU!u2&SfPO3S:ofRfQO5S:pO2S:q!$0-$EQ!sY-VfTQ!sM,rO2S:s!$0H$!sM$:qQ:s!#FH9rO!$;B1:pQ:rQ1WfWfVfU!t#+fNfM!&Ep&!#Eb$!s+$Of!$PBF!#:vN!#:k<!#:S,!$tX3U!#;8G!$Qr'2mQ2o!$_$>!$3-+2{Q!'St01i?!$36/:t!$36,:t!$36/!$Q|/i2c3sr!',E$ci2d3ds!'@r$d!$3D1ikS:uQ!$=d+!$9n$!&}7,:u!$OT%!$ME%!'2B17Q2>!%F~$5!yC%2Q2>!s3$!}3-1!$N,27E!%G_&!%N2$!s<$!%L\%!}k1i2e3dir!s;$e!ss&1!$Rp$!thD1zO1O3S:v!%M?$:w!sI&z!s6&x!tq1S:y!tt5oO1S:!sW'{!s>%2C!s6&|!tz1S:}!tv3S:~!%Jr2hf?f0O2S;0!w'Mf0!w&1!vI8!u31:z!%PJ$;1!u',!s6$!$H@2;3!v{4!u'/J!tk&3!t,&2Q!+$7$!w--;!tl$S;4!'&P'1Q;0!s3$!xs82Q7Df1!v}$qO1S;5!s^%!s;$3[!s^3000!to1!t_9;4!''i%!tL'I!tLA;5!sV%!tD+I!tDE9B!tJ&0!wp1:v!vz&6!yx,!s6$7!tP2!w23!su+:yQ!yS42!uY%!$Vn,;6Q!sy4!sB':wQ!{73!+3a$V!v;&!'-q'!s9&0!s9-!s^$!%P/+!tD21Q!yK3!tD,{Q!{l3!tD$7N!w%&!tD,!s9$!xM$!tD9!s41O3Q1hf@f0O2f8!{e$6!'0w'1!$`q'jX!$`q,;8!$`q,;8!$`q/!$A}4e!s`,Q!#5U11hf=!}Y%9!}Y,!xG%OQ1<g01kDS;:!#KM%!v&$Bf3Q!$WQ5O2O2Q!'J`/!sj&Q!se5!#@^->f1O2S;;!#@^,;!$Vc3!t'%!'K$61!t302!t3+2!t3,;9!t&/9!t&7S;<Q!'K5&1Q;<Q!'J}&!s3%!'?7&5!wq%>!wq$6!wq&!wi%9g01ko!w,&3S;=!'?J,;=!'?J/!$eT0!sX&i2f1!$q&$f000S21121120!s-33!s-%312041125!s1$41205112812:!sE08!sE+4112<!sB0!s4+=!s404!t02!sM;5112@12?12>!s:%!s^-0101!sT1!sb5E12D12C!s:%6!s731247!sY%!s=3!sp0R!s4,S!s4&T!u40T!uw+!su&!sE+412\12[6!s=5[!sm0[5!sH3!s7Id12c!sj+4112e!sH+3!t-,i2g2HF!xx$gi2h2H!%~v$h!s+$f!s+$8i2i2r!'~0$ii2j2f!#@y$ji2k2p!s2%ki2l2F'!s2$li2m1!sy%mi2n2R!s=%ni2o1!t+%oo").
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
  regs_eqv0 (ms_regs ms) (ms_regs ms') /\ regs_eqv (ms_fregs ms) (ms_fregs ms') /\
  ms_pc_val ms = ms_pc_val ms' /\ ms_svc_pending ms = ms_svc_pending ms' /\
  ms_resv ms = ms_resv ms' /\ ms_fcsr ms = ms_fcsr ms' /\
  ms_mem ms = ms_mem ms' /\ ms_rom ms = ms_rom ms'.

Lemma ms_eqv_refl : forall ms, ms_eqv ms ms.
Proof. intros ms. repeat split; first [apply regs_eqv0_refl | apply regs_eqv_refl]. Qed.
Lemma ms_eqv_sym : forall ms ms', ms_eqv ms ms' -> ms_eqv ms' ms.
Proof.
  intros ms ms' (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
  repeat split; auto using regs_eqv_sym, regs_eqv0_sym; congruence.
Qed.
Lemma ms_eqv_trans : forall a b c, ms_eqv a b -> ms_eqv b c -> ms_eqv a c.
Proof.
  intros a b c (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8) (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  repeat split; eauto using regs_eqv_trans, regs_eqv0_trans; congruence.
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
  - (*                                                                                              *)
    destruct (ov_read_bytes segs m a (width_bytes n)) as [bs|]; [|destruct (range_meets_vvar segs a (width_bytes n)); exact I].
    specialize (H0 (bv_extract 0 n (le_bytes_to_word bs)) m).
    destruct (interp_eff_accesses segs (k _) m) as [r| |]; destruct (interp_eff_accesses segs (k' _) m) as [r'| |];
      cbn [access_value accessed_ranges] in *; try exact H0; try contradiction.
    destruct H0 as (H1 & H2 & H3). rewrite H3. auto.
  - destruct (store_ok segs m a (width_bytes n)); [|try destruct (range_meets_vvar segs a (width_bytes n)); exact I].
    specialize (IHeff_eqv (write_to_mem m a (Z_to_le_bytes (width_bytes n) (bv_unsigned v)))).
    destruct (interp_eff_accesses segs k _) as [r| |]; destruct (interp_eff_accesses segs k' _) as [r'| |];
      cbn [access_value accessed_ranges] in *; try exact IHeff_eqv; try contradiction.
    destruct IHeff_eqv as (H1 & H2 & H3). rewrite H3. auto.
Qed.

Lemma ms_reg_eqv : forall ms ms' r, ms_eqv ms ms' -> ms_reg ms r = ms_reg ms' r.
Proof.
  intros ms ms' r (HR & _). unfold ms_reg. destruct (bv_eqb r 0) eqn:E; [reflexivity|].
  apply HR. unfold is_x0. apply Z.eqb_neq. intros Hz. apply Bool.not_true_iff_false in E. apply E.
  apply bv_eqb_eq. apply bv_eq. rewrite Hz. reflexivity.
Qed.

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
  (*                                                                                                *)
  unfold fetch_failure. destruct (vdso_text_at segs (ms_pc_val ms)); [exact I|].
  destruct (negb _); [exact I|]. destruct (_ || _)%bool; exact I.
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
Proof.
  intros ms ms' (HR & _). unfold syscall_args, ms_gpr. cbn [Z.of_nat Z.add Pos.of_succ_nat Pos.add Pos.succ].
  rewrite !HR by (apply is_x0_lit; lia). reflexivity.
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
  unfold apply_effect, set_reg; simpl. repeat split; simpl; auto using regs_eqv0_set.
Qed.

Lemma advance_past_svc_eqv : forall ms ms', ms_eqv ms ms' ->
  ms_eqv (advance_past_svc ms) (advance_past_svc ms').
Proof.
  intros [R F pc svc rv fc m ro] [R' F' pc' svc' rv' fc' m' ro']
         (HR & HF & Hpc & Hsvc & Hrv & Hfc & Hm & Hro); simpl in *; subst.
  unfold advance_past_svc, ms_pc; simpl. repeat split; auto.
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

(*                                                                                                            
   ms_eqv pair stays ms_eqv through it *)
Lemma set_reg_eqv : forall ms ms' r v, ms_eqv ms ms' -> ms_eqv (set_reg ms r v) (set_reg ms' r v).
Proof.
  intros [R F pc svc rv fc m ro] [R' F' pc' svc' rv' fc' m' ro'] r v
         (HR & HF & Hpc & Hsvc & Hrv & Hfc & Hm & Hro); simpl in *; subst.
  unfold set_reg. destruct (bv_eqb r 0); simpl; repeat split; simpl; auto using regs_eqv0_set.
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
  unfold vdso_with_mem; simpl. repeat split; simpl; auto.
Qed.

Lemma vdso_set_pc_eqv : forall ms ms' p, ms_eqv ms ms' -> ms_eqv (vdso_set_pc ms p) (vdso_set_pc ms' p).
Proof.
  intros [R F pc svc rv fc m ro] [R' F' pc' svc' rv' fc' m' ro'] p
         (HR & HF & Hpc & Hsvc & Hrv & Hfc & Hm & Hro); simpl in *; subst.
  unfold vdso_set_pc; simpl. repeat split; simpl; auto.
Qed.

Lemma ms_read_byte_eqv : forall ms ms', ms_eqv ms ms' -> ms_read_byte ms = ms_read_byte ms'.
Proof.
  intros [R F pc svc rv fc m ro] [R' F' pc' svc' rv' fc' m' ro']
         (HR & HF & Hpc & Hsvc & Hrv & Hfc & Hm & Hro); simpl in *; subst. reflexivity.
Qed.

Lemma vdso_post_eqv : forall ms ms' mo f eff, ms_eqv ms ms' ->
  ms_eqv (vdso_post segs ms mo f eff) (vdso_post segs ms' mo f eff).
Proof.
  intros ms ms' mo f eff Heqv. unfold vdso_post. cbv zeta.
  assert (Era : ms_reg ms 1 = ms_reg ms' 1) by (apply ms_reg_eqv; exact Heqv).
  assert (Esp : ms_sp ms = ms_sp ms').
  { transitivity (ms_reg ms 2); [unfold ms_reg, ms_sp; reflexivity|].
    rewrite (ms_reg_eqv ms ms' 2 Heqv). unfold ms_reg, ms_sp; reflexivity. }
  assert (Erg : vdso_read_regs ms = vdso_read_regs ms').
  { unfold vdso_read_regs. apply map_ext. intros r. apply ms_reg_eqv. exact Heqv. }
  rewrite Era, Esp, Erg, (ms_read_byte_eqv ms ms' Heqv).
  apply vdso_set_pc_eqv. apply apply_effect_eqv.
  pose proof (vdso_write_regs_eqv Vdso.vdso_caller_saved
                (Vdso.vl_regs (Vdso.vdr_draw (m_vdso mo) (Vdso.vdr_calls (m_vdso mo)) (vdso_read_regs ms')
                   (vdso_read_frame (ms_read_byte ms') (ms_sp ms' - Z_to_bv 64 (Z.of_N f)) (N.to_nat f)) (eff_ret eff)))
                ms ms' Heqv) as W.
  pose proof W as (_ & _ & _ & _ & _ & _ & Hm1 & _). rewrite Hm1.
  apply vdso_with_mem_eqv. exact W.
Qed.

Lemma sstep_eqv : forall ms ms' mo evs X, ms_eqv ms ms' ->
  sstep segs (mkCfg ms mo) evs X ->
  exists X', sstep segs (mkCfg ms' mo) evs X' /\ to_eqv X X'.
Proof.
  intros ms ms' mo evs X Heqv Hst.
  pose proof (mi_account_step_eqv ms ms' mo Heqv) as Hres.
  pose proof Heqv as (_ & _ & Hpcv & Hsvc & _ & _ & _ & _).
  assert (PCe : ms_pc ms' = ms_pc ms) by (unfold ms_pc; congruence).
  inversion Hst; subst.
  - (* [comment removed for export] *)
    match goal with H : mi_account_step _ _ _ = _ |- _ => rewrite H in Hres end.
    destruct (mi_account_step segs ms' mo) as [[ms1' mo1']| |] eqn:E; simpl in Hres; try contradiction.
    destruct Hres as [Hres <-].
    exists (SNext (mkCfg ms1' model')). split; [apply sstep_instr; auto; congruence|]. split; [exact Hres| reflexivity].
  - match goal with H : mi_account_step _ _ _ = _ |- _ => rewrite H in Hres end.
    destruct (mi_account_step segs ms' mo) as [[ms1' mo1']| |] eqn:E; simpl in Hres; try contradiction.
    exists SError. split; [apply sstep_instr_fault; auto; congruence| exact I].
  - (*                                      "                   " *)
    match goal with H : mi_account_step _ _ _ = _ |- _ => rewrite H in Hres end.
    destruct (mi_account_step segs ms' mo) as [[ms1' mo1']| |] eqn:E; simpl in Hres; try contradiction.
    exists SError. split; [apply sstep_instr_unmodeled; auto; congruence| exact I].
  - (*                                      *)
    match goal with H : mi_account_step _ _ _ = _ |- _ => rewrite H in Hres end.
    destruct (mi_account_step segs ms' mo) as [[ms1' mo1']| |] eqn:E; simpl in Hres; try contradiction.
    exists (SNext (mkCfg (vdso_post segs ms' mo (vdso_frame segs) eff) (with_vdso_bump model''))). split.
    + apply (sstep_vdso_call segs ms' mo fn n eff model' model'' evs);
        [assumption| congruence| exact E| congruence| assumption| rewrite <- (sys_input_eqv ms ms' _ Heqv); assumption
        | assumption| assumption| assumption].
    + split; [apply vdso_post_eqv; exact Heqv| reflexivity].
  - (*                                                              *)
    match goal with H : mi_account_step _ _ _ = _ |- _ => rewrite H in Hres end.
    destruct (mi_account_step segs ms' mo) as [[ms1' mo1']| |] eqn:E; simpl in Hres; try contradiction.
    exists SError. split; [|exact I].
    apply (sstep_vdso_materialization_fault segs ms' mo fn n eff model' evs0);
      [assumption| congruence| exact E| congruence| assumption| rewrite <- (sys_input_eqv ms ms' _ Heqv); assumption
      | assumption| assumption| assumption].
  - (*                                                                 *)
    match goal with H : mi_account_step _ _ _ = _ |- _ => rewrite H in Hres end.
    destruct (mi_account_step segs ms' mo) as [[ms1' mo1']| |] eqn:E; simpl in Hres; try contradiction.
    exists SError. split; [|exact I].
    apply (sstep_vdso_unmodeled segs ms' mo fn); [assumption| congruence| exact E| congruence|].
    match goal with H : vdso_call_unmodeled _ _ _ _ |- _ =>
      destruct H as [Hn | [(k & Hk & Hs) | (k & e & m1 & ev & Hk & Hs & Hr)]] end.
    * left. exact Hn.
    * right. left. exists k. split; [exact Hk|]. rewrite <- (sys_input_eqv ms ms' _ Heqv). exact Hs.
    * right. right. exists k, e, m1, ev. split; [exact Hk|]. split; [rewrite <- (sys_input_eqv ms ms' _ Heqv); exact Hs| exact Hr].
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

(* forced-only port: the same over the filtered step at memory forced-only. *)
Lemma sstep_f_eqv : forall ms ms' mo evs X, ms_eqv ms ms' ->
  sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) evs X ->
  exists X', sstep_cfg segs alloc_forced_cfg (mkCfg ms' mo) evs X' /\ to_eqv X X'.
Proof.
  intros ms ms' mo evs X Heqv Hst.
  pose proof (mi_account_step_eqv ms ms' mo Heqv) as Hres.
  pose proof Heqv as (_ & _ & Hpcv & Hsvc & _ & _ & _ & _).
  assert (PCe : ms_pc ms' = ms_pc ms) by (unfold ms_pc; congruence).
  inversion Hst; subst.
  - match goal with H : mi_account_step _ _ _ = MachineOk _ |- _ => rewrite H in Hres end.
    destruct (mi_account_step segs ms' mo) as [[ms1' mo1']| |] eqn:E; simpl in Hres; try contradiction.
    destruct Hres as [Hres <-].
    exists (SNext (mkCfg ms1' model')). split; [apply sstep_cfg_instr; auto; congruence|]. split; [exact Hres| reflexivity].
  - match goal with H : mi_account_step _ _ _ = MachineFault |- _ => rewrite H in Hres end.
    destruct (mi_account_step segs ms' mo) as [[ms1' mo1']| |] eqn:E; simpl in Hres; try contradiction.
    exists SError. split; [apply sstep_cfg_instr_fault; auto; congruence| exact I].
  - match goal with H : mi_account_step _ _ _ = MachineUnmodeled |- _ => rewrite H in Hres end.
    destruct (mi_account_step segs ms' mo) as [[ms1' mo1']| |] eqn:E; simpl in Hres; try contradiction.
    exists SError. split; [apply sstep_cfg_instr_unmodeled; auto; congruence| exact I].
  - (*                                      *)
    match goal with H : mi_account_step _ _ _ = _ |- _ => rewrite H in Hres end.
    destruct (mi_account_step segs ms' mo) as [[ms1' mo1']| |] eqn:E; simpl in Hres; try contradiction.
    exists (SNext (mkCfg (vdso_post segs ms' mo (vdso_frame segs) eff) (with_vdso_bump model''))). split.
    + apply (sstep_cfg_vdso_call segs alloc_forced_cfg ms' mo fn n eff model' model'' evs);
        [assumption| congruence| exact E| congruence| assumption| rewrite <- (sys_input_eqv ms ms' _ Heqv); assumption
        | assumption| assumption| assumption].
    + split; [apply vdso_post_eqv; exact Heqv| reflexivity].
  - (*                                                              *)
    match goal with H : mi_account_step _ _ _ = _ |- _ => rewrite H in Hres end.
    destruct (mi_account_step segs ms' mo) as [[ms1' mo1']| |] eqn:E; simpl in Hres; try contradiction.
    exists SError. split; [|exact I].
    apply (sstep_cfg_vdso_materialization_fault segs alloc_forced_cfg ms' mo fn n eff model' evs0);
      [assumption| congruence| exact E| congruence| assumption| rewrite <- (sys_input_eqv ms ms' _ Heqv); assumption
      | assumption| assumption| assumption].
  - (*                                                                 *)
    match goal with H : mi_account_step _ _ _ = _ |- _ => rewrite H in Hres end.
    destruct (mi_account_step segs ms' mo) as [[ms1' mo1']| |] eqn:E; simpl in Hres; try contradiction.
    exists SError. split; [|exact I].
    apply (sstep_cfg_vdso_unmodeled segs alloc_forced_cfg ms' mo fn); [assumption| congruence| exact E| congruence|].
    match goal with H : vdso_call_unmodeled _ _ _ _ |- _ =>
      destruct H as [Hn | [(k & Hk & Hs) | (k & e & m1 & ev & Hk & Hs & Hr)]] end.
    * left. exact Hn.
    * right. left. exists k. split; [exact Hk|]. rewrite <- (sys_input_eqv ms ms' _ Heqv). exact Hs.
    * right. right. exists k, e, m1, ev. split; [exact Hk|]. split; [rewrite <- (sys_input_eqv ms ms' _ Heqv); exact Hs| exact Hr].
  - exists (SNext (mkCfg (advance_past_svc (apply_effect ms' eff)) model'')). split.
    + apply (sstep_cfg_syscall segs alloc_forced_cfg ms' mo x8 eff model' model'' evs);
        [assumption| congruence| rewrite <- (sys_input_eqv ms ms' x8 Heqv); assumption
        | rewrite <- (sys_input_eqv ms ms' x8 Heqv); assumption| assumption| assumption].
    + split; [| reflexivity]. apply advance_past_svc_eqv, apply_effect_eqv, Heqv.
  - exists SError. split; [|exact I].
    apply (sstep_cfg_syscall_materialization_fault segs alloc_forced_cfg ms' mo x8 eff model' evs0);
      [assumption| congruence| rewrite <- (sys_input_eqv ms ms' x8 Heqv); assumption
      | rewrite <- (sys_input_eqv ms ms' x8 Heqv); assumption| assumption| assumption].
  - exists (SNext (mkCfg ms' model')). split.
    + apply (sstep_cfg_exit segs alloc_forced_cfg ms' mo x8 eff model' evs0 code);
        [assumption| congruence| rewrite <- (sys_input_eqv ms ms' x8 Heqv); assumption| assumption| assumption].
    + split; [exact Heqv| reflexivity].
  - exists (SNext (mkCfg ms' model')). split.
    + apply (sstep_cfg_killed segs alloc_forced_cfg ms' mo x8 eff model' evs0 sig);
        [assumption| congruence| rewrite <- (sys_input_eqv ms ms' x8 Heqv); assumption| assumption].
    + split; [exact Heqv| reflexivity].
  - exists SError. split; [|exact I].
    apply (sstep_cfg_syscall_unmodeled segs alloc_forced_cfg ms' mo x8);
      [assumption| congruence| rewrite <- (sys_input_eqv ms ms' x8 Heqv); assumption].
Qed.

Lemma sstep_fcfg_eqv : forall c c' evs X, cfg_eqv c c' ->
  sstep_cfg segs alloc_forced_cfg c evs X -> exists X', sstep_cfg segs alloc_forced_cfg c' evs X' /\ to_eqv X X'.
Proof.
  intros [ms mo] [ms' mo'] evs X [Hms Hmo] Hst; simpl in Hms, Hmo; subst.
  apply (sstep_f_eqv ms ms'); assumption.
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
  pose proof Hms as (_ & _ & Hpcv & Hsvc & _ & _ & _ & _).
  (*                                                                                                   *)
  assert (PCe : ms_pc ms' = ms_pc ms) by (unfold ms_pc; congruence).
  assert (STe : mi_account_step segs ms mo' = MachineUnmodeled -> mi_account_step segs ms' mo' = MachineUnmodeled).
  { intros Hstep. pose proof (mi_account_step_eqv ms ms' mo' Hms) as Hres. rewrite Hstep in Hres.
    destruct (mi_account_step segs ms' mo') as [[? ?]| |]; simpl in Hres; try contradiction. reflexivity. }
  split; [exact Hh|].
  destruct Hcase as [(Hnone & Hstep & Hv) | [(Hnone & Hstep & fn & Hv & Hu) | (x8 & Hsome & Hspec)]].
  - left. split; [congruence|]. split; [exact (STe Hstep)| congruence].
  - right. left. split; [congruence|]. split; [exact (STe Hstep)|]. exists fn. split; [congruence|].
    destruct Hu as [Hn | [(k & Hk & Hs) | (k & e & m1 & ev & Hk & Hs & Hr)]].
    + left. exact Hn.
    + right. left. exists k. split; [exact Hk|]. rewrite <- (sys_input_eqv ms ms' _ Hms). exact Hs.
    + right. right. exists k, e, m1, ev. split; [exact Hk|]. split; [rewrite <- (sys_input_eqv ms ms' _ Hms); exact Hs| exact Hr].
  - right. right. exists x8. split; [congruence|]. rewrite <- (sys_input_eqv ms ms' x8 Hms). exact Hspec.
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
