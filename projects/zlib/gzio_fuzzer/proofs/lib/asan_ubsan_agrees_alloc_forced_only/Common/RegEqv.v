(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the run's vDSO and vvar pages; page materialisation; recorded (KReplay) proofs re-proved by tactics). *)
(* Modified by Theorem Labs, 2026-11: made from projects/leptonica/bilateral_fuzzer/proofs/lib/K5/Common/RegEqv.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 5 of its 211 lines of code are new or changed and 195 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RegEqv () := KReplay.lz_vm "#$2mI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I4ELinuxProcessSemantics5Riscv5Instr5instr00!sRA3Sem4core00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only6Common6RegEqv8core_eqvI!t1|7eff_eqv00C!ufEexec!sMA7Prelude5bvmap!wZG1I!sK+4Init9Datatypes6option00K!wPJ!sq35Logic3and!wk~v8regs_eqv!v_E6c_regs!tu82eq!wJG7c_fregs!wtFc_pc!tbHfcsr!u3JsvC!u376eq_ind!skE5is_x0!xa<4bool!~m/!v?21!t0E2w!vdGreg_getK!tWA1!sFB2!yl}?!vG$_false_neq!x^FrgetK!#3/~!#3/$!wJF4rset!#3/H4sextC!#8p?9bv_conca!sNB7Z_to_bv!#9C=Z01!sjA6bv_add!xF}7ce_!v<$!t0|=ce_refl_other!#6:D3eff!xCG7with_pc!sxA!#<2/1!sRN2!sRN3!#4378!#43$_r!xQFnd!sKEnot!#3uF!u[O4!#?gF;branch_cond!#8aF<!sV&taken!t[N5!#ADGmsize!tUG8load_val!{A};ee_!t4'!u_N6!u3E9store!u4$56Stdlib6ZArith6BinInt1Z3eqb!yKA;bv_unsignedK!#@dB!#92}<ee_!uF+!tWD!~YF:inval_resv!w=N7!yvHaluop!yvG5alu64!tNN8!#9xIzext!s}N9!sRN:!uMI3!#5SH!vI%!wvF5low3!#6ON;!sRN<!sRN=!sRN>!sRN?!#@v~!#@v%!z%B!#<%'!zQO@!u-~!u-'5!u-J5!u-NA!#8yHul!~%I7mul_di!#3SNB!sRNC!t|G6awidth!#U>F!vM$0C!#J&;negb!ukE;amo_al!#8l%!tBH6!sNJ7!ym~!ym'6!t2~!t2'7!#;Z}ce_with!#Qz%!vuC9!sR+!z6ND!wuJ8!vi~!vi'8!u-NE!#=?Hmo!~<Jamo!#C$QF!tPHcsr!tPIAcsr_write_illeg!tZC!w`+3!#FeEexec_csr!x3~!x3'3!#Gq~e_!u@+!woMG!sRNH!xCG4ffmt!xBG:!}H$!#^:E!#C^&9bvmap_!#W0C!zq$nan_box!#UN~e_f!tZH4fse!#EfNI!syGg!syPJ!}EHfma!}EFFpu>rmode_of_field!#Mx;4lan!sD=6shiftr!#Z|?2I!t[D5!t[$0!#bb=prod!sF/!t660K!sdA!#YEFunbox_s!v]E6fp_neg!#:SEfp_format!u}E6fflags!x,G6fp_fma!#Rw<lor!slE;!t?%_bits!#74I!#S%}9ce_fwrite!#7m~!#7m%2!#54Eresolve_rm!sSE5frea!#k3E6!uX%!sOFaccrue!#3$MK!#H1Gfari!#3%H6fp_add!sOIsub!sOImul!sOI!#KRPL!s{E7fp_sqr!#6sNM!vqIsgn!#A;H8sgnj!#BfQN!tRG9fminmax!xHI9fp_!sV%!tVNO!v&Icmp!tSI5fp_!#pRC!sN&lt!sNJ!|>OP!uGG7fcvt_ty!#{8B!#Ap-1!sQM2!uNE:fp_convert!xHIof_in!sRJto!sRMencode!#Sy;3fst!#=7+6Floats9Spec!s1$:spec_float!y4G<round_scaled!#U=<andb!#;K;7testbi!uUF8int_wrap!#<?<sub!#A=Al!v9=snd!zWNQ!|xImvdir!zVI!t#&R!v$Ffp_class!s}NS".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Definition regs_eqv (R1 R2 : bvmap 5 word) : Prop := forall r : reg, r <> 0%bv -> reg_get R1 r = reg_get R2 r.

Lemma regs_eqv_refl : forall R, regs_eqv R R. Proof. intros R r _; reflexivity. Qed.

Lemma regs_eqv_set : forall R1 R2 (k : reg) v, regs_eqv R1 R2 -> regs_eqv (bvmap_set k v R1) (bvmap_set k v R2).
Proof.
  intros R1 R2 k v H r Hr. unfold reg_get.
  destruct (decide (k = r)) as [->|Hne].
  - rewrite !bvmap_get_set_same. reflexivity.
  - rewrite !(bvmap_get_set_other _ _ _ _ Hne). apply H, Hr.
Qed.

Lemma is_x0_false_neq : forall r : reg, is_x0 r = false -> r <> 0%bv.
Proof. intros r H Hr. subst r. discriminate H. Qed.

Definition core_eqv (c1 c2 : core) : Prop :=
  regs_eqv (c_regs c1) (c_regs c2) /\ c_fregs c1 = c_fregs c2 /\ c_pc c1 = c_pc c2
  /\ c_fcsr c1 = c_fcsr c2 /\ c_resv c1 = c_resv c2.

Inductive eff_eqv : eff -> eff -> Prop :=
| EQ_done : forall c1 c2, core_eqv c1 c2 -> eff_eqv (EDone c1) (EDone c2)
| EQ_ill : forall c1 c2, core_eqv c1 c2 -> eff_eqv (EIllegal c1) (EIllegal c2)
| EQ_dill : forall c1 c2, core_eqv c1 c2 -> eff_eqv (EDefinedIllegal c1) (EDefinedIllegal c2)
| EQ_ecall : forall c1 c2, core_eqv c1 c2 -> eff_eqv (EEcall c1) (EEcall c2)
| EQ_ebreak : forall c1 c2, core_eqv c1 c2 -> eff_eqv (EEbreak c1) (EEbreak c2)
| EQ_fault : forall c1 c2, core_eqv c1 c2 -> eff_eqv (EFault c1) (EFault c2)
| EQ_load : forall n a k1 k2, (forall v, eff_eqv (k1 v) (k2 v)) -> eff_eqv (ELoad n a k1) (ELoad n a k2)
| EQ_store : forall n a v k1 k2, eff_eqv k1 k2 -> eff_eqv (EStore n a v k1) (EStore n a v k2).

Section CoreLemmas.
  Variables c1 c2 : core.
  Hypothesis H : core_eqv c1 c2.
  Lemma ce_rget : forall r, rget c1 r = rget c2 r.
  Proof. intros r. unfold rget. destruct (is_x0 r) eqn:E; [reflexivity|]. apply (proj1 H), is_x0_false_neq, E. Qed.
  Lemma ce_fget : forall r, fget c1 r = fget c2 r.
  Proof. intros r. unfold fget. rewrite (proj1 (proj2 H)). reflexivity. Qed.
  Lemma ce_fread : forall fmt r, fread c1 fmt r = fread c2 fmt r.
  Proof. intros fmt r. unfold fread. rewrite !ce_fget. reflexivity. Qed.
  Lemma ce_pc : c_pc c1 = c_pc c2. Proof. apply H. Qed.
  Lemma ce_fcsr : c_fcsr c1 = c_fcsr c2. Proof. apply H. Qed.
  Lemma ce_resv : c_resv c1 = c_resv c2. Proof. apply H. Qed.
  Lemma ce_rm : forall rm, resolve_rm rm c1 = resolve_rm rm c2.
  Proof. intros rm. unfold resolve_rm, frm_of. rewrite ce_fcsr. reflexivity. Qed.
End CoreLemmas.

Lemma ce_refl_other : forall R1 R2 f p fc rv, regs_eqv R1 R2 -> core_eqv (Core R1 f p fc rv) (Core R2 f p fc rv).
Proof. intros. repeat split; auto. Qed.

Lemma ce_rset : forall c1 c2 r v, core_eqv c1 c2 -> core_eqv (rset r v c1) (rset r v c2).
Proof.
  intros c1 c2 r v H. unfold rset. destruct (is_x0 r); [exact H|].
  destruct H as (Hr & Hf & Hp & Hc & Hv). unfold with_regs; cbn. repeat split; auto. apply regs_eqv_set, Hr.
Qed.
Lemma ce_fset : forall c1 c2 r v, core_eqv c1 c2 -> core_eqv (fset r v c1) (fset r v c2).
Proof. intros c1 c2 r v (Hr & Hf & Hp & Hc & Hv). unfold fset, with_fregs; cbn. rewrite Hf. repeat split; auto. Qed.
Lemma ce_with_pc : forall c1 c2 p, core_eqv c1 c2 -> core_eqv (with_pc p c1) (with_pc p c2).
Proof. intros c1 c2 p (Hr & Hf & Hp & Hc & Hv). unfold with_pc; cbn. repeat split; auto. Qed.
Lemma ce_with_fcsr : forall c1 c2 p, core_eqv c1 c2 -> core_eqv (with_fcsr p c1) (with_fcsr p c2).
Proof. intros c1 c2 p (Hr & Hf & Hp & Hc & Hv). unfold with_fcsr; cbn. repeat split; auto. Qed.
Lemma ce_with_resv : forall c1 c2 p, core_eqv c1 c2 -> core_eqv (with_resv p c1) (with_resv p c2).
Proof. intros c1 c2 p (Hr & Hf & Hp & Hc & Hv). unfold with_resv; cbn. repeat split; auto. Qed.
Lemma ce_inval_resv : forall c1 c2 a, core_eqv c1 c2 -> core_eqv (inval_resv a c1) (inval_resv a c2).
Proof.
  intros c1 c2 a H. unfold inval_resv. rewrite (ce_resv _ _ H).
  destruct (c_resv c2); [destruct (Z.eqb _ _)|]; auto using ce_with_resv.
Qed.
Lemma ce_accrue : forall c1 c2 fl, core_eqv c1 c2 -> core_eqv (accrue fl c1) (accrue fl c2).
Proof. intros c1 c2 fl H. unfold accrue. rewrite (ce_fcsr _ _ H). apply ce_with_fcsr, H. Qed.
Lemma ce_fwrite : forall c1 c2 fmt r v, core_eqv c1 c2 -> core_eqv (fwrite fmt r v c1) (fwrite fmt r v c2).
Proof. intros c1 c2 fmt r v H. unfold fwrite. destruct fmt; apply ce_fset, H. Qed.

Lemma ee_load_val : forall sz sgn a k1 k2, (forall v, eff_eqv (k1 v) (k2 v)) -> eff_eqv (load_val sz sgn a k1) (load_val sz sgn a k2).
Proof. intros sz sgn a k1 k2 Hk. destruct sz; cbn; constructor; intros v; apply Hk. Qed.
Lemma ee_store_val : forall sz a v k1 k2, eff_eqv k1 k2 -> eff_eqv (store_val sz a v k1) (store_val sz a v k2).
Proof. intros sz a v k1 k2 Hk. destruct sz; cbn; constructor; exact Hk. Qed.
Lemma ee_exec_csr : forall op rd v w csr c1 c2, core_eqv c1 c2 -> eff_eqv (exec_csr op rd v w csr c1) (exec_csr op rd v w csr c2).
Proof.
  intros op rd v w csr c1 c2 H. unfold exec_csr. destruct (csr_slice csr) as [[lo len]|]; [|constructor; exact H].
  rewrite (ce_fcsr _ _ H). constructor. apply ce_rset. destruct w; [apply ce_with_fcsr|]; exact H.
Qed.

Ltac ce_close H HR :=
  repeat first
    [ progress (rewrite ?(ce_rget _ _ H), ?(ce_fget _ _ H), ?(ce_fread _ _ H), ?(ce_pc _ _ H), ?(ce_rm _ _ H), ?(ce_resv _ _ H))
    | apply EQ_done | apply EQ_ill | apply EQ_dill | apply EQ_ecall | apply EQ_ebreak | apply EQ_fault
    | apply EQ_load; intro | apply EQ_store
    | apply ee_load_val; intro | apply ee_store_val | apply ee_exec_csr
    | apply ce_rset | apply ce_fset | apply ce_with_pc | apply ce_with_fcsr | apply ce_with_resv | apply ce_inval_resv
    | apply ce_accrue | apply ce_fwrite | exact H | (apply ce_refl_other; exact HR) ].

Lemma exec_eqv : forall sz i c1 c2, core_eqv c1 c2 -> eff_eqv (exec sz i c1) (exec sz i c2).
Proof.
  ltac2:(KReplay.run1z (kr_t_RegEqv ()) [] "#-:Hp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1!s/%5O1S16O1S17O1S18g002;S19g002gS1:Q!s%$g003PS1;f1f0O2g0053S1<g006WS1=f5f4f2O3Q!s1&1O3O2pB1000i202c2pB1120f0g007>Q!tq$7jS1>!th$!t`&?O1S1@Q18O2S1AQ1AQ18Q10Q11Q!ts%BO1S1Cg008OS1DQ18O1S1E!tn%Q1;g0091S1Ff6!tR$3f2O5S1Gf0O2Q1<Q1=f?f>Q1Ff7!sH'O5S1H!u+%?f>!u+/f0Q!tQ,CQ1EQ1;Q1F!sM$=f<f;O5S1IQ1F!t7%!v4$5O2f0!sN&@!sP'O5S1JQ1F!ta'f1O5!v^$9ZS1Kg00:5S1Lg00;XS1MQ1FfA!sc'O5S1NO1Q1MQ1GO1O2Q!sW$<AS1OQ1Ag00<[S1PQ!sK%P!sK%3Q1KQ1OQ!x6$=ES1Q!sF&Q!sF2Cg00=lS1R!sF$S1SQ1R!sI+OQ1Eg00>US1T!sF&UQ1T!sF&O2O2!vr+Jf!u}$B!u-'O5S1V!vr%!sA$HO3O2f1Q1L!u?$FfC!sR'O5S1W!uV&Ff8!w]'O5!ub&!tU$A!uP$FfD!s^'O5S1X!ug&Ff9!s^'O5S1Y!uv0!ui$X!uq&!sA0C!ua$XO1S1Z!s1$Y!ul,!u\$!s\$T!s>&!ud'!t^1E!t`'O5S1[!t^+:!t`'O5S1\!t^5[!t^&\!t^5!sA$R!sA+!t[+[O1S1]!s1$\!t^'!wB&Nf!vY$!t\+O5S1^!wB%!sA&;!t`'O5!wN$0!u;0G!sa'O5!u8+<!sZ'!wN$!u52FfH!s['O5S1_!uD&F!{z%f:f9O5S1`!uS5_!uS&`!uS2_!w0&`!uP,!t>1I!t@'O5S1a!t>+!}<&f:O5S1b!t>5a!t>&b!t>2a!t>&!s>$!vf+Rf!s{$J!t<'O5!vc%!s>$I!vW-!td'K!sR'!vW%QQ1J!tR5FfL!sO'O5S1cO1Q1S!t\0!s9$U!tW%!s`1M!sb'O5S1d!uC&V!uC2d!uC&!s>&!uA$VfUQ1FfN!sh'!uA'!s>$W!uA-!t8'O!sR'!uA%Z!t00FfP!sG'!sE%]O3g00?>S1eQ1AfP!yb$;Q1FfRfQ!sS%O5S1f!yt%0!yt+!w0'[fZQ1FfS!sU'O5S1g!tp%!sA&Hf1!yw'O3O2i212H0pB1121i222f2pB0122!tD&!tB&fMO5S1hQ!{s$P!{s'O2Q1eQ18fP!x$$;Q1g!t0%R!th%!tf-\f[Q1FfT!th'O5S1i!tf%!sA&IfS!th%!tf%!t`'32p!t`%3!t/$!uo&Q!tS%!tQ+CfP!w8$;Q1i!ss'!tS$!tQ-]f\Q1FfU!tS'O5S1j!tQ%!sA&J!sA$1!z^%!tQ,43fc!tR%4!u[1!tT$!tR+EfP!#:f&j!st,R!#:W$!tR&^f]Q1FfV!tT'O5S1k!tR%!sA&K!sA&1!tR153rv!tR%5!u\3!vl$O2!#<;00Q1@O1S1lg00?ZS1mf0O1g00@BS1ng00@bS1oQ1n!#=S$OQ1nQ1mf1O1f0O3!s4$!s:'3!s:'!}U%nQ18f1g00A<S1pg00AaS1qf^f4O2n010!s#$20000!sR'Q1pQ1qfS!sH5O3i261E!uZ$6f1!tB,2!tz$BKS1rO3Q1o!tH$pO!uw%6!sN4kS1sO3fIf3g00CKf3f0O2!sT'i271bn0112701!tF%f0O1pB2126!s+$7!uR/Q!vI%!u'%!#<%%Z!#?A+S1t!v-$!ub8!sb7O!sb/u!sb7O3e!tO%g00E5S1vQ1t!w]%vQ1u!uA$3S1wei281r!uJ$8i292rv!s2$9i2:2fc!s2$:i2;1p!s1$;i2<1f!s1$<!y01lQ1w!w8$8!s+$9!s+$:!s+$;!s+$<Q19!zm&_f0Q1FfW!zo'!#5C&!s>&L!s>/O2f]!t+$!#E#$!#G:$?O1S1x!#EU$yO1S1zg00E\S1{g00G@S1|!yb$GgS1}Q1BQ17g00HR!s1$y!sn->!#FC'~!s,$!#Fi%I:S21Q2!s1$`S22O2O5O3S23!w|%Yg00J>S24Q17fXfbO3S25fWfVO5S26O3Q1|f1Q!sT%OfYQ!sC,7O3g00JcS28Q26Q27!sN$g00LES29fZ!sU-fFO7S2:!v9%<g00MmS2;!t%-!y[+YfX!t-'<O1S2=Q1PQ!s1%>Q!ts$Q1Q!s7&?!t|%@Q1R!s8&AQ1T!s1&BO5S2CO3O1Q!t87O!t8/DO1S2E!t8$!s1$F!t8-!s7$G!t8%H!t8$!s8$I!t8$!s1$JO5S2KO3O1O2eQ1<!t>-g00NUS2LQ2@Q2<O2S2M!t`32LQ2HQ2DO2S2N!sk-1=fbg00O?!#L[$S2OQ2<!yp%bQ2OQ2DO3O2ei2=3imm!{'$=i2>2rd!s2$>!s]%!z'$zQ1{!t>&!xT%Q23O3S2PQ!xO-PQ27O3Q!x:/PQ!wy+!u$,!v7$2?!si&QQ!w&3!sF%G!sF&RQ!v89QQ!v$3RQ!uu8k!uu'S!uu/S!uu'!un%!uh4!|m%>Q!|e&2TO1!uz,5!z$&!v++1}Q2TQ17f0O3S2UO3S2V!y1'W!v?+5!{h+!sC+X!vO&WQ2X!sI%!{^,V!{^'!v`4@Q1FQ2=Q!{7+2?Q!tD%YQ2AQ2BO5!v91H!sW$EQ!zV+2G!sW&ZQ2IQ2J!sW%!w&3@!yr$Y!z7$!sw32LQ2Z!z4$!w:5PW!w:'[!w:/[!w:B!w=$20O1S2\g00QCS2]Q18Q1vQ1FfQf[!~<%O5S2^f1O2S2_!sE$!u$'3!wV&[feO3S2`Q1Ff]f!sq$aS2a!un$!sG$0!ww$0Q17f1O3S2!}Q$cg00RF!#5r$RkS2dO2S2eO3fZfY!vn03Q!t%%Rf\Q!s|-!tu&Rf\!tw%O5f2O2S2fQ2bO3Q!sq1!#;}%7!yj&2!tg&ZfdO3S2gQ1Ff\f[!t,02_!u+,!y}$h!s|&S2i!v5'j!z&%2Q!si%Qf[Q!sC,k!z&&jQ2k!sI%29f\!sK-fH!z&'v!tO&!w7,l!w7%mf6!s<'f1O5S2nO6!wG,2!#5L,lO1!uC%o!#61%2lO1S2pQ1P!s1&q!uU1mQ!uH-rQ1R!sM&sQ1T!s1&t!wN0!t</^!t<'u!t<'^O1S2v!t<$!s1$wQ2i!s{$!s4$x!s{$!s1$y!{b62Q2o!{H$rQ2l!{b02Q2u!s@$iQ2^!{b3dg00SP!#Y>%3S2zQ2l!{d%dQ2zQ2^!{d-i2?3rs1!s3$?!{q&!s_&g00T<!{x,!#47%!#=%%{O1Q!{}/Sf]!wp%O5S2|!z1%}!{}-Ff_f^!#Ao$g00TnS2~f4f0!sd&_f^!sf%O5S30!sd$31O!|W']!z0${!|6&O3S3!zg']fgO3S33!#BB0!so%!vJ&FfT!tG'Q2~f4!t@&T!t@/4f3O2S35Q1vQ34!tM%6O3Q32Q!t&;S37!|K+!u~+2|!z]$38!uo9!tN%35f0!t&AQ!t&-1{Q1F!#JM$!si'3Q2}Q38O3S39!u~&\!v@,0O3S3:!vZ+\ffO3S3;!t81S3<!wr%!x%&Q!s6+29f^!s8-fJO7!}@+^!xR-3=!ua%>f8!s<'!}@$3?O6!ve$=!ve%@!sF-2O5S3A!}`,!|0$3=O1S3BQ1P!s1&C!u`/3@Q3>!uC'Q1Q!sJ&DQ!uY,Q3D!uZ%E!uZ3FQ1R!sW&GQ1T!s1&H!y1,!}X$|O1S3I!}X$!s1$J!tN&!v{'!~7$!s@$K!tD0K!tD%L!tD3M!~=$!sW$N!~=$!s1$O!#_o$!~;'2LQ3FQ3=O2!tZ%2LQ3!tZ$2!~#/fg00U]!#dA'4S3!vC$!~%$fQ3!u$$!~%/@3rs!yO%@!~/%i2A1!#JL$A!sl,g00VIS3Q!u^$!~<$2\!~&0U!}F'O5S3R!xV%S!{9%g00W5S3Tf5f4Q2c!wn$;Q1|!~&%Ffbfa!z7&`fjO3S3!sr$O5S3VO3O1i2B1!#L8$BO4Q!sm'!#:U,Vf`!tK%O5S3Wf2O2!#:U$!t63WfaQ!t&,XO3O1!s}'!|I'g00W`f4!#<}&Q3SQ2hO3S3Y!st,3!st%af`!u+&_fiO3S3Z!tQ'[O3S3\!t''!s_4Vf`Q!sS,]O3S3^!sS/1{Q3\Q3^Q28Q3[Q3]!s_$29fa!sa-fMO7S3_O5O3!u:&6!v+&`!wO/`!wO%af:!#6,'!}#$b!|_%3T!ub/a!ub&c!u%3!#JT%a!w-/dO1!}5$dO1!|w-dO1!v'%e!|U$!#^]%3dO!tD$f!w9/!tK'!vy5!~@$W!t-&W!t-0W!t-'g!t-$W!t-&W!t-%h!xA1e!uY-!uK32LQ3eQ3dO2S3i!teG2LQ3gQ3WO2S3j!t661=fhg00Y!#nM/S3kQ3`!}2%hQ3kQ3R!#Ds2!#<-%i2C6signe!#L/$Ci2D3sz0!s3$D!sy/Q3Q!}73!#;z&g00Z2S3l!|t%3!#4^$D!sB$:f[!}p$:g00Z^S3mg00[;S3n!#8L$2S3oQ!s3$!{9&1!#C6+2O3S3p!#gA&!yv$!sK&^f!yE$qf]g00[eS3r!#ro$3sO5S3t!sS'3q!zL'u!#Xa2!#;-$33!#<B&vi2E1xn10112E00021112800O1S3wO4Q!uR%!zl%5!~C$S3xQ36!u`7Q3mQ!uL1Q1vQ3Rf4O2Q!uG'S3y!#4k%!tu$Q3s!#:}$U!u-0z!u-5T!u-0{!u%9|O4S3}!#>11!#>#'!uC$3xf0!u49yQ3tQ!vQ43v!t99~O4Q!t9,g00\G!~7+2}!~7%40Q38!t;0Z!vI63x!v7$41!we/!v7%3v!v#5^f]Q3;!#=w%42!tl5S43O1S44!tG8!t4%T!t41{!t45S!t405!t476O1S47Q1{Q43Q46!t:'!#B+&f]f\!|N$!#CN,!#eN%!tf-1!yR?!#9a,2O5f!sb$!|4'3O3S48!yk&49!#6,%Q3Zf^!yk+!s7'f2O5!uY5!|9+1O!uV6!tq5!t3%V!t33V!t3@U!t3@!#gs&fZ!vY,!#8A%g00]nS4:Q18f0O2S4;!|7+!xq$4;!vj$3m!vS%f1O2S4<!v`=Q!sq%!sM$=!vk&!v^'!uW$n!tN$nQ1:!#;|$cfb!#3}%afkO3S4>f`!uk$S4?!sF'!s:$!t#%3O2S4@!uy5!sw,X!sW'!sk%A!s:0!sa5O2!#<s$b!#?,'Q3sfNO7!s;2!tM%!xt$BfNO7!#g~0i2F2b0pB212F!}a$!#9=$7!#g;$!w7$!#GW%!x?+S!s6-O2Q29f_!|?/fKO7!sp%i2G1o!xC%G01!xC%701f9O1O3S4CO6Q3>Q3?O6Q3@Q!#Gz&3l!#>?+@!#3-%DQ3>!}e/!#t7$Q3BQ3CQ3EQ3GQ3HO5S4EO!|?@30f3!#Bk%!#94%!#?0$Q1MQ30!#=w%0O1S4!#bR,30O1fgO3S4GQ1R!sN&T!s-$O5S4H!s]%!s-%Q!s-&R!s-%!vQ$4H!x#-101Q4E!{P41O1S4I!#9G$3Q!#5n3!uf'IQ3JQ3LQ3NQ3OO5S4J!uf+41!uD14!uD&4O1S4K!uD-4!uD'L!uD$4!uD&4!uD%M!uD&M!uD&M!uD&M!uD+M!uD3J!uD9N!#A$+!uJ$!x2&g00^PS4OQ4DQ2L!x'$=O2S4PO2O1S4Q!uz44OQ4!#@|$LQ2|O2S4R!sQ%S!#@y-fg00_=!#K',4T!#K',4T!#K'0!s+$@!#@},D!#Jw/_iS4U!#@c2!#Rn/|f3g00`US4Vf4f0!#IU$3v!#]o/4Vf4Q36!sB&{!#]@74Vf3!u^$!{M$WQ42!#\c&4WQ45!#\S$42Q45!s9%!#R7+;!#R7&S4XO5O3!|Y+!#Yn,!t+%>!t+&YQ4E!#Ys/4WQ4J!#ZM54YQ4P!sP4R!#Z=0fg00a!w70Z!w7/Z!w76!#E0'H2o!#rQ$H!sf,Q!w8+!#ZD%~O1S4[!#Z?'!wE3!v}$f0g00aiS4\Q4[!#YP%S4]!wR=!sB%!wRA!ss+0O3S4^O3S4_!w_/_!w_5_Q!wKE!sp%`!wK4_!wK:`!wK4_!wK8bT!wK/a!wK/a!wK'i2I5shamt!ui$I!wT/!wN>l!wAA!#6O%1O2S4!{e>!#\|$!sL$c!wC+S4d!#\g70O2S4e!t=6Q36!#\_$!t3%!se-!x,4eO3S4f!wx/f!wx5f!wx'!#[+$!tF$g!#[+,0O5S4h!#:@,!x@7gO3S4i!x@4f!x@:i!x@4f!x@8c@!x@/j!x@/j!|e0@!x7@!#NS2!#lN2!#z],clS4kg00dTS4lg00e@S4!#~V%!#D~$B!|h%nO3O3Q!#lx$Q2`!#l<5!s{'Q4kQ4lQ4mQ2fO1Q!s`,R!s`2!x64!sh6_!tW/!}L$oO3O3S4pQ!#lJ&g!#jz%4q!xd+!sC$Q!sC0r!xt&qQ4r!sI%!#k|+g!#k|&S4s!y0$2mQ!#kX2!tj6mO1Q!t]'tQ1FQ2pQ2qQ2oQ2sQ2tO5S4u!xc1p!sL$vQ2wQ2uQ2xQ2yO5S4v!yI7tQ2L!sr$lO2S4w!so32L!si$^O2S4xO!#j]3eh!#j]'4y!#j],4y!#j]0!y]/!sX'!~fG!v,-f4Q!yH&4\Q1@!yH+z!xf$!~y2!s^3Q36O1S4{Q!sU'{!y0Cf3!s]$8O1S4|!tA,!u`$}!wS%~!~`/~!~`5~!#7Z=!t85>O1S50Q!t'&51!~S4~!~S951!~S4~!~S8f!#7m-52!~S-52!~S0!#7dc!w|9mQ4bO1S53!wwF{!sU$cO1S54!ww-S55!#7{1!#7q3!so6f0O1!tB/!sk-!xg:|!tM$eO1S56!wU%7!xZ-57!xZ457!xZ'4gQ!#7|:!t3150!t3$gO1S58!t3%9!xb357!xb:9!xb357!xb8g!#87-5:!xb/:!#87N!#Ag$4O1O1S5;Q!s%%!xu&{Q3uQ3zQ29f`!#\4,fLO7S5<O!$%B'!#JT$`!#JT%`O1S5=!#JT,`O1fhO3S5>Q1R!sN&T!s-$O5S5?!ub&!sk%R!sk&RO1S5@!sk-R!sk'A!sk$R!sk&R!sk%BO!#mq05>Q3`O2S5C!t+%2LQ5AQ3RO2S5D!vi/hg00gl!#cm/5E!#cm,5E!#cm/!#E]'J4suc!#mo$Ji2K4pr!#cs%Ki2L2f!$1<$L!#cr/!#<B'1{!#9<$Q4s!vb+4u!tw%4v!u@/4w!s<&x!#7E2hX!#7E'5F!#7E,5F!#7EDg00iD!#We$U!#W,%Tf^O3S5G!$BC%5HQ!$B:$Q!s9,IQ29fV!s;-fBO7S5JO!$7n%jhS5K!#PV&k!x5%!s-$!x2+1kO1!t6%LQ1R!sK&T!s-$O5S5MO1Q!sh,!$Ca+!tL$!$VR%!s-$!sw+5N!sw'OQ1R!sC%1T!s-$O5S5P!vS+5K!xp$LQ1kO2S5Q!t8%2LQ5OQ5NO2S5R!w#/^g00kPS5SQ!$ED'Q5SQ5N!vw$g00l<Q5HQ5IQ!uu,m`S5TQ!u;%TQ!tJ/TQ!t?%TQ!t45nHS5U!t4/U!t4-o4S5V!#79Bg00o`S5WQ17f4f0Q4bO4!#7%2!sD&Q36Q4cO4!#6q'X!#6qB!s_,f0!s},!s^-!#6d&!sO%!#Gj&4S5Y!#6T-Y!#6T4Y!#6TE!s{+>Q4gO4S5Z!#6D3Y!#6D9Z!#6D3Y!#6D610J!#6D-[!#6D-[!#6DM!wmE!#8q+5WQ1B!#<'+53O4!#;{=!sT+{Q54!sP%!x'&\!#;vK!sj-!#;y%!t@-!sn-!#;y3!s_%3Q4|Q56O4O3S5]!xF/]!xF5]!#;tN!t-'50Q58!t-%^!xQ4]!xQ:^!xQ4]!xQ816!xQ/_!xQ/_!xQMg011bS5`!#fM&!xY-!#q?$0O2S5a!wI&1ng012OS5bg0137S5cg013US5df5f0O2O1g014CS5e!#yM$5`Q5bf5g014kS5fQ1Bf0Q1CQ!#;^'!x?0!#8D$gQ3VO3S5hO1S5iQ1PQ!s1%jQ1Q!s1&kQ1R!s1&lQ4=O5!#x7'3Q5f!sp$Q!#xf%!t4+f0!s~&mO1S5n!s~$!s1$o!s~$!s1$p!s~$!s1$q!s~2i2M2wdn0112M!#`u&!#hJ/1Q1nQ5bQ5cQ5df!$37$Wf1O2S5rO2O1Q5e!#{Q$!v2&!tw$BQ5r!v-55gQ3XO3S5s!#8k%!s-$Q!s-&R!s-%4:!wj&!$%j$!#kw$O5S5tf2O2S5uO2S5vO5S5w!u<'S5x!v?'!tF$!v@6!tE$y!tE&y!tE&y!tE&yO1Q!sy%z!sy,{O3!v4?!};+!v6%4Q5aO2O1S5|!z0'<!vW%f0Q5eQ!$,?$!uC,}O1S5~!vR&6!vR'u!vR34Q5g!#mv-f_O5S60O3S61!uC%!s-%Q!s-&R!s-%!vb/X!tG'O5S62f!#s&$63!xr/S64!v\'u!v\34f0Q!t?%!$fa%!s-%Q!s-&R!s-%!sv36!ygE!v6%5tO1S67!v#LX!v#08O3S69!tf&9!tf&9!tf&9!tf6:!u^A!sv$;!sv&;!sv&;!sv&;!sv6<!y9Af0g015SS6=Q3dQ3Wf<O3Q5`Q1<!ug&0Q64Q!vL3!sB,:Q!t03O2f5g0177S6>!|u35iQ5jQ5kQ5l!{5%6?!$1P'5xQ1CQ1{Q6?Q5wg018[S6@Q5hQ5sQ5vQ28Q3VQ3X!}\%!#s[/f^fNO7S6AO5O4!$1g'5Q6>!|~35nQ5oQ5pQ5q!tO&B!tO,{!zQ${Q6BQ5zQ6@Q5mQ5y!tJ1f0Q!t53i2N1a!uz$N01!w++!#u'+1!$]y&vQ3`f0O2S6C!$36,0O5!#:j$!#4s-4Q6C!}c$6DQ5e!#Lo$6E!w=&!{q%BQ6C!zB32Q5gQ3fO3S6F!y:&F!y:&F!y:&F!}3/3df1!||%G!#7p4!t-$!zA12f0!t,&!#sm%!s-%Q!s-&R!s-%!ss1!#7_F|!u[$RO1S6I!u[25a!u[9hO3S6J!tT&J!tT&J!tT&J!u[+5rO2S6K!uT6!#<H$!uT4!s~$L!s~&L!s~&L!s~&LO1Q!ss1!|lAe!xF,6DQ!x/<g01:BS6MQ6G!uW,iO3O2!wZ=!sT,f0!sS4!w:I!w2=6MQ6K!tY,j!tY8!v_+!sT,f0!sS4!v?G=fhg01:n!#S:/6N!#S:,6N!#S:8O2rl!s2$Oi2P2aq!s2$Pi2Q1w!s1$Q!#S5/!#BJ1!#BM-5tf1O2S6O!#BM'!}C,6!#B>$S6P!#;n%c!#:O-QO1S6R!sW&!#{h%nf_!#~0%4<O2Q1s!#z2-0!$-/$!wA$Q5bi2R1kpB112Rf6g01;ZS6S!#C5$4mQ1vQ6Q!ti%TO1O3Q6S!#BC$6T!vz000!$5=$|f3Q1pQ4?O3O1S6U!#A+'!#:W%!#D3$!t/%1!$5q%|f4Q2dQ1Ffdfc!#Tl%bflO3S6Vfa!$+-$6W!sw%XO4!xu1!#Cv$!td%1f0Q!sH/!xj1i2S2ok!s:$S!zYA!w<%!ur$2f2O2S6Y!wG%ZQ5eQ62O1!w5;!$&?$!#?=$Y!wn'O5S6[f3O2S6\!$&F$!wV6S6]!wY+!wT'!vF%Q6Y!wP'2!wP%^!wP,Q6YQ6^!wQ@AO3O1!wN3Q6Y!wO+Q6\!wP4YfcQ!wD-_!wD%`!wD3!sm$!wE&!sm%!sJ/!}24!w@<S6a!#uW45t!#:L$b!{z06ZQ!{U+!vRB!#dz$!vG+f0!vF4!z_5!v75!z25!ul6X!ulWQ!ul-!#J[&6O!z%%c!#GK:d!ym/dO1S6e!zL3`!zL6Z!s_'O5S6ff4O2S6g!zL>h!vx37!v2+!zL'[!|&%iO1S6j!w-,\Q6i!w/3S6k!yw+1pQ6WO3S6lO1S6m!wG+7!wG'\!wG-g!zX+5!zX&efd!#3&%cfmO3S6nfb!zd&oO3S6pO1S6q!wU'S6r!w|,\!w|-gf0Q!sM/s!x#P!wY-6[O1S6t!zP'hQ!ua2_O3S6uO1S6v!uaSZfdQ!uU-wO3S6xO1S6y!u-,z!uU>!sM-{!uUOO2f0Q6=Q6QQ62f>O3Q6]!zM6!y618!u>+!y6'f!#5J$|O1O3S6}!ti+Q6|O3S6~!y927!uu,1pQ6oO3O1S7!#4h+8!vS'g!vS,!{B%[fe!{D%O5S72f5O2S73!vl+6!vl&ffe!yO&dfnO3S74fc!$<d$!t7$5!}x,S76!vr'g!vr,!sy$!sM17!vr?!vG+!uO2w!t>%8!uO@!u66[feQ!u&29!t[/:!u&<!sM0;!u&?!xh$!#N=,!xM,0Q6}Q!wz5<Q!wh$7<Q78O1O2f7g01<BS7=!{F&6jQ6mQ6vQ1{Q6lQ6uQ28Q6WQ6_!|-%29fd!#9d-fP!$lW$S7>O6Q7=!#3Y'!sm&7>O!#Os$!#L['Q!#P=076Q!w^3!sB,:Q!uv3O2f7Q!#P8$6\Q6rQ6zQ1CQ!u6&!#3+$Q6y!u5$pQ6x!u5$oQ6w!}\%29fe!}^/fQ!u5'?O6!w;&!#Oo&6\Q6sQ6{Q18!uO'!t-,!sV/!uV1!s4$7!s4'!#O3$!s:-!#OG/5}f0O2S7@f<!$Zm'!#OG%!sC$1O2S7A!sC-1!#Od65Q7AO2O1S7BQ5~!#9T1Q1TQ5}O1S7C!#9]26Qf2O2S7D!#9N<7E!yo35!{X'AQ4mQ7@!#=I,7AQ7@!#9A37F!|#&2Q1p!#pj'Q1M!te$Q1P!s-%!#pa+}O1fjO3S7GQ1R!sC%7CO5S7HO1S7IQ1PQ!s1%JQ1Q!s1&KQ1R!s1&L!}#+!#`Q37A!}h-D!}h+3!}h%!tg,6Q!#O7%QO1S7M!tj,6QO1fkO3S7NQ1R!sN&T!s-$O5S7O!s]%!s-%Q!s-&R!s-%!~d,P!#@-37A!~a-Df0Q!sJ/!#8VL!#:r&cQ67!xt7tO1S7Q!xt06Y!xj>R!xj;6OQ4mQ6b!#C5-OQ6b!xj5S!xj<t!xj&t!xj0t!xj'T!xj$tO1Q7QO5S7UO1S7V!v|$!s1$W!w#$!s1$X!w&$!s1$Y!xj=6O!#=R,Y!xj>2!xj&!|_$Z!xj-2!xj'[!xj$2!xj&2!xj%\!xj&\!xj&\!xj&\!xj0]!#Er4O!#>E,Yf0Q!sJ/!xjM!#V;/!~f/7EQ!}816MQ3sQ2LQ7GQ5}O2S7!$ys&!|=O!sl,NQ6QO2!si%S7_!{CF_!{Cj7RQ!yw1!tc,!{T$2S7`!uQ:!x|?!sl,[Q62!uQ,a!x&Fa!x&_=fjg01=f!%X$+f0O6S7bQ5}!#X$$jQ7bQ5t!#s8>O!s+$P!s+$Q!sp1g01>!~2$!#W|:6[!#9h$c!#O$0!#Wn&e!#KZ,7dO1S7eQ!#NK/!#V+/g01?>S7!s>$8!#WD'!#C_$!#D,+g!#9y$hO1O4!#HV'5g!$_F+bQ!$Wx3f!%V>%Ffgff!#DR%efoO3S7ifd!#HL$7j!sF'7ifdfcO5S7k!w=00!#E;&74!t['l!$cO57m!yW$4i2T3ol!$00$T!#Wt7Q7!s9$8f0Q7h!uD,f0Q!sj'!sc'!y14!{N5!#W{-f!vB%n!#=z$oQ5eQ6f!#Rg37n!#H6/72f3O2S7pQ!wI37!#Xs$7qO1O4S7r!w=K!x,&\!x/'O5S7sf4O2S7tO!sx$u!sF&Q!wN+!s7/!sX%!$i&5[!wK0w!wK7xO3S7yO1S7z!ve'S7{!#3j+n!#3j,p!wO/qO4S7|!wR/!sq$}O1S7~!sq+80!w[AS81!#X>46[!%8}$!|9-7oQ!{z3!w^0!wT2f1!{]D7uQ7jQ!zy4!zi882O3S83O1S84!z',!vABf1!zi0!sj%5O1S86!zoJ8!#y125Q7c!zj$87Q!#Xd67g!#S`37p!vC-t!vC&9!zq,s!{3$88!zq$89!#N_'!vQ/c!zq<]fg!zs%!$iP$!zk$8:Q1Ffhfg!#3G%ffpO3S8;fe!zw+hfgQ8;!s^%S8<!wI3k!wI7=!~H1S8>!wF'p!wF-!uX%7!uX$88O4S8?!uI'f0Q!sk5@!#38D!vy&2!vyC!v[B!v5%]!up&!v%+]!v%0A!v%3!$u\5S8B!u<3C!v%9!ur1!s\4D!ur?!#XI&7dQ6ff@O!#z'28>Q!v[3!sB,CQ!t'3O2f6!#Pl%!}m3rQ!|c,Q7{!#Q'+!sC'Q7zQ1{Q83Q7yQ28Q82Q7x!~40;!#:1%fefd!$uR&\!s5,!$uRE!%7&&h!sm$2O5f6!{5'EQ1Ffifh!{5&gfqO3S8Fff!x2+ifhQ8F!s^%!#7'4!{S+!$uFI!t?%^!sz&!t3+^!t3@]!t3@O!$uF&b!vM,!u`%eQ!$u7&]!s6-!$u7$!$u,'!v;0Q4=!v<,!#44&!$tp/kfj!vJ&ifsO3S8Gfh!u=+kfjQ!s7$!$tc@`!sM'!s^'`!s^=!$t`&jf_fi!tH&hfrO3S8HfgQ3sfV!$tl$!sG%!s;$4BfV!$tb2!$t\?!#=1%!t^+[!s6-!$t\$g!#=7-fS!$t\&!$tW5AO1S8IO5O3!#Xi3!#9C2|Q!#8|+Q80Q!#Y$'!sC'Q7~!|'$5Q7}!|'-f0Q!t03!uc$!$%PC6df0O2f>!#vZ'!#Y+'6df1O2S8J!sC-!#Y+98J!#:D$KQ6e!#J>18J!#B'0df!|s$L!#:8%7!#:8+!t=&M!#:8$N!#Jg'!#6[,!$tn%1MQ7!%6e%7dO1S8O!#Pk+7dO1fmO3S8PQ1R!sN&T!s-$O5S8QO1S8R!~o97gf!%vP'!#Q~,7g!t9&g!#Sg-7gO1fnO3!t3$g!t3&g!t3%S!sW%!s-%Q!s-&R!s-%!yf$8S!{8-101Q8Q!$uS4S8T!#7h0!#8C%8J!yI,!vf&7!vf$8MO4S8U!vW'f0Q!sh3!#GUE87Q6t!#Qu2c!#7h,n!x$46f!x$%V!x$%W!x$A6f!#Um%fO1S8X!#Um,f!x$'YQ1R!sN&T!s-$O5S8ZO1S8!%4q67p!wy5!#Vy%!s-$!wy,2!wy-!#Vs%7!#Vs$8!#Vs%!s-%Q!s-&R!s-%!wy%\!wy3Z!wy7]!wy8!#On$!~D&n!wy/VO4S8^!wy/]!wyM!#WQ/!}3C8LQ!|c14OQ8LQ2LQ8!|U$2S8_O2S8`!z3G!y|1`!y|w!y^14OQ7n!t{$YQ6fO2S8aO2S8b!w5G!v~1b!v~U=flg01?h!&14+f1f0O7S8cQ6d!#VO$lQ8cQ6[!#VOK!s+$H!sx3g01@TS8d!$[g+!$PQ1!v]$g01A@S8eQ8dQ1nf4Q1rQ5c!%r4%O1S8fQ8f!uO$H0003!uH%S8g!}]%hg01B4S8iQ30O1g01B\S8j!tT$0Q8gf1Q3vO6!#=A45bQ8hQ8i!%'r$!sX%Q36!sY&{!sY3!#L9'!tv+3!tv,!&7F$8kQ8k!tv5lf0O2S8mQ!#La38i!$<@$8nQ8jf5!%V~$3R!#LA$o!t5&5!t5,3!t5%pQ8p!t55qf2Q3u!u`9!t:&RO1S8r!t:'8oQ!s[%z!ub5f0g01CGQ30Q34f:O3S8sg01DkS8t!vG1vQ3{!%4[0f[fKO7S8uO8!#=<7!$S=,!wM&m!tl$=O1S8vQ8jf3f2Q3>Q8lf0Q4E!tl21!s\02|O1S8w!s\+8!s\&J!s\3!#3c0mQ!t86P!t8>!t05R!t0;!$TJ$FQ!$TJ,8x!$TJ,8x!%#f+U3cs!%wp$U!|n4!$Y|-!|Q/!z?4!%<{%@f1O2Q22!#@J$yQ8y!y;5z!zJ%{!zJ6!zB+!$s=%!%@z$8|!zE2!t;+3!t;-}Q8}!t;5~!zP7!#QL+!zH-|Q!sS%z!vr5f0Q8sQ!z4&!ti+2O3!#341!tf+2!tf,90Q90!tf3!zs+!z_<!y=,{!y=-!tJ+1O3S91Q8z!z\@{!yJ-!sT+!zTB!t=/!sZ+P!t0P!zTBG!%3a-9!$vM-9!$vM0Ui2V4u!%vr&V!zU9g01GiS93!#8,;93Q!$C],2cQ!$E=&HTS94g01IAS95!vv$8f4g01J1S96!$`V$S97Q3u!$CI+S98!#;X'!%\K'94Q!sf,!uK%9!s\2:O3i2W3fmt!x[$W!#;b&!tk34Q17!%9N&S9;!ty%!t/$7Q3z!$Dy-S9<!tV&9;!tV-9!sM4=!t@1!#99'93!v;,0!tN&9;Q!uW-9;Q9:!#=d%!u$30Q9<Q!t&5f3!#WG%!u@&!%;D%9>!u@-!vI'3Q!w+,?Q3vO2S9@!$Q7'!sV,?Q3{O2S9A!sB/1{Q9@Q9Ag01J[S9B!|]%!sz+Q8uO5!$R[39>!wx63!wx%C!tP&D!t4,!sQ+C!tP&E!sB/1{Q9DQ9EQ!tK,f0!tF2!v=$<!$,2'!#9k,!vd%3!xf1!%=d%9F!ut04H!$K659F!tn0!sJ1!wx8!t:'!wR0?Q4M!t+7>!t+1M!t+=!~9&!t22F!|s+L=S9G!w^,2LQ4GQ30O2S9HO3!uN>G!vn$!sK1!uOJ!t>2LQ34O2S9I!t>7>!t>2I!t>=!#4t0Ld!#4t-J!#4t-J!%AW<!s+$W!#<C,!#4g4!%tD'!uU$!$$n+4!#I>%2cQ4mQ1qf^f2O2S9KO1S9L!$$z'2cQ9K!vI43wO1!sw;3xQ9LO3S9M!si&3x!si$S9N!sl3|O!#3G7!$7@-9MQ!s^3S9OQ3~O1Q9O!si&f3!#b~%4!#RO$!%U|$2S9PO1Q44Q47Q4C!$6q'40Q9P!s=-!|e3!%Po+!t\2!v2%BQ4D!t4%Q3C!t5%Q!$+K,4DQ9Q!vO44I!vO5!su+!u'&Q3J!su%R!su/0Q9R!su5NO!|90!tr:g01MPS9SQ!%tl%9T!tw2T!t$5Q!twC9S!%xF&9U!tw2U!su5S!$r?2N7!{O/V!{O/V!%N9AW!#==/NcS9W!{W,!s%&!%}N'!#Jw$9XO1S9Yg01OOS9ZQ3nQ9Xf0O2S9[g01P@S9\g01P^S9]Q3nQ1BfaO2S9^g01Q>S9_!&=<$9`O2Q9_!t#$!t&'O1S9a!#W~$Dg01Q\S9bO1Q1DQ9b!uf$!s/$5bf0g01RFS9cg01RfS9dQ9dQ5bQ9WQ9cQ!s5$O2S9ef9g01SDS9f!s;%Q93Q9df8!tf%g01SdS9gQ1qfff6O2S9hO1O2!#YY%9hO2!wB-000S9i!sh1Q!sc'4O2S9j!sc/j!sc5kO4Q!tX,ig01TNS9lg01U7S9mf8O1Q9kO2S9n!sP0lQ!sC'iO2S9oQ!sp2oQ9nO4!t<$H000401!s$%S9p!v,%g01UcS9q!#SL$VNS9rQ9mf:O1f2f1!uI&:!uI0hf7O2S9s!uI/s!uI3f0O5S9tQ2;!yK$:f<!#=O/;Q96Q21Q1B!{B%uO1S9vO4S9w!#jC+!sG%g01W7S9x!yG&hO2g01WTS9yf0O!$fs$9zfgO5S9{O2!t4221!#H?$2S9|O4S9}Q9{!ty0101O1i2X2fln200!#]V%12112B12Xi2Y2a'i2Z2z'!sF3Y12Zg01XBS9~Q7lO1S:0i2[2md!#^G1[!#oL$!z^&!zE+!zT$!wM&Q!wH$Q!vO5w!#lj+Q!u]&:1!u]&}Q:1!uC5!u=7!u17Q9~Q7wO1S:2!t~5O2f0Q9!tn%e!u$,1<!u4/!uB,!u3%!yP$<O1f4!yP+<!yP0jf9O2S:3!yP-:3!yP8:4!v#,>!xB0=Q!y>$:5Q1Ffmfl!#oV%kfuO3S:!yk&Q!yE+jO2Q!y@-:7fiO5S:8!y@2=Q!y6$:9Q:8!vq_!v;<!uG4!u7%bflQ:6Q!te':!te%:9Q::!tU]!x'%!~_%!wZ$=O1f5!wZ+=!wZ0kf:O2S:;!wZ/;!wZ7!uE+O2S:!xv+q!y&-q!um%!u^+A!w%0@!x#&=Q1Ffpfo!x#&nfxO3S:>!x#3m!x#2?flO5S:@!x#2@!x#&AQ:@!vPI!t|@!tl%efoQ:>Q!tB'B!w\&AQ:B!t2I!wH+qQ1{!t-&B!u-0A!v+&CQ1Ffqfp!v+&ofyO3S:D!v+3n!v+2EfmO5S:F!v+2A!v+&GQ:F!tx3!tU/!tE%ffpQ:DQ!ss'H!u]&GQ:H!sc3g01XjS:IQ:FQ:HfBfAf1Q29fq!sk/f]O7O6!#MX%<i2\2z!#H\$\f1f0O2i2]1z!vM&;01!vM%]12<pB212;i2^2!&$W%^!s+$]!s]%!sX6]!sX%!sL$8f!#f4$ZNS:J!x+%!$SK$faO5S:KQ!$^>,!s9%L!$Ss0fafQO7O3S:M!#zJ18!#Zp%G!#?H-Q9ZQ9[Q9\Q!#@S&Q1R!#r&&!#w+%6!&-k/6dO1flO3S:!$NZ$!#w%%6!#w%$:O!}1$!#A'$!#@q$!#8p/WQ9ef7Q!#@616!}{/Q8Of4O2S:P!}|/P!#?M3:Q!sd;!yk$R!sd/R!sd5S!#?A-:Q!#?d%6O1Q:SO2S:T!#@%4!sC$QO2S:UQ!sf2UQ:T!#@%6!#9J58!#?t/!#B?/Q!&o0$g!$>9,:VO1S:Wf5O2S:X!uJ/X!#5-7!~`+:!|Z09!}X&Y!#vH/!$-l$!t>%O5S:Z!x_%!s-$!x_+:ZO1fqO3S:[Q1R!sC%1T!s-$O5S:!#vZ%!s-%Q!s-%!~N1!s\$\!y-%!~T+!si$\!si%]!~W29!~W&^Q:]!#>Q`:OO1!#>N31!{dI!&ur%!s-$!{d,[!{d'_!{d$[!{d&[!u@%`!{dfX!{d%a!xZ/a!z~5b!sd;!{d$c!sd/c!sd5d!z|0b!{G/dO2S:e!{d:bO2S:fQ!sf2fQ:e!{di7sO1S:g!{U%!#Kk-:h!{UF!{E5^!{E/i!zi&i!{E0i!{E'j!zg$i!{E&i!x@%!%QV%!s-%Q!s-%!{E6k!{E7!%Qe$:l!#:%%^Q:l!{5b`!{57!#S'&!{;&g01\2S:mf0Q2LQ:NQ6!x@$n!zKBg01\_S:oQ7df6f4O3S:pQ!s5'2O3S:q!xb0p!y,/qO2S:r!yJ:pO2S:sQ!sf2sQ:r!yJ0!s#&!yJ>:oQ:Vf8f5O3!xk&g01]GS:tf:f9f1g01^0S:u!up&[Q:ZO2O2O4!w+20!w+Bn!w+6!#Lc+Q!vy+_Q6[O2S:v!~FC:oQ6f!vt'w!s5+!vt$x!v40w!vW/xO2S:y!vt:wO2S:zQ!sf2zQ:y!vtU7s!vt0Q!vo'Q!vj+jQ:i!vjXv!vj7!$&Y0^Y!$&Y3:{!$&Y,:{!$&Y&i2_2r!#q:$_i2`3rs!#B}$`!#[63!#ce%!s+$!$&f6_ES:|Q!#[H-9Y!#8\4f_!#7t1!xr$!#ZH8!#M70|Q:<f8g01`2S:}Q9mf7O1f0!#5M%7!#5M-fd!#5D$~!#5D-~!#7Y3;!sc;4O2S;1!sc-;1!sc52O4g01`[S;3!t[,;0Q!s?&aDS;4!s?8mS;5!s?4!#884S;6!#72+9!#=d/8!#?a$;7Q!$[p'!#J/2d!#6:/S;8fcO5S;9!#>V18!#>V$;:Q;9!#M5J~Q!%5W%6V!%+L$O1S;;!#WzG!x8$!uN4!u>%!$Cc$Q!tx'<!tx%;:Q;<!thPY!th2=!#Wd<;6Q!#Q`H!#s\0:!wE&>Q!$Kb'!wE3f!wE2?feO5S;!#QT2:!wE&AQ;!#QTa!tp$!t`%!$L7$Q!tB'!#QT%;AQ;!#QT]!#\\,jfiQ8H!uh3g!uh2CffO5S;D!uh&}Q;D!#Q$9!t%-!$J]$Q!sc'E!sc,E!sc4:IQ;DQ;Ef<f;!#P{$j!sf/fV!#P{-!#P>A<!#P>2Q:JQ60Q68Q29fc!%Qa,fOO7O3!#OnY7LO2S;F!#FL6!#5:,6Q!#55$5!#55,5!#C\/7Mf3O2S;G!#4Q-G!#4Q4H!sd;!wh$I!sd/I!sd5JO4Q!#52$!tX%;HQ!s:%4!s:65!s:4!#F:5!zl+7!{l06!|^&!%n>&8!$zc%!s-%Q!s-%!#DP48Q!#DP28RO5S;L!|s26!|s&MQ;L!#3PL7HO1S;N!#LYP7YO2S;O!xOeZ!xO%!#T^-;!#T^4;Q!sd;!xO$!#T^-;!#T^4;S!xO3QQ!s:%4!s:65!s:4!xOD!x?,!#Rd%!s-%Q!s-%!x?6Z!x?4[O5S;T!#4p%MQ;T!x/NUO1S;U!#ISC!#ES$7^!wqF:oQ6Qf5f3O3S;V!s5+2O3S;W!vk3VQ!s:%4!s:65!s:4!vk-!#E6&!#Dd$7f6!#Dd&8_O2S;X!#D_:!uk$^O1S;Y!#H:C7`!ueJ2!ue'Z!s5+!ue$[!ue3ZQ!s:%4!s:65!s:4!ueHaO2S;\!ue@`O1S;]!#G5>jg01bV!$z71;^!$z7,;^!$z7/_!#FxA!sp0!#Fn+!#Fk7[O!#FkWg01cBS;_Q!#K`$!#3''!#W?/f`!#E~$`!~D/`!~D3O3S;a!}N,8!#5p/7!#6w%bQ!%hf'!#=m2`!#=m1cf_O5S;d!#6b17!#6b%eQ;d!}YM3u!#O}?!#Df2!u>3!u-%!#=2$Q!th'f!#33%eQ;f!tXNz!#Mk8!#DV%a!#DVI!#Y%+!#h4%!vm3b!vm2gfaO5S;hO!#Wv&;h!#D6`!tP-!#i6$Q!t2'i!t2,i!#D6\!#E>,!%#h$!uX3c!uX2jfbO5S;kO!#E\'k!#D69!t%-!$|F$Q!sc'l!sc,l!#D67kQ;lf;f:!#D6$f!sf/fR!#D6b!$H['3!#lm\4EO!#cM9!{A%!~I$4!~I-4!#=h/4F!#=h$m!~J/m!~J5!xv,6!}U05!~G&n!#=#%3!$aJ%!s-%Q!s-%!#=#43fO!#_j4!s;$5S;o!~a25!~a&pQ;o!}/M4E!#guU4J!vlaK!vl%q!vl/q!vlD!v\,h!v\&h!v\&h!v\9h!v\7h!v\%r!{9&pQ;r!vLNJ!#c4E!#=x$4P!v4>:oQ30!'k,$!u]%:tf6f5!#<h&3i!#],<!tU$P!#`]E4R!tOB4!tO>j!tOBR!#^B@fg01cl!$:9,;s!$:9,;s!$:9/_!#>%4!$:9/dX!#=|+1l!#5a+3!{e02Q96g01eES;tQ1Bf4!#=<%_f1O2S;uO1S;v!s:+0O2S;wO1S;xO4O1S;yO4S;zQ3u!|d22Q;tQ17f4Q;uQ;wO4S;{O4S;|!sQ$!#6F7!tf$;zQ3z!yz&|!s1$!sR6!{E'0!tA03Q96!tD$Bf5!#?Q'!|?$}O1!s7+!uL$~O1O4O1O4S<0Q3[!u223!u2&5Q;}Q;~O4O4S<1!sN$!u/8!tU$<0Q3!#tl%<1!s1$!|'22f3Q9B!&F\$f2Q;yQ5<O5!s90{!s9$!s^$!$D8'O!&C4&!x';Q!w~0Q5!$BC$<2O1S<3!s;,0O2S<4O1S<5!uq%Q5?!wz<<2Q<4O4!sK&!~D3!t\O@!t\%6O1S<7!s;,!t\$8O1S<9!t\'B!t\=6Q<8!t\%!#[P5!|L&!tb/G!tY49SQ!'1A%<:!x{%!s8%!tV$;!x|%Q5CO!sc&!tH+:Q<;O4!s@$!u|@!t@9!'7+$<<!t@,!&7Z$<=!t@'D!t@4<Q<=O4!s@$!u`:!%vL%f0!%vL/<>!%vL,<>!%vL/!#J3<!sh-g01f\S<?!#3;-g01gLS<@Q9mf3O1Q<?!$aP%sQ1r!tm$H!#9m&S<A!#:S%3!#9A%;v!#:D+u!#:D2S<B!sU3x!sU,w!sU5CO4!#FKI!#Tr+!#fl%!#;&+9^!#Cj-<Df`O5S<!#`=%;MQ<E!#FD`!tI-!#fM$Q!t2'F!t2,F!#FD\!#J]&!#HG&;e!#HG5!sR3i!sR,i!#E\7hQ;if8f7!#E\$e!#HO-fQO7S<G!#E_R!wd2Q!yX-!y<3<3!xe+<2!xe5H!sU35!sU,4!sU5IO!$?6,5!#3V/4!#Dz$<JQ1FQ7IQ7JQ7K!y1,;F!#A$17HO1O5S<K!#4F14!#D^$<LQ<K!yDU!v%@7!uR,6!uR5M!sU39!sU,8!sU5N!v%4!uq&VQ7WQ7X!uq-O!uq3U!uq%O!#:n%LQ<O!zsKe!xj@:oQ3`f3f1O3S<P!s5+0O3S<Q!u#%:tf5f4!#B0&7^O2S<R!#B3<!t8?R!t8'S!s5+!t8$T!t88`O2S<U!t8;!#6{0h8!#6{0V!#6{-V!#6{WhdS<!$VH0<WQ9cQ1n!$E2$<Xf4g01iQS<Y!u^+BQ<CO3g01j9S<Z!s=6aS<[!s=2!#7^'30!#d+$<X!t6+!x'&!s2%!#52&1|f6Q1!'s0%2dQ1!${k$B!z&,\Q<EO3!{d=!sv6<\Q<F!sZ;O2f0!t_'{Q1|f7Q<\Q;hO3!s3,i!&Ol$!#4l$!s9$<G!$hv'!#4V$7!#4V87!#4V2!tm'Q<WQ<Xf4Q!w$-HQ<IO3Q!v{-!s8'[!s82!vv4!ua%4!ti$K!v=G!tN7MQ<N!tN1!s8'[!s82!tN@O!w1=e!u|FPQ<Q!tT1!s8'[!s82!tT-!#dN'!tT+R!u|[SQ<T!tN1!s8'[!s82!tN@U!u|B!~<&kI!~<1]!~</]!~<Xl5S<^Q<^!#eL+!$wx%!'TQ%!#V8/!$aV$1O2!#ek/^O!#V9/S<_!s[$3!vQ$^!s2%O1f6Q3r!s0$!s-<4:Q93g01lcO2S<`!s6+mNO2S<ai2a1!$wy$a00060!s#-S<b!tB-bQ!#fz0n9S<cQ9!&\R$9!+$9$2!#:S%0Q!#Wp,fcf5O2S<d!#Wo,<d!#:a2O4S<e!#K21;7Q!#_y':!#_y5!yt:1D!yw'dO2S<f!vQ,<fO1S<gf6Q4:Q<fQ9f!sM%Q1rQ9_!+Ak$<hO4O2S<i!sJ4sQ!sB'j!sf:6O1S<k!sJ%l!sf7!sB&mQ3r!t[&nQ<n!wE;o!u>+!#kC6nfS<p!{v&f4f1!w<&7f5O2!$@p-5Q!#c8'!%PS$!#d;2eO!#d;/<qfdO5S<!#[C&AQ<!#[CIi2b3sgni2c4bits!#70'!sI&b12cQ9~Q60O1S<s!#Xi1;00i2d2sf!s>2d!#_O%!{`35!{`D<`Q<a!vz;t!x~%!s{&<gf7Q<iQ<jQ<lQ<mQ!w^@u!w^@oRS<v!w^1!#CQ0!{|%ef7O2S<w!{|/!#Lx3O5S<x!#5'%:!#=+$Q3mf2Q<hO!&cm,9uO3S<yQ9|!%980S<zQ<r!#5]:!wf8!w^7Q9~Q3VO1S<!'T$2d00i2e2d!w{3e01!s[$[!#_i@!#5'/!#3s;Q!~w8l!~w,l!~wM!x`&!|h>Q!|c8!%k_%7O2!|k<!%Y3$Q!|M'|!|M,|!tnI!|><8O1S<}!w^5!|8@!{G/!zo>Q!yv-<zQ<|!yDQ}!yD:XO1S<~!yD5!y>:]!#dX8!#C^$!#zQ5]O!#zQL!#3C67!#3C_=!s{-=!vl2!#;YHdf6O2S=!$B\-=1!#;Y5=2!{`2:YQ!$@m&:^!$@]L!xyJ!{`<sf8!{`%S=3!{c29wQ;@O2S=4!s4$}!s4&5!{X\!$BD3!{PCb!#7q28!#7qK=6!v,?!#7lEff8O2S=7O1O2S=8!x:'7O2S=9!#7r3=:!|z&;Q<zQ;@!|zP!v67!#7U4!|r9!#7_3!$$P1!{5/!{A;!zJ8<!zJ,<!zJp!y~8BO2S=;!y~'!s4$<!y~]=!y~]!yN@!xT2B!xTQ!td6!#6e4!xT:~!#6C6f0Q9!xG,!#5{%3!#5{&3!#5{<9!#5{`=!#5o@4!#5o'=8Q!|:44S=>!z,/=4Q!#3YH!~j39!~jM?!#5qG6!#5q0:if:!#5q&@!zq2:5Q!%&l&:9!%&R7S=A!y0L:0!znR!x8,8!x8aB!vs3:!vsMC!#6_G6!#6_;hf:O2S=D!#6_$E!#6_&DO2S=F!#6_4G!}1&=Q<zQ9{!}1P!w#7Q9~Q:K!#@+3!}69!|^7!{m2!{<2;Q!#4oH!#4$,!zd?!z@7!%/O&:9!%/O7S=H!v?M2!z@Q!yO/!xw@!w}1:1!w}Q2!w}:L!w}I!#5x$3Q==!#5x?!#4{;!#Y}$!#4{'EQ!zV44S=IQ!~H9!|h3;!|hMJ!#4]C5O1f8!#4]0!%5^$!$wd$O5f<!#4i&KQ!#u,0!#og'?!#pW$=LQ!%2M3?!#p&$=M!%2M7S=N!x1L9~Q8<!wt4!ytA!yY3IQ!{09!zA-!vP?!ux4=LQ!%3P&=M!%3P7S=O!uXPA!uXI!zN+I!#{I@!v~9!sK3!tq8!#yd;!%1p$nfm!%0X%lfvO3S=P!#[y2kO2S=Q!#[|-=RfjO5S=S!#3t%AQ=S!vQ3S=T!t;5cfmQ=PQ!sf'U!sf,U!sf5VQ:IQ=SQ=Uf8f@!#za$n!si/fZ!$A?,2!#z^Hi2f2f!%0A$f!~3$=CQ<g!yN&!~c%!yW$!yH%!}$@6O1f9!}$4afk!}&%O5f=!}$'WQ2;Q=T!#UaP!&2E-eO5O1S=X!#5T5!u$H!tP&V!tPT^!tP2Y!tP5!yw$<f!tL,!#n3+!vZ<7O1f:!vZ4bfl!v\%O5f>!vZ'Z!}b,9!yD$CQ1Ffofn!zu&mfwO3S=[!zu3l!#cp0=\fkO5S=!$70%:GQ=]!#ZI^!w1=!u#9dfnQ=[Q!tU'^!tU,^!tU]!#vL'd!~:2!#7^'@!%JU'g020>Q!$wz$g020jg021GS=_Q9qg021o!sB&f;Q1s!$x|+!t+$g022^f1g023<g023]!x#2cfm!x%%O5f?!x#$2S=`g024HS=af0Q9_!%QL$!&/B$=aQ!sD%e!s?'f0!s?%`!%vI122O4O4S=bO3O2S=cO2O1O4S=d!#4i&!#4]-=QQ9yg025EQ!uL$Q!s]$!xm&e!#3y$f!#:v1@!se$7Q!t%$4S=gQ=!$Sk3!vw/!tH%!#43&!s{&!$1&%=gQ=!$1&4:IQ=fQ=hf8f@Q=c!#4t0e!#4t1]!#z|A!sF%;!$O/&8<Q8AQ29fh!&C\,fTO7O3S=i!}a%!$OC';!$OC&!s>2<!s>'!#|N$!#5l$!#PPC!#<UE!#Ii+7!#Ii;if;O2S=!%UD-=j!#j85=!&x$&>Q<zQ1Fflfk!~_&jftO3S=l!~_3i!~_2mfh!&`I$!#5YN7k!#=_6!#J]4d00!v?U!uK4afkQ=lQ!tyZv!ty92!ty5!#?]'J!#;CUv!#EE&9!xD-!$kv/fkf=O2S=n!xD/n!xD7o!uw&@Q<zQ=S!uiP!#;T]!tE1U!tEQ!#;Idv!#>}&:!v`-!$d90lf>O2S=p!v`/p!v`7q!uA&A!uA$]!yKQ!v@=!s}1^!s}O!#:3,!u`%7O1f;!u`-!%,s0mf?O2S=r!u`/r!u`5!$CiC1|fDQ!#v4'4!#v4$!#u~6=sQ1Ffrfq!#3F%pfzO3S=t!#3F2o!#3F1ufn!}K=!t^:!t:%gfqQ=tQ!shA!#Hv01|fE!uD,5!uD>vQ1Ffsfr!uD&qf{O3S=w!uD3p!uD2xfoO5S=y!$67$EQ!sn%hfrQ=wQ!sD'z!$6H$=yQ=z!sJ%29fs!sL/f_!&|c$!#Gx$!s+$^f!$bkF!#;0N!#:i<!#:Q,!%QB3<!#;6G!$dC+[Q3]Q3_!$dC=3aQ!+Z=&1!$`]?5?O!$`]2!#`9+t!s20!~w0!#sWGQ7Mf4O2S={!|A/{!|A4!$Ck,!#|7$bQ!%#0&;e!$~xL!#W[15!#W[L|Q!#I}B!#t,6d!&U@%5S=}Q!#]x1!%HI0:VO1Q:W!%H5,VO1foO3S=~Q1R!sF%1T!s-$O5S>0!$ck$!s-%Q!s-%!$ck4>!|1$!$Fv1!s;$5S>!#_F&^Q>1!#J\]!%&d3;0!#]U4!#f]84!#f]_>2!x>-oQ!#CBF!#uf;Q8Of6O2S>!%hl->3!#7a5!#5d$9Q<zQ>!#`~P!vG7Q9~Q3f!#`~5!s83!$#W%5?!$kWU!'}Z$!}x|Z!}x$>4!vX/4!}xHT!}x,T!}xS!}HY6f!}H+>5!}HA7sO1Q:g!}H,7s!}H&>6Q1R!sF%1T!s-$O5S>7!}H&7!}H&7!}H97!}H77!si%8!}H,8!}H_U!}HQ!|WqX!|W%9!x}/9!|WB8!|WQU!|W:h!|WNB!$qbK5C!|?]!%3K$0f4O3!$T<'3f7f1Q!%2H=!{JI!#9H$:tf5!%Q0/=~Q:VO2O2S>:!%Q3A!vt2!#J&5!yLx!%Xr$3f6O3!xu2:!xuQ!u#6!xu$i!#uMI9~Q5C!$v&E5D!xoa2!xo9\!xob>5!xo8>6Q7s!xo%;!xoQ]!xo~!xo26f!xo8;!xoQ]!xo:j!xoND!$zJ@hg025b!$S//><!$S/,><!$S//!$zL/i2g3sr!+:%$gi2h3ds!+TY$h!$S=026NS>=Q9!&>N'!+,L3>=Q1:!$,P$1:f!++S%!+@i+!&>R%1O2S>>O1O3S>?Q3vO3S>@!sR%>>!s6&A!#9L/0S>B!#='-!$u;0!']P%1!+3f$!#bJ02f!+3}%!#8#1i2i3di!$pD$i0!#:Z'!u;<>?Q3{O3S>C!tw,!s6$D!tw3E!tw=5!${+$>F!&H|$>G!sI24cO4S>H!sD&I!#<G0S>J!t|3!+1--!u+%3!tK&2Q1|!+zT$!wA/]f0O2S>K!wA%L!+1?'1Q>K!s3$!uB1!sr+!tt/1!u?$6O1S>MO4S>NQ42!w:21!+7h$>O!sA$!u<1!u91!u+9>L!+2t$!th+5!th?>NQ45!tP%>O!s1$!t@D!xR'0Q!ym1>F!&My$>P!s4$H!s4&Q!u9F0Q>EQ!wh42!uQ&!#CF&0Q>@Q!{B3!sB,CQ!ye3O2f2!+5t+!v9%XO5!s90K!s9$!s^$!&EH+!tD2PQ!u<3!sB,GQ!z%3!tD$9B!t1,M!tD%!s9-4e!tD6!s41!+7i,!~|/!za@Q3C!zb%!&F-$4E!xu+R!s3$!u:8!z_78O1S>SO4Q4E!z\5g!s>&!xF?!~j/!u%BJ!u%%!&G/$4J!u%+T!s3$!u%=>NQ4J!zx,J!t_C!%&:+!teD!&Hn$!te$!&Gw$4P!te+U!s3$!zB82Q9Gf1Q>S!sV%!s3$4g!sV3000!vJX!&I\$!tc$!,lO$4R!tc+V!s3$!tc@M!sV%!tc%e!sV3!tc6!%70/27;!%70,>W!%70,>W!%70/!$ge4i!s`,!tb$!%7$&!,R_$1Q17g027gS>XQ9mf2O!%{L&2!#K8-f[!uq%Y!#K7-Y!#K732O2S>ZQ!+b$&1Q>ZQ!+ap0!s9%!+a\$!+@]'!tV&Q!tQ@Q2q!tR%[!tR/[!tR7Q!+an/!t+Jw!t+%\!t+/\!t+9!+bN4!t25:oQ2lf2f0O!+{v$!+b`/!sU9^!sU/!+br428R!x7&3S>]!+RS,>]!+RS/!%<u0!sX&i2j1ii2k2sz!uH$j000S2112>12=!s-33!s-%?12=4112A!s1$@12=5112k12C!sE0k!sE+4112H!sB0!s4+I!s40@!t02!sM;5112L12K12J!s:%!s^-0101!sT1!sb5Q12P12O!s:%6!s7312@7!sY%!s=3!sp0U!s4,V!s4&W!u40W!uw+!su&!sE+@12`12_6!s=5_!sm0_5!sH3!s7Ih12g!sj+4112i!sH+3!t-,i2l2HgpB212!+-?$1fEf3f0!'7e&!s446!s409f@O!&p?$=fYfXQ1h!z7%!s2$!z6%i2m3H!,my%mi2n3H!,mz%n!#ku,!#b0$12!s/&i2o1H!sK$oi2p2H!+zu$p!sW+1!sW3!sR'q2H!#mN$q!sREr2HR!s2$r!sR?2!';T&o!s+$5!s+$!'&M$!$8:%i2s2R!#F/$s!#Jv-i2t6c_regsi2u7c_f!s1%v4c_pci2w6c_fcsri2x!sM$sv!}3$A00015112t12u12v12w12x!t+$0i2y3rv!t]%yi2z3fc!s3%zi2{2p!s2%{i2|2f!s2%|i2}2R!s2%}!tj/!t9>i2~2!s}&~!s+$j!s+$ko").
Qed.

#[local] Arguments access_value {A} _.
#[local] Arguments accessed_ranges {A} _.

Section Lift.
Variable segs : list Segment.

Definition res_eqv (r1 r2 : machine_result (access_report (core * (word -> option byte)))) : Prop :=
  match r1, r2 with
  | MachineOk a, MachineOk b => accessed_ranges a = accessed_ranges b /\ snd (access_value a) = snd (access_value b)
                                /\ core_eqv (fst (access_value a)) (fst (access_value b))
  | MachineFault, MachineFault => True
  | MachineUnmodeled, MachineUnmodeled => True
  | _, _ => False
  end.

Lemma interp_eqv : forall t1 t2, eff_eqv t1 t2 -> forall m, res_eqv (interp_eff_accesses segs t1 m) (interp_eff_accesses segs t2 m).
Proof.
  induction 1 as [c1 c2 H|c1 c2 H|c1 c2 H|c1 c2 H|c1 c2 H|c1 c2 H|n a k1 k2 Hk IH|n a v k1 k2 Hk IH]; intros m; cbn [interp_eff_accesses res_eqv];
    try exact I.
  - cbn [res_eqv accessed_ranges access_value fst snd]. split; [reflexivity|]. split; [reflexivity|exact H].
  -
    destruct (ov_read_bytes segs m a (width_bytes n)) as [bs|];
      [| first [exact I | destruct (range_meets_vvar segs a (width_bytes n)); exact I]].
    specialize (IH (bv_extract 0 n (le_bytes_to_word bs)) m).
    destruct (interp_eff_accesses segs (k1 _) m) as [r1| |], (interp_eff_accesses segs (k2 _) m) as [r2| |];
      cbn in IH |- *; try contradiction; try exact I.
    destruct IH as (E1 & E2 & E3). cbn [accessed_ranges access_value]. rewrite E1. split; [reflexivity|]. split; assumption.
  - destruct (store_ok segs m a (width_bytes n));
      [| first [exact I | destruct (range_meets_vvar segs a (width_bytes n)); exact I]].
    specialize (IH (write_to_mem m a (Z_to_le_bytes (width_bytes n) (bv_unsigned v)))).
    destruct (interp_eff_accesses segs k1 _) as [r1| |], (interp_eff_accesses segs k2 _) as [r2| |];
      cbn in IH |- *; try contradiction; try exact I.
    destruct IH as (E1 & E2 & E3). cbn [accessed_ranges access_value]. rewrite E1. split; [reflexivity|]. split; assumption.
Qed.

Definition ms_eqv (ms1 ms2 : machine_state) : Prop :=
  regs_eqv (ms_regs ms1) (ms_regs ms2) /\ ms_fregs ms1 = ms_fregs ms2 /\ ms_pc_val ms1 = ms_pc_val ms2
  /\ ms_svc_pending ms1 = ms_svc_pending ms2 /\ ms_resv ms1 = ms_resv ms2 /\ ms_fcsr ms1 = ms_fcsr ms2
  /\ ms_mem ms1 = ms_mem ms2 /\ ms_rom ms1 = ms_rom ms2.

Definition mres_eqv (r1 r2 : machine_result (access_report machine_state)) : Prop :=
  match r1, r2 with
  | MachineOk a, MachineOk b => accessed_ranges a = accessed_ranges b /\ ms_eqv (access_value a) (access_value b)
  | MachineFault, MachineFault => True
  | MachineUnmodeled, MachineUnmodeled => True
  | _, _ => False
  end.

Lemma ms_reg_eqv : forall ms1 ms2 r, ms_eqv ms1 ms2 -> ms_reg ms1 r = ms_reg ms2 r.
Proof.
  intros ms1 ms2 r H. unfold ms_reg. destruct (bv_eqb r 0) eqn:E; [reflexivity|].
  apply (proj1 H). intros ->. discriminate E.
Qed.

Lemma dea_eqv : forall ms1 ms2 w, ms_eqv ms1 ms2 -> mres_eqv (decode_exec_accesses segs ms1 w) (decode_exec_accesses segs ms2 w).
Proof.
  intros ms1 ms2 w H. pose proof H as H0. destruct H as (HR & Hf & Hp & Hs & Hrv & Hfc & Hm & Hrom).
  unfold decode_exec_accesses. destruct (is_ecall w).
  - cbn. split; [reflexivity|]. rewrite (ms_reg_eqv _ _ 17 H0). repeat split; auto.
  - destruct (decode_any w) as [[i isz]|]; [|destruct (is_defined_illegal w); exact I].
    assert (Hc : core_eqv {| c_regs := ms_regs ms1; c_fregs := ms_fregs ms1; c_pc := ms_pc_val ms1; c_fcsr := ms_fcsr ms1; c_resv := ms_resv ms1 |}
                          {| c_regs := ms_regs ms2; c_fregs := ms_fregs ms2; c_pc := ms_pc_val ms2; c_fcsr := ms_fcsr ms2; c_resv := ms_resv ms2 |}).
    { repeat split; cbn; auto. }
    pose proof (interp_eqv _ _ (exec_eqv (Z_to_bv 64 isz) i _ _ Hc) (ms_mem ms1)) as HI.
    rewrite Hm in HI |- *.
    destruct (interp_eff_accesses segs (exec _ i _) (ms_mem ms2)) as [r1| |] eqn:E1;
    destruct (interp_eff_accesses segs (exec _ i {| c_regs := ms_regs ms2; c_fregs := _; c_pc := _; c_fcsr := _; c_resv := _ |}) (ms_mem ms2)) as [r2| |] eqn:E2;
      cbn in HI |- *; try contradiction; try exact I.
    destruct HI as (E3 & E4 & E5). destruct (access_value r1) as [c1 m1] eqn:V1, (access_value r2) as [c2 m2] eqn:V2.
    cbn in E4, E5 |- *. subst m2. split; [exact E3|].
    destruct E5 as (HR' & Hf' & Hp' & Hfc' & Hrv'). repeat split; auto.
Qed.

Lemma step_accesses_eqv : forall ms1 ms2, ms_eqv ms1 ms2 -> mres_eqv (step_accesses segs ms1) (step_accesses segs ms2).
Proof.
  intros ms1 ms2 H. pose proof H as H0. destruct H as (HR & Hf & Hp & Hs & Hrv & Hfc & Hm & Hrom).
  unfold step_accesses. unfold ms_pc. rewrite Hp, Hm.
  destruct (fetch_word segs (ms_pc_val ms2)) as [w|]; [apply dea_eqv, H0|].
  destruct (fetch_word_ov segs (ms_mem ms2) (ms_pc_val ms2)) as [w|]; [apply dea_eqv; exact H0|].
  destruct (fetch_tail_any segs (ms_mem ms2) (ms_pc_val ms2)) as [w|]; [apply dea_eqv; exact H0|].
  destruct (fetch_failure segs (ms_mem ms2) (ms_pc_val ms2)) as [st'| |]; cbn; try exact I.
  split; [reflexivity|]. repeat split; auto using regs_eqv_refl.
Qed.

Lemma mi_account_step_eqv : forall ms1 ms2 model, ms_eqv ms1 ms2 ->
  match mi_account_step segs ms1 model, mi_account_step segs ms2 model with
  | MachineOk (a1, m1), MachineOk (a2, m2) => ms_eqv a1 a2 /\ m1 = m2
  | MachineFault, MachineFault => True
  | MachineUnmodeled, MachineUnmodeled => True
  | _, _ => False
  end.
Proof.
  intros ms1 ms2 model H. unfold mi_account_step. pose proof (step_accesses_eqv ms1 ms2 H) as HS.
  destruct (step_accesses segs ms1) as [r1| |], (step_accesses segs ms2) as [r2| |]; cbn in HS; try contradiction; try exact I.
  destruct HS as [E1 E2]. rewrite E1.
  destruct (materialize_model_accesses model (accessed_ranges r2)); [|exact I]. split; [exact E2 | reflexivity].
Qed.

Lemma sys_input_eqv : forall ms1 ms2 x8, ms_eqv ms1 ms2 -> sys_input segs ms1 x8 = sys_input segs ms2 x8.
Proof.
  intros ms1 ms2 x8 H. pose proof H as H0. destruct H as (HR & Hf & Hp & Hs & Hrv & Hfc & Hm & Hrom).
  unfold sys_input, syscall_args, ms_gpr.
  assert (G : forall i, (i < 6)%nat -> reg_get (ms_regs ms1) (Z_to_bv 5 (10 + Z.of_nat i)) = reg_get (ms_regs ms2) (Z_to_bv 5 (10 + Z.of_nat i))).
  { intros i Hi. apply HR. intros Hc. apply (f_equal (@bv_unsigned 5)) in Hc.
    do 6 (destruct i as [|i]; [vm_compute in Hc; discriminate Hc|]). lia. }
  rewrite (G 0%nat), (G 1%nat), (G 2%nat), (G 3%nat), (G 4%nat), (G 5%nat) by lia.
  unfold ms_read_byte, ms_writable_byte. rewrite Hm, Hrom. reflexivity.
Qed.

Lemma apply_effect_eqv : forall ms1 ms2 eff, ms_eqv ms1 ms2 ->
  ms_eqv (advance_past_svc (apply_effect ms1 eff)) (advance_past_svc (apply_effect ms2 eff)).
Proof.
  intros ms1 ms2 eff H. destruct H as (HR & Hf & Hp & Hs & Hrv & Hfc & Hm & Hrom).
  unfold advance_past_svc, apply_effect, set_reg, ms_pc. cbn.
  destruct (bv_eqb 10 0); cbn; rewrite ?Hf, ?Hp, ?Hrv, ?Hfc, ?Hm, ?Hrom; repeat split; auto.
  apply regs_eqv_set, HR.
Qed.

Definition cfg_eqv (c1 c2 : config) : Prop := ms_eqv (cfg_ms c1) (cfg_ms c2) /\ cfg_model c1 = cfg_model c2.

Definition st_eqv (s1 s2 : step_to) : Prop :=
  match s1, s2 with
  | SNext c1, SNext c2 => cfg_eqv c1 c2
  | SError, SError => True
  | _, _ => False
  end.

End Lift.

