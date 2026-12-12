(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import Gz.GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.Spec Require PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzC3 Require GzPrintf GzVsOf GzPf80.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.P Require F_fpglue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Spec Require PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzC3A.PiecesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_VsE0A () := KReplay.lz_vm "##~iI47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only6GzADrv5VsE0A3APM3dir00I9!t1m2Gz5GzOps6gz_arg00!uU,4Init5Logic2eq!s@49Datatypes6option!sH>4prod!sF?list00C!v[|PPM=conv_pieces_fC9!t9z5dir_P!u@~GP7gz_parg!t3|2PA!vL2!t8~!uD'K!z7;1!yM=bool00C!sF<negbC56Stdlib6ZArith6BinInt1Z3eqb!uOo5GzFPA4Spec;PrintfModel4d_ty!t6~!t6'5T_INTK!}[C2!tY~!tY'3d_tK!#5}>2!sD=8positive01!sKG!spH3!uj~!uj';tail!|?&!z1<4land!z2~!z2-fl!t6~!t6'8LEFT_ADJ!x\@1!v->not!tv~!tv+ZERO_PAD!{c~!{c-wK!#;/@1!sFB2!vO<6modulo!#5&<lt!#5&~!#5&&:INTMAX_MAX!tY=po!u~>prod!y/>3opp!y-~!y-+MARK_POS!t:~!t:'7PAD!t9~!t9/:int!#49&!{W~!{W,p!#5&~!#5&+x!t6~!t6+:dec_digits!#A,{3PPM!#>Vs!t04!#>P$!t1~PM3d_t!t/~PM!#<E/!wU~M!#;ys!t04!#;s'!t4~PM!#;1w!xf7w!t/~PM!#9X-!vM~M!#8Pw!t44!#8Jv!vQ5!#8Dx!xj7p!}A~!}A$x!t0~PPM!#82,K!t6n7PlainE0!#:Z4parg03!t:o!#;l:!t8&!#[j~1C!#TY68eq_ind_rC;!x$}f3GSF9f128_of_d!y;}A!#=7~!#=7,DBL!#We<andb!uY~!uY$!|x~!#c9$_p!uW<3orb!tL~!tL$w!#MB=e!v|~!v|%!#?9~!uV%t!uV=sub!#:t~M7INT_MAX!#\bC!#ON=ad!#X^~!#X^&!|w&!t7n4GzFP!t6$9SoftFloat!#4Fx!#P]:!wC&!#6l~f3C!#6l~!#6l+PPf>!t5+_sameC!#=,u6Common!ww7!#>D~!#>D16!#>D~!#>D/6!#>D~!#go~!#go'5T_PTR!}ny6Prelim7zlength!#4Q<min!#:`+5Lists7ListDef6firstn!#`=<to_nat!#?'~M!vB&!xYn!v=7!|/~!|/31!|/~!|/11!|/~g03".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Module PPM := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.Spec.PrintfModel.
Module APM := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Spec.PrintfModel.
Module PGP := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzC3.GzPrintf.
Module PVs := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzC3.GzVsOf.
Module PPf := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzC3.GzPf80.
Module PFG := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.P.F_fpglue.
Module PA := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzC3A.PiecesA.

(** GzFPA's directive as the plain model's *)
Definition dir_P (d : APM.dir) : PPM.dir :=
  PPM.mkDir (APM.d_fl d) (APM.d_w d) (APM.d_p d) (APM.d_xp d) (APM.d_t d) (APM.d_ty d).

(** the conversion state: the same, except GzFPA's "ll" one, which the plain model refuses *)
Lemma conv_state_P : forall s,
  match APM.conv_state s with
  | Some (ty, ps, n) => if ty =? APM.T_LLONG then PPM.conv_state s = None else PPM.conv_state s = Some (ty, ps, n)
  | None => PPM.conv_state s = None
  end.
Proof.
  intros [|t s']; [reflexivity|]. unfold APM.conv_state, PPM.conv_state.
  change APM.conv_type_z with PPM.conv_type_z. change APM.conv_type with PPM.conv_type.
  change APM.ZTPRE with PPM.ZTPRE.
  destruct (t =? 122) eqn:E122.
  - destruct s' as [|t2 s'']; [reflexivity|]. unfold PPM.conv_type_z. destruct (t2 =? 117); vm_compute; reflexivity.
  - destruct (t =? 108) eqn:E108.
    + apply Z.eqb_eq in E108. subst t.
      destruct s' as [|t2 [|t3 s'']]; [vm_compute; reflexivity | vm_compute; reflexivity |].
      destruct (t2 =? 108); [| vm_compute; reflexivity].
      unfold APM.conv_type_ll. destruct ((t3 =? 100) || (t3 =? 105)); vm_compute; reflexivity.
    + unfold PPM.conv_type.
      repeat match goal with |- context [if ?b then _ else _] => lazymatch b with context [t] => destruct b end end.
      all: vm_compute; reflexivity.
Qed.

(** one shared match of the two directive parsers: a scrutinee with no match in it, other than [conv_state] *)
Local Ltac dsh :=
  match goal with
  | |- context [match ?x with _ => _ end] =>
      lazymatch x with
      | context [APM.conv_state] => fail
      | context [PPM.conv_state] => fail
      | context [match _ with _ => _ end] => fail
      | _ => destruct x
      end
  end.

(** the directive parsers: the same, except where GzFPA's reads an "ll" directive *)
Lemma parse_dir_P : forall s,
  match APM.parse_dir s with
  | Some (d, s') => if APM.d_ty d =? APM.T_LLONG then PPM.parse_dir s = None else PPM.parse_dir s = Some (dir_P d, s')
  | None => PPM.parse_dir s = None
  end.
Proof.
  intros s. unfold APM.parse_dir, PPM.parse_dir.
  change APM.is_digit with PPM.is_digit. change APM.parse_flags with PPM.parse_flags.
  change APM.getint with PPM.getint.
  repeat (cbv beta iota zeta; dsh).
  all: cbv beta iota zeta; try reflexivity.
  all: lazymatch goal with
       | |- context [APM.conv_state ?x] =>
           pose proof (conv_state_P x) as CS; revert CS;
           destruct (APM.conv_state x) as [[[ty ps] n]|]; intros CS; cbv beta iota in CS |- *
       end.
  all: first [ (rewrite CS; reflexivity)
             | (cbn [APM.d_ty]; revert CS; destruct (ty =? APM.T_LLONG); intros CS; cbv beta iota in CS |- *;
                rewrite CS; reflexivity) ].
Qed.

Section Loop.
Variable FPP : Z -> Z -> Z -> Z -> Z -> option (list Z * Z).

(** no gz argument converts at T_LLONG *)
Lemma conv_ll : forall cnt d a, APM.d_ty d = APM.T_LLONG -> PA.conv_pieces_f FPP cnt d (PA.gz_parg a) = None.
Proof. intros cnt d a H. destruct a; unfold PA.conv_pieces_f; cbn [PA.gz_parg]; rewrite H; reflexivity. Qed.

(** one conversion of a gz argument: the same text *)
Lemma conv_P : forall cnt d a,
  PPM.conv_pieces_f FPP cnt (dir_P d) (PGP.gz_parg a) = PA.conv_pieces_f FPP cnt d (PA.gz_parg a).
Proof.
  ltac2:(KReplay.run1z (kr_t_VsE0A ()) [] "##YHp%1p%2p'2g0000S10g000Ng0021S11Q11g003OS12g003iS13g004KS14g004kS15Q15Q10O1O1S16Q10O2S17O1S18g005KS19p,3FPPf3g0076S1:f2O1g008US1;f0O1O4g00::S1<!sP'f2g00;dS1=!sF%O3f0Q!ti$=HS1>Q!t&$=bS1?!s1%>BS1@g00>`S1Ag00?=S1Bf3!t5$@eO!t>%BNQ!tg%CQ!s^$Q!sQ$C0S1D!sQ&DWS1Eg00E5S1FQ1Fg00EZS1GQ!s%&Fg00F?S1HO1!s$/S1IO2g00FdS1Jf4g00HSS1K!t4$0Q1AQ1Kg00I1S1L!t7&JYS1M!sZ$LES1NO2Q!sA%Q1KQ!sK+LcS1Og00MAS1PO1O2n010!s#$2!wq%QQ1OQ!sA%S1Rg00NmS1S!sn%EQ1H!sl$PTS1T!wg$g00Q4S1U!vg%QTS1Vf0!sP$G!s%:!u^-S1WO1S1X!s6&2Q!s{&O3S1YO6Q14!ub$!xy%!v{$?!s:1O2S1Zg00R4S1[g00RQQ1Vf0g00T?S1\!tV'!tA$S1]!s6$X!s]%^O2S1_!vM$T\S1`!t80Vg00U<Q1_O1Q1^O2Q!uW$!se$F!w{%!s/'!t%&a!uI'!u9,O4S1b!u$$ZQ1@!wx%Q1Qg00UYO2Q1NO2O1Q!tG2_!t81!t2%aO1S1c!t-7d!t-8WE!t-HW!st3e!sT6!sF&4S1f!y@1!s401!s4-101g00Y0f6!zj/Q1Lf5O1Q1M!tj&!s7+!sA,!z6'!t71Q1Sf5!z#$Z^S1g!s2&\ES1hf5O1f1!x^$]mf1O1O8i201xi214argii226prefixn20011!sv$120121122!u&1!uF1S1iO2Q12!z3'8!w%%g00_[Q1:f3!xe%jg00a=!w/%!~_0b`!sL-kQ!~&&dAS1lf4Q!}}4ejS1m!sX-ng00gLS1o!vK+n!s[$nQ!}s$i2S1p!}s7q!vc$!sA$S1rg00jXS1s!t#-t!}{'!xH'Q!|w=ZQ!|b$l9Q1_O2Q!{36qg00ma!z'-d!sI8oG!sI-eQ!y`Q10l!y`3!vH$5!uG%uQ!vC-u!sE$u!u{,!y`3s!s`+g012TS1v!s7/45S1w!s7+!yo%15W!yo%!yXSQ1iO3e!yY'!#:M&4!wR&g017?!#9}$Q!#:@'4f3g018k!#:=&!sd<Q1;g01:US1x!sR$!sl3Q1=Q!sA,O3ei231vpB0123f!xP$0g01<3!s-&Q!s:&!{V71><f4!t~$?^S1y!{Q0g01AAS1zg01A_f4O1!yG$1CAS1{!s5%NO2O2!sV/DbS1|Q1[!#9B+1E?S1}f4O1O2g01F`S1~Q1\Q!#7T%GQ!#5P%2S20Q!s~%!s{+3!zw$!zt'0O2S21Q18!v#&0Q!s~%!s\&!}%11G=S22!s>%!yW+!s7'K!s0+!y_9g01H!ug$O5!tP1Q18f0!v_'|Q1[f0!t$$S23!v:%J@S24g01J]S25f8O2f0!uD&g01LBS26Q17Q1`Q16!su$U!t''f!}h%!#AL&O3S27g01LdS28f8!sl$4O2S29!tx1i242p0i253outi261r!{-&4!{-$1125126Q1Cn1!{D'21!sE%!}M<!s44!yH/Q1B!yF&MAS2:!#5q1zQ1h!y?&Q1g!y:7Q!y50Q1S!x_%Q1~Q20!sZ&!xn-!x^-g01NjS2;f1!s^+!t2+!#9~0!s9$!#9~-!xc&!s0'!#9~:D!xaF!xW$Q!xR$PTS2<!xR0Q!we3!wSvO3i271z!~K$7Q1>!~02Q!#FA$Q!wa93!wa+3!wa&S2=!wd@3!wd13!wd;Q2;!#3l$!#Dy%!t0&QQ!#GN$!vtJQ2<f7!vo0!|>127Q28f7!{u,>!w6~!w6%S2?O2g01R?f0!{^$Sjf0O1O6!#6L4Q1jQ!#6A1!w>$w!#=7'!v{$v!#=F+2@!wK&A!wK>t!wG+2@!|%<UV!wE%tQ2@Q1qQ1k!w9L5!w92!vr~!vr&Q2?!#<&@WE!#<&8Y1!#<&IZ[S2B!#<&;!sA,O3ei281b!|]$8!va%!vP'!|i:g01\9!xS42=!wj$<g01]bQ10f0O2S2C!wv+Jf4Q1R!|,+?!{4$=Q2Cg01_GS2DQ2C!|o+!wG1S2E!#CT&g01_dS2F!#=o$`CS2GQ2EO1f0O3O6!{,AHO2!zq8g01`c!uF5A!uF$5g01bF!uF+I!uF+lf4Q1rQ1t!uB'AQ2IQ2D!s+$@!u95J!#Eg'!u4$Q2GQ2J!u/GQ2H!yBAcf!yB9eR!yBJg<S2K!yB=K!yB091s!yB$9f0O1i2:1gi2;4bitsn0112:00031112!s'$;11129i2<1a!s[$<i2=1d!s1$=i2>3cnt!s3$>o").
Qed.

(** printf's pieces over the gz arguments: the same, at any fuel *)
Lemma loop_P : forall fuel s args cnt,
  PPM.printf_pieces_loop_f FPP fuel s (map PGP.gz_parg args) cnt
  = PA.printf_pieces_loop_f FPP fuel s (map PA.gz_parg args) cnt.
Proof.
  induction fuel as [|fuel IH]; intros s args cnt; [reflexivity|].
  destruct s as [|c s0]; [reflexivity|].
  cbn [PPM.printf_pieces_loop_f PA.printf_pieces_loop_f].
  change APM.lit_run with PPM.lit_run. change APM.INT_MAX with PPM.INT_MAX.
  change (@OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec.Prelim.zlength Z)
    with (@OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Prelim.zlength Z).
  destruct (c =? 0); [reflexivity|].
  lazymatch goal with |- context [skipn ?k (c :: s0)] => destruct (skipn k (c :: s0)) as [|c1 s2] end;
    [reflexivity|].
  lazymatch goal with |- context [if (c1 =? 37) && ?b then _ else _] => destruct ((c1 =? 37) && b) end;
    [reflexivity|].
  lazymatch goal with |- context [if 0 <? ?l then _ else _] => destruct (0 <? l) end.
  - lazymatch goal with |- context [if ?a <? ?l then _ else _] => destruct (a <? l) end; [reflexivity|].
    rewrite IH. reflexivity.
  - pose proof (parse_dir_P s2) as PD. revert PD.
    destruct (APM.parse_dir s2) as [[d s3]|]; intros PD; cbv beta iota in PD.
    + destruct (APM.d_ty d =? APM.T_LLONG) eqn:EL; try rewrite EL in PD; cbv beta iota in PD; rewrite PD;
        (destruct args as [|a args']; [reflexivity|]); cbn [map].
      * rewrite conv_ll by (apply Z.eqb_eq; exact EL). reflexivity.
      * rewrite conv_P. destruct (PA.conv_pieces_f FPP cnt d (PA.gz_parg a)) as [[ps1 cnt']|]; [|reflexivity].
        rewrite IH. reflexivity.
    + rewrite PD. destruct args; reflexivity.
Qed.
End Loop.

(** E0's vsnprintf is PiecesA's (IVsnBr's GVS_A at E0's model) *)
Theorem gvs_e0_A : forall fmt args, PVs.gvs_of PFG.FPP_gz fmt args = PA.gvs_of PA.FPP_gz fmt args.
Proof.
  intros fmt args. unfold PVs.gvs_of, PA.gvs_of, PPM.printf_pieces_f, PA.printf_pieces_f.
  change PA.FPP_gz with PFG.FPP_gz. rewrite loop_P. reflexivity.
Qed.
