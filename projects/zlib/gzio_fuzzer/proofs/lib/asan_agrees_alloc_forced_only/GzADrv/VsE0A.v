(* SPDX-License-Identifier: MIT *)
(** * GzADrv.VsE0A — E0's vsnprintf is GzC3A/PiecesA's

    The eq row's gz model is E0's, whose vsnprintf is the plain instance's [GzVsOf.gvs_of F_fpglue.FPP_gz] (PlainE0's
    c3 printf model).  The ASan vsnprintf interceptor's contract (GzC3A/IVsnBr's [vsn_callA_okA]) asks for a model
    whose vsnprintf is GzC3A/PiecesA's copy of it (its section hypothesis [GVS_A]).  [gvs_e0_A]: the two are the same
    function.  PiecesA is the plain Section Pieces over GzFPA's printf model, and the two models differ only in:
    - their [dir] records and [parg] inductives (GzFPA's [parg] has [PA_ll], which [gz_parg] never makes);
    - [conv_state]: GzFPA's also reads "%lld" / "%lli" (type T_LLONG), which the plain one refuses; no gz argument
      converts at T_LLONG, so both texts fail there;
    - the widening: PlainE0's Common/SoftFloat's [f128_of_d] against GzFP's, equal by GzC3/GzPf80's [f128_of_d_same].
    Both [FPP_gz] are GzFP's fmt_fp from an empty output. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import Gz.GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.Spec Require PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzC3 Require GzPrintf GzVsOf GzPf80.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.P Require F_fpglue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.Spec Require PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzC3A.PiecesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_VsE0A () := KReplay.lz_vm "##zCI47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only6GzADrv5VsE0A3APM3dir00I9!t'g2Gz5GzOps6gz_arg00!uI,4Init5Logic2eq!s@49Datatypes6option!sH>4prod!sF?list00C!vOvPPM=conv_pieces_fC9!t3t5dir_P!u4xGP7gz_parg!t,v2PA!v:2!t2x!u8'K!yq;1!y/=bool00C!sF<negbC56Stdlib6ZArith6BinInt1Z3eqb!uIi5GzFPA4Spec;PrintfModel4d_ty!t0~el5T_INTK!}1C2!tS~el3d_tK!#5A>2!sD=8positive01!sKG!spH3!ud~el;tail!{y&!yq<4land!yr~!yr$fl!t0~el8LEFT_ADJ!xJ@1!uz>not!tp~el8ZERO_PAD!{E~!{E$wK!#:9@1!sFB2!vC<6modulo!#4R<lt!#4R~el:INTMAX_MAX!tS=po!ux>prod!xu>3opp!xt~el8MARK_POS!t4~el7PAD!t3~!t3%:int!#3a&!{9~l3d_p!#4L~l4d_x!t0~del:dec_digits!#?}u3PPM!#=Tm!t&4!#=N$!t'z3d_t!t%z!#;C/!w=|!#:wj!t&4!#:q'!t-{!#:/p!xH7w!t%z!#8V-!v;z!#7Np!t-4!#7Hp!v?5!#7Br!xL7p!|c}x!t&{!#70,K!t0h7PlainE0!#9L4parg03!t4i!#:X:!t2&!#Y6x1C!#RC68eq_ind_rC;!whwf3GSF9f128_of_d!xuwA!#;u~PM5T_DBL!#U=<andb!uM}!|HyA!~O&!uK;3orb!tF}w!#K8=e!vj~!#=qx!uJ%t!uJ=sub!#9lzINT_MAX!#YzC!#M8=ad!#V&~el!|M&!t1h4GzFP!t0$9SoftFloat!#3br!#NA:!w1&!#5|zC!#5|~!t3&>!t/+_sameC!#;wo6Common!w_7!#=0~!#=0'6!#=0~!#=0%6!#=0y2!}8~!}8$PTR!}8s6Prelim7zlength!#3g<min!#9^+5Lists7ListDef6firstn!#]7<to_nat!#=o|PTR!#q&h!v17!{]~!{],1!{]~!{]'1!{]z3".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Module PPM := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.Spec.PrintfModel.
Module APM := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.Spec.PrintfModel.
Module PGP := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzC3.GzPrintf.
Module PVs := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzC3.GzVsOf.
Module PPf := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzC3.GzPf80.
Module PFG := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.P.F_fpglue.
Module PA := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzC3A.PiecesA.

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
  ltac2:(KReplay.run1z (kr_t_VsE0A ()) [] "##YHp%1p%2p'2g0000S10g000Ng001kS11Q11g003CS12g003]S13g004?S14g004_S15Q15Q10O1O1S16Q10O2S17O1S18g005?S19p,3FPPf3g006dS1:f2O1g008=S1;f0O1O4g009\S1<!sP'f2g00;@S1=!sF%O3f0Q!ti$<^S1>Q!t&$=8S1?!s1&XS1@g00>6S1Ag00>SS1Bf3!t5$@5O!t>%AXQ!tg%CQ!s^$Q!sQ$B:S1D!sQ&C[S1Eg00D9S1FQ1Fg00D^S1GQ!s%&Fg00ECS1HO1!s$/S1IO2g00EhS1Jf4g00GQS1K!t4$0Q1AQ1Kg00GoS1L!t7&IQS1M!sZ$K7S1NO2Q!sA%Q1KQ!sK+KUS1Og00L3S1PO1O2n010!s#$2!wq%QQ1OQ!sA%S1Rg00MYS1S!sn%EQ1H!sl$O:S1T!wg$g00OZS1U!vg%P:S1Vf0!sP$G!s%:!u^-S1WO1S1X!s6&2Q!s{&O3S1YO6Q14!ub$!xy%!v{$?!s:1O2S1Zg00PZS1[g00Q7Q1Vf0g00R_S1\!tV'!tA$S1]!s6$X!s]%^O2S1_!vM$S<S1`!t80Vg00S\Q1_O1Q1^O2Q!uW$!se$F!w{%!s/'!t%&a!uI'!u9,O4S1b!u$$ZQ1@!wx%Q1Qg00T9O2Q1NO2O1Q!tG2_!t81!t2%aO1S1c!t-7d!t-8U_!t-HW!st3e!sT6!sF&4S1f!y@1!s401!s4-101g00WDf6!zj/Q1Lf5O1Q1M!tj&!s7+!sA,!z6'!t71Q1Sf5!z#$XlS1g!s2&ZMS1hf5O1f1!x^$[of1O1O8i201xi214argii226prefixn20011!sv$120121122!u&1!uF1S1iO2Q12!z3'8!w%%g00]WQ1:f3!xe%jg00_3!w/%!~_0`P!sL-kQ!~&&akS1lf4Q!}}4cNS1m!sX-ng00djS1o!vK+n!s[$nQ!}s$fJS1p!}s7q!vc$!sA$S1rg00gjS1s!t#-t!}{'!xH'Q!|w=ZQ!|b$iEQ1!yg$!{35qg00jg!z'-d!sI8lG!sI-eQ!y`Rmf!y`3!vH$5!uG%uQ!vC-u!sE$u!u{,!y`3s!s`+g00oHS1v!s7-10cS1w!s7+!yo%12?!yo%!yXSQ1iO3e!yY'!#:M&4!wR&g013a!#9}$Q!#:@'4f3g015G!#:=&!sd<Q1;g016kS1x!sR$!sl3Q1=Q!sA,O3ei231vpB0123f!xP$0g018C!s-&a!s:&!{V71:Ff4!t~$;bS1y!{Q0g01=?S1zg01=]f4O1!yG$1?9S1{!s5%NO2O2!sV/@TS1|Q1[!#9B+1A1S1}f4O1O2g01BLS1~Q1\Q!#7T%GQ!#5P%2S20Q!s~%!s{+3!zw$!zt'0O2S21Q18!v#&0Q!s~%!s\&!}%11BiS22!s>%!yW+!s7'K!s0+!y_9g01DE!tX$5!tP1Q18f0!v_'|Q1[f0!t$$S23!v:%E`S24g01F=S25f8O2f0!uD&g01G\S26Q17Q1`Q16!su$U!t''f!}h%!#AL&O3S27g01H>S28f8!sl$4O2S29!tx1i242p0i253outi261r!{-&4!{-$1125126Q1Cn1!{D'21!sE%!}M<!s44!yH/Q1B!yF&H[S2:!#5q1zQ1h!y?&Q1g!y:7Q!y50Q1S!x_%Q1~Q20!sZ&!xn-!x^-g01J>S2;f1!s^+!t2+!#9~0!s9$!#9~-!xc&!s0'!#9~:D!xaF!xW$Q!xR$KbS2<!xR0Q!we3!wSvO3i271z!~K$7Q1>!~02Q!#FA$Q!wa93!wa+3!wa&S2=!wd@3!wd13!wd;Q2;!#3l$!#Dy%!t0&QQ!#GN$!vtJQ2<f7!vo0!|>127Q28f7!{u,>!w6~!w6%S2?O2g01MGf0!{^$Nlf0O1O6!#6L4Q1jQ!#6A1!w>$w!#=7'!v{$v!#=F+2@!wK&A!wK>t!wG+2@!|%<PR!wE%tQ2@Q1qQ1k!w9L5!w92!vr~!vr&Q2?!#<&@R;!#<&8Sa!#<&IUES2B!#<&;!sA,O3ei281b!|]$8!va%!vP'!|i:g01V]!xS42=!wj$<g01X@Q10f0O2S2C!wv+Jf4Q1R!|,+?!{4$=Q2Cg01Y_S2DQ2C!|o+!wG1S2E!#CT&g01Z<S2F!#=o$Z[S2GQ2EO1f0O3O6!{,AHO2!zq8g01[;!uF5A!uF$5g01\X!uF+I!uF+lf4Q1rQ1t!uB'AQ2IQ2D!s+$@!u95J!#Eg'!u4$Q2GQ2J!u/GQ2H!yBA^2!yB9_X!yBJa<S2K!yB=K!yB091s!yB$9f0O1i2:1gi2;4bitsn0112:00031112!s'$;11129i2<1a!s[$<i2=1d!s1$=i2>3cnt!s3$>o").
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
  change (@OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Spec.Prelim.zlength Z)
    with (@OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Prelim.zlength Z).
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
