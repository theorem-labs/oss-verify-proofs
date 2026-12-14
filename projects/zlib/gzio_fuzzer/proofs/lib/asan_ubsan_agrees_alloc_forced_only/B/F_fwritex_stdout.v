(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/B/F_fwritex_stdout.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 4 of its 572 lines of code are new or changed and 7 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/F_fwritex_stdout.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
(* reloc_lits: moved to the unpatched link (gzio5a) *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Stdio.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_fwritex_stdout () := KReplay.lz_vm "##TFI47Corelib4Init9Datatypes4list00!sF,7Numbers7BinNums1Z!sD/!sd$5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>tC99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec6Prelim7zlength!uG82eq00C!vG;3app!sC,5Lists7ListDef6firstn!uH<6to_nat!se;5skipn!sD,7Classes9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&=eq_Transitive!sVE8symmetry!sQE<eq_S!sT%icK!y}A2!xF{4znth!wE<3add!zJ@2!sD=8po!vS%03!wg??eq_proper_proxyC4!tZ&!xX%4List<!y<%_!x\%35stdpp7tactics<f_equal_helpK!z];1!s~+9micromega;Zify!t_&;rew_iff_rev!~Q<3nat!{O43Nat!vF1!s\72!sEA!~2=3max!u2B5mkrel!|R=of!|R1!v9-7iff_sym!sc34Znat5Nat2Z7inj_iff!tSB6mkapp2!so+5!sn$8PeanoNa!vD+!t7Cadd!udEapp!sK68ZifyInst@!ug%_!#3B$_eq!tC>9is_nonneg!#4n;6!#5P$!v~<8max_spec!#5r8or00I!t|5:ZM!uT,!sw$!~4$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL4!sO67EnvRing3Pol01!#3>?3!u\N1!#5rA1!sr66VarMap1t!t88!sD,2I!sD?!wR75Tauto8GFormula08I!vPC7!sQ'0C!su;5eKind!#?Q<uni!t\?4kind!u~8!t|36!sJF5!sJF3!sJF4K!v8L1!yd>5PExpr!zXF3Op2!z5?!#:/+!yh>!w0$1!t:I3!u+E!t8=6option!uNK5!t:E3!uqG2!zB<8B!wT&!sH6!}Q-CZ!sT$Checker_sou!zw?bool00K!sFA1!t@A=!t@0!sR6!}g&4find!#;+76eq_ind!#7h<ltb!#7h6!tw,8BoolSpec!#I-=3ltb!#F#:3nth!#A<>N!#E}$sym_co!#E~V?Equivalence_PER!sXE>eq_e!s[,!tl?@reflexive!#C1%!sS?:respectful!sM?I!sz,!t+0xy!s\?J!sR,eq_dom!sc,!#H?HR!sU+!#@7=7add_0_r!yc89False_!z&;7!#Ee%!#DT6sub!#F]7!#?G$!#F]%!{F5!#A4-7!#E~%!zD=sub!#Bc?!sF/!#AF4;inj_sub_max!#<$?!#7YE4!#AG75!v^$!#;S,!v$-9n!u}4!sD-;!s@$!sF%".
Open Scope Z_scope.

Lemma combine_app1 {A B} : forall (l1 : list A) (l2 : list B) a b,
  length l1 = length l2 -> combine (l1 ++ [a]) (l2 ++ [b]) = combine l1 l2 ++ [(a, b)].
Proof.
  induction l1 as [|x l1 IH]; intros [|y l2] a b L; cbn in *; try discriminate; [reflexivity|].
  rewrite IH by lia. reflexivity.
Qed.

Lemma after_last_nl_snoc : forall s c,
  after_last_nl (s ++ [c]) = if c =? 10 then zlength s + 1 else after_last_nl s.
Proof.
  intros s c. unfold after_last_nl. rewrite length_app. cbn [length]. rewrite Nat.add_1_r, seq_S, map_app. cbn [map].
  rewrite combine_app1 by (rewrite length_map, length_seq; reflexivity).
  rewrite fold_left_app. cbn [fold_left fst snd]. unfold zlength. rewrite Nat.add_0_l. destruct (c =? 10); reflexivity.
Qed.

Lemma after_last_nl_nil : after_last_nl [] = 0.
Proof. reflexivity. Qed.

Lemma after_last_nl_app_nonl : forall s t, ~ In 10 t -> after_last_nl (s ++ t) = after_last_nl s.
Proof.
  intros s t. induction t as [|c t IH] using rev_ind; intros NI.
  - rewrite app_nil_r. reflexivity.
  - rewrite app_assoc, after_last_nl_snoc. rewrite in_app_iff in NI. cbn in NI.
    destruct (Z.eqb_spec c 10); [exfalso; apply NI; right; left; lia|]. apply IH. intros H; apply NI; left; exact H.
Qed.

Lemma after_last_nl_found : forall s t, ~ In 10 t -> after_last_nl (s ++ 10 :: t) = zlength s + 1.
Proof.
  intros s t NI. change (s ++ 10 :: t) with (s ++ [10] ++ t). rewrite app_assoc, after_last_nl_app_nonl by exact NI.
  rewrite after_last_nl_snoc. rewrite Z.eqb_refl. reflexivity.
Qed.

Lemma after_last_nl_range : forall s, 0 <= after_last_nl s <= zlength s.
Proof.
  induction s as [|c s IH] using rev_ind. { rewrite after_last_nl_nil. unfold zlength. cbn. lia. }
  rewrite after_last_nl_snoc. unfold zlength in *. rewrite length_app. cbn [length]. destruct (c =? 10); lia.
Qed.

From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ITree Nodes Decode SysStep SFModel MonadX.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import FX_lib F_printf_iface Printf_stdio_iface F_fwritex_gen.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_m2s I_consts F_achk F_fwritex_fit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require F_fwritex.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Definition zidle (P : Prop) : Prop := P.
Local Ltac zidle1 H := let T := type of H in change (zidle T) in H.
Local Ltac zidle_nsp H A sp := lazymatch A with context [bv_unsigned sp] => fail | _ => zidle1 H end.
Local Ltac zidle_begin sp n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(bv_unsigned sp - n, bv_unsigned sp)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : ro_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u32arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u64arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : bytes_at segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8ro segs m ?A _ |- _ => zidle_nsp H A sp
    end
  end.
Local Ltac zidle_end MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch type of MUz with munch _ ?m _ =>
      try unfold zidle in *; transport_after_call segs m mm MUz WMz; clear MUz WMz end end.

Local Ltac zidle_end_m m :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch goal with MU : munch _ m mm, WM : wmono _ m mm |- _ =>
      unfold zidle in *; transport_after_call bsegs m mm MU WM end end.
Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end); lia | lia ].

Local Ltac lia_ndx xz := first [ (repeat match goal with H : ?T |- _ => lazymatch T with context [xz] => fail | _ \/ _ => clear H end end); lia | lia ].
Ltac chkr_tr C MU := apply (chkr_munch _ _ _ _ _ C MU); intros xz Hxz; cbn [outside]; unfold SHADOW_LO, SHADOW_HI, kHighShadowEnd in *; lia_ndx xz.
Ltac ictx_tr C MU WM := apply (ictx_munch _ _ _ C MU WM); intros xz Hxz; cbn [in_rl ICR outside] in Hxz |- *; unfold kHighShadowEnd in *; lia_ndx xz.
Import ITree.Exc.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma zb_app : forall a b, zb (a ++ b) = zb a ++ zb b.
Proof. intros. unfold zb. apply map_app. Qed.
Lemma zb_length : forall a, length (zb a) = length a.
Proof. intros. unfold zb. apply length_map. Qed.
Lemma zb_to_bytes : forall l, zb l = to_bytes l.
Proof. reflexivity. Qed.

Lemma split_at_znth : forall (cs : list Z) i, 0 <= i < zlength cs ->
  cs = firstn (Z.to_nat i) cs ++ znth cs i :: skipn (Z.to_nat (i + 1)) cs.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_fwritex_stdout ()) [] "#$'+p%1p%2p%3p'2g0000S10g000PS11O1Q11g000nS12g001IS13g001eS14f0O2g002CS15f0g002_Q11f1O2O2!s@$4?S16Q10Q11O1g004YS17!sw%56S18!s1&US19f1O1f2O3S1:g0065S1;Q11Q!s?/<O3f2O3g006S!s{'Q!t-,O1S1=g007M!s8,f3Q!t?$Q!t:$Q19f2O1f3O3S1>Q!t0+!s:+?O3S1@g008=S1A!t2,=g008hS1B!t$,Q1@f3f0O6!t/'>g009WS1C!uK%:7S1Df3f2O2S1E!t:+g00;TS1Ff2g00<1S1Gg00<OS1HO1O2S1IO1S1Jf3O!s$$S1KQ1Kg00=4S1L!t^,KO2O9i205lemmapB0120g00=`!vQ1g00>!u<-!s-'!t~%:O2S1MQ1MQ1<Q!u+$Q1Df2f1O2!t|+Q1Ff1Q1GQ!tm'NO1S1Of2O3!t+%^S1P!t/3pB1000Q1M!xq$?8Q16g00?cS1Qg00@BS1Rg00@YS1Sg00A8S1TO!u+'O2S1UQ1OO3S1V!xJ$1Q1F!tP'g00AWS1WQ14f!sQ$XO2S1YQ!s8$Q1NO2S1Z!tg$B4S1[Q1Q!sf$6Q1Q!sc$BYS1\!s|%O1!sD$Qg00C9!t7'\f!s>$\f0O1O3!s_%f1f0!sy$CV!s1$2O3i211y!w;$1i221x!s1$2S1]Q1UQ1Yg00D9S1^!t/%!tS'!|V&D_S1_Q1\!s%'Fg00E?Q1SQ!u|%!u_%Q1P!sX$!w?'!v<&Q1Xg00EbS1!xW%!t$+9Q11f0!tV%!s}$1!v2%f0O2!tl'ag00FGS1bf1f!t/&!}`$<OBQ1OQ1ZQ!s|DaQ1bQ1N!s%$!to%N!sg$<g00G4S1cg00GYS1dQ11!{_%eO1Q13!wd$\Q1eO1!y&$H9S1f!s;$I!s6%[S1gQ12Q15!s<'!wY'W!s7'S1hQ1IO3O2!sO$3Q1IQ14!sO,hQ14O3O2O2!s['Ff3!zy/iO2!sO$fQ14f!s_$!tA,f4!t@1f4O2S1jf4!t>,f4!t=0j!t=2f5!t,$p-0!s%%!xb+Q1Cg00I5S1kg00IaS1lg00JMS1m!y$%K6S1n!sO$S!s%1T!#5%$oO1S1pO1S1q!u?%rQ!sa+_S1s!s1%LH!s-&i!ug+tQ!s~&qO2S1uO3S1v!sa%!s?'oO2S1w!s4'TO2S1x!#3}$y!{Y$MGS1zO2!~|$kQ1l!sd'u!sm1!tz&2S1{!s?'s!s+$tQ1wO3Q1xO3S1|O3O3Q!sv;|!sB5y!s7$g00N3S1}Q1kO1!#5l$O3Q10!s6$g00NSS1~!ur%O1S20!z9&f1Q!s2%3O2S21O4g00OOS22!#:%&OmS23g00PQS24!s;'Q<S25g00Q[S26Q26g00R;S27g00R[S28Q!sQ&Q25Q!sG$Q!sB$S?S29!sB;cS2:!sB7f5O6g00TGS2;!sb:TkS2<!uR%UVS2=!vK$HO2S2>g00V9S2?Q!s<$g00V`!xg'2@!ud$WES2AO7O7Q!tj9Q!tE9Q!t@$Q2@g00WeS2Bg00XLS2!#8o$4O2S2DO4Q2AO!shC>Q2?Q!sS+O7O7g00XoS2EQ26O1Q23!sd9!w+8!u;YDg00YQS2Fg00Z8S2G!uQ%Q!uD&!~{+2HO3S2I!uNI!w7&Z[S2J!sg+K!uc$!sh'!w;[IQ2B!vQ,Q!yO:6O6S2L!t4%!vjB!vSX!tS$@!tSB7O6S2M!tQ/!s{@!w@%HQ2>O3!vI$K!vI'8O8O8g00[@!sf,7O2S2Ng00[bf0f2Q1Pg00\TS2Og00]4S2P!#70$!s6%Tf0f2O2Q2PO3dg00^@!zj%f1O3O4S2Qi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x!#<6$7i284__x3!s4$8i294__p!sP%9i2:4__p!sP%:i2;4__p!sP%;!#8g6gQ12f!#?M$1!u9$!#9c+2!#9c,f0!#9b,!#;m-i!sH+2Q1i!#;a-i!se$f5!sZ%!s:%!#:s$2Rf7!#:d+!#B8'f3O2f4O3!#CB$!s+2126!s+$7!s+$8!s+$9!s+$:!s+$;f0Q15f7Q1\Q!#>:$8O2!#@E$!tl$3!u6$!#<X%7O2f7f3f1f2f4f6O9i2<7__arith!wE$<i2=2z1!s2$=i2>2H!s2%>i2?2z0!s2$?i2@2H!s2%@i2A4cstr!s4$AO4Q1Vg00^_S2SQ1QQ1R!#B<+9f!tf$S2T!s@$!#JY'!#J%+3O1f4O3S2U!#G:+4!#9;$V!sL%f0f4!#9|$i2B1n!xM$BQ2S!sr3!tB'?O3S2W!#Kv5Q!t2+2Vf0!sw%C1l!sw$Cg00_;!xu&g00_]S2XQ15!y/+!x?$!#M{$`AS2Y!s?&O3Q2Y!w7%2Q2OQ!s[%!#@I%2R!ui86O1f7O3S2Z!t]'OQ11f1Q14g00`^S2[!sP/Q14O4n010!s#$20000!ui22Z!v>%f1Q15f5!u$&c!y2&!~:$\!#DF-2\O1O2!|,-!#>'$!#={&!#=_%1O2Q!#=U%!#5E;!#:-BF!#6[-!#69{>!t1&S2]!#6<:3O6!tQ/!sK94O6O8O8Q2NQ2Q!#4j$!#4^$!#4U$!#4M$!#4%$!#3y$!va-5!#3<$!~\-1O2f2O2f4!~<:!~0&f0!y;88O1f9O3S2^!{~'4!xd3^!#Bz&5f8!~i,9!~i%f8f2f7O5!~A%!}a%i2D1H!u0$Df0!y#'!#Go$6!}V$_!z3&Q1TO2!s2&O3g00a:!#TJ0b5!s62g!#TW+O3!u<,7O1f8O3S2_!{Q'[!s@/!{A$S2`!uP3_O3S2aO3!s[1_!s^&!#G`$2b!sf+cQ2a!tu$cXS2d!sR$!tk'!s-%!w0$CS2ei2E1a!s4$ES2fg00dES2g!t2$e!#6;$O1Q2g!sf3Q1=Q1=O4S2hO4S2ig00dlS2jQ2fQ!s4$ebS2k!sm&2hQ2k!sh6g00fYS2l!vH-4O4!u['O1Q2`Q2cQ2d!wQ$!s]'1Q11i2F7default!u2$F!uF'm!s/$BS2n!u'$QQ2m!x9%!u<21Q1!uz%FQ1=!s@$!s;%!#TG&!s-%O4S2oO4S2pO4S2qQ2jQ2nQ2q!uE$!t&$2p!uQ0!s}-2o!s@$!s}02l!s}&!u^&!x5$O!xl'Q2bQ1A!#8e&QO1Q1B!u0&b!y7'0O6f8f8Q!#Z%+f8O2!{q$4!s;$!#GH$O=Q2aQ2a!sN-Q2aO2O:O7!{U$0g00gH!{7'1Q2S!ym-TQ2Z!y_$!u2'!sh'!zr&f0!yu$O3i2G1z!sv$G!sY$!u}'!#Z/'f0!|Y&!sh+f0!#MR%1!~C89O1f:O3S2r!sO%!sI+f1!{a1Tf1!tq&!|7/f!#N^%i2H1E!wO$Hf!u91^Q1}!wK%3g00gl!tT0!s@%!t72!s=,!t=4!sr,O!#\|$hK!ss,Q!#4,$O1Q2r!sO'!#`<$6!sC+Q2rO2!s1&!sr'2S2sO3Q!#>y%!sA%!v=':O1f;!#BE$!y<&f0Q2sO!#Ci$Bf0g00hhS2t!#5Q%;!#4c$:!s}%ug00i?!sq2!t^'2u!so$g00i`!s9'!sm'<O2S2vQ19f;!sp%wQ1T!we&!#WV%g00jGS2xQ1\Q2vO1S2y!#W=%;!#eb$Q14O3S2zQ!#^T2Q!#^O-]Q2w!sB$!#Yo&2x!#^2%2i2I1m!u^$I!ud%S2{Q2yQ1af;O1S2|O2Q!#^19jd!#^-+2{g00kDQ2v!sc$P!wL$y!vF%;O1Q2|!#\tHf;f;!#]Z%;!#]Z&T!}<$!#]-$4O2O<f0O4Q2z!#?a+=O2S2}O!#?a-}!#E~$fQ14f=O!#[[0=O!#[[0!se$~f=!#Hv,=Q!#[[,2~Q!#[[1>O!#\b+Q!we%!tX%@O2!}V%S30!tD1Q30!tE1!s7$S31Q30!#IY,30!tH/31!tH2!t;0A!t;$1!sD%!#]9+!#KV31!#[/BpO2S32!s:'{Q!#[t$!#Zt=!s/$32!sO&!sM9!#]e%Q1vQ1w!sM+S3!#:#$kQ33Q!#[D9Q1~!s_$!s+$!#DS$4O2f2g00kk!~,%4f1Q21O4!#DhC!#VsnQ2Fg00lI!s4$K!#V/$Q2JQ!#V,&1O2S34O3S35!#VpH@Q2?Q!sS+!#V[Y35!#V[1!#V@H!v7QM!tRB4Q2?!#GG+!u@>!#G888O6!t/H!#\c-!uXD!wAE!#JSL]!#JuZ!uf99!ufC!#LC%K!vo-!#Jr@:!#Jr$!s$%!#JxE!#@?$8i2J4__x4!s4$J!#K:/B012;i2K4__p!sF%Ki2L4__p!sn%L!#3w?!#5O,2xf!#f,$36O!#X#+36!#5L-6Q14O2f4!#X[+f!#<1$1f!#[5$2Q12f7!s9'!#;=$37!sU$37!#K$%!sL&;Q15f4!#Xs$f=!#XH7!#XTBJ!#MP-!s+$;!s+$K!s+$Lf0g00ll!tE&BO2Q13fB!#7_%5!s:+6!#Su&O3f3f1!#7_+CO2O1fB!#Xx$f<fAO>!#MV,=!#Xe$!#X_$!#XY$!#Mn&M2E!#Xk$M!s+$H!s+%!#rj%H!w?$!#A_&!#D55<O1f=!#J#&!#uV$O3!#E-,!#C%3!sN$2f1O3S38!#C0638O3O3!tN'i2N4rest!s4$Ni2O1c!s1$O!#?S$n10112C0002012012G12Cf0O1!uB-C!tL'R!#P1-!#WC%g00mI!uB&!#WY%TQ14O5O6!tQ&Df0O1i2P1bn200212P!#Wt%11000!s'$i2Q2b!vc%!|0%P!vJ0?!#Re&EQ2WO3O3e!ui&2Tf!#Ed$mg!ux/!$#L'4O6Q1Jf0O6!s|$DO8O2i2R2Hi!th$Ri2S1!s1%Si2T2cs!s2$To").
Qed.

Lemma unsigned_lit8 : forall z, 0 <= z < 256 -> bv_unsigned (Z_to_bv 8 z) = z.
Proof. intros z Hz. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. apply Z.mod_small. cbn. lia. Qed.

Section Scan.
  Variables (ra sp gp tp t0 t1 t2 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem).
  Variables (wpos S l : Z) (bs : list Z).
  Variable POST : machine_state -> Prop.
  Hypothesis SRC : bytes_at bsegs m S (zb bs).
  Hypothesis LEN : zlength bs = l.
  Hypothesis BYT : Forall (fun c => 0 <= c < 256) bs.
  Hypothesis L1 : 1 <= l.
  Hypothesis LHI : l < 2^62.

  Definition scan_st (k : Z) (a3 : word) : machine_state :=
    MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 l) (Z_to_bv 64 wpos)
            (Z_to_bv 64 (-1 - k)) (Z_to_bv 64 10) a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 k) (Z_to_bv 64 (S + l))
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0xbdf9c) fc None m (seg_rom bsegs).

  Hypothesis NF : forall a3,
    after_last_nl bs = 0 ->
    evt bsegs POST (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 l) (Z_to_bv 64 wpos)
            (Z_to_bv 64 (-1 - l)) (Z_to_bv 64 10) a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 l) (Z_to_bv 64 (S + l))
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0xbdfb4) fc None m (seg_rom bsegs)).

  Hypothesis FD : forall k a3,
    0 <= k < l -> after_last_nl bs = l - k ->
    evt bsegs POST (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 l) (Z_to_bv 64 wpos)
            (Z_to_bv 64 (-1 - k)) (Z_to_bv 64 10) a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 k) (Z_to_bv 64 (S + l))
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0xbdfd8) fc None m (seg_rom bsegs)).

  Lemma scan_loop : forall (n : nat) k a3,
    Z.of_nat n = l - k -> 0 <= k < l ->
    ~ In 10 (skipn (Z.to_nat (l - k)) bs) ->
    evt bsegs POST (scan_st k a3).
  Proof.
    induction n as [|n IH]; intros k a3 Hn Hk NI; [lia|].
    unfold scan_st.
    pose proof (bytes_at_bound _ _ _ _ SRC) as BS. rewrite zb_length in BS. unfold zlength in LEN.
    assert (RD : ov_read_bytes bsegs m (wa (S + (l - 1 - k))) 1 = Some [Z_to_bv 8 (znth bs (l - 1 - k))]).
    { rewrite (bytes_at_read bsegs m S (zb bs) (l - 1 - k) 1 SRC) by (rewrite ?zb_length; lia).
      f_equal. unfold zb. rewrite skipn_map, firstn_map. unfold znth.
      destruct (Z.ltb_spec (l - 1 - k) 0); [lia|].
      destruct (skipn (Z.to_nat (l - 1 - k)) bs) as [|c rest] eqn:E.
      - exfalso. apply (f_equal (@length Z)) in E. rewrite length_skipn in E. cbn in E. lia.
      - cbn [firstn map]. f_equal. f_equal. rewrite <- (Nat.add_0_r (Z.to_nat (l - 1 - k))), <- (nth_skipn _ bs 0 0%Z), E. reflexivity. }
    pose proof (proj1 (List.Forall_forall _ _) BYT) as BYT'.
    assert (CR : 0 <= znth bs (l - 1 - k) < 256).
    { unfold znth. destruct (Z.ltb_spec (l - 1 - k) 0); [lia|]. apply BYT'. apply nth_In. lia. }
    pose proof (split_at_znth bs (l - 1 - k) ltac:(unfold zlength; lia)) as SPL.
    replace (l - 1 - k + 1) with (l - k) in SPL by lia.
    step.
    replace (Z_to_bv 64 (S + l + (-1 - k)) : word) with (wa (S + (l - 1 - k))) by (unfold wa; f_equal; lia).
    step.
    unfold zxb. rewrite (unsigned_lit8 _ CR).
    step. if_cases Hnl; zify_cond Hnl.
    -   apply FD; [lia|].
      rewrite Hnl in SPL. rewrite SPL at 1. rewrite after_last_nl_found by exact NI.
      unfold zlength. rewrite length_firstn. lia.
    - step. step. step.
      if_cases Hend; zify_cond Hend.
      +
        replace (Z_to_bv 64 (-1 - k + -1) : word) with (Z_to_bv 64 (-1 - (k + 1)) : word) by (f_equal; lia).
        apply (IH (k + 1)).
        { clear - Hn. lia. }
        { clear - Hk Hend. lia. }
        { replace (Z.to_nat (l - (k + 1))) with (Z.to_nat (l - 1 - k)) by (clear - Hk; lia).
          rewrite SPL at 1. rewrite skipn_app. rewrite skipn_firstn_comm, Nat.sub_diag, firstn_O, length_firstn.
          replace (Z.to_nat (l - 1 - k) - Nat.min (Z.to_nat (l - 1 - k)) (length bs))%nat with 0%nat by (clear - Hk LEN; lia).
          cbn [skipn app]. intros [H|H]; [clear - H Hnl; lia| exact (NI H)]. }
      +
        replace (Z_to_bv 64 (-1 - k + -1) : word) with (Z_to_bv 64 (-1 - l) : word) by (f_equal; clear - Hend; lia).
        replace (Z_to_bv 64 (k + 1) : word) with (Z_to_bv 64 l : word) by (f_equal; exact Hend).
        apply NF.
        rewrite <- (app_nil_l bs). rewrite after_last_nl_app_nonl; [reflexivity|].
        rewrite SPL at 1. replace (Z.to_nat (l - 1 - k)) with 0%nat by (clear - Hend Hk; lia). cbn [firstn app].
        intros [H|H]; [clear - H Hnl; lia | exact (NI H)].
  Qed.
End Scan.

Lemma zbv_sub_wrap : forall e k, Z_to_bv 64 (bv_unsigned (Z_to_bv 64 e) - k) = Z_to_bv 64 (e - k).
Proof.
  intros e k. apply ZBridge.Z_to_bv_eqm. rewrite unsigned_lit_wrap. rewrite Zminus_mod_idemp_l. reflexivity.
Qed.

Lemma CB_prefix_bytes_at : forall m A n (bb : list byte) (p : list byte),
  rw_cells bsegs m A [CB n bb] -> firstn (length p) bb = p -> bytes_at bsegs m A p.
Proof.
  intros m A n bb p H E.
  pose proof (rw_cells_bytes_at _ _ _ _ H) as B. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  rewrite <- E. rewrite <- (firstn_skipn (length p) bb) in B.
  exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) B)).
Qed.

Theorem fwritex_stdout_proof : rip_stmt ->
  (forall (St : Type) (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St),
     (forall s so, get_so (set_so so s) = so) -> (forall s so so', set_so so' (set_so so s) = set_so so' s) ->
     stdout_writefn_stmt get_so set_so) ->
  fwritex_stdout_stmt.
Proof.
  intros RIP stdout_writefn_spec.
  unfold fwritex_stdout_stmt, out_stmt. intros St get_so set_so GS SS. intros until canary.
  intros SINK SRC BYT BSL -> -> ST LO GLO SPHI TOP SSP MI SEPF SEPB SEPS1 SEPS2 SEPS3 HSH IC CHS CHB.
  destruct SINK as (ACT & flags & mode & tail & bufbytes & FC & FL104 & BUF & BUFP & BUFL).
  unfold OUT_DEPTH, GLOBALS_TOP, STDOUT_BUFSIZ in *.
  pose proof SSP as SSP0.
  destruct SSP as [GOT GUARD]. unfold got_ssp, ssp_guard in GOT, GUARD.
  pose proof (bytes_at_bound _ _ _ _ SRC) as BS. rewrite zb_length in BS.
  assert (LSB : length (zb bs) = length bs) by apply zb_length.
  pose proof (bv_unsigned_in_range 64 a0) as RA0. unfold bv_modulus in RA0.
  remember (get_so st) as so eqn:ESO.
  set (buf := so_buf so) in *.
  assert (LZ : 0 <= zlength buf) by (unfold zlength; lia).
  assert (LS : 0 <= zlength bs) by (unfold zlength; lia).
  pose proof (rw_cells_bound _ _ _ _ BUF) as BB. cbn [cells_size csize Nat.add] in BB.
  assert (LBB : length bufbytes = 1024%nat) by (destruct BUF as [[WF _] _]; cbn in WF; exact (proj1 WF)).
  assert (LTB : length (to_bytes buf) = length buf) by (unfold to_bytes; apply length_map).
  set (S := bv_unsigned a0) in *.
  assert (EA0 : a0 = Z_to_bv 64 S) by (subst S; symmetry; apply Z_to_bv_bv_unsigned).
  assert (FL64 : Z.land (bv_unsigned flags) 64 = 0).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
    destruct (Z.eq_dec i 6) as [->|NE].
    - pose proof (f_equal (fun z => Z.testbit z 6) FL104) as T. cbn beta in T. rewrite Z.land_spec, Z.bits_0 in T.
      change (Z.testbit 64 6) with true in T |- *. change (Z.testbit 104 6) with true in T. exact T.
    - change 64 with (2^6). rewrite Z.pow2_bits_eqb by lia.
      destruct (Z.eqb_spec 6 i); [lia|]. apply Bool.andb_false_r. }
  assert (BUFB : bytes_at bsegs m RSTDOUT_BUF (to_bytes buf)).
  { eapply CB_prefix_bytes_at; [exact BUF|]. rewrite LTB. exact BUFP. }
  unfold zlength in *. unfold file_cells in FC.

  unfold OUT_stdout. destruct (Z.ltb_spec0 OUT_MAX (zlength bs)) as [BIG|SMALL]; [apply implM_unr|]. unfold OUT_MAX, zlength in SMALL.
  unfold stdout_fwritex, stdout_towrite.
  apply (implM_updso bsegs get_so set_so). rewrite <- ESO, ACT.
  apply (implM_rdso bsegs get_so). rewrite GS.
  set (st1 := set_so so st).
  assert (ESO1 : get_so st1 = so) by (unfold st1; apply GS).
  change (so_buf so) with buf. unfold STDOUT_BUFSIZ. cbv beta. unfold zlength.
  destruct (1024 - Z.of_nat (length buf) <? Z.of_nat (length bs)) eqn:CMP.
  -
    pose proof (proj1 (Z.ltb_lt _ _) CMP) as CMP'.
    eapply implM_evt.
    { eapply fwx_nofit with (lo := lo); [exact FC | exact EA0 | reflexivity | reflexivity | lia | lia | lia | lia
        | destruct (so_first so); lia | destruct (so_first so); reflexivity | exact ST | lia | lia | exact MI | lia]. }
    cbv beta. intros ms1 PO.
    destruct PO as (t0' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & MU1 & WM1 & MI1 & ST1).
    transport_after_call bsegs m m1 MU1 WM1.
    replace (Z_to_bv 64 (if so_first so then 778712 else 776068) : word) with (Z_to_bv 64 (wfn_of (get_so st1)) : word)
      by (rewrite ESO1; reflexivity).
    eapply implM_mono.
    { eapply (stdout_writefn_spec St get_so set_so GS SS) with (lo := lo) (S := S) (flags := flags) (mode := mode) (tail := tail) (canary := canary);
        [ rewrite ESO1; exact ACT
        | unfold stdout_cells, wfn_of, lbf_of, file_cells; rewrite ESO1; exact FC
        | exact FL64
        | rewrite ESO1; exact BUFB
        | rewrite ESO1; unfold zlength; exact BUFL
        | rewrite <- zb_to_bytes; exact SRC
        | reflexivity | reflexivity | reflexivity
        | exact ST1 | unfold STDOUT_WRITE_DEPTH; lia | unfold GLOBALS_TOP; lia
        | split; [exact GOT | exact GUARD] | exact MI1
        | unfold zlength; lia | lia | unfold zlength; lia
        | right; unfold zlength; lia
        | right; unfold zlength; split; lia ]. }
    cbv beta. intros [] st' ms' PO.
    destruct PO as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & SSP2 & ->).
    unfold STDOUT_WRITE_DEPTH in MU2.
    rewrite ESO1 in FC2 |- *.
    pose proof (rw_cells_transport bsegs _ m1 m2 _ _ BUF MU2 WM2 ltac:(cbn; lia)) as BUF2.
    pose proof (bytes_at_transport bsegs _ m1 m2 _ _ SRC MU2 ltac:(cbn; rewrite LSB; lia)) as SRC2.
    unfold out_post, SR. do 16 eexists. split; [reflexivity|].
    split. { apply (munch_trans _ m m1 m2).
             - eapply munch_weaken; [| exact MU1]. unfold sub_fp; cbn [outside]; intros; lia_nd.
             - eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia_nd. }
    split; [eapply wmono_trans; [exact WM1 | exact WM2] |]. split; [exact MI2|]. split; [exact ST2|].
    split.
    {
      unfold SINK_stdout. rewrite GS. split; [reflexivity|].
      exists flags, mode, tail, bufbytes.
      split; [unfold stdout_cells, wfn_of, lbf_of in FC2; cbn [so_after so_buf so_first so_lbf_nl] in FC2; exact FC2|].
      split; [exact FL104|]. split; [exact BUF2|]. split; [reflexivity|]. unfold zlength; cbn; lia. }
    split; [exact SSP2 | exact SRC2].
  - pose proof (proj1 (Z.ltb_ge _ _) CMP) as CMP'.

    pose proof BUF as BUF0.
    apply (rw_cells_split_CB bsegs _ _ [] 1024 bufbytes [] [length buf; 1024 - length buf]%nat) in BUF; [| cbn; lia].
    cbn [mk_CB_cells app] in BUF. rewrite BUFP in BUF.
    apply (proj1 (F_fwritex.rw_cells_app bsegs _ _ [_] _)) in BUF. destruct BUF as [BUFa BUFb].
    cbn [cells_size csize Nat.add] in BUFb. rewrite Nat.add_0_r in BUFb. rewrite firstn_all2 in BUFb by (rewrite length_skipn; lia).
    destruct (so_lbf_nl so) eqn:LBF.
    2: {
      apply implM_upd. cbv beta. rewrite ESO1. unfold st1. rewrite SS.
      eapply evt_mono.
      { eapply (fwx_fit_plain RIP ra sp gp tp t0 t1 t2 s0 s1 a0) with (lo := lo) (cap := (1024 - length buf)%nat) (src := zb bs) (S := S)
          (Fp := RSTDOUT) (wend := RSTDOUT_BUF + 1024) (wpos := RSTDOUT_BUF + Z.of_nat (length buf)) (junk := skipn (length buf) bufbytes);
          [ exact FC | exact BUFb | lia | exact SRC | rewrite LSB; reflexivity | exact EA0 | reflexivity | reflexivity | try lia .. ].
        all: first [exact ST | exact MI | exact IC | exact CHS | (apply (chkr_sub m RSTDOUT_BUF 1024 _ _ CHB); lia)]. }
      cbv beta. intros ms' PO.
      destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & DST2 & SRC2).
      unfold out_post, SR. do 16 eexists.
      split. { reflexivity. }
      split. { eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia_nd. }
      split; [exact WM2|]. split; [exact MI2|]. split; [exact ST2|].
      assert (GOT2 : ro_cells bsegs m2 825088 [C8 (Z_to_bv 64 6442328)]).
      { eapply (ro_cells_transport bsegs _ m m2); [exact GOT | exact MU2 | cbn; lia]. }
      assert (GUARD2 : ro_cells bsegs m2 6442328 [C8 canary]).
      { eapply (ro_cells_transport bsegs _ m m2); [exact GUARD | exact MU2 | cbn; lia]. }
      assert (BUFa2 : rw_cells bsegs m2 RSTDOUT_BUF [CB (length buf) (to_bytes buf)]).
      { eapply (rw_cells_transport bsegs _ m m2); [exact BUFa | exact MU2 | exact WM2 | cbn; lia]. }
      split.
      {
        unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [exact ACT|].
        exists flags, mode, tail, (to_bytes buf ++ zb bs ++ skipn (length (zb bs)) (skipn (length buf) bufbytes)).
        split. { unfold zlength, file_cells. change (so_buf so) with buf. rewrite length_app, Nat2Z.inj_add, Z.add_assoc, LBF. exact FC2. }
        split; [exact FL104|].
        split.
        { assert (J : rw_cells bsegs m2 RSTDOUT_BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs); CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++ [])).
          { cbn [app]. apply (proj2 (F_fwritex.rw_cells_app bsegs _ _ [_] _)); split; [exact BUFa2|].
            cbn [cells_size csize]. rewrite Nat.add_0_r. exact DST2. }
          apply rw_cells_merge in J. cbn [cells_size cells_bytes csize cbytes app Nat.add] in J. rewrite app_nil_r in J.
          rewrite LSB in J |- *.
          replace (length buf + (length bs + (1024 - length buf - length bs + 0)))%nat with 1024%nat in J by lia. exact J. }
        split.
        { change (so_buf so) with buf. rewrite length_app, app_assoc, firstn_app, length_app, LTB, LSB, Nat.sub_diag, firstn_O, app_nil_r.
          rewrite firstn_all2 by (rewrite length_app, LTB, LSB; lia). unfold to_bytes, zb. rewrite map_app. reflexivity. }
        change (so_buf so) with buf. unfold zlength. rewrite length_app. lia. }
      split; [split; [exact GOT2 | exact GUARD2] | exact SRC2]. }

    pose proof (after_last_nl_range bs) as IR. unfold zlength in IR.
    pose proof BUFa as BUFam. change (rw_cells bsegs m RSTDOUT_BUF [CB (length buf) (to_bytes buf)]) with (boxed (rw_cells bsegs m RSTDOUT_BUF [CB (length buf) (to_bytes buf)])) in BUFam.
    destruct (0 <? after_last_nl bs) eqn:CI.
    2: {
      pose proof (proj1 (Z.ltb_ge _ _) CI) as CI'.
      apply implM_retb. apply implM_upd. cbv beta. rewrite ESO1. unfold st1. rewrite SS.
      replace (after_last_nl bs) with 0 by (clear - CI' IR; lia). change (skipn (Z.to_nat 0) bs) with bs.
      pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDOUT + 40, RSTDOUT + 48); (RSTDOUT_BUF + Z.of_nat (length buf), RSTDOUT_BUF + Z.of_nat (length buf) + Z.of_nat (length bs))] m) as MU.
      pose proof (wmono_refl bsegs m) as WM.
      rewrite EA0.
      carve_frame 64%nat ST.
      zidle_begin sp 64%Z MUz WMz.
      do 8 step.
      zidle_end MUz WMz.
      do 5 step.
      if_cases Hw; zify_cond Hw. 1:{ exfalso. clear - Hw. lia. }
      do 3 step.
      if_cases Hr; zify_cond Hr. 2:{ exfalso. rewrite land_W64, Z.mod_small in Hr by lia. clear - Hr CMP'. lia. }
      do 3 step.
      if_cases Hl; zify_cond Hl.
      1:{ exfalso. clear - Hl. replace (bv_unsigned (sx32 (Z_to_bv 64 10))) with 10 in Hl by reflexivity. lia. }
      step. if_cases Hz; zify_cond Hz.
      1:{
        eapply evt_mono.
        { eapply (fwx_tail RIP) with (lo := lo) (cap := (1024 - length buf)%nat) (src := zb bs) (i := 0) (m0 := m);
            [ exact FR | exact FC | exact BUFb | clear - LSB CMP'; lia | exact SRC | rewrite LSB; reflexivity | exact ST
            | clear - LO GLO; lia | exact SPHI | exact MU | exact WM | exact MI
            | try (cbn in RA0; clear - RA0 Hz LSB CMP' BUFL LZ LS SEPF SEPB SEPS1 SEPS2 SEPS3 BS GLO LO SPHI; lia) .. ].
          all: first [ exact HSH | chkr_tr CHS MU | ictx_tr IC MU WM
                     | (eapply chkr_munch; [eapply (chkr_sub m RSTDOUT_BUF 1024); [exact CHB | lia | lia | lia] | exact MU
                                           | intros xz Hxz; cbn [outside]; unfold SHADOW_LO, SHADOW_HI, kHighShadowEnd in *; lia_ndx xz]) ]. }
        cbv beta. intros ms' PO.
        destruct PO as (t0' & t1' & t2' & a1' & a2' & a3'' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & DST2 & SRC2).
        unfold out_post, SR. do 16 eexists.
        split. { reflexivity. }
        split. { eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia_nd. }
        split; [exact WM2|]. split; [exact MI2|]. split; [exact ST2|].
        destruct SSP0 as [GOTm GUARDm]. unfold got_ssp, ssp_guard in GOTm, GUARDm.
        assert (GOT2 : ro_cells bsegs m2 825088 [C8 (Z_to_bv 64 6442328)]).
        { eapply (ro_cells_transport bsegs _ m m2); [exact GOTm | exact MU2 | cbn; lia]. }
        assert (GUARD2 : ro_cells bsegs m2 6442328 [C8 canary]).
        { eapply (ro_cells_transport bsegs _ m m2); [exact GUARDm | exact MU2 | cbn; lia]. }
        assert (BUFa2 : rw_cells bsegs m2 RSTDOUT_BUF [CB (length buf) (to_bytes buf)]).
        { unfold boxed in BUFam. eapply (rw_cells_transport bsegs _ m m2); [exact BUFam | exact MU2 | exact WM2 | cbn; lia]. }
        split.
        {
          unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [exact ACT|].
          exists flags, mode, tail, (to_bytes buf ++ zb bs ++ skipn (length (zb bs)) (skipn (length buf) bufbytes)).
          split. { unfold zlength, file_cells. change (so_buf so) with buf. rewrite length_app, Nat2Z.inj_add, Z.add_assoc, LBF. exact FC2. }
          split; [exact FL104|].
          split.
          { assert (J : rw_cells bsegs m2 RSTDOUT_BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs); CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++ [])).
            { cbn [app]. apply (proj2 (F_fwritex.rw_cells_app bsegs _ _ [_] _)); split; [exact BUFa2|].
              cbn [cells_size csize]. rewrite Nat.add_0_r. exact DST2. }
            apply rw_cells_merge in J. cbn [cells_size cells_bytes csize cbytes app Nat.add] in J. rewrite app_nil_r in J.
            rewrite LSB in J |- *.
            replace (length buf + (length bs + (1024 - length buf - length bs + 0)))%nat with 1024%nat in J by lia. exact J. }
          split.
          { change (so_buf so) with buf. rewrite length_app, app_assoc, firstn_app, length_app, LTB, LSB, Nat.sub_diag, firstn_O, app_nil_r.
            rewrite firstn_all2 by (rewrite length_app, LTB, LSB; lia). unfold to_bytes, zb. rewrite map_app. reflexivity. }
          change (so_buf so) with buf. unfold zlength. rewrite length_app. clear - CMP' LZ Hz. lia. }
        split; [split; [exact GOT2 | exact GUARD2] | exact SRC2]. }

      do 4 step.
      replace (Z_to_bv 64 (-1) : word) with (Z_to_bv 64 (-1 - 0) : word) by reflexivity.
      eapply (scan_loop _ sp) with (bs := bs) (n := length bs);
        [ exact SRC | reflexivity | exact BYT | clear - Hz LS; lia | clear - BSL; lia | | | clear - Hz; lia | clear - Hz LS; lia | ].
      3:{ rewrite Z.sub_0_r, Nat2Z.id, skipn_all. intros H; exact H. }
      2:{ intros k a3x Hk Hanl. exfalso. clear - Hk Hanl CI'. lia. }
      cbv beta. intros a3x _.
      step. step.
      eapply evt_mono.
      { eapply (fwx_tail RIP) with (lo := lo) (cap := (1024 - length buf)%nat) (src := zb bs) (i := 0) (m0 := m);
          [ exact FR | exact FC | exact BUFb | clear - LSB CMP'; lia | exact SRC | rewrite LSB; reflexivity | exact ST
          | clear - LO GLO; lia | exact SPHI | exact MU | exact WM | exact MI
          | try (cbn in RA0; clear - RA0 Hz LSB CMP' BUFL LZ LS SEPF SEPB SEPS1 SEPS2 SEPS3 BS GLO LO SPHI; lia) .. ].
        all: first [ exact HSH | chkr_tr CHS MU | ictx_tr IC MU WM
                   | (eapply chkr_munch; [eapply (chkr_sub m RSTDOUT_BUF 1024); [exact CHB | lia | lia | lia] | exact MU
                                         | intros xz Hxz; cbn [outside]; unfold SHADOW_LO, SHADOW_HI, kHighShadowEnd in *; lia_ndx xz]) ]. }
      cbv beta. intros ms' PO.
      destruct PO as (t0' & t1' & t2' & a1' & a2' & a3'' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & DST2 & SRC2).
      unfold out_post, SR. do 16 eexists.
      split. { reflexivity. }
      split. { eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia_nd. }
      split; [exact WM2|]. split; [exact MI2|]. split; [exact ST2|].
      destruct SSP0 as [GOTm GUARDm]. unfold got_ssp, ssp_guard in GOTm, GUARDm.
      assert (GOT2 : ro_cells bsegs m2 825088 [C8 (Z_to_bv 64 6442328)]).
      { eapply (ro_cells_transport bsegs _ m m2); [exact GOTm | exact MU2 | cbn; lia]. }
      assert (GUARD2 : ro_cells bsegs m2 6442328 [C8 canary]).
      { eapply (ro_cells_transport bsegs _ m m2); [exact GUARDm | exact MU2 | cbn; lia]. }
      assert (BUFa2 : rw_cells bsegs m2 RSTDOUT_BUF [CB (length buf) (to_bytes buf)]).
      { unfold boxed in BUFam. eapply (rw_cells_transport bsegs _ m m2); [exact BUFam | exact MU2 | exact WM2 | cbn; lia]. }
      split.
      {
        unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [exact ACT|].
        exists flags, mode, tail, (to_bytes buf ++ zb bs ++ skipn (length (zb bs)) (skipn (length buf) bufbytes)).
        split. { unfold zlength, file_cells. change (so_buf so) with buf. rewrite length_app, Nat2Z.inj_add, Z.add_assoc, LBF. exact FC2. }
        split; [exact FL104|].
        split.
        { assert (J : rw_cells bsegs m2 RSTDOUT_BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs); CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++ [])).
          { cbn [app]. apply (proj2 (F_fwritex.rw_cells_app bsegs _ _ [_] _)); split; [exact BUFa2|].
            cbn [cells_size csize]. rewrite Nat.add_0_r. exact DST2. }
          apply rw_cells_merge in J. cbn [cells_size cells_bytes csize cbytes app Nat.add] in J. rewrite app_nil_r in J.
          rewrite LSB in J |- *.
          replace (length buf + (length bs + (1024 - length buf - length bs + 0)))%nat with 1024%nat in J by lia. exact J. }
        split.
        { change (so_buf so) with buf. rewrite length_app, app_assoc, firstn_app, length_app, LTB, LSB, Nat.sub_diag, firstn_O, app_nil_r.
          rewrite firstn_all2 by (rewrite length_app, LTB, LSB; lia). unfold to_bytes, zb. rewrite map_app. reflexivity. }
        change (so_buf so) with buf. unfold zlength. rewrite length_app. clear - CMP' LZ. lia. }
      split; [split; [exact GOT2 | exact GUARD2] | exact SRC2]. }

    pose proof (proj1 (Z.ltb_lt _ _) CI) as CI'.
    set (i := after_last_nl bs) in *.
    eapply (implM_evt bsegs) with (P := fun ms1 => exists (k : Z) (a3x : word) (j8 : list byte) (m1 : mem),
        0 <= k < Z.of_nat (length bs) /\ i = Z.of_nat (length bs) - k /\
        ms1 = MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 (Z.of_nat (length bs))) (Z_to_bv 64 (RSTDOUT_BUF + Z.of_nat (length buf)))
                (Z_to_bv 64 (-1 - k)) (Z_to_bv 64 10) a3x a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 k) (Z_to_bv 64 (S + Z.of_nat (length bs)))
                s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0xbdfd8) fc None m1 (seg_rom bsegs) /\
        rw_cells bsegs m1 (bv_unsigned sp + -64) [CB 8 j8; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] /\
        munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\
        stk bsegs m1 lo (bv_unsigned sp + -64)).
    { pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU.
      pose proof (wmono_refl bsegs m) as WM.
      rewrite EA0.
      carve_frame 64%nat ST.
      zidle_begin sp 64%Z MUz WMz.
      do 8 step.
      zidle_end MUz WMz.
      do 5 step.
      if_cases Hw; zify_cond Hw. 1:{ exfalso. clear - Hw. lia. }
      do 3 step.
      if_cases Hr; zify_cond Hr. 2:{ exfalso. rewrite land_W64, Z.mod_small in Hr by lia. clear - Hr CMP'. lia. }
      do 3 step.
      if_cases Hl; zify_cond Hl.
      1:{ exfalso. clear - Hl. replace (bv_unsigned (sx32 (Z_to_bv 64 10))) with 10 in Hl by reflexivity. lia. }
      step. if_cases Hz; zify_cond Hz.
      1:{ exfalso. clear - Hz CI' IR. lia. }
      do 4 step.
      replace (Z_to_bv 64 (-1) : word) with (Z_to_bv 64 (-1 - 0) : word) by reflexivity.
      eapply (scan_loop _ sp) with (bs := bs) (n := length bs);
        [ exact SRC | reflexivity | exact BYT | clear - Hz LS; lia | clear - BSL; lia | | | clear - Hz; lia | clear - Hz LS; lia | ].
      3:{ rewrite Z.sub_0_r, Nat2Z.id, skipn_all. intros H; exact H. }
      1:{ intros a3x Hanl. exfalso. clear - Hanl CI'. subst i. lia. }
      cbv beta. intros k a3x Hk Hanl.
      apply evt_done. exists k, a3x. eexists. exists m0.
      split; [exact Hk|]. split; [subst i; exact Hanl|]. split; [reflexivity|].
      split; [exact FR|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. exact ST. }
    intros ms1 (k & a3x & j8 & m1 & Hk & Hik & -> & FR1 & MU1 & WM1 & MI1 & ST1).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    assert (ESP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply unsigned_lit; clear - RSP LO GLO; lia).
    transport_after_call bsegs m m1 MU1 WM1.
    eapply (implM_evt bsegs). 2:{ intros ms' H; exact H. } cbv beta.
    do 5 step. step.
    rewrite ?zbv_sub_wrap. rewrite ?(unsigned_lit k) by (clear - Hk BSL; lia).
    try rewrite (Z.add_opp_r (Z.of_nat (length bs)) k).
    assert (LFI : zlength (firstn (Z.to_nat i) bs) = Z.of_nat (length bs) - k).
    { unfold zlength. rewrite length_firstn. clear - Hk Hik IR. lia. }
    rewrite <- LFI.
    rewrite (ret_pc_even _) by (destruct (so_first so); cbn; lia).
    replace (Z_to_bv 64 (if so_first so then 778712 else 776068) : word) with (Z_to_bv 64 (wfn_of (get_so st1)) : word)
      by (rewrite ESO1; reflexivity).
    assert (SRCa : bytes_at bsegs m1 S (to_bytes (firstn (Z.to_nat i) bs))).
    { rewrite <- (firstn_skipn (Z.to_nat i) bs), zb_app in SRC. exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) SRC)). }
    apply evt_done.
    eapply implM_bind.
    { eapply (stdout_writefn_spec St get_so set_so GS SS) with (lo := lo) (S := S) (flags := flags) (mode := mode) (tail := tail) (canary := canary);
        [ rewrite ESO1; exact ACT
        | unfold stdout_cells, wfn_of, lbf_of, file_cells; rewrite ESO1, LBF; exact FC
        | exact FL64
        | rewrite ESO1; exact BUFB
        | rewrite ESO1; unfold zlength; exact BUFL
        | exact SRCa
        | reflexivity | reflexivity | reflexivity
        | rewrite ESP; exact ST1 | rewrite ESP; unfold STDOUT_WRITE_DEPTH; clear - LO; lia | unfold GLOBALS_TOP; exact GLO
        | split; [exact GOT | exact GUARD] | exact MI1
        | clear - LFI BSL Hk SMALL; lia | cbn in RA0; clear - RA0; lia | clear - LFI BS Hk; lia
        | right; lia
        | right; rewrite ESP; clear - LFI Hk SEPS1 SEPS2; split; lia ]. }
    cbv beta. intros [] st2 ms2 PO2.
    destruct PO2 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & SSP2 & ->).
    unfold STDOUT_WRITE_DEPTH in MU2.
    rewrite ESP in MU2, ST2. rewrite ESO1 in FC2 |- *.
    apply implM_upd. cbv beta. rewrite GS. unfold st1. rewrite !SS. cbn [so_active so_buf so_lbf_nl so_first so_after].
    assert (FR2 : rw_cells bsegs m2 (bv_unsigned sp + -64) [CB 8 j8; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply (rw_cells_transport bsegs _ m1 m2); [exact FR1 | exact MU2 | exact WM2 | cbn; clear - LO GLO RSP; lia]. }
    assert (BUF2 : rw_cells bsegs m2 RSTDOUT_BUF [CB 1024 bufbytes]).
    { eapply (rw_cells_transport bsegs _ m1 m2); [exact BUF0 | exact MU2 | exact WM2 | cbn; clear - GLO LO; lia]. }
    assert (SRC2 : bytes_at bsegs m2 S (zb bs)).
    { eapply (bytes_at_transport bsegs _ m1 m2); [exact SRC | exact MU2 | cbn; rewrite LSB; clear - SEPS1 SEPS2 GLO LO; lia]. }
    clear FR1 BUF0 SRC SRCa BUFa BUFb BUFB FC GOT GUARD.
    unfold stdout_cells, file_cells, wfn_of, lbf_of in FC2. cbn [so_active so_buf so_lbf_nl so_first so_after zlength length Z.of_nat] in FC2.
    rewrite Z.add_0_r, LBF in FC2.
    rewrite (ret_pc_even 778224) by (cbn; lia).
    step. if_cases Hn; zify_cond Hn. 1:{ exfalso. clear - Hn. lia. }
    step. step. step.
    rewrite ?zbv_sub_wrap. rewrite ?(unsigned_lit k) by (clear - Hk BSL; lia).
    try rewrite (Z.add_opp_r (S + Z.of_nat (length bs)) k).
    set (S2 := (S + Z.of_nat (length bs) - k) mod 2^64).
    replace (Z_to_bv 64 (S + Z.of_nat (length bs) - k) : word) with (Z_to_bv 64 S2 : word) by (subst S2; apply ZBridge.Z_to_bv_mod64).
    assert (HS2 : 0 <= S2 < 2^64) by (subst S2; apply Z.mod_pos_bound; reflexivity).
    assert (HS2c : S2 = S + Z.of_nat (length bs) - k \/ (S2 = 0 /\ k = 0 /\ S + Z.of_nat (length bs) = 2^64)).
    { subst S2. cbn in RA0. destruct (Z.eq_dec (S + Z.of_nat (length bs) - k) (2^64)) as [E|E].
      - right. rewrite E. rewrite Z_mod_same_full. clear - E Hk BS RA0. lia.
      - left. rewrite Z.mod_small; [clear; lia|]. clear - BS Hk E RA0. lia. }
    assert (SRCk : bytes_at bsegs m2 S2 (zb (skipn (Z.to_nat i) bs))).
    { destruct (Z.eq_dec k 0) as [K0|K0].
      - replace (skipn (Z.to_nat i) bs) with (@nil Z) by (symmetry; apply skipn_all2; clear - Hik K0 IR; lia).
        apply bytes_at_nil. clear - HS2; lia.
      - destruct HS2c as [E|[_ [E _]]]; [| exfalso; exact (K0 E)]. rewrite E.
        pose proof SRC2 as X. rewrite <- (firstn_skipn (Z.to_nat i) bs), zb_app in X.
        apply (proj1 (bytes_at_app _ _ _ _ _)) in X. destruct X as [_ X]. rewrite zb_length, length_firstn in X.
        replace (S + Z.of_nat (length bs) - k) with (S + Z.of_nat (Nat.min (Z.to_nat i) (length bs))) by (clear - Hik Hk IR; lia). exact X. }
    eapply evt_mono.
    assert (CHS2 : chkr m2 S2 k).
    { assert (CS1 : chkr m1 S (Z.of_nat (length bs))) by chkr_tr CHS MU1.
      assert (CS2 : chkr m2 S (Z.of_nat (length bs))) by chkr_tr CS1 MU2.
      destruct HS2c as [E|[E1 [E2 E3]]].
      - apply (chkr_sub m2 S (Z.of_nat (length bs)) _ _ CS2); clear - E Hk; lia.
      - exfalso. pose proof (chkr_bound m S _ CHS) as (_ & XB). unfold kHighMemEnd in XB. clear - XB E3. lia. }
    assert (CHB2 : chkr m2 RSTDOUT_BUF (Z.of_nat 1024)).
    { assert (CB1 : chkr m1 RSTDOUT_BUF 1024) by chkr_tr CHB MU1. chkr_tr CB1 MU2. }
    assert (IC2 : ictx m2).
    { assert (IC1 : ictx m1) by ictx_tr IC MU1 WM1. ictx_tr IC1 MU2 WM2. }
    { eapply (fwx_tail RIP) with (lo := lo) (cap := 1024%nat) (src := zb (skipn (Z.to_nat i) bs)) (m0 := m2) (S := S2);
        [ exact FR2 | exact FC2 | exact BUF2
        | rewrite zb_length, length_skipn; clear - CMP' LZ; lia
        | exact SRCk
        | rewrite zb_length, length_skipn; clear - Hik Hk IR; lia
        | exact ST2
        | clear - LO GLO; lia | exact SPHI | apply munch_refl | apply wmono_refl | exact MI2
        | try (cbn in RA0; clear - RA0 HS2 HS2c LFI Hik Hk IR LSB CMP' BUFL LZ LS SEPF SEPB SEPS1 SEPS2 SEPS3 BS GLO LO SPHI; lia) .. ].
      all: first [exact HSH | exact CHS2 | exact CHB2 | exact IC2]. }
    cbv beta. intros ms' PO.
    destruct PO as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m3 & -> & MU3 & WM3 & MI3 & ST3 & FC3 & DST3 & SRC3).
    unfold out_post, SR. do 16 eexists.
    split. { reflexivity. }
    split. { apply (munch_trans _ m m1 m3).
             - eapply munch_weaken; [| exact MU1]. unfold sub_fp; cbn [outside]; intros; lia_nd.
             - apply (munch_trans _ m1 m2 m3).
               + eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia_nd.
               + eapply munch_weaken; [| exact MU3]. unfold sub_fp; cbn [outside]; intros; lia_nd. }
    split. { eapply wmono_trans; [exact WM1 | eapply wmono_trans; [exact WM2 | exact WM3]]. }
    split; [exact MI3|]. split; [exact ST3|].
    assert (SRC3f : bytes_at bsegs m3 S (zb bs)).
    { eapply (bytes_at_transport bsegs _ m2 m3); [exact SRC2 | exact MU3 | cbn; rewrite LSB; clear - SEPS1 SEPS2 SEPS3 GLO LO Hk CMP'; lia]. }
    destruct SSP2 as [GOT2 GUARD2]. unfold got_ssp, ssp_guard in GOT2, GUARD2.
    assert (GOT3 : ro_cells bsegs m3 825088 [C8 (Z_to_bv 64 6442328)]).
    { eapply (ro_cells_transport bsegs _ m2 m3); [exact GOT2 | exact MU3 | cbn; clear - GLO LO Hk; lia]. }
    assert (GUARD3 : ro_cells bsegs m3 6442328 [C8 canary]).
    { eapply (ro_cells_transport bsegs _ m2 m3); [exact GUARD2 | exact MU3 | cbn; clear - GLO LO Hk; lia]. }
    split.
    { unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first app]. split; [reflexivity|].
      exists flags, mode, tail, (zb (skipn (Z.to_nat i) bs) ++ skipn (length (zb (skipn (Z.to_nat i) bs))) bufbytes).
      split. { unfold zlength, file_cells. rewrite length_skipn, LBF.
               replace (6444072 + Z.of_nat (length bs - Z.to_nat i)) with (6444072 + k) by (clear - Hik Hk IR; lia). exact FC3. }
      split; [exact FL104|].
      split.
      { assert (J : rw_cells bsegs m3 RSTDOUT_BUF ([] ++ [CB (length (zb (skipn (Z.to_nat i) bs))) (zb (skipn (Z.to_nat i) bs)); CB (1024 - length (zb (skipn (Z.to_nat i) bs)))%nat (skipn (length (zb (skipn (Z.to_nat i) bs))) bufbytes)] ++ [])) by exact DST3.
        apply rw_cells_merge in J. cbn [cells_size cells_bytes csize cbytes app Nat.add] in J. rewrite app_nil_r in J.
        replace (length (zb (skipn (Z.to_nat i) bs)) + (1024 - length (zb (skipn (Z.to_nat i) bs)) + 0))%nat with 1024%nat in J
          by (rewrite zb_length, length_skipn; clear - Hik Hk IR CMP' LZ; lia).
        exact J. }
      split. { rewrite <- (zb_length (skipn (Z.to_nat i) bs)), firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all. reflexivity. }
      unfold zlength. rewrite length_skipn. clear - CMP' LZ Hik IR Hk; lia. }
    split; [split; [exact GOT3 | exact GUARD3] | exact SRC3f].
Qed.
