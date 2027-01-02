(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_element/proofs/lib/BA/F_fwritex_stdout.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 5 of its 572 lines of code are new or changed and 8 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import Prelim Stdio.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_F_fwritex_stdout () := KReplay.lz_vm "#$GuI47Corelib4Init9Datatypes4list00!sF,7Numbers7BinNums1Z!sD/!sd$5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>tC99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit4Spec6Prelim7zlength!u782eq00C!v7;3app!sC,5Lists7ListDef6firstn!u8<6to_nat!se;5skipn!sD,7Classes9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&=eq_Transitive!sVE8symmetry!sQE<eq_S!sT%icK!ymA2!x6k4znth!w5<3add!z&@2!sD=8po!vC%03!wW??eq_proper_proxyC4!tZ&!xH%4List<!y+%_!xL%35stdpp7tactics<f_equal_helpK!zM;1!s~+9micromega;Zify!t_&;rew_iff_rev!~1<3nat!{?43Nat!vF1!s\72!sEA!}j=3max!u2B5mkrel!|B=of!|B1!v9-7iff_sym!sc34Znat5Nat2Z7inj_iff!tSB6mkapp2!so+5!sn$8PeanoNa!vD+!t7Cadd!udEapp!sK68ZifyInst@!ug%_!#32$_eq!tC>9is_nonneg!#4^;6!#5@$!v~<8max_spec!#5b8or00I!t|5:ZM!uT,!sw$!}|$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL4!sO67EnvRing3Pol01!#3>?3!u\N1!#5bA1!sr66VarMap1t!t88!sD,2I!sD?!wR75Tauto8GFormula08I!vPC7!sQ'0C!su;5eKind!#?1<uni!t\?4kind!u~8!t|36!sJF5!sJF3!sJF4K!v8L1!yd>5PExpr!zXF3Op2!z5?!#:/+!yh>!w0$1!t:I3!u+E!t8=6option!uNK5!t:E3!uqG2!zB<8B!wT&!sH6!}Q-CZ!sT$Checker_sou!zw?bool00K!sFA1!t@A=!t@0!sR6!}g&4find!#;+76eq_ind!#7h<ltb!#7h6!tw,8BoolSpec!#Hf=3ltb!#Eo:3nth!#A<>N!#Em$sym_co!#EnV?Equivalence_PER!sXE>eq_e!s[,!tl?@reflexive!#C1%!sS?:respectful!sM?I!sz,!t+0xy!s\?J!sR,eq_dom!sc,!#H/HR!sU+!#@7=7add_0_r!yc89False_!z&;7!#Ee%!#DT6sub!#F]7!#?G$!#F]%!{F5!#A4-7!#E~%!zD=sub!#Bc?!sF/!#AF4;inj_sub_max!#<$?!#7YE4!#AG75!v^$!#;S,!v$-9n!u}4!sD-;!s@$_!#OJ1!}`27nat_indI4!#JE$9bitvector;definitions2bv!#4E-!#@03N02!xL83not!ti72In!#NP^3Lib4Exec3evt!soc6ImageA5asegsC:!ss]1A@F_fwritex_stdout4Scan7scan_s!#Jp88!#M[$f!#KV<>pow_po!#HF'!{0<pow!yX84True!#7/=:pow!t''!vjb3Mem>bytes_at_bound!sy_1A6FX_lib2zb!sna!w`49zb_!#Ko%!w]8!#;I$_r!#;%;!#?w&0!#@AC1C!|j@7Z_to_bv!#;R;map!#40=8!#40$cc!|v7:!#U`%map!#3F7!#3$$!sD$ELinuxProcessSemantics?!s<2>Riscv!sE+=ov_read_!xb$!yTg2wa!smg=!zC+rea!#BO25Peano2l!{{6!vw-6inj_le!y585proj1I!wx:6Forall!#7Z8=!sC%_f!s,$!sH76nth_I!#7Y2!u''t!u%Dt!|9r=split_at_znth!t'_6Common8PropExec5v!#Wg$!|,?;bv_unsigned!#9&cStepF!st'_!}/&_add_r!t&hD!t&7!|j;5!|Z$3Sem5alu64K!sN@5Instr5aluop01!wLo7alu!tv$!uxb8!v|$ast;sf_evt_step!s{c5Frame3mkR!specsr03fcv!v[pseg_romK!#AvC!#8UAD!yH'obligation_1!y%Hinstr0:!#A>cMState2MS!tDA7Prelude4tree02!sSO1!#9]Y:fetch_word!#RzA2!t0Z8is_ecall!#TJ<prod00I!wXM!#Tv=!sr$1!~wA7DecodeC:d!s-$_any!}Xl8sf_congTK!vMY>machine_result01I!#>~Y!sn'state00!}Po6v_addi!}+A9bv_!#9R%!{-Izext!syA:bv_extract!#MH?!{sL6BvBase@le!#BE$_to!{q$!#A^f3zxb!sngAzext!um'!tu$!#<>g@!#5k&lit_sel!#Tv<!#W&+!wb?6!#=$F!xZ+sext!zPo9b_add!s|c!~#0<sf_load_goal!#8|M6!sRHmsize!#?S`!t|0?sf_install!u+$I!#APC4core00K!sOJ1!xHI9bvmap_se!wOm7s!#Tu$!wJN5!sRG;branch_cond!uUK6bv_eqb!#8|s1!zup!uO&pc!#Wx<!u;f7ZBridgeBinr64!#Jh'_lit!t%k6zr_lit!#`oD7!u`<6eqb_eq!t`_4Spec5Stdio=after_last_n!#e07mi!$2R<!sC$!#e+@3inj!$#8>7Inj_Z_Z!#e/?!tR6!$$l2!tu?8min_spe!#XF7=!#gI%!$55%!vu^!#Rn5C!v}0_fou!#p:=7eqb_neq!~vN8!#]$;trans!#:0n8!#Oa%i!#49S2!#gx;4neg!#k~+4Bool!s'$=negb_true_iff!#{WE7!#o@>Bsubr!#nn%!#pt3!#hP-iff!sn5>!sn+_Prop@not_iff!#sG6Program6Basics4flip!sD=imp!#q|?F!u+/!#rWH@!sY1f!sS@5flip2!sH?Iiff_flip!#v0$!t'-!s\?N!#rf'_partial_app!$=^Niff!#sS,!}i68!#c1%0!#3;>8sub_diag!sh7A!#cT$!sn&comm!#cz=!$5&-!zb,>!zb$f!#t`$ff!#3?qF!#3?0app_non!#a:79!sC$il_l!tRr=!#;H-8".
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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac ITree Nodes Decode SysStep SFModel MonadX.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import FX_lib F_printf_iface Printf_stdio_iface F_fwritex_gen.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import R_m2s I_consts F_achk F_fwritex_fit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require F_fwritex.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import Fcsr0.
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
      unfold zidle in *; transport_after_call asegs m mm MU WM end end.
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
  ltac2:(KReplay.run1z (kr_t_F_fwritex_stdout ()) [] "#$'+p%1p%2p%3p'2g0000S10g000PS11O1Q11g000nS12g001IS13g001eS14f0O2g002CS15f0g002_Q11f1O2O2!s@$3oS16Q10Q11O1g004IS17!sw%4fS18!s1%5ES19f1O1f2O3S1:g005eS1;Q11Q!s?/<O3f2O3g006C!s{'Q!t-,O1S1=g007=!s8,f3Q!t?$Q!t:$Q19f2O1f3O3S1>Q!t0+!s:+?O3S1@g007mS1A!t2,=g008XS1B!t$,Q1@f3f0O6!t/'>g009GS1C!uK%9gS1Df3f2O2S1E!t:+g00;4S1Ff2g00;QS1Gg00;oS1HO1O2S1IO1S1Jf3O!s$$S1KQ1Kg00<TS1L!t^,KO2O9i205lemmapB0120g00=@!vQ1g00=a!s\,!s-'!t~%:O2S1MQ1MQ1<Q!u+$Q1Df2f1O2!t|+Q1Ff1Q1GQ!tm'NO1S1Of2O3!t+$>>S1P!t/3pB1000Q1M!xq$>XQ16g00?CS1Qg00?bS1Rg00@9S1Sg00@XS1TO!u+'O2S1UQ1OO3S1V!xJ$1Q1F!tP'g00A7S1WQ14f!sQ$XO2S1YQ!s8$Q1NO2S1Z!tg$ATS1[Q1Q!sf$6Q1Q!sc$B9S1\!s|%O1!sD$Qg00BY!t7'\f!s>$\f0O1O3!s_%f1f0!sy$C6!s1$2O3i211y!w;$1i221x!s1$2S1]Q1UQ1Yg00CYS1^!t/%!tS'!|V&D?S1_Q1\!s%'Fg00D_Q1SQ!u|%!u_%Q1P!sX$!w?'!v<&Q1Xg00EBS1`!sE$!t$+9Q11f0!tV%!s}$1!v2%f0O2!tl'ag00EgS1bf1f!t/&!}`$<OBQ1OQ1ZQ!s|DaQ1bQ1N!s%$!to%N!sg$<g00FTS1cg00G9S1dQ11!{_%eO1Q13!wd$\Q1eO1!y&$GYS1f!s;$I!s6$H;S1gQ12Q15!s<'!wY'W!s7'S1hQ1IO3O2!sO$3Q1IQ14!sO,hQ14O3O2O2!s['Ff3!zy/iO2!sO$fQ14f!s_$!tA,f4!t@1f4O2S1jf4!t>,f4!t=0j!t=2f5!t,$p-0!s%%!xb+Q1Cg00HUS1kg00IAS1lg00ImS1m!y$%JVS1n!sO$S!s%1T!#5%$oO1S1pO1S1q!u?%rQ!sa'K?S1s!s1&h!s-%LI!ug+tQ!s~&qO2S1uO3S1v!sa%!s?'oO2S1w!s4'TO2S1x!#3}$y!{Y$LgS1zO2!~|$kQ1l!sd'u!sm1!tz&2S1{!s?'s!s+$tQ1wO3Q1xO3S1|O3O3Q!sv;|!sB5y!s7$g00MSS1}Q1kO1!#5l$O3Q10!s6$g00N3S1~!ur%NQS20!z9&f1Q!s2%3O2S21O4g00NoS22!#:%&OMS23g00P1S24!s;'P\S25g00Q;S26Q26g00Q[S27g00R;S28Q!sQ&Q25Q!sG$Q!sB%_S29!sB:SCS2:!sB7f5O6g00SgS2;!sb:TKS2<!uR%U6S2=!vK$HO2S2>g00UYS2?Q!s<$g00V@!xg'2@!ud$VeS2AO7O7Q!tj9Q!tE9Q!t@$Q2@g00WES2Bg00WlS2!#8o$4O2S2DO4Q2AO!shC>Q2?Q!sS+O7O7g00XOS2EQ26O1Q23!sd9!w+8!u;YDg00Y1S2Fg00YXS2G!uQ%Q!uD&!~{+2HO3S2I!uNI!w7&Z;S2J!sg+K!uc$!sh'!w;[IQ2B!vQ,Q!yO:6O6S2L!t4%!vjB!vSX!tS$@!tSB7O6S2M!tQ/!s{@!w@%HQ2>O3!vI$K!vI'8O8O8g00Z`!sf,7O2S2Ng00[Bf0f2Q1Pg00\4S2Og00\TS2P!#70$!s6$]4f0f2O2Q2PO3dg00]!#:f$4f1O3O4S2Qi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x!#<6$7i284__x3!s4$8i294__p!sP%9i2:4__p!sP%:i2;4__p!sP%;!#8g6gQ12f!#?M$1!u9$!#9c+2!#9c,f0!#9b,!#;m-i!sH+2Q1i!#;a-i!se$f5!sZ%!s:%!#:s$2Rf7!#:d+!#B8'f3O2f4O3!#CB$!s+2126!s+$7!s+$8!s+$9!s+$:!s+$;f0Q15f7Q1\Q!#>:$8O2!#@E$!tl$3!u6$!#<X%7O2f7f3f1f2f4f6O9i2<7__arith!wE$<i2=2z1!s2$=i2>2H!s2%>i2?2z0!s2$?i2@2H!s2%@i2A4cstr!s4$AO4Q1Vg00^?S2SQ1QQ1R!#B<+9f!tf$S2T!s@$!#JY'!#J%+3O1f4O3S2U!#G:+4!#9;$V!sL%f0f4!#9|$i2B1n!xM$BQ2S!sr3!tB'?O3S2W!#Kv5Q!t2+2Vf0!sw%C1l!sw$Cg00^[!xu&g00_=S2XQ15!y/+!x?$!#M{$_aS2Y!s?&O3Q2Y!w7%2Q2OQ!s[%!#@I%2R!ui86O1f7O3S2Z!t]'OQ11f1Q14g00`>S2[!sP/Q14O4n010!s#$20000!ui22Z!v>%f1Q15f5!u$&c!y2&!~:$\!#DF-2\O1O2!|,-!#>'$!#={&!#=_%1O2Q!#=U%!#5E;!#:-BF!#6[-!#69{>!t1&S2]!#6<:3O6!tQ/!sK94O6O8O8Q2NQ2Q!#4j$!#4^$!#4U$!#4M$!#4%$!#3y$!va-5!#3<$!~\-1O2f2O2f4!~<:!~0&f0!y;88O1f9O3S2^!{~'4!xd3^!#Bz&5f8!~i,9!~i%f8f2f7O5!~A%!}a%i2D1H!u0$Df0!y#'!#Go$6!}V$_!z3&Q1TO2!s2&O3g00`Z!#TJ0aU!s61bG!#TW+O3!u<,7O1f8O3S2_!{Q'[!s@/!{A$S2`!uP3_O3S2aO3!s[1_!s^&!#G`$2b!sf+cQ2a!tu$c8S2d!sR$!tk'!s-%!w0$CS2ei2E1a!s4$ES2fg00ceS2g!t2$e!#6;$O1Q2g!sf3Q1=Q1=O4S2hO4S2ig00dLS2jQ2fQ!s4$eBS2k!sm&2hQ2k!sh6g00f9S2l!vH-4O4!u['O1Q2`Q2cQ2d!wQ$!s]'1Q11i2F7default!u2$F!uF'm!s/$BS2n!u'$QQ2m!x9%!u<21Q1!uz%FQ1=!s@$!s;%!#TG&!s-%O4S2oO4S2pO4S2qQ2jQ2nQ2q!uE$!t&$2p!uQ0!s}-2o!s@$!s}02l!s}&!u^&!x5$O!xl'Q2bQ1A!#8e&QO1Q1B!u0&b!y7'0O6f8f8Q!#Z%+f8O2!{q$4!s;$!#GH$O=Q2aQ2a!sN-Q2aO2O:O7!{U$0g00fh!{7'1Q2S!ym-TQ2Z!y_$!u2'!sh'!zr&f0!yu$O3i2G1z!sv$G!sY$!u}'!#Z/'f0!|Y&!sh+f0!#MR%1!~C89O1f:O3S2r!sO%!sI+f1!{a1Tf1!tq&!|7/f!#N^%i2H1E!wO$Hf!u91^Q1}!wK%3g00gL!tT0!s@%!t72!s=,!t=4!sr,O!#\|$g!xz-Q!#4,$O1Q2r!sO'!#`<$6!sC+Q2rO2!s1&!sr'2S2sO3Q!#>y%!sA%!v=':O1f;!#BE$!y<&f0Q2sO!#Ci$Bf0g00hHS2t!#5Q%;!#4c$:!s}%ug00h_!sq2!t^'2u!so$g00i@!s9'!sm'<O2S2vQ19f;!sp%wQ1T!we&!#WV%g00igS2xQ1\Q2vO1S2y!#W=%;!#eb$Q14O3S2zQ!#^T2Q!#^O-]Q2w!sB$!#Yo&2x!#^2%2i2I1m!u^$I!ud%S2{Q2yQ1af;O1S2|O2Q!#^19jD!#^-+2{g00jdQ2v!sc$P!wL$y!vF%;O1Q2|!#\tHf;f;!#]Z%;!#]Z&T!}<$!#]-$4O2O<f0O4Q2z!#?a+=O2S2}O!#?a-}!#E~$fQ14f=O!#[[0=O!#[[0!se$~f=!#Hv,=Q!#[[,2~Q!#[[1>O!#\b+Q!we%!tX%@O2!}V%S30!tD1Q30!tE1!s7$S31Q30!#IY,30!tH/31!tH2!t;0A!t;$1!sD%!#]9+!#KV31!#[/BpO2S32!s:'{Q!#[t$!#Zt=!s/$32!sO&!sM9!#]e%Q1vQ1w!sM+S3!#:#$kQ33Q!#[D9Q1~!s_$!s+$!#DS$4O2f2g00kK!~,%4f1Q21O4!#DhC!#VsnQ2Fg00ki!s4$K!#V/$Q2JQ!#V,&1O2S34O3S35!#VpH@Q2?Q!sS+!#V[Y35!#V[1!#V@H!v7QM!tRB4Q2?!#GG+!u@>!#G888O6!t/H!#\c-!uXD!wAE!#JSL]!#JuZ!uf99!ufC!#LC%K!vo-!#Jr@:!#Jr$!s$%!#JxE!#@?$8i2J4__x4!s4$J!#K:/B012;i2K4__p!sF%Ki2L4__p!sn%L!#3w?!#5O,2xf!#f,$36O!#X#+36!#5L-6Q14O2f4!#X[+f!#<1$1f!#[5$2Q12f7!s9'!#;=$37!sU$37!#K$%!sL&;Q15f4!#Xs$f=!#XH7!#XTBJ!#MP-!s+$;!s+$K!s+$Lf0g00lL!tE&BO2Q13fB!#7_%5!s:+6!#Su&O3f3f1!#7_+CO2O1fB!#Xx$f<fAO>!#MV,=!#Xe$!#X_$!#XY$!#Mn&M2E!#Xk$M!s+$H!s+%!#rj%H!w?$!#A_&!#D55<O1f=!#J#&!#uV$O3!#E-,!#C%3!sN$2f1O3S38!#C0638O3O3!tN'i2N4rest!s4$Ni2O1c!s1$O!#?S$n10112C0002012012G12Cf0O1!uB-C!tL'R!#P1-!#WC%g00li!uB&!#WY%TQ14O5O6!tQ&Df0O1i2P1bn200212P!#Wt%11000!s'$i2Q2b!vc%!|0%P!vJ0?!#Re&EQ2WO3O3e!ui&2Tf!#Ed$mG!ux/!$#L'4O6Q1Jf0O6!s|$DO8O2i2R2Hi!th$Ri2S1!s1%Si2T2cs!s2$To").
Qed.

Lemma unsigned_lit8 : forall z, 0 <= z < 256 -> bv_unsigned (Z_to_bv 8 z) = z.
Proof. intros z Hz. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. apply Z.mod_small. cbn. lia. Qed.

Section Scan.
  Variables (ra sp gp tp t0 t1 t2 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem).
  Variables (wpos S l : Z) (bs : list Z).
  Variable POST : machine_state -> Prop.
  Hypothesis SRC : bytes_at asegs m S (zb bs).
  Hypothesis LEN : zlength bs = l.
  Hypothesis BYT : Forall (fun c => 0 <= c < 256) bs.
  Hypothesis L1 : 1 <= l.
  Hypothesis LHI : l < 2^62.

  Definition scan_st (k : Z) (a3 : word) : machine_state :=
    MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 l) (Z_to_bv 64 wpos)
            (Z_to_bv 64 (-1 - k)) (Z_to_bv 64 10) a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 k) (Z_to_bv 64 (S + l))
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0xbb694) fc None m (seg_rom asegs).

  Hypothesis NF : forall a3,
    after_last_nl bs = 0 ->
    evt asegs POST (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 l) (Z_to_bv 64 wpos)
            (Z_to_bv 64 (-1 - l)) (Z_to_bv 64 10) a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 l) (Z_to_bv 64 (S + l))
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0xbb6ac) fc None m (seg_rom asegs)).

  Hypothesis FD : forall k a3,
    0 <= k < l -> after_last_nl bs = l - k ->
    evt asegs POST (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 l) (Z_to_bv 64 wpos)
            (Z_to_bv 64 (-1 - k)) (Z_to_bv 64 10) a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 k) (Z_to_bv 64 (S + l))
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0xbb6d0) fc None m (seg_rom asegs)).

  Lemma scan_loop : forall (n : nat) k a3,
    Z.of_nat n = l - k -> 0 <= k < l ->
    ~ In 10 (skipn (Z.to_nat (l - k)) bs) ->
    evt asegs POST (scan_st k a3).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_fwritex_stdout ()) [] "#+lOp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2g00?CS10g00mgQ!s-$0PS11g00nHS12g00nkS13g00Z;S14Q!s%1g00;oS15O1O1S16O1S17!s2%8O1S19O1S1:O1S1;g003oS1<Q!t&$B9S1=f2O1g00igS1>p,1lf1O2S1?O3g000nS1@g001IS1Ag001eS1Bf2O2S1Cg002CS1Df2p,1lO!s;$Eg00oIS1Fg00obS1G!t6%;QS1H!tv%V@S1I!u+$!t|&JO1S1KO1S1Lg005eS1M!s[%5ES1NQ!tb&3O2O1p,2bsO3O3O1S1Og0109S1Pg011BS1Qp,4POSTg012OS1Rf4!s[$3S1SpB1000!s+/i202a3pB1120i211k!s1$1S1Ti221npB0122Q11Q1;Q!vK$Q1=g00@XS1UO1Q1?O3Q1EQ1Og00i@S1V!sL+Q!sG%!u+%4O2S1WO3!sD'BQ1WO3S1Xg00ATS1Y!s<$1!sE%O1Q11f0i231x!tO$3!s>-!v1$13k!s9%f1f0O3S1ZO1i241y!sU$4!s[%S1[!tU,1f0!sq'B!xT$EBS1\Q10!tG'!u%%=!sP0!s1-0g00>>S1]!sP%f0O1O2!t6'^Q1U!uJ$!sD%BO2S1_O<Q1W!s%$!s<%WO2O<f2O4Q1Xg014IS1`Q!x{$!xp+a!s6'I!s%-!sB&b!s,%cO1S1dO1S1eO2S1fQ1D!tH$aO2S1gQ1A!s4$eO2!s?%g0151S1hQ1a!s<$S1iO2!xn/S1j!s['!si$kg015NS1lg015jS1m!s`%f1O3pB0!yG$52Ha!up$5S1nQ1kQ1l!si'!t'/!sF$op-0p-!w'&g009GS1pg00HUS1qg00IAS1rg00ImS1s!sI%K?S1t!s1&h!s-%LIS1u!v$%2S1vg00JVS1w!sC%@9S1x!xT$O2S1yO3S1zQ!sC$Q1UO2S1{O3S1|g00LgS1}O2g00MSS1~Q1qO1O3S20g0000S21!s8$g00N3S!{[$g00NQS!xx%1O2S24f2Q!s5%2O2S25O4S26g00NoS27!z`$g00OMS28g00P1S29!s;'P\S2:g00Q;S2;Q2;g00Q[S2<g00SgS2=Q!sQ&Q2:Q!sG$Q!sB$TKS2>!tX%WlS2?!yv+2@g00UYS2Ag00kiS2B!sL%U6S2C!sL$!ym&2S2DQ!s9&I!s9+EO3S2FO4g00VeS2GO7g00XOS2HQ2;O1Q28!t_:R_S2I!sB:SCS2J!sB7f4O6S2KQ!u]9Q!uX$Q2Eg00Y1S2LQ2DO4Q2GO7O7Q!t`+!t$95O6S2MO8S2NO8g00Z`!sM,<O2S2Og00[Bf0f2Q1]g00\4S2Pg00\TS2QO2Q1<Q!s6$]4f0f2O2Q2QO3dg00]`!w3%f1O3O4S2Ri264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!|9$9i2:4__x!#39$:i2;4__p!sB%;i2<4__p!sB%<!|@/!#6,,>f0!zB%SO3Q1@f3Q1Df2f1O2O2f5!~'&2T!}5-9!s+$:!s+$;!s+$<f0Q1PQ!#8p'Q1Rf8f7O2O3!}x%f8O2f8!#9^$f5O6i2=7__arith!uK$=i2>7__sat12!s7$>i2?!s7&3!s7$?i2@3Hn0!s3$@i2A2NI!uN$Ai2B2Hk!s2$Bi2C2H!#9S$C!s+$!#6f$1Q10Q1T!ui$!#9e+Q1xf3O1!#9d116N!u?$1mp,1Sg017aS2U!#;_$1p,3SRCO5Q1@!uO%p,1SO2S2VQ1Ag00;4S2Wp,1S!#:l$G9S2XQ12Q13Q17O1S2YO1S2ZQ!sw+O2S2[O1O2Q!#6J%HQ19O1S2\O2S2]O2O2g00^?S2^Q10Q2[!u@$@Q!t?$Q!t:+!#9,$Q!sW%!ui$2f0Q2XQ1!#=i%2S2_g018iS2`!tI'6!so6Q2_O1S2a!ss+g01:BS2bg01:`S2cQ21Q2ZO1S2dO1S2eg01;BS2fQ2dg004fS2gQ2ZQ!#68%Q1M!s4$NQ1>!#=I%!uY$!#34%hf6O2S2iO1S2j!v3-3O3S2kO2Q2e!|V$ef0Q!t1$Q1pQ2Zg01;dS2lQ2Yg009gS2m!s`$Q1>Q2hf7O2S2nO2O2Q1~!t{&oO3S2pO2O3i2D1o!vA$Dg00=aS2qQ2dQ2e!t0%O1S2rQ2rQ2k!t;%Q!t6$Q!t1'2i!t#$!sw%sQ1]!sc%!|,%Q2rO2Q2b!v'$1<JS2tQ11!ux$1!sn%f0O2i2E1z!tP$ES2uQ1M!sD$j!#BZ%S2vO4S2w!ud$<!t+$!vp/f0O3Q2pO3i2F1l!sl$F!t@%Q!t;+2uQ2g!{J$!wL&2v!#3q$x!s{+f0!sk$!sf%g00^[S2yQ2iQ1B!z0$_=S2zQ1D!s9'!#<w%2i!sD%aS2{!sA'O3Q2{Q2n!sN%2PQ!s_%!wR%8O2S2|!#9Q%}!sl'|O2S2~!uU'!u,<!v8%!yS%2hf:O2S30O1S3!#E~&S32O3O4!wo1PQ11f1Q1Bg00`>S33Q11Q!sY&Q1BO4n010!s#$20000!x;&O3f1!u,,9O2S34!up&!#EQ-xf<O1O1S35!#EX&!td$6!#EX'2WQ1=f<O1!{N,Q36O3S37Q!#Ed7!#Cr$!s9,[Q35!#D[0Q2Wf0!|E-38!sA%S39!t:&O1S3:O1Q!#EON^!uC&Q3:!s^'!sa+x!sa&39g01<fS3;f<!uM+!#F$&<O1O2O<O<Q36Q36!s?&36O2O<f8O4S3<Q37g00FTS3=f=O1!#CT&!s3$O2S3>Q3!#3x%3?!y2'aO2S3@Q1fQ1jQ1nQ1oQ1`Q1aQ2\O2S3AQ!#Ed'2\!#Ed&Q2]!#ET13B!#Do&m!sb%!#E?+!uw$5S3C!#E9/!sh0!sF$D!#;w0!#C]$Q!#CS%Q26Q!#Bx%!#@b9!#?{AB!s+-DQ!#B_%!xQ,EO3Q2EO3S3FQ2LQ2@!#@G%!#@E+NO8Q2OQ2R!#>u$!#>i$!#>`$!uX$9!s+$:!s+$;!s+$!#>@1!{R$1>!yq/f!tJ$G!~$&!#>2E!}wQBO2S3H!#Pt-!}q1!tE%!}C$!#>u%BO2fB!|u$8f?O!u[%=!#>_$!#>T&G!#>e%4!s7$Gi2H!s7&5!s7$Hi2I5cstr!#>x$Ii2J4cstr!s4$J!#?4&K1H!vA$Kf0!ze+34O2S3IQ32!xc$!}S$]!s1'f0!#Ci%!s@'!u`1;O2S3JO1S3K!uc&!#7^$!~\'!s]:=O2S3LO1S3M!#58'N!s`$!w0B!#Dz$!vk0!#5N$!t%+>O2S3OO1S3P!#5`+!w5+i2L1E!xE$Lf!to?<O2S3QO1S3R!to&!|#$1O1O3g00gL!y%E!sU'!t}8!un&!tk1g00gk!t`,!#@f%O1Q3N!su'f0O6Q1<!sC+Q3NO2!s1&!t@'2S3SO3Q!#B#%!sA%!uT$!v0&O3O2Q1!{;$10f0Q3S!#;f%2f0g00hHS3TQ2_Q3PO2S3Ug00h_!se1!tQ'3U!sc$!#90&0Q!s_%!vd+?O2S3VO1S3WO2S3XQ1U!#96&g00A7S3Y!#Hi$Q2aQ!s2%3VO2S3Z!#@c$BO3S3[Q1Y!#7Y&<Q1!zv$=!#9=+0!#VY$BY!#:6%1=f!s>$!#DY$!t<%0!#X4$g00C6!s1$2!uh&!#X7&3\Q3!vG%1!tV&1>!sO&2i2M1m!sN$M!vD%S3]Q2a!sQ+f0!#Wn'3^Q!ue%_O2g00CYS3`!#9g&!#:M+g00jDS3a!#:U&=Q3]g00jdS3bQ2_!t&$]!ym$aO2S3cQ3WQ3_Q1\!se$!sn+N!#;+/=Q3^g00EgS3dQ3VQ3V!#:F&VO2O<OB!#YX&_O<f0O4Q3[!#>/2B!#<N$e!#>/&@O2S3f!#>/1BO!#>//fO3S3g!#>/Ke!s?/!#=l$!tD&hO!#=lUBO1Q3h!#=l=Q3;fB!u,+!#=g&B!#=g+fQ3f!vG'fO2O<f>O4Q3gQ3=fCO!#=_,C!uf%?Q3@g00GYS3i!zy'hfCO2S3j!xb$H;S3kQ1@!#=F%3j!#6=$!yn+3jO2S3lQ3j!}=%@Q1AQ3j!#B`%!sO%l!{`$!{i$!|/,hfDO2S3mO2!sJ$!tL+af0O2S3nO2Q!tG0n!tG3nO2S3oQ3n!tG/n!tG0o!tG7a!#S%$!vZ$!#@:,3AQ3BQ3CQ!#>~&!s%/!x3-!s%+pQ1qQ1rQ1s!s5$w!wq'!s%5U!y%%pO1S3qO1S3rO1S3sO1S3tO1S3uO2S3v!so03tO2S3w!s:1sO2S3x!s:1rO2S3y!s:1pO2S3zQ1t!s:$vQ1{O3S3!s'$|O3!s$%Q1}O2!u;3!tS+3wQ!sQ%!sM8!t#+3vO3S3}!s[,!tU0qO2S3~!so&!t@;!sc43~!sl'yQ3{!t}2!#`1&!s;&!#CZ'!x<$!#`0&kKS40!#9T$!#`'&5O2S41O4f!sR+!s=$4O2S42f3!s5&6O2S43O4O4!#DQAg00R;S44!#DV8!#^L7!#]E:8O6S45!#EJA!#`;$JO2S46Q2A!#EU&!s=%!uR$7!s4'bO2S48O3S49!#^q,I!#FgT49g00WES4:!#FC-!u;99O6S4;!#`+0!#H&8!vRh:O6S4!u5C8Q2AQ3F!u{E!t29;O6S4=!t2G!v<+!uvG!xVA@Q4:Q!#f++!#lZ'4>O2S4?!t6&S4@!t5_g00YXS4A!u8$?Q3EO3S4B!u@$F!#Ks3!u<V!za&!v4'S4C!suDI!vJ\E!t4+D!x8;<O6!uHb3E!t:$D!v<h7!v<$!sr'S4E!#iGB=O6O8!s$1!#PNFi2N4__x!#DF$Ni2O4__x!#DN$Oi2P4__x5!s4$Pi2Q4__x6!s4$Q!s+$!#Q-%i2R4__p!sj%Ri2S4__p!sj%Si2T4__p!sj%Ti2U4__p!sj%U!#</G3kQ1@f!#HI$1f3!#iG$5O2S4F!#=h,4FQ1BO2f7!#=\$!sZ$9!sZ&6!#Rg%2!#T/,4Gf3O2S4HO3S4I!sm$f:!sV,BO3S4J!#>>$AQ1B!#8B$K!#DA'f7!#D<,1>f4!t`%LO3S4M!sm&7!sm$!#gp'f7O2f?!sw&!sb%f7!#?j&f7f8O3fC!#|V4!s+D!#Tj0N!s+$O!s+$P!s+$Q!#U&-!s+$R!s+$S!s+$T!s+$Uf0g00lLS4NQ1DfL!$#u$!tx$>Q2hfLO2S4O!#Aj%DQ1BQ4O!u1+5!u^&D!#Ap+!wL$f7Q1=fNO1f5!sx%Q2af6f8f:f;f<fIp,2L1p,3LENOD!#UP,G!#U-&V!#U?%!zz%Vi2W!s7&!{,%Wi2X3z!#mU%Xi2Y3H!s3&Yi2Z3z!#n$%Zi2[3H!s3&[!#U{$!#Us0\2E!#V;$\!s+$L!s+%!#LL%L!x_$1!|~%!#S?<@O2S4P!#XI'Q1pQ!$#K&O3Q!#hQ%d!#Rp-f2O2S4Q!#@z$!#U+:AO2S4RO1S4S!#S?+S4TO2S4UO2!#T66U!#V&%2o!tE$Z!tH%!#^u%4V!t<%O1S4WQ4WQ4QQ4UQ1]Q2ZQ4V!#i\%4WO2Q2q!t%'lQ2YO1S4XQ4Xf2Q4T!#Nf&Z!sV'XO2!#S~$g00D?S4YQ4SQ1UO!#Sv'1f3!uQ%f0!#UW,!#T,%!sa$1!uq'U!vy&!uh&O3S4Z!sU$!sD$!sr%f0!sb&EQ2b!wY,!w:$2f1O3S4[!w{/!tN,Q1Uf0!tL/F!#Lu&!tL'4[!#WD&4Zf0O6!s@%g00?bS4\!uO'!u<,g00li!u#-!#Q#$O5O6Q4Sg00fhQ4SO1!#7D$!#mf&oO2O8Q!#YBB4[!#Y=,4U!#X}%e!zV%i2]4rest!s4$]i2^1c!s1$^!#To$n10112F0102012112E12Ff0O1!{D%i2_2l!{\%_!s]$Kf0O1i2`1bn200212`000010211000!s'$i2a2b!sZ%a!s+$`!u8'xQ2sO3e!#o00Q2wO3g01=J!uV,!#no,5O6!#sD%2j!uz/!xd%4!sa%i!v9-!#pO%!s^$!tE%k!tE%O8g01>GS4]!#x#%g01?LS4^!#uM&2iO2O!vu+O4S4_g01@S!#xV,!#tK+Q2i!sP'!#x\$!#V-28!#BJ$`!#V-&6O2S4a!#V-18!#V-/4aO3S4b!#V-J4`Q!#V-3!tD&c!#V-V8O1Q4c!#V-A8!u,+!#V-&8!#V-'4aQ4!#Z<&4aO2O<f4O4S4dQ4bQ3=f9!#V1-9!#<O$e!#V4$!#SC=!tV'!#k@2!#N8$5f1Q!#N^%O4S4f!#kUC!#DL9!$+lBDQ2LQ47!#BG'g!#C@-!#E1E!#lW,47Q!#lG$DO3S4h!sy+i!#l9O!v7,@f2Q1D!~-%S4j!#?s&!#@]%!yw-!#9B$k!#oH/!#l@/f0!#?k%>O2f!zu%;O!#jp$!#k5/!s+$!#<o%!s+$!#;q/Q2bQ10Q2_Q10g01AeS4lQ4\Q1NQ2n!|o-2!#aR'2g00>XS4mQ!sP%2j!sK,S4nQ2_!uK%2W!#Yp%2iO2S4o!#C0-pQ2aO2!#d<+4l!zv$Ag01B?Q4nQ4pQ!#bN6Q4Y!#bI+2Wg00D_Q2jQ4o!#b2EQ3dQ2i!~j$!#;2$iO2O<!#4n'!tm&!|:'!t{,qOB!#cR%3cO<Q!|00!{y+!#]\$34!#]R24O!#]R14O2S4rQ34!#]R-4!#]R-4r!#]R230O!#]KG!vF,!s%&!#Yh1!#\/&!#[|'!#Yh'3zQ1|O3S4sO3O3S4t!#ZS:xQ4s!#Z25S4u!#Z16Q42f2Q!#Yu&3Q11!#Hq$vO4S4w!~]C!#V0g7O6!#NUG!#x'-E!#Ry%x!#T@&6O2S4yO3S4z!#VTC!#ZqB!t>&!#S'+{O7S4|O7S4}!#Y:C!#UU_Q!#UB%!u['4y!#E+$!tT$~!#TY|4y!t4'50Q4;O7S51!#X|`D!u>$!#UX'52!#8,H!#XH%!#7y$S53!#U2/!#SjP!s+$N!s+$O!s+$P!#89%B012<!s+$R!}N<!#R&$5!#FE%0Q4H!~k&!#Rr'0!#Qf$54O2S55O2S56!#8<%!s3$7!#@#'f6!#4Y,58Q4LO3S59Q1@Q4Kf:O2S5!#Rb&5f6O3S5;!#7C$f5!#9b,6!$&i0!#QKW!#QE/f0Q1Df@!#Q'+4P!#Py/PO2!#n}%!sK%Q2af5f6f8f9f=!#PO%=!#:j,!#:d4V!s+$Z!s+$!#Oi5O4Q2[Q!$;?,O9!#E;%eQ4_!$9P%2sO2O3g01BaS5<g01C<!wk'!#U8&0O2S5=Q1D!$&R%!$Ur$9O1O1O1S5>O2O2S5?!x_$^S5@!#LO&5!z%$1G!#M6+O3Q5@f1O1!vp-3S5B!#N/%5BQ5A!s2%g01C]Q11Q!su+p,3BYTO4Q5BQ2yQ!$6\%Q2zQ2}Q2~Q2{!s:'!$7@$!#9G&!$7@'30Q!$7y,!#9F$!uY&!$6<,!#}h&R!#QO,5C!$6:0S5D!x5%5DQ!uu%!$6C$3JQ!$696>!vF%E!#H$&<O2S5F!#H$1>!#H$/5FO3S5G!#H$J5E!#H$4!tD&H!#H$V>O1Q5H!#H$A>!u,+!#H$&>!#H$'5FQ5!#Q9&5FO2O<f:O4S5IQ5GQ3=f?!#H$-?!}o%J!#H$@!#Gw3!#Gl%!#<0+!#dv\!#lP+!sSB2L!$4b%5>O2S5K!#;P,!#6-8!yy,!~Y-!yJ&0!~;-!#F#G!wj$!$1b/JO2f4Q5Cg01D?!zv1Q4mg01DZS5LQ3R!#Ei%D!#B+&QO2S5M!#EY15L!xO$Dg01E2Q3RQ5M!#E&I3QQ3Q!#Vq&QO2O<!#D]-!xe0!xV+!#D]%V!#D]2V!#D4'3ZQ3V!#DR-V!#DR-3Z!#DR2!#6Q$!#DRT!#C?,!#BpE!#@0e!#?PD!#>\D!#>/K7Q!$UY-S5N!#=|~!#=|156Q57Q59Q5:Q5;Q1Df5!#<WzF!#f\2FO2S5!#f\/5O!#<a$HO1!sU%!#<a-C!#<ahO5!#P2%!}^$!#\c;!sU$!#\]'!#9}'!$N+&|O2S5P!#9[%P!#37%S5QeQ5Qg01ET!sN%34!#9b2;!#8D$R!#9b&9O2S5S!#9b1;!#9b0SO3S5T!#9bKR!#9b4!tD&U!#9bV;O1Q5U!#9bA;!u,+!#9b&;!#9b+SQ5S!#9b&SO2O<f7O4Q5TQ3!$I1%!#9_&<O!$1l'!#9\<!u0+!#O\1~Q1|!#O\%S5V!#O_+S5W!#[&7vO4S5X!#Z}Z!#:SE!#w7'!#Zz0!#JjVEQ2A!#[s+!sr,!#OD9i!#3xAhQ2L!#Ka+!#Ju$!#3qL!wI-!#EX&1O2S5YQ4!$6='f3f1!#t3,Q4H!|:%4Hf4O2!#3g3!#3U1f0Q2afA!|/$>!~U&5!~U-!#[|H1@Q3IQ1DQ34g002_S5Z!$\f+O2O2e!},%!#kw%!s?$g004IS5[!w<$!#j3$NQ34!#po1!~f+!#Y1$!#qI&2W!~O$!}o'!$Jo-3O3Q3<Q37Q!$Q%%3>!{NI!#B22!#bn,!yH@!#aO&2DO3!yS$!#Pe$hQ3E!#SW'!xaG!tV'!#4L$S!uZ$G!uZ-3!x+/f0!$M+$O2!wsU!#>q$6!t/$!$Oa,O3Q2b!tJ$WQ3J!#{D-1!x&3Q!w}/!$J#,!wx1Q!wx-f0!wj2!uj$Ef!$wm';O2S5\!$I<&!t;=K!t;:J!y5/5\!y$32bQ1;g01G1Q2lQ1:!#mO%!va%S5]O2S5^!sA&1>Q!$rr%!#Kf$_O2S5`O2!$g`&;f0!sk+Q5]!sV/=O2S5aO2S5bO2S5c!u^&`S5d!tQ%!s_/g01HCS5eQ1:Q5`O2S5f!#:z$gQ!sU7Q5_!sE%hQ5dQ1]Q1;Q5hO2Q5gg01HmQ5_Q5]O2O6!s\-!t'%^O2Q!t'%g01JIS5i!sv$fO2O6g01KcS5jg01LKS5kQ5^Q5`O3S5lg01M7!s6&2!$LJ%;Q5lQ5hQ1;eO3g01NKS5mQ!$~X-O`p,2ra!tS2p,2spO2!vH$9!z,$2S5np,2gpp,2t!s'$0p,2t1p,2t2!wQ'H!%&a,IQ!%&s3!s>-!s+-4>O1S5o!#TD$!s$@2S5p!t9%!xx'q!s5'4wposO2S5r!tZ&!xF%s!th'LO2S5tf<p,2a4p,2a5p,2a6p,2a7!sy+SO2S5u!sY'BO2S5v!s4%!yA%wQ5^p,2s6p,2s7p,2s8p,2s9p,3s10!s+$!v-$3p,2t4p,2t5p,2t6OOp,1F!vC4I!vF1!s5+!s/8JO1S5x!v#%S5y!v6/S5zO1S5{!s2%|!s?/}O2S5~g01PjS60p,2fcO1Q2HQ1;O1S61!#wD%R4S62Q1QO1g01SHS63Q13Q18O1S6!#7_$I!tw1I!u$7!xQ1!tr%S65O!x52S66!s957g01SkS68Q64Q67O2O3S69g01T^Q5kQ!t_&JO1S6!va%I!yN%6!u>$<Q68Q!s?%!t'$2O3Q63Q!sQ+1KO1O1!sK-5!sK35xO1S6=!sI&6=O2O3O4S6>!sh$6O1S6?g01UJS6@g01VTS6AQ1;Q!s+@g01WA!w1&BQ2fQ1;!x~%2Q6BO4!s8+a5!s83t2O2!sp'!s`,s7!sN&O4S6C!s=+gpO2S6D!tN1!s\&Q5v!sZ&S6E!s9's!t'63s11!sP+F!$G3$!t-&raO2S6G!u\7!tj,a7!u:0Q5q!u889!u8-H!ue,0O2S6I!u8:^!tf+J!s9'c!t'7t4!sO+KO4!u9$61!wh=!u2-!wX1Q5p!u288!u2-L!tD,!wD$M!u2:w!t$2tO2S6N!u263!u2+O!wC,Q5nO2S6P!u5>Q5u!t12r!xL90!u4+!tC,1!sQ,!ud4!zd54!w;8!zz'!v6%QO4O4!#5D7!~v$5|O1S6R!~X+2S6SQ!#4G+!#4?$Q!#4:%O7Q1]Q2cQ12Q64O1S6TO1S6UQ2fQ6TQ69O2S6!#Yk%6Ug01WnS6WQ1QQ5~O2Q6VO3d!sh$Pg01Y0S6XO2S6YQ1!%'p$1YPS6ZQ69O1Q6X!sR'cg01ZPS6[g01[0S6\Q1!tu$]O1S6^!tI$]g01[\S6_Q!sD$Q6>Q6?O4O2S6`!t\&^g01\<S6a!t,&`O3dg01\mS6bQ1;!~z%^?S6cg01_GS6dQ6@!xT7CQ!~7,!}v'!#A-3>O2S6eO2O2Q!}q&!}d,HQ!|f,!|M&f!||$fQ!|4%S6g!|76LQ!{9;!#;V$>!t<%BO4Q6NQ!zr&6PQ!xo-!xH@O2i2b1!$5C$bQ5jQ!#@Y%sO3Q5cf0O5!$:O%!t@'O1S6hQ6h!$2b&3LO2S6iQ5b!#Sa&;!#kS%6hO2S6j!#V_2?!#9_$k!#FA&=O2S6l!#V_1?!#V_/6lO3S6m!#V_J6k!#V_4!tD&n!#V_V?O1Q6n!#V_A?!u,+!#V_&?!#V_'6lQ6l!s?&6lO2O<f;O4Q6mQ3=f@!#V_-@!#V_O!#N:1!#V'-!#whHF!#N:/!s='!#NQ$!#{#$!$v^$!%=B'6oQ2EO3!#N`O!#TC3!xV&f0Q4kO2Q2W!s3$f!$Ii$!|[+2O2S6p!#O$2!#T-&fEp,1lp,1SO3!#O2R!$>`$1;Q4^Q6iO1S6qQ5cO3e!s=&!s5$!#Hy$Q2^!sO&!{U'OO2S6rO1S6sQ1;!%6|0!#3A]?!#UH$!#3>%S6tQ6GQ!~pX?!~p>S6u!~sH!#N>%!#Of'`NQ6sg01aaQ13Q5oO1S6vQ63Q6vQ1BQ68!s/%!#D\$w!tO$!#O\$2c!#BU%xQ2cQ2dQ6xQ!$?5'f0!$>y+!u9%g01bIS6yQ2YQ1:g01c4S6z!s1&]S6{Q2Yg01d;S6|f0O1O4O3S6}O2S6~Q61i2c2bs!$C$$300021112c00!t'+e;S70Q!%3_03VO2S71O2S72O1S73O2S7!$FD&`S75!#U6%!#O{$6sO2S76!{-&!uM8!wN&0O2S77!uX-!tq$!tk6!t;+E!#Qt%6sQ75Q2^Q2e!s|3Q6rO2!vT/!%7N+!sP,!zl-VO!uJ$8!$C&,79!t=&DQ1]!t116s!sN/:O2Q!%8K,!vU3OO2O2S7;!$Gd$2S7!$2E$!#~\$7<Q7:!|M%!%8/&!sl&7!%7j%7=O!%9]&!vd-f0!vE<!{J%!x,44PO2S7>O2O!x1$?!uS+!vj%73!zH&6xQ6fQ!sF+`Q1]Q6xQ74O2Q!z/'Q!z&$Q!y}$Q6|Q7=!yy%g01fCQ72O1O6Q79f0!%&0%K!w[&76O2g01gYQ6!%=v$2WQ76!{w$g01hoQ76O1O6g01iPS7@!y^%g01j5S7A!|I$:Q6wO3S7BO3S7Cg01j`Q6sQ6v!s>$!vu%6xg01l6!ws'7C!$Il+dQ6}!uM$cS7DO5S7E!vM,7;!v8%F!#57%6xQ7EQ7FQ6xeO3Q!#W,-!#3]0t!#@L@Q78O2Q!#IX/!#3cEQ63Q!#R%5!#W<4!sA/IQ6;!#Qa37G!s95HQ!#Qo$7HO2O3S7Ig01mLg01n8Q6X!#Pt%!#Q\-!sk$!sQ$J!sD36<!#QP$wO5S7KQ6?!#8,3!v?=74!v79!#Vx4!#HR+S7LO2S7M!#7>=S7N!zu$!#HH&7IO2S7!$[x%6UQ!#HC$6SO2Q7OO3dQ!#H3&Q6ZQ7I!#H--!#Gi&Q!#Gd'!uZ$O4O2S7P!#Gd&Q6a!s^%7P!#G_$nd!t0$!t_%!zE%!{5$78Q7BO3!zP+7D!}0&6cQ6[g020=S7QQ1;!~H$Z!$16&S7RO2Q6_Q7QQ7Rg020fg021O!wd$;Q7Jf0!#<@[@!#<@07S!{5B!#64+4P!#3T$Q!#Qu;!#<rB@!#<r>7TO4O5!x~$!~j&S!#8'&?O2S7UO3!xr0!sR$mO4!%+E&!vr$dQ7NO2S7Vf0g022?Q7VO1O;!#:J%7!#BG$!#@&=!v,D77!uw27T!{'&!za@!#:i'!#3^\!#6R%1O2S7W!#3i5S7X!tVC!#3l<!#^~14!sD4!#4+3!#`{$S7Y!#3o-Z!#4&2!s$3S7[!#4:&[!#3g$\g023PS7]g024<!#4:6Z!#^K3o!#^k-!tP$!sF&13Q6;O1S7^!#3T+!#5z$S7_O1S7`Q68Q7^Q7`!tL%aO4S7b!#4t%!v_&2PQ1;g024nS7c!w:$WQ5tO3S7dQ!#V45!v>-5z!uf5eO2S7f!s_:!s\%!#dH$7gO1S7h!s`,iO2S7j!$;$17k!#W6A!#5\+\O2S7l!#5\17MO2Q7l!#5\3\!#5\Ab!#5\'m!#5\/\O1Q7mO3dg025[S7n!zr$!}@$!|iS!{G&>O2S7o!|t:f0!#Tc?!|s$4!x0%Q7d!#7+&MQ7AQ7^!s2$aO3O3!s?-UO3!w%-101Q7kg026mS7p!si$LQ7eQ7iQ6?!yO$!$]-&7eO2!s1'iO2O9O4Q7d!tI$]Q2P!#Ff$q!w$&!y^&o!y^$!%BY$P!sA0!ur%!#Ds'HO2O2!sS,!#MdjC!#8J/!wUH!ta+j!#FV$r!#8N^C!#Z4D!x%$f1Q7fQ!{b3!#6]?i2d3HnlpB112d!%Db%!v{94R!v{+S7sQ2QO3!#WC&LO!$:b&1L!#uD&tO2S7!sR$udS7vQ7u!#9C&!%35$!#`;$28CS7w!sZ&!vX2mO2S7x!v]%y!y-%z!tE$!#8a$f1Q1L!#zI'PQ!sm+!w2$1LO2S7{!tu%!$nw$7y!tG+Q7wf0!sJ&|!sz/0Q7xg028`S7}!s1%:;S7~Q7x!#\f2FO1O1S80!#\f&DO2S81!#\f1F!#\f/81O3S82!#\fJ80!#\f4!tD&3!#\fVFO1Q83!#\fAF!u,+!#\f&F!#\f'81Q8!s?'8!s;$fBO4Q82Q3=fG!#\f-G!#\fI!$gy24!$3e|!$ga+84!$?GF!$G2/!$3F@!swHg02;JS85Q!#^E+aO2S86Q1:O3S8!tm'O7S8!$3eCQ11Q5?Q1@Q5YQ1Df1!%gY'!$3#+f0!}q,OO2fC!$,|T!}2$89!|q/7x!|E%8:!~`&!y[%@!|f,!$i}$8;!sF&<Q!$x;'8<!#Hu%8=Q1Z!sX,!%WV$8>!sX$S8?!#fo%8?!sd&3f2O3S8@!$SP&2;m!t4%f1n20!#5B&12!s-%!{[%!%L;&8!$Tb$1Q8=!v5$M!s+$2S8B!v>-5OO2S8CQ1L!tv%D!}{&!s9$O3S8Ep,2FDfG!#4Q1!$Bv$GO2S8FO2S8!s0$H!#302I!}j%I!#30&!sL$J!#301I!#300JO3S8K!#30KI!#304!tD&L!#30VIO1Q8L!#30AI!u,+!#30&I!#30+JQ8J!#30&JO2O<fEO4Q8KQ3=fJ!#30-J!#hpL!$8%=!#33O84Q5NO7S8M!~7+8M!$=gH!tY'@Q!$\-%!%J[&!}?+f2!|C%N!$=B4f0!xm$OfL!#h2T!#:a%8G!x{&!$6Y;!%,i'HO2S8OO1S8!%W~&S8Q!%&Z%0!%/=-!tc$!sT$R!$6n'S8S!$8//;!#<Y-!tI>8F!$>821L!t:,8J!$7w2!su9!tv'Q1LQ!tW%S8TO3g006!$l%$!{`%g007=!s0&2<MS8!$~Y'8U!v29I!$?K,!tn6!v&&IO2S8V!ty0S8W!t>$c8S8X!%-0+1i2e1s!xL$eS8Yg00ceS8Z!sG-!uX-O1S8[!u2'O4S8\g00dLS8]Q8YQ!s4$eBS8^!sd2!u`&f9S8_!sa&O3Q!ub&Q8Wf0O7Q8VQ8Vg00<TS8`!va$VO2O9i2f5lemm!&0]$ff0!$>Z+5Z!w0%O!%;t-8a!tC+f0Q8V!#go/0g02=bS8bQ8PQ2_O2S8c!~{$!#4t,0!#4t0!sg'2Q4m!sN/Q8cO1S8d!tI/eQ8R!#5j,g02>9S8f!$XX%8OO2S8g!%[z$8h!s_/i!s_&!#6%IeQ8iQ3`!sS'!s%-2W!#5k:!s1,!sJ$!s%$]Q11g02>V!s7%g02?9Q2W!%_=%!#YT&!#9}%Q8dQ8h!#7/Q8cQ8h!${y7g02?]S8j!sh'=Q8fg02@=S8kQ8PQ8g!$]}I8OQ8O!#7N&O!$]}0BO<!w,'!s-+4qOBQ8RQ8R!s['RO2S8lO<!#;;2J!{W%m!xD1!#8@%!y:/RO3S8n!x,Lm!#;04!t9&o!#;0VJO1Q8o!#;0AJ!u,+!#;0&J!#;0+!v'$8lO<fFO4Q8nQ3=fK!#;$-K!#;$,!%_<-KO2S8p!$ac1!s7$!vL%!{_&pO2S8qQ8p!$an,8p!$an-8q!$an3OO!%XK$2@`f0!|C&r!t7+!s9&!se'f!sI+sf0!t4-!%_b$!sL'sQ2a!t3%S8tQ8ff!%f?%8u!v2$!%$TR!$W64}!%#l-!%_493u!~R%v!%%4HzO3S8wO!%[{0!%]z:xQ!sQ%!%]zAwO3S8x!tz=8x!sY4xO3S8y!%_^$8z!tW;w!uJ-!sP${!u%F!ut6{!ufA!%_H,8!v>$!$[K&!%_52!sm+2!%+25!%+8%3f4!%7c+f2!s2-!sI+!s8%f3Q41O4O4!%+Np!%&vI!#>t$7O2S8}!#O<,!%^EVyQ4:Q!sl+!tLG!%%`'!%^Ot4;!tOA8}!%^4J!sl?3F!$sZM!tA%!%^Cr48!#Tk'~!%/T`!$3[$8!%+\$90!%]~P!wL:DQ4<!u]b4y!%[N/!$opH53!u50S91!%[\R!s+$!$or4!%[</!s+$R!%ZYL0f5!#9;+f3f5!#9:&f0f3!#:E&!sX$8Q!%Z1%Q1AQ4H!#:r$!%Z,%4KQ4MQ!%-p$<!sh+8f!&6`+58Q1>f7f8!$7:%!$q7@!$q=H!%Y;5!$qC$T!$qC&!%XL'hfTO2S92!s;$f7Q2a!%XY&VO1Q2a!sY%!$qD%:f;fQ!$eo%?!#Ob,!$q@4W!s+$X!s+$Y!s+$!%/5?XQ!#I<%g02ABS93!s6$!&$X11Q8aQ8RO3eQ8UQ8TO1g02AdQ8QQ8SfDO3O6O2i2g3SP!%Xc$g!%Db%d!s+$K!s2-!s8+01!&?%%PQ7sQ6XO3Q!#fc9Q7z!sF$!sZ$!#f44{!sc%!#ey5|!s]/0Q7xQ!#\y,8:!s^%!zC&!#\n&8;!s=&FQ8<!#~U'94Q1FQ1ZO!t&'8>!sM$S9!&LG%Q95!sY$@!sY'g02CG!#\SC!&&>&9!$7#$1Q94!yK$!s+%3S97Q8D!t#$EO1!#za=!#nIMGO2S98O2S99!#nOJ8H!#n:'S9:O4S9;!#n@S!tE$<!#nCB7j!#|1RI!#x_8!s8+7_O!#xh29=!s95>!#{c%9>O2O3S9?g02ChS9@!$[k%6!#y9'K!sW%A!#{N+!sv$!#{n+!sA+!#{1$!$?<&!#Lo%!$?A%!$k4+S9BO4S9C!$1G/!w#UQ2Wf!$m=-2S9D!$'y<9EO4S9F!$1z9!#{R+O2S9G!#{>J9?O2S9HO!#{>1jO2Q9H!#{>29?!#{>@!v/$O4O2S9IO!#{>,!s^$9I!su$!$RP%!#{<8!{zOHO2S9J!#wHZ8O!#x+&!|1&K!#wHI6f!wf<L!{w&!wD@!#Uy%!$RE&9<Q!$<l'9BO3O3S9MQ9Dg02DTS9NQ1;Q9M!yE+!#uC%!}K$!yN-!sW%E2S9OQ9<Q6v!sr$Q5i!yu06O5!#4=0!yc&!t~>!}wCI!}t6!s>6I!s%7c!}~'P!~1,Q!~>/!$[`+!s9+S!s95T!~d'T!}P%UQ!~_/!$fD'1HQ!sd$!~R,!sA0R!sA-!~I$9QO1S9V!~Z&9V!t'%WO4S9X!$<v6!zxC2WQ98!$Q{+O2S9Y!zy09:!z@%!~E%Z!$^u<7gO1S9[!ux,\O2S9]!~PLUO2S9^!~P29GO2Q9^!~P4U!~PBX!~P+_!~P0UO1Q9_!~PZ6f!$;w&9`!v9$K!$%uTQ2WfH!#6Z0a!#6Z=b!}r']!}rN9!}r-W!}r%cQ9YQ!}m&c!}m49O2!xq/!sR$OQ99!yy$W!}h$!y<1!}i5Z!tuC!$9mBI!}o:!#=47!s2$!}W%S9d!s,%e!}4/f!}G3!s$3S9g!}W'g!|R%hQ7]g02FG!#=:,IQ16O1O!$9_,!t$$!#=751HQ!tP$!sA&!$9r-1IQ!tr%!tF%i!$9t%9i!tF%jO4S9k!}r&!|o'!$9t%G9S9l!$/#%5qQ9DO3O1S9mQ5~!#<Z5!}3/nO2S9o!$9-19p!}DLhO2S9q!}D3]O2Q9q!}D4h!}DBk!}D+r!}D0hO1Q9rO3dQ!$9%=!#4qGJ!z~/!#4n0!}[&!|Y'!$93N9!$I9&9]!$93+9jO!$93+9]!$9369pQ7pQ9mQ9\Q5}Q9n!$9-%9j!#f4%5}O!$9-&9n!$9-%9mQ2PQ!$8|'!xf0aO3!&e<&P!sF6!#3`'J!#3`0s!s]+!$93_2W!#@o-K!#330!#@vYp!#@v/!#6FXK!ud,S9tO2S9u!$9PJ5~Q!|+3!$9PAh4HendpB112h!$9Q'!wK8I!wK/!}g%v!$7a-!$9J%qO2S9w!#Pq+9l!$7o$!#7:%uO2S9xO2O1S9y!$7|/p,1lQ7}!s,%~!s,$!#oV1L!~b%z!#y;&JO2S9{!#oa1L!#oa/9{O3S9|!#oaJ9z!#oa4!tD&}!#oaVLO1Q9}!#oaAL!u,+!#oa&L!w'$<O<Q9{Q9{!|a'{O2O<fHO4Q9|Q3=fM!#oi-MO!$7uz!$7-D!$60$86Q13Q1dO1O3S9~!#a#J!#dE?E!$8e/!$+z+!#_dE!ud$Df0Q1iO!&88/1!#^N%CQ1Df2!$7<2!$7B,!$n,$3LH!&5v$!$,$TO2O2S:!#Z#+!{r$!{@$!{t&!%C;$1S:1!|X/9xQ!|M1!{T$0!sP%2!$AA09tQ7}!s+$~Q9t!|@3M!zz$:3!|@'KO2S:4!|@2M!|@0:4O3S:5!|@K:3!|@5!tD&6!|@WMO1Q:6!|@BM!u,+!|@'M!|@+:4Q:4!s?&:4!|@$IO4Q:5Q3=fN!|@/N!|@E!#eb0!#rD1!#ue31!#t-%:7O!&R^4!#rA1!#qj&!s632Q4vO!#qzE!#kja!#k\%!%t@'7!$x,,!#kgW84Q2MO!%OydLQ!#3@5!$E#[5!%vf':8!#lVDLQ!$Ch,!#lQY;!yI1C!|x+f3!#=m,:9Q1>!'1p%!%P`$C!#l2$Df4!#4^%!%Z='Wf!%N>,S::!sM$Q::!#4g8!#kPB;!#k2$!%H^%Q1=fUO1!~z$Sf6f7fP!#5G$O8!#5BX;!#5B59t!#4h$<!#5:$5<!sH42WfL!#Ci/:=O1S:>!$Eu'2P!sQ-M!sQ1?!#i9%100!&u|$PQ:=!#hI$:@!t9,:?O1S:A!#6<%!#hN%GWQ:=O1f0O4Q:@Q96Q97!#?p%2WfN!w>/Bf1O3S:CQ1F!xB%!sL$:BO3S:DO1!%/Y+!%/Q$!#E0+Q2WfO!u%1E!#ER1O!#ER-S:FQ!%/i4Q!#6R$G!#7p&OO2S:H!#7p1Q!#7p0HO3S:I!#7pKG!#7p4!tD&J!#7pVQO1Q:J!#7pAQ!u,+!#7p&Q!#7p+HQ:H!#7p&HO2O<fMO4Q:IQ3=fR!#7p-R!#A2d!#3R?BQ11Q6oQ53!%/c-!s=+47O3S:KQ6o!%/KI!wS+!y=/38!%/?$!y--0!#KZ/!%/;%f0fW!&Di%!%/#V!#IF$:EO2Q1;e!s5'F!s5%S:L!%/#'!#g%2Q2WfP!{x/MO2!s\$!#ND?!#\A$!#MWK!#xD$QO2S:NO2S:!{M$P!#MgaQ!u+/!t&$R!#Mg=S:Sp,1FQ5~!$oZD`fQQ:M!u:8PO2S:T!vA%!~%1R!|c%U!~%'!sP$V!~%2R!~%1VO3S:W!~%LU!~%5!tD&X!~%WRO1Q:X!~%BR!u,+!~%'R!~%,VQ:!&x\&:V!~%$NO4Q:WQ3=fS!~%/S!uf$!tj+20!%:I7!#?C891!$'ZH!&90/D!~+'!&93%:Y!}{+!%ggY!x4$38!&}V$2!#=x$<Q!&'q$>f2Q:9O!$&+-!%:F4S!#R[$=fUO1f2!&DJ/!%b9'!t9%!$SuRg02H8S:Z!#B-UDQ2A!#B-+O6!#CpB!$Th,!#CF9!#BqH!'On,!#BmJ!wO/f1Q38O3Q4!$UC%Q8N!#B:/!$Mq-:[!#B:%[f3O!%l?=!$U{%Qf2fN!wd'!$MT&0Q1NQ:TO1S:\!$Qf+Q:MO2S:]O1S:^O3S:_!y='YQ1BQ:TO2S:`!s4']O2S:aO3!',L?3\Q:\Q:`!$JdI:TQ:!&[s&:TO2O<Q:^Q:a!seK]Q:]!se']!~4&!$GP$:]!$GF1!s7$!uU%:aQ:]!$F,,:]!$G;-:a!$G;2!vL'QO2S:b!~g%!$H^-RO2S:cO2S:d!tA1cO!$Ha0!sK%eQ:c!tL/c!tL0e!tL+S:f!'$u/SO2S:gO2S:hQ!~6,!s%%!$EJ:~O3Q:7!#O]%S:i!sP&5V!s/&:iQ5W!$C4=!&H@$!#Ol$O4!%ws%!&H8q!#MGA2L!&SI0yQ!'@j+:jO!$?AF!#6Y$!sS+!$@\Y:j!$@\04{!$Bvt!v'L4yQ:YO3S:k!uxH!#6#$!sS+!ux[k!&82ND!$CV<4E!$?NVQ!{Y/!|w/!&X=$!#R%,f!|M$!%&h%11f0Q:l!}%/l!}%%54O2!#3,11>f4Q:9O2S:m!se+2Q:m!se/m!}h-f2!#35+!s7&f3!$?=3!$>}7!#7X%Uf3f1f2f4!'Eu&i2i2z!#Gr$ii2j2H!s2%ji2k2z!&/V$ki2l2H!s2%lO4Q:_!'?}%1NQ:NO1S:n!s4$F!&Dc$!$c3'!&Dl'O3O!'`r$!u+$!$ep;:n!$fV&:o!$c~%:O!$c~3Q!%|q/S:pO3S:qO3S:rg02H\S:s!$D1$i2m1A!us$mQ8Z!s:%g02IKS:tQ:tO4S:uQ1Fg02IdS:v!sJ+Q:tg02JV!$Dz'g02K4S:wO4S:xO4S:yQ2Gg02KR!sW+!sZ%LE!s4%O2!s9$xg02M2!s9%!sP'w!$kS$!v+$!$=-%g02MTO4O8S:z!v`2!w$$cO1S:{!v9+|O3!sL3:{!vf1!sS,}!vf&!#Hg&!#8c$~!vs4R!vs1;0O3S;1O3S;2O3g02NJS;3!so$!x'&-!z#%FS;4!#<~'!$gy+p-0Q8[!w'%;5!t}%O1Q8XQ11Q;4!zh%S;6Q8Z!s8%!sj+;5O4S;7Q8]Q;6Q;7Q8^!sH&;5Q!$hD+!wm+OEO4O4!v1'O1O4S;8Q1LQ!$h/$1LO2S;9Q:|Q;2Q;3Q10!$i/'!sq'!u>&:!#?I'!$j9,!s-'8[Q8[O4S;;!vY%!uC&0Q;:!uC'<!uC$0Q!so-;;O4S;=!uC$<Q;=!uC$!sH$;;!uC-!t40_!s4'O1!uP'!t?%O4Q:{!uM$0Q:{!&rR&;1f0O;O;O!#4k$ff!&t2/!y+%!y;&nQ:oO3S;>!s7&3TQ:n!$Hj%:oO2S;?O2Q:p!#=6'1O1!~3/f0!}~+F!t3/!&%c%!st$:nO!&%Q&!~+,;@!sw9!tm%!$rE'3TQ:{!t^'}O2O2Q!zF%A!#3H,FS;B!&fw%1U!#3|2!{k-f0Q!|8$!sc02!u,/!'N#%Q!sv+8b!v-$_O2!s~9!sW'!t|-f0!ts&!t30!#G-+U!v5&8j!t%'S;CO2S;DO3S;E!#Be%1B!#BY+!#CB%NO2S;FQ8fQ;F!$cG$;GO2O2S;H!#G;D!'JB&Q;DQ;H!&h\8!'L#0Q3!ur$;F!#G2JNQ:N!#G2&NO2O<S;IQ;CQ;G!t=9!$ls0Q8k!t=&;I!$l8-BO<!#]Y%:dQ:fQ!#ER$8rQ8tQ!$f?$!#G0&f2f0O2S;J!#<@1!s7$!#G+-;JO2S;KQ;J!#<B,;J!#G+-;K!#HR4f3!'GV'!#8U'!$gFJ1{O3S;L!#G+$;M!sH&!s/+!$eY/!$dk&S;N!sN'N!sN,8|!sC&O!sb6!$eO'S;P!sb'!s/+!sW4!$f6+!#qj-zO!$eY+S;Q!sd'Q!t=4vQ;LO!$ffA8yQ4t!#rU5!s$9!}>$!#Ix83!$eo-1f3!#J2+!#J,~!#J,?46Q4?O3S;R!#IzM!sS+O7Q4|O!$e+~!$e+54?Q2AQ46!#HT`2DQ4:!sl,!tAG!#WU-!ujs!$&jB6!uj$!&oPE=Q4C!$ftG!sf950!tWBy!&Gr1!t6C!&UmJ2@Q!&Ij-S;S!$dy{B012S!#5TA!#6z-4L!#Lq,4LO3O2Q55!$du,!sB%6!$eO/2!$eO,6f2!$eO/!'@P,>!#MB$!#N2+5O2!sl&f;!$ec&1@Q4KQ1D!t1$2O2Q5!+%t'Bf5!$eTE!$eNU!s+$S!'$_%>Q2hfYO2S;T!&Wf-;T!s1$f5!$zn%AQ1>f5f!u5$BO2f3f5fY!#vp$a!#N[$f6fV!$e^0i2n2z!%@h$ni2o2H!s2%o!#Nw$!#Nq$!#Nk$!#Ne$!s+$JO4Q;E!#Nk&U!#@eEf0!#JO2gO2S;U!#JO3S!#JO,S;VO3S;W!#A=1!t6+!#CL$X!xD$!#<`$UQ1L!#L5-;VO3Q4Nf!%0u'!tL&!$i-$LO3!z<&!#j&,!$6teA!%Ex&LO2!|^+Y!}`C!#ga9;Y!#g7-!&}g83!';}%!}^E!$%z'!|]&!vM%!s3$!t~$!#fL+f!#UT:;f0Q4N!#qI1VO2O2f1f?!#jq+!&hj+!#Q13!xZ&T!#P'/fQ!'<f$!&^j-1!$Ad%!&^g$0000S;Z!sI$lQ1FQ;XO1e!#GxC1U!#Gq,e!#J,%8jQ:{Q2_!u-$!%sH+;?Q!$m[$!#K+'O6!'Da'Q;@O3g02P5!z'$@O2O6Q3a!#Kf&g02PRQ:nO1O6Q;>g02Q7!sq%!st+4!'=d$!s;&q!st$Q]!s6'oQ:pO4O6O2Q1NQ:b!'r/$!th%O5!$GA7PO!$GA/S;[!sY,!s+$h!s24!s++012hQ!$'K%v!$nE-!$DR/y!$nE/!#gj$!$;}+:1!s_0!$;d,:2!$n~09tQ!$-A,:<!s^%!$-0':!$nQ$!s4'?!$+{,!s:'=!%LO$;\!s7'A!$,u,g02R;!$,H+;\Q8AQ8BQ:CQ:D!$+p<p!&L`$;]Q!$+I%1Q!~m1!%GME!~mE!#u]%D!#u]$;^!#A''!#=0F:K!$%N52DO3!$%K-!#qtU0Q2W!';d-!#{l'!yu-1!$%n$6p!$%b1!#ql3fP!~0$!$Bg'!$%J1;]O2S;_Q1;eQ!$%>,!s8$!$$r3!#~c%9o!#~cE!xH2!#ro%Q6jf1!tQ+5q!$&m-MO2!&2k/!sD$!$QdZ;_!$QCP:~O!$Q92!$jK+!ufGp,2NFQ:PQ2^!#Z'2!#5J$!#<%'`!#W7+!xD$8U!#73$B!sq&c!$zI%8U!sa'O!y3$5!#at$EQ1_Q8UQ;`O1g02R]!t/0Q:rQ!#d=&!xq$mQ:uQ1FQ:vQ:yQ2GQ!#bQ,!ta&!#=+,1O3Q!#a,$!#`0/!#`^'!#_P$;9!#\y/!#\w+!#XV-:nO3S;a!zy'BQ;F!#WoM!#V'&!#vp+N!#vp2N!#Du&Q;FQ:N!#j`-N!#UD/F!#UD+:e!#U6'!}%'!#u5=zO3!#T_+!$El5!$&|D!#QSzxQ2D!$66,MO!'lfR6O6!#shI!tcAEQ2AQ!#664!#Kk$!$D5SB!+7l4!#qA34G!+Nz%!#J'%4!#pv&!#6;$3Q:[!#6/+Bf2!#p;G!+8A,AQ92!#q7-1Q92O3!#AM$f1f2f5O7!#B$&!#HL+O4Q;a!#HFA!#c,%!}+'!#Ge%!#Gc3!%U8/U!sT+0O3O3S;bQ!#BF/bO1S;ceQ;ce!#b|$!#?|&2O3O6!sc$g02TC!&oW,6O2Q:R!#B9-!#@%Qn0112`!'Z8$01!'Z2'!sJ%`OBOBOB!s2$!%0uA!sn:d!sn'Q5eQ2YQ72O2g02TaQ71f6!&fi$!#8c-7NO3eOBi2p3sfE!sc$p!#Bq+5]Q!&P9$!v:-!tl%!+V|$g!tr-gi2q2C!zo%qi2r4BYT'!s4$ri2s2R!'fd$si2t2BS!s2$!+WY$tQ1S!']l$A!s+$B!s+$!+TO/i2u2I!+<r$u!x_%f0O!#7w$2o").
Qed.
End Scan.

Lemma zbv_sub_wrap : forall e k, Z_to_bv 64 (bv_unsigned (Z_to_bv 64 e) - k) = Z_to_bv 64 (e - k).
Proof.
  intros e k. apply ZBridge.Z_to_bv_eqm. rewrite unsigned_lit_wrap. rewrite Zminus_mod_idemp_l. reflexivity.
Qed.

Lemma CB_prefix_bytes_at : forall m A n (bb : list byte) (p : list byte),
  rw_cells asegs m A [CB n bb] -> firstn (length p) bb = p -> bytes_at asegs m A p.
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
  assert (BUFB : bytes_at asegs m RSTDOUT_BUF (to_bytes buf)).
  { eapply CB_prefix_bytes_at; [exact BUF|]. rewrite LTB. exact BUFP. }
  unfold zlength in *. unfold file_cells in FC.

  unfold OUT_stdout. destruct (Z.ltb_spec0 OUT_MAX (zlength bs)) as [BIG|SMALL]; [apply implM_unr|]. unfold OUT_MAX, zlength in SMALL.
  unfold stdout_fwritex, stdout_towrite.
  apply (implM_updso asegs get_so set_so). rewrite <- ESO, ACT.
  apply (implM_rdso asegs get_so). rewrite GS.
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
    transport_after_call asegs m m1 MU1 WM1.
    replace (Z_to_bv 64 (if so_first so then 768208 else 765564) : word) with (Z_to_bv 64 (wfn_of (get_so st1)) : word)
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
    pose proof (rw_cells_transport asegs _ m1 m2 _ _ BUF MU2 WM2 ltac:(cbn; lia)) as BUF2.
    pose proof (bytes_at_transport asegs _ m1 m2 _ _ SRC MU2 ltac:(cbn; rewrite LSB; lia)) as SRC2.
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
    apply (rw_cells_split_CB asegs _ _ [] 1024 bufbytes [] [length buf; 1024 - length buf]%nat) in BUF; [| cbn; lia].
    cbn [mk_CB_cells app] in BUF. rewrite BUFP in BUF.
    apply (proj1 (F_fwritex.rw_cells_app asegs _ _ [_] _)) in BUF. destruct BUF as [BUFa BUFb].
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
      assert (GOT2 : ro_cells asegs m2 814560 [C8 (Z_to_bv 64 6431832)]).
      { eapply (ro_cells_transport asegs _ m m2); [exact GOT | exact MU2 | cbn; lia]. }
      assert (GUARD2 : ro_cells asegs m2 6431832 [C8 canary]).
      { eapply (ro_cells_transport asegs _ m m2); [exact GUARD | exact MU2 | cbn; lia]. }
      assert (BUFa2 : rw_cells asegs m2 RSTDOUT_BUF [CB (length buf) (to_bytes buf)]).
      { eapply (rw_cells_transport asegs _ m m2); [exact BUFa | exact MU2 | exact WM2 | cbn; lia]. }
      split.
      {
        unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [exact ACT|].
        exists flags, mode, tail, (to_bytes buf ++ zb bs ++ skipn (length (zb bs)) (skipn (length buf) bufbytes)).
        split. { unfold zlength, file_cells. change (so_buf so) with buf. rewrite length_app, Nat2Z.inj_add, Z.add_assoc, LBF. exact FC2. }
        split; [exact FL104|].
        split.
        { assert (J : rw_cells asegs m2 RSTDOUT_BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs); CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++ [])).
          { cbn [app]. apply (proj2 (F_fwritex.rw_cells_app asegs _ _ [_] _)); split; [exact BUFa2|].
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
    pose proof BUFa as BUFam. change (rw_cells asegs m RSTDOUT_BUF [CB (length buf) (to_bytes buf)]) with (boxed (rw_cells asegs m RSTDOUT_BUF [CB (length buf) (to_bytes buf)])) in BUFam.
    destruct (0 <? after_last_nl bs) eqn:CI.
    2: {
      pose proof (proj1 (Z.ltb_ge _ _) CI) as CI'.
      apply implM_retb. apply implM_upd. cbv beta. rewrite ESO1. unfold st1. rewrite SS.
      replace (after_last_nl bs) with 0 by (clear - CI' IR; lia). change (skipn (Z.to_nat 0) bs) with bs.
      pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDOUT + 40, RSTDOUT + 48); (RSTDOUT_BUF + Z.of_nat (length buf), RSTDOUT_BUF + Z.of_nat (length buf) + Z.of_nat (length bs))] m) as MU.
      pose proof (wmono_refl asegs m) as WM.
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
        assert (GOT2 : ro_cells asegs m2 814560 [C8 (Z_to_bv 64 6431832)]).
        { eapply (ro_cells_transport asegs _ m m2); [exact GOTm | exact MU2 | cbn; lia]. }
        assert (GUARD2 : ro_cells asegs m2 6431832 [C8 canary]).
        { eapply (ro_cells_transport asegs _ m m2); [exact GUARDm | exact MU2 | cbn; lia]. }
        assert (BUFa2 : rw_cells asegs m2 RSTDOUT_BUF [CB (length buf) (to_bytes buf)]).
        { unfold boxed in BUFam. eapply (rw_cells_transport asegs _ m m2); [exact BUFam | exact MU2 | exact WM2 | cbn; lia]. }
        split.
        {
          unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [exact ACT|].
          exists flags, mode, tail, (to_bytes buf ++ zb bs ++ skipn (length (zb bs)) (skipn (length buf) bufbytes)).
          split. { unfold zlength, file_cells. change (so_buf so) with buf. rewrite length_app, Nat2Z.inj_add, Z.add_assoc, LBF. exact FC2. }
          split; [exact FL104|].
          split.
          { assert (J : rw_cells asegs m2 RSTDOUT_BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs); CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++ [])).
            { cbn [app]. apply (proj2 (F_fwritex.rw_cells_app asegs _ _ [_] _)); split; [exact BUFa2|].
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
      assert (GOT2 : ro_cells asegs m2 814560 [C8 (Z_to_bv 64 6431832)]).
      { eapply (ro_cells_transport asegs _ m m2); [exact GOTm | exact MU2 | cbn; lia]. }
      assert (GUARD2 : ro_cells asegs m2 6431832 [C8 canary]).
      { eapply (ro_cells_transport asegs _ m m2); [exact GUARDm | exact MU2 | cbn; lia]. }
      assert (BUFa2 : rw_cells asegs m2 RSTDOUT_BUF [CB (length buf) (to_bytes buf)]).
      { unfold boxed in BUFam. eapply (rw_cells_transport asegs _ m m2); [exact BUFam | exact MU2 | exact WM2 | cbn; lia]. }
      split.
      {
        unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [exact ACT|].
        exists flags, mode, tail, (to_bytes buf ++ zb bs ++ skipn (length (zb bs)) (skipn (length buf) bufbytes)).
        split. { unfold zlength, file_cells. change (so_buf so) with buf. rewrite length_app, Nat2Z.inj_add, Z.add_assoc, LBF. exact FC2. }
        split; [exact FL104|].
        split.
        { assert (J : rw_cells asegs m2 RSTDOUT_BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs); CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++ [])).
          { cbn [app]. apply (proj2 (F_fwritex.rw_cells_app asegs _ _ [_] _)); split; [exact BUFa2|].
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
    eapply (implM_evt asegs) with (P := fun ms1 => exists (k : Z) (a3x : word) (j8 : list byte) (m1 : mem),
        0 <= k < Z.of_nat (length bs) /\ i = Z.of_nat (length bs) - k /\
        ms1 = MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 (Z.of_nat (length bs))) (Z_to_bv 64 (RSTDOUT_BUF + Z.of_nat (length buf)))
                (Z_to_bv 64 (-1 - k)) (Z_to_bv 64 10) a3x a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 k) (Z_to_bv 64 (S + Z.of_nat (length bs)))
                s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0xbb6d0) fc None m1 (seg_rom asegs) /\
        rw_cells asegs m1 (bv_unsigned sp + -64) [CB 8 j8; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] /\
        munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\
        stk asegs m1 lo (bv_unsigned sp + -64)).
    { pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU.
      pose proof (wmono_refl asegs m) as WM.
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
    transport_after_call asegs m m1 MU1 WM1.
    eapply (implM_evt asegs). 2:{ intros ms' H; exact H. } cbv beta.
    do 5 step. step.
    rewrite ?zbv_sub_wrap. rewrite ?(unsigned_lit k) by (clear - Hk BSL; lia).
    try rewrite (Z.add_opp_r (Z.of_nat (length bs)) k).
    assert (LFI : zlength (firstn (Z.to_nat i) bs) = Z.of_nat (length bs) - k).
    { unfold zlength. rewrite length_firstn. clear - Hk Hik IR. lia. }
    rewrite <- LFI.
    rewrite (ret_pc_even _) by (destruct (so_first so); cbn; lia).
    replace (Z_to_bv 64 (if so_first so then 768208 else 765564) : word) with (Z_to_bv 64 (wfn_of (get_so st1)) : word)
      by (rewrite ESO1; reflexivity).
    assert (SRCa : bytes_at asegs m1 S (to_bytes (firstn (Z.to_nat i) bs))).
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
    assert (FR2 : rw_cells asegs m2 (bv_unsigned sp + -64) [CB 8 j8; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply (rw_cells_transport asegs _ m1 m2); [exact FR1 | exact MU2 | exact WM2 | cbn; clear - LO GLO RSP; lia]. }
    assert (BUF2 : rw_cells asegs m2 RSTDOUT_BUF [CB 1024 bufbytes]).
    { eapply (rw_cells_transport asegs _ m1 m2); [exact BUF0 | exact MU2 | exact WM2 | cbn; clear - GLO LO; lia]. }
    assert (SRC2 : bytes_at asegs m2 S (zb bs)).
    { eapply (bytes_at_transport asegs _ m1 m2); [exact SRC | exact MU2 | cbn; rewrite LSB; clear - SEPS1 SEPS2 GLO LO; lia]. }
    clear FR1 BUF0 SRC SRCa BUFa BUFb BUFB FC GOT GUARD.
    unfold stdout_cells, file_cells, wfn_of, lbf_of in FC2. cbn [so_active so_buf so_lbf_nl so_first so_after zlength length Z.of_nat] in FC2.
    rewrite Z.add_0_r, LBF in FC2.
    rewrite (ret_pc_even 767720) by (cbn; lia).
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
    assert (SRCk : bytes_at asegs m2 S2 (zb (skipn (Z.to_nat i) bs))).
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
    assert (SRC3f : bytes_at asegs m3 S (zb bs)).
    { eapply (bytes_at_transport asegs _ m2 m3); [exact SRC2 | exact MU3 | cbn; rewrite LSB; clear - SEPS1 SEPS2 SEPS3 GLO LO Hk CMP'; lia]. }
    destruct SSP2 as [GOT2 GUARD2]. unfold got_ssp, ssp_guard in GOT2, GUARD2.
    assert (GOT3 : ro_cells asegs m3 814560 [C8 (Z_to_bv 64 6431832)]).
    { eapply (ro_cells_transport asegs _ m2 m3); [exact GOT2 | exact MU3 | cbn; clear - GLO LO Hk; lia]. }
    assert (GUARD3 : ro_cells asegs m3 6431832 [C8 canary]).
    { eapply (ro_cells_transport asegs _ m2 m3); [exact GUARD2 | exact MU3 | cbn; clear - GLO LO Hk; lia]. }
    split.
    { unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first app]. split; [reflexivity|].
      exists flags, mode, tail, (zb (skipn (Z.to_nat i) bs) ++ skipn (length (zb (skipn (Z.to_nat i) bs))) bufbytes).
      split. { unfold zlength, file_cells. rewrite length_skipn, LBF.
               replace (6433576 + Z.of_nat (length bs - Z.to_nat i)) with (6433576 + k) by (clear - Hik Hk IR; lia). exact FC3. }
      split; [exact FL104|].
      split.
      { assert (J : rw_cells asegs m3 RSTDOUT_BUF ([] ++ [CB (length (zb (skipn (Z.to_nat i) bs))) (zb (skipn (Z.to_nat i) bs)); CB (1024 - length (zb (skipn (Z.to_nat i) bs)))%nat (skipn (length (zb (skipn (Z.to_nat i) bs))) bufbytes)] ++ [])) by exact DST3.
        apply rw_cells_merge in J. cbn [cells_size cells_bytes csize cbytes app Nat.add] in J. rewrite app_nil_r in J.
        replace (length (zb (skipn (Z.to_nat i) bs)) + (1024 - length (zb (skipn (Z.to_nat i) bs)) + 0))%nat with 1024%nat in J
          by (rewrite zb_length, length_skipn; clear - Hik Hk IR CMP' LZ; lia).
        exact J. }
      split. { rewrite <- (zb_length (skipn (Z.to_nat i) bs)), firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all. reflexivity. }
      unfold zlength. rewrite length_skipn. clear - CMP' LZ Hik IR Hk; lia. }
    split; [split; [exact GOT3 | exact GUARD3] | exact SRC3f].
Qed.
